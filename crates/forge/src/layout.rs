//! A contract's storage as solc's `storageLayout` gives it, for the fuzzer's value buckets:
//! where each variable
//! of a value type lies, its width and whether it is signed, and each mapping's base slot
//! with the layout of its values. Struct fields are flattened into their own entries.
//! Dynamic arrays, `bytes`, `string` and static arrays are left out: their elements get no
//! bucket yet.

use std::collections::BTreeMap;

use alloy_primitives::U256;
use serde::Deserialize;

/// What a value's bits mean, for its smallest and largest values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Unsigned,
    Signed,
    /// 0 or 1.
    Bool,
}

/// A variable of a value type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value {
    /// Its slot, from the start of the layout that holds it.
    pub slot: U256,
    /// Its first byte within the slot, from the low end.
    pub offset: u8,
    pub bytes: u8,
    pub kind: Kind,
    /// Its number among the values of the whole contract's layout, nested ones included.
    pub id: u32,
}

/// A mapping: entries for key `k` start at `keccak256(k . slot)`, laid out as `values`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mapping {
    pub slot: U256,
    /// Whether its keys are addresses (`address` or a contract type): such entries can be
    /// told apart by actor.
    pub by_address: bool,
    pub values: Layout,
}

/// The values and mappings of a contract, or of one mapping's entries.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Layout {
    pub values: Vec<Value>,
    pub mappings: Vec<Mapping>,
}

#[derive(Deserialize)]
pub(crate) struct Raw {
    #[serde(default)]
    storage: Vec<RawVariable>,
    #[serde(default)]
    types: Option<BTreeMap<String, RawType>>,
}

#[derive(Deserialize)]
struct RawVariable {
    offset: u8,
    slot: String,
    #[serde(rename = "type")]
    ty: String,
}

#[derive(Deserialize)]
struct RawType {
    encoding: String,
    label: String,
    #[serde(rename = "numberOfBytes")]
    number_of_bytes: String,
    #[serde(default)]
    key: Option<String>,
    #[serde(default)]
    value: Option<String>,
    #[serde(default)]
    members: Option<Vec<RawVariable>>,
}

/// How deep mappings and structs nest before the rest is left out: a struct may hold a
/// mapping to itself.
const MAX_NESTING: u32 = 8;

impl Layout {
    /// The layout `raw` describes; what it can't place is left out.
    pub(crate) fn new(raw: &Raw) -> Self {
        let mut layout = Self::default();
        let Some(types) = &raw.types else {
            return layout;
        };
        let mut ids = 0;
        for variable in &raw.storage {
            place(types, variable, U256::ZERO, &mut layout, &mut ids, 0);
        }
        layout
    }
}

/// Adds `variable`, at `base` slots past the start of `layout`, to `layout`.
fn place(
    types: &BTreeMap<String, RawType>,
    variable: &RawVariable,
    base: U256,
    layout: &mut Layout,
    ids: &mut u32,
    depth: u32,
) {
    let (Some(ty), Ok(slot)) = (types.get(&variable.ty), variable.slot.parse::<U256>()) else {
        return;
    };
    let slot = base.wrapping_add(slot);
    match ty.encoding.as_str() {
        "mapping" => {
            let (Some(key), Some(value)) = (&ty.key, &ty.value) else {
                return;
            };
            if depth >= MAX_NESTING {
                return;
            }
            let by_address = types.get(key).is_some_and(|key| {
                key.label == "address"
                    || key.label == "address payable"
                    || key.label.starts_with("contract ")
            });
            let mut values = Layout::default();
            let entry = RawVariable {
                offset: 0,
                slot: String::from("0"),
                ty: value.clone(),
            };
            place(types, &entry, U256::ZERO, &mut values, ids, depth + 1);
            layout.mappings.push(Mapping {
                slot,
                by_address,
                values,
            });
        }
        "inplace" => {
            if let Some(members) = &ty.members {
                if depth >= MAX_NESTING {
                    return;
                }
                for member in members {
                    place(types, member, slot, layout, ids, depth + 1);
                }
                return;
            }
            let Some(kind) = kind(&ty.label) else {
                return;
            };
            let Ok(bytes) = ty.number_of_bytes.parse::<u8>() else {
                return;
            };
            layout.values.push(Value {
                slot,
                offset: variable.offset,
                bytes,
                kind,
                id: *ids,
            });
            *ids += 1;
        }
        _ => {}
    }
}

/// The kind of a value type by its label; `None` for a static array, which holds several.
fn kind(label: &str) -> Option<Kind> {
    if label.ends_with(']') {
        return None;
    }
    Some(if label == "bool" {
        Kind::Bool
    } else if label.starts_with("int") {
        Kind::Signed
    } else {
        Kind::Unsigned
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// solc 0.8.29's layout of `tests/data/Shapes.sol`.
    const SHAPES: &str = include_str!("../tests/data/shapes-storage-layout.json");

    fn value(slot: u64, offset: u8, bytes: u8, kind: Kind, id: u32) -> Value {
        Value {
            slot: U256::from(slot),
            offset,
            bytes,
            kind,
            id,
        }
    }

    #[test]
    fn values_mappings_and_struct_fields_are_placed_and_the_rest_left_out() {
        let raw: Raw = serde_json::from_str(SHAPES).unwrap();
        let layout = Layout::new(&raw);
        // Packed into slot 1: a uint128, an int64 and a bool. The array, the fixed array and
        // the string get nothing; the struct at slot 8 has its fields at 8 and 9.
        let (fixed, pair) = layout.values.split_at(5);
        assert_eq!(
            fixed,
            [
                value(0, 0, 32, Kind::Unsigned, 0),
                value(1, 0, 16, Kind::Unsigned, 1),
                value(1, 16, 8, Kind::Signed, 2),
                value(1, 24, 1, Kind::Bool, 3),
                value(2, 0, 20, Kind::Unsigned, 4),
            ]
        );
        let placed: Vec<(U256, u8, u8)> = pair
            .iter()
            .map(|value| (value.slot, value.offset, value.bytes))
            .collect();
        assert_eq!(placed, [(U256::from(8), 0, 16), (U256::from(9), 0, 32)]);
        let [positions, nested] = layout.mappings.as_slice() else {
            panic!("{:?}", layout.mappings);
        };
        assert_eq!(
            (positions.slot, positions.by_address),
            (U256::from(3), true)
        );
        assert_eq!(
            positions.values.values,
            [
                value(0, 0, 16, Kind::Unsigned, 5),
                value(0, 16, 8, Kind::Signed, 6),
                value(0, 24, 1, Kind::Bool, 7),
            ]
        );
        // The struct's own mapping, one slot in, nests the struct again until the cap.
        let mut depth = 0;
        let mut at = positions;
        while let [children] = at.values.mappings.as_slice() {
            assert_eq!((children.slot, children.by_address), (U256::from(1), false));
            assert_eq!(children.values.values.len(), 3);
            depth += 1;
            at = children;
        }
        assert_eq!(at.values.mappings, []);
        assert!((2..=4).contains(&depth), "{depth}");
        // A mapping of mappings: the outer keyed by uint256, the inner by address.
        assert_eq!((nested.slot, nested.by_address), (U256::from(4), false));
        assert_eq!(nested.values.values, []);
        let [inner] = nested.values.mappings.as_slice() else {
            panic!("{nested:?}");
        };
        assert_eq!((inner.slot, inner.by_address), (U256::ZERO, true));
        assert_eq!(inner.values.values.len(), 1);
        assert_eq!(
            (inner.values.values[0].bytes, inner.values.values[0].kind),
            (12, Kind::Unsigned)
        );
    }

    #[test]
    fn a_layout_without_types_is_empty() {
        let raw: Raw = serde_json::from_str(r#"{"storage": [], "types": null}"#).unwrap();
        assert_eq!(Layout::new(&raw), Layout::default());
    }
}
