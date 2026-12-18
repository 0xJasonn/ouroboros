//! Integer infeasibility of a system of linear equations, as Griggio's Diophantine solver
//! finds it before branching (JSAT 2012): `A·x = b` has no integer solution exactly when some
//! rational `y` makes `y·A` integral and `y·b` not (Kronecker). Column operations bring the
//! integer-scaled `A` to Hermite form `H`, where that `y` is a row of `H⁻¹`. The multipliers are
//! the certificate [`crate::gcd_refutes`] checks, so a wrong answer here is withheld there.

use crate::Rat;

/// `Σ coefficient·x = constant` over variable indices.
pub(crate) type Equation = (Vec<(usize, Rat)>, Rat);

/// Multipliers for `equations`, in their order, whose combination has integer coefficients and
/// a constant that isn't an integer (or no coefficient and a nonzero constant), if the system
/// has no integer solution. Every variable is taken to be an integer.
pub(crate) fn refutation(equations: &[Equation]) -> Option<Vec<Rat>> {
    let mut columns: Vec<usize> = equations
        .iter()
        .flat_map(|(terms, _)| terms.iter().map(|(x, _)| *x))
        .collect();
    columns.sort_unstable();
    columns.dedup();
    // Each equation scaled by the inverse of its coefficients' GCD, to coprime integers.
    let mut scales = Vec::with_capacity(equations.len());
    let mut matrix: Vec<Vec<Rat>> = Vec::with_capacity(equations.len());
    let mut constants = Vec::with_capacity(equations.len());
    for (terms, constant) in equations {
        let g = terms.iter().fold(Rat::ZERO, |g, (_, a)| g.gcd(a));
        let scale = if g.is_zero() {
            Rat::ONE
        } else {
            &Rat::ONE / &g
        };
        let mut row = vec![Rat::ZERO; columns.len()];
        for (x, a) in terms {
            if let (Ok(j), true) = (columns.binary_search(x), !a.is_zero())
                && let Some(slot) = row.get_mut(j)
            {
                *slot = &*slot + &(a * &scale);
            }
        }
        matrix.push(row);
        constants.push(constant * &scale);
        scales.push(scale);
    }
    let pivots = hermite(&mut matrix);
    let y = refuting_row(&matrix, &constants, &pivots)?;
    Some(y.iter().zip(&scales).map(|(m, s)| m * s).collect())
}

/// Brings `matrix` to lower-triangular form by integer column operations, row by row: the
/// row's entries in the columns not yet pivoted are reduced by Euclid's algorithm to one
/// nonzero entry, moved to the next pivot column and made positive. The pivot column of each
/// row, `None` for a row with no entry left (a combination of the rows above it).
fn hermite(matrix: &mut [Vec<Rat>]) -> Vec<Option<usize>> {
    let width = matrix.first().map_or(0, Vec::len);
    let mut next = 0;
    let mut pivots = Vec::with_capacity(matrix.len());
    for i in 0..matrix.len() {
        let mut pivot = None;
        while let Some(row) = matrix.get(i) {
            let live: Vec<usize> = (next..width)
                .filter(|&j| row.get(j).is_some_and(|a| !a.is_zero()))
                .collect();
            let Some(&smallest) = live
                .iter()
                .min_by(|&&a, &&b| entry(row, a).abs().cmp(&entry(row, b).abs()))
            else {
                break;
            };
            if live.len() == 1 {
                swap_columns(matrix, smallest, next);
                if matrix.get(i).is_some_and(|r| entry(r, next).is_negative()) {
                    negate_column(matrix, next);
                }
                pivot = Some(next);
                next += 1;
                break;
            }
            let divisor = entry(row, smallest).clone();
            let quotients: Vec<(usize, Rat)> = live
                .iter()
                .filter(|&&j| j != smallest)
                .map(|&j| (j, entry(row, j).div_floor(&divisor)))
                .collect();
            // Rows above `i` are zero in every column not yet pivoted (each row's reduction
            // left one entry there and moved it to its pivot), and a zero entry changes nothing.
            for (j, q) in quotients {
                for r in matrix.iter_mut().skip(i) {
                    let factor = entry(r, smallest);
                    if factor.is_zero() {
                        continue;
                    }
                    let delta = factor * &q;
                    if let Some(slot) = r.get_mut(j) {
                        *slot = &*slot - &delta;
                    }
                }
            }
        }
        pivots.push(pivot);
    }
    pivots
}

/// The multipliers over the rows of the reduced system, if one row shows it has no integer
/// solution. Forward substitution gives the pivot columns' values: a pivot row whose value is
/// fractional is refuted by `e·H⁻¹`, and a row with no pivot whose constant differs from the
/// one its entries give is refuted by itself minus the pivot rows that make its entries.
fn refuting_row(
    matrix: &[Vec<Rat>],
    constants: &[Rat],
    pivots: &[Option<usize>],
) -> Option<Vec<Rat>> {
    // The pivot rows in column order: pivot column k is row `order[k]`.
    let order: Vec<usize> = pivots
        .iter()
        .enumerate()
        .filter_map(|(i, p)| p.map(|_| i))
        .collect();
    let mut values: Vec<Rat> = Vec::with_capacity(order.len());
    for (i, row) in matrix.iter().enumerate() {
        let known: Rat = values
            .iter()
            .enumerate()
            .fold(Rat::ZERO, |sum, (k, v)| &sum + &(entry(row, k) * v));
        let constant = constants.get(i)?;
        match pivots.get(i).copied().flatten() {
            Some(c) => {
                let value = &(constant - &known) / entry(row, c);
                if !value.is_integer() {
                    let mut target = vec![Rat::ZERO; c + 1];
                    if let Some(slot) = target.get_mut(c) {
                        *slot = Rat::ONE;
                    }
                    return Some(spread(&combination(matrix, &order, &target), matrix.len()));
                }
                values.push(value);
            }
            None => {
                if known != *constant {
                    let entries: Vec<Rat> =
                        (0..values.len()).map(|k| entry(row, k).clone()).collect();
                    let z = combination(matrix, &order, &entries);
                    let mut y = spread(&z, matrix.len());
                    for v in &mut y {
                        *v = -&*v;
                    }
                    if let Some(slot) = y.get_mut(i) {
                        *slot = &*slot + &Rat::ONE;
                    }
                    return Some(y);
                }
            }
        }
    }
    None
}

/// `z` over the pivot rows with `z·H = target` on the first `target.len()` pivot columns, by
/// back substitution (`H` is lower triangular in pivot order), as pairs of row and multiplier.
fn combination(matrix: &[Vec<Rat>], order: &[usize], target: &[Rat]) -> Vec<(usize, Rat)> {
    let n = target.len();
    let mut z = vec![Rat::ZERO; n];
    for k in (0..n).rev() {
        let Some(&row_k) = order.get(k) else { continue };
        let Some(row) = matrix.get(row_k) else {
            continue;
        };
        let mut rest = target.get(k).cloned().unwrap_or(Rat::ZERO);
        for l in k + 1..n {
            let (Some(&row_l), Some(zl)) = (order.get(l), z.get(l)) else {
                continue;
            };
            if let Some(other) = matrix.get(row_l) {
                rest = &rest - &(zl * entry(other, k));
            }
        }
        if let Some(slot) = z.get_mut(k) {
            *slot = &rest / entry(row, k);
        }
    }
    order.iter().copied().zip(z).collect()
}

/// Multipliers per row from pairs of row and multiplier.
fn spread(pairs: &[(usize, Rat)], rows: usize) -> Vec<Rat> {
    let mut y = vec![Rat::ZERO; rows];
    for (i, m) in pairs {
        if let Some(slot) = y.get_mut(*i) {
            *slot = &*slot + m;
        }
    }
    y
}

fn entry(row: &[Rat], j: usize) -> &Rat {
    row.get(j).unwrap_or(&Rat::ZERO)
}

fn swap_columns(matrix: &mut [Vec<Rat>], a: usize, b: usize) {
    if a == b {
        return;
    }
    for row in matrix {
        if a < row.len() && b < row.len() {
            row.swap(a, b);
        }
    }
}

fn negate_column(matrix: &mut [Vec<Rat>], j: usize) {
    for row in matrix {
        if let Some(slot) = row.get_mut(j) {
            *slot = -&*slot;
        }
    }
}
