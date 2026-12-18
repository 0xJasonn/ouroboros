//! A reader for solver output. Lists hold indices into one flat arena, so neither
//! parsing nor dropping a deeply nested answer (a long store chain) recurses.

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Sexp {
    Atom(String),
    List(Vec<usize>),
}

#[derive(Debug, Clone, Default)]
pub(crate) struct Arena {
    nodes: Vec<Sexp>,
}

impl Arena {
    pub(crate) fn get(&self, index: usize) -> &Sexp {
        #[expect(
            clippy::expect_used,
            reason = "indices only come from parse(), which pushes before it refers"
        )]
        self.nodes.get(index).expect("index from this arena")
    }

    pub(crate) fn atom(&self, index: usize) -> Option<&str> {
        match self.get(index) {
            Sexp::Atom(atom) => Some(atom),
            Sexp::List(_) => None,
        }
    }

    pub(crate) fn list(&self, index: usize) -> Option<&[usize]> {
        match self.get(index) {
            Sexp::Atom(_) => None,
            Sexp::List(items) => Some(items),
        }
    }

    fn push(&mut self, sexp: Sexp) -> usize {
        self.nodes.push(sexp);
        self.nodes.len() - 1
    }
}

/// Parses the first complete s-expression in `text` and returns the arena with its root.
pub(crate) fn parse(text: &str) -> Result<(Arena, usize), String> {
    let mut arena = Arena::default();
    let mut open: Vec<Vec<usize>> = Vec::new();
    let mut chars = text.char_indices().peekable();
    while let Some((start, c)) = chars.next() {
        let finished = match c {
            c if c.is_whitespace() => None,
            ';' => {
                for (_, c) in chars.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
                None
            }
            '(' => {
                open.push(Vec::new());
                None
            }
            ')' => {
                let items = open
                    .pop()
                    .ok_or_else(|| format!("unbalanced ')' at byte {start}"))?;
                Some(arena.push(Sexp::List(items)))
            }
            '|' | '"' => {
                let mut atom = String::new();
                let mut closed = false;
                for (_, next) in chars.by_ref() {
                    if next == c {
                        closed = true;
                        break;
                    }
                    atom.push(next);
                }
                if !closed {
                    return Err(format!("unterminated {c} at byte {start}"));
                }
                Some(arena.push(Sexp::Atom(atom)))
            }
            c => {
                let mut atom = String::from(c);
                while let Some(&(_, next)) = chars.peek() {
                    if next.is_whitespace() || next == '(' || next == ')' || next == ';' {
                        break;
                    }
                    atom.push(next);
                    chars.next();
                }
                Some(arena.push(Sexp::Atom(atom)))
            }
        };
        if let Some(done) = finished {
            match open.last_mut() {
                Some(parent) => parent.push(done),
                None => return Ok((arena, done)),
            }
        }
    }
    Err(if open.is_empty() {
        "no s-expression in solver output".to_owned()
    } else {
        format!("{} unclosed '(' in solver output", open.len())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atoms_lists_and_comments() {
        let (arena, root) = parse("; note\n((x #b01) (|a b| true))").unwrap();
        let items = arena.list(root).unwrap();
        assert_eq!(items.len(), 2);
        let first = arena.list(items[0]).unwrap();
        assert_eq!(arena.atom(first[0]), Some("x"));
        assert_eq!(arena.atom(first[1]), Some("#b01"));
        let second = arena.list(items[1]).unwrap();
        assert_eq!(arena.atom(second[0]), Some("a b"));
        assert_eq!(arena.list(second[1]), None);
    }

    #[test]
    fn a_bare_atom_is_a_complete_answer() {
        let (arena, root) = parse("unsat\n").unwrap();
        assert_eq!(arena.atom(root), Some("unsat"));
    }

    #[test]
    fn malformed_output_is_an_error() {
        assert!(parse("").is_err());
        assert!(parse("((x)").is_err());
        assert!(parse(")").is_err());
        assert!(parse("|open").is_err());
    }

    #[test]
    fn deep_nesting_does_not_overflow_the_stack() {
        let depth = 200_000;
        let text = format!("{}x{}", "(".repeat(depth), ")".repeat(depth));
        let (arena, mut node) = parse(&text).unwrap();
        for _ in 0..depth {
            node = arena.list(node).unwrap()[0];
        }
        assert_eq!(arena.atom(node), Some("x"));
    }
}
