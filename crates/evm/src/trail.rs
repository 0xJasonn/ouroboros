//! Which code a path ran, for coverage and flamegraphs: its runs of consecutive instructions,
//! in order.
//! A run starts wherever execution doesn't simply go on to the next instruction (a jump,
//! a call's first instruction, a caller resuming after it, a path resuming after a fork)
//! and ends at the last instruction before the next such break, or at the path's end.
//!
//! The record is a list shared between the paths a fork makes, so forking costs no copy.
//! It is kept only when [`crate::Config::trail`] asks for it.

use std::rc::Rc;

use crate::program::Program;

/// Consecutive instructions of `program` one path ran: those at `first..=last` in
/// [`Program::instrs`], inside `depth` calls (0 in the transaction's own frame).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub program: Rc<Program>,
    pub first: usize,
    pub last: usize,
    pub depth: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Trail {
    /// The newest closed segment, linked to the ones before it.
    closed: Option<Rc<Link>>,
    /// The segment being run, if one has started: its program, first instruction and
    /// depth.
    open: Option<(Rc<Program>, usize, usize)>,
    /// The instruction run last, in the open segment's program.
    last: usize,
    /// Whether the next instruction starts a segment.
    fresh: bool,
}

#[derive(Debug)]
struct Link {
    segment: Segment,
    before: Option<Rc<Link>>,
}

/// Trails are equal when they ran the same segments.
impl PartialEq for Trail {
    fn eq(&self, other: &Self) -> bool {
        self.segments() == other.segments()
    }
}

impl Eq for Trail {}

/// Unlinks the chain one link at a time: dropping it recursively would take a stack frame
/// per segment, and a long path has many.
impl Drop for Link {
    fn drop(&mut self) {
        let mut next = self.before.take();
        while let Some(link) = next {
            next = match Rc::try_unwrap(link) {
                Ok(mut link) => link.before.take(),
                // Another trail still holds the rest.
                Err(_) => None,
            };
        }
    }
}

impl Trail {
    pub(crate) fn new() -> Self {
        Self {
            fresh: true,
            ..Self::default()
        }
    }

    /// The instruction at `index` of `program` is about to run, inside `depth` calls.
    pub(crate) fn step(&mut self, program: &Rc<Program>, index: usize, depth: usize) {
        if self.fresh {
            self.close();
            self.open = Some((Rc::clone(program), index, depth));
            self.fresh = false;
        }
        self.last = index;
    }

    /// The next instruction to run isn't the one after the last.
    pub(crate) fn break_off(&mut self) {
        self.fresh = true;
    }

    /// Ends the open segment at the last instruction run.
    pub(crate) fn close(&mut self) {
        if let Some((program, first, depth)) = self.open.take() {
            let segment = Segment {
                program,
                first,
                last: self.last.max(first),
                depth,
            };
            self.closed = Some(Rc::new(Link {
                segment,
                before: self.closed.take(),
            }));
        }
    }

    /// The segments, oldest first. A trail still running ends at its last instruction.
    pub fn segments(&self) -> Vec<Segment> {
        let mut trail = self.clone();
        trail.close();
        let mut segments = Vec::new();
        let mut link = trail.closed.as_deref();
        while let Some(current) = link {
            segments.push(current.segment.clone());
            link = current.before.as_deref();
        }
        segments.reverse();
        segments
    }
}
