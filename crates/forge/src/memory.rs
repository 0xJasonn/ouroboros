//! What the running thread's search holds in memory, and what the machine lets a run have.

use std::path::Path;

#[cfg(unix)]
use tikv_jemalloc_ctl::thread::{ThreadLocal, allocatedp, deallocatedp};

/// How many bytes this thread allocated and nobody has freed yet, by jemalloc's own count; 0
/// where the program runs on another allocator. What another thread frees still counts here, as
/// a solver's query does, which is little.
#[cfg(unix)]
pub(crate) fn held() -> u64 {
    thread_local! {
        static COUNTS: Option<(ThreadLocal<u64>, ThreadLocal<u64>)> =
            allocatedp::read().ok().zip(deallocatedp::read().ok());
    }
    let Some((allocated, freed)) = COUNTS.with(|&counts| counts) else {
        return 0;
    };
    // SAFETY: the count is this thread's own, and the thread is running a search, not its
    // destructors, so jemalloc's data for it is live.
    let allocated = unsafe { allocated.get() };
    // SAFETY: as above.
    let freed = unsafe { freed.get() };
    allocated.saturating_sub(freed)
}

#[cfg(not(unix))]
pub(crate) fn held() -> u64 {
    0
}

/// The machine's memory in MB, from Linux's `/proc/meminfo`, or what the process's control group
/// may have if that is less, as in a container.
pub fn machine_mb() -> Option<u64> {
    let info = std::fs::read_to_string("/proc/meminfo").ok()?;
    let kb: u64 = info
        .lines()
        .find_map(|line| line.strip_prefix("MemTotal:"))?
        .trim()
        .strip_suffix("kB")?
        .trim()
        .parse()
        .ok()?;
    let machine = kb / 1024;
    Some(group_mb().map_or(machine, |group| machine.min(group)))
}

/// The least `memory.max` of the process's version 2 control group and those it is in.
fn group_mb() -> Option<u64> {
    let groups = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let own = groups.lines().find_map(|line| line.strip_prefix("0::/"))?;
    (Path::new(own).ancestors())
        .filter_map(|group| {
            let file = Path::new("/sys/fs/cgroup").join(group).join("memory.max");
            // `max` is no limit.
            let bytes: u64 = std::fs::read_to_string(file).ok()?.trim().parse().ok()?;
            Some(bytes >> 20)
        })
        .min()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn the_machine_has_memory_and_a_group_never_more() {
        let machine = machine_mb().unwrap();
        assert!(machine > 0);
        assert!(group_mb().is_none_or(|group| machine <= group));
    }
}
