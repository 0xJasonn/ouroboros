// Runs a solver and appends its name and user-space instruction and cycle counts to
// $BENCH_SOLVER_LOG, so a symbolic case can report the engine's count apart from the solvers'.
// bench.py puts links to this binary first on PATH under each solver's name (bitwuzla, cvc5,
// yices-smt2, z3); the real solver is the one of that name on $BENCH_SOLVER_PATH, the PATH
// without the links. It counts only the solver process (from its exec on, with its threads);
// the engine's own count is the case's total minus these.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/perf_event.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static int counter(pid_t pid, uint64_t config) {
    struct perf_event_attr attr;
    memset(&attr, 0, sizeof attr);
    attr.size = sizeof attr;
    attr.type = PERF_TYPE_HARDWARE;
    attr.config = config;
    attr.disabled = 1;
    attr.enable_on_exec = 1;
    attr.inherit = 1;
    attr.exclude_kernel = 1;
    attr.exclude_hv = 1;
    return (int)syscall(SYS_perf_event_open, &attr, pid, -1, -1, 0);
}

int main(int argc, char **argv) {
    (void)argc;
    const char *path = getenv("BENCH_SOLVER_PATH");
    const char *log = getenv("BENCH_SOLVER_LOG");
    if (!path || !log) {
        fprintf(stderr, "solver_count: BENCH_SOLVER_PATH and BENCH_SOLVER_LOG must be set\n");
        return 127;
    }
    const char *slash = strrchr(argv[0], '/');
    const char *name = slash ? slash + 1 : argv[0];
    int go[2];
    if (pipe(go) != 0) return 127;
    pid_t child = fork();
    if (child < 0) return 127;
    if (child == 0) {
        // Dies with the wrapper, so a killed solver run leaves no orphan.
        prctl(PR_SET_PDEATHSIG, SIGKILL);
        close(go[1]);
        char byte;
        if (read(go[0], &byte, 1) != 1) _exit(127);
        close(go[0]);
        setenv("PATH", path, 1);
        argv[0] = (char *)name;
        execvp(name, argv);
        _exit(127);
    }
    close(go[0]);
    int instructions = counter(child, PERF_COUNT_HW_INSTRUCTIONS);
    int cycles = counter(child, PERF_COUNT_HW_CPU_CYCLES);
    if (instructions < 0 || cycles < 0) {
        fprintf(stderr, "solver_count: perf_event_open: %s\n", strerror(errno));
        kill(child, SIGKILL);
        return 127;
    }
    if (write(go[1], "g", 1) != 1) return 127;
    close(go[1]);
    int status = 0;
    while (waitpid(child, &status, 0) < 0 && errno == EINTR) {
    }
    uint64_t counts[2] = {0, 0};
    if (read(instructions, &counts[0], sizeof counts[0]) != sizeof counts[0]) counts[0] = 0;
    if (read(cycles, &counts[1], sizeof counts[1]) != sizeof counts[1]) counts[1] = 0;
    char line[160];
    int length = snprintf(line, sizeof line, "%s %llu %llu\n", name, (unsigned long long)counts[0],
                          (unsigned long long)counts[1]);
    int fd = open(log, O_WRONLY | O_APPEND | O_CREAT, 0644);
    if (fd >= 0) {
        if (write(fd, line, (size_t)length) != length) fprintf(stderr, "solver_count: short write\n");
        close(fd);
    }
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    return 128 + WTERMSIG(status);
}
