# Check on a Linux machine

This file gives the commands that build the whole project with Lean 4.36.0 on
a Linux machine and then run `lake check --paranoid` and
`lake comparator --paranoid` in their sandbox. The script ran on Linux on
2026-11-29 and 2026-11-30, and its logs are in `linux_check_logs/`. `README.md` (section
Challenge and comparator) reports the runs without the sandbox on a reduced
copy of the project on macOS.

## Requirements

- The Lean 4.36.0 toolchain, unpacked at
  `$HOME/tokenring_check/lean-4.36.0-linux`. The script puts its `bin` first
  on `PATH` and does not use elan.
- A copy of this directory (the one that holds `lakefile.toml`) at
  `$HOME/tokenring_check/TokenRing`, without the directory `.lake`. The copy
  must contain `lake-manifest.json`, because the sandbox cannot write it. From
  the root of the repository on the source machine:
  `rsync -a --exclude .lake lean-counterexample/ HOST:tokenring_check/TokenRing/`
- `bwrap` (package `bubblewrap`), `git`, `env` and `which` on `PATH`. `bwrap`
  needs unprivileged user namespaces or a setuid-root installation.
- `taskset` and `nice`. GNU time at `/usr/bin/time` is optional. With it, the
  logs contain the wall time and the peak memory of each command.
- bash. The script splits the unquoted variables `$TIME` and `$ONE` into
  words, which zsh does not do.

## The script

Save the script as `$HOME/tokenring_check/run_check.sh` and start it with

```
nohup bash "$HOME/tokenring_check/run_check.sh" > "$HOME/tokenring_check/run_check.out" 2>&1 &
```

```bash
#!/bin/bash
# Build TokenRing with Lean 4.36.0, then run lake check and lake comparator.
# One CPU, lowest priority, one command at a time.
export PATH="$HOME/tokenring_check/lean-4.36.0-linux/bin:$PATH"
PROJ="$HOME/tokenring_check/TokenRing"
LOG="$HOME/tokenring_check/logs"
ONE="taskset -c 0 nice -n 19"
TIME=""; [ -x /usr/bin/time ] && TIME="/usr/bin/time -v"
mkdir -p "$LOG"
cd "$PROJ" || exit 9

{ date; uname -a; nproc; grep MemTotal /proc/meminfo; cat lean-toolchain
  lean --version; lake --version; bwrap --version; git --version
  ls "$HOME/tokenring_check/lean-4.36.0-linux/bin"; } > "$LOG/00_versions.txt" 2>&1

# (a) Build everything, one module at a time.
for m in Model Small3 Small4 Small4P32 Absorber5 Absorber6 Absorber7 Absorber8 \
    StripCup2_4 StripCup2_5 StripCup2_6 StripCup2_7 StripCup2_8 StripCup2_9 \
    StripCup2_10 N9Counterexample N10Counterexample UpperBounds \
    StripClb5 StripClb6 StripClb7 StripClb8 StripClb9 StripClb10 UpperBoundsClb \
    Challenge
do
  echo "=== lake build TokenRing.$m"
  $TIME $ONE lake build TokenRing.$m
  echo "exit code $?"
done > "$LOG/01_build.txt" 2>&1
{ echo "=== lake build"; $TIME $ONE lake build; echo "exit code $?"; } >> "$LOG/01_build.txt" 2>&1
if grep "^exit code" "$LOG/01_build.txt" | grep -qv "^exit code 0$"; then
  echo "a build failed, see $LOG/01_build.txt"; exit 1
fi

# (b) lake check --paranoid
$TIME $ONE lake check --paranoid > "$LOG/02_check_paranoid.txt" 2>&1
echo "exit code $?" >> "$LOG/02_check_paranoid.txt"

# (c) lake comparator --paranoid
$TIME $ONE lake comparator --paranoid > "$LOG/03_comparator_paranoid.txt" 2>&1
echo "exit code $?" >> "$LOG/03_comparator_paranoid.txt"

date >> "$LOG/00_versions.txt"
```

`taskset -c 0` pins lake and every process that it starts to CPU 0, and
`nice -n 19` gives them the lowest priority. If CPU 0 is not available to the
user, change the number in `ONE`. Step (a) builds the modules in the order of
the loop in `README.md`, and each `lake build` command there runs one `lean`
process. Steps (b) and (c) find the modules built and run their checkers one
after the other. `nanoda` starts four threads, which share the one CPU.

## Expected results

Run these commands after the script has ended.

```bash
LOG="$HOME/tokenring_check/logs"
grep -c "^exit code 0$" "$LOG/01_build.txt"                              # 27
grep "depends on axioms" "$LOG/01_build.txt" | grep -vc '\[propext, Quot.sound\]$'   # 0
grep -c "declaration uses" "$LOG/01_build.txt"                           # 23
grep -c "kernel accepts the solution" "$LOG/02_check_paranoid.txt"       # 6
grep -c "kernel accepts the solution" "$LOG/03_comparator_paranoid.txt"  # 6
grep "^exit code\|^Uses axioms\|okay" "$LOG/02_check_paranoid.txt" "$LOG/03_comparator_paranoid.txt"
```

The last command prints `Uses axioms: propext, Classical.choice, Quot.sound`
and `exit code 0` for step (b), and `Your solution is okay!` and `exit code 0`
for step (c).

Step (a). The log has 27 lines `exit code 0`, one for each of the 26 modules
of the loop and one for the root module. Every line with `depends on axioms`
ends with `[propext, Quot.sound]`. The 23 warnings for `sorry` come from
`TokenRing.Challenge`, which no other module imports.

Step (b). On the reduced copy on macOS, without the sandbox, the output after
the build ended with the lines below. The block leaves out one long line of
`con-leche` and one of `con-ron` about `Lean.Syntax`. The counts of
declarations are larger for the full project.

```
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 59195 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
Skipped exported but unpermitted axioms ["sorryAx"]
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: accepted 59193 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: accepted 59193 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: Classical.choice, propext, Quot.sound
```

`lake check` exports Lean's core library with the project. The export
contains the declaration of `sorryAx`, which `nanoda` skips, and the line
`Uses axioms:` shows that no exported declaration uses it. The same line lists
`Classical.choice` because theorems of the core library use it. The theorems
of this project do not, as step (a) and step (c) show: `comparator.json`
permits `propext` and `Quot.sound` only.

Step (c). The output names the six checkers in the same way and ends with
`Your solution is okay!`. A rejection has exit code 1 and one of these lines:
`error: Challenge and solution theorem statement do not match: '<name>'`,
`error: Illegal axiom detected: '<name>'`, or
`<checker> kernel rejected the solution`.

If the log of step (b) or (c) has lines `Built TokenRing.<Module>` for witness
modules in place of `Replayed TokenRing.<Module>`, the sandboxed lake did not
take the outputs of step (a) and built these modules again, several at the
same time on the one CPU. The verdict stays valid in that case. The stored logs
have no such line: they hold 24 and 25 lines `Replayed TokenRing.<Module>` and
no line `Built TokenRing.<Module>`.

## If the sandbox cannot start

Exit code 2 means that the command did not start, and the message names the
missing tool (`bwrap`, `git` or `env`) or the missing `lake-manifest.json`. If
`bwrap` is present and the system refuses the namespaces, the source of the
commands (`Lake/CLI/Check.lean`) gives an error of `bwrap` followed by
`error: Child exited with ...` and exit code 1. In both cases, keep the log and run the commands without the sandbox:

```bash
cd "$HOME/tokenring_check/TokenRing"
LOG="$HOME/tokenring_check/logs"
ONE="taskset -c 0 nice -n 19"
TIME=""; [ -x /usr/bin/time ] && TIME="/usr/bin/time -v"
$TIME $ONE lake check --inadvisably-no-sandbox --paranoid > "$LOG/02b_check_paranoid_nosandbox.txt" 2>&1
echo "exit code $?" >> "$LOG/02b_check_paranoid_nosandbox.txt"
$TIME $ONE lake comparator --inadvisably-no-sandbox --paranoid > "$LOG/03b_comparator_paranoid_nosandbox.txt" 2>&1
echo "exit code $?" >> "$LOG/03b_comparator_paranoid_nosandbox.txt"
```

The help text says of `--inadvisably-no-sandbox`: "disable the built-in
sandbox. This can compromise the result fully and is only advised for expert
users." Each such run starts with the line
`WARNING: Sandbox disabled, this run is not trustworthy.` The file names above
keep the logs of these runs apart from the logs of sandboxed runs.

## Duration

On Linux the 27 build commands took 2312 s (`README.md`, section
Measurements). On the same machine, on one core, `lake check --paranoid` took
4:46:53 and `lake comparator --paranoid` took 4:26:28 of wall time
(`linux_check_logs/02_check_paranoid.txt` and `03_comparator_paranoid.txt`).
The runs below, all on an Apple-silicon laptop, were made before the Linux run
to estimate these durations.

- Builds: `README.md`, section Measurements. On Lean 4.28.0 the builds of all
  witness modules took 3100 s, with the 898 s of `StripCup2_10` counted for
  `StripClb10`, which was not built.
- On the reduced copy (10 witness modules with at most 6 sites, 22 s of builds
  on Lean 4.28.0), `lake comparator --inadvisably-no-sandbox --paranoid` took
  50 s and `lake check --inadvisably-no-sandbox --paranoid` took 376 s. The
  difference comes from the core library, which `lake check` exports with the
  project.
- On an earlier copy with `Model` and `N9Counterexample` only (151 s of build
  on Lean 4.28.0), `lake check --inadvisably-no-sandbox --paranoid` took 15
  minutes.

The six checkers together took 2.3 times the build time in the first case
(50 s for 22 s) and 3.5 times in the second (524 s more than on the reduced
copy, for 151 s). These ratios gave an estimate of two to three hours for each of the steps (b)
and (c). The measured times on Linux are larger: 7.4 and 6.9 times the 2312 s
of the builds.

## Stored logs

The directory `linux_check_logs/` holds the four log files of the run of
2026-11-29 and 2026-11-30 (`linux_check_logs/README.md`). They give the wall
time and the peak memory of each build on Lean 4.36.0 (the second table under
Measurements in `README.md`), the axioms of every theorem, and the verdicts of
`lake check` and `lake comparator`. The standard output of the script
(`run_check.out`) is not stored.
