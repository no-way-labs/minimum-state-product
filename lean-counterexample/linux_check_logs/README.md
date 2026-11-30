# Logs of the Linux check of TokenRing

These files are the output of the script of `../CHECK_ON_LINUX.md`, started on
2026-11-29 and ended on 2026-11-30, with Lean 4.36.0 on one core of an x86-64 machine with 16 GB of
memory under Linux.

| File | Content |
|---|---|
| `00_versions.txt` | Date, `uname -a`, number of cores, `MemTotal`, the toolchain file, `lean --version`, `lake --version`, the versions of `bwrap` and `git`, and the list of the programs in the `bin` directory of the toolchain. |
| `01_build.txt` | The output of 27 commands: `lake build TokenRing.<Module>` for each of the 26 modules, one at a time, and then `lake build`. Each block starts with a line `=== <command>`, holds the output of Lake, the `#print axioms` lines of the module, the report of GNU `time` (wall time, maximum resident set size) and ends with a line `exit code N`. |
| `02_check_paranoid.txt` | The output of `lake check --paranoid`, the report of GNU `time` and a line `exit code N`. |
| `03_comparator_paranoid.txt` | The output of `lake comparator --paranoid`, the report of GNU `time` and a line `exit code N`. |

The file `01_build.txt` holds 27 lines `exit code 0` and 200 lines
`depends on axioms`, each of which names `[propext, Quot.sound]`. The sources
contain 77 `#print axioms` commands. The log has more lines than that because
Lake prints the stored output of the imported modules again in the builds of
`TokenRing.UpperBounds`, `TokenRing.UpperBoundsClb` and the root module.

The files `02_check_paranoid.txt` and `03_comparator_paranoid.txt` end with
`exit code 0`. In each, six checkers print a line that ends with
`accepts the solution`: the Lean kernel in its paranoid and in its default
configuration, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. Each file
holds 77 lines `depends on axioms`, each of which names
`[propext, Quot.sound]`.

The file `02_check_paranoid.txt` reports 4:46:53 of wall time. `lean4lean`
checked 64128 declarations, and `con-leche` and `con-ron` accepted 64126
each. The file holds the line
`Uses axioms: propext, Classical.choice, Quot.sound`, which concerns the
whole export with Lean's core library, and the line
`Skipped exported but unpermitted axioms ["sorryAx"]` of `nanoda`.
`../README.md` (section Challenge and comparator) explains both lines.

The file `03_comparator_paranoid.txt` reports 4:26:28 of wall time and holds
the line `Your solution is okay!`. `lean4lean` checked 7055 declarations, and
`con-leche` and `con-ron` accepted 7054 each. Its 23 warnings
`declaration uses sorry` come from `TokenRing/Challenge.lean`, which states
the 23 theorems of `comparator.json` without proofs.

The last line of `00_versions.txt` is the date at the end of the script.

The only alteration of the files is that the host name of the machine in the
`uname -a` line of `00_versions.txt` is replaced by `HOST`. The files contain
no user name and no home path; a path under the home directory would be
written with `$HOME`.
