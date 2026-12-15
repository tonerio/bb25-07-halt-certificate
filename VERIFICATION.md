# Verification

This file records what was run on the files of this repository, and what was not.

## Files and machine

The 154 Lean-core-only modules are listed in `SHA256SUMS`: 18 hand-written ones, which are in git,
and 136 generated ones, which are not. The Lean build ran in a copy of this repository with the
generated modules in place. In the copy, all 154 modules agreed with `SHA256SUMS`, and
`BB25Holdout07.lean`, `BB25Holdout07/Bridge.lean`, `BB25Holdout07/DelayFromBlank.lean`,
`scripts/Axioms.lean` and `lean-toolchain` were byte-identical to the files here (compared by
SHA-256). `lakefile.toml` and `lake-manifest.json` differed only in the entry for cryptids: it was
a path dependency on a clean checkout of `b4d84c3`, and the 13 other packages of the manifest came
from a local directory, at the revisions of `lake-manifest.json`, because the build machine had
no network access.

Toolchain: Lean 4.35.0-rc4 (commit `c29b6dd`), Lake 5.0.0, rustc 1.100.0. Machine: x86-64 Linux,
restricted to eight logical CPUs with `taskset`, `LEAN_NUM_THREADS=8`. Times are wall-clock times
unless they say CPU.

## Lean build of this repository

The build of all modules, including the root `BB25Holdout07` and `DelayFromBlank`, completed with
return code 0. The build ran in three steps under the CPU cap.

1. `lake build +BB25Holdout07.SevenSplice +BB25Holdout07.SevenCalBridge +BB25Holdout07.Bridge`
   built the 18 hand-written modules and `Bridge` (3 min 27 s).
2. Each of the 136 generated modules was built by its own `lake build +BB25Holdout07.<Module>`, at
   most six at a time, in the stages of `scripts/build_in_batches.sh`.
3. A plain `lake build` built `BB25Holdout07` and `DelayFromBlank` and printed "Build completed
   successfully (3427 jobs)".

Every one of these commands ended with return code 0. The only warning in any log is the
line-length warning for `BusyBeaver/Defs/WordRun.lean` in cryptids itself; the modules of this
repository gave no warning and no error. Afterwards `lake build --no-build` found nothing left to
build.

The stages were run by a driver script that makes the same calls as `scripts/build_in_batches.sh`,
with up to six jobs at a time instead of four and a log for each module.
`scripts/build_in_batches.sh 4` itself was run once, on the finished tree: it ended with return code
0 after 34 s and compiled nothing.

The times below are from `/usr/bin/time -v` of these commands. The 81 `Tier2_Work_*` modules take
almost all of the time.

| Group | CPU time (user + system) | Longest single job, wall | Peak memory of one job |
| --- | --- | --- | --- |
| hand-written chain and Bridge (18 + 1 modules) | 5 min 13 s | 3 min 27 s | 5.5 GiB |
| Tier 0 (4) | 17 s | 6 s | 0.8 GiB |
| Tier 1 H12 and Int (1 + 4) | 1 min 14 s | 20 s | 2.1 GiB |
| Tier 2 H12 and Common (2) | 28 s | 20 s | 2.1 GiB |
| Tier 2 H15 (27) | 2 min 50 s | 7 s | 1.2 GiB |
| Tier 2 Bound (8) | 5 min 39 s | 47 s | 1.6 GiB |
| Tier 2 Work (81) | 9 h 53 min | 7 min 31 s | 8.8 GiB |
| Tier 2 Int (8) | 1 min 29 s | 22 s | 2.1 GiB |
| SevenFullHaltCert (1) | 4 s | 4 s | 0.9 GiB |
| root and DelayFromBlank (2) | 7 s | 6 s | 1.9 GiB |

## Axioms

`lake env lean scripts/Axioms.lean` prints

    'BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.is_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice.delay_from_blank' depends on axioms: [propext,
     Classical.choice,
     Quot.sound]

## Independent replay of both theorems

The Lean 4.35.0-rc4 distribution includes `lean4export` 3.1.0 as `leanexport` and the independent
Rust type checker `nanoda_bin` 0.4.19. The export selected `is_halt` and
`Splice.delay_from_blank` together with their transitive dependencies. Both occur as theorems
with proof terms. The only axiom declarations in the export were `propext`, `Classical.choice`
and `Quot.sound`. The checker was configured to reject any other axiom.

The export took 6 min 35.40 s and peaked at 11,314,696 KiB RSS (exit 0). The resulting file
was 3,628,458,382 bytes with SHA-256
`acb067eb333c18994e4a3550d9de91b0fa491cf1feda95ed3a96fcf8310dd381`.

On eight threads, `nanoda_bin` took 57 min 46.33 s and peaked at 21,131,804 KiB RSS
(exit 0). It printed both theorem statements and the three axioms, then reported
`Checked 947406 declarations with no errors`. This count covers the two roots and their
shared dependencies in one export. It agrees with a separate count of the declarations
in the file, including the constructors and recursors of inductive types.

To repeat the check after building, run these commands from the repository root.

```bash
ns=BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA
lake env leanexport BB25Holdout07 BB25Holdout07.DelayFromBlank -- \
  "$ns.is_halt" "$ns.Splice.delay_from_blank" > both.ndjson
cat > nanoda.json <<EOF_CONFIG
{
  "export_file_path": "both.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 8,
  "print_success_message": true,
  "pp_declars": ["$ns.is_halt", "$ns.Splice.delay_from_blank"],
  "pp_to_stdout": true,
  "pp_options": {"proofs": false}
}
EOF_CONFIG
"$(lean --print-prefix)/bin/nanoda_bin" nanoda.json
```

| Executable | SHA-256 on x86-64 Linux |
| --- | --- |
| `leanexport` | `c7c33370e238b31a7eb763c9c3f42f17677112d2c3e443a9155432480d791375` |
| `nanoda_bin` | `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` |
| `leanchecker` | `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6` |

## C++ kernel replay of the hand-written modules

`lake env leanchecker -v` replayed the 18 hand-written core modules, `Bridge`,
`DelayFromBlank` and the root against their compiled imports. The log listed all 21 targets.
With `LEAN_NUM_THREADS=4` this took 2 min 10.29 s and peaked at 10,121,084 KiB RSS (exit 0).
The generated modules were available as imports. This check did not replay them.

In this version, `leanchecker` treats a module name as a prefix unless given `--fresh`. The bare
name `BB25Holdout07` would select every shard. To select just the root alongside the other 20
targets, the run used the name `ReplayRoot` for hard links to all three parts of the root
`.olean`. The declarations and import names stayed unchanged. To repeat the selection in Bash
after building, run the following from the repository root.

```bash
(
  set -eu
  lib=.lake/build/lib/lean
  aliasdir=$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")
  trap 'rm -f "$aliasdir"/ReplayRoot.olean{,.server,.private} && rmdir "$aliasdir"' EXIT
  for part in .olean .olean.server .olean.private; do
    ln "$lib/BB25Holdout07$part" "$aliasdir/ReplayRoot$part"
  done
  mods=()
  for file in BB25Holdout07/*.lean; do
    case "$file" in
      BB25Holdout07/Tier*|BB25Holdout07/SevenFullHaltCert.lean) continue ;;
    esac
    name=${file%.lean}
    mods+=("${name//\//.}")
  done
  test "${#mods[@]}" -eq 20
  LEAN_NUM_THREADS=4 LEAN_PATH="$aliasdir" lake env leanchecker -v "${mods[@]}" ReplayRoot
)
```

## Generator

- `cargo test --offline` runs 26 tests, all passing, and `cargo build --release --offline` gives no
  warnings.
- The generator runs in 40 s and uses 10.1 GiB of memory. Two runs write the same bytes, and the
  136 files agree with the hashes in `SHA256SUMS`.
- The bodies and the import lists of the 136 generated modules are identical to the output of the
  generator that wrote the modules of the comparator run below, except that 235 `private`
  modifiers on definitions of hit trees are removed and that the doc comment of
  `bb25_07_blank_halts` in `SevenFullHaltCert` has other wording.

## Comparator run on the integration in cryptids

Before this repository existed, the same modules were checked inside a cryptids checkout at
`b4d84c3`, as `BusyBeaver.BB25.Halt.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.*` with a wrapper that
imports them. `lake comparator` on `BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.is_halt` ended
with return code 0 and "Your solution is okay!" in 7 h 47 min 36 s of wall time, sandbox disabled
locally, Lean 4.35.0-rc4. The kernel replay by `leanchecker --from-export`, which runs in a single
thread, took about 27,436 s of that and the peak memory was about 15 GiB.

That tree is not the tree of this repository. The module names differ (`BusyBeaver.BB25.Halt.`
against `BB25Holdout07.`), and so do the bytes of the files, hence their hashes: the headers, the
comments and docstrings, the proofs of `T_dvd` in `CalendarScan` and of `Suitable.dvd` in
`SevenScalarSoundness` (they were rewritten to avoid two warnings). `DelayFromBlank.lean` was
not part of that run. The comparator has not been run on the files of this repository.

## Not run

- `lake comparator` on this repository.
- `lake exe cache get` and the fetch of cryptids and its dependencies from GitHub. The build used
  local copies of the same revisions.
- The default targets of cryptids (`Cryptids`, `Challenge`) and the CI of cryptids.
- A build on a second machine.
- The total number of steps, about 5.34 × 10^97,760,753,406, comes from a separate integer-interval
  computation. It is not part of the Lean proof and was not rechecked here.
