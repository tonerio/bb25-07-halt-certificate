# BB(2,5) holdout #07 halts

A Lean 4 proof that the 2-state, 5-symbol Turing machine

    1RB---3RA2LA2RB_2LB3LA4LB4RA0RA

(holdout #07 of the 37 BB(2,5) holdouts in [`BB2x5_Rocq_holdouts_37.txt`](https://wiki.bbchallenge.org/wiki/Holdouts_lists#BB(2,5)); see the [`bbchallenge` `BB(2,5)` holdout list](https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts), where `legionmammal978`'s interleaved counter analysis noted that it was "expected to halt in exp(exp(O(n))) steps") halts from the blank tape.
The statement uses the definitions of [google-deepmind/cryptids](https://github.com/google-deepmind/cryptids)
at commit [`b4d84c3`](https://github.com/google-deepmind/cryptids/tree/b4d84c3c5a9561a5b5eaac611262014a367e8446) (see [`BusyBeaver/BB25/README.md`](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB25/README.md)):

    theorem BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.is_halt : IsHalt target

`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`. `is_halt` is only about
halting: the last return that the proof follows is number 162,377,096,645 (a count of returns, not
of steps), after which the machine halts on the undefined transition of state A on symbol 1.
`Splice.delay_from_blank` (in `BB25Holdout07/DelayFromBlank.lean`) proves in the kernel that at least
`2^324754193317 + 1948525161073` steps come before the halt. This proved lower bound alone, about
1.19 × 10^97,760,753,406, places the machine second in the [`bbchallenge` table of top `BB(2,5)` halters](https://wiki.bbchallenge.org/wiki/BB(2,5)#Top_Halters)
(as of 30 December 2026); the total of about 5.34 × 10^97,760,753,406 steps (97,760,753,407 decimal
digits) comes from a separate integer-interval computation that the Lean kernel did not check and
that `is_halt` does not use.

The certificate is large. The 136 generated modules take 1.38 GB and are not in the git history.
They are the release asset `bb25-07-generated-shards.tar.zst`, and the generator writes them again
in under a minute. A full `lake build` takes about 10 CPU hours (about 1 h 45 min of wall time with
eight logical CPUs and at most six large modules at a time), and one module needs up to 8.8 GiB of
memory.

The independent Rust checker `nanoda_bin` 0.4.19 checked `is_halt`, `Splice.delay_from_blank`
and everything they depend on from this standalone build: 947,406 declarations in 57 min 46.33 s on eight threads,
allowing only `propext`, `Classical.choice` and `Quot.sound`. Export took another 6 min 35.40 s.
Lean’s C++ kernel also replayed the 21 hand-written modules against their compiled imports
in 2 min 10.29 s with `leanchecker`. See [VERIFICATION.md](VERIFICATION.md) for the commands,
memory use and scope of each check.

## Related verification

- [`amcknight/bb2x5-holdouts`](https://github.com/amcknight/bb2x5-holdouts/tree/69e6a2498a9a649e56ab9b85bab4a53e9cc45abb) (29-30 December 2026): a second derivation, made without knowledge of this proof. An accelerated simulation from the blank tape reaches the last return, and a Rocq proof shows that the machine halts from there. The tape agrees with the last bank in `data/exceptions.txt` (the simulation itself is not machine-checked).
- [`ccz181078/busycoq@871eee9767`](https://github.com/ccz181078/busycoq/commit/871eee976768a0cb11ea0550c73878b5947c45eb) (30 December 2026): a Coq 8.20.1 proof from the blank tape by `mxdys` (`verify/BB25TrinaryFast.v`), based on the counter analyses here and in `amcknight`'s repository, using native computation (`Uint63` and `native_check_eq`). It reduces the certified `BB(2,5)` holdout list in `verify/Enumerate25Holdouts.v` from 35 to 34 (`bb25_from_34_holdouts`).

An earlier focused `lake comparator` run for `is_halt` passed in 7 h 47 min 36 s with Lean
4.35.0-rc4 and the sandbox disabled locally. Its single-threaded C++ replay used an earlier
layout inside cryptids at `b4d84c3`. The standalone package has different module names, headers,
comments and two revised proofs, and adds `DelayFromBlank`. The comparator has not been run on
the standalone package.

## How the proof works

The proof uses a zipper model of the machine (`SevenSpliceSpec`): a configuration is a mode, which
gives the state and the direction of the head, and two stacks of tape symbols. `Bridge` shows that
one step of the model is one `BusyBeaver.step` of the transition table `target_tm`, which is
`target`, so a halting run of the model from the blank configuration gives `IsHalt target`.

From the blank tape the machine keeps returning to tapes of one common form. The proof numbers
these returns; a return is called a cut. Almost all cuts follow one rule. The exceptions are 96
events, listed in `data/exceptions.txt` with the bank before and after each; the first is at cut
401 and the last at cut 162,377,096,645. For each of the events 0 to 94, a wall (`SevenWalls95`)
relates the bank before the event to the bank after it. Between the bank after an event and the
bank before the next one lies a regular interval; the 95 regular intervals contain
162,377,096,149 cuts in all. From the last event the machine scans left, makes 35 more steps and
reaches the undefined transition (`SevenTerminalHalt`). `SevenBoot401` reaches event 0 from the
blank tape, and `SevenSplice` joins the boot, the walls, the regular intervals and the last event
into `Halts sevenTM blankCfg`.

The Rust generator replays the regular intervals and writes the data that the Lean kernel then
checks with `decide +kernel`. The checkers and their soundness proofs are hand-written. In Tier 0
(intervals 0 to 28) the first 64 columns of the bank are stepped one cut at a time. For the longer
intervals, modular arithmetic skips the scans that cannot reach the deeper columns: Tier 1
(intervals 29 to 53) uses a calendar of depth 12, and Tier 2 (intervals 54 to 94) uses a calendar
of depth 21 and splits the work into 81 shards.

The theorem statements use the `cryptids` definitions (`load_rle_machine%`, `toBB`, `BusyBeaver.step`,
`multiStep`, `init`, `IsHalt`); `Splice.delay_from_blank` also uses `pastSweep`, defined in
`BB25Holdout07/DelayFromBlank.lean`. Both `is_halt` (`BB25Holdout07.lean`) and `Splice.delay_from_blank`
prove inside the Lean kernel that `target`, the machine loaded from the RLE string, equals `target_tm`,
so the table in `Bridge.lean` need not be trusted, although a comment there still marks that block
as trusted.

Terms used in the modules:

- Cut: the number of returns so far. Event: a return that does not follow the common rule. Wall:
  the argument that relates the banks before and after an event. Regular interval: the cuts
  between two consecutive events.
- Row, bank: a row `(gaps, trit)` is a number of gap markers followed by a ternary digit. A bank
  is a list of rows and stands for the tape; `Bank.ofRows` turns it into columns.
- Column: a distance `far` and a weight `w`, a residue modulo `3^378`. `Op.mk c f e` is the affine
  map `w ↦ c + f * w` on a weight that also changes the distance by `e`.
- Calendar: operators on columns that describe a whole window of cuts at once. A calendar of depth
  `k` describes a window of `2 * 3^k` cuts.
- Lifts: `Lifts before after` says that, for every valid tail, the machine reaches the tape of
  the bank `after` with some valid tail, starting from the tape of the bank `before`.

## Layout

| Path | Contents |
| --- | --- |
| `BB25Holdout07.lean` | `target` and `is_halt` |
| `BB25Holdout07/Bridge.lean` | `target_tm` and `isHalt_of_halts`: from the halting run of the zipper model to `IsHalt target_tm` |
| `BB25Holdout07/DelayFromBlank.lean` | `delay_from_blank`, the step lower bound; `is_halt` does not use it |
| `BB25Holdout07/` (18 modules, listed below) | hand-written, Lean core only: the zipper model, the counter calculus, the checkers and their soundness |
| `BB25Holdout07/Tier*.lean`, `SevenFullHaltCert.lean` | 136 generated modules, Lean core only; not in git |
| `generator/` | the Rust program that writes the generated modules, with its own `README.md` |
| `data/exceptions.txt` | the 96 events, the input of the generator |
| `SHA256SUMS` | hashes of the 154 Lean-core-only modules: 18 hand-written and 136 generated |
| `scripts/Axioms.lean` | prints the axioms of `is_halt` and `delay_from_blank` |
| `scripts/build_in_batches.sh` | `lake build` in stages, with a bound on the large modules built at once |
| `VERIFICATION.md` | what was checked, on which files |

The 18 hand-written modules are `BankArithmetic`, `CalendarColumn`, `CalendarScan`, `ScanRules`,
`ScanSound`, `SevenBasis`, `SevenBoot401`, `SevenCalBridge`, `SevenCalExec`, `SevenCalPrimitives`,
`SevenCalTheory`, `SevenEvents`, `SevenScalarSoundness`, `SevenSplice`, `SevenSpliceSpec`,
`SevenTerminalHalt`, `SevenWalls95` and `WallLogic`.

## Checking

First get the generated modules, either from the release asset `bb25-07-generated-shards.tar.zst`
(267,400,769 bytes, SHA-256 `961848af6660beff2255b30a0aaab73eea3f6b50433fb43e73538cd71f44c4f4`;
it holds the 154 modules of `SHA256SUMS` with their paths)

    curl -fLO https://github.com/tonerio/bb25-07-halt-certificate/releases/download/v1.0.0/bb25-07-generated-shards.tar.zst
    tar --zstd -xf bb25-07-generated-shards.tar.zst

or from the generator

    cargo test --offline --manifest-path generator/Cargo.toml
    cargo run --offline --release --manifest-path generator/Cargo.toml -- \
      --exceptions data/exceptions.txt --out-dir BB25Holdout07

Then check the hashes, compile the shared hand-written chain first, and build the generated modules
in stages:

    sha256sum -c SHA256SUMS
    lake exe cache get
    lake build +BB25Holdout07.SevenSplice +BB25Holdout07.SevenCalBridge +BB25Holdout07.Bridge
    ./scripts/build_in_batches.sh 4
    lake env lean scripts/Axioms.lean

`lake exe cache get` fetches the prebuilt Mathlib that cryptids uses; without it Lake compiles
Mathlib too. The build of the modules of this repository takes about 10 CPU hours. Each of the 81
`Tier2_Work_*` modules needs up to 8.8 GiB of memory, so four concurrent jobs can need about
35 GiB of memory (pass a smaller number to `scripts/build_in_batches.sh` on a smaller machine).
Building the shared hand-written modules first avoids concurrent Lake builds racing on unbuilt
dependencies, and `scripts/build_in_batches.sh` ends with a plain `lake build` that compiles both
the root `BB25Holdout07` and `DelayFromBlank`. The Lean toolchain is `leanprover/lean4:v4.35.0-rc4`.

## Relation to cryptids

`lakefile.toml` requires cryptids at `b4d84c3`. All declarations are in the namespace
`BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA`, as in cryptids. The comparator run above used the
same modules as `BusyBeaver.BB25.Halt.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.*` in a cryptids checkout;
`--module-prefix` of the generator writes the generated modules under another prefix. The proof does not fit the CI of cryptids, where the job that runs the comparator is limited to
90 minutes ([`.github/workflows/busy_beaver_ci.yml`](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/.github/workflows/busy_beaver_ci.yml)).

## License

Apache 2.0, see `LICENSE`.
