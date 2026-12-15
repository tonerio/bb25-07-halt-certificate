# Generator

This Rust program writes the 136 generated Lean modules of the halting certificate for the
BB(2,5) holdout `#07` (`1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`). It uses no crates. It was built and
tested with Rust 1.100.

## Regenerating the certificate

From the repository root, run

```sh
cargo test --offline --manifest-path generator/Cargo.toml
cargo run --offline --release --manifest-path generator/Cargo.toml -- \
  --exceptions data/exceptions.txt --out-dir BB25Holdout07
sha256sum -c SHA256SUMS
```

The generator checks 95 intervals and writes 136 Lean files. The generated files alone occupy
about 1.38 GB. The program runs in about 40 seconds and uses about 10 GiB of memory. Its output
is deterministic: two runs write the same bytes, and these are the bytes listed in `SHA256SUMS`.

The Rust checks are useful for reproducing the data. The Lean proof checks the data
independently.

## Input

`data/exceptions.txt` has one line for each of the 96 events:

    @ <cut> <bank before> <bank after>

A bank is a length `n` followed by `n` pairs `<gaps> <trit>`. The cut of the first event is 401
and the cut of the last is 162,377,096,645. Between two consecutive events the generator replays
the regular cuts, 162,377,096,149 in all.

## Options

    --exceptions <file>       the event file (required)
    --out-dir <dir>           directory for the Lean modules (required)
    --summary-json <file>     also write a JSON summary of the run
    --only-work <g>           write only the work shard Tier2_Work_<g> (g from 0 to 80),
                              with the modules it imports and the Tier2_Bound modules
    --module-prefix <name>    module prefix of the generated files (default BB25Holdout07)

The generated files import the hand-written modules under the same prefix, so the hand-written
files must be moved and renamed to match when the prefix is changed.

## Source files

| File | Contents |
| --- | --- |
| `src/main.rs` | command line, the three tiers, the checks that precede the output |
| `src/cal.rs` | banks, operators, scans and the calendar of hits |
| `src/bigint.rs` | the natural-number arithmetic used by the calendar |
| `src/emit.rs` | the Lean text of each kind of generated module |
| `src/module.rs` | headers, imports and module docstrings |
