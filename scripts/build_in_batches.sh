#!/bin/bash
# Build the modules in stages, with at most JOBS large modules compiling at the same time.
#
# `lake build` compiles independent modules in parallel, and each of the 81 Tier2_Work modules
# needs up to 9 GiB of memory. This script builds the same modules a few at a time and ends with
# a plain `lake build`, which then compiles only the root and DelayFromBlank.
#
# usage: scripts/build_in_batches.sh [JOBS]     (default 4)
set -euo pipefail
cd "$(dirname "$0")/.."
JOBS=${1:-4}

batch() {
  printf '%s\n' "$@" | xargs -P "$JOBS" -I{} lake build +BB25Holdout07.{}
}

batch Tier1_H12 Tier2_H12 Tier0_Scalar0 Tier0_Scalar1 Tier0_Scalar2 Tier0_Scalar3
batch Tier1_Int0 Tier1_Int1 Tier1_Int2 Tier1_Int3 Tier2_Common
batch $(printf 'Tier2_H15_%02d ' $(seq 0 26)) $(printf 'Tier2_Bound%d ' $(seq 0 7))
batch $(printf 'Tier2_Work_%02d ' $(seq 0 80))
batch $(printf 'Tier2_Int%d ' $(seq 0 7))
lake build +BB25Holdout07.SevenFullHaltCert
lake build
