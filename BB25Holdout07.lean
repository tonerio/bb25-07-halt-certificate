/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BB25Holdout07.Bridge
import BB25Holdout07.SevenFullHaltCert

/-!
# Busy Beaver Machine `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` — `IsHalt`

`machine` and `target` are loaded from the RLE string as for the other machines of cryptids. The
halting run of the Lean-core-only zipper model is certified by the modules `BB25Holdout07.*`;
`Bridge.lean` transfers it step for step to `target_tm`, which is `target`.
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB---3RA2LA2RB_2LB3LA4LB4RA0RA"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-- `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` halts from the blank tape. -/
theorem is_halt : IsHalt target :=
  target_eq_target_tm ▸ Splice.isHalt_of_halts
    (Splice.Seven.bb25_07_blank_halts)

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA
