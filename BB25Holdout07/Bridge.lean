/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BB25Holdout07.SevenSpliceSpec

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — halting bridge (`Bridge`)

Transfers halting of the Lean-core-only zipper model `Splice.Seven.sevenTM` (`SevenSpliceSpec.lean`)
to the transition table `target_tm`. `commute` shows that one zipper step is exactly one
`BusyBeaver.step target_tm` under the tape encoding `embed`, `embed_blank` identifies the zipper's
blank configuration with `init []`, and `isHalt_of_halts` turns a halting zipper run from blank into
`IsHalt target_tm`.

`target_tm` is the transition table of `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` written out for
`BusyBeaver.Machine`. `BB25Holdout07.lean` shows that it is the machine `target` that cryptids loads
from the RLE string.
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

/-- Transition function for `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 0, 2 => some (some 0, Stmt.write 3 Dir.right)
  | 0, 3 => some (some 0, Stmt.write 2 Dir.left)
  | 0, 4 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 0 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 3 Dir.left)
  | 1, 2 => some (some 1, Stmt.write 4 Dir.left)
  | 1, 3 => some (some 0, Stmt.write 4 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

namespace Splice

/-- Tape symbol of a zipper letter. -/
def sym : Seven.S → Fin 5
  | .z => 0
  | .u => 1
  | .d => 2
  | .t => 3
  | .f => 4

/-- A nearest-first zipper stack as a blank-padded half tape. -/
def enc (w : Seven.W) : ListBlank (Fin 5) := (w.map sym) +> default

/-- The machine configuration represented by a zipper configuration. -/
def embed : Seven.C → Cfg (Fin 5) (Fin 2)
  | ⟨.ar, l, r⟩ => Cfg.headRight 0 (enc l) (enc r)
  | ⟨.br, l, r⟩ => Cfg.headRight 1 (enc l) (enc r)
  | ⟨.al, l, r⟩ => Cfg.headLeft 0 (enc l) (enc r)
  | ⟨.bl, l, r⟩ => Cfg.headLeft 1 (enc l) (enc r)

theorem embed_blank : embed Seven.blankCfg = init [] := rfl

/-- One zipper step is one machine step. -/
theorem commute (c : Seven.C) :
    BusyBeaver.step target_tm (embed c) = (Seven.sevenTM c).map embed := by
  rcases c with ⟨m, l, r⟩
  cases m with
  | ar | br =>
    cases r with
    | nil => rfl
    | cons x xs =>
      simp only [embed, Cfg.headRight, enc, List.map_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]
      cases x <;> rfl
  | al | bl =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [embed, Cfg.headLeft, enc, List.map_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]
      cases x <;> rfl

/-- Zipper runs are machine runs. -/
theorem reaches {x y : Seven.C} (h : Seven.Reaches x y) :
    ReachesStar target_tm (embed x) (embed y) := by
  induction h with
  | refl => exact ReachesStar.refl _ _
  | more e _ ih => exact ReachesStar.head (by rw [commute, e]; rfl) ih

/-- A halting zipper run from blank is a halting run of `target_tm` from `init []`. -/
theorem isHalt_of_halts (h : Seven.Halts Seven.sevenTM Seven.blankCfg) : IsHalt target_tm := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨embed y, embed_blank ▸ reaches hy, ?_⟩
  rw [commute, hn]
  rfl

end Splice

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA
