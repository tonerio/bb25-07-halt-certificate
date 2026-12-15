/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenBoot401

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenTerminalHalt`

The last event. `terminal_event95_halts` shows that the machine halts from `configOfRows event95_pre
tail` for every `Core` tail: `terminal_scan` runs the last scan, `terminal_collision35` the final 35
steps, which end in a configuration with no transition (`step _ = none`). `rows_core` and
`rows_append` are bookkeeping for `openRows`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
open Counter S Op

theorem rows_core (xs : BankRows) (ok : validRows xs = true) {p} (hp : Core p) :
    Core (openRows xs 0 p) := by
  induction xs with
  | nil => exact hp
  | cons c xs ih =>
    rcases c with ⟨g,x⟩
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact gaps_core _ (Core.push ⟨x,ok.1⟩ (ih ok.2))

theorem rows_append (xs ys : BankRows) (p : W) :
    openRows (xs++ys) 0 p = openRows xs 0 (openRows ys 0 p) := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp only [List.cons_append,openRows,ih]

def hidden95 : BankRows := event95_pre.drop 69

theorem event95_view : event95_pre = cut162377096645 ++ hidden95 := by decide +kernel

def scanCounts : Rows → Nat × Nat
  | [] => (0,0)
  | (_,y)::l =>
    let n := scanCounts l
    if y == 0 then (n.1+1,n.2) else if y == 2 then (n.1,n.2+1) else n

theorem terminal_counts : scanCounts (carried162377096645.take 61) = (26,35) ∧
    carried162377096645.drop 61 = fuseCode := by decide +kernel

theorem terminal_scan {p} (hp : Core p) : ∃ q r c,
    Path (39+c+1948525160999) (configOfRows event95_pre p)
      (back (z::t::t::t::t::t::z::z::q) r) := by
  unfold configOfRows
  rw [event95_view,rows_append]
  have h := rows_core hidden95 (by decide +kernel) hp
  obtain ⟨q,c,_,a⟩ := carryRows_ok _ 1 cut_valid h
  rw [cut_carry] at a
  obtain ⟨r,g⟩ := scan_fuse _ _ cut_fuse q (tape [.carry] echo)
  exact ⟨q,r,c,(intro_path a).trans g⟩

theorem terminal_collision35 (q r) :
    Path 35 (back (z::t::t::t::t::t::z::z::q) r) (eval (next (danger q r))) ∧
    step (eval (next (danger q r))) = none := by
  obtain ⟨a,_,b,e⟩ := fuse_risk q r
  exact ⟨a.trans b,e⟩

theorem terminal_event95_halts {tail : W} (hp : Core tail) :
    Halts sevenTM (configOfRows event95_pre tail) := by
  obtain ⟨q,r,c,a⟩ := terminal_scan hp
  obtain ⟨b,e⟩ := terminal_collision35 q r
  exact ⟨_,(a.trans b).reaches,e⟩
end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
