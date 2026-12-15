/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenEvents
public import BB25Holdout07.SevenBasis

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenBoot401`

The start of the run. `blank_to_event0_pre` shows that the machine reaches `configOfRows event0_pre
initTail` from the blank configuration, where `initTail_ok` says that `initTail` is a `Core` tail.
`bootReceipt` is the finite check behind it: a `jump` from the `seed400_*` data of `SevenBasis` that
costs `bootCost` steps. The file also has the transitivity lemmas `stepStar.trans`, `Halts.before`
and `Lifts.trans`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
open S Counter

theorem stepStar.trans {tm x y z} (h : stepStar tm x y) (g : stepStar tm y z) : stepStar tm x z := by
  induction h with
  | refl => exact g
  | more e _ ih => exact .more e (ih g)

theorem Counter.Path.reaches {n x y} (h : Counter.Path n x y) : Reaches x y := by
  induction h with
  | refl => exact .refl _
  | go e _ ih => exact .more e ih

theorem Halts.before {tm x y} (h : Halts tm y) (g : stepStar tm x y) : Halts tm x := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,g.trans a,b⟩

theorem Lifts.trans {x y z} (a : Lifts x y) (b : Lifts y z) : Lifts x z := by
  intro p hp
  obtain ⟨q,hq,g⟩ := a p hp
  obtain ⟨r,hr,h⟩ := b q hq
  exact ⟨r,hr,g.trans h⟩

def initTail : W := [t,f,z,t,z,f,z,t,t,t,t,z,
  t,t,t,t,t,z,z,t,z,t,z,t,
  t,z,z,t,f,t,z,z,t,f,f,t,
  f,t,z,f,t,f,f,f,f,f,z,z,
  t,f,z,z,t,f,t,z,z,t,f,z,
  z,z,z,z,f,f,z,f,z,t,t,f,
  f,t,f,z,t,t,z,t,f,f,t,f,
  z,t,f,f,f,t,f,z,f,z,z,f,
  z,t,z,t,z,t,z,f,t,t,z,z,
  t,f,z,t,f,t,f,t,f,z,t,t,
  f,f,t,z,t,f,f,z,f,z,z,t,
  f,z,f,f,f,f,t,z,z,f,f,z,
  z,t,f,z,f,t,t,f,z,u]
theorem initTail_ok : Core initTail := stemCheck_ok (by decide +kernel)
def bootCost : Nat := 53371555851654316139970104047904414240061101858582766209369982702748949604568174721014355991484869672660745024326617068692254497758935548017910400022258868886804833490578974716530577242140824381414939076156101022938722018217627638911832426438

theorem bootReceipt : jump (openRows seed400_rows 0 seed400_tail) =
    some (openRows event0_pre 0 initTail,bootCost) := by
  have h : costTest (jump (openRows seed400_rows 0 seed400_tail)) bootCost = true := by decide +kernel
  obtain ⟨q,hq⟩ := costTest_ok h
  have e : (match jump (openRows seed400_rows 0 seed400_tail) with
    | none => false
    | some (w,_) => sameW w (openRows event0_pre 0 initTail)) = true := by decide +kernel
  rw [hq] at e
  exact hq.trans (congrArg (fun w => some (w,bootCost)) (sameW_ok e))

theorem blank_to_event0_pre : Reaches blankCfg (configOfRows event0_pre initTail) := by
  obtain ⟨_,h,_⟩ := seed400_reach
  exact h.reaches.trans (jump_path bootReceipt).2.reaches
end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
