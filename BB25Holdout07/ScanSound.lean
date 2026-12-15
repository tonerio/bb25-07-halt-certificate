/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.ScanRules

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `ScanSound`

Soundness of `scanCols`. `scan_sound` shows that a successful scan of the columns of a valid bank
exits as described by `ExitRows`; `digit_of_cong`, `sub_weight` and `spent_next` are its steps.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.Calendar
open Counter

theorem digit_of_cong {x d z m} {xs : BankRows} (hd : 0 < d) (hx : x < 3)
    (hz : Cong (3*d*m) z (d*(3*value xs+x*size xs)))
    (hm : 3*d*m ∣ MOD3) (y : Nat) (hy : y < 3)
    (e : z%(3*d) = (y*(col d xs).w)%(3*d)) : x=y := by
  have zw := hz.weaken (Nat.dvd_mul_right _ _)
  have wc : Cong (3*d) (col d xs).w (d*size xs) :=
    Cong.reduce (Nat.dvd_trans (Nat.dvd_mul_right _ _) hm) _
  have a : Cong (3*d) (d*(x*size xs)) z := by
    apply Cong.trans _ zw.symm
    rw [show d*(3*value xs+x*size xs) = d*(x*size xs)+3*d*value xs by grind only]
    exact (Cong.bump _ _).symm
  have b := a.trans ((show Cong (3*d) z (y*(col d xs).w) from e).trans (wc.times y))
  rw [Nat.mul_comm 3 d,Nat.mul_left_comm y] at b
  exact col_digit xs hx hy (b.factor hd)

theorem sub_weight {m} (hm : m ∣ MOD3) (a d : Nat) (xs) :
    Cong m (((a+2*(MOD3-(col d xs).w))%MOD3) + 2*(d*size xs)) a := by
  have hw : (col d xs).w < MOD3 := Nat.mod_lt _ MOD3_pos
  have e : Cong m (col d xs).w (d*size xs) := Cong.reduce hm _
  refine ((Cong.reduce hm _).add (e.symm.times 2)).trans ?_
  rw [show a+2*(MOD3-(col d xs).w)+2*(col d xs).w = a+MOD3*2 by omega]
  exact (Cong.bump a 2 (m:=MOD3)).weaken hm

theorem spent_next {xs d z a b ys}
    (e : scanCols d (far xs) 1 z a (cols d xs) = some (b,ys)) :
    ∃ q, q ≠ [] ∧ xs = frontG 1 q := by
  cases xs with
  | nil => contradiction
  | cons y xs =>
    rcases y with ⟨g,x⟩
    cases g with
    | zero =>
      have h : far ((0,x)::xs) < (col d xs).far+1 := by simp [far,col]
      rw [cols,scanCols,ite_eq_left h] at e; split at e <;> contradiction
    | succ g => exact ⟨(g,x)::xs,by simp,by simp [frontG,Nat.add_comm]⟩

theorem scan_sound (k : Nat) (xs : BankRows) (len : xs.length=k) (d debt z a n : Nat)
    {b ys p} (hp : Core p) (v : validRows xs = true)
    (hd : 0 < d) (hm : d*modRows xs ∣ MOD3) (hh : 3*3^72 ≤ d*modRows xs)
    (hz : Cong (d*modRows xs) z (d*value xs))
    (e : scanCols d (far xs+debt) debt z a (cols d xs) = some (b,ys)) :
    ExitRows xs d a b n ys p := by
  induction k generalizing xs d debt z a n b ys with
  | zero => have : xs = [] := List.eq_nil_of_length_eq_zero len; subst xs; contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons y xs =>
      rcases y with ⟨g,x⟩
      have lk : xs.length=k := Nat.succ.inj len
      obtain ⟨hx,vx⟩ := valid_cons v
      rw [mod_cons] at hm hh hz
      rw [value] at hz
      rw [cols,scanCols] at e
      split at e
      · contradiction
      next small =>
        have ne : xs ≠ [] := by
          intro ex; subst xs
          simp only [modRows,List.length_nil,Nat.pow_zero,Nat.mul_one] at hh
          omega
        split at e
        · contradiction
        next =>
          rw [strictNat_eq,strictNat_eq] at e
          have pick := digit_of_cong hd hx hz hm
          have hd' : 0 < 3*d := by omega
          split at e
          next a₁ =>
            have ex := pick 1 (by decide) (by rw [Nat.one_mul]; exact eq_of_beq a₁)
            subst x; cases e
            exact stop_exit ne vx _ _ _ _ hp
          next =>
            split at e
            next a₀ =>
              have ex := pick 0 (by decide) (by rw [Nat.zero_mul,Nat.zero_mod]; exact eq_of_beq a₀)
              subst x
              rw [strictNat_eq] at e
              obtain ⟨⟨r,cs⟩,ec,eq⟩ := Option.map_eq_some_iff.mp e
              cases eq
              have hz' : Cong (3*d*modRows xs) z (3*d*value xs) := by
                apply hz.trans; exact Cong.ofEq (by grind only)
              have h := ih xs lk (3*d) 0 z _ (stretch g n/3) vx hd' hm hh hz' ec
              exact pass_exit ((Cong.reduce hm _).trans ((Cong.refl a).add
                ((Cong.reduce hm _).times 4))) h
            next =>
              split at e
              next a₂ =>
                obtain ⟨ey,edge⟩ := Bool.and_eq_true_iff.mp a₂
                have ex := pick 2 (by decide) (eq_of_beq ey)
                subst x
                have he : far xs + debt < g + far xs + debt := of_decide_eq_true edge
                cases g with
                | zero => omega
                | succ g =>
                  rw [strictNat_eq,strictNat_eq,strictNat_eq] at e
                  obtain ⟨⟨r,cs⟩,ec,eq⟩ := Option.map_eq_some_iff.mp e
                  cases eq
                  obtain ⟨q,nq,rfl⟩ := spent_next (xs:=xs) ec
                  obtain ⟨fg,fv,fok,fl,fc⟩ := front_meta 1 nq
                  have ml : modRows (frontG 1 q) = modRows q := congrArg (3^·) fl
                  rw [ml] at hm hh hz
                  rw [fok] at vx
                  change scanCols (3*d) (far (frontG 1 q)) 1 _ _ (cols (3*d) (frontG 1 q)) = _ at ec
                  rw [fg,Nat.add_comm 1,fc] at ec
                  have hz' := (sub_weight hm z d (frontG 1 q)).trans hz
                  rw [fv,show d*(3*value q+2*size (frontG 1 q)) = 3*d*value q+2*(d*size (frontG 1 q)) by grind only] at hz'
                  have h := ih q (fl.symm.trans lk) (3*d) 1 _ _ ((4*stretch g n+1)/3) vx hd' hm hh hz'.cancel ec
                  exact borrow_exit nq (sub_weight hm a d _) h
              next => contradiction
end Seven.Calendar

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
