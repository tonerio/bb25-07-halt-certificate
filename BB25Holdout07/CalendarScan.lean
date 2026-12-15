/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenScalarSoundness

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `CalendarScan`

Scans of calendar chunks. `T = 3^72` is the window of digits that a scan can read (`T_dvd`). By
`scan_translate`, a scan depends only on its source modulo `T`, and shifting the accumulator shifts
the result. `Quiet m p` says that the accumulator and the column weights of a residual `p` are
divisible by `m`; `scan_quiet` and `chunk_quiet` show that scans preserve this, and `scan_append`
composes two successful chunk scans. The `beq_*` lemmas turn boolean equality of the structures into
equality.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
open Counter
namespace Cong

theorem eq {m x y} (h : Cong m x y) (hx : x < m) (hy : y < m) : x=y := by
  unfold Cong at h; rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h

theorem canon {m x y} (h : Cong m x y) (hx : x < m) : x=y%m := by
  unfold Cong at h; rwa [Nat.mod_eq_of_lt hx] at h

end Cong
namespace Calendar

def T : Nat := 3^72

theorem T_dvd : T ∣ MOD3 := by
  have aux {k m b : Nat} (e : b = 3 ^ m) (le : k ≤ m) : 3 ^ k ∣ b := by
    rw [e]
    exact Nat.pow_dvd_pow 3 le
  exact aux (k := 72) MOD3_eq (by decide)

def Power (d : Nat) := ∃ i : Nat, d = 3^i

theorem Power.next {d} (h : Power d) : Power (3*d) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i+1,by rw [Nat.pow_succ,Nat.mul_comm]⟩

theorem Power.dvd {d} (h : Power d) (small : d < T) : 3*d ∣ T := by
  obtain ⟨i,rfl⟩ := h
  have l : i < 72 := Nat.lt_of_not_ge fun e => Nat.not_le_of_lt small (Nat.pow_le_pow_right (by decide) e)
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_dvd_pow 3 l

theorem Power.pos {d} (h : Power d) : 0 < d := by
  obtain ⟨i,rfl⟩ := h; exact Nat.pow_pos (by decide)

theorem plus_mod (m a x y : Nat) : Cong m ((a+x)%m+y) ((a+y)%m+x) := by
  rw [Cong,Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_right_comm]

theorem scan_translate {d edge paid z z' a b cs ys} (hd : Power d) (hz : Cong T z z')
    (e : scanCols d edge paid z a cs = some (b,ys)) (delta : Nat) :
    scanCols d edge paid z' ((a+delta)%MOD3) cs = some ((b+delta)%MOD3,ys) := by
  induction cs generalizing d edge paid z z' a b ys with
  | nil => contradiction
  | cons c cs ih =>
    rw [scanCols] at e ⊢
    split at e
    · contradiction
    next h =>
      rw [ite_eq_right h]
      split at e
      · contradiction
      next funded =>
        rw [ite_eq_right funded,strictNat_eq,strictNat_eq]
        rw [strictNat_eq,strictNat_eq,hz.weaken (hd.dvd (Nat.lt_of_not_ge h))] at e
        split at e
        next stop => rw [ite_eq_left stop]; cases e; rfl
        next notStop =>
          rw [ite_eq_right notStop]
          split at e
          next pass =>
            rw [ite_eq_left pass,strictNat_eq]
            rw [strictNat_eq] at e
            obtain ⟨⟨b₀,ys₀⟩,v,eq⟩ := Option.map_eq_some_iff.mp e
            cases eq
            rw [show ((a+delta)%MOD3+4*c.w)%MOD3 = ((a+4*c.w)%MOD3+delta)%MOD3 from plus_mod _ _ _ _,
              ih hd.next hz v]; rfl
          next notPass =>
            rw [ite_eq_right notPass]
            split at e
            next borrow =>
              rw [ite_eq_left borrow,strictNat_eq,strictNat_eq,strictNat_eq]
              rw [strictNat_eq,strictNat_eq,strictNat_eq] at e
              obtain ⟨⟨b₀,ys₀⟩,v,eq⟩ := Option.map_eq_some_iff.mp e
              cases eq
              let sub := 2*(MOD3-c.w)
              have h' : Cong T ((z+sub)%MOD3) ((z'+sub)%MOD3) :=
                (Cong.reduce T_dvd _).trans ((hz.plus _).trans (Cong.reduce T_dvd _).symm)
              rw [show ((a+delta)%MOD3+sub)%MOD3 = ((a+sub)%MOD3+delta)%MOD3 from plus_mod _ _ _ _,
                ih hd.next h' v]; rfl
            next => contradiction

def Quiet (m : Nat) (p : Residual) : Prop :=
  Cong m p.a 0 ∧ ∀ c ∈ p.cols, Cong m c.w 0

theorem Quiet.grow {m c} (hm : m ∣ MOD3) (h : Cong m (Column.w c) 0) :
    Cong m c.grow.w 0 := (Cong.reduce hm _).trans (h.times 2)

theorem scan_quiet {m d edge paid z a b cs ys} (hm : m ∣ MOD3) (h : Quiet m ⟨a,cs⟩)
    (e : scanCols d edge paid z a cs = some (b,ys)) : Quiet m ⟨b,ys⟩ := by
  induction cs generalizing d edge paid z a b ys with
  | nil => contradiction
  | cons c cs ih =>
    have ha : Cong m a 0 := h.1
    have hw : Cong m c.w 0 := h.2 _ (.head _)
    have ht : ∀ v ∈ cs, Cong m v.w 0 := fun v hv => h.2 _ (.tail _ hv)
    have join {r t v} (q : Quiet m ⟨r,t⟩) (hv : Cong m v.w 0) : Quiet m ⟨r,v::t⟩ := by
      refine ⟨q.1,?_⟩
      intro x hx
      cases hx with
      | head => exact hv
      | tail _ h' => exact q.2 x h'
    rw [scanCols] at e
    split at e
    · contradiction
    split at e
    · contradiction
    rw [strictNat_eq,strictNat_eq] at e
    split at e
    · cases e; exact join ⟨ha,ht⟩ (Quiet.grow hm hw)
    split at e
    · rw [strictNat_eq] at e
      obtain ⟨⟨_,_⟩,v,eq⟩ := Option.map_eq_some_iff.mp e
      cases eq
      exact join (ih ⟨(Cong.reduce hm _).trans (ha.add (hw.times 4)),ht⟩ v) (Quiet.grow hm hw)
    split at e
    · rw [strictNat_eq,strictNat_eq,strictNat_eq] at e
      obtain ⟨⟨_,_⟩,v,eq⟩ := Option.map_eq_some_iff.mp e
      cases eq
      have neg : Cong m (MOD3-c.w) 0 := by
        by_cases le : c.w ≤ MOD3
        · apply Cong.cancel (z:=c.w)
          rw [Nat.sub_add_cancel le,Nat.zero_add]
          exact (show Cong m MOD3 0 from ((Cong.reduce hm MOD3).symm.trans
            (.ofEq (Nat.mod_self _)))).trans hw.symm
        · rw [Nat.sub_eq_zero_of_le (by omega)]; rfl
      exact join (ih ⟨(Cong.reduce hm _).trans (ha.add (neg.times 2)),ht⟩ v) hw
    contradiction

theorem chunk_quiet {m b p hs q} (hm : m ∣ MOD3) (h : Quiet m p)
    (e : scanChunk b p hs = some q) : Quiet m q := by
  induction hs generalizing p with
  | nil => cases e; exact h
  | cons _ _ ih =>
    rw [scanChunk,strictNat_eq] at e
    obtain ⟨⟨_,_⟩,v,g⟩ := Option.bind_eq_some_iff.mp e
    exact ih (scan_quiet hm h v) g

theorem scan_append {b p hs q ks r} (h : scanChunk b p hs = some q)
    (g : scanChunk b q ks = some r) : scanChunk b p (hs++ks) = some r := by
  induction hs generalizing p with
  | nil => cases h; exact g
  | cons _ _ ih =>
    rw [scanChunk,strictNat_eq] at h
    obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,scanChunk,strictNat_eq,e]
    exact ih h

theorem beq_res {x y : Residual} (e : (x == y) = true) : x=y := by
  rcases x with ⟨a,c⟩; rcases y with ⟨b,l⟩
  change (a == b && c == l) = true at e
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
  rw [eq_of_beq u,beq_list beq_col v]

theorem beq_op {x y : OpBlock} (e : (x == y) = true) : x=y := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨f,g,h,i⟩
  change (a == f && (b == g && (c == h && d == i))) = true at e
  simp only [Bool.and_eq_true] at e
  rw [eq_of_beq e.1,eq_of_beq e.2.1,eq_of_beq e.2.2.1,eq_of_beq e.2.2.2]

theorem beq_lo {x y : Lo3} (e : (x == y) = true) : x=y := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨f,g,h,i⟩
  change (a == f && (b == g && (c == h && d == i))) = true at e
  simp only [Bool.and_eq_true] at e
  rw [eq_of_beq e.1,eq_of_beq e.2.1,eq_of_beq e.2.2.1,eq_of_beq e.2.2.2]

theorem beq_hit {x y : Bypass} (e : (x == y) = true) : x=y := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨f,g,h,i⟩
  change (a == f && (b == g && (c == h && d == i))) = true at e
  simp only [Bool.and_eq_true] at e
  rw [eq_of_beq e.1,eq_of_beq e.2.1,eq_of_beq e.2.2.1,beq_list beq_lo e.2.2.2]

theorem beq_build {x y : OpBlock × List Bypass} (e : (x == y) = true) : x=y := by
  rcases x with ⟨a,c⟩; rcases y with ⟨b,l⟩
  change (a == b && c == l) = true at e
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
  rw [beq_op u,beq_list beq_hit v]

end Calendar
end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
