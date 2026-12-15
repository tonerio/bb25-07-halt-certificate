/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.ScanSound

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenScalarSoundness`

Soundness of the scalar checker. `Suitable` rows are valid and between 73 and 378 in number, and
`Represents b xs` says that the bank `b` represents the rows `xs`. If `b` represents `xs` and
`scalarStep b` (or `scalarRun n b`) succeeds, then the result represents rows `ys` with `Lifts xs
ys` (`scalar_sound`, `scalar_run_sound`, `scalar_step_sound`), and `regular_interval_sound`
concludes `Lifts xs ys` from a successful `checkScalarInterval` on `Bank.ofRows xs` and `Bank.ofRows
ys`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
open Counter

namespace Calendar

theorem beq_col {x y : Column} (e : (x == y) = true) : x=y := by
  cases x; cases y
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  rw [eq_of_beq a,eq_of_beq b]

theorem beq_list {α : Type} [BEq α] (ok : ∀ {x y : α}, (x == y) = true → x=y)
    {xs ys : List α} (e : (xs == ys) = true) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      change List.beq (x::xs) (y::ys) = true at e
      rw [List.beq_cons_cons,Bool.and_eq_true] at e
      rw [ok e.1,ih e.2]

theorem beq_bank {x y : Bank} (e : (x == y) = true) : x=y := by
  rcases x with ⟨a,r,c⟩; rcases y with ⟨b,t,l⟩
  change (a == b && (r == t && c == l)) = true at e
  simp only [Bool.and_eq_true] at e
  rw [eq_of_beq e.1,beq_col e.2.1,beq_list beq_col e.2.2]

theorem beq_some {α : Type} [BEq α] (ok : ∀ {x y : α}, (x == y) = true → x=y)
    {o : Option α} {x : α} (e : (o == some x) = true) : o=some x := by
  cases o with
  | none => contradiction
  | some y => exact congrArg some (ok (x:=y) (y:=x) e)

theorem suffix_path {n m x y z} (a : Path n x y) (b : Path (n+m) x z) : Path m y z := by
  induction a with
  | refl => rw [Nat.zero_add] at b; exact b
  | go e _ ih =>
    rw [Nat.succ_add] at b
    cases b with
    | go e' p => cases Option.some.inj (e.symm.trans e'); exact ih p

theorem six {i p q} (h : Path i (back (gap p) echo) (A q echo)) : 6 ≤ i := by
  have e : (match run i (back (gap p) echo) with
    | some ⟨.ar,_,[.d,.f,.d]⟩ => true | _ => false) = true := by rw [h.eq]; rfl
  by_cases l : 6 ≤ i
  · exact l
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with h|h|h|h|h|h <;> subst i <;> change false=true at e <;> contradiction

theorem enter_paid {p v w c} (a : Adds 1 p v c) (h : Paid (gap v) 0 w) :
    Reaches (entry p) (entry w) := by
  obtain ⟨q,i,_,b,j⟩ := h
  cases j
  have t := b echo
  have he : i = 6+(i-6) := by have := six t; omega
  have r : Path (6+(i-6)) (back (gap v) echo) (A w echo) := t.retime he
  exact ((intro_path a).trans ((suffix_path (back_gap v echo) r).trans (echo_path w))).reaches

theorem scan_length {d edge paid z acc cs b ys}
    (h : scanCols d edge paid z acc cs = some (b,ys)) : cs.length = ys.length := by
  induction cs generalizing d edge paid z acc b ys with
  | nil => contradiction
  | cons c cs ih =>
    rw [scanCols] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rw [strictNat_eq,strictNat_eq] at h
    split at h
    · cases h; rfl
    split at h
    · rw [strictNat_eq] at h
      obtain ⟨⟨_,_⟩,e,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; exact congrArg Nat.succ (ih e)
    split at h
    · rw [strictNat_eq,strictNat_eq,strictNat_eq] at h
      obtain ⟨⟨_,_⟩,e,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; exact congrArg Nat.succ (ih e)
    contradiction

def Suitable (xs : BankRows) : Prop :=
  validRows xs = true ∧ 73 ≤ xs.length ∧ xs.length ≤ 378

structure Represents (b : Bank) (xs : BankRows) : Prop where
  good : Suitable xs
  root : b.root = col 1 xs
  keys : b.cols = cols 1 xs
  sum : Cong (modRows xs) b.a (value xs + size xs)

theorem Suitable.dvd {xs} (h : Suitable xs) : modRows xs ∣ MOD3 := by
  have aux {k m b : Nat} (e : b = 3 ^ m) (le : k ≤ m) : 3 ^ k ∣ b := by
    rw [e]
    exact Nat.pow_dvd_pow 3 le
  exact aux MOD3_eq h.2.2

theorem Suitable.low {xs} (h : Suitable xs) : 3*3^72 ≤ modRows xs := by
  rw [Nat.mul_comm,← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) h.2.1

theorem Suitable.ne {xs} (h : Suitable xs) : xs ≠ [] := List.length_pos_iff.mp (by have := h.2.1; omega)

theorem ofRows_rep {xs} (h : Suitable xs) : Represents (Bank.ofRows xs) xs := by
  rw [bank_eq]; exact ⟨h,rfl,rfl,Cong.reduce h.dvd _⟩

theorem matches_unique {a b xs ys} (p : Represents a xs) (q : Represents b ys)
    (h : a.matches b = true) : xs = ys := by
  simp only [Bank.matches,Bool.and_eq_true] at h
  have hf := congrArg Column.far (p.root.symm.trans ((beq_col h.1.1).trans q.root))
  change far xs = far ys at hf
  have hc := p.keys.symm.trans ((beq_list beq_col h.1.2).trans q.keys)
  have l := congrArg List.length hc
  rw [col_len,col_len] at l
  have e := eq_of_beq h.2
  rw [p.keys,col_len] at e
  have v := q.sum
  unfold modRows at v; rw [← l] at v
  have es := p.sum.symm.trans ((show Cong (modRows xs) a.a b.a from e).trans v)
  rw [show size ys = size xs from congrArg (2^·) hf.symm] at es
  exact cols_injective p.good.1 q.good.1 hf hc es.cancel

theorem root_grow {xs ys} (h : far ys=far xs+2) :
    col 1 ys = (col 1 xs).grow.grow := by
  unfold col Column.grow size
  rw [h,Nat.pow_add,Nat.mul_mod_mod,Nat.mul_mod_mod]
  simp only [Nat.one_mul]
  rw [show 2^far xs*2^2 = 2*(2*2^far xs) by grind only]

theorem scalar_end {m b a u v w s : Nat} (hm : m ∣ MOD3) (ha : Cong m a (u+s))
    (hv : Cong m v (u+s))
    (h : Cong m (b+(v+2*(2*s))) ((a+8*(s%MOD3))%MOD3+w)) :
    Cong m b (w+4*s) := by
  have e : Cong m ((a+8*(s%MOD3))%MOD3) (v+8*s) :=
    (Cong.reduce hm _).trans ((ha.trans hv.symm).add ((Cong.reduce hm s).times 8))
  apply Cong.cancel (z:=v+2*(2*s))
  exact h.trans ((e.plus w).trans (.ofEq (by grind only)))

theorem scalar_sound {x y xs} (hx : Represents x xs) (e : scalarStep x = some y) :
    ∃ ys, Represents y ys ∧ Lifts xs ys := by
  let v := carryRows xs 1
  let u := frontG 1 v
  obtain ⟨vv,vf,vl,vc,vu⟩ := carry_meta xs 1
  rw [Nat.one_mul] at vu
  have vn : v ≠ [] := carry_ne hx.good.ne 1
  obtain ⟨uf,uv,uh,ul,uc⟩ := front_meta 1 vn
  have fg : far u = far xs + 1 := uf.trans (vf ▸ Nat.add_comm 1 (far xs))
  have us : size u = 2*size xs := by unfold size; rw [fg,Nat.pow_succ,Nat.mul_comm]
  have eqm : modRows u = modRows xs := congrArg (3^·) (ul.trans vl)
  have sz : Suitable u := by
    refine ⟨uh.trans vv,?_⟩
    rw [ul,vl]; exact hx.good.2
  have ha : Cong (1*modRows u) x.a (1*value u) := by
    rw [Nat.one_mul,Nat.one_mul,eqm,uv]; exact hx.sum.trans vu.symm
  rw [scalarStep,strictNat_eq,hx.root,hx.keys,← vc,← uc] at e
  obtain ⟨⟨b,cs⟩,ec,rfl⟩ := Option.map_eq_some_iff.mp e
  have step : scanCols 1 (far u+0) 0 x.a ((x.a+8*(col 1 xs).w)%MOD3) (cols 1 u) = some (b,cs) := by
    rw [fg]; exact ec
  have paid {p : W} (hp : Core p) := scan_sound _ u rfl 1 0 _ _ 0 hp sz.1 (by decide)
    (by rw [Nat.one_mul]; exact sz.dvd) (by rw [Nat.one_mul]; exact sz.low) ha step
  have rep {out} (h₁ : validRows out = true) (h₂ : far out = far u + 1) (h₃ : cols 1 out = cs)
      (h₄ : Cong (1*modRows u) (b+1*funds u 0) ((x.a+8*(col 1 xs).w)%MOD3+1*value out)) :
      Represents ⟨b,(col 1 xs).grow.grow,cs⟩ out := by
    have l := congrArg List.length h₃
    have lc : (cols 1 u).length = cs.length := by
      clear h₁ h₂ h₃ h₄ l
      exact scan_length step
    rw [col_len] at l lc
    have le := l.trans lc.symm
    have f : far out = far xs+2 := by omega
    refine ⟨⟨h₁,by rw [le]; exact sz.2⟩,(root_grow f).symm,h₃.symm,?_⟩
    have mo : modRows out = modRows xs := (congrArg (3^·) le).trans eqm
    have so : size out = 4*size xs := by unfold size; rw [f,Nat.pow_add,Nat.mul_comm]
    change Cong _ b _
    rw [mo,so]
    rw [funds,uv] at h₄
    simp only [Nat.one_mul,eqm,us,col] at h₄
    exact scalar_end hx.good.dvd hx.sum vu h₄
  obtain ⟨out,_,_,hv,hf,hc,_,he⟩ := paid Core.root
  have r := rep hv hf hc he
  refine ⟨out,r,?_⟩
  intro p hp
  obtain ⟨w,c,hw,a⟩ := carryRows_ok _ 1 hx.good.1 hp
  obtain ⟨z,q,hq,hv',hf',hc',y,he'⟩ := paid hw
  have r' := rep hv' hf' hc' he'
  have b₀ := r.sum
  have l := congrArg List.length (hc.trans hc'.symm)
  rw [col_len,col_len] at l
  have b₁ := r'.sum
  unfold modRows at b₁; rw [← l] at b₁
  have v₀ := b₀.symm.trans b₁
  rw [show size z = size out from congrArg (2^·) (hf'.trans hf.symm)] at v₀
  have zz := cols_injective hv hv' (hf.trans hf'.symm) (hc.trans hc'.symm) v₀.cancel
  subst z
  rw [frontG_ok 1 vn] at y
  exact ⟨q,hq,enter_paid a y⟩

theorem scalar_run_sound {x y xs n} (hx : Represents x xs) (e : scalarRun n x = some y) :
    ∃ ys, Represents y ys ∧ Lifts xs ys := by
  induction n generalizing x xs with
  | zero =>
    cases e
    exact ⟨xs,hx,fun p hp => ⟨p,hp,.refl _⟩⟩
  | succ n ih =>
    rw [scalarRun] at e
    obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨zs,r,g⟩ := scalar_sound hx step
    obtain ⟨ys,t,k⟩ := ih r rest
    exact ⟨ys,t,g.trans k⟩

end Calendar
open Calendar

theorem scalar_step_sound {x y xs} (hx : Represents x xs) (e : checkScalarStep x y = true) :
    ∃ ys, Represents y ys ∧ Lifts xs ys :=
  scalar_sound hx (beq_some beq_bank e)

theorem scalar_interval_sound {x y xs ys n} (hx : Represents x xs) (hy : Represents y ys)
    (e : checkScalarInterval n x y = true) : Lifts xs ys := by
  unfold checkScalarInterval at e
  split at e
  next r w =>
    obtain ⟨zs,hz,l⟩ := scalar_run_sound hx w
    rw [matches_unique hz hy e] at l
    exact l
  next => contradiction

theorem regular_interval_sound {xs ys n} (hx : Suitable xs) (hy : Suitable ys)
    (e : checkScalarInterval n (Bank.ofRows xs) (Bank.ofRows ys) = true) : Lifts xs ys :=
  scalar_interval_sound (ofRows_rep hx) (ofRows_rep hy) e

end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
