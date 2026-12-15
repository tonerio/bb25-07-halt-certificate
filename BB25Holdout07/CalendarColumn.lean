/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.CalendarScan

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `CalendarColumn`

Columns under the calendar operators. For a build context `BuildCtx` and an operator block
`OpBlock`, `act`, `delta` and `put` describe how a column and the running residue change, `Phase`,
`hit`, `selectDigit` and `digit_formula` describe the digit that a scan selects, and `balance`,
`pass_credit`, `borrow_credit` and `borrow_sub` are the funding identities. The declarations are in
`Seven.Calendar`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.Calendar

theorem low_four (x b : Nat) :
    x = x%b+b*(x/b%b+b*(x/b/b%b+b*(x/b/b/b%b)))+b^4*(x/b/b/b/b) := by
  have a := Nat.mod_add_div x b
  have c := Nat.mod_add_div (x/b) b
  have e := Nat.mod_add_div (x/b/b) b
  have f := Nat.mod_add_div (x/b/b/b) b
  have g : ∀ a u v : Nat, a+b*(u+v) = a+b*u+b*v := by intros; grind only
  calc
    x = x%b+b*(x/b) := a.symm
    _ = x%b+b*(x/b%b+b*(x/b/b)) := congrArg (fun y => x%b+b*y) c.symm
    _ = x%b+b*(x/b%b+b*(x/b/b%b+b*(x/b/b/b))) := congrArg (fun y => x%b+b*(x/b%b+b*y)) e.symm
    _ = x%b+b*(x/b%b+b*(x/b/b%b+b*(x/b/b/b%b+b*(x/b/b/b/b)))) :=
      congrArg (fun y => x%b+b*(x/b%b+b*(x/b/b%b+b*y))) f.symm
    _ = _ := by rw [g (x/b/b%b),g (x/b%b),g (x%b),Nat.pow_succ,Nat.pow_succ, Nat.pow_succ,Nat.pow_one]; simp only [Nat.mul_assoc]

theorem lo_exact (x : Nat) : Cong T (Lo3.ofNat x).toNat x := by
  apply Cong.symm
  exact (Cong.ofEq (low_four x BASE)).trans (Cong.bump _ _) 

theorem dot_push {t c} (len : List.length t = List.length c) (x w) :
    dotLo (t++[x]) (c++[w]) = dotLo t c + x.toNat*w.w := by
  induction t generalizing c with
  | nil => cases c with
    | nil => simp [dotLo]
    | cons => contradiction
  | cons h t ih =>
    cases c with
    | nil => contradiction
    | cons k c =>
      rw [List.cons_append,List.cons_append,dotLo,dotLo,ih (Nat.succ.inj len),Nat.add_assoc]

def BuildOK (b : BuildCtx) := Power b.d ∧ b.d < T

def Fits (bs : List Column) (h : Bypass) := h.borrow ≤ 1 ∧ h.tap.length = bs.length

def front (b : BuildCtx) : Origin := ⟨b.baseA,b.shallow,b.outer,b.d⟩
def deep (b : BuildCtx) : Origin := ⟨b.baseA,b.shallow++[b.col],b.col.far,3*b.d⟩
def act (b : BuildCtx) (o : OpBlock) : Column :=
  ⟨b.col.far+o.e,o.f*b.col.w%MOD3⟩
def delta (b : BuildCtx) (o : OpBlock) := o.c*b.col.w
def put (b : BuildCtx) (o : OpBlock) (p : Residual) : Residual :=
  ⟨(p.a+delta b o)%MOD3,act b o::p.cols⟩
def par (f : Nat) := 1+f%2

def Phase (b : BuildCtx) (o : OpBlock) : Prop :=
  o.f < MOD3 ∧ Cong (3*b.d) (act b o).w (b.d * par (act b o).far)

def hit (h : Bypass) (o : OpBlock) (y : Nat) : Bypass :=
  ⟨h.t,o.e,y/2,h.tap++[Lo3.ofNat (o.c + 2*MOD3 - y*o.f)]⟩

def dot (b : BuildCtx) (h : Bypass) (o : OpBlock) :=
  b.baseA + dotLo h.tap b.shallow + o.c * b.col.w

def selectDigit (b : BuildCtx) (h : Bypass) (o : OpBlock) :=
  (dot b h o / b.d * par (act b o).far)%3

def sourceZ (a : Origin) (h : Bypass) (p : Residual) :=
  (p.a+a.a+dotLo h.tap a.shallow)%MOD3

theorem act_grow (b : BuildCtx) (o : OpBlock) {y} (hy : y ≠ 2) :
    act b (o.pass y) = (act b o).grow := by
  simp only [act,OpBlock.pass,hy,beq_iff_eq,ite_false,Column.grow,Nat.add_assoc]
  rw [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_assoc]

theorem grow_par (d f) : Cong (3*d) (2*(d*par f)) (d*par (f+1)) := by
  unfold par
  by_cases h : f%2=0
  · apply Cong.ofEq; rw [h,show (f+1)%2=1 by omega]; omega
  · apply Cong.trans _ (Cong.bump _ 1)
    apply Cong.ofEq; rw [show f%2=1 by omega,show (f+1)%2=0 by omega]; omega

theorem phase_next {b o} (ok : BuildOK b) (ph : Phase b o) (y) : Phase b (o.pass y) := by
  by_cases hy : y=2
  · subst y
    simpa only [Phase,act,OpBlock.pass,BEq.rfl,ite_true] using ph
  · have dm := Nat.dvd_trans (ok.1.dvd ok.2) T_dvd
    refine ⟨?_,?_⟩
    · simp only [OpBlock.pass,beq_iff_eq,hy,ite_false]; exact Nat.mod_lt _ MOD3_pos
    · rw [act_grow b o hy]
      exact (Cong.reduce dm _).trans ((ph.2.times 2).trans (grow_par _ _))

theorem phase_ne {b o} (ok : BuildOK b) (ph : Phase b o) :
    (act b o).w%(3*b.d) ≠ 0 ∧ (2*(act b o).w)%(3*b.d) ≠ 0 ∧
    (2*(act b o).w)%(3*b.d) ≠ (act b o).w%(3*b.d) := by
  let d := b.d
  have pos : 0 < d := ok.1.pos
  have e := ph.2
  have e' := ph.2.times 2
  unfold Cong at e e'
  rw [e',e]
  have u : par (act b o).far = 1 ∨ par (act b o).far = 2 := by unfold par; omega
  change 0 < b.d at pos
  have h1 : b.d%(3*b.d)=b.d := Nat.mod_eq_of_lt (by omega)
  have h2 : (2*b.d)%(3*b.d)=2*b.d := Nat.mod_eq_of_lt (by omega)
  rcases u with u|u
  · rw [u,Nat.mul_one,h1,h2]; omega
  · rw [u,Nat.mul_comm b.d,show 2*(2*b.d)=b.d+3*b.d by omega,Nat.add_mod_right,h1,h2]; omega

theorem parity_cancel (x f : Nat) : Cong 3 (x*par f%3*par f) x := by
  unfold Cong par; rw [Nat.mod_mul_mod,Nat.mul_assoc]
  by_cases h : f%2=0
  · rw [h]; simp
  · rw [show f%2=1 by omega,show (1+1)*(1+1)=3+1 by rfl,Nat.mul_add,Nat.mul_one,
      Nat.add_comm,Nat.add_mul_mod_self_right]

theorem digit_formula {d a} (ha : a%d=0) (f : Nat) :
    Cong (3*d) a ((a/d*par f%3)*(d*par f)) := by
  have ea : a = d*(a/d) := by have := Nat.mod_add_div a d; omega
  rw [Nat.mul_comm 3 d,Nat.mul_left_comm (a/d*par f%3)]
  exact (Cong.ofEq ea).trans ((parity_cancel _ _).symm.scale d)

theorem front_z {b o p} (h : Bypass) (m : Nat) (dm : m ∣ MOD3) :
    Cong m (sourceZ (front b) h (put b o p)) (p.a+dot b h o) := by
  unfold sourceZ front put dot delta
  simp only
  apply (Cong.reduce dm _).trans
  apply (((Cong.reduce dm _).plus _).plus _).trans
  exact Cong.ofEq (by grind only)

theorem selected {b o p} (h : Bypass) (ok : BuildOK b) (ph : Phase b o)
    (hp : Quiet (3*b.d) p) (ha : dot b h o % b.d=0) :
    Cong (3*b.d) (sourceZ (front b) h (put b o p)) (selectDigit b h o * (act b o).w) := by
  apply (front_z h _ (Nat.dvd_trans (ok.1.dvd ok.2) T_dvd)).trans
  apply (hp.1.plus _).trans
  rw [Nat.zero_add]
  exact (digit_formula ha _).trans (ph.2.symm.times _)

theorem balance {o : OpBlock} (ph : o.f < MOD3) {y : Nat} (hy : y ≤ 2) :
    Cong MOD3 (o.c+2*MOD3-y*o.f+y*o.f) o.c := by
  have h : y*o.f ≤ o.c+2*MOD3 := Nat.le_trans (Nat.mul_le_mul_right _ hy) (by omega)
  rw [Nat.sub_add_cancel h,Nat.mul_comm 2 MOD3]
  exact Cong.bump _ _

theorem hit_z {b o p h y} (len : Fits b.shallow h) (ph : Phase b o) (hy : y ≤ 2) :
    Cong T (sourceZ (deep b) (hit h o y) p + y*(act b o).w)
      (sourceZ (front b) h (put b o p)) := by
  let c := o.c+2*MOD3-y*o.f
  have hw : Cong T (act b o).w (o.f*b.col.w) := Cong.reduce T_dvd _
  apply Cong.trans _ (front_z h _ T_dvd).symm
  unfold sourceZ deep hit dot
  simp only [dot_push len.2]
  apply ((Cong.reduce T_dvd _).add (hw.times y)).trans
  have g := (((lo_exact c).add (Cong.refl (y*o.f))).trans ((balance ph.1 hy).weaken T_dvd)).mul
    (Cong.refl b.col.w)
  apply Cong.trans _ ((Cong.refl (p.a+(b.baseA+dotLo h.tap b.shallow))).add g |>.trans
    (.ofEq (by grind only)))
  exact .ofEq (by unfold c; grind only)

theorem pass_credit (b o) :
    Cong MOD3 (delta b (OpBlock.pass o 0)) (delta b o+4*(act b o).w) := by
  change Cong MOD3 (((o.c+4*o.f)%MOD3)*b.col.w) (o.c*b.col.w+4*((o.f*b.col.w)%MOD3))
  unfold Cong; rw [Nat.mod_mul_mod,Nat.add_mod (o.c*b.col.w),Nat.mul_mod_mod,← Nat.add_mod]
  exact congrArg (·%MOD3) (by grind only)

theorem borrow_credit {b o} (ph : Phase b o) :
    Cong MOD3 (delta b (OpBlock.pass o 2)+2*(act b o).w) (delta b o) := by
  change Cong MOD3 (((o.c+2*MOD3-2*o.f)%MOD3)*b.col.w+2*((o.f*b.col.w)%MOD3)) (o.c*b.col.w)
  have t := (balance ph.1 (y:=2) (by decide)).mul (Cong.refl b.col.w)
  unfold Cong; rw [Nat.add_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,← Nat.add_mod]
  apply Cong.trans _ t
  exact Cong.ofEq (by grind only)

theorem borrow_sub {m w} (h : m ∣ MOD3) (hw : w < MOD3) (a : Nat) :
    Cong m (((a+2*(MOD3-w))%MOD3)+2*w) a := by
  apply ((Cong.reduce h _).plus _).trans
  rw [show a+2*(MOD3-w)+2*w=a+MOD3*2 by omega]
  exact (Cong.bump _ _).weaken h
end Seven.Calendar

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
