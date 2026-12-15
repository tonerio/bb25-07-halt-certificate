/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.BankArithmetic

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `ScanRules`

Funding rules for scans. `funds` is the value of a bank plus the demand it can pay, and `ExitRows`
describes how a scan leaves a bank. A scan step of `scanCols` stops, passes or borrows, and
`pay_stop`, `stop_exit`, `pass_exit` and `borrow_exit`, with `stop_funds`, `pass_funds` and
`borrow_funds`, prove the funding statement for each case.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.Calendar
open Counter S

def funds (p : BankRows) (n : Nat) := value p + 2*(n+1)*size p

def ExitRows (xs : BankRows) (d a b n : Nat) (ys : List Column) (p : W) : Prop :=
  ∃ out q, Core q ∧ validRows out = true ∧ far out = far xs + 1 ∧ cols d out = ys ∧
    Paid (openRows xs 0 p) n (openRows out 0 q) ∧
    Cong (d*modRows xs) (b+d*funds xs n) (a+d*value out)

theorem col_grow {xs ys} (d) (e : far ys = far xs + 1) : col d ys = (col d xs).grow := by
  unfold col Column.grow size
  rw [e,Nat.pow_succ,Nat.mul_mod_mod,show d*(2^far xs*2)=2*(d*2^far xs) by grind only]

theorem mod_cons (d g x xs) : d*modRows ((g,x)::xs) = 3*d*modRows xs := by
  rw [mcons]; grind only

theorem pay_stop {xs : BankRows} (v : validRows xs = true) (n : Nat) {p} (hp : Core p) :
    ∃ q, Core q ∧ Paid (f::openRows xs 0 p) n
      (trit (n%3)::gap (openRows (carryRows xs (1+2*(n/3))) 0 q)) := by
  obtain ⟨q,c,hq,s⟩ := carryRows_ok xs (1+2*(n/3)) v hp
  obtain ⟨v₀,i,j,b,a,_⟩ := s.split
  refine ⟨q,hq,t::gap v₀,3+(i+3),_,?_,trit_add n 0 (by decide) (gap_add _ a)⟩
  exact fun r => (back_stop _ r).trans (((one_sweep b) _).trans (Path.of_run (n:=3) rfl))

theorem stop_funds (xs : BankRows) (g n) :
    let u := stretch g n
    funds ((g,1)::xs) n = 3*(value xs+(1+2*(u/3))*size xs)+(u%3)*(2*size xs) := by
  simp only [funds,value,size_cons]
  have a := stretch_one g n
  have b := Nat.mod_add_div (stretch g n) 3
  grind only

theorem stop_exit {xs : BankRows} (ne : xs ≠ []) (v : validRows xs = true) (d a n g : Nat)
    {p} (hp : Core p) : ExitRows ((g,1)::xs) d a a n ((col d xs).grow::cols (3*d) xs) p := by
  let u := stretch g n
  let t₀ := 1+2*(u/3)
  let r := frontG 1 (carryRows xs t₀)
  obtain ⟨q,hq,y⟩ := pay_stop v u hp
  obtain ⟨hv,hf,_,hc,hu⟩ := carry_meta xs t₀
  obtain ⟨rf,rv,rh,_,rc⟩ := front_meta 1 (carry_ne ne t₀)
  have ef : far r = far xs+1 := rf.trans (by rw [hf,Nat.add_comm])
  have es : size r = 2*size xs := by unfold size; rw [ef,Nat.pow_succ,Nat.mul_comm]
  refine ⟨(g,u%3)::r,q,hq,?_,?_,?_,?_,?_⟩
  · simp only [validRows,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨Nat.mod_lt _ (by decide),rh.trans hv⟩
  · rw [far,far,ef,Nat.add_assoc]
  · rw [cols,col_grow d ef,rc,hc]
  · rw [openRows,openRows,frontG_ok 1 (carry_ne ne t₀)]
    exact Paid.many g n y
  · rw [mcons,stop_funds,value,es,rv]
    have e := ((hu.symm.scale 3).plus ((u%3)*(2*size xs))).scale d
    exact (Cong.refl a).add e

theorem combine_funds {m d a b c f₀ v x i : Nat}
    (e : Cong m (b+3*d*f₀) (c+3*d*v))
    (adjust : Cong m (c+d*x) (a+(3*d*f₀+d*i))) :
    Cong m (b+d*x) (a+d*(3*v+i)) := by
  apply Cong.cancel (z:=c+3*d*f₀)
  exact (Cong.ofEq (by grind only : b+d*x+(c+3*d*f₀) = b+3*d*f₀+(c+d*x))).trans
    ((e.add adjust).trans (.ofEq (by grind only)))

theorem pass_funds (xs : BankRows) (g n) :
    let u := stretch g n
    funds ((g,0)::xs) n + 4*size xs = 3*funds xs (u/3) + (u%3)*(2*size xs) := by
  simp only [funds,value,size_cons]
  have a := stretch_one g n
  have b := Nat.mod_add_div (stretch g n) 3
  grind only

theorem pass_exit {xs d a b c n g ys p} (ha : Cong (3*d*modRows xs) c (a+4*(d*size xs)))
    (h : ExitRows xs (3*d) c b (stretch g n/3) ys p) :
    ExitRows ((g,0)::xs) d a b n ((col d xs).grow::ys) p := by
  obtain ⟨r,q,hq,v,ef,hc,y,hu⟩ := h
  let u := stretch g n
  have es : size r = 2*size xs := by unfold size; rw [ef,Nat.pow_succ,Nat.mul_comm]
  refine ⟨(g,u%3)::r,q,hq,?_,?_,?_,Paid.many g n (Paid.pass u y),?_⟩
  · simp only [validRows,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨Nat.mod_lt _ (by decide),v⟩
  · rw [far,far,ef,Nat.add_assoc]
  · rw [cols,col_grow d ef,hc]
  · rw [mod_cons,value,es]
    apply combine_funds hu
    apply (ha.plus _).trans
    apply Cong.ofEq
    have := pass_funds xs g n
    unfold u
    grind only

theorem borrow_funds {xs : BankRows} (ne : xs ≠ []) (k n) :
    let u := 4*stretch k n+1
    funds ((k+1,2)::frontG 1 xs) n =
      3*funds xs (u/3)+(u%3)*(2*size xs)+2*size (frontG 1 xs) := by
  have es : size (frontG 1 xs) = 2*size xs := by
    unfold size; rw [(front_meta 1 ne).1,Nat.pow_add,Nat.pow_one]
  simp only [funds,value,size_cons]
  rw [(front_meta 1 ne).2.1,es,Nat.pow_succ]
  have a := stretch_one k n
  have b := Nat.mod_add_div (4*stretch k n+1) 3
  grind only

theorem borrow_exit {xs d a b c n k ys p} (ne : xs ≠ [])
    (ha : Cong (3*d*modRows xs) (c+2*(d*size (frontG 1 xs))) a)
    (h : ExitRows xs (3*d) c b ((4*stretch k n+1)/3) ys p) :
    ExitRows ((k+1,2)::frontG 1 xs) d a b n (col d (frontG 1 xs)::ys) p := by
  obtain ⟨r,q,hq,v,ef,hc,y,hu⟩ := h
  let u := 4*stretch k n+1
  have es : size r = 2*size xs := by unfold size; rw [ef,Nat.pow_succ,Nat.mul_comm]
  obtain ⟨fg,_,_,fl,_⟩ := front_meta 1 ne
  refine ⟨(k+2,u%3)::r,q,hq,?_,?_,?_,?_,?_⟩
  · simp only [validRows,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨Nat.mod_lt _ (by decide),v⟩
  · rw [far,far,ef,fg]; omega
  · rw [cols,hc]; unfold col size; rw [fg,ef,Nat.add_comm 1]
  · rw [openRows,openRows,frontG_ok 1 ne,Nat.sub_zero,Nat.sub_zero,gaps_plus k 1,gaps_plus k 2]
    exact Paid.many k n (Paid.borrow _ y)
  · have m : modRows (frontG 1 xs) = modRows xs := congrArg (3^·) fl
    rw [mod_cons,m,value,es]
    apply combine_funds hu
    apply Cong.trans _ (ha.plus _)
    apply Cong.ofEq
    rw [borrow_funds ne]; unfold u
    grind only

end Seven.Calendar

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
