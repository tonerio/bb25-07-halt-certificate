/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenBoot401

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `WallLogic`

Logic of a wall, that is of an irregular event.

`Paid p n q` says that from `back p r` the run exits to the clean word `q` and consumes a pending
demand `n`. `Plan`, `inputPlan` and `payPlan` describe how the demand passes through the rows of a
bank, `charge` is its cost, and `Relay h raw clean` says that the clean bank pays what the raw bank
owes. `wallLift` concludes `Lifts pre post` from a relay and the two checks `ingress` and `egress`
of `SevenWalls95`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.Counter
open S Mode

/-- Exit to a clean left word and consume an arbitrary pending demand. -/
def Paid (p : W) (n : Nat) (q : W) :=
  ∃ v i j, (∀ r, Path i (back p r) (A v r)) ∧ Adds n v q j

theorem Paid.addGap {p n q} (h : Paid p (2*n+1) q) : Paid (gap p) n (gap q) := by
  obtain ⟨v,i,j,b,s⟩ := h
  cases s with
  | more e a => exact ⟨_,_,_,fun r => (back_gap p r).trans ((b _).trans (pair_path e r)),gap_add n a⟩

def stretch (k n : Nat) := 2^k*(n+1)-1

theorem stretch_one (k n) : stretch k n + 1 = 2^k*(n+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))

theorem Paid.many (k n : Nat) {p q} (h : Paid p (stretch k n) q) :
    Paid (gaps k p) n (gaps k q) := by
  induction k generalizing n with
  | zero => simpa [stretch,gaps] using h
  | succ k ih =>
    have e : stretch (k+1) n = stretch k (2*n+1) := by
      unfold stretch; rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    rw [e] at h
    exact (ih _ h).addGap

theorem Paid.pass (n) {p q} (h : Paid p (n/3) q) :
    Paid (t::p) n (trit (n%3)::q) := by
  obtain ⟨v,i,j,b,s⟩ := h
  exact ⟨t::v,_,_,fun r => (back_trit p r).trans ((b _).trans (Path.of_run (n:=1) rfl)),
    trit_add n 0 (by decide) s⟩

theorem Paid.borrow (n) {p q} (h : Paid p ((4*n+1)/3) q) :
    Paid (gap (z::gap p)) n (gap (gap (trit ((4*n+1)%3)::q))) := by
  obtain ⟨v,i,j,b,s⟩ := h
  rw [show 4*n = 2*(2*n) by omega] at s ⊢
  have e := trit_add (2*(2*n)) 1 (by decide) s
  refine ⟨gap (gap (f::v)),27+(i+9),_,?_,gap_add _ (gap_add _ e)⟩
  exact fun r => ((back_gap _ _).trans (back_borrow _ _)).trans
    ((b _).trans (Path.of_run (n:=9) rfl))

theorem Paid.entry {p w q c} (a : Adds 1 p w c) (h : Paid w 1 q) :
    Reaches (Counter.entry p) (Counter.entry (gap q)) := by
  obtain ⟨v,i,j,b,s⟩ := h
  exact ((intro_path a).trans ((b _).trans ((pair_path (one_sweep s) echo).trans (echo_path _)))).reaches

/-- Insert an arbitrary gap run without expanding it in the checker. -/
def frontG (k : Nat) : Rows → Rows
  | [] => []
  | (g,x)::r => (k+g,x)::r

theorem gaps_plus (k g : Nat) (p : W) : gaps (k+g) p = gaps k (gaps g p) := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add,gaps,ih]; rfl

theorem frontG_ok (k : Nat) {xs : Rows} (ne : xs ≠ []) (p : W) :
    openRows (frontG k xs) 0 p = gaps k (openRows xs 0 p) := by
  cases xs with
  | nil => contradiction
  | cons h r => exact gaps_plus k h.1 _

theorem frontG_ne (k : Nat) {xs : Rows} (ne : xs ≠ []) : frontG k xs ≠ [] := by
  cases xs <;> simp_all [frontG]

theorem gaps_ap (k) (p r : W) : gaps k p ++ r = gaps k (p++r) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gaps,gap,List.cons_append,ih]

theorem openRows_ap (xs : Rows) (p : W) : openRows xs 0 [] ++ p = openRows xs 0 p := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp only [openRows,gaps_ap,List.cons_append,ih]

abbrev Plan := List (Nat × Nat)

def inputPlan (g : Nat) (raw : Rows) : Plan → Rows
  | [] => frontG g raw
  | (k,b)::l =>
    if b == 0 then (k,0)::inputPlan g raw l
    else (k+1,2)::frontG 1 (inputPlan g raw l)

theorem inputPlan_ne (g : Nat) {raw : Rows} (ne : raw ≠ []) (l : Plan) :
    inputPlan g raw l ≠ [] := by
  cases l with
  | nil => exact frontG_ne _ ne
  | cons => rw [inputPlan]; split <;> simp

def charge (k n m : Nat) := (exp2m 40 k m * (n+1) + (m-1)) % m

theorem charge_ok {m : Nat} (hm : 0 < m) (k n : Nat) :
    charge k n m = stretch k n % m := by
  have e : 2^k*(n+1)+(m-1) = stretch k n + m := by have := stretch_one k n; omega
  unfold charge
  rw [exp2m_ok,Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod,e,Nat.add_mod_right]

theorem charge_mod (m k n) : charge k (n%m) m = charge k n m := by
  unfold charge
  have a : (n%m+1)%m = (n+1)%m := by rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
  rw [Nat.add_mod,Nat.mul_mod,a,← Nat.mul_mod,← Nat.add_mod]

/-- Residual credit is checked against the actual *least* residue. If it is
    sufficient, every lift of that residue has enough funds for the relay. -/
def payPlan (g h : Nat) (clean : Rows) : Plan → Nat → Option Rows
  | [], n =>
    strictNat (charge g n (3^clean.length)) fun u =>
    if h ≤ u then some (frontG g (carryRows clean (u-h))) else none
  | (k,b)::l,n =>
    strictNat (charge k n (3^(clean.length+l.length+1))) fun u =>
    if b == 0 then (payPlan g h clean l (u/3)).map fun r => (k,u%3)::r
    else (payPlan g h clean l ((4*u+1)/3)).map fun r => (k+2,(4*u+1)%3)::r

theorem payPlan_mod (g h clean l n) :
    payPlan g h clean l (n % 3^(clean.length+l.length)) = payPlan g h clean l n := by
  cases l with
  | nil => simp only [payPlan,List.length_nil,Nat.add_zero,charge_mod]
  | cons c l => simp only [payPlan,List.length_cons,← Nat.add_assoc,charge_mod]

theorem peel_pay (g h clean l n) :
    let v := n%3^(clean.length+l.length+1)
    v%3 = n%3 ∧ payPlan g h clean l (v/3) = payPlan g h clean l (n/3) := by
  dsimp only
  rw [Nat.pow_succ,Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self,payPlan_mod]
  exact ⟨rfl,rfl⟩

theorem carry_ne {xs : Rows} (ne : xs ≠ []) (n : Nat) : carryRows xs n ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons => rw [carryRows]; simp

def Relay (h : Nat) (raw clean : Rows) :=
  ∀ (p q : W) (n j : Nat), Adds n (openRows clean 0 p) q j → Paid (openRows raw 0 p) (h+n) q

theorem relayRows {u v rest : W} {h raw clean}
    (a : Owes h (back u []) v)
    (e : openRows raw 0 [] = u ++ rest) (f₀ : openRows clean 0 [] = v ++ rest) :
    Relay h raw clean := by
  intro p q n j s
  rw [← openRows_ap, f₀, List.append_assoc] at s
  rw [← openRows_ap,e,List.append_assoc]
  exact a.apply s

theorem payPlan_ok {raw clean h} (a : Relay h raw clean) (hn : raw ≠ []) (cn : clean ≠ [])
    (cv : validRows clean = true) (g : Nat) (l : Plan) (n : Nat) {out : Rows}
    (e : payPlan g h clean l n = some out) {p} (hp : Core p) :
    out ≠ [] ∧ ∃ q, Core q ∧ Paid (openRows (inputPlan g raw l) 0 p) n (openRows out 0 q) := by
  induction l generalizing n out with
  | nil =>
    rw [payPlan,strictNat_eq,charge_ok (Nat.pow_pos (by decide))] at e
    split at e
    next hu =>
      cases e
      let m := 3^clean.length
      let x := stretch g n
      have hx : h ≤ x%m := hu
      have hh := Nat.le_trans hx (Nat.mod_le x m)
      have er : (x-h)%m = x%m-h := by
        have d := Nat.mod_add_div x m
        have b := Nat.mod_lt x (show 0 < m from Nat.pow_pos (by decide))
        rw [show x-h = (x%m-h)+m*(x/m) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      obtain ⟨q,c,hq,pay⟩ := carryRows_ok clean (x-h) cv hp
      rw [← row_period,er] at pay
      refine ⟨frontG_ne _ (carry_ne cn _),q,hq,?_⟩
      rw [inputPlan,frontG_ok _ hn,frontG_ok _ (carry_ne cn _)]
      apply Paid.many
      have w := a p _ _ _ pay
      rw [Nat.add_sub_of_le hh] at w
      exact w
    next => contradiction
  | cons c l ih =>
    rcases c with ⟨k,b⟩
    let x := stretch k n
    rw [payPlan,strictNat_eq,charge_ok (Nat.pow_pos (by decide))] at e
    rw [inputPlan]
    split at e
    next hb =>
      rw [ite_eq_left hb]
      obtain ⟨ed,ep⟩ := peel_pay g h clean l x
      rw [ed,ep] at e
      obtain ⟨r,eq,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_,q,hq,s⟩ := ih _ eq
      exact ⟨by simp,q,hq,Paid.many k n (Paid.pass x s)⟩
    next hb =>
      rw [ite_eq_right hb]
      let m := 3^(clean.length+l.length+1)
      have er : (4*(x%m)+1)%m = (4*x+1)%m := by
        rw [Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod]
      obtain ⟨ed,ep⟩ := peel_pay g h clean l (4*(x%m)+1)
      obtain ⟨ed',ep'⟩ := peel_pay g h clean l (4*x+1)
      rw [← ed,← ep,er,ed',ep'] at e
      obtain ⟨r,eq,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_,q,hq,s⟩ := ih _ eq
      refine ⟨by simp,q,hq,?_⟩
      simp only [openRows,Nat.sub_zero,frontG_ok 1 (inputPlan_ne g hn l)]
      rw [gaps_plus k 1,gaps_plus k 2]
      exact Paid.many k n (Paid.borrow x s)

theorem wallLift {pre post raw clean h} (a : Relay h raw clean)
    (hn : raw ≠ []) (cn : clean ≠ []) (cv : validRows clean = true)
    (g : Nat) (l : Plan) (pv : validRows pre = true)
    (ec : carryRows pre 1 = inputPlan g raw l)
    (ep : (payPlan g h clean l 1).map (frontG 1) = some post) : Lifts pre post := by
  intro p hp
  obtain ⟨q,c,hq,pay⟩ := carryRows_ok _ 1 pv hp
  rw [ec] at pay
  obtain ⟨out,e,rfl⟩ := Option.map_eq_some_iff.mp ep
  obtain ⟨ne,r,hr,s⟩ := payPlan_ok a hn cn cv g l 1 e hq
  refine ⟨r,hr,?_⟩
  unfold configOfRows
  rw [frontG_ok _ ne]
  exact Paid.entry pay s

end Seven.Counter

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
