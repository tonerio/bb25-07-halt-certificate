/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07
public import BB25Holdout07.Bridge
public import BB25Holdout07.SevenFullHaltCert

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — step lower bound (`DelayFromBlank`)

`delay_from_blank` says that, starting from the blank tape, the machine makes at least
`2^324754193317 + 1948525161073` transitions (`pastSweep 324754193317 n`) and then reaches a
configuration for which `BusyBeaver.step target` is `none`. The exponent stays symbolic. The carry
sweep of the last stretch costs at least `2^324754193317` steps (`SevenDelay.min_sweep`, from the
first 59 rows of the bank `cut162377096645` and the five gaps of the next one), and the fixed moves
of the last scan and of the final collision add 1,948,525,161,073 more.

The arrival at the last return comes from `all_regular_intervals`, `splice_reaches` and
`blank_to_event0_pre`. The argument adapts an earlier lower bound for the last stretch of the run,
in which the arrival was a hypothesis. This file is not part of the proof of `is_halt`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
namespace SevenDelay
open Seven.Counter

def span : Rows → Nat
  | [] => 0
  | (g,_)::s => g + span s

def feed : Rows → Nat → Nat
  | [],h => h
  | (g,x)::s,h => feed s ((2^g*h+x)/3)

def positive : Rows → Bool
  | [] => true
  | (g,_)::s => decide (1 ≤ g) && positive s

/-- Rounding loss without expanding the powers of two. -/
theorem spread (s : Rows) (n : Nat) (h : positive s = true) :
    2^(span s)*n ≤ 3^s.length * feed s n + 3^s.length * 2^(span s) := by
  induction s generalizing n with
  | nil => simp [span,feed]
  | cons a s ih =>
    rcases a with ⟨g,x⟩
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at h
    let q := (2^g*n+x)/3
    let v := 2^(span s)
    let t := 3^s.length
    have e : v*q ≤ t*feed s q+t*v := ih _ h.2
    have e₀ : 2^g*n ≤ 3*q+2 := by unfold q; omega
    have e₁ := Nat.mul_le_mul_left v e₀
    rw [Nat.mul_add,Nat.mul_left_comm v 3 q] at e₁
    have ha : v ≤ t*v := Nat.le_mul_of_pos_left v (Nat.pow_pos (by decide))
    have hb : 2 ≤ 2^g := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) h.1
    have hc := Nat.mul_le_mul_right (t*v) hb
    have x₀ : 2^(g+span s)*n = v*(2^g*n) := by rw [Nat.pow_add,Nat.mul_comm (2^g),Nat.mul_assoc]
    have x₁ : 3^(s.length+1)*2^(g+span s) = 3*(2^g*(t*v)) := by
      rw [Nat.pow_succ,Nat.pow_add,Nat.mul_comm _ 3,Nat.mul_assoc,
        Nat.mul_left_comm (3^s.length) (2^g)]
    have x₂ : 3^(s.length+1) * feed s q = 3*(t*feed s q) := by
      rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]
    simp only [span,List.length_cons,feed]
    rw [x₀,x₁,x₂];omega

def Key (k n : Nat) := 2^k ≤ n

/-- If 58 positive gap groups follow a sufficiently large first group,
    the accumulated floor errors lose less than one quarter of the signal. -/
theorem leverage (s : Rows) (g x k : Nat) (h : positive s = true)
    (size : s.length = 58) (big : 96 ≤ g) (key : g + span s = k + 86) :
    Key k (249 * feed ((g,x)::s) 1) := by
  let a := 2^g
  let v := 2^(span s)
  let q := (a+x)/3
  let u := feed s q
  have b : 4*(3^59+2) ≤ a :=
    Nat.le_trans (by decide : 4*(3^59+2) ≤ 2^96) (Nat.pow_le_pow_right (by decide) big)
  have c := Nat.mul_le_mul_right v b
  have e : v*q ≤ 3^58*u + 3^58*v := by
    have r := spread s q h;rw [size] at r;exact r
  have f : a ≤ q*3+2 := by unfold q;omega
  have z := Nat.mul_le_mul_right v f
  rw [Nat.add_mul,Nat.mul_comm q 3,Nat.mul_assoc,Nat.mul_comm q v] at z
  have w : a*v = 2^86 * 2^k := by
    rw [Nat.mul_comm (2^86),← Nat.pow_add 2 k 86,← key,Nat.pow_add]
  have l : 3*(2^86*2^k) ≤ 4*3^59*u := by omega
  have y : 2^k ≤ 249*u := by omega
  unfold Key
  rw [feed,Nat.mul_one];exact y

/-- Five gap pairs and a trit alone cost at least 7(32-1)+32 = 249 per demand. -/
theorem payment (s r : Rows) (x n : Nat) {p} (hp : Core p)
    (ok : validRows (s ++ (5,x)::r) = true) :
    ∃ y c, Adds n (openRows (s ++ (5,x)::r) 0 p) y c ∧ 249*feed s n ≤ c := by
  induction s generalizing n with
  | nil =>
    simp only [List.nil_append,validRows,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨q,c,_,e⟩ := carryRows_ok _ ((2^5*n+x)/3) ok.2 hp
    have a := adds_gaps 5 n (trit_add _ _ ok.1 e)
    refine ⟨_,_,a,?_⟩
    change 249*n ≤ 7*(31*n)+(32*n+(32*n+x)/3+c)
    omega
  | cons a s ih =>
    rcases a with ⟨g,t⟩
    simp only [List.cons_append,validRows,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨q,c,e,h⟩ := ih ((2^g*n+t)/3) ok.2
    refine ⟨_,_,adds_gaps g n (trit_add _ _ ok.1 e),?_⟩
    rw [feed];omega

def lead : Rows := cut162377096645.take 59
def rest : Rows := cut162377096645.drop 60

theorem layout : cut162377096645 = lead ++ (5,1)::rest := by decide +kernel

theorem credit : Key 324754193317 (249*feed lead 1) := by
  have h : lead = (162377096645,1)::lead.tail := by decide +kernel
  rw [h]
  exact leverage _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

theorem min_sweep {p q c} (hp : Core p) (a : Sweep (openRows cut162377096645 0 p) q c) :
    Key 324754193317 c := by
  have e := cut_valid
  rw [layout] at e a
  obtain ⟨y,d,b,h⟩ := payment _ _ _ 1 hp e
  have m := (one_sweep b).unique a
  exact Nat.le_trans credit (m.1 ▸ h)

end SevenDelay

open Seven.Counter

private theorem raw_path {n x y} (a : Path n x y) :
    multiStep target_tm (embed x) n = some (embed y) := by
  induction a with
  | refl => rfl
  | go e _ ih =>
    rw [multiStep_succ, commute]
    unfold Seven.sevenTM
    rw [e]
    exact ih

/-- This bound includes the fixed moves after the final carry sweep. -/
def pastSweep (k n : Nat) := 2^k + 1948525161073 ≤ n

private theorem lower {n t c : Nat} (h : SevenDelay.Key n c) :
    pastSweep n (t + (c + 1948525161071 + 2)) := by
  unfold pastSweep
  rw [Nat.add_assoc c]
  exact Nat.le_trans (Nat.add_le_add_right h 1948525161073) (Nat.le_add_left _ _)

/-- Successful moves before the first undefined transition, from the blank tape.
The exponent stays symbolic. -/
theorem delay_from_blank : ∃ n y, pastSweep 324754193317 n ∧
    multiStep target (init []) n = some y ∧ BusyBeaver.step target y = none := by
  have table : target = target_tm := by
    funext q s
    fin_cases q <;> fin_cases s <;> rfl
  rw [table]
  obtain ⟨tail, core, run⟩ :=
    Seven.splice_reaches Seven.all_regular_intervals Seven.initTail Seven.initTail_ok
  have reached := reaches (Seven.blank_to_event0_pre.trans run)
  rw [embed_blank] at reached
  have view : Seven.configOfRows Seven.event95_pre tail =
      lastEntry (openRows Seven.hidden95 0 tail) := by
    unfold Seven.configOfRows
    rw [Seven.event95_view, Seven.rows_append]
    rfl
  rw [view] at reached
  obtain ⟨t, h⟩ := reached
  have hp := Seven.rows_core Seven.hidden95 (by decide +kernel) core
  obtain ⟨q,r,c,_,s,a,_,b,e⟩ := terminal_cut hp
  refine ⟨t + (c + 1948525161071 + 2), embed (Seven.eval (Seven.next (danger q r))),
    lower (t := t) (SevenDelay.min_sweep hp s), ?_, ?_⟩
  · rw [multiStep_add, h, Option.bind_some]
    exact raw_path (a.trans b)
  · rw [commute, Seven.sevenTM, e]
    rfl

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
