/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenSpliceSpec

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenBasis`

Counter calculus for the zipper model.

`Counter.Path n x y` is a run of exactly `n` steps. `Adds`, `Credit`, `Exit`, `Owes`, `scale`,
`carryRows` and `exp2m` give the arithmetic of the counters that the run increments and of the
carries between rows. The finite-exception language (`mount`, `localPay`, `relayTest_ok`) checks
short fragments at a wall without reading past their edges, `recover_401` and `recover_459` are two
of its concrete relays, and `seed400_*` is the concrete data that `SevenBoot401` uses to start the
run. All statements are about `Seven.step`; finite checks use `decide +kernel`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
open S Mode
inductive Pos : C → C → Prop where
  | one {x y} : step x = some y → Pos x y
  | more {x y v} : step x = some y → Pos y v → Pos x v

def Ready (x : C) := ∃ y, step x = some y
def IsNotHalt (x : C) := Ready x ∧ ∀ y, Pos x y → Ready y

theorem Pos.trans {x y v} (a : Pos x y) (b : Pos y v) : Pos x v := by
  induction a with
  | one h => exact .more h b
  | more h _ ih => exact .more h (ih b)

theorem Pos.ready {x y} (a : Pos x y) : Ready x := by
  cases a with
  | one h => exact ⟨_,h⟩
  | more h _ => exact ⟨_,h⟩

theorem IsNotHalt.after {x y} (h : IsNotHalt x) (a : Pos x y) : IsNotHalt y :=
  ⟨h.2 y a, fun v b => h.2 v (a.trans b)⟩

/-- Positive-step invariant closure without a uniform bound on the return time. -/
theorem invariant (I : C → Prop)
    (cl : ∀ x, I x → ∃ y, Pos x y ∧ I y) (x : C) (hx : I x) : IsNotHalt x := by
  let J := fun v => ∃ w, Pos v w ∧ I w
  have advance : ∀ {v w}, J v → step v = some w → J w := by
    rintro v w ⟨a,p,ha⟩ h
    cases p with
    | one e => rw [h] at e; cases e; exact cl _ ha
    | more e r => rw [h] at e; cases e; exact ⟨_,r,ha⟩
  have arrive : ∀ {v w}, Pos v w → J v → J w := by
    intro v w p
    induction p with
    | one e => exact fun h => advance h e
    | more e _ ih => exact fun h => ih (advance h e)
  have ok : ∀ {v}, J v → Ready v := by
    rintro v ⟨_,e,_⟩; exact e.ready
  exact ⟨ok (cl _ hx), fun _ p => ok (arrive p (cl _ hx))⟩

/-- Only two scanning modes, a translated left ray and one explicit failing outcome. -/
inductive Node where
  | a (l r : W) | b (l r : W) | ray (r : W) | dead (l r : W)
open Node

def eval : Node → C
  | a l r => ⟨ar,l,r⟩
  | b l r => ⟨br,l,r⟩
  | ray r => ⟨bl,[],r⟩
  | dead l r => ⟨al,u::l,r⟩

def live : Node → Prop | dead _ _ => False | _ => True

def clean : W → Prop
  | [] => True
  | d::r | f::r => clean r
  | t::r => (hd r = d ∨ hd r = f) ∧ clean r
  | _ => False

def valid : Node → Prop
  | a _ r | b _ r | ray r => clean r
  | dead _ _ => False

def LA : W → W → Node
  | [],r => b [u] r
  | z::l,r => b (u::l) r
  | u::l,r => dead l r
  | d::l,r => a (t::l) r
  | t::l,r => LA l (d::r)
  | f::l,r => b (d::l) r

def LB : W → W → Node
  | [],r => ray r
  | z::l,r => LB l (d::r)
  | u::l,r => LA l (t::r)
  | d::l,r => LB l (f::r)
  | t::l,r => a (f::l) r
  | f::l,r => a (z::l) r

def next : Node → Node
  | a l [] => b (u::l) []
  | a l (d::r) => a (t::l) r
  | a l (t::r) => LA l (d::r)
  | a l (f::r) => b (d::l) r
  | b l [] => LB l [d]
  | b l (d::r) => LB l (f::r)
  | b l (t::r) => a (f::l) r
  | b l (f::r) => a (z::l) r
  | ray r => ray (d::r)
  | s => s

def start := b [u] []
theorem boot : step blank = some (eval start) := rfl

def OK (v : Node) := valid v ∨ step (eval v) = none

def Star (x y : C) := x = y ∨ Pos x y
theorem chain {x y z : C} (e : step x = some y) (p : Star y z) : Pos x z := by
  cases p with
  | inl r => cases r; exact .one e
  | inr r => exact .more e r

theorem leftA (l r : W) (h : clean r) :
    Star ⟨al,l,r⟩ (eval (LA l r)) ∧ OK (LA l r) := by
  induction l generalizing r with
  | nil => exact ⟨.inr (.one rfl), .inl h⟩
  | cons x xs ih =>
    cases x with
    | z => exact ⟨.inr (.one rfl), .inl h⟩
    | u => exact ⟨.inl rfl, .inr rfl⟩
    | d => exact ⟨.inr (.one rfl), .inl h⟩
    | f => exact ⟨.inr (.one rfl), .inl h⟩
    | t => exact ⟨.inr (chain rfl (ih (d::r) h).1), (ih (d::r) h).2⟩

theorem leftB (l r : W) (h : clean (t::r)) :
    Star ⟨bl,l,r⟩ (eval (LB l r)) ∧ OK (LB l r) := by
  induction l generalizing r with
  | nil => exact ⟨.inl rfl, .inl h.2⟩
  | cons x xs ih =>
    cases x with
    | z =>
      have p := ih (d::r) ⟨.inl rfl, h.2⟩
      exact ⟨.inr (chain rfl p.1), p.2⟩
    | u =>
      have p := leftA xs (t::r) h
      exact ⟨.inr (chain rfl p.1), p.2⟩
    | d =>
      have p := ih (f::r) ⟨.inr rfl, h.2⟩
      exact ⟨.inr (chain rfl p.1), p.2⟩
    | t => exact ⟨.inr (.one rfl), .inl h.2⟩
    | f => exact ⟨.inr (.one rfl), .inl h.2⟩

/-- Exact, nonempty forward simulation including the possible halt branch. -/
theorem closed (v : Node) (h : valid v) : Pos (eval v) (eval (next v)) ∧ OK (next v) := by
  cases v with
  | a l r =>
    cases r with
    | nil => exact ⟨.one rfl, .inl h⟩
    | cons x r =>
      cases x with
      | z | u => exact False.elim h
      | d | f => exact ⟨.one rfl, .inl h⟩
      | t =>
        have p := leftA l (d::r) h.2
        exact ⟨chain rfl p.1,p.2⟩
  | b l r =>
    cases r with
    | nil =>
      have p := leftB l [d] ⟨.inl rfl,trivial⟩
      exact ⟨chain rfl p.1,p.2⟩
    | cons x r =>
      cases x with
      | z | u => exact False.elim h
      | t => exact ⟨.one rfl, .inl h.2⟩
      | f => exact ⟨.one rfl, .inl h⟩
      | d =>
        have p := leftB l (f::r) ⟨.inr rfl,h⟩
        exact ⟨chain rfl p.1,p.2⟩
  | ray r => exact ⟨.one rfl,.inl h⟩
  | dead _ _ => exact False.elim h

def orbit : Nat → Node
  | 0 => start
  | n+1 => next (orbit n)

theorem orbit_prefix (h : IsNotHalt blank) (n : Nat) :
    valid (orbit n) ∧ Pos blank (eval (orbit n)) := by
  induction n with
  | zero => exact ⟨trivial, .one boot⟩
  | succ n ih =>
    have k := closed _ ih.1
    have p := ih.2.trans k.1
    refine ⟨?_,p⟩
    cases k.2 with
    | inl g => exact g
    | inr e =>
      obtain ⟨_,he⟩ := h.2 _ p
      rw [e] at he
      contradiction

/-- Unconditional equivalence, not an assumption that the guard is always satisfied. -/
theorem criterion : IsNotHalt blank ↔ ∀ n, valid (orbit n) := by
  constructor
  · exact fun h n => (orbit_prefix h n).1
  · intro h
    refine invariant (fun c => c = blank ∨ ∃ n, c = eval (orbit n)) ?_ blank (.inl rfl)
    rintro x (rfl | ⟨n,rfl⟩)
    · exact ⟨_,.one boot,.inr ⟨0,rfl⟩⟩
    · exact ⟨_,(closed _ (h n)).1,.inr ⟨n+1,rfl⟩⟩

theorem ray_nonhalt (r : W) : IsNotHalt (eval (ray r)) := by
  refine invariant (fun c => ∃ w, c = eval (ray w)) ?_ _ ⟨r,rfl⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨eval (ray (d::w)), .one rfl, _, rfl⟩

def push (x : S) : Nat → W → W
  | 0,l => l
  | n+1,l => x :: push x n l

/-- 2^k 3 is an exact right excursion of 2k+1 steps, followed by the left sweep. -/
theorem excursion (k : Nat) (l r : W) :
    Pos ⟨ar,l,push d k (t::r)⟩ ⟨al,l,push d (k+1) r⟩ := by
  induction k generalizing l with
  | zero => exact .one rfl
  | succ k ih =>
    exact .more rfl ((ih (t::l)).trans (.one rfl))

/-- `3*1` on the left is precisely the failure test for LA. -/
def trap : W → Prop
  | t::l => trap l
  | u::_ => True
  | _ => False

def trapB : W → Prop
  | z::l | d::l => trapB l
  | u::l => trap l
  | _ => False

def risk : Node → Prop
  | a l (t::_) => trap l
  | b l [] | b l (d::_) => trapB l
  | _ => False

theorem exact_guard (l r : W) (h : clean r) : valid (LA l r) ↔ ¬trap l := by
  induction l generalizing r with
  | nil => exact ⟨fun _ f0 => f0, fun _ => h⟩
  | cons x l ih =>
    cases x with
    | t => exact ih (d::r) h
    | u => exact ⟨fun f0 _ => f0,fun g => g trivial⟩
    | _ => exact ⟨fun _ f0 => f0, fun _ => h⟩

theorem exact_guardB (l r : W) (h : clean (t::r)) : valid (LB l r) ↔ ¬trapB l := by
  induction l generalizing r with
  | nil => exact ⟨fun _ f0 => f0,fun _ => h.2⟩
  | cons x l ih =>
    cases x with
    | z => exact ih (d::r) ⟨.inl rfl,h.2⟩
    | d => exact ih (f::r) ⟨.inr rfl,h.2⟩
    | u => exact exact_guard l (t::r) h
    | t | f => exact ⟨fun _ f0 => f0,fun _ => h.2⟩

theorem test (v : Node) (hv : valid v) : valid (next v) ↔ ¬risk v := by
  cases v with
  | a l r =>
    cases r with
    | nil => exact ⟨fun _ f0 => f0,fun _ => hv⟩
    | cons x r =>
      cases x with
      | t => exact exact_guard l (d::r) hv.2
      | z | u => exact False.elim hv
      | d | f => exact ⟨fun _ f0 => f0,fun _ => hv⟩
  | b l r =>
    cases r with
    | nil => exact exact_guardB l [d] ⟨.inl rfl,trivial⟩
    | cons x r =>
      cases x with
      | d => exact exact_guardB l (f::r) ⟨.inr rfl,hv⟩
      | t => exact ⟨fun _ f0 => f0,fun _ => hv.2⟩
      | z | u => exact False.elim hv
      | f => exact ⟨fun _ f0 => f0,fun _ => hv⟩
  | ray r => exact ⟨fun _ f0 => f0,fun _ => hv⟩
  | dead _ _ => exact False.elim hv

theorem reduction : IsNotHalt blank ↔ ∀ n, ¬risk (orbit n) := by
  constructor
  · intro h n
    exact (test _ (criterion.mp h n)).mp (criterion.mp h (n+1))
  · intro h
    apply criterion.mpr
    intro n
    induction n with
    | zero => exact trivial
    | succ n ih => exact (test _ ih).mpr (h n)

/-- Reachable, concrete blank-start macro positions. -/
theorem first_return : orbit 4 = b [u,t,f,u] [] := rfl
end Seven

/- Arithmetic counter calculus for BB(2,5) #07. Stacks are still nearest first; printed tape
   words in comments use physical left-to-right order. All times are raw TM times. -/
namespace Seven.Counter
open S Mode
def B (p r : W) : C := ⟨br,p,r⟩
def X (p r : W) : C := ⟨al,p,r⟩
def Y (p r : W) : C := ⟨bl,p,r⟩


def pairs : Nat → W → W
  | 0,r => r
  | k+1,r => f::d::pairs k r

def run : Nat → C → Option C
  | 0,c => some c
  | j+1,c => (step c).bind (run j)

inductive Path : Nat → C → C → Prop where
  | refl {c} : Path 0 c c
  | go {a b c j} : step a = some b → Path j b c → Path (j+1) a c

theorem Path.eq {j a b} (p : Path j a b) : run j a = some b := by
  induction p with
  | refl => rfl
  | go h _ ih => rw [run,h]; exact ih

theorem Path.trans {j k a b c} (p : Path j a b) (q : Path k b c) : Path (j+k) a c := by
  induction p with
  | refl => rw [Nat.zero_add]; exact q
  | go h _ ih => rw [Nat.succ_add]; exact .go h (ih q)

theorem Path.strict {j a b} (p : Path j a b) (h : 0 < j) : Pos a b := by
  induction p with
  | refl => contradiction
  | @go a b c j e p ih =>
    cases j with
    | zero => cases p; exact .one e
    | succ => exact .more e (ih (Nat.zero_lt_succ _))

/-- One carry enters in B-left and returns in A-right at the *same gap*;
    the physical gap can shift by one if the far-left anchor extends. -/
def Sweep (p q : W) (cost : Nat) := ∀ r, Path cost (Y p r) (A q r)

inductive Adds : Nat → W → W → Nat → Prop where
  | nil (l) : Adds 0 l l 0
  | more {n p v q a b} : Sweep p v a → Adds n v q b → Adds (n+1) p q (a+b)

theorem Adds.split {n m p q cost} (h : Adds (n+m) p q cost) :
    ∃ v a b, Adds n p v a ∧ Adds m v q b ∧ cost = a+b := by
  induction n generalizing p cost with
  | zero => rw [Nat.zero_add] at h; exact ⟨p,0,cost,.nil p,h,(Nat.zero_add _).symm⟩
  | succ n ih =>
    rw [Nat.succ_add] at h
    cases h with
    | @more _ p v q a b s t =>
      obtain ⟨w,i,j,u₁,u₂,e⟩ := ih t
      exact ⟨w,a+i,j,.more s u₁,u₂,by omega⟩


theorem overflow {a p q} (h : Sweep p q a) : Sweep (z::p) (t::q) (a+2) := by
  intro r
  exact .go rfl ((h (d::r)).trans (.go rfl .refl))

/-- Base three with digit alphabet 3,4,0. One extra cell pushes floor((n+i)/3)
    carries to the left. This lemma is independent of the rest of the tape. -/
theorem trit_add (n i : Nat) (hi : i < 3) {p q cost}
    (h : Adds ((n+i)/3) p q cost) :
    Adds n (trit i::p) (trit ((n+i)%3)::q) (n+(n+i)/3+cost) := by
  induction n generalizing i p cost with
  | zero =>
    rw [Nat.zero_add,Nat.div_eq_of_lt hi] at h
    cases h
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]; exact .nil _
  | succ n ih =>
    match i with
    | 0 =>
      have g := ih 1 (by decide) h
      rw [show n+1+(n+1+0)/3+cost = 1+(n+(n+1)/3+cost) by omega]
      exact .more (fun r => .go rfl .refl) g
    | 1 =>
      have g := ih 2 (by decide) h
      rw [show n+1+(n+1+1)/3+cost = 1+(n+(n+2)/3+cost) by omega]
      exact .more (fun r => .go rfl .refl) g
    | j+2 =>
      have ej : j = 0 := by omega
      subst j
      rw [show (n+1+(0+2))/3 = (n+0)/3+1 by omega] at h
      cases h with
      | @more _ p v q a b s w =>
        rw [show (n+1+(0+2))%3 = (n+0)%3 by omega,
          show n+1+(n+1+(0+2))/3+(a+b) = (a+2)+(n+(n+0)/3+b) by omega]
        exact .more (overflow s) (ih 0 (by decide) w)

/-- A 20 gap doubles the demand. Seven local transitions per pair of carries. -/
theorem gap_sweep {p v q a b} (h : Sweep p v a) (g : Sweep v q b) :
    Sweep (gap p) (gap q) (7+(a+b)) := by
  intro r
  rw [show 7+(a+b) = (a+((b+2)+3))+2 by omega]
  exact .go rfl (.go rfl ((h (f::d::r)).trans
    (.go rfl (.go rfl (.go rfl ((g (f::f::r)).trans (.go rfl (.go rfl .refl))))))))

theorem gap_add (n : Nat) {p q cost} (h : Adds (2*n) p q cost) :
    Adds n (gap p) (gap q) (7*n+cost) := by
  induction n generalizing p cost with
  | zero => cases h; exact .nil _
  | succ n ih =>
    rw [Nat.mul_succ] at h
    cases h with
    | @more _ p v q a b s t =>
      cases t with
      | @more _ v w q i j s' t' =>
        rw [show 7*(n+1)+(a+(i+j)) = (7+(a+i))+(7*n+j) by omega]
        exact .more (gap_sweep s s') (ih t')

/-- Left extension: the root 1 densifies into 14 in three steps, creating
    the usual digit 1 (symbol 4). All further increments are ordinary carries. -/
def seed : Nat → Nat → W × Nat
  | 0,_ => ([u],0)
  | _+1,0 => ([u],0)
  | k+1,n+1 =>
    let b := seed k ((n+1)/3)
    (trit ((n+1)%3)::b.1,n+1+(n+1)/3+2+b.2)

theorem seed_ok (k n : Nat) (h : n ≤ k) : Adds n [u] (seed k n).1 (seed k n).2 := by
  induction k generalizing n with
  | zero =>
    have e : n = 0 := by omega
    subst n; exact .nil _
  | succ k ih =>
    cases n with
    | zero => exact .nil _
    | succ n =>
      have b := trit_add n 1 (by decide) (ih ((n+1)/3) (by omega))
      simp only [seed]
      rw [show n+1+(n+1)/3+2+(seed k ((n+1)/3)).2 =
        3+(n+(n+1)/3+(seed k ((n+1)/3)).2) by omega]
      exact .more (fun r => .go rfl (.go rfl (.go rfl .refl))) b

/-- A nested ternary register with doubling separators. A wall represents an
    arbitrary pending context, *not* a new root; a positive carry into it defers. -/
inductive Bank where
  | root
  | digit (i : Fin 3) (p : Bank)
  | sep (p : Bank)
  | wall (p : W)

def word : Bank → W
  | .root => [u]
  | .digit i b => trit i.val::word b
  | .sep b => gap (word b)
  | .wall p => p

def pack : W → Bank
  | [u] => .root
  | z::d::p => .sep (pack p)
  | z::p => .digit 2 (pack p)
  | t::p => .digit 0 (pack p)
  | f::p => .digit 1 (pack p)
  | p => .wall p

theorem unpack (p : W) : word (pack p) = p := by
  fun_induction pack p <;> simp_all only [word, gap] <;> rfl

def bill : Bank → Nat → Option (W × Nat)
  | .root,n => some (seed n n)
  | .digit i p,n =>
    let k := (n+i.val)/3
    (bill p k).map (fun b => (trit ((n+i.val)%3)::b.1,n+k+b.2))
  | .sep p,n => (bill p (2*n)).map (fun b => (gap b.1,7*n+b.2))
  | .wall p,n => if n = 0 then some (p,0) else none

theorem bill_ok (p : Bank) (n : Nat) {q c} (h : bill p n = some (q,c)) :
    Adds n (word p) q c := by
  induction p generalizing n q c with
  | root =>
    have g := seed_ok n n (Nat.le_refl n)
    change some (seed n n) = _ at h
    rw [Option.some.inj h] at g
    exact g
  | digit i p ih =>
    simp only [bill] at h
    cases e : bill p ((n+i.val)/3) with
    | none => rw [e] at h; contradiction
    | some v =>
      rcases v with ⟨w,a⟩
      rw [e] at h; cases h
      exact trit_add n _ i.isLt (ih _ e)
  | sep p ih =>
    simp only [bill] at h
    cases e : bill p (2*n) with
    | none => rw [e] at h; contradiction
    | some v =>
      rcases v with ⟨w,a⟩
      rw [e] at h; cases h
      exact gap_add n (ih _ e)
  | wall p =>
    cases n with
    | zero => cases h; exact .nil _
    | succ => contradiction

/-- A completely guarded prefix contains one root and no interior walls. -/

theorem Core.notTwo {p} (h : Core p) : hd p ≠ d := by
  cases h with
  | root | sep => intro e; contradiction
  | push i =>
    rcases i with ⟨_|_|_,_⟩ <;> intro e <;> contradiction

theorem seed_core (k n) : Core (seed k n).1 := by
  induction k generalizing n with
  | zero => exact .root
  | succ k ih =>
    cases n with
    | zero => exact .root
    | succ n => exact .push ⟨(n+1)%3,by omega⟩ (ih _)

theorem pack_digit (i : Fin 3) {p} (hp : Core p) :
    pack (trit i.val :: p) = .digit i (pack p) := by
  have hn := hp.notTwo
  rcases i with ⟨j,h⟩
  match j with
  | 0 | 1 => rfl
  | 2 =>
    cases p with
    | nil => rfl
    | cons x p => cases x <;> first | rfl | exact False.elim (hn rfl)
  | _+3 => omega

theorem core_total {p} (h : Core p) (n : Nat) :
    ∃ q c, bill (pack p) n = some (q,c) ∧ Core q := by
  induction h generalizing n with
  | root => exact ⟨_,_,rfl,seed_core n n⟩
  | @push p i hp ih =>
    obtain ⟨q,c,e,hq⟩ := ih ((n+i.val)/3)
    rw [pack_digit i hp,bill,e]
    exact ⟨_,_,rfl,.push ⟨(n+i.val)%3,by omega⟩ hq⟩
  | sep _ ih =>
    obtain ⟨q,c,e,hq⟩ := ih (2*n)
    rw [gap,pack,bill,e]
    exact ⟨_,_,rfl,.sep hq⟩

/-- 42 selects a carry, then emits a 20 gap. A42 runs three steps before
    calling the carry, including B-left on the newly written 2. -/
theorem pair_path {p q cost} (s : Sweep p q cost) (r) :
    Path (cost+5) (A p (f::d::r)) (A (gap q) r) :=
  .go rfl (.go rfl (.go rfl ((s (f::f::r)).trans (.go rfl (.go rfl .refl)))))

def demand : Nat → Nat
  | 0 => 0
  | k+1 => 2*demand k+1

def toll : Nat → Nat
  | 0 => 0
  | k+1 => toll k+7*demand k+5

theorem demand_pow (k) : demand k + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [demand,Nat.pow_succ,← ih]; omega

theorem toll_eq (k) : toll k + 2*k = 7*demand k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [toll,demand]; omega

theorem gaps_comm (k p) : gaps k (gap p) = gap (gaps k p) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg gap ih

theorem batch_path (k : Nat) {p q cost} (h : Adds (demand k) p q cost) (r : W) :
    Path (toll k + cost) (A p (pairs k r)) (A (gaps k q) r) := by
  induction k generalizing p q cost with
  | zero => cases h; exact .refl
  | succ k ih =>
    rw [demand] at h
    cases h with
    | @more _ p v q a b s t =>
      have g := (pair_path s (pairs k r)).trans (ih (gap_add _ t))
      rw [gaps_comm] at g
      rw [toll,show toll k+7*demand k+5+(a+b) = a+5+(toll k+(7*demand k+b)) by omega]
      exact g

/-- Exact positive-time transduction of a block of k nested returns. -/
theorem batch_eq (p : Bank) (k : Nat) {q cost} (h : bill p (2^k-1) = some (q,cost)) (r : W) :
    run (7*(2^k-1)-2*k+cost) (A (word p) (pairs k r)) = some (A (gaps k q) r) := by
  have d₀ := demand_pow k
  have e : 2^k-1 = demand k := by omega
  rw [e] at h ⊢
  rw [show 7*demand k-2*k = toll k by have := toll_eq k; omega]
  exact (batch_path k (bill_ok _ _ h) r).eq

end Seven.Counter

namespace Seven.Counter
open S Mode

theorem Path.of_run {n a b} (e : run n a = some b) : Path n a b := by
  induction n generalizing a with
  | zero => cases e; exact .refl
  | succ n ih =>
    rw [run] at e
    cases g : step a with
    | none => rw [g] at e; contradiction
    | some c => rw [g] at e; exact .go g (ih e)

theorem packed {p n q c} (e : bill (pack p) n = some (q,c)) : Adds n p q c := by
  have h := bill_ok _ _ e
  rw [unpack] at h; exact h

theorem one_sweep {p q a} (s : Adds 1 p q a) : Sweep p q a := by
  cases s with
  | more b c => cases c; exact b

/-- An instruction covers two, four-two or four-four. We fold arbitrary
    instruction strings *from the far end*. The cost and emitted word are
    functions only of the string, apart from one integer demand on the bank. -/
inductive Op where | shift | carry | space
open Op
abbrev Prog := List Op

def tape : Prog → W → W
  | [],r => r
  | shift::k,r => d::tape k r
  | carry::k,r => f::d::tape k r
  | space::k,r => f::f::tape k r

structure Price where
  need : Nat
  fee : Nat
  put : W → W

def fold : Prog → Price
  | [] => ⟨0,0,id⟩
  | shift::k =>
    let b := fold k
    ⟨b.need/3,1+b.fee+b.need+b.need/3,fun p => b.put (trit (b.need%3)::p)⟩
  | carry::k =>
    let b := fold k
    ⟨2*b.need+1,5+b.fee+7*b.need,fun p => b.put (gap p)⟩
  | space::k =>
    let b := fold k
    ⟨2*b.need,2+b.fee+7*b.need,fun p => b.put (gap p)⟩

theorem fold_path (k : Prog) {p q c} (h : Adds (fold k).need p q c) (r : W) :
    Path ((fold k).fee+c) (A p (tape k r)) (A ((fold k).put q) r) := by
  induction k generalizing p q c with
  | nil => cases h; exact .refl
  | cons op k ih =>
    cases op with
    | shift =>
      simp only [fold] at h ⊢
      have g := ih (trit_add (fold k).need 0 (by decide) h)
      rw [show 1+(fold k).fee+(fold k).need+(fold k).need/3+c =
        ((fold k).fee+((fold k).need+((fold k).need+0)/3+c))+1 by omega]
      exact .go rfl g
    | space =>
      simp only [fold] at h ⊢
      have g := ih (gap_add _ h)
      rw [show 2+(fold k).fee+7*(fold k).need+c =
        ((fold k).fee+(7*(fold k).need+c))+2 by omega]
      exact .go rfl (.go rfl g)
    | carry =>
      simp only [fold] at h ⊢
      cases h with
      | @more _ p v q a b s t =>
        rw [show 5+(fold k).fee+7*(fold k).need+(a+b) =
          a+5+((fold k).fee+(7*(fold k).need+b)) by omega]
        exact (pair_path s (tape k r)).trans (ih (gap_add _ t))

theorem interior_total {p} (hp : Core p) (k : Prog) (r : W) :
    ∃ q c, bill (pack p) (fold k).need = some (q,c) ∧ Core q ∧
      run ((fold k).fee+c) (A p (tape k r)) = some (A ((fold k).put q) r) := by
  obtain ⟨q,c,e,g⟩ := core_total hp (fold k).need
  exact ⟨q,c,e,g,(fold_path k (packed e) r).eq⟩

/-- Principal right extremum, physical tape P 4 20 A> at the right edge. -/
def back (p : W) (r : W) := X p (d::d::r)
def echo : W := [d,f,d]

theorem enter (p : W) : Path 20 (entry p) (Y p [f,f,d,f,f,t,d]) := Path.of_run rfl

theorem intro_path {p q c} (h : Adds 1 p q c) :
    Path (39+c) (entry p) (back q (tape [carry] echo)) := by
  rw [show 39+c = 20+(c+19) by omega]
  exact (enter p).trans (((one_sweep h) [f,f,d,f,f,t,d]).trans (Path.of_run rfl))

theorem echo_path (p : W) : Path 7 (A p echo) (entry p) := Path.of_run rfl

theorem back_gap (p r) : Path 6 (back (gap p) r) (back p (f::d::r)) := Path.of_run rfl

theorem back_trit (p r) : Path 1 (back (t::p) r) (back p (d::r)) := Path.of_run rfl

theorem back_stop (p r) : Path 3 (back (f::p) r) (Y p (f::f::d::r)) := Path.of_run rfl

/-- Borrow the adjacent W across an isolated zero and consume a pending 42.
    This case extends far beyond a suffix restricted to 3 and W. -/
theorem back_borrow (p r) : Path 21 (back (z::gap p) (f::d::r))
    (back p (d::f::d::f::f::r)) := Path.of_run rfl

theorem back_double (p r) : Path 11 (back (z::f::p) r) (A (gap (gap p)) r) :=
  Path.of_run rfl

abbrev Result := Option (W × Nat)
def bump (n : Nat) (o : Result) : Result := o.map (fun v => (v.1,n+v.2))

theorem bump_get {n o q c} (e : bump n o = some (q,c)) :
    ∃ a, o = some (q,a) ∧ c = n+a := by
  cases o with
  | none => contradiction
  | some v => rcases v with ⟨p,a⟩; cases e; exact ⟨a,rfl,rfl⟩

def finish (p : W) (k : Prog) (s : Nat) : Result :=
  (bill (pack p) ((fold k).need+s)).map (fun v => ((fold k).put v.1,(fold k).fee+v.2))

theorem finish_path {p k q c} (e : finish p k 0 = some (q,c)) (r : W) :
    Path c (A p (tape k r)) (A q r) := by
  unfold finish at e
  cases h : bill (pack p) ((fold k).need+0) with
  | none => rw [h] at e; contradiction
  | some v =>
    rcases v with ⟨u,a⟩
    rw [h] at e; cases e
    exact fold_path k (packed h) r

theorem finish_sweep {p k q c} (e : finish p k 1 = some (q,c)) (r : W) :
    Path c (Y p (tape k r)) (A q r) := by
  unfold finish at e
  cases h : bill (pack p) ((fold k).need+1) with
  | none => rw [h] at e; contradiction
  | some v =>
    rcases v with ⟨u,a⟩
    rw [h] at e; cases e
    cases packed h with
    | @more _ p v q a b s t =>
      rw [show (fold k).fee+(a+b) = a+((fold k).fee+b) by omega]
      exact (s (tape k r)).trans (fold_path k t r)

/-- Arithmetic parser for an aligned marker. None means *defer*, never halt. -/
def cross : W → Prog → Result
  | z::d::p, k => bump 6 (cross p (carry::k))
  | t::p, k => bump 1 (cross p (shift::k))
  | f::p, k => bump 3 (finish p (space::shift::k) 1)
  | z::z::d::p, carry::k => bump 21 (cross p (shift::carry::space::k))
  | z::f::p, k => bump 11 (finish (gap (gap p)) k 0)
  | _,_ => none

theorem cross_path (p k) {q c} (h : cross p k = some (q,c)) (r : W) :
    Path c (back p (tape k r)) (A q r) := by
  fun_induction cross p k generalizing c with
  | case1 p k ih =>
    obtain ⟨a,e,rfl⟩ := bump_get h
    exact (back_gap p _).trans (ih e)
  | case2 p k ih =>
    obtain ⟨a,e,rfl⟩ := bump_get h
    exact (back_trit p _).trans (ih e)
  | case3 p k =>
    obtain ⟨a,e,rfl⟩ := bump_get h
    exact (back_stop p _).trans (finish_sweep e r)
  | case4 p k ih =>
    obtain ⟨a,e,rfl⟩ := bump_get h
    exact (back_borrow p _).trans (ih e)
  | case5 p k =>
    obtain ⟨a,e,rfl⟩ := bump_get h
    exact (back_double p _).trans (finish_path e r)
  | case6 => contradiction

def jump (p : W) : Result := do
  let b ← bill (pack p) 1
  bump (39+b.2+7) (cross b.1 [carry])

theorem jump_path {p q c} (e : jump p = some (q,c)) :
    0 < c ∧ Path c (entry p) (entry q) := by
  unfold jump at e
  cases h : bill (pack p) 1 with
  | none => rw [h] at e; contradiction
  | some v =>
    rcases v with ⟨w,t₀⟩
    rw [h] at e
    change bump (39+t₀+7) (cross w [carry]) = _ at e
    obtain ⟨a,hc,rfl⟩ := bump_get e
    constructor
    · omega
    · rw [show 39+t₀+7+a = 39+t₀+(a+7) by omega]
      exact (intro_path (packed h)).trans ((cross_path _ _ hc echo).trans (echo_path q))

theorem return_eq {p q c} (e : jump p = some (q,c)) :
    0 < c ∧ run c (entry p) = some (entry q) := ⟨(jump_path e).1,(jump_path e).2.eq⟩

end Seven.Counter

namespace Seven.Counter
open S Mode Op

theorem adds_gaps (k n : Nat) {p q c} (h : Adds (2^k*n) p q c) :
    Adds n (gaps k p) (gaps k q) (7*(demand k*n)+c) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h
    rw [demand,Nat.zero_mul,Nat.mul_zero,Nat.zero_add]; exact h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    have e := gap_add n (ih (2*n) h)
    rw [demand, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (demand k), Nat.mul_assoc (demand k) 2 n]
    rw [show 7*(demand k*(2*n)+n)+c = 7*n+(7*(demand k*(2*n))+c) by omega]
    exact e

theorem back_gaps (k : Nat) (p r) : Path (6*k) (back (gaps k p) r) (back p (pairs k r)) := by
  induction k generalizing r with
  | zero => exact .refl
  | succ k ih =>
    have e : pairs k (f::d::r) = pairs (k+1) r := by
      clear ih
      induction k with
      | zero => rfl
      | succ _ h => exact congrArg (fun w => f::d::w) h
    rw [show 6*(k+1) = 6+6*k by omega, ← e]
    exact (back_gap _ _).trans (ih _)

theorem pow_even (j : Nat) : 2^(2*j)%3 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,Nat.pow_succ,Nat.pow_succ]; omega

theorem pow_odd (j : Nat) : 2^(2*j+1)%3 = 2 := by
  rw [Nat.pow_succ]; have := pow_even j; omega

theorem adds_split_one {a b p q c} (h : Adds (a+(b+1)) p q c) :
    ∃ w v i j k, Adds a p w i ∧ Sweep w v j ∧ Adds b v q k ∧ c = i+(j+k) := by
  obtain ⟨w,i,j,h₀,h₁,h₂⟩ := h.split
  cases h₁ with
  | more s t => exact ⟨_,_,_,_,_,h₀,s,t,h₂⟩

theorem from_stop (k : Nat) {p v q a b} (s : Sweep p v a)
    (h : Adds (2*(demand k/3)) v q b) (r) :
    Path (a+6+(toll k+(demand k+8*(demand k/3)+b)))
      (back (f::p) (pairs k r)) (A (gaps k (trit (demand k%3)::gap q)) r) := by
  have head : Path (a+6) (back (f::p) (pairs k r)) (A (t::gap v) (pairs k r)) := by
    rw [show a+6 = 3+(a+3) by omega]
    exact (back_stop _ _).trans ((s _).trans (Path.of_run rfl))
  have e := trit_add (demand k) 0 (by decide) (gap_add _ h)
  rw [show demand k+8*(demand k/3)+b = demand k+(demand k+0)/3+(7*(demand k/3)+b) by omega]
  exact head.trans (batch_path k e r)

theorem Path.retime {a b n m} (h : Path n a b) (e : n = m) : Path m a b := e ▸ h

def evenDemand (k : Nat) := 2^k/3+(2*(demand (k+1)/3)+1)
def evenCost (k : Nat) := 52+6*k+7*demand k+2^k+2^k/3+toll (k+1)+demand (k+1)+8*(demand (k+1)/3)

/-- Entire even subfamily: when the visible tail is 3 W^(2j) 4 W, the
    marker provably stops before the unknown prefix. One affine carry demand
    determines the *whole* next extremum, including its raw-time clock. -/
theorem even_path (j : Nat) {p q c} (h : Adds (evenDemand (2*j)) p q c) :
    Path (evenCost (2*j)+c) (entry (gaps (2*j) (t::p)))
      (entry (gaps (2*j+1) (f::gap q))) := by
  let k := 2*j
  have even : 2^k%3 = 1 := pow_even j
  have odd : demand (k+1)%3 = 1 := by
    have : 2^(k+1)%3 = 2 := pow_odd j
    have := demand_pow (k+1); omega
  obtain ⟨w,v,a,b,g,ha,hb,hg,hc⟩ := adds_split_one h
  have s := trit_add (2^k) 0 (by decide) ha
  rw [Nat.add_zero,even] at s
  rw [← Nat.mul_one (2^k)] at s
  have t₀ := intro_path (adds_gaps k 1 s)
  have t₁ := back_gaps k (f::w) (tape [carry] echo)
  have e : pairs k (tape [carry] echo) = pairs (k+1) echo := by
    suffices ∀ n, pairs n (tape [carry] echo) = pairs (n+1) echo from this k
    intro n; induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun xs => f::d::xs) ih
  rw [e] at t₁
  have t₂ := from_stop (k+1) hb hg echo
  rw [odd] at t₂
  have res := ((t₀.trans t₁).trans t₂).trans (echo_path _)
  change Path (evenCost k+c) _ _
  unfold evenCost
  simp only [Nat.mul_one] at res
  exact res.retime (by omega)

theorem even_total (j : Nat) {p} (hp : Core p) :
    ∃ q c, Core q ∧ bill (pack p) (evenDemand (2*j)) = some (q,c) ∧
      run (evenCost (2*j)+c) (entry (gaps (2*j) (t::p))) =
        some (entry (gaps (2*j+1) (f::gap q))) := by
  obtain ⟨q,c,e,g⟩ := core_total hp (evenDemand (2*j))
  exact ⟨q,c,g,e,(even_path j (packed e)).eq⟩

def oddDemand (k : Nat) := (2^k+1)/3
def oddCost (k : Nat) := 40+6*k+7*demand k+2^k+oddDemand k

theorem odd_path (j : Nat) {p q c} (h : Adds (oddDemand (2*j+1)) p q c) :
    Path (oddCost (2*j+1)+c) (entry (gaps (2*j+1) (f::p)))
      (back q (d::pairs (2*j+2) echo)) := by
  let k := 2*j+1
  have odd : 2^k%3 = 2 := pow_odd j
  have s := trit_add (2^k) 1 (by decide) h
  rw [show (2^k+1)%3 = 0 by omega, ← Nat.mul_one (2^k)] at s
  have a := intro_path (adds_gaps k 1 s)
  have b := back_gaps k (t::q) (tape [carry] echo)
  have e : pairs k (tape [carry] echo) = pairs (k+1) echo := by
    suffices ∀ n, pairs n (tape [carry] echo) = pairs (n+1) echo from this k
    intro n; induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun xs => f::d::xs) ih
  rw [e] at b
  have res := (a.trans b).trans (back_trit _ _)
  change Path (oddCost k+c) _ _
  unfold oddCost oddDemand
  simp only [Nat.mul_one] at res
  exact res.retime (by omega)

/-- Odd inputs transmit the test to the next layer, with an exactly known
    continuation. A prefix that passes this point is not automatically safe. -/
theorem odd_total (j : Nat) {p} (hp : Core p) :
    ∃ q c, Core q ∧ bill (pack p) (oddDemand (2*j+1)) = some (q,c) ∧
      run (oddCost (2*j+1)+c) (entry (gaps (2*j+1) (f::p))) =
        some (back q (d::pairs (2*j+2) echo)) := by
  obtain ⟨q,c,e,g⟩ := core_total hp (oddDemand (2*j+1))
  exact ⟨q,c,g,e,(odd_path j (packed e)).eq⟩

end Seven.Counter

namespace Seven.Counter
open S Mode Op

/-- A simultaneous inverse construction. The inputs differ in one remote
    trit only; after m increments their k low trits are all zero (symbol 3). -/
theorem inverse_pair (k m : Nat) (bound : m ≤ k+1) :
    ∃ (w : W) (a b : S) (i j : Nat), w.length = k ∧ a ≠ b ∧
      Core (w ++ [a,u]) ∧ Core (w ++ [b,u]) ∧
      Adds m (w ++ [a,u]) (push t k [f,u]) i ∧
      Adds m (w ++ [b,u]) (push t k [z,u]) j := by
  induction k generalizing m with
  | zero =>
    match m with
    | 0 => exact ⟨[],f,z,0,0,rfl,by intro e; contradiction,.push 1 .root,.push 2 .root,.nil _,.nil _⟩
    | 1 => exact ⟨[],t,f,1,1,rfl,by intro e; contradiction,.push 0 .root,.push 1 .root,
        .more (fun r => .go rfl .refl) (.nil _),.more (fun r => .go rfl .refl) (.nil _)⟩
    | _+2 => omega
  | succ k ih =>
    let d₀ := (3-m%3)%3
    have hd₀ : d₀ < 3 := by unfold d₀; omega
    have ez : (m+d₀)%3 = 0 := by unfold d₀; omega
    obtain ⟨w,a,b,i,j,l,diff,ca,cb,ha,hb⟩ := ih ((m+d₀)/3) (by omega)
    have pa := trit_add m d₀ hd₀ ha
    have pb := trit_add m d₀ hd₀ hb
    rw [ez] at pa pb
    exact ⟨trit d₀::w,a,b,_,_,by rw [List.length_cons,l],diff,
      .push ⟨d₀,hd₀⟩ ca,.push ⟨d₀,hd₀⟩ cb,pa,pb⟩

theorem back_zeros (k : Nat) (p r) : Path k (back (push t k p) r) (back p (push d k r)) := by
  induction k generalizing p with
  | zero => exact .refl
  | succ k ih =>
    have e : ∀ n, push t n (t::p) = push t (n+1) p := by
      intro n; induction n with
      | zero => rfl
      | succ n h => exact congrArg (fun xs => t::xs) h
    rw [← e k]
    exact (ih _).trans (back_trit _ _)

def zeros : Nat → Prog → Prog
  | 0,k => k
  | n+1,k => shift :: zeros n k

def ones : Nat → Prog
  | 0 => []
  | n+1 => carry :: ones n

theorem continuation (k n : Nat) (r) :
    tape (zeros k (ones n)) r = push d k (pairs n r) := by
  induction k with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun xs => f::d::xs) ih
  | succ k ih => exact congrArg (fun xs => d::xs) ih

theorem stop_returns (k n) :
    ∃ q c, Path c (back (push t k [f,u]) (d::pairs n echo)) (entry q) := by
  let l := space::shift::zeros (k+1) (ones n)
  obtain ⟨q,c,h,_⟩ := core_total Core.root ((fold l).need+1)
  have r : finish [u] l 1 = some ((fold l).put q,(fold l).fee+c) := by
    unfold finish; rw [h]; rfl
  have ret := (finish_sweep r echo).trans (echo_path _)
  have e : tape l echo = f::f::d::push d k (d::pairs n echo) := by
    unfold l
    rw [tape,tape,continuation]
    have e : ∀ i, push d i (d::pairs n echo) = push d (i+1) (pairs n echo) := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => exact congrArg (fun xs => d::xs) ih
    rw [e k]
  rw [e] at ret
  exact ⟨_,_,(back_zeros k _ _).trans ((back_stop _ _).trans ret)⟩

theorem back_dies (k r) :
    ∃ v c, Path c (back (push t k [z,u]) r) (eval v) ∧ risk v ∧ step (eval (next v)) = none := by
  exact ⟨.b [u,u] (d::d::push d k r),k+1,
    (back_zeros k _ _).trans (.go rfl .refl),trivial,rfl⟩

/-- For every odd gap count, no bounded near-head prefix test suffices on
    the Core language. These are counterfactual entries, not blank witnesses. -/
theorem tail_obstruction (j bound : Nat) :
    ∃ (w : W) (a b : S) (q : W) (i : Nat) (v : Node) (h : Nat), bound ≤ w.length ∧ a ≠ b ∧
      Core (w ++ [a,u]) ∧ Core (w ++ [b,u]) ∧
      run i (entry (gaps (2*j+1) (f::(w ++ [a,u])))) = some (entry q) ∧
      run h (entry (gaps (2*j+1) (f::(w ++ [b,u])))) = some (eval v) ∧
      risk v ∧ step (eval (next v)) = none := by
  let m := oddDemand (2*j+1)
  obtain ⟨w,a,b,x,y,e,diff,ca,cb,hx,hy⟩ := inverse_pair (m+bound) m (by omega)
  obtain ⟨q,i,good⟩ := stop_returns (m+bound) (2*j+2)
  obtain ⟨v,h,bad,risk₀,halt⟩ := back_dies (m+bound) (d::pairs (2*j+2) echo)
  exact ⟨w,a,b,q,_,v,_,by omega,diff,ca,cb,((odd_path j hx).trans good).eq,
    ((odd_path j hy).trans bad).eq,risk₀,halt⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- A visible suffix above an arbitrary opaque-to-the-simulator clean core.
    Height counts real trits, not separators. -/
inductive Window where
  | endcap
  | tr (i : Fin 3) (a : Window)
  | sep (a : Window)

def height : Window → Nat
  | .endcap => 0
  | .tr _ a => height a + 1
  | .sep a => height a

def glue : Window → W → W
  | .endcap,p => p
  | .tr i a,p => trit i.val::glue a p
  | .sep a,p => gap (glue a p)

def low : Window → Nat → Window
  | .endcap,_ => .endcap
  | .tr i a,n => .tr ⟨(n+i.val)%3,by omega⟩ (low a ((n+i.val)/3))
  | .sep a,n => .sep (low a (2*n))

theorem low_height (a n) : height (low a n) = height a := by
  induction a generalizing n with
  | endcap => rfl
  | tr _ _ ih | sep _ ih => simp only [low,height,ih]

theorem low_period (a : Window) (n j : Nat) :
    low a (n+3^height a*j) = low a n := by
  induction a generalizing n j with
  | endcap => rfl
  | sep a ih =>
    rw [low,low,height,Nat.mul_add,← Nat.mul_assoc 2 (3^height a),Nat.mul_comm 2 (3^height a),
      Nat.mul_assoc (3^height a),ih]
  | tr i a ih =>
    have h : 3^height (.tr i a)*j = 3*(3^height a*j) := by
      rw [height,Nat.pow_succ,Nat.mul_comm (3^height a) 3,Nat.mul_assoc]
    simp only [low,h]
    rw [show (n+3*(3^height a*j)+i.val)/3 = (n+i.val)/3+3^height a*j by omega,ih]
    congr 1
    apply Fin.ext; dsimp; omega

theorem low_mod (a : Window) (n : Nat) : low a (n%3^height a) = low a n := by
  have g := low_period a (n%3^height a) (n/3^height a)
  rw [Nat.mod_add_div] at g; exact g.symm

theorem low_spec (a : Window) (n : Nat) {p} (hp : Core p) :
    ∃ q c, Core q ∧ Adds n (glue a p) (glue (low a n) q) c := by
  induction a generalizing n with
  | endcap =>
    obtain ⟨q,c,e,h⟩ := core_total hp n
    exact ⟨q,c,h,packed e⟩
  | tr i a ih =>
    obtain ⟨q,c,h,t⟩ := ih ((n+i.val)/3)
    exact ⟨q,_,h,trit_add _ _ i.isLt t⟩
  | sep a ih =>
    obtain ⟨q,c,h,t⟩ := ih (2*n)
    exact ⟨q,_,h,gap_add _ t⟩

/-- In particular a modular projected run cannot get a false carry digit.
    This is a contextual theorem, not a proof that any bounded window suffices forever. -/
theorem projected_batch (k) (a : Window) {p} (hp : Core p) (r) :
    ∃ q c, Core q ∧ run (toll k+c) (A (glue a p) (pairs k r)) =
      some (A (gaps k (glue (low a (demand k % 3^height a)) q)) r) := by
  rw [low_mod]
  obtain ⟨q,c,h,g⟩ := low_spec a (demand k) hp
  exact ⟨q,c,h,(batch_path k g r).eq⟩

end Seven.Counter

namespace Seven.Counter
open S Mode Op

/-- Maximal token prefix. Left-over 3 markers are intentionally not rounded
    to instruction boundaries. -/
def parse : W → Prog × W
  | d::r => let a := parse r; (shift::a.1,a.2)
  | f::d::r => let a := parse r; (carry::a.1,a.2)
  | f::f::r => let a := parse r; (space::a.1,a.2)
  | r => ([],r)

theorem parse_ok (r) : tape (parse r).1 (parse r).2 = r := by
  fun_induction parse r <;> simp_all +zetaDelta only [tape]

/-- The exact kernel is complete even at unaligned markers, which need not
    be closed under the fast single-extremum formula. -/
structure Leap (x : C) where
  dst : C
  ticks : Nat
  steep : 0 < ticks
  sound : Path ticks x dst

def launch (p) : Leap (entry p) :=
  match e : jump p with
  | some (q,c) => ⟨entry q,c,(jump_path e).1,(jump_path e).2⟩
  | none => ⟨Y p [f,f,d,f,f,t,d],20,by decide, enter p⟩

def offer (x : C) (r : W) (o : Result)
    (proof : ∀ {q c}, o = some (q,c) → Path c x (A q r)) : Option (Leap x) :=
  match o with
  | some (q,c+1) => some ⟨A q r,c+1,Nat.zero_lt_succ _,proof rfl⟩
  | _ => none

def front (p r) : Option (Leap (A p r)) :=
  offer _ (parse r).2 (finish p (parse r).1 0) (by
    intro q c e
    have h := finish_path e (parse r).2
    rw [parse_ok] at h; exact h)

def sweep (p r) : Option (Leap (Y p r)) :=
  offer _ (parse r).2 (finish p (parse r).1 1) (by
    intro q c e
    have h := finish_sweep e (parse r).2
    rw [parse_ok] at h; exact h)

def marker (p r) : Option (Leap (back p r)) :=
  offer _ (parse r).2 (cross p (parse r).1) (by
    intro q c e
    have h := cross_path _ _ e (parse r).2
    rw [parse_ok] at h; exact h)

/-- Failed long demands fall back to the first payment or a single local
    token. A maximal W run is transferred at once even on deferred markers. -/
def peel : W → Nat × W
  | z::d::p => ((peel p).1+1,(peel p).2)
  | p => (0,p)

theorem peel_ok (p) : gaps (peel p).1 (peel p).2 = p := by
  fun_induction peel p with
  | case1 p ih => exact congrArg gap ih
  | case2 => rfl

def retreat (p r) : Option (Leap (back p r)) :=
  if h : 0 < (peel p).1 then some ⟨back (peel p).2 (pairs (peel p).1 r),6*(peel p).1,
    by omega,by
      have g := back_gaps (peel p).1 (peel p).2 r
      rw [peel_ok] at g; exact g⟩ else none

def localA (p) : (r : W) → Option (Leap (A p r))
  | f::d::r => some ⟨Y p (f::f::r),3,by decide,Path.of_run rfl⟩
  | f::f::r => some ⟨A (gap p) r,2,by decide,Path.of_run rfl⟩
  | _ => none

def plan : (x : C) → Option (Leap x)
  | ⟨ar,z::d::f::p,[]⟩ => some (launch p)
  | ⟨ar,p,r⟩ => front p r <|> localA p r
  | ⟨bl,p,r⟩ => sweep p r <|> offer _ r (bill (pack p) 1) (fun e => one_sweep (packed e) r)
  | ⟨al,p,d::d::r⟩ => marker p r <|> retreat p r
  | _ => none

/-- Full deterministic arithmetic orbit: one outer return when possible,
    otherwise a prefix demand, a local pulse or a terminal. In particular no
    undecided branch of jump, cross or bill is assumed unreachable. -/
def advance (x : C) : Option (C × Nat) :=
  match plan x with
  | some a => some (a.dst,a.ticks)
  | none => (step x).map (fun y => (y,1))

theorem advance_ok {x y cost} (e : advance x = some (y,cost)) :
    0 < cost ∧ Path cost x y := by
  unfold advance at e
  cases a : plan x with
  | some v => rw [a] at e; cases e; exact ⟨v.steep,v.sound⟩
  | none =>
    rw [a] at e
    cases s : step x with
    | none => rw [s] at e; contradiction
    | some w => rw [s] at e; cases e; exact ⟨Nat.zero_lt_succ _,.go s .refl⟩

theorem end_exact (x) : advance x = none ↔ step x = none := by
  constructor
  · intro h
    unfold advance at h
    cases e : plan x with
    | some => rw [e] at h; contradiction
    | none =>
      rw [e] at h
      cases s : step x with
      | none => rfl
      | some => rw [s] at h; contradiction
  · intro h
    cases a : advance x with
    | none => rfl
    | some v =>
      rcases v with ⟨y,c⟩
      obtain ⟨g,p⟩ := advance_ok a
      obtain ⟨_,s⟩ := (p.strict g).ready
      rw [h] at s; contradiction

theorem entry_dispatch {p q cost} (e : jump p = some (q,cost)) :
    advance (entry p) = some (entry q,cost) := by
  change some ((launch p).dst,(launch p).ticks) = _
  unfold launch
  split <;> rename_i h <;> rw [e] at h <;> cases h
  rfl

def first := gap [f,u]
theorem start_entry : orbit 21 = Node.a (gap (f::first)) [] := rfl
theorem first_entry : Path 40 blank (entry first) := Path.of_run rfl

def orbitF : Nat → Option (C × Nat)
  | 0 => some (entry first,40)
  | j+1 => (orbitF j).bind (fun v => (advance v.1).map (fun w => (w.1,v.2+w.2)))

theorem successor {j x cost} (h : orbitF (j+1) = some (x,cost)) :
    ∃ y a b, orbitF j = some (y,a) ∧ advance y = some (x,b) ∧ cost = a+b := by
  rw [orbitF] at h
  cases e : orbitF j with
  | none => rw [e] at h; contradiction
  | some v =>
    rcases v with ⟨y,a⟩; rw [e] at h
    change (advance y).map (fun w => (w.1,a+w.2)) = _ at h
    cases f₀ : advance y with
    | none => rw [f₀] at h; contradiction
    | some w =>
      rcases w with ⟨z,b⟩; rw [f₀] at h; cases h
      exact ⟨y,a,b,rfl,f₀,rfl⟩

theorem orbit_path {j x cost} (h : orbitF j = some (x,cost)) :
    40+j ≤ cost ∧ Path cost blank x := by
  induction j generalizing x cost with
  | zero => cases h; exact ⟨Nat.le_refl _,first_entry⟩
  | succ j ih =>
    obtain ⟨y,a,b,h₀,h₁,rfl⟩ := successor h
    obtain ⟨l,p⟩ := ih h₀
    obtain ⟨g,r⟩ := advance_ok h₁
    exact ⟨by omega,p.trans r⟩

theorem transduction {j x cost} (h : orbitF j = some (x,cost)) :
    40+j ≤ cost ∧ run cost blank = some x := ⟨(orbit_path h).1,(orbit_path h).2.eq⟩

theorem arithmetic_criterion : IsNotHalt blank ↔ ∀ j, orbitF j ≠ none := by
  constructor
  · intro b j
    induction j with
    | zero => intro h; contradiction
    | succ j ih =>
      cases e : orbitF j with
      | none => exact False.elim (ih e)
      | some v =>
        rcases v with ⟨y,c⟩
        obtain ⟨g,h⟩ := orbit_path e
        obtain ⟨z,s⟩ := b.2 _ (h.strict (by omega))
        cases d₀ : advance y with
        | none => rw [(end_exact _).mp d₀] at s; contradiction
        | some w => rw [orbitF,e]; simp only [Option.bind_some,d₀,Option.map_some]; intro h; contradiction
  · intro h
    apply invariant (fun x => x = blank ∨ ∃ j cost, orbitF j = some (x,cost)) _ blank (.inl rfl)
    rintro x (rfl | ⟨j,c,hc⟩)
    · exact ⟨_,first_entry.strict (by decide),.inr ⟨0,40,rfl⟩⟩
    · cases e : orbitF (j+1) with
      | none => exact False.elim (h _ e)
      | some v =>
        rcases v with ⟨y,d⟩
        obtain ⟨w,a,b,f₀,g,_⟩ := successor e
        rw [hc] at f₀; cases f₀
        obtain ⟨l,p⟩ := advance_ok g
        exact ⟨y,p.strict l,.inr ⟨j+1,d,e⟩⟩

theorem risk_criterion : (∀ n, ¬risk (orbit n)) ↔ ∀ j, orbitF j ≠ none :=
  reduction.symm.trans arithmetic_criterion

end Seven.Counter

namespace Seven.Counter
open S Mode Node

def width (c : C) := c.l.length + c.r.length

theorem width_step {x y : C} (h : step x = some y) : width x ≤ width y := by
  rcases x with ⟨m,l,r⟩
  cases m with
  | ar | br =>
    cases r with
    | nil => cases h; simp [width,tl]
    | cons x r =>
      cases x <;> cases h <;> simp only [width,tl,List.length_cons] <;> omega
  | al | bl =>
    cases l with
    | nil => cases h; simp [width,tl]
    | cons x l =>
      cases x <;> cases h <;> simp only [width,tl,List.length_cons] <;> omega

theorem Path.width_le {n x y} (h : Path n x y) : width x ≤ width y := by
  induction h with
  | refl => exact Nat.le_refl _
  | go e _ ih => exact Nat.le_trans (width_step e) ih

theorem Path.prefix_ready {i j x y v} (p : Path i x y) (q : Path j x v) (h : i < j) :
    Ready y ∧ width y ≤ width v := by
  induction p generalizing j with
  | refl => exact ⟨(q.strict h).ready,q.width_le⟩
  | go e _ ih =>
    cases q with
    | refl => omega
    | go e' r => rw [e] at e'; cases e'; exact ih r (by omega)

/-- The length of the right stack amortizes the cost of leftward sweeps. -/
def Scan (x : C) (v : Node) :=
  ∃ k, Path k x (eval v) ∧ k ≤ x.l.length+1 ∧ k+x.r.length ≤ (eval v).r.length+1

theorem Scan.pull {w' : S} {m w l r v} (g : step ⟨m,w::l,r⟩ = some ⟨m,l,w'::r⟩)
    (h : Scan ⟨m,l,w'::r⟩ v) : Scan ⟨m,w::l,r⟩ v := by
  obtain ⟨k,p,a,b₀⟩ := h
  refine ⟨k+1,.go g p,?_,?_⟩ <;> simp only [List.length_cons] at * <;> omega

theorem scanA (l r) : Scan (X l r) (LA l r) := by
  induction l generalizing r with
  | nil => exact ⟨1,.go rfl .refl,Nat.le_refl _,by simp [eval,LA,X,Nat.add_comm]⟩
  | cons x l ih =>
    cases x with
    | t => exact Scan.pull rfl (ih (d::r))
    | u => exact ⟨0,.refl,Nat.zero_le _,by simp [eval,LA,X]⟩
    | z | d | f => exact ⟨1,.go rfl .refl,Nat.le_add_left _ _,by simp [eval,LA,X,Nat.add_comm]⟩

theorem scanB (l r) : Scan (Y l r) (LB l r) := by
  induction l generalizing r with
  | nil => exact ⟨0,.refl,Nat.zero_le _,by simp [eval,LB,Y]⟩
  | cons x l ih =>
    cases x with
    | z => exact Scan.pull rfl (ih (d::r))
    | d => exact Scan.pull rfl (ih (f::r))
    | t | f => exact ⟨1,.go rfl .refl,Nat.le_add_left _ _,by simp [eval,LB,Y,Nat.add_comm]⟩
    | u =>
      obtain ⟨k,g,l₀,r₀⟩ := scanA l (t::r)
      refine ⟨k+1,.go rfl g,?_,?_⟩ <;> simp only [X,Y,LB,List.length_cons] at * <;> omega

def March (x y : C) :=
  ∃ k, Path k x y ∧ k ≤ x.l.length+2 ∧ k+x.r.length ≤ y.r.length+2

theorem to_march {x y v} (s : step x = some y) (a : x.l = y.l)
    (b₀ : x.r.length ≤ y.r.length) (h : Scan y v) : March x (eval v) := by
  obtain ⟨k,p,l,r⟩ := h
  unfold March
  rw [a]
  exact ⟨k+1,.go s p,by omega,by omega⟩

theorem march (v) (h : valid v) : March (eval v) (eval (next v)) := by
  cases v with
  | dead => exact False.elim h
  | ray => exact ⟨1,.go rfl .refl,by simp [eval],by simp [eval,next]; omega⟩
  | a l r =>
    cases r with
    | nil => exact ⟨1,.go rfl .refl,by simp [eval],by simp [eval,next]⟩
    | cons x r =>
      cases x with
      | z | u => exact False.elim h
      | t => exact to_march rfl rfl (Nat.le_refl _) (scanA l (d::r))
      | d | f => exact ⟨1,.go rfl .refl,by simp [eval],by simp [eval,next]; omega⟩
  | b l r =>
    cases r with
    | nil => exact to_march rfl rfl (Nat.zero_le _) (scanB l [d])
    | cons x r =>
      cases x with
      | z | u => exact False.elim h
      | d => exact to_march rfl rfl (Nat.le_refl _) (scanB l (f::r))
      | t | f => exact ⟨1,.go rfl .refl,by simp [eval],by simp [eval,next]; omega⟩

theorem before {n x} (endpath : Path n blank x) (j) (h : 2*j+width x+1 < n) :
    valid (orbit j) ∧ ∃ k, Path k blank (eval (orbit j)) ∧
    k ≤ 2*j+1+(eval (orbit j)).r.length ∧ width (eval (orbit j)) ≤ width x := by
  induction j with
  | zero =>
    have b₀ : Path 1 blank (eval (orbit 0)) := .go boot .refl
    exact ⟨trivial,1,b₀,by simp,(b₀.prefix_ready endpath (by omega)).2⟩
  | succ j ih =>
    obtain ⟨val,k,p,u₀,wid⟩ := ih (by omega)
    obtain ⟨a,r,u₁,u₂⟩ := march _ val
    have e : k+a < n := by unfold width at wid h; omega
    obtain ⟨rd,g⟩ := (p.trans r).prefix_ready endpath e
    have val' : valid (next (orbit j)) := by
      cases (closed _ val).2 with
      | inl good => exact good
      | inr no => obtain ⟨b,hb⟩ := rd; rw [no] at hb; contradiction
    rw [orbit]
    exact ⟨val',k+a,p.trans r,by omega,g⟩

theorem bounded_guard {n x} (h : Path n blank x) (j) (hj : 2*j+width x+3 < n) :
    ¬risk (orbit j) :=
  (test _ (before h j (by omega)).1).mp (before h (j+1) (by omega)).1

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- Two visible layers, inner digit i and outer digit j; nearest first. -/
def two (n : Nat) (i : S) (m : Nat) (j : S) (p : W) :=
  entry (gaps n (i::gaps m (j::p)))

theorem demand_pos (k : Nat) : 0 < toll (k+1) := by rw [toll]; omega

theorem digit_layer (m a : Nat) (i : Fin 3) {p} (hp : Core p) :
    ∃ q c, Core q ∧ Adds a (gaps m (trit i.val::p))
      (gaps m (trit ((2^m*a+i.val)%3)::q)) c := by
  obtain ⟨q,c,h,g⟩ := core_total hp ((2^m*a+i.val)/3)
  exact ⟨q,_,g,adds_gaps _ _ (trit_add _ _ i.isLt (packed h))⟩

theorem two_even (k m : Nat) (i : Fin 3) {p} (hp : Core p) :
    ∃ q, Core q ∧ Pos (two (2*k) t m (trit i.val) p)
      (two (2*k+1) f (m+1) (trit ((2^m * evenDemand (2*k)+i.val)%3)) q) := by
  obtain ⟨q,c,g,h⟩ := digit_layer m (evenDemand (2*k)) i hp
  exact ⟨q,g,(even_path k h).strict (by unfold evenCost; have := Nat.zero_le (2^(2*k)); omega)⟩

theorem two_odd (k m : Nat) (i : Fin 3) {p} (hp : Core p) :
    ∃ q, Core q ∧ Pos (two (2*k+1) f m (trit i.val) p)
      (back (trit ((2^m * oddDemand (2*k+1)+i.val)%3)::q)
        (pairs m (d::pairs (2*k+2) echo))) := by
  obtain ⟨q,c,g,h⟩ := digit_layer m (oddDemand (2*k+1)) i hp
  have e := (odd_path k h).trans (back_gaps m _ _)
  exact ⟨q,g,e.strict (by unfold oddCost; have := Nat.zero_le (2^(2*k)); omega)⟩

theorem six_pow (j : Nat) : 2^(6*j)%9 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,Nat.pow_add]; omega

theorem four_pow (j : Nat) : 2^(4*j)%3 = 1 := by
  rw [show 4*j = 2*(2*j) by omega]; exact pow_even _

theorem mod_sum (m n i x y : Nat) (h : m%3=x) (g : n%3=y) :
    (m*n+i)%3 = (x*y+i)%3 := by
  rw [Nat.add_mod,Nat.mul_mod,h,g,← Nat.add_mod (x*y)]

/-- Six phases of the outer two layers. All k are arbitrary. -/
def E0 (k : Nat) := two (6*k) t (4*k) f
def E1 (k : Nat) := two (6*k+1) f (4*k+1) z
def E2 (k : Nat) := two (6*k+2) t (4*k+1) t
def E3 (k : Nat) := two (6*k+3) f (4*k+2) t
def E4 (k : Nat) := two (6*k+4) t (4*k+2) z
def E5 (k : Nat) := two (6*k+5) f (4*k+3) f

def hole3 (k : Nat) (q : W) := back q (d::pairs (4*k+2) (d::pairs (6*k+4) echo))
def hole5 (k : Nat) (q : W) := back (z::q) (pairs (4*k+3) (d::pairs (6*k+6) echo))

theorem phase0 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E0 k p) (E1 k q) := by
  have x := two_even (3*k) (4*k) 1 hp
  have e : evenDemand (6*k)%3 = 1 := by
    have h := demand_pow (6*k+1); rw [Nat.pow_succ] at h
    unfold evenDemand; have := six_pow k; omega
  rw [show 2*(3*k)=6*k by omega,mod_sum _ _ _ _ _ (four_pow k) e] at x
  exact x

theorem phase2 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E2 k p) (E3 k q) := by
  have x := two_even (3*k+1) (4*k+1) 0 hp
  have e : evenDemand (6*k+2)%3 = 0 := by
    have h := demand_pow (6*k+2+1); rw [Nat.pow_add 2 (6*k) 3] at h
    unfold evenDemand; rw [Nat.pow_add]; have := six_pow k; omega
  have a : 2^(4*k+1)%3 = 2 := by rw [Nat.pow_succ]; have := four_pow k; omega
  rw [show 2*(3*k+1)=6*k+2 by omega,mod_sum _ _ _ _ _ a e] at x
  exact x

theorem phase4 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E4 k p) (E5 k q) := by
  have x := two_even (3*k+2) (4*k+2) 2 hp
  have e : evenDemand (6*k+4)%3 = 2 := by
    have h := demand_pow (6*k+4+1); rw [Nat.pow_add 2 (6*k) 5] at h
    unfold evenDemand; rw [Nat.pow_add]; have := six_pow k; omega
  have a : 2^(4*k+2)%3 = 1 := by rw [Nat.pow_add]; have := four_pow k; omega
  rw [show 2*(3*k+2)=6*k+4 by omega,mod_sum _ _ _ _ _ a e] at x
  exact x

theorem phase3 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E3 k p) (hole3 k q) := by
  have x := two_odd (3*k+1) (4*k+2) 0 hp
  have e : oddDemand (6*k+3)%3 = 0 := by
    unfold oddDemand; rw [Nat.pow_add]; have := six_pow k; omega
  have a : 2^(4*k+2)%3 = 1 := by rw [Nat.pow_add]; have := four_pow k; omega
  rw [show 2*(3*k+1)=6*k+2 by omega,mod_sum _ _ _ _ _ a e] at x
  obtain ⟨q,g,h⟩ := x
  exact ⟨q,g,h.trans ((back_trit q _).strict (by decide))⟩

theorem phase5 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E5 k p) (hole5 k q) := by
  have x := two_odd (3*k+2) (4*k+3) 1 hp
  have e : oddDemand (6*k+5)%3 = 2 := by
    unfold oddDemand; rw [Nat.pow_add]; have := six_pow k; omega
  have a : 2^(4*k+3)%3 = 2 := by rw [Nat.pow_add]; have := four_pow k; omega
  rw [show 2*(3*k+2)=6*k+4 by omega,mod_sum _ _ _ _ _ a e] at x
  exact x

end Seven.Counter

namespace Seven.Counter
open S Mode

theorem finish1 (k : Nat) {q} (hq : Core q) :
    ∃ p, Core p ∧ Pos (back (f::q) (pairs (4*k+1) (d::pairs (6*k+2) echo)))
      (E2 k (gap p)) := by
  let m := 4*k+1
  let n := 6*k+2
  have am : 2^m%3 = 2 := by unfold m; rw [Nat.pow_succ]; have := four_pow k; omega
  have dm : demand m%3 = 1 := by have := demand_pow m; omega
  have dn : demand n%3 = 0 ∧ (demand n/3)%3 = 1 := by
    have e := demand_pow (6*k+2)
    rw [Nat.pow_add] at e; unfold n; have := six_pow k; omega
  obtain ⟨v,a,h,hv⟩ := core_total hq 1
  obtain ⟨w,b,g,hw⟩ := core_total hv (2*(demand m/3))
  have s := from_stop m (one_sweep (packed h)) (packed g) (d::pairs n echo)
  rw [dm] at s
  have u₀ : Path 1 (A (gaps m (f::gap w)) (d::pairs n echo))
      (A (t::gaps m (f::gap w)) (pairs n echo)) := .go rfl .refl
  -- Keep the separator explicitly while paying the last block.
  obtain ⟨p',c',g',hp'⟩ := core_total hw (2*((2^m*(demand n/3)+1)/3))
  have v' := adds_gaps m (demand n/3)
    (trit_add (2^m*(demand n/3)) 1 (by decide) (gap_add _ (packed g')))
  rw [mod_sum _ _ _ _ _ am dn.2] at v'
  have s' := batch_path n (trit_add (demand n) 0 (by decide) v') echo
  rw [Nat.add_zero,dn.1] at s'
  exact ⟨p',hp',(((s.trans u₀).trans s').trans (echo_path _)).strict (Nat.zero_lt_succ _)⟩

theorem phase1 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E1 k p) (E2 k (gap q)) := by
  have x := two_odd (3*k) (4*k+1) 2 hp
  have e : oddDemand (6*k+1)%3 = 1 := by
    unfold oddDemand; rw [Nat.pow_succ]; have := six_pow k; omega
  have a : 2^(4*k+1)%3 = 2 := by rw [Nat.pow_succ]; have := four_pow k; omega
  rw [show 2*(3*k)=6*k by omega,mod_sum _ _ _ _ _ a e] at x
  obtain ⟨v,g,h⟩ := x
  obtain ⟨q,hq,r⟩ := finish1 k g
  exact ⟨q,hq,h.trans r⟩

/-- The six-phase reduction leaves *two* higher-register obligations, not
    six conjectural equalities. These statements hold for all clean banks. -/
theorem rail03 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E0 k p) (hole3 k q) := by
  obtain ⟨a,ha,s⟩ := phase0 k hp
  obtain ⟨b,hb,t₀⟩ := phase1 k ha
  obtain ⟨c,hc,u₀⟩ := phase2 k (.sep hb)
  obtain ⟨q,hq,v⟩ := phase3 k hc
  exact ⟨q,hq,((s.trans t₀).trans u₀).trans v⟩

theorem rail45 (k : Nat) {p} (hp : Core p) : ∃ q, Core q ∧ Pos (E4 k p) (hole5 k q) := by
  obtain ⟨a,ha,s⟩ := phase4 k hp
  obtain ⟨q,hq,v⟩ := phase5 k ha
  exact ⟨q,hq,s.trans v⟩

end Seven.Counter

namespace Seven.Counter
open S Mode Node

/-- A symbol 1 at the far end of the finite left stack. -/
inductive Rooted : W → Prop where
  | base : Rooted [u]
  | cons {p} (s) : Rooted p → Rooted (s::p)

/-- An unconditional outer grammar: X/Y sweeps cannot run off the left
    edge into the B-left ray. A dead branch is *not* silently discarded. -/
def grammar : Node → Prop
  | a l r => Rooted l ∧ (hd l = z ∨ hd l = t ∨ hd l = f) ∧ clean r
  | b l r => Rooted l ∧ (hd l = u ∨ hd l = d) ∧ clean r
  | ray _ => False
  | dead _ _ => True

theorem tail_root {s p} (h : Rooted (s::p)) : (s = u ∧ p = []) ∨ Rooted p := by
  cases h with
  | base => exact .inl ⟨rfl,rfl⟩
  | cons _ hp => exact .inr hp

theorem grammar_LA {l r} (hl : l = [] ∨ Rooted l) (hr : clean r) : grammar (LA l r) := by
  induction l generalizing r with
  | nil => exact ⟨.base,.inl rfl,hr⟩
  | cons s p ih =>
    rcases hl with g|g
    · contradiction
    rcases tail_root g with ⟨rfl,rfl⟩|hp
    · exact trivial
    cases s with
    | z => exact ⟨.cons _ hp,.inl rfl,hr⟩
    | u => exact trivial
    | d => exact ⟨.cons _ hp,.inr (.inl rfl),hr⟩
    | t => exact ih (.inr hp) (r:=d::r) hr
    | f => exact ⟨.cons _ hp,.inr rfl,hr⟩

theorem grammar_LB {l r} (hl : Rooted l) (hr : clean (t::r)) : grammar (LB l r) := by
  induction l generalizing r with
  | nil => cases hl
  | cons s p ih =>
    rcases tail_root hl with ⟨rfl,rfl⟩|hp
    · exact grammar_LA (.inl rfl) hr
    cases s with
    | z => exact ih hp (r:=d::r) ⟨.inl rfl,hr.2⟩
    | u => exact grammar_LA (.inr hp) hr
    | d => exact ih hp (r:=f::r) ⟨.inr rfl,hr.2⟩
    | t => exact ⟨.cons _ hp,.inr (.inr rfl),hr.2⟩
    | f => exact ⟨.cons _ hp,.inl rfl,hr.2⟩

theorem grammar_next {v} (h : grammar v) : grammar (next v) := by
  cases v with
  | ray => exact False.elim h
  | dead => exact trivial
  | a l r =>
    obtain ⟨g,_,e⟩ := h
    cases r with
    | nil => exact ⟨.cons _ g,.inl rfl,trivial⟩
    | cons x r =>
      cases x with
      | z | u => exact False.elim e
      | d => exact ⟨.cons _ g,.inr (.inl rfl),e⟩
      | t => exact grammar_LA (.inr g) (r:=d::r) e.2
      | f => exact ⟨.cons _ g,.inr rfl,e⟩
  | b l r =>
    obtain ⟨g,_,e⟩ := h
    cases r with
    | nil => exact grammar_LB g (r:=[d]) ⟨.inl rfl,trivial⟩
    | cons x r =>
      cases x with
      | z | u => exact False.elim e
      | d => exact grammar_LB g (r:=f::r) ⟨.inr rfl,e⟩
      | t => exact ⟨.cons _ g,.inr (.inr rfl),e.2⟩
      | f => exact ⟨.cons _ g,.inl rfl,e⟩

theorem orbit_grammar (n) : grammar (orbit n) := by
  induction n with
  | zero => exact ⟨.base,.inl rfl,trivial⟩
  | succ n ih => exact grammar_next ih

theorem no_ray (n r) : orbit n ≠ ray r := by
  intro h
  have g := orbit_grammar n
  rw [h] at g; exact g

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- Small boolean spine for concrete arithmetic checkpoint certificates. -/
def sameS : S → S → Bool
  | z,z | u,u | d,d | t,t | f,f => true
  | _,_ => false

def sameW : W → W → Bool
  | [],[] => true
  | a::p,b::q => sameS a b && sameW p q
  | _,_ => false

def sameM : Mode → Mode → Bool
  | ar,ar | br,br | al,al | bl,bl => true
  | _,_ => false

theorem sameW_ok {p q} (h : sameW p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> first | rfl | contradiction
  | cons a p ih =>
    cases q with
    | nil => contradiction
    | cons b q =>
      simp only [sameW,Bool.and_eq_true] at h
      have e : a = b := by have g := h.1; cases a <;> cases b <;> first | rfl | contradiction
      rw [e,ih h.2]

def verify (x y : C) (cost : Nat) : Bool :=
  match advance x with
  | some (z₀,k) => sameM z₀.m y.m && sameW z₀.l y.l && sameW z₀.r y.r && k == cost
  | none => false

theorem verified (x y : C) (cost : Nat) (e : verify x y cost = true) : Path cost x y := by
  rcases y with ⟨m,l,r⟩
  unfold verify at e
  cases h : advance x with
  | none => rw [h] at e; contradiction
  | some v =>
    rcases v with ⟨⟨m',l',r'⟩,k⟩
    simp only [h,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨⟨a,b⟩,c⟩,rfl⟩ := e
    have s : m' = m := by cases m' <;> cases m <;> first | rfl | contradiction
    rw [s,sameW_ok b,sameW_ok c] at h
    exact (advance_ok h).2

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- Finite blank witness, combining ordinary short paths, arithmetic returns
    and local exceptional payments. States are proposals, checked by conversion. -/
def cp0 := entry first
def cp1 := entry (gaps 2 [t,f,z,d,f,u])
theorem leg1 : Path 98 cp0 cp1 :=
  verified cp0 cp1 98 (by decide +kernel)
def cp2 := entry (gaps 3 [f,z,d,f,z,d,z,f,u])
theorem leg2 : Path 186 cp1 cp2 :=
  verified cp1 cp2 186 (by decide +kernel)
def cp3 := entry (gaps 4 (t::z::d::z::(gaps 2 [z,f,z,u])))
theorem leg3 : Path 458 cp2 cp3 :=
  verified cp2 cp3 458 (by decide +kernel)
def cp4 := entry (gaps 5 (f::(gaps 2 (t::(gaps 2 [z,f,f,t,f,u])))))
theorem leg4 : Path 1298 cp3 cp4 :=
  verified cp3 cp4 1298 (by decide +kernel)
def cp5 := entry (gaps 6 (t::(gaps 3 [z,z,d,f,z,d,f,t,z,f,f,u])))
theorem leg5 : Path 3862 cp4 cp5 :=
  verified cp4 cp5 3862 (by decide +kernel)
def cp6 := entry (gaps 7 (f::(gaps 4 [f,z,d,t,z,d,f,t,z,t,t,z,u])))
theorem leg6 : Path 13094 cp5 cp6 :=
  verified cp5 cp6 13094 (by decide +kernel)
def cp7 := Y (gaps 7 (f::(gaps 4 [f,z,d,t,z,d,f,t,z,t,t,z,u]))) [f,f,d,f,f,t,d]
theorem leg7 : Path 20 cp6 cp7 :=
  Path.of_run rfl
def cp8 := A (z::d::t::(gaps 8 (t::(gaps 4 [z,z,d,z,z,d,z,z,z,z,t,t,f,u])))) [t,d]
theorem leg8 : Path 10380 cp7 cp8 :=
  verified cp7 cp8 10380 (by decide +kernel)
def cp9 := X (gaps 4 [z,z,d,z,z,d,z,z,z,z,t,t,f,u]) (d::d::d::(pairs 8 [d,f,d]))
theorem leg9 : Path 57 cp8 cp9 :=
  Path.of_run rfl
def cp10 := Y [u,d,z,z,z,z,t,t,f,u] (d::f::d::d::f::f::f::d::f::f::(pairs 2 (d::(pairs 8 [d,f,d]))))
theorem leg10 : Path 80 cp9 cp10 :=
  Path.of_run rfl
def cp11 := A [f,z,d,t,z,d,f,f,u,z,t,t,f,u] (f::f::(pairs 2 (f::f::f::d::d::(pairs 8 [d,f,d]))))
theorem leg11 : Path 79 cp10 cp11 :=
  Path.of_run rfl
def cp12 := A (gaps 4 [f,z,d,f,z,d,t,z,u,z,t,t,f,u]) (f::d::d::(pairs 8 [d,f,d]))
theorem leg12 : Path 80 cp11 cp12 :=
  Path.of_run rfl
def cp13 := Y [d,f,z,d,z,z,d,z,z,u,z,t,t,f,u] (d::f::f::f::f::f::d::f::(pairs 9 [d,f,d]))
theorem leg13 : Path 80 cp12 cp13 :=
  Path.of_run rfl
def cp14 := Y (gaps 3 [t,z,d,f,z,d,f,t,f,u,t,t,f,u]) (f::f::f::(pairs 9 [d,f,d]))
theorem leg14 : Path 41 cp13 cp14 :=
  Path.of_run rfl
def cp15 := A (gaps 3 [z,z,d,z,z,d,t,f,f,u,t,t,f,u]) (f::f::f::(pairs 9 [d,f,d]))
theorem leg15 : Path 89 cp14 cp15 :=
  verified cp14 cp15 89 (by decide +kernel)
def cp16 := Y (gaps 4 [z,z,d,z,z,d,t,f,f,u,t,t,f,u]) (f::d::d::f::f::f::f::(pairs 6 [d,f,d]))
theorem leg16 : Path 23 cp15 cp16 :=
  Path.of_run rfl
def cp17 := A (gaps 4 [t,z,d,z,z,d,z,t,z,u,t,t,f,u]) (f::d::d::f::f::f::f::(pairs 6 [d,f,d]))
theorem leg17 : Path 227 cp16 cp17 :=
  verified cp16 cp17 227 (by decide +kernel)
def cp18 := Y (gaps 3 [t,z,d,z,z,d,z,t,z,u,t,t,f,u]) (f::d::f::f::d::f::f::f::f::(pairs 6 [d,f,d]))
theorem leg18 : Path 5 cp17 cp18 :=
  Path.of_run rfl
def cp19 := A (gaps 3 [z,z,d,t,z,d,t,z,z,u,t,t,f,u]) (f::d::f::f::d::f::f::f::f::(pairs 6 [d,f,d]))
theorem leg19 : Path 101 cp18 cp19 :=
  verified cp18 cp19 101 (by decide +kernel)
def cp20 := Y [z,d,f,z,d,z,z,z,u,t,t,f,u] (d::f::d::f::f::f::f::f::f::f::f::d::f::f::f::f::(pairs 6 [d,f,d]))
theorem leg20 : Path 80 cp19 cp20 :=
  Path.of_run rfl
def cp21 := X [t,z,d,f,u] (d::d::d::d::f::d::d::f::(pairs 2 (f::f::f::f::f::f::f::f::d::f::f::f::f::(pairs 6 [d,f,d]))))
theorem leg21 : Path 25 cp20 cp21 :=
  Path.of_run rfl
def cp22 := entry (gaps 8 (t::(gaps 5 [f,z,d,f,z,d,f,z,t,z,d,z,z,d,z,f,t,z,u])))
theorem leg22 : Path 39845 cp21 cp22 :=
  verified cp21 cp22 39845 (by decide +kernel)
def cp23 := entry (gaps 9 (f::(gaps 6 [f,z,d,z,z,d,z,z,f,z,d,t,z,d,z,z,t,f,f,f,u])))
theorem leg23 : Path 198886 cp22 cp23 :=
  verified cp22 cp23 198886 (by decide +kernel)
def cp24 := entry (gaps 10 (t::(gaps 6 (z::(gaps 2 [t,z,d,f,t,f,z,d,z,z,d,z,t,z,t,f,t,z,u])))))
theorem leg24 : Path 657552 cp23 cp24 :=
  verified cp23 cp24 657552 (by decide +kernel)
def cp25 := entry (gaps 11 (f::(gaps 7 (f::(gaps 2 [z,z,d,t,z,z,z,d,z,z,d,t,z,t,f,t,z,z,z,u])))))
theorem leg25 : Path 2474468 cp24 cp25 :=
  verified cp24 cp25 2474468 (by decide +kernel)
def cp26 := entry (gaps 12 (t::(gaps 8 (f::z::d::z::(gaps 2 [t,z,f,z,d,z,z,d,t,z,z,t,t,t,z,z,t,f,u])))))
theorem leg26 : Path 8470662 cp25 cp26 :=
  verified cp25 cp26 8470662 (by decide +kernel)
def cp27 := entry (gaps 13 (f::(gaps 9 (z::z::d::t::(gaps 2 [f,t,t,z,d,t,z,d,f,z,z,t,z,t,z,f,t,z,f,u])))))
theorem leg27 : Path 32390986 cp26 cp27 :=
  verified cp26 cp27 32390986 (by decide +kernel)
def cp28 := entry (gaps 14 (t::(gaps 9 (t::(gaps 2 (t::(gaps 2 [t,t,f,z,d,f,z,d,t,z,t,t,z,t,t,f,z,z,t,z,u])))))))
theorem leg28 : Path 112665326 cp27 cp28 :=
  verified cp27 cp28 112665326 (by decide +kernel)
def cp29 := entry (gaps 15 (f::(gaps 10 (t::(gaps 2 (t::(gaps 2 [z,t,f,z,d,f,z,d,t,z,z,z,f,z,t,f,t,z,t,t,t,f,u])))))))
theorem leg29 : Path 433523232 cp28 cp29 :=
  verified cp28 cp29 433523232 (by decide +kernel)
def cp30 := Y (gaps 15 (f::(gaps 10 (t::(gaps 2 (t::(gaps 2 [z,t,f,z,d,f,z,d,t,z,z,z,f,z,t,f,t,z,t,t,t,f,u]))))))) [f,f,d,f,f,t,d]
theorem leg30 : Path 20 cp29 cp30 :=
  Path.of_run rfl
def cp31 := A (z::d::t::(gaps 16 (t::(gaps 10 (t::(gaps 2 (z::(gaps 2 [t,z,t,z,d,t,z,d,z,f,z,z,f,z,t,t,t,f,z,z,f,f,u])))))))) [t,d]
theorem leg31 : Path 346798210 cp30 cp31 :=
  verified cp30 cp31 346798210 (by decide +kernel)
def cp32 := X (gaps 16 (t::(gaps 10 (t::(gaps 2 (z::(gaps 2 [t,z,t,z,d,t,z,d,z,f,z,z,f,z,t,t,t,f,z,z,f,f,u]))))))) [d,d,d,f,d]
theorem leg32 : Path 8 cp31 cp32 :=
  Path.of_run rfl
def cp33 := X (t::(gaps 10 (t::(gaps 2 (z::(gaps 2 [t,z,t,z,d,t,z,d,z,f,z,z,f,z,t,t,t,f,z,z,f,f,u])))))) (d::d::(pairs 16 [d,f,d]))
theorem leg33 : Path 96 cp32 cp33 :=
  verified cp32 cp33 96 (by decide +kernel)
def cp34 := A [f,u,d,z,d,t,z,t,z,d,t,z,d,z,f,z,z,f,z,t,t,t,f,z,z,f,f,u] (pairs 3 (d::(pairs 10 (d::(pairs 16 [d,f,d])))))
theorem leg34 : Path 79 cp33 cp34 :=
  Path.of_run rfl
def cp35 := X [t,z,d,z,f,z,z,f,z,t,t,t,f,z,z,f,f,u] (d::d::f::t::f::d::d::f::d::d::f::d::f::f::f::d::d::(pairs 10 (d::(pairs 16 [d,f,d]))))
theorem leg35 : Path 33 cp34 cp35 :=
  Path.of_run rfl
def cp36 := A (z::d::t::(gaps 3 [t,f,z,z,t,t,t,f,z,z,f,f,u])) (f::(pairs 2 (d::f::d::f::f::f::d::d::(pairs 10 (d::(pairs 16 [d,f,d]))))))
theorem leg36 : Path 61 cp35 cp36 :=
  Path.of_run rfl
def cp37 := entry (gaps 16 (t::(gaps 10 (z::(gaps 3 (z::z::d::z::(gaps 2 (t::(gaps 3 [f,t,z,f,t,z,z,t,z,f,z,f,z,f,z,t,t,f,u])))))))))
theorem leg37 : Path 2321933409 cp36 cp37 :=
  verified cp36 cp37 2321933409 (by decide +kernel)
def cp38 := entry (gaps 17 (f::(gaps 11 (f::(gaps 3 (t::z::d::z::(gaps 2 (z::(gaps 3 [f,f,f,t,f,f,f,t,f,f,z,z,t,f,t,z,f,t,z,u])))))))))
theorem leg38 : Path 11608456972 cp37 cp38 :=
  verified cp37 cp38 11608456972 (by decide +kernel)
def cp39 := entry (gaps 18 (t::(gaps 12 (f::(gaps 2 (z::(gaps 2 (f::(gaps 2 (t::(gaps 3 [z,z,f,f,z,f,f,f,z,f,z,t,t,z,t,f,f,f,t,t,f,u])))))))))))
theorem leg39 : Path 43568771914 cp38 cp39 :=
  verified cp38 cp39 43568771914 (by decide +kernel)
def cp40 := entry (gaps 19 (f::(gaps 13 (z::(gaps 2 (z::(gaps 2 (z::(gaps 2 (t::(gaps 3 [f,f,t,t,z,t,f,t,f,f,f,f,t,z,f,t,t,z,z,t,f,f,u])))))))))))
theorem leg40 : Path 171405466724 cp39 cp40 :=
  verified cp39 cp40 171405466724 (by decide +kernel)
def cp41 := entry (gaps 20 (t::(gaps 13 (t::(gaps 3 (t::(gaps 2 (t::(gaps 2 (z::(gaps 3 [z,t,t,z,f,z,z,t,f,f,z,f,f,z,z,t,f,f,z,t,z,z,f,u])))))))))))
theorem leg41 : Path 668434882122 cp40 cp41 :=
  verified cp40 cp41 668434882122 (by decide +kernel)
def cp42 := entry (gaps 21 (f::(gaps 14 (t::(gaps 3 (z::(gaps 2 (t::(gaps 2 (t::(gaps 3 [z,t,f,z,z,z,f,z,f,f,z,t,z,t,f,z,z,f,f,t,t,z,f,z,u])))))))))))
theorem leg42 : Path 2656534670034 cp41 cp42 :=
  verified cp41 cp42 2656534670034 (by decide +kernel)
def cp43 := entry (gaps 22 (t::(gaps 14 (z::(gaps 3 (t::(gaps 3 (z::(gaps 2 (z::(gaps 3 [f,z,t,z,f,z,f,z,z,t,f,t,t,t,f,z,z,t,f,z,t,z,t,f,t,f,u])))))))))))
theorem leg43 : Path 10122166982158 cp42 cp43 :=
  verified cp42 cp43 10122166982158 (by decide +kernel)
def cp44 := entry (gaps 23 (f::(gaps 15 (f::(gaps 3 (f::(gaps 3 (z::(gaps 2 (t::(gaps 3 [z,f,t,t,f,f,z,t,t,f,f,f,t,z,z,f,z,z,z,t,t,t,t,z,f,f,f,u])))))))))))
theorem leg44 : Path 39984626481768 cp43 cp44 :=
  verified cp43 cp44 39984626481768 (by decide +kernel)
def cp45 := Y (gaps 23 (f::(gaps 15 (f::(gaps 3 (f::(gaps 3 (z::(gaps 2 (t::(gaps 3 [z,f,t,t,f,f,z,t,t,f,f,f,t,z,z,f,z,z,z,t,t,t,t,z,f,f,f,u]))))))))))) [f,f,d,f,f,t,d]
theorem leg45 : Path 20 cp44 cp45 :=
  Path.of_run rfl
def cp46 := A (z::d::t::(gaps 24 (t::(gaps 15 (z::(gaps 3 (z::(gaps 3 (t::(gaps 2 (z::(gaps 3 [t,z,z,z,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u])))))))))))) [t,d]
theorem leg46 : Path 31987697982140 cp45 cp46 :=
  verified cp45 cp46 31987697982140 (by decide +kernel)
def cp47 := X (gaps 24 (t::(gaps 15 (z::(gaps 3 (z::(gaps 3 (t::(gaps 2 (z::(gaps 3 [t,z,z,z,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u]))))))))))) [d,d,d,f,d]
theorem leg47 : Path 8 cp46 cp47 :=
  Path.of_run rfl
def cp48 := X (t::(gaps 15 (z::(gaps 3 (z::(gaps 3 (t::(gaps 2 (z::(gaps 3 [t,z,z,z,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u])))))))))) (d::d::(pairs 24 [d,f,d]))
theorem leg48 : Path 144 cp47 cp48 :=
  verified cp47 cp48 144 (by decide +kernel)
def cp49 := X (gaps 15 (z::(gaps 3 (z::(gaps 3 (t::(gaps 2 (z::(gaps 3 [t,z,z,z,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u]))))))))) (d::d::d::(pairs 24 [d,f,d]))
theorem leg49 : Path 1 cp48 cp49 :=
  Path.of_run rfl
def cp50 := X (z::(gaps 3 (z::(gaps 3 (t::(gaps 2 (z::(gaps 3 [t,z,z,z,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u])))))))) (d::d::(pairs 15 (d::(pairs 24 [d,f,d]))))
theorem leg50 : Path 90 cp49 cp50 :=
  verified cp49 cp50 90 (by decide +kernel)
def cp51 := B (u::(gaps 3 [t,z,z,z,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u])) (d::d::(pairs 2 (d::(pairs 2 (d::f::d::f::f::f::d::d::f::d::f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))))))
theorem leg51 : Path 80 cp50 cp51 :=
  Path.of_run rfl
def cp52 := A (t::(gaps 2 [t,z,d,f,f,u,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u])) (f::d::f::f::f::d::d::(pairs 2 (d::f::d::f::f::f::d::d::f::d::f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))))
theorem leg52 : Path 80 cp51 cp52 :=
  Path.of_run rfl
def cp53 := Y (t::(gaps 3 (z::(gaps 2 [f,z,d,t,z,u,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u])))) (f::f::f::d::d::f::d::f::f::f::d::d::f::d::f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))
theorem leg53 : Path 80 cp52 cp53 :=
  Path.of_run rfl
def cp54 := Y [z,u,f,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u] (d::f::d::d::(pairs 2 (d::f::f::f::f::f::d::d::f::f::f::(pairs 2 (f::f::f::d::d::f::d::f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))))))
theorem leg54 : Path 80 cp53 cp54 :=
  Path.of_run rfl
def cp55 := Y (gaps 2 (t::(gaps 2 [t,z,d,t,f,f,d,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u]))) (f::f::d::f::f::f::(pairs 2 (f::f::f::d::d::f::d::f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))))
theorem leg55 : Path 53 cp54 cp55 :=
  Path.of_run rfl
def cp56 := Y (gaps 2 (f::(gaps 2 (t::(gaps 3 (f::(gaps 2 [f,z,d,z,f,f,d,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u]))))))) (f::(pairs 2 (f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))))
theorem leg56 : Path 80 cp55 cp56 :=
  Path.of_run rfl
def cp57 := A (gaps 2 (z::(gaps 2 (f::(gaps 3 (t::(gaps 2 [f,z,d,f,f,z,d,f,z,z,f,t,t,z,f,t,f,t,t,z,t,z,f,z,f,z,t,f,z,u]))))))) (f::(pairs 2 (f::f::(pairs 14 (d::(pairs 24 [d,f,d]))))))
theorem leg57 : Path 235 cp56 cp57 :=
  verified cp56 cp57 235 (by decide +kernel)
def cp58 := entry (gaps 24 (t::(gaps 16 (f::(gaps 3 (t::(gaps 2 (z::(gaps 3 (f::(gaps 2 [z,z,d,t,z,z,d,f,f,z,z,f,f,f,f,z,f,z,z,f,f,f,f,t,f,f,t,t,z,f,f,z,u])))))))))))
theorem leg58 : Path 95420828968565 cp57 cp58 :=
  verified cp57 cp58 95420828968565 (by decide +kernel)
def cp59 := entry (gaps 25 (f::(gaps 17 (z::(gaps 3 (z::(gaps 2 (f::(gaps 3 (z::(gaps 2 [z,z,d,z,z,z,d,f,z,f,f,f,f,t,f,t,f,z,f,t,t,f,t,z,t,f,f,t,t,t,z,z,f,f,u])))))))))))
theorem leg59 : Path 477103875270822 cp58 cp59 :=
  verified cp58 cp59 477103875270822 (by decide +kernel)
def cp60 := entry (gaps 26 (t::(gaps 17 (t::(gaps 4 (t::(gaps 2 (f::(gaps 3 (t::(gaps 2 [z,z,d,t,z,z,d,z,z,t,t,z,f,f,t,z,z,f,f,z,t,z,f,z,f,t,z,f,f,z,t,t,t,f,z,u])))))))))))
theorem leg60 : Path 1890822812912020 cp59 cp60 :=
  verified cp59 cp60 1890822812912020 (by decide +kernel)
def cp61 := entry (gaps 27 (f::(gaps 18 (t::(gaps 4 (z::(gaps 2 (z::(gaps 3 (f::(gaps 2 [f,z,d,f,f,z,d,z,f,f,z,f,z,z,z,t,z,z,f,t,z,t,f,f,t,f,z,t,f,t,z,z,f,f,t,t,f,u])))))))))))
theorem leg61 : Path 7545697587260984 cp60 cp61 :=
  verified cp60 cp61 7545697587260984 (by decide +kernel)
def cp62 := entry (gaps 28 (t::(gaps 18 (z::(gaps 5 (t::(gaps 2 (t::(gaps 2 (t::(gaps 2 (z::(gaps 2 [t,z,z,d,t,f,t,z,z,z,f,t,f,t,z,f,f,t,f,z,z,t,t,t,t,t,f,f,t,t,f,z,t,f,f,u])))))))))))))
theorem leg62 : Path 23814851317348886 cp61 cp62 :=
  verified cp61 cp62 23814851317348886 (by decide +kernel)
def cp63 := entry (gaps 29 (f::(gaps 19 (f::(gaps 5 (f::(gaps 2 (f::(gaps 2 (t::(gaps 2 (t::(gaps 2 [z,z,z,d,t,f,t,f,t,z,f,z,f,f,f,f,z,t,f,t,z,z,z,z,z,t,t,f,t,z,f,t,t,z,z,f,u])))))))))))))
theorem leg63 : Path 88891462622245990 cp62 cp63 :=
  verified cp62 cp63 88891462622245990 (by decide +kernel)
def cp64 := Y (gaps 29 (f::(gaps 19 (f::(gaps 5 (f::(gaps 2 (f::(gaps 2 (t::(gaps 2 (t::(gaps 2 [z,z,z,d,t,f,t,f,t,z,f,z,f,f,f,f,z,t,f,t,z,z,z,z,z,t,t,f,t,z,f,t,t,z,z,f,u]))))))))))))) [f,f,d,f,f,t,d]
theorem leg64 : Path 20 cp63 cp64 :=
  Path.of_run rfl
def cp65 := A (z::d::t::(gaps 30 (t::(gaps 19 (z::(gaps 5 (z::(gaps 2 (z::(gaps 2 (t::(gaps 2 (t::(gaps 2 [t,z,z,d,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u])))))))))))))) [t,d]
theorem leg65 : Path 71113169691975670 cp64 cp65 :=
  verified cp64 cp65 71113169691975670 (by decide +kernel)
def cp66 := X (gaps 30 (t::(gaps 19 (z::(gaps 5 (z::(gaps 2 (z::(gaps 2 (t::(gaps 2 (t::(gaps 2 [t,z,z,d,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u]))))))))))))) [d,d,d,f,d]
theorem leg66 : Path 8 cp65 cp66 :=
  Path.of_run rfl
def cp67 := X (t::(gaps 19 (z::(gaps 5 (z::(gaps 2 (z::(gaps 2 (t::(gaps 2 (t::(gaps 2 [t,z,z,d,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u])))))))))))) (d::d::(pairs 30 [d,f,d]))
theorem leg67 : Path 180 cp66 cp67 :=
  verified cp66 cp67 180 (by decide +kernel)
def cp68 := X (gaps 19 (z::(gaps 5 (z::(gaps 2 (z::(gaps 2 (t::(gaps 2 (t::(gaps 2 [t,z,z,d,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u]))))))))))) (d::d::d::(pairs 30 [d,f,d]))
theorem leg68 : Path 1 cp67 cp68 :=
  Path.of_run rfl
def cp69 := X (z::(gaps 5 (z::(gaps 2 (z::(gaps 2 (t::(gaps 2 (t::(gaps 2 [t,z,z,d,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u])))))))))) (d::d::(pairs 19 (d::(pairs 30 [d,f,d]))))
theorem leg69 : Path 114 cp68 cp69 :=
  verified cp68 cp69 114 (by decide +kernel)
def cp70 := Y (f::u::d::z::d::t::(gaps 2 (t::(gaps 2 [t,z,z,d,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u])))) (f::f::f::d::d::f::d::f::f::(pairs 3 (d::f::d::f::f::(pairs 18 (d::(pairs 30 [d,f,d]))))))
theorem leg70 : Path 80 cp69 cp70 :=
  Path.of_run rfl
def cp71 := X [t,f,z,f,t,z,f,z,z,t,z,t,t,f,f,z,t,z,f,z,z,z,z,t,t,z,t,z,z,t,t,t,t,f,u] (d::d::f::d::d::f::f::f::(pairs 3 (d::f::d::d::f::d::f::(pairs 2 (f::f::(pairs 3 (d::f::d::f::f::(pairs 18 (d::(pairs 30 [d,f,d]))))))))))
theorem leg71 : Path 80 cp70 cp71 :=
  Path.of_run rfl
def cp72 := entry (gaps 30 (t::(gaps 20 (f::(gaps 5 (t::(gaps 2 (f::z::d::t::(gaps 2 (z::(gaps 2 [z,z,d,f,z,z,d,t,f,z,t,t,t,f,t,z,t,f,f,t,f,z,z,t,f,z,z,f,t,t,t,f,f,z,t,z,f,f,z,u])))))))))))
theorem leg72 : Path 188244087513993427 cp71 cp72 :=
  verified cp71 cp72 188244087513993427 (by decide +kernel)
def cp73 := entry (gaps 31 (f::(gaps 21 (z::(gaps 5 (f::(gaps 2 (z::z::d::t::(gaps 2 (f::(gaps 2 [z,z,d,t,z,z,d,f,f,z,t,t,f,t,z,t,z,z,t,t,t,z,f,z,t,t,z,z,f,z,f,z,z,t,t,t,f,t,f,t,f,u])))))))))))
theorem leg73 : Path 941220422581276622 cp72 cp73 :=
  verified cp72 cp73 941220422581276622 (by decide +kernel)
def cp74 := entry (gaps 32 (t::(gaps 21 (t::(gaps 6 (f::(gaps 2 (t::z::d::f::(gaps 2 (t::(gaps 2 [t,z,d,f,f,z,d,z,t,z,t,t,t,t,z,f,z,f,t,z,z,t,f,t,z,t,z,z,t,t,t,t,t,f,f,t,f,f,f,f,f,f,u])))))))))))
theorem leg74 : Path 3746867256308220340 cp73 cp74 :=
  verified cp73 cp74 3746867256308220340 (by decide +kernel)
def cp75 := entry (gaps 33 (f::(gaps 22 (t::(gaps 6 (f::(gaps 2 (t::z::d::t::(gaps 2 (z::(gaps 2 [f,z,d,z,f,z,d,f,t,z,f,f,f,z,z,t,z,z,z,z,f,z,z,z,t,z,z,z,z,z,f,f,t,f,z,f,f,z,z,z,z,z,f,u])))))))))))
theorem leg75 : Path 14969454541040759978 cp74 cp75 :=
  verified cp74 cp75 14969454541040759978 (by decide +kernel)
def cp76 := Y (gaps 33 (f::(gaps 22 (t::(gaps 6 (f::(gaps 2 (t::z::d::t::(gaps 2 (z::(gaps 2 [f,z,d,z,f,z,d,f,t,z,f,f,f,z,z,t,z,z,z,z,f,z,z,z,t,z,z,z,z,z,f,f,t,f,z,f,f,z,z,z,z,z,f,u]))))))))))) [f,f,d,f,f,t,d]
theorem leg76 : Path 20 cp75 cp76 :=
  Path.of_run rfl
def cp77 := A (z::d::t::(gaps 34 (t::(gaps 22 (t::(gaps 6 (t::(gaps 2 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u])))))))))))) [t,d]
theorem leg77 : Path 11975563625034136712 cp76 cp77 :=
  verified cp76 cp77 11975563625034136712 (by decide +kernel)
def cp78 := X (gaps 34 (t::(gaps 22 (t::(gaps 6 (t::(gaps 2 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u]))))))))))) [d,d,d,f,d]
theorem leg78 : Path 8 cp77 cp78 :=
  Path.of_run rfl
def cp79 := X (t::(gaps 22 (t::(gaps 6 (t::(gaps 2 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u])))))))))) (d::d::(pairs 34 [d,f,d]))
theorem leg79 : Path 204 cp78 cp79 :=
  verified cp78 cp79 204 (by decide +kernel)
def cp80 := X (gaps 22 (t::(gaps 6 (t::(gaps 2 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u]))))))))) (d::d::d::(pairs 34 [d,f,d]))
theorem leg80 : Path 1 cp79 cp80 :=
  Path.of_run rfl
def cp81 := X (t::(gaps 6 (t::(gaps 2 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u])))))))) (d::d::(pairs 22 (d::(pairs 34 [d,f,d]))))
theorem leg81 : Path 132 cp80 cp81 :=
  verified cp80 cp81 132 (by decide +kernel)
def cp82 := A (z::u::d::z::d::t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u])) (f::(pairs 2 (f::f::f::d::d::(pairs 6 (d::(pairs 22 (d::(pairs 34 [d,f,d]))))))))
theorem leg82 : Path 80 cp81 cp82 :=
  Path.of_run rfl
def cp83 := X (t::z::d::t::(gaps 2 [f,z,d,f,f,z,d,f,t,t,t,t,f,t,t,z,f,f,z,t,t,t,z,f,z,f,z,f,f,f,t,f,t,t,z,f,z,z,t,z,f,t,t,f,u])) (d::d::f::d::d::f::f::f::d::f::(pairs 7 (d::(pairs 22 (d::(pairs 34 [d,f,d]))))))
theorem leg83 : Path 29 cp82 cp83 :=
  Path.of_run rfl
def cp84 := entry (gaps 34 (t::(gaps 22 (z::(gaps 6 (t::(gaps 3 (z::z::d::t::z::d::t::(gaps 2 (f::(gaps 2 [f,t,z,d,t,f,f,z,z,f,t,f,t,z,z,t,f,z,f,f,z,z,z,f,t,z,f,t,z,z,f,t,f,t,f,z,z,z,z,f,z,u])))))))))))
theorem leg84 : Path 36181478832140839078 cp83 cp84 :=
  verified cp83 cp84 36181478832140839078 (by decide +kernel)
def cp85 := entry (gaps 35 (f::(gaps 23 (f::(gaps 6 (z::(gaps 3 (z::z::d::f::z::d::f::(gaps 2 (t::(gaps 2 [z,z,z,d,z,t,t,z,z,f,z,z,t,f,z,t,t,f,z,z,z,z,f,f,t,z,z,t,f,z,f,z,f,f,f,t,z,z,z,f,f,t,f,u])))))))))))
theorem leg85 : Path 180907393929273295970 cp84 cp85 :=
  verified cp84 cp85 180907393929273295970 (by decide +kernel)
def cp86 := entry (gaps 36 (t::(gaps 24 (f::(gaps 5 (z::(gaps 4 (z::z::d::t::z::d::t::(gaps 2 (z::(gaps 2 [f,f,z,d,t,f,z,t,t,f,z,f,t,f,f,t,f,t,t,f,f,z,f,t,t,z,t,z,t,f,f,f,f,t,t,z,z,f,z,f,t,z,f,f,u])))))))))))
theorem leg86 : Path 699033916370864694208 cp85 cp86 :=
  verified cp85 cp86 699033916370864694208 (by decide +kernel)
def cp87 := entry (gaps 37 (f::(gaps 25 (z::(gaps 5 (z::(gaps 4 (t::z::d::z::z::d::z::(gaps 2 (z::(gaps 2 [z,f,z,d,z,f,z,z,t,t,t,t,f,t,t,f,t,t,f,f,t,f,z,f,f,f,f,f,f,z,z,z,z,f,t,z,f,f,f,f,z,z,t,t,z,u])))))))))))
theorem leg87 : Path 2771540005384051392050 cp86 cp87 :=
  verified cp86 cp87 2771540005384051392050 (by decide +kernel)
def cp88 := entry (gaps 38 (t::(gaps 25 (t::(gaps 6 (f::(gaps 4 (z::z::d::z::z::d::z::(gaps 2 (f::(gaps 2 [t,f,z,d,z,f,f,t,z,f,t,f,f,t,f,t,z,z,f,t,z,t,f,f,f,z,f,f,f,f,z,z,z,f,z,z,t,t,t,t,f,z,t,f,z,z,u])))))))))))
theorem leg88 : Path 11067713275133653019568 cp87 cp88 :=
  verified cp87 cp88 11067713275133653019568 (by decide +kernel)
def cp89 := entry (gaps 39 (f::(gaps 26 (t::(gaps 6 (z::(gaps 4 (z::z::d::z::z::d::t::(gaps 2 (f::(gaps 2 [t,f,z,d,t,z,z,t,z,t,t,f,f,z,f,z,t,z,z,z,t,z,f,t,t,t,t,z,f,t,f,z,z,f,f,z,t,f,t,t,f,t,t,z,t,z,t,f,u])))))))))))
theorem leg89 : Path 44252406351126591611568 cp88 cp89 :=
  verified cp88 cp89 44252406351126591611568 (by decide +kernel)
def cp90 := entry (gaps 40 (t::(gaps 26 (z::(gaps 6 (f::(gaps 5 (f::z::(gaps 2 (t::(gaps 2 [t,z,d,z,z,d,z,z,d,f,f,t,f,z,f,t,t,z,t,z,z,t,t,f,f,z,t,z,t,z,z,f,t,z,z,f,t,z,f,t,f,t,z,f,t,f,f,t,z,z,z,z,f,f,u])))))))))))
theorem leg90 : Path 149253373870546828141748 cp89 cp90 :=
  verified cp89 cp90 149253373870546828141748 (by decide +kernel)
def cp91 := entry (gaps 41 (f::(gaps 27 (f::(gaps 6 (t::(gaps 5 (f::f::(gaps 2 (z::(gaps 2 [f,z,d,f,z,d,f,z,d,t,t,t,f,t,z,z,f,f,z,f,f,t,t,z,t,z,f,t,f,f,t,t,f,f,z,f,z,z,t,z,f,f,z,t,z,f,z,f,z,f,z,z,f,t,z,u])))))))))))
theorem leg91 : Path 569257243936510040601424 cp90 cp91 :=
  verified cp90 cp91 569257243936510040601424 (by decide +kernel)
def cp92 := entry (gaps 42 (t::(gaps 28 (f::(gaps 6 (t::(gaps 4 (z::z::d::t::(gaps 2 (z::(gaps 2 [f,z,d,f,z,d,z,z,d,f,f,z,t,z,t,z,t,t,f,t,f,f,f,t,t,t,f,z,f,z,f,z,z,t,f,f,f,z,t,t,f,t,f,t,t,f,f,f,f,f,f,z,f,z,z,z,u])))))))))))
theorem leg92 : Path 2008378793571615165982814 cp91 cp92 :=
  verified cp91 cp92 2008378793571615165982814 (by decide +kernel)
def cp93 := entry (gaps 43 (f::(gaps 29 (z::(gaps 6 (f::(gaps 4 (t::z::d::t::(gaps 2 (z::(gaps 2 [t,z,d,t,z,d,t,z,d,z,z,z,t,z,f,t,z,z,t,f,f,z,f,t,z,z,f,t,t,f,t,z,t,z,z,z,z,t,t,f,f,f,f,f,t,f,z,z,z,z,z,t,f,f,z,z,t,f,u])))))))))))
theorem leg93 : Path 7764864992066352135615498 cp92 cp93 :=
  verified cp92 cp93 7764864992066352135615498 (by decide +kernel)
def cp94 := entry (gaps 44 (t::(gaps 29 (t::(gaps 7 (t::(gaps 4 (z::z::d::t::(gaps 2 (f::(gaps 2 [z,z,d,f,z,d,t,z,d,t,z,f,f,f,t,z,t,z,t,z,t,f,f,t,f,z,z,t,f,f,t,z,f,f,z,z,z,t,f,f,z,z,z,z,f,f,t,z,z,z,z,t,z,z,t,z,t,z,f,u])))))))))))
theorem leg94 : Path 31040570502181954032960700 cp93 cp94 :=
  verified cp93 cp94 31040570502181954032960700 (by decide +kernel)
def cp95 := entry (gaps 45 (f::(gaps 30 (t::(gaps 7 (f::(gaps 4 (z::z::d::z::(gaps 2 (f::(gaps 2 [f,z,d,f,z,d,f,z,d,f,z,t,z,z,z,t,t,z,f,t,f,z,f,f,f,f,t,t,z,f,z,z,t,f,f,z,z,t,z,z,t,z,z,z,f,t,z,z,f,z,z,t,t,z,t,t,t,t,f,z,u])))))))))))
theorem leg95 : Path 124143392542462739891005018 cp94 cp95 :=
  verified cp94 cp95 124143392542462739891005018 (by decide +kernel)
def cp96 := entry (gaps 46 (t::(gaps 30 (z::(gaps 7 (z::(gaps 5 (t::z::d::f::(gaps 2 (f::(gaps 2 [f,z,d,t,z,d,z,z,d,t,t,f,t,f,z,t,z,f,f,t,f,z,f,t,z,f,f,f,f,f,z,f,t,f,t,f,z,t,t,z,t,t,z,z,f,z,z,f,f,f,z,t,f,z,z,t,t,t,f,t,t,f,u])))))))))))
theorem leg96 : Path 489974850070513006653077852 cp95 cp96 :=
  verified cp95 cp96 489974850070513006653077852 (by decide +kernel)
def cp97 := entry (gaps 47 (f::(gaps 31 (f::(gaps 7 (t::(gaps 5 (t::z::d::z::(gaps 2 (z::(gaps 2 [t,z,d,t,z,d,f,z,d,t,t,t,z,t,t,z,z,f,f,z,f,z,t,t,z,f,t,z,z,f,z,z,t,f,f,f,t,t,f,z,z,t,z,f,f,f,z,f,t,t,f,t,z,t,z,t,f,t,f,f,t,f,f,u])))))))))))
theorem leg97 : Path 1953300680181988731385052270 cp96 cp97 :=
  verified cp96 cp97 1953300680181988731385052270 (by decide +kernel)
def cp98 := entry (gaps 48 (t::(gaps 32 (f::(gaps 6 (z::(gaps 6 (f::z::d::t::(gaps 2 (z::(gaps 2 [z,z,d,f,z,d,t,z,d,f,z,t,z,f,t,t,t,t,f,f,t,t,t,f,f,f,f,f,z,f,z,t,f,z,t,t,z,t,f,t,z,t,t,f,t,t,f,f,z,t,f,f,z,z,z,z,f,f,f,z,f,f,z,f,u])))))))))))
theorem leg98 : Path 7761621885755297035184895086 cp97 cp98 :=
  verified cp97 cp98 7761621885755297035184895086 (by decide +kernel)
def cp99 := entry (gaps 49 (f::(gaps 33 (z::(gaps 6 (f::(gaps 6 (z::z::d::t::(gaps 2 (t::(gaps 2 [t,z,d,f,z,d,f,z,d,f,f,t,t,t,f,f,z,f,t,z,t,t,z,t,z,z,f,t,t,t,f,f,t,t,f,t,z,z,f,f,z,z,t,f,f,t,f,z,t,t,z,z,t,z,z,z,f,t,t,f,f,t,f,f,z,u])))))))))))
theorem leg99 : Path 30994906708045632768064545470 cp98 cp99 :=
  verified cp98 cp99 30994906708045632768064545470 (by decide +kernel)
def cp100 := entry (gaps 50 (t::(gaps 33 (t::(gaps 7 (f::(gaps 6 (z::z::d::z::(gaps 2 (z::(gaps 2 [t,z,d,z,z,d,f,z,d,f,t,t,z,z,f,z,z,z,f,f,t,z,t,f,f,f,z,f,t,f,f,z,f,z,t,z,z,f,f,t,f,z,t,z,z,f,f,t,t,f,z,f,t,t,z,z,f,z,t,f,z,f,f,z,t,t,f,u])))))))))))
theorem leg100 : Path 123960284019058960289646175000 cp99 cp100 :=
  verified cp99 cp100 123960284019058960289646175000 (by decide +kernel)
def cp101 := entry (gaps 51 (f::(gaps 34 (t::(gaps 7 (f::(gaps 6 (f::z::d::t::(gaps 2 (t::(gaps 2 [t,z,d,z,z,d,f,z,d,f,f,f,z,f,t,f,z,f,t,f,z,f,f,z,f,z,t,z,z,z,z,f,f,t,z,z,t,f,t,z,f,t,t,t,z,f,t,z,t,f,t,f,z,t,z,f,f,f,t,z,t,f,t,f,t,f,f,f,u])))))))))))
theorem leg101 : Path 495821793263100683951386068122 cp100 cp101 :=
  verified cp100 cp101 495821793263100683951386068122 (by decide +kernel)
def cp102 := Y (gaps 51 (f::(gaps 34 (t::(gaps 7 (f::(gaps 6 (f::z::d::t::(gaps 2 (t::(gaps 2 [t,z,d,z,z,d,f,z,d,f,f,f,z,f,t,f,z,f,t,f,z,f,f,z,f,z,t,z,z,z,z,f,f,t,z,z,t,f,t,z,f,t,t,t,z,f,t,z,t,f,t,f,z,t,z,f,f,f,t,z,t,f,t,f,t,f,f,f,u]))))))))))) [f,f,d,f,f,t,d]
theorem leg102 : Path 20 cp101 cp102 :=
  Path.of_run rfl
def cp103 := A (z::d::t::(gaps 52 (t::(gaps 34 (t::(gaps 7 (z::(gaps 6 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u])))))))))))) [t,d]
theorem leg103 : Path 396657434610478162073648522272 cp102 cp103 :=
  verified cp102 cp103 396657434610478162073648522272 (by decide +kernel)
def cp104 := X (gaps 52 (t::(gaps 34 (t::(gaps 7 (z::(gaps 6 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u]))))))))))) [d,d,d,f,d]
theorem leg104 : Path 8 cp103 cp104 :=
  Path.of_run rfl
def cp105 := X (t::(gaps 34 (t::(gaps 7 (z::(gaps 6 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u])))))))))) (d::d::(pairs 52 [d,f,d]))
theorem leg105 : Path 312 cp104 cp105 :=
  verified cp104 cp105 312 (by decide +kernel)
def cp106 := X (gaps 34 (t::(gaps 7 (z::(gaps 6 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u]))))))))) (d::d::d::(pairs 52 [d,f,d]))
theorem leg106 : Path 1 cp105 cp106 :=
  Path.of_run rfl
def cp107 := X (t::(gaps 7 (z::(gaps 6 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u])))))))) (d::d::(pairs 34 (d::(pairs 52 [d,f,d]))))
theorem leg107 : Path 204 cp106 cp107 :=
  verified cp106 cp107 204 (by decide +kernel)
def cp108 := X (gaps 5 (z::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u]))))) (d::d::d::f::d::f::f::(pairs 6 (d::(pairs 34 (d::(pairs 52 [d,f,d]))))))
theorem leg108 : Path 64 cp107 cp108 :=
  Path.of_run rfl
def cp109 := A (z::z::d::z::u::d::z::d::t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u])) (pairs 2 (f::f::(pairs 3 (d::f::d::f::f::(pairs 6 (d::(pairs 34 (d::(pairs 52 [d,f,d])))))))))
theorem leg109 : Path 79 cp108 cp109 :=
  Path.of_run rfl
def cp110 := X (t::z::d::t::(gaps 2 [f,z,d,f,z,d,t,z,d,f,z,z,f,t,f,z,z,f,t,f,t,z,t,t,f,f,t,z,t,f,z,z,z,t,z,t,z,z,f,f,f,f,f,z,t,t,z,f,t,t,t,t,z,t,f,t,t,t,z,f,t,t,t,t,t,t,f,z,u])) (d::d::f::d::d::f::f::f::d::f::f::(pairs 3 (d::f::d::f::f::(pairs 6 (d::(pairs 34 (d::(pairs 52 [d,f,d]))))))))
theorem leg110 : Path 10 cp109 cp110 :=
  Path.of_run rfl
def cp111 := entry (gaps 52 (t::(gaps 34 (z::(gaps 8 (f::(gaps 6 (z::z::d::f::z::d::t::(gaps 2 (f::(gaps 2 [t,z,d,z,z,d,f,z,f,t,z,t,f,f,z,t,f,f,t,t,t,f,z,f,f,f,t,t,t,z,z,z,f,f,z,f,z,t,z,t,t,z,t,z,z,z,f,f,f,t,t,t,f,t,t,z,z,z,f,f,f,f,f,z,z,f,u])))))))))))
theorem leg111 : Path 1294341524279440476690403264176 cp110 cp111 :=
  verified cp110 cp111 1294341524279440476690403264176 (by decide +kernel)
def cp112 := entry (gaps 53 (f::(gaps 35 (f::(gaps 8 (t::(gaps 6 (z::z::d::f::z::d::f::(gaps 2 (f::(gaps 2 [f,z,d,z,z,d,t,t,z,f,z,z,t,t,f,f,z,f,f,f,f,t,z,f,z,f,t,f,z,f,z,f,z,f,z,t,f,t,t,t,f,z,z,z,f,z,f,t,t,z,t,t,f,f,t,z,f,z,f,t,t,t,t,f,z,f,z,u])))))))))))
theorem leg112 : Path 6471707621397144891437859169924 cp111 cp112 :=
  verified cp111 cp112 6471707621397144891437859169924 (by decide +kernel)
def cp113 := entry (gaps 54 (t::(gaps 36 (f::(gaps 8 (t::(gaps 5 (z::(gaps 2 (t::z::d::f::(gaps 2 (f::(gaps 2 [t,z,d,f,z,d,z,f,f,f,z,f,z,t,f,z,z,z,t,z,t,t,t,f,z,z,z,f,z,f,f,t,f,z,z,t,z,f,t,t,f,t,z,z,f,f,f,z,t,z,z,t,f,z,f,z,t,f,f,z,t,t,t,f,t,f,f,t,f,u])))))))))))))
theorem leg113 : Path 23633229418516014534309786963648 cp112 cp113 :=
  verified cp112 cp113 23633229418516014534309786963648 (by decide +kernel)
def cp114 := entry (gaps 55 (f::(gaps 37 (z::(gaps 8 (t::(gaps 5 (z::(gaps 2 (z::z::d::t::(gaps 2 (f::(gaps 2 [z,z,d,t,z,d,t,z,z,f,t,z,t,t,f,z,f,t,t,f,f,f,f,f,f,t,t,t,z,f,z,t,f,z,f,f,z,t,z,t,f,f,z,f,f,t,t,f,t,t,z,t,z,t,f,f,t,z,z,t,t,f,t,f,f,f,z,f,f,f,u])))))))))))))
theorem leg114 : Path 92279316606991313508908331047170 cp113 cp114 :=
  verified cp113 cp114 92279316606991313508908331047170 (by decide +kernel)
def cp115 := entry (gaps 56 (t::(gaps 37 (t::(gaps 9 (f::(gaps 5 (t::(gaps 2 (t::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,t,z,d,f,z,f,z,t,t,f,z,f,f,f,f,t,f,f,f,f,f,z,f,z,z,f,f,t,f,t,f,t,z,f,t,t,t,z,z,t,f,t,z,t,f,f,t,z,z,z,z,f,z,f,z,f,t,f,f,f,f,z,z,t,f,t,t,z,u])))))))))))))
theorem leg115 : Path 369097459387336057873450800179222 cp114 cp115 :=
  verified cp114 cp115 369097459387336057873450800179222 (by decide +kernel)
def cp116 := entry (gaps 57 (f::(gaps 38 (t::(gaps 9 (t::(gaps 5 (f::(gaps 2 (z::z::d::t::(gaps 2 (z::(gaps 2 [f,z,d,f,z,d,f,f,f,f,z,f,z,t,t,f,z,f,z,f,t,f,f,z,t,f,t,t,f,z,z,t,z,z,z,z,t,f,t,t,z,f,t,z,f,z,z,f,z,f,z,f,z,z,f,f,f,f,f,z,f,z,z,z,t,z,t,z,f,t,z,z,u])))))))))))))
theorem leg116 : Path 1476370030508714319199162353735922 cp115 cp116 :=
  verified cp115 cp116 1476370030508714319199162353735922 (by decide +kernel)
def cp117 := entry (gaps 58 (t::(gaps 38 (z::(gaps 10 (z::(gaps 4 (z::(gaps 2 (f::(gaps 2 (t::(gaps 2 (f::(gaps 2 [f,z,d,t,z,d,f,t,f,t,t,t,f,t,f,z,z,f,t,f,t,z,z,f,z,f,t,f,f,z,t,z,f,t,z,t,t,t,z,t,z,t,z,z,t,f,z,f,f,f,f,f,f,z,f,t,t,t,t,f,f,f,z,z,t,t,t,t,f,z,z,f,t,f,u])))))))))))))))
theorem leg117 : Path 5232246147010867086104346863975828 cp116 cp117 :=
  verified cp116 cp117 5232246147010867086104346863975828 (by decide +kernel)
def cp118 := entry (gaps 59 (f::(gaps 39 (f::(gaps 10 (f::(gaps 4 (t::(gaps 2 (z::(gaps 2 (z::(gaps 2 (z::(gaps 2 [z,z,d,z,z,d,t,z,f,z,f,f,z,f,z,t,t,f,z,z,f,f,f,t,z,f,f,t,t,t,f,f,t,f,z,f,f,z,t,z,z,z,z,f,t,z,t,f,t,t,t,t,t,f,f,z,t,t,t,f,z,z,t,z,t,f,t,t,f,t,z,f,z,f,f,u])))))))))))))))
theorem leg118 : Path 20255750613019475317229194169218890 cp117 cp118 :=
  verified cp117 cp118 20255750613019475317229194169218890 (by decide +kernel)
def cp119 := entry (gaps 60 (t::(gaps 40 (f::(gaps 9 (z::(gaps 5 (t::(gaps 2 (f::(gaps 2 (t::z::d::f::(gaps 2 (t::(gaps 2 [t,z,d,f,t,z,z,f,t,z,f,t,f,z,z,t,f,f,f,t,f,f,t,z,t,z,t,t,f,f,f,f,f,t,f,f,t,z,z,z,f,z,z,z,f,f,t,t,t,t,f,z,t,t,f,t,f,t,z,t,t,t,z,f,t,f,f,z,t,f,f,t,z,u])))))))))))))))
theorem leg119 : Path 67826804914834541481080067646663820 cp118 cp119 :=
  verified cp118 cp119 67826804914834541481080067646663820 (by decide +kernel)
def cp120 := entry (gaps 61 (f::(gaps 41 (z::(gaps 9 (f::(gaps 5 (z::(gaps 2 (t::(gaps 2 (f::z::d::z::(gaps 2 (z::(gaps 2 [f,z,d,t,t,z,f,t,f,t,f,f,t,t,f,t,t,t,z,t,f,t,t,z,z,z,t,z,f,z,t,f,f,f,f,t,t,z,f,z,f,f,z,z,f,t,z,t,t,t,f,t,t,f,f,f,f,f,z,z,t,t,z,t,z,f,z,t,t,z,z,f,z,z,u])))))))))))))))
theorem leg120 : Path 258111022122094794969894012710466532 cp119 cp120 :=
  verified cp119 cp120 258111022122094794969894012710466532 (by decide +kernel)
def cp121 := entry (gaps 62 (t::(gaps 41 (t::(gaps 10 (z::(gaps 5 (z::(gaps 2 (f::(gaps 2 (z::z::d::t::(gaps 2 (t::(gaps 2 [t,z,d,t,z,f,z,z,f,t,t,z,z,f,z,t,t,f,z,t,z,t,z,t,f,t,f,f,t,z,z,z,t,t,t,t,z,z,t,f,f,t,f,z,f,z,z,z,t,t,f,f,t,f,z,z,z,z,t,z,t,f,z,z,z,t,f,t,f,z,f,f,f,z,t,f,u])))))))))))))))
theorem leg121 : Path 1032423806078775487509921390722216428 cp120 cp121 :=
  verified cp120 cp121 1032423806078775487509921390722216428 (by decide +kernel)
def cp122 := entry (gaps 63 (f::(gaps 42 (t::(gaps 10 (f::(gaps 5 (f::(gaps 2 (f::(gaps 2 (f::z::d::z::(gaps 2 (z::(gaps 2 [z,z,d,t,z,z,t,z,f,z,f,z,f,t,f,z,f,f,z,t,z,f,z,t,t,z,t,t,z,z,z,f,t,z,z,t,f,z,z,f,z,f,f,t,f,f,z,z,t,f,f,z,f,f,t,z,z,z,t,t,t,z,t,z,z,t,z,f,f,t,f,t,t,f,t,z,f,u])))))))))))))))
theorem leg122 : Path 4129674941905498213209751266887612542 cp121 cp122 :=
  verified cp121 cp122 4129674941905498213209751266887612542 (by decide +kernel)
def cp123 := entry (gaps 64 (t::(gaps 42 (z::(gaps 10 (z::(gaps 6 (t::(gaps 2 (t::(gaps 2 (t::z::d::z::(gaps 2 (f::(gaps 2 [t,z,d,z,f,t,f,t,f,f,f,t,f,f,z,f,t,t,z,f,z,f,z,t,f,t,z,t,f,f,z,f,f,f,z,f,f,z,z,f,f,f,t,z,f,z,t,z,t,z,z,t,f,t,z,z,f,z,t,f,t,z,z,z,f,t,t,f,t,z,f,f,t,f,f,z,t,z,u])))))))))))))))
theorem leg123 : Path 16463153008520791981968298971731120400 cp122 cp123 :=
  verified cp122 cp123 16463153008520791981968298971731120400 (by decide +kernel)
def cp124 := entry (gaps 65 (f::(gaps 43 (f::(gaps 10 (f::(gaps 6 (f::(gaps 2 (t::(gaps 2 (t::z::d::z::(gaps 2 (z::(gaps 2 [f,z,d,z,z,z,f,t,f,t,t,t,t,t,f,t,z,t,f,t,z,t,t,f,t,f,t,f,f,z,f,f,z,t,f,f,t,f,z,t,t,t,z,z,t,f,t,t,t,t,z,t,z,f,z,f,f,f,t,z,f,z,f,z,f,z,t,f,f,z,t,t,z,f,z,t,t,t,t,f,u])))))))))))))))
theorem leg124 : Path 65797065274981966879197584762558486776 cp123 cp124 :=
  verified cp123 cp124 65797065274981966879197584762558486776 (by decide +kernel)
def cp125 := entry (gaps 66 (t::(gaps 44 (f::(gaps 9 (z::(gaps 7 (z::z::d::f::(gaps 3 (f::z::d::t::(gaps 2 (t::(gaps 2 [t,z,d,z,t,z,f,f,z,z,f,f,z,f,f,t,t,f,z,t,f,f,t,t,f,t,t,z,z,f,t,t,t,f,f,f,z,z,z,t,f,t,z,f,t,z,f,t,t,t,z,z,z,t,f,f,t,t,z,z,t,f,f,f,f,f,t,z,z,t,t,f,z,t,f,t,f,t,t,f,f,u])))))))))))))
theorem leg125 : Path 250142134474631470334842473820065356086 cp124 cp125 :=
  verified cp124 cp125 250142134474631470334842473820065356086 (by decide +kernel)
def cp126 := entry (gaps 67 (f::(gaps 45 (z::(gaps 9 (t::(gaps 7 (t::z::d::z::(gaps 3 (f::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,z,f,f,f,t,t,t,t,t,f,z,f,z,z,f,f,t,f,t,t,z,z,f,z,t,t,t,z,z,t,t,t,f,z,z,z,t,f,z,t,z,z,t,z,t,t,z,f,z,t,z,z,f,t,z,f,t,z,z,z,z,z,f,z,f,t,f,f,t,t,z,f,f,f,t,f,z,f,u])))))))))))))
theorem leg126 : Path 987522411273229483448378307285563329122 cp125 cp126 :=
  verified cp125 cp126 987522411273229483448378307285563329122 (by decide +kernel)
def cp127 := entry (gaps 68 (t::(gaps 45 (t::(gaps 10 (t::(gaps 7 (f::z::d::z::(gaps 3 (f::z::d::z::(gaps 2 (t::(gaps 2 [f,z,d,z,z,z,t,f,f,t,z,z,t,z,z,f,f,t,t,t,f,t,t,z,z,t,t,z,z,f,t,f,t,t,f,f,t,z,z,z,f,z,t,t,t,z,t,t,t,f,z,t,f,t,t,z,f,z,z,t,z,z,f,z,z,z,f,f,f,z,f,z,f,t,z,t,t,t,z,f,t,f,z,u])))))))))))))
theorem leg127 : Path 3950068875905483791874848147270900528570 cp126 cp127 :=
  verified cp126 cp127 3950068875905483791874848147270900528570 (by decide +kernel)
def cp128 := entry (gaps 69 (f::(gaps 46 (t::(gaps 10 (t::(gaps 7 (z::z::d::z::(gaps 3 (f::z::d::f::(gaps 2 (z::(gaps 2 [f,z,d,f,z,f,t,z,z,f,t,t,f,f,f,t,z,f,t,t,z,z,t,t,f,t,z,z,z,f,f,t,z,z,f,t,z,z,f,f,z,z,z,t,t,z,z,t,t,f,t,t,z,f,t,z,t,f,z,t,t,z,f,f,z,z,f,t,t,f,f,f,f,z,z,z,t,t,z,t,z,f,t,t,f,u])))))))))))))
theorem leg128 : Path 15800254734434501022747736004315705388348 cp127 cp128 :=
  verified cp127 cp128 15800254734434501022747736004315705388348 (by decide +kernel)
def cp129 := Y (gaps 69 (f::(gaps 46 (t::(gaps 10 (t::(gaps 7 (z::z::d::z::(gaps 3 (f::z::d::f::(gaps 2 (z::(gaps 2 [f,z,d,f,z,f,t,z,z,f,t,t,f,f,f,t,z,f,t,t,z,z,t,t,f,t,z,z,z,f,f,t,z,z,f,t,z,z,f,f,z,z,z,t,t,z,z,t,t,f,t,t,z,f,t,z,t,f,z,t,t,z,f,f,z,z,f,t,t,f,f,f,f,z,z,z,t,t,z,t,z,f,t,t,f,u]))))))))))))) [f,f,d,f,f,t,d]
theorem leg129 : Path 20 cp128 cp129 :=
  Path.of_run rfl
def cp130 := A (z::d::t::(gaps 70 (t::(gaps 46 (t::(gaps 10 (z::(gaps 7 (z::z::d::z::(gaps 3 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u])))))))))))))) [t,d]
theorem leg130 : Path 12640203787547600817528377839667138614690 cp129 cp130 :=
  verified cp129 cp130 12640203787547600817528377839667138614690 (by decide +kernel)
def cp131 := X (gaps 70 (t::(gaps 46 (t::(gaps 10 (z::(gaps 7 (z::z::d::z::(gaps 3 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u]))))))))))))) [d,d,d,f,d]
theorem leg131 : Path 8 cp130 cp131 :=
  Path.of_run rfl
def cp132 := X (t::(gaps 46 (t::(gaps 10 (z::(gaps 7 (z::z::d::z::(gaps 3 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u])))))))))))) (d::d::(pairs 70 [d,f,d]))
theorem leg132 : Path 420 cp131 cp132 :=
  verified cp131 cp132 420 (by decide +kernel)
def cp133 := X (gaps 46 (t::(gaps 10 (z::(gaps 7 (z::z::d::z::(gaps 3 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u]))))))))))) (d::d::d::(pairs 70 [d,f,d]))
theorem leg133 : Path 1 cp132 cp133 :=
  Path.of_run rfl
def cp134 := X (t::(gaps 10 (z::(gaps 7 (z::z::d::z::(gaps 3 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u])))))))))) (d::d::(pairs 46 (d::(pairs 70 [d,f,d]))))
theorem leg134 : Path 276 cp133 cp134 :=
  verified cp133 cp134 276 (by decide +kernel)
def cp135 := A (t::(gaps 6 (z::z::d::z::(gaps 3 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u])))))))) (t::d::f::d::f::f::(pairs 9 (d::(pairs 46 (d::(pairs 70 [d,f,d]))))))
theorem leg135 : Path 80 cp134 cp135 :=
  Path.of_run rfl
def cp136 := A (gaps 2 (f::z::d::z::u::d::(gaps 2 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u]))))))) (pairs 5 (d::f::d::f::f::(pairs 9 (d::(pairs 46 (d::(pairs 70 [d,f,d])))))))
theorem leg136 : Path 79 cp135 cp136 :=
  Path.of_run rfl
def cp137 := X (t::(gaps 2 (z::z::d::t::(gaps 2 (f::(gaps 2 [f,z,d,z,f,t,f,z,t,f,t,f,t,f,z,t,f,t,t,f,f,t,z,f,z,f,z,t,f,z,z,f,t,z,f,t,f,t,f,t,t,t,t,f,z,z,f,z,z,z,z,f,z,t,t,f,z,t,t,t,f,t,z,t,z,z,f,f,f,t,z,f,t,z,z,z,t,z,z,z,z,t,t,z,f,u])))))) (d::d::f::d::d::f::f::f::d::f::f::(pairs 4 (d::f::d::f::f::(pairs 9 (d::(pairs 46 (d::(pairs 70 [d,f,d]))))))))
theorem leg137 : Path 18 cp136 cp137 :=
  Path.of_run rfl
def cp138 := entry (gaps 70 (t::(gaps 46 (z::(gaps 11 (z::(gaps 7 (f::z::d::z::(gaps 3 (z::t::(gaps 2 (z::(gaps 3 [t,z,d,z,f,f,f,f,t,z,z,f,t,t,t,z,t,f,f,f,f,t,f,f,z,f,f,z,t,f,f,f,t,t,f,t,t,t,f,f,z,t,t,f,f,z,f,t,f,f,f,t,z,t,z,z,z,f,t,t,f,z,t,t,f,z,f,z,t,f,z,z,z,t,z,z,t,f,z,z,z,t,z,t,f,f,u])))))))))))))
theorem leg138 : Path 43868895893565314493924171403773583187976 cp137 cp138 :=
  verified cp137 cp138 43868895893565314493924171403773583187976 (by decide +kernel)
def cp139 := entry (gaps 71 (f::(gaps 47 (f::(gaps 11 (t::(gaps 7 (t::z::d::z::(gaps 3 (f::f::(gaps 2 (z::(gaps 3 [z,z,d,z,z,t,z,f,f,t,z,z,t,f,z,t,t,z,f,z,f,z,t,f,t,f,z,t,t,t,z,t,f,t,f,t,z,t,f,f,t,z,f,t,z,t,f,z,f,z,z,f,z,z,z,f,z,f,z,t,f,t,t,f,f,t,f,f,t,z,t,z,z,t,t,z,t,z,t,z,z,t,t,t,z,z,f,u])))))))))))))
theorem leg139 : Path 219344479467826572455007856768080757492094 cp138 cp139 :=
  verified cp138 cp139 219344479467826572455007856768080757492094 (by decide +kernel)
def cp140 := entry (gaps 72 (t::(gaps 48 (f::(gaps 10 (z::(gaps 8 (f::z::d::f::(gaps 3 (t::t::(gaps 2 (f::(gaps 3 [f,z,d,f,t,z,t,t,z,f,f,t,t,t,z,t,z,z,z,t,z,t,t,t,z,t,f,f,f,t,z,z,f,t,z,f,t,f,z,z,t,z,z,z,z,z,f,t,f,f,z,f,f,z,z,f,f,f,f,t,z,f,t,f,z,f,f,z,f,z,z,z,f,t,f,z,z,z,z,z,f,t,f,t,z,f,f,z,u])))))))))))))
theorem leg140 : Path 876470498226183787208962930002777299299482 cp139 cp140 :=
  verified cp139 cp140 876470498226183787208962930002777299299482 (by decide +kernel)
def cp141 := entry (gaps 73 (f::(gaps 49 (z::(gaps 10 (z::(gaps 8 (z::z::d::z::(gaps 3 (t::f::(gaps 2 (f::(gaps 3 [t,z,d,z,f,f,t,t,f,t,t,f,z,f,z,t,z,f,f,z,z,t,f,f,z,z,f,z,t,z,z,f,f,f,z,z,z,t,f,f,z,f,f,z,f,z,f,z,f,z,t,f,t,f,z,f,t,t,t,z,z,t,z,f,t,f,t,f,f,f,z,z,f,z,f,t,z,z,z,z,f,z,f,f,z,t,t,f,t,f,u])))))))))))))
theorem leg141 : Path 3504974573259612646179831776026765659631812 cp140 cp141 :=
  verified cp140 cp141 3504974573259612646179831776026765659631812 (by decide +kernel)
def cp142 := entry (gaps 74 (t::(gaps 49 (t::(gaps 11 (t::(gaps 8 (f::z::d::t::(gaps 3 (z::t::(gaps 2 (z::(gaps 3 [f,z,d,f,z,t,t,f,z,t,z,t,t,f,z,f,z,f,z,z,t,z,f,t,f,z,z,f,t,t,z,f,t,z,t,t,f,t,f,t,t,t,z,t,z,f,f,f,f,f,t,z,f,f,t,f,z,t,t,z,f,t,t,f,z,f,f,f,z,z,t,z,f,f,f,z,z,f,z,z,f,f,f,t,f,t,f,f,f,f,f,u])))))))))))))
theorem leg142 : Path 14019877025390518025898027393607546647123898 cp141 cp142 :=
  verified cp141 cp142 14019877025390518025898027393607546647123898 (by decide +kernel)
def cp143 := entry (gaps 75 (f::(gaps 50 (t::(gaps 11 (z::(gaps 8 (t::z::d::f::(gaps 3 (f::f::(gaps 2 (t::(gaps 3 [f,z,d,z,t,z,t,t,f,t,z,t,t,t,z,z,f,z,z,z,z,f,z,t,z,f,t,t,z,f,z,t,z,f,f,z,t,f,f,f,f,t,t,z,f,z,z,z,z,z,f,z,t,t,z,f,t,t,f,z,t,z,t,f,t,f,t,t,f,z,t,t,f,t,t,f,z,f,f,z,f,t,t,z,f,f,f,z,z,z,z,f,u])))))))))))))
theorem leg143 : Path 56079486833914139544591007548546791967353564 cp142 cp143 :=
  verified cp142 cp143 56079486833914139544591007548546791967353564 (by decide +kernel)
def cp144 := entry (gaps 76 (t::(gaps 50 (z::(gaps 11 (t::(gaps 9 (t::z::d::z::(gaps 3 (z::t::(gaps 2 (z::(gaps 3 [f,z,d,z,z,f,f,t,t,f,f,t,t,t,t,z,f,t,z,t,f,t,t,f,t,z,f,t,f,t,f,t,t,t,z,f,z,z,t,z,z,z,t,t,f,z,z,z,z,z,f,f,t,f,z,t,z,t,f,t,t,t,t,z,f,f,f,t,f,t,t,f,f,f,t,f,t,f,t,f,f,z,t,z,t,t,t,f,z,z,z,f,z,u])))))))))))))
theorem leg144 : Path 224201627479897417379600797218980591393553594 cp143 cp144 :=
  verified cp143 cp144 224201627479897417379600797218980591393553594 (by decide +kernel)
def cp145 := entry (gaps 77 (f::(gaps 51 (f::(gaps 11 (f::(gaps 9 (z::z::d::t::(gaps 3 (z::t::(gaps 2 (f::(gaps 3 [z,z,d,f,t,t,t,t,z,f,z,t,t,z,z,z,z,z,f,f,z,t,f,f,z,f,f,t,f,f,z,f,t,z,z,t,z,f,t,t,t,f,z,f,z,t,t,z,z,z,f,t,z,f,t,t,t,t,z,f,t,t,t,z,t,t,t,z,f,f,t,f,z,z,f,f,f,f,f,f,z,t,t,t,t,f,t,f,t,z,z,f,f,t,f,u])))))))))))))
theorem leg145 : Path 896690190063830528718920765133212144471401314 cp144 cp145 :=
  verified cp144 cp145 896690190063830528718920765133212144471401314 (by decide +kernel)
def cp146 := Y (gaps 77 (f::(gaps 51 (f::(gaps 11 (f::(gaps 9 (z::z::d::t::(gaps 3 (z::t::(gaps 2 (f::(gaps 3 [z,z,d,f,t,t,t,t,z,f,z,t,t,z,z,z,z,z,f,f,z,t,f,f,z,f,f,t,f,f,z,f,t,z,z,t,z,f,t,t,t,f,z,f,z,t,t,z,z,z,f,t,z,f,t,t,t,t,z,f,t,t,t,z,t,t,t,z,f,f,t,f,z,z,f,f,f,f,f,f,z,t,t,t,t,f,t,f,t,z,z,f,f,t,f,u]))))))))))))) [f,f,d,f,f,t,d]
theorem leg146 : Path 20 cp145 cp146 :=
  Path.of_run rfl
def cp147 := A (z::d::t::(gaps 78 (t::(gaps 51 (z::(gaps 11 (z::(gaps 9 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])))))))))))))) [t,d]
theorem leg147 : Path 717352152051064422974963817902640238772018934 cp146 cp147 :=
  verified cp146 cp147 717352152051064422974963817902640238772018934 (by decide +kernel)
def cp148 := X (gaps 78 (t::(gaps 51 (z::(gaps 11 (z::(gaps 9 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u]))))))))))))) [d,d,d,f,d]
theorem leg148 : Path 8 cp147 cp148 :=
  Path.of_run rfl
def cp149 := X (t::(gaps 51 (z::(gaps 11 (z::(gaps 9 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])))))))))))) (d::d::(pairs 78 [d,f,d]))
theorem leg149 : Path 468 cp148 cp149 :=
  verified cp148 cp149 468 (by decide +kernel)
def cp150 := X (gaps 51 (z::(gaps 11 (z::(gaps 9 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u]))))))))))) (d::d::d::(pairs 78 [d,f,d]))
theorem leg150 : Path 1 cp149 cp150 :=
  Path.of_run rfl
def cp151 := X (z::(gaps 11 (z::(gaps 9 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])))))))))) (d::d::(pairs 51 (d::(pairs 78 [d,f,d]))))
theorem leg151 : Path 306 cp150 cp151 :=
  verified cp150 cp151 306 (by decide +kernel)
def cp152 := X (gaps 10 (z::(gaps 9 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u]))))))))) (d::d::d::f::d::f::f::(pairs 50 (d::(pairs 78 [d,f,d]))))
theorem leg152 : Path 21 cp151 cp152 :=
  Path.of_run rfl
def cp153 := X (t::(gaps 8 (z::z::d::z::(gaps 3 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])))))))) (d::d::f::d::f::f::(pairs 9 (d::f::d::f::f::(pairs 50 (d::(pairs 78 [d,f,d]))))))
theorem leg153 : Path 80 cp152 cp153 :=
  Path.of_run rfl
def cp154 := A (z::u::d::(gaps 2 (z::z::(gaps 2 (f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])))))) (f::(pairs 2 (f::f::(pairs 7 (d::f::d::f::f::(pairs 9 (d::f::d::f::f::(pairs 50 (d::(pairs 78 [d,f,d]))))))))))
theorem leg154 : Path 79 cp153 cp154 :=
  Path.of_run rfl
def cp155 := Y (gaps 2 (f::f::u::d::z::d::f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u]))) (f::(pairs 2 (d::f::f::f::d::f::f::(pairs 6 (d::f::d::f::f::(pairs 9 (d::f::d::f::f::(pairs 50 (d::(pairs 78 [d,f,d]))))))))))
theorem leg155 : Path 74 cp154 cp155 :=
  Path.of_run rfl
def cp156 := Y (u::d::z::d::f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])) (d::d::(pairs 3 (d::f::(pairs 4 (f::f::(pairs 5 (d::f::d::f::f::(pairs 9 (d::f::d::f::f::(pairs 50 (d::(pairs 78 [d,f,d]))))))))))))
theorem leg156 : Path 80 cp155 cp156 :=
  Path.of_run rfl
def cp157 := X (t::z::d::f::(gaps 3 [f,z,d,z,f,t,t,t,t,t,z,f,f,z,t,t,f,f,t,z,f,f,f,f,f,f,t,z,t,f,f,t,z,z,t,f,z,z,f,f,t,f,t,t,z,f,z,z,f,f,z,z,z,t,t,z,t,f,f,f,f,f,z,t,z,z,f,z,t,f,f,z,t,t,t,z,t,f,z,f,f,z,z,f,t,z,f,t,f,t,t,t,z,z,f,u])) (d::d::d::(pairs 3 (d::f::(pairs 4 (f::f::(pairs 5 (d::f::d::f::f::(pairs 9 (d::f::d::f::f::(pairs 50 (d::(pairs 78 [d,f,d]))))))))))))
theorem leg157 : Path 3 cp156 cp157 :=
  Path.of_run rfl
def cp158 := entry (gaps 78 (t::(gaps 52 (f::(gaps 11 (t::(gaps 9 (t::z::d::z::(gaps 3 (t::f::z::d::f::(gaps 4 [t,z,d,f,f,t,z,f,t,z,z,f,f,t,z,z,z,t,t,f,f,f,z,f,t,t,z,z,f,t,t,f,z,f,z,z,z,t,f,f,z,f,f,z,z,f,z,z,f,z,f,z,z,t,z,t,t,t,z,t,z,t,t,z,z,t,t,z,t,t,z,f,t,z,f,t,t,t,t,t,f,t,f,t,t,f,f,f,f,z,f,f,t,z,f,f,u])))))))))))
theorem leg158 : Path 2744108399242417592600742971347973721848618182 cp157 cp158 :=
  verified cp157 cp158 2744108399242417592600742971347973721848618182 (by decide +kernel)
def cp159 := entry (gaps 79 (f::(gaps 53 (z::(gaps 11 (z::(gaps 9 (z::z::d::t::(gaps 3 (t::t::z::d::f::(gaps 4 [t,z,d,z,z,z,z,f,t,f,f,t,f,z,t,z,z,z,t,z,z,t,f,z,z,f,t,z,t,f,f,z,t,t,f,t,f,f,f,z,f,t,t,t,f,t,t,t,f,f,f,f,z,t,t,t,f,t,z,z,z,z,t,z,f,t,f,z,z,t,z,t,z,z,t,z,t,t,t,t,f,f,f,f,t,f,z,z,z,t,f,t,z,z,t,t,z,u])))))))))))
theorem leg159 : Path 13720541996212087962999979125364228053685155868 cp158 cp159 :=
  verified cp158 cp159 13720541996212087962999979125364228053685155868 (by decide +kernel)
def cp160 := entry (gaps 80 (t::(gaps 53 (t::(gaps 12 (t::(gaps 9 (f::z::d::f::(gaps 3 (t::z::z::d::t::(gaps 4 [t,z,d,z,t,z,f,z,z,t,z,z,z,z,f,t,z,t,t,z,t,t,f,t,t,f,f,t,z,z,z,z,z,z,t,f,t,z,f,t,f,z,z,z,t,f,t,z,f,z,z,z,t,t,f,t,f,f,z,f,z,z,t,t,f,z,f,t,z,t,t,t,t,z,t,t,t,f,t,t,f,z,z,z,f,f,t,z,z,t,z,f,z,f,t,f,z,z,u])))))))))))
theorem leg160 : Path 54882146206776868911927537943944671124107139770 cp159 cp160 :=
  verified cp159 cp160 54882146206776868911927537943944671124107139770 (by decide +kernel)
def cp161 := entry (gaps 81 (f::(gaps 54 (t::(gaps 12 (z::(gaps 9 (f::z::d::f::(gaps 3 (t::f::z::d::z::(gaps 4 [z,z,d,f,z,f,f,z,f,z,f,z,f,t,t,z,z,t,z,z,f,t,t,t,f,t,t,z,t,z,f,f,f,z,z,z,t,f,t,f,z,t,f,f,f,z,f,f,t,t,z,z,t,f,f,f,f,z,t,f,f,z,t,f,f,t,f,z,z,z,t,t,t,z,z,t,t,f,f,t,f,t,z,z,f,t,z,z,f,t,t,f,f,f,z,f,t,z,t,f,u])))))))))))
theorem leg161 : Path 219528563049035992707626293639563702850932678252 cp160 cp161 :=
  verified cp160 cp161 219528563049035992707626293639563702850932678252 (by decide +kernel)
def cp162 := entry (gaps 82 (t::(gaps 54 (z::(gaps 13 (t::(gaps 8 (z::(gaps 2 (z::(gaps 3 (z::f::z::d::z::(gaps 4 [z,z,d,t,f,z,t,f,f,f,f,f,f,z,t,f,z,z,z,z,z,f,z,f,t,z,z,z,t,z,f,z,f,z,t,z,z,t,t,t,t,t,f,f,z,t,f,z,f,f,z,f,t,z,z,z,z,t,t,z,z,t,t,z,z,f,f,t,z,z,t,f,t,z,f,t,f,f,z,f,f,f,z,f,f,z,z,f,f,z,t,f,z,z,t,f,z,z,z,f,f,u])))))))))))))
theorem leg162 : Path 837516810267935915137644418226854342180075354748 cp161 cp162 :=
  verified cp161 cp162 837516810267935915137644418226854342180075354748 (by decide +kernel)
def cp163 := entry (gaps 83 (f::(gaps 55 (f::(gaps 13 (f::(gaps 8 (f::(gaps 2 (t::(gaps 3 (t::z::z::d::t::(gaps 4 [z,z,d,f,f,t,t,f,f,z,z,t,t,f,f,f,t,z,f,f,t,z,t,z,t,t,t,z,t,f,t,z,f,z,f,z,f,f,z,f,z,t,t,t,t,f,z,z,z,f,z,t,z,z,f,z,z,t,f,z,f,t,f,z,f,f,t,z,z,f,t,z,f,z,t,z,f,z,t,f,t,t,f,f,t,f,z,f,t,f,t,z,t,z,t,z,t,z,z,f,t,z,u])))))))))))))
theorem leg163 : Path 3309469799143535604857671099005780843234054729486 cp162 cp163 :=
  verified cp162 cp163 3309469799143535604857671099005780843234054729486 (by decide +kernel)
def cp164 := entry (gaps 84 (t::(gaps 56 (f::(gaps 13 (t::(gaps 7 (f::(gaps 2 (f::(gaps 4 (z::f::z::d::f::(gaps 4 [f,z,d,z,z,f,t,t,z,f,z,z,z,t,t,z,z,t,z,t,z,f,f,t,t,z,f,t,t,z,f,z,f,f,f,z,z,t,f,f,z,z,z,t,f,t,t,f,f,z,z,t,t,z,f,f,z,t,z,t,f,z,f,t,f,t,z,z,f,f,z,z,t,f,t,t,f,f,t,z,f,t,f,z,f,f,t,f,z,f,f,z,z,z,z,z,z,z,f,f,z,z,z,u])))))))))))))
theorem leg164 : Path 12480063532772933498880453893975942068360494836570 cp163 cp164 :=
  verified cp163 cp164 12480063532772933498880453893975942068360494836570 (by decide +kernel)
def cp165 := entry (gaps 85 (f::(gaps 57 (z::(gaps 13 (f::(gaps 7 (z::(gaps 2 (z::(gaps 4 (z::t::z::d::z::(gaps 4 [t,z,d,z,f,f,z,t,z,f,z,f,t,f,z,t,t,z,f,t,t,t,t,z,f,f,t,f,f,z,t,f,z,f,z,f,f,f,f,z,f,z,z,t,z,f,f,t,t,f,z,f,t,z,t,t,f,t,t,t,z,t,f,z,f,f,z,f,f,t,f,z,t,z,f,t,f,z,f,z,t,z,f,t,f,t,z,f,t,f,t,f,z,z,z,z,z,z,f,t,f,z,z,t,f,u])))))))))))))
theorem leg165 : Path 49162438467290525074971402424829837453013533903112 cp164 cp165 :=
  verified cp164 cp165 49162438467290525074971402424829837453013533903112 (by decide +kernel)
def cp166 := entry (gaps 86 (t::(gaps 57 (t::(gaps 14 (f::(gaps 7 (f::(gaps 2 (t::(gaps 4 (z::f::z::d::z::(gaps 4 [z,z,d,f,t,t,t,z,t,f,f,f,f,z,t,z,t,f,f,f,z,t,f,f,t,z,z,z,z,t,t,z,f,z,f,z,z,f,t,f,z,f,t,t,z,f,z,t,f,t,z,z,z,z,z,t,f,f,t,t,z,z,f,t,f,t,f,f,t,z,f,t,t,t,f,z,f,t,f,f,t,t,f,z,f,f,z,t,z,f,f,f,t,z,z,z,z,z,f,z,f,t,z,t,z,f,u])))))))))))))
theorem leg166 : Path 196649731568416901769261780972226995020665021188422 cp165 cp166 :=
  verified cp165 cp166 196649731568416901769261780972226995020665021188422 (by decide +kernel)
def cp167 := entry (gaps 87 (f::(gaps 58 (t::(gaps 14 (f::(gaps 7 (f::(gaps 2 (f::(gaps 4 (t::f::z::d::f::(gaps 4 [z,z,d,f,z,z,z,z,f,z,z,z,t,f,t,z,z,z,f,f,z,t,f,z,f,t,z,z,t,f,f,z,f,t,z,f,z,f,z,t,f,z,z,t,z,t,z,t,z,z,z,z,z,f,z,t,z,z,f,t,z,f,f,z,f,f,f,z,f,z,t,z,t,t,f,t,f,z,f,z,f,t,f,t,f,t,f,t,t,f,t,t,z,z,f,z,z,z,f,f,f,z,z,z,z,t,z,u])))))))))))))
theorem leg167 : Path 786598903972922408546422565270918814100906135131200 cp166 cp167 :=
  verified cp166 cp167 786598903972922408546422565270918814100906135131200 (by decide +kernel)
def cp168 := entry (gaps 88 (t::(gaps 58 (z::(gaps 14 (t::(gaps 7 (t::(gaps 2 (t::(gaps 4 (f::z::d::t::z::d::z::(gaps 4 [t,z,d,t,f,f,t,t,t,z,t,f,t,z,z,f,z,f,z,z,z,t,f,f,z,f,t,z,t,z,z,t,z,f,f,z,f,z,t,f,t,z,t,f,f,z,z,t,z,f,t,t,z,z,f,t,t,z,f,z,z,t,t,f,f,t,t,f,f,f,t,t,t,f,f,f,f,t,f,f,f,z,f,f,f,f,f,f,t,f,f,t,z,f,f,f,z,z,f,t,t,f,z,z,z,t,t,t,f,u])))))))))))))
theorem leg168 : Path 2752800416291452536586440884391682999006869082786142 cp167 cp168 :=
  verified cp167 cp168 2752800416291452536586440884391682999006869082786142 (by decide +kernel)
def cp169 := entry (gaps 89 (f::(gaps 59 (f::(gaps 14 (z::(gaps 7 (f::(gaps 2 (f::(gaps 4 (t::z::d::t::z::d::z::(gaps 4 [z,z,d,t,t,z,z,t,z,f,f,t,t,f,t,t,z,f,f,t,f,f,z,f,z,z,f,f,z,t,z,t,f,f,t,z,f,f,t,f,f,f,f,z,z,t,t,z,t,z,t,z,t,f,t,z,t,z,t,f,z,t,f,f,z,f,t,f,z,z,f,t,t,f,z,z,z,f,f,z,z,t,f,t,t,t,t,t,z,f,z,f,z,t,t,t,f,z,f,z,t,f,t,z,z,t,f,t,f,f,u])))))))))))))
theorem leg169 : Path 10617606465565573048746511256572453852481126448646644 cp168 cp169 :=
  verified cp168 cp169 10617606465565573048746511256572453852481126448646644 (by decide +kernel)
def cp170 := entry (gaps 90 (t::(gaps 60 (f::(gaps 13 (z::(gaps 8 (z::(gaps 2 (f::(gaps 4 (f::z::d::f::z::d::f::(gaps 4 [z,z,d,t,f,t,f,t,t,t,t,z,f,f,f,t,t,t,z,f,t,t,f,f,z,t,t,t,t,t,t,t,t,t,t,t,t,z,z,f,f,z,z,z,t,f,t,t,t,z,t,f,z,f,z,z,z,z,z,f,t,t,z,z,t,f,z,f,t,z,f,z,t,f,t,z,z,f,t,f,z,t,z,f,t,t,t,t,z,t,f,f,f,t,f,t,f,t,f,f,t,z,f,z,f,t,z,f,f,z,f,u])))))))))))))
theorem leg170 : Path 42462631186863194046088947689215461157330892109877394 cp169 cp170 :=
  verified cp169 cp170 42462631186863194046088947689215461157330892109877394 (by decide +kernel)
def cp171 := entry (gaps 91 (f::(gaps 61 (z::(gaps 13 (z::(gaps 8 (t::(gaps 2 (f::(gaps 4 (f::z::d::t::z::d::t::(gaps 4 [z,z,d,t,f,f,t,z,t,f,f,f,z,z,f,f,z,f,f,f,z,t,z,f,t,f,t,t,t,t,f,t,f,f,t,f,f,z,f,t,z,z,z,f,f,z,z,z,f,t,z,f,t,z,z,t,z,z,z,f,z,t,z,f,t,z,t,f,z,z,t,f,t,z,f,z,f,f,z,f,t,t,t,f,z,t,t,t,z,z,f,z,z,f,f,f,f,f,f,z,f,z,t,f,f,z,z,t,t,f,f,z,u])))))))))))))
theorem leg171 : Path 169842730072053678035458681825545848951555131415789632 cp170 cp171 :=
  verified cp170 cp171 169842730072053678035458681825545848951555131415789632 (by decide +kernel)
def cp172 := entry (gaps 92 (t::(gaps 61 (t::(gaps 14 (f::(gaps 8 (f::(gaps 2 (f::(gaps 4 (z::z::d::f::z::d::z::(gaps 4 [z,z,d,t,f,f,z,z,f,z,f,z,t,f,t,f,t,f,t,t,f,f,f,f,z,f,z,z,z,t,t,f,z,t,t,t,z,f,t,t,z,t,z,t,f,t,z,z,z,f,z,z,z,f,z,f,t,z,z,f,f,t,t,f,z,z,z,f,t,z,t,z,f,z,t,f,f,t,f,f,z,t,t,f,t,t,f,t,z,f,f,f,z,f,t,t,t,t,t,f,f,f,t,z,z,t,z,t,f,f,z,t,t,f,u])))))))))))))
theorem leg172 : Path 679370897452251628846476586297678774198532918712370084 cp171 cp172 :=
  verified cp171 cp172 679370897452251628846476586297678774198532918712370084 (by decide +kernel)
def cp173 := entry (gaps 93 (f::(gaps 62 (t::(gaps 14 (z::(gaps 8 (z::(gaps 2 (f::(gaps 4 (f::z::d::z::z::d::z::(gaps 4 [z,z,d,f,f,f,t,z,z,f,z,f,f,t,t,t,z,z,t,t,t,f,f,t,z,z,z,z,t,t,z,z,f,z,z,f,f,z,z,z,z,z,f,z,f,z,t,z,t,z,z,f,z,z,t,f,t,z,f,f,t,z,t,f,t,z,z,f,z,z,z,z,t,f,t,z,z,f,f,z,t,t,f,f,f,t,f,f,z,t,t,t,f,f,z,t,t,t,t,f,z,z,f,z,f,t,t,t,z,z,t,t,f,f,f,u])))))))))))))
theorem leg173 : Path 2717483566973043432090548157809357301621565862443183066 cp172 cp173 :=
  verified cp172 cp173 2717483566973043432090548157809357301621565862443183066 (by decide +kernel)
def cp174 := entry (gaps 94 (t::(gaps 62 (z::(gaps 14 (f::(gaps 8 (t::(gaps 2 (t::(gaps 5 (f::z::d::z::z::d::f::(gaps 4 [t,z,d,z,f,f,f,t,f,t,f,f,z,f,t,f,t,t,t,z,t,t,z,t,z,z,f,f,f,f,z,t,z,t,z,f,f,f,z,z,z,t,t,t,f,f,z,z,t,t,f,t,f,z,t,f,t,t,f,t,z,z,z,f,f,z,f,f,f,z,z,z,t,z,f,z,f,f,t,f,t,f,f,z,z,f,f,z,t,t,f,t,f,z,t,t,f,t,t,f,t,z,f,f,f,z,t,t,z,f,t,f,f,z,z,f,u])))))))))))))
theorem leg174 : Path 10670279537381880387671826015992552035851428483325543336 cp173 cp174 :=
  verified cp173 cp174 10670279537381880387671826015992552035851428483325543336 (by decide +kernel)
def cp175 := entry (gaps 95 (f::(gaps 63 (f::(gaps 14 (t::(gaps 8 (z::(gaps 2 (f::(gaps 5 (z::z::d::z::z::d::f::(gaps 4 [f,z,d,f,z,t,f,z,f,f,t,t,t,z,z,t,f,t,f,f,z,z,z,f,t,z,z,t,t,t,f,z,z,t,f,f,f,f,t,z,z,f,t,z,t,t,t,f,z,z,z,f,t,f,t,f,z,t,t,f,z,f,z,f,t,f,f,t,t,f,z,z,t,t,f,f,f,t,z,f,f,f,z,t,z,f,t,f,t,f,f,f,f,t,t,f,f,f,t,f,f,z,t,t,t,f,t,f,z,t,z,f,z,t,z,f,z,u])))))))))))))
theorem leg175 : Path 42481463419017228209996937263338878216709175986796596340 cp174 cp175 :=
  verified cp174 cp175 42481463419017228209996937263338878216709175986796596340 (by decide +kernel)
def cp176 := entry (gaps 96 (t::(gaps 64 (f::(gaps 14 (t::(gaps 7 (z::(gaps 3 (z::(gaps 5 (z::z::d::f::z::d::z::(gaps 4 [t,z,d,t,f,f,t,t,z,f,f,z,z,f,t,z,f,f,f,f,z,z,f,t,t,f,t,t,z,t,f,z,f,t,f,z,t,f,z,z,f,z,f,z,t,t,z,z,t,t,z,z,t,f,f,t,f,z,f,f,t,f,f,f,z,f,z,f,t,f,t,z,t,f,f,z,z,f,z,t,t,t,f,t,t,f,z,f,f,f,z,z,z,f,t,f,z,z,f,f,z,t,t,f,t,f,f,f,t,t,t,f,f,t,t,f,f,t,f,u])))))))))))))
theorem leg176 : Path 169244744546795184458495149669272542773004087587521815408 cp175 cp176 :=
  verified cp175 cp176 169244744546795184458495149669272542773004087587521815408 (by decide +kernel)
def cp177 := entry (gaps 97 (f::(gaps 65 (z::(gaps 14 (f::(gaps 7 (t::(gaps 3 (t::(gaps 5 (f::z::d::z::z::d::f::(gaps 4 [t,z,d,f,z,t,t,f,f,f,z,z,t,z,t,z,f,t,z,z,t,z,f,z,z,z,t,t,f,z,f,z,z,z,t,z,f,f,f,f,f,z,f,z,f,f,z,z,t,f,z,t,t,z,t,f,f,f,t,z,f,f,z,z,t,f,f,f,z,f,f,z,z,f,z,t,z,f,f,t,f,t,f,f,t,f,t,f,t,t,f,z,z,f,z,f,t,z,f,t,f,t,f,f,f,f,z,z,f,t,t,f,z,f,t,f,z,f,f,f,u])))))))))))))
theorem leg177 : Path 676297869057907009452487998551745991426658562687629321030 cp176 cp177 :=
  verified cp176 cp177 676297869057907009452487998551745991426658562687629321030 (by decide +kernel)
def cp178 := entry (gaps 98 (t::(gaps 65 (t::(gaps 15 (t::(gaps 7 (z::(gaps 3 (f::(gaps 5 (z::z::d::z::z::d::t::(gaps 4 [t,z,d,f,t,z,t,z,z,z,f,f,f,t,t,f,t,z,f,f,f,f,f,z,t,z,f,t,t,f,f,t,f,z,z,f,f,z,f,t,t,z,f,t,z,t,z,z,z,t,f,t,t,t,z,t,z,z,f,t,f,t,f,z,t,z,z,z,t,f,t,f,z,f,f,t,t,f,t,z,f,f,f,z,f,f,f,f,f,t,f,t,z,f,f,f,z,z,t,z,f,f,f,z,z,z,t,z,f,z,t,f,t,f,z,f,t,f,t,t,z,u])))))))))))))
theorem leg178 : Path 2705191452847601840515505300126542676658017791933745740464 cp177 cp178 :=
  verified cp177 cp178 2705191452847601840515505300126542676658017791933745740464 (by decide +kernel)
def cp179 := entry (gaps 99 (f::(gaps 66 (t::(gaps 15 (f::(gaps 7 (f::(gaps 3 (f::(gaps 5 (t::z::d::t::z::d::t::(gaps 4 [t,z,d,t,f,t,f,t,t,f,z,z,t,z,f,t,t,t,t,t,t,f,t,f,f,f,t,t,f,z,f,t,z,z,f,z,t,z,f,z,z,z,f,t,z,f,t,t,f,f,z,t,z,z,z,z,f,z,f,t,t,f,f,t,t,t,z,z,t,z,f,f,t,f,t,z,t,f,f,z,t,t,t,f,f,t,t,t,t,z,f,f,z,t,t,t,f,z,t,t,f,t,t,f,z,z,t,t,f,f,t,z,f,f,t,f,z,f,f,t,z,z,u])))))))))))))
theorem leg179 : Path 10820765788006381164767574503460839322687708411761080746628 cp178 cp179 :=
  verified cp178 cp179 10820765788006381164767574503460839322687708411761080746628 (by decide +kernel)
def cp180 := entry (gaps 100 (t::(gaps 66 (z::(gaps 15 (z::(gaps 8 (t::(gaps 3 (z::(gaps 5 (f::z::d::t::z::d::f::(gaps 4 [z,z,d,z,z,t,z,z,t,t,t,f,z,f,t,t,f,t,z,z,f,t,t,t,f,f,t,z,t,z,f,f,t,t,t,z,z,z,f,t,t,f,t,z,z,f,t,z,t,t,t,f,z,f,z,t,t,f,f,t,z,f,z,f,t,t,z,f,t,t,f,t,z,f,f,z,z,f,z,t,t,f,t,f,z,f,t,t,t,z,t,t,f,t,f,t,f,t,t,f,f,f,t,f,t,z,t,f,f,z,f,z,t,t,z,f,t,f,t,z,z,f,t,f,u])))))))))))))
theorem leg180 : Path 43281019637565493895570246676449559203634226261155777432736 cp179 cp180 :=
  verified cp179 cp180 43281019637565493895570246676449559203634226261155777432736 (by decide +kernel)
def cp181 := entry (gaps 101 (f::(gaps 67 (f::(gaps 15 (t::(gaps 8 (f::(gaps 3 (t::(gaps 5 (f::z::d::z::z::d::t::(gaps 4 [z,z,d,t,z,f,z,t,z,z,f,z,t,z,f,z,f,z,f,f,z,f,z,t,f,z,t,f,z,t,f,f,f,t,z,z,z,t,t,t,t,f,t,z,z,z,f,f,z,z,t,t,f,z,f,f,t,f,t,t,z,f,t,f,z,t,z,t,z,t,f,f,z,t,t,f,z,f,f,t,f,f,f,f,t,f,z,t,t,z,z,t,f,f,f,f,f,f,t,f,z,z,f,f,f,z,z,f,z,t,f,f,t,f,z,t,z,f,f,z,f,f,z,f,f,u])))))))))))))
theorem leg181 : Path 173122035035801944818780935356544897693749479308572702787132 cp180 cp181 :=
  verified cp180 cp181 173122035035801944818780935356544897693749479308572702787132 (by decide +kernel)
def cp182 := entry (gaps 102 (t::(gaps 68 (f::(gaps 14 (z::(gaps 9 (f::(gaps 3 (t::(gaps 5 (t::z::d::f::z::d::f::(gaps 4 [f,z,d,z,z,z,z,f,t,z,f,z,f,z,z,t,t,z,t,t,z,t,t,f,f,f,f,t,t,f,f,z,z,t,z,t,z,z,f,t,t,t,f,t,f,t,f,t,z,z,t,f,f,z,t,f,f,z,t,f,f,z,z,f,t,t,t,t,t,t,z,z,t,t,f,f,t,f,t,z,f,z,z,z,f,f,t,t,f,z,f,t,z,z,z,z,z,z,f,f,t,z,f,t,t,f,z,f,f,t,z,z,f,f,t,t,t,f,t,f,f,t,f,f,t,z,u])))))))))))))
theorem leg182 : Path 692471793524105209793967919012746208560198054813607755292334 cp181 cp182 :=
  verified cp181 cp182 692471793524105209793967919012746208560198054813607755292334 (by decide +kernel)
def cp183 := entry (gaps 103 (f::(gaps 69 (z::(gaps 14 (f::(gaps 9 (f::(gaps 3 (f::(gaps 5 (z::z::d::t::z::d::f::(gaps 4 [z,z,d,t,f,t,t,z,z,z,t,t,t,t,z,t,z,t,t,f,t,f,z,t,z,t,t,f,t,f,t,z,z,z,f,z,f,f,f,f,t,z,z,z,f,t,z,z,t,t,t,z,z,z,f,t,t,t,f,f,t,f,z,t,z,t,t,t,t,t,z,f,t,f,f,z,f,f,f,z,t,f,z,z,f,t,z,t,f,t,f,z,z,f,z,z,z,z,f,t,z,z,t,z,t,f,t,f,t,z,z,f,f,t,z,t,t,f,f,f,z,f,f,z,f,z,z,u])))))))))))))
theorem leg183 : Path 2769870827477318269694715853590113355593811312998958473228228 cp182 cp183 :=
  verified cp182 cp183 2769870827477318269694715853590113355593811312998958473228228 (by decide +kernel)
def cp184 := entry (gaps 104 (t::(gaps 69 (t::(gaps 15 (f::(gaps 9 (f::(gaps 3 (t::(gaps 5 (f::z::d::f::z::d::z::(gaps 4 [z,z,d,t,z,t,f,t,z,f,z,z,f,t,t,f,z,t,f,t,t,t,t,t,z,t,f,z,t,f,f,f,f,f,t,t,t,z,z,t,z,f,t,t,z,z,z,t,f,z,t,z,f,f,t,t,f,t,f,z,f,z,z,t,t,t,f,t,t,t,z,t,z,f,z,t,f,t,t,f,t,z,t,z,f,z,z,z,f,f,f,t,z,f,f,z,z,z,f,z,z,f,t,t,t,z,f,f,f,z,f,f,t,z,z,z,t,f,z,z,t,f,t,f,f,f,z,t,f,u])))))))))))))
theorem leg184 : Path 11079483285964030252749350002330705975243916168174669890136612 cp183 cp184 :=
  verified cp183 cp184 11079483285964030252749350002330705975243916168174669890136612 (by decide +kernel)
def cp185 := entry (gaps 105 (f::(gaps 70 (t::(gaps 15 (f::(gaps 9 (z::(gaps 3 (t::(gaps 5 (z::z::d::t::z::d::t::(gaps 4 [z,z,d,z,f,f,f,t,f,z,t,z,f,t,t,t,f,t,f,t,t,t,t,f,t,f,f,f,t,f,t,z,f,z,z,f,f,t,f,z,f,z,z,t,f,f,z,z,f,t,f,z,t,z,z,t,t,f,f,t,f,z,z,z,z,z,t,f,t,t,z,z,z,t,f,t,z,f,t,f,f,z,z,z,t,f,z,z,f,t,t,z,z,t,t,f,z,z,f,f,z,f,z,t,t,z,t,t,t,f,f,t,z,z,f,z,t,z,t,z,t,z,f,f,z,z,t,t,z,f,u])))))))))))))
theorem leg185 : Path 44317933119910878184967886597103324126158217854489093606602578 cp184 cp185 :=
  verified cp184 cp185 44317933119910878184967886597103324126158217854489093606602578 (by decide +kernel)
def cp186 := entry (gaps 106 (t::(gaps 70 (z::(gaps 16 (f::(gaps 8 (z::(gaps 3 (f::(gaps 6 (z::z::d::z::z::d::t::(gaps 4 [f,z,d,z,z,t,t,t,f,f,z,t,z,t,f,t,f,z,f,z,t,f,t,t,z,f,f,z,t,t,f,f,z,z,z,f,t,z,z,t,z,t,t,t,t,t,f,f,f,f,t,f,t,z,z,z,f,f,z,f,f,f,z,z,t,t,f,z,f,t,z,f,z,t,z,f,z,t,z,f,z,t,z,z,t,z,t,z,f,z,t,z,f,t,f,f,t,z,f,t,f,f,f,t,f,z,z,t,t,f,z,f,z,f,f,f,t,t,t,t,t,t,f,t,f,z,t,f,z,t,z,u])))))))))))))
theorem leg186 : Path 175962375363129800277490136647286267564927216795257305784453356 cp185 cp186 :=
  verified cp185 cp186 175962375363129800277490136647286267564927216795257305784453356 (by decide +kernel)
def cp187 := entry (gaps 107 (f::(gaps 71 (f::(gaps 16 (t::(gaps 8 (f::(gaps 3 (t::(gaps 6 (t::z::d::t::z::d::z::(gaps 4 [t,z,d,z,z,f,f,z,z,f,t,f,z,f,f,t,f,z,z,z,t,t,z,f,t,f,z,z,z,z,t,z,f,t,t,f,z,z,z,f,t,t,t,f,z,f,t,f,f,z,z,f,t,f,f,t,f,z,t,f,t,f,z,f,f,z,t,t,f,z,z,t,f,t,t,f,f,t,t,f,f,t,t,z,t,t,t,t,f,f,t,t,f,z,f,z,f,z,t,z,f,z,z,f,f,t,z,t,f,f,t,f,f,f,t,t,z,t,t,t,t,t,f,f,f,t,t,z,t,t,t,t,f,u])))))))))))))
theorem leg187 : Path 702540144336005488647579136847259225678150028003894115438034078 cp186 cp187 :=
  verified cp186 cp187 702540144336005488647579136847259225678150028003894115438034078 (by decide +kernel)
def cp188 := entry (gaps 108 (t::(gaps 72 (f::(gaps 16 (t::(gaps 8 (t::(gaps 3 (t::(gaps 5 (f::z::d::f::z::d::z::(gaps 5 [f,z,d,z,z,f,z,z,z,f,z,t,z,f,f,f,f,z,f,z,z,f,t,t,f,t,f,z,z,z,f,f,f,z,z,f,t,z,t,t,f,f,t,f,t,z,z,t,f,z,z,t,t,f,z,f,f,f,t,z,f,z,f,f,f,z,t,f,f,t,z,t,z,f,t,f,z,f,t,f,z,f,t,z,z,t,t,t,f,z,f,t,f,t,f,f,f,f,t,t,f,f,z,f,t,z,z,z,f,z,f,f,z,z,f,t,z,z,t,t,t,t,f,z,z,f,t,z,z,t,t,t,f,f,u])))))))))))))
theorem leg188 : Path 2467064976914909034964040394095723790884554140891900299068027448 cp187 cp188 :=
  verified cp187 cp188 2467064976914909034964040394095723790884554140891900299068027448 (by decide +kernel)
def cp189 := entry (gaps 109 (f::(gaps 73 (z::(gaps 16 (t::(gaps 8 (t::(gaps 3 (f::(gaps 5 (f::z::d::t::z::d::f::(gaps 5 [f,z,d,z,f,z,f,z,f,z,f,f,f,z,z,t,f,t,z,z,z,t,f,z,z,t,z,z,f,t,t,t,f,t,f,f,f,z,t,t,t,t,f,f,f,t,t,z,z,f,z,f,t,z,f,f,t,f,t,z,t,z,t,f,t,t,f,f,z,f,z,z,z,t,z,f,t,f,z,f,t,f,z,z,f,t,f,t,f,t,f,z,f,f,f,z,z,z,f,t,f,z,t,f,z,z,f,z,f,f,f,t,f,z,f,z,z,f,t,f,t,t,f,t,z,f,z,z,f,t,f,t,f,z,f,u])))))))))))))
theorem leg189 : Path 9525164307230523220229885423086559766585403463604482444082831000 cp188 cp189 :=
  verified cp188 cp189 9525164307230523220229885423086559766585403463604482444082831000 (by decide +kernel)
def cp190 := entry (gaps 110 (t::(gaps 73 (t::(gaps 17 (f::(gaps 8 (t::(gaps 3 (z::(gaps 5 (t::z::d::z::z::d::f::(gaps 5 [f,z,d,f,t,t,f,t,f,t,z,z,f,f,t,z,f,z,t,z,z,f,z,z,z,f,t,f,t,z,f,z,z,f,t,z,t,f,f,t,t,z,f,z,z,z,f,f,z,f,t,f,z,z,z,z,f,z,z,z,z,t,z,t,t,t,t,t,f,f,f,z,z,t,t,f,z,f,t,f,z,f,t,z,f,z,f,f,f,f,f,t,f,t,t,f,z,z,f,z,f,t,t,z,t,z,f,f,f,t,t,z,f,t,f,f,z,f,z,f,f,t,f,f,z,t,f,z,f,z,f,f,f,t,f,z,u])))))))))))))
theorem leg190 : Path 38100657204402164227065319958601109630048113317111365497879229318 cp189 cp190 :=
  verified cp189 cp190 38100657204402164227065319958601109630048113317111365497879229318 (by decide +kernel)
def cp191 := entry (gaps 111 (f::(gaps 74 (t::(gaps 17 (t::(gaps 8 (f::(gaps 3 (t::(gaps 5 (t::z::d::t::z::d::f::(gaps 5 [t,z,d,t,t,f,z,z,f,t,t,t,t,t,f,t,z,z,z,t,t,z,f,z,f,t,f,t,z,z,z,f,z,f,t,f,f,t,t,z,f,f,t,t,z,t,f,t,t,t,f,t,f,z,f,f,z,z,f,t,z,f,t,t,z,z,z,z,z,f,z,t,z,t,f,f,t,f,z,f,t,f,z,z,t,f,f,t,t,t,t,z,f,f,t,f,t,z,f,f,f,z,t,z,z,z,t,t,t,z,t,z,t,z,f,z,t,f,f,f,t,z,f,z,t,t,z,t,f,f,f,t,t,z,f,t,t,f,u])))))))))))))
theorem leg191 : Path 152402628793088728254407058100647238973809121723038381617706292580 cp190 cp191 :=
  verified cp190 cp191 152402628793088728254407058100647238973809121723038381617706292580 (by decide +kernel)
def cp192 := entry (gaps 112 (t::(gaps 74 (z::(gaps 18 (z::(gaps 7 (t::(gaps 4 (z::(gaps 5 (z::z::d::f::z::d::z::(gaps 5 [f,z,d,t,f,f,f,z,f,f,f,t,z,t,t,z,z,f,z,t,t,t,f,z,z,f,f,z,f,z,z,f,z,t,z,t,t,t,z,z,z,f,f,f,z,t,f,z,t,f,t,t,f,t,t,z,t,t,f,f,t,z,z,f,z,z,t,z,t,z,f,t,t,t,z,z,f,f,t,f,z,f,t,z,t,z,z,f,t,t,t,z,t,t,z,f,f,z,t,t,t,f,t,t,z,z,t,f,t,z,z,z,z,z,t,f,t,z,z,z,f,z,t,f,t,f,z,z,f,z,z,f,t,z,t,z,t,f,f,u])))))))))))))
theorem leg192 : Path 608879179617386058879170027784870961239638860992250133364653111226 cp191 cp192 :=
  verified cp191 cp192 608879179617386058879170027784870961239638860992250133364653111226 (by decide +kernel)
def cp193 := entry (gaps 113 (f::(gaps 75 (f::(gaps 18 (f::(gaps 7 (t::(gaps 4 (f::(gaps 5 (f::z::d::t::z::d::t::(gaps 5 [f,z,d,f,z,z,t,t,z,t,t,z,z,z,z,z,t,z,t,f,t,z,z,t,t,t,z,z,f,f,f,f,z,t,f,z,t,t,f,z,t,z,z,f,z,t,z,z,f,z,f,t,t,z,z,z,f,z,f,z,f,z,z,f,z,z,z,z,f,f,t,z,t,t,z,f,f,t,z,f,t,f,z,z,z,z,f,f,z,t,t,z,z,t,z,t,t,f,t,f,t,f,f,t,z,f,t,z,f,z,f,z,z,z,t,z,f,z,f,z,f,f,t,z,f,f,t,z,f,f,z,f,z,z,z,z,z,f,z,f,u])))))))))))))
theorem leg193 : Path 2434785382914575381378221906521717571552800087698570066957407450332 cp192 cp193 :=
  verified cp192 cp193 2434785382914575381378221906521717571552800087698570066957407450332 (by decide +kernel)
def cp194 := entry (gaps 114 (t::(gaps 76 (f::(gaps 17 (z::(gaps 8 (t::(gaps 3 (t::(gaps 6 (f::z::d::f::z::d::f::(gaps 5 [f,z,d,f,f,z,z,t,t,z,t,f,f,f,f,z,z,t,t,z,z,t,t,f,z,f,z,t,t,t,f,t,z,t,f,z,z,z,t,z,z,t,t,z,z,f,t,z,z,z,f,t,z,f,t,t,t,z,f,z,t,t,f,t,t,f,z,t,z,f,z,z,z,t,z,t,t,z,z,t,z,f,t,z,z,z,f,t,f,t,f,z,f,t,t,t,f,f,f,f,f,f,z,f,z,t,z,z,t,f,f,f,z,z,t,t,f,f,f,f,f,t,z,z,t,t,z,z,t,t,f,f,f,z,z,z,z,f,f,f,z,u])))))))))))))
theorem leg194 : Path 9707800764302655962284065666748532548731846151043349538111383080860 cp193 cp194 :=
  verified cp193 cp194 9707800764302655962284065666748532548731846151043349538111383080860 (by decide +kernel)
def cp195 := entry (gaps 115 (f::(gaps 77 (z::(gaps 17 (f::(gaps 8 (t::(gaps 3 (z::(gaps 6 (z::z::d::z::z::d::f::(gaps 5 [t,z,d,f,t,f,t,z,t,f,z,z,t,z,t,t,f,f,t,f,f,z,t,t,f,f,z,f,f,t,t,t,t,f,t,f,f,z,z,z,t,z,t,t,z,t,t,z,z,f,z,z,f,t,z,t,t,t,t,z,t,f,z,z,f,z,z,f,f,f,z,f,z,t,t,t,f,z,f,t,t,f,z,z,f,z,f,z,f,f,f,t,f,z,t,t,f,z,z,z,z,z,t,f,f,t,t,z,t,z,z,z,t,z,t,f,f,z,z,z,z,f,z,f,t,f,z,f,t,f,f,z,z,t,z,z,z,f,t,t,f,t,f,u])))))))))))))
theorem leg195 : Path 38799862289854978285907440707655599363090738062511118402161034462874 cp194 cp195 :=
  verified cp194 cp195 38799862289854978285907440707655599363090738062511118402161034462874 (by decide +kernel)
def cp196 := entry (gaps 116 (t::(gaps 77 (t::(gaps 18 (z::(gaps 8 (f::(gaps 3 (z::(gaps 6 (t::z::d::t::z::d::z::(gaps 5 [t,z,d,f,t,t,t,t,z,z,f,z,t,z,t,t,t,f,z,z,z,f,f,z,t,t,f,z,z,z,t,f,f,z,t,z,t,z,t,f,z,t,z,z,t,z,z,z,z,t,t,f,f,t,f,z,z,f,t,t,t,t,f,z,f,f,t,z,f,f,z,f,f,t,f,t,f,t,f,z,t,f,t,z,f,f,f,f,f,t,t,z,f,t,t,f,f,t,z,z,z,z,t,z,z,f,t,z,z,z,f,z,t,t,t,z,z,t,z,z,z,f,f,f,z,f,t,f,z,f,z,t,z,t,t,z,z,f,z,t,f,f,f,f,u])))))))))))))
theorem leg196 : Path 155199449134311506202083039775278498794108152957946341982976606769476 cp195 cp196 :=
  verified cp195 cp196 155199449134311506202083039775278498794108152957946341982976606769476 (by decide +kernel)
def cp197 := entry (gaps 117 (f::(gaps 78 (t::(gaps 18 (f::(gaps 8 (f::(gaps 3 (z::(gaps 6 (t::z::d::t::z::d::z::(gaps 5 [z,z,d,f,z,z,t,f,f,t,t,f,t,z,z,f,t,t,f,f,z,z,t,f,f,z,t,f,z,z,z,z,f,z,z,f,z,f,f,t,z,t,f,z,f,z,f,z,z,t,f,z,f,t,f,t,z,z,z,t,f,t,z,z,t,t,t,f,f,z,z,f,z,f,f,f,f,f,f,t,t,z,f,z,t,t,t,t,t,z,t,z,t,z,t,f,z,f,z,f,z,z,t,t,z,f,z,z,f,z,f,f,t,f,t,z,f,t,t,z,z,f,t,t,f,f,z,f,t,f,f,t,t,t,f,z,f,f,f,t,z,z,z,z,f,u])))))))))))))
theorem leg197 : Path 620797796512137617866785436045769324167910701847459589471866814116838 cp196 cp197 :=
  verified cp196 cp197 620797796512137617866785436045769324167910701847459589471866814116838 (by decide +kernel)
def cp198 := entry (gaps 118 (t::(gaps 78 (z::(gaps 18 (z::(gaps 9 (z::(gaps 3 (f::(gaps 6 (f::z::d::f::z::d::t::(gaps 5 [f,z,d,t,f,t,f,f,t,t,z,f,t,t,f,t,f,t,z,t,z,t,t,z,t,f,z,f,z,f,t,f,f,f,t,z,t,f,t,z,z,f,f,f,f,z,z,t,f,f,t,f,z,z,t,z,t,z,f,z,t,t,f,z,t,f,f,z,t,t,z,t,z,f,t,t,t,t,t,z,t,z,t,f,t,f,t,t,t,z,z,z,z,z,z,f,t,f,f,f,f,z,t,f,z,t,f,z,f,f,f,t,z,f,f,z,t,z,t,z,f,f,z,t,f,z,t,f,z,f,z,f,t,t,f,t,f,t,t,z,z,f,z,z,f,z,u])))))))))))))
theorem leg198 : Path 2483173633799071789736984973402381792861808823266648664986480660084116 cp197 cp198 :=
  verified cp197 cp198 2483173633799071789736984973402381792861808823266648664986480660084116 (by decide +kernel)
def cp199 := entry (gaps 119 (f::(gaps 79 (f::(gaps 18 (f::(gaps 9 (z::(gaps 3 (f::(gaps 6 (f::z::d::f::z::d::z::(gaps 5 [z,z,d,t,t,f,z,t,f,t,f,t,t,f,t,f,f,z,z,f,z,z,f,t,t,z,z,z,t,f,f,f,z,t,t,f,f,t,z,z,f,t,z,f,f,f,f,t,z,z,f,z,t,t,z,z,z,t,z,f,f,z,z,t,z,f,t,t,z,t,t,z,z,z,f,t,t,t,t,z,z,z,z,f,f,f,f,t,t,z,f,z,z,z,z,f,z,f,z,z,z,t,t,z,t,t,z,t,f,t,t,z,z,t,t,f,t,t,t,t,f,t,f,t,z,t,t,z,t,f,f,f,z,t,f,f,f,f,t,z,f,f,f,z,f,f,t,f,u])))))))))))))
theorem leg199 : Path 9932676982946808477217783122828828578236966704168329600362692484621556 cp198 cp199 :=
  verified cp198 cp199 9932676982946808477217783122828828578236966704168329600362692484621556 (by decide +kernel)
def cp200 := entry (gaps 120 (t::(gaps 80 (f::(gaps 17 (z::(gaps 10 (f::(gaps 3 (f::(gaps 5 (f::z::d::t::(gaps 2 (t::(gaps 4 (z::(gaps 2 [f,z,z,z,z,z,z,z,f,t,z,z,z,z,z,t,f,t,z,t,f,z,t,z,z,t,t,t,z,f,z,f,z,f,t,z,f,f,f,f,f,f,f,z,z,t,f,t,t,z,z,f,f,f,z,z,f,t,f,z,z,t,f,t,t,z,t,t,f,f,t,z,z,t,t,t,z,f,z,z,f,t,t,t,z,t,z,t,f,z,z,z,f,f,f,f,z,z,t,f,z,z,t,z,z,f,f,t,z,f,t,f,f,f,t,t,t,f,f,f,f,z,z,t,z,z,f,z,z,t,t,z,z,z,z,f,z,t,t,t,f,f,t,z,f,f,u])))))))))))))))))
theorem leg200 : Path 30995298247946911057304687426957034481226545555315289504431600893903258 cp199 cp200 :=
  verified cp199 cp200 30995298247946911057304687426957034481226545555315289504431600893903258 (by decide +kernel)
def cp201 := entry (gaps 121 (f::(gaps 81 (z::(gaps 17 (t::(gaps 10 (f::(gaps 3 (z::(gaps 5 (z::z::d::t::(gaps 2 (z::(gaps 4 (f::(gaps 2 [t,z,t,t,f,f,f,z,f,t,f,f,f,f,t,t,t,z,f,z,z,t,f,t,f,t,t,z,t,t,z,t,f,f,z,f,f,t,z,t,t,t,z,t,f,t,z,f,f,t,t,f,f,z,f,f,t,f,f,t,f,t,f,z,t,t,f,f,f,f,t,f,f,t,f,t,z,t,f,z,f,z,t,t,z,z,z,z,f,t,z,z,f,t,t,t,f,z,t,z,t,z,t,t,z,f,t,z,z,t,z,f,z,z,f,t,t,f,z,z,z,t,z,t,t,z,f,f,z,t,f,z,f,z,z,f,f,t,f,t,f,z,f,z,t,t,z,u])))))))))))))))))
theorem leg201 : Path 115245783307947321377652304643469845814445575258062930492442647863710714 cp200 cp201 :=
  verified cp200 cp201 115245783307947321377652304643469845814445575258062930492442647863710714 (by decide +kernel)
def cp202 := entry (gaps 122 (t::(gaps 81 (t::(gaps 18 (t::(gaps 10 (t::(gaps 3 (f::(gaps 5 (f::z::d::f::(gaps 2 (z::(gaps 4 (z::(gaps 2 [z,f,t,t,t,f,z,z,z,t,f,t,z,t,f,f,z,t,z,f,t,f,z,z,t,t,f,t,z,t,z,z,t,t,z,z,z,f,f,t,t,z,f,t,z,t,t,z,t,z,t,z,f,z,f,f,z,z,z,f,t,f,z,f,t,t,z,z,t,f,z,z,z,f,f,f,z,z,f,t,f,f,t,f,z,f,z,z,f,z,z,f,f,z,t,t,f,t,t,t,t,t,t,f,z,t,z,z,f,t,t,f,f,z,f,z,t,f,t,z,z,t,t,t,f,z,t,t,f,t,z,t,f,f,z,f,t,z,f,f,f,t,f,f,t,f,z,z,u])))))))))))))))))
theorem leg202 : Path 460983133206078276802465374165207942240240498833729544168325497342175778 cp201 cp202 :=
  verified cp201 cp202 460983133206078276802465374165207942240240498833729544168325497342175778 (by decide +kernel)
def cp203 := entry (gaps 123 (f::(gaps 82 (t::(gaps 18 (t::(gaps 10 (z::(gaps 3 (z::(gaps 5 (f::z::d::f::(gaps 2 (f::(gaps 4 (z::(gaps 2 [z,z,f,z,z,z,f,f,f,f,z,t,f,t,t,f,t,f,z,z,z,z,f,f,f,f,z,f,z,t,t,z,z,t,z,t,z,z,z,f,f,z,z,t,f,f,t,z,t,z,z,t,f,f,f,t,z,z,t,f,f,t,z,t,t,z,f,t,f,f,f,z,t,f,t,t,f,z,f,z,f,z,f,f,t,f,f,z,f,f,z,f,t,f,t,f,f,f,t,t,t,t,t,f,t,t,t,z,f,z,t,f,z,t,f,f,t,z,f,z,f,t,f,t,f,t,t,f,f,f,z,z,f,z,t,f,z,z,t,t,t,z,f,z,f,f,t,z,t,f,u])))))))))))))))))
theorem leg203 : Path 1843932532798602098501717652252160278946755303339708042635119022385022608 cp202 cp203 :=
  verified cp202 cp203 1843932532798602098501717652252160278946755303339708042635119022385022608 (by decide +kernel)
def cp204 := entry (gaps 124 (t::(gaps 82 (z::(gaps 19 (z::(gaps 9 (f::(gaps 4 (z::(gaps 5 (z::z::d::z::(gaps 2 (z::(gaps 4 (z::(gaps 2 [f,t,t,f,f,t,f,f,z,z,f,f,z,f,t,t,t,z,z,z,t,f,t,z,f,z,z,z,f,z,t,z,t,t,z,z,t,f,f,f,t,z,t,f,t,z,f,f,f,t,z,f,z,t,z,t,f,t,z,z,f,t,t,z,z,f,t,t,t,z,f,z,f,z,f,t,f,t,f,f,f,f,f,t,z,f,z,t,f,t,f,f,z,f,f,f,z,z,f,t,t,t,t,f,f,t,t,z,t,f,t,z,t,t,z,z,f,z,t,f,f,z,f,f,f,f,t,f,z,z,t,z,f,f,t,z,t,z,t,f,t,z,t,f,f,t,z,z,z,f,f,u])))))))))))))))))
theorem leg204 : Path 7369595245347128712086222292972801310737597245864967297381973295127041332 cp203 cp204 :=
  verified cp203 cp204 7369595245347128712086222292972801310737597245864967297381973295127041332 (by decide +kernel)
def cp205 := entry (gaps 125 (f::(gaps 83 (f::(gaps 19 (t::(gaps 9 (z::(gaps 4 (z::(gaps 5 (f::z::d::z::(gaps 2 (z::(gaps 4 (t::(gaps 2 [f,f,t,z,z,f,f,f,f,f,t,f,t,t,z,t,f,z,t,f,t,f,z,f,z,t,t,f,z,z,f,t,z,z,f,t,z,z,z,f,z,t,z,z,f,z,f,z,t,z,f,f,z,t,t,t,t,t,f,z,z,z,t,t,z,t,t,z,z,f,t,z,z,f,t,z,f,f,f,z,z,z,z,f,z,t,f,t,z,f,f,z,t,f,t,t,f,z,f,z,t,t,t,f,z,f,t,z,z,f,f,z,z,t,z,f,f,f,t,z,z,t,f,t,t,t,z,f,t,z,t,t,f,t,z,z,z,z,z,f,f,z,z,f,z,f,z,f,z,f,t,z,u])))))))))))))))))
theorem leg205 : Path 29472246095541235166424240855855365241917766988221375247536719508493700004 cp204 cp205 :=
  verified cp204 cp205 29472246095541235166424240855855365241917766988221375247536719508493700004 (by decide +kernel)
def cp206 := entry (gaps 126 (t::(gaps 84 (f::(gaps 18 (z::(gaps 10 (z::(gaps 4 (t::(gaps 5 (z::z::d::z::(gaps 2 (f::(gaps 4 (z::(gaps 2 [f,z,t,z,t,z,t,f,f,f,f,z,f,z,t,z,f,z,t,f,t,f,z,f,z,z,f,f,z,f,t,z,f,t,t,f,t,z,t,t,f,f,z,t,t,z,t,t,f,z,f,f,z,f,f,f,t,t,f,z,f,t,t,f,t,f,t,t,f,z,t,t,z,t,t,t,f,t,t,f,z,z,z,f,f,t,z,f,z,t,t,f,t,z,f,t,f,t,f,f,t,f,t,f,t,f,z,z,f,f,t,f,z,t,t,f,t,t,z,z,f,t,z,f,t,t,z,t,z,z,z,t,f,f,z,f,z,z,z,f,t,f,z,f,f,f,f,f,f,f,z,z,z,u])))))))))))))))))
theorem leg206 : Path 117888696809400491058872486975260531997630685556385073518277495478495571418 cp205 cp206 :=
  verified cp205 cp206 117888696809400491058872486975260531997630685556385073518277495478495571418 (by decide +kernel)
def cp207 := entry (gaps 127 (f::(gaps 85 (z::(gaps 18 (z::(gaps 10 (t::(gaps 4 (t::(gaps 5 (z::z::d::f::(gaps 2 (t::(gaps 4 (z::(gaps 2 [t,f,z,f,f,z,f,z,z,f,f,z,t,z,t,f,f,z,z,z,z,z,z,f,t,z,f,z,z,z,f,f,t,t,z,z,f,f,t,t,f,f,f,t,z,z,t,f,f,f,t,t,t,t,f,t,t,t,f,z,z,t,f,z,z,t,f,z,f,z,z,f,f,f,t,z,t,f,t,f,t,z,z,f,t,z,z,t,f,t,f,f,f,z,t,z,f,f,f,z,f,f,f,f,f,f,t,z,f,t,z,f,t,t,f,f,f,t,z,f,f,z,z,t,z,t,z,z,z,f,z,t,z,z,t,f,f,z,z,f,z,f,t,f,t,t,t,t,t,t,f,z,z,t,f,u])))))))))))))))))
theorem leg207 : Path 471554499664837514628665471452881198236554800579913177774903802387515943728 cp206 cp207 :=
  verified cp206 cp207 471554499664837514628665471452881198236554800579913177774903802387515943728 (by decide +kernel)
def cp208 := entry (gaps 128 (t::(gaps 85 (t::(gaps 19 (t::(gaps 10 (t::(gaps 4 (t::(gaps 5 (f::z::d::t::(gaps 2 (f::(gaps 4 (t::(gaps 2 [z,t,t,t,z,f,f,t,t,t,t,t,t,f,t,f,t,f,f,t,t,z,z,z,t,z,t,z,f,f,t,z,t,f,z,f,t,f,t,t,z,z,z,z,z,t,t,t,z,z,f,z,z,z,z,z,f,t,f,z,t,f,z,z,z,z,z,t,f,f,f,t,f,z,f,t,t,z,f,f,f,z,f,f,z,z,f,t,z,f,f,z,z,t,t,t,f,t,t,f,f,t,t,t,t,t,z,z,t,z,z,t,z,t,f,z,z,f,z,t,t,f,z,t,t,t,t,z,z,f,f,t,t,z,t,z,z,t,z,f,f,f,z,f,f,t,t,t,t,t,f,t,z,t,z,f,u])))))))))))))))))
theorem leg208 : Path 1886217998633021985597522589137045282982715439367918507168731554647171426656 cp207 cp208 :=
  verified cp207 cp208 1886217998633021985597522589137045282982715439367918507168731554647171426656 (by decide +kernel)
def cp209 := entry (gaps 129 (f::(gaps 86 (t::(gaps 19 (z::(gaps 10 (f::(gaps 4 (z::(gaps 5 (f::z::d::t::(gaps 2 (f::(gaps 4 (f::(gaps 2 [f,f,z,f,f,t,z,f,z,z,t,z,z,f,f,f,f,z,f,t,z,f,t,t,z,t,z,f,f,t,t,f,f,z,z,t,f,f,f,t,f,t,z,t,f,z,z,f,z,z,f,t,f,t,z,t,t,t,f,z,t,z,z,t,z,t,z,z,f,z,f,z,f,f,z,t,z,f,t,t,t,f,f,t,f,z,f,z,z,t,t,f,z,t,f,t,f,f,t,f,z,f,t,t,t,t,z,f,t,t,z,t,t,t,z,t,z,f,f,t,f,f,t,t,f,t,t,z,f,f,t,z,t,z,z,z,f,t,t,f,t,t,f,f,t,z,t,t,t,t,f,f,z,z,z,t,z,u])))))))))))))))))
theorem leg209 : Path 7544871994505759869472951059873701618831647818371590335423170671501394202246 cp208 cp209 :=
  verified cp208 cp209 7544871994505759869472951059873701618831647818371590335423170671501394202246 (by decide +kernel)
def cp210 := entry (gaps 130 (t::(gaps 86 (z::(gaps 19 (t::(gaps 11 (z::(gaps 4 (z::(gaps 5 (z::z::d::z::(gaps 2 (f::(gaps 4 (t::(gaps 2 [f,z,t,t,f,f,t,f,z,t,z,t,f,f,t,z,t,t,f,f,f,z,z,f,f,f,f,f,t,t,f,f,z,z,z,t,f,z,f,z,f,z,z,t,t,t,f,z,f,f,f,f,t,f,f,t,f,z,f,z,t,z,z,z,z,z,z,z,f,f,t,z,t,t,t,f,f,f,z,t,t,f,z,f,f,t,f,f,z,t,f,f,t,t,z,f,f,z,f,f,t,f,z,t,t,t,z,t,z,t,z,z,t,t,z,z,z,t,t,z,f,z,f,t,f,f,t,z,t,t,z,z,z,z,f,z,f,z,t,f,f,t,f,z,f,z,z,t,t,t,f,z,t,z,z,t,t,t,f,u])))))))))))))))))
theorem leg210 : Path 30179451168498565344881156880734371596986492662691835714568142245950672398562 cp209 cp210 :=
  verified cp209 cp210 30179451168498565344881156880734371596986492662691835714568142245950672398562 (by decide +kernel)
def cp211 := entry (gaps 131 (f::(gaps 87 (f::(gaps 19 (f::(gaps 11 (t::(gaps 4 (f::(gaps 5 (t::z::d::t::(gaps 2 (t::(gaps 4 (z::(gaps 2 [f,f,f,f,z,t,z,f,f,z,f,z,f,z,f,f,t,z,z,f,t,z,z,z,t,t,z,t,f,f,z,f,t,f,z,z,t,z,t,f,t,z,t,f,t,t,f,t,t,z,f,z,z,t,z,f,t,z,t,z,z,t,f,t,f,t,t,f,t,t,f,z,t,z,z,t,z,t,t,t,f,f,t,f,t,z,f,z,t,t,z,z,f,t,z,t,t,f,f,t,z,f,t,t,f,t,z,z,z,z,z,f,t,f,z,f,z,t,f,z,t,f,f,z,f,z,f,z,z,t,z,f,z,z,f,f,f,f,t,z,z,f,f,t,f,f,z,t,f,t,f,t,t,t,z,t,f,t,f,f,u])))))))))))))))))
theorem leg211 : Path 120717767864469787246513980164177051497063031659901222524894391891704442662626 cp210 cp211 :=
  verified cp210 cp211 120717767864469787246513980164177051497063031659901222524894391891704442662626 (by decide +kernel)
def cp212 := entry (gaps 132 (t::(gaps 88 (f::(gaps 19 (t::(gaps 11 (t::(gaps 4 (f::(gaps 4 (t::(gaps 2 (z::(gaps 2 (z::(gaps 4 (f::(gaps 2 [t,f,f,z,t,t,t,f,z,z,z,f,f,f,f,f,f,f,t,z,f,z,t,t,z,t,z,f,z,t,z,f,z,t,t,t,t,z,f,f,z,t,f,t,f,f,z,t,f,f,z,z,z,f,f,t,t,z,z,z,f,t,z,f,t,f,t,z,z,t,t,t,t,z,t,t,z,f,f,t,f,z,f,f,f,z,t,f,t,f,z,f,f,z,z,z,t,f,z,f,z,t,z,t,f,f,z,f,z,z,z,f,z,f,t,f,f,t,z,t,t,z,z,t,f,f,f,f,z,t,t,f,f,z,f,t,t,t,z,z,f,f,t,z,f,z,t,t,z,f,f,f,t,t,z,z,f,f,f,z,f,u])))))))))))))))))))
theorem leg212 : Path 471434815730736808697308169050911869361465807431757340283617892168517140708050 cp211 cp212 :=
  verified cp211 cp212 471434815730736808697308169050911869361465807431757340283617892168517140708050 (by decide +kernel)
def cp213 := entry (gaps 133 (f::(gaps 89 (z::(gaps 19 (z::(gaps 11 (t::(gaps 4 (f::(gaps 4 (f::(gaps 2 (t::(gaps 2 (t::(gaps 4 (z::(gaps 2 [f,t,f,t,z,t,z,f,z,t,f,f,z,t,t,f,f,f,t,z,t,t,t,t,z,f,f,t,f,t,z,f,t,z,z,f,t,z,f,z,z,z,t,t,f,f,t,t,f,t,f,t,t,z,z,f,z,z,z,z,f,z,z,t,f,t,z,t,f,f,z,f,t,f,t,t,z,f,t,f,f,t,f,t,t,f,t,z,f,f,t,f,t,f,z,z,t,z,t,f,f,t,t,t,z,z,t,f,f,z,z,f,f,f,z,f,z,f,z,z,t,z,f,t,z,z,z,z,t,t,f,f,z,t,f,z,t,t,z,f,f,t,z,z,t,f,t,f,z,t,t,t,z,t,z,f,f,t,t,f,f,z,u])))))))))))))))))))
theorem leg213 : Path 1874303007195804894500484924597851140768930755586929451195371264110161814304924 cp212 cp213 :=
  verified cp212 cp213 1874303007195804894500484924597851140768930755586929451195371264110161814304924 (by decide +kernel)
def cp214 := entry (gaps 134 (t::(gaps 89 (t::(gaps 20 (t::(gaps 11 (f::(gaps 4 (t::(gaps 4 (t::(gaps 2 (f::(gaps 2 (f::(gaps 4 (f::(gaps 2 [f,f,t,t,f,z,f,z,f,t,f,t,f,z,t,t,z,t,z,t,z,z,f,f,t,f,z,t,f,t,z,z,z,f,t,z,z,t,f,z,z,f,t,f,z,z,t,f,f,f,z,f,z,t,f,z,f,z,f,z,f,f,z,t,f,t,z,t,f,f,t,t,z,t,z,f,t,f,f,z,z,f,f,f,t,f,f,z,t,t,z,f,f,f,t,z,t,t,t,z,z,f,t,t,z,f,t,z,z,t,z,f,t,t,f,f,f,f,f,z,t,t,f,z,z,f,z,z,t,f,f,z,t,t,z,t,t,f,z,t,t,z,z,f,t,z,f,f,t,t,f,t,z,z,z,t,t,z,t,f,z,t,t,f,u])))))))))))))))))))
theorem leg214 : Path 7497212028756259631334789058596737547793940066663254569868673209344937620551570 cp213 cp214 :=
  verified cp213 cp214 7497212028756259631334789058596737547793940066663254569868673209344937620551570 (by decide +kernel)
def cp215 := entry (gaps 135 (f::(gaps 90 (t::(gaps 20 (z::(gaps 11 (z::(gaps 4 (t::(gaps 4 (t::(gaps 2 (f::(gaps 2 (f::(gaps 4 (z::(gaps 2 [z,f,t,f,z,t,z,t,f,z,z,f,t,z,z,f,z,t,t,t,t,t,z,z,t,f,t,f,f,f,f,f,z,z,z,z,t,f,t,f,t,t,f,z,f,t,z,f,f,z,f,z,z,t,f,z,z,t,t,t,z,t,f,t,f,z,f,f,z,z,t,t,f,z,z,t,f,z,t,t,f,f,t,t,z,f,z,t,t,f,z,t,t,t,z,z,z,t,t,z,f,f,z,t,z,t,z,z,f,t,t,f,z,t,f,z,z,z,z,t,t,f,f,t,z,f,f,z,t,z,z,t,t,f,z,z,t,f,t,t,f,z,f,f,z,z,t,t,z,t,f,f,z,f,z,t,f,z,z,f,t,t,f,f,f,u])))))))))))))))))))
theorem leg215 : Path 29988848114998078578672005594592283175693430500391440563623508050874292187587604 cp214 cp215 :=
  verified cp214 cp215 29988848114998078578672005594592283175693430500391440563623508050874292187587604 (by decide +kernel)
def cp216 := entry (gaps 136 (t::(gaps 90 (z::(gaps 21 (t::(gaps 11 (t::(gaps 3 (f::(gaps 5 (z::(gaps 2 (z::(gaps 2 (t::(gaps 4 (z::(gaps 2 [t,f,z,f,f,z,f,f,t,f,f,z,f,z,f,z,t,t,t,t,t,f,f,t,t,f,t,z,t,f,f,f,t,z,t,z,f,t,t,t,t,t,t,t,z,t,z,t,f,f,z,z,f,f,t,f,t,f,t,z,f,z,f,f,t,f,z,t,f,t,z,z,z,f,f,z,f,z,z,t,z,z,f,t,z,t,f,t,f,f,t,t,f,t,z,f,z,t,f,z,t,t,f,t,t,t,t,z,f,z,t,f,t,t,z,t,z,z,z,t,f,f,z,f,z,t,t,f,t,t,z,t,f,f,t,z,t,z,f,t,f,t,f,t,f,z,t,f,z,z,f,z,t,f,f,t,z,t,z,f,z,t,f,z,z,f,u])))))))))))))))))))
theorem leg216 : Path 119680922322325218574420871221472684503424087613178363533112183008968191602384398 cp215 cp216 :=
  verified cp215 cp216 119680922322325218574420871221472684503424087613178363533112183008968191602384398 (by decide +kernel)
def cp217 := entry (gaps 137 (f::(gaps 91 (f::(gaps 21 (f::(gaps 11 (t::(gaps 3 (t::(gaps 5 (z::(gaps 2 (z::(gaps 2 (z::(gaps 4 (z::(gaps 2 [t,f,t,f,z,t,z,f,z,f,f,f,f,z,z,z,t,t,z,f,f,z,t,f,t,f,t,t,t,f,f,f,f,t,f,t,t,z,z,f,f,z,z,f,t,z,z,t,t,f,f,f,f,z,f,z,f,z,z,z,z,f,f,t,f,f,t,f,f,z,f,t,f,t,t,f,t,f,f,f,f,t,f,z,z,z,f,f,f,z,f,t,f,f,z,t,f,t,z,t,t,f,f,f,t,t,t,z,t,f,t,z,f,t,z,z,z,f,z,t,z,z,t,f,f,t,f,f,f,t,z,z,f,z,f,z,z,z,t,z,f,f,f,f,f,t,t,z,t,z,f,f,t,z,z,f,z,z,z,t,f,t,z,t,z,f,z,u])))))))))))))))))))
theorem leg217 : Path 478449219151633778557416333728994289813544566631169529585068759222450536649081008 cp216 cp217 :=
  verified cp216 cp217 478449219151633778557416333728994289813544566631169529585068759222450536649081008 (by decide +kernel)
def cp218 := entry (gaps 138 (t::(gaps 92 (f::(gaps 21 (t::(gaps 10 (t::(gaps 4 (t::(gaps 5 (t::z::d::z::(gaps 3 (t::(gaps 4 (t::(gaps 2 [f,z,t,z,z,f,z,t,z,z,t,z,z,f,f,f,t,z,f,z,z,z,t,f,f,t,f,z,f,t,z,z,t,f,z,f,t,f,f,f,t,z,t,t,t,z,z,z,f,z,t,z,t,f,t,t,t,t,z,t,f,f,t,z,t,z,t,t,t,z,t,z,f,f,f,z,z,z,t,z,t,t,z,t,z,z,f,t,t,f,f,z,f,z,t,t,z,f,z,z,t,f,z,z,f,t,t,z,z,f,f,z,t,z,z,f,z,f,f,t,t,z,t,z,z,f,f,z,z,f,z,f,f,f,f,f,z,z,t,t,f,t,t,t,t,z,t,z,z,z,t,t,z,z,f,f,f,z,z,t,z,f,z,z,z,t,f,t,f,u])))))))))))))))))
theorem leg218 : Path 1881744863888597515180401636415465293268171474169848586908376670896621639311637978 cp217 cp218 :=
  verified cp217 cp218 1881744863888597515180401636415465293268171474169848586908376670896621639311637978 (by decide +kernel)
def cp219 := entry (gaps 139 (f::(gaps 93 (z::(gaps 21 (f::(gaps 10 (t::(gaps 4 (t::(gaps 5 (z::z::d::t::(gaps 3 (z::(gaps 4 (t::(gaps 2 [t,z,t,z,z,t,f,z,z,z,t,z,z,z,t,z,f,t,z,t,t,z,z,t,z,z,z,z,f,f,t,z,f,z,z,z,f,t,f,t,z,t,z,z,t,t,f,t,f,f,z,z,f,t,t,f,f,f,f,f,f,z,z,z,f,f,z,f,t,z,z,t,f,t,f,t,f,f,z,z,f,t,t,z,z,f,f,z,t,f,z,t,f,f,t,f,z,t,f,z,t,z,t,z,f,z,t,z,f,f,t,f,t,t,z,f,f,f,t,z,t,z,z,z,f,f,t,f,z,f,f,f,t,t,t,t,f,z,t,f,f,f,t,t,t,z,z,z,f,z,t,f,z,f,f,t,t,f,z,t,t,f,f,z,z,t,z,f,f,f,u])))))))))))))))))
theorem leg219 : Path 7494927442836452461672342847161349307083471667122850632886303308468425720808678640 cp218 cp219 :=
  verified cp218 cp219 7494927442836452461672342847161349307083471667122850632886303308468425720808678640 (by decide +kernel)
def cp220 := entry (gaps 140 (t::(gaps 93 (t::(gaps 22 (f::(gaps 10 (f::(gaps 4 (z::(gaps 5 (t::z::d::f::(gaps 3 (z::(gaps 4 (f::(gaps 2 [z,z,z,z,f,f,z,f,f,t,z,t,f,f,z,f,z,f,f,f,t,t,z,f,z,f,z,f,z,f,f,z,f,f,z,t,z,f,t,f,z,t,z,f,z,t,f,f,f,f,t,t,z,t,t,z,z,z,t,t,z,f,f,z,t,z,z,f,f,f,z,z,f,f,z,t,f,z,t,t,z,f,z,z,f,f,t,f,t,z,t,t,z,z,f,f,t,t,z,t,t,t,t,t,f,f,t,t,f,t,z,f,f,t,z,t,t,t,z,z,z,z,f,z,f,t,z,f,t,f,t,t,z,t,t,t,f,t,t,z,z,z,f,t,t,z,f,z,f,f,t,z,t,f,t,z,t,f,t,t,f,f,z,t,z,t,t,f,t,t,z,u])))))))))))))))))
theorem leg220 : Path 29979709771318202861302209133495658204872311831300217446392005576501483313594053076 cp219 cp220 :=
  verified cp219 cp220 29979709771318202861302209133495658204872311831300217446392005576501483313594053076 (by decide +kernel)
def cp221 := entry (gaps 141 (f::(gaps 94 (t::(gaps 22 (f::(gaps 10 (f::(gaps 4 (z::(gaps 5 (z::z::d::t::(gaps 3 (z::(gaps 4 (z::(gaps 2 [f,t,f,f,f,t,f,z,t,f,t,z,f,f,t,t,f,f,t,z,f,t,z,z,f,f,z,f,f,f,t,z,z,f,t,f,f,z,z,t,f,f,t,z,t,z,z,z,z,f,t,z,t,t,f,f,t,z,f,z,t,t,f,z,z,t,t,z,f,t,f,t,t,f,z,t,t,f,t,z,t,z,f,z,t,t,z,f,f,z,z,t,z,f,f,t,z,t,z,z,t,t,t,t,f,z,f,t,f,f,z,t,t,z,z,z,t,t,z,f,z,z,f,f,f,z,z,t,z,f,f,t,z,z,t,t,f,f,t,z,f,z,f,z,t,z,t,f,f,t,z,z,z,f,f,z,z,f,f,t,f,z,t,t,t,t,f,f,f,t,z,z,u])))))))))))))))))
theorem leg221 : Path 119918839085245204459821674278832893796014844394928604287737735395698847845196672144 cp220 cp221 :=
  verified cp220 cp221 119918839085245204459821674278832893796014844394928604287737735395698847845196672144 (by decide +kernel)
def cp222 := entry (gaps 142 (t::(gaps 94 (z::(gaps 22 (t::(gaps 10 (z::(gaps 5 (t::(gaps 5 (t::z::d::z::(gaps 3 (z::(gaps 4 (f::(gaps 2 [f,z,f,f,f,t,t,f,z,f,t,z,z,z,t,f,z,t,z,t,z,f,t,t,z,t,f,z,z,f,z,f,z,z,z,z,t,t,t,z,f,t,z,f,f,f,f,z,z,t,f,t,f,z,f,z,z,z,f,z,z,t,f,z,t,f,f,f,t,t,f,f,z,t,f,t,t,f,f,t,f,z,f,t,f,f,z,t,t,f,z,t,t,f,t,z,z,z,z,f,t,f,t,t,f,t,f,z,f,z,t,t,f,z,f,z,t,f,z,t,f,z,f,t,t,f,z,t,t,f,t,z,z,f,t,f,f,z,f,z,t,f,f,f,t,t,t,z,z,f,z,f,z,f,t,f,z,f,t,z,f,t,t,f,t,t,f,z,z,f,z,f,t,f,u])))))))))))))))))
theorem leg222 : Path 479569651029073985304900503606041287457425260653122437590382001093136282253334300690 cp221 cp222 :=
  verified cp221 cp222 479569651029073985304900503606041287457425260653122437590382001093136282253334300690 (by decide +kernel)
def cp223 := entry (gaps 143 (f::(gaps 95 (f::(gaps 22 (z::(gaps 10 (t::(gaps 5 (f::(gaps 5 (z::z::d::t::(gaps 3 (f::(gaps 4 (z::(gaps 2 [f,z,f,f,t,z,f,z,z,f,z,z,f,f,z,f,z,z,z,f,t,z,t,z,z,z,z,f,z,f,f,z,t,z,t,t,t,f,z,f,t,f,f,z,t,f,z,f,z,z,z,f,f,z,f,t,t,f,z,t,z,f,z,z,t,z,f,f,t,z,f,t,t,z,t,t,z,z,z,z,t,t,t,t,f,f,t,t,f,f,t,t,f,f,f,z,f,z,z,f,z,f,f,t,f,f,f,t,f,f,t,f,f,t,f,f,t,z,t,t,z,t,f,z,t,f,t,t,f,f,f,z,f,f,z,f,z,t,f,f,t,z,z,z,f,t,t,z,f,f,f,f,f,f,z,f,t,f,z,z,t,z,t,f,f,t,f,t,z,f,f,f,z,f,f,u])))))))))))))))))
theorem leg223 : Path 1918172898804389108685215820914874862103015613541092975260664553516290566117972047038 cp222 cp223 :=
  verified cp222 cp223 1918172898804389108685215820914874862103015613541092975260664553516290566117972047038 (by decide +kernel)
def cp224 := entry (gaps 144 (t::(gaps 96 (f::(gaps 21 (z::(gaps 11 (f::(gaps 5 (z::(gaps 5 (t::z::d::z::(gaps 3 (z::(gaps 4 (f::(gaps 2 [z,f,t,f,f,z,z,t,t,f,f,t,z,f,t,t,f,t,t,t,z,f,z,z,f,t,f,z,f,z,z,t,t,z,f,z,z,f,t,t,t,z,t,t,f,z,f,t,f,f,t,f,z,t,t,t,z,z,f,z,t,t,f,f,f,z,f,z,t,t,f,f,z,t,t,z,f,t,z,t,t,z,t,t,f,t,z,t,f,z,f,t,f,z,z,t,f,f,z,f,f,f,t,z,f,z,z,f,f,z,f,f,z,f,f,z,f,z,z,t,z,z,f,t,t,z,f,t,f,z,z,t,f,t,f,f,f,t,z,z,f,z,f,z,f,z,t,z,t,t,t,t,t,t,f,f,z,f,t,z,t,t,t,z,z,f,f,f,z,t,t,t,f,f,t,z,u])))))))))))))))))
theorem leg224 : Path 7672689124986319371995360914145152596403162116297096116233316563740385826511277024920 cp223 cp224 :=
  verified cp223 cp224 7672689124986319371995360914145152596403162116297096116233316563740385826511277024920 (by decide +kernel)
def cp225 := entry (gaps 145 (f::(gaps 97 (z::(gaps 21 (z::(gaps 11 (t::(gaps 5 (f::(gaps 5 (f::z::d::f::(gaps 3 (t::(gaps 4 (t::(gaps 2 [t,f,t,t,z,z,t,t,z,t,f,f,f,f,f,z,t,z,t,t,f,z,z,t,t,t,z,z,z,f,z,f,f,f,f,z,f,t,f,z,z,t,t,f,t,z,f,z,z,f,f,z,t,z,t,t,z,t,t,f,z,f,z,f,z,f,t,z,t,f,t,f,f,f,f,z,t,z,f,f,f,f,f,t,f,z,t,z,f,t,f,z,f,t,z,t,z,z,t,f,t,t,z,z,t,f,z,f,t,f,f,t,f,f,t,f,f,f,z,t,t,z,f,z,t,z,t,z,f,t,z,t,z,f,f,z,z,f,z,f,f,f,f,f,f,f,t,t,t,f,t,t,t,t,f,z,t,f,z,z,z,t,t,z,f,f,t,t,f,t,f,t,f,z,f,z,z,u])))))))))))))))))
theorem leg225 : Path 30690754029714040425235941287066263533603542879084498014589362092039720454942364547794 cp224 cp225 :=
  verified cp224 cp225 30690754029714040425235941287066263533603542879084498014589362092039720454942364547794 (by decide +kernel)
def cp226 := entry (gaps 146 (t::(gaps 97 (t::(gaps 22 (f::(gaps 11 (t::(gaps 5 (z::(gaps 5 (z::z::d::z::(gaps 3 (f::(gaps 4 (t::(gaps 2 [f,z,t,f,t,z,f,f,t,f,t,f,z,z,z,t,t,t,f,t,t,z,f,f,f,f,z,z,t,t,z,t,t,z,t,f,z,z,z,z,f,f,z,f,f,t,z,f,f,t,t,f,f,f,f,t,f,z,t,z,t,f,t,t,f,f,z,z,t,f,z,t,t,t,z,z,t,f,z,t,t,t,f,z,f,f,f,t,f,z,f,t,f,z,z,z,z,f,t,z,f,t,z,f,t,z,t,f,z,f,z,f,f,z,f,f,z,z,t,t,f,z,t,f,t,t,t,t,f,z,z,z,z,t,t,f,z,f,f,f,t,t,t,t,t,t,z,t,t,f,f,t,t,t,f,t,t,z,t,z,z,t,f,z,t,t,z,t,f,f,f,f,f,t,f,f,z,t,f,u])))))))))))))))))
theorem leg226 : Path 122763016118827892147907310998991721374401486947653232954134557167235464816661051141468 cp225 cp226 :=
  verified cp225 cp226 122763016118827892147907310998991721374401486947653232954134557167235464816661051141468 (by decide +kernel)
def cp227 := entry (gaps 147 (f::(gaps 98 (t::(gaps 22 (z::(gaps 11 (f::(gaps 5 (f::(gaps 5 (z::z::d::t::(gaps 3 (t::(gaps 4 (t::(gaps 2 [z,z,z,f,f,f,z,t,t,f,t,t,t,z,f,f,t,f,f,z,z,f,t,t,t,t,z,t,f,t,t,f,z,f,z,t,f,t,t,t,t,z,t,z,z,z,f,f,f,z,z,f,t,z,f,f,f,z,t,f,f,f,t,f,t,t,f,z,f,z,z,t,t,z,t,z,t,z,z,t,t,t,z,f,t,f,z,z,t,t,f,z,f,t,z,z,z,f,z,z,t,z,z,t,z,z,z,f,t,f,f,f,t,f,f,t,f,z,t,f,f,t,t,z,f,t,t,t,f,t,z,z,z,t,f,f,t,f,t,t,z,t,t,t,t,t,z,z,t,f,z,f,t,t,f,f,t,z,z,z,f,t,z,t,t,f,z,z,f,z,z,z,z,f,f,z,t,t,z,f,u])))))))))))))))))
theorem leg227 : Path 491052064475283299038592789846693552737592442228983723895973716592124299838181589386846 cp226 cp227 :=
  verified cp226 cp227 491052064475283299038592789846693552737592442228983723895973716592124299838181589386846 (by decide +kernel)
def cp228 := entry (gaps 148 (t::(gaps 98 (z::(gaps 22 (f::(gaps 12 (t::(gaps 5 (t::(gaps 5 (f::t::(gaps 4 (f::(gaps 4 (z::(gaps 2 [t,z,z,t,z,f,z,t,f,t,f,f,t,t,z,z,f,t,z,z,t,f,t,t,t,f,t,f,t,f,z,t,z,z,t,f,t,t,z,t,z,z,f,f,z,t,f,z,z,f,t,f,t,z,t,f,f,z,z,z,t,t,f,z,z,z,t,t,z,f,z,t,f,t,z,t,z,f,f,z,f,t,t,z,z,z,z,t,f,f,f,t,f,z,z,f,z,f,f,z,t,t,z,t,t,z,z,f,z,f,z,z,f,f,z,f,f,t,t,z,z,f,t,z,t,z,t,t,f,f,z,f,z,t,z,z,f,f,f,t,z,z,t,t,t,t,z,f,t,z,t,f,z,t,f,z,f,z,f,z,f,z,z,z,t,f,t,z,f,f,z,z,z,f,t,f,t,f,z,t,z,u])))))))))))))))))
theorem leg228 : Path 1947835160265719012006296959581275568599974030845134248081839247074624868429153118369472 cp227 cp228 :=
  verified cp227 cp228 1947835160265719012006296959581275568599974030845134248081839247074624868429153118369472 (by decide +kernel)
def cp229 := entry (gaps 149 (f::(gaps 99 (f::(gaps 22 (t::(gaps 12 (f::(gaps 5 (t::(gaps 5 (t::z::(gaps 4 (t::(gaps 4 (t::(gaps 2 [t,f,t,z,f,t,z,f,t,f,t,z,f,z,z,f,f,t,t,z,z,f,z,t,z,z,z,t,t,f,t,z,z,z,z,t,f,z,t,t,f,f,z,t,f,t,z,t,f,t,z,f,t,t,f,t,z,z,f,f,t,z,z,z,f,z,f,f,t,z,t,t,z,z,z,f,t,f,z,t,f,f,f,f,z,z,z,t,z,f,z,f,f,t,z,f,f,f,t,f,t,f,z,z,t,z,f,f,f,f,f,z,f,t,f,f,t,z,t,z,f,f,z,z,z,z,z,t,f,z,t,f,f,t,t,z,f,t,t,z,z,f,t,f,t,t,z,t,z,z,z,f,t,t,z,t,f,f,f,f,f,f,z,z,t,z,f,z,t,t,f,z,z,f,z,f,f,f,t,t,t,t,f,u])))))))))))))))))
theorem leg229 : Path 7774967543427461863877113638519603632049497101888604867311547869995509676410900084304332 cp228 cp229 :=
  verified cp228 cp229 7774967543427461863877113638519603632049497101888604867311547869995509676410900084304332 (by decide +kernel)
def cp230 := entry (gaps 150 (t::(gaps 100 (f::(gaps 22 (t::(gaps 12 (t::(gaps 4 (t::(gaps 5 (f::z::d::f::(gaps 4 (t::(gaps 4 (f::(gaps 2 [t,t,z,t,z,t,z,z,f,t,z,t,t,f,z,z,t,t,f,t,f,t,t,t,t,t,z,f,t,z,z,t,t,t,f,f,f,t,t,t,f,z,t,f,f,t,t,f,t,z,f,f,z,t,t,z,f,f,z,t,f,f,f,z,t,z,t,t,t,f,t,f,z,z,z,f,z,z,f,f,f,t,f,z,z,t,t,z,z,f,f,f,t,z,z,t,t,t,z,f,f,f,t,z,t,t,f,t,t,t,t,f,f,z,f,z,f,z,z,z,t,t,f,z,z,z,z,t,z,t,t,z,z,f,t,z,t,z,t,z,f,f,z,f,f,t,z,z,z,f,z,f,z,t,z,z,f,z,z,z,z,z,t,z,t,t,f,f,t,f,f,t,z,f,f,f,t,t,z,t,t,t,f,f,u])))))))))))))))))
theorem leg230 : Path 30670084660763118258584050142099680468851902423428839258841745093526501053909275532921688 cp229 cp230 :=
  verified cp229 cp230 30670084660763118258584050142099680468851902423428839258841745093526501053909275532921688 (by decide +kernel)
def cp231 := entry (gaps 151 (f::(gaps 101 (z::(gaps 22 (f::(gaps 12 (t::(gaps 4 (z::(gaps 5 (f::z::d::z::(gaps 4 (z::(gaps 4 (z::(gaps 2 [t,f,z,t,f,z,t,z,t,z,t,t,z,f,t,z,z,z,f,z,t,z,t,f,z,f,z,t,t,f,f,z,z,t,f,t,f,t,f,z,z,t,t,t,t,z,t,f,t,t,z,z,z,z,z,f,f,f,z,f,t,t,z,f,z,z,t,z,f,t,z,t,t,t,f,f,f,t,f,z,z,t,f,t,z,f,f,z,f,t,z,z,f,z,f,t,f,t,z,t,t,t,z,z,z,t,f,f,t,t,t,f,z,t,f,f,f,f,z,z,t,f,f,t,z,z,z,t,t,t,f,z,f,f,z,z,z,z,z,z,t,t,f,f,t,z,z,f,z,f,f,f,f,t,t,z,f,f,z,z,z,z,t,t,t,f,f,z,f,f,z,f,z,t,t,t,z,t,z,z,t,t,f,z,f,u])))))))))))))))))
theorem leg231 : Path 122250553130105743837411796156419987816061510580344767067214215280293728783688446146421778 cp230 cp231 :=
  verified cp230 cp231 122250553130105743837411796156419987816061510580344767067214215280293728783688446146421778 (by decide +kernel)
def cp232 := entry (gaps 152 (t::(gaps 101 (t::(gaps 23 (t::(gaps 12 (t::(gaps 4 (f::(gaps 5 (z::z::d::z::(gaps 4 (f::(gaps 4 (t::(gaps 2 [z,t,z,t,f,z,t,t,z,z,t,z,f,t,t,t,t,t,z,z,z,z,z,f,t,f,f,f,f,z,f,t,z,z,t,t,f,t,f,z,t,t,f,f,t,t,z,t,f,z,f,f,t,t,z,f,t,z,f,z,f,f,t,t,t,z,t,z,f,f,f,t,f,f,z,z,z,z,t,t,t,f,f,z,t,f,z,z,f,z,t,z,f,f,f,z,f,f,z,z,t,t,z,f,z,t,z,z,f,t,t,f,t,t,z,z,z,z,t,z,t,z,z,f,z,f,z,t,f,t,f,t,f,t,f,z,z,z,z,z,t,f,f,z,f,z,f,f,f,f,t,t,t,z,t,z,t,t,f,z,z,z,t,f,t,f,z,t,f,t,f,f,f,t,f,t,z,z,z,f,t,f,f,t,f,z,u])))))))))))))))))
theorem leg232 : Path 489002212520394027327337855576824058517993819271855935613462539327313145168899929180236662 cp231 cp232 :=
  verified cp231 cp232 489002212520394027327337855576824058517993819271855935613462539327313145168899929180236662 (by decide +kernel)
def cp233 := entry (gaps 153 (f::(gaps 102 (t::(gaps 23 (f::(gaps 12 (z::(gaps 4 (t::(gaps 5 (z::z::d::z::(gaps 4 (z::(gaps 4 (t::(gaps 2 [f,f,f,f,t,t,f,f,z,t,t,t,f,z,f,f,z,z,z,f,t,z,t,z,f,z,f,t,t,t,z,t,t,f,f,z,t,f,t,t,f,t,z,t,t,f,z,z,t,t,t,f,t,z,t,z,z,f,t,f,f,z,f,t,t,f,t,z,t,f,t,z,t,t,t,t,z,t,f,z,f,z,t,t,t,t,z,z,f,t,f,f,t,t,t,f,f,t,f,z,t,f,z,t,f,t,t,z,f,z,t,f,f,t,z,f,z,z,t,t,t,t,z,f,f,f,f,t,z,f,f,f,f,f,f,t,z,z,z,z,t,z,z,t,f,f,f,t,t,t,z,t,t,z,z,z,z,t,f,t,z,z,t,z,f,f,t,t,z,f,f,z,z,f,f,f,z,f,z,f,z,f,z,f,f,t,t,f,u])))))))))))))))))
theorem leg233 : Path 1956008850081547161287042093258440341325723001526340890781055156595009190566505438338193340 cp232 cp233 :=
  verified cp232 cp233 1956008850081547161287042093258440341325723001526340890781055156595009190566505438338193340 (by decide +kernel)
def cp234 := entry (gaps 154 (t::(gaps 102 (z::(gaps 23 (z::(gaps 13 (t::(gaps 4 (f::(gaps 5 (t::z::d::t::(gaps 4 (t::(gaps 4 (f::(gaps 2 [f,f,t,z,z,t,f,z,f,t,t,f,f,t,f,f,t,t,t,z,f,f,z,t,t,f,z,t,f,t,z,f,t,t,t,f,f,t,t,z,f,z,f,t,z,z,t,t,z,z,f,t,z,t,z,f,f,t,z,t,t,f,t,t,z,z,t,f,z,f,z,f,t,z,z,f,z,t,z,z,f,z,z,t,z,f,f,z,t,t,t,f,z,t,t,f,z,f,f,t,t,z,t,t,z,f,t,z,t,f,t,z,z,f,z,t,f,z,t,f,t,t,z,t,t,t,t,z,z,t,t,t,t,t,t,z,z,f,z,z,t,t,z,t,z,z,z,f,t,t,z,z,t,z,f,z,z,t,z,f,z,f,t,t,f,t,z,t,z,t,t,f,z,f,t,t,f,f,f,f,f,f,f,f,t,z,t,f,f,u])))))))))))))))))
theorem leg234 : Path 7824034752769659652393336767488945282159905545197138021757671806113056953773945292125675876 cp233 cp234 :=
  verified cp233 cp234 7824034752769659652393336767488945282159905545197138021757671806113056953773945292125675876 (by decide +kernel)
def cp235 := entry (gaps 155 (f::(gaps 103 (f::(gaps 23 (t::(gaps 13 (f::(gaps 4 (t::(gaps 5 (t::z::d::f::(gaps 4 (z::(gaps 4 (t::(gaps 2 [z,f,t,z,t,t,z,t,z,z,t,t,f,z,t,t,t,z,t,t,z,z,t,z,f,t,f,f,t,f,z,z,t,t,t,t,t,f,z,t,f,f,f,f,z,t,f,f,f,t,t,z,f,z,z,t,z,f,f,z,t,t,t,t,z,t,t,z,z,f,z,f,f,z,f,f,f,t,f,t,f,f,z,f,z,f,z,z,t,t,t,t,f,z,t,f,t,f,t,z,t,z,z,t,z,t,z,z,z,f,f,z,f,f,f,t,z,t,t,z,f,t,z,z,t,t,t,z,f,t,f,t,t,t,t,z,f,f,f,z,t,f,z,z,z,f,z,f,z,t,z,f,t,t,f,f,z,t,t,f,f,f,z,t,f,f,z,z,z,z,t,f,t,f,z,t,f,z,z,z,z,z,z,z,f,z,z,f,z,f,u])))))))))))))))))
theorem leg235 : Path 31296138363522109616818515464410965045496635509834088009877115574743023331947234403637143876 cp234 cp235 :=
  verified cp234 cp235 31296138363522109616818515464410965045496635509834088009877115574743023331947234403637143876 (by decide +kernel)
def cp236 := entry (gaps 156 (t::(gaps 104 (f::(gaps 22 (z::(gaps 14 (t::(gaps 4 (z::(gaps 5 (z::z::d::t::(gaps 4 (z::(gaps 4 (f::(gaps 2 [f,t,f,f,z,z,t,t,f,z,t,z,f,f,z,t,f,f,f,f,z,f,f,t,t,f,f,t,f,f,t,f,z,z,z,t,f,t,t,t,f,f,t,t,t,t,f,f,z,f,t,t,f,t,t,z,f,z,f,z,z,f,z,z,t,z,f,t,t,f,z,f,t,t,z,f,z,t,t,f,f,f,f,t,t,z,z,z,t,f,z,z,z,t,t,z,f,f,f,z,z,z,f,t,t,t,t,z,z,f,t,f,f,t,t,z,z,z,t,z,t,z,z,f,t,f,t,z,t,z,f,f,t,t,t,z,t,t,t,f,t,z,t,z,z,f,f,f,f,t,t,f,z,t,f,z,t,t,f,f,z,z,t,t,z,z,t,z,z,z,t,z,f,f,t,t,z,t,z,z,z,z,z,z,f,f,z,f,f,f,z,u])))))))))))))))))
theorem leg236 : Path 125184548273638059198663206072412108652602790175757156900737367653523717803663513390195347904 cp235 cp236 :=
  verified cp235 cp236 125184548273638059198663206072412108652602790175757156900737367653523717803663513390195347904 (by decide +kernel)
def cp237 := entry (gaps 157 (f::(gaps 105 (z::(gaps 22 (f::(gaps 14 (z::(gaps 4 (f::(gaps 5 (t::z::d::t::(gaps 4 (f::(gaps 4 (t::(gaps 2 [z,z,f,f,f,t,z,f,z,f,f,t,t,f,t,z,z,t,t,t,f,f,z,z,f,t,z,t,t,t,f,t,f,t,z,z,f,f,f,t,t,t,z,z,f,f,t,t,t,z,z,f,z,z,z,f,z,z,z,z,f,t,z,t,t,z,z,f,z,t,z,z,f,z,f,t,f,t,z,t,t,z,z,z,t,z,f,t,t,z,z,t,z,t,t,z,t,t,t,f,z,z,f,z,t,t,t,z,f,f,z,f,z,f,t,z,f,z,t,t,t,t,z,f,z,f,f,z,z,z,t,t,z,t,t,z,z,t,t,f,f,z,z,z,f,f,t,t,t,z,t,f,t,t,z,t,t,f,f,z,t,z,t,f,z,f,t,t,z,z,t,t,f,t,z,t,z,z,z,f,z,z,z,z,f,t,f,f,t,t,f,t,f,u])))))))))))))))))
theorem leg237 : Path 500738187914101857526041968504416683081027407999264479512018751415848651978749149163412973054 cp236 cp237 :=
  verified cp236 cp237 500738187914101857526041968504416683081027407999264479512018751415848651978749149163412973054 (by decide +kernel)
def cp238 := entry (gaps 158 (t::(gaps 105 (t::(gaps 23 (f::(gaps 14 (z::(gaps 4 (f::(gaps 5 (f::z::d::z::(gaps 4 (z::(gaps 4 (t::(gaps 2 [f,t,z,f,t,t,t,f,z,z,t,f,t,f,f,z,t,f,f,z,z,z,t,f,z,f,f,f,z,t,z,t,z,f,t,z,t,f,z,f,z,t,f,z,t,z,t,f,f,f,f,z,z,f,z,t,f,z,z,z,z,z,z,f,z,t,z,t,f,f,t,t,z,t,f,f,z,z,z,t,t,f,f,z,f,z,z,t,f,z,t,z,f,z,f,z,z,t,t,f,t,z,f,f,t,f,t,z,t,t,f,f,f,f,z,z,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,f,z,z,t,z,f,t,f,f,z,t,z,z,f,t,z,t,t,z,z,f,f,t,z,z,t,f,z,t,t,t,t,z,t,f,z,t,z,f,t,f,f,f,z,z,z,f,z,f,f,z,z,z,f,z,f,z,f,t,f,f,f,f,u])))))))))))))))))
theorem leg238 : Path 2002952751656377787329323121071638298151947404624003649699267009322365106906318377238955468998 cp237 cp238 :=
  verified cp237 cp238 2002952751656377787329323121071638298151947404624003649699267009322365106906318377238955468998 (by decide +kernel)
def cp239 := entry (gaps 159 (f::(gaps 106 (t::(gaps 23 (f::(gaps 14 (f::(gaps 4 (f::(gaps 5 (f::z::d::z::(gaps 4 (z::(gaps 4 (z::(gaps 2 [f,f,f,z,t,f,z,t,z,f,f,f,z,t,t,z,z,f,t,t,f,z,z,z,f,f,t,z,t,f,z,t,z,z,z,t,f,f,f,z,t,t,t,t,f,t,f,z,z,z,t,z,f,f,z,z,t,f,z,z,t,f,z,t,z,f,t,f,t,f,t,f,t,f,t,z,t,z,t,f,f,f,f,f,z,f,z,f,z,z,f,t,z,t,t,t,z,t,f,f,f,z,t,t,z,f,f,z,z,t,f,z,z,z,t,z,t,z,f,f,f,t,z,z,f,z,f,f,t,z,t,z,t,z,t,t,f,z,f,z,t,t,t,z,f,z,z,z,t,z,f,f,t,z,z,f,t,z,t,t,f,t,t,z,z,f,t,t,t,f,z,f,z,z,t,z,z,f,f,f,t,f,z,z,f,f,f,f,f,z,f,z,z,z,f,u])))))))))))))))))
theorem leg239 : Path 8011811006625481506542447731340524758435627387762220519660469617055715917439770837568636974758 cp238 cp239 :=
  verified cp238 cp239 8011811006625481506542447731340524758435627387762220519660469617055715917439770837568636974758 (by decide +kernel)
def cp240 := entry (gaps 160 (t::(gaps 106 (z::(gaps 24 (f::(gaps 13 (f::(gaps 5 (z::(gaps 5 (z::z::d::z::(gaps 4 (z::(gaps 4 (t::(gaps 2 [z,t,t,t,t,z,t,f,t,t,f,f,t,t,t,t,t,z,f,t,z,t,t,z,t,f,z,f,z,f,t,t,t,t,f,z,f,z,z,z,f,t,t,t,f,z,f,z,t,t,t,f,t,f,t,f,z,f,t,z,f,t,f,z,t,f,f,f,t,z,z,z,z,t,t,f,z,f,f,t,t,f,f,z,f,f,z,f,t,t,f,t,t,f,f,f,z,z,f,z,z,t,t,f,z,t,t,f,z,t,z,t,z,z,t,t,t,t,f,t,t,z,z,f,f,f,f,t,z,z,z,z,z,z,z,t,f,t,f,f,t,f,t,z,t,f,z,z,t,t,f,t,z,z,f,f,z,z,z,t,f,f,t,z,f,f,z,t,t,f,t,f,f,z,t,t,z,f,t,t,z,f,t,z,f,t,t,t,t,f,f,f,z,z,f,z,u])))))))))))))))))
theorem leg240 : Path 32043622629210427575373222331681143776967786912439167747726728252391125548638936660510670085228 cp239 cp240 :=
  verified cp239 cp240 32043622629210427575373222331681143776967786912439167747726728252391125548638936660510670085228 (by decide +kernel)
def cp241 := entry (gaps 161 (f::(gaps 107 (f::(gaps 24 (t::(gaps 13 (t::(gaps 5 (t::(gaps 5 (f::z::d::z::(gaps 4 (z::(gaps 4 (t::(gaps 2 [t,f,t,t,z,f,z,z,t,t,z,f,z,f,f,t,z,z,f,t,t,t,z,f,z,z,z,z,f,z,z,t,t,f,t,z,t,z,z,f,z,f,f,t,f,f,z,z,t,f,f,t,z,t,z,f,f,t,t,t,z,f,z,f,z,t,f,f,f,z,f,f,f,t,f,z,z,t,f,t,f,f,f,t,t,z,f,z,t,t,z,t,z,f,t,t,z,f,f,f,z,t,f,f,t,t,f,f,t,t,t,t,t,z,t,f,t,t,f,f,t,z,f,f,t,t,t,z,z,f,z,z,z,z,z,t,z,f,f,z,f,f,f,z,z,f,t,z,t,f,f,f,z,f,f,t,f,z,z,t,z,z,f,z,t,t,f,t,f,f,f,f,z,t,t,f,z,t,z,t,z,t,z,z,t,z,t,t,t,f,z,z,t,z,f,f,t,f,u])))))))))))))))))
theorem leg241 : Path 128170869119550211850696320733043619851096424997704027151167535879770906164499973295283834502412 cp240 cp241 :=
  verified cp240 cp241 128170869119550211850696320733043619851096424997704027151167535879770906164499973295283834502412 (by decide +kernel)
def cp242 := entry (gaps 162 (t::(gaps 108 (f::(gaps 24 (t::(gaps 12 (z::(gaps 5 (z::(gaps 6 (f::z::d::z::(gaps 4 (z::(gaps 4 (z::(gaps 2 [z,t,f,z,z,f,t,z,f,t,f,z,f,t,t,t,t,f,t,f,z,f,t,t,t,z,t,t,t,f,f,t,f,z,t,z,t,z,f,t,z,z,z,f,f,t,z,f,f,f,z,f,z,z,z,f,t,t,t,t,t,t,t,f,f,f,f,f,f,t,t,t,t,t,t,f,t,z,z,f,t,f,z,z,t,t,z,z,z,t,z,z,t,z,t,z,t,f,t,t,f,t,z,z,f,t,f,z,f,t,t,t,t,z,z,f,f,t,f,z,f,z,t,t,z,t,t,z,f,f,f,z,z,z,z,t,t,f,t,f,f,t,t,f,z,f,z,z,z,f,z,z,t,f,t,z,f,t,z,t,t,z,f,f,t,f,f,f,f,z,z,z,t,t,f,f,t,t,t,t,t,t,t,z,t,t,t,f,t,f,t,z,t,t,f,t,z,f,f,u])))))))))))))))))
theorem leg242 : Path 512345479397683125266989629721653219620626048886531595425412384166117639262895656327966886006278 cp241 cp242 :=
  verified cp241 cp242 512345479397683125266989629721653219620626048886531595425412384166117639262895656327966886006278 (by decide +kernel)
def cp243 := entry (gaps 163 (f::(gaps 109 (z::(gaps 24 (t::(gaps 12 (z::(gaps 5 (z::(gaps 6 (t::z::d::f::(gaps 4 (z::(gaps 4 (t::(gaps 2 [t,t,t,z,f,z,t,f,z,t,z,z,z,t,z,t,z,f,z,z,t,f,t,z,f,z,t,z,f,f,t,z,f,f,t,f,f,t,z,f,z,f,z,z,t,t,z,t,z,t,z,f,f,z,z,z,t,f,t,f,f,t,t,t,t,f,t,t,f,f,t,z,t,f,z,f,f,f,z,t,f,z,z,t,z,f,f,t,z,f,t,z,f,z,f,f,f,z,t,t,f,f,z,f,f,z,f,t,f,z,t,t,t,z,f,f,t,z,f,t,f,f,t,f,z,z,t,z,t,t,t,f,z,z,z,t,f,f,f,f,z,f,t,f,t,f,f,z,z,f,f,z,t,z,f,z,t,z,z,z,t,z,t,t,z,f,z,z,z,t,z,z,t,f,f,z,f,t,t,t,t,t,t,z,z,t,t,f,f,f,f,z,z,t,f,f,z,t,t,z,u])))))))))))))))))
theorem leg243 : Path 2049043920510214778932162865676091618698744544388070888889547001701401476018137011959925174524806 cp242 cp243 :=
  verified cp242 cp243 2049043920510214778932162865676091618698744544388070888889547001701401476018137011959925174524806 (by decide +kernel)
def cp244 := entry (gaps 164 (t::(gaps 109 (t::(gaps 25 (f::(gaps 12 (t::(gaps 5 (t::(gaps 6 (t::z::d::z::(gaps 4 (f::(gaps 4 (f::(gaps 2 [t,t,z,z,t,t,f,t,f,z,z,f,t,f,t,t,f,z,z,z,t,t,z,z,z,t,f,t,z,t,t,t,f,f,z,t,t,z,f,z,t,t,z,f,t,z,f,t,t,t,z,t,t,f,z,t,z,t,z,t,t,z,f,f,z,f,f,f,f,t,t,f,z,z,z,z,f,z,z,t,f,f,t,f,f,z,z,f,t,t,z,z,f,t,f,t,t,t,f,f,f,z,t,f,t,f,f,z,f,t,t,f,t,z,t,t,z,z,t,z,f,z,f,f,t,z,t,t,t,f,t,f,t,z,z,t,z,z,z,z,t,f,z,f,f,f,z,t,z,f,t,f,t,t,f,f,t,t,z,z,t,t,t,f,z,t,f,z,z,t,t,z,t,z,z,t,f,z,t,t,t,t,t,z,f,t,f,f,z,z,z,t,z,t,z,z,t,t,f,z,z,u])))))))))))))))))
theorem leg244 : Path 8196175682040828761527210435687633358202684059860172843645028653614471434318369510786956195396118 cp243 cp244 :=
  verified cp243 cp244 8196175682040828761527210435687633358202684059860172843645028653614471434318369510786956195396118 (by decide +kernel)
def cp245 := entry (gaps 165 (f::(gaps 110 (t::(gaps 25 (t::(gaps 12 (t::(gaps 5 (t::(gaps 6 (f::z::d::f::(gaps 4 (z::(gaps 4 (f::(gaps 2 [z,f,t,f,t,f,t,t,f,t,z,f,z,t,z,t,z,z,f,z,z,z,t,f,f,t,t,t,z,z,t,f,f,t,z,f,t,f,z,f,z,t,z,f,t,f,f,f,z,z,t,f,f,f,t,f,z,f,t,f,t,f,f,z,t,t,z,t,f,z,z,z,z,t,t,t,t,f,z,t,t,z,f,z,z,z,f,z,t,f,t,z,z,z,z,f,t,z,t,f,z,t,t,z,f,f,z,t,f,z,t,f,f,z,z,t,z,f,t,t,f,f,f,t,z,z,z,t,t,f,f,f,f,z,f,t,t,z,z,z,t,z,t,f,t,t,f,t,t,f,z,f,f,t,f,z,f,t,z,f,t,f,t,f,t,t,z,t,z,t,f,z,z,z,f,t,z,t,t,f,t,t,t,z,t,z,f,z,t,z,z,t,t,t,t,z,t,f,f,t,z,t,f,u])))))))))))))))))
theorem leg245 : Path 32784702728163284691907400715733800316218442121533497784837018772498976065570602899824938610773420 cp244 cp245 :=
  verified cp244 cp245 32784702728163284691907400715733800316218442121533497784837018772498976065570602899824938610773420 (by decide +kernel)
def cp246 := entry (gaps 166 (t::(gaps 110 (z::(gaps 26 (z::(gaps 12 (f::(gaps 4 (f::(gaps 7 (f::z::d::t::(gaps 4 (z::(gaps 4 (f::(gaps 2 [z,z,f,t,z,f,f,t,z,z,z,t,t,z,t,t,t,z,z,t,t,z,f,z,z,f,z,z,f,t,f,f,z,z,t,t,z,z,z,f,z,f,z,t,f,z,z,z,f,z,z,t,z,z,f,z,z,t,f,f,f,z,t,t,f,f,t,f,t,z,f,z,t,f,f,f,t,z,f,z,t,z,z,z,t,z,z,t,f,z,t,z,z,z,f,f,z,f,z,z,t,t,f,z,t,t,f,t,z,t,t,z,z,t,z,t,t,f,z,t,f,z,z,f,z,f,z,t,f,f,z,z,z,t,f,z,t,z,f,z,t,t,t,z,f,t,f,f,t,f,t,f,t,z,f,t,f,z,z,t,z,f,f,f,f,t,z,z,z,z,f,t,z,z,f,z,z,z,t,f,f,t,t,z,z,z,t,f,t,t,z,t,f,t,t,z,z,f,z,f,z,z,f,f,u])))))))))))))))))
theorem leg246 : Path 131099255597172879080640389059650048330013143239464314651603678229994945184730568666496976587956094 cp245 cp246 :=
  verified cp245 cp246 131099255597172879080640389059650048330013143239464314651603678229994945184730568666496976587956094 (by decide +kernel)
def cp247 := entry (gaps 167 (f::(gaps 111 (f::(gaps 26 (f::(gaps 12 (t::(gaps 4 (f::(gaps 7 (z::z::d::z::(gaps 4 (t::(gaps 4 (f::(gaps 2 [f,f,t,t,z,z,t,z,z,t,f,t,t,t,z,f,z,t,f,t,t,f,t,f,t,z,f,t,f,f,z,t,z,t,t,f,t,t,t,f,f,t,f,f,f,t,f,z,z,z,t,f,z,z,f,z,z,f,f,f,t,z,z,t,t,f,z,t,t,f,t,z,f,t,z,t,t,t,t,f,f,t,f,t,z,z,t,f,f,z,f,f,t,f,t,z,f,t,t,f,z,t,f,t,t,f,f,f,z,z,t,z,f,t,t,t,f,f,t,t,z,t,z,f,f,f,f,t,z,z,t,z,z,t,z,t,t,t,f,f,t,f,t,z,t,z,f,z,f,f,f,f,f,z,t,z,f,t,z,t,t,f,t,t,t,z,z,f,z,z,f,z,z,f,f,f,z,z,t,z,z,f,t,z,f,z,t,z,f,t,z,z,f,f,t,z,f,f,f,f,f,z,f,t,z,u])))))))))))))))))
theorem leg247 : Path 524357467073211256635572342435315040385191947710327255682009033113950859408763671266983515528927418 cp246 cp247 :=
  verified cp246 cp247 524357467073211256635572342435315040385191947710327255682009033113950859408763671266983515528927418 (by decide +kernel)
def cp248 := entry (gaps 168 (t::(gaps 112 (f::(gaps 25 (z::(gaps 12 (z::(gaps 4 (f::(gaps 8 (t::z::d::t::(gaps 4 (f::(gaps 4 (t::(gaps 2 [f,f,f,t,f,t,z,t,z,f,t,z,z,f,t,t,t,z,f,z,t,z,z,t,t,z,f,z,f,t,z,f,f,t,t,z,t,f,t,f,f,f,z,f,f,f,z,t,t,f,t,t,z,f,f,z,z,t,z,f,f,t,f,f,f,z,f,z,t,f,z,f,f,t,t,f,z,f,z,f,f,f,t,z,z,z,t,z,z,f,t,z,z,z,t,f,t,f,z,f,f,t,z,f,t,f,z,z,t,z,t,t,f,z,t,t,f,z,f,t,z,z,z,t,t,t,t,z,z,f,t,t,z,t,t,t,f,t,f,z,f,f,f,z,z,z,t,f,f,t,t,t,t,f,t,t,f,z,z,z,t,f,f,t,t,z,f,f,f,z,f,f,z,f,t,t,f,z,t,t,z,f,z,z,t,f,t,t,f,z,z,f,f,t,z,z,t,t,t,t,t,f,f,z,z,z,u])))))))))))))))))
theorem leg248 : Path 2097054049339017371299498182936481572787205434833258611494621235699274200901125202371440034796691332 cp247 cp248 :=
  verified cp247 cp248 2097054049339017371299498182936481572787205434833258611494621235699274200901125202371440034796691332 (by decide +kernel)
def cp249 := entry (gaps 169 (f::(gaps 113 (z::(gaps 25 (f::(gaps 12 (f::(gaps 4 (t::(gaps 8 (t::z::d::t::(gaps 4 (z::(gaps 4 (z::(gaps 2 [f,t,z,t,z,z,f,t,f,z,f,z,t,t,z,z,f,z,f,t,z,f,t,t,f,f,t,f,f,f,t,z,z,f,f,f,t,f,t,f,f,f,z,f,t,z,z,f,f,t,f,z,f,t,f,z,t,z,t,z,z,t,z,f,f,f,t,f,f,z,f,f,z,f,f,f,z,z,t,t,f,f,f,z,t,t,z,z,f,z,z,z,f,z,t,z,t,f,f,f,t,t,z,t,z,f,t,z,t,t,t,f,f,t,t,f,f,t,f,z,z,f,z,t,f,t,t,z,f,f,z,t,z,z,t,t,f,f,f,t,f,t,t,f,z,z,t,z,z,f,t,t,t,f,f,t,f,t,z,z,t,z,z,f,t,z,t,t,t,f,f,t,f,f,z,t,f,t,t,f,z,t,f,z,t,z,f,t,f,t,z,f,t,z,z,f,t,f,t,t,t,f,z,t,z,z,t,f,u])))))))))))))))))
theorem leg249 : Path 8387840378402241829955201544941147702395259383321542748664120254826875137003021517300748273643073650 cp248 cp249 :=
  verified cp248 cp249 8387840378402241829955201544941147702395259383321542748664120254826875137003021517300748273643073650 (by decide +kernel)
def cp250 := entry (gaps 170 (t::(gaps 113 (t::(gaps 26 (z::(gaps 12 (t::(gaps 4 (f::(gaps 8 (t::z::d::z::(gaps 4 (z::(gaps 4 (z::(gaps 2 [t,f,f,f,t,z,t,z,t,z,z,f,z,z,f,t,f,t,t,z,t,t,f,t,f,f,z,z,f,t,f,f,f,f,t,t,z,f,z,f,f,f,f,f,t,f,z,z,f,f,z,t,t,t,f,f,f,z,t,t,t,f,t,f,f,f,f,z,f,t,z,t,f,t,z,f,t,z,f,f,f,f,f,t,f,z,t,z,f,z,z,t,f,t,f,f,f,t,t,z,t,z,z,z,z,t,z,z,z,t,t,f,z,f,t,f,z,f,f,t,z,f,f,t,z,f,t,z,t,t,f,t,t,z,t,f,f,z,z,f,f,f,t,f,t,z,t,t,z,f,z,t,t,f,z,f,f,f,z,f,t,t,z,f,z,z,z,t,t,f,z,f,f,z,t,t,z,f,t,f,t,t,z,t,t,t,f,z,f,f,z,t,z,z,f,f,z,f,f,t,t,f,t,t,t,z,t,z,f,u])))))))))))))))))
theorem leg250 : Path 33551361513608936237118530568099456098190528356970276224462940791309298026743505103366577508379824742 cp249 cp250 :=
  verified cp249 cp250 33551361513608936237118530568099456098190528356970276224462940791309298026743505103366577508379824742 (by decide +kernel)
def cp251 := entry (gaps 171 (f::(gaps 114 (t::(gaps 26 (f::(gaps 12 (z::(gaps 4 (t::(gaps 8 (t::z::d::t::(gaps 4 (t::(gaps 4 (f::(gaps 2 [t,f,z,f,z,t,f,t,z,z,z,f,t,z,z,z,z,z,z,z,t,z,t,z,f,z,t,t,t,z,t,z,z,f,z,t,z,t,z,z,f,t,t,z,z,t,f,z,t,t,t,z,z,z,f,f,z,t,z,z,t,z,t,f,t,z,z,z,f,t,f,f,f,t,t,z,f,t,z,f,z,f,t,f,t,t,z,t,t,z,t,f,z,f,f,z,f,t,f,t,t,f,z,f,z,t,t,z,z,t,f,f,t,f,z,f,t,f,t,z,z,t,t,z,z,t,z,z,z,t,f,f,t,z,z,f,z,t,z,f,t,t,z,f,f,z,z,t,z,t,f,t,f,f,t,f,t,t,f,f,z,t,z,t,f,z,z,t,f,f,t,f,t,f,t,f,z,t,z,f,f,t,z,z,t,t,f,t,f,t,f,t,t,z,f,t,f,f,t,z,t,f,f,t,t,z,z,z,t,z,u])))))))))))))))))
theorem leg251 : Path 134205446054435713865771846660732689681371604251551445001414985241771304188102719855622618048409884034 cp250 cp251 :=
  verified cp250 cp251 134205446054435713865771846660732689681371604251551445001414985241771304188102719855622618048409884034 (by decide +kernel)
def cp252 := entry (gaps 172 (t::(gaps 114 (z::(gaps 26 (z::(gaps 13 (t::(gaps 4 (f::(gaps 8 (t::z::d::f::(gaps 4 (f::(gaps 4 (t::(gaps 2 [f,f,z,t,f,z,t,t,f,t,f,z,z,t,f,t,t,z,t,z,f,f,z,z,z,t,f,t,f,f,z,t,t,t,f,t,t,t,f,t,f,t,t,t,t,t,f,z,z,f,t,t,f,z,f,t,t,f,t,t,z,f,t,z,z,f,z,z,f,f,z,t,t,f,f,z,f,f,t,z,f,t,t,t,z,z,f,f,f,t,f,t,f,z,z,z,t,z,t,f,f,f,z,f,f,t,f,z,f,t,z,z,f,f,t,f,z,f,f,z,f,t,f,z,f,t,t,z,z,t,z,z,f,z,f,f,f,t,t,f,z,t,z,t,t,f,z,t,t,t,z,f,f,z,f,f,f,t,f,z,t,t,t,t,z,t,z,t,z,z,f,f,f,f,f,f,t,t,t,f,t,z,z,f,t,f,f,f,f,f,f,f,t,z,t,z,f,z,f,z,z,f,z,f,t,z,f,z,t,t,t,f,u])))))))))))))))))
theorem leg252 : Path 536821778655276367424099175512573987884487045151189148840396300585351546671638718058403187818900747476 cp251 cp252 :=
  verified cp251 cp252 536821778655276367424099175512573987884487045151189148840396300585351546671638718058403187818900747476 (by decide +kernel)
def cp253 := entry (gaps 173 (f::(gaps 115 (f::(gaps 26 (f::(gaps 13 (f::(gaps 4 (f::(gaps 8 (f::z::d::t::(gaps 4 (t::(gaps 4 (z::(gaps 2 [f,t,f,z,t,f,f,t,z,z,z,z,z,t,f,f,z,f,t,t,t,f,t,t,f,f,z,f,f,f,z,z,t,z,t,z,t,t,z,t,f,t,f,z,z,z,t,f,f,t,f,f,f,f,f,z,z,t,t,f,f,z,z,f,z,f,t,f,f,z,t,t,z,z,f,z,f,t,f,z,f,t,t,t,t,t,t,t,t,z,t,t,z,t,z,z,z,t,z,t,f,f,z,t,z,f,f,t,f,z,z,f,f,t,z,f,t,f,t,f,f,z,f,t,f,z,t,z,f,t,t,z,f,f,f,t,t,z,t,f,t,t,t,t,f,f,t,t,f,t,z,t,t,f,f,t,t,z,f,t,t,f,t,t,z,z,z,z,z,f,f,t,t,t,t,t,z,t,t,f,f,z,f,f,z,f,z,z,z,z,z,z,f,z,z,z,t,f,f,f,z,f,f,f,z,z,t,f,t,f,t,f,f,u])))))))))))))))))
theorem leg253 : Path 2147287109058638981657408490919939180696948808749684903691359761551273346199176451402381245673757953620 cp252 cp253 :=
  verified cp252 cp253 2147287109058638981657408490919939180696948808749684903691359761551273346199176451402381245673757953620 (by decide +kernel)
def cp254 := entry (gaps 174 (t::(gaps 116 (f::(gaps 25 (z::(gaps 14 (f::(gaps 3 (t::(gaps 9 (f::f::(gaps 5 (f::(gaps 4 (t::(gaps 2 [t,t,f,f,t,t,t,f,t,t,t,t,t,t,z,z,t,t,z,f,t,f,z,f,f,t,f,z,z,z,t,t,f,z,t,z,z,t,t,z,z,f,f,t,f,t,z,z,t,z,z,t,t,z,z,t,f,t,z,z,f,t,f,z,z,f,z,z,z,z,z,z,t,f,f,z,z,z,f,z,z,f,t,z,f,z,f,f,z,t,z,t,f,f,t,t,f,t,z,f,z,t,t,t,f,f,t,z,f,t,z,f,t,z,z,t,z,f,f,f,z,t,f,z,f,t,t,t,f,z,t,z,t,t,t,z,t,z,z,f,f,t,t,t,f,z,f,t,f,f,z,z,t,f,z,f,t,z,t,z,t,f,f,t,z,f,z,z,z,f,t,z,t,t,t,t,z,z,t,f,z,t,f,t,f,f,f,z,z,z,z,z,f,f,z,z,t,z,z,z,t,f,t,t,f,z,t,z,f,f,f,f,z,f,u])))))))))))))))))
theorem leg254 : Path 8551632091237313280331724986694474281083475933088424351050655420953433074078374620082851665035768676648 cp253 cp254 :=
  verified cp253 cp254 8551632091237313280331724986694474281083475933088424351050655420953433074078374620082851665035768676648 (by decide +kernel)
def cp255 := entry (gaps 175 (f::(gaps 117 (z::(gaps 25 (t::(gaps 14 (z::(gaps 3 (f::(gaps 9 (z::z::(gaps 5 (f::(gaps 4 (z::(gaps 2 [z,z,z,z,z,t,t,z,t,z,z,t,f,f,z,z,f,f,z,f,f,z,z,t,t,z,t,z,t,z,t,t,t,z,f,t,t,f,z,z,t,t,t,z,t,f,z,z,t,f,z,z,f,t,t,f,f,t,f,f,f,t,f,t,z,z,t,t,f,f,f,z,f,f,t,z,f,t,f,t,t,f,t,z,f,t,f,f,t,t,z,t,f,t,z,t,t,f,z,f,f,t,f,f,z,t,f,z,t,z,z,t,z,z,f,t,t,f,t,t,f,t,z,t,f,z,t,t,f,t,t,t,t,f,t,z,z,z,f,f,t,z,t,t,f,t,f,z,f,z,t,z,t,z,t,f,z,z,z,z,z,f,z,f,z,t,f,z,z,f,z,z,z,t,t,t,z,f,t,z,t,t,z,f,f,z,z,t,z,z,z,z,f,t,f,z,t,t,z,z,t,z,f,t,f,t,t,t,f,t,t,t,f,f,z,u])))))))))))))))))
theorem leg255 : Path 34169012019952010475028990969792614682629584430443161917269075637539503642667851622465770901923382949830 cp254 cp255 :=
  verified cp254 cp255 34169012019952010475028990969792614682629584430443161917269075637539503642667851622465770901923382949830 (by decide +kernel)
def cp256 := entry (gaps 176 (t::(gaps 117 (t::(gaps 26 (t::(gaps 14 (f::(gaps 3 (f::(gaps 9 (z::z::(gaps 5 (t::(gaps 4 (t::(gaps 2 [z,t,f,f,t,z,f,f,f,z,z,t,f,f,f,f,f,f,f,f,t,z,f,t,z,f,t,z,z,t,z,t,t,z,f,z,z,t,f,z,t,z,t,z,f,f,z,t,z,t,z,f,t,z,z,t,f,t,z,f,t,f,t,f,f,t,f,z,z,f,f,z,f,f,f,t,t,f,z,t,f,z,t,f,f,t,t,t,t,z,t,z,t,z,f,f,t,z,f,f,z,t,z,f,f,f,z,t,t,t,z,t,t,z,f,z,t,f,f,t,f,f,z,z,f,t,t,f,f,f,t,t,t,f,f,z,f,z,f,t,z,z,z,t,f,f,f,t,f,f,t,t,t,t,t,z,t,z,z,z,z,f,f,f,f,t,z,t,z,f,f,z,z,t,f,t,z,t,z,z,z,t,z,t,t,f,z,t,t,z,z,z,f,z,f,t,t,f,z,f,t,t,f,z,f,f,t,t,f,f,t,t,f,z,t,t,f,u])))))))))))))))))
theorem leg256 : Path 136676048079808010071428833652825360786054456325238024348213199149883436517648122005147773569497618220330 cp255 cp256 :=
  verified cp255 cp256 136676048079808010071428833652825360786054456325238024348213199149883436517648122005147773569497618220330 (by decide +kernel)
def cp257 := entry (gaps 177 (f::(gaps 118 (t::(gaps 26 (t::(gaps 14 (t::(gaps 3 (t::(gaps 9 (t::t::(gaps 5 (z::(gaps 4 (t::(gaps 2 [z,z,z,t,f,f,z,f,z,z,t,z,f,t,f,z,f,z,f,f,z,t,z,z,f,f,z,t,z,t,z,f,f,f,t,t,f,z,t,z,z,t,f,z,z,f,t,f,f,f,f,t,z,f,f,z,f,z,z,f,f,z,f,t,z,z,f,t,f,f,t,z,f,t,t,f,f,f,t,f,f,t,t,z,z,f,z,t,t,f,f,z,z,z,f,t,f,f,t,f,z,t,t,z,z,z,f,z,t,t,z,z,t,z,t,f,t,z,z,f,f,z,t,z,f,z,t,f,z,z,f,t,t,f,z,t,f,f,f,z,z,f,z,t,z,z,z,f,f,z,f,t,t,t,t,z,z,z,f,z,z,f,t,t,t,z,z,z,z,t,t,f,z,t,z,f,z,z,z,f,z,t,t,t,f,f,t,t,f,z,f,z,f,f,f,z,t,f,t,f,z,t,f,t,f,t,z,t,f,z,f,t,f,t,t,f,f,f,u])))))))))))))))))
theorem leg257 : Path 546704192319232008457028204384956345199753943904416593207316245597749954954823481891981426470380221130774 cp256 cp257 :=
  verified cp256 cp257 546704192319232008457028204384956345199753943904416593207316245597749954954823481891981426470380221130774 (by decide +kernel)
def cp258 := entry (gaps 178 (t::(gaps 118 (z::(gaps 27 (z::(gaps 13 (z::(gaps 4 (t::(gaps 9 (f::f::(gaps 5 (f::(gaps 4 (t::(gaps 2 [t,t,f,t,f,t,z,f,t,f,z,t,z,f,f,z,f,t,f,z,z,z,t,t,z,z,f,z,z,z,f,z,z,f,f,f,t,z,t,f,z,f,t,f,f,t,f,z,z,z,z,z,t,z,f,z,z,f,f,f,t,f,z,t,f,z,t,f,f,t,t,t,t,f,f,f,z,t,f,f,z,t,f,t,f,t,f,z,z,t,z,f,t,z,f,t,t,t,f,t,t,f,t,z,f,f,t,z,t,f,z,f,t,t,t,z,f,z,f,f,t,f,t,t,f,f,t,z,t,z,f,z,t,f,t,t,z,z,z,t,z,f,f,t,t,z,z,f,t,f,f,z,t,t,t,z,f,z,f,f,z,f,z,t,t,z,f,z,z,t,f,f,t,t,t,f,f,z,z,f,f,t,f,t,f,z,f,t,f,t,f,f,f,t,t,f,t,z,f,f,t,t,z,f,f,f,z,z,f,t,f,z,f,f,t,f,z,z,f,u])))))))))))))))))
theorem leg258 : Path 2186785661711064198584580255697390035517219701591264554807557520193886593116870657224579053998217207687836 cp257 cp258 :=
  verified cp257 cp258 2186785661711064198584580255697390035517219701591264554807557520193886593116870657224579053998217207687836 (by decide +kernel)
def cp259 := entry (gaps 179 (f::(gaps 119 (f::(gaps 27 (t::(gaps 13 (z::(gaps 4 (f::(gaps 9 (z::t::(gaps 5 (t::(gaps 4 (z::(gaps 2 [f,f,t,t,t,f,z,f,f,t,z,t,t,t,z,t,f,t,z,z,f,z,t,f,f,t,f,z,t,z,z,t,t,z,z,f,z,z,z,f,f,f,f,z,t,z,z,t,f,z,z,t,t,z,z,z,t,z,f,f,z,f,f,z,t,f,f,z,f,t,t,f,f,f,z,f,t,f,z,t,f,z,f,f,f,f,t,t,t,t,f,z,f,z,f,t,t,f,z,f,z,z,f,t,f,z,z,z,f,f,t,f,z,t,t,z,t,f,f,t,z,f,f,t,f,z,f,z,z,z,t,f,t,z,f,t,z,f,z,t,t,f,t,z,t,z,f,f,z,f,z,t,t,f,t,z,t,f,f,t,f,f,f,t,f,z,t,f,z,t,z,z,f,t,t,f,z,t,z,f,t,z,f,f,f,t,f,z,f,f,f,z,z,f,t,f,f,z,t,t,z,t,z,t,t,t,f,z,f,z,f,t,f,t,z,f,t,z,f,z,u])))))))))))))))))
theorem leg259 : Path 8747111539278392959094788460947124796787082732338652877750803162597297519020168003484535763370986211377318 cp258 cp259 :=
  verified cp258 cp259 8747111539278392959094788460947124796787082732338652877750803162597297519020168003484535763370986211377318 (by decide +kernel)
def cp260 := entry (gaps 180 (t::(gaps 120 (f::(gaps 26 (z::(gaps 14 (f::(gaps 4 (f::(gaps 9 (z::t::(gaps 5 (z::(gaps 4 (t::(gaps 2 [f,z,z,f,z,t,t,z,f,z,f,z,f,z,f,f,t,z,z,f,t,f,t,t,f,f,z,f,z,f,f,z,t,f,z,f,f,t,z,t,z,f,z,z,z,t,z,z,z,t,z,f,t,z,f,z,t,z,t,z,t,f,f,t,t,f,z,f,z,z,z,z,f,t,t,z,z,z,t,z,f,z,t,z,t,f,t,z,t,f,t,f,t,z,t,t,t,t,t,z,z,z,f,f,f,z,z,f,z,t,z,f,t,t,f,z,z,f,z,f,z,t,t,z,f,t,f,f,z,z,t,z,f,z,t,z,z,t,f,t,f,f,f,z,z,z,t,t,f,f,f,t,f,f,f,z,z,f,z,f,f,z,z,f,f,t,t,z,t,t,t,z,f,z,t,f,t,t,t,f,z,z,t,t,t,z,f,t,f,t,t,f,z,f,z,f,z,t,t,f,z,z,z,z,t,t,f,t,f,f,f,z,f,f,z,t,z,z,t,f,t,f,u])))))))))))))))))
theorem leg260 : Path 34988446065978124970420323661600906390580774039639204846851188274153753668772589814379226086548212709065892 cp259 cp260 :=
  verified cp259 cp260 34988446065978124970420323661600906390580774039639204846851188274153753668772589814379226086548212709065892 (by decide +kernel)
def cp261 := entry (gaps 181 (f::(gaps 121 (z::(gaps 26 (z::(gaps 14 (z::(gaps 4 (f::(gaps 9 (t::t::(gaps 5 (z::(gaps 4 (z::(gaps 2 [z,t,t,z,t,f,t,t,z,f,f,t,t,z,t,t,f,f,t,f,f,z,z,f,z,t,t,z,t,f,t,f,t,z,z,f,z,z,z,z,t,z,t,z,f,z,f,t,z,z,z,f,z,t,f,f,t,z,f,z,f,z,t,z,f,t,z,z,t,t,f,t,f,f,f,f,t,t,z,f,z,t,z,z,z,f,t,f,t,z,f,t,z,f,t,t,f,t,z,t,f,t,f,z,f,t,z,z,t,z,z,t,z,t,f,t,z,f,f,f,f,t,f,z,t,z,f,z,t,z,t,t,f,f,t,t,z,t,z,f,f,z,z,t,z,z,t,f,f,z,z,f,f,z,z,t,z,f,f,f,t,f,z,f,t,z,t,z,z,t,t,z,t,f,t,z,f,t,t,f,t,z,t,f,t,z,t,z,f,f,t,f,t,f,f,f,f,t,f,f,t,z,z,z,t,f,f,f,f,z,z,t,f,t,f,t,t,z,t,z,f,f,f,u])))))))))))))))))
theorem leg261 : Path 139953784172777053015722464464216032765755539268841398629423313111716224979752817915894809689338466899963988 cp260 cp261 :=
  verified cp260 cp261 139953784172777053015722464464216032765755539268841398629423313111716224979752817915894809689338466899963988 (by decide +kernel)
def cp262 := entry (gaps 182 (t::(gaps 121 (t::(gaps 27 (t::(gaps 14 (t::(gaps 4 (f::(gaps 9 (f::z::(gaps 5 (t::(gaps 4 (t::(gaps 2 [t,f,t,t,z,t,f,f,f,t,f,f,t,z,z,t,z,f,z,t,f,z,f,t,z,z,z,f,t,f,f,f,t,t,t,f,z,t,t,f,f,t,f,f,z,f,z,f,z,z,z,z,f,z,f,z,f,f,z,z,z,t,f,t,t,f,f,z,z,z,t,z,z,z,z,z,z,f,t,t,t,z,f,t,z,t,z,f,t,f,f,z,z,t,z,t,f,z,t,t,f,t,z,z,z,t,z,f,t,f,z,t,t,t,z,f,z,t,t,t,t,z,f,t,t,t,f,f,t,t,t,f,f,z,f,t,z,z,z,t,t,f,z,t,t,z,t,z,z,t,z,f,t,f,z,t,t,f,t,t,z,f,t,f,z,z,z,z,f,t,f,z,z,f,f,z,t,z,t,f,f,z,z,f,f,z,z,z,t,t,z,f,f,f,z,z,z,f,f,z,f,z,f,z,t,z,z,z,z,t,z,t,z,f,f,f,t,z,z,z,t,t,t,z,u])))))))))))))))))
theorem leg262 : Path 559815136691108179470314236505086750767891142525314962853126261763218362585216669674859292615746271005484682 cp261 cp262 :=
  verified cp261 cp262 559815136691108179470314236505086750767891142525314962853126261763218362585216669674859292615746271005484682 (by decide +kernel)
def cp263 := entry (gaps 183 (f::(gaps 122 (t::(gaps 27 (z::(gaps 14 (t::(gaps 4 (f::(gaps 9 (f::z::(gaps 5 (z::(gaps 4 (t::(gaps 2 [f,z,t,z,t,z,z,z,t,f,f,t,t,t,z,t,t,f,f,z,t,f,t,f,z,t,f,f,t,t,f,z,f,z,t,t,t,t,z,f,t,f,z,f,z,f,f,f,z,t,f,t,t,t,t,z,f,z,f,t,f,t,f,t,z,f,t,f,t,t,t,z,f,t,z,z,t,f,f,t,t,t,z,t,z,z,f,f,f,z,z,z,f,t,t,t,z,f,z,f,z,f,z,z,z,f,z,f,z,z,f,z,t,t,z,t,f,t,f,t,t,z,t,z,t,t,f,z,f,t,t,f,z,t,f,z,z,f,z,t,f,f,t,t,f,z,z,z,f,t,t,f,z,f,t,t,f,f,f,t,z,t,z,f,t,z,z,z,f,z,f,t,z,f,t,f,t,t,t,z,z,t,z,f,t,f,z,z,t,f,z,t,t,t,f,z,z,f,t,f,f,f,f,f,t,t,z,z,z,t,t,t,t,f,t,t,z,z,f,z,t,f,t,z,z,u])))))))))))))))))
theorem leg263 : Path 2239260546764432685288681324668569622776433555551209163372620395005009333187367948612140887310860014821769822 cp262 cp263 :=
  verified cp262 cp263 2239260546764432685288681324668569622776433555551209163372620395005009333187367948612140887310860014821769822 (by decide +kernel)
def cp264 := entry (gaps 184 (t::(gaps 122 (z::(gaps 27 (t::(gaps 15 (z::(gaps 4 (f::(gaps 9 (z::t::(gaps 5 (z::(gaps 4 (t::(gaps 2 [f,t,z,z,z,t,z,z,t,z,f,z,f,t,f,f,z,z,t,t,z,f,z,f,t,t,f,f,z,t,f,f,z,z,z,z,z,f,t,z,t,z,f,t,f,t,z,t,t,f,t,t,z,z,f,f,t,t,z,z,f,z,f,z,f,f,z,t,f,f,f,z,z,t,t,z,f,f,z,z,f,t,z,z,t,t,t,t,z,f,f,t,z,z,t,t,z,f,t,t,f,z,t,z,t,z,z,t,f,t,t,z,t,f,z,z,f,f,f,f,t,z,z,z,z,t,f,t,f,z,t,f,t,t,z,t,z,f,f,t,z,z,f,t,f,t,z,z,f,z,t,f,t,f,z,t,f,z,z,f,z,z,z,t,z,z,f,z,f,f,f,z,z,t,z,f,f,t,t,z,f,t,t,f,z,f,t,z,t,z,t,t,f,t,f,t,z,f,z,f,z,z,z,z,f,t,z,f,z,t,f,t,t,f,f,t,z,f,f,f,t,z,f,z,f,t,f,u])))))))))))))))))
theorem leg264 : Path 8957042175392393281571390064540047570784038823920861521441103427443256038940814280755796126062518198221780654 cp263 cp264 :=
  verified cp263 cp264 8957042175392393281571390064540047570784038823920861521441103427443256038940814280755796126062518198221780654 (by decide +kernel)
def cp265 := entry (gaps 185 (f::(gaps 123 (f::(gaps 27 (f::(gaps 15 (z::(gaps 4 (f::(gaps 9 (z::z::(gaps 5 (z::(gaps 4 (f::(gaps 2 [t,f,t,z,t,t,z,t,z,f,z,f,t,t,z,f,f,f,f,z,z,t,t,t,t,z,t,z,t,f,z,t,t,t,t,t,z,f,t,f,f,t,f,z,z,t,t,t,z,t,f,z,t,f,f,z,z,z,f,t,f,z,z,f,f,z,z,f,t,f,z,f,t,f,f,f,f,t,z,t,f,t,z,f,f,t,z,z,f,t,f,f,f,f,t,f,z,f,z,t,t,z,t,f,f,f,z,t,t,t,t,t,z,f,t,z,f,t,t,t,z,z,f,z,z,t,z,f,f,t,t,z,f,t,z,z,z,t,t,z,z,f,f,z,f,f,z,f,f,f,t,z,f,f,t,t,z,t,z,f,f,z,z,t,t,z,f,f,f,t,t,f,z,t,t,f,t,z,t,z,t,z,t,f,t,f,z,z,z,z,z,t,f,f,f,f,z,t,f,f,f,z,z,z,f,z,z,t,f,t,z,f,t,f,z,f,z,t,t,t,z,z,t,f,f,z,f,f,u])))))))))))))))))
theorem leg265 : Path 35828168689904235666702225024025959362814459897399470728213764917448363536809925913035122261138014111754287758 cp264 cp265 :=
  verified cp264 cp265 35828168689904235666702225024025959362814459897399470728213764917448363536809925913035122261138014111754287758 (by decide +kernel)
def cp266 := entry (gaps 186 (t::(gaps 124 (f::(gaps 27 (t::(gaps 14 (z::(gaps 5 (f::(gaps 8 (t::f::(gaps 6 (t::(gaps 4 (f::(gaps 2 [f,t,t,z,z,t,t,t,f,z,z,t,f,f,z,t,t,z,z,f,z,t,t,z,t,t,f,t,f,z,t,t,t,z,t,t,t,z,z,f,z,t,t,f,f,z,f,z,f,z,t,t,t,t,f,z,f,f,f,t,z,f,t,t,f,f,t,f,f,z,z,z,f,z,f,t,f,z,f,t,f,t,t,f,f,f,z,z,z,f,f,z,t,t,z,f,t,z,f,f,z,z,z,t,t,f,z,t,t,f,z,f,z,t,z,z,t,z,t,t,z,f,f,f,z,t,t,f,t,z,t,z,t,z,z,f,z,t,f,z,f,f,t,f,f,t,f,f,t,t,z,z,t,t,z,t,z,z,z,t,t,f,z,t,f,z,t,t,t,z,t,f,t,t,f,f,f,z,z,z,z,z,z,f,f,f,t,z,z,z,z,t,z,z,z,z,t,t,z,z,z,t,z,z,f,f,z,t,z,f,z,t,z,f,t,f,f,t,f,t,z,f,t,z,z,t,f,t,z,u])))))))))))))))))
theorem leg266 : Path 142074563037618681017043025672047344591613010802441112003224925654351966881157421810712152827533455163384137542 cp265 cp266 :=
  verified cp265 cp266 142074563037618681017043025672047344591613010802441112003224925654351966881157421810712152827533455163384137542 (by decide +kernel)
def cp267 := entry (gaps 187 (f::(gaps 125 (z::(gaps 27 (z::(gaps 14 (f::(gaps 5 (t::(gaps 8 (f::t::(gaps 6 (t::(gaps 4 (f::(gaps 2 [z,z,z,z,z,t,z,z,t,f,t,t,z,z,f,z,f,t,t,t,z,z,t,z,f,f,z,z,f,t,t,z,t,f,z,t,z,t,z,t,f,z,f,f,t,f,f,z,z,f,z,z,t,f,t,z,t,t,z,t,f,f,f,z,f,f,z,f,z,t,t,t,f,t,z,f,f,f,z,f,z,f,t,t,t,t,z,t,z,f,f,f,f,z,f,t,z,t,z,t,t,t,z,z,t,f,z,t,z,t,f,f,f,z,z,f,t,t,t,f,z,t,t,t,f,t,f,f,f,z,z,z,z,z,f,f,f,t,z,t,f,t,z,f,z,f,f,z,f,t,z,f,t,f,z,z,z,f,z,t,f,f,t,t,z,t,t,f,t,z,z,f,f,t,f,z,z,t,z,z,z,z,z,f,t,t,z,z,f,z,z,t,t,z,z,z,t,f,z,f,z,t,t,z,f,t,f,t,t,f,f,t,t,f,z,f,z,f,f,f,z,t,z,z,f,t,z,f,z,z,u])))))))))))))))))
theorem leg267 : Path 567060140428476462418406228264132885506807214422607676201415968350627785627438454383107638174369321994818106944 cp266 cp267 :=
  verified cp266 cp267 567060140428476462418406228264132885506807214422607676201415968350627785627438454383107638174369321994818106944 (by decide +kernel)
def cp268 := entry (gaps 188 (t::(gaps 125 (t::(gaps 28 (t::(gaps 14 (f::(gaps 5 (t::(gaps 8 (f::t::(gaps 6 (f::(gaps 4 (t::(gaps 2 [t,z,f,f,t,t,t,f,t,t,z,f,f,t,t,t,t,t,f,z,z,t,t,f,f,t,z,t,f,z,t,z,t,z,t,f,t,t,z,t,z,z,f,z,f,z,f,t,f,f,t,f,t,t,f,z,t,z,t,t,t,f,z,t,t,f,z,f,z,z,t,f,z,f,z,t,z,f,t,f,f,z,f,f,f,t,f,t,z,f,z,z,t,z,f,z,z,t,f,f,t,z,z,t,t,f,t,z,z,z,f,t,z,f,z,f,z,t,t,f,t,t,f,t,f,f,f,z,z,t,z,z,z,z,f,t,t,z,z,z,f,f,z,t,f,f,t,f,f,z,z,t,z,f,t,z,z,f,f,t,z,z,f,t,z,z,t,f,f,z,f,f,t,z,f,t,z,t,t,z,z,z,z,f,z,t,z,f,f,f,z,t,f,z,f,z,t,z,t,f,f,t,f,z,t,z,f,f,t,f,z,f,t,f,t,f,f,f,t,t,f,t,t,z,f,z,z,t,f,z,t,f,u])))))))))))))))))
theorem leg268 : Path 2268240561713905816298827476792311504605014698791178910628349835807088853455110467810293504048222292574489085104 cp267 cp268 :=
  verified cp267 cp268 2268240561713905816298827476792311504605014698791178910628349835807088853455110467810293504048222292574489085104 (by decide +kernel)
def cp269 := entry (gaps 189 (f::(gaps 126 (t::(gaps 28 (z::(gaps 14 (z::(gaps 5 (z::(gaps 8 (f::z::(gaps 6 (t::(gaps 4 (t::(gaps 2 [t,f,f,z,z,f,t,f,t,z,f,t,z,z,t,z,t,t,z,z,f,z,z,z,f,f,z,z,t,f,f,z,t,f,z,z,z,t,f,z,f,t,f,z,z,z,f,t,f,f,f,z,t,z,f,f,f,z,f,f,t,t,t,f,t,f,t,z,f,z,f,t,t,z,t,t,z,f,f,z,z,f,f,z,z,z,z,t,t,t,z,t,z,z,f,t,z,f,f,f,f,z,f,f,z,t,t,z,t,t,z,t,t,t,t,f,f,t,f,f,f,t,f,f,f,z,z,t,z,t,t,z,z,z,f,z,t,z,f,z,f,t,f,t,z,z,f,f,z,t,z,t,t,f,z,z,f,f,t,z,z,f,f,z,z,f,t,z,z,t,f,t,z,z,t,z,z,z,t,z,f,z,z,f,f,t,t,f,t,t,f,t,z,t,f,f,t,t,t,z,z,f,f,t,t,t,f,t,z,f,t,f,z,f,f,f,z,z,f,t,f,f,t,z,t,f,z,t,z,t,t,z,f,u])))))))))))))))))
theorem leg269 : Path 9072962246855623231820512470905025980997844636265463844728898128076212901744947547839838221514929863380542046772 cp268 cp269 :=
  verified cp268 cp269 9072962246855623231820512470905025980997844636265463844728898128076212901744947547839838221514929863380542046772 (by decide +kernel)
def cp270 := entry (gaps 190 (t::(gaps 126 (z::(gaps 29 (t::(gaps 14 (t::(gaps 4 (t::(gaps 9 (t::t::(gaps 6 (t::(gaps 4 (f::(gaps 2 [z,t,f,z,f,f,f,f,z,z,t,f,t,f,t,f,t,f,z,f,f,f,f,f,f,t,z,t,z,f,t,t,z,f,t,z,f,t,f,t,z,f,f,t,f,t,z,f,t,f,f,f,f,t,f,z,t,t,f,z,t,t,f,t,t,f,t,f,z,f,t,t,t,f,t,f,f,f,f,t,z,z,t,f,f,f,z,t,f,t,z,f,t,f,t,t,t,z,z,z,t,z,t,t,t,z,z,t,f,t,z,t,f,t,f,f,z,f,f,z,z,f,f,z,z,t,z,t,t,t,f,z,f,z,f,f,t,t,f,f,f,z,f,f,z,f,f,t,f,t,t,t,f,f,t,z,f,t,z,z,f,f,t,f,z,f,z,z,f,t,z,f,z,f,t,t,z,z,t,t,f,f,z,f,t,z,t,f,f,t,f,f,z,z,f,z,f,t,t,z,f,f,t,z,t,t,f,f,z,t,z,f,t,f,t,t,f,z,f,z,f,z,f,z,z,f,t,t,t,t,f,z,t,z,u])))))))))))))))))
theorem leg270 : Path 36290457258484552610963439590189727721190035239764784257391697620334950720345733299601749518004859897512181265488 cp269 cp270 :=
  verified cp269 cp270 36290457258484552610963439590189727721190035239764784257391697620334950720345733299601749518004859897512181265488 (by decide +kernel)
def cp271 := entry (gaps 191 (f::(gaps 127 (f::(gaps 29 (f::(gaps 14 (f::(gaps 4 (f::(gaps 9 (z::z::(gaps 6 (f::(gaps 4 (z::(gaps 2 [z,t,t,z,f,f,z,z,t,t,f,t,t,t,t,t,z,z,z,z,z,f,f,z,z,f,z,t,t,z,t,z,z,f,z,t,t,f,f,t,f,f,f,z,t,f,f,z,z,z,t,t,t,t,f,z,z,f,z,z,t,t,t,z,t,t,f,z,f,f,t,t,f,f,f,t,f,z,z,f,t,t,z,f,f,t,t,f,z,f,z,z,f,z,f,t,z,z,f,t,z,z,z,f,z,z,z,f,t,f,t,f,t,f,z,t,t,f,t,f,z,f,t,f,z,t,t,t,f,t,f,t,f,f,f,t,z,t,f,z,z,t,f,t,f,f,t,z,f,f,t,t,f,z,f,z,t,z,z,f,f,t,z,f,t,f,f,z,f,z,z,t,f,f,z,t,z,f,t,f,f,z,t,f,z,z,z,f,z,f,f,z,t,z,f,f,f,z,t,z,t,t,z,z,z,t,f,z,t,t,t,f,z,f,f,t,f,t,f,f,f,f,f,f,z,f,z,t,t,t,f,t,t,t,t,f,u])))))))))))))))))
theorem leg271 : Path 145160437305000270127535148067328534681958797653762065893614157521473166008244398086456808796705424557222376334990 cp270 cp271 :=
  verified cp270 cp271 145160437305000270127535148067328534681958797653762065893614157521473166008244398086456808796705424557222376334990 (by decide +kernel)
theorem blankCp12 : Path 29732 blank cp12 :=
  first_entry |>.trans leg1 |>.trans leg2 |>.trans leg3 |>.trans leg4 |>.trans leg5 |>.trans leg6 |>.trans leg7 |>.trans leg8 |>.trans leg9 |>.trans leg10 |>.trans leg11 |>.trans leg12
theorem blankCp24 : Path 926686 blank cp24 :=
  blankCp12 |>.trans leg13 |>.trans leg14 |>.trans leg15 |>.trans leg16 |>.trans leg17 |>.trans leg18 |>.trans leg19 |>.trans leg20 |>.trans leg21 |>.trans leg22 |>.trans leg23 |>.trans leg24
theorem blankCp36 : Path 937249867 blank cp36 :=
  blankCp24 |>.trans leg25 |>.trans leg26 |>.trans leg27 |>.trans leg28 |>.trans leg29 |>.trans leg30 |>.trans leg31 |>.trans leg32 |>.trans leg33 |>.trans leg34 |>.trans leg35 |>.trans leg36
theorem blankCp48 : Path 85649302877280 blank cp48 :=
  blankCp36 |>.trans leg37 |>.trans leg38 |>.trans leg39 |>.trans leg40 |>.trans leg41 |>.trans leg42 |>.trans leg43 |>.trans leg44 |>.trans leg45 |>.trans leg46 |>.trans leg47 |>.trans leg48
theorem blankCp60 : Path 2548996820029466 blank cp60 :=
  blankCp48 |>.trans leg49 |>.trans leg50 |>.trans leg51 |>.trans leg52 |>.trans leg53 |>.trans leg54 |>.trans leg55 |>.trans leg56 |>.trans leg57 |>.trans leg58 |>.trans leg59 |>.trans leg60
theorem blankCp72 : Path 382158265552854906 blank cp72 :=
  blankCp60 |>.trans leg61 |>.trans leg62 |>.trans leg63 |>.trans leg64 |>.trans leg65 |>.trans leg66 |>.trans leg67 |>.trans leg68 |>.trans leg69 |>.trans leg70 |>.trans leg71 |>.trans leg72
theorem blankCp84 : Path 68196742942658088110 blank cp84 :=
  blankCp72 |>.trans leg73 |>.trans leg74 |>.trans leg75 |>.trans leg76 |>.trans leg77 |>.trans leg78 |>.trans leg79 |>.trans leg80 |>.trans leg81 |>.trans leg82 |>.trans leg83 |>.trans leg84
theorem blankCp96 : Path 655709607316287611839486528 blank cp96 :=
  blankCp84 |>.trans leg85 |>.trans leg86 |>.trans leg87 |>.trans leg88 |>.trans leg89 |>.trans leg90 |>.trans leg91 |>.trans leg92 |>.trans leg93 |>.trans leg94 |>.trans leg95 |>.trans leg96
theorem blankCp108 : Path 1057805050773937012461154745357 blank cp108 :=
  blankCp96 |>.trans leg97 |>.trans leg98 |>.trans leg99 |>.trans leg100 |>.trans leg101 |>.trans leg102 |>.trans leg103 |>.trans leg104 |>.trans leg105 |>.trans leg106 |>.trans leg107 |>.trans leg108
theorem blankCp120 : Path 353396027687077687081804042079430578 blank cp120 :=
  blankCp108 |>.trans leg109 |>.trans leg110 |>.trans leg111 |>.trans leg112 |>.trans leg113 |>.trans leg114 |>.trans leg115 |>.trans leg116 |>.trans leg117 |>.trans leg118 |>.trans leg119 |>.trans leg120
theorem blankCp132 : Path 33715967656694620696183150132793352083988 blank cp132 :=
  blankCp120 |>.trans leg121 |>.trans leg122 |>.trans leg123 |>.trans leg124 |>.trans leg125 |>.trans leg126 |>.trans leg127 |>.trans leg128 |>.trans leg129 |>.trans leg130 |>.trans leg131 |>.trans leg132
theorem blankCp144 : Path 298979365753705957891123742045469120659726862 blank cp144 :=
  blankCp132 |>.trans leg133 |>.trans leg134 |>.trans leg135 |>.trans leg136 |>.trans leg137 |>.trans leg138 |>.trans leg139 |>.trans leg140 |>.trans leg141 |>.trans leg142 |>.trans leg143 |>.trans leg144
theorem blankCp156 : Path 1913021707868600909585008325081321503903148247 blank cp156 :=
  blankCp144 |>.trans leg145 |>.trans leg146 |>.trans leg147 |>.trans leg148 |>.trans leg149 |>.trans leg150 |>.trans leg151 |>.trans leg152 |>.trans leg153 |>.trans leg154 |>.trans leg155 |>.trans leg156
theorem blankCp168 : Path 3802131328823625912964057142032872524732482874670002 blank cp168 :=
  blankCp156 |>.trans leg157 |>.trans leg158 |>.trans leg159 |>.trans leg160 |>.trans leg161 |>.trans leg162 |>.trans leg163 |>.trans leg164 |>.trans leg165 |>.trans leg166 |>.trans leg167 |>.trans leg168
theorem blankCp180 : Path 57709294814544056804493958674479311570144481918009881732764 blank cp180 :=
  blankCp168 |>.trans leg169 |>.trans leg170 |>.trans leg171 |>.trans leg172 |>.trans leg173 |>.trans leg174 |>.trans leg175 |>.trans leg176 |>.trans leg177 |>.trans leg178 |>.trans leg179 |>.trans leg180
theorem blankCp192 : Path 812312288009078245582680230130062206808083950919047117556921758654 blank cp192 :=
  blankCp180 |>.trans leg181 |>.trans leg182 |>.trans leg183 |>.trans leg184 |>.trans leg185 |>.trans leg186 |>.trans leg187 |>.trans leg188 |>.trans leg189 |>.trans leg190 |>.trans leg191 |>.trans leg192
theorem blankCp204 : Path 9833995595530820730504261100441159726326016146702275660464220866924198396 blank cp204 :=
  blankCp192 |>.trans leg193 |>.trans leg194 |>.trans leg195 |>.trans leg196 |>.trans leg197 |>.trans leg198 |>.trans leg199 |>.trans leg200 |>.trans leg201 |>.trans leg202 |>.trans leg203 |>.trans leg204
theorem blankCp216 : Path 159673677347470370932133509045464774845292921060101349247067609044068145475640182 blank cp216 :=
  blankCp204 |>.trans leg205 |>.trans leg206 |>.trans leg207 |>.trans leg208 |>.trans leg209 |>.trans leg210 |>.trans leg211 |>.trans leg212 |>.trans leg213 |>.trans leg214 |>.trans leg215 |>.trans leg216
theorem blankCp228 : Path 2602571339908423813645465945130431854817201003528202227267454002601693998111021742581256 blank cp228 :=
  blankCp216 |>.trans leg217 |>.trans leg218 |>.trans leg219 |>.trans leg220 |>.trans leg221 |>.trans leg222 |>.trans leg223 |>.trans leg224 |>.trans leg225 |>.trans leg226 |>.trans leg227 |>.trans leg228
theorem blankCp240 : Path 42726037606035594701175298109276752969720263940987352166770670937877603762822407242578658328750 blank cp240 :=
  blankCp228 |>.trans leg229 |>.trans leg230 |>.trans leg231 |>.trans leg232 |>.trans leg233 |>.trans leg234 |>.trans leg235 |>.trans leg236 |>.trans leg237 |>.trans leg238 |>.trans leg239 |>.trans leg240
theorem blankCp252 : Path 715762650538449498461124650836044389526832408982279069961258695765321042644107681304457489825606636530 blank cp252 :=
  blankCp240 |>.trans leg241 |>.trans leg242 |>.trans leg243 |>.trans leg244 |>.trans leg245 |>.trans leg246 |>.trans leg247 |>.trans leg248 |>.trans leg249 |>.trans leg250 |>.trans leg251 |>.trans leg252
theorem blankCp264 : Path 11942722950221948607904971718843301423095523882981607086743480448074408340396639406548051841243722703432697924 blank cp264 :=
  blankCp252 |>.trans leg253 |>.trans leg254 |>.trans leg255 |>.trans leg256 |>.trans leg257 |>.trans leg258 |>.trans leg259 |>.trans leg260 |>.trans leg261 |>.trans leg262 |>.trans leg263 |>.trans leg264
theorem blankCp271 : Path 193549002967160573114327984055894649379636022437588922772382701245061921008175991843222093005377721124662977962522 blank cp271 :=
  blankCp264 |>.trans leg265 |>.trans leg266 |>.trans leg267 |>.trans leg268 |>.trans leg269 |>.trans leg270 |>.trans leg271
theorem finite_blank : run 193549002967160573114327984055894649379636022437588922772382701245061921008175991843222093005377721124662977962522 blank = some cp271 := blankCp271.eq
theorem finite_avoidance : ∀ j < 96774501483580286557163992027947324689818011218794461386191350622530960504087995921611046502688860562331488980749, ¬risk (orbit j) := by
  intro j hj
  apply bounded_guard blankCp271
  have w : width cp271 = 1021 := by decide +kernel
  rw [w]; omega
end Seven.Counter

namespace Seven.Counter
open S Mode

/-- At the 12th principal return the machine has entered the 6-phase form. -/
def head12 : W := [z,d,z,z,d,z,d,t,z,f,z,d,z,z,d,t,z,z,t,t,t,z,z,t,f,u]

theorem launch12 : Pos blank (E0 2 head12) ∧ Core head12 := by
  constructor
  · exact ((blankCp24.trans leg25).trans leg26).strict (by decide)
  · unfold head12
    repeat first | exact Core.root | apply Core.sep | apply Core.push 0 | apply Core.push 1 | apply Core.push 2

/-- Only two kinds of higher-register boundary remain after the six-phase
    compression. The hypotheses quantify over *reachable* occurrences. They
    are open obligations, not assertions of termination of the inner calls. -/
theorem two_holes_suffice
    (h₃ : ∀ k q, 2 ≤ k → Core q → Pos blank (hole3 k q) →
       ∃ p, Core p ∧ Pos (hole3 k q) (E4 k p))
    (h₅ : ∀ k q, 2 ≤ k → Core q → Pos blank (hole5 k q) →
       ∃ p, Core p ∧ Pos (hole5 k q) (E0 (k+1) p)) :
    IsNotHalt blank ∧ ∀ n, ¬risk (orbit n) := by
  suffices h : IsNotHalt blank from ⟨h,reduction.mp h⟩
  let I := fun x => x = blank ∨ (Pos blank x ∧ ∃ k p, 2 ≤ k ∧ Core p ∧ x = E0 k p)
  refine invariant I ?_ blank (.inl rfl)
  rintro x (rfl | ⟨reach,k,p,hk,cp,rfl⟩)
  · exact ⟨_,launch12.1,.inr ⟨launch12.1,2,head12,Nat.le_refl _,launch12.2,rfl⟩⟩
  · obtain ⟨a,ha,pa⟩ := rail03 k cp
    obtain ⟨b,hb,pb⟩ := h₃ k a hk ha (reach.trans pa)
    obtain ⟨c,hc,pc⟩ := rail45 k hb
    have r := (pa.trans pb).trans pc
    obtain ⟨d₀,hd₀,pd⟩ := h₅ k c hk hc (reach.trans r)
    exact ⟨_,r.trans pd,.inr ⟨reach.trans (r.trans pd),k+1,d₀,by omega,hd₀,rfl⟩⟩

/-- Omitting reachability or a strengthening of Core is unsound. -/
theorem unguarded_hole3_fails (k) : Core [u] ∧ step (hole3 k [u]) = none := ⟨.root,rfl⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/- A transient wall need not already be a clean bank. Its *debt* is a
   sufficient number of future increments after which it will be one. All
   sweeps used to retire a debt are contextual, including on a live marker. -/
def Credit (p : W) (h : Nat) := ∃ q c, Adds h p q c ∧ Core q

def Exit (p : W) (h : Nat) :=
  ∃ q c, (∀ r, Path c (back p r) (A q r)) ∧ Credit q h

def Turn (p : W) (h : Nat) :=
  ∃ q c, (∀ r, Path c (X p (t::r)) (A q r)) ∧ Credit q h

theorem Adds.join {a b i j p q v} (h : Adds a p v i) (g : Adds b v q j) :
    Adds (a+b) p q (i+j) := by
  induction h with
  | nil => rw [Nat.zero_add,Nat.zero_add]; exact g
  | more s _ ih => rw [Nat.succ_add,Nat.add_assoc]; exact .more s (ih g)

theorem Core.now {p} (h : Core p) : Credit p 0 := ⟨_,_,.nil p,h⟩

theorem Credit.pay {p h} (hp : Credit p h) (n) (hn : h ≤ n) : Credit p n := by
  obtain ⟨q,c,a,hq⟩ := hp
  obtain ⟨v,j,e,hv⟩ := core_total hq (n-h)
  exact ⟨v,_,(Nat.add_sub_of_le hn) ▸ (a.join (packed e)),hv⟩

theorem Credit.one {p h} (hp : Credit p h) : ∃ q c, Sweep p q c ∧ Credit q (h-1) := by
  obtain ⟨q,c,a,hq⟩ := hp.pay (h-1+1) (by omega)
  cases a with
  | more s g => exact ⟨_,_,s,_,_,g,hq⟩

theorem Credit.tr {p h} (hp : Credit p h) (i : Fin 3) :
    Credit (trit i.val::p) (3*h-i.val) := by
  obtain ⟨q,c,a,hq⟩ := hp.pay ((3*h-i.val+i.val)/3) (by omega)
  exact ⟨_,_,trit_add _ _ i.isLt a,.push ⟨_,Nat.mod_lt _ (by decide)⟩ hq⟩

theorem Credit.gap {p h} (hp : Credit p h) : Credit (gap p) ((h+1)/2) := by
  obtain ⟨q,c,a,hq⟩ := hp.pay (2*((h+1)/2)) (by omega)
  exact ⟨_,_,gap_add _ a,.sep hq⟩

theorem Turn.defer {p h} (h₀ : Turn p h) : Credit (u::p) (h+1) := by
  obtain ⟨q,i,t₀,v,j,a,hv⟩ := h₀
  have s : Sweep (u::p) q (i+1) := fun r => .go rfl (t₀ r)
  exact ⟨_,_,.more s a,hv⟩

theorem Turn.zero {p h} (h₀ : Turn p h) : Turn (z::p) (3*h+2) := by
  have a := h₀.defer.tr 1
  change Credit (f::u::p) (3*(h+1)-1) at a
  rw [show 3*(h+1)-1=3*h+2 by omega] at a
  exact ⟨_,2,fun _ => Path.of_run rfl,a⟩

theorem Turn.four {p} (hp : Core p) : Turn (f::p) 1 := by
  have c : Credit (f::d::p) 1 := ⟨_,_,.more (fun _ => .go rfl .refl) (.nil _),.sep hp⟩
  exact ⟨_,2,fun _ => Path.of_run rfl,c⟩

theorem Exit.turn {p h} (a : Exit p h) : Turn (d::p) h := by
  obtain ⟨q,c,s,g⟩ := a
  exact ⟨_,3+c,fun r => (Path.of_run (n:=3) (a:=X (d::p) (t::r))
    (b:=back p r) rfl).trans (s r),g⟩

theorem Exit.stop {p} (hp : Core p) : Exit (f::p) 0 := by
  obtain ⟨q,c,s,g⟩ := hp.now.one
  exact ⟨t::gap q,3+(c+3),fun r => (back_stop p r).trans
    ((s _).trans (Path.of_run rfl)),g.gap.tr 0⟩

theorem Exit.double {p} (hp : Core p) : Exit (z::f::p) 0 :=
  ⟨_,11,back_double p,hp.now.gap.gap⟩

theorem Exit.three {p h} (a : Exit p h) : Exit (t::p) (3*h) := by
  obtain ⟨q,c,s,g⟩ := a
  exact ⟨t::q,1+(c+1),fun r => (back_trit p r).trans
    ((s _).trans (.go rfl .refl)),g.tr 0⟩

theorem Exit.sep {p h} (a : Exit p h) : Exit (gap p) (h/2) := by
  obtain ⟨q,c,s,g⟩ := a
  obtain ⟨v,i,y,e⟩ := g.one
  have f₀ := e.gap
  rw [show (h-1+1)/2 = h/2 by omega] at f₀
  exact ⟨_,6+(c+(i+5)),fun r => (back_gap p r).trans
    ((s _).trans (pair_path y r)),f₀⟩

theorem Exit.zeros {p h} (a : Turn p h) : Exit (z::z::p) ((3*h+2)/2) := by
  have b := (a.defer.tr 2).gap
  change Credit (Seven.Counter.gap (z::u::p)) ((3*(h+1)-2+1)/2) at b
  rw [show (3*(h+1)-2+1)/2 = (3*h+2)/2 by omega] at b
  exact ⟨_,11,fun _ => Path.of_run rfl,b⟩

/-- In contrast with immediate borrow, this does not inspect the pending
    right-hand program at all. Overlapping zero trits can be deferred. -/
theorem Exit.borrow {p h} (a : Exit p h) : Exit (z::gap p) ((3*h+2)/2) :=
  Exit.zeros a.turn

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- An isolated 4 above an unpaired 2 turns into a separator on the next sweep. -/
theorem Credit.fuse {p h} (a : Credit p h) : Credit (f::d::p) ((h+1)/2+1) := by
  obtain ⟨q,c,e,g⟩ := a.gap
  have s : Sweep (f::d::p) (Seven.Counter.gap p) 1 := fun _ => .go rfl .refl
  exact ⟨_,_,.more s e,g⟩

theorem Exit.relay {p h} (a : Exit p h) : Exit (z::t::gap p) (((h+1)/2+1)/2) := by
  obtain ⟨q,c,s,g⟩ := a
  have i (r) : Path 10 (back (z::t::gap p) r) (back p (f::t::f::d::r)) := Path.of_run rfl
  exact ⟨_,10+(c+8),fun r => (i r).trans ((s _).trans (Path.of_run rfl)),g.gap.gap⟩

theorem Exit.relay_pair {p h} (a : Turn p h) :
    Exit (z::t::z::z::p) (((3*h+2+1)/2+1)/2) := by
  have b := a.defer.tr 1
  change Credit (f::u::p) (3*(h+1)-1) at b
  rw [show 3*(h+1)-1 = 3*h+2 by omega] at b
  exact ⟨_,17,fun _ => Path.of_run rfl,b.gap.gap⟩

theorem Exit.relay_four {p} (a : Core p) : Exit (z::t::z::f::p) 1 :=
  ⟨_,17,fun _ => Path.of_run rfl,a.now.fuse.gap.gap⟩

theorem Exit.relay_inc {p q h c} (y : Sweep p q c) (a : Exit q h) :
    Exit (z::t::f::p) (3*((h+1)/2)) := by
  obtain ⟨v,i,s,g⟩ := a
  have l (r) : Path 7 (back (z::t::f::p) r) (Y p (f::f::t::f::d::r)) := Path.of_run rfl
  have m (r) : Path 9 (A q (f::f::t::f::d::r)) (back q (f::f::d::r)) := Path.of_run rfl
  exact ⟨t::gap v,7+(c+(9+(i+3))),fun r => (l r).trans ((y _).trans
    ((m r).trans ((s _).trans (Path.of_run rfl)))),g.gap.tr 0⟩

theorem Exit.relay_peek {p} (a : Core p) : Exit (z::t::f::z::t::p) 0 := by
  have y : Sweep (z::t::p) (t::f::p) 3 := fun _ => Path.of_run rfl
  exact Exit.relay_inc y (Exit.stop a).three

/-- The second mode handles consecutive trit overflows, with no bound on
    their number. An isolated t (= symbol 3) may instead use a relay. -/
theorem Turn.relay {p h} (a : Exit p h) : Turn (t::gap p) ((h+1)/2+1) := by
  obtain ⟨q,c,s,g⟩ := a
  have i (r) : Path 7 (X (t::gap p) (t::r)) (back p (f::t::r)) := Path.of_run rfl
  exact ⟨_,7+(c+2),fun r => (i r).trans ((s _).trans (Path.of_run rfl)),g.fuse⟩

theorem Turn.relay_pair {p h} (a : Turn p h) : Turn (t::z::z::p) ((3*h+2+1)/2+1) := by
  have b := a.defer.tr 1
  change Credit (f::u::p) (3*(h+1)-1) at b
  rw [show 3*(h+1)-1 = 3*h+2 by omega] at b
  exact ⟨_,8,fun _ => Path.of_run rfl,b.fuse⟩

theorem Turn.relay_four {p} (a : Core p) : Turn (t::z::f::p) 2 :=
  ⟨_,8,fun _ => Path.of_run rfl,a.now.fuse.fuse⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- Demand imposed by (42)^m 2 (42)^n before the closing echo. -/
def lastNeed (m n : Nat) := demand m + 2^m*(demand n/3)
def lastTime (m n : Nat) := toll m + 1 + toll n + demand n + demand n/3 +
  7*(demand m*(demand n/3)) + 7

theorem lastBlocks (m n : Nat) (dn : demand n % 3 = 0) {v p c}
    (a : Adds (lastNeed m n) v p c) :
    Path (lastTime m n+c) (A v (pairs m (d::pairs n echo)))
      (entry (gaps n (t::gaps m p))) := by
  obtain ⟨w,i,j,g,h,e⟩ := a.split
  have b := trit_add (demand n) 0 (by decide) (adds_gaps m (demand n/3) h)
  rw [Nat.add_zero,dn] at b
  have s : Path 1 (A (gaps m w) (d::pairs n echo)) (A (t::gaps m w) (pairs n echo)) :=
    .go rfl .refl
  have z₀ := (((batch_path m g _).trans s).trans (batch_path n b echo)).trans (echo_path _)
  exact z₀.retime (by unfold lastTime; omega)

def funds3 (k : Nat) := lastNeed (4*k+2) (6*k+4) / 3
def funds5 (k : Nat) := (4*lastNeed (4*k+2) (6*k+6)+1) / 3

theorem digit3 (k) : demand (6*k+4)%3 = 0 ∧ lastNeed (4*k+2) (6*k+4)%3 = 2 := by
  have m : 2^(4*k+2)%3 = 1 := by rw [Nat.pow_add]; have := four_pow k; omega
  have n := demand_pow (6*k+4)
  rw [Nat.pow_add] at n
  have u₀ : demand (6*k+4)/3%3 = 2 := by have := six_pow k; omega
  constructor
  · have := six_pow k; omega
  · unfold lastNeed
    rw [Nat.add_mod,Nat.mul_mod,m,u₀]
    have := demand_pow (4*k+2); omega

theorem digit5 (k) : demand (6*k+6)%3 = 0 ∧ lastNeed (4*k+2) (6*k+6)%3 = 0 := by
  have m : 2^(4*k+2)%3 = 1 := by rw [Nat.pow_add]; have := four_pow k; omega
  have n := demand_pow (6*k+6)
  rw [Nat.pow_add] at n
  have u₀ : demand (6*k+6)/3%3 = 0 := by have := six_pow k; omega
  constructor
  · have := six_pow k; omega
  · unfold lastNeed
    rw [Nat.add_mod,Nat.mul_mod,m,u₀]
    have := demand_pow (4*k+2); omega

/-- The first higher-register gate, with an explicit allowance for virtual walls. -/
theorem paid3 (k) {p h} (a : Exit p h) (e : h ≤ funds3 k) :
    ∃ q, Core q ∧ Pos (hole3 k p) (E4 k q) := by
  obtain ⟨v,i,s,g⟩ := a
  obtain ⟨q,c,b,hq⟩ := g.pay _ e
  have y := trit_add (lastNeed (4*k+2) (6*k+4)) 0 (by decide) b
  simp only [Nat.add_zero,(digit3 k).2] at y
  have l := lastBlocks _ _ (digit3 k).1 y
  have z₀ := (s (d::pairs (4*k+2) (d::pairs (6*k+4) echo))).trans (.go rfl l)
  exact ⟨q,hq,z₀.strict (by omega)⟩

/-- The leading borrowed W restores exactly the extra two separators needed
    at the next six-phase origin. -/
theorem paid5 (k) {p h} (a : Exit p h) (e : h ≤ funds5 k) :
    ∃ q, Core q ∧ Pos (hole5 k (gap p)) (E0 (k+1) q) := by
  let m := 4*k+2
  let n := 6*k+6
  let b := lastNeed m n
  obtain ⟨v,i,s,g⟩ := a
  obtain ⟨q,c,x,hq⟩ := g.pay _ e
  have a₀ := trit_add (4*b) 1 (by decide) x
  have modb : b%3 = 0 := (digit5 k).2
  rw [show (4*b+1)%3=1 by omega,show 4*b=2*(2*b) by omega] at a₀
  have y := gap_add b (gap_add (2*b) a₀)
  have l := lastBlocks m n (digit5 k).1 y
  let r := pairs m (d::pairs n echo)
  have w : Path 9 (A v (d::f::d::f::f::r)) (A (gap (gap (f::v))) r) := Path.of_run rfl
  have z₀ := (back_borrow p r).trans ((s _).trans (w.trans l))
  unfold E0 two
  rw [Nat.mul_succ,Nat.mul_succ,show 4*k+4=m+1+1 by unfold m; omega]
  have w₀ : gaps m (gap (gap (f::q))) = gaps (m+1+1) (f::q) := by
    rw [gaps_comm,gaps_comm]; rfl
  change Path _ _ (entry (gaps n (t::gaps m (gap (gap (f::q)))))) at z₀
  rw [w₀] at z₀
  exact ⟨q,hq,z₀.strict (by omega)⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- Check a finite near-head code, independent of the bank behind that code.
    false is the 22 entry, true is the auxiliary 3 entry. -/
def quote : Bool → W → Option Nat
  | false,[f] => some 0
  | false,[z,f] => some 0
  | false,[z,t,z,f] => some 1
  | false,[z,t,f,z,t] => some 0
  | false,t::p => (quote false p).map (fun h => 3*h)
  | false,z::d::p => (quote false p).map (fun h => h/2)
  | false,z::z::p => (quote true p).map (fun h => (3*h+2)/2)
  | false,z::t::z::d::p => (quote false p).map (fun h => ((h+1)/2+1)/2)
  | false,z::t::z::z::p => (quote true p).map (fun h => ((3*h+2+1)/2+1)/2)
  | true,[f] => some 1
  | true,[t,z,f] => some 2
  | true,z::p => (quote true p).map (fun h => 3*h+2)
  | true,d::p => quote false p
  | true,t::z::d::p => (quote false p).map (fun h => (h+1)/2+1)
  | true,t::z::z::p => (quote true p).map (fun h => (3*h+2+1)/2+1)
  | _,_ => none

def Spec : Bool → W → Nat → Prop | false => Exit | true => Turn

theorem map_some {i : Option Nat} {f : Nat → Nat} {a}
    (e : i.map f = some a) : ∃ b, i = some b ∧ a = f b := by
  cases i with
  | none => contradiction
  | some v => cases e; exact ⟨_,rfl,rfl⟩

theorem quote_ok (b : Bool) (p : W) {i} (e : quote b p = some i) {q} (hq : Core q) :
    Spec b (p ++ q) i := by
  fun_induction quote b p generalizing i with
  | case1 => cases e; exact Exit.stop hq
  | case2 => cases e; exact Exit.double hq
  | case3 => cases e; exact Exit.relay_four hq
  | case4 => cases e; exact Exit.relay_peek hq
  | case5 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Exit.three (ih g)
  | case6 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Exit.sep (ih g)
  | case7 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Exit.zeros (ih g)
  | case8 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Exit.relay (ih g)
  | case9 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Exit.relay_pair (ih g)
  | case10 => cases e; exact Turn.four hq
  | case11 => cases e; exact Turn.relay_four hq
  | case12 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Turn.zero (ih g)
  | case13 p ih => exact Exit.turn (ih e)
  | case14 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Turn.relay (ih g)
  | case15 p ih => obtain ⟨j,g,rfl⟩ := map_some e; exact Turn.relay_pair (ih g)
  | case16 => contradiction

def Covers (p : W) (n : Nat) :=
  ∃ w q h, p = w ++ q ∧ Core q ∧ quote false w = some h ∧ h ≤ n

theorem quote3 (k) {p} (a : Covers p (funds3 k)) :
    ∃ q, Core q ∧ Pos (hole3 k p) (E4 k q) := by
  obtain ⟨w,q,h,rfl,g,e,l⟩ := a
  exact paid3 k (quote_ok _ _ e g) l

theorem quote5 (k) {p} (a : Covers p (funds5 k)) :
    ∃ q, Core q ∧ Pos (hole5 k (gap p)) (E0 (k+1) q) := by
  obtain ⟨w,q,h,rfl,g,e,l⟩ := a
  exact paid5 k (quote_ok _ _ e g) l

end Seven.Counter

namespace Seven.Counter
open S Mode

theorem funds3_eq (k : Nat) : 9*(funds3 k+1) = 2^(10*k+6) + 2^(4*k+3) := by
  let m := 4*k+2
  let n := 6*k+4
  have hm := demand_pow m
  have hn := demand_pow n
  have hn' : 3*(demand n/3)+1 = 2^n := by have : demand n%3=0 := (digit3 k).1; omega
  have z₀ := congrArg (fun a => 2^m*a) hn'
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at z₀
  have e : lastNeed m n%3 = 2 := (digit3 k).2
  change 9*(lastNeed m n / 3+1) = _
  rw [show 10*k+6=m+n by unfold m n; omega,Nat.pow_add,
      show 4*k+3=m+1 by unfold m; omega,Nat.pow_succ 2 m]
  unfold lastNeed at *; omega

theorem funds5_eq (k : Nat) : 9*(funds5 k+1)+3 = 2^(10*k+10) + 2^(4*k+5) := by
  let m := 4*k+2
  let n := 6*k+6
  have hm := demand_pow m
  have hn := demand_pow n
  have hn' : 3*(demand n/3)+1 = 2^n := by have : demand n%3=0 := (digit5 k).1; omega
  have z₀ := congrArg (fun a => 2^m*a) hn'
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at z₀
  have e : lastNeed m n%3 = 0 := (digit5 k).2
  have b : 3*((4*lastNeed m n+1)/3)=4*lastNeed m n := by
    have w := Nat.mod_add_div (lastNeed m n) 3
    rw [e,Nat.zero_add] at w
    rw [← w]; omega
  change 9*((4*lastNeed m n+1) / 3+1)+3 = _
  rw [show 10*k+10=m+n+2 by unfold m n; omega,Nat.pow_add,Nat.pow_add 2 m n,
      show 4*k+5=m+3 by unfold m; omega,Nat.pow_add 2 m 3]
  unfold lastNeed at *; omega

theorem funds3_low (k) : 2^(10*k+2) ≤ funds3 k+1 := by
  have e := funds3_eq k
  rw [show 10*k+6=10*k+2+4 by omega,Nat.pow_add 2 (10*k+2) 4] at e
  have w := Nat.le_add_right (2^(10*k+2)*16) (2^(4*k+3))
  change 9*(funds3 k+1) = 2^(10*k+2)*16 + _ at e
  rw [← e] at w
  omega

theorem funds5_low (k) : 2^(10*k+6) ≤ funds5 k+1 := by
  have e := funds5_eq k
  rw [show 10*k+10=10*k+6+4 by omega,Nat.pow_add 2 (10*k+6) 4] at e
  have w := Nat.le_add_right (2^(10*k+6)*16) (2^(4*k+5))
  change 9*(funds5 k+1)+3 = 2^(10*k+6)*16 + _ at e
  rw [← e] at w
  omega

/-- Layers are nearest first; the stored count is the number of extra gaps.
    Only one gap *after* each nonterminal trit is required. -/
abbrev Cells := List (Fin 3 × Nat)
def spaced : Cells → W → W
  | [],p => p
  | (i,n)::l,p => trit i.val::gap (gaps n (spaced l p))

def Marked : Cells → Prop
  | [] => False
  | (i,_)::l => i.val = 1 ∨ Marked l

theorem gaps_core (n) {p} (a : Core p) : Core (gaps n p) := by
  induction n with
  | zero => exact a
  | succ n ih => exact .sep ih

theorem spaced_core (l) {p} (a : Core p) : Core (spaced l p) := by
  induction l with
  | nil => exact a
  | cons x l ih => exact .push x.1 (.sep (gaps_core x.2 ih))

theorem Exit.many (n) {p h} (a : Exit p h) : ∃ j, Exit (gaps n p) j ∧ j ≤ h := by
  induction n with
  | zero => exact ⟨h,a,Nat.le_refl _⟩
  | succ n ih => obtain ⟨i,g,e⟩ := ih; exact ⟨_,g.sep,by omega⟩

/-- Exponential supply bound, independent of the digit pattern and of all
    extra spacing. A single post-sweep 4 suffices in these layers. -/
theorem spaced_exit (l) {p} (hp : Core p) (g : Marked l) :
    ∃ h, Exit (spaced l p) h ∧ 2*(h+1) ≤ 2^l.length := by
  induction l with
  | nil => exact False.elim g
  | cons x l ih =>
    rcases x with ⟨⟨i,hi⟩,n⟩
    rw [List.length_cons,Nat.pow_succ]
    change i=1 ∨ Marked l at g
    match i with
    | 0 =>
      obtain ⟨h,a,e⟩ := ih (g.resolve_left (by decide))
      obtain ⟨j,b,x⟩ := a.many n
      exact ⟨_,b.sep.three,by omega⟩
    | 1 =>
      have one : 0 < 2^l.length := Nat.pow_pos (by decide)
      exact ⟨_,Exit.stop (.sep (gaps_core n (spaced_core l hp))),by omega⟩
    | 2 =>
      obtain ⟨h,a,e⟩ := ih (g.resolve_left (by decide))
      obtain ⟨j,b,x⟩ := a.many n
      exact ⟨_,b.borrow,by omega⟩
    | _+3 => omega

theorem spaced3 (k l) {p} (hp : Core p) (g : Marked l) (d₀ : l.length ≤ 10*k+3) :
    ∃ q, Core q ∧ Pos (hole3 k (spaced l p)) (E4 k q) := by
  obtain ⟨h,a,e⟩ := spaced_exit l hp g
  have b := Nat.pow_le_pow_right (n:=2) (by decide) d₀
  rw [Nat.pow_succ 2 (10*k+2)] at b
  exact paid3 k a (by have := funds3_low k; omega)

theorem spaced5 (k l) {p} (hp : Core p) (g : Marked l) (d₀ : l.length ≤ 10*k+7) :
    ∃ q, Core q ∧ Pos (hole5 k (gap (spaced l p))) (E0 (k+1) q) := by
  obtain ⟨h,a,e⟩ := spaced_exit l hp g
  have b := Nat.pow_le_pow_right (n:=2) (by decide) d₀
  rw [Nat.pow_succ 2 (10*k+6)] at b
  exact paid5 k a (by have := funds5_low k; omega)

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- A terminal path which never re-exposes the right edge. -/
inductive Trap : C → Prop where
  | stop {x} : step x = none → x.r ≠ [] → Trap x
  | go {x y} : step x = some y → x.r ≠ [] → Trap y → Trap x

theorem Trap.busy {x} (a : Trap x) : x.r ≠ [] := by cases a <;> assumption

theorem Trap.terminal {x} (a : Trap x) : ∃ i y, Path i x y ∧ step y = none := by
  induction a with
  | stop e _ => exact ⟨_,_,.refl,e⟩
  | go r _ _ ih => obtain ⟨_,_,g,h⟩ := ih; exact ⟨_,_,.go r g,h⟩

theorem Trap.after {x y} (a : Trap x) (p : Pos x y) : Trap y := by
  induction p with
  | one e => cases a with
    | stop g _ => rw [g] at e; contradiction
    | go g _ b => rw [g] at e; cases e; exact b
  | more e _ ih => cases a with
    | stop g _ => rw [g] at e; contradiction
    | go g _ b => rw [g] at e; cases e; exact ih b

theorem trap_gap (p r) (a : Trap (back p (f::d::r))) : Trap (back (gap p) r) := by
  iterate 6 refine Trap.go rfl (by intro h; contradiction) ?_
  exact a

theorem trap_borrow (p r) (a : Trap (back p (d::f::d::f::f::r))) :
    Trap (back (z::gap p) (f::d::r)) := by
  iterate 21 refine Trap.go rfl (by intro h; contradiction) ?_
  exact a

theorem trap_gaps (m) {p} (a : ∀ r, Trap (back p r)) : ∀ r, Trap (back (gaps m p) r) := by
  induction m with
  | zero => exact a
  | succ m ih => exact fun r => trap_gap _ r (ih _)

/-- A separated channel, with a reserved W on each side of each digit.
    Adjacent cells do not share their reserved separators. -/
def tube : Cells → W → W
  | [],p => p
  | (i,n)::l,p => gap (trit i.val::gap (gaps n (tube l p)))

theorem tube_core (l) {p} (a : Core p) : Core (tube l p) := by
  induction l with
  | nil => exact a
  | cons x _ ih => exact .sep (.push x.1 (.sep (gaps_core x.2 ih)))

theorem Exit.many_zero (n) {p} (a : Exit p 0) : Exit (gaps n p) 0 := by
  induction n with
  | zero => exact a
  | succ _ ih => exact ih.sep

theorem tube_live (l) {p} (a : Core p) (g : Marked l) : Exit (tube l p) 0 := by
  induction l with
  | nil => exact False.elim g
  | cons x l ih =>
    rcases x with ⟨⟨i,hi⟩,n⟩
    change i=1 ∨ Marked l at g
    match i with
    | 0 => exact ((ih (g.resolve_left (by decide))).many_zero n).sep.three.sep
    | 1 => exact (Exit.stop (.sep (gaps_core n (tube_core l a)))).sep
    | 2 => exact ((ih (g.resolve_left (by decide))).many_zero n).borrow.sep
    | _+3 => omega

theorem tube_dead (l) (g : ¬Marked l) : ∀ r, Trap (back (tube l [u]) r) := by
  induction l with
  | nil => exact fun _ => .stop rfl (by intro h; contradiction)
  | cons x l ih =>
    rcases x with ⟨⟨i,hi⟩,n⟩
    change ¬(i=1 ∨ Marked l) at g
    have a := trap_gaps n (ih (fun h => g (.inr h)))
    intro r
    match i with
    | 0 => exact trap_gap _ _ (.go rfl (by intro h; contradiction) (trap_gap _ _ (a _)))
    | 1 => exact False.elim (g (.inl rfl))
    | 2 => exact trap_gap _ _ (trap_borrow _ _ (a _))
    | _+3 => omega

theorem marked_or_not (l) : Marked l ∨ ¬Marked l := by
  induction l with
  | nil => exact .inr (fun h => h)
  | cons x l ih =>
    rw [Marked]
    cases ih with
    | inl h => exact .inl (.inr h)
    | inr h => by_cases g : x.1.val = 1 <;> simp [g,h]

/-- Exact return decision on every rooted padded input to the phase-3 gate.
    The complementary case is a witnessed terminal, not merely no proof. -/
theorem tube3_iff (k l) :
    (∃ q, Core q ∧ Pos (hole3 k (tube l [u])) (E4 k q)) ↔ Marked l := by
  constructor
  · rintro ⟨q,_,a⟩
    rcases marked_or_not l with g|g
    · exact g
    · exact False.elim (((tube_dead l g _).after a).busy rfl)
  · intro h; exact paid3 k (tube_live l .root h) (Nat.zero_le _)

theorem tube5_dead (k l) (g : ¬Marked l) : Trap (hole5 k (gap (tube l [u]))) :=
  trap_borrow _ _ (tube_dead l g _)

theorem tube5_iff (k l) :
    (∃ q, Core q ∧ Pos (hole5 k (gap (tube l [u]))) (E0 (k+1) q)) ↔ Marked l := by
  constructor
  · rintro ⟨q,_,a⟩
    rcases marked_or_not l with g|g
    · exact g
    · exact False.elim (((tube5_dead k l g).after a).busy rfl)
  · intro h; exact paid5 k (tube_live l .root h) (Nat.zero_le _)

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- A finite product with fixed spacer counts and every trit choice. -/
def lane (i : Fin 3) (n : Nat) (a : List Cells) := a.map (fun l => (i,n)::l)
def rack : List Nat → List Cells
  | [] => [[]]
  | n::ns => let a := rack ns; lane 0 n a ++ (lane 1 n a ++ lane 2 n a)

def misses : Cells → Bool
  | [] => true
  | (i,_)::l => if i.val = 1 then false else misses l

theorem misses_spec (l) : misses l = true ↔ ¬Marked l := by
  induction l with
  | nil => simp [Marked,misses]
  | cons x l ih => rcases x with ⟨i,n⟩; by_cases g : i.val=1 <;> simp [misses,Marked,g,ih]

theorem lane_nodup (i n) {a} (h : List.Nodup a) : List.Nodup (lane i n a) := by
  induction a with
  | nil => exact List.nodup_nil
  | cons l a ih =>
    rw [List.nodup_cons] at h
    rw [lane,List.map_cons,List.nodup_cons]
    constructor
    · intro g; obtain ⟨v,hv,e⟩ := List.mem_map.mp g
      cases e; exact h.1 hv
    · exact ih h.2

theorem lane_disjoint (i j : Fin 3) (h : i ≠ j) (n a) {x y} (u₀ : x ∈ lane i n a)
    (v₀ : y ∈ lane j n a) : x ≠ y := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u₀
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp v₀
  intro e; cases e; exact h rfl

theorem rack_nodup (ns) : (rack ns).Nodup := by
  induction ns with
  | nil => simp [rack]
  | cons n ns ih =>
    rw [rack]
    refine List.nodup_append.mpr ⟨lane_nodup _ _ ih,?_,?_⟩
    · exact List.nodup_append.mpr ⟨lane_nodup _ _ ih,lane_nodup _ _ ih,
       fun _ g _ e => lane_disjoint 1 2 (by decide) n _ g e⟩
    · intro x hx y hy
      rcases List.mem_append.mp hy with a|a
      · exact lane_disjoint 0 1 (by decide) n _ hx a
      · exact lane_disjoint 0 2 (by decide) n _ hx a

theorem rack_spec (ns l) : l ∈ rack ns ↔ l.map Prod.snd = ns := by
  induction ns generalizing l with
  | nil => simp [rack]
  | cons n ns ih =>
    cases l with
    | nil => simp [rack,lane]
    | cons x l =>
      rcases x with ⟨⟨i,hi⟩,m⟩
      match i with
      | 0 | 1 | 2 => simp [rack,lane,List.mem_map,ih,Fin.ext_iff,eq_comm]; exact and_comm
      | _+3 => omega

theorem rack_counts (ns) : (rack ns).length = 3^ns.length ∧
    (rack ns).countP misses = 2^ns.length := by
  induction ns with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    have z₀ : (lane 0 n (rack ns)).countP misses = (rack ns).countP misses := by
      rw [lane,List.countP_map]; rfl
    have z₂ : (lane 2 n (rack ns)).countP misses = (rack ns).countP misses := by
      rw [lane,List.countP_map]; rfl
    have z₁ : (lane 1 n (rack ns)).countP misses = 0 := by
      rw [lane,List.countP_map]
      change (rack ns).countP (fun _ => false) = 0
      simp
    simp only [rack,List.length_append,List.length_cons,List.countP_append,z₀,z₁,z₂,Nat.pow_succ]
    simp only [lane,List.length_map]
    omega

end Seven.Counter

namespace Seven.Counter
open S Mode

/- Mass arithmetic. An implicit denominator U/M denotes the register demand;
   no division or rational library is needed to execute the calculation. A
   trit of value i contributes i times the scale of the bank beyond it. -/
def scale : W → Nat
  | [] => 1
  | z::d::p => 2*scale p
  | _::p => scale p

def mass : W → Nat
  | [] => 0
  | z::d::p => mass p
  | z::p => 3*mass p + 2*scale p
  | t::p => 3*mass p
  | f::p => 3*mass p + scale p
  | _ => 0

theorem trit_mass {p} (g : Core p) (i : Fin 3) :
    scale (trit i.val::p) = scale p ∧
    mass (trit i.val::p) = 3*mass p+i.val*scale p := by
  have hn := g.notTwo
  rcases i with ⟨i,hi⟩
  match i with
  | 0 => simp [scale,mass,trit]
  | 1 => simp [scale,mass,trit]
  | 2 =>
    cases p with
    | nil => exact ⟨rfl,rfl⟩
    | cons s p => cases s <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (hn rfl)
  | _+3 => omega

theorem seed_mass (k n) (h : n ≤ k) :
    scale (seed k n).1 = 1 ∧ mass (seed k n).1 = n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n; exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n =>
      have a := ih ((n+1)/3) (by omega)
      have b := trit_mass (seed_core k ((n+1)/3)) ⟨(n+1)%3,by omega⟩
      change scale (trit _::_) = _ ∧ mass (trit _::_) = _
      exact ⟨b.1.trans a.1,by rw [b.2,a.1,a.2,Nat.mul_one]; dsimp; omega⟩

theorem mass_payment {p} (g : Core p) (n) : ∃ q c,
    Core q ∧ Adds n p q c ∧ scale q = scale p ∧ mass q = mass p + n*scale p := by
  induction g generalizing n with
  | root =>
    have h := seed_mass n n (Nat.le_refl _)
    exact ⟨_,_,seed_core n n,seed_ok n n (Nat.le_refl _),h.1,by
      change mass _ = 0+n*1; rw [h.2,Nat.mul_one,Nat.zero_add]⟩
  | @sep p hp ih =>
    obtain ⟨q,c,hq,a,e,v⟩ := ih (2*n)
    refine ⟨_,_,.sep hq,gap_add n a,congrArg (2*·) e,?_⟩
    change mass q = mass p + n*(2*scale p)
    rw [v,Nat.mul_assoc,Nat.mul_left_comm]
  | @push p i hp ih =>
    obtain ⟨q,c,hq,a,e,v⟩ := ih ((n+i.val)/3)
    let j : Fin 3 := ⟨(n+i.val)%3,by omega⟩
    have l := trit_mass hp i
    have r := trit_mass hq j
    refine ⟨_,_,.push j hq,trit_add _ _ i.isLt a,r.1.trans (e.trans l.1.symm),?_⟩
    rw [r.2,l.2,l.1,e,v,Nat.mul_add,← Nat.mul_assoc 3]
    have d₀ : j.val+3*((n+i.val)/3)=n+i.val := Nat.mod_add_div _ _
    have b := congrArg (fun x => x*scale p) d₀
    rw [Nat.add_mul,Nat.add_mul] at b
    omega

theorem mass_sweep {p} (g : Core p) : ∃ q c,
    Core q ∧ Sweep p q c ∧ scale q = scale p ∧ mass q = mass p + scale p := by
  obtain ⟨q,c,hq,a,e,v⟩ := mass_payment g 1
  rw [Nat.one_mul] at v
  exact ⟨q,c,hq,one_sweep a,e,v⟩

/-- Regular marker scans. a,b are the positive and negative corrections;
    each unit of depth multiplies the remaining corrections by three. -/
inductive Clear : W → Nat → Nat → Prop where
  | stop {p} : Core p → Clear (f::p) 0 0
  | sep {p a b} : Clear p a b → Clear (gap p) a b
  | three {p a b} : Clear p a b → Clear (t::p) (3*a+4*scale p) (3*b)
  | borrow {p a b} : Clear p a b → Clear (gap (z::gap p)) (3*a) (3*b+4*scale p)

theorem Clear.core {p a b} (h : Clear p a b) : Core p := by
  induction h with
  | stop g => exact .push 1 g
  | sep _ ih => exact .sep ih
  | three _ ih => exact .push 0 ih
  | borrow _ ih => exact .sep (.push 2 (.sep ih))

theorem Clear.mass_exit {p a b} (h : Clear p a b) :
    ∃ q c, Core q ∧ (∀ r, Path c (back p r) (A q r)) ∧
      scale q = 2*scale p ∧ mass q + b = mass p + 2*scale p + a := by
  induction h with
  | @stop p hp =>
    obtain ⟨q,c,hq,s,e,v⟩ := mass_sweep hp
    refine ⟨t::gap q,3+(c+3),.push 0 (.sep hq),
      fun r => (back_stop p _).trans ((s _).trans (Path.of_run rfl)),congrArg (2*·) e,?_⟩
    change 3*mass q + 0 = 3*mass p + scale p + 2*scale p + 0
    omega
  | @sep p a b _ ih =>
    obtain ⟨q,c,hq,y,e,v⟩ := ih
    obtain ⟨w,i,hw,s,l,u₀⟩ := mass_sweep hq
    refine ⟨gap w,6+(c+(i+5)),.sep hw,fun r => (back_gap p r).trans
      ((y _).trans (pair_path s r)),congrArg (2*·) (l.trans e),?_⟩
    change mass w + b = mass p + 2*(2*scale p) + a; omega
  | @three p a b _ ih =>
    obtain ⟨q,c,hq,y,e,v⟩ := ih
    refine ⟨t::q,1+(c+1),.push 0 hq,fun r => (back_trit p r).trans
      ((y _).trans (.go rfl .refl)),e,?_⟩
    change 3*mass q + 3*b = 3*mass p + 2*scale p + (3*a+4*scale p); omega
  | @borrow p a b _ ih =>
    obtain ⟨q,c,hq,y,e,v⟩ := ih
    have i (r) : Path 27 (back (gap (z::gap p)) r) (back p (d::f::d::f::f::r)) :=
      (back_gap _ _).trans (back_borrow _ _)
    refine ⟨gap (gap (f::q)),27+(c+9),.sep (.sep (.push 1 hq)),fun r =>
      (i r).trans ((y _).trans (Path.of_run rfl)),?_,?_⟩
    · change 2*(2*scale q)=2*(2*(2*scale p)); omega
    · change 3*mass q+scale q+(3*b+4*scale p) =
        3*mass p+2*(2*scale p)+2*(2*(2*scale p))+3*a
      omega

/-- The short weighted update, with a path to an actual principal extremum.
    Corrections use the post-sweep digits, not the old bank. -/
theorem weighted_return {p v c a b} (s : Sweep p v c)
    (e : scale v = scale p) (z₀ : mass v = mass p + scale p) (h : Clear v a b) :
    ∃ q, Core q ∧ Pos (entry p) (entry q) ∧
      scale q = 4*scale p ∧ mass q + b = mass p + 5*scale p + a := by
  obtain ⟨q,i,hq,w,f₀,u₀⟩ := h.mass_exit
  obtain ⟨y,j,hy,t₀,k,r₀⟩ := mass_sweep hq
  have l := intro_path (.more s (.nil _))
  have r := ((l.trans (w _)).trans (pair_path t₀ echo)).trans (echo_path _)
  exact ⟨_,.sep hy,r.strict (by omega),by change 2*scale y=4*scale p; omega,
    by change mass y+b = _; omega⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- Weights of the trits, with infinitely many weight-one zero trits past
    the anchor. The extra cells minted by a carry preserve these weights. -/
def weight : W → Nat → Nat
  | z::d::p,j => weight p j
  | [_],_ => 1
  | _::p,0 => scale p
  | _::p,j+1 => weight p j
  | [],_ => 1

def afterScan : W → Nat → Nat
  | z::d::p,j => afterScan p j
  | z::p,0 => scale p
  | t::p,0 | f::p,0 => 2*scale p
  | f::p,j+1 => weight p j
  | t::p,j+1 | z::p,j+1 => afterScan p j
  | _,_ => 1

theorem weight_push {p} (a : Core p) (i : Fin 3) (j : Nat) :
    weight (trit i.val::p) j = if j=0 then scale p else weight p (j-1) := by
  have hn := a.notTwo
  rcases i with ⟨i,h⟩
  cases p with
  | nil => cases a
  | cons x p =>
    match i with
    | 0 | 1 => cases j <;> rfl
    | 2 => cases x <;> first | exact False.elim (hn rfl) | cases j <;> rfl
    | _+3 => omega

theorem weight_seed (k n) (h : n ≤ k) (j) : weight (seed k n).1 j = 1 := by
  induction k generalizing n j with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have e : (n+1)/3 ≤ k := by omega
      have g := weight_push (seed_core k ((n+1)/3)) ⟨(n+1)%3,by omega⟩ j
      refine g.trans ?_
      split
      · exact (seed_mass _ _ e).1
      · exact ih _ e _

theorem payment_weights {p} (a : Core p) (n) : ∃ q c, Core q ∧ Adds n p q c ∧
    scale q = scale p ∧ ∀ j, weight q j = weight p j := by
  induction a generalizing n with
  | root => exact ⟨_,_,seed_core n n,seed_ok n n (Nat.le_refl _),
      (seed_mass n n (Nat.le_refl _)).1,weight_seed n n (Nat.le_refl _)⟩
  | @sep p hp ih =>
    obtain ⟨q,c,hq,b,e,g⟩ := ih (2*n)
    exact ⟨_,_,.sep hq,gap_add n b,congrArg (2*·) e,g⟩
  | @push p i hp ih =>
    obtain ⟨q,c,hq,b,e,g⟩ := ih ((n+i.val)/3)
    let v : Fin 3 := ⟨(n+i.val)%3,by omega⟩
    refine ⟨_,_,.push v hq,trit_add _ _ i.isLt b,(trit_mass hq v).1.trans
      (e.trans (trit_mass hp i).1.symm),?_⟩
    intro j; rw [weight_push hp i j,weight_push hq v j,e,g]

/-- Universality in the untouched suffix makes a sweep single-valued.
    Use an immediate stopping symbol as a time discriminator. -/
theorem Sweep.unique {p q y c i} (s : Sweep p q c) (a : Sweep p y i) : c=i ∧ q=y := by
  have l := s [u]
  have r := a [u]
  rcases Nat.lt_trichotomy c i with h|h|h
  · obtain ⟨w,e⟩ := (l.prefix_ready r h).1; contradiction
  · subst i; have e := l.eq.symm.trans r.eq; cases e; exact ⟨rfl,rfl⟩
  · obtain ⟨w,e⟩ := (r.prefix_ready l h).1; contradiction

theorem Sweep.weights {p q c} (s : Sweep p q c) (a : Core p) :
    ∀ i, weight q i = weight p i := by
  obtain ⟨_,_,_,r,_,g⟩ := payment_weights a 1
  rw [(s.unique (one_sweep r)).2]; exact g

theorem Clear.exit_weights {p a b} (h : Clear p a b) : ∃ q c,
    Core q ∧ (∀ r, Path c (back p r) (A q r)) ∧ scale q = 2*scale p ∧
    ∀ i, weight q i = afterScan p i := by
  induction h with
  | @stop p hp =>
    obtain ⟨q,c,hq,s,e,v⟩ := mass_sweep hp
    refine ⟨t::gap q,3+(c+3),.push 0 (.sep hq),
      fun r => (back_stop p _).trans ((s _).trans (Path.of_run rfl)),congrArg (2*·) e,?_⟩
    intro i; cases i with
    | zero => exact congrArg (2*·) e
    | succ j => exact s.weights hp j
  | @sep p a b _ ih =>
    obtain ⟨q,c,hq,y,e,v⟩ := ih
    obtain ⟨w,i,hw,s,l,u₀⟩ := mass_sweep hq
    exact ⟨gap w,6+(c+(i+5)),.sep hw,fun r => (back_gap p r).trans
      ((y _).trans (pair_path s r)),congrArg (2*·) (l.trans e),fun j => (s.weights hq j).trans (v j)⟩
  | @three p a b _ ih =>
    obtain ⟨q,c,hq,y,e,v⟩ := ih
    refine ⟨t::q,1+(c+1),.push 0 hq,fun r => (back_trit p r).trans
      ((y _).trans (.go rfl .refl)),e,?_⟩
    intro i; change weight (trit (0 : Fin 3).val::q) i = _
    rw [weight_push hq 0]; cases i with
    | zero => exact e
    | succ j => exact v j
  | @borrow p a b _ ih =>
    obtain ⟨q,c,hq,y,e,v⟩ := ih
    have i (r) : Path 27 (back (gap (z::gap p)) r) (back p (d::f::d::f::f::r)) :=
      (back_gap _ _).trans (back_borrow _ _)
    refine ⟨gap (gap (f::q)),27+(c+9),.sep (.sep (.push 1 hq)),fun r =>
      (i r).trans ((y _).trans (Path.of_run rfl)),?_,?_⟩
    · change 2*(2*scale q)=2*(2*(2*scale p)); omega
    · intro j; change weight (trit (1 : Fin 3).val::q) j = _
      rw [weight_push hq 1]; cases j with
      | zero => exact e
      | succ i => exact v i

theorem weighted_full {p v c a b} (s : Sweep p v c) (hp : Core p) (h : Clear v a b) :
    ∃ q, Core q ∧ Pos (entry p) (entry q) ∧ scale q = 4*scale p ∧
    mass q + b = mass p + 5*scale p + a ∧ ∀ i, weight q i = afterScan v i := by
  obtain ⟨p₀,_,_,y,e,z₀⟩ := mass_sweep hp
  obtain ⟨_,rfl⟩ := s.unique y
  obtain ⟨q,i,hq,w,f₀,u₀⟩ := h.mass_exit
  obtain ⟨v₁,j,_,g,_,r₁⟩ := h.exit_weights
  have a₀ : Sweep (u::d::v) q (3+1+i) := by
    intro r
    have x : Path 4 (Y (u::d::v) r) (back v r) := Path.of_run rfl
    exact x.trans (w r)
  have b₀ : Sweep (u::d::v) v₁ (4+j) := by
    intro r
    have x : Path 4 (Y (u::d::v) r) (back v r) := Path.of_run rfl
    exact x.trans (g r)
  obtain ⟨_,rfl⟩ := a₀.unique b₀
  obtain ⟨y₁,l,hy,t₀,k,r₀⟩ := mass_sweep hq
  have r := (((intro_path (.more s (.nil _))).trans (w _)).trans
    (pair_path t₀ echo)).trans (echo_path _)
  exact ⟨_,.sep hy,r.strict (by omega),by change 2*scale y₁=4*scale p; omega,
    by change mass y₁+b = _; omega,fun i => (t₀.weights hq i).trans (r₁ i)⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- The ternary quotient left after peeling i low trits (all gaps dropped). -/
def quotU : W → Nat → Nat
  | [],_ => 0
  | w,0 => mass w
  | z::d::p,j+1 => quotU p (j+1)
  | _::p,j+1 => quotU p j

def tritAt : W → Nat → Nat
  | [],_ => 0
  | z::d::p,j => tritAt p j
  | f::_,0 => 1
  | z::_,0 => 2
  | _::p,j+1 => tritAt p j
  | _,_ => 0

theorem quotU_zero (p) : quotU p 0 = mass p := by
  cases p <;> rfl

theorem scale_unit {p} (a : Core p) : scale p%3 = 1 ∨ scale p%3 = 2 := by
  induction a with
  | root => exact .inl rfl
  | @sep p _ ih => change 2*scale p%3=1 ∨ 2*scale p%3=2; omega
  | push i hp ih => rw [(trit_mass hp i).1]; exact ih

theorem peel_mass {p} (a : Core p) (j) :
    quotU p j = 3*quotU p (j+1) + tritAt p j * weight p j ∧
    tritAt p j < 3 ∧ (weight p j%3 = 1 ∨ weight p j%3 = 2) := by
  induction a generalizing j with
  | root =>
    cases j with
    | zero => exact ⟨rfl,by decide,.inl rfl⟩
    | succ j => cases j <;> exact ⟨rfl,by simp [tritAt],.inl rfl⟩
  | @sep p hp ih => cases j with
    | zero => have h := ih 0; rw [quotU_zero] at h; exact h
    | succ j => exact ih (j+1)
  | @push p i hp ih =>
    have e := weight_push hp i j
    have hn := hp.notTwo
    rcases i with ⟨i,hi⟩
    cases p with
    | nil => cases hp
    | cons x p =>
      cases j with
      | zero =>
        have z₀ := trit_mass hp ⟨i,hi⟩
        rw [quotU_zero,z₀.2,e]
        have r := scale_unit hp
        rw [ite_eq_left rfl,← quotU_zero (x::p)]
        match i with
        | 0 | 1 => exact ⟨rfl,hi,r⟩
        | 2 => cases x <;> first | exact False.elim (hn rfl) | exact ⟨rfl,hi,r⟩
        | _+3 => omega
      | succ j =>
        rw [e,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
        match i with
        | 0 | 1 => exact ih j
        | 2 => cases x <;> first | exact False.elim (hn rfl) | exact ih j
        | _+3 => omega

theorem read_trit {p} (a : Core p) (j) :
    (quotU p j % 3)*(weight p j % 3) % 3 = tritAt p j := by
  obtain ⟨e,g,w⟩ := peel_mass a j
  rw [e,Nat.add_mod,Nat.mul_mod (tritAt _ _)]
  have h : 3*quotU p (j+1)%3 = 0 := by omega
  rw [h]; rcases w with l|l <;> rw [l] <;> omega

/-- Any common residue at height d yields the same d trits at the given
    weights. No statement about how many trits a future return will need. -/
theorem read_low {p q} (a : Core p) (b : Core q) (i d : Nat)
    (e : quotU p i % 3^d = quotU q i % 3^d)
    (w : ∀ j, i ≤ j → j < i+d → weight p j = weight q j) :
    ∀ j, i ≤ j → j < i+d → tritAt p j = tritAt q j := by
  induction d generalizing i with
  | zero => intro j h g; omega
  | succ d ih =>
    have c : quotU p i % 3 = quotU q i % 3 := by
      have r : 3 ∣ 3^(d+1) := ⟨3^d,by rw [Nat.pow_succ,Nat.mul_comm]⟩
      rw [← Nat.mod_mod_of_dvd (quotU p i) r,← Nat.mod_mod_of_dvd (quotU q i) r,e]
    have f₀ := w i (Nat.le_refl _) (by omega)
    have x : tritAt p i = tritAt q i := by rw [← read_trit a,← read_trit b,c,f₀]
    intro j u₀ v
    by_cases k : i=j
    · exact k ▸ x
    have eq : quotU p (i+1) % 3^d = quotU q (i+1) % 3^d := by
      have h₀ := Nat.mod_add_div (quotU p i) (3^(d+1))
      have h₁ := Nat.mod_add_div (quotU q i) (3^(d+1))
      have g₀ := (peel_mass a i).1
      have g₁ := (peel_mass b i).1
      rw [x,f₀] at g₀
      rw [e,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (3^d)] at h₀
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (3^d)] at h₁
      have y : quotU p (i+1)+3^d*(quotU q i/(3^d*3)) =
          quotU q (i+1)+3^d*(quotU p i/(3^d*3)) := by omega
      have g := congrArg (· % (3^d)) y
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g; exact g
    exact ih (i+1) eq (fun l s t₀ => w l (by omega) (by omega)) j (by omega) (by omega)

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- A leading 034 followed by arbitrarily many zero trits and a 3.
    The exposed digit becomes a stop after the carry. -/
theorem relay_family (n : Nat) {p} (a : Core p) :
    Exit (z::t::f::push z n (t::p)) 0 := by
  have g : Sweep (push z n (t::p)) (push t n (f::p)) (1+2*n) := by
    clear a
    induction n with
    | zero => exact fun _ => .go rfl .refl
    | succ n ih =>
      rw [show 1+2*(n+1)=1+2*n+2 by omega]; exact overflow ih
  have b : Exit (push t n (f::p)) 0 := by
    clear g
    induction n with
    | zero => exact Exit.stop a
    | succ n ih => exact ih.three
  exact Exit.relay_inc g b

theorem relay_turn {p} (a : Core p) : Turn (t::z::t::z::f::f::f::p) 2 := by
  have b : Core (f::f::p) := .push 1 (.push 1 a)
  exact ⟨_,14,fun _ => Path.of_run rfl,b.now.fuse.fuse.fuse⟩

theorem relay_108 {p} (a : Core p) : Exit (z::t::z::t::f::t::f::z::z::t::z::z::z::f::p) 108 := by
  have b : Turn (t::z::z::z::f::p) 10 := Turn.relay_pair (Turn.four a).zero
  have c := b.defer
  have l := (((((c.tr 1).tr 1).gap.gap.tr 0).gap).tr 0)
  exact ⟨_,77,fun _ => Path.of_run rfl,l⟩

/-- Two exact remote relay rules. These are local symbolic paths, not claims
    that every possible collision is one of these two. -/
theorem relay_125 {p} (a : Core p) : Exit (z::t::t::z::t::t::f::z::z::f::f::f::z::t::p) 0 := by
  have c : Core (t::gap (gap (f::t::gap (gap (gap (z::t::f::p)))))) := by
    repeat first | exact a | apply Core.sep | apply Core.push 0 | apply Core.push 1 | apply Core.push 2
  exact ⟨_,125,fun _ => Path.of_run rfl,c.now⟩

theorem relay_493 {p} (a : Core p) : Exit (z::t::t::z::t::t::z::t::z::f::t::z::z::z::f::p) 0 := by
  have c : Core (gaps 5 (f::gap (f::f::z::z::p))) := by
    apply gaps_core
    repeat first | exact a | apply Core.sep | apply Core.push 0 | apply Core.push 1 | apply Core.push 2
  refine ⟨_,493,fun r => ?_,c.now⟩
  have a₁ : Path 100 (back (z::t::t::z::t::t::z::t::z::f::t::z::z::z::f::p) r)
      (B (d::z::d::z::d::f::f::t::t::z::p) (f::f::f::d::t::f::d::r)) := Path.of_run rfl
  have a₂ : Path 100 (B (d::z::d::z::d::f::f::t::t::z::p) (f::f::f::d::t::f::d::r))
      (A (z::d::t::z::t::z::p) (d::f::d::f::f::f::f::f::d::f::d::r)) := Path.of_run rfl
  have a₃ : Path 100 (A (z::d::t::z::t::z::p) (d::f::d::f::f::f::f::f::d::f::d::r))
      (A (z::d::t::f::f::z::p) (d::f::f::f::f::f::f::f::f::f::d::r)) := Path.of_run rfl
  have a₄ : Path 100 (A (z::d::t::f::f::z::p) (d::f::f::f::f::f::f::f::f::f::d::r))
      (Y (z::d::z::z::d::f::z::f::z::p) (f::d::f::d::f::f::f::f::r)) := Path.of_run rfl
  have a₅ : Path 93 (Y (z::d::z::z::d::f::z::f::z::p) (f::d::f::d::f::f::f::f::r))
      (A (gaps 5 (f::gap (f::f::z::z::p))) r) := Path.of_run rfl
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))

end Seven.Counter

namespace Seven.Counter
open S Mode

/- The terminal certificate. A row is the W count then the following trit,
   nearest first. The high continuation is an arbitrary Core, not a fake
   infinite string of zeroes. The head reads none of it during the collision. -/

def exp2m : Nat → Nat → Nat → Nat
  | 0,n,m => 2^n%m
  | k+1,n,m => ((exp2m k (n/2) m)^2 * 2^(n%2)) % m

theorem exp2m_ok (k n m) : exp2m k n m = 2^n%m := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [exp2m,ih]
    have e : 2^n = (2^(n/2))^2 * 2^(n%2) := by
      rw [← Nat.pow_mul,← Nat.pow_add,show n/2*2+n%2=n by omega]
    rw [e,Nat.mul_mod,Nat.mul_mod ((2^(n/2))^2),← Nat.pow_mod]

def carryRows : Rows → Nat → Rows
  | [],_ => []
  | (g,x)::l,h =>
    let m := 3^(l.length+1)
    let v := (exp2m 40 g m*h+x)%m
    (g,v%3)::carryRows l (v/3)

theorem row_residue (g x d h : Nat) :
    let m := 3^(d+1)
    (exp2m 40 g m*h+x)%m = (2^g*h+x)%m := by
  dsimp only
  rw [exp2m_ok,Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod]

theorem row_period (l : Rows) (h : Nat) : carryRows l (h % 3^l.length) = carryRows l h := by
  cases l with
  | nil => rfl
  | cons y l =>
    rcases y with ⟨g,x⟩
    let m := 3^(l.length+1)
    let r := exp2m 40 g m
    have e : (r*(h%m)+x)%m = (r*h+x)%m := by
      rw [Nat.add_mod,Nat.mul_mod r,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
    simp only [carryRows,List.length_cons]
    rw [e]

theorem carryRows_ok (l h) (ok : validRows l = true) {p} (hp : Core p) :
    ∃ q c, Core q ∧ Adds h (openRows l 0 p) (openRows (carryRows l h) 0 q) c := by
  induction l generalizing h with
  | nil => obtain ⟨q,c,a,g,_,_⟩ := mass_payment hp h; exact ⟨q,c,a,g⟩
  | cons y l ih =>
    rcases y with ⟨g,x⟩
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨q,c,a,b⟩ := ih ((2^g*h+x)/3) ok.2
    have b₀ := adds_gaps g h (trit_add _ _ ok.1 b)
    simp only [carryRows,openRows,Nat.sub_zero]
    rw [row_residue g x l.length h,Nat.pow_succ 3 (List.length l),
        Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self,row_period]
    exact ⟨q,_,a,b₀⟩

/-- Before any long gap is traversed, check that a planned subtraction is
    funded. A zero trit uses one incoming and one outgoing gap. -/
def fuseCode : Rows := [(0,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2)]

def fuseTime : Rows → Nat → Option Nat
  | [],_ => none
  | (n,x)::l,i =>
    if n < i then none
    else if x=0 then (fuseTime l 0).map (fun k => 6*(n-i)+1+k)
    else if x=2 ∧ i<n then (fuseTime l 1).map (fun k => 6*(n-i)+21+k)
    else if i=0 ∧ (n,x)::l = fuseCode then some 0 else none

theorem scan_fuse (l i) {j} (e : fuseTime l i = some j) (p r) :
    ∃ v, Path j (back (openRows l i p) r) (back (openRows fuseCode 0 p) v) := by
  induction l generalizing i j r with
  | nil => contradiction
  | cons y l ih =>
    rcases y with ⟨n,x⟩
    rw [fuseTime] at e
    split at e
    · contradiction
    next ge =>
      split at e
      · next hx =>
        subst x
        obtain ⟨k,h,rfl⟩ := map_some e
        obtain ⟨v,g⟩ := ih 0 h (d::pairs (n-i) r)
        exact ⟨v,((back_gaps (n-i) _ r).trans (back_trit _ _)).trans g⟩
      · split at e
        · next hx =>
          obtain ⟨rfl,lt⟩ := hx
          obtain ⟨k,h,rfl⟩ := map_some e
          have w : openRows l 0 p = gap (openRows l 1 p) := by
            cases l with
            | nil => contradiction
            | cons x xs =>
              rcases x with ⟨a,b⟩
              cases a with
              | zero => rw [fuseTime] at h; contradiction
              | succ a => rfl
          rw [openRows,w]
          have x₀ := back_gaps (n-i) (z::gap (openRows l 1 p)) r
          have eP : pairs (n-i) r = f::d::pairs (n-i-1) r := by
            have he : n-i-1+1=n-i := by omega
            exact congrArg (fun t₀ => pairs t₀ r) he.symm
          rw [eP] at x₀
          obtain ⟨v,g⟩ := ih 1 h (d::f::d::f::f::pairs (n-i-1) r)
          exact ⟨v,(x₀.trans (back_borrow _ _)).trans g⟩
        · split at e
          · next h => cases e; rw [h.1,h.2]; exact ⟨_,.refl⟩
          · contradiction

def danger (p r : W) : Node := .b (u::u::p) (d::d::f::d::d::d::f::d::r)

theorem fuse_risk (p r) :
    Path 33 (back (openRows fuseCode 0 p) r) (eval (danger p r)) ∧
    risk (danger p r) ∧ Path 2 (eval (danger p r)) (eval (next (danger p r))) ∧
    step (eval (next (danger p r))) = none :=
  ⟨Path.of_run rfl,trivial,Path.of_run rfl,rfl⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- First 69 actual trits of P (W count, trit value), omitting the fixed
    E wrapper. The ordinal is from the finite computational certificate. -/
def cut162377096645 : Rows := [
  (162377096645,1),(108251397763,1),(24055866170,1),(12027933085,1),(668218508,1),(4009311050,1),
  (4009311021,2),(3019357702,2),(1955157834,2),(1347436488,2),(988120076,2),(673107217,0),
  (452404548,1),(312942153,0),(203920306,1),(134728677,2),(89254356,2),(59265103,1),
  (39793387,1),(26524446,0),(17676042,0),(11796019,2),(7862849,2),(5235109,1),
  (3492676,0),(2327797,1),(1550850,1),(1034110,2),(689859,2),(460125,1),
  (308670,0),(203546,0),(135238,1),(91876,2),(60592,0),(40688,2),
  (26578,1),(17902,1),(12379,2),(8103,1),(5176,2),(3530,0),
  (2364,1),(1626,1),(1019,1),(689,1),(510,1),(302,0),
  (254,0),(124,0),(88,1),(46,2),(50,1),(14,1),
  (26,1),(9,2),(17,2),(10,2),(6,0),(5,1),
  (0,1),(0,0),(0,1),(0,0),(0,1),(0,2),
  (0,1),(0,0),(0,1)]

def carried162377096645 : Rows := [
  (162377096645,0),(108251397763,2),(24055866170,0),(12027933085,2),(668218508,0),(4009311050,2),
  (4009311021,2),(3019357702,2),(1955157834,0),(1347436488,2),(988120076,0),(673107217,2),
  (452404548,2),(312942153,2),(203920306,2),(134728677,2),(89254356,0),(59265103,2),
  (39793387,2),(26524446,0),(17676042,0),(11796019,0),(7862849,0),(5235109,2),
  (3492676,0),(2327797,2),(1550850,2),(1034110,0),(689859,2),(460125,2),
  (308670,0),(203546,2),(135238,0),(91876,0),(60592,2),(40688,0),
  (26578,2),(17902,2),(12379,0),(8103,0),(5176,2),(3530,2),
  (2364,0),(1626,2),(1019,2),(689,2),(510,2),(302,0),
  (254,2),(124,0),(88,0),(46,2),(50,2),(14,2),
  (26,2),(9,0),(17,2),(10,2),(6,0),(5,0),
  (0,0),(0,2),(0,0),(0,0),(0,0),(0,0),
  (0,0),(0,2),(0,2)]

theorem cut_valid : validRows cut162377096645 = true := by decide +kernel

theorem cut_carry : carryRows cut162377096645 1 = carried162377096645 := by decide +kernel

theorem cut_fuse : fuseTime carried162377096645 0 = some 1948525160999 := by decide +kernel

def lastEntry (p : W) := entry (openRows cut162377096645 0 p)

/-- Unconditional for every possible high continuation. c is exactly the
    clock of the initial B-left sweep (which may extend the far root). -/
theorem terminal_cut {p} (hp : Core p) : ∃ q r c,
    Core q ∧ Sweep (openRows cut162377096645 0 p) (openRows carried162377096645 0 q) c ∧
    Path (c+1948525161071) (lastEntry p) (eval (danger q r)) ∧ risk (danger q r) ∧
    Path 2 (eval (danger q r)) (eval (next (danger q r))) ∧
    step (eval (next (danger q r))) = none := by
  obtain ⟨q,c,hq,a⟩ := carryRows_ok _ 1 cut_valid hp
  rw [cut_carry] at a
  obtain ⟨r,g⟩ := scan_fuse _ _ cut_fuse q (tape [.carry] echo)
  obtain ⟨b,h,y,t₀⟩ := fuse_risk q r
  have d₀ := ((intro_path a).trans g).trans b
  exact ⟨q,r,c,hq,one_sweep a,d₀.retime (m:=c+1948525161071) (by omega),h,y,t₀⟩

/-- The only premise here is the actual arrival at the recorded window;
    neither the far stem digits nor any further liveness premise is needed. -/
theorem terminal_from_reach {p t₀} (hp : Core p) (a : Path t₀ blank (lastEntry p)) :
    (∃ c y, run (t₀+(c+1948525161073)) blank = some y ∧ step y = none) ∧
    ¬IsNotHalt blank ∧ ∃ n, risk (orbit n) := by
  obtain ⟨q,r,c,_,_,b,_,g,h⟩ := terminal_cut hp
  have y := a.trans (b.trans g)
  have d₀ : ¬IsNotHalt blank := by
    intro u₀
    obtain ⟨v,s⟩ := u₀.2 _ (y.strict (by omega))
    rw [h] at s; contradiction
  refine ⟨⟨c,_,y.eq,h⟩,d₀,?_⟩
  apply Classical.byContradiction
  intro v
  exact d₀ (reduction.mpr (fun i hi => v ⟨i,hi⟩))

end Seven.Counter

namespace Seven.Counter
open S Mode Node

/-- Number of right-facing sources and number of newly opened right cells.
    The first count includes the blank transition, which is NOT an orbit step. -/
def face : C → Nat
  | ⟨ar,_,_⟩ | ⟨br,_,_⟩ => 1
  | _ => 0

def fresh (x : C) := if x.r.isEmpty then face x else 0

def tally (f : C → Nat) : Nat → C → Nat
  | 0,_ => 0
  | n+1,x => match step x with
    | some y => f x + tally f n y
    | none => 0

theorem Path.tally_add {n x y} (p : Path n x y) (f m) :
    tally f (n+m) x = tally f n x + tally f m y := by
  induction p with
  | refl => rw [Nat.zero_add,tally,Nat.zero_add]
  | go h _ ih => simp only [Nat.succ_add,tally,h]; omega

theorem balance_one {x y} (h : step x = some y) :
    y.r.length+face y+face x = x.r.length+1+fresh x := by
  rcases x with ⟨m,l,r⟩
  cases m with
  | ar | br => cases r with
    | nil => cases h; rfl
    | cons s r => cases s <;> cases h <;> rfl
  | al | bl => cases l with
    | nil => cases h; simp [face,fresh]
    | cons s l => cases s <;> cases h <;> simp [face,fresh]

theorem Path.balance {n x y} (p : Path n x y) :
    y.r.length+face y+2*tally face n x = x.r.length+face x+n+tally fresh n x := by
  induction p with
  | refl => simp [tally]
  | go h _ ih => have := balance_one h; simp only [tally,h]; omega

def snap : C → Node
  | ⟨ar,l,r⟩ => a l r
  | ⟨br,l,r⟩ => b l r
  | ⟨al,l,r⟩ => LA l r
  | ⟨bl,l,r⟩ => LB l r

theorem index_step {x y j} (s : step x = some y) (a₀ : orbit j = snap x) :
    orbit (j+face x) = snap y := by
  have f₀ := orbit_grammar j
  rw [a₀] at f₀
  rcases x with ⟨m,l,r⟩
  cases m with
  | ar | br =>
    change orbit (j+1) = _
    rw [orbit,a₀]
    cases r with
    | nil => cases s; rfl
    | cons v r => cases v with
      | z | u => exact False.elim f₀.2.2
      | d | t | f => cases s; rfl
  | al | bl =>
    change orbit j = _
    rw [a₀]
    cases l with
    | nil => cases s; first | rfl | exact False.elim f₀
    | cons v l => cases v <;> cases s <;> rfl

theorem Path.index {n x y j} (s : Path n x y) (a₀ : orbit j = snap x) :
    orbit (j+tally face n x) = snap y := by
  induction s generalizing j with
  | refl => exact a₀
  | go h _ ih => simp only [tally,h,←Nat.add_assoc]; exact ih (index_step h a₀)

theorem valid_prefix {j} (h : valid (orbit j)) : ∀ i < j, ¬risk (orbit i) := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    rw [orbit] at h
    have v : valid (orbit j) := by
      have g := orbit_grammar j
      generalize orbit j = x at g h ⊢
      cases x with
      | a | b => exact g.2.2
      | dead => exact False.elim h
      | ray => exact False.elim g
    intro i hi
    by_cases a₀ : i=j
    · subst i; exact (test _ v).mp h
    exact ih v i (by omega)

theorem first_risk {t₀ p r} (a₀ : Path t₀ blank (eval (danger p r))) :
    ∃ j, 2*j + r.length+10 = t₀+tally fresh t₀ blank ∧
      orbit j = danger p r ∧ risk (orbit j) ∧ (∀ i < j, ¬risk (orbit i)) := by
  have b₀ := a₀.balance
  change (r.length+8)+1+2*tally face t₀ blank = 0+1+t₀+tally fresh t₀ blank at b₀
  cases a₀ with
  | @go _ y _ n h s =>
    rw [boot] at h; cases h
    have b := s.index (j:=0) rfl
    rw [Nat.zero_add] at b
    change orbit _ = danger p r at b
    have v := orbit_grammar (tally face n (eval start))
    rw [b] at v
    refine ⟨_,?_,b,by rw [b]; exact trivial,valid_prefix ?_⟩
    · simp only [tally,boot] at b₀ ⊢
      change _ + 2*(1+_) = _ at b₀
      omega
    · rw [b]; exact v.2.2

end Seven.Counter

namespace Seven.Counter
open S Mode Node

def plug (x : C) (r : W) : C := ⟨x.m,x.l,x.r ++ r⟩

theorem right_inert {x y n} (h : ∀ r, Path (n+1) (plug x r) (plug y r)) : fresh x = 0 := by
  rcases x with ⟨m,l,q⟩
  cases q with
  | cons => rfl
  | nil =>
    cases m with
    | al | bl => rfl
    | ar =>
      have z₀ := ((h [u]).strict (by omega)).ready
      obtain ⟨b₀,e⟩ := z₀; contradiction
    | br =>
      have z₀ : Path (n+1) (B l [t,u]) (plug y [t,u]) := h [t,u]
      have ss : step (B l [t,u]) = some (A (f::l) [u]) := rfl
      cases z₀ with
      | go e w =>
        rw [ss] at e; cases e
        cases n with
        | zero =>
          have a₀ := w.eq
          rw [run] at a₀
          have a₁ := congrArg (fun c : C => c.r.length) (Option.some.inj a₀)
          simp [A,plug] at a₁
        | succ => obtain ⟨_,a₀⟩ := (w.strict (by omega)).ready; contradiction

theorem step_plug {x y} (e : step x = some y) (h : fresh x = 0) (v) :
    step (plug x v) = some (plug y v) := by
  rcases x with ⟨m,l,q⟩
  cases m with
  | ar | br => cases q with
    | nil => contradiction
    | cons s r => cases s <;> cases e <;> rfl
  | al | bl => cases l with
    | nil => cases e; rfl
    | cons s p => cases s <;> cases e <;> rfl

theorem context_tally {x y n} (h : ∀ r, Path n (plug x r) (plug y r)) (v) :
    tally fresh n (plug x v) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e := right_inert h
    have hv : fresh (plug x v)=0 := by
      rcases x with ⟨m,l,r⟩; cases r <;> cases v <;> first | rfl | exact e
    have hx := h []
    simp only [plug,List.append_nil] at hx
    obtain ⟨b₀,s⟩ := (hx.strict (by omega)).ready
    have w (r) : Path n (plug b₀ r) (plug y r) := by
      cases h r with
      | go z₀ a₀ => rw [step_plug s e] at z₀; cases z₀; exact a₀
    simp only [tally,step_plug s e,hv,ih w,Nat.zero_add]

theorem Sweep.inert {p q c} (s : Sweep p q c) (r) : tally fresh c (Y p r) = 0 :=
  context_tally (x:=Y p []) (y:=A q []) s r

theorem enter_fresh (p) : tally fresh 20 (entry p) = 4 := by
  let ll := u::t::f::u::d::f::p
  have w : Path 8 (entry p) (Y ll [d]) := Path.of_run rfl
  have a : tally fresh 12 (Y ll [d]) = 0 :=
    context_tally (x:=Y ll []) (y:=Y p [f,f,d,f,f,t]) (fun _ => Path.of_run rfl) [d]
  rw [show 20=8+12 by rfl,w.tally_add,a,Nat.add_zero]
  rfl

theorem intro_cells {p q c} (s : Sweep p q c) : tally fresh (39+c) (entry p) = 4 := by
  have g : tally fresh 19 (A q [f,f,d,f,f,t,d]) = 0 :=
    context_tally (x:=A q [f,f,d,f,f,t]) (y:=back q [f,d,d,f]) (fun _ => Path.of_run rfl) [d]
  rw [show 39+c = 20+(c+19) by omega,(enter p).tally_add,
      (s [f,f,d,f,f,t,d]).tally_add,s.inert,enter_fresh,g]

theorem pairs_len (k p) : (pairs k p).length = p.length+2*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pairs]; simp only [List.length_cons]; omega

theorem gaps_cells (k p r) : tally fresh (6*k) (back (gaps k p) r) = 0 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [show 6*(k+1)=6+6*k by omega,gaps,(back_gap _ _).tally_add,ih]; rfl

end Seven.Counter

namespace Seven.Counter
open S Mode

def spanRows : Rows → Nat
  | [] => 0
  | (n,_)::l => spanRows l+2*n+1

/-- Count right cells as well as steps: a funded borrow uses up 42 and
    deposits 24244, changing the right stack by three cells, not five. -/
theorem scan_extent (l i) {j} (e : fuseTime l i = some j) (p r) :
    ∃ v, Path j (back (openRows l i p) r) (back (openRows fuseCode 0 p) v) ∧
    tally fresh j (back (openRows l i p) r) = 0 ∧
    v.length+2*i+8 = r.length+spanRows l := by
  induction l generalizing i j r with
  | nil => contradiction
  | cons row l ih =>
    rcases row with ⟨n,x⟩
    rw [fuseTime] at e
    split at e
    · contradiction
    next ge =>
      split at e
      · next hx =>
        subst x
        obtain ⟨k,h,rfl⟩ := map_some e
        obtain ⟨v,g,a,b⟩ := ih 0 h (d::pairs (n-i) r)
        have w := back_gaps (n-i) (t::openRows l 0 p) r
        have s := back_trit (openRows l 0 p) (pairs (n-i) r)
        refine ⟨v,(w.trans s).trans g,?_,?_⟩
        · rw [openRows,trit,(w.trans s).tally_add,w.tally_add,gaps_cells,a]; rfl
        · rw [spanRows]; rw [List.length_cons,pairs_len] at b; omega
      · split at e
        · next hx =>
          obtain ⟨rfl,lt⟩ := hx
          obtain ⟨k,h,rfl⟩ := map_some e
          have w : openRows l 0 p = gap (openRows l 1 p) := by
            cases l with
            | nil => contradiction
            | cons x xs =>
              rcases x with ⟨a,b⟩
              cases a with
              | zero => rw [fuseTime] at h; contradiction
              | succ a => rfl
          rw [openRows,w]
          have x₀ := back_gaps (n-i) (z::gap (openRows l 1 p)) r
          have eP : pairs (n-i) r = f::d::pairs (n-i-1) r := by
            have he : n-i-1+1=n-i := by omega
            exact congrArg (fun t₀ => pairs t₀ r) he.symm
          rw [eP] at x₀
          let tail := pairs (n-i-1) r
          obtain ⟨v,g,a,b⟩ := ih 1 h (d::f::d::f::f::tail)
          have s := back_borrow (openRows l 1 p) tail
          refine ⟨v,(x₀.trans s).trans g,?_,?_⟩
          · have u₀ : tally fresh 21 (back (z::gap (openRows l 1 p)) (f::d::tail)) = 0 :=
              context_tally (x:=back (z::gap (openRows l 1 p)) [f,d])
                (y:=back (openRows l 1 p) [d,f,d,f,f]) (back_borrow _) tail
            rw [show trit 2=z by rfl,(x₀.trans s).tally_add,x₀.tally_add,gaps_cells,u₀,a]
          · rw [spanRows]; simp only [List.length_cons,tail,pairs_len] at b; omega
        · split at e
          · next h =>
            cases e; rw [h.1,h.2]; exact ⟨_,.refl,rfl,rfl⟩
          · contradiction

theorem fuse_inert (p r) : tally fresh 33 (back (openRows fuseCode 0 p) r) = 0 :=
  context_tally (x:=back (openRows fuseCode 0 p) []) (y:=eval (danger p []))
    (fun v => (fuse_risk p v).1) r

theorem span_last : spanRows carried162377096645 = 649508386885 := by decide +kernel

/-- With T the clock of the recorded cut and F the number of rightward
    openings up to that cut, the exact first hazard index obeys
    2*j = T + F + c + 1299016774183, where c is the unique sweep time. -/
theorem first_hazard_clock {p T} (hp : Core p) (reach : Path T blank (lastEntry p)) :
    ∃ q r c j, Core q ∧
    Sweep (openRows cut162377096645 0 p) (openRows carried162377096645 0 q) c ∧
    2*j = T + tally fresh T blank + c + 1299016774183 ∧
    r.length = 649508386882 ∧
    orbit j = danger q r ∧ risk (orbit j) ∧ (∀ i < j, ¬risk (orbit i)) ∧
    run (T+c+1948525161073) blank = some (eval (next (orbit j))) ∧
    step (eval (next (orbit j))) = none := by
  obtain ⟨q,c,hq,a⟩ := carryRows_ok _ 1 cut_valid hp
  rw [cut_carry] at a
  have s := one_sweep a
  have w := intro_path a
  obtain ⟨r,g,f₁,len⟩ := scan_extent _ _ cut_fuse q (tape [.carry] echo)
  obtain ⟨b,_,g₁,h⟩ := fuse_risk q r
  have path := ((reach.trans w).trans g).trans b
  obtain ⟨j,eqn,o,k,m⟩ := first_risk path
  have l : r.length = 649508386882 := by
    rw [span_last] at len
    change r.length+2*0+8=5+649508386885 at len; omega
  refine ⟨q,r,c,j,hq,s,?_,l,o,k,m,?_,?_⟩
  · rw [((reach.trans w).trans g).tally_add, (reach.trans w).tally_add, reach.tally_add,
        lastEntry, intro_cells s, f₁, fuse_inert] at eqn
    omega
  · rw [o]
    exact ((path.trans g₁).retime (m:=T+c+1948525161073) (by omega)).eq
  · rw [o]; exact h

end Seven.Counter

namespace Seven.Counter
open S Mode

/- The finite-exception language. An untrusted script may give short interior
   fragments; the checker below never accepts by reading a blank, the root,
   or the rest of the right program at the edge of a fragment. -/
def mount (x : C) (p r : W) : C := ⟨x.m,x.l ++ p,x.r ++ r⟩

def localPay : W → Nat → Option W
  | w,0 => some w
  | z::d::w,n+1 => (localPay w (2*(n+1))).map gap
  | z::w,n+1 => (localPay w ((n+1+2)/3)).map (fun l => trit ((n+1+2)%3)::l)
  | t::w,n+1 => (localPay w ((n+1+0)/3)).map (fun l => trit ((n+1+0)%3)::l)
  | f::w,n+1 => (localPay w ((n+1+1)/3)).map (fun l => trit ((n+1+1)%3)::l)
  | _,_ => none

theorem localPay_ok {l n w} (h : localPay l n = some w) :
    ∃ c, ∀ p, Adds n (l++p) (w++p) c := by
  fun_induction localPay l n generalizing w with
  | case1 => cases h; exact ⟨_,fun _ => .nil _⟩
  | case2 v i ih =>
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c,g⟩ := ih e
    exact ⟨_,fun p => gap_add _ (g p)⟩
  | case3 v i _ ih =>
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c,g⟩ := ih e
    exact ⟨_,fun p => trit_add _ 2 (by decide) (g p)⟩
  | case4 v i ih =>
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c,g⟩ := ih e
    exact ⟨_,fun p => trit_add _ 0 (by decide) (g p)⟩
  | case5 v i ih =>
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c,g⟩ := ih e
    exact ⟨_,fun p => trit_add _ 1 (by decide) (g p)⟩
  | case6 => contradiction

def rawInside : C → Option C
  | ⟨ar,_,[]⟩ | ⟨br,_,[]⟩ | ⟨al,[],_⟩ | ⟨bl,[],_⟩ => none
  | x => step x

theorem rawInside_ok {x y} (h : rawInside x = some y) (p r) :
    step (mount x p r) = some (mount y p r) := by
  rcases x with ⟨m,l,q⟩
  cases m with
  | ar | br => cases q with
    | nil => contradiction
    | cons s q => cases s <;> cases h <;> rfl
  | al | bl => cases l with
    | nil => contradiction
    | cons s l => cases s <;> cases h <;> rfl

def micro (x : C) : Option C :=
  match x.m with
  | bl => match localPay x.l 1 with
    | some v => some (A v x.r)
    | none => rawInside x
  | _ => rawInside x

theorem micro_ok {x y} (h : micro x = some y) :
    ∃ k, ∀ p r, Path k (mount x p r) (mount y p r) := by
  rw [micro] at h
  split at h
  next e =>
    split at h
    next v a =>
      cases h
      obtain ⟨k,b⟩ := localPay_ok a
      rcases x with ⟨m,l,q⟩; change m=bl at e; subst m
      exact ⟨k,fun p r => one_sweep (b p) _⟩
    next => exact ⟨1,fun p r => .go (rawInside_ok h p r) .refl⟩
  next => exact ⟨1,fun p r => .go (rawInside_ok h p r) .refl⟩

def Owes (h : Nat) (x : C) (v : W) :=
  ∃ l c i, (∀ p r, Path c (mount x p r) (A (l++p) r)) ∧
    ∀ p, Adds h (l++p) (v++p) i

def interior : Nat → Nat → C → Option W
  | 0,_,_ => none
  | _+1,0,⟨ar,l,[]⟩ => some l
  | k+1,h+1,⟨ar,l,[]⟩ => interior k h (Y l [])
  | k+1,h,x => (micro x).bind (interior k h)

theorem interior_ok (k h x) {v} (e : interior k h x = some v) : Owes h x v := by
  induction k generalizing h x with
  | zero => contradiction
  | succ k ih =>
    have go {h x} (a : (micro x).bind (interior k h) = some v) : Owes h x v := by
      obtain ⟨y,g,a⟩ := Option.bind_eq_some_iff.mp a
      obtain ⟨t₀,b⟩ := micro_ok g
      obtain ⟨q,c,i,s,e₀⟩ := ih h y a
      exact ⟨q,t₀+c,i,fun p r => (b p r).trans (s p r),e₀⟩
    rcases x with ⟨m,l,r⟩
    cases m with
    | ar => cases r with
      | nil => cases h with
        | zero => cases e; exact ⟨_,0,0,fun _ _ => .refl,fun _ => .nil _⟩
        | succ h =>
          obtain ⟨q,c,i,s,a⟩ := ih h (Y l []) e
          exact ⟨l,0,c+i,fun _ _ => .refl,fun p => .more (s p) (a p)⟩
      | cons => cases h <;> exact go e
    | br | al | bl => cases h <;> exact go e

def relayTest (k h : Nat) (x : C) (v : W) :=
  match interior k h x with
  | some p => sameW p v
  | none => false

theorem relayTest_ok (k) {h x v} (a : relayTest k h x v = true) : Owes h x v := by
  unfold relayTest at a
  cases b : interior k h x with
  | none => rw [b] at a; contradiction
  | some p => rw [b] at a; rw [←sameW_ok a]; exact interior_ok _ _ _ b

theorem Owes.apply {h l v} (a : Owes h (back l []) v) {p q j n}
    (u₀ : Adds n (v++p) q j) :
    ∃ w c d, (∀ r, Path c (back (l++p) r) (A w r)) ∧ Adds (h+n) w q d := by
  obtain ⟨q,c,i,s,e⟩ := a
  exact ⟨q++p,c,i+j,s p,(e p).join u₀⟩

end Seven.Counter

namespace Seven.Counter
open S Mode

/- Concrete contextual relays, named for the computational cuts. Each proves a
   uniform symbolic rule, not the numerical reachability of that cut. -/
theorem recover_401 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,f,t,t,f,t,z,t,f,t,t,t,z,t,f,z,f,t,z,z,z,t,f,z,f,f,t,z,t,t,f] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,t,f,t,z,t,z,z,f,t,f,t,f,f,t,z,t,t,z,f,z,t,t,z,z,z,z,f,z,t,z] := relayTest_ok 516 (by decide +kernel)

theorem recover_459 : Owes 0 (back [z,f,z] [])
    [z,d,z,d,z] := relayTest_ok 12 (by decide +kernel)

theorem recover_473 : Owes 1 (back [z,z,d,z,d,t,t,t,z,f,f] [])
    [z,d,f,z,d,f,t,t,z,d,z,d,f] := relayTest_ok 56 (by decide +kernel)

theorem recover_485 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,f,z,d,t,z,d,z,t,f,z,d,z,d,z,z,f,z,t,z,f,f] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,z,d,z,d,t,z,d,f,t,f,z,d,z,d,f,f,t,f,t,z,z,z] := relayTest_ok 238 (by decide +kernel)

theorem recover_497 : Owes 2 (back [z,z,f,z,d,z,d,t] [])
    [z,d,t,z,d,z,d,z,d,t] := relayTest_ok 28 (by decide +kernel)

theorem recover_555 : Owes 1 (back [z,z,d,z,d,z,d,f,z,d,z,d,z,d,z,z,f,t] [])
    [z,d,f,z,d,z,d,t,z,d,z,d,z,d,z,d,z,f,f,f] := relayTest_ok 58 (by decide +kernel)

theorem recover_623 : Owes 2 (back [z,t,z,z,f,f,z,t] [])
    [z,d,z,d,t,z,d,t,t,f] := relayTest_ok 50 (by decide +kernel)

theorem recover_735 : Owes 1 (back [z,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,z,d,t,f,z,f] [])
    [z,d,f,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,t,f,f,z,d,z,z] := relayTest_ok 198 (by decide +kernel)

theorem recover_755 : Owes 0 (back [z,t,z,d,f,t] [])
    [z,d,z,d,t,z,d,f] := relayTest_ok 26 (by decide +kernel)

theorem recover_897 : Owes 4 (back [z,z,z,d,z,d,t,z,d,t,t,t,f,f] [])
    [z,d,f,t,z,d,f,z,d,f,t,t,t,z,d,z] := relayTest_ok 86 (by decide +kernel)

theorem recover_1329 : Owes 1 (back [z,t,z,f,z,d,f,t,f] [])
    [z,d,z,d,z,d,z,d,f,f,z] := relayTest_ok 36 (by decide +kernel)

theorem recover_1631 : Owes 0 (back [z,f,z] [])
    [z,d,z,d,z] := recover_459

theorem recover_1677 : Owes 0 (back [z,f,f] [])
    [z,d,z,d,f] := relayTest_ok 12 (by decide +kernel)

theorem recover_1727 : Owes 0 (back [z,t,f,z,t,t] [])
    [t,z,d,t,t,z,d,f] := relayTest_ok 30 (by decide +kernel)

theorem recover_2399 : Owes 31 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,t,z,d,z,d,t,z,d,t,t,t,t,t,t,z,t,z,z,z,f,f] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,z,d,z,d,z,z,d,z,z,t,f,f,z,z,d,z,d,t,f,z,d,f] := relayTest_ok 630 (by decide +kernel)

theorem recover_2417 : Owes 0 (back [z,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,f,z,d,z,d,t,z,d,f,f,z,z,z,z,z,d,z,d,f,z,z,d,t] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,t,z,d,z,d,t,z,d,t,t,f,f,f,z,z,d,z,d,z,t,z,d,z] := relayTest_ok 146 (by decide +kernel)

theorem recover_2741 : Owes 1 (back [z,z,d,z,d,z,d,t,z,d,f,t,t] [])
    [z,d,f,z,d,z,d,t,z,d,t,z,d,t,f] := relayTest_ok 72 (by decide +kernel)

theorem recover_3101 : Owes 2 (back [z,z,f,f] [])
    [z,d,t,z,d,f] := relayTest_ok 28 (by decide +kernel)

theorem recover_4107 : Owes 1 (back [z,z,d,z,d,f,z,d,t] [])
    [z,d,f,z,d,f,z,d,z,d,z] := relayTest_ok 46 (by decide +kernel)

theorem recover_4289 : Owes 0 (back [z,f,z,d,z,d,f] [])
    [z,d,z,d,z,d,z,d,f] := relayTest_ok 12 (by decide +kernel)

theorem recover_4569 : Owes 0 (back [z,f,z,d,z,d,z,d,z,d,z,d,z,d,f] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f] := relayTest_ok 12 (by decide +kernel)

theorem recover_5655 : Owes 0 (back [z,f,z,d,z,d,t] [])
    [z,d,z,d,z,d,z,d,t] := relayTest_ok 12 (by decide +kernel)

theorem recover_8651 : Owes 4 (back [z,z,z,d,z,f,f] [])
    [z,d,f,t,z,d,z,d,f] := relayTest_ok 58 (by decide +kernel)

theorem recover_9165 : Owes 0 (back [z,t,z,d,z,d,z,t,f,z,z,z,z,t,z,z,z,t] [])
    [z,d,z,d,z,d,f,z,d,t,t,t,t,t,z,d,t,t,t,f] := relayTest_ok 66 (by decide +kernel)

theorem recover_9429 : Owes 2 (back [z,z,f,f] [])
    [z,d,t,z,d,f] := recover_3101

theorem recover_13485 : Owes 27 (back [z,t,z,d,t,t,t,z,z,t,z,t,z,f,f,f] [])
    [z,d,z,d,t,t,t,z,d,f,z,d,z,d,z,d,t,z] := relayTest_ok 184 (by decide +kernel)

theorem recover_17399 : Owes 0 (back [z,f,z] [])
    [z,d,z,d,z] := recover_1631

theorem recover_17715 : Owes 1 (back [z,z,d,z,d,z,d,f,f,z,f] [])
    [z,d,f,z,d,z,d,t,z,d,f,t,z] := relayTest_ok 58 (by decide +kernel)

theorem recover_23513 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,t,z,d,z,d,z,f,z,d,f,t,z,t,f,t,t] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,f,f,t,t,t,z,z] := relayTest_ok 174 (by decide +kernel)

theorem recover_38189 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,t,t,t,f,t,f,z,z,z,f] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,z,t,t,z,d,z,f,f,f,t,z] := relayTest_ok 242 (by decide +kernel)

theorem recover_43685 : Owes 0 (back [z,f,z,d,z,d,z,d,z,d,z,d,z,d,f] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f] := recover_4569

theorem recover_46841 : Owes 0 (back [z,t,z,d,f,z,t] [])
    [z,d,z,d,t,z,d,t,f] := relayTest_ok 26 (by decide +kernel)

theorem recover_52899 : Owes 0 (back [z,f,t] [])
    [z,d,z,d,t] := relayTest_ok 12 (by decide +kernel)

theorem recover_69485 : Owes 0 (back [z,f,z,d,t] [])
    [z,d,z,d,z,d,t] := relayTest_ok 12 (by decide +kernel)

theorem recover_86331 : Owes 0 (back [z,t,t,z,t,t,z,t,z,f,t,z,z,z,f] [])
    [z,d,z,d,z,d,z,d,z,d,f,z,d,f,f,z,z] := relayTest_ok 126 (by decide +kernel)

theorem recover_104933 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,t,z,d,f,f,z,t,z,f,f,f,t,t,t] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,f,z,d,f,z,d,t,t,t,z,t,t,f,t,f,f] := relayTest_ok 300 (by decide +kernel)

theorem recover_105581 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,z,z,d,f,z,d,t,z,f,f,t,z,f,t,z,t] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,f,z,z,d,z,d,f,f,t,t,z,t,f,t,t,z] := relayTest_ok 298 (by decide +kernel)

theorem recover_114567 : Owes 0 (back [z,f,z,d,z,d,f] [])
    [z,d,z,d,z,d,z,d,f] := recover_4289

theorem recover_122429 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,f,f,z,t,f,z,t] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,f,z,d,t,f,t,t,z,z] := relayTest_ok 188 (by decide +kernel)

theorem recover_124935 : Owes 0 (back [z,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t] := relayTest_ok 12 (by decide +kernel)

theorem recover_129953 : Owes 1 (back [z,z,d,t,f,f] [])
    [z,d,f,t,t,z,d,z] := relayTest_ok 36 (by decide +kernel)

theorem recover_138777 : Owes 1 (back [z,z,d,t,f,t] [])
    [z,d,f,t,t,z,d,f] := relayTest_ok 36 (by decide +kernel)

theorem recover_228389 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,z,z,d,f,z,d,f,z,d,f,t] [])
    [z,d,f,z,d,z,d,z,d,z,d,f,z,t,z,d,z,d,t,z,d,t,f] := relayTest_ok 124 (by decide +kernel)

theorem recover_264989 : Owes 0 (back [z,t,z,d,z,d,z,d,f,z,d,f,z,z,t] [])
    [z,d,z,d,z,d,z,d,t,z,d,z,d,f,f,t,f] := relayTest_ok 50 (by decide +kernel)

theorem recover_311823 : Owes 2 (back [z,z,f,t] [])
    [z,d,t,z,d,t] := relayTest_ok 28 (by decide +kernel)

theorem recover_490731 : Owes 1 (back [z,z,d,f,z,d,z,z,t] [])
    [z,d,f,t,z,d,z,d,f,t,f] := relayTest_ok 34 (by decide +kernel)

theorem recover_558627 : Owes 8 (back [z,z,z,d,z,d,z,t,z,z,f,z,f,t] [])
    [z,d,t,t,z,d,z,d,z,d,f,z,d,t,t,f] := relayTest_ok 132 (by decide +kernel)

theorem recover_566903 : Owes 4 (back [z,z,z,d,z,d,z,d,f,z,d,t,f,f] [])
    [z,d,f,t,z,d,z,d,t,z,d,z,d,t,t,z] := relayTest_ok 78 (by decide +kernel)

theorem recover_609483 : Owes 1 (back [z,z,d,z,d,f,z,d,z,d,z,t] [])
    [z,d,f,z,d,f,z,d,z,d,z,d,t,z] := relayTest_ok 46 (by decide +kernel)

theorem recover_717239 : Owes 0 (back [z,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t] := relayTest_ok 12 (by decide +kernel)

theorem recover_962501 : Owes 0 (back [z,f,z] [])
    [z,d,z,d,z] := recover_17399

theorem recover_1028645 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,f,z,d,t,f,f,f,f] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,z,z,z] := relayTest_ok 86 (by decide +kernel)

theorem recover_1344545 : Owes 0 (back [z,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z] := relayTest_ok 12 (by decide +kernel)

theorem recover_1447989 : Owes 108 (back [z,t,z,t,f,t,f,z,z,t,z,z,z,f,t] [])
    [t,z,d,t,z,d,z,d,f,t,z,d,f,t,z,d,t] := relayTest_ok 424 (by decide +kernel)

theorem recover_1479449 : Owes 0 (back [z,f,z,d,f] [])
    [z,d,z,d,z,d,f] := relayTest_ok 12 (by decide +kernel)

theorem recover_1935035 : Owes 0 (back [z,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,f,z,d,z,d,f,z,d,t,t,z,d,t,t,z,f,t] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,t,z,d,z,d,t,z,d,t,f,z,d,z,z,f,t,z] := relayTest_ok 110 (by decide +kernel)

theorem recover_2398413 : Owes 1 (back [z,z,d,f,z,d,f,z,d,f,z,d,t] [])
    [z,d,f,t,z,d,z,d,t,z,d,t,z,d,z] := relayTest_ok 34 (by decide +kernel)

theorem recover_2826843 : Owes 1 (back [z,z,d,z,d,t,z,d,t,z,d,t,f,f] [])
    [z,d,f,z,d,f,z,d,f,z,d,f,t,z,d,z] := relayTest_ok 76 (by decide +kernel)

theorem recover_3740243 : Owes 0 (back [z,f,z] [])
    [z,d,z,d,z] := recover_962501

theorem recover_3876647 : Owes 0 (back [z,t,z,d,t,z,d,z,f,z,d,z,d,z,d,f,f,f,f] [])
    [z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,z,d,t,t,z,z] := relayTest_ok 44 (by decide +kernel)

theorem recover_4962839 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,f,f,f,z,z,z,t,t,f,z,z,f] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,t,f,f,f,t,f,z,t,z,z,z] := relayTest_ok 256 (by decide +kernel)

theorem recover_5415441 : Owes 0 (back [z,t,t,z,t,t,f,z,z,f,f,f,z,t] [])
    [t,z,d,z,d,f,t,z,d,z,d,z,d,z,t,f] := relayTest_ok 84 (by decide +kernel)

theorem recover_5508161 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,f,z,d,z,d,z,d,z,t,z,d,z,d,z,d,t,f,f,z,f,f,f,f,t,z,f,z,f,f] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,z,d,z,d,z,d,t,t,f,z,z,f,f,t,f,z,z,z,f,z] := relayTest_ok 290 (by decide +kernel)

theorem recover_6651177 : Owes 1 (back [z,z,d,z,d,z,d,z,f,t,f,t] [])
    [z,d,f,z,d,z,d,z,d,z,d,t,z,f] := relayTest_ok 62 (by decide +kernel)

theorem recover_12525323 : Owes 0 (back [z,f,t] [])
    [z,d,z,d,t] := recover_52899

theorem recover_14926605 : Owes 0 (back [z,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,t,f,f,f,t,z,f,z,t] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,f,f,f,z,z,f,t,f,t,f] := relayTest_ok 134 (by decide +kernel)

theorem recover_21701477 : Owes 0 (back [z,f,z,d,t] [])
    [z,d,z,d,z,d,t] := recover_69485

theorem recover_23447471 : Owes 0 (back [z,t,t,f,z,f,z,t,t,t,f,f,t,f,t,z,f] [])
    [z,d,z,d,t,z,d,f,t,z,d,f,z,d,t,z,d,t,z] := relayTest_ok 120 (by decide +kernel)

theorem recover_26379339 : Owes 0 (back [z,f,f] [])
    [z,d,z,d,f] := recover_1677

theorem recover_68584655 : Owes 1 (back [z,z,d,z,d,z,d,t,z,d,z,d,z,t,t,z,t,t,f,z,t,f,f,t] [])
    [z,d,f,z,d,z,d,t,z,d,z,d,f,z,d,z,d,t,t,z,d,z,d,z,t,f] := relayTest_ok 154 (by decide +kernel)

theorem recover_136656399 : Owes 40 (back [z,z,z,z,z,t,t,f,f,t,t,f,t,z,f,f] [])
    [z,d,f,t,t,t,z,d,z,d,z,d,f,z,d,f,t,z] := relayTest_ok 212 (by decide +kernel)

theorem recover_163921619 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,z,z,d,z,d,t,z,d,z,d,t,z,f,t,f,z,d,t,f,f,t,z,d,z,d,z,d,z,z,d,z,f,f,f,z,t] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,f,z,d,z,d,f,z,d,z,d,z,z,z,f,t,z,d,z,t,t,f,z,d,z,d,z,d,z,z,d,z,z,t,t,t,f] := relayTest_ok 214 (by decide +kernel)

theorem recover_181535289 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,f,f,z,d,z,d,z,d,f,z,d,z,d,t,f,t,z,t,z,d,f,t,z,t,z,d,z,d,z,d,z,z,d,z,t,f,t,z,t] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,f,z,z,d,z,d,z,d,f,z,d,z,d,t,z,z,t,z,z,d,f,f,f,f,z,d,z,d,z,d,f,z,d,z,t,z,f,f,f] := relayTest_ok 138 (by decide +kernel)

theorem recover_185528057 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,f,z,d,z,d,z,d,z,z,d,z,d,f,f,f,f,t,z,d,f,z,z,z,z,d,z,d,z,d,f,z,d,t,f,t,f,z,f,f] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,t,f,z,d,z,d,z,d,f,z,d,z,d,f,z,z,f,z,z,d,f,f,f,f,z,d,z,d,z,d,f,z,d,f,z,z,t,f,t,z] := relayTest_ok 306 (by decide +kernel)

theorem recover_189466085 : Owes 4 (back [z,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,d,f,f,z,d,z,d,z,d,z,z,d,z,d,f,t,t,t,f,z,d,t,t,f,f,z,d,z,d,z,d,t,z,d,z,f,z,z,z,z,f] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,z,z,d,z,z,d,z,d,z,d,z,z,d,z,d,f,z,f,t,f,z,d,z,z,z,z,z,d,z,d,z,d,f,z,d,t,f,f,z,f,f,z] := relayTest_ok 356 (by decide +kernel)

theorem recover_206809697 : Owes 0 (back [z,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,t,z,d,f,z,d,z,d,z,d,f,z,d,z,d,z,t,f,f,z,z,d,z,z,f,t,z,d,z,d,z,d,f,z,d,f,t,t,t,f,z,f,t] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,t,z,d,z,d,z,d,z,d,z,z,d,z,d,z,d,z,d,t,z,d,t,z,d,z,d,z,d,t,z,d,z,d,z,t,t,f,f,z,d,z,f,f,t,z,d,z,d,z,d,z,z,d,t,t,f,f,f,t,t,z] := relayTest_ok 146 (by decide +kernel)

theorem recover_250009265 : Owes 122 (back [z,z,d,z,t,f,z,z,d,f,f,t,f,z,d,z,d,z,d,t,z,d,z,t,z,z,z,t,f,z,f,f,z] [])
    [z,d,t,t,z,d,t,z,d,f,t,z,d,z,d,z,d,z,d,z,d,t,z,z,d,z,f,z,d,f,z,d,z,d,z] := relayTest_ok 654 (by decide +kernel)

theorem recover_279459989 : Owes 8 (back [z,z,d,z,z,d,t,z,z,d,z,d,z,d,z,d,z,d,f,z,z,d,t,z,z,d,z,z,d,z,d,f,z,f] [])
    [z,d,t,z,d,t,t,z,d,f,z,d,z,d,z,d,z,d,t,z,d,f,z,d,z,f,z,d,f,z,d,z,d,z,t,z] := relayTest_ok 178 (by decide +kernel)

theorem recover_295180659 : Owes 58 (back [z,z,z,d,t,z,d,z,z,z,d,z,z,d,z,d,z,d,z,d,z,z,d,t,z,d,z,f,z,d,t,z,d,z,d,f,f,f,f] [])
    [z,d,f,t,t,z,d,z,d,z,t,z,d,f,z,d,z,d,z,d,z,d,f,f,z,d,z,d,z,d,z,d,t,z,d,z,d,t,t,z,z] := relayTest_ok 372 (by decide +kernel)

theorem recover_344281739 : Owes 1 (back [z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,f,z,d,z,z,d,z,d,t,f,z,d,z,z,d,z,d,z,d,z,d,z,t,z,d,z,d,z,d,z,d,z,z,d,z,d,f,f,f,f,z,f,t,f,t] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,f,t,z,d,z,z,d,z,d,z,d,z,d,f,f,z,d,z,d,z,d,z,d,t,z,d,z,d,t,z,z,f,z,f,t,z,z] := relayTest_ok 146 (by decide +kernel)

theorem recover_351003381 : Owes 4 (back [z,z,z,d,t,z,d,z,d,z,d,z,d,z,t,z,d,z,d,z,d,z,d,z,z,d,z,d,f,f,f,f,t,f,t] [])
    [z,d,f,t,t,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,f,z,d,z,f,f,f,t,z] := relayTest_ok 194 (by decide +kernel)

theorem recover_394775057 : Owes 2 (back [z,z,d,z,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,z,d,f,z,f,z,f,z,f] [])
    [z,d,t,z,d,f,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,z,d,f,z,d,z,d,t,z,d,f,f,f,f,f,f,z] := relayTest_ok 178 (by decide +kernel)

theorem recover_549179061 : Owes 8 (back [z,z,z,f,t] [])
    [z,d,t,t,z,d,t] := relayTest_ok 54 (by decide +kernel)

theorem recover_831343119 : Owes 0 (back [z,f,z,d,t] [])
    [z,d,z,d,z,d,t] := recover_21701477

theorem recover_4020625383 : Owes 62 (back [z,z,z,d,z,z,z,z,t,z,t,f,z,t,f,f,f,z,t] [])
    [z,d,t,t,z,d,f,t,z,d,f,t,z,d,z,d,z,d,z,t,f] := relayTest_ok 318 (by decide +kernel)

theorem recover_5022881661 : Owes 1 (back [z,z,d,z,d,z,f,z,d,t,z,z,d,z,d,z,d,f,z,f] [])
    [z,d,f,z,d,z,d,z,d,z,d,z,f,z,d,z,d,z,d,t,z,z] := relayTest_ok 50 (by decide +kernel)

theorem recover_5260251333 : Owes 1 (back [z,z,d,f,z,d,z,d,z,d,z,d,f,t,z,d,z,d,z,d,t,z,f] [])
    [z,d,f,t,z,d,z,d,z,d,z,d,z,d,z,z,z,d,z,d,z,d,z,f,z] := relayTest_ok 34 (by decide +kernel)

theorem recover_5304313913 : Owes 0 (back [z,f,z,d,z,d,z,d,z,d,z,d,z] [])
    [z,d,z,d,z,d,z,d,z,d,z,d,z,d,z] := relayTest_ok 12 (by decide +kernel)

theorem recover_7704706553 : Owes 0 (back [z,t,t,z,t,f,z,f,t,f,z,f,f,z,f,t,f,t] [])
    [z,d,z,d,t,f,z,d,f,z,d,z,d,z,d,z,d,t,z,f] := relayTest_ok 134 (by decide +kernel)

theorem recover_13485479465 : Owes 1 (back [z,z,d,z,d,z,d,f,z,d,z,d,z,d,z,d,t,f,f,t] [])
    [z,d,f,z,d,z,d,t,z,d,z,d,z,d,z,d,z,d,t,z,t,z] := relayTest_ok 58 (by decide +kernel)

theorem recover_44416742909 : Owes 1 (back [z,z,t,t,t,t,z,f,t,t,f,z,t] [])
    [z,d,f,t,z,d,z,d,t,f,t,z,d,t,f] := relayTest_ok 80 (by decide +kernel)

theorem recover_45684581475 : Owes 0 (back [z,f,z,d,z,d,f] [])
    [z,d,z,d,z,d,z,d,f] := recover_114567

theorem recover_85726262801 : Owes 4 (back [z,z,z,d,f,f] [])
    [z,d,f,t,t,z,d,z] := relayTest_ok 54 (by decide +kernel)

theorem recover_102901060823 : Owes 2 (back [z,z,f,z,d,t] [])
    [z,d,t,z,d,z,d,t] := relayTest_ok 28 (by decide +kernel)

theorem recover_130236621285 : Owes 0 (back [z,f,z,d,z,d,z,d,f] [])
    [z,d,z,d,z,d,z,d,z,d,f] := relayTest_ok 12 (by decide +kernel)

end Seven.Counter

namespace Seven.Counter
open S Mode

/-- A genuine cut index. The missing computation in a purely kernel-based
    proof is to build this object at the final, explicitly supplied window. -/
def FourCut (n : Nat) (w : W) :=
  ∃ T, Path T blank (entry w) ∧ tally fresh T blank = 4*n

def ReturnEdge (p q : W) := ∃ v c i, Sweep p v c ∧
  ∀ r, Path i (back v (f::d::r)) (A q r)

theorem first_four : FourCut 1 first := by
  let x₀ := Y [u,t,f,u] [d]
  have h : Path 8 blank x₀ := Path.of_run rfl
  have g : tally fresh 32 x₀ = 0 :=
    context_tally (x:=x₀) (y:=entry first) (fun _ => Path.of_run rfl) []
  refine ⟨40,first_entry,?_⟩
  rw [show 40=8+32 by rfl,h.tally_add,g,Nat.add_zero]; rfl

theorem ReturnEdge.arrive {n p q} (reach : FourCut n p) (a : ReturnEdge p q) : FourCut (n+1) q := by
  obtain ⟨v,c,i,s,g⟩ := a
  obtain ⟨T,h,w⟩ := reach
  have e : Adds 1 p v c := .more s (.nil _)
  have y := intro_path e
  have u₀ : tally fresh i (back v (f::d::echo)) = 0 :=
    context_tally (x:=back v [f,d]) (y:=A q []) g echo
  have u₁ : tally fresh 7 (A q echo) = 0 := rfl
  have y₀ : Path (39+c) (entry p) (back v (f::d::echo)) := y
  refine ⟨_,h.trans (y₀.trans ((g echo).trans (echo_path q))),?_⟩
  rw [h.tally_add,y₀.tally_add,(g echo).tally_add,w,intro_cells s,u₀,u₁]; omega

/-- The regular equation with a clock-preserving four-cell edge, not just
    an algebraic congruence or an abstract order relation. -/
theorem regular_edge {p v c a b} (s : Sweep p v c) (hp : Core p) (h : Clear v a b) :
    ∃ q, Core q ∧ ReturnEdge p q ∧ scale q = 4*scale p ∧
      mass q + b = mass p + 5*scale p + a ∧ ∀ i, weight q i = afterScan v i := by
  obtain ⟨_,_,_,y,e,z₀⟩ := mass_sweep hp
  obtain ⟨_,rfl⟩ := s.unique y
  obtain ⟨q,i,hq,w,f₀,u₀⟩ := h.mass_exit
  obtain ⟨v₁,j,_,g,_,r₁⟩ := h.exit_weights
  have a₀ : Sweep (u::d::v) q (4+i) := fun r =>
    (Path.of_run (n:=4) (a:=Y (u::d::v) r) (b:=back v r) rfl).trans (w r)
  have b₀ : Sweep (u::d::v) v₁ (4+j) := fun r =>
    (Path.of_run (n:=4) (a:=Y (u::d::v) r) (b:=back v r) rfl).trans (g r)
  obtain ⟨_,rfl⟩ := a₀.unique b₀
  obtain ⟨q₁,l,hy,t₀,k,r₀⟩ := mass_sweep hq
  exact ⟨gap q₁,.sep hy,⟨v,c,_,s,fun r => (w _).trans (pair_path t₀ r)⟩,
    by change 2*scale q₁=4*scale p; omega,by change mass q₁+b = _; omega,
    fun j => (t₀.weights hq j).trans (r₁ j)⟩

/-- The exceptional alternative. The first h units of demand must pay the
    local relay, and only the surplus n may be applied to its cleaned result. -/
theorem funded_edge {p v c j u w k h a q n cost} (s : Sweep p v c)
    (g : ∀ r, Path j (back v (f::d::r)) (back (u++w) (tape k r)))
    (relay : Owes h (back u []) a) (e : (fold k).need = h+n)
    (pay : Adds n (a++w) q cost) : ReturnEdge p ((fold k).put q) := by
  obtain ⟨b,i,d₀,l,y⟩ := relay.apply pay
  rw [←e] at y
  exact ⟨v,c,_,s,fun r => (g r).trans ((l _).trans (fold_path k y r))⟩

/-- First failing *original* orbit index, not a principal-cut ordinal. The
    antecedent isolates the finite blank-prefix job of the external checker. -/
theorem indexed_collision {p} (hp : Core p)
    (reach : FourCut 162377096645 (openRows cut162377096645 0 p)) :
    ∃ T q r c j, Path T blank (lastEntry p) ∧ Core q ∧
    Sweep (openRows cut162377096645 0 p) (openRows carried162377096645 0 q) c ∧
    2*j = T + c + 1948525160763 ∧ r.length = 649508386882 ∧
    orbit j = danger q r ∧ risk (orbit j) ∧ (∀ i < j, ¬risk (orbit i)) ∧
    run (T+c+1948525161073) blank = some (eval (next (orbit j))) ∧
    step (eval (next (orbit j))) = none := by
  obtain ⟨T,a,b⟩ := reach
  obtain ⟨q,r,c,j,hq,s,e,l,o,g,f₀,h,w⟩ := first_hazard_clock hp a
  exact ⟨T,q,r,c,j,a,hq,s,by omega,l,o,g,f₀,h,w⟩

end Seven.Counter

namespace Seven.Counter
open S Mode Op

/-- All accelerated cuts can be given a right-edge receipt. A pass through
    the interior opens no new right cell even when it grows the far root. -/
theorem tape_cat (k r) : tape k [] ++ r = tape k r := by
  induction k with
  | nil => rfl
  | cons a₀ k ih => cases a₀ <;> simp only [tape,List.cons_append,ih]

theorem finish_cells {p k q n} (h : finish p k 0 = some (q,n)) (r) :
    tally fresh n (A p (tape k r)) = 0 := by
  have u₀ (w) : Path n (plug (A p (tape k [])) w) (plug (A q []) w) := by
    change Path n (A p (tape k [] ++ w)) (A q w)
    rw [tape_cat]; exact finish_path h _
  rw [← tape_cat]; exact context_tally u₀ r

theorem sweep_cells {p k q n} (h : finish p k 1 = some (q,n)) (r) :
    tally fresh n (Y p (tape k r)) = 0 := by
  have u₀ (w) : Path n (plug (Y p (tape k [])) w) (plug (A q []) w) := by
    change Path n (Y p (tape k [] ++ w)) (A q w)
    rw [tape_cat]; exact finish_sweep h _
  rw [← tape_cat]; exact context_tally u₀ r

theorem cross_cells {p k q n} (h : cross p k = some (q,n)) (r) :
    tally fresh n (back p (tape k r)) = 0 := by
  have u₀ (w) : Path n (plug (back p (tape k [])) w) (plug (A q []) w) := by
    change Path n (back p (tape k [] ++ w)) (A q w)
    rw [tape_cat]; exact cross_path _ _ h _
  rw [← tape_cat]; exact context_tally u₀ r

theorem jump_cells {p q c} (e : jump p = some (q,c)) : tally fresh c (entry p) = 4 := by
  unfold jump at e
  cases h : bill (pack p) 1 with
  | none => rw [h] at e; contradiction
  | some v =>
    rcases v with ⟨w,t₀⟩
    rw [h] at e
    change bump (39+t₀+7) (cross w [carry]) = _ at e
    obtain ⟨a,hc,rfl⟩ := bump_get e
    rw [show 39+t₀+7+a = 39+t₀+(a+7) by omega,(intro_path (packed h)).tally_add,
        (cross_path _ _ hc echo).tally_add,intro_cells (one_sweep (packed h)),cross_cells hc]
    rfl

def costTest (o : Result) (n : Nat) := match o with
  | some (_,t₀) => t₀ == n
  | none => false

theorem costTest_ok {o n} (e : costTest o n = true) : ∃ q, o = some (q,n) := by
  cases o with
  | none => contradiction
  | some v => rcases v with ⟨q,t₀⟩; simp only [costTest,beq_iff_eq] at e; subst t₀; exact ⟨_,rfl⟩

theorem jump_stamp (p n) (e : costTest (jump p) n = true) : tally fresh n (entry p) = 4 := by
  obtain ⟨q,h⟩ := costTest_ok e; exact jump_cells h

theorem sweep_stamp (x : C) (n) (e : costTest (finish x.l (parse x.r).1 1) n = true) :
    tally fresh n (Y x.l x.r) = 0 := by
  obtain ⟨q,h⟩ := costTest_ok e; have g := sweep_cells h (parse x.r).2; rw [parse_ok] at g; exact g

theorem front_stamp (x : C) (n) (e : costTest (finish x.l (parse x.r).1 0) n = true) :
    tally fresh n (A x.l x.r) = 0 := by
  obtain ⟨q,h⟩ := costTest_ok e; have g := finish_cells h (parse x.r).2; rw [parse_ok] at g; exact g

theorem mark_stamp (x : C) (n) (e : costTest (cross x.l (parse (x.r.drop 2)).1) n = true) :
    tally fresh n (back x.l (x.r.drop 2)) = 0 := by
  obtain ⟨q,h⟩ := costTest_ok e; have g := cross_cells h (parse (x.r.drop 2)).2; rw [parse_ok] at g; exact g

theorem carry_stamp (x : C) (n) (e : costTest (bill (pack x.l) 1) n = true) :
    tally fresh n (Y x.l x.r) = 0 := by
  obtain ⟨q,h⟩ := costTest_ok e; exact (one_sweep (packed h)).inert _

def insideCheck : Nat → C → Bool
  | 0,_ => true
  | k+1,x => fresh x == 0 && match step x with
    | none => false
    | some y => insideCheck k y

theorem inside_stamp (n x) (e : insideCheck n x = true) : tally fresh n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [insideCheck,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨a,b⟩ := e
    cases h : step x with
    | none => rw [h] at b; contradiction
    | some y => rw [h] at b; simp only [tally,h,a,ih _ b,Nat.zero_add]

def atRun (n : Nat) (x y : C) := match run n x with
  | none => false
  | some v => sameM v.m y.m && sameW v.l y.l && sameW v.r y.r

theorem atRun_ok {n x y} (e : atRun n x y = true) : Path n x y := by
  rcases y with ⟨m,l,r⟩
  unfold atRun at e
  cases g : run n x with
  | none => rw [g] at e; contradiction
  | some v =>
    rcases v with ⟨m',l',r'⟩
    simp only [g,Bool.and_eq_true] at e
    obtain ⟨⟨a,b⟩,c⟩ := e
    have w : m'=m := by cases m' <;> cases m <;> first | rfl | contradiction
    rw [w,sameW_ok b,sameW_ok c] at g; exact Path.of_run g

def stemCheck : W → Bool
  | [u] => true
  | z::l | t::l | f::l => stemCheck l
  | _ => false

theorem stemCheck_ok {l} (h : stemCheck l = true) : Core l := by
  fun_induction stemCheck l with
  | case1 => exact .root
  | case2 _ ih => exact .push 2 (ih h)
  | case3 _ ih => exact .push 0 (ih h)
  | case4 _ ih => exact .push 1 (ih h)
  | case5 => contradiction

def Receipt (n k : Nat) (x : C) := Path n blank x ∧ tally fresh n blank = k

theorem Receipt.then {n k x m j y} (w : Receipt n k x) (p : Path m x y) (g : tally fresh m x=j) :
    Receipt (n+m) (k+j) y := ⟨w.1.trans p,by rw [w.1.tally_add,w.2,g]⟩

theorem receipt0 : Receipt 40 4 (entry first) := by
  let x₀ := Y [u,t,f,u] [d]
  have h : Path 8 blank x₀ := Path.of_run rfl
  have g : tally fresh 32 x₀ = 0 :=
    context_tally (x:=x₀) (y:=entry first) (fun _ => Path.of_run rfl) []
  refine ⟨first_entry,?_⟩
  rw [show 40=8+32 by rfl,h.tally_add,g,Nat.add_zero]; rfl

end Seven.Counter

namespace Seven.Counter
open S Mode

def cp272 := entry (gaps 192 (t::(gaps 128 (f::(gaps 29 (t::(gaps 14 (f::(gaps 4 (z::(gaps 16 (t::(gaps 4 (f::(gaps 2 [f,f,z,z,f,t,f,f,t,t,f,f,z,f,z,f,f,f,z,t,z,f,t,z,z,f,f,f,t,z,f,z,f,f,z,f,f,f,z,z,z,f,t,f,z,t,z,z,t,z,t,z,f,f,z,t,z,z,f,z,f,f,f,z,f,f,f,t,t,t,t,f,f,z,f,t,z,t,t,f,z,f,t,t,f,f,z,z,z,t,f,f,t,t,t,z,f,t,f,t,z,f,f,t,f,t,f,z,f,f,z,z,z,f,t,z,f,t,t,t,z,f,f,f,z,z,z,t,z,z,f,f,t,z,f,z,t,z,z,f,z,z,z,t,t,t,z,f,z,t,f,z,f,f,z,z,t,z,t,t,z,f,t,f,z,f,z,f,t,z,t,t,z,z,f,f,t,t,f,f,f,z,t,f,z,z,f,f,f,t,z,f,z,t,t,z,t,t,z,t,z,f,f,z,t,f,t,t,f,f,t,f,z,f,t,z,f,z,t,z,f,t,z,f,f,t,f,z,z,f,t,z,z,z,z,z,z,f,f,u])))))))))))))))
theorem leg272 : Path 8385711649491729837366341051064051767040312692707847862825869313871090295845916683647408075974528715692667558066348 cp271 cp272 :=
  verified cp271 cp272 8385711649491729837366341051064051767040312692707847862825869313871090295845916683647408075974528715692667558066348 (by decide +kernel)
def cp273 := entry (gaps 193 (f::(gaps 129 (z::(gaps 29 (f::(gaps 14 (z::(gaps 4 (t::(gaps 16 (f::(gaps 4 (z::(gaps 2 [t,f,z,f,z,f,f,f,f,z,f,f,t,t,f,z,f,t,f,z,z,t,t,t,t,f,z,f,f,f,t,z,t,t,t,t,t,t,t,z,f,t,z,t,z,f,z,f,f,f,z,z,t,f,f,f,t,z,t,f,t,f,f,z,z,f,f,t,z,t,t,f,t,f,t,z,t,t,f,z,f,t,f,z,t,f,f,t,z,f,f,z,z,t,t,t,f,t,t,f,f,z,t,t,z,z,t,t,t,f,t,f,t,z,f,t,t,z,f,f,f,f,f,z,f,f,t,z,z,f,z,t,t,z,f,z,z,f,t,f,z,t,f,z,f,f,z,f,f,f,t,f,z,z,t,z,f,f,t,f,z,z,t,z,t,f,f,t,f,f,z,z,f,f,t,t,t,z,f,f,t,f,f,t,f,t,t,t,t,t,t,z,z,f,z,z,t,z,z,t,f,z,f,z,z,z,t,z,z,z,f,f,f,z,z,z,t,t,z,z,f,t,f,f,f,t,f,f,z,f,f,f,t,z,z,t,t,z,t,t,f,u])))))))))))))))
theorem leg273 : Path 41347916498238648106321564663050944696473728272924191050482253970492731568128426276757116367230552667215776136790716 cp272 cp273 :=
  verified cp272 cp273 41347916498238648106321564663050944696473728272924191050482253970492731568128426276757116367230552667215776136790716 (by decide +kernel)
def cp274 := entry (gaps 194 (t::(gaps 129 (t::(gaps 30 (f::(gaps 14 (t::(gaps 4 (z::(gaps 16 (t::(gaps 4 (t::(gaps 2 [z,z,t,f,t,z,t,f,t,t,z,f,z,t,z,f,f,t,f,t,f,z,z,f,t,z,f,f,f,z,t,f,f,t,t,t,f,f,f,z,t,f,z,f,z,z,f,t,z,t,z,t,z,t,t,z,z,z,z,z,z,f,f,z,f,z,z,t,t,t,f,z,z,z,z,f,t,t,t,t,f,f,f,t,f,z,z,t,t,t,z,z,z,t,f,z,t,z,t,z,z,f,f,t,f,f,f,z,z,z,t,t,z,f,f,f,z,z,t,f,t,f,f,t,z,z,z,t,f,f,z,t,z,f,f,z,f,t,f,f,f,f,t,z,f,f,f,z,t,f,t,z,f,f,t,t,z,f,z,f,t,f,z,t,t,z,z,t,t,f,t,f,f,t,f,t,f,t,f,z,z,f,t,t,z,z,f,z,z,t,t,t,t,t,t,t,z,f,z,f,t,z,z,z,f,t,t,z,t,t,z,t,f,z,z,z,t,t,f,f,z,t,t,t,f,t,f,t,f,f,z,f,t,z,f,f,f,z,z,f,f,f,u])))))))))))))))
theorem leg274 : Path 165391665992954592391110466077469217467574565792983930368083481433064150108085314009743062468125011053436796294399430 cp273 cp274 :=
  verified cp273 cp274 165391665992954592391110466077469217467574565792983930368083481433064150108085314009743062468125011053436796294399430 (by decide +kernel)
def cp275 := entry (gaps 195 (f::(gaps 130 (t::(gaps 30 (f::(gaps 14 (t::(gaps 4 (t::(gaps 16 (t::(gaps 4 (f::(gaps 2 [z,t,t,t,z,f,f,f,f,t,z,z,t,z,z,z,z,t,t,f,t,t,f,f,f,f,z,t,z,z,t,t,f,f,t,f,t,f,z,f,t,t,t,f,f,f,f,f,f,f,t,f,t,t,z,f,f,t,f,z,z,t,t,t,t,z,z,t,f,f,z,f,t,t,t,z,z,f,f,z,f,t,f,z,z,f,f,f,z,t,f,t,f,f,t,z,f,t,z,t,t,z,t,z,t,z,t,f,f,f,z,z,f,f,t,t,z,z,z,f,z,f,t,f,t,f,t,z,f,z,f,t,f,t,f,z,t,f,t,z,t,f,t,f,f,f,t,z,t,t,t,t,z,z,f,t,t,z,f,f,z,t,z,t,f,z,f,z,z,z,t,t,z,f,t,f,z,z,f,z,z,f,t,z,z,z,z,t,z,f,f,f,f,f,f,t,t,z,f,z,t,f,t,f,f,t,t,f,f,f,z,z,z,f,z,z,t,t,t,z,f,f,z,t,z,z,t,z,f,z,z,z,t,z,t,f,t,f,z,z,t,t,z,u])))))))))))))))
theorem leg275 : Path 661566663971818369530266071735142308551977915873222887638175465859539411998939130620580070188907877782103258722206496 cp274 cp275 :=
  verified cp274 cp275 661566663971818369530266071735142308551977915873222887638175465859539411998939130620580070188907877782103258722206496 (by decide +kernel)
def cp276 := entry (gaps 196 (t::(gaps 130 (z::(gaps 30 (t::(gaps 15 (z::(gaps 3 (t::(gaps 16 (z::(gaps 5 [z,z,d,f,z,z,f,z,d,f,t,t,z,f,f,f,f,t,f,z,f,f,f,f,z,t,z,z,t,t,z,t,z,f,t,z,t,t,t,f,t,t,z,f,t,t,t,t,f,t,t,f,z,f,f,t,t,z,z,t,f,f,t,f,z,z,f,f,t,t,t,z,f,f,z,f,t,z,z,t,f,f,f,z,t,z,f,t,t,t,t,f,f,f,t,z,f,f,z,z,f,z,f,t,f,z,t,t,z,f,z,t,z,t,t,f,f,f,t,t,f,f,z,f,t,t,t,f,f,z,t,z,t,t,f,z,z,z,t,z,f,z,t,t,z,t,t,t,t,t,f,z,t,t,z,f,t,t,f,f,z,f,t,f,t,f,z,f,t,z,t,f,t,f,f,t,t,z,t,f,f,f,t,z,t,t,z,t,f,z,t,f,t,t,z,t,f,f,f,f,z,f,t,f,z,f,t,t,t,z,z,z,z,t,t,f,z,t,t,z,z,t,t,z,f,f,f,z,t,f,t,t,f,f,f,f,f,z,z,z,z,f,f,t,t,f,f,z,z,u])))))))))))))
theorem leg276 : Path 1928039480417177498264829603607569581685153233282236920149896747292090632446370973530134813787781149375341385794890718 cp275 cp276 :=
  verified cp275 cp276 1928039480417177498264829603607569581685153233282236920149896747292090632446370973530134813787781149375341385794890718 (by decide +kernel)
def cp277 := entry (gaps 197 (f::(gaps 131 (f::(gaps 30 (z::(gaps 15 (z::(gaps 3 (t::(gaps 16 (t::(gaps 5 [z,z,d,t,t,f,z,z,d,f,t,t,f,f,f,t,t,t,z,f,t,f,z,f,f,f,f,f,f,t,f,t,z,t,t,z,f,f,t,z,f,t,t,f,f,f,z,f,f,t,f,f,f,z,z,t,f,f,f,f,t,t,t,t,z,z,z,z,z,z,z,z,t,t,f,f,t,t,t,z,t,z,t,f,z,f,t,z,z,f,z,f,f,z,t,f,f,f,z,f,f,f,z,f,f,z,f,z,t,t,f,f,z,z,t,t,t,f,z,z,f,f,t,z,f,f,f,f,f,f,z,t,f,t,f,f,z,t,t,f,z,t,z,z,f,t,z,f,f,t,z,t,f,f,t,z,z,f,t,z,t,z,t,z,f,f,z,z,z,z,z,f,t,t,f,f,z,f,z,t,z,t,t,t,z,f,z,t,t,f,f,t,f,t,t,t,t,f,f,f,f,z,t,z,f,z,t,z,f,f,z,f,f,z,f,f,t,f,z,z,f,t,t,f,t,f,f,z,t,t,t,t,z,z,z,f,f,z,f,z,t,z,t,z,f,f,z,t,z,t,f,u])))))))))))))
theorem leg277 : Path 6993930746198614013203083731097278674217854502918293050195615986469823634036681729853949322211275768483308101505335336 cp276 cp277 :=
  verified cp276 cp277 6993930746198614013203083731097278674217854502918293050195615986469823634036681729853949322211275768483308101505335336 (by decide +kernel)
def cp278 := entry (gaps 198 (t::(gaps 132 (f::(gaps 29 (z::(gaps 16 (z::(gaps 3 (f::(gaps 16 (t::(gaps 5 [t,z,d,t,z,t,f,z,d,f,f,z,f,t,f,t,t,z,f,t,f,z,z,t,z,f,t,z,z,z,f,t,f,z,f,t,t,t,t,t,t,z,f,z,z,t,f,f,f,z,f,z,z,z,f,t,f,z,f,t,z,t,t,t,f,z,t,z,z,f,f,f,z,f,z,t,t,t,f,z,t,f,z,f,t,t,t,f,t,z,t,t,f,t,f,f,z,t,t,t,f,f,f,f,z,t,f,f,f,z,t,t,t,f,f,t,t,t,t,f,t,f,t,f,z,t,t,z,z,t,t,f,t,f,f,t,f,f,t,z,f,z,f,t,f,t,f,z,f,z,t,t,t,t,t,f,z,z,f,z,z,t,f,t,f,t,t,f,t,t,t,z,f,z,z,f,z,t,f,z,z,t,z,t,f,f,f,f,z,f,t,t,f,f,f,t,f,z,t,f,t,z,f,t,z,z,f,f,z,z,f,t,z,z,f,t,z,z,f,z,f,z,z,z,t,z,t,z,t,z,f,z,z,f,z,t,z,z,t,f,f,t,t,t,z,t,f,t,t,t,z,f,u])))))))))))))
theorem leg278 : Path 27975722984011608525221057181759287831274972335881278017809659072803500352125810911710953883045865811684836088148793548 cp277 cp278 :=
  verified cp277 cp278 27975722984011608525221057181759287831274972335881278017809659072803500352125810911710953883045865811684836088148793548 (by decide +kernel)
def cp279 := entry (gaps 199 (f::(gaps 133 (z::(gaps 29 (z::(gaps 16 (t::(gaps 3 (t::(gaps 16 (z::(gaps 5 [f,z,d,t,z,z,f,z,d,z,f,t,f,f,z,z,z,f,t,t,z,z,f,f,f,z,f,z,t,f,f,z,f,t,z,f,z,t,f,z,f,t,f,t,f,z,z,f,t,t,t,f,t,t,z,t,t,f,z,z,z,z,z,f,f,t,f,f,f,t,t,f,z,f,t,f,t,z,f,t,f,z,t,t,t,t,z,t,t,t,f,f,t,f,t,z,z,z,z,f,t,z,z,z,z,f,z,t,f,z,t,z,f,t,f,z,t,z,f,f,f,z,f,t,f,t,t,t,t,f,t,z,z,t,z,z,f,t,f,t,z,t,t,f,f,z,z,f,z,f,f,f,f,t,f,z,t,t,f,f,z,f,t,z,f,f,z,z,f,t,t,z,z,z,t,f,t,t,z,z,f,f,f,t,f,t,t,f,z,f,t,z,t,z,t,z,z,f,f,t,z,t,z,z,t,t,t,z,z,f,z,f,f,t,z,z,z,z,z,f,f,f,f,f,t,f,f,f,t,f,z,t,t,z,f,z,f,t,t,z,t,z,t,t,t,t,z,f,t,t,z,t,z,u])))))))))))))
theorem leg279 : Path 111902891935263586573292950984407324459503443667733217888261296594642497741025539204787452021238272886097102516659811742 cp278 cp279 :=
  verified cp278 cp279 111902891935263586573292950984407324459503443667733217888261296594642497741025539204787452021238272886097102516659811742 (by decide +kernel)
def cp280 := entry (gaps 200 (t::(gaps 133 (t::(gaps 30 (f::(gaps 16 (z::(gaps 3 (f::(gaps 16 (z::(gaps 5 [f,z,d,z,f,z,f,z,d,t,t,z,f,z,z,t,t,t,f,t,z,f,z,f,t,z,z,f,f,t,z,f,z,t,t,z,f,f,f,t,z,f,f,f,z,z,t,f,z,f,z,z,t,t,t,z,f,t,f,f,f,f,t,f,t,t,t,f,f,z,f,f,t,t,t,z,z,t,t,f,f,z,t,f,f,t,z,f,t,z,t,t,t,z,f,f,t,f,z,t,z,f,z,z,f,t,f,f,f,t,z,t,z,t,t,z,z,f,z,z,t,f,f,t,z,t,f,f,t,z,t,t,t,t,t,t,z,t,f,z,t,z,z,z,f,f,t,t,t,z,f,t,f,z,z,f,t,z,t,z,t,z,t,t,f,t,t,f,z,z,t,z,t,f,z,f,t,t,z,t,f,f,f,z,t,z,t,z,f,f,t,f,z,z,t,t,t,t,z,t,t,f,f,z,f,z,f,t,t,f,z,t,z,t,t,z,z,t,f,z,t,t,z,f,f,z,t,f,z,z,f,z,f,z,t,t,t,f,t,z,t,t,t,f,f,t,z,t,z,t,z,z,z,z,u])))))))))))))
theorem leg280 : Path 447611567741054346258175792341101107048053739037050929707381015819585117053893900484408789136596634446847504305475523442 cp279 cp280 :=
  verified cp279 cp280 447611567741054346258175792341101107048053739037050929707381015819585117053893900484408789136596634446847504305475523442 (by decide +kernel)
def cp281 := entry (gaps 201 (f::(gaps 134 (t::(gaps 30 (z::(gaps 16 (z::(gaps 3 (t::(gaps 16 (f::(gaps 5 [z,z,d,t,f,f,t,z,d,z,z,f,f,t,f,f,z,f,f,z,f,t,t,z,z,t,f,f,f,t,f,t,f,t,t,t,f,f,f,z,z,f,t,f,z,z,z,z,f,t,f,z,t,t,t,t,z,f,z,t,f,f,f,f,f,z,t,f,z,t,t,f,f,z,f,z,z,f,z,z,f,f,t,z,t,t,f,z,t,z,f,z,f,f,z,t,t,f,f,f,f,t,t,z,t,t,f,z,t,z,z,f,t,f,f,t,t,f,z,z,f,f,z,z,z,t,f,f,z,f,f,f,f,z,z,t,z,t,f,f,f,z,t,f,f,f,t,z,f,z,f,z,z,t,t,t,t,f,z,z,z,t,f,f,f,f,z,z,t,z,t,t,z,t,z,t,f,t,z,f,f,t,f,f,z,t,t,f,z,t,t,t,t,z,f,f,f,f,t,f,f,z,t,f,z,z,z,t,z,t,f,z,f,f,f,z,f,f,t,f,t,f,f,z,z,f,f,t,f,t,t,f,z,f,t,t,z,z,t,z,t,f,t,f,t,z,z,z,z,z,z,f,z,z,t,f,u])))))))))))))
theorem leg281 : Path 1790446270964217384997707157767876237402254920514321776983841753425372791447579749144015889346622191332771769619252877372 cp280 cp281 :=
  verified cp280 cp281 1790446270964217384997707157767876237402254920514321776983841753425372791447579749144015889346622191332771769619252877372 (by decide +kernel)
def cp282 := entry (gaps 202 (t::(gaps 134 (z::(gaps 30 (f::(gaps 17 (f::(gaps 2 (t::(gaps 17 (f::(gaps 4 (t::(gaps 2 [z,f,f,f,z,d,f,t,t,z,f,f,z,z,f,z,z,f,t,t,f,f,z,t,t,f,f,t,f,t,t,t,f,f,f,z,t,z,t,f,z,t,z,f,f,z,z,t,t,f,f,t,t,f,f,t,t,f,f,z,f,z,z,f,z,z,t,t,t,t,t,t,t,z,f,f,f,f,f,f,f,z,t,z,z,f,f,z,f,z,z,f,f,f,z,z,f,f,t,z,z,f,f,z,f,f,z,f,f,z,f,f,t,z,z,t,f,z,z,z,f,f,t,z,t,f,t,t,f,f,t,z,f,t,f,f,t,f,t,z,t,z,t,t,f,z,f,z,f,t,f,z,f,t,z,z,f,z,f,t,t,t,t,t,f,f,t,t,f,f,f,f,z,t,f,z,z,z,z,z,z,z,t,f,z,f,t,z,f,z,f,f,t,f,f,t,t,t,z,f,z,f,t,f,z,f,z,z,z,z,f,t,f,f,f,t,z,f,f,f,z,f,z,f,t,z,z,f,t,f,f,z,z,t,t,t,t,f,z,f,f,z,z,f,z,z,z,z,f,f,z,t,z,f,u])))))))))))))))
theorem leg282 : Path 5801581779775811683021937085753652839290116472489995264258642438342152164240635982987578937448861536719854991628670597340 cp281 cp282 :=
  verified cp281 cp282 5801581779775811683021937085753652839290116472489995264258642438342152164240635982987578937448861536719854991628670597340 (by decide +kernel)
def cp283 := entry (gaps 203 (f::(gaps 135 (f::(gaps 30 (t::(gaps 17 (f::(gaps 2 (t::(gaps 17 (f::(gaps 4 (f::(gaps 2 [z,t,t,f,z,d,f,z,f,f,z,t,f,z,z,z,f,f,f,z,t,z,f,f,z,f,t,t,t,f,z,f,f,z,f,f,f,z,z,t,z,t,z,f,f,f,z,f,z,t,z,z,t,z,t,f,z,f,t,z,z,f,z,t,t,z,z,t,t,t,f,z,z,f,t,z,t,z,z,t,f,t,f,t,z,f,f,z,f,t,f,t,z,f,z,f,f,t,t,t,t,t,t,f,f,z,z,z,z,f,t,f,z,z,z,t,f,z,t,t,f,z,t,t,t,t,z,t,f,t,f,z,f,z,z,f,z,z,t,f,f,z,t,z,z,f,f,z,f,t,z,f,z,z,t,f,f,f,z,t,f,t,t,z,z,z,f,t,f,f,f,f,t,z,f,t,f,z,t,f,t,z,f,z,f,z,z,t,z,t,f,f,z,z,t,t,z,t,t,z,f,z,t,t,z,z,t,t,z,f,t,t,z,z,t,t,t,f,t,z,z,t,z,z,t,t,t,t,z,z,z,t,f,z,z,z,z,f,t,f,t,z,z,f,f,z,z,z,f,t,f,t,t,f,z,u])))))))))))))))
theorem leg283 : Path 21846123815022188875118856797696759246841562680392689213357775160203121132069896597827094290609543158798175203261357704604 cp282 cp283 :=
  verified cp282 cp283 21846123815022188875118856797696759246841562680392689213357775160203121132069896597827094290609543158798175203261357704604 (by decide +kernel)
def cp284 := entry (gaps 204 (t::(gaps 136 (f::(gaps 30 (t::(gaps 16 (z::(gaps 3 (t::(gaps 17 (f::(gaps 4 (f::(gaps 2 [t,z,t,f,z,d,t,t,z,z,z,f,f,z,t,f,t,f,f,f,z,z,t,t,t,t,f,t,f,z,f,f,t,f,t,t,t,t,f,t,z,t,t,z,f,t,f,z,f,t,z,f,t,f,t,f,z,t,f,f,z,t,f,t,f,f,t,f,z,z,t,t,t,f,z,f,z,z,f,t,f,f,z,z,z,f,t,f,t,t,t,z,t,z,t,z,t,t,f,z,f,z,z,z,z,f,t,t,t,t,t,t,t,t,t,t,t,f,f,t,f,z,f,t,t,t,z,t,t,t,f,t,z,f,t,f,z,t,t,f,f,t,f,f,t,t,f,z,f,t,t,z,z,z,f,f,z,z,f,f,z,f,t,f,t,t,z,z,f,f,f,f,f,f,t,z,t,t,f,t,z,f,f,f,z,z,z,f,f,z,f,t,f,t,z,z,t,t,z,t,f,z,f,z,t,t,t,z,f,z,t,f,z,f,f,z,t,f,f,f,t,t,f,t,z,f,f,f,f,z,z,t,f,z,t,z,z,z,z,f,f,t,z,f,t,f,z,z,f,z,f,f,t,f,t,t,f,u])))))))))))))))
theorem leg284 : Path 87384460236083247594271682942751392415265090650691405328589398856414742242372524828636416999695513811359860371761800007000 cp283 cp284 :=
  verified cp283 cp284 87384460236083247594271682942751392415265090650691405328589398856414742242372524828636416999695513811359860371761800007000 (by decide +kernel)
def cp285 := entry (gaps 205 (f::(gaps 137 (z::(gaps 30 (f::(gaps 16 (t::(gaps 3 (z::(gaps 17 (z::(gaps 4 (z::(gaps 2 [t,z,z,t,z,d,f,z,t,t,z,t,f,z,f,t,t,f,t,t,f,z,t,f,t,z,z,f,f,f,z,f,f,f,z,z,f,z,t,f,f,z,t,z,t,z,f,t,z,z,z,t,t,z,f,f,f,t,z,z,z,z,t,t,t,t,z,t,t,z,f,t,t,z,t,z,f,t,t,t,z,f,z,t,t,z,t,f,t,z,f,z,f,z,t,t,t,f,z,t,z,t,t,z,t,z,t,z,f,f,t,z,z,t,f,f,t,z,t,z,z,f,f,f,t,t,f,z,f,t,t,f,t,f,t,f,f,f,t,t,f,f,z,t,t,z,f,f,f,t,f,t,t,t,t,t,f,z,z,f,f,f,z,t,t,f,z,f,f,z,f,f,z,f,f,z,f,t,z,z,z,z,t,t,z,t,t,t,z,t,f,t,z,z,t,t,z,f,t,f,z,f,z,z,f,z,z,z,z,z,f,z,t,f,f,z,t,z,z,f,t,t,z,z,t,f,f,f,z,f,z,t,f,z,f,z,f,t,t,z,t,t,t,f,z,f,t,z,f,f,f,t,z,f,f,t,f,f,u])))))))))))))))
theorem leg285 : Path 349537805920327482470882987522969925088959202531886269789515617379107653241446028460833817038590265512035013845714347519602 cp284 cp285 :=
  verified cp284 cp285 349537805920327482470882987522969925088959202531886269789515617379107653241446028460833817038590265512035013845714347519602 (by decide +kernel)
def cp286 := entry (gaps 206 (t::(gaps 137 (t::(gaps 31 (t::(gaps 16 (z::(gaps 3 (t::(gaps 17 (f::(gaps 4 (t::(gaps 2 [z,t,z,t,z,d,z,z,t,t,t,t,t,z,f,z,z,t,t,z,f,t,f,z,t,f,z,f,z,t,t,t,f,f,f,z,z,t,z,t,z,t,t,t,f,f,f,z,z,f,z,f,t,z,z,f,t,f,z,z,t,t,f,t,f,f,f,z,z,z,z,t,z,t,z,t,t,t,t,t,z,t,t,t,t,f,f,z,t,f,t,t,z,t,z,t,z,z,f,f,t,f,t,f,t,t,t,t,z,z,t,t,f,f,t,z,z,t,z,f,z,t,f,f,t,z,f,t,f,f,t,f,z,f,z,t,t,f,f,z,z,f,f,f,z,t,f,f,t,t,z,z,f,t,f,z,t,t,t,t,f,t,f,z,z,f,t,f,t,t,t,z,t,t,t,f,t,z,t,t,t,z,f,f,t,f,f,f,t,z,f,z,z,z,f,z,t,f,t,t,f,z,z,t,t,t,z,t,z,f,t,z,t,z,t,z,t,t,z,t,f,t,t,t,z,z,t,f,t,z,f,t,f,z,z,t,f,t,f,z,z,f,t,f,t,f,z,z,t,t,t,z,z,t,t,z,f,z,f,u])))))))))))))))
theorem leg286 : Path 1398151223681309929847696034217034832986917733638449970708115264905892621954847976480558569832020115299044898777149474421648 cp285 cp286 :=
  verified cp285 cp286 1398151223681309929847696034217034832986917733638449970708115264905892621954847976480558569832020115299044898777149474421648 (by decide +kernel)
def cp287 := entry (gaps 207 (f::(gaps 138 (t::(gaps 31 (f::(gaps 16 (z::(gaps 3 (f::(gaps 17 (t::(gaps 4 (f::(gaps 2 [z,t,f,t,z,d,t,f,f,f,t,f,f,f,z,f,f,f,t,z,z,f,t,z,t,z,z,f,f,f,z,t,f,t,f,t,f,f,f,z,z,t,t,f,f,t,z,z,f,z,z,t,t,t,t,f,t,f,z,z,f,t,f,f,z,t,z,t,f,z,t,t,t,z,f,t,t,t,z,f,t,t,t,f,z,f,t,f,f,f,z,z,t,f,f,t,f,z,z,t,t,z,f,f,z,z,f,t,z,z,z,z,f,t,f,z,f,z,t,f,f,t,f,z,z,t,t,t,t,t,t,f,f,f,z,z,f,z,f,z,t,f,f,f,z,f,z,t,z,f,z,z,z,z,z,z,z,t,f,f,f,f,f,z,t,z,z,f,f,z,f,t,z,z,z,t,t,z,t,z,t,f,f,t,t,t,t,f,t,z,t,z,z,t,t,t,z,z,z,f,f,f,t,z,z,f,f,t,z,z,t,t,t,t,f,f,t,f,z,f,t,f,f,f,t,z,f,t,f,t,f,z,t,z,t,t,z,z,f,t,z,z,z,f,f,f,t,z,t,f,t,z,f,t,f,z,t,f,f,z,u])))))))))))))))
theorem leg287 : Path 5592604894725239719354948220993294464578751858064704774382512749964442722968561589798421476092869234787503130634302018865038 cp286 cp287 :=
  verified cp286 cp287 5592604894725239719354948220993294464578751858064704774382512749964442722968561589798421476092869234787503130634302018865038 (by decide +kernel)
def cp288 := entry (gaps 208 (t::(gaps 138 (z::(gaps 31 (z::(gaps 17 (t::(gaps 3 (t::(gaps 17 (f::(gaps 4 (z::(gaps 2 [z,z,t,f,z,d,z,z,t,z,f,z,t,f,z,z,t,t,f,f,t,t,t,z,t,z,f,z,f,f,f,t,z,t,z,z,t,t,f,t,z,t,z,z,t,f,t,f,t,f,t,f,f,f,z,t,t,z,t,t,t,z,t,f,f,f,z,z,t,t,t,f,f,t,z,f,f,f,f,z,z,f,t,t,z,f,z,t,z,z,z,t,z,f,f,z,t,f,z,z,z,t,f,f,f,f,z,t,f,t,f,f,t,t,f,f,z,t,z,f,t,z,f,z,t,z,t,t,f,f,t,f,t,t,z,f,z,z,t,t,z,f,t,f,z,z,f,f,t,z,f,t,f,t,f,z,z,t,t,f,t,t,t,t,z,t,z,f,t,t,t,f,z,t,z,t,t,z,t,f,t,f,t,z,f,f,t,z,z,f,z,t,z,f,z,f,t,z,t,t,f,f,t,f,t,t,t,t,z,t,z,f,t,t,z,t,z,f,t,t,f,f,t,f,t,t,z,t,f,z,f,t,z,f,f,t,z,z,f,z,z,z,z,f,t,t,z,z,z,f,f,z,t,z,f,t,t,z,z,t,t,f,u])))))))))))))))
theorem leg288 : Path 22370419578695740094860217644410465585508740165111267921230136001530370661785404250424830721719844223557561935843569616493532 cp287 cp288 :=
  verified cp287 cp288 22370419578695740094860217644410465585508740165111267921230136001530370661785404250424830721719844223557561935843569616493532 (by decide +kernel)
def cp289 := entry (gaps 209 (f::(gaps 139 (f::(gaps 31 (t::(gaps 17 (t::(gaps 3 (z::(gaps 17 (z::(gaps 4 (f::(gaps 2 [f,z,f,z,z,d,z,t,z,z,z,f,t,t,f,f,f,z,t,f,t,z,f,t,t,t,t,z,t,z,t,z,f,t,z,z,t,z,z,f,t,z,t,f,t,z,f,f,f,f,f,f,z,z,z,z,t,t,z,t,f,t,t,f,f,f,t,z,z,z,t,t,z,f,t,z,t,t,f,f,t,z,t,f,z,t,t,z,f,f,t,f,t,f,f,z,z,t,z,z,t,z,z,z,f,f,z,t,t,f,z,z,z,z,f,f,f,z,t,t,f,t,t,t,t,f,f,t,f,t,z,z,f,t,t,t,z,t,t,t,f,t,t,t,z,t,z,f,z,t,f,t,t,z,z,z,f,t,z,z,f,t,t,z,t,t,t,f,z,z,f,z,z,f,z,z,z,f,t,t,z,t,z,z,f,f,z,t,t,f,f,f,t,z,z,z,t,t,f,z,f,t,t,t,t,z,z,t,f,f,f,f,z,t,t,f,t,f,z,z,z,f,z,z,z,t,t,f,f,f,f,z,f,z,f,f,z,z,f,f,z,t,t,z,z,t,z,f,z,f,t,f,t,t,f,z,t,z,f,t,f,f,f,u])))))))))))))))
theorem leg289 : Path 89481678314577741596881295338079150069228693393297520508620624587599723327679508899028565674074277571443800502257625751145790 cp288 cp289 :=
  verified cp288 cp289 89481678314577741596881295338079150069228693393297520508620624587599723327679508899028565674074277571443800502257625751145790 (by decide +kernel)
def cp290 := entry (gaps 210 (t::(gaps 140 (f::(gaps 30 (z::(gaps 18 (f::(gaps 3 (f::(gaps 17 (z::(gaps 4 (f::(gaps 2 [f,z,f,t,z,d,f,z,t,z,z,f,z,z,t,f,f,z,z,f,f,z,z,t,f,z,z,f,z,f,f,t,f,z,t,z,t,t,z,f,f,z,z,t,t,f,t,z,z,t,f,t,f,z,t,f,z,f,f,f,t,t,t,f,z,t,f,z,t,f,t,t,f,f,z,z,t,f,f,t,z,z,z,f,f,z,f,f,z,f,f,z,t,z,f,z,z,t,f,t,f,t,f,f,f,f,f,t,f,z,t,f,f,z,f,t,t,z,z,t,t,t,f,z,z,z,t,t,t,t,t,t,t,t,z,z,z,t,t,z,z,t,f,f,t,f,t,z,f,f,z,z,f,z,z,f,f,z,t,t,z,z,t,f,f,f,t,f,t,f,t,t,z,t,f,z,f,f,t,z,z,f,t,z,z,f,f,f,z,t,z,t,z,t,t,f,z,f,z,f,f,t,z,f,f,t,f,f,f,f,f,t,f,t,z,z,f,f,t,f,f,f,z,t,f,f,z,z,f,t,t,f,t,t,t,t,f,t,z,t,f,f,f,z,f,t,t,f,f,f,z,f,f,t,f,t,t,t,f,z,f,z,z,f,u])))))))))))))))
theorem leg290 : Path 357926713256669216129342078051804973606075456331311759564879757379424510165992313212598520563000196294791269494648173770311178 cp289 cp290 :=
  verified cp289 cp290 357926713256669216129342078051804973606075456331311759564879757379424510165992313212598520563000196294791269494648173770311178 (by decide +kernel)
def cp291 := entry (gaps 211 (f::(gaps 141 (z::(gaps 30 (f::(gaps 18 (z::(gaps 3 (z::(gaps 17 (z::(gaps 4 (z::(gaps 2 [f,z,t,z,z,d,t,f,z,z,f,f,z,f,z,f,z,z,t,z,t,f,f,z,f,z,t,f,t,z,f,t,t,z,t,z,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,f,z,z,z,z,z,f,z,f,t,t,t,z,z,f,t,z,z,t,z,t,t,z,t,t,f,t,t,z,f,z,t,f,f,t,f,f,f,f,z,z,z,z,z,t,z,z,z,z,t,t,t,t,z,t,z,t,z,t,z,z,f,f,z,f,z,z,f,t,t,f,f,z,f,t,f,t,t,t,z,f,z,z,t,t,z,t,f,t,t,t,f,t,t,z,t,f,f,f,t,t,z,t,f,t,f,f,z,z,f,t,f,f,t,z,f,f,t,t,z,f,f,f,t,t,t,t,f,z,t,t,t,t,t,f,f,z,z,z,t,t,f,z,z,f,f,z,z,t,t,f,z,f,t,f,t,z,f,f,z,f,f,t,t,z,t,z,t,f,z,f,f,t,t,z,t,f,t,f,f,t,z,f,z,t,z,z,z,f,t,t,f,f,z,t,f,z,z,t,f,t,z,f,f,t,t,f,t,f,f,z,f,z,u])))))))))))))))
theorem leg291 : Path 1431706853025035114259185208906708267753462508083368715789916270865946221182702553976590725407631506038343004671930874505501448 cp290 cp291 :=
  verified cp290 cp291 1431706853025035114259185208906708267753462508083368715789916270865946221182702553976590725407631506038343004671930874505501448 (by decide +kernel)
def cp292 := entry (gaps 212 (t::(gaps 141 (t::(gaps 31 (f::(gaps 18 (z::(gaps 3 (f::(gaps 17 (f::(gaps 4 (t::(gaps 2 [f,f,t,t,z,d,t,z,z,f,f,z,z,f,z,t,t,t,z,f,f,z,f,t,f,f,f,f,z,t,f,t,z,z,z,f,z,z,z,f,t,f,f,f,z,z,f,z,f,t,t,z,z,z,t,f,z,z,z,z,t,t,t,z,z,f,t,z,f,z,f,t,f,f,t,z,z,t,f,f,f,z,z,t,t,t,z,f,t,z,f,f,f,z,t,t,f,f,t,f,f,f,t,f,z,t,f,f,t,z,f,f,f,t,t,f,z,z,t,z,z,f,t,z,f,f,t,f,z,z,t,f,t,z,t,t,z,t,z,t,t,t,f,z,z,f,z,t,z,t,t,t,z,z,t,f,f,f,t,z,z,f,z,t,f,z,z,t,t,f,z,t,t,z,z,f,z,z,t,z,t,z,f,t,f,f,f,t,z,f,z,f,f,z,f,t,t,f,z,t,f,z,z,f,z,t,f,z,f,z,f,f,f,t,t,z,z,z,z,f,t,t,z,f,t,f,t,f,f,z,f,z,t,f,z,t,t,f,z,z,f,t,f,f,z,t,t,z,t,z,t,z,f,z,t,t,z,t,f,f,f,z,t,f,f,t,f,u])))))))))))))))
theorem leg292 : Path 5726827412100140457000044857770991926828076898008641472106919987531186236396169674048696032327622522274030362927613573561560448 cp291 cp292 :=
  verified cp291 cp292 5726827412100140457000044857770991926828076898008641472106919987531186236396169674048696032327622522274030362927613573561560448 (by decide +kernel)
def cp293 := entry (gaps 213 (f::(gaps 142 (t::(gaps 31 (f::(gaps 18 (f::(gaps 3 (z::(gaps 17 (z::(gaps 4 (t::(gaps 2 [z,t,z,t,z,d,t,z,z,t,t,z,f,t,f,z,t,f,z,z,z,f,t,f,t,t,z,t,t,f,f,t,t,z,t,z,t,z,f,t,z,f,t,z,f,z,t,f,t,t,z,f,t,t,t,z,t,f,f,f,z,f,f,t,t,z,t,t,t,f,f,z,t,f,f,f,t,t,f,f,f,f,t,t,f,f,f,t,t,z,z,z,z,z,z,t,z,z,t,z,f,t,t,f,z,t,z,f,f,f,t,t,z,t,z,f,z,t,t,f,f,f,z,t,f,f,f,t,f,f,z,f,z,z,z,z,z,t,z,f,z,z,f,f,t,t,z,f,t,f,f,f,t,z,f,f,z,z,z,t,z,f,f,z,t,f,z,t,f,t,z,f,t,f,f,f,t,z,f,f,t,z,f,z,z,t,t,t,f,t,f,z,t,z,z,t,z,f,f,f,z,f,t,t,t,z,f,f,t,t,t,f,t,z,f,t,z,z,z,t,f,t,t,z,t,z,z,z,f,f,f,f,z,t,z,z,t,z,t,z,f,t,z,z,t,t,f,z,z,z,z,z,t,f,t,f,z,z,f,z,z,t,t,z,z,f,f,f,u])))))))))))))))
theorem leg293 : Path 22907309648400561827963483453228126563126534457709732497374934783469036551921833180562391171817775875266427353211401960179168094 cp292 cp293 :=
  verified cp292 cp293 22907309648400561827963483453228126563126534457709732497374934783469036551921833180562391171817775875266427353211401960179168094 (by decide +kernel)
def cp294 := entry (gaps 214 (t::(gaps 142 (z::(gaps 32 (f::(gaps 18 (z::(gaps 2 (z::(gaps 17 (f::(gaps 4 (t::(gaps 2 [f,z,d,z,t,f,z,d,t,t,t,f,t,t,t,t,f,t,f,f,f,f,f,f,t,z,t,t,t,t,z,t,z,z,t,f,z,z,t,t,f,z,z,z,f,f,z,t,t,t,f,t,t,f,t,z,f,f,t,z,f,z,t,z,f,z,t,z,t,t,z,t,f,f,z,f,f,z,t,t,t,t,f,z,t,t,t,f,t,z,f,f,t,z,f,f,f,f,f,t,t,z,t,f,t,f,f,z,t,z,z,t,t,t,z,f,f,t,t,t,z,f,f,f,f,z,f,z,f,f,z,f,z,f,t,z,f,z,t,z,z,z,z,f,z,f,t,z,z,f,z,z,z,t,t,t,z,z,t,z,t,z,t,f,t,t,z,z,t,t,z,t,f,z,f,t,z,z,t,z,f,f,z,f,f,f,t,z,f,f,z,t,f,f,t,f,t,z,f,f,f,f,f,z,t,z,f,t,t,f,f,z,f,f,f,z,f,t,t,z,z,z,t,f,f,t,f,t,t,f,f,f,t,t,t,z,f,f,t,f,t,t,f,t,t,z,t,f,f,t,z,z,z,z,t,z,f,f,t,z,f,f,z,t,f,z,f,f,t,t,z,u])))))))))))))))
theorem leg294 : Path 62866069514300495529686428169752053811126665902491987249400696010556581647960912371208584758430819190841850881929896894737395610 cp293 cp294 :=
  verified cp293 cp294 62866069514300495529686428169752053811126665902491987249400696010556581647960912371208584758430819190841850881929896894737395610 (by decide +kernel)
def cp295 := entry (gaps 215 (f::(gaps 143 (f::(gaps 32 (t::(gaps 18 (z::(gaps 2 (f::(gaps 17 (f::(gaps 4 (z::(gaps 2 [f,z,d,z,t,f,z,d,z,t,z,z,f,z,z,t,t,f,t,z,z,f,f,t,f,f,f,f,f,f,f,t,t,z,t,t,f,f,t,f,t,f,t,t,f,f,f,t,t,f,f,t,t,f,z,t,f,f,f,z,z,f,z,z,t,t,f,f,t,t,z,f,f,f,t,t,z,f,f,t,f,t,z,t,t,z,z,f,f,f,f,z,t,f,z,f,z,f,f,t,t,f,z,f,t,z,f,f,f,t,f,t,t,z,z,f,t,f,f,f,f,z,f,z,z,f,f,f,z,t,f,t,f,t,t,t,f,z,t,f,f,f,f,f,z,z,t,f,z,z,f,t,t,z,z,t,t,f,t,t,f,f,t,z,f,z,t,z,t,f,z,f,t,z,t,f,z,f,z,z,f,f,f,t,f,t,t,f,f,f,z,z,f,t,z,z,z,t,z,t,f,f,t,z,f,f,z,t,t,z,f,z,z,t,t,f,z,t,f,z,f,f,z,f,t,t,t,z,f,z,f,t,z,t,z,t,z,z,f,z,f,t,f,z,t,z,z,f,z,f,z,f,z,z,t,t,f,t,z,z,t,t,f,t,z,t,f,t,z,t,z,z,u])))))))))))))))
theorem leg295 : Path 222701108977900230336578207035847762803127191681621006257503740649124208838416566735653716657173721267959393874097932536774550046 cp294 cp295 :=
  verified cp294 cp295 222701108977900230336578207035847762803127191681621006257503740649124208838416566735653716657173721267959393874097932536774550046 (by decide +kernel)
def cp296 := entry (gaps 216 (t::(gaps 144 (f::(gaps 32 (t::(gaps 17 (z::(gaps 3 (f::(gaps 17 (z::(gaps 4 (z::(gaps 2 [f,z,d,t,z,f,z,d,f,t,z,z,f,t,f,f,t,z,t,f,t,z,f,z,f,t,f,t,t,f,t,z,t,z,f,t,z,z,f,z,f,z,f,z,t,t,f,f,f,t,f,t,z,f,f,f,z,z,z,z,z,t,t,f,f,z,z,f,f,f,t,z,f,f,z,t,f,f,z,f,z,t,z,f,t,f,t,z,z,t,f,t,z,t,f,f,z,z,z,f,f,f,f,z,t,z,z,f,t,z,z,z,z,f,z,t,t,t,z,f,f,t,z,z,f,f,f,f,t,f,t,f,f,f,t,f,z,t,f,t,z,f,f,z,f,t,z,t,f,t,z,t,f,t,t,f,z,t,f,t,z,t,z,z,t,t,z,t,t,z,t,t,f,f,z,t,t,f,t,z,z,f,t,f,z,f,f,z,z,t,z,f,f,t,t,t,f,z,f,t,t,f,z,t,z,f,z,f,t,t,t,t,f,f,f,f,f,f,z,t,f,z,z,t,t,z,f,z,f,z,t,t,t,t,z,f,f,f,f,z,f,z,f,f,t,t,z,f,f,f,f,f,f,z,t,f,f,f,z,f,t,f,f,f,z,z,f,f,z,z,z,f,t,f,u])))))))))))))))
theorem leg296 : Path 890804142108948125680268849514365258869824398546624929793917501835228491839906290510393944091861660853223621752302272624303953958 cp295 cp296 :=
  verified cp295 cp296 890804142108948125680268849514365258869824398546624929793917501835228491839906290510393944091861660853223621752302272624303953958 (by decide +kernel)
def cp297 := entry (gaps 217 (f::(gaps 145 (z::(gaps 32 (t::(gaps 17 (z::(gaps 3 (z::(gaps 17 (f::(gaps 4 (f::(gaps 2 [t,z,d,f,t,f,z,d,f,z,f,f,z,z,z,t,t,f,f,z,t,t,f,z,z,f,t,f,z,z,z,t,f,z,f,t,t,z,f,f,t,t,z,t,f,z,z,z,t,t,f,t,z,z,t,f,t,t,t,t,t,f,t,f,t,z,z,z,t,t,f,f,z,t,t,t,t,f,t,t,f,f,z,t,f,t,z,z,z,z,f,t,f,t,f,z,z,z,t,z,f,t,f,t,z,z,z,z,f,z,f,z,f,f,z,z,z,z,z,z,f,f,f,t,f,f,t,z,t,z,z,z,z,f,f,f,t,t,f,z,f,z,f,t,z,t,f,f,z,z,z,t,z,z,f,f,f,z,f,f,t,f,t,z,t,t,f,t,f,z,z,z,z,t,t,z,t,f,t,z,z,z,z,t,f,f,f,z,z,f,f,t,t,t,f,f,z,f,z,z,f,z,t,f,f,z,z,z,f,f,z,f,z,z,z,z,t,f,f,t,z,z,t,t,z,t,z,f,z,z,z,f,t,t,f,z,f,z,z,f,f,f,f,f,z,t,z,t,t,t,t,t,t,f,t,z,z,z,t,f,z,f,z,z,t,z,f,t,f,z,z,f,z,f,f,u])))))))))))))))
theorem leg297 : Path 3563216274633139707055031419428435243136613226006640623939572545520180273230356694324382053991471467348818645226320432383744428418 cp296 cp297 :=
  verified cp296 cp297 3563216274633139707055031419428435243136613226006640623939572545520180273230356694324382053991471467348818645226320432383744428418 (by decide +kernel)
def cp298 := entry (gaps 218 (t::(gaps 145 (t::(gaps 33 (f::(gaps 17 (t::(gaps 3 (z::(gaps 17 (t::(gaps 4 (t::(gaps 2 [z,z,d,z,t,t,z,d,z,f,f,f,f,t,z,z,z,t,z,f,t,z,f,t,t,t,z,z,t,f,t,t,t,z,t,f,t,f,f,z,z,z,t,f,t,z,f,f,t,z,f,f,t,t,z,t,f,t,t,t,f,f,f,z,f,t,z,z,f,z,t,z,t,z,t,z,z,z,f,t,f,z,t,t,z,t,t,f,z,z,t,z,t,z,z,t,f,f,z,z,f,z,z,t,z,z,f,f,f,t,t,z,z,f,t,t,t,z,f,f,t,t,z,f,z,f,f,t,f,z,f,z,t,z,t,t,f,f,t,z,t,t,t,z,t,f,t,f,f,t,t,z,t,t,t,f,f,t,f,t,t,t,z,z,z,z,z,f,f,t,z,f,f,z,t,f,z,f,t,z,z,t,t,t,t,t,f,z,z,z,f,f,t,f,f,t,z,z,z,z,z,z,t,t,f,z,t,f,f,f,t,t,t,t,t,t,z,t,t,z,z,t,z,t,t,f,f,f,z,t,z,z,z,t,t,z,z,t,z,z,t,t,t,f,f,t,t,t,f,t,t,t,t,f,f,z,f,z,t,z,t,f,f,z,t,t,f,z,f,t,z,f,f,f,t,z,u])))))))))))))))
theorem leg298 : Path 14252865098532558828182548996389359640900221214477933103320279257628750616424913589969984403187996559900034092114381685034589419192 cp297 cp298 :=
  verified cp297 cp298 14252865098532558828182548996389359640900221214477933103320279257628750616424913589969984403187996559900034092114381685034589419192 (by decide +kernel)
def cp299 := entry (gaps 219 (f::(gaps 146 (t::(gaps 33 (t::(gaps 17 (f::(gaps 3 (z::(gaps 17 (f::(gaps 4 (z::(gaps 2 [t,z,d,z,f,t,z,d,f,f,t,z,t,t,t,z,t,f,z,f,z,t,t,f,z,z,f,t,t,z,f,t,f,z,t,f,z,z,z,z,t,t,z,f,z,f,f,f,f,t,t,f,f,f,f,t,t,f,f,f,z,z,t,t,t,f,z,z,f,z,z,t,t,f,t,t,t,f,t,z,z,t,f,f,z,t,t,z,f,z,z,t,f,z,t,z,f,f,t,f,t,z,t,f,f,t,t,f,f,z,t,t,f,z,f,f,f,t,z,t,f,t,z,f,z,f,t,t,t,z,t,t,f,t,z,z,t,f,f,f,f,z,f,f,t,t,t,t,t,t,f,t,t,z,f,f,t,f,f,f,f,f,z,f,z,f,f,z,t,z,z,z,f,z,z,t,t,f,f,z,z,f,f,z,t,t,z,f,z,t,t,t,z,z,z,z,t,t,f,t,f,f,f,z,z,f,f,t,z,t,f,z,f,t,t,t,t,f,f,z,f,z,f,z,f,z,t,t,z,f,z,z,z,t,t,f,t,t,t,t,f,f,t,z,z,f,t,t,f,f,t,t,t,f,z,t,f,f,t,t,t,z,z,t,t,f,f,t,f,z,z,t,t,t,z,z,z,u])))))))))))))))
theorem leg299 : Path 57011460394130235312692619304233057231954653168363103020843106101825170636957921090507019147073373978295173310726101105088368318334 cp298 cp299 :=
  verified cp298 cp299 57011460394130235312692619304233057231954653168363103020843106101825170636957921090507019147073373978295173310726101105088368318334 (by decide +kernel)
def cp300 := entry (gaps 220 (t::(gaps 146 (z::(gaps 34 (z::(gaps 16 (z::(gaps 4 (f::(gaps 17 (f::(gaps 3 (f::(gaps 3 [z,z,z,d,f,z,z,d,t,t,t,z,z,f,t,z,t,z,t,f,f,t,z,t,t,z,z,t,f,f,t,t,z,z,f,t,f,f,f,z,f,f,t,t,f,t,z,t,t,z,z,t,f,f,z,t,z,z,f,t,t,f,t,t,t,z,z,f,f,f,t,t,f,z,t,t,z,f,f,f,f,t,t,f,z,z,t,z,z,t,f,f,f,t,f,f,f,t,t,t,z,z,t,z,f,z,f,t,f,t,f,f,t,z,t,f,f,f,f,t,t,f,z,z,f,f,t,t,t,z,z,z,t,t,t,f,z,t,t,t,t,t,t,t,t,z,f,f,t,f,f,z,t,t,z,t,t,f,z,z,t,f,f,f,f,t,z,f,t,t,z,f,t,t,z,z,t,f,f,t,t,t,f,t,f,f,t,z,f,f,z,z,f,z,z,t,z,z,z,f,z,t,t,z,t,t,z,t,z,t,f,z,z,z,t,t,f,z,z,t,f,t,t,f,z,z,f,f,t,z,t,t,t,f,t,t,t,t,t,f,f,z,f,t,z,f,z,t,f,z,f,t,t,f,t,t,z,z,f,t,t,z,f,t,f,f,z,f,f,t,z,t,f,t,z,f,z,t,f,u])))))))))))))))
theorem leg300 : Path 183906220947142933404721461646254614751976292532883465848693396195243441748543565467661067037845058878292390090925406541777619905848 cp299 cp300 :=
  verified cp299 cp300 183906220947142933404721461646254614751976292532883465848693396195243441748543565467661067037845058878292390090925406541777619905848 (by decide +kernel)
def cp301 := entry (gaps 221 (f::(gaps 147 (f::(gaps 34 (f::(gaps 16 (t::(gaps 4 (f::(gaps 17 (z::(gaps 3 (t::(gaps 3 [f,z,z,d,t,z,z,d,f,f,f,f,t,z,t,f,f,f,t,t,t,t,z,f,t,f,z,t,f,f,z,z,z,f,t,t,f,z,t,z,z,t,z,z,z,t,z,z,f,f,t,t,t,z,t,z,z,f,f,z,f,t,z,f,z,f,t,f,t,z,z,t,z,t,z,z,t,z,t,z,z,z,z,t,z,t,f,t,f,z,f,f,z,z,f,z,f,z,z,f,z,z,f,f,z,t,z,z,t,f,z,f,z,f,f,z,f,z,t,f,f,f,f,t,f,z,f,t,t,f,t,t,z,z,z,t,f,t,t,f,z,t,f,z,t,t,z,f,z,z,z,f,t,z,t,t,z,t,t,z,f,t,t,t,t,f,f,f,z,t,z,z,t,z,f,t,t,z,f,f,f,f,f,t,z,z,z,t,f,f,z,f,f,z,z,f,f,t,f,z,z,f,f,t,f,z,t,f,z,t,f,z,t,t,f,f,z,f,z,t,z,t,z,t,f,t,t,f,t,f,z,f,t,f,t,z,f,z,z,f,z,t,f,t,t,f,f,t,z,t,f,z,t,f,f,t,z,f,f,z,t,z,t,z,f,z,t,f,t,z,z,z,f,f,z,t,f,t,z,f,u])))))))))))))))
theorem leg301 : Path 691485263159193725772836831014340844832062849990964917160094556552279428854374059377484949733435923848894989893028817097231208558498 cp300 cp301 :=
  verified cp300 cp301 691485263159193725772836831014340844832062849990964917160094556552279428854374059377484949733435923848894989893028817097231208558498 (by decide +kernel)
def cp302 := Y (gaps 221 (f::(gaps 147 (f::(gaps 34 (f::(gaps 16 (t::(gaps 4 (f::(gaps 17 (z::(gaps 3 (t::(gaps 3 [f,z,z,d,t,z,z,d,f,f,f,f,t,z,t,f,f,f,t,t,t,t,z,f,t,f,z,t,f,f,z,z,z,f,t,t,f,z,t,z,z,t,z,z,z,t,z,z,f,f,t,t,t,z,t,z,z,f,f,z,f,t,z,f,z,f,t,f,t,z,z,t,z,t,z,z,t,z,t,z,z,z,z,t,z,t,f,t,f,z,f,f,z,z,f,z,f,z,z,f,z,z,f,f,z,t,z,z,t,f,z,f,z,f,f,z,f,z,t,f,f,f,f,t,f,z,f,t,t,f,t,t,z,z,z,t,f,t,t,f,z,t,f,z,t,t,z,f,z,z,z,f,t,z,t,t,z,t,t,z,f,t,t,t,t,f,f,f,z,t,z,z,t,z,f,t,t,z,f,f,f,f,f,t,z,z,z,t,f,f,z,f,f,z,z,f,f,t,f,z,z,f,f,t,f,z,t,f,z,t,f,z,t,t,f,f,z,f,z,t,z,t,z,t,f,t,t,f,t,f,z,f,t,f,t,z,f,z,z,f,z,t,f,t,t,f,f,t,z,t,f,z,t,f,f,t,z,f,f,z,t,z,t,z,f,z,t,f,t,z,z,z,f,f,z,t,f,t,z,f,u]))))))))))))))) [f,f,d,f,f,t,d]
theorem leg302 : Path 20 cp301 cp302 :=
  Path.of_run rfl
def cp303 := A (z::d::t::(gaps 222 (t::(gaps 147 (z::(gaps 34 (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u])))))))))))))))) [t,d]
theorem leg303 : Path 553188210527354980618269464811472675865650279992771933728075645238075023115695171519865384363069080571291248200855904915202159587704 cp302 cp303 :=
  verified cp302 cp303 553188210527354980618269464811472675865650279992771933728075645238075023115695171519865384363069080571291248200855904915202159587704 (by decide +kernel)
def cp304 := X (gaps 222 (t::(gaps 147 (z::(gaps 34 (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u]))))))))))))))) [d,d,d,f,d]
theorem leg304 : Path 8 cp303 cp304 :=
  Path.of_run rfl
def cp305 := X (t::(gaps 147 (z::(gaps 34 (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u])))))))))))))) (d::d::(pairs 222 [d,f,d]))
theorem leg305 : Path 1332 cp304 cp305 :=
  verified cp304 cp305 1332 (by decide +kernel)
def cp306 := X (gaps 147 (z::(gaps 34 (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u]))))))))))))) (d::d::d::(pairs 222 [d,f,d]))
theorem leg306 : Path 1 cp305 cp306 :=
  Path.of_run rfl
def cp307 := X (z::(gaps 34 (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u])))))))))))) (d::d::(pairs 147 (d::(pairs 222 [d,f,d]))))
theorem leg307 : Path 882 cp306 cp307 :=
  verified cp306 cp307 882 (by decide +kernel)
def cp308 := X (gaps 33 (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u]))))))))))) (d::d::d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))
theorem leg308 : Path 21 cp307 cp308 :=
  Path.of_run rfl
def cp309 := X (t::(gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u])))))))))) (d::d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))
theorem leg309 : Path 198 cp308 cp309 :=
  verified cp308 cp309 198 (by decide +kernel)
def cp310 := X (gaps 16 (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u]))))))))) (d::d::d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))
theorem leg310 : Path 1 cp309 cp310 :=
  Path.of_run rfl
def cp311 := X (z::(gaps 4 (t::(gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u])))))))) (d::d::(pairs 16 (d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))))
theorem leg311 : Path 96 cp310 cp311 :=
  verified cp310 cp311 96 (by decide +kernel)
def cp312 := X (gaps 17 (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u]))))) (d::d::d::(pairs 3 (d::f::d::f::f::(pairs 15 (d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))))))
theorem leg312 : Path 40 cp311 cp312 :=
  Path.of_run rfl
def cp313 := X (t::(gaps 3 (t::(gaps 3 [z,z,z,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u])))) (d::d::(pairs 17 (d::(pairs 3 (d::f::d::f::f::(pairs 15 (d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))))))))
theorem leg313 : Path 102 cp312 cp313 :=
  verified cp312 cp313 102 (by decide +kernel)
def cp314 := Y (gaps 2 [f,f,u,d,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u]) (f::f::f::d::d::(pairs 3 (d::(pairs 17 (d::(pairs 3 (d::f::d::f::f::(pairs 15 (d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))))))))))
theorem leg314 : Path 70 cp313 cp314 :=
  Path.of_run rfl
def cp315 := X [t,z,f,z,d,f,f,t,t,f,t,t,t,z,f,f,t,t,z,f,t,f,t,f,t,f,f,t,t,z,t,t,f,f,f,z,t,z,f,f,z,t,z,z,z,z,f,z,z,z,f,t,f,t,f,t,t,z,t,f,f,t,f,z,z,t,z,z,t,z,f,z,t,f,t,z,t,z,z,t,z,z,t,f,z,z,z,f,f,t,t,t,f,z,f,z,f,f,f,f,t,z,t,f,z,f,z,z,t,z,f,z,f,f,z,f,z,z,t,f,z,f,f,t,t,z,z,f,f,f,t,z,t,z,f,z,z,z,z,z,f,z,f,t,f,z,f,t,z,f,z,t,z,f,f,f,f,t,f,t,t,t,z,t,f,t,t,t,t,t,f,t,t,z,z,f,t,t,z,t,f,z,t,f,z,z,f,t,z,t,f,t,z,f,t,z,z,z,t,t,f,t,f,t,f,f,f,z,f,f,t,f,t,f,f,z,t,f,t,z,f,f,f,t,f,f,f,z,f,f,z,z,f,t,z,z,t,f,f,f,f,f,t,z,t,z,f,z,t,f,f,t,t,f,t,t,f,f,z,f,t,z,f,z,t,f,t,t,f,f,f,t,t,z,t,z,z,u] (d::d::d::(pairs 3 (f::(pairs 4 (d::(pairs 17 (d::(pairs 3 (d::f::d::f::f::(pairs 15 (d::(pairs 33 (d::f::d::f::f::(pairs 146 (d::(pairs 222 [d,f,d]))))))))))))))))
theorem leg315 : Path 43 cp314 cp315 :=
  Path.of_run rfl
def cp316 := entry (gaps 222 (t::(gaps 148 (f::(gaps 33 (z::(gaps 17 (t::(gaps 3 (f::(gaps 17 (f::(gaps 3 (z::(gaps 4 (t::f::(gaps 3 [t,z,t,f,t,t,t,f,f,t,t,z,z,z,f,z,t,f,t,t,t,t,f,t,t,z,z,f,t,z,f,z,f,f,z,z,z,t,z,z,t,t,f,f,z,z,z,t,t,z,z,z,t,z,z,f,f,f,t,t,t,t,f,z,z,f,z,z,t,t,z,t,f,z,z,t,f,z,f,t,t,f,t,t,z,t,z,t,z,t,t,f,z,t,z,f,f,t,f,f,z,z,t,z,z,t,t,f,t,t,t,z,f,z,t,f,t,z,z,z,t,z,f,z,f,t,f,f,z,z,t,f,f,z,f,f,f,f,t,z,z,t,z,z,t,f,t,z,z,z,f,z,f,z,z,f,f,z,t,t,f,f,f,t,t,t,z,f,z,f,f,z,f,t,z,z,f,t,t,z,f,f,t,t,f,f,z,t,t,z,z,z,f,t,f,z,f,z,z,z,t,t,t,f,z,f,f,z,f,z,t,t,t,t,t,z,t,t,t,f,f,z,f,f,z,z,f,t,z,t,t,f,t,z,z,z,z,z,t,z,z,t,t,t,t,f,f,f,z,t,t,z,f,z,z,f,f,t,t,t,t,t,f,z,f,f,f,f,t,f,z,f,f,z,z,u])))))))))))))))))
theorem leg316 : Path 2915811131830118962583346827880546259222870252650313188812081190707870043356656269416150843837873696190776170255747759875646073193436 cp315 cp316 :=
  verified cp315 cp316 2915811131830118962583346827880546259222870252650313188812081190707870043356656269416150843837873696190776170255747759875646073193436 (by decide +kernel)
def cp317 := entry (gaps 223 (f::(gaps 149 (z::(gaps 33 (f::(gaps 17 (z::(gaps 3 (f::(gaps 17 (z::(gaps 3 (t::(gaps 4 (z::z::(gaps 3 [f,z,f,t,z,z,z,f,t,f,z,f,z,z,t,f,t,t,f,z,t,t,t,z,f,f,z,z,z,f,z,t,z,z,z,z,z,t,t,f,t,z,z,z,t,t,t,z,f,f,f,t,z,t,t,t,z,f,f,z,f,z,t,f,z,t,f,z,t,t,z,f,f,f,t,z,f,t,z,z,f,z,f,z,z,t,f,z,z,t,f,f,t,t,f,f,f,z,f,f,z,f,z,t,z,t,z,f,z,t,f,f,t,t,f,z,t,t,f,z,f,f,z,z,f,f,z,t,t,f,f,f,t,f,f,f,f,f,z,t,f,z,f,z,z,t,f,f,f,t,f,z,z,t,t,z,t,z,f,f,f,f,z,z,t,f,f,t,z,t,t,t,f,z,t,f,z,z,t,t,z,z,z,f,z,f,t,t,z,t,z,t,t,z,z,z,z,t,t,t,z,t,t,t,t,z,t,f,z,z,f,t,t,f,f,t,z,z,t,t,f,f,f,t,f,f,t,t,f,z,z,f,f,z,z,t,f,t,f,f,z,z,t,z,z,f,z,f,t,t,f,f,t,t,z,z,f,t,t,z,z,t,z,z,t,z,t,z,f,t,t,t,z,f,f,z,f,u])))))))))))))))))
theorem leg317 : Path 14579055659150594812916734139402731296114351263251565944060405953453279011381304405805543358060451403972738962618220613209400191455554 cp316 cp317 :=
  verified cp316 cp317 14579055659150594812916734139402731296114351263251565944060405953453279011381304405805543358060451403972738962618220613209400191455554 (by decide +kernel)
def cp318 := entry (gaps 224 (t::(gaps 149 (t::(gaps 34 (z::(gaps 17 (z::(gaps 3 (f::(gaps 17 (z::(gaps 3 (z::(gaps 4 (f::z::(gaps 3 [t,f,z,f,z,t,z,f,t,z,t,z,z,t,f,z,f,t,t,z,z,t,f,z,t,f,t,z,t,z,t,z,z,f,f,z,t,f,f,f,t,z,f,t,t,f,f,f,f,f,z,f,f,f,z,t,f,t,z,t,f,z,t,t,z,t,f,f,z,t,t,f,z,z,z,t,z,z,t,t,t,t,f,t,f,z,f,f,t,f,f,z,z,f,t,z,z,z,z,f,f,z,z,z,z,z,f,t,t,f,f,f,t,t,f,z,f,z,z,f,f,f,t,t,t,z,f,f,z,f,t,z,f,f,t,f,t,t,z,f,f,z,z,f,f,z,f,f,z,z,t,f,t,t,z,z,z,t,z,t,t,z,t,t,f,t,z,f,t,z,t,z,t,t,f,f,f,z,t,z,t,f,t,t,t,f,z,t,t,f,t,f,z,f,z,f,f,t,z,t,t,z,t,z,z,z,z,f,f,t,t,z,t,z,t,t,z,t,f,t,t,t,t,z,f,f,t,f,z,z,t,z,t,f,t,z,t,z,f,t,f,f,t,z,f,z,f,t,z,t,f,f,f,z,f,z,z,t,t,f,f,f,f,f,t,z,t,z,t,f,t,z,t,f,z,z,f,z,u])))))))))))))))))
theorem leg318 : Path 58316222636602379251628458035934758700851663802908467278385100630696949660859981142629398453097553060611095872841534968351781451902976 cp317 cp318 :=
  verified cp317 cp318 58316222636602379251628458035934758700851663802908467278385100630696949660859981142629398453097553060611095872841534968351781451902976 (by decide +kernel)
def cp319 := entry (gaps 225 (f::(gaps 150 (t::(gaps 34 (f::(gaps 17 (f::(gaps 3 (t::(gaps 17 (f::(gaps 3 (z::(gaps 4 (f::t::(gaps 3 [z,z,t,z,f,t,z,z,t,z,f,f,f,z,f,t,t,t,f,z,t,f,f,f,t,f,t,z,z,z,z,f,t,z,t,f,f,z,z,z,z,z,t,z,z,z,z,f,f,t,t,z,f,f,t,f,t,t,f,f,z,t,z,z,f,f,t,t,t,z,z,z,z,f,f,f,z,t,z,z,t,t,t,z,t,z,f,f,f,z,f,z,f,t,t,t,f,f,z,t,t,t,f,z,t,f,t,z,t,z,t,z,f,t,z,z,f,z,f,t,z,z,t,f,f,z,f,t,f,t,z,t,t,z,t,f,t,z,f,f,z,z,t,z,z,z,t,z,t,t,t,t,t,t,t,z,z,f,f,t,f,f,z,f,f,z,f,t,t,z,z,f,z,t,z,f,t,f,t,f,f,f,z,f,f,t,t,t,z,z,f,z,f,t,z,t,z,f,t,t,z,f,z,f,f,t,t,z,f,t,z,f,z,t,f,z,f,f,z,t,z,t,t,z,t,z,t,z,f,f,z,t,t,z,z,t,f,t,f,t,z,f,f,f,t,z,f,f,z,z,f,f,z,z,t,z,t,z,t,t,z,t,f,z,f,f,t,z,z,t,f,f,f,z,z,t,z,f,t,f,u])))))))))))))))))
theorem leg319 : Path 233264890546409517006475353622062868319800913961536072615683879339400440229067444711371178837161875465339094408571686310005286440127452 cp318 cp319 :=
  verified cp318 cp319 233264890546409517006475353622062868319800913961536072615683879339400440229067444711371178837161875465339094408571686310005286440127452 (by decide +kernel)
def cp320 := entry (gaps 226 (t::(gaps 150 (z::(gaps 34 (z::(gaps 18 (t::(gaps 3 (f::(gaps 17 (z::(gaps 3 (t::(gaps 4 (t::z::(gaps 3 [f,z,t,t,t,t,t,z,z,z,f,f,f,t,t,f,f,z,t,f,z,z,f,f,t,z,f,z,z,f,f,t,t,z,f,f,t,t,z,f,t,t,t,f,z,t,z,z,t,z,f,f,f,t,t,z,z,t,t,f,t,t,f,f,z,f,f,f,z,t,z,t,t,t,f,t,z,f,z,f,z,f,f,f,z,z,z,t,z,z,f,f,f,t,f,f,f,f,t,t,z,z,t,f,z,z,t,z,z,f,z,z,f,f,t,z,t,t,f,z,z,t,t,t,f,f,f,z,t,f,f,f,z,z,f,z,z,f,z,f,t,f,z,t,f,f,t,z,z,f,z,t,f,z,t,z,f,z,f,z,f,f,t,z,t,z,t,z,f,f,f,t,f,t,f,t,t,z,f,z,t,z,f,z,f,f,t,t,t,t,z,z,z,f,t,z,f,t,t,f,t,t,f,t,t,t,f,z,f,t,f,t,f,f,t,z,t,z,f,z,f,t,f,z,z,f,f,t,z,z,z,t,f,z,z,f,t,z,f,z,z,z,z,f,f,t,f,z,t,z,f,z,t,f,t,f,f,f,z,z,f,t,t,t,f,z,z,f,f,z,f,f,f,f,f,z,t,f,z,f,f,u])))))))))))))))))
theorem leg320 : Path 933059562183875252108819590050970367255603669739152839325311915308852776272497045098801558538770066571938612630589515880577179399197788 cp319 cp320 :=
  verified cp319 cp320 933059562183875252108819590050970367255603669739152839325311915308852776272497045098801558538770066571938612630589515880577179399197788 (by decide +kernel)
def cp321 := entry (gaps 227 (f::(gaps 151 (f::(gaps 34 (f::(gaps 18 (f::(gaps 3 (z::(gaps 17 (z::(gaps 3 (t::(gaps 4 (t::f::(gaps 3 [t,z,f,t,z,t,z,t,f,t,z,z,z,f,z,z,z,t,t,f,t,t,t,z,f,z,z,z,f,f,z,f,t,z,f,z,f,f,f,f,f,z,t,t,t,z,f,z,f,t,f,t,f,f,z,t,z,f,f,f,t,t,t,f,t,z,t,t,t,f,t,t,t,z,z,f,t,f,z,f,z,z,z,t,t,t,t,t,f,z,z,z,t,z,t,z,z,t,z,f,z,t,f,t,f,z,t,z,z,f,t,z,f,f,f,f,f,f,f,f,t,z,f,t,z,f,z,t,t,z,f,f,t,f,t,f,t,f,t,f,f,t,z,t,f,f,f,f,f,z,t,f,t,t,f,t,f,z,z,f,f,z,f,t,t,f,z,z,f,z,z,t,f,f,z,t,f,z,t,z,f,z,f,z,z,z,f,t,f,f,z,z,t,f,t,z,z,f,f,f,z,z,t,t,t,f,f,t,z,t,t,f,f,t,t,f,z,f,f,t,t,t,z,t,z,t,z,z,t,f,f,f,z,t,t,t,f,t,f,z,z,f,z,t,t,t,z,z,z,z,t,t,t,f,f,z,t,f,t,f,f,t,z,z,t,z,z,t,t,t,f,z,f,t,z,z,t,z,t,f,t,z,u])))))))))))))))))
theorem leg321 : Path 3732238248733738192518196535766600362998814692849619906163824059185577352327386669293737808139043457629769448785812869495485009991304128 cp320 cp321 :=
  verified cp320 cp321 3732238248733738192518196535766600362998814692849619906163824059185577352327386669293737808139043457629769448785812869495485009991304128 (by decide +kernel)
def cp322 := entry (gaps 228 (t::(gaps 152 (f::(gaps 33 (z::(gaps 19 (z::(gaps 3 (z::(gaps 16 (f::(gaps 4 (f::(gaps 4 (t::z::(gaps 3 [t,f,f,t,z,z,f,z,z,t,f,t,t,f,t,t,t,f,f,z,f,f,t,f,f,z,z,t,z,f,f,z,f,z,z,f,t,f,t,t,t,f,f,f,t,t,t,z,z,t,t,z,t,t,t,t,t,f,t,f,t,z,t,z,z,t,t,z,z,f,t,z,z,z,z,z,f,t,z,t,z,z,f,z,z,z,z,z,t,f,z,f,t,t,f,t,f,t,f,t,f,f,f,z,f,f,t,t,t,t,f,f,z,f,f,z,t,z,t,z,z,f,f,t,f,t,t,z,z,f,z,f,f,f,z,z,z,t,t,f,z,t,f,t,f,f,z,f,z,f,z,z,z,z,f,f,f,f,t,z,t,t,f,t,f,z,z,f,z,t,z,z,f,z,f,z,z,t,t,f,z,t,z,z,t,z,f,z,z,t,f,t,z,f,z,f,t,f,f,t,z,f,t,t,t,z,z,f,t,f,z,t,z,z,f,z,z,z,t,f,z,t,z,z,z,f,f,z,f,f,f,t,f,t,z,f,z,f,f,f,z,t,f,z,t,f,z,t,z,z,t,t,t,t,z,f,f,t,f,t,z,z,t,f,t,z,z,z,t,z,t,z,z,z,f,t,f,t,t,z,f,z,z,u])))))))))))))))))
theorem leg322 : Path 14785379913578508140901690704730636239625642843894521942474233012864302934599313000243608891848242544448888624150561848840442159474236378 cp321 cp322 :=
  verified cp321 cp322 14785379913578508140901690704730636239625642843894521942474233012864302934599313000243608891848242544448888624150561848840442159474236378 (by decide +kernel)
def cp323 := entry (gaps 229 (f::(gaps 153 (z::(gaps 33 (t::(gaps 19 (t::(gaps 3 (f::(gaps 16 (t::(gaps 4 (t::(gaps 4 (z::t::(gaps 3 [z,z,f,z,t,t,t,f,f,z,t,z,f,z,f,z,t,z,z,t,z,z,z,f,f,z,f,f,z,t,f,t,z,f,z,z,f,z,f,f,z,f,z,t,z,z,z,f,t,t,z,z,z,t,z,f,t,f,t,z,t,t,f,f,f,t,z,t,t,f,t,t,z,z,z,z,f,t,z,f,t,z,z,z,f,z,f,z,t,t,t,t,z,t,t,z,f,z,f,z,f,z,z,z,z,f,z,t,f,t,t,t,f,t,z,t,z,t,t,f,z,f,f,t,z,z,t,t,f,z,t,t,f,z,z,f,z,z,z,f,t,f,t,z,t,f,t,t,f,z,t,t,f,z,z,t,t,f,t,t,t,t,f,z,f,f,f,f,z,z,z,t,f,f,z,t,t,f,f,z,f,z,t,t,z,z,t,f,t,z,z,z,t,t,z,t,f,f,t,z,t,t,z,z,z,z,f,f,t,t,z,z,z,z,z,z,f,f,f,f,z,t,t,z,z,t,z,f,z,z,f,z,f,f,t,z,z,f,t,f,f,z,f,z,z,z,t,z,z,f,t,t,t,z,f,f,f,t,f,t,z,z,f,f,f,f,z,f,t,z,z,f,t,t,f,f,z,f,t,z,t,f,z,t,f,u])))))))))))))))))
theorem leg323 : Path 58997946572957587934435667380586779746132955448074130087715868827574870185277876812387850015383984216446701539692056800552517048965545722 cp322 cp323 :=
  verified cp322 cp323 58997946572957587934435667380586779746132955448074130087715868827574870185277876812387850015383984216446701539692056800552517048965545722 (by decide +kernel)
def cp324 := entry (gaps 230 (t::(gaps 153 (t::(gaps 34 (t::(gaps 19 (f::(gaps 3 (f::(gaps 16 (z::(gaps 4 (f::(gaps 4 (z::f::(gaps 3 [f,f,t,t,f,z,z,f,z,f,f,t,t,z,t,t,z,f,t,z,f,t,f,f,t,z,f,t,z,f,f,t,z,t,f,f,f,z,z,t,f,f,f,f,t,z,f,t,z,f,z,t,f,t,f,f,t,t,z,t,z,z,z,f,t,f,f,z,t,f,f,f,f,f,f,t,f,t,f,z,f,f,f,f,f,z,f,f,t,z,z,t,t,f,f,z,t,t,f,f,z,z,z,z,t,f,t,z,f,t,t,z,f,z,t,z,f,f,t,f,f,f,z,f,f,t,t,t,f,z,f,z,f,t,f,z,t,z,f,z,t,f,t,t,z,t,f,z,t,f,z,f,z,z,z,t,f,z,z,t,t,z,t,f,f,f,z,z,f,f,z,z,f,z,f,z,f,f,z,f,z,t,f,z,t,f,t,z,z,t,z,t,z,t,t,z,t,z,z,z,t,t,z,t,z,t,z,t,t,z,t,f,z,t,f,f,f,z,t,z,z,t,f,z,f,z,f,f,z,f,t,z,f,t,t,f,t,z,z,z,z,z,t,t,z,t,f,z,f,f,z,z,z,t,t,f,f,t,f,t,z,z,z,z,z,f,f,t,z,f,f,t,f,f,t,f,f,f,z,z,z,f,t,t,z,f,u])))))))))))))))))
theorem leg324 : Path 235991786291830351737703267516150724505319542752196376737058395571013978745142469457483275282314050484920027013478863372893717031213218492 cp323 cp324 :=
  verified cp323 cp324 235991786291830351737703267516150724505319542752196376737058395571013978745142469457483275282314050484920027013478863372893717031213218492 (by decide +kernel)
def cp325 := entry (gaps 231 (f::(gaps 154 (t::(gaps 34 (t::(gaps 19 (z::(gaps 3 (f::(gaps 16 (t::(gaps 4 (t::(gaps 4 (z::t::(gaps 3 [t,f,f,f,f,f,z,f,f,z,t,z,f,f,f,f,f,f,z,t,z,z,t,f,t,z,t,t,t,f,t,t,z,t,z,f,t,z,z,t,f,f,t,f,t,f,f,z,f,t,z,f,f,f,f,f,z,z,f,z,z,t,f,z,f,t,t,f,z,z,z,t,f,z,z,z,z,f,z,f,z,f,f,t,t,t,f,z,f,t,t,t,z,z,t,z,f,z,f,t,f,t,t,z,f,t,f,f,t,t,t,f,z,f,z,z,t,f,z,z,f,t,f,f,f,f,t,t,f,f,f,t,t,t,f,t,z,t,z,z,z,t,z,t,f,f,f,z,z,z,z,f,z,f,t,f,z,f,t,f,f,f,z,z,z,t,t,z,z,z,t,f,f,f,z,t,z,t,f,z,z,z,z,f,f,f,f,z,z,f,t,f,f,z,f,f,f,z,z,z,f,t,z,f,z,t,t,t,z,t,f,f,t,f,t,f,z,z,t,z,t,f,z,t,f,t,t,f,z,t,f,t,f,z,f,z,z,z,f,t,t,z,t,t,z,t,z,z,t,t,f,f,z,z,t,z,t,t,f,t,z,z,t,z,z,t,f,f,z,z,z,t,t,t,f,t,t,t,f,z,z,f,z,t,z,t,z,u])))))))))))))))))
theorem leg325 : Path 943967145167321406950773668058406503542065891968685363334428502544753078662063533946531134730699661471210601273230190667686620543360028416 cp324 cp325 :=
  verified cp324 cp325 943967145167321406950773668058406503542065891968685363334428502544753078662063533946531134730699661471210601273230190667686620543360028416 (by decide +kernel)
def cp326 := entry (gaps 232 (t::(gaps 154 (z::(gaps 35 (z::(gaps 19 (f::(gaps 2 (f::(gaps 16 (t::(gaps 4 (t::(gaps 4 (f::z::d::t::(gaps 3 [f,f,t,t,f,f,f,z,f,f,t,z,z,f,z,z,z,f,t,f,t,z,z,t,f,f,t,f,f,f,z,z,t,z,z,f,f,z,t,f,f,z,f,z,z,t,f,f,z,t,f,t,t,f,f,z,t,t,f,t,t,f,z,z,z,f,f,t,z,f,z,f,t,z,t,t,f,f,f,f,f,t,z,f,f,t,t,f,f,t,z,f,t,t,z,z,f,t,z,f,f,f,z,z,f,t,t,f,f,f,f,f,t,f,z,f,t,f,f,f,t,f,t,z,t,f,f,t,z,f,t,t,z,f,f,z,f,t,z,t,t,z,z,t,f,f,z,z,f,t,z,z,z,t,t,z,t,z,t,z,z,f,t,t,t,z,t,z,z,f,t,f,z,z,f,z,t,t,z,f,t,z,t,t,z,z,z,t,t,t,t,t,f,t,z,z,f,t,t,t,t,z,z,z,t,f,f,t,t,f,t,z,f,z,z,z,z,t,f,z,f,z,t,t,z,t,z,f,f,z,t,z,f,t,z,z,t,t,z,t,f,f,z,z,f,t,t,f,t,f,f,f,t,f,t,f,f,z,t,t,z,z,f,z,f,z,z,f,t,f,z,z,z,t,t,t,f,t,f,t,z,f,f,t,t,t,t,t,f,u])))))))))))))))))
theorem leg326 : Path 3136744191543029474406615333249126018645492001564742153263356587701104202485946575992464301439446857359574749814145281478029231509942716266 cp325 cp326 :=
  verified cp325 cp326 3136744191543029474406615333249126018645492001564742153263356587701104202485946575992464301439446857359574749814145281478029231509942716266 (by decide +kernel)
def cp327 := entry (gaps 233 (f::(gaps 155 (f::(gaps 35 (t::(gaps 19 (t::(gaps 2 (t::(gaps 16 (t::(gaps 4 (z::(gaps 4 (f::z::d::t::(gaps 3 [z,t,f,f,f,t,t,z,t,z,t,t,t,z,t,t,z,t,f,t,f,t,z,z,f,f,z,t,t,t,t,f,f,f,f,f,t,z,z,z,f,z,z,z,f,z,t,f,t,t,t,f,t,t,t,f,f,z,t,f,t,z,t,z,t,z,z,t,f,t,z,z,z,z,f,z,f,t,z,z,f,z,z,t,t,f,t,t,f,z,z,z,f,f,f,t,z,z,t,z,t,z,z,f,f,z,f,t,z,z,z,z,z,f,f,f,t,f,t,f,t,z,f,t,t,t,t,t,z,z,t,f,z,t,f,f,z,t,z,f,t,f,z,z,t,f,t,f,f,t,z,z,t,t,z,z,z,t,f,t,z,t,z,f,t,t,z,z,z,t,z,t,t,z,z,t,f,f,z,f,t,z,t,z,t,f,z,t,z,f,t,f,z,t,t,f,t,z,f,t,f,f,f,f,t,t,t,z,f,z,z,f,t,z,t,f,z,z,z,z,z,f,t,f,z,f,f,f,f,t,z,t,f,z,t,t,z,f,z,t,z,f,t,f,f,t,f,t,f,f,z,f,f,t,f,z,t,z,z,z,f,z,z,t,f,t,t,f,z,t,t,f,f,f,t,z,f,f,f,f,z,t,t,z,t,t,t,t,f,f,u])))))))))))))))))
theorem leg327 : Path 11907852377045861744229981994012004079059196439948969312979068928326440471730758520490654046747683132217623065518563116243808696242891872258 cp326 cp327 :=
  verified cp326 cp327 11907852377045861744229981994012004079059196439948969312979068928326440471730758520490654046747683132217623065518563116243808696242891872258 (by decide +kernel)
def cp328 := entry (gaps 234 (t::(gaps 156 (f::(gaps 34 (z::(gaps 20 (f::(gaps 2 (t::(gaps 16 (t::(gaps 4 (t::(gaps 4 (z::z::d::f::(gaps 3 [z,f,f,f,z,t,t,t,z,t,z,t,z,z,t,t,t,t,f,t,f,f,t,f,z,t,t,f,f,f,f,z,f,z,t,z,z,f,f,z,f,z,f,t,f,f,z,f,t,f,t,z,z,t,t,t,t,t,f,t,f,z,z,z,f,t,z,f,z,z,f,z,z,f,f,f,f,z,z,f,t,f,t,t,f,z,f,t,z,f,z,t,f,z,z,f,t,z,z,z,t,t,f,f,z,f,f,t,z,f,f,t,f,t,t,z,z,f,t,f,t,t,t,f,t,t,z,t,z,z,t,z,z,t,z,z,t,z,t,f,t,f,z,t,t,f,f,t,z,z,f,z,f,t,t,z,z,f,t,z,z,f,z,f,z,f,f,f,t,t,t,z,t,z,z,z,z,z,t,z,t,z,t,f,f,f,t,t,f,z,z,z,f,z,f,t,t,z,f,z,z,f,z,f,f,f,t,z,f,z,t,f,z,t,f,t,t,f,t,z,f,z,z,f,t,t,z,t,f,f,f,t,z,t,f,z,t,f,f,f,t,t,z,t,z,z,f,t,f,z,t,t,t,f,f,f,f,f,f,f,f,z,t,t,z,t,f,t,t,z,t,t,f,t,f,f,f,t,t,t,f,t,f,z,z,t,t,t,f,z,f,u])))))))))))))))))
theorem leg328 : Path 47631409508154565000939502821260741168485295304551747699047777623980827139643670841582296275646552965905548225618328712487728400427801293394 cp327 cp328 :=
  verified cp327 cp328 47631409508154565000939502821260741168485295304551747699047777623980827139643670841582296275646552965905548225618328712487728400427801293394 (by decide +kernel)
def cp329 := entry (gaps 235 (f::(gaps 157 (z::(gaps 34 (z::(gaps 20 (z::(gaps 2 (z::(gaps 16 (f::(gaps 4 (f::(gaps 4 (z::z::d::t::(gaps 3 [f,t,z,t,f,t,f,t,t,f,t,t,f,f,z,f,f,f,t,z,t,z,t,t,z,f,f,f,z,f,f,z,z,z,t,t,z,t,t,t,t,f,f,z,z,z,z,f,t,z,z,z,z,f,f,z,z,t,z,t,f,t,t,f,f,t,z,z,t,t,z,t,z,f,z,f,t,z,t,f,t,z,z,f,t,z,t,f,t,t,t,f,t,t,z,f,z,t,z,f,f,f,z,t,t,z,f,t,t,t,t,f,t,f,t,z,f,t,z,t,z,z,z,z,f,z,f,z,z,t,f,t,z,f,z,f,f,f,f,z,f,t,f,f,f,z,f,t,z,z,t,z,z,f,f,z,f,z,t,t,z,t,f,z,f,z,z,z,z,z,z,t,z,z,z,f,t,t,f,f,f,z,t,t,f,z,f,t,z,f,z,t,t,f,z,f,z,f,f,f,t,f,f,t,t,f,z,z,f,z,f,f,t,f,t,t,t,t,z,f,z,f,z,f,z,z,t,t,t,z,f,z,z,z,z,f,f,z,z,t,z,z,f,f,z,z,f,f,f,t,t,t,t,t,z,t,f,f,z,f,z,f,f,t,z,f,z,t,t,f,z,z,z,f,t,f,t,z,t,t,f,f,f,t,z,t,f,t,f,t,f,z,u])))))))))))))))))
theorem leg329 : Path 190525638032589378027777586130255689526189690762962861243322612406598102573951582744780585642717691951780723878102085010758990114086086042580 cp328 cp329 :=
  verified cp328 cp329 190525638032589378027777586130255689526189690762962861243322612406598102573951582744780585642717691951780723878102085010758990114086086042580 (by decide +kernel)
def cp330 := entry (gaps 236 (t::(gaps 157 (t::(gaps 35 (t::(gaps 20 (f::(gaps 2 (z::(gaps 16 (f::(gaps 4 (t::(gaps 4 (f::z::d::t::(gaps 3 [f,z,f,z,z,f,t,f,z,z,f,f,t,t,z,t,f,z,t,t,f,f,f,t,f,t,f,f,z,f,t,t,t,t,f,t,f,f,t,f,f,f,t,t,z,t,f,f,z,t,t,f,f,t,z,f,t,z,t,z,z,z,z,f,z,t,t,f,f,z,z,z,f,z,z,f,t,z,t,z,z,f,z,z,t,t,z,z,z,z,z,t,f,t,t,z,z,f,f,z,z,f,t,z,z,z,f,f,z,f,f,z,t,z,t,z,f,f,f,f,z,f,f,f,z,f,f,z,z,z,t,t,f,f,t,t,t,f,t,f,f,t,f,f,t,t,f,f,z,z,z,t,t,f,f,f,f,z,f,f,z,f,f,f,f,z,f,z,t,z,z,z,z,f,t,f,t,f,f,t,f,t,f,z,z,z,t,z,t,z,f,f,z,t,f,t,t,f,f,t,t,f,z,t,t,z,t,z,z,z,z,z,f,z,z,f,z,f,z,z,z,f,f,f,f,f,z,f,f,f,z,f,z,z,t,t,z,f,z,f,t,f,f,z,t,t,z,z,z,f,t,z,z,f,f,t,t,f,t,t,f,z,f,f,z,z,f,z,t,t,t,f,f,z,f,t,z,z,z,t,f,z,z,f,z,z,f,f,f,f,f,t,t,f,u])))))))))))))))))
theorem leg330 : Path 762102552130357512111069996866677650158045389314788897912754047973378484671826508175851846814318149920126269809245749096695727014221328505882 cp329 cp330 :=
  verified cp329 cp330 762102552130357512111069996866677650158045389314788897912754047973378484671826508175851846814318149920126269809245749096695727014221328505882 (by decide +kernel)
def cp331 := entry (gaps 237 (f::(gaps 158 (t::(gaps 35 (z::(gaps 20 (t::(gaps 2 (t::(gaps 16 (z::(gaps 4 (t::(gaps 4 (f::z::d::z::(gaps 3 [z,f,f,t,z,f,f,z,f,z,t,f,z,f,z,f,t,f,t,f,f,t,z,z,f,t,z,t,t,f,t,z,t,t,t,f,z,t,t,z,f,t,f,t,t,t,f,z,z,z,z,z,z,t,z,f,z,f,z,t,f,f,t,z,t,t,f,t,t,f,t,z,f,t,f,t,t,f,t,f,f,t,t,t,f,z,f,t,z,z,f,f,t,f,z,t,z,z,t,t,f,t,f,z,z,t,f,f,f,t,z,f,f,z,t,f,z,t,f,f,f,f,f,z,z,f,t,z,f,z,t,t,f,f,t,f,t,z,f,z,f,f,z,z,z,z,z,t,t,t,z,f,z,t,t,t,t,z,z,t,f,t,t,f,t,z,t,f,f,z,f,f,z,f,t,f,z,f,z,z,z,t,z,f,t,z,t,t,f,f,f,f,z,z,z,t,z,t,t,z,f,t,t,z,t,t,t,t,t,f,f,z,f,z,t,t,f,t,z,f,f,z,t,t,t,z,z,f,f,z,z,f,f,z,f,z,t,f,f,z,z,t,z,z,z,f,z,t,z,f,z,f,f,t,t,t,z,z,t,z,t,f,z,z,t,f,z,t,t,t,t,t,f,f,t,f,t,z,z,t,z,t,z,f,f,z,f,t,t,t,t,z,t,f,f,u])))))))))))))))))
theorem leg331 : Path 3048410208521430048444239639812365492685468183522093044590479790240498928113951260394295078517167167601502430606393231848158683769489739889074 cp330 cp331 :=
  verified cp330 cp331 3048410208521430048444239639812365492685468183522093044590479790240498928113951260394295078517167167601502430606393231848158683769489739889074 (by decide +kernel)
def cp332 := entry (gaps 238 (t::(gaps 158 (z::(gaps 35 (t::(gaps 21 (t::(gaps 2 (t::(gaps 16 (f::(gaps 4 (t::(gaps 4 (t::z::d::z::(gaps 3 [f,f,z,f,z,t,f,f,f,z,z,z,f,z,t,z,f,f,z,f,z,t,z,f,f,t,t,z,t,t,t,f,f,t,f,t,t,f,t,z,f,f,f,z,z,z,t,f,t,f,z,z,f,t,f,f,f,z,t,t,z,t,z,t,z,z,t,z,z,z,z,z,t,z,f,f,t,f,z,z,z,z,t,t,t,z,f,z,f,z,f,f,f,t,f,f,t,z,z,t,f,t,t,z,z,t,f,f,z,f,z,z,f,z,f,z,z,f,z,z,f,z,t,z,t,t,f,z,f,f,f,z,t,z,z,t,z,f,z,t,t,z,z,f,f,t,t,t,f,f,f,f,z,z,f,t,t,t,t,f,z,t,t,z,f,t,z,f,t,t,f,z,t,f,t,f,f,f,f,t,f,t,f,z,t,z,z,t,z,t,t,f,z,f,t,t,z,z,f,z,f,f,t,f,z,f,t,t,f,z,t,t,f,z,f,z,t,t,t,t,z,f,t,f,t,f,t,z,f,t,f,z,t,f,z,z,f,z,z,f,z,z,z,t,z,z,f,z,z,t,f,t,t,f,t,f,t,t,t,z,z,z,f,f,t,f,f,z,t,z,z,f,z,z,t,t,z,z,f,t,t,t,t,f,t,f,f,z,t,t,t,z,z,f,z,f,u])))))))))))))))))
theorem leg332 : Path 12193640834082023300851141358201929888255974965920623219110460192304327544049514339060501435102549109307666415331946024932775524877870296060140 cp331 cp332 :=
  verified cp331 cp332 12193640834082023300851141358201929888255974965920623219110460192304327544049514339060501435102549109307666415331946024932775524877870296060140 (by decide +kernel)
def cp333 := entry (gaps 239 (f::(gaps 159 (f::(gaps 35 (f::(gaps 21 (z::(gaps 2 (f::(gaps 16 (f::(gaps 4 (t::(gaps 4 (t::z::d::f::(gaps 3 [f,z,t,z,t,t,z,f,t,z,z,f,f,f,f,t,z,z,t,t,f,f,f,z,t,z,t,f,f,f,z,t,z,f,t,t,f,t,t,t,z,t,z,z,z,z,t,z,t,f,z,z,z,f,f,f,z,f,z,f,z,z,f,f,t,t,t,t,f,t,f,t,f,f,f,f,z,z,z,t,z,f,f,f,t,t,z,z,z,t,f,f,f,f,z,f,f,f,z,z,f,z,t,t,z,t,t,f,t,t,z,t,f,t,t,z,t,z,z,f,f,z,t,f,t,f,t,t,f,t,t,f,f,z,t,f,t,f,t,f,t,z,t,f,f,t,t,f,t,t,z,t,z,f,z,z,t,f,f,f,t,z,t,t,f,t,z,t,t,t,f,z,z,f,z,t,t,t,t,t,t,f,z,f,f,z,f,t,f,f,f,z,f,t,t,t,f,f,z,f,z,z,f,t,t,z,z,t,z,f,f,t,f,f,z,z,z,z,t,z,t,f,z,f,f,t,t,t,z,f,t,f,t,z,f,t,t,z,z,z,f,f,z,z,z,z,f,t,z,t,z,t,t,t,f,z,z,f,z,t,f,t,t,t,z,t,t,t,t,z,f,t,t,t,t,t,t,z,f,z,t,t,t,f,f,f,z,t,t,f,t,z,f,f,f,f,z,u])))))))))))))))))
theorem leg333 : Path 48774563336324396310478748231760187470538002095514743917190381800559637667994266855802393237291398278777645373936909859023194891593130716300294 cp332 cp333 :=
  verified cp332 cp333 48774563336324396310478748231760187470538002095514743917190381800559637667994266855802393237291398278777645373936909859023194891593130716300294 (by decide +kernel)
def cp334 := entry (gaps 240 (t::(gaps 160 (f::(gaps 35 (t::(gaps 21 (t::z::d::f::(gaps 17 (z::(gaps 4 (t::(gaps 4 (f::z::d::t::(gaps 3 [t,f,f,z,f,t,t,f,z,z,t,f,f,f,f,z,f,f,f,f,t,t,z,f,f,f,f,f,z,f,t,z,z,z,z,f,f,t,f,f,f,f,z,z,z,t,z,z,f,z,f,f,t,t,z,z,z,t,z,t,f,z,z,z,t,f,f,f,t,z,f,t,t,z,z,t,z,f,f,t,f,t,z,f,t,f,z,z,f,t,f,z,z,z,z,f,z,t,z,t,t,f,f,f,f,f,t,t,f,z,f,t,t,t,z,z,t,z,t,z,t,t,t,z,t,z,z,z,t,t,z,f,z,t,z,t,f,t,t,z,f,t,f,f,t,z,z,t,f,f,f,t,f,t,z,z,t,t,f,t,z,f,z,f,f,z,f,z,f,z,t,z,f,f,z,z,f,t,t,f,f,t,f,z,f,t,f,z,z,t,t,z,z,f,f,z,z,f,f,f,z,f,f,f,t,t,z,t,f,z,f,f,f,t,z,t,z,f,f,z,f,z,t,f,t,f,z,t,t,t,f,z,f,z,f,t,z,z,f,t,z,z,t,f,z,t,z,f,z,z,z,f,t,z,t,f,t,t,f,z,f,z,f,z,f,f,f,z,z,t,t,f,z,t,z,f,t,z,t,f,t,f,t,f,z,z,t,t,f,f,f,z,t,t,t,t,f,t,f,u])))))))))))))))
theorem leg334 : Path 195098225779265967512231440241574850722276335118031074046032129859795425502144491603867698830728854190586591105925812301297218157167893080194318 cp333 cp334 :=
  verified cp333 cp334 195098225779265967512231440241574850722276335118031074046032129859795425502144491603867698830728854190586591105925812301297218157167893080194318 (by decide +kernel)
def cp335 := entry (gaps 241 (f::(gaps 161 (z::(gaps 35 (z::(gaps 21 (z::z::d::f::(gaps 17 (z::(gaps 4 (f::(gaps 4 (t::z::d::z::(gaps 3 [f,t,z,z,t,t,t,z,f,t,z,z,t,z,z,f,t,f,t,z,t,t,f,z,t,f,f,z,f,f,z,z,f,z,f,f,t,f,z,t,t,f,t,t,z,t,t,z,t,f,t,t,t,f,z,f,z,z,t,t,t,t,f,f,f,t,t,t,t,z,z,t,z,z,z,z,z,f,f,t,z,t,z,z,f,z,t,z,f,t,z,z,t,z,z,t,f,z,f,z,f,z,t,f,f,f,t,f,t,f,t,t,z,z,t,z,t,t,f,t,t,z,t,f,t,f,z,z,z,f,z,f,f,f,z,t,z,t,t,f,z,f,f,z,f,z,t,f,t,t,z,z,z,t,t,z,t,z,z,f,z,z,t,z,t,z,t,f,z,t,t,z,t,t,z,f,z,z,t,z,t,f,z,f,z,f,f,t,t,z,f,t,t,f,f,t,f,f,f,t,z,t,t,z,f,f,z,z,z,f,z,z,z,z,t,f,z,z,t,t,t,z,t,z,f,t,z,t,z,z,z,t,f,f,z,t,f,z,f,t,t,f,t,f,t,f,t,t,f,z,z,t,z,f,z,z,z,f,t,z,t,z,z,t,f,z,t,t,z,z,t,t,z,t,z,z,z,z,z,f,f,f,f,f,t,z,t,f,f,z,z,t,t,f,t,t,f,f,f,f,u])))))))))))))))
theorem leg335 : Path 780392875551032252319242208280833503729229667208096394561399122096738559479555578626439692362306749155743140821437372356683580739124224060993010 cp334 cp335 :=
  verified cp334 cp335 780392875551032252319242208280833503729229667208096394561399122096738559479555578626439692362306749155743140821437372356683580739124224060993010 (by decide +kernel)
def cp336 := entry (gaps 242 (t::(gaps 161 (t::(gaps 36 (t::(gaps 21 (f::z::d::t::(gaps 17 (f::(gaps 4 (f::(gaps 4 (t::z::d::f::(gaps 3 [z,f,f,f,f,t,f,z,f,t,t,f,f,t,f,z,z,t,f,t,z,f,f,z,t,t,z,z,z,t,z,f,z,f,f,f,t,z,f,f,z,z,f,f,z,z,t,f,z,t,f,f,z,z,t,t,f,z,f,f,z,f,f,t,z,t,z,t,t,z,z,z,f,z,f,f,t,z,z,t,z,t,f,t,f,t,z,f,f,f,z,f,z,f,t,z,z,t,z,t,t,t,f,t,z,f,t,f,f,z,z,z,f,z,f,t,t,t,z,t,z,f,t,z,z,f,t,f,f,f,z,f,t,f,f,z,t,t,z,z,z,z,t,t,f,t,f,f,z,f,f,z,t,t,z,z,z,t,t,z,f,f,t,f,t,f,z,f,f,z,t,f,z,t,t,t,z,z,t,f,f,f,f,z,z,t,t,z,f,t,f,t,z,t,t,f,t,z,t,z,t,z,t,f,t,f,f,z,t,t,t,z,z,t,z,t,t,f,f,t,z,z,z,z,t,f,f,t,f,f,f,f,z,z,f,f,t,f,f,t,f,t,f,t,f,z,f,z,t,t,z,z,z,z,t,t,f,t,z,f,z,t,t,t,z,z,t,t,z,t,t,t,f,t,z,t,t,t,t,z,t,t,t,t,z,z,z,f,z,t,z,t,f,f,f,t,f,z,z,z,f,u])))))))))))))))
theorem leg336 : Path 3121571502204129009276927517125284624379484174125633530055607213094268908325594865122620963420592961188014146476204652300229038075255554185220246 cp335 cp336 :=
  verified cp335 cp336 3121571502204129009276927517125284624379484174125633530055607213094268908325594865122620963420592961188014146476204652300229038075255554185220246 (by decide +kernel)
def cp337 := entry (gaps 243 (f::(gaps 162 (t::(gaps 36 (z::(gaps 21 (f::z::d::z::(gaps 17 (z::(gaps 4 (f::(gaps 4 (f::z::d::f::(gaps 3 [z,f,z,f,t,f,f,f,f,z,z,f,t,z,t,t,z,t,t,z,f,f,f,t,f,z,f,z,z,f,f,t,t,t,t,z,t,z,f,f,f,f,t,f,f,t,f,z,f,z,t,f,t,t,z,z,z,t,f,f,z,t,f,t,t,f,f,f,f,z,z,z,z,z,z,f,z,z,f,t,f,t,f,f,z,f,f,f,t,f,t,z,f,f,f,t,f,z,z,t,t,t,f,f,z,f,z,f,t,t,z,f,f,t,f,t,t,z,z,t,f,z,z,z,t,f,z,t,f,t,z,t,t,f,f,z,t,z,f,z,f,f,f,z,t,z,f,z,t,t,z,f,f,t,t,z,z,f,z,z,t,z,f,z,f,z,z,t,f,t,t,f,t,t,z,z,z,f,t,t,f,z,t,z,t,t,f,z,f,t,z,z,t,z,f,t,t,z,t,t,f,z,z,t,f,z,z,t,f,z,f,f,f,f,f,f,t,t,t,f,f,z,z,z,t,f,f,z,z,f,f,t,f,z,z,f,t,z,z,z,f,t,f,t,f,f,f,t,t,f,z,t,z,f,t,z,z,z,f,z,t,f,z,z,f,t,f,t,z,f,t,z,z,f,f,f,f,t,t,z,z,t,t,t,z,f,z,f,f,t,t,t,z,z,z,f,f,t,z,z,f,z,u])))))))))))))))
theorem leg337 : Path 12486286008816516037107668752503089106980502201795782072032439577084390234272993044061366915104284774448780276040057533799829040559026192897161654 cp336 cp337 :=
  verified cp336 cp337 12486286008816516037107668752503089106980502201795782072032439577084390234272993044061366915104284774448780276040057533799829040559026192897161654 (by decide +kernel)
def cp338 := entry (gaps 244 (t::(gaps 162 (z::(gaps 37 (t::(gaps 20 (z::(gaps 2 (t::(gaps 17 (z::(gaps 4 (z::(gaps 4 (f::z::d::t::(gaps 3 [t,t,f,t,t,f,t,f,z,t,f,t,t,z,z,z,t,t,t,f,t,f,f,t,f,z,t,f,f,t,t,f,z,z,z,f,t,z,t,f,z,f,f,z,f,f,t,f,f,z,f,z,t,f,z,z,z,f,t,f,t,t,f,f,z,f,z,z,z,t,t,t,z,f,z,t,z,z,f,t,z,z,t,t,f,z,f,t,f,f,f,t,z,z,z,t,f,f,z,t,f,f,t,f,f,t,z,t,t,f,f,t,t,f,z,f,z,z,t,t,f,z,f,f,f,f,z,t,z,t,t,z,t,t,z,f,z,z,z,z,t,z,t,z,f,z,f,f,f,t,z,f,f,f,f,z,f,z,z,z,t,z,t,z,f,z,f,t,t,f,t,t,f,t,t,f,t,z,z,f,z,z,t,f,f,t,f,t,z,t,t,t,z,z,f,f,z,f,t,f,z,z,f,z,f,f,z,t,t,z,z,z,z,t,f,f,f,z,t,t,f,f,z,z,t,f,f,f,t,f,z,z,f,t,t,t,f,t,z,t,z,f,f,t,f,t,t,f,t,f,t,z,z,z,f,t,t,f,f,t,t,t,z,f,f,f,z,t,z,z,f,f,t,z,z,f,t,z,t,z,f,t,f,t,z,t,f,f,t,z,t,t,z,f,z,f,t,z,z,f,f,f,t,f,u])))))))))))))))))
theorem leg338 : Path 49945138742587993544331102366418508664926403582835754791045799816247001492597042419887471557178414932950927445990860318972289141414854003528479120 cp337 cp338 :=
  verified cp337 cp338 49945138742587993544331102366418508664926403582835754791045799816247001492597042419887471557178414932950927445990860318972289141414854003528479120 (by decide +kernel)
def cp339 := entry (gaps 245 (f::(gaps 163 (f::(gaps 37 (f::(gaps 20 (f::(gaps 2 (z::(gaps 17 (z::(gaps 4 (t::(gaps 4 (t::z::d::f::(gaps 3 [t,t,f,t,z,t,f,z,z,t,t,f,t,z,f,z,t,z,z,z,f,t,f,t,t,t,z,f,z,f,z,f,t,f,t,f,z,f,f,z,t,z,z,z,f,t,z,f,f,z,z,f,t,z,t,t,f,z,t,t,f,t,f,z,t,z,t,t,f,f,z,f,f,z,t,f,t,z,z,z,z,t,t,f,f,f,f,z,z,t,f,t,t,f,f,z,z,t,f,t,f,z,f,f,z,t,f,f,t,f,f,z,z,t,t,t,t,z,z,z,f,t,z,f,f,z,f,t,t,t,t,f,z,f,f,z,z,z,t,z,z,f,t,t,f,z,t,f,f,f,z,t,f,z,t,f,f,z,t,t,f,z,z,t,f,z,t,z,f,t,f,z,t,f,f,t,z,z,f,z,z,f,f,t,f,f,f,f,t,f,f,f,t,f,z,z,z,t,t,z,f,f,f,t,f,f,f,t,z,t,t,z,z,f,t,f,z,z,t,t,t,t,f,z,t,f,f,t,t,f,z,z,f,z,f,f,z,f,z,t,t,t,t,f,f,z,t,t,f,f,f,f,f,f,f,t,z,z,f,t,t,f,t,t,t,z,f,z,z,t,f,z,t,t,f,t,t,t,t,t,f,z,f,f,z,z,f,z,f,z,z,t,z,t,f,f,z,z,f,f,t,t,z,f,f,u])))))))))))))))))
theorem leg339 : Path 199780549677673903573224836822080186896710009106995645667099240772897446248146206301670195857830685182012573396899354195388613499866823203407179702 cp338 cp339 :=
  verified cp338 cp339 199780549677673903573224836822080186896710009106995645667099240772897446248146206301670195857830685182012573396899354195388613499866823203407179702 (by decide +kernel)
def cp340 := entry (gaps 246 (t::(gaps 164 (f::(gaps 37 (t::(gaps 19 (f::(gaps 2 (f::(gaps 18 (f::(gaps 4 (f::(gaps 4 (z::z::d::f::(gaps 3 [z,f,t,t,t,z,f,z,t,z,t,f,t,t,f,z,f,f,z,t,t,z,t,z,z,z,f,f,t,t,z,f,f,f,z,t,t,z,t,z,z,t,f,f,z,t,f,f,f,z,f,t,f,z,f,t,f,t,t,f,z,z,z,z,z,f,t,z,t,z,f,z,t,f,f,f,z,z,z,t,t,t,z,z,z,t,t,t,z,z,z,t,z,t,f,f,f,f,z,f,t,z,f,f,t,f,z,t,t,z,f,f,z,t,z,z,t,t,f,f,f,t,t,t,z,f,t,t,f,t,t,z,f,t,t,t,z,t,t,t,z,t,t,f,t,z,f,t,z,t,z,f,t,t,f,z,z,f,f,f,f,z,f,f,z,f,z,z,f,f,f,z,z,f,t,f,t,z,f,z,t,f,f,t,t,z,z,z,z,z,z,t,t,f,f,f,f,t,z,z,f,z,z,t,f,t,t,z,t,f,z,f,f,z,t,t,t,f,f,t,z,t,f,t,t,f,f,z,f,t,z,z,f,f,z,f,z,f,f,f,f,z,z,z,f,f,t,t,f,z,z,f,z,f,z,z,t,t,f,f,t,z,z,z,z,t,f,t,z,z,f,z,f,f,t,t,f,t,t,t,f,t,f,t,f,z,f,f,f,f,z,t,t,t,z,z,t,z,f,t,z,t,z,t,t,z,u])))))))))))))))))
theorem leg340 : Path 799122099914038296349713494463610964997845623449706583252534803016273678958356228333867347642825605805859104179181571933236221465974730843187084176 cp339 cp340 :=
  verified cp339 cp340 799122099914038296349713494463610964997845623449706583252534803016273678958356228333867347642825605805859104179181571933236221465974730843187084176 (by decide +kernel)
def cp341 := entry (gaps 247 (f::(gaps 165 (z::(gaps 37 (f::(gaps 19 (z::(gaps 2 (f::(gaps 18 (z::(gaps 4 (t::(gaps 4 (t::z::d::f::(gaps 3 [f,t,t,z,z,z,t,t,t,f,z,t,t,t,f,t,f,f,t,f,t,f,t,t,t,t,t,t,f,t,z,z,z,t,f,t,z,f,f,f,f,z,t,f,t,t,t,t,f,z,f,f,f,t,z,f,z,f,z,t,f,t,z,t,f,z,z,t,f,f,z,t,z,z,t,f,t,z,f,z,t,t,f,z,f,f,t,f,t,f,t,z,f,f,z,f,z,f,f,f,t,z,t,t,z,f,f,f,t,f,z,f,f,t,f,z,z,t,z,z,z,z,t,t,f,z,t,t,f,z,z,t,f,t,z,z,f,t,t,t,z,t,f,t,f,f,z,z,z,t,f,f,z,z,f,t,z,z,f,t,t,t,f,f,f,z,t,z,z,z,z,z,f,f,t,f,z,z,t,z,f,f,t,t,z,f,f,z,t,f,t,z,z,t,t,z,f,f,t,z,z,t,z,z,f,z,t,z,t,t,z,t,t,z,f,z,z,z,z,t,f,t,z,f,t,t,f,f,z,f,f,z,f,t,z,z,z,f,t,f,t,t,z,f,f,f,z,z,t,t,z,t,f,t,f,t,z,z,t,f,f,t,t,z,z,z,z,t,z,t,f,t,t,f,f,z,f,f,t,t,f,f,f,f,f,t,f,t,t,t,f,t,f,t,z,f,t,t,f,z,z,z,z,z,t,z,z,u])))))))))))))))))
theorem leg341 : Path 3196488300859495867455668125029734077402388080820550333594277051989778608688208195830986214997973947254909318427839780221687578595384952537633492966 cp340 cp341 :=
  verified cp340 cp341 3196488300859495867455668125029734077402388080820550333594277051989778608688208195830986214997973947254909318427839780221687578595384952537633492966 (by decide +kernel)
def cp342 := entry (gaps 248 (t::(gaps 165 (t::(gaps 38 (f::(gaps 19 (f::(gaps 2 (z::(gaps 18 (z::(gaps 4 (f::(gaps 4 (z::z::d::f::(gaps 3 [z,f,t,t,t,t,t,f,t,f,z,z,t,t,f,t,t,t,f,t,t,t,z,t,f,z,f,t,t,z,z,t,z,f,z,z,z,z,z,z,f,f,f,t,f,t,f,f,f,t,f,z,z,z,f,t,z,z,f,t,t,t,z,f,z,f,f,t,z,f,f,z,z,f,f,t,t,t,t,f,f,f,f,t,z,f,f,f,t,t,z,t,f,t,z,z,f,f,t,t,t,f,z,z,z,f,f,z,z,z,z,z,f,t,f,z,t,f,t,t,z,t,f,f,f,t,f,z,f,f,z,z,t,t,t,z,z,f,f,f,t,z,z,t,t,f,z,z,f,f,t,t,t,z,z,z,z,z,z,z,t,z,t,t,t,z,z,z,z,f,z,f,f,t,t,f,f,z,t,f,z,z,z,f,t,t,t,f,f,t,z,t,t,t,z,f,z,z,z,z,z,z,z,t,f,z,t,t,f,z,t,z,t,t,z,z,f,f,t,t,f,z,z,t,z,z,z,z,f,t,z,f,f,z,t,t,f,z,z,z,f,z,f,z,z,t,f,f,t,f,z,f,f,t,f,z,t,t,t,f,z,z,f,f,f,f,t,t,t,z,f,t,z,f,f,z,f,t,z,t,f,z,z,z,z,f,f,f,t,t,f,f,f,f,z,t,z,t,f,t,z,z,z,z,t,t,z,t,f,u])))))))))))))))))
theorem leg342 : Path 12785953203437983469822630192536933733699219400702487237030559190059404716785747518429098686645393956923583506678133239534176213946664800592490311802 cp341 cp342 :=
  verified cp341 cp342 12785953203437983469822630192536933733699219400702487237030559190059404716785747518429098686645393956923583506678133239534176213946664800592490311802 (by decide +kernel)
def cp343 := entry (gaps 249 (f::(gaps 166 (t::(gaps 38 (f::(gaps 19 (f::(gaps 2 (t::(gaps 18 (t::(gaps 4 (t::(gaps 4 (t::z::d::z::(gaps 3 [z,t,z,f,z,z,z,f,t,t,z,f,z,z,f,t,f,t,t,t,z,t,z,z,t,f,t,f,t,t,z,t,t,t,z,f,z,t,z,f,z,t,f,f,t,t,f,z,z,t,t,t,t,z,t,f,f,f,f,f,f,f,z,f,f,z,t,f,f,t,t,z,f,t,z,z,z,f,z,f,z,z,f,z,f,t,f,t,f,f,t,t,f,t,f,t,f,z,t,f,t,z,z,f,z,z,f,f,f,t,t,z,f,f,f,t,f,z,f,f,t,f,z,t,f,t,t,t,t,z,f,f,z,t,f,f,t,f,f,f,t,f,f,f,z,t,z,f,t,z,t,t,t,t,z,z,z,t,f,t,f,z,z,f,t,t,f,z,t,f,f,t,t,z,f,t,t,f,t,t,z,f,t,t,f,t,t,f,t,t,t,f,z,z,z,z,z,f,t,t,f,z,z,z,f,f,t,f,z,f,f,z,z,f,t,t,f,z,z,z,z,t,z,t,t,f,f,t,t,z,f,f,t,f,f,z,z,t,z,t,z,t,f,t,z,f,z,f,f,f,t,t,t,f,f,f,f,z,z,z,z,z,z,z,z,f,z,z,z,t,t,f,f,f,z,z,f,z,z,z,f,t,z,z,z,f,t,t,z,t,f,z,z,z,t,t,t,t,z,f,z,f,z,z,t,f,z,z,f,f,u])))))))))))))))))
theorem leg343 : Path 51143812813751933879290478462565732358886544680230234850775687742337909144731952342021505169933622967401952895052316832850612358261420163144918560306 cp342 cp343 :=
  verified cp342 cp343 51143812813751933879290478462565732358886544680230234850775687742337909144731952342021505169933622967401952895052316832850612358261420163144918560306 (by decide +kernel)
def cp344 := entry (gaps 250 (t::(gaps 166 (z::(gaps 38 (t::(gaps 19 (t::(gaps 2 (z::(gaps 19 (z::(gaps 3 (z::(gaps 5 (z::z::d::t::(gaps 3 [t,z,z,f,t,f,z,t,t,t,f,f,f,z,z,f,f,f,z,f,t,f,t,f,f,f,z,t,z,z,t,z,z,f,f,f,z,z,z,t,z,t,z,z,z,z,f,t,t,z,z,f,t,z,t,z,f,t,z,t,f,f,f,t,f,z,t,z,f,t,t,z,t,f,t,z,t,t,z,t,f,f,z,z,f,f,t,f,t,t,z,t,z,t,z,z,t,f,z,f,f,z,z,z,t,z,f,z,f,t,f,z,f,f,z,f,t,f,f,f,t,z,t,f,f,z,z,t,f,f,z,t,f,f,z,f,z,t,t,f,t,t,f,f,f,f,f,t,t,t,f,t,z,t,t,z,z,f,t,z,f,z,f,z,z,f,t,t,f,f,z,t,t,z,f,f,f,f,f,f,t,t,t,z,z,t,t,f,z,f,t,z,f,f,t,z,f,f,t,f,z,z,f,f,f,f,z,f,f,z,f,t,z,z,t,z,t,z,z,f,f,f,t,t,f,t,f,z,f,f,z,t,z,f,t,z,t,f,t,f,t,z,f,t,z,f,f,t,t,t,z,z,z,z,f,t,f,z,f,f,z,t,f,z,z,t,z,f,z,z,t,t,f,t,t,f,z,f,z,z,f,z,z,f,z,f,z,t,z,z,f,t,z,z,t,f,t,t,z,t,f,f,f,z,t,z,t,z,f,t,z,u])))))))))))))))))
theorem leg344 : Path 201207552798411848485467554637722595021916085036582644579764903753496905062127069970674767212205058866546751437740739246767009942993583915070121019410 cp343 cp344 :=
  verified cp343 cp344 201207552798411848485467554637722595021916085036582644579764903753496905062127069970674767212205058866546751437740739246767009942993583915070121019410 (by decide +kernel)
def cp345 := entry (gaps 251 (f::(gaps 167 (f::(gaps 38 (z::(gaps 19 (f::(gaps 2 (f::(gaps 19 (t::(gaps 3 (f::(gaps 5 (z::z::d::z::(gaps 3 [z,t,f,t,z,z,t,z,z,f,z,z,z,t,t,t,t,z,f,z,z,z,z,t,z,t,z,t,f,f,z,t,f,z,f,f,z,t,f,z,t,t,t,f,t,z,z,t,t,t,t,t,z,z,f,f,z,f,z,f,f,t,f,f,f,f,f,t,f,t,t,t,f,z,f,z,t,f,f,t,z,t,t,t,f,z,t,t,f,t,z,z,f,z,z,t,z,t,t,t,t,t,t,z,t,z,t,f,z,f,z,f,t,t,f,z,f,f,z,t,z,z,t,f,f,f,t,t,t,f,t,f,z,f,z,z,f,t,z,z,z,t,t,f,f,f,z,t,t,f,t,t,f,z,z,f,f,z,t,t,f,t,f,z,z,z,f,t,z,f,t,z,t,z,f,z,t,t,t,f,t,t,f,t,t,t,f,f,f,z,z,t,z,z,z,f,z,z,z,f,f,f,f,z,z,t,f,f,f,z,z,f,z,z,f,f,z,f,z,t,z,t,z,t,f,t,t,f,z,z,z,t,t,f,t,f,f,z,f,z,f,f,t,f,z,f,t,f,t,t,z,t,z,f,f,t,t,z,t,z,t,f,t,t,z,z,t,t,f,f,t,t,t,z,z,z,t,f,f,z,f,f,z,f,f,f,f,t,t,z,f,z,z,f,t,z,f,t,z,z,f,z,z,t,t,t,t,t,f,z,z,z,u])))))))))))))))))
theorem leg345 : Path 801462512737051506910175859338350045674034246461992283495721767798132888713954067138930311970666451687598091240541507940188881710053070421136039101378 cp344 cp345 :=
  verified cp344 cp345 801462512737051506910175859338350045674034246461992283495721767798132888713954067138930311970666451687598091240541507940188881710053070421136039101378 (by decide +kernel)
def cp346 := entry (gaps 252 (t::(gaps 168 (f::(gaps 37 (z::(gaps 20 (z::(gaps 2 (z::(gaps 19 (t::(gaps 3 (t::(gaps 5 (f::z::d::f::(gaps 3 [z,t,z,f,z,t,f,f,t,z,t,z,z,t,z,f,z,f,t,f,t,z,z,f,f,f,f,f,f,f,z,t,f,z,z,z,t,f,z,z,f,t,t,f,f,z,z,z,z,z,f,z,z,f,t,t,z,z,f,f,z,t,t,t,f,f,f,t,t,z,f,z,f,f,t,t,t,f,z,f,t,z,t,t,z,z,f,z,z,t,f,t,z,t,z,f,f,t,t,z,f,t,f,f,t,t,t,z,z,t,t,f,f,f,t,f,f,f,f,f,t,f,t,f,z,t,t,z,f,z,z,f,t,t,f,t,f,f,t,t,f,f,z,z,t,z,f,f,z,z,f,f,f,f,f,z,t,z,f,f,f,t,f,f,z,t,f,z,t,t,z,f,z,z,f,t,f,f,t,z,z,z,f,z,f,z,t,z,t,z,z,f,f,f,t,f,t,z,t,z,f,z,z,z,f,f,z,z,t,z,t,f,f,t,t,z,t,t,z,z,f,t,t,t,z,t,z,f,f,f,f,f,f,f,z,z,t,f,f,z,f,z,f,t,t,z,z,t,f,t,z,f,z,z,z,z,f,t,z,f,z,z,z,z,f,t,f,t,f,f,f,z,f,z,t,f,f,z,z,t,f,t,f,f,t,t,t,z,t,z,t,f,z,f,z,z,t,z,z,f,f,f,z,t,f,t,t,t,f,t,z,z,t,f,u])))))))))))))))))
theorem leg346 : Path 3205850050947957933356143870201426013503044546966909757731772466627955472804290955472829956409594593935589363700814773131552043861800601738465823601426 cp345 cp346 :=
  verified cp345 cp346 3205850050947957933356143870201426013503044546966909757731772466627955472804290955472829956409594593935589363700814773131552043861800601738465823601426 (by decide +kernel)
def cp347 := entry (gaps 253 (f::(gaps 169 (z::(gaps 37 (z::(gaps 20 (t::(gaps 2 (z::(gaps 19 (f::(gaps 3 (z::(gaps 5 (t::z::d::f::(gaps 3 [z,z,f,f,f,z,t,z,t,z,f,f,t,t,f,f,t,z,f,t,f,t,f,t,t,t,f,t,t,f,t,f,t,z,t,f,z,z,f,t,t,z,f,z,z,z,t,t,z,z,t,f,z,t,z,z,t,f,f,z,z,z,z,f,f,z,f,f,t,t,f,f,f,f,z,f,z,f,t,f,z,f,t,z,f,z,z,f,t,t,t,t,f,t,z,f,f,z,t,t,f,f,f,z,t,t,z,z,t,t,f,z,t,t,t,f,f,t,z,t,f,z,f,z,t,t,f,f,t,f,t,t,t,f,t,t,t,z,t,z,z,f,f,f,t,f,t,z,t,t,f,z,z,z,f,f,z,t,z,t,t,f,f,t,f,f,f,t,f,t,z,z,t,z,z,f,z,z,f,t,t,z,z,z,z,t,t,t,f,f,z,z,f,z,z,t,t,z,t,t,z,t,z,f,f,f,f,z,f,f,f,f,z,z,f,t,z,z,z,t,t,t,f,t,z,f,f,f,f,z,f,t,t,t,z,t,z,z,z,f,f,t,f,f,t,t,z,z,f,f,z,z,t,f,z,t,t,f,z,z,t,t,f,z,f,f,z,t,f,f,z,z,z,f,z,t,t,f,z,t,z,f,f,z,f,t,t,z,z,z,z,f,t,f,f,z,t,t,z,f,t,t,f,t,z,f,t,t,f,f,z,f,t,z,f,u])))))))))))))))))
theorem leg347 : Path 12823400203791583639140015913653729884819085748986579654675975261947245809094658120204262937202821267607364928140424106749924165841565995261604979598012 cp346 cp347 :=
  verified cp346 cp347 12823400203791583639140015913653729884819085748986579654675975261947245809094658120204262937202821267607364928140424106749924165841565995261604979598012 (by decide +kernel)
def cp348 := entry (gaps 254 (t::(gaps 169 (t::(gaps 38 (f::(gaps 20 (f::(gaps 2 (f::(gaps 19 (t::(gaps 3 (t::(gaps 5 (z::z::d::t::(gaps 3 [t,z,z,t,f,z,t,z,z,t,f,f,z,f,z,z,t,z,t,z,z,z,t,f,z,t,f,z,t,z,z,t,t,f,z,f,f,t,z,z,z,f,t,t,t,f,t,t,f,z,t,t,f,f,t,z,z,z,f,f,f,z,z,f,t,t,f,f,f,z,z,z,t,f,f,t,f,z,f,f,t,z,f,t,f,f,f,z,z,f,z,f,z,z,t,t,t,t,z,f,t,z,f,f,t,t,t,t,f,z,z,t,z,f,f,z,f,f,t,f,f,t,z,t,f,z,f,t,f,z,f,t,t,f,f,z,z,f,z,t,t,f,t,f,f,t,t,z,t,f,z,z,z,z,z,z,f,f,f,t,f,t,z,z,f,t,z,f,z,t,z,t,t,t,t,f,z,z,f,t,z,f,z,t,f,t,f,t,z,t,f,t,t,f,t,t,t,z,t,f,t,z,z,z,z,t,t,f,z,f,f,z,t,t,t,f,z,t,t,t,t,f,f,f,z,z,f,t,f,t,t,t,f,t,t,f,f,z,z,z,t,f,f,f,f,f,z,t,f,t,f,f,t,f,t,f,z,z,z,t,t,z,z,z,t,z,f,z,f,f,t,f,f,z,t,z,f,f,t,t,t,f,t,f,f,z,t,z,f,z,z,f,z,f,z,t,t,f,z,t,z,t,f,f,z,t,z,t,f,z,t,f,z,z,t,z,u])))))))))))))))))
theorem leg348 : Path 51293600815166334556560020331650948901544162083224691383021034853459680488990492155916743295945597670873381430898772767135639724910321129999648186378272 cp347 cp348 :=
  verified cp347 cp348 51293600815166334556560020331650948901544162083224691383021034853459680488990492155916743295945597670873381430898772767135639724910321129999648186378272 (by decide +kernel)
def cp349 := entry (gaps 255 (f::(gaps 170 (t::(gaps 38 (z::(gaps 20 (z::(gaps 2 (z::(gaps 19 (f::(gaps 3 (z::(gaps 5 (t::z::d::z::(gaps 3 [z,t,t,t,t,z,t,z,z,f,t,z,f,z,z,t,f,z,t,f,z,f,z,f,t,t,f,f,z,z,z,t,t,z,f,t,t,f,z,f,f,t,f,t,z,t,z,t,t,t,t,z,z,t,f,z,t,z,f,z,t,f,t,t,t,f,t,z,f,f,t,t,z,z,t,f,t,t,t,f,f,z,t,z,f,z,z,z,t,z,z,f,t,t,t,t,t,z,f,f,z,z,z,z,t,t,z,t,z,f,f,t,t,f,t,t,f,f,f,f,t,z,z,f,z,f,z,z,z,t,z,z,f,z,z,z,f,f,t,t,t,t,t,t,f,t,z,t,z,z,z,t,t,f,z,f,f,t,f,z,f,t,z,z,f,t,z,t,z,z,z,f,t,t,f,t,f,z,f,t,f,t,z,f,t,f,f,f,t,f,z,z,f,t,z,z,f,f,t,z,z,f,f,f,z,f,f,f,f,z,f,t,t,z,f,z,z,f,f,z,f,f,z,z,t,f,t,t,t,f,z,t,f,f,f,z,t,f,z,t,f,f,z,f,z,t,f,z,f,f,f,f,f,t,f,z,f,t,z,z,t,t,t,z,t,z,f,t,f,z,f,t,f,f,z,f,f,t,z,t,t,f,f,f,z,t,t,t,f,f,z,f,f,f,f,t,f,f,t,t,t,t,z,z,t,t,t,t,z,t,t,z,t,z,t,t,t,f,u])))))))))))))))))
theorem leg349 : Path 205174403260665338226240038003639824968444467420177138296401273219509419208289906744350002960130968716067887267961811017983498260077361155417065952699026 cp348 cp349 :=
  verified cp348 cp349 205174403260665338226240038003639824968444467420177138296401273219509419208289906744350002960130968716067887267961811017983498260077361155417065952699026 (by decide +kernel)
def cp350 := entry (gaps 256 (t::(gaps 170 (z::(gaps 38 (f::(gaps 20 (t::(gaps 2 (z::(gaps 19 (t::(gaps 4 (z::(gaps 5 (t::z::d::f::(gaps 3 [t,z,z,z,t,z,t,t,t,f,t,f,z,z,f,t,t,f,z,f,z,z,t,f,t,t,z,z,f,z,z,t,t,z,f,t,t,f,z,t,t,t,z,z,z,f,z,z,t,z,f,t,f,f,f,z,t,f,f,f,t,t,f,f,f,z,z,t,t,f,z,z,f,t,z,z,f,t,f,t,f,z,t,f,f,f,z,z,f,f,t,f,z,z,z,z,z,t,t,z,z,f,f,z,f,f,z,z,z,f,z,z,t,z,f,f,t,t,t,z,t,z,f,z,t,f,f,z,z,f,f,t,f,z,t,t,t,z,z,t,f,f,t,z,t,t,f,f,f,t,t,z,t,f,z,t,t,f,t,f,f,f,z,z,f,t,z,z,t,f,z,t,z,t,z,t,z,t,f,t,t,f,t,z,t,f,z,z,z,z,t,t,t,z,t,f,t,t,t,t,t,f,t,z,t,z,t,t,f,z,z,f,t,t,z,z,f,t,f,t,t,f,f,z,t,f,t,f,f,t,z,t,z,z,t,z,f,z,t,f,z,f,t,t,f,f,z,z,t,t,t,z,z,t,f,f,z,t,z,t,t,z,f,f,z,f,f,f,f,z,t,f,t,t,t,t,f,z,z,z,t,f,z,z,t,t,f,t,f,z,t,f,t,t,t,z,f,z,f,t,t,t,z,f,t,f,t,t,z,z,t,z,z,z,z,t,t,f,f,u])))))))))))))))))
theorem leg350 : Path 818111204441143437675701321217736757575085793239138848505585370174796412271476544618394346818497198470828082987181514643300224244601370170311501285544490 cp349 cp350 :=
  verified cp349 cp350 818111204441143437675701321217736757575085793239138848505585370174796412271476544618394346818497198470828082987181514643300224244601370170311501285544490 (by decide +kernel)
def cp351 := entry (gaps 257 (f::(gaps 171 (f::(gaps 38 (t::(gaps 20 (z::(gaps 2 (z::(gaps 19 (t::(gaps 4 (t::(gaps 5 (t::z::d::z::(gaps 3 [t,z,z,z,t,f,t,t,z,t,t,f,z,t,f,z,f,z,z,z,f,f,f,z,f,z,z,z,f,z,t,f,t,f,t,f,t,f,t,z,z,t,z,t,z,f,z,z,t,t,z,t,t,z,f,f,t,z,z,f,f,t,z,z,z,t,f,t,z,t,z,t,f,t,f,t,f,t,f,f,t,t,t,t,z,z,f,f,z,z,f,f,z,t,z,z,f,z,f,z,f,z,z,z,z,z,z,z,z,t,z,t,f,f,z,t,z,z,z,t,f,f,t,f,z,f,t,f,t,f,z,f,z,t,t,z,f,t,f,f,z,t,t,f,z,f,z,z,f,z,z,t,f,z,f,t,z,t,f,f,z,f,t,t,z,t,z,f,f,f,t,z,z,z,t,z,t,t,z,z,f,t,z,t,f,f,t,z,t,f,f,z,f,f,t,f,t,t,f,t,f,t,f,f,z,t,t,f,z,f,t,f,z,f,t,t,f,f,z,t,z,f,z,t,t,f,t,z,t,f,f,t,t,z,f,f,z,f,t,t,f,t,z,z,t,t,f,f,t,f,t,f,f,z,f,t,z,f,z,f,t,t,z,z,t,t,f,z,z,z,z,t,t,f,z,f,f,t,z,z,t,z,t,z,t,f,f,f,f,t,t,z,f,t,t,z,t,f,f,z,t,t,z,t,z,f,f,t,z,f,t,t,z,z,z,t,f,f,z,f,u])))))))))))))))))
theorem leg351 : Path 3269858409163055835473546454074124488001651096514985689342321757995944384523087677936832695826625141810867415583413244981287691419760368185138742279101290 cp350 cp351 :=
  verified cp350 cp351 3269858409163055835473546454074124488001651096514985689342321757995944384523087677936832695826625141810867415583413244981287691419760368185138742279101290 (by decide +kernel)
def cp352 := entry (gaps 258 (t::(gaps 172 (f::(gaps 38 (t::(gaps 19 (z::(gaps 3 (z::(gaps 19 (f::(gaps 4 (f::(gaps 5 (z::z::d::t::(gaps 3 [f,z,f,z,z,z,t,t,t,t,t,f,f,t,f,z,t,z,t,f,f,z,f,f,z,t,t,t,z,z,t,t,f,t,f,f,f,z,t,z,z,z,t,f,t,z,z,f,f,t,f,f,t,z,f,z,z,z,t,z,t,z,z,z,z,z,f,z,z,z,t,z,f,z,f,f,t,f,t,t,z,f,z,z,z,f,z,t,z,f,z,z,z,t,f,t,z,t,z,z,t,t,f,f,t,z,t,f,f,f,t,z,t,z,t,t,z,t,t,t,f,f,t,t,t,f,t,t,f,t,t,z,f,f,f,z,f,t,f,z,t,t,f,z,f,t,t,t,t,z,t,t,z,f,t,t,z,f,f,t,f,t,z,f,z,t,z,t,f,z,f,f,f,z,f,z,t,f,z,z,z,f,t,f,t,z,f,z,t,t,t,z,z,z,z,t,t,t,z,f,z,t,f,f,t,f,f,f,f,z,t,f,t,z,t,z,t,f,f,z,f,f,f,t,f,t,t,t,f,f,f,z,t,z,f,f,z,f,z,f,f,t,z,t,t,z,f,f,f,f,f,t,z,z,t,t,f,z,t,t,z,f,t,f,t,t,z,z,f,f,z,z,z,f,z,z,t,z,z,f,t,t,t,t,t,z,z,z,z,f,t,z,t,z,t,z,z,f,z,t,t,f,z,z,z,t,t,z,z,t,z,t,z,f,z,t,z,z,t,f,z,u])))))))))))))))))
theorem leg352 : Path 13079433547855820132905962345886621193445429466988706699343440963101090686522154397346324056954627835665733919418665804566250835402168334667755040135038940 cp351 cp352 :=
  verified cp351 cp352 13079433547855820132905962345886621193445429466988706699343440963101090686522154397346324056954627835665733919418665804566250835402168334667755040135038940 (by decide +kernel)
def cp353 := entry (gaps 259 (f::(gaps 173 (z::(gaps 38 (f::(gaps 19 (t::(gaps 3 (f::(gaps 19 (t::(gaps 4 (f::(gaps 5 (t::z::d::z::(gaps 3 [z,z,f,t,z,f,z,f,f,t,f,t,z,t,z,f,t,z,t,t,z,f,z,z,z,t,t,t,t,f,f,t,f,t,f,t,f,t,f,z,f,z,z,f,t,z,z,t,t,t,f,f,t,t,t,z,f,f,f,z,f,f,z,f,f,z,t,f,z,z,f,t,t,f,t,f,f,f,z,z,z,z,t,f,z,t,t,f,t,f,f,t,f,t,t,t,z,t,f,z,z,z,f,t,z,f,f,z,f,f,f,t,z,z,t,f,f,t,z,f,z,z,f,t,f,t,t,t,z,z,f,f,t,z,f,t,t,f,t,t,t,t,z,f,f,t,f,z,t,z,f,z,f,f,f,f,t,f,f,t,f,t,z,f,f,f,z,z,z,z,t,z,z,t,z,t,f,z,t,t,f,f,t,t,t,z,t,f,f,z,t,t,t,z,t,t,t,t,t,f,z,z,f,f,f,z,z,z,t,z,f,f,f,t,f,f,z,t,t,t,t,f,t,z,f,t,z,t,z,f,f,f,t,t,z,f,z,f,f,z,t,f,z,f,t,t,f,z,z,z,z,t,z,t,t,z,z,f,z,z,f,f,t,f,f,z,z,t,f,z,t,f,f,z,t,f,f,t,z,f,z,t,t,t,t,z,f,z,z,f,z,z,z,z,z,z,f,f,f,t,f,f,t,z,z,t,f,z,f,t,t,t,t,f,f,t,t,z,t,z,t,t,f,u])))))))))))))))))
theorem leg353 : Path 52317734102626877322635625913136608015220542948883590739347917783521675894513880004335525408867596506813313307278440089620558089257631519420402942869739630 cp352 cp353 :=
  verified cp352 cp353 52317734102626877322635625913136608015220542948883590739347917783521675894513880004335525408867596506813313307278440089620558089257631519420402942869739630 (by decide +kernel)
def cp354 := entry (gaps 260 (t::(gaps 173 (t::(gaps 39 (t::(gaps 19 (z::(gaps 3 (f::(gaps 19 (z::(gaps 4 (t::(gaps 5 (z::z::d::f::(gaps 3 [t,f,f,z,f,z,z,z,f,t,f,z,f,t,t,f,z,z,t,f,z,z,z,z,z,f,f,f,t,t,t,t,z,t,t,t,f,z,t,t,z,t,t,f,f,t,t,z,z,z,f,t,z,t,z,t,z,z,z,t,z,z,t,t,t,t,z,t,f,z,z,z,t,f,z,z,z,t,t,z,z,f,f,z,t,f,t,t,t,z,t,t,z,z,f,f,f,z,t,z,f,f,z,z,f,f,t,f,z,f,t,t,f,f,f,t,t,f,f,t,t,t,f,t,z,f,z,t,z,t,t,z,z,f,t,f,f,z,z,f,f,t,t,t,z,t,f,t,t,z,f,z,z,z,t,z,f,z,z,t,z,t,z,f,t,f,t,z,t,z,t,z,f,t,f,z,z,t,t,z,z,f,z,f,f,f,z,f,t,z,t,z,f,f,t,t,z,z,t,f,f,f,f,z,z,f,z,z,f,f,z,z,z,z,z,t,t,z,f,z,f,f,f,z,t,f,f,t,f,t,z,t,z,t,t,z,z,f,t,z,t,f,t,t,z,f,f,z,f,z,z,z,z,f,t,t,t,t,f,f,f,f,t,f,z,z,z,z,f,z,z,t,f,f,z,t,t,z,z,t,f,t,f,t,t,z,t,f,z,f,f,z,z,z,z,z,f,t,t,z,f,z,f,z,f,t,z,t,f,z,t,t,t,f,z,f,t,z,z,z,z,t,f,f,u])))))))))))))))))
theorem leg354 : Path 209270936410507509290542459289831326127844418540907416668052416151093497564974049871111756078047133891723027974212042175621824074794665710284767229608430098 cp353 cp354 :=
  verified cp353 cp354 209270936410507509290542459289831326127844418540907416668052416151093497564974049871111756078047133891723027974212042175621824074794665710284767229608430098 (by decide +kernel)
def cp355 := entry (gaps 261 (f::(gaps 174 (t::(gaps 39 (f::(gaps 19 (f::(gaps 3 (z::(gaps 19 (z::(gaps 4 (z::(gaps 5 (f::z::d::f::(gaps 3 [f,z,t,t,t,t,z,t,z,t,t,f,f,z,f,t,f,f,t,f,t,f,t,f,z,t,t,z,t,f,f,z,f,t,z,z,f,f,t,t,z,f,t,z,f,t,t,f,t,t,t,f,f,f,t,f,f,f,z,t,f,f,z,f,z,t,t,z,t,t,t,f,f,t,z,z,t,z,z,z,t,z,z,t,f,t,t,t,f,z,t,t,f,f,f,f,f,f,f,f,z,f,t,f,t,f,t,z,f,f,t,t,z,z,f,f,f,z,t,f,f,z,t,z,z,f,t,t,t,t,f,f,t,f,f,f,t,t,t,z,f,f,f,t,t,z,f,f,f,t,z,z,z,f,f,z,z,z,z,f,t,f,z,f,z,z,t,z,t,z,z,f,t,z,z,z,z,t,f,t,t,f,z,z,f,z,t,f,t,f,t,f,z,z,z,z,t,f,f,z,t,z,z,z,f,z,f,z,z,f,z,f,z,t,f,z,t,f,f,t,t,f,t,f,t,f,f,z,z,t,f,t,t,t,z,t,t,z,z,t,t,f,f,z,f,f,t,t,f,f,z,f,z,t,z,f,f,f,t,f,z,t,t,f,t,f,t,z,f,t,z,z,t,t,t,z,f,z,f,t,z,f,f,f,t,z,z,f,t,f,t,f,z,z,z,z,f,z,t,z,t,f,f,f,f,z,z,z,f,t,t,f,t,f,t,f,z,z,f,z,z,t,z,z,f,u])))))))))))))))))
theorem leg355 : Path 837083745642030037162169792796610198578339920909002720382870409621380784246796564255625073257542510296455400423864999380153122349975680230930705957778009330 cp354 cp355 :=
  verified cp354 cp355 837083745642030037162169792796610198578339920909002720382870409621380784246796564255625073257542510296455400423864999380153122349975680230930705957778009330 (by decide +kernel)
def cp356 := entry (gaps 262 (t::(gaps 174 (z::(gaps 39 (z::(gaps 20 (t::(gaps 3 (t::(gaps 19 (z::(gaps 4 (z::(gaps 5 (z::z::d::t::(gaps 3 [f,z,t,z,f,z,z,t,t,z,z,t,z,z,t,f,t,t,t,z,f,f,t,z,t,z,z,z,f,z,z,t,t,t,t,z,z,t,z,z,t,t,f,t,z,z,t,z,f,t,t,f,z,f,f,t,f,z,t,t,t,z,z,t,f,f,f,t,f,f,f,z,t,f,t,z,t,f,t,z,z,z,f,z,f,z,f,f,f,z,z,f,z,z,f,f,f,z,t,t,f,t,z,z,t,z,z,t,t,z,t,f,z,t,t,f,t,z,t,t,z,t,z,t,z,z,z,f,t,t,z,t,t,z,z,z,t,f,t,f,z,z,z,t,f,t,t,t,f,f,f,f,f,f,f,t,f,t,t,t,z,f,t,z,f,t,t,t,f,z,f,t,z,z,z,f,t,f,z,z,f,t,f,t,t,f,t,z,z,z,f,z,f,f,t,z,z,f,t,f,f,z,f,f,f,z,f,f,t,t,t,f,f,f,t,z,z,t,t,f,z,f,f,f,f,t,f,f,t,t,f,z,t,t,t,f,z,z,f,f,f,t,z,z,t,f,z,z,t,z,t,t,f,z,z,f,f,f,f,t,t,f,z,t,f,t,z,f,t,f,z,t,z,f,z,t,f,f,f,z,z,t,t,t,z,z,f,f,z,f,f,f,t,z,z,z,f,f,t,t,t,z,z,z,z,t,z,z,f,z,t,f,f,f,f,f,t,z,f,f,z,t,t,z,f,z,u])))))))))))))))))
theorem leg356 : Path 3348334982568055112220547233113232830240103633300958882088795411722601256445940703615660339663408778094752238852207886594795201601001428598134003363814049674 cp355 cp356 :=
  verified cp355 cp356 3348334982568055112220547233113232830240103633300958882088795411722601256445940703615660339663408778094752238852207886594795201601001428598134003363814049674 (by decide +kernel)
def cp357 := entry (gaps 263 (f::(gaps 175 (f::(gaps 39 (t::(gaps 20 (f::(gaps 3 (t::(gaps 19 (t::(gaps 4 (t::(gaps 5 (f::z::d::f::(gaps 3 [t,f,f,z,z,z,f,t,f,t,t,z,t,z,f,t,f,z,t,f,z,z,t,z,t,z,f,t,t,t,t,t,t,f,z,z,z,f,t,t,t,z,f,t,z,z,z,f,t,t,f,z,z,t,t,z,z,z,z,t,f,f,z,t,t,z,f,t,z,t,t,t,t,t,f,z,z,t,z,f,t,t,z,f,f,t,z,f,t,z,f,t,z,z,t,t,t,t,f,t,t,z,t,t,f,t,f,t,f,t,f,f,f,z,f,f,t,t,z,f,t,t,f,f,t,f,f,z,f,f,z,z,t,f,f,z,t,f,z,f,t,t,f,t,t,t,f,t,t,z,f,t,f,f,t,f,z,f,f,t,t,z,t,t,f,t,t,t,z,z,t,f,z,f,t,f,t,z,t,t,t,z,z,z,f,t,f,z,z,t,z,z,z,z,z,f,t,f,t,z,t,t,f,z,z,f,f,t,t,z,f,t,z,t,t,f,f,z,f,t,z,f,t,t,t,f,t,t,t,t,t,f,t,f,f,z,f,z,f,f,t,f,z,t,t,t,f,f,t,t,t,t,f,z,f,z,f,f,z,t,t,z,f,z,f,t,t,t,z,t,t,z,f,f,t,z,z,z,z,t,z,t,f,t,z,f,f,t,f,f,t,t,z,z,f,z,f,t,z,t,t,z,f,z,z,t,t,z,f,f,t,z,z,z,z,z,f,z,t,t,f,t,f,z,t,f,t,f,u])))))))))))))))))
theorem leg357 : Path 13393339930272155412454056994379723356887158482868783528912495420127483145242444600725434983403295048417876534589864898142436553493377705879679476281764512770 cp356 cp357 :=
  verified cp356 cp357 13393339930272155412454056994379723356887158482868783528912495420127483145242444600725434983403295048417876534589864898142436553493377705879679476281764512770 (by decide +kernel)
def cp358 := entry (gaps 264 (t::(gaps 176 (f::(gaps 38 (z::(gaps 21 (f::(gaps 3 (z::(gaps 19 (z::(gaps 4 (z::(gaps 5 (f::z::d::z::(gaps 3 [t,t,z,z,f,z,t,z,t,z,z,z,z,t,z,f,z,z,z,t,f,f,t,t,f,f,f,z,t,z,f,t,f,z,t,t,t,z,f,z,f,z,f,f,t,f,t,t,f,z,f,z,f,f,t,z,t,z,z,t,t,z,f,z,f,z,f,f,f,f,z,z,t,t,f,z,t,f,t,z,z,z,f,t,f,z,z,t,f,z,t,f,f,z,z,t,f,f,t,z,z,f,f,f,f,z,t,z,t,z,f,t,f,f,t,f,f,t,t,z,t,t,z,z,f,t,z,t,z,f,z,z,z,f,f,z,f,t,z,z,f,z,f,f,z,z,z,t,z,z,t,f,z,z,z,t,f,t,t,z,t,f,t,z,f,z,z,z,z,t,t,f,t,f,t,f,z,z,z,f,f,f,z,t,t,z,f,t,t,z,t,t,f,z,t,f,f,f,z,z,t,t,f,z,f,z,t,z,f,t,z,f,z,t,z,z,f,z,f,f,f,f,z,t,t,t,t,f,f,z,f,f,f,f,t,z,z,f,f,f,z,t,t,z,t,f,f,f,f,t,t,z,t,z,t,z,z,f,t,z,t,t,z,t,f,f,f,z,f,f,t,f,z,t,f,f,z,z,z,t,t,t,z,f,z,t,t,z,f,z,f,t,z,f,f,f,f,z,z,z,t,z,t,f,z,t,f,z,t,t,z,z,f,z,z,z,f,f,t,f,f,f,f,t,t,z,f,f,f,u])))))))))))))))))
theorem leg358 : Path 53573359721088101358391175312146996494677001737090842682626204185318122721476247228915023747574370371998496769784992132709161776938663914743824125947329873812 cp357 cp358 :=
  verified cp357 cp358 53573359721088101358391175312146996494677001737090842682626204185318122721476247228915023747574370371998496769784992132709161776938663914743824125947329873812 (by decide +kernel)
def cp359 := entry (gaps 265 (f::(gaps 177 (z::(gaps 38 (f::(gaps 21 (f::(gaps 3 (z::(gaps 19 (t::(gaps 4 (t::(gaps 5 (z::z::d::z::(gaps 3 [z,f,f,t,z,f,t,f,z,t,z,z,t,t,z,f,f,f,f,z,t,t,f,f,z,t,f,f,f,f,z,t,t,z,z,z,t,z,z,f,z,t,t,z,f,z,t,t,z,t,t,t,t,z,z,t,z,f,f,t,z,f,t,t,f,f,z,f,f,f,z,f,t,f,f,t,f,t,z,z,f,z,z,t,f,z,z,z,t,z,f,f,f,t,f,f,z,f,t,z,f,f,z,z,f,z,z,z,t,t,t,z,z,t,t,f,t,t,t,z,z,z,z,f,z,z,f,t,z,f,z,t,z,f,t,z,t,t,t,z,t,t,z,z,t,z,z,f,t,f,f,z,f,t,z,z,f,z,t,z,t,f,z,f,t,z,f,z,t,t,f,t,f,f,z,t,f,z,z,z,f,z,f,f,z,f,t,z,f,t,t,z,z,z,t,f,f,z,f,z,f,t,f,z,t,z,t,t,z,t,f,t,f,f,f,t,f,t,z,z,f,t,f,t,f,z,f,f,t,t,t,f,t,t,t,f,t,z,t,f,f,z,t,f,z,z,z,f,z,f,t,f,z,f,z,t,t,t,z,f,z,f,t,z,f,f,t,t,f,z,f,t,z,t,f,f,f,z,z,t,f,t,z,t,f,t,f,z,t,f,f,z,z,t,t,t,t,f,z,z,t,t,t,z,t,t,z,t,t,f,z,f,f,f,z,z,f,t,z,f,z,z,z,f,t,z,t,t,t,z,u])))))))))))))))))
theorem leg359 : Path 214293438884351885142139648583216089045836374753979079297481039246080681026411167100351913117092949483681537660847093081108027893592214340458042867920974676988 cp358 cp359 :=
  verified cp358 cp359 214293438884351885142139648583216089045836374753979079297481039246080681026411167100351913117092949483681537660847093081108027893592214340458042867920974676988 (by decide +kernel)
def cp360 := entry (gaps 266 (t::(gaps 177 (t::(gaps 39 (f::(gaps 21 (f::(gaps 3 (f::(gaps 19 (f::(gaps 4 (t::(gaps 5 (t::z::d::t::(gaps 3 [t,f,t,f,t,t,f,f,t,t,f,f,t,f,z,z,f,f,f,f,t,f,f,f,z,t,t,t,f,t,f,f,z,t,z,f,t,f,z,z,t,f,f,f,f,t,t,t,t,t,f,t,z,t,f,f,t,f,t,z,t,t,z,f,z,z,f,z,t,t,f,z,t,z,z,f,t,t,f,t,z,f,f,f,z,f,t,t,t,z,f,t,t,t,f,t,z,t,z,z,z,z,z,f,z,t,t,f,z,t,f,z,f,t,z,z,z,t,t,f,z,t,z,t,f,z,f,t,t,f,f,t,z,t,z,f,z,z,t,f,z,z,z,t,z,z,f,t,z,f,z,t,t,z,f,f,f,f,f,f,z,t,f,t,t,f,t,f,f,t,f,t,f,z,f,z,z,t,z,t,t,f,z,f,z,t,z,z,f,t,f,t,t,z,f,f,f,t,z,f,z,f,f,z,z,t,t,f,t,f,t,f,f,t,f,t,f,t,t,f,t,t,z,f,f,z,z,t,t,t,z,f,f,t,f,z,z,z,z,z,z,z,z,t,t,t,t,f,f,f,z,t,t,t,f,f,z,f,f,z,t,z,t,z,t,z,z,z,t,z,t,f,f,t,f,f,t,f,z,t,z,f,z,z,f,f,f,t,t,z,z,t,z,t,f,t,t,f,t,z,t,f,t,z,z,t,z,z,t,f,t,f,t,t,f,z,f,z,z,t,f,z,z,f,z,z,z,t,t,z,z,u])))))))))))))))))
theorem leg360 : Path 857173755537407540568558548905444087707914839683178324189640759881737681148264859693482552111165611278617586051196976435485710655610091227450892299572859401026 cp359 cp360 :=
  verified cp359 cp360 857173755537407540568558548905444087707914839683178324189640759881737681148264859693482552111165611278617586051196976435485710655610091227450892299572859401026 (by decide +kernel)
def cp361 := entry (gaps 267 (f::(gaps 178 (t::(gaps 39 (f::(gaps 21 (z::(gaps 3 (f::(gaps 19 (t::(gaps 4 (z::(gaps 5 (z::z::d::f::(gaps 3 [t,f,t,t,f,z,t,f,z,t,f,t,t,z,z,f,z,t,z,t,f,z,f,f,t,t,z,t,t,f,f,z,t,f,t,z,f,z,z,f,t,z,z,t,f,t,z,t,f,t,t,t,f,f,f,z,t,f,t,z,t,t,f,t,f,f,z,f,z,t,f,f,t,z,f,z,f,z,t,z,f,f,f,t,f,z,z,t,f,z,f,f,f,t,z,z,t,z,z,z,t,t,z,t,t,z,z,f,z,t,f,f,z,z,t,f,f,f,f,t,f,z,f,f,z,z,f,t,t,z,f,z,z,z,t,t,f,f,z,f,f,t,t,z,f,z,z,t,z,t,t,z,f,t,z,t,f,t,t,z,f,t,t,z,f,f,t,f,t,f,f,t,f,t,z,t,t,f,t,f,z,t,f,z,z,z,z,f,z,t,z,z,f,f,f,z,f,f,t,f,z,t,t,t,z,f,f,f,z,z,z,t,z,z,z,z,t,t,f,t,t,f,z,t,t,t,f,f,z,z,t,f,t,z,z,f,t,t,t,f,t,z,z,z,t,f,t,t,z,z,t,z,t,z,t,t,z,z,z,z,z,t,f,z,z,f,z,f,t,z,z,t,f,z,t,f,z,f,t,t,t,f,f,z,f,t,t,z,t,z,f,t,t,t,z,f,t,f,f,z,z,f,f,z,f,t,t,z,t,z,f,f,f,t,f,t,f,f,z,t,z,t,z,f,f,z,z,t,f,z,f,t,f,u])))))))))))))))))
theorem leg361 : Path 3428695022149630162274234150194356082356228699399975303758279642424365681635678467500719245339109306602814288460439229643150388933206368487485966886683083161754 cp360 cp361 :=
  verified cp360 cp361 3428695022149630162274234150194356082356228699399975303758279642424365681635678467500719245339109306602814288460439229643150388933206368487485966886683083161754 (by decide +kernel)
def cp362 := entry (gaps 268 (t::(gaps 178 (z::(gaps 40 (f::(gaps 20 (z::(gaps 3 (t::(gaps 20 (z::(gaps 3 (z::(gaps 6 (t::z::d::t::(gaps 3 [z,f,z,t,z,t,f,z,z,t,f,z,f,t,f,f,f,z,z,f,f,f,t,f,t,z,z,t,f,f,z,f,f,f,f,z,f,z,z,t,z,z,z,z,z,z,z,f,z,f,f,t,z,t,t,z,z,t,z,z,t,t,t,t,z,t,z,f,z,t,z,t,z,t,f,z,f,f,f,t,z,f,z,z,f,f,z,z,f,f,f,z,z,f,z,t,t,f,t,z,f,t,f,f,f,t,z,f,z,t,z,z,f,t,t,t,f,t,t,f,z,z,t,z,f,z,z,f,f,t,f,z,t,z,f,f,z,z,t,t,f,f,f,t,f,t,t,t,t,t,t,t,z,z,f,t,f,f,t,t,f,t,f,z,z,f,f,f,z,t,z,t,f,f,t,z,f,f,f,z,f,z,z,f,t,z,z,f,z,f,t,t,t,t,f,t,t,t,t,z,f,z,t,z,f,f,t,t,z,t,f,t,t,t,f,f,t,t,z,t,z,f,t,t,f,z,z,z,f,f,z,z,f,z,z,z,t,f,t,z,f,f,f,f,t,t,z,z,f,f,t,z,z,f,z,f,t,t,z,f,z,f,t,t,z,t,z,t,z,f,f,z,t,f,z,t,f,f,z,t,t,f,z,t,f,z,t,z,z,z,t,z,t,t,z,t,z,f,z,t,z,f,t,f,f,z,t,z,z,z,t,t,t,z,f,f,f,z,t,t,t,t,t,f,t,f,z,t,z,t,f,z,f,f,u])))))))))))))))))
theorem leg362 : Path 13599067114539669782214320424682435742044218231256207203481070591802328879207118793818786298900222035861905414170899173085731819133347258751485113450994997158110 cp361 cp362 :=
  verified cp361 cp362 13599067114539669782214320424682435742044218231256207203481070591802328879207118793818786298900222035861905414170899173085731819133347258751485113450994997158110 (by decide +kernel)
def cp363 := entry (gaps 269 (f::(gaps 179 (f::(gaps 40 (t::(gaps 20 (f::(gaps 3 (t::(gaps 20 (f::(gaps 3 (f::(gaps 6 (z::z::d::z::(gaps 3 [t,t,t,f,f,f,z,t,f,f,t,f,f,z,f,t,t,f,z,z,t,f,f,z,t,z,t,t,f,t,f,f,f,f,f,t,z,z,z,t,t,f,z,f,t,z,z,z,f,t,z,z,t,t,t,t,z,t,z,t,f,t,f,z,z,t,z,z,z,f,z,t,z,f,t,z,z,t,z,z,f,f,t,z,f,f,t,t,t,z,z,z,f,f,z,f,f,z,z,z,f,f,f,t,t,t,t,f,z,z,z,t,f,z,t,z,t,z,t,t,f,z,t,f,z,f,t,z,t,t,z,f,t,f,t,z,z,z,f,f,t,z,z,f,t,f,t,t,z,z,t,f,t,z,f,t,t,f,f,f,t,z,t,z,z,z,f,z,f,z,z,f,f,z,z,f,f,t,t,z,z,t,t,t,f,z,f,f,z,z,z,f,f,z,f,t,z,z,t,z,f,t,t,z,t,f,z,t,t,f,t,f,t,f,z,t,f,z,z,f,f,f,z,t,f,z,t,t,t,t,t,t,z,f,t,f,z,z,f,t,f,z,z,f,f,f,z,t,f,t,z,f,f,t,f,z,t,z,f,z,t,z,t,t,z,f,t,z,z,z,z,z,f,z,z,f,z,z,t,t,f,f,t,t,z,t,t,t,z,z,t,t,t,f,z,z,z,t,f,t,t,f,z,f,z,t,t,t,z,z,t,f,t,z,t,t,t,f,t,f,t,t,t,f,f,f,t,t,t,t,z,t,f,t,z,u])))))))))))))))))
theorem leg363 : Path 54280555484099828261974665522634754380796176358681134802372234389314181669492875451757596847259215939890548324973930675644291800595099624551573893615963384377254 cp362 cp363 :=
  verified cp362 cp363 54280555484099828261974665522634754380796176358681134802372234389314181669492875451757596847259215939890548324973930675644291800595099624551573893615963384377254 (by decide +kernel)
def cp364 := entry (gaps 270 (t::(gaps 180 (f::(gaps 40 (t::(gaps 20 (t::(gaps 2 (z::(gaps 21 (f::(gaps 3 (z::(gaps 5 (z::(gaps 2 (f::(gaps 2 [f,z,z,d,t,z,t,t,t,t,z,t,f,t,f,z,t,f,t,t,z,f,z,f,z,t,f,t,f,f,f,z,z,z,f,z,t,t,t,t,f,z,f,t,z,f,f,f,t,t,f,f,f,z,t,t,z,z,t,z,z,t,t,f,z,f,z,f,z,f,t,t,z,f,z,f,t,z,f,t,z,t,z,t,t,f,f,f,f,t,z,z,t,t,t,z,t,z,z,f,t,t,f,f,f,z,z,z,f,z,z,z,z,z,t,f,z,f,t,t,t,t,z,t,f,f,z,z,f,f,z,t,f,t,f,t,t,z,z,z,z,f,t,t,t,z,t,z,z,t,z,f,f,z,z,z,t,f,t,t,f,z,z,t,z,t,t,t,z,f,z,t,z,t,t,f,t,f,f,z,t,t,t,t,z,f,z,z,t,t,z,t,t,t,z,t,z,f,f,f,f,t,z,f,t,f,z,z,t,t,z,z,z,t,f,z,f,f,f,z,z,t,z,t,f,t,z,z,f,f,f,z,f,t,z,t,t,t,z,z,f,t,z,z,f,t,t,f,f,z,f,f,z,z,z,t,f,f,f,f,t,t,t,f,f,t,z,z,z,f,f,f,z,f,t,z,f,t,z,z,t,f,f,z,f,t,z,z,t,t,z,f,t,f,t,f,t,z,z,t,z,f,t,f,t,f,f,t,f,t,z,f,t,z,f,z,z,t,t,f,f,f,f,t,t,f,z,z,f,t,t,t,z,z,f,f,z,z,u])))))))))))))))))))
theorem leg364 : Path 150563073609438852318805770528425195205093994937623818283682425975408447023555531018639967704994319735978611575044797693264925180105415972070000838531779928155634 cp363 cp364 :=
  verified cp363 cp364 150563073609438852318805770528425195205093994937623818283682425975408447023555531018639967704994319735978611575044797693264925180105415972070000838531779928155634 (by decide +kernel)
def cp365 := entry (gaps 271 (f::(gaps 181 (z::(gaps 40 (t::(gaps 20 (t::(gaps 2 (f::(gaps 21 (f::(gaps 3 (f::(gaps 5 (z::(gaps 2 (t::(gaps 2 [t,f,z,d,t,t,z,z,t,z,t,f,f,t,z,t,f,f,z,z,t,z,t,z,f,z,t,f,f,f,t,z,z,z,z,f,z,f,t,z,z,t,z,t,t,t,t,f,z,z,z,t,t,f,t,f,z,z,z,f,f,f,t,t,t,z,z,z,f,t,z,t,t,f,z,f,z,t,z,t,t,t,z,t,f,f,f,t,f,z,f,f,z,t,f,t,t,f,f,t,f,z,f,t,z,f,t,z,t,t,z,z,f,t,t,t,z,f,z,z,t,z,z,t,f,f,z,f,f,t,f,z,t,f,z,t,z,f,f,t,z,z,t,t,f,t,f,z,z,t,t,t,t,f,f,t,z,z,t,t,f,z,f,t,f,f,z,f,t,z,f,z,z,f,t,f,z,t,t,f,t,z,f,z,z,f,z,f,t,f,t,f,f,f,t,z,t,t,z,z,t,z,t,t,z,t,t,t,f,f,t,t,f,t,z,f,z,f,z,z,z,z,f,t,z,f,z,t,t,f,f,t,t,t,t,t,z,f,t,z,f,t,t,f,f,f,t,z,z,z,t,t,f,f,z,z,f,t,f,f,f,z,z,f,t,f,z,t,t,f,t,z,t,t,f,t,t,f,t,z,t,z,z,t,f,z,z,f,t,f,z,t,z,f,f,f,f,z,f,t,t,f,z,f,f,f,z,f,f,f,z,t,z,z,t,f,z,t,f,f,z,z,z,f,t,f,t,z,f,z,t,t,z,f,f,t,f,z,t,f,u])))))))))))))))))))
theorem leg365 : Path 535693146110794948546130190551586958502285269253394552208923192319785508439806135122234979107449537073602441536429859406865975803120292402164848809737491343922780 cp364 cp365 :=
  verified cp364 cp365 535693146110794948546130190551586958502285269253394552208923192319785508439806135122234979107449537073602441536429859406865975803120292402164848809737491343922780 (by decide +kernel)
def cp366 := entry (gaps 272 (t::(gaps 181 (t::(gaps 41 (f::(gaps 20 (t::(gaps 2 (f::(gaps 21 (t::(gaps 3 (t::(gaps 5 (t::(gaps 2 (t::(gaps 2 [z,z,z,d,t,z,z,t,z,f,f,f,z,f,f,z,t,t,f,f,t,t,t,f,z,f,f,f,f,f,z,t,t,f,t,t,t,f,z,t,z,z,z,z,t,t,z,f,f,f,z,z,f,f,z,z,f,t,t,z,t,f,f,t,t,z,f,t,z,z,z,f,z,z,f,t,t,z,t,z,t,f,t,f,t,t,f,t,t,t,t,t,z,f,t,t,f,t,t,z,z,f,z,z,f,z,f,z,f,z,f,f,z,t,z,t,t,t,z,f,t,z,z,f,z,t,f,z,z,f,z,t,z,f,f,f,f,t,t,z,f,t,z,t,f,f,z,z,f,z,z,t,t,t,t,z,t,t,z,z,t,t,f,f,t,t,z,z,f,t,z,t,z,t,z,f,f,z,f,f,f,t,z,t,t,t,t,f,z,f,z,z,z,t,t,z,t,t,f,f,f,t,f,t,z,f,t,f,f,z,z,f,z,t,z,f,z,z,t,f,t,z,t,t,t,f,f,z,z,f,t,f,z,t,t,t,t,z,t,t,f,t,f,t,z,f,f,t,z,f,t,f,f,f,t,f,f,t,t,f,z,z,f,z,t,f,t,z,f,t,f,f,z,z,z,f,z,z,f,z,z,z,f,t,z,t,z,f,z,f,t,t,t,f,t,t,t,f,f,z,t,f,t,f,t,t,f,f,t,t,f,t,t,z,t,z,t,t,z,z,t,z,z,f,z,f,f,z,t,f,t,f,z,t,t,z,f,t,t,z,f,u])))))))))))))))))))
theorem leg366 : Path 2142772584443179794184520715688669479090300081856854504003402570646094949770868615193142899521839979757535419350410367735914744141848217406310550788346974136153024 cp365 cp366 :=
  verified cp365 cp366 2142772584443179794184520715688669479090300081856854504003402570646094949770868615193142899521839979757535419350410367735914744141848217406310550788346974136153024 (by decide +kernel)
def cp367 := entry (gaps 273 (f::(gaps 182 (t::(gaps 41 (t::(gaps 20 (f::(gaps 2 (z::(gaps 21 (f::(gaps 3 (t::(gaps 5 (z::(gaps 2 (z::(gaps 2 [f,f,z,d,t,z,f,t,t,f,t,z,z,f,z,f,f,f,t,f,z,t,t,t,z,z,z,z,f,t,z,z,f,t,f,f,t,f,t,t,t,z,t,z,z,t,z,z,z,z,z,f,f,f,t,t,f,f,z,f,f,z,z,f,f,t,f,f,f,z,t,f,z,t,f,t,f,f,t,z,z,z,z,f,z,f,z,t,t,z,z,f,f,t,z,f,z,f,f,t,f,f,z,f,z,f,t,t,t,t,f,z,z,f,t,f,f,t,f,f,f,z,z,t,f,z,f,z,z,z,t,t,f,t,t,f,z,f,z,f,f,f,t,f,t,t,t,f,t,t,f,t,z,t,f,t,z,f,f,t,z,f,z,f,t,t,f,f,t,t,z,f,z,f,z,t,f,t,z,t,t,t,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,z,t,z,z,t,z,z,f,z,z,t,t,t,t,t,t,z,z,t,t,f,z,f,f,f,t,f,z,z,t,z,t,f,z,t,f,t,f,t,f,f,f,z,f,t,z,z,z,z,z,z,f,f,z,f,f,t,z,z,f,z,z,t,f,z,f,f,f,f,f,f,f,f,t,f,f,z,t,f,z,f,z,z,f,z,z,z,z,t,f,f,z,t,t,f,f,t,t,f,z,t,t,z,f,f,f,t,f,z,f,t,f,f,t,z,z,z,z,t,z,f,t,t,z,f,f,f,t,f,t,z,f,f,t,t,f,z,t,z,t,z,t,z,u])))))))))))))))))))
theorem leg367 : Path 8571090337772719176738082816236999561442359332270694311181320083951332715095118463452548438001553060126874868682645231634660006527646640875762127931095107212880266 cp366 cp367 :=
  verified cp366 cp367 8571090337772719176738082816236999561442359332270694311181320083951332715095118463452548438001553060126874868682645231634660006527646640875762127931095107212880266 (by decide +kernel)
def cp368 := entry (gaps 274 (t::(gaps 182 (z::(gaps 42 (z::(gaps 19 (t::(gaps 3 (f::(gaps 21 (z::(gaps 3 (t::(gaps 5 (f::(gaps 2 (t::(gaps 2 [f,t,z,d,z,z,t,t,t,f,z,z,f,t,t,t,t,t,f,f,f,t,t,f,f,t,z,f,f,z,t,z,t,t,t,f,z,f,z,f,t,z,z,t,t,f,t,f,t,t,t,f,z,f,z,t,f,f,t,t,f,z,z,z,z,z,z,z,t,z,z,t,f,t,t,z,z,t,z,f,f,t,f,z,f,f,z,z,f,t,t,t,z,z,f,z,z,z,t,t,z,f,z,t,f,z,t,f,z,f,t,z,z,z,z,f,z,t,t,f,f,z,z,z,z,z,f,t,f,t,f,t,f,f,t,f,f,t,t,t,t,t,f,t,z,f,t,z,f,z,z,t,z,z,t,f,f,z,z,f,z,f,t,t,f,t,z,f,f,f,f,t,f,t,f,t,t,f,t,t,f,f,z,z,f,f,f,f,t,f,f,f,f,t,t,f,t,t,z,f,t,t,t,t,t,f,f,z,z,t,z,f,f,z,z,z,z,f,t,t,f,t,z,t,z,f,t,f,z,t,f,f,z,t,z,f,z,z,z,z,z,f,f,f,z,t,z,t,t,z,f,t,f,t,t,f,z,z,z,z,f,z,f,f,z,z,z,f,t,z,z,f,f,t,f,f,z,t,f,f,f,z,f,f,z,z,z,t,z,z,t,t,f,f,z,f,t,f,t,t,f,z,t,t,t,z,f,t,f,z,f,z,f,z,f,z,z,t,t,f,z,t,z,t,t,t,z,f,f,z,t,t,z,t,f,t,t,t,t,t,t,t,t,f,u])))))))))))))))))))
theorem leg368 : Path 34284361255746464760693862629169060308066025794642386215187716949595628366452193617820291741701937236486787194799401048236027898081000900420667643249610576092496716 cp367 cp368 :=
  verified cp367 cp368 34284361255746464760693862629169060308066025794642386215187716949595628366452193617820291741701937236486787194799401048236027898081000900420667643249610576092496716 (by decide +kernel)
def cp369 := entry (gaps 275 (f::(gaps 183 (f::(gaps 42 (f::(gaps 19 (t::(gaps 3 (f::(gaps 21 (f::(gaps 3 (z::(gaps 5 (t::(gaps 2 (f::(gaps 2 [f,z,z,d,f,t,z,f,z,f,f,f,f,z,f,f,z,z,t,t,f,t,f,t,t,f,f,f,z,t,f,z,t,f,t,f,z,t,z,t,t,z,z,z,z,t,t,f,f,z,f,f,f,t,z,z,t,z,t,t,t,t,t,z,t,t,t,z,f,t,t,f,z,t,z,f,z,t,f,t,t,t,t,t,t,f,t,t,z,f,z,f,f,z,t,f,f,t,t,f,z,z,t,f,z,f,z,t,f,z,f,t,z,f,z,f,f,z,f,z,f,z,t,t,f,z,z,f,z,f,f,f,z,t,t,t,f,z,f,t,f,z,z,t,t,f,f,f,z,f,t,z,z,t,f,t,f,t,z,z,t,z,t,f,t,t,t,z,t,t,t,z,t,t,f,f,f,t,z,t,f,t,z,f,z,f,f,z,f,f,t,f,t,t,z,t,z,z,t,t,t,f,f,z,z,z,f,f,z,t,f,z,f,t,z,t,f,t,z,z,f,t,f,t,t,f,z,t,z,t,t,z,z,t,t,f,z,t,f,t,t,t,f,z,t,z,z,t,f,f,t,z,f,t,t,t,t,t,f,f,f,t,f,f,z,f,z,t,t,z,f,t,t,f,t,t,t,z,z,z,z,t,f,t,f,z,z,t,t,z,t,f,f,z,t,f,z,f,f,t,f,t,t,f,t,z,t,z,f,t,f,f,f,f,f,f,z,t,f,f,t,t,t,t,f,t,z,t,t,f,t,f,z,z,f,f,t,t,t,t,t,t,t,f,f,u])))))))))))))))))))
theorem leg369 : Path 137137444927641447096516981880897303294560691644129153831213304412172810971880493947194360421484816562399732606807939851623290095606588533643406450239360574199409924 cp368 cp369 :=
  verified cp368 cp369 137137444927641447096516981880897303294560691644129153831213304412172810971880493947194360421484816562399732606807939851623290095606588533643406450239360574199409924 (by decide +kernel)
def cp370 := entry (gaps 276 (t::(gaps 184 (f::(gaps 41 (z::(gaps 20 (t::(gaps 2 (f::(gaps 22 (z::(gaps 2 (f::(gaps 5 (t::(gaps 3 (f::(gaps 2 [t,f,z,d,f,t,f,t,t,t,f,t,z,t,t,t,f,t,t,t,z,t,z,f,t,f,f,f,t,z,f,z,z,z,z,t,t,z,f,f,t,z,t,f,f,f,f,z,t,t,f,z,t,f,z,f,t,z,z,t,t,z,f,z,z,f,t,t,z,z,t,z,z,t,z,f,z,t,z,t,t,f,f,z,t,z,f,t,t,t,f,f,f,f,z,f,z,t,t,t,f,f,t,f,t,z,t,t,z,z,t,t,z,f,t,t,z,f,t,t,f,f,t,f,t,f,f,z,t,z,t,t,t,f,t,f,t,z,f,f,t,z,z,f,f,f,t,z,t,f,f,f,t,f,t,z,t,f,t,f,z,z,z,z,z,f,z,f,t,z,t,t,t,t,f,z,t,f,t,t,z,z,t,t,z,z,f,t,f,t,t,t,z,f,t,z,t,f,z,t,f,f,t,t,z,f,f,f,f,t,t,z,z,f,z,t,t,t,z,t,z,f,t,z,t,f,t,z,f,t,z,f,t,f,f,f,f,f,t,z,t,f,f,z,z,f,f,f,z,f,f,z,t,f,t,z,z,t,z,t,z,t,f,t,z,t,f,z,f,f,t,f,t,t,t,f,z,t,z,z,z,t,z,f,f,t,z,t,f,z,z,f,z,t,t,z,t,f,t,z,f,f,t,f,f,z,z,z,t,z,f,z,z,z,z,z,t,t,z,z,f,t,t,t,f,f,z,z,t,f,f,f,t,z,f,t,z,t,t,t,t,t,t,f,z,f,u])))))))))))))))))))
theorem leg370 : Path 504313544371628740380761324630473515803284960951602873441329296890582688713941258510751702990936846500103786107115134698535035347820726701054408820217305205866545462 cp369 cp370 :=
  verified cp369 cp370 504313544371628740380761324630473515803284960951602873441329296890582688713941258510751702990936846500103786107115134698535035347820726701054408820217305205866545462 (by decide +kernel)
def cp371 := entry (gaps 277 (f::(gaps 185 (z::(gaps 41 (f::(gaps 20 (t::(gaps 2 (f::(gaps 22 (f::(gaps 2 (z::(gaps 5 (z::(gaps 3 (t::(gaps 2 [t,t,z,d,t,t,t,f,t,z,t,t,z,t,t,t,t,f,z,t,t,f,f,z,z,f,t,t,t,t,t,t,t,t,f,t,f,f,t,f,f,t,z,f,t,f,z,t,f,t,t,z,z,z,z,f,z,f,f,t,t,f,f,t,z,t,f,z,f,t,f,f,z,z,f,f,f,z,z,z,t,z,t,z,f,t,t,z,z,z,f,z,f,f,t,z,z,f,f,z,z,t,z,z,z,t,t,t,z,f,z,t,t,z,f,f,t,f,t,f,f,t,t,f,z,z,f,f,f,z,z,f,f,f,t,z,z,z,f,t,f,z,f,t,z,z,t,f,f,f,z,z,f,t,t,t,t,z,t,z,z,t,f,f,t,t,t,t,t,f,t,t,t,f,t,t,f,f,z,t,z,z,f,t,t,t,t,z,f,f,f,f,z,f,t,z,t,f,z,z,z,z,z,z,f,z,z,t,t,z,f,t,t,f,f,f,z,f,f,f,t,t,f,t,t,z,f,f,z,z,t,t,f,z,z,z,t,f,t,t,t,t,t,t,z,t,t,f,f,t,t,f,t,f,f,f,f,f,f,f,z,f,f,z,t,z,f,z,f,z,f,t,f,z,f,f,z,f,t,z,z,t,t,f,t,z,z,z,f,t,z,f,f,t,f,z,z,f,f,z,t,t,z,f,z,t,z,z,t,t,f,f,z,z,z,z,t,f,z,f,f,z,t,t,f,z,t,z,t,z,z,z,f,z,t,z,z,z,t,t,t,t,t,f,t,f,z,u])))))))))))))))))))
theorem leg371 : Path 1973017942147577913517738695628778365838182038181497751881793266804222199682184315616965459709019475945328448558120874175348080152620474671823278901243808040926963018 cp370 cp371 :=
  verified cp370 cp371 1973017942147577913517738695628778365838182038181497751881793266804222199682184315616965459709019475945328448558120874175348080152620474671823278901243808040926963018 (by decide +kernel)
def cp372 := entry (gaps 278 (t::(gaps 185 (t::(gaps 42 (z::(gaps 20 (f::(gaps 2 (z::(gaps 22 (f::(gaps 2 (t::(gaps 5 (z::(gaps 3 (t::(gaps 2 [t,f,z,d,t,z,t,f,f,f,z,z,t,z,z,f,z,f,z,z,f,f,f,z,f,f,z,z,z,z,z,t,t,t,t,t,f,t,t,t,t,z,z,f,t,f,f,t,f,f,z,f,f,t,t,z,f,t,t,f,f,t,t,t,t,z,f,f,t,z,f,t,f,z,z,z,f,t,f,f,t,f,f,f,f,z,f,z,t,t,f,f,t,t,f,t,f,z,z,z,t,t,f,f,f,f,f,t,z,t,f,t,f,f,f,z,t,z,z,t,t,f,f,f,f,z,t,f,f,z,z,z,z,t,f,t,t,z,t,f,t,t,z,f,z,t,f,t,t,t,f,t,f,z,f,t,t,t,t,t,z,t,f,t,z,t,t,z,z,t,t,f,z,t,f,t,z,f,f,t,t,t,t,z,f,f,f,f,t,t,f,f,f,z,t,z,t,f,z,f,t,t,f,z,f,t,z,f,f,z,f,t,z,t,z,t,z,z,z,f,z,z,z,f,t,z,t,z,z,z,f,t,t,f,z,z,f,t,t,f,t,f,t,z,f,f,t,z,z,t,t,f,f,t,z,f,z,t,f,f,t,t,t,z,f,z,t,t,z,t,f,f,f,z,z,t,t,t,t,t,z,t,f,f,f,z,f,z,f,z,z,t,t,z,f,t,z,f,t,f,t,f,z,t,f,t,t,z,t,f,f,z,t,z,z,z,t,z,t,f,t,f,t,f,f,t,t,t,t,t,z,z,f,f,t,t,z,z,t,f,t,t,t,f,f,f,t,t,f,u])))))))))))))))))))
theorem leg372 : Path 7892071768590311654070954734881010827915834973685505933778907903816648584724660859547614985083619245306741782751670443306685240976256134465957917356908019017669714908 cp371 cp372 :=
  verified cp371 cp372 7892071768590311654070954734881010827915834973685505933778907903816648584724660859547614985083619245306741782751670443306685240976256134465957917356908019017669714908 (by decide +kernel)
def cp373 := entry (gaps 279 (f::(gaps 186 (t::(gaps 42 (f::(gaps 20 (f::(gaps 2 (f::(gaps 22 (t::(gaps 2 (z::(gaps 5 (z::(gaps 3 (z::(gaps 2 [z,z,z,d,f,t,t,f,z,t,f,f,z,z,f,t,t,f,t,t,z,f,t,z,f,f,z,f,t,z,z,t,z,t,t,t,f,z,t,f,z,z,z,f,f,f,f,t,f,z,z,f,t,t,t,t,z,t,t,z,f,z,z,f,f,f,z,z,z,f,z,t,t,t,f,f,z,z,f,f,z,z,t,t,t,f,t,t,t,t,z,t,z,z,f,t,t,z,f,z,t,f,z,f,z,z,f,z,f,t,z,z,f,t,f,z,t,t,z,t,f,z,z,t,z,t,t,t,t,t,f,f,z,t,f,z,t,z,t,z,f,f,t,t,t,t,t,t,z,f,f,f,t,t,f,t,z,z,f,z,t,z,f,f,z,f,z,f,z,z,z,z,z,t,t,f,t,t,f,z,t,f,f,f,f,f,f,z,f,t,z,t,t,z,f,z,t,f,z,t,t,f,z,z,t,f,z,f,t,f,z,t,f,z,z,t,f,t,z,t,z,f,f,z,z,z,z,f,t,t,t,z,z,f,t,z,z,t,z,f,f,z,f,f,t,z,f,t,z,z,t,f,z,t,z,z,t,f,t,f,f,z,z,z,f,t,t,t,t,z,f,f,z,z,t,f,t,z,t,t,z,z,f,z,z,t,f,f,f,f,z,t,f,z,t,z,z,t,z,f,f,f,t,t,z,f,t,z,z,f,z,t,t,t,z,z,t,t,t,z,f,f,f,f,z,f,t,t,t,t,z,f,f,t,z,t,z,f,t,z,f,t,t,f,z,z,f,t,f,f,u])))))))))))))))))))
theorem leg373 : Path 31568287074361246616283818891889940676226446715701538661367366451866354124894567030684708639128831411239439362380332165622867052414701656131814447102726877403574248810 cp372 cp373 :=
  verified cp372 cp373 31568287074361246616283818891889940676226446715701538661367366451866354124894567030684708639128831411239439362380332165622867052414701656131814447102726877403574248810 (by decide +kernel)
def cp374 := entry (gaps 280 (t::(gaps 186 (z::(gaps 42 (z::(gaps 21 (z::(gaps 2 (z::(gaps 22 (z::(gaps 2 (f::(gaps 5 (f::(gaps 3 (t::(gaps 2 [t,f,z,d,t,z,f,t,z,f,t,t,f,z,f,z,t,t,f,t,f,f,f,t,f,z,f,f,t,f,t,f,z,f,z,f,t,z,z,f,f,t,t,z,f,t,z,t,f,f,t,f,t,f,f,f,t,t,f,f,t,f,z,z,f,t,f,z,z,f,t,f,z,t,t,z,f,f,f,t,t,t,z,f,z,z,f,f,t,t,z,f,z,f,z,t,t,f,f,z,z,z,z,f,z,f,z,z,f,t,f,f,f,t,z,f,z,f,z,f,f,t,t,z,t,z,z,t,t,f,z,f,f,f,f,f,t,z,t,z,f,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,t,z,z,f,z,f,z,z,z,f,t,t,z,z,f,f,t,t,z,f,z,z,f,t,t,t,f,z,t,f,f,t,f,z,t,f,f,t,z,t,f,f,z,z,f,f,f,f,t,f,t,z,z,f,f,f,t,t,z,f,t,t,z,f,t,t,z,f,z,z,z,t,f,f,f,f,t,z,z,z,z,f,f,f,t,z,f,z,f,f,t,t,t,f,t,z,t,z,z,t,t,t,t,t,z,z,f,t,t,z,t,z,t,f,t,z,t,f,z,z,t,f,t,f,z,f,f,f,z,t,z,z,z,z,t,t,z,t,t,t,z,t,t,f,t,t,z,t,z,t,z,z,f,f,f,t,f,t,z,f,t,f,t,z,t,t,t,t,f,f,z,t,t,t,z,t,t,z,z,z,z,t,z,z,t,z,t,f,t,z,f,z,f,z,f,u])))))))))))))))))))
theorem leg374 : Path 126273148297444427806471527578274459370369049520226962415240819817206089639152168509792293969705284814619598336280797608430887717001387556681790940514584981341333966082 cp373 cp374 :=
  verified cp373 cp374 126273148297444427806471527578274459370369049520226962415240819817206089639152168509792293969705284814619598336280797608430887717001387556681790940514584981341333966082 (by decide +kernel)
def cp375 := entry (gaps 281 (f::(gaps 187 (f::(gaps 42 (f::(gaps 21 (z::(gaps 2 (t::(gaps 22 (f::(gaps 2 (z::(gaps 5 (f::(gaps 3 (f::(gaps 2 [z,f,z,d,f,f,z,t,z,f,t,f,f,t,t,t,z,z,z,t,f,z,t,f,z,t,t,z,t,t,t,f,t,f,z,t,t,z,z,t,t,t,t,z,f,t,z,t,f,t,z,z,f,z,f,t,z,z,t,f,z,f,t,z,f,f,f,f,z,z,z,f,t,f,t,z,z,f,f,t,f,z,t,t,z,t,t,f,f,z,f,z,t,z,t,z,f,t,f,t,f,z,z,z,t,f,t,t,z,t,f,t,f,z,z,f,f,t,t,t,t,t,t,f,z,z,t,z,t,z,t,z,f,t,f,t,f,f,t,t,z,z,z,t,f,t,z,f,z,t,t,f,f,f,t,z,f,z,z,z,f,f,t,z,t,f,z,f,f,z,z,z,t,f,z,f,f,f,z,z,t,f,z,z,t,t,f,f,f,t,f,t,t,t,f,z,z,f,z,f,z,t,f,z,f,t,f,t,z,f,f,f,t,t,z,f,t,z,f,z,z,z,t,f,f,z,z,z,t,t,f,z,t,t,z,z,t,t,z,t,z,t,f,t,f,z,f,f,t,t,f,z,z,f,f,z,t,f,f,f,f,t,f,t,z,f,z,f,t,f,f,f,z,t,z,z,z,t,z,f,t,f,t,t,f,t,t,z,z,z,t,f,z,z,t,t,z,z,t,f,f,t,z,z,z,z,z,f,f,t,t,z,f,f,z,t,z,f,f,z,z,t,t,t,f,z,t,t,f,t,z,z,t,z,f,z,z,t,t,z,t,t,t,z,f,z,t,f,f,f,f,z,u])))))))))))))))))))
theorem leg375 : Path 505092593189777152567222362323812534146939460738328657430734633278565031696182574407880617502198354232961584602701754894051743437703705723397344070783141397722943725186 cp374 cp375 :=
  verified cp374 cp375 505092593189777152567222362323812534146939460738328657430734633278565031696182574407880617502198354232961584602701754894051743437703705723397344070783141397722943725186 (by decide +kernel)
def cp376 := entry (gaps 282 (t::(gaps 188 (f::(gaps 41 (z::(gaps 22 (f::z::d::t::(gaps 23 (z::z::d::f::(gaps 6 (z::(gaps 2 (f::(gaps 3 [z,t,z,d,t,t,t,t,z,z,z,t,t,t,t,f,f,z,f,z,f,f,f,f,t,t,f,z,f,z,z,z,f,t,z,t,t,f,f,t,f,t,f,f,t,z,t,z,z,z,f,f,t,f,z,z,f,z,t,z,z,t,z,z,z,z,f,z,t,t,f,f,f,t,z,t,z,z,t,f,f,t,f,t,z,f,z,z,f,f,f,t,t,f,t,f,f,z,f,t,f,t,f,t,t,t,z,t,f,z,z,f,t,t,f,f,z,t,t,f,f,z,f,t,f,z,t,t,z,z,f,f,f,z,f,z,t,t,f,z,z,f,t,f,f,t,f,t,z,f,f,f,z,z,t,f,z,f,t,f,t,t,z,t,z,f,z,f,f,z,f,z,t,z,f,z,f,z,f,z,t,t,z,f,f,z,z,f,z,f,z,z,t,f,z,z,z,t,t,f,z,t,t,t,f,f,f,z,z,t,f,f,t,t,z,f,t,f,t,t,t,z,z,z,z,t,z,f,z,f,z,z,f,f,z,f,f,z,t,t,t,f,z,t,f,z,t,f,z,z,t,t,z,t,t,t,t,t,f,f,z,t,f,z,t,t,f,t,t,f,z,f,t,z,f,z,f,z,t,f,z,f,f,t,f,f,t,z,f,z,t,z,t,z,t,f,z,f,t,z,z,f,z,f,z,z,z,f,t,z,t,z,t,t,f,t,t,f,t,f,z,t,f,t,f,t,t,f,f,f,z,f,t,t,f,f,z,t,f,z,z,t,t,z,t,f,t,z,z,z,z,t,t,f,u])))))))))))))))
theorem leg376 : Path 1791723811076820344418885066430333952054228342277438107647533078762935208388651972492892138741409374085157739630019888159846022312007444878555693089580283558370675030614 cp375 cp376 :=
  verified cp375 cp376 1791723811076820344418885066430333952054228342277438107647533078762935208388651972492892138741409374085157739630019888159846022312007444878555693089580283558370675030614 (by decide +kernel)
def cp377 := entry (gaps 283 (f::(gaps 189 (z::(gaps 41 (t::(gaps 22 (f::z::d::t::(gaps 23 (t::z::d::f::(gaps 6 (z::(gaps 2 (z::(gaps 3 [z,t,z,d,f,f,f,f,z,z,f,t,t,z,f,f,t,f,t,f,f,f,z,f,t,t,f,z,z,z,z,t,t,z,f,z,f,t,f,z,z,z,z,z,t,z,f,z,t,z,t,z,z,t,t,t,t,t,t,t,z,f,t,f,z,z,f,f,f,t,z,z,z,z,t,f,f,t,z,f,z,f,f,t,t,f,t,f,z,f,f,t,t,t,f,f,f,z,z,t,z,z,z,z,t,z,t,t,t,t,f,f,f,f,z,f,t,f,t,t,t,f,z,t,z,t,f,z,f,t,z,z,z,t,z,t,f,t,t,t,f,z,z,f,f,z,t,z,f,z,f,f,z,t,f,z,t,t,t,f,z,z,t,f,f,f,z,f,z,f,t,f,z,z,z,z,z,z,f,f,t,z,t,t,f,z,t,f,f,f,z,t,f,t,z,f,t,t,t,f,f,t,z,z,t,f,z,f,z,t,t,f,t,t,z,f,t,t,f,z,t,f,t,t,t,f,t,t,t,z,z,f,t,f,f,f,f,z,f,f,t,z,t,z,f,z,z,z,t,f,t,f,z,f,t,z,z,t,z,t,t,z,f,f,f,t,f,t,f,t,t,t,z,f,z,f,t,t,f,z,t,f,t,z,f,z,f,z,t,f,t,t,t,t,t,z,t,f,z,z,f,f,f,f,f,z,z,f,z,z,z,z,z,t,f,f,t,f,f,f,t,t,z,f,f,f,t,f,z,z,t,f,z,t,f,z,t,t,z,t,z,t,f,z,z,f,f,z,f,z,z,t,f,f,f,u])))))))))))))))
theorem leg377 : Path 6938248682624993111825535882856419623683383868433875908514726860700415915158529564759923243942170511721336178970092118778848149475472514888102778423516106128272858746144 cp376 cp377 :=
  verified cp376 cp377 6938248682624993111825535882856419623683383868433875908514726860700415915158529564759923243942170511721336178970092118778848149475472514888102778423516106128272858746144 (by decide +kernel)
def cp378 := entry (gaps 284 (t::(gaps 189 (t::(gaps 42 (t::(gaps 22 (t::z::d::z::(gaps 23 (f::z::d::t::(gaps 6 (f::(gaps 2 (z::(gaps 3 [z,f,z,d,z,t,f,f,z,f,f,t,f,f,t,f,z,f,z,t,z,z,f,t,z,t,f,z,t,t,t,f,f,z,f,t,t,f,z,z,f,t,f,f,t,z,z,t,f,f,f,z,t,t,f,f,t,z,t,z,z,z,f,t,z,f,f,f,z,t,f,z,t,t,f,t,f,f,z,z,t,f,t,t,t,f,f,f,z,f,f,f,t,z,f,z,t,t,t,t,f,f,t,t,f,t,f,z,z,z,z,z,f,t,t,f,z,t,f,z,f,f,z,f,z,f,f,f,f,z,t,t,z,z,z,f,t,t,t,t,f,t,z,t,f,t,t,z,z,t,f,f,t,f,t,t,f,z,f,t,z,f,z,z,t,z,f,t,z,f,t,t,f,z,f,z,z,z,z,t,z,t,f,t,z,f,f,f,z,z,f,f,z,z,t,t,t,t,z,t,t,z,t,f,t,f,t,z,f,t,z,z,z,z,f,f,t,z,t,z,t,f,t,f,t,f,f,z,f,z,z,t,f,z,z,z,t,z,z,t,z,t,t,z,t,t,z,t,f,f,f,f,t,t,z,f,f,f,f,f,t,f,t,f,f,f,f,t,z,t,t,z,f,z,z,f,f,z,f,t,t,z,f,z,t,f,f,f,t,z,f,t,t,t,t,z,z,f,t,z,f,t,t,t,t,f,z,f,f,z,z,z,z,t,z,z,f,f,z,z,f,t,z,t,t,t,z,f,t,z,t,z,t,t,z,t,t,f,z,z,z,z,f,t,z,f,t,f,f,f,z,t,z,z,z,f,u])))))))))))))))
theorem leg378 : Path 27752994730499972447302143482648357396046156858398046918540683915479817681493944026588835514261491296922374629283299453894890990508456406105276703269392854388021290264124 cp377 cp378 :=
  verified cp377 cp378 27752994730499972447302143482648357396046156858398046918540683915479817681493944026588835514261491296922374629283299453894890990508456406105276703269392854388021290264124 (by decide +kernel)
def cp379 := entry (gaps 285 (f::(gaps 190 (t::(gaps 42 (t::(gaps 22 (z::z::d::t::(gaps 23 (z::z::d::t::(gaps 6 (z::(gaps 2 (f::(gaps 3 [f,t,z,d,t,t,z,z,t,t,f,t,f,z,z,t,z,f,f,t,z,t,z,t,z,z,f,z,t,z,t,f,z,t,t,f,z,z,f,f,z,z,f,t,t,f,z,z,t,t,f,z,t,t,t,f,z,t,z,z,f,t,t,f,f,f,f,z,f,f,f,f,t,z,f,t,f,t,z,z,t,z,t,t,t,t,f,t,f,t,t,t,f,z,f,z,f,t,f,t,z,t,t,f,t,f,z,t,f,f,z,t,t,f,t,t,f,z,t,t,t,f,t,f,z,z,t,t,z,t,z,f,f,z,z,z,t,z,t,t,t,t,z,t,z,z,z,z,z,f,t,t,f,z,z,z,f,f,t,z,f,z,f,z,f,z,f,t,f,f,z,f,t,z,t,z,z,f,z,t,t,f,t,f,t,z,f,z,t,z,z,f,f,t,z,t,f,z,t,z,f,z,t,f,f,t,f,t,f,z,t,t,f,z,f,f,t,f,z,f,t,f,t,z,f,f,z,z,z,f,t,t,f,f,z,z,f,f,t,f,t,f,f,f,z,z,f,t,z,f,z,z,f,z,f,z,z,t,f,f,f,t,f,z,t,z,z,t,t,z,t,f,t,t,f,z,z,z,f,z,t,z,t,f,t,z,z,z,f,z,t,z,t,t,t,z,f,f,z,z,t,z,t,t,t,f,t,f,t,f,z,z,z,t,t,z,f,t,f,z,f,z,z,z,t,t,z,t,z,z,z,z,z,t,z,z,t,f,t,z,z,z,f,z,z,t,z,f,z,z,t,t,t,z,z,f,z,u])))))))))))))))
theorem leg379 : Path 111011978921999889789208573881816108485497248818254730958644512134597424746835601873612954313619194715383801693954763297582594465766001434162079399920467492363200917234602 cp378 cp379 :=
  verified cp378 cp379 111011978921999889789208573881816108485497248818254730958644512134597424746835601873612954313619194715383801693954763297582594465766001434162079399920467492363200917234602 (by decide +kernel)
def cp380 := entry (gaps 286 (t::(gaps 190 (z::(gaps 43 (z::(gaps 21 (f::(gaps 2 (z::(gaps 23 (f::z::d::t::(gaps 6 (f::(gaps 2 (f::(gaps 3 [t,z,z,d,t,f,t,f,t,z,z,f,t,z,t,f,f,t,t,z,z,t,z,z,f,t,t,t,t,f,t,t,z,t,f,f,f,t,z,f,f,t,t,f,f,f,z,z,t,t,z,f,z,z,f,t,f,f,f,z,t,z,z,f,z,f,t,f,f,z,z,f,t,f,z,z,t,t,t,t,t,t,z,z,t,t,t,f,f,f,z,t,f,t,t,f,z,f,z,f,f,z,z,z,f,f,f,t,t,t,f,z,t,t,z,t,z,t,t,f,t,t,z,z,t,f,f,z,f,f,t,f,f,t,t,z,z,f,t,z,t,z,t,z,t,t,f,z,f,t,t,z,t,f,t,z,z,f,f,t,f,f,z,t,f,z,t,z,t,f,z,z,f,t,t,z,f,t,t,f,f,z,z,t,z,t,z,t,t,t,t,t,f,t,f,z,z,z,f,z,f,f,f,f,z,t,f,z,f,t,f,z,z,z,t,f,t,t,t,t,t,f,t,t,f,t,f,f,f,z,t,t,t,t,f,z,z,f,t,z,f,z,z,f,t,f,f,t,t,t,f,z,f,t,f,t,z,f,t,f,z,t,f,f,f,z,f,z,f,f,z,t,f,z,z,t,f,f,z,f,t,t,t,z,f,z,f,z,f,f,t,t,t,f,t,z,t,t,f,z,t,t,t,f,t,f,f,f,f,f,t,z,z,t,f,z,t,z,f,t,f,f,z,z,t,f,z,z,z,f,z,z,z,t,t,z,t,z,f,z,f,z,f,f,z,t,t,f,f,z,t,f,t,z,f,f,f,t,f,u])))))))))))))))))
theorem leg380 : Path 444047914888192662349154938192950130452759858106817560190091525546347273801005443738797678264019961090396565434634450474723812063884718701073215303202830744826329677692664 cp379 cp380 :=
  verified cp379 cp380 444047914888192662349154938192950130452759858106817560190091525546347273801005443738797678264019961090396565434634450474723812063884718701073215303202830744826329677692664 (by decide +kernel)
def cp381 := entry (gaps 287 (f::(gaps 191 (f::(gaps 43 (t::(gaps 21 (z::(gaps 2 (f::(gaps 23 (t::z::d::f::(gaps 6 (f::(gaps 2 (z::(gaps 3 [z,f,z,d,f,z,f,t,f,z,z,f,t,z,t,t,f,t,z,f,t,t,t,z,t,z,t,z,f,f,t,z,z,z,f,t,f,z,z,z,z,t,t,t,t,f,t,t,z,t,t,t,t,f,f,t,t,f,t,z,t,f,f,t,f,f,z,f,z,t,z,f,t,t,t,f,z,z,t,f,f,t,t,f,t,f,t,t,f,z,z,z,f,f,t,z,z,t,z,z,t,t,f,z,f,z,t,f,t,z,t,t,z,z,t,z,t,f,t,f,z,z,z,t,t,z,t,z,f,t,t,z,z,z,t,f,z,z,t,z,z,z,z,t,z,t,f,f,f,z,f,f,f,z,z,f,z,z,t,f,z,f,z,t,f,f,z,f,f,f,f,z,z,t,t,t,z,t,t,t,z,f,t,t,f,f,f,z,t,t,f,f,f,z,z,z,z,f,t,f,z,t,f,z,t,z,f,f,f,z,z,f,t,z,t,t,t,z,z,f,t,t,t,f,f,f,f,f,f,f,f,t,z,t,f,t,t,t,f,t,f,z,z,t,z,t,z,z,t,z,t,t,f,f,f,t,z,f,t,t,t,z,f,t,f,t,f,t,z,z,t,z,f,z,t,f,f,f,f,f,z,t,t,z,t,f,f,f,f,t,z,t,t,f,f,z,z,t,f,t,t,f,t,f,f,f,z,z,z,z,f,z,f,t,z,t,t,t,f,z,f,z,t,z,t,z,t,z,z,f,f,z,z,t,f,z,z,z,t,f,f,f,f,t,f,t,f,f,z,t,t,z,f,z,t,t,t,z,f,f,u])))))))))))))))))
theorem leg381 : Path 1776191658752963752588940395437486218321810295261068877115879579193346670017684811198370452938021902427234924248042694087743496320784481400191043044290528633109200058292118 cp380 cp381 :=
  verified cp380 cp381 1776191658752963752588940395437486218321810295261068877115879579193346670017684811198370452938021902427234924248042694087743496320784481400191043044290528633109200058292118 (by decide +kernel)
def cp382 := entry (gaps 288 (t::(gaps 192 (f::(gaps 42 (z::(gaps 22 (z::(gaps 2 (f::(gaps 23 (z::z::d::f::(gaps 6 (t::(gaps 2 (z::(gaps 3 [t,f,z,d,t,z,z,t,z,z,z,z,t,t,z,t,f,f,t,f,z,t,f,z,t,z,t,t,f,f,f,z,f,f,f,f,z,z,f,t,t,t,z,t,f,z,t,t,t,t,f,f,t,z,t,f,f,t,f,t,z,t,f,t,z,z,f,f,f,t,f,z,z,t,f,z,z,t,f,t,f,f,f,z,t,t,t,z,f,t,f,z,t,z,t,t,z,z,t,t,z,z,f,f,t,z,f,f,t,z,f,z,t,z,t,z,z,f,t,t,t,f,t,t,z,z,f,z,z,f,z,t,t,f,t,t,t,f,z,t,f,f,z,z,f,t,f,f,z,f,f,z,z,f,t,f,z,t,f,z,t,t,z,t,z,t,t,t,f,f,t,t,f,f,t,t,f,t,z,f,z,f,t,t,z,t,f,t,t,f,z,t,t,z,t,z,t,f,f,f,f,t,t,t,t,z,t,f,t,f,t,t,f,z,z,f,f,t,f,t,t,t,z,f,z,z,z,f,f,t,f,f,f,t,z,f,f,f,z,f,f,f,z,z,z,f,z,z,t,z,z,t,f,f,z,t,z,f,t,z,z,t,t,t,t,f,f,t,t,f,t,z,t,t,z,z,f,f,t,t,f,t,f,z,z,f,z,z,z,f,z,z,t,f,z,t,z,t,z,f,t,f,f,f,z,z,t,z,z,z,f,f,f,z,z,z,t,t,f,t,f,f,t,t,t,t,t,t,z,f,t,f,z,t,z,t,z,z,t,z,z,z,z,f,f,f,f,z,t,t,f,z,t,f,t,f,t,z,t,t,z,u])))))))))))))))))
theorem leg382 : Path 7104766635011845857292214740936991564086175739186652482549784792366174154119460330731479468732796870208906068652195051931270697605812051366531679770198342949040352922530198 cp381 cp382 :=
  verified cp381 cp382 7104766635011845857292214740936991564086175739186652482549784792366174154119460330731479468732796870208906068652195051931270697605812051366531679770198342949040352922530198 (by decide +kernel)
def cp383 := entry (gaps 289 (f::(gaps 193 (z::(gaps 42 (z::(gaps 22 (t::(gaps 2 (f::(gaps 23 (f::z::d::f::(gaps 6 (z::(gaps 2 (f::(gaps 3 [t,f,z,d,f,z,t,t,t,z,z,f,t,t,f,t,z,f,t,z,z,z,z,z,t,f,f,z,t,z,t,f,z,t,t,f,f,z,z,f,f,z,t,t,t,z,z,f,z,z,t,t,f,z,t,t,t,t,z,t,f,f,z,f,t,z,z,z,z,z,t,t,t,t,f,f,z,f,z,z,f,f,t,z,z,f,z,t,z,t,t,z,t,f,z,t,z,z,f,t,t,f,f,z,f,f,t,f,f,z,t,t,z,z,t,z,t,z,f,f,t,f,z,t,t,z,f,f,z,t,z,z,f,t,z,t,f,f,z,z,f,f,z,t,t,t,f,f,t,z,z,f,z,f,t,f,f,f,t,t,z,z,z,f,t,t,t,f,t,f,z,t,t,z,t,f,t,t,f,f,z,f,t,t,t,f,t,f,t,f,f,f,f,t,f,z,t,f,f,z,t,z,f,z,z,t,z,z,f,f,z,f,z,z,f,z,f,t,f,t,f,z,t,f,f,z,z,t,z,z,z,f,f,z,z,t,f,f,z,f,t,f,f,f,z,t,f,t,f,z,f,t,z,f,t,z,z,f,t,f,f,z,t,f,f,t,z,t,f,t,f,f,z,z,t,z,t,z,z,t,f,f,f,t,z,f,f,z,z,f,f,z,t,z,t,t,t,t,t,f,z,f,z,z,t,z,t,t,z,z,f,t,t,f,z,z,t,f,f,f,f,z,f,t,t,t,t,t,z,t,z,f,t,t,t,t,t,z,t,t,z,z,z,f,t,t,t,f,t,f,f,t,t,z,f,f,f,z,z,t,z,z,u])))))))))))))))))
theorem leg383 : Path 28419066540047374276105312122935012947143637514888986904285405645057484090526562408859251047401608036992833060964340569021738113831214512325697409016194781578603488694499974 cp382 cp383 :=
  verified cp382 cp383 28419066540047374276105312122935012947143637514888986904285405645057484090526562408859251047401608036992833060964340569021738113831214512325697409016194781578603488694499974 (by decide +kernel)
def cp384 := entry (gaps 290 (t::(gaps 193 (t::(gaps 43 (t::(gaps 22 (t::(gaps 2 (z::(gaps 23 (t::z::d::t::(gaps 6 (t::(gaps 2 (z::(gaps 3 [z,t,z,d,z,f,z,f,f,f,z,z,z,t,t,t,f,f,f,z,f,z,f,z,z,f,f,f,f,z,z,z,t,z,f,z,z,f,t,z,t,z,z,z,f,f,z,t,f,f,t,t,z,z,z,f,f,z,f,t,f,z,f,t,f,f,f,t,t,f,f,t,z,t,t,f,f,t,z,t,z,f,f,z,z,t,f,t,t,f,t,f,z,t,t,f,t,t,z,f,z,t,t,t,z,t,f,t,f,t,t,f,z,z,f,t,t,f,f,z,z,z,t,t,t,f,z,z,t,t,f,t,z,t,t,f,t,z,t,t,z,t,f,z,z,t,t,f,f,t,f,f,z,z,t,f,t,f,t,f,f,z,f,z,t,z,z,f,z,t,z,f,z,f,t,f,t,z,t,f,z,z,t,t,f,z,z,t,f,f,t,f,t,t,t,t,f,f,f,t,f,t,z,t,z,z,z,z,f,t,z,z,z,f,f,z,z,t,f,t,z,z,f,z,z,t,z,z,f,z,t,f,z,f,z,t,t,f,z,f,z,z,z,f,t,z,f,z,f,z,t,z,z,z,f,f,f,z,t,t,z,z,z,z,t,f,z,f,z,t,f,f,t,f,z,t,z,f,z,t,z,z,z,f,z,t,t,f,z,f,t,f,t,t,t,f,t,t,t,f,t,f,f,z,t,t,t,f,z,f,f,z,t,f,t,z,t,z,z,z,z,t,f,z,t,t,t,t,z,z,z,t,z,t,t,t,t,z,z,t,z,f,z,f,z,t,t,f,f,f,z,f,t,z,t,t,t,f,z,t,t,z,t,f,u])))))))))))))))))
theorem leg384 : Path 113676266160189497104421248441792074983518674357450391940450961688252366079466711221672794917688932688988984767082389690493785270849401820693207961873635814008323443170981428 cp383 cp384 :=
  verified cp383 cp384 113676266160189497104421248441792074983518674357450391940450961688252366079466711221672794917688932688988984767082389690493785270849401820693207961873635814008323443170981428 (by decide +kernel)
def cp385 := entry (gaps 291 (f::(gaps 194 (t::(gaps 43 (z::(gaps 22 (f::(gaps 2 (t::(gaps 23 (f::z::d::f::(gaps 6 (z::(gaps 2 (t::(gaps 3 [z,t,z,d,t,f,f,t,t,f,f,f,t,f,f,t,t,t,t,f,z,f,t,t,z,f,f,z,f,t,f,t,t,f,t,z,z,z,f,f,f,t,z,t,t,z,t,t,z,f,z,f,t,f,z,z,f,f,f,z,f,t,t,z,z,f,z,f,z,z,f,t,t,t,t,t,t,f,z,t,z,t,z,t,t,z,f,z,f,f,f,f,t,t,f,z,t,t,z,f,t,t,z,z,t,f,t,t,z,f,f,z,t,z,z,t,t,z,t,z,z,z,z,z,t,t,t,t,z,f,t,z,z,t,t,t,f,z,f,f,z,t,f,f,t,f,t,t,z,z,z,z,t,t,f,f,z,z,t,z,z,z,z,t,f,f,t,f,t,z,z,t,f,t,z,f,f,z,t,t,z,t,f,t,z,f,t,t,z,z,z,z,f,f,f,z,f,f,f,f,z,f,t,z,z,t,z,t,z,z,t,t,f,f,t,z,t,z,f,t,t,f,t,z,z,t,t,f,t,z,f,f,z,f,f,t,z,z,f,f,f,t,t,f,z,f,t,z,f,t,t,t,z,f,f,z,z,f,f,z,f,t,z,t,z,f,t,t,z,z,f,f,f,t,z,t,z,z,f,t,t,z,z,f,f,t,f,f,t,f,z,f,f,t,t,f,f,t,t,f,f,f,z,t,t,f,t,f,t,f,t,f,t,z,f,z,z,z,f,z,z,t,z,t,t,f,t,t,z,f,z,t,t,t,f,t,t,z,f,t,t,f,f,f,f,t,f,f,z,z,t,f,z,z,z,t,t,f,t,t,f,z,z,f,f,u])))))))))))))))))
theorem leg385 : Path 454705064640757988417684993717220323129018821727696012085113185861031894035227306472908312460797076479933845074982978881927575185329281118148429740823512144931328044532607884 cp384 cp385 :=
  verified cp384 cp385 454705064640757988417684993717220323129018821727696012085113185861031894035227306472908312460797076479933845074982978881927575185329281118148429740823512144931328044532607884 (by decide +kernel)
def cp386 := entry (gaps 292 (t::(gaps 194 (z::(gaps 43 (t::(gaps 23 (z::(gaps 2 (f::(gaps 23 (f::z::d::t::(gaps 6 (t::(gaps 2 (t::(gaps 3 [t,z,z,d,f,z,f,t,t,t,f,z,f,t,z,f,f,z,f,f,t,t,t,t,f,f,f,z,f,f,f,f,z,t,z,z,f,z,z,z,z,z,t,f,f,z,t,z,z,z,z,t,z,z,f,f,z,f,f,z,z,z,t,f,z,z,t,f,z,f,z,f,f,z,t,t,z,f,f,f,z,f,z,z,f,t,z,t,z,f,t,f,f,t,z,z,t,f,f,t,z,f,f,z,t,t,f,z,z,z,t,t,t,t,z,t,t,z,z,t,f,f,z,t,z,z,z,f,z,f,z,z,t,t,z,z,f,z,z,z,z,z,t,z,t,z,t,z,f,z,t,z,t,f,t,z,f,t,t,z,t,f,z,t,z,z,f,f,z,t,t,t,t,t,f,f,f,t,z,f,z,z,t,f,t,z,t,t,z,f,t,f,z,f,f,t,z,z,f,z,f,f,t,z,f,z,z,t,t,z,f,z,z,f,f,t,f,f,t,f,f,t,t,t,z,t,f,t,t,t,z,z,z,f,t,z,t,t,t,f,t,t,f,t,t,t,z,t,f,f,t,t,z,z,z,z,f,z,f,z,t,f,z,t,f,t,z,z,z,t,f,z,z,t,f,t,z,t,z,z,t,z,f,f,t,z,f,z,f,f,t,f,t,z,t,f,z,f,t,f,z,z,t,t,f,f,f,f,f,f,f,f,f,z,t,f,z,z,f,f,z,t,t,t,f,f,f,t,z,t,f,t,f,t,f,f,t,z,t,z,t,f,z,z,z,f,f,z,t,z,t,z,t,z,z,t,f,f,f,t,f,t,z,f,t,z,u])))))))))))))))))
theorem leg386 : Path 1818820258563030782078605978845239454497891904736163855609969565184183810558029217582220400806194954548867843306091636224742603798873343074053802706356901440366259869673512246 cp385 cp386 :=
  verified cp385 cp386 1818820258563030782078605978845239454497891904736163855609969565184183810558029217582220400806194954548867843306091636224742603798873343074053802706356901440366259869673512246 (by decide +kernel)
def cp387 := entry (gaps 293 (f::(gaps 195 (f::(gaps 43 (f::(gaps 23 (t::(gaps 2 (z::(gaps 23 (f::z::d::t::(gaps 6 (z::(gaps 2 (f::(gaps 3 [z,f,z,d,t,z,z,z,z,t,f,t,z,z,f,f,t,f,z,z,t,t,t,f,t,t,t,f,z,z,z,f,t,t,f,z,z,f,z,z,z,z,z,z,z,t,t,f,z,z,t,f,f,f,f,f,t,f,z,f,t,t,t,t,f,t,f,f,z,z,f,z,z,f,t,f,f,f,t,t,z,t,z,f,z,z,z,z,z,z,z,f,t,t,z,f,t,t,t,t,z,z,z,f,f,f,f,f,f,f,t,t,z,z,t,t,t,f,z,f,t,t,f,f,f,z,t,t,z,f,t,t,z,t,z,t,f,z,t,f,f,t,t,f,t,t,z,f,t,z,t,z,z,t,z,t,f,t,f,z,z,z,t,f,f,f,t,f,f,f,z,f,t,z,t,z,z,t,f,z,t,z,f,t,z,t,f,t,z,t,t,t,f,z,f,f,t,f,t,f,z,t,t,z,t,t,z,f,f,z,f,z,t,f,t,t,t,f,f,t,t,f,z,t,z,z,f,t,z,t,t,f,f,z,z,z,t,z,f,f,f,f,f,t,t,z,f,t,z,f,f,t,z,t,z,f,f,z,z,z,z,t,t,f,t,f,z,t,t,t,z,z,f,z,t,z,f,f,t,z,t,t,f,t,z,z,t,f,f,t,z,f,f,z,z,f,t,f,z,f,t,z,t,f,f,z,z,z,z,z,z,z,z,t,t,z,t,z,f,t,f,t,f,t,f,z,z,f,z,z,f,f,f,f,f,z,f,z,z,z,z,f,t,z,z,f,t,f,t,t,t,t,t,t,z,t,z,z,z,f,f,f,z,t,z,z,z,u])))))))))))))))))
theorem leg387 : Path 7275281034252121956722289919357315979973384236770035229709395082476791476649236862019394122435621847558211697229019275300859965861789354082066595951133067936967332722081472720 cp386 cp387 :=
  verified cp386 cp387 7275281034252121956722289919357315979973384236770035229709395082476791476649236862019394122435621847558211697229019275300859965861789354082066595951133067936967332722081472720 (by decide +kernel)
def cp388 := entry (gaps 294 (t::(gaps 196 (f::(gaps 43 (t::(gaps 23 (t::(gaps 2 (f::(gaps 23 (t::t::(gaps 7 (f::(gaps 2 (z::(gaps 3 [z,z,z,d,z,z,t,f,t,z,f,z,f,f,z,t,f,f,f,z,f,t,z,z,t,z,t,z,t,z,t,t,z,z,t,t,f,f,z,t,z,t,z,t,t,z,t,f,f,t,z,z,z,z,z,t,f,t,z,f,z,f,t,f,t,f,t,f,f,t,f,f,z,f,t,z,f,t,z,z,t,f,t,f,z,z,f,t,f,z,f,t,f,f,z,z,f,t,t,z,t,z,f,z,f,f,t,z,z,t,t,t,f,t,f,z,t,f,f,t,z,f,t,t,f,f,t,t,t,f,t,z,f,z,z,t,t,z,t,z,f,z,t,t,f,f,f,z,f,t,t,f,t,f,f,t,t,t,z,f,f,f,f,f,t,t,f,f,z,z,t,f,t,z,t,z,t,t,f,z,t,t,z,z,t,f,t,f,z,z,f,f,f,f,z,z,z,t,t,f,f,t,z,f,z,z,f,f,t,f,z,z,f,f,f,f,f,z,f,t,f,t,z,t,t,z,f,f,f,t,z,t,f,f,z,z,f,f,z,t,t,f,t,f,t,f,t,t,t,t,t,z,z,f,z,z,z,f,t,f,z,z,t,z,z,t,t,z,f,z,f,t,f,t,z,t,t,z,z,z,z,t,f,f,z,f,t,z,z,f,z,t,t,f,z,f,z,f,t,f,z,z,z,f,z,t,z,z,z,z,z,z,z,t,f,z,z,z,t,z,f,f,f,f,f,t,z,f,f,z,f,t,t,t,t,f,f,f,z,z,z,f,z,z,f,f,z,f,f,t,t,t,t,t,z,z,z,f,z,f,t,t,f,t,t,z,z,t,f,u])))))))))))))))))
theorem leg388 : Path 29035983619748081694461702223333554371900745151432085125609185121718090094223210660015975419094725495304554861630485309619220927404605261454923431444715284553177758580194561030 cp387 cp388 :=
  verified cp387 cp388 29035983619748081694461702223333554371900745151432085125609185121718090094223210660015975419094725495304554861630485309619220927404605261454923431444715284553177758580194561030 (by decide +kernel)
def cp389 := entry (gaps 295 (f::(gaps 197 (z::(gaps 43 (z::(gaps 23 (t::(gaps 2 (z::(gaps 23 (t::f::(gaps 7 (f::(gaps 2 (z::(gaps 3 [z,z,z,d,f,z,f,f,f,f,z,t,f,f,z,f,t,z,z,t,t,z,t,f,t,z,f,f,t,t,z,t,f,t,t,t,t,z,z,f,f,t,f,f,f,f,f,z,t,z,f,t,z,t,f,t,z,z,z,t,z,z,f,t,z,t,f,t,t,t,t,f,f,f,f,z,z,z,f,f,z,z,t,z,t,f,f,z,z,z,t,t,f,t,f,t,f,z,z,t,z,t,f,z,t,z,z,f,z,z,t,f,f,f,t,f,f,f,t,z,f,z,t,z,z,f,z,t,t,t,t,t,t,t,f,t,f,f,f,f,f,z,f,f,t,f,f,z,t,t,t,f,z,t,f,z,z,t,t,f,z,z,t,f,z,f,f,f,t,f,t,f,f,z,z,z,z,f,z,z,t,t,z,z,z,z,z,t,t,z,z,f,t,f,z,f,t,t,t,f,t,z,t,t,f,f,f,f,z,f,f,t,t,t,t,f,f,z,t,f,z,t,f,t,f,z,t,z,f,z,t,z,t,t,f,z,z,f,z,t,f,z,f,t,f,t,f,f,t,z,z,f,f,t,f,f,z,z,t,t,t,f,t,f,t,t,f,f,f,t,f,f,f,t,f,t,t,f,z,z,z,t,z,z,t,f,z,z,f,f,f,t,f,f,t,f,f,f,z,f,t,z,z,f,f,t,t,z,z,z,z,z,z,t,z,t,z,z,t,t,f,t,t,t,t,z,z,t,t,f,f,z,t,t,t,f,z,z,t,z,z,f,f,z,f,t,f,f,t,z,t,t,t,t,z,f,z,f,f,f,z,t,f,f,t,z,f,t,z,f,u])))))))))))))))))
theorem leg389 : Path 116078793961731920645419351439238507939610188810080284709208345278683284564519105852002002103281653777611534772364884936322493425719584698865542415560172333712345079017856661462 cp388 cp389 :=
  verified cp388 cp389 116078793961731920645419351439238507939610188810080284709208345278683284564519105852002002103281653777611534772364884936322493425719584698865542415560172333712345079017856661462 (by decide +kernel)
def cp390 := entry (gaps 296 (t::(gaps 197 (t::(gaps 44 (t::(gaps 23 (f::(gaps 2 (t::(gaps 23 (t::z::(gaps 7 (t::(gaps 2 (f::(gaps 3 [z,z,z,d,z,f,t,t,f,f,f,f,z,f,t,f,t,t,z,t,z,f,t,t,f,f,t,f,f,f,t,z,t,z,z,t,f,t,z,t,z,t,f,z,t,z,t,t,z,z,z,t,z,z,z,t,f,z,f,z,f,t,z,t,t,t,z,f,z,z,z,z,f,z,f,f,f,t,f,z,z,z,f,f,f,f,f,t,z,t,z,f,z,f,f,z,z,f,z,z,z,f,t,f,z,z,t,z,t,f,f,z,t,z,f,f,z,f,f,f,z,f,f,t,t,f,f,t,z,z,t,t,f,t,t,t,z,t,f,z,z,z,t,t,z,t,z,z,z,f,z,z,f,z,z,t,f,z,z,z,z,f,z,f,f,z,f,f,t,z,f,t,f,f,t,t,f,z,t,z,z,f,z,f,f,f,f,t,f,z,z,z,z,z,f,t,t,t,z,t,z,z,t,t,f,f,z,t,f,f,f,t,z,z,z,f,t,z,z,t,f,z,t,z,f,t,t,z,z,f,f,z,f,f,f,t,t,t,t,f,z,f,f,f,f,t,f,t,z,f,f,f,t,f,f,f,t,t,z,z,z,z,t,z,z,z,t,f,t,f,f,f,z,t,t,z,z,z,t,z,z,t,t,z,t,z,t,z,f,t,t,z,f,z,f,f,z,z,t,f,z,z,f,f,t,z,t,z,f,z,z,z,z,t,t,t,t,z,t,f,f,f,t,t,t,z,f,t,f,f,z,t,t,f,t,f,t,z,t,t,z,f,t,f,f,z,f,z,f,z,z,t,t,t,z,t,f,f,t,t,f,t,z,z,f,z,t,z,z,t,z,u])))))))))))))))))
theorem leg390 : Path 464315175846927682581677405705807303510063538521365049823902144361348106288653536072330448083039426984212279535703268559034479951690145250829088607969388064212251727562080819022 cp389 cp390 :=
  verified cp389 cp390 464315175846927682581677405705807303510063538521365049823902144361348106288653536072330448083039426984212279535703268559034479951690145250829088607969388064212251727562080819022 (by decide +kernel)
def cp391 := entry (gaps 297 (f::(gaps 198 (t::(gaps 44 (z::(gaps 23 (z::(gaps 2 (f::(gaps 23 (t::z::(gaps 7 (t::(gaps 2 (z::(gaps 3 [t,t,z,d,t,t,t,z,z,z,t,t,t,z,z,z,z,f,t,z,f,t,f,t,t,t,z,t,t,z,f,t,z,t,f,t,f,f,z,t,z,f,f,t,z,f,f,f,z,t,z,z,f,t,f,t,t,z,f,z,t,t,t,t,t,f,z,f,t,z,f,z,t,z,f,f,f,z,z,f,f,z,t,f,f,t,f,f,f,t,z,f,z,z,t,f,z,z,t,t,t,z,z,t,f,t,t,f,t,t,t,f,f,z,t,f,f,t,z,z,z,f,f,z,z,z,f,t,f,z,t,f,f,t,t,z,z,z,f,z,f,t,z,t,t,z,z,z,f,z,z,f,f,z,z,f,z,z,t,f,f,z,f,t,t,t,z,z,z,f,z,z,t,z,z,t,f,t,t,t,z,f,z,t,f,z,t,f,f,t,t,f,t,f,t,z,f,z,t,z,t,z,f,t,f,f,t,f,z,z,t,t,f,f,z,z,t,f,f,z,z,z,f,t,f,z,t,f,t,z,f,t,t,f,t,z,f,f,f,f,t,z,t,z,z,t,f,z,z,z,z,z,f,t,z,f,f,f,t,t,z,f,t,f,t,z,t,f,z,t,z,f,t,z,z,z,t,f,f,t,z,t,f,z,z,z,z,z,t,z,t,z,t,f,f,t,f,z,t,z,t,z,f,t,z,z,z,z,t,f,z,z,z,t,f,t,t,z,z,f,z,z,f,t,t,z,t,z,f,z,t,t,f,f,f,f,f,z,z,t,z,t,z,f,z,t,f,f,f,f,z,t,f,t,z,z,f,z,f,t,f,f,z,f,f,f,t,t,z,t,t,t,f,u])))))))))))))))))
theorem leg391 : Path 1857260703387710730326709622772082485791876937366504110282677340692007393185191256953643038029111332828478475909377042283735935670781495893827629371215730890590089604915423522668 cp390 cp391 :=
  verified cp390 cp391 1857260703387710730326709622772082485791876937366504110282677340692007393185191256953643038029111332828478475909377042283735935670781495893827629371215730890590089604915423522668 (by decide +kernel)
def cp392 := entry (gaps 298 (t::(gaps 198 (z::(gaps 45 (t::(gaps 23 (t::(gaps 2 (f::(gaps 22 (z::z::d::z::(gaps 7 (z::(gaps 2 (t::(gaps 3 [t,t,z,d,z,z,t,z,f,t,z,z,t,f,f,z,f,z,f,f,t,z,t,f,z,f,f,f,f,z,t,t,t,z,t,t,f,t,z,z,z,t,t,z,z,t,t,z,t,f,f,t,t,t,t,f,z,z,f,t,f,t,t,t,f,z,f,t,f,z,z,z,f,z,t,z,z,f,t,z,f,t,f,z,z,t,z,t,t,t,z,z,t,z,t,z,z,t,t,f,f,t,f,t,z,t,z,f,f,z,t,f,t,t,t,t,f,z,z,f,z,t,t,t,t,f,t,t,f,z,z,t,f,f,z,t,z,z,t,f,f,t,t,t,z,z,z,f,f,z,t,t,t,t,z,f,f,z,t,z,z,f,z,t,z,z,t,f,f,f,z,t,z,z,f,z,t,z,t,f,t,t,f,z,f,t,z,f,z,f,f,z,f,z,z,f,f,t,z,z,t,t,z,f,f,f,f,z,t,z,f,z,z,f,t,t,z,t,z,z,z,f,t,t,z,t,t,f,t,t,z,f,z,f,f,z,f,f,f,t,z,t,t,z,f,z,f,f,z,f,z,z,f,f,z,z,z,t,t,z,f,z,f,z,z,f,z,t,f,z,z,z,f,f,t,t,t,f,t,z,z,z,f,t,z,z,z,z,t,t,t,t,t,z,z,f,f,t,t,t,t,t,f,z,z,f,z,z,t,z,t,z,z,t,z,f,t,z,f,f,f,z,f,z,t,z,z,z,t,f,t,f,f,z,z,z,z,t,z,t,t,t,t,f,f,t,z,z,z,z,t,t,z,f,z,f,f,f,f,z,f,z,t,f,t,t,z,t,z,z,t,t,f,f,u])))))))))))))))))
theorem leg392 : Path 7404028854922846966454694828306403650751257966185514304427555708796344205033867002513610126642546552248360745263167090787651086604688687505276419744368665338352371506180746275226 cp391 cp392 :=
  verified cp391 cp392 7404028854922846966454694828306403650751257966185514304427555708796344205033867002513610126642546552248360745263167090787651086604688687505276419744368665338352371506180746275226 (by decide +kernel)
def cp393 := entry (gaps 299 (f::(gaps 199 (f::(gaps 45 (f::(gaps 23 (t::(gaps 2 (f::(gaps 22 (f::z::d::t::(gaps 7 (f::(gaps 2 (f::(gaps 3 [t,t,z,d,f,t,f,t,f,f,z,t,t,t,z,f,f,t,f,f,f,z,t,f,f,t,z,z,t,z,f,f,z,t,f,z,z,z,z,f,t,t,t,z,z,z,t,z,f,t,t,t,t,t,z,t,f,f,f,f,z,z,f,z,z,t,t,t,z,t,t,f,t,f,z,t,f,f,z,f,z,f,z,t,f,t,f,t,t,t,z,f,t,f,f,z,f,t,z,f,z,f,t,f,z,f,t,z,f,t,t,z,z,z,z,f,t,f,f,f,z,z,t,z,f,z,f,z,z,t,z,f,z,z,f,z,t,f,t,t,z,f,f,f,t,t,f,t,z,f,t,z,f,f,z,t,z,z,t,t,f,z,f,z,z,t,z,f,f,t,z,f,t,f,t,t,f,z,t,f,f,t,f,z,f,f,f,z,t,f,f,z,f,z,t,f,f,f,f,f,f,f,t,t,t,z,z,f,t,t,z,z,t,f,z,f,t,f,z,t,t,f,f,f,z,z,t,t,t,f,t,t,t,z,t,f,z,f,f,z,z,t,f,f,t,t,f,f,f,t,f,z,f,z,t,f,z,f,z,t,t,t,f,z,t,f,f,z,z,z,f,f,f,z,t,f,z,z,f,z,f,z,f,z,z,f,z,z,t,f,t,t,t,z,f,f,t,z,t,t,t,t,f,t,z,f,f,z,t,t,t,t,z,t,t,f,z,z,t,t,t,f,f,f,t,t,z,z,t,z,f,f,z,t,z,z,z,t,t,t,f,t,t,f,z,f,z,f,z,z,t,f,z,t,f,f,t,t,t,f,f,f,t,z,f,t,z,z,z,f,t,f,f,z,f,u])))))))))))))))))
theorem leg393 : Path 29591101461063391910966635650443688310588782081461555081007069181213691452428569984753473705793870814040571304884505737896696189195166478123551973242889834955383566694613892591288 cp392 cp393 :=
  verified cp392 cp393 29591101461063391910966635650443688310588782081461555081007069181213691452428569984753473705793870814040571304884505737896696189195166478123551973242889834955383566694613892591288 (by decide +kernel)
def cp394 := entry (gaps 300 (t::(gaps 200 (f::(gaps 45 (t::(gaps 22 (t::(gaps 2 (z::(gaps 23 (f::z::d::t::(gaps 7 (f::(gaps 2 (f::(gaps 3 [z,z,z,d,t,f,f,z,z,z,f,t,z,f,f,z,z,z,f,z,z,f,t,z,f,f,t,f,z,f,f,t,t,t,f,f,z,z,t,f,z,f,f,z,z,f,z,t,f,f,f,z,f,f,t,z,z,z,f,f,t,f,z,z,z,t,z,t,t,z,f,f,f,z,t,f,t,f,f,z,t,z,t,z,z,f,t,t,t,z,z,f,f,z,f,z,z,f,f,t,f,t,z,f,t,t,t,t,z,z,f,z,z,f,z,t,t,z,f,f,t,f,t,z,z,t,t,f,t,t,f,t,z,f,z,z,t,f,t,f,z,t,t,f,f,t,z,z,z,f,z,z,t,z,f,f,t,f,t,f,t,t,t,f,t,z,t,z,t,f,t,z,z,z,f,z,f,f,f,z,f,z,z,t,t,z,t,f,t,z,t,z,f,z,f,f,t,z,f,z,t,t,t,t,t,f,f,z,z,t,t,t,z,f,t,z,t,t,t,z,f,t,f,t,f,z,t,t,z,f,z,z,f,z,z,f,f,z,f,f,z,f,z,f,f,z,t,t,t,f,f,t,f,t,t,f,t,z,z,f,t,z,t,f,f,f,z,z,z,f,f,z,z,z,f,z,z,t,z,f,f,f,f,f,z,f,f,z,t,z,f,t,t,z,t,t,z,z,z,t,t,t,f,f,z,t,t,f,t,f,t,t,z,z,t,f,t,z,t,f,t,f,z,z,f,t,z,f,t,t,f,t,f,t,t,z,z,t,f,t,f,f,t,f,t,f,f,f,f,z,t,z,t,t,z,z,f,t,t,f,z,z,f,z,t,z,z,f,z,f,z,f,z,t,f,z,u])))))))))))))))))
theorem leg394 : Path 118364405593774283744599798038187130681948541195360189694907489774848777289708409605431256590206617491317199680123570240881136176483740109551284433401011265631387082514151732414710 cp393 cp394 :=
  verified cp393 cp394 118364405593774283744599798038187130681948541195360189694907489774848777289708409605431256590206617491317199680123570240881136176483740109551284433401011265631387082514151732414710 (by decide +kernel)
def cp395 := entry (gaps 301 (f::(gaps 201 (z::(gaps 45 (f::(gaps 22 (t::(gaps 2 (t::(gaps 23 (t::z::d::z::(gaps 7 (z::(gaps 2 (z::(gaps 3 [t,t,z,d,z,t,f,z,f,f,z,t,t,f,t,z,z,z,t,t,z,f,f,f,t,t,f,z,z,t,z,t,z,z,z,t,f,t,f,t,f,f,z,z,z,t,f,f,z,t,z,t,z,t,t,t,f,t,t,t,t,z,z,f,t,f,f,z,f,t,f,z,z,f,z,t,f,f,t,z,f,f,z,f,f,f,z,f,t,f,f,f,f,t,t,f,f,t,z,t,f,f,t,t,z,z,z,z,f,t,z,t,t,f,f,t,f,f,z,t,z,f,f,f,f,f,z,f,t,f,f,t,f,z,f,t,z,t,t,f,f,f,t,f,t,t,z,z,t,f,t,f,z,t,z,z,f,f,t,z,z,f,t,t,f,f,z,t,t,z,t,f,f,z,t,z,t,z,t,t,t,f,f,f,f,f,z,t,t,z,t,f,f,z,z,z,z,f,z,t,f,f,f,z,z,z,f,f,z,t,z,f,t,t,z,t,f,z,z,t,f,f,t,z,f,t,t,t,f,f,z,f,t,z,z,f,f,z,z,t,f,z,f,t,t,t,t,z,t,t,z,f,f,t,t,t,f,t,t,t,z,f,z,z,t,z,t,f,t,f,t,t,z,f,t,z,f,z,t,f,t,t,t,t,f,f,t,f,t,t,f,z,t,z,z,t,z,f,z,t,f,t,f,z,t,t,f,f,f,f,f,t,z,f,t,z,f,z,z,f,f,f,t,z,f,z,z,t,z,t,f,f,f,f,t,z,f,t,z,f,f,z,f,f,f,f,z,z,z,t,t,t,t,f,z,f,f,z,t,f,t,z,f,f,t,t,z,f,f,f,f,f,f,t,z,t,t,f,u])))))))))))))))))
theorem leg395 : Path 473457622124617851079132447589160900167387577650954728150509172149389120638827768088142369027532069410487740968105201713972461199166795910561524096687538317065534732177628147493966 cp394 cp395 :=
  verified cp394 cp395 473457622124617851079132447589160900167387577650954728150509172149389120638827768088142369027532069410487740968105201713972461199166795910561524096687538317065534732177628147493966 (by decide +kernel)
def cp396 := entry (gaps 302 (t::(gaps 201 (t::(gaps 46 (f::(gaps 22 (f::(gaps 2 (z::(gaps 23 (f::z::d::z::(gaps 7 (t::(gaps 2 (z::(gaps 3 [t,t,z,d,f,z,z,z,f,z,t,f,z,f,f,f,t,f,z,t,f,t,z,z,z,f,t,t,f,t,z,z,t,t,z,f,t,f,f,z,t,t,z,z,z,z,f,z,f,f,f,f,f,f,f,f,f,z,z,t,t,f,t,z,f,t,z,f,z,t,f,f,z,z,t,f,f,t,z,t,z,t,t,t,t,z,z,f,f,t,z,f,f,t,t,f,z,f,f,f,t,f,z,t,z,t,z,f,t,z,z,t,z,t,z,f,z,f,f,z,t,z,z,f,z,f,f,t,f,t,z,z,f,f,t,z,z,t,f,z,t,z,t,t,t,f,z,f,t,f,f,z,z,z,f,z,t,z,t,z,z,f,t,z,z,f,f,f,f,z,z,z,f,z,z,z,z,t,t,z,z,t,t,t,t,t,z,z,f,z,t,t,t,z,t,z,t,f,t,t,t,t,f,t,z,f,f,f,f,t,f,z,t,t,z,t,t,z,f,z,z,f,t,t,f,z,t,z,z,z,f,t,f,t,z,f,f,z,t,f,z,f,f,f,t,z,z,z,z,z,f,t,t,f,t,z,t,z,f,f,f,z,t,t,z,z,z,t,z,t,f,z,f,z,t,t,t,t,f,z,f,t,t,t,f,z,f,f,f,t,f,t,t,t,z,t,t,f,f,t,z,f,f,t,t,f,f,z,z,z,z,f,z,t,z,z,t,f,z,f,t,t,z,z,t,f,z,t,t,t,z,z,z,z,f,z,t,z,z,t,t,f,f,t,t,t,f,z,z,t,f,t,t,f,t,f,t,f,t,z,f,z,t,t,z,t,z,t,t,t,t,t,t,z,z,z,t,f,f,u])))))))))))))))))
theorem leg396 : Path 1893830488498471404316529790304269350943212040683607877452795102162090209818622035720836741724024167650227318451961998981302554368125171685198889497954448251418141439412524822771810 cp395 cp396 :=
  verified cp395 cp396 1893830488498471404316529790304269350943212040683607877452795102162090209818622035720836741724024167650227318451961998981302554368125171685198889497954448251418141439412524822771810 (by decide +kernel)
def cp397 := entry (gaps 303 (f::(gaps 202 (t::(gaps 46 (f::(gaps 22 (f::(gaps 2 (z::(gaps 23 (z::z::d::f::(gaps 7 (t::(gaps 2 (f::(gaps 3 [f,z,z,d,z,z,t,t,z,z,t,t,f,f,t,z,z,z,t,f,t,z,f,z,f,t,z,t,z,z,f,f,z,z,t,z,f,f,t,z,t,f,t,t,f,z,t,f,f,f,t,t,f,z,f,t,t,z,z,z,f,f,f,z,t,f,z,t,f,t,t,z,z,z,f,z,t,z,f,f,t,t,f,z,f,z,t,z,z,f,f,t,z,t,f,f,f,t,f,t,z,t,t,f,z,f,f,f,z,z,z,z,z,f,z,f,z,f,z,f,t,t,t,f,z,z,f,f,z,z,z,f,z,f,t,z,z,f,f,t,f,f,z,t,z,f,t,z,z,z,f,f,f,z,z,t,t,z,f,z,z,z,t,z,f,t,f,t,t,z,f,z,t,f,z,z,z,t,f,f,z,f,f,f,f,f,z,f,z,z,t,z,t,t,f,z,t,f,t,t,f,t,z,t,z,z,z,t,t,z,z,f,f,t,z,t,z,t,t,t,t,f,f,f,f,t,t,z,t,t,t,z,t,z,z,t,f,z,f,z,t,z,t,z,f,f,f,t,t,z,f,z,t,t,f,f,z,t,z,f,z,z,z,f,t,f,z,z,t,z,f,z,t,t,z,f,z,f,f,t,f,z,t,t,f,t,f,t,t,z,f,f,t,t,z,z,t,f,z,f,z,t,t,z,t,f,z,t,z,z,z,f,f,t,t,z,t,z,t,f,z,t,z,f,t,z,t,t,f,t,z,f,z,z,f,f,t,t,z,t,f,f,z,f,t,t,f,t,z,t,z,f,t,f,f,f,f,f,f,z,t,f,t,f,z,z,z,z,t,t,t,t,t,z,f,z,t,z,z,f,u])))))))))))))))))
theorem leg397 : Path 7575321953993885617266119161164703154046509892814220474661938822212894566537799106251614156108690423662768927943710652095455068241905049090264437714839165308049119242973918997743918 cp396 cp397 :=
  verified cp396 cp397 7575321953993885617266119161164703154046509892814220474661938822212894566537799106251614156108690423662768927943710652095455068241905049090264437714839165308049119242973918997743918 (by decide +kernel)
def cp398 := entry (gaps 304 (t::(gaps 202 (z::(gaps 46 (t::(gaps 22 (z::(gaps 3 (f::(gaps 23 (z::z::d::z::(gaps 7 (f::(gaps 2 (f::(gaps 3 [f,t,z,d,z,t,t,f,z,t,t,f,f,t,t,z,f,z,t,t,t,t,t,t,t,f,z,f,t,f,f,t,z,f,z,t,f,t,z,t,f,f,t,f,t,z,f,t,t,f,t,f,f,f,f,f,z,f,t,f,t,z,t,z,f,t,t,t,f,z,t,z,z,t,t,f,t,f,t,f,z,z,z,f,z,t,t,z,z,z,f,t,f,f,z,t,z,t,f,z,f,z,f,z,t,t,z,z,f,f,t,t,z,f,f,z,t,t,t,t,z,z,f,z,t,f,t,f,t,f,t,t,t,f,z,z,z,t,f,z,f,z,t,f,f,f,z,t,t,z,f,f,z,t,t,z,f,z,t,z,f,z,f,z,f,t,f,t,f,t,f,f,f,t,t,z,z,t,f,t,f,t,t,t,f,z,t,t,z,t,z,f,t,z,z,z,t,f,t,t,z,f,t,z,z,t,z,f,f,z,z,z,f,f,z,t,f,f,t,z,t,t,f,t,t,z,t,f,f,f,f,f,f,t,z,t,t,z,z,f,t,f,t,z,t,z,z,z,t,f,t,f,t,t,f,f,t,f,f,z,t,f,z,z,t,f,t,f,f,z,t,t,t,t,f,f,t,t,f,z,f,t,t,f,f,f,f,f,t,z,t,t,z,t,z,f,t,z,t,f,f,t,f,z,z,f,t,t,t,z,z,f,t,z,t,z,z,z,z,f,t,t,t,f,z,z,z,t,f,f,z,t,f,z,f,t,z,t,z,z,f,z,t,f,z,t,f,f,z,z,z,t,z,f,z,z,z,z,z,t,t,z,f,f,t,z,z,z,t,f,t,t,t,z,t,f,t,t,z,f,z,u])))))))))))))))))
theorem leg398 : Path 30301287802234954781420410112559073766013212641882104126793042212106284960503931403054568411426979213180370888115240629923633825092559682335684623152471013768711517459679034998240476 cp397 cp398 :=
  verified cp397 cp398 30301287802234954781420410112559073766013212641882104126793042212106284960503931403054568411426979213180370888115240629923633825092559682335684623152471013768711517459679034998240476 (by decide +kernel)
def cp399 := entry (gaps 305 (f::(gaps 203 (f::(gaps 46 (z::(gaps 22 (t::(gaps 3 (t::(gaps 23 (t::z::d::f::(gaps 7 (t::(gaps 2 (f::(gaps 3 [f,z,z,d,t,t,f,z,f,f,f,f,t,z,z,z,t,t,f,z,z,f,t,z,f,f,t,f,t,f,t,f,t,z,t,t,z,t,t,t,t,t,t,f,z,f,t,f,f,t,t,t,f,f,z,t,f,z,t,f,t,f,f,z,t,z,t,z,t,f,t,t,t,t,f,z,z,t,z,f,t,t,z,f,z,t,t,z,z,f,t,f,f,f,z,z,t,z,z,f,t,t,z,z,t,z,z,f,z,f,f,t,f,f,z,z,t,f,f,f,z,f,t,z,z,f,t,t,t,z,z,f,f,f,z,t,f,f,z,f,z,z,z,f,z,t,f,z,t,f,z,t,t,t,f,f,t,z,t,f,t,z,t,z,f,f,t,z,t,t,z,t,z,t,f,z,f,z,z,z,t,t,f,t,f,z,t,t,f,z,f,f,z,t,t,z,f,f,t,t,t,f,t,z,f,z,z,f,t,f,t,f,t,t,f,f,t,f,f,f,t,t,t,z,t,z,z,t,f,t,f,z,f,z,z,z,f,t,t,z,z,z,f,f,z,f,f,t,f,f,f,f,f,z,t,f,f,z,t,z,z,t,t,t,z,f,f,t,t,t,t,t,t,z,z,z,t,z,f,t,f,z,t,f,z,z,z,z,f,z,z,t,z,z,z,t,z,z,z,f,z,f,f,t,z,f,z,t,t,z,f,f,z,z,z,z,f,z,z,f,z,t,t,f,t,z,z,t,z,z,t,t,z,t,f,z,z,z,z,f,f,f,t,z,t,t,z,z,t,z,z,t,t,f,f,z,z,z,z,t,f,z,t,t,z,z,f,z,t,z,f,t,t,z,z,f,f,t,z,t,f,t,f,u])))))))))))))))))
theorem leg399 : Path 121205151195199231438037573918136556213880023638153638735317455771679846536368460590266385127094925828524149119033937852669515377668669419712867567582221378951323993443581778510026020 cp398 cp399 :=
  verified cp398 cp399 121205151195199231438037573918136556213880023638153638735317455771679846536368460590266385127094925828524149119033937852669515377668669419712867567582221378951323993443581778510026020 (by decide +kernel)
def cp400 := entry (gaps 306 (t::(gaps 204 (f::(gaps 45 (z::(gaps 23 (f::(gaps 3 (z::(gaps 23 (f::z::d::t::(gaps 7 (t::(gaps 2 (t::(gaps 3 [t,f,z,d,z,f,t,z,f,t,z,f,z,f,f,f,z,t,t,z,f,f,z,z,f,t,t,f,f,t,f,f,t,z,z,z,z,t,z,z,t,t,z,f,t,t,f,z,t,f,z,z,f,f,f,z,f,f,f,z,t,z,f,z,f,t,z,f,f,z,f,t,f,z,f,t,f,z,f,t,f,t,z,f,f,z,z,t,z,t,z,f,t,f,z,z,t,t,f,z,f,z,f,f,z,z,z,t,z,z,f,z,t,t,f,f,z,f,f,f,f,z,t,t,t,z,z,t,f,f,t,f,t,z,z,t,f,f,t,f,z,f,f,t,z,t,z,z,t,t,f,f,t,t,f,t,f,z,z,z,t,t,t,t,z,z,f,t,f,t,f,z,f,z,t,t,f,t,z,f,f,t,z,z,z,z,t,f,f,z,t,z,f,f,z,f,f,z,t,t,f,f,z,f,t,t,z,z,z,f,z,z,z,z,t,t,t,t,z,f,z,z,f,z,z,z,f,z,t,z,z,z,z,f,z,z,z,t,z,z,f,t,z,z,t,t,t,t,z,f,z,z,z,z,z,t,z,f,f,f,f,z,t,f,t,t,t,f,f,z,z,f,z,t,t,t,t,z,f,z,f,t,t,z,t,z,z,z,f,f,z,t,t,z,z,t,t,z,z,f,f,f,t,z,z,t,f,t,f,z,t,t,f,z,z,z,f,f,z,f,f,t,f,f,f,z,f,t,t,z,t,f,z,z,f,t,z,z,z,f,t,t,z,z,z,t,z,f,t,t,z,t,f,f,z,t,z,z,z,t,z,t,t,f,z,f,f,f,t,t,f,z,t,z,f,f,t,z,z,z,f,f,f,f,u])))))))))))))))))
theorem leg400 : Path 484820604780796847127933111890434719823132990630345994172077731077543794974509253910562156178666896004213283306722337109387596472730077171206811596807985355844110140923566095438679312 cp399 cp400 :=
  verified cp399 cp400 484820604780796847127933111890434719823132990630345994172077731077543794974509253910562156178666896004213283306722337109387596472730077171206811596807985355844110140923566095438679312 (by decide +kernel)
def cp401 := entry (gaps 307 (f::(gaps 205 (z::(gaps 45 (z::(gaps 23 (t::(gaps 3 (f::(gaps 23 (z::z::d::z::(gaps 7 (z::(gaps 2 (f::(gaps 3 [t,f,z,d,f,f,f,f,t,z,z,z,z,z,z,z,t,z,f,t,f,t,z,t,z,z,t,t,z,f,z,z,z,z,z,t,f,z,z,z,t,z,z,f,f,t,t,f,f,f,f,t,z,f,f,t,t,t,f,t,z,z,f,t,t,t,f,z,f,z,f,z,z,t,f,z,t,z,z,z,z,z,f,t,f,t,f,z,f,t,f,f,f,f,t,z,t,t,z,z,t,z,z,z,z,t,f,z,f,z,t,t,z,z,f,f,f,t,t,f,f,f,t,f,z,f,z,f,t,t,t,z,f,z,t,z,t,t,z,f,t,t,t,z,t,z,t,z,t,t,t,z,t,t,t,z,t,t,t,f,t,t,t,t,f,f,f,f,t,t,f,f,z,z,t,z,f,z,z,f,t,t,f,f,t,f,z,t,f,z,f,f,t,f,z,t,f,t,z,t,z,z,f,t,z,z,f,z,z,f,z,t,f,z,t,z,f,f,f,z,f,f,t,z,z,z,f,t,z,t,t,z,f,z,f,z,t,z,f,z,f,t,t,f,t,t,t,f,z,z,t,z,z,f,z,z,z,f,f,f,z,z,z,z,z,z,z,z,z,z,f,t,f,z,z,t,z,t,f,f,f,z,t,z,z,z,f,z,f,t,f,t,f,z,f,t,f,z,f,f,t,t,z,z,f,t,z,f,f,t,t,f,f,t,z,z,f,t,f,f,t,z,f,z,z,t,f,z,t,z,z,f,t,z,f,z,z,f,z,f,z,t,z,f,z,t,t,f,z,t,z,z,f,z,t,t,t,z,z,t,t,t,f,f,t,f,t,t,z,t,f,t,t,t,f,t,z,z,f,z,f,t,t,t,z,u])))))))))))))))))
theorem leg401 : Path 1939282419123187309887515263779627374260144858599115415919118832300999588727072427191745239162533942543651864643422757896962008558648823648754462232177056497051963599459445128069228816 cp400 cp401 :=
  verified cp400 cp401 1939282419123187309887515263779627374260144858599115415919118832300999588727072427191745239162533942543651864643422757896962008558648823648754462232177056497051963599459445128069228816 (by decide +kernel)
def cp402 := entry (gaps 308 (t::(gaps 205 (t::(gaps 46 (f::(gaps 23 (t::(gaps 3 (f::(gaps 23 (t::z::d::f::(gaps 7 (z::(gaps 2 (z::(gaps 3 [t,f,z,d,t,t,f,z,t,z,f,f,f,f,z,z,f,z,t,t,f,t,z,f,t,t,f,t,z,z,f,t,t,f,z,f,z,z,z,t,f,z,f,f,t,z,f,z,t,t,f,t,f,z,f,t,t,t,z,f,z,t,f,f,f,f,z,t,f,f,f,f,t,f,t,f,z,f,t,t,z,f,t,f,t,z,f,t,f,z,t,z,f,t,f,t,t,t,z,f,z,t,z,z,f,z,z,f,f,f,f,z,f,t,t,f,z,f,t,t,f,f,z,t,f,t,f,z,f,z,t,f,t,f,t,t,f,t,t,z,t,t,t,t,t,z,z,z,t,t,t,f,z,t,z,f,t,z,z,f,t,z,t,t,t,t,f,t,t,z,z,z,z,t,t,z,t,z,f,z,f,t,t,t,z,f,z,z,z,z,z,t,t,t,z,z,z,t,f,z,t,z,z,f,z,t,f,z,z,f,z,f,t,t,t,f,z,f,z,z,f,z,t,t,z,z,f,f,f,t,z,f,z,f,f,f,f,f,z,f,f,t,f,t,f,z,z,f,t,f,t,t,z,t,f,f,z,z,f,f,t,f,z,t,f,z,z,f,t,z,f,f,f,z,t,f,z,f,z,z,z,t,t,t,z,z,f,f,f,z,f,f,f,t,f,z,f,t,f,t,z,t,z,f,f,z,z,t,t,z,t,f,z,f,z,f,f,z,f,z,f,z,t,f,z,t,z,t,t,t,z,f,z,z,t,f,z,f,f,f,f,t,t,f,f,t,f,f,t,t,t,z,f,f,t,f,t,z,f,t,f,t,f,z,f,f,f,t,z,z,f,f,t,t,f,f,z,f,f,f,f,z,t,t,z,z,u])))))))))))))))))
theorem leg402 : Path 7757129676492749239550061055064878265320809045998165563683651944694080891625920135256086706235468491992007110096222524535292279888389886821477417352644302795956213577225286885124471744 cp401 cp402 :=
  verified cp401 cp402 7757129676492749239550061055064878265320809045998165563683651944694080891625920135256086706235468491992007110096222524535292279888389886821477417352644302795956213577225286885124471744 (by decide +kernel)
def cp403 := entry (gaps 309 (f::(gaps 206 (t::(gaps 46 (z::(gaps 23 (f::(gaps 3 (f::(gaps 23 (t::z::d::t::(gaps 7 (z::(gaps 2 (t::(gaps 3 [f,z,z,d,t,t,f,z,t,z,f,f,z,t,z,t,z,f,f,z,f,t,f,z,t,z,t,t,f,f,z,z,z,f,z,t,z,t,f,f,f,f,z,t,f,f,z,z,f,t,t,f,t,t,z,t,z,z,t,z,z,t,z,f,z,z,t,z,f,t,f,t,t,t,t,f,z,z,t,z,f,t,z,f,z,t,f,z,z,z,f,f,f,z,t,t,t,f,z,t,z,t,f,t,t,z,z,z,t,t,f,f,f,f,t,z,f,z,z,z,z,t,z,t,t,f,f,t,z,f,f,f,z,z,z,f,z,f,t,f,t,z,t,t,z,t,f,f,z,t,z,z,t,z,t,z,z,t,z,t,z,z,t,t,t,z,z,z,z,z,z,f,z,t,f,f,f,t,t,z,z,t,z,z,z,f,z,t,t,t,t,t,f,t,t,f,t,t,f,t,f,t,t,f,f,z,f,f,z,f,z,z,t,t,t,z,f,z,t,f,z,t,z,f,z,f,f,z,f,z,t,t,t,z,t,t,f,f,z,f,t,t,z,t,f,z,f,z,z,t,f,t,z,f,f,f,t,t,t,z,f,t,t,f,t,t,z,t,t,z,t,z,z,z,f,z,z,z,f,z,z,t,f,t,z,f,f,t,t,f,f,t,t,z,f,t,f,z,f,f,z,z,z,t,t,f,z,t,f,z,z,f,t,f,f,f,t,f,f,f,f,f,t,z,t,t,t,t,f,t,z,t,f,z,t,z,t,f,t,t,t,z,t,f,z,f,f,z,f,t,t,z,t,t,z,f,f,z,t,z,f,f,f,t,f,t,t,z,z,f,f,t,z,t,f,z,t,f,t,t,t,f,t,f,z,f,t,f,u])))))))))))))))))
theorem leg403 : Path 31028518705970996958200244220205881829563465795594366154741784394266406103221310967513452569637523353132156281106717252131049165407817350494764324039356401297954755099276788565241052354 cp402 cp403 :=
  verified cp402 cp403 31028518705970996958200244220205881829563465795594366154741784394266406103221310967513452569637523353132156281106717252131049165407817350494764324039356401297954755099276788565241052354 (by decide +kernel)
def cp404 := entry (gaps 310 (t::(gaps 206 (z::(gaps 46 (f::(gaps 24 (t::(gaps 2 (f::(gaps 23 (f::(gaps 2 (z::(gaps 7 (z::(gaps 2 (z::(gaps 3 [z,f,z,d,t,t,f,f,t,z,t,t,f,t,t,t,z,z,z,t,z,f,t,f,t,f,z,f,z,t,f,t,f,f,f,t,t,f,z,t,z,t,t,f,f,f,f,t,z,t,z,z,t,f,f,z,f,f,z,z,z,f,t,f,z,t,f,f,f,t,f,f,f,f,z,f,z,t,z,f,f,t,z,f,f,t,z,t,t,t,f,z,z,f,z,z,t,z,z,z,t,z,f,z,z,z,t,z,z,z,t,f,t,t,t,t,z,f,t,t,t,f,t,t,t,z,t,t,f,t,z,t,t,t,z,z,t,t,z,z,f,z,t,z,f,t,t,t,t,f,t,f,f,t,f,t,t,z,t,t,z,f,z,f,t,z,z,t,t,t,t,t,z,f,f,f,f,f,f,f,f,z,t,t,f,f,z,t,z,t,f,f,f,t,z,t,z,z,z,t,z,f,f,t,z,z,t,f,f,f,z,t,z,t,t,t,z,z,z,t,f,z,f,f,f,f,t,t,t,z,f,t,z,z,z,t,z,t,z,f,z,f,z,f,f,z,t,z,z,z,f,f,z,z,z,f,f,f,f,t,t,f,t,z,z,z,f,f,f,f,z,f,f,f,t,z,f,f,z,f,z,t,z,f,z,t,t,z,t,f,z,f,t,z,t,z,f,t,f,t,f,z,z,t,f,f,t,t,z,t,z,f,z,f,z,z,f,f,z,z,z,z,f,z,z,t,t,t,f,f,z,z,f,t,t,t,t,z,f,t,t,z,z,f,t,f,t,f,f,z,t,z,z,t,z,t,t,f,t,t,f,t,t,z,f,f,t,z,f,f,t,z,z,z,f,t,t,z,f,t,t,f,f,f,t,f,z,f,f,u])))))))))))))))))))
theorem leg404 : Path 123904242455383625994072981656523847380184764080910435385583217166399135203970110380230860684478893896063653720503350336164298960044669115238013498017462803278003203540414402337810909360 cp403 cp404 :=
  verified cp403 cp404 123904242455383625994072981656523847380184764080910435385583217166399135203970110380230860684478893896063653720503350336164298960044669115238013498017462803278003203540414402337810909360 (by decide +kernel)
def cp405 := entry (gaps 311 (f::(gaps 207 (f::(gaps 46 (t::(gaps 24 (f::(gaps 2 (t::(gaps 23 (t::(gaps 2 (z::(gaps 7 (z::(gaps 2 (z::(gaps 3 [t,t,z,d,t,z,z,z,f,t,t,f,f,z,t,f,z,t,f,f,z,f,f,t,f,t,f,f,z,t,t,f,t,t,t,t,z,z,t,f,z,z,t,z,f,t,t,f,t,f,z,f,z,f,z,t,z,z,t,f,t,t,z,f,z,t,t,f,f,t,t,f,f,z,f,f,z,f,f,t,z,f,f,f,f,z,t,t,t,f,z,t,z,t,t,z,f,z,t,t,f,f,f,f,z,f,f,z,t,f,t,t,z,f,z,f,z,f,z,f,t,f,z,z,t,t,f,f,t,f,t,f,f,t,f,z,f,f,z,z,f,z,t,f,f,f,f,z,f,z,t,z,t,z,t,z,z,z,t,t,t,z,f,f,z,f,f,t,f,f,z,z,f,t,f,z,t,f,t,z,f,t,z,t,z,t,z,f,z,t,z,t,t,f,z,f,t,f,f,t,f,f,f,f,z,t,t,t,t,t,z,f,f,z,t,f,t,t,z,z,z,z,z,t,t,t,z,z,f,z,f,f,f,z,z,t,f,f,f,f,f,z,f,t,t,t,t,f,z,f,f,t,f,f,z,t,t,f,f,t,t,t,f,t,t,z,f,z,t,z,t,t,t,z,t,t,t,z,f,f,f,t,t,f,f,t,f,z,z,f,t,f,z,z,z,z,t,z,f,f,f,t,z,t,z,z,f,t,z,z,z,t,f,f,f,z,f,t,f,z,z,z,f,f,z,t,f,t,f,z,t,z,f,z,t,t,t,z,t,z,t,z,f,f,z,f,f,f,z,t,t,t,z,t,t,t,f,f,f,t,f,f,t,z,t,t,z,z,t,t,z,z,f,z,f,z,t,z,t,z,t,f,z,z,f,f,t,f,t,z,u])))))))))))))))))))
theorem leg405 : Path 495407137453034142137563931401795709582669957222174712308948948254930051606965308031100493124286849854038680927254764363149137074402313278499019630389318684429769682151358957976273076480 cp404 cp405 :=
  verified cp404 cp405 495407137453034142137563931401795709582669957222174712308948948254930051606965308031100493124286849854038680927254764363149137074402313278499019630389318684429769682151358957976273076480 (by decide +kernel)
def cp406 := Y (gaps 311 (f::(gaps 207 (f::(gaps 46 (t::(gaps 24 (f::(gaps 2 (t::(gaps 23 (t::(gaps 2 (z::(gaps 7 (z::(gaps 2 (z::(gaps 3 [t,t,z,d,t,z,z,z,f,t,t,f,f,z,t,f,z,t,f,f,z,f,f,t,f,t,f,f,z,t,t,f,t,t,t,t,z,z,t,f,z,z,t,z,f,t,t,f,t,f,z,f,z,f,z,t,z,z,t,f,t,t,z,f,z,t,t,f,f,t,t,f,f,z,f,f,z,f,f,t,z,f,f,f,f,z,t,t,t,f,z,t,z,t,t,z,f,z,t,t,f,f,f,f,z,f,f,z,t,f,t,t,z,f,z,f,z,f,z,f,t,f,z,z,t,t,f,f,t,f,t,f,f,t,f,z,f,f,z,z,f,z,t,f,f,f,f,z,f,z,t,z,t,z,t,z,z,z,t,t,t,z,f,f,z,f,f,t,f,f,z,z,f,t,f,z,t,f,t,z,f,t,z,t,z,t,z,f,z,t,z,t,t,f,z,f,t,f,f,t,f,f,f,f,z,t,t,t,t,t,z,f,f,z,t,f,t,t,z,z,z,z,z,t,t,t,z,z,f,z,f,f,f,z,z,t,f,f,f,f,f,z,f,t,t,t,t,f,z,f,f,t,f,f,z,t,t,f,f,t,t,t,f,t,t,z,f,z,t,z,t,t,t,z,t,t,t,z,f,f,f,t,t,f,f,t,f,z,z,f,t,f,z,z,z,z,t,z,f,f,f,t,z,t,z,z,f,t,z,z,z,t,f,f,f,z,f,t,f,z,z,z,f,f,z,t,f,t,f,z,t,z,f,z,t,t,t,z,t,z,t,z,f,f,z,f,f,f,z,t,t,t,z,t,t,t,f,f,f,t,f,f,t,z,t,t,z,z,t,t,z,z,f,z,f,z,t,z,t,z,t,f,z,z,f,f,t,f,t,z,u]))))))))))))))))))) [f,f,d,f,f,t,d]
theorem leg406 : Path 20 cp405 cp406 :=
  Path.of_run rfl
def cp407 := A (z::d::t::(gaps 312 (t::(gaps 207 (z::(gaps 46 (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))))))))))))))))) [t,d]
theorem leg407 : Path 396325709962427313710051145121436567666135965777739769847159158603944041285572246424880394494594260263652193631495330792632547031695523200166104293861553061324878354187559324588295891054 cp406 cp407 :=
  verified cp406 cp407 396325709962427313710051145121436567666135965777739769847159158603944041285572246424880394494594260263652193631495330792632547031695523200166104293861553061324878354187559324588295891054 (by decide +kernel)
def cp408 := X (gaps 312 (t::(gaps 207 (z::(gaps 46 (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]))))))))))))))))))) [d,d,d,f,d]
theorem leg408 : Path 8 cp407 cp408 :=
  Path.of_run rfl
def cp409 := X (t::(gaps 207 (z::(gaps 46 (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))))))))))))))) (d::d::(pairs 312 [d,f,d]))
theorem leg409 : Path 1872 cp408 cp409 :=
  verified cp408 cp409 1872 (by decide +kernel)
def cp410 := X (gaps 207 (z::(gaps 46 (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]))))))))))))))))) (d::d::d::(pairs 312 [d,f,d]))
theorem leg410 : Path 1 cp409 cp410 :=
  Path.of_run rfl
def cp411 := X (z::(gaps 46 (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))))))))))))) (d::d::(pairs 207 (d::(pairs 312 [d,f,d]))))
theorem leg411 : Path 1242 cp410 cp411 :=
  verified cp410 cp411 1242 (by decide +kernel)
def cp412 := X (gaps 45 (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]))))))))))))))) (d::d::d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))
theorem leg412 : Path 21 cp411 cp412 :=
  Path.of_run rfl
def cp413 := X (z::(gaps 24 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))))))))))) (d::d::(pairs 45 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))
theorem leg413 : Path 270 cp412 cp413 :=
  verified cp412 cp413 270 (by decide +kernel)
def cp414 := X (gaps 23 (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]))))))))))))) (d::d::d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))
theorem leg414 : Path 21 cp413 cp414 :=
  Path.of_run rfl
def cp415 := X (z::(gaps 2 (z::(gaps 23 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))))))))) (d::d::(pairs 23 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))
theorem leg415 : Path 138 cp414 cp415 :=
  verified cp414 cp415 138 (by decide +kernel)
def cp416 := X (gaps 22 (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]))))))))) (d::d::d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))
theorem leg416 : Path 48 cp415 cp416 :=
  Path.of_run rfl
def cp417 := X (t::(gaps 2 (t::(gaps 7 (t::(gaps 2 (z::(gaps 3 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))))) (d::d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))
theorem leg417 : Path 132 cp416 cp417 :=
  verified cp416 cp417 132 (by decide +kernel)
def cp418 := A (z::d::z::u::d::(gaps 2 [z,z,z,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])) (pairs 2 (d::(pairs 7 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d])))))))))))))))))
theorem leg418 : Path 80 cp417 cp418 :=
  Path.of_run rfl
def cp419 := Y (gaps 2 [f,f,u,d,z,t,z,z,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]) (f::(pairs 2 (f::f::f::d::d::(pairs 7 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))))))))
theorem leg419 : Path 54 cp418 cp419 :=
  Path.of_run rfl
def cp420 := A (t::(gaps 2 [f,u,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])) (d::(pairs 3 (d::f::f::f::d::f::(pairs 8 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))))))))
theorem leg420 : Path 80 cp419 cp420 :=
  atRun_ok (by decide +kernel)
def cp421 := A (f::(gaps 3 (z::(gaps 3 (f::z::(gaps 2 [f,u,f,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u])))))) (f::f::(pairs 6 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))))))
theorem leg421 : Path 79 cp420 cp421 :=
  Path.of_run rfl
def cp422 := A (gaps 2 (z::t::(gaps 2 [z,f,d,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u]))) (f::d::d::(pairs 3 (d::f::f::f::f::(pairs 5 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))))))))
theorem leg422 : Path 78 cp421 cp422 :=
  Path.of_run rfl
def cp423 := Y [z,d,z,f,d,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u] (f::d::d::d::f::d::f::f::f::d::d::f::f::f::f::f::d::d::f::f::f::f::(pairs 5 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))))))
theorem leg423 : Path 73 cp422 cp423 :=
  atRun_ok (by decide +kernel)
def cp424 := A [z,d,f,z,d,f,f,z,f,t,t,f,t,t,t,z,f,z,f,t,z,t,t,z,t,f,f,z,f,t,z,t,t,z,z,t,z,f,f,f,f,f,z,f,f,z,f,z,f,z,z,z,z,z,f,z,t,z,z,f,f,t,z,t,f,z,t,t,f,f,f,z,z,t,z,t,z,t,f,f,f,z,f,f,t,t,t,z,f,f,f,f,z,f,f,f,t,z,t,t,f,z,t,z,f,t,f,t,t,z,z,z,z,z,z,z,t,f,t,z,f,t,t,f,t,f,f,z,z,t,z,z,f,t,f,f,t,f,f,f,f,f,f,f,z,f,t,f,t,z,t,f,z,t,f,z,z,t,z,f,z,f,z,f,z,f,f,f,t,t,f,z,t,t,z,z,f,t,t,t,t,t,f,t,z,f,f,f,t,z,t,z,f,t,t,t,z,f,z,z,t,z,z,t,f,z,z,z,t,t,t,f,t,f,f,t,f,t,z,f,t,t,z,f,f,z,t,f,t,f,t,z,f,z,t,f,z,f,t,t,z,f,t,f,f,f,z,t,f,f,f,t,z,t,f,t,t,f,t,t,f,f,f,f,f,t,f,f,z,f,z,z,z,z,t,f,z,t,t,f,t,t,t,z,z,f,f,z,t,t,f,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,t,t,f,z,z,z,t,f,f,f,t,t,z,f,z,t,f,z,t,f,z,z,z,f,f,z,t,z,f,t,f,t,t,f,z,t,f,t,t,f,f,f,t,z,t,z,z,z,f,t,z,t,z,f,f,f,z,t,z,z,f,t,f,z,f,z,f,t,f,z,t,t,z,t,t,z,t,f,t,f,u] (f::d::d::d::f::d::f::f::f::d::d::f::f::f::f::f::d::d::f::f::f::f::(pairs 5 (d::(pairs 2 (d::(pairs 22 (d::f::d::f::(pairs 2 (f::f::(pairs 22 (d::f::d::f::f::(pairs 44 (d::f::d::f::f::(pairs 206 (d::(pairs 312 [d,f,d]))))))))))))))))
theorem leg424 : Path 11 cp423 cp424 :=
  Path.of_run rfl
def cp425 := entry (gaps 312 (t::(gaps 208 (f::(gaps 46 (t::(gaps 24 (t::(gaps 2 (f::(gaps 22 (f::(gaps 2 (z::(gaps 7 (t::(gaps 3 (t::(gaps 3 (f::z::(gaps 2 [t,z,d,z,t,z,z,z,t,f,z,z,z,z,t,f,f,z,f,f,t,z,z,f,f,t,f,z,f,t,t,t,t,z,z,t,z,t,t,z,z,z,f,t,t,t,z,t,f,f,f,t,f,f,f,f,z,z,z,f,t,z,f,z,f,t,z,z,z,f,f,f,z,z,t,f,t,z,z,f,z,z,z,z,t,z,z,z,t,t,z,z,t,f,f,z,t,z,t,t,f,t,t,t,t,z,z,z,z,t,z,z,f,f,t,f,t,z,f,z,f,z,t,z,f,t,f,t,t,t,f,z,f,f,z,t,f,z,f,f,t,f,t,z,t,t,z,f,z,f,z,f,t,f,t,t,f,z,t,z,t,z,t,z,z,f,z,f,z,z,f,f,z,f,f,z,z,z,z,t,z,f,z,f,z,z,f,t,f,z,z,z,t,f,z,t,f,z,z,t,z,f,t,z,t,f,t,t,f,t,t,z,f,z,z,t,t,z,z,t,t,f,z,t,f,t,f,z,f,z,f,f,t,z,z,f,z,z,f,z,f,t,f,t,z,t,f,z,t,z,t,f,t,f,t,f,f,z,t,z,z,t,f,f,t,z,t,t,t,t,z,z,f,f,t,f,f,t,t,z,f,z,f,z,f,z,f,z,f,z,f,t,z,f,t,z,t,t,z,z,z,f,f,z,t,z,f,f,f,z,f,f,t,t,f,t,z,f,f,z,f,f,t,f,t,f,z,f,t,f,f,t,z,z,t,t,z,f,f,t,t,z,t,z,z,z,t,f,z,z,f,z,t,t,z,t,t,z,z,z,z,t,z,z,z,f,z,z,t,f,t,t,t,t,t,t,f,t,t,z,t,f,z,f,f,f,f,z,t,z,u])))))))))))))))))))))
theorem leg425 : Path 1863161093399820753551098825447338903132813999110087715532128910508553226016795601206969113791387359846398087707279222550768451413883334333146542727413774196337402804054420846374302815894 cp424 cp425 :=
  verified cp424 cp425 1863161093399820753551098825447338903132813999110087715532128910508553226016795601206969113791387359846398087707279222550768451413883334333146542727413774196337402804054420846374302815894 (by decide +kernel)
def cp426 := entry (gaps 313 (f::(gaps 209 (z::(gaps 46 (f::(gaps 24 (t::(gaps 2 (f::(gaps 22 (z::(gaps 2 (t::(gaps 7 (z::(gaps 3 (z::(gaps 3 (t::f::(gaps 2 [f,z,d,f,t,t,t,z,z,t,t,f,z,f,t,z,z,t,f,z,f,t,z,f,f,f,z,z,f,z,z,t,f,t,t,f,z,z,t,f,z,z,f,z,f,f,f,f,t,t,t,z,t,f,f,f,t,z,z,f,t,f,t,f,f,t,f,t,z,z,f,z,f,f,z,t,t,t,t,f,f,t,t,f,z,t,z,t,z,t,t,z,z,t,f,t,t,f,z,z,z,f,t,z,f,f,t,t,f,z,z,t,z,z,f,f,t,z,z,f,z,z,f,z,t,t,f,f,f,t,f,f,f,f,z,f,t,f,f,t,t,z,f,t,f,t,f,f,t,t,f,f,z,t,t,f,f,z,f,z,t,z,t,z,f,f,z,z,f,t,f,z,t,t,z,t,t,t,f,f,f,f,z,f,z,f,f,t,z,f,t,z,z,z,t,f,t,t,t,t,t,t,t,f,z,f,t,z,z,z,f,t,t,f,z,t,t,f,f,f,t,f,t,f,t,z,f,z,z,f,z,z,f,t,f,z,t,f,f,f,z,t,t,f,t,t,f,f,t,z,z,t,z,f,f,f,t,z,z,t,t,f,t,t,t,t,f,f,z,t,t,f,t,t,t,t,f,t,z,z,t,z,t,t,t,t,f,z,z,t,t,t,z,t,t,t,z,f,t,t,z,t,f,z,z,z,z,t,t,f,z,f,z,z,f,z,z,z,t,z,t,t,t,t,z,t,t,z,z,f,f,f,f,f,z,f,f,t,f,t,t,t,z,t,z,f,f,z,t,f,t,z,z,t,t,z,t,f,f,t,f,z,t,z,t,z,t,z,z,f,f,t,t,t,t,z,f,t,t,z,z,t,z,z,t,f,z,z,f,f,f,f,u])))))))))))))))))))))
theorem leg426 : Path 9315805466999103767755494127236694515664069995550438577660644552542766130083978006034845568854132788188313200135956866844024988216209133974678564540191519128930714135057075218480145664854 cp425 cp426 :=
  verified cp425 cp426 9315805466999103767755494127236694515664069995550438577660644552542766130083978006034845568854132788188313200135956866844024988216209133974678564540191519128930714135057075218480145664854 (by decide +kernel)
def cp427 := entry (gaps 314 (t::(gaps 209 (t::(gaps 47 (t::(gaps 24 (t::(gaps 2 (z::(gaps 22 (f::(gaps 2 (f::(gaps 7 (t::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [z,z,d,z,t,t,f,t,z,f,f,t,f,f,t,t,z,f,z,f,z,t,f,z,z,t,f,z,t,f,t,t,z,f,t,z,z,z,f,t,f,t,t,f,t,z,z,z,z,z,z,f,t,f,z,z,z,f,f,t,t,z,f,z,f,t,f,t,z,t,f,z,f,t,f,z,z,f,z,f,z,t,z,t,z,t,t,f,f,t,t,f,t,f,t,z,t,f,z,t,z,t,t,z,f,t,z,z,z,f,t,z,z,z,f,f,t,z,t,t,z,f,z,f,f,t,z,z,f,t,z,z,f,z,z,f,z,t,f,f,z,f,z,f,f,z,t,t,t,z,f,t,z,z,z,f,f,z,z,f,t,z,f,t,t,z,f,f,f,t,z,z,z,f,z,z,z,t,t,z,f,z,z,z,z,f,z,t,z,z,z,z,t,f,t,z,t,t,f,z,z,f,t,z,z,t,f,f,t,f,t,f,t,f,t,t,t,t,z,t,f,f,f,z,z,z,t,t,f,z,z,f,f,t,f,f,z,t,z,z,f,f,z,t,z,t,t,t,z,f,f,z,t,f,t,t,t,f,f,f,z,f,z,t,f,t,z,z,z,t,z,t,t,t,f,f,z,z,t,z,t,f,z,z,f,f,t,f,t,t,t,f,f,z,f,t,f,f,t,z,f,f,z,f,f,z,f,f,f,f,f,z,f,f,z,z,z,f,f,f,z,t,f,f,z,f,t,t,z,f,z,z,f,z,z,f,z,f,z,z,z,t,f,t,t,t,f,f,t,f,t,t,f,t,z,f,z,t,z,z,z,f,t,t,f,t,z,z,t,f,t,z,t,t,t,f,f,f,t,z,f,z,f,t,f,t,t,f,t,z,f,t,z,u])))))))))))))))))))))
theorem leg427 : Path 37263221867996415071021976508891859681375235104481899104249927064432909037934765580864226567446693058462020439222305967970391029521706844347472881342715924559391511283531387331224011368734 cp426 cp427 :=
  verified cp426 cp427 37263221867996415071021976508891859681375235104481899104249927064432909037934765580864226567446693058462020439222305967970391029521706844347472881342715924559391511283531387331224011368734 (by decide +kernel)
def cp428 := entry (gaps 315 (f::(gaps 210 (t::(gaps 47 (f::(gaps 24 (z::(gaps 2 (z::(gaps 22 (z::(gaps 2 (z::(gaps 7 (z::(gaps 3 (z::(gaps 3 (t::z::(gaps 2 [f,z,d,t,z,f,t,t,t,t,z,f,t,t,z,f,z,t,z,f,z,f,t,z,t,z,t,z,t,t,f,z,z,z,t,z,f,f,f,f,f,f,t,f,z,z,z,f,t,z,t,f,t,t,f,t,t,t,t,z,t,z,f,t,z,t,f,z,z,z,f,z,t,f,f,f,f,f,f,f,f,t,z,f,t,t,f,z,f,t,t,f,t,z,f,t,f,f,t,t,f,f,t,t,z,f,t,t,t,z,t,f,t,z,f,t,z,z,z,f,z,z,f,t,z,f,z,f,f,t,f,t,t,t,z,t,f,z,f,f,z,f,z,t,t,f,f,t,f,z,z,t,t,t,f,f,z,t,z,f,f,t,f,f,t,f,t,z,f,f,t,t,f,f,t,z,f,f,z,f,z,t,t,f,f,f,t,z,z,t,t,f,t,t,z,t,t,t,z,z,f,t,t,f,f,t,f,f,t,t,t,t,f,f,f,t,z,f,f,t,f,z,z,f,t,t,f,t,t,f,t,f,t,t,f,t,t,z,z,f,z,f,z,z,t,t,t,f,z,z,z,z,t,z,f,t,f,z,f,t,z,f,z,t,t,z,t,z,f,f,f,z,z,z,f,t,z,t,z,t,t,t,t,f,t,z,f,z,z,z,f,f,f,t,z,z,t,t,t,f,t,z,f,z,z,t,t,f,t,t,f,z,f,z,f,t,t,f,f,f,t,t,t,f,f,t,z,f,z,t,t,z,t,f,f,z,t,f,z,t,z,f,f,z,t,z,f,z,f,t,t,f,t,f,t,t,f,z,z,z,t,t,t,f,z,f,f,f,z,f,f,z,z,t,t,t,t,z,f,z,t,t,t,f,z,z,z,z,z,t,z,z,z,z,u])))))))))))))))))))))
theorem leg428 : Path 149052887471985660284087906035512520344219895540207741210607057111993480669337915880181750561501823059588606234645953126163624350535748519224028434628347737655177086620354005140951605047834 cp427 cp428 :=
  verified cp427 cp428 149052887471985660284087906035512520344219895540207741210607057111993480669337915880181750561501823059588606234645953126163624350535748519224028434628347737655177086620354005140951605047834 (by decide +kernel)
def cp429 := entry (gaps 316 (t::(gaps 210 (z::(gaps 47 (z::(gaps 25 (t::(gaps 2 (t::(gaps 22 (f::(gaps 2 (t::(gaps 7 (f::(gaps 3 (t::(gaps 3 (t::z::(gaps 2 [z,z,d,t,t,t,t,f,t,z,z,f,f,f,f,z,z,z,z,z,z,t,t,t,z,f,f,z,f,t,t,f,f,f,t,t,t,f,z,z,z,z,t,z,t,z,f,f,t,f,z,t,f,z,t,z,z,t,f,t,t,z,z,f,f,z,z,z,z,t,f,t,f,f,f,z,z,t,z,z,f,t,f,z,f,f,f,f,t,z,z,t,f,f,z,t,f,f,t,t,t,t,t,z,z,z,f,f,z,z,z,f,f,z,z,t,t,f,z,t,z,f,z,f,t,t,f,t,z,z,f,z,z,f,t,f,z,z,t,t,t,z,t,t,f,f,z,f,f,z,f,f,f,t,t,z,f,f,z,f,z,f,z,t,z,f,z,f,z,f,t,t,t,f,f,f,f,z,t,f,t,t,z,f,z,t,f,f,f,z,f,z,f,z,z,f,t,t,t,f,f,f,f,z,f,f,t,f,t,z,f,f,t,z,z,f,f,z,z,z,t,t,z,z,t,f,f,t,z,f,z,t,f,f,t,z,z,t,f,f,z,z,z,f,f,f,z,f,t,f,z,f,f,t,f,z,z,f,t,t,f,f,z,t,z,z,t,t,t,f,f,t,f,z,z,t,f,f,f,t,f,f,z,z,z,t,t,z,t,z,t,f,z,f,t,z,z,f,f,z,t,f,f,z,f,t,t,z,f,t,z,f,f,t,z,t,f,t,t,f,f,t,f,z,z,t,z,f,f,t,t,z,f,f,f,f,z,f,f,f,z,f,z,f,t,z,f,f,f,f,z,f,t,f,z,z,t,z,f,t,z,z,t,f,f,f,z,z,z,t,t,f,z,t,f,z,t,f,t,f,t,t,z,z,t,t,z,f,f,z,f,z,z,z,t,f,u])))))))))))))))))))))
theorem leg429 : Path 596211549887942620525484834716232895951421138168472953597007927514415352646221150899756997705778404952954015395733943227425010103472931759205110061044125846496018424731722873845098723595116 cp428 cp429 :=
  verified cp428 cp429 596211549887942620525484834716232895951421138168472953597007927514415352646221150899756997705778404952954015395733943227425010103472931759205110061044125846496018424731722873845098723595116 (by decide +kernel)
def cp430 := entry (gaps 317 (f::(gaps 211 (f::(gaps 47 (t::(gaps 25 (f::(gaps 2 (f::(gaps 22 (z::(gaps 2 (f::(gaps 7 (f::(gaps 3 (f::(gaps 3 (t::t::(gaps 2 [f,z,d,t,f,z,z,z,t,t,f,t,z,z,f,z,t,t,f,t,z,f,f,t,t,z,z,t,f,z,z,t,f,f,f,z,t,t,z,t,z,f,t,t,t,t,f,z,z,z,f,t,z,z,f,z,f,f,z,t,f,z,t,f,f,f,t,f,t,f,t,z,z,z,z,f,f,t,f,f,z,f,f,f,f,z,z,t,z,f,z,f,t,z,f,f,t,z,t,z,f,f,z,t,f,f,f,f,f,t,f,f,z,f,z,t,z,z,f,z,z,z,f,z,z,t,t,z,f,z,f,f,z,f,t,z,f,t,f,f,f,t,z,z,t,f,f,f,f,f,f,t,t,t,f,t,t,z,z,z,f,f,z,f,z,f,f,z,f,t,t,t,t,t,z,z,z,z,f,t,t,t,z,z,t,t,t,f,z,z,f,t,t,t,t,t,z,f,t,t,z,f,t,z,t,t,f,t,t,f,z,f,f,z,f,f,z,z,f,t,t,f,z,z,f,z,z,t,f,f,z,z,f,t,f,t,f,z,f,z,f,t,f,f,f,t,t,z,z,t,t,t,f,z,f,t,t,t,z,f,z,z,f,t,f,z,f,f,z,f,t,f,t,t,t,z,t,f,f,z,f,t,t,f,f,z,t,t,f,z,f,z,z,t,t,t,f,z,f,z,z,t,t,z,t,z,z,z,t,z,t,z,t,f,t,f,z,t,f,z,f,f,z,f,z,z,z,f,t,z,z,f,z,z,f,t,t,f,f,f,t,z,t,z,z,f,f,t,t,z,z,f,f,f,f,f,t,z,t,t,f,t,f,z,t,t,t,z,f,t,f,f,t,t,z,z,t,f,f,f,f,z,t,t,f,z,f,z,f,z,z,f,z,z,t,z,f,u])))))))))))))))))))))
theorem leg430 : Path 2384846199551770461491072549439114398380226108681533803142611409124102840553754090978057986281624288206542679398251580075018757976358411303463726745367362210824318508409411725448460484614388 cp429 cp430 :=
  verified cp429 cp430 2384846199551770461491072549439114398380226108681533803142611409124102840553754090978057986281624288206542679398251580075018757976358411303463726745367362210824318508409411725448460484614388 (by decide +kernel)
def cp431 := entry (gaps 318 (t::(gaps 212 (f::(gaps 46 (z::(gaps 26 (t::(gaps 2 (z::(gaps 22 (t::(gaps 2 (t::(gaps 7 (t::(gaps 3 (z::(gaps 3 (t::f::(gaps 2 [t,z,d,t,z,z,z,t,f,f,f,f,f,f,z,t,f,t,f,z,f,t,z,z,f,z,t,f,z,f,f,t,f,f,t,z,z,t,z,f,f,z,t,t,z,t,z,z,z,t,f,f,f,f,t,t,z,f,z,z,t,f,t,f,z,t,z,z,t,t,t,z,t,f,z,t,z,t,t,f,t,f,f,t,z,z,z,f,t,f,z,f,f,f,f,t,z,z,z,z,z,f,f,f,f,t,f,z,f,z,z,z,z,t,f,f,t,t,z,f,t,z,z,z,f,z,z,f,t,t,t,z,f,z,z,f,z,f,z,t,z,t,t,z,t,f,z,z,t,f,z,f,z,z,t,t,z,f,f,f,t,t,z,z,t,f,t,f,z,t,f,f,f,f,f,f,t,z,t,t,t,t,z,z,t,f,t,t,t,f,z,f,t,f,z,z,f,f,t,t,z,z,z,t,z,t,t,t,z,z,f,z,z,t,f,t,t,f,f,t,t,f,t,t,t,z,z,z,t,t,z,f,f,t,f,z,t,z,t,f,z,t,t,z,t,z,z,z,f,z,t,z,f,t,f,z,f,f,f,f,z,z,z,z,z,t,z,t,t,z,t,f,t,t,f,t,f,t,f,f,f,t,t,t,f,z,z,f,z,z,z,f,f,t,z,t,t,f,z,z,f,z,f,t,z,z,t,t,f,t,f,f,t,f,z,z,t,z,z,f,t,t,z,z,f,f,z,z,z,z,t,f,t,z,t,t,t,f,t,f,f,t,z,t,z,t,f,z,t,f,t,z,z,z,t,z,f,f,z,f,z,z,f,t,f,f,z,f,z,f,f,z,f,t,z,t,f,f,z,z,z,z,f,z,f,f,t,t,t,t,f,z,f,z,t,t,f,z,u])))))))))))))))))))))
theorem leg431 : Path 9539384798207081681077355882353434886519223754961341855816212902355184752839645635314081874100510712634051858954440436260846004513449999204069082556354797472403250502814182394766119407251698 cp430 cp431 :=
  verified cp430 cp431 9539384798207081681077355882353434886519223754961341855816212902355184752839645635314081874100510712634051858954440436260846004513449999204069082556354797472403250502814182394766119407251698 (by decide +kernel)
def cp432 := entry (gaps 319 (f::(gaps 213 (z::(gaps 46 (f::(gaps 26 (z::(gaps 2 (t::(gaps 22 (z::(gaps 2 (t::(gaps 7 (f::(gaps 3 (t::(gaps 3 (t::f::(gaps 2 [t,z,d,z,z,t,t,t,t,z,t,f,f,t,f,z,z,z,t,f,f,z,z,f,t,z,t,f,z,f,f,z,z,z,t,z,f,t,t,f,f,f,f,t,z,t,t,z,z,z,f,t,z,z,z,z,t,t,z,f,z,t,f,t,z,f,f,z,f,f,z,f,t,z,z,f,z,z,z,t,z,t,z,z,f,z,t,z,t,z,z,f,z,t,t,f,f,f,t,z,t,f,t,t,z,f,z,z,t,t,z,t,t,t,f,t,f,f,t,t,t,f,z,z,z,t,f,z,f,t,z,z,t,f,t,z,z,t,z,z,f,f,z,f,f,z,z,z,z,z,f,t,z,z,z,z,t,z,z,f,z,f,t,t,z,f,f,z,f,t,z,z,f,z,z,t,t,f,t,z,t,z,t,t,z,t,z,t,z,z,t,f,f,t,z,t,t,z,t,z,f,t,t,z,z,z,z,f,t,t,t,t,z,t,z,f,z,z,f,z,z,t,f,f,f,z,f,f,z,f,t,t,t,t,f,f,z,f,z,f,f,f,z,f,t,t,f,t,z,t,t,z,f,z,f,t,z,f,z,t,z,z,t,t,f,f,f,t,t,t,f,f,t,t,z,z,z,z,z,z,z,z,z,f,z,f,f,z,z,f,f,z,z,f,t,t,t,z,f,t,f,t,z,t,z,f,z,f,f,f,z,t,z,t,f,t,f,z,z,z,f,t,t,t,z,z,t,t,t,t,t,z,t,z,f,f,z,t,z,z,f,z,f,t,t,z,z,t,t,f,t,t,f,z,f,z,t,z,t,z,z,t,z,z,z,z,z,t,t,f,t,f,f,z,z,f,z,f,t,z,z,f,t,t,z,f,f,z,f,f,z,t,f,f,t,f,f,t,t,f,u])))))))))))))))))))))
theorem leg432 : Path 38157539192828326559422489214010716839075214340080574066510618875279512401983211812658177425371014633064596686618342923771637576288247375867731706933618725440531392500896604165476493627178336 cp431 cp432 :=
  verified cp431 cp432 38157539192828326559422489214010716839075214340080574066510618875279512401983211812658177425371014633064596686618342923771637576288247375867731706933618725440531392500896604165476493627178336 (by decide +kernel)
def cp433 := entry (gaps 320 (t::(gaps 213 (t::(gaps 47 (f::(gaps 26 (z::(gaps 2 (t::(gaps 22 (z::(gaps 2 (z::(gaps 7 (t::(gaps 3 (t::(gaps 3 (f::z::(gaps 2 [f,z,d,f,f,t,f,z,z,t,t,t,t,z,f,f,f,t,t,z,f,f,z,f,t,f,z,t,f,z,f,t,z,f,z,f,t,f,f,z,t,z,t,t,t,f,t,z,t,t,f,z,f,f,z,t,f,z,t,z,t,t,t,t,t,z,f,f,f,f,z,t,t,z,f,t,f,t,f,t,z,f,f,t,z,t,z,f,f,f,z,f,t,f,t,z,f,f,f,f,z,f,z,t,t,z,z,f,t,f,f,f,z,f,f,z,t,z,f,z,z,t,f,z,z,t,z,z,z,t,f,z,z,t,t,f,z,f,z,z,z,t,f,t,f,z,t,z,f,f,t,f,z,z,z,f,z,f,t,z,t,t,t,z,t,z,f,t,z,z,f,t,f,z,f,f,t,f,z,z,z,z,f,f,t,z,z,z,z,t,f,z,z,t,z,f,f,f,z,z,t,f,f,t,f,z,f,t,f,z,f,f,f,z,z,t,t,f,f,z,f,t,z,t,f,f,f,z,z,f,t,t,t,f,t,t,t,t,f,f,f,f,z,t,t,f,t,z,z,f,t,f,f,f,f,z,t,z,t,f,f,z,f,f,z,z,t,z,z,t,z,f,t,t,t,t,f,f,f,t,t,f,z,t,t,t,t,z,t,f,z,f,f,f,t,f,z,z,f,t,f,t,t,f,z,t,t,z,t,t,z,f,t,z,z,z,f,z,z,t,f,z,f,f,z,t,t,z,t,t,z,f,f,z,z,t,t,t,f,t,f,z,t,t,f,f,z,t,f,t,t,f,t,t,z,t,t,z,z,t,t,z,t,z,t,t,z,t,t,f,f,f,z,t,z,t,z,t,z,z,f,t,f,z,z,f,z,z,z,f,z,t,z,z,f,f,z,f,t,f,f,u])))))))))))))))))))))
theorem leg433 : Path 152630156771313306237689956855986630933869067405537164534696400727882178393954073292718950256807443922575253876851819000234130878046278085773679583827878378106874383353407496587925132130216406 cp432 cp433 :=
  verified cp432 cp433 152630156771313306237689956855986630933869067405537164534696400727882178393954073292718950256807443922575253876851819000234130878046278085773679583827878378106874383353407496587925132130216406 (by decide +kernel)
def cp434 := entry (gaps 321 (f::(gaps 214 (t::(gaps 47 (f::(gaps 26 (f::(gaps 2 (t::(gaps 22 (f::(gaps 2 (t::(gaps 7 (z::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [z,z,d,t,f,f,t,z,z,z,t,t,z,f,z,t,f,t,z,z,f,z,z,t,z,t,z,f,t,f,t,t,z,f,f,z,z,f,t,t,z,z,t,f,f,f,t,t,t,f,t,t,t,f,z,f,f,z,z,z,f,z,z,z,f,t,t,t,f,f,f,t,f,z,f,t,z,f,f,z,t,t,t,t,f,f,f,z,f,z,z,z,f,f,z,f,t,t,t,z,f,t,z,f,t,z,f,t,t,f,f,t,f,t,z,t,f,f,f,t,f,z,f,z,z,z,t,z,f,z,f,t,t,f,z,f,f,f,t,f,f,t,t,f,t,z,z,z,f,z,f,f,f,z,z,z,z,f,z,z,t,t,t,f,t,t,z,z,f,f,z,z,t,t,z,z,z,t,z,f,f,t,z,t,z,f,t,f,t,z,z,f,z,z,z,t,f,f,f,f,z,t,t,t,f,t,t,f,t,z,z,f,z,t,z,t,t,t,z,f,t,z,z,t,t,t,t,t,f,z,t,t,t,z,t,f,z,f,t,z,t,f,z,z,f,f,t,t,z,t,z,t,t,t,t,f,f,f,z,z,t,f,z,t,z,z,f,t,f,f,f,t,f,t,f,f,z,t,f,z,t,z,z,f,z,f,z,z,t,f,z,f,z,z,z,f,z,z,z,t,f,t,f,z,z,z,z,z,z,t,t,z,z,f,z,t,z,t,t,z,f,t,z,f,f,z,t,t,t,f,f,t,z,t,f,f,t,t,z,z,t,f,z,f,f,f,f,t,z,t,z,f,t,t,t,z,t,f,f,f,z,t,t,t,f,f,f,z,z,t,z,z,t,t,t,z,t,z,z,f,f,f,t,z,z,z,t,f,f,t,t,f,t,z,f,t,f,f,z,f,z,f,u])))))))))))))))))))))
theorem leg434 : Path 610520627085253224950759827423890287313044479667363526407439528138292842361837519212962041582532993971499915075547869577437425920901331438594413009269213746734313796311704120244968343216100660 cp433 cp434 :=
  verified cp433 cp434 610520627085253224950759827423890287313044479667363526407439528138292842361837519212962041582532993971499915075547869577437425920901331438594413009269213746734313796311704120244968343216100660 (by decide +kernel)
def cp435 := entry (gaps 322 (t::(gaps 214 (z::(gaps 48 (f::(gaps 25 (f::(gaps 3 (t::(gaps 22 (t::(gaps 2 (f::(gaps 7 (f::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [t,z,d,z,z,z,t,z,f,t,t,f,z,z,z,f,z,z,f,f,t,z,f,t,z,z,f,t,f,t,f,f,z,z,f,f,t,t,f,t,f,f,z,t,z,f,z,z,t,z,z,f,t,z,f,t,z,t,z,f,z,f,t,t,f,f,t,z,t,t,t,f,f,z,f,f,t,z,t,f,z,t,f,t,f,t,t,f,f,z,t,z,t,t,f,f,f,t,f,z,z,t,z,t,f,t,t,z,f,f,f,z,t,f,z,f,t,t,f,z,f,z,z,t,z,f,t,t,f,f,z,f,t,z,t,t,z,f,f,t,z,z,f,f,f,t,f,t,f,f,z,z,f,t,f,z,f,z,t,t,z,z,z,f,f,z,t,z,f,z,t,t,z,z,t,t,f,z,t,t,f,t,f,z,f,t,f,z,z,f,z,z,z,z,t,z,z,t,z,f,f,z,f,f,t,f,z,z,z,t,t,t,f,t,t,t,t,z,f,f,f,z,f,f,z,t,t,z,z,t,f,t,t,t,z,z,z,z,f,z,t,t,z,f,z,t,f,f,z,f,z,f,f,t,t,f,t,f,t,t,z,z,f,t,f,z,z,z,t,t,f,f,t,f,z,t,z,f,t,f,t,f,f,t,t,t,f,t,z,f,z,f,t,z,t,z,t,t,f,z,f,t,z,f,f,z,f,t,t,f,z,t,z,t,z,f,t,z,f,t,t,z,t,z,t,t,t,z,t,f,f,f,f,z,t,t,f,t,t,t,t,t,t,z,t,z,t,z,z,f,f,f,f,t,f,f,z,t,z,t,z,f,f,t,z,z,f,t,f,t,t,z,t,f,t,f,t,z,f,f,t,z,t,f,z,t,t,f,f,t,z,f,f,z,t,z,f,z,t,f,f,f,z,u])))))))))))))))))))))
theorem leg435 : Path 2442082507868890239521468555304366185381640374738201391577183360412222943557383387534447208337983812443585189986012931555673017854031415604451071482028127749992630749457211450289519359726992070 cp434 cp435 :=
  verified cp434 cp435 2442082507868890239521468555304366185381640374738201391577183360412222943557383387534447208337983812443585189986012931555673017854031415604451071482028127749992630749457211450289519359726992070 (by decide +kernel)
def cp436 := entry (gaps 323 (f::(gaps 215 (f::(gaps 48 (t::(gaps 25 (t::(gaps 3 (t::(gaps 22 (t::(gaps 2 (f::(gaps 7 (z::(gaps 3 (z::(gaps 3 (f::f::(gaps 2 [t,z,d,z,z,z,t,t,f,z,f,z,f,t,z,t,z,z,f,z,z,f,f,z,t,t,z,z,z,z,t,z,t,t,t,z,f,f,f,f,f,t,f,f,z,f,t,f,z,z,t,z,z,f,z,z,t,f,f,t,t,z,z,f,t,z,t,t,t,t,t,t,z,z,t,t,t,f,f,z,t,t,z,z,f,z,z,t,z,z,t,z,t,t,z,z,t,t,f,f,z,z,f,t,t,z,z,z,f,t,f,t,t,f,z,z,t,f,f,f,t,f,f,t,z,z,f,z,z,z,z,t,t,f,f,f,t,z,f,f,t,z,z,f,f,f,z,t,t,z,t,f,t,t,t,z,f,t,t,t,z,z,f,z,t,f,t,f,t,f,f,z,f,f,z,z,z,z,t,t,t,z,f,t,f,t,z,f,z,t,f,f,z,t,z,z,t,f,z,z,f,f,f,f,f,f,z,t,f,z,z,f,t,f,t,t,z,t,t,f,z,t,f,f,z,t,f,f,t,f,t,f,t,f,f,z,f,f,f,f,f,z,t,t,z,t,f,t,f,t,f,t,f,z,t,f,z,z,t,f,t,z,z,z,z,t,t,t,t,z,z,f,t,f,f,f,f,z,t,z,f,z,f,t,z,f,t,z,t,t,t,z,f,z,t,t,z,f,z,f,t,f,t,z,z,t,t,t,f,f,f,f,t,z,t,z,z,f,f,t,t,z,t,f,t,t,t,t,t,z,f,z,f,t,z,f,t,f,f,f,z,t,z,z,z,f,t,t,z,t,z,t,z,f,z,f,t,z,z,t,f,z,t,z,t,z,t,z,t,f,t,z,z,f,f,t,z,f,t,t,z,f,f,t,f,f,t,t,f,t,f,f,t,f,t,t,f,f,t,z,z,z,t,t,f,u])))))))))))))))))))))
theorem leg436 : Path 9768330031003438297804303466826269777656023955021552852256158689507943348339566860820387875359706417895455082476570310936218214545286732601636067314194657937037352488138830594036390935724829322 cp435 cp436 :=
  verified cp435 cp436 9768330031003438297804303466826269777656023955021552852256158689507943348339566860820387875359706417895455082476570310936218214545286732601636067314194657937037352488138830594036390935724829322 (by decide +kernel)
def cp437 := entry (gaps 324 (t::(gaps 216 (f::(gaps 48 (t::(gaps 24 (z::(gaps 3 (z::(gaps 23 (t::z::d::t::(gaps 8 (t::(gaps 3 (f::(gaps 3 (z::z::(gaps 2 [z,z,d,f,z,t,z,z,z,f,t,z,f,t,t,f,z,f,f,t,t,z,f,f,z,f,z,z,t,z,f,f,t,z,t,t,f,z,f,f,f,t,z,z,f,z,t,t,t,f,f,z,z,t,z,f,f,f,t,t,z,z,t,f,f,f,z,z,t,t,z,t,t,z,f,f,z,t,z,t,t,z,t,t,t,f,t,f,t,f,z,z,t,z,f,f,f,f,f,z,t,z,f,t,t,t,f,t,f,f,f,f,z,z,t,f,z,z,z,z,t,t,f,f,f,z,z,f,f,z,f,f,t,z,t,f,z,z,t,t,f,z,f,f,f,t,f,t,z,t,f,f,t,f,z,t,t,z,z,f,z,f,z,t,z,t,f,t,z,f,f,f,t,f,z,t,f,z,z,f,t,z,z,z,z,f,t,f,f,f,t,z,f,t,f,f,t,z,f,z,f,t,f,f,z,z,z,f,t,z,t,t,z,f,f,t,f,f,t,z,z,z,f,t,z,t,z,f,t,z,z,t,f,z,f,f,t,z,z,z,t,z,f,t,t,t,f,z,f,t,f,t,z,t,t,z,f,t,t,t,t,t,t,t,f,f,z,t,z,z,z,t,f,f,t,f,f,z,f,t,f,z,t,f,f,z,f,t,f,t,z,z,z,t,f,f,f,f,z,z,f,t,z,t,f,t,t,f,f,z,t,f,z,f,t,f,z,t,f,t,t,z,t,t,z,z,z,t,t,z,z,t,t,z,f,f,f,f,t,f,t,f,z,z,z,t,t,f,z,f,f,t,z,t,z,t,z,f,f,f,t,z,t,t,f,t,z,z,f,f,f,z,f,f,t,f,t,t,z,t,z,z,f,t,z,t,f,z,z,z,z,z,f,f,f,t,f,z,f,z,f,z,t,f,f,f,u])))))))))))))))))))
theorem leg437 : Path 39054544634372137892016894900626350024034242111166250282073797482683718517617668131903503259435843250531212919521689674758839230282157463689822134358760386968444766047015555422425009499079140250 cp436 cp437 :=
  verified cp436 cp437 39054544634372137892016894900626350024034242111166250282073797482683718517617668131903503259435843250531212919521689674758839230282157463689822134358760386968444766047015555422425009499079140250 (by decide +kernel)
def cp438 := entry (gaps 325 (f::(gaps 217 (z::(gaps 48 (t::(gaps 24 (z::(gaps 3 (z::(gaps 23 (z::z::d::z::(gaps 8 (f::(gaps 3 (z::(gaps 3 (t::z::(gaps 2 [z,z,d,t,f,t,t,z,t,f,t,t,f,f,f,t,z,z,z,t,z,t,t,f,z,f,t,t,z,z,t,t,t,z,z,t,t,t,t,t,f,f,t,t,f,f,f,z,t,t,f,z,f,f,f,f,t,t,f,f,f,z,z,f,f,t,z,z,t,t,z,z,f,z,t,t,f,t,f,f,z,f,t,z,z,t,f,t,f,f,z,t,t,t,f,f,t,f,t,t,z,f,t,t,t,t,t,t,z,f,f,t,z,t,z,z,f,z,f,z,z,z,t,z,t,t,t,f,t,t,z,z,z,f,z,z,f,f,z,t,z,t,t,f,t,z,f,f,f,t,z,t,t,t,t,t,f,z,z,f,f,z,f,z,f,z,t,z,z,t,f,z,z,f,t,z,t,f,z,z,t,t,z,z,z,f,t,f,z,z,f,f,t,f,t,t,f,t,f,f,z,f,t,t,t,z,f,t,f,f,f,z,f,t,t,z,t,f,f,t,f,z,f,t,f,t,t,t,f,t,t,t,z,f,t,f,f,f,f,z,f,f,z,f,f,t,t,f,f,f,f,t,t,t,f,z,f,t,t,f,f,t,f,t,z,z,f,t,z,z,t,t,f,z,z,z,t,z,z,z,f,f,z,t,f,z,t,t,t,f,f,z,f,t,t,t,z,t,z,t,f,f,t,f,f,f,z,f,z,t,f,t,f,t,t,t,f,z,z,z,z,f,t,z,z,t,z,f,f,z,t,t,t,z,z,t,z,z,z,z,t,z,z,z,z,z,f,f,t,t,z,z,f,z,t,z,z,z,z,t,t,f,t,f,z,f,f,f,t,t,t,f,f,t,z,t,z,z,f,z,z,t,t,f,t,f,f,z,t,f,f,t,z,t,t,z,f,t,f,f,f,f,t,z,z,z,f,u])))))))))))))))))))
theorem leg438 : Path 156199403047846936268867260635826671009547114735745040001344352655386819194730073216235964795740067913920917876462326711910006743062425017329893375327636865689856091638910831964251700274864445796 cp437 cp438 :=
  verified cp437 cp438 156199403047846936268867260635826671009547114735745040001344352655386819194730073216235964795740067913920917876462326711910006743062425017329893375327636865689856091638910831964251700274864445796 (by decide +kernel)
def cp439 := entry (gaps 326 (t::(gaps 217 (t::(gaps 49 (f::(gaps 24 (t::(gaps 3 (z::(gaps 23 (z::z::d::t::(gaps 8 (z::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [z,z,d,z,t,t,f,t,t,t,f,f,z,z,t,z,f,f,f,f,z,f,z,t,t,z,f,t,t,t,f,t,f,f,f,f,t,f,t,z,f,f,f,z,t,f,f,z,t,t,f,t,z,z,z,f,f,t,t,f,t,t,t,f,t,z,t,z,t,z,z,z,z,f,t,t,t,f,z,f,f,f,z,z,z,z,f,z,f,z,t,t,f,z,f,f,f,f,f,z,z,z,t,t,f,f,z,f,t,z,f,f,t,t,t,z,t,z,t,t,t,t,z,z,t,z,f,t,t,z,f,f,z,f,t,f,t,f,t,z,z,t,f,z,z,z,t,t,z,t,t,t,t,z,t,f,t,t,t,f,f,z,z,t,t,f,t,f,f,z,f,t,z,z,z,t,f,z,f,z,f,z,t,f,f,z,t,f,z,t,z,f,t,f,z,t,f,z,z,z,f,f,f,z,z,f,z,t,t,f,f,z,t,z,t,z,f,t,z,z,t,t,f,t,t,z,t,z,z,f,f,z,f,f,f,z,f,f,z,t,z,f,z,t,f,z,z,f,z,f,z,t,f,t,f,t,z,t,t,z,t,z,z,f,t,z,z,z,f,z,f,t,t,t,t,f,z,f,t,t,z,f,t,z,t,z,z,f,f,t,f,f,t,z,f,t,f,t,f,f,f,f,z,z,f,z,z,f,f,t,t,t,z,t,f,f,f,z,z,t,z,f,t,f,z,z,z,f,t,f,z,t,z,f,t,f,z,f,t,f,t,f,f,t,t,z,z,t,z,z,t,z,t,f,f,z,f,f,z,f,z,z,f,f,f,f,z,z,t,t,t,f,z,f,z,f,t,f,f,f,z,z,z,z,f,z,f,z,f,t,f,z,z,z,t,z,t,z,f,z,z,z,f,z,f,z,f,z,u])))))))))))))))))))
theorem leg439 : Path 624797612191387745075469042543249097941618306029280185112479030053753744655806028332040169511629626259807053005085460354017606453296547128993424974935936748765863901325541360449788480688752762988 cp438 cp439 :=
  verified cp438 cp439 624797612191387745075469042543249097941618306029280185112479030053753744655806028332040169511629626259807053005085460354017606453296547128993424974935936748765863901325541360449788480688752762988 (by decide +kernel)
def cp440 := entry (gaps 327 (f::(gaps 218 (t::(gaps 49 (t::(gaps 24 (t::(gaps 3 (t::(gaps 23 (z::z::d::z::(gaps 8 (t::(gaps 3 (t::(gaps 3 (t::t::(gaps 2 [t,z,d,z,t,f,t,t,t,f,t,f,f,f,z,t,z,t,f,z,t,t,z,t,f,z,f,t,t,f,z,z,t,t,f,t,t,t,t,f,t,z,f,z,f,f,t,t,f,z,t,f,z,f,t,z,f,t,t,t,f,f,t,f,t,z,f,f,z,f,f,t,t,z,f,f,z,f,z,z,t,t,z,f,f,t,f,t,t,z,f,t,z,z,t,f,t,t,f,z,t,z,t,t,z,z,f,t,t,t,z,z,z,z,t,f,z,z,t,f,t,t,f,z,t,z,t,t,z,t,f,t,f,f,f,f,t,z,f,z,z,t,z,f,t,z,t,f,z,f,z,t,t,f,f,f,z,t,t,f,f,z,t,z,z,f,f,t,t,z,z,z,z,t,f,f,f,z,f,t,f,f,t,z,z,z,t,t,f,t,f,t,z,f,t,z,z,f,t,z,t,f,z,z,t,f,t,z,z,z,t,z,z,z,z,z,z,t,z,z,z,t,f,z,f,z,z,f,t,z,f,t,f,f,z,f,t,z,t,t,f,z,z,z,z,t,f,z,f,t,f,z,z,f,f,f,t,f,t,t,f,t,t,z,t,t,t,t,f,z,z,f,z,z,t,z,f,z,t,f,z,f,f,f,f,f,f,z,f,f,t,t,f,z,f,z,t,z,z,t,z,f,f,t,f,f,f,z,t,z,f,f,z,f,z,t,t,t,t,z,z,t,t,t,f,f,z,z,z,f,z,z,f,t,f,z,z,t,t,t,f,z,f,z,t,f,z,t,t,f,z,t,z,f,t,t,f,z,t,z,z,t,z,t,f,t,t,z,z,t,t,f,t,f,f,t,t,f,z,z,t,f,f,f,z,z,t,t,t,f,t,f,z,z,t,t,t,t,f,f,z,z,f,f,f,f,f,f,t,f,u])))))))))))))))))))
theorem leg440 : Path 2499190448765550980301876170172938805669903071203420765557017739647221446500109848795256988375186568984627124118696980604516220832047470776828002191780445193346101131762997180953730700186453752342 cp439 cp440 :=
  verified cp439 cp440 2499190448765550980301876170172938805669903071203420765557017739647221446500109848795256988375186568984627124118696980604516220832047470776828002191780445193346101131762997180953730700186453752342 (by decide +kernel)
def cp441 := entry (gaps 328 (t::(gaps 218 (z::(gaps 50 (z::(gaps 24 (f::(gaps 3 (z::(gaps 22 (t::z::d::t::(gaps 9 (z::(gaps 3 (f::(gaps 3 (z::z::(gaps 2 [z,z,d,t,t,f,f,f,t,f,z,z,t,t,z,f,t,z,f,t,z,z,z,f,z,f,z,f,t,t,f,f,f,f,f,f,t,z,f,t,z,z,t,f,z,f,z,z,t,f,z,z,t,z,z,f,z,z,f,t,f,f,t,f,z,z,t,f,z,f,z,f,z,z,z,z,t,t,t,z,f,f,t,f,z,t,t,z,f,t,t,f,z,t,t,z,z,f,t,f,t,z,z,t,t,z,f,z,z,t,z,z,f,t,z,z,t,t,z,f,z,t,t,z,z,t,z,z,z,z,t,f,f,z,f,z,f,f,z,t,f,t,z,t,z,t,t,z,t,f,f,t,f,f,z,f,z,z,t,t,f,t,t,t,f,z,f,z,t,f,t,z,z,z,f,z,t,z,z,f,t,t,f,t,t,f,z,z,t,z,f,t,t,t,z,t,t,f,z,t,z,t,f,z,t,z,t,f,t,f,z,f,f,z,z,z,f,z,z,z,f,t,z,f,z,f,z,t,f,t,z,f,f,t,t,z,f,f,z,t,z,f,t,z,t,f,f,f,f,f,f,z,z,f,t,t,t,t,f,f,z,f,f,z,t,f,f,t,t,f,t,f,t,z,f,f,z,z,f,z,t,z,z,f,f,f,z,f,z,z,t,f,t,t,z,f,z,t,t,z,z,z,t,t,f,z,f,f,t,t,z,f,f,t,z,f,f,z,t,t,f,t,z,f,f,f,t,t,t,z,t,z,t,z,t,f,f,t,z,f,t,f,t,z,t,f,f,t,f,t,z,t,z,t,t,t,f,z,z,t,t,z,t,t,t,z,z,f,t,t,f,f,f,f,z,t,f,t,t,z,t,f,f,f,f,t,t,t,z,z,z,f,t,z,t,f,t,t,f,z,t,z,f,t,t,t,t,t,z,f,f,u])))))))))))))))))))
theorem leg441 : Path 9990753642808545063306413425901894973314599073346389686221569751060003504103974757256556081810675684924085086206904607254574358368195680614757758827598743423211857766591021185565322899266187533628 cp440 cp441 :=
  verified cp440 cp441 9990753642808545063306413425901894973314599073346389686221569751060003504103974757256556081810675684924085086206904607254574358368195680614757758827598743423211857766591021185565322899266187533628 (by decide +kernel)
def cp442 := entry (gaps 329 (f::(gaps 219 (f::(gaps 50 (f::(gaps 24 (t::(gaps 3 (t::(gaps 22 (z::z::d::z::(gaps 9 (t::(gaps 3 (t::(gaps 3 (t::t::(gaps 2 [f,z,d,z,t,t,t,f,z,f,t,f,f,z,z,z,f,f,t,z,z,z,t,t,z,t,t,f,z,t,f,t,f,f,z,z,f,z,t,t,t,f,f,z,t,f,t,t,z,f,t,t,z,t,z,t,z,f,t,f,z,f,z,t,z,t,f,f,f,z,t,t,z,f,t,t,t,z,f,z,t,t,f,z,z,t,t,t,f,z,f,t,t,t,t,t,z,t,t,t,z,z,z,t,f,f,f,t,f,z,f,z,t,z,t,z,t,z,f,t,t,t,f,t,z,f,f,t,f,z,t,t,t,f,t,z,z,z,t,z,t,z,t,z,z,z,z,f,t,t,f,t,t,f,z,z,z,t,t,t,z,z,t,z,f,f,t,t,t,z,f,f,z,z,t,z,f,t,f,z,f,f,t,f,t,z,z,f,t,f,t,t,f,f,f,f,f,f,t,t,z,z,z,t,z,f,f,t,t,t,z,z,z,t,z,z,t,t,z,t,f,z,z,f,z,f,f,z,t,z,t,t,t,t,t,t,t,z,t,t,f,z,t,z,t,z,f,t,t,z,z,z,z,f,z,t,f,f,t,t,z,f,f,f,f,z,t,z,z,f,z,t,t,z,f,f,z,t,t,z,t,f,f,t,z,f,t,z,z,f,z,z,t,t,t,f,t,f,z,t,f,f,f,z,t,t,t,f,z,t,t,z,t,f,t,z,t,t,f,z,t,f,t,z,t,z,f,f,t,z,f,z,f,z,f,z,f,f,t,z,f,z,t,t,t,f,t,z,f,t,f,t,z,z,f,z,t,z,f,f,z,t,t,f,f,z,t,f,f,t,f,z,z,z,t,z,z,t,t,z,z,t,f,f,t,t,t,z,t,t,f,z,z,z,z,f,f,t,f,t,t,t,f,z,t,t,t,t,z,t,t,z,u])))))))))))))))))))
theorem leg442 : Path 39957006418980521395324562448817719643893383081918265368879777796711131734519434391101752455552626986178870108556267234508698394519365399512423882574992880268996935539979794155990352534379004601914 cp441 cp442 :=
  verified cp441 cp442 39957006418980521395324562448817719643893383081918265368879777796711131734519434391101752455552626986178870108556267234508698394519365399512423882574992880268996935539979794155990352534379004601914 (by decide +kernel)
def cp443 := entry (gaps 330 (t::(gaps 220 (f::(gaps 49 (z::(gaps 24 (z::(gaps 3 (t::(gaps 23 (z::z::d::t::(gaps 9 (f::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [f,z,d,t,f,t,z,f,t,z,f,f,f,f,f,f,z,z,z,z,f,z,t,z,f,f,z,t,z,z,z,f,f,f,t,f,t,f,z,f,z,f,z,z,z,z,f,z,t,f,t,f,z,z,z,f,z,z,t,f,f,t,t,z,f,f,t,z,t,z,t,f,t,z,t,t,z,f,z,f,f,f,t,z,z,z,t,z,z,t,f,z,f,f,f,z,f,t,f,z,t,t,t,z,t,z,z,t,z,t,z,z,z,z,z,f,f,z,f,f,z,t,f,t,t,t,t,f,t,f,t,t,t,f,t,t,f,f,t,t,z,t,z,z,f,z,t,z,t,t,z,t,f,t,f,f,f,z,z,t,f,t,t,z,t,z,z,f,t,z,f,f,t,z,t,f,t,f,f,z,z,t,f,f,t,f,f,z,f,z,t,t,z,t,f,t,t,z,f,t,t,t,t,f,z,f,z,t,z,f,t,t,z,t,t,z,z,z,f,t,f,t,z,z,z,f,t,t,z,t,f,t,t,f,z,t,z,t,z,t,z,f,f,z,t,t,t,t,f,f,f,f,t,z,f,t,t,f,f,f,t,f,f,t,f,f,f,t,f,z,z,z,z,f,f,f,z,f,z,z,z,z,f,t,f,z,f,t,t,f,t,t,t,f,f,f,t,z,f,f,f,f,t,z,z,t,z,f,t,t,z,t,t,f,z,t,t,t,z,f,z,f,z,t,t,z,t,f,z,z,z,t,t,f,t,z,t,t,t,f,t,z,z,f,t,t,z,z,t,f,t,z,f,f,z,t,t,z,t,f,z,f,f,f,t,f,z,f,f,f,f,t,z,z,t,z,z,z,t,z,f,z,t,f,z,f,z,t,f,z,z,t,z,z,z,f,t,z,f,f,t,t,f,t,t,f,t,t,z,z,t,z,z,u])))))))))))))))))))
theorem leg443 : Path 159828025647559472755931124288500679089893250092293836308633596342566561646775803616452447619263973705358980834592138402119013286988940948089875484411099255204009165863362702279635264978334492587802 cp442 cp443 :=
  verified cp442 cp443 159828025647559472755931124288500679089893250092293836308633596342566561646775803616452447619263973705358980834592138402119013286988940948089875484411099255204009165863362702279635264978334492587802 (by decide +kernel)
def cp444 := entry (gaps 331 (f::(gaps 221 (z::(gaps 49 (f::(gaps 24 (f::(gaps 3 (z::(gaps 23 (t::z::d::z::(gaps 9 (f::(gaps 3 (z::(gaps 3 (t::t::(gaps 2 [z,z,d,f,t,t,f,f,f,t,t,z,t,t,f,t,f,z,t,t,t,t,f,f,f,t,t,z,t,t,t,z,t,z,t,f,z,f,f,t,f,z,z,z,t,t,f,f,f,f,z,f,f,t,z,z,f,t,z,f,f,z,t,t,z,t,f,z,f,f,f,f,t,f,f,z,t,f,f,z,f,z,f,z,z,t,t,t,t,z,z,z,z,z,f,t,f,t,f,f,z,t,t,z,t,t,f,z,z,t,t,f,f,f,f,t,z,t,t,f,f,f,z,t,f,t,z,f,t,z,f,f,f,f,t,z,z,z,z,t,t,f,z,t,f,t,z,f,f,z,z,f,z,t,z,z,t,f,z,t,t,f,z,t,t,f,f,z,t,t,f,z,f,f,t,t,z,z,f,f,z,f,f,f,f,f,z,t,z,z,f,f,f,z,f,z,t,f,f,f,t,z,f,f,f,z,f,f,f,z,t,z,f,z,t,z,t,f,f,t,f,f,z,z,t,z,z,z,t,t,t,f,t,z,z,t,z,f,z,z,t,z,f,t,f,f,z,t,f,f,z,f,z,z,t,z,f,z,f,t,t,z,t,z,z,z,t,z,t,f,t,z,f,f,f,f,z,z,z,z,z,t,f,f,t,z,t,t,z,t,t,f,z,t,t,t,f,t,z,f,z,f,z,t,f,t,z,f,z,t,t,f,f,t,f,f,f,z,z,f,t,f,z,f,f,f,z,z,t,z,f,t,t,f,t,t,z,t,f,z,t,t,f,z,z,z,z,f,t,f,t,t,t,t,z,z,t,f,z,z,f,z,t,t,t,z,z,t,z,z,z,f,z,f,t,z,z,f,t,t,f,t,z,t,f,z,t,z,t,z,t,f,t,z,z,f,z,z,t,t,z,t,f,f,t,f,f,t,z,f,t,t,z,t,f,u])))))))))))))))))))
theorem leg444 : Path 639312102561875278198357371647232516873892718133796120067648870525988281295801280517855228274109339932265013167728758269498980805592273451615120432773356089680514362577742531470543662000638333025154 cp443 cp444 :=
  verified cp443 cp444 639312102561875278198357371647232516873892718133796120067648870525988281295801280517855228274109339932265013167728758269498980805592273451615120432773356089680514362577742531470543662000638333025154 (by decide +kernel)
def cp445 := entry (gaps 332 (t::(gaps 221 (t::(gaps 50 (z::(gaps 24 (t::(gaps 3 (t::(gaps 23 (t::z::d::f::(gaps 9 (t::(gaps 3 (z::(gaps 3 (f::f::(gaps 2 [t,z,d,f,f,f,z,f,f,f,z,f,t,f,z,t,f,z,f,f,f,z,z,z,f,z,t,z,f,f,z,t,f,t,t,f,f,f,t,f,f,z,t,f,f,f,t,f,t,t,f,t,t,z,f,z,z,z,z,t,t,f,t,f,f,t,t,t,t,f,t,z,z,z,t,z,t,f,z,z,t,z,f,z,z,f,z,f,t,z,f,f,t,z,f,t,t,f,z,t,z,z,f,z,z,z,z,t,t,z,z,t,z,f,t,f,f,z,z,z,f,f,z,t,f,t,f,t,z,f,z,z,f,z,t,f,f,t,t,z,t,t,f,t,z,t,t,z,z,t,t,f,z,z,t,z,z,z,z,t,z,z,f,t,t,z,t,z,f,z,z,z,f,t,t,t,f,z,z,z,f,f,z,f,f,z,f,f,f,z,z,z,f,f,t,t,z,z,f,f,t,z,t,t,f,f,f,z,f,z,f,f,t,f,t,t,z,t,z,z,t,z,t,t,z,t,z,f,z,f,f,t,f,t,f,f,z,z,t,z,f,f,z,f,z,z,z,t,z,f,t,t,z,z,t,t,z,z,t,t,z,z,t,t,t,t,z,t,z,z,z,f,z,z,t,f,z,t,f,t,t,z,f,f,t,f,z,f,t,z,z,f,z,z,f,t,t,z,t,z,t,t,z,f,f,f,f,f,f,t,z,z,z,t,z,t,t,t,t,t,z,f,f,z,t,z,t,t,f,t,t,z,z,t,t,f,f,z,z,f,z,f,t,f,z,f,t,z,z,t,t,f,z,z,z,t,t,f,t,t,t,t,f,f,f,z,t,t,z,f,z,f,f,f,z,f,z,t,z,t,f,t,f,f,z,f,z,f,f,f,f,z,f,z,f,f,f,z,t,f,z,z,f,z,f,f,z,f,z,t,z,t,z,z,f,f,u])))))))))))))))))))
theorem leg445 : Path 2557248410247501112793429486588871099332683035951555705980267540402532548289136115189727534872995944162741551300904945791747460851745457312051731961129306867480395081196599167913614955317875647414272 cp444 cp445 :=
  verified cp444 cp445 2557248410247501112793429486588871099332683035951555705980267540402532548289136115189727534872995944162741551300904945791747460851745457312051731961129306867480395081196599167913614955317875647414272 (by decide +kernel)
def cp446 := entry (gaps 333 (f::(gaps 222 (t::(gaps 50 (f::(gaps 24 (z::(gaps 3 (z::(gaps 23 (t::z::d::f::(gaps 9 (f::(gaps 3 (f::(gaps 3 (f::f::(gaps 2 [z,z,d,t,t,f,t,z,f,t,z,z,f,z,t,f,z,z,z,t,t,z,z,f,f,z,t,z,z,t,z,t,f,t,t,t,z,f,f,f,z,f,t,z,t,f,f,z,z,f,f,t,f,z,z,f,t,z,f,f,t,t,f,z,t,f,z,f,z,t,z,f,z,f,z,t,z,f,z,z,t,t,f,f,f,z,f,t,t,t,z,f,z,t,z,t,z,t,t,z,t,t,t,t,f,z,f,t,f,t,t,t,t,f,t,z,t,t,z,t,f,f,t,f,f,f,t,z,f,t,t,f,f,t,t,z,z,t,f,z,f,z,z,t,f,t,f,z,z,z,t,t,f,f,f,f,f,f,z,z,z,z,z,f,t,t,z,z,z,t,t,z,t,z,f,t,f,f,z,t,t,t,f,z,f,z,t,f,z,t,t,z,z,t,f,f,f,z,f,z,f,f,f,z,f,z,f,t,z,z,z,f,f,f,f,t,f,f,z,z,z,z,z,f,t,t,t,t,t,z,f,f,f,z,t,t,t,f,t,t,z,f,z,t,z,z,f,f,t,t,z,z,z,f,t,f,t,t,t,z,t,z,f,f,f,t,t,t,z,z,t,f,t,z,f,t,z,f,t,z,t,t,t,z,t,t,t,z,t,z,t,z,t,z,z,z,z,z,t,f,z,z,z,f,z,z,f,t,t,z,t,t,t,t,f,f,f,z,t,f,f,t,f,z,t,z,z,f,f,f,z,f,t,t,t,z,f,t,t,t,f,z,f,z,t,t,t,t,z,z,z,f,z,f,t,t,f,t,f,f,f,f,f,z,t,f,z,t,f,t,f,f,t,t,f,t,z,z,z,z,f,t,t,f,f,z,t,t,z,f,f,f,f,f,f,t,t,f,t,z,t,z,f,f,f,t,f,f,f,t,t,t,t,z,f,t,z,u])))))))))))))))))))
theorem leg446 : Path 10228993640990004451173717946355425429167844307222594049630742219908709616262475453877216761268542278485390061782992620339648283934729870546291408739211950078294569899028161849083524010147851071721098 cp445 cp446 :=
  verified cp445 cp446 10228993640990004451173717946355425429167844307222594049630742219908709616262475453877216761268542278485390061782992620339648283934729870546291408739211950078294569899028161849083524010147851071721098 (by decide +kernel)
def cp447 := entry (gaps 334 (t::(gaps 222 (z::(gaps 50 (z::(gaps 25 (t::(gaps 3 (f::(gaps 23 (t::z::d::t::(gaps 9 (t::(gaps 3 (f::(gaps 3 (t::t::(gaps 2 [t,z,d,f,t,t,t,t,t,z,z,z,z,z,t,f,f,f,z,z,z,f,z,z,t,f,f,t,z,z,t,f,t,z,z,z,f,z,z,t,t,f,z,z,f,t,f,z,z,f,z,z,f,z,z,z,z,f,z,z,f,z,z,z,t,f,f,t,z,t,f,f,t,z,z,t,f,f,f,t,t,f,t,f,z,t,t,z,z,f,f,f,t,t,z,t,f,z,t,t,t,f,z,z,f,t,f,t,z,f,t,f,f,z,f,z,f,t,z,f,f,t,t,z,f,z,f,f,z,t,z,z,t,t,z,f,z,t,z,t,z,f,z,z,z,z,t,z,t,f,z,t,z,f,t,f,t,t,t,f,t,t,t,t,t,t,t,f,z,f,f,t,t,z,t,f,f,f,z,f,f,z,z,t,f,f,t,z,f,z,t,t,f,f,f,t,f,f,f,f,z,f,t,t,f,t,z,z,f,t,f,t,t,t,t,z,t,f,t,t,z,z,z,z,t,f,t,z,f,z,f,z,z,f,z,f,z,z,t,t,t,z,z,z,t,z,t,f,z,z,f,t,t,z,z,f,z,f,z,z,t,t,z,t,f,z,f,t,f,z,f,f,t,z,f,t,f,z,t,t,t,z,z,t,f,z,z,z,t,z,f,t,z,z,z,z,f,t,z,t,t,f,t,t,f,z,t,t,f,z,t,z,t,z,f,t,t,t,f,t,z,f,z,f,t,z,f,z,t,t,t,f,f,t,z,z,z,f,f,f,t,f,t,z,t,t,f,t,z,t,f,z,t,f,t,t,f,t,f,t,f,f,t,f,f,z,z,z,t,f,f,z,f,t,f,t,t,f,z,z,f,f,z,z,z,f,z,z,t,z,f,t,t,t,t,z,t,f,f,z,z,z,t,t,t,z,f,z,z,f,t,t,t,z,t,z,z,z,u])))))))))))))))))))
theorem leg447 : Path 40915974563960017627648874179832197074838872352065136894335972770346166116749303693654133399002557187111969310605579516212098706825519985133032308640673708234825411458170858789836427064880940883433062 cp446 cp447 :=
  verified cp446 cp447 40915974563960017627648874179832197074838872352065136894335972770346166116749303693654133399002557187111969310605579516212098706825519985133032308640673708234825411458170858789836427064880940883433062 (by decide +kernel)
def cp448 := entry (gaps 335 (f::(gaps 223 (f::(gaps 50 (f::(gaps 25 (f::(gaps 3 (t::(gaps 23 (t::z::d::t::(gaps 9 (f::(gaps 3 (z::(gaps 3 (z::z::(gaps 2 [f,z,d,t,f,z,t,z,z,f,f,f,z,z,f,f,f,z,f,t,z,t,z,z,f,z,t,t,f,t,z,f,t,z,f,z,t,f,f,z,t,z,t,t,z,z,z,f,f,t,t,t,t,f,f,z,z,t,f,t,t,z,z,z,f,z,f,z,t,z,t,f,f,f,f,t,f,z,z,t,z,t,z,f,t,f,f,f,f,t,f,f,t,z,f,z,t,t,z,f,t,z,f,t,z,f,z,f,t,z,f,z,t,t,t,t,f,f,t,t,z,f,f,t,t,z,z,t,t,z,z,z,f,z,t,z,t,z,f,z,z,t,z,f,f,f,f,t,z,f,t,f,t,t,t,f,t,z,t,f,f,f,z,z,z,z,f,z,f,t,f,z,f,f,f,f,f,t,z,t,t,t,f,f,f,f,z,t,z,t,z,f,z,f,f,f,z,t,f,f,t,t,f,t,z,z,f,f,t,t,t,t,t,t,t,z,f,t,f,f,f,f,z,t,z,z,f,f,z,f,z,t,z,z,t,z,t,f,t,f,f,t,t,z,f,t,z,z,t,f,f,f,f,z,f,f,z,z,t,t,z,f,t,t,t,f,z,z,t,f,z,z,t,z,f,t,t,z,f,f,t,t,f,z,t,z,f,t,z,z,z,z,f,f,t,t,f,t,f,f,t,t,z,f,t,t,z,f,f,t,f,f,t,z,f,t,f,z,f,z,f,t,z,z,z,f,t,z,t,f,z,t,f,f,f,z,f,f,f,f,f,z,t,t,t,t,z,f,z,f,t,f,z,f,z,z,t,t,f,z,z,t,z,f,t,f,f,z,z,f,z,t,f,z,f,t,f,t,t,z,f,z,z,t,t,t,f,f,z,f,z,z,t,t,t,z,z,f,z,t,z,z,t,f,t,z,t,f,z,f,z,t,t,z,z,z,f,z,t,f,u])))))))))))))))))))
theorem leg448 : Path 163663898255840070333549499113739283657522984531435308273156894972095992118696616652761799949938616491221255737693458858245930892036483700323158500857965937493034811975844209842605770953697470323108480 cp447 cp448 :=
  verified cp447 cp448 163663898255840070333549499113739283657522984531435308273156894972095992118696616652761799949938616491221255737693458858245930892036483700323158500857965937493034811975844209842605770953697470323108480 (by decide +kernel)
def cp449 := entry (gaps 336 (t::(gaps 224 (f::(gaps 49 (z::(gaps 26 (f::(gaps 2 (f::(gaps 24 (f::z::(gaps 10 (t::(gaps 3 (f::(gaps 3 (z::z::(gaps 2 [t,z,d,z,z,t,z,f,f,f,f,z,f,z,t,f,t,z,z,f,z,f,f,z,z,f,f,t,z,f,z,t,t,f,t,z,z,f,f,t,t,t,t,t,f,f,z,f,t,t,f,f,f,t,z,t,t,f,t,f,t,t,f,t,f,t,z,t,z,z,f,f,f,f,t,f,z,z,t,f,f,f,z,f,f,z,t,f,f,t,z,f,f,f,z,t,f,t,f,t,f,z,f,z,t,t,f,f,z,t,f,z,f,t,t,f,f,z,z,t,z,t,t,z,z,z,t,t,f,z,z,z,f,f,t,t,t,f,t,t,f,f,f,f,t,f,t,t,f,t,t,z,z,z,t,t,f,t,f,f,t,f,f,z,f,f,t,f,t,f,t,z,z,t,t,t,t,t,t,f,t,f,f,f,t,z,t,f,z,t,t,z,z,z,z,z,t,t,t,z,t,t,f,t,t,f,f,z,z,z,f,f,z,z,z,f,z,t,f,t,z,z,t,f,f,z,f,z,z,f,z,z,z,z,z,t,z,t,f,f,t,t,z,f,f,z,f,z,t,f,z,f,t,f,f,t,z,t,t,z,t,f,t,f,f,f,f,z,z,z,f,f,z,z,f,t,z,t,z,t,z,f,t,z,f,f,t,t,f,f,f,t,f,t,t,f,t,z,z,t,f,z,z,f,f,t,f,f,t,z,z,t,z,f,f,t,z,z,f,z,t,z,t,t,t,f,z,t,t,z,z,z,t,z,f,f,t,t,f,f,z,f,z,f,t,z,z,t,f,t,f,z,z,t,z,f,t,t,f,f,t,z,t,f,t,z,f,t,f,f,f,t,z,t,f,f,z,t,t,z,t,t,f,z,f,f,t,f,z,z,z,z,t,f,t,z,f,f,f,t,t,z,t,z,f,z,z,f,t,f,f,t,f,z,f,z,f,f,t,z,f,u])))))))))))))))))))
theorem leg449 : Path 654576842927896302002009987698421368299293673537632997229266805565690699339214060419779865620335876999340913104291384584010734686312516457852122020038340314042307976063813566313714086736472832051394492 cp448 cp449 :=
  verified cp448 cp449 654576842927896302002009987698421368299293673537632997229266805565690699339214060419779865620335876999340913104291384584010734686312516457852122020038340314042307976063813566313714086736472832051394492 (by decide +kernel)
def cp450 := entry (gaps 337 (f::(gaps 225 (z::(gaps 49 (t::(gaps 26 (z::(gaps 2 (f::(gaps 24 (f::t::(gaps 10 (f::(gaps 3 (t::(gaps 3 (z::f::(gaps 2 [z,z,d,t,z,z,t,t,f,z,t,f,f,t,t,f,t,z,f,t,f,t,f,z,z,z,z,t,f,f,z,f,f,z,t,f,z,z,t,t,z,t,z,z,f,z,f,z,t,t,z,z,t,t,z,f,t,f,z,f,f,f,t,f,f,t,f,z,z,f,t,z,t,t,z,f,f,f,f,t,f,t,z,z,f,t,f,f,f,f,f,f,z,z,f,z,z,f,z,z,z,t,z,z,z,f,t,z,t,t,t,f,z,z,z,f,f,t,t,z,z,t,z,z,f,f,z,t,t,f,f,t,f,t,z,z,t,z,t,t,f,f,f,f,t,f,t,f,f,z,t,z,t,f,f,f,t,z,z,f,t,t,t,z,f,z,z,f,f,t,z,t,t,z,t,t,t,z,f,z,t,f,z,f,f,z,f,f,f,f,t,z,f,f,t,f,z,f,t,f,f,z,z,f,z,t,t,f,z,t,z,f,t,z,z,f,t,z,f,z,f,f,t,t,f,f,f,t,f,z,z,f,z,t,z,f,z,f,f,z,z,f,t,t,f,f,t,z,t,f,t,t,t,z,z,f,t,f,t,t,f,z,z,f,t,t,f,f,f,t,t,t,t,z,z,t,f,f,f,t,t,z,f,f,z,f,f,f,z,f,f,z,t,f,f,f,t,t,t,z,f,z,z,z,z,f,t,t,z,z,z,f,t,t,f,t,t,f,z,z,z,z,t,z,t,t,t,f,f,z,t,z,z,z,z,t,f,t,z,t,t,z,t,z,z,f,z,t,z,t,t,f,f,t,f,t,z,z,t,t,t,f,t,z,z,z,z,f,t,z,z,f,z,z,f,f,f,z,t,z,z,z,z,f,f,f,f,t,z,t,f,t,f,z,f,z,t,t,t,z,t,z,z,z,t,f,z,f,z,f,z,f,f,t,f,f,f,t,z,z,t,z,u])))))))))))))))))))
theorem leg450 : Path 2618228621616121228675851942037149706866376429562423753053706447940069528221283835487852128301924917710238171075336534901296582196548276885100094752763123268324198964377383245581152001337825204781620852 cp449 cp450 :=
  verified cp449 cp450 2618228621616121228675851942037149706866376429562423753053706447940069528221283835487852128301924917710238171075336534901296582196548276885100094752763123268324198964377383245581152001337825204781620852 (by decide +kernel)
def cp451 := entry (gaps 338 (t::(gaps 225 (t::(gaps 50 (t::(gaps 26 (f::(gaps 2 (f::(gaps 24 (t::t::(gaps 10 (z::(gaps 3 (f::(gaps 3 (f::f::(gaps 2 [z,z,d,t,z,f,z,f,f,z,f,f,f,t,z,t,z,t,z,f,t,f,z,t,t,t,z,f,z,t,z,f,t,z,f,t,f,t,f,f,f,f,t,f,z,z,t,t,f,t,t,z,t,t,t,f,z,t,f,t,t,z,f,f,f,z,f,z,f,t,f,t,f,t,t,f,z,t,z,t,f,t,f,z,z,t,t,z,z,t,f,f,z,t,z,z,f,t,z,z,f,f,z,f,f,t,f,f,f,z,f,z,f,z,z,z,z,t,t,z,t,t,f,t,t,z,t,t,t,f,f,t,z,f,z,t,t,f,z,t,z,t,z,z,z,f,z,z,z,t,f,t,z,f,t,t,z,t,t,f,f,t,z,f,t,f,f,z,f,t,t,t,f,z,f,z,f,z,f,t,f,t,f,t,t,t,t,z,f,t,f,f,f,f,z,t,f,z,t,f,f,z,z,z,z,t,t,f,f,f,z,z,f,z,f,f,f,f,t,z,t,t,z,f,z,z,z,t,t,f,t,f,f,f,z,f,t,t,t,f,t,t,f,t,z,z,t,t,t,f,f,z,t,z,f,f,t,t,f,f,z,t,t,z,t,f,z,z,f,z,f,z,f,f,z,f,t,f,f,z,t,t,t,z,z,z,z,t,z,t,z,f,z,f,t,t,f,f,f,t,t,t,t,f,z,f,f,f,z,f,t,t,t,t,z,z,t,t,f,t,z,z,f,f,t,t,t,z,z,t,z,z,t,z,f,f,f,f,t,f,t,t,z,t,z,t,z,t,t,z,z,f,f,f,z,t,z,t,t,z,f,z,f,z,z,z,f,f,f,z,f,f,f,z,f,z,t,t,t,t,z,f,f,t,f,f,z,t,f,f,t,z,f,t,f,f,t,f,t,z,z,z,f,z,t,z,t,f,f,f,f,f,t,z,f,z,z,f,z,f,t,t,t,f,u])))))))))))))))))))
theorem leg451 : Path 10472914486464484914703407768148538444066708573588059147341529979458023442145608678904554493906895735882262291814689221320256485967444922049879078813778390106032512966323861075561350551173101480139802214 cp450 cp451 :=
  verified cp450 cp451 10472914486464484914703407768148538444066708573588059147341529979458023442145608678904554493906895735882262291814689221320256485967444922049879078813778390106032512966323861075561350551173101480139802214 (by decide +kernel)
def cp452 := entry (gaps 339 (f::(gaps 226 (t::(gaps 50 (t::(gaps 26 (t::(gaps 2 (z::(gaps 24 (t::z::(gaps 10 (f::(gaps 3 (z::(gaps 3 (t::t::(gaps 2 [f,z,d,t,f,z,f,f,z,z,z,f,t,z,t,f,z,f,t,z,f,t,t,f,z,f,z,z,t,f,z,f,t,t,t,t,z,z,f,z,f,z,t,t,f,f,f,f,z,f,z,f,z,z,z,t,t,t,f,z,t,z,z,f,f,z,t,f,t,t,f,t,t,f,z,f,t,f,f,f,z,z,t,t,t,t,f,z,z,z,z,t,t,z,t,z,t,z,t,t,z,f,f,z,f,t,f,t,f,f,z,z,f,z,z,z,t,f,t,t,z,t,f,f,t,t,t,t,f,t,t,z,z,z,t,f,t,t,t,f,t,f,f,t,t,z,z,f,f,f,f,f,z,t,z,f,z,z,f,t,z,z,f,f,f,t,f,f,f,z,t,z,t,f,t,z,z,z,f,t,t,z,t,t,z,f,f,f,z,f,t,z,t,t,t,z,z,t,f,t,f,f,t,f,f,t,z,t,f,z,t,z,t,f,f,t,z,f,f,t,z,t,z,f,z,z,z,z,z,f,z,t,z,t,t,z,f,z,z,t,z,f,z,t,t,z,z,f,t,t,z,z,t,t,f,t,t,z,t,t,z,t,z,z,t,z,f,z,t,z,z,t,t,t,z,z,t,t,f,f,t,z,z,t,t,f,z,f,f,z,f,f,t,f,t,f,t,t,f,t,t,z,t,z,z,t,z,t,f,f,t,z,t,z,z,z,t,t,z,z,f,f,z,f,z,z,z,z,f,t,z,f,z,z,z,t,z,z,z,z,t,f,f,t,t,z,t,t,f,f,t,z,z,z,f,z,z,f,t,t,z,z,f,f,t,t,f,t,z,t,f,t,t,f,f,t,f,t,t,t,z,z,f,t,z,t,t,z,t,f,t,t,f,z,f,z,f,f,f,z,f,z,f,f,t,t,t,z,z,z,z,z,f,z,t,f,z,f,f,f,z,t,t,f,f,u])))))))))))))))))))
theorem leg452 : Path 41891657945857939658813631072594093392868037149690600724492824105529839097842908052571363956326779003284043414956908737086484489436747999671298043483733099130265914900584049671470175939782489415022548728 cp451 cp452 :=
  verified cp451 cp452 41891657945857939658813631072594093392868037149690600724492824105529839097842908052571363956326779003284043414956908737086484489436747999671298043483733099130265914900584049671470175939782489415022548728 (by decide +kernel)
def cp453 := entry (gaps 340 (t::(gaps 226 (z::(gaps 51 (z::(gaps 25 (z::(gaps 3 (t::(gaps 24 (t::f::(gaps 10 (f::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [f,z,d,z,z,t,t,z,t,z,z,f,f,t,z,z,t,f,f,t,z,t,t,z,f,f,f,f,z,z,f,f,z,f,f,f,z,t,t,z,t,f,f,t,t,f,t,t,f,z,z,z,z,f,t,z,z,t,t,f,t,z,f,t,f,z,f,f,t,t,t,f,f,t,z,z,t,z,t,t,t,t,z,t,t,f,t,f,f,f,f,z,t,z,f,f,z,z,f,t,z,z,f,f,t,f,f,t,t,t,f,z,t,t,f,f,z,f,f,f,z,t,t,t,f,z,t,t,z,z,z,z,t,t,f,t,t,f,z,f,z,z,t,z,f,z,z,t,t,t,z,t,f,f,f,z,z,t,t,z,z,t,t,f,t,f,z,f,f,f,z,t,t,t,z,f,t,f,t,f,f,z,t,t,f,f,t,f,z,t,t,f,t,f,f,f,z,t,z,f,t,t,z,z,t,f,z,z,t,f,z,z,z,f,z,f,f,z,z,z,f,z,z,f,z,z,z,f,f,z,z,z,z,t,t,t,t,t,z,t,f,z,z,z,f,z,t,z,z,z,f,t,f,f,f,f,f,t,z,f,t,t,f,z,f,t,z,f,z,t,t,t,t,t,t,t,z,z,z,z,f,t,f,z,z,z,z,f,f,t,t,f,f,f,z,f,t,f,z,z,z,t,t,f,f,t,z,t,z,z,z,t,t,z,z,t,f,t,t,t,f,t,z,z,f,f,z,t,z,z,f,t,t,z,f,f,z,f,t,f,t,t,z,z,t,f,t,f,f,f,t,t,f,z,z,t,z,t,z,f,t,t,z,t,t,f,t,f,f,z,f,f,t,f,z,t,z,t,t,t,z,t,t,f,t,f,t,f,f,t,t,f,f,t,f,f,f,t,t,f,f,f,f,t,z,t,t,z,f,z,z,z,f,f,t,z,t,f,t,t,f,t,f,f,z,f,u])))))))))))))))))))
theorem leg453 : Path 167566631779376255864034795207139293521437068041564223972541765540964259009544952090614021549562095387739577748103170312850239767881341229791696804428062255219919484916404623887685708901926206979389211638 cp452 cp453 :=
  verified cp452 cp453 167566631779376255864034795207139293521437068041564223972541765540964259009544952090614021549562095387739577748103170312850239767881341229791696804428062255219919484916404623887685708901926206979389211638 (by decide +kernel)
def cp454 := entry (gaps 341 (f::(gaps 227 (f::(gaps 51 (t::(gaps 25 (z::(gaps 3 (t::(gaps 24 (f::z::(gaps 10 (z::(gaps 3 (z::(gaps 3 (t::t::(gaps 2 [z,z,d,f,f,z,z,z,z,f,f,f,t,f,f,f,f,t,f,z,z,f,f,t,z,f,t,f,z,z,z,z,f,t,z,f,t,t,z,f,t,f,f,z,f,z,f,f,z,f,t,z,z,z,f,f,t,z,t,f,f,z,f,z,t,z,f,t,t,f,f,t,z,f,z,f,t,z,t,t,t,f,t,z,z,z,z,t,t,f,z,f,t,f,t,f,z,z,f,t,z,z,f,t,z,z,z,t,f,z,z,z,t,z,t,t,t,f,f,f,z,f,f,f,t,t,f,f,f,f,t,f,f,t,t,f,t,z,t,t,t,t,f,f,t,f,t,f,t,z,z,t,z,f,t,z,f,f,f,f,z,f,f,t,z,f,z,z,t,f,f,z,z,f,t,z,z,t,t,f,z,t,z,f,f,f,f,t,t,z,t,t,t,f,f,t,f,z,f,z,z,z,f,t,z,t,f,t,t,z,f,t,t,f,f,f,z,z,f,t,f,f,z,z,z,z,z,t,z,f,t,z,z,f,t,f,z,f,f,z,z,f,t,z,z,f,z,t,z,f,f,f,z,z,z,z,t,t,z,f,t,f,z,t,z,z,t,f,t,f,z,z,f,z,t,f,t,t,f,t,z,t,f,z,t,f,z,z,f,f,z,f,f,z,f,f,f,z,f,t,z,z,f,z,f,f,f,t,t,z,t,z,f,f,z,f,z,t,f,f,t,f,t,t,z,z,t,f,t,z,t,z,z,f,z,t,t,f,t,t,f,f,f,z,t,f,z,f,z,f,t,f,t,t,t,t,t,z,z,f,t,z,z,z,f,f,t,f,f,t,f,t,z,f,t,z,t,z,t,t,z,f,z,z,f,z,t,t,f,t,z,f,z,f,f,z,z,f,t,f,z,z,z,f,z,z,t,z,t,f,z,z,f,t,z,z,z,f,f,t,f,f,f,z,t,f,z,u])))))))))))))))))))
theorem leg454 : Path 670266527113449520684919451745320094035713191609058716964737531282701938656353128242784651922503360904416453641449180080014382286789448088069910743600987946529772287990347674425656213528549427190111958360 cp453 cp454 :=
  verified cp453 cp454 670266527113449520684919451745320094035713191609058716964737531282701938656353128242784651922503360904416453641449180080014382286789448088069910743600987946529772287990347674425656213528549427190111958360 (by decide +kernel)
def cp455 := entry (gaps 342 (t::(gaps 228 (f::(gaps 50 (z::(gaps 26 (f::(gaps 3 (f::(gaps 24 (f::f::(gaps 10 (z::(gaps 3 (t::(gaps 3 (z::f::(gaps 2 [f,z,d,t,t,t,t,t,t,z,t,f,f,t,f,z,t,z,f,z,f,z,f,f,z,f,z,z,f,t,t,t,f,t,z,z,f,z,z,z,f,f,z,t,t,z,f,z,t,f,t,z,f,t,z,t,t,f,f,t,f,f,f,z,f,z,f,z,f,t,t,f,z,z,t,z,f,z,z,f,t,t,f,t,z,f,z,t,f,t,t,t,t,f,t,z,t,t,t,t,t,t,f,t,t,f,t,f,f,t,t,t,z,t,f,f,f,t,t,z,t,z,t,t,f,t,t,f,t,z,t,z,z,f,f,f,t,f,f,z,z,f,f,z,t,z,z,f,f,f,f,z,f,f,z,z,f,t,z,z,f,t,f,t,f,z,z,f,f,z,z,t,t,f,z,t,f,t,f,z,z,f,t,f,f,f,t,f,f,t,f,t,t,t,t,z,z,z,f,t,z,z,t,t,f,f,f,z,t,t,z,z,f,f,z,z,z,t,f,t,f,z,t,t,f,t,t,t,z,f,t,z,f,z,f,z,z,z,z,t,t,t,f,z,z,f,t,f,t,t,t,z,f,z,z,z,f,z,f,f,t,z,f,t,f,z,f,z,t,z,f,f,t,f,f,t,t,z,z,f,z,t,f,z,f,t,t,t,t,t,t,z,z,t,z,t,z,f,z,t,z,t,z,z,t,t,z,z,t,z,t,f,f,z,f,z,f,z,z,t,f,f,z,f,z,t,t,t,z,z,f,z,t,f,t,f,t,f,z,f,t,t,z,f,t,f,f,f,f,t,f,z,t,t,f,z,z,t,f,z,t,f,z,z,z,t,f,f,f,f,f,f,z,t,z,f,t,z,z,t,z,z,z,t,z,z,z,z,z,z,t,f,f,f,t,f,z,f,z,f,t,z,z,f,f,z,t,t,t,z,t,z,f,z,z,f,z,f,t,z,f,z,z,t,t,z,t,t,f,u])))))))))))))))))))
theorem leg455 : Path 2681066108453798079838956182211309661166115041051019537802932244850910744725514926212667966103279061858632861638244878966643797633692541438044367257445381301131957062083412000735265711804570130904604805900 cp454 cp455 :=
  verified cp454 cp455 2681066108453798079838956182211309661166115041051019537802932244850910744725514926212667966103279061858632861638244878966643797633692541438044367257445381301131957062083412000735265711804570130904604805900 (by decide +kernel)
def cp456 := entry (gaps 343 (f::(gaps 229 (z::(gaps 50 (z::(gaps 26 (z::(gaps 3 (f::(gaps 24 (f::z::(gaps 10 (t::(gaps 3 (z::(gaps 3 (f::z::(gaps 2 [t,z,d,f,t,t,f,f,f,t,f,z,z,z,z,f,f,z,t,t,f,f,t,z,t,z,z,t,f,f,f,z,z,f,t,f,z,t,t,t,f,f,f,z,z,z,f,t,f,f,t,z,f,z,f,z,z,f,f,t,f,f,z,f,z,f,z,t,z,f,z,z,f,t,z,t,t,f,t,f,z,t,f,z,f,z,t,f,z,f,t,z,t,z,f,z,t,f,t,t,f,z,t,t,f,t,z,z,t,z,f,f,f,f,t,t,f,z,z,z,t,z,z,t,f,z,t,t,t,f,f,z,t,f,f,t,f,z,z,f,t,t,z,t,f,f,z,z,t,t,t,z,t,z,f,f,t,t,t,t,t,z,t,t,z,t,t,z,z,t,f,t,z,z,f,f,z,t,z,z,f,z,t,f,t,f,t,f,z,t,f,t,z,z,t,f,t,t,t,z,z,f,t,z,t,t,z,t,z,f,f,z,f,t,t,z,f,z,f,z,t,t,t,z,z,f,t,z,t,f,t,z,t,z,t,z,f,f,z,t,z,f,z,z,z,f,f,z,f,z,z,t,f,f,z,z,z,z,t,f,t,t,z,z,z,t,z,f,z,t,z,z,t,f,t,t,z,t,t,z,f,f,f,z,z,t,t,f,f,z,f,z,t,t,f,t,z,f,z,f,z,f,t,t,t,f,f,z,t,t,f,t,t,t,z,z,f,t,t,z,f,z,f,z,f,z,t,f,z,f,t,f,z,f,t,z,t,f,f,z,f,f,f,f,z,t,t,t,t,f,t,f,z,t,z,z,f,z,f,f,f,t,f,z,t,f,f,z,f,z,z,z,t,t,t,t,t,z,f,t,t,f,f,z,t,t,z,f,f,f,z,z,z,z,f,f,t,f,f,f,z,z,f,f,t,f,t,f,t,z,z,z,t,f,z,f,f,f,z,z,t,f,z,t,f,z,z,t,f,f,u])))))))))))))))))))
theorem leg456 : Path 10724264433815192316455103104075267929687722438818862821155711099123745969002162118092201222826381865590917447868504120949104634203655607744214462828321382726979291439439601599349696455297867269064313656750 cp455 cp456 :=
  verified cp455 cp456 10724264433815192316455103104075267929687722438818862821155711099123745969002162118092201222826381865590917447868504120949104634203655607744214462828321382726979291439439601599349696455297867269064313656750 (by decide +kernel)
def cp457 := entry (gaps 344 (t::(gaps 229 (t::(gaps 51 (t::(gaps 26 (t::(gaps 3 (t::(gaps 24 (f::z::(gaps 10 (f::(gaps 3 (z::(gaps 3 (t::f::(gaps 2 [t,z,d,t,z,f,f,f,z,t,t,t,t,t,z,t,t,t,z,f,f,z,f,t,f,t,z,t,t,t,f,f,z,f,f,t,z,z,z,f,f,z,t,z,t,f,z,z,f,f,t,f,t,t,z,t,f,t,f,t,t,z,z,z,z,t,f,f,f,f,z,t,f,t,t,f,t,f,z,f,z,f,f,f,t,z,f,f,t,f,t,t,z,z,f,t,t,z,t,f,z,t,z,z,z,f,f,f,f,z,f,f,t,f,f,z,t,z,t,f,f,t,f,z,t,f,f,z,f,t,f,t,f,z,t,z,t,f,f,t,f,f,z,f,f,f,z,t,z,z,z,z,t,f,z,t,f,z,f,t,z,z,z,f,z,f,z,z,f,z,z,f,t,t,z,z,z,f,z,t,z,t,z,z,z,z,z,f,f,z,z,z,z,f,z,z,t,z,t,f,f,f,z,f,t,f,t,f,z,t,f,f,f,f,f,z,z,z,t,z,z,t,t,t,t,z,z,f,f,z,z,f,z,t,z,t,t,z,t,t,f,z,z,f,t,z,z,f,f,t,z,z,z,z,t,z,t,f,t,t,t,f,t,z,t,f,f,f,t,f,f,f,z,f,z,f,t,f,z,z,t,f,z,z,t,z,t,z,t,t,t,z,z,t,z,f,f,f,z,z,t,t,t,z,z,t,f,f,t,f,z,z,t,z,z,z,f,f,f,t,t,f,z,z,f,t,t,t,f,f,f,f,z,t,f,t,z,f,t,z,t,f,z,t,f,z,f,t,t,t,t,z,z,z,t,f,f,t,f,f,f,t,z,t,f,z,f,t,t,f,z,z,t,f,t,z,t,f,t,z,t,t,f,z,t,z,f,z,f,f,z,z,z,z,f,t,z,f,z,z,t,z,f,t,z,f,f,f,f,z,f,z,t,z,t,f,t,t,f,z,t,z,t,t,z,t,z,t,z,z,f,u])))))))))))))))))))
theorem leg457 : Path 42897057735260769265820412416301009886150521479141936158992589484697475093171373169408826375541504237739179262948372027811370884249354706180239108994764593112242218616326780478484934043486519900497254938050 cp456 cp457 :=
  verified cp456 cp457 42897057735260769265820412416301009886150521479141936158992589484697475093171373169408826375541504237739179262948372027811370884249354706180239108994764593112242218616326780478484934043486519900497254938050 (by decide +kernel)
def cp458 := entry (gaps 345 (f::(gaps 230 (t::(gaps 51 (z::(gaps 26 (t::(gaps 3 (f::(gaps 24 (z::f::(gaps 10 (f::(gaps 3 (f::(gaps 3 (t::t::(gaps 2 [f,z,d,z,t,f,f,f,f,t,t,z,z,t,f,z,f,t,t,t,t,z,z,z,t,z,f,z,t,z,z,z,t,f,t,z,t,t,f,t,t,f,z,f,z,t,z,f,z,f,f,t,t,z,z,f,f,z,t,t,t,f,f,z,t,f,f,t,t,f,t,f,f,t,z,t,t,f,z,t,f,t,f,f,t,z,f,t,t,t,f,f,f,t,t,t,f,z,z,t,z,z,t,z,z,z,z,t,f,t,t,t,z,z,t,t,t,t,f,t,t,z,f,f,z,f,t,f,f,z,z,z,z,f,t,t,z,f,z,f,f,f,f,t,f,f,z,f,z,f,t,t,z,z,t,t,f,t,f,z,t,t,f,f,f,f,f,t,f,f,f,t,t,f,t,t,t,f,f,f,z,f,f,z,z,t,z,t,f,t,z,f,f,f,f,z,z,t,z,f,z,z,f,f,f,z,f,f,t,f,t,f,z,t,z,z,t,f,t,f,f,t,f,f,f,z,f,t,z,f,t,f,f,f,z,t,t,f,z,t,z,f,t,f,t,t,f,z,t,f,z,t,t,t,f,t,f,t,f,f,f,f,z,z,t,z,t,t,f,z,t,z,z,t,z,z,t,t,z,z,t,t,t,f,z,f,z,t,f,t,z,z,t,t,f,f,z,t,z,t,t,t,f,t,f,t,f,t,z,f,f,t,f,z,z,t,z,z,t,t,t,f,f,t,z,f,t,f,f,z,f,z,z,z,t,z,f,t,t,f,z,z,z,t,z,z,f,z,t,z,f,z,t,z,f,f,z,t,f,t,f,t,t,t,t,f,t,z,z,t,t,z,t,z,f,f,t,f,f,z,z,z,z,f,t,f,t,t,t,z,z,z,z,z,f,z,z,t,f,z,t,t,f,z,z,t,t,t,t,f,f,f,t,t,t,z,f,t,f,t,t,t,t,f,z,z,z,z,z,f,f,z,u])))))))))))))))))))
theorem leg458 : Path 171588230941043077063281649665203977712001717640434229510340103026992391589848217374675326986401993725993902340240149441010036591838231079467424197814693065707243115796043891193841447520385863278748848684282 cp457 cp458 :=
  verified cp457 cp458 171588230941043077063281649665203977712001717640434229510340103026992391589848217374675326986401993725993902340240149441010036591838231079467424197814693065707243115796043891193841447520385863278748848684282 (by decide +kernel)
def cp459 := entry (gaps 346 (t::(gaps 230 (z::(gaps 51 (t::(gaps 27 (z::(gaps 3 (t::(gaps 24 (f::f::(gaps 10 (t::(gaps 3 (f::(gaps 3 (z::f::(gaps 2 [z,z,d,f,t,z,t,f,z,f,z,f,f,f,t,t,z,z,z,z,t,f,z,f,f,t,f,t,t,z,z,z,t,z,f,z,t,f,f,t,f,t,z,f,f,t,f,z,z,z,t,f,f,f,z,z,t,t,f,t,f,z,z,z,f,t,t,t,z,f,z,f,f,t,z,f,t,f,z,t,z,f,t,t,t,f,z,z,z,t,f,z,f,t,f,t,z,f,t,z,z,z,f,z,z,z,f,f,f,z,t,z,z,z,f,z,z,z,z,z,t,z,t,z,t,z,t,z,f,f,f,f,t,t,f,f,f,t,t,f,f,f,f,z,t,t,f,f,z,t,f,t,z,t,f,t,z,z,t,f,f,f,z,z,f,f,z,t,z,z,z,z,f,f,f,f,z,t,t,z,t,z,t,t,f,z,z,z,f,z,t,t,t,z,f,t,t,t,t,t,f,z,z,f,f,z,z,t,f,z,t,f,z,z,z,z,z,t,f,z,f,f,f,t,f,f,f,f,f,f,t,f,z,t,t,f,t,t,t,t,f,z,t,f,z,t,t,f,t,f,t,z,f,t,f,f,z,z,t,t,f,t,z,z,f,t,f,f,t,f,f,z,t,t,f,t,z,z,t,z,t,z,z,z,f,z,t,f,t,f,f,z,z,t,z,z,z,t,f,f,t,z,f,z,t,f,t,z,z,t,f,t,z,z,z,f,t,f,f,z,z,t,t,t,t,t,z,z,z,t,t,f,f,z,z,t,t,z,f,z,z,z,f,f,t,f,z,f,t,z,z,f,z,z,f,z,t,z,f,z,z,z,t,t,f,f,t,z,t,t,f,z,z,z,t,z,z,t,z,t,z,f,f,t,t,t,f,z,f,t,t,t,t,t,z,f,z,t,z,t,t,f,f,t,z,t,f,t,t,f,z,z,f,t,t,z,t,z,f,f,t,t,t,f,t,z,z,z,z,f,t,f,t,f,u])))))))))))))))))))
theorem leg459 : Path 686352923764172307881834230690259164670181495503361234789148084137762678829507775969937237696393788253279167398147473990666182360087321153554528509954496422994495217490075531856121919641462682016793026562618 cp458 cp459 :=
  verified cp458 cp459 686352923764172307881834230690259164670181495503361234789148084137762678829507775969937237696393788253279167398147473990666182360087321153554528509954496422994495217490075531856121919641462682016793026562618 (by decide +kernel)
def cp460 := entry (gaps 347 (f::(gaps 231 (f::(gaps 51 (f::(gaps 27 (z::(gaps 3 (f::(gaps 24 (f::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (f::z::(gaps 2 [f,z,d,f,f,z,f,t,f,z,z,f,t,z,z,t,t,t,z,f,t,z,f,t,z,f,f,t,f,t,f,f,z,t,t,t,t,t,f,f,t,z,f,f,z,z,t,f,f,z,t,t,z,f,z,f,f,f,f,t,f,z,z,f,f,f,t,t,z,z,t,t,t,z,f,z,z,t,t,f,t,z,z,z,t,t,t,t,f,f,z,z,t,t,z,t,z,z,f,t,t,t,f,f,t,z,f,z,t,z,f,f,t,t,z,z,z,t,z,t,f,t,f,z,z,t,t,z,t,t,z,z,f,t,t,z,f,t,z,z,z,t,t,z,t,z,t,z,z,f,t,z,f,t,t,z,z,t,z,t,z,z,t,z,f,z,z,t,t,z,f,t,f,z,z,t,f,z,z,t,t,z,z,z,f,t,z,f,z,f,t,t,z,f,z,f,t,f,t,f,f,t,f,z,f,f,t,z,t,t,f,t,t,t,t,f,t,z,f,f,t,t,t,t,t,t,t,z,f,t,t,f,t,f,t,z,t,z,z,z,f,f,f,f,f,t,t,z,f,t,f,f,f,z,f,z,f,t,t,z,z,f,t,z,z,z,z,z,t,z,t,t,z,t,z,z,t,t,z,t,t,f,f,f,t,t,t,t,t,f,f,f,f,t,f,z,f,f,t,f,f,f,f,z,z,f,t,t,z,t,t,t,t,f,t,t,t,f,t,z,f,t,z,f,t,z,f,z,z,t,t,f,f,t,f,f,t,z,f,z,f,t,f,f,z,t,f,f,z,f,t,z,t,z,z,t,t,z,t,z,t,f,f,f,z,z,t,z,f,t,f,t,z,z,t,z,z,z,z,z,z,z,f,t,f,f,t,z,z,t,z,t,t,t,z,t,f,t,t,t,f,f,z,f,z,z,f,f,t,f,t,z,f,z,t,z,z,z,t,t,z,t,t,f,f,z,f,z,z,f,z,f,f,f,f,u])))))))))))))))))))
theorem leg460 : Path 2745411695056689231156044554790479912502900606955069255904380008580843827788146010350984880536360966361066930897665995332320250964983613105678339806940428446930515441488477258278789050255978711727433859609844 cp459 cp460 :=
  verified cp459 cp460 2745411695056689231156044554790479912502900606955069255904380008580843827788146010350984880536360966361066930897665995332320250964983613105678339806940428446930515441488477258278789050255978711727433859609844 (by decide +kernel)
def cp461 := entry (gaps 348 (t::(gaps 232 (f::(gaps 51 (t::(gaps 26 (z::(gaps 3 (t::(gaps 25 (z::f::(gaps 10 (t::(gaps 3 (z::(gaps 3 (f::t::(gaps 2 [z,z,d,f,t,t,f,t,t,t,t,t,f,t,t,z,f,f,z,z,t,t,z,f,z,t,t,t,t,z,f,t,f,z,t,z,t,z,z,t,t,t,f,f,f,z,z,z,f,z,z,f,z,z,t,f,z,z,f,z,z,z,t,t,t,t,z,z,z,f,z,f,f,f,t,t,t,f,f,t,t,z,f,z,t,z,z,f,t,t,f,f,z,f,f,t,t,t,f,f,z,z,f,f,z,f,z,z,f,t,z,z,t,z,z,f,f,f,t,z,z,f,z,t,t,t,t,z,f,t,t,t,f,f,t,t,t,f,t,z,t,z,f,z,z,f,t,t,f,f,f,t,f,t,f,z,z,z,z,f,t,f,z,t,f,f,z,f,t,f,f,t,f,t,f,t,f,z,z,f,t,f,z,f,z,f,t,f,z,z,z,f,z,t,f,z,t,t,f,z,f,f,t,z,z,t,z,z,t,z,z,f,t,z,z,f,f,f,t,f,f,t,t,f,f,t,t,f,z,z,f,t,f,z,t,t,z,f,f,z,z,f,f,z,t,z,z,z,t,f,f,f,t,f,f,f,z,t,t,t,t,z,t,t,t,t,f,t,t,f,f,t,f,z,t,t,z,z,t,t,f,z,f,f,t,z,z,t,f,t,f,t,z,f,z,t,t,f,t,t,z,f,t,z,f,f,f,f,z,z,f,f,t,t,z,f,t,t,z,t,t,z,t,z,z,f,t,z,z,t,t,f,f,f,t,t,f,z,f,z,t,t,f,t,f,z,z,z,t,t,f,t,z,z,z,z,t,f,z,t,f,t,t,t,z,z,z,z,z,f,f,f,z,f,t,z,z,f,z,z,z,f,t,f,z,t,f,f,t,z,f,t,f,t,z,z,f,f,t,t,f,z,t,f,f,z,f,t,z,f,f,z,t,f,t,t,z,z,t,f,z,z,t,f,z,t,f,f,z,f,f,f,t,t,t,z,u])))))))))))))))))))
theorem leg461 : Path 10981646779739490970330641916297098013587466544123946822438044795847106041614285393857262975001359936249924779392857818115524583866799804644864169167254349787544866339825819936930839009772746429535992172717752 cp460 cp461 :=
  verified cp460 cp461 10981646779739490970330641916297098013587466544123946822438044795847106041614285393857262975001359936249924779392857818115524583866799804644864169167254349787544866339825819936930839009772746429535992172717752 (by decide +kernel)
def cp462 := entry (gaps 349 (f::(gaps 233 (z::(gaps 51 (z::(gaps 26 (f::(gaps 3 (t::(gaps 25 (z::f::(gaps 10 (t::(gaps 3 (f::(gaps 3 (z::z::(gaps 2 [t,z,d,t,t,t,f,t,f,f,f,z,z,f,z,f,z,f,z,t,t,t,t,t,t,f,f,f,f,z,f,t,f,t,t,f,t,z,t,t,f,z,z,f,f,t,z,f,z,f,t,t,t,f,z,t,z,f,f,f,z,f,f,t,f,t,f,f,z,f,f,t,f,f,z,f,f,f,z,f,z,z,z,t,f,f,t,z,f,t,f,t,z,f,f,f,f,t,z,f,t,t,t,f,z,z,z,z,z,f,z,f,z,f,t,t,t,t,f,f,f,f,t,z,z,z,t,z,f,f,t,z,t,z,t,f,f,f,t,f,z,t,t,f,f,z,z,z,t,z,t,t,z,t,f,z,t,z,z,t,z,f,t,z,z,t,t,t,t,t,z,f,f,t,f,t,f,z,z,z,f,z,f,z,t,f,z,f,f,t,f,f,t,t,t,z,t,t,t,f,t,f,z,f,z,z,f,z,f,z,t,z,f,t,t,t,z,z,t,z,f,f,t,z,t,z,t,t,z,z,z,f,f,f,z,f,f,z,z,t,t,t,z,t,f,t,f,t,f,f,z,f,z,f,z,z,f,f,t,f,f,z,t,f,f,t,z,f,z,f,t,f,t,t,f,z,t,t,z,f,f,f,t,z,t,f,f,f,t,f,t,z,f,t,z,t,t,z,z,f,f,z,z,t,t,t,z,t,f,z,z,f,z,z,z,f,z,z,z,t,t,z,t,f,z,t,z,t,z,t,t,f,f,z,t,f,t,t,z,z,z,f,t,z,f,z,z,z,t,t,t,z,f,f,t,z,t,f,t,f,t,t,f,t,t,z,f,z,f,f,t,t,f,f,z,f,z,t,f,z,z,t,f,t,f,f,f,f,t,f,z,z,f,f,z,f,f,t,z,t,f,t,t,z,z,t,f,z,z,t,t,f,t,z,f,t,z,f,t,z,t,z,t,z,t,t,z,z,t,f,t,t,z,t,t,z,z,u])))))))))))))))))))
theorem leg462 : Path 43926587118470697927029031362323570417925730292799457088572703944912154896918842927882375352861355815799942986445192199675278673500089149549964288447142896398705316884884623114264888932650713709898883710525986 cp461 cp462 :=
  verified cp461 cp462 43926587118470697927029031362323570417925730292799457088572703944912154896918842927882375352861355815799942986445192199675278673500089149549964288447142896398705316884884623114264888932650713709898883710525986 (by decide +kernel)
def cp463 := entry (gaps 350 (t::(gaps 233 (t::(gaps 52 (t::(gaps 26 (f::(gaps 3 (z::(gaps 25 (z::z::(gaps 10 (f::(gaps 3 (f::(gaps 3 (t::z::(gaps 2 [z,z,d,z,f,t,f,t,f,t,z,z,z,t,z,f,z,z,f,t,z,t,t,f,t,f,t,t,f,z,z,t,z,z,t,f,z,t,z,t,t,f,f,z,f,z,z,z,f,t,f,t,f,f,z,t,z,f,z,f,f,z,t,z,z,f,f,t,z,z,t,t,f,t,z,t,z,f,z,z,z,z,z,t,t,z,f,t,z,t,z,z,z,z,z,z,z,f,z,t,t,f,z,z,t,t,t,z,f,f,t,z,f,f,z,f,t,f,t,t,f,t,f,z,z,f,f,z,f,f,t,z,t,f,f,f,z,t,t,f,z,f,t,t,t,z,f,t,f,f,z,z,t,t,f,f,z,t,t,f,f,f,t,f,t,t,t,f,t,z,f,z,t,z,f,f,f,t,f,z,z,t,t,f,t,f,t,t,t,z,f,f,f,z,z,z,z,f,f,t,z,t,t,f,t,z,z,z,t,z,f,t,t,z,z,t,t,z,t,f,t,t,z,t,f,t,t,t,f,z,t,f,t,f,t,z,z,z,f,t,z,f,t,z,z,f,t,z,f,f,t,t,z,f,f,z,z,f,f,z,t,f,f,z,t,z,t,f,t,z,t,f,t,t,z,f,f,z,t,f,t,f,f,f,f,t,z,t,t,f,t,t,t,z,t,t,t,t,t,t,t,t,t,z,t,t,f,t,z,t,t,t,z,f,t,t,z,f,t,z,t,z,t,t,f,z,z,t,t,t,t,f,f,t,z,z,t,t,t,t,z,z,f,t,f,t,t,t,f,t,z,z,z,z,z,f,z,t,f,z,z,f,f,f,f,z,z,t,t,t,z,t,f,z,t,t,z,z,f,t,z,z,t,t,z,t,z,f,t,t,z,z,f,t,f,f,t,z,z,z,f,f,t,z,f,t,z,t,z,t,f,f,f,z,t,z,z,t,z,z,z,z,z,z,z,t,z,f,t,z,f,t,z,z,t,z,f,t,f,u])))))))))))))))))))
theorem leg463 : Path 175706348473882791708116125449294218355120144056437108865645434749967970594050001801298483411303063481489778984306991380799472161924211137953020186776211662795408505077092555197147839906233087493139632903542912 cp462 cp463 :=
  verified cp462 cp463 175706348473882791708116125449294218355120144056437108865645434749967970594050001801298483411303063481489778984306991380799472161924211137953020186776211662795408505077092555197147839906233087493139632903542912 (by decide +kernel)
def cp464 := entry (gaps 351 (f::(gaps 234 (t::(gaps 52 (z::(gaps 26 (z::(gaps 3 (z::(gaps 25 (f::t::(gaps 10 (t::(gaps 3 (f::(gaps 3 (f::f::(gaps 2 [z,z,d,f,f,t,f,z,t,z,z,f,f,t,z,t,f,z,f,f,f,t,t,t,f,z,z,t,z,z,z,f,t,f,f,z,z,f,z,z,f,f,t,t,t,t,f,z,z,z,z,z,t,t,z,f,z,t,z,f,f,t,z,f,t,t,f,f,f,t,t,f,z,f,z,f,f,t,t,z,z,f,t,t,t,t,t,f,z,z,f,f,f,f,f,t,z,f,z,z,t,f,f,z,z,f,z,z,t,f,f,z,f,t,z,f,f,z,f,z,t,t,f,z,f,f,t,t,z,t,z,f,f,f,f,f,z,f,z,t,z,t,t,f,z,t,f,f,f,f,z,t,t,t,f,f,z,f,z,f,z,z,f,z,f,f,z,f,t,z,f,t,t,t,f,t,t,t,f,t,t,z,z,t,z,z,t,f,z,f,f,f,z,t,z,f,z,z,f,t,t,t,t,t,t,t,t,t,f,z,t,t,z,z,t,t,f,f,z,f,t,t,z,t,t,z,t,z,z,t,f,f,f,z,t,t,f,f,f,z,t,z,t,z,z,f,f,t,f,z,f,z,z,t,t,f,t,t,t,z,f,z,t,f,f,t,f,z,t,t,f,f,t,t,t,z,f,z,f,z,f,z,f,f,f,t,z,t,z,t,t,f,z,f,t,f,z,t,f,f,z,f,t,t,z,t,t,z,z,z,f,f,z,z,z,f,z,z,z,t,z,z,t,z,f,z,f,f,f,t,z,t,f,f,f,z,z,t,f,f,f,z,t,t,z,t,f,t,f,t,f,z,f,z,t,f,f,z,f,f,t,t,f,t,f,f,f,t,t,t,z,z,f,t,t,t,t,f,f,z,z,t,z,z,z,t,z,z,t,z,t,z,f,z,f,z,f,z,f,z,f,t,z,z,t,z,z,z,z,z,f,z,z,t,t,t,z,t,t,z,z,z,z,z,z,t,t,f,z,z,t,z,z,f,t,t,f,z,f,f,u])))))))))))))))))))
theorem leg464 : Path 702825393895531166832464501797176810103897799110987715973936357970191233382574637294962915645069894144227470228040471763786151435492314558738110974250035957667225895779344011648350210269236810449144415851856096 cp463 cp464 :=
  verified cp463 cp464 702825393895531166832464501797176810103897799110987715973936357970191233382574637294962915645069894144227470228040471763786151435492314558738110974250035957667225895779344011648350210269236810449144415851856096 (by decide +kernel)
def cp465 := entry (gaps 352 (t::(gaps 234 (z::(gaps 53 (t::(gaps 26 (t::(gaps 2 (t::(gaps 26 (f::z::(gaps 10 (f::(gaps 3 (f::(gaps 3 (z::t::(gaps 2 [t,z,d,f,f,z,z,z,z,t,f,t,z,z,f,z,t,f,f,z,z,z,z,z,t,f,z,t,t,f,z,t,t,z,z,t,t,f,f,z,t,t,z,z,z,t,t,f,z,t,t,t,f,z,t,t,t,f,f,f,t,f,f,t,f,f,z,f,t,t,f,z,f,f,f,z,t,t,z,f,z,z,t,f,z,f,f,f,z,z,z,t,f,z,f,f,f,z,t,f,z,z,t,t,z,f,z,t,t,f,f,t,f,z,t,z,z,t,t,t,f,z,f,t,f,z,f,f,f,f,t,z,t,z,z,z,z,f,z,z,f,z,z,t,t,f,z,z,f,t,z,t,z,f,f,z,f,f,z,f,f,f,t,t,z,t,f,t,t,t,t,f,t,z,z,z,f,z,z,t,f,t,z,f,z,z,f,f,t,f,f,z,t,t,f,f,t,z,f,z,f,t,t,z,t,z,t,t,t,z,t,f,t,f,z,t,t,z,z,z,f,t,z,t,z,z,z,f,t,f,t,z,z,f,z,f,t,f,z,t,f,f,f,z,z,f,z,z,f,z,t,t,t,f,f,f,z,f,z,z,f,f,f,z,t,z,z,t,z,f,z,f,t,t,f,t,z,z,z,f,f,z,t,z,f,t,z,t,f,z,z,f,z,t,t,z,z,t,t,f,t,t,t,z,f,z,z,z,f,z,z,f,f,f,t,t,z,f,t,z,z,f,f,f,f,t,f,f,t,z,f,z,t,z,f,f,f,t,t,f,z,f,z,f,z,f,z,f,f,t,t,f,t,f,f,f,z,z,t,f,t,z,f,f,z,z,f,f,z,z,f,f,f,z,t,z,t,t,z,t,z,z,f,t,t,z,z,t,z,f,f,t,f,f,f,f,f,f,f,f,f,z,z,f,t,t,z,z,z,z,f,f,z,t,f,t,z,z,t,z,f,z,z,z,z,t,f,f,t,z,t,t,z,f,z,t,f,t,f,t,z,u])))))))))))))))))))
theorem leg465 : Path 2811301575536764636675623354994745156092173057261770369258602143261528856853366697617294720008636885278784712850933372222889257404517912397279908369289859972220130002994642183307073623220776464907239377731260874 cp464 cp465 :=
  verified cp464 cp465 2811301575536764636675623354994745156092173057261770369258602143261528856853366697617294720008636885278784712850933372222889257404517912397279908369289859972220130002994642183307073623220776464907239377731260874 (by decide +kernel)
def cp466 := entry (gaps 353 (f::(gaps 235 (f::(gaps 53 (f::(gaps 26 (f::(gaps 2 (z::(gaps 26 (t::t::(gaps 10 (z::(gaps 3 (t::(gaps 3 (t::t::(gaps 2 [z,z,d,t,f,z,t,f,z,t,t,f,z,t,z,t,t,t,f,z,t,f,t,t,z,z,t,t,f,f,t,z,t,z,z,t,z,f,t,t,t,z,z,z,t,t,z,z,t,f,z,f,f,t,t,t,f,f,t,z,f,z,t,z,t,z,z,t,f,f,z,z,f,t,z,t,t,t,z,f,f,t,f,z,z,f,z,t,z,z,t,f,t,f,f,z,f,f,t,f,t,f,t,f,z,f,t,z,t,t,t,f,f,f,z,f,z,f,t,f,f,f,t,z,z,f,t,t,z,t,t,z,t,f,t,z,z,f,t,z,t,z,t,t,f,f,z,f,f,t,f,z,f,f,z,z,z,t,t,z,z,t,z,t,f,t,f,f,t,t,f,f,t,t,t,f,t,z,z,t,t,z,f,f,f,t,z,f,t,f,f,t,z,f,t,f,f,f,t,t,f,t,f,z,f,z,f,t,z,z,z,t,z,t,t,z,t,z,f,z,z,f,z,t,f,z,z,t,f,z,z,f,f,z,t,z,f,t,t,t,t,f,f,t,t,z,t,t,z,t,t,t,f,f,z,z,f,z,t,t,t,f,f,f,f,t,t,f,z,f,z,t,f,t,z,z,t,t,f,z,t,z,z,f,z,t,z,t,t,t,f,z,t,t,z,z,t,f,z,z,t,z,t,t,t,f,f,t,z,f,t,t,f,z,z,f,z,z,z,t,f,f,f,f,t,f,f,t,z,z,z,t,z,z,z,t,z,f,f,z,z,f,t,z,f,t,z,f,t,f,z,f,t,f,t,z,t,f,t,t,t,f,f,t,z,z,t,t,t,z,f,t,t,f,t,z,t,t,z,z,z,t,t,f,f,t,f,z,f,z,f,z,f,z,z,z,z,z,z,z,z,t,z,f,z,t,z,f,z,z,f,t,f,t,z,f,z,f,t,t,f,f,z,z,z,t,z,z,f,z,z,t,z,t,f,t,z,f,f,f,z,z,u])))))))))))))))))))
theorem leg466 : Path 11245206302101698516048258767785018540045274089864900982397265284426879350736534938906621937462904849816927072351650168026234522585386832149678787044343351072319758319917885921098926237884649472980660926112042060 cp465 cp466 :=
  verified cp465 cp466 11245206302101698516048258767785018540045274089864900982397265284426879350736534938906621937462904849816927072351650168026234522585386832149678787044343351072319758319917885921098926237884649472980660926112042060 (by decide +kernel)
def cp467 := entry (gaps 354 (t::(gaps 236 (f::(gaps 53 (t::(gaps 26 (f::z::d::t::(gaps 27 (f::z::(gaps 10 (t::(gaps 3 (f::(gaps 3 (t::t::(gaps 2 [t,z,d,f,f,z,f,f,t,t,f,f,z,z,f,t,t,f,t,z,f,z,z,z,t,t,z,t,f,t,f,t,f,z,t,f,f,t,z,z,t,z,z,z,z,z,z,z,t,z,f,t,t,z,f,f,f,f,t,f,z,t,z,f,z,t,t,z,z,f,f,z,t,z,f,f,f,z,z,t,f,t,z,z,z,t,f,z,z,z,f,z,z,f,t,z,f,z,z,f,z,z,f,t,t,z,z,t,z,z,t,z,t,z,z,t,t,z,z,t,t,f,f,f,f,z,t,z,f,t,f,f,f,f,t,f,t,f,t,z,f,t,z,t,f,z,f,f,t,f,f,f,t,z,t,t,z,z,f,z,t,t,f,z,f,f,t,f,f,z,t,t,t,t,z,z,z,z,z,z,f,z,f,f,t,f,f,z,z,f,f,z,z,f,z,z,z,z,f,z,z,z,z,f,z,f,f,f,t,f,t,t,t,f,z,t,f,z,t,z,z,f,f,f,t,f,z,z,t,f,t,f,t,z,z,t,t,f,t,t,f,z,t,f,f,z,f,f,z,f,t,z,f,z,t,z,z,z,z,f,f,f,t,t,f,z,f,f,z,f,z,z,t,f,t,t,z,z,z,t,t,f,f,t,t,z,z,t,z,z,z,t,z,t,t,z,z,z,f,t,t,z,t,z,z,t,f,z,z,t,t,z,f,z,z,z,f,f,t,z,f,z,t,f,z,t,z,z,z,f,f,t,z,f,f,f,z,t,f,z,f,z,f,t,f,f,t,f,z,t,z,f,f,f,z,f,z,t,f,f,f,z,z,f,t,z,z,t,z,f,t,z,t,f,f,f,t,t,z,f,z,z,z,z,z,z,t,z,z,z,z,f,f,f,z,z,z,z,z,z,z,t,t,f,f,t,t,f,f,z,f,z,f,f,z,t,f,f,z,t,f,z,t,z,z,t,t,z,f,f,z,t,t,t,z,f,z,t,t,t,f,z,t,f,u])))))))))))))))))
theorem leg467 : Path 44980825208043913818959157853588381537855048981346846019765219214653190325122708617380817361287588894911168941363936751314771214697051688174274226322145343617214118067882651589969873997597644161114579945878099774 cp466 cp467 :=
  verified cp466 cp467 44980825208043913818959157853588381537855048981346846019765219214653190325122708617380817361287588894911168941363936751314771214697051688174274226322145343617214118067882651589969873997597644161114579945878099774 (by decide +kernel)
def cp468 := entry (gaps 355 (f::(gaps 237 (z::(gaps 53 (f::(gaps 26 (z::z::d::f::(gaps 27 (f::z::(gaps 10 (z::(gaps 3 (f::(gaps 3 (f::t::(gaps 2 [z,z,d,z,z,z,f,t,t,z,t,z,f,f,z,t,z,f,z,f,z,f,t,t,f,f,f,f,f,z,z,t,t,z,z,t,z,z,z,z,f,t,t,z,z,t,z,z,t,f,t,f,z,t,z,t,z,z,f,z,t,f,f,f,z,z,t,f,z,z,f,z,f,z,f,z,f,t,z,t,f,z,f,z,z,f,f,t,f,z,z,f,t,t,t,z,t,z,z,z,t,t,z,t,f,f,f,t,t,f,t,t,f,t,t,z,f,z,t,z,t,z,t,t,t,z,t,t,z,f,f,t,t,z,f,f,t,f,z,z,z,t,z,f,f,z,z,f,z,f,z,z,t,f,t,z,t,f,t,t,z,f,z,z,t,z,t,t,z,f,f,z,z,t,z,z,t,f,t,f,t,f,t,t,t,z,t,t,t,t,t,t,z,z,t,t,z,z,t,z,f,t,z,f,z,t,z,z,f,z,t,f,f,f,z,f,t,f,f,t,z,z,z,t,t,z,t,f,z,z,z,t,f,t,f,f,t,t,f,t,z,f,f,f,t,f,t,f,f,t,z,f,f,f,t,t,t,f,z,z,f,t,t,f,z,t,z,t,t,z,z,f,z,f,z,f,t,t,f,f,f,z,f,t,z,t,f,f,f,f,f,f,z,z,f,z,t,t,t,f,t,f,t,f,f,t,f,f,z,t,z,t,f,t,t,f,z,z,z,t,t,f,f,t,f,z,z,z,z,f,z,f,f,t,z,t,t,t,t,z,t,z,t,t,z,f,z,f,t,z,f,f,z,z,f,t,f,z,f,t,f,z,z,f,t,t,f,t,z,t,z,z,z,f,z,f,z,z,f,t,f,f,f,f,t,f,t,z,t,f,f,z,t,t,f,z,z,z,z,z,z,t,f,f,z,f,t,f,z,t,f,f,f,t,f,t,z,z,t,t,z,t,t,t,z,t,f,z,t,t,f,t,f,t,z,t,f,t,f,t,f,t,t,z,f,u])))))))))))))))))
theorem leg468 : Path 179923300831812775030602754196801833529094148547274626169237034935558434222667403331277599056586325075287789973449664068002055618451257458715909135548879077079340549686288221653408318270251484897082778871680196370 cp467 cp468 :=
  verified cp467 cp468 179923300831812775030602754196801833529094148547274626169237034935558434222667403331277599056586325075287789973449664068002055618451257458715909135548879077079340549686288221653408318270251484897082778871680196370 (by decide +kernel)
def cp469 := entry (gaps 356 (t::(gaps 237 (t::(gaps 54 (f::(gaps 26 (t::z::d::z::(gaps 27 (t::z::(gaps 10 (t::(gaps 3 (f::(gaps 3 (t::z::(gaps 2 [f,z,d,t,f,t,t,z,t,z,z,f,t,f,t,z,z,z,z,z,t,t,f,z,t,z,f,t,z,t,z,f,t,t,f,t,f,f,z,f,f,z,t,f,z,z,z,z,t,z,f,f,z,z,f,t,f,t,t,z,t,f,f,t,z,t,t,f,z,f,t,f,f,f,t,t,t,t,f,t,f,z,t,f,t,t,z,t,t,z,t,z,t,z,f,f,t,f,f,z,z,z,z,t,f,f,t,z,z,z,t,z,z,f,z,t,t,z,z,t,f,f,f,t,f,f,f,f,z,t,z,f,f,t,z,z,f,z,z,t,f,z,t,f,t,t,t,t,t,t,f,z,f,z,t,t,f,t,t,t,t,t,z,f,t,z,t,f,t,t,z,f,f,z,z,t,z,t,t,t,z,t,z,z,f,t,t,z,t,f,t,t,f,f,f,z,f,t,f,f,z,z,t,t,t,t,f,z,z,z,f,t,t,f,t,f,z,t,t,t,t,t,t,z,z,z,z,t,z,z,t,t,z,z,t,t,f,z,t,f,t,z,f,z,z,f,t,z,z,t,z,z,t,t,z,t,f,z,z,z,z,z,f,f,f,t,f,t,t,t,t,f,t,f,z,z,t,z,z,z,z,f,t,f,f,f,f,t,f,z,f,t,t,z,z,f,z,f,f,z,t,t,z,z,f,f,t,t,f,t,f,f,z,t,f,z,t,f,t,z,t,f,t,t,z,z,f,t,t,z,t,f,z,f,f,t,t,t,f,t,z,t,z,f,z,z,f,f,z,f,z,t,t,z,z,f,f,z,t,t,t,z,z,f,t,f,t,f,f,z,z,f,z,f,f,t,z,f,f,z,f,f,f,f,z,z,t,f,f,t,f,f,t,f,f,t,z,z,z,z,z,t,z,z,t,f,z,f,t,t,z,z,z,f,f,f,z,f,t,f,z,z,t,t,z,z,f,t,t,f,f,f,f,f,z,z,f,f,f,f,f,f,t,z,t,z,u])))))))))))))))))
theorem leg469 : Path 719693203327251100122411016787207269280195830423583527920575269567840752321197234537033833794199523884699678162992658206307033560433899283119406829102206065860286049678286176033961960778782096114466997154033420310 cp468 cp469 :=
  verified cp468 cp469 719693203327251100122411016787207269280195830423583527920575269567840752321197234537033833794199523884699678162992658206307033560433899283119406829102206065860286049678286176033961960778782096114466997154033420310 (by decide +kernel)
def cp470 := entry (gaps 357 (f::(gaps 238 (t::(gaps 54 (f::(gaps 26 (t::z::d::f::(gaps 27 (t::z::(gaps 10 (z::(gaps 3 (t::(gaps 3 (t::f::(gaps 2 [z,z,d,f,f,z,t,z,f,t,z,z,t,z,t,t,f,t,z,z,f,t,z,t,t,t,t,z,t,z,f,f,t,t,f,f,t,f,t,t,z,z,f,f,t,z,f,t,f,z,t,t,f,z,t,f,t,f,f,z,f,t,z,z,f,z,t,f,f,f,t,f,t,f,t,f,t,z,f,t,f,z,t,z,t,t,z,f,z,f,z,z,t,z,z,z,z,t,t,f,t,z,z,t,f,t,t,f,t,z,z,z,f,z,t,t,f,f,z,z,f,z,z,f,f,z,t,f,f,t,t,z,f,f,f,t,t,t,z,t,z,t,z,f,t,f,t,t,t,t,z,z,t,f,t,t,z,z,t,z,f,z,t,t,z,t,z,f,z,f,f,t,f,z,f,t,f,z,z,z,f,f,t,t,z,z,f,t,f,f,t,z,t,f,z,t,z,z,t,f,f,z,f,z,z,t,z,z,z,f,t,f,f,t,f,z,t,t,f,z,z,f,t,z,z,z,z,z,f,z,f,t,z,z,z,f,t,z,z,f,z,t,z,t,t,z,f,t,z,z,z,t,f,f,z,z,z,f,f,t,f,t,t,f,f,z,z,f,z,t,f,t,t,f,f,t,z,f,t,t,t,t,z,t,f,f,z,z,z,z,z,z,z,f,z,f,t,z,f,z,z,z,z,z,t,t,f,f,f,f,z,t,f,z,z,f,t,f,z,t,z,f,z,f,z,t,f,t,f,z,f,f,z,t,z,z,z,z,f,z,f,t,z,f,f,f,z,t,f,t,t,f,t,z,z,t,t,t,t,z,f,t,z,f,t,z,t,f,f,t,z,f,f,f,t,f,t,t,t,f,f,z,f,f,f,t,t,f,f,t,t,t,z,f,z,f,z,f,z,z,z,t,t,z,t,z,t,f,z,t,z,f,z,f,t,t,f,f,z,f,t,z,t,f,z,f,f,z,t,f,z,z,z,z,t,z,f,t,t,t,t,t,z,z,z,z,z,u])))))))))))))))))
theorem leg470 : Path 2878772813309004400489644067148829012284602557928819134925928208096970024715316559360058772744652319122345845145310958871658415529670492166096852933767961777328390775709090274240519978958337822368985622043756613830 cp469 cp470 :=
  verified cp469 cp470 2878772813309004400489644067148829012284602557928819134925928208096970024715316559360058772744652319122345845145310958871658415529670492166096852933767961777328390775709090274240519978958337822368985622043756613830 (by decide +kernel)
def cp471 := Y (gaps 357 (f::(gaps 238 (t::(gaps 54 (f::(gaps 26 (t::z::d::f::(gaps 27 (t::z::(gaps 10 (z::(gaps 3 (t::(gaps 3 (t::f::(gaps 2 [z,z,d,f,f,z,t,z,f,t,z,z,t,z,t,t,f,t,z,z,f,t,z,t,t,t,t,z,t,z,f,f,t,t,f,f,t,f,t,t,z,z,f,f,t,z,f,t,f,z,t,t,f,z,t,f,t,f,f,z,f,t,z,z,f,z,t,f,f,f,t,f,t,f,t,f,t,z,f,t,f,z,t,z,t,t,z,f,z,f,z,z,t,z,z,z,z,t,t,f,t,z,z,t,f,t,t,f,t,z,z,z,f,z,t,t,f,f,z,z,f,z,z,f,f,z,t,f,f,t,t,z,f,f,f,t,t,t,z,t,z,t,z,f,t,f,t,t,t,t,z,z,t,f,t,t,z,z,t,z,f,z,t,t,z,t,z,f,z,f,f,t,f,z,f,t,f,z,z,z,f,f,t,t,z,z,f,t,f,f,t,z,t,f,z,t,z,z,t,f,f,z,f,z,z,t,z,z,z,f,t,f,f,t,f,z,t,t,f,z,z,f,t,z,z,z,z,z,f,z,f,t,z,z,z,f,t,z,z,f,z,t,z,t,t,z,f,t,z,z,z,t,f,f,z,z,z,f,f,t,f,t,t,f,f,z,z,f,z,t,f,t,t,f,f,t,z,f,t,t,t,t,z,t,f,f,z,z,z,z,z,z,z,f,z,f,t,z,f,z,z,z,z,z,t,t,f,f,f,f,z,t,f,z,z,f,t,f,z,t,z,f,z,f,z,t,f,t,f,z,f,f,z,t,z,z,z,z,f,z,f,t,z,f,f,f,z,t,f,t,t,f,t,z,z,t,t,t,t,z,f,t,z,f,t,z,t,f,f,t,z,f,f,f,t,f,t,t,t,f,f,z,f,f,f,t,t,f,f,t,t,t,z,f,z,f,z,f,z,z,z,t,t,z,t,z,t,f,z,t,z,f,z,f,t,t,f,f,z,f,t,z,t,f,z,f,f,z,t,f,z,z,z,z,t,z,f,t,t,t,t,t,z,z,z,z,z,u]))))))))))))))))) [f,f,d,f,f,t,d]
theorem leg471 : Path 20 cp470 cp471 :=
  Path.of_run rfl
def cp472 := A (z::d::t::(gaps 358 (t::(gaps 238 (t::(gaps 54 (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u])))))))))))))))))) [t,d]
theorem leg472 : Path 2303018250647203520391715253719063209827682046343055307940742566477576019772253247488047018195721855297876337955730630791072259976015954695063010499031869311632860682502058402964107126273526923070207795965073914908 cp471 cp472 :=
  verified cp471 cp472 2303018250647203520391715253719063209827682046343055307940742566477576019772253247488047018195721855297876337955730630791072259976015954695063010499031869311632860682502058402964107126273526923070207795965073914908 (by decide +kernel)
def cp473 := X (gaps 358 (t::(gaps 238 (t::(gaps 54 (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))))))))))))))) [d,d,d,f,d]
theorem leg473 : Path 8 cp472 cp473 :=
  Path.of_run rfl
def cp474 := X (t::(gaps 238 (t::(gaps 54 (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u])))))))))))))))) (d::d::(pairs 358 [d,f,d]))
theorem leg474 : Path 2148 cp473 cp474 :=
  verified cp473 cp474 2148 (by decide +kernel)
def cp475 := X (gaps 238 (t::(gaps 54 (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))))))))))))) (d::d::d::(pairs 358 [d,f,d]))
theorem leg475 : Path 1 cp474 cp475 :=
  Path.of_run rfl
def cp476 := X (t::(gaps 54 (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u])))))))))))))) (d::d::(pairs 238 (d::(pairs 358 [d,f,d]))))
theorem leg476 : Path 1428 cp475 cp476 :=
  verified cp475 cp476 1428 (by decide +kernel)
def cp477 := X (gaps 54 (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))))))))))) (d::d::d::(pairs 238 (d::(pairs 358 [d,f,d]))))
theorem leg477 : Path 1 cp476 cp477 :=
  Path.of_run rfl
def cp478 := X (t::(gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u])))))))))))) (d::d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))
theorem leg478 : Path 324 cp477 cp478 :=
  verified cp477 cp478 324 (by decide +kernel)
def cp479 := X (gaps 26 (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))))))))) (d::d::d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))
theorem leg479 : Path 1 cp478 cp479 :=
  Path.of_run rfl
def cp480 := X (z::z::d::z::(gaps 27 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u])))))))))) (d::d::(pairs 26 (d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))))
theorem leg480 : Path 156 cp479 cp480 :=
  verified cp479 cp480 156 (by decide +kernel)
def cp481 := X (gaps 26 (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))))))) (d::d::d::f::d::d::f::f::f::d::f::f::(pairs 24 (d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))))
theorem leg481 : Path 60 cp480 cp481 :=
  Path.of_run rfl
def cp482 := X (z::t::(gaps 10 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u])))))))) (d::d::(pairs 26 (d::f::d::d::f::f::f::d::f::f::(pairs 24 (d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))))))
theorem leg482 : Path 156 cp481 cp482 :=
  verified cp481 cp482 156 (by decide +kernel)
def cp483 := X (gaps 9 (z::(gaps 3 (z::(gaps 3 (z::f::(gaps 2 [f,z,d,z,f,t,f,f,f,f,t,f,z,z,z,t,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))))) (d::d::f::t::(pairs 27 (d::f::d::d::f::f::f::d::f::f::(pairs 24 (d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))))))
theorem leg483 : Path 10 cp482 cp483 :=
  Path.of_run rfl
def cp484 := A (gaps 10 (f::(gaps 3 (f::(gaps 6 [t,z,d,f,z,t,t,t,z,t,t,f,f,t,t,f,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))) (f::t::(pairs 27 (d::f::d::d::f::f::f::d::f::f::(pairs 24 (d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))))))
theorem leg484 : Path 720521 cp483 cp484 :=
  verified cp483 cp484 720521 (by decide +kernel)
def cp485 := A (gaps 11 (f::(gaps 3 (f::(gaps 6 [t,z,d,f,z,t,t,t,z,t,t,f,f,t,t,f,t,z,f,z,f,f,z,z,t,t,z,z,z,z,t,t,t,f,f,f,f,f,z,t,z,z,z,f,t,t,z,z,z,f,z,f,z,t,f,t,z,z,t,t,f,f,f,z,z,z,f,z,t,t,f,t,z,z,t,f,t,z,z,z,f,z,z,z,t,z,t,t,f,f,t,f,z,f,z,f,f,t,f,f,t,z,z,t,z,f,t,z,t,f,t,t,t,f,t,t,f,f,z,f,z,z,z,z,f,z,t,t,f,f,f,z,z,z,z,f,t,t,t,f,f,t,f,f,t,z,f,t,t,f,z,z,z,t,f,f,f,z,f,t,t,t,z,z,t,f,f,t,t,z,f,z,f,t,z,z,z,f,z,f,t,z,t,t,f,z,z,t,f,f,z,f,t,t,z,f,f,z,t,z,f,z,z,z,t,f,f,z,z,t,f,t,f,z,t,f,z,z,f,t,z,f,z,t,z,f,t,z,f,z,t,t,f,t,z,z,t,t,t,t,z,f,f,t,f,t,t,f,z,f,f,z,z,z,t,t,t,f,f,t,z,t,z,f,t,z,f,z,z,t,z,f,t,z,f,f,z,f,t,z,t,t,t,z,f,z,t,z,t,z,z,f,f,z,t,f,f,z,f,z,t,t,t,z,z,z,t,z,f,t,f,t,z,t,z,z,z,z,t,t,f,t,t,z,t,f,f,f,z,t,t,t,z,t,z,z,t,z,z,t,z,f,f,t,t,f,z,t,t,f,z,f,f,f,f,z,z,z,z,t,z,f,t,z,f,t,z,t,t,t,f,t,t,t,z,f,z,f,t,z,z,f,z,z,f,f,z,t,f,t,f,f,f,f,t,f,z,f,t,z,f,f,t,z,f,t,f,f,f,z,f,f,t,f,t,z,f,f,f,t,z,f,t,t,z,f,z,z,f,z,t,t,f,z,z,f,f,f,f,z,f,t,t,t,f,z,f,f,u]))))) (f::f::(pairs 26 (d::f::d::d::f::f::f::d::f::f::(pairs 24 (d::(pairs 54 (d::(pairs 238 (d::(pairs 358 [d,f,d]))))))))))
theorem leg485 : Path 6 cp484 cp485 :=
  Path.of_run rfl
def cp486 := entry (gaps 358 (t::(gaps 238 (z::(gaps 54 (t::(gaps 27 (z::z::d::z::(gaps 38 (t::(gaps 3 (f::(gaps 6 [t,z,d,f,t,z,f,f,t,z,f,f,z,f,f,t,f,f,f,t,t,t,f,f,f,z,t,z,z,z,t,t,t,f,f,z,t,t,f,z,t,z,t,f,f,f,t,z,f,t,z,z,z,z,t,z,z,z,z,f,f,z,z,t,t,t,z,f,t,z,t,f,z,f,f,t,f,t,z,z,z,z,t,f,f,t,f,z,f,f,t,z,z,z,t,f,t,f,f,z,z,t,f,z,t,z,t,z,f,f,f,t,t,z,z,t,t,z,z,f,f,z,z,f,t,t,z,f,t,t,z,f,t,z,z,z,t,f,z,t,t,t,t,f,f,t,z,t,f,f,z,t,z,z,t,t,f,t,f,t,t,t,z,z,z,z,f,z,f,z,t,t,z,t,t,z,f,t,t,t,f,f,f,f,t,z,z,f,t,z,f,t,z,t,f,z,z,t,f,f,z,f,f,t,t,t,t,z,z,t,z,f,z,t,z,t,f,t,z,t,f,t,f,t,z,f,f,f,t,z,f,z,z,f,t,t,f,f,z,z,z,t,f,t,t,f,t,t,z,f,t,f,z,z,t,f,t,f,f,z,f,t,t,t,f,f,z,f,z,z,z,z,t,t,t,z,t,z,t,z,t,z,t,f,t,t,t,t,z,z,t,z,z,z,z,f,t,z,z,f,f,f,f,z,t,z,z,f,f,z,f,t,f,f,z,f,f,z,t,f,f,f,f,t,t,t,f,f,f,t,z,f,z,z,f,z,f,z,f,t,t,t,z,z,t,f,f,z,f,z,z,t,t,t,f,z,f,z,f,z,t,z,z,t,t,z,t,z,t,f,t,f,z,z,f,t,t,z,t,f,f,z,z,t,t,z,t,t,z,t,t,f,t,f,f,f,z,f,t,t,f,t,f,t,t,f,f,z,z,z,z,t,t,f,z,z,f,z,t,f,t,z,t,t,t,t,t,f,z,t,f,z,t,t,z,t,z,t,t,z,z,t,t,t,t,t,t,z,t,z,f,t,t,f,u])))))))))))))
theorem leg486 : Path 999664684859423014065871186020519527426623911444255790237742058866082183892530509526308628425558514582428100292881286372192331693265215560127027153175826060315028051470796242341296895379348017109872968976658542621312 cp485 cp486 :=
  verified cp485 cp486 999664684859423014065871186020519527426623911444255790237742058866082183892530509526308628425558514582428100292881286372192331693265215560127027153175826060315028051470796242341296895379348017109872968976658542621312 (by decide +kernel)
def cp487 := entry (gaps 359 (f::(gaps 239 (f::(gaps 54 (z::(gaps 27 (z::z::d::f::(gaps 38 (t::(gaps 3 (f::(gaps 6 [t,z,d,f,f,f,z,f,f,t,z,t,f,z,z,z,f,f,t,z,z,f,z,f,f,t,t,f,f,t,t,t,z,t,f,z,f,t,f,f,f,z,z,t,f,z,t,t,z,f,t,z,f,z,t,f,f,t,z,t,t,f,t,z,t,f,z,z,f,f,f,t,z,t,f,f,t,f,z,t,f,z,f,f,f,t,z,t,z,t,t,t,f,f,z,f,t,f,f,t,t,z,t,z,t,f,f,t,t,t,z,t,t,z,z,f,f,t,t,f,z,t,t,z,z,z,f,f,z,z,f,t,z,z,z,f,t,f,z,t,f,f,t,f,t,t,f,z,z,f,f,z,t,t,z,f,f,f,z,f,z,z,z,z,z,t,f,f,t,z,z,z,t,z,t,f,z,f,t,t,f,t,t,f,z,t,f,z,z,t,t,t,t,f,z,z,f,t,f,f,t,f,f,z,t,f,t,f,t,z,f,t,z,f,z,z,f,f,z,t,z,z,f,f,f,f,f,f,f,f,z,f,z,t,z,z,f,t,z,f,f,t,t,t,f,f,f,f,t,f,f,t,t,z,t,t,z,f,f,t,t,t,z,t,t,t,t,f,f,t,t,t,t,t,f,f,t,f,f,z,t,t,f,t,t,t,z,t,z,f,t,f,z,f,f,z,z,t,f,f,z,f,z,f,t,z,z,z,t,t,z,f,z,f,t,t,f,t,t,t,t,f,z,f,t,t,z,t,z,f,z,t,z,f,t,z,t,f,t,z,f,t,f,f,f,z,z,f,t,f,z,z,z,f,f,f,z,t,z,f,z,f,f,t,z,t,z,t,t,f,t,z,f,f,f,f,t,t,f,z,t,z,t,t,f,f,t,t,t,z,f,z,t,z,z,z,z,f,t,z,t,t,f,t,f,t,z,f,t,z,z,t,z,t,t,t,t,z,t,z,t,f,f,t,z,t,z,t,f,t,t,f,z,f,f,t,z,z,z,z,t,z,t,t,f,t,t,f,f,t,f,t,f,t,z,u])))))))))))))
theorem leg487 : Path 4998323424297115070329355930102597637133119557221278951188710294330410919462652547631543142127792572912140473987424691831491288488303978780600210481677177291361474389727772325214478144355449916019683959857606230541770 cp486 cp487 :=
  verified cp486 cp487 4998323424297115070329355930102597637133119557221278951188710294330410919462652547631543142127792572912140473987424691831491288488303978780600210481677177291361474389727772325214478144355449916019683959857606230541770 (by decide +kernel)
def cp488 := entry (gaps 360 (t::(gaps 240 (f::(gaps 53 (z::(gaps 28 (z::z::d::f::(gaps 38 (f::(gaps 3 (z::(gaps 6 [f,z,d,z,f,z,z,f,z,z,z,z,t,z,f,f,f,t,t,t,f,t,f,t,f,z,z,z,t,t,f,t,t,t,f,t,t,z,f,t,z,t,t,f,t,f,f,z,f,f,f,f,f,z,t,z,t,t,f,z,z,t,f,z,t,z,f,t,f,t,t,z,z,f,f,z,f,f,f,t,z,f,f,t,z,f,f,t,f,t,t,f,z,z,z,f,z,z,z,f,t,t,z,z,z,t,f,z,t,t,f,z,z,t,z,z,t,z,f,z,z,z,f,t,z,f,f,f,t,z,f,z,z,z,z,f,t,t,z,t,t,z,t,t,t,t,t,t,f,f,t,f,f,f,t,f,f,t,z,t,z,t,z,t,t,f,z,z,t,z,z,z,z,t,z,f,z,f,z,f,z,f,t,t,f,t,t,z,f,t,t,t,z,z,f,f,f,f,f,z,t,f,t,f,z,t,f,f,z,f,f,f,f,f,z,z,t,t,z,f,t,t,z,z,f,t,f,z,t,f,t,z,f,z,z,t,z,t,f,t,z,f,f,f,f,z,z,t,t,z,f,t,t,z,z,f,z,t,z,f,z,t,t,t,t,f,z,t,z,z,t,t,z,f,f,f,z,z,t,t,f,f,z,z,f,z,t,t,t,f,z,z,t,t,z,f,z,f,f,z,z,z,t,z,z,f,z,t,f,t,t,t,z,t,z,z,f,t,t,f,t,z,z,t,z,t,t,f,z,t,f,t,f,t,f,t,z,f,t,z,f,z,t,z,t,f,z,z,f,f,t,f,f,t,f,f,z,z,t,f,t,t,t,z,t,f,z,t,f,t,t,t,z,z,z,f,f,f,z,t,f,f,f,t,f,f,z,z,t,f,f,z,z,t,z,z,f,z,t,f,z,z,t,t,z,t,z,f,t,z,f,t,f,z,t,f,f,z,z,z,f,t,f,f,f,t,z,z,z,f,f,f,z,f,z,z,f,f,f,t,t,z,z,t,z,f,t,t,f,z,f,z,f,t,t,t,f,u])))))))))))))
theorem leg488 : Path 19993293697188460281292506711384016533045072577022517947065824292034056875883073693788418660397987968215057613626305238918764373857690625319793022303282580772129328766615381592667088154497210617973418305970033023168796 cp487 cp488 :=
  verified cp487 cp488 19993293697188460281292506711384016533045072577022517947065824292034056875883073693788418660397987968215057613626305238918764373857690625319793022303282580772129328766615381592667088154497210617973418305970033023168796 (by decide +kernel)
def cp489 := entry (gaps 361 (f::(gaps 241 (z::(gaps 53 (z::(gaps 28 (t::z::d::t::(gaps 38 (z::(gaps 3 (f::(gaps 6 [t,z,d,f,t,f,f,t,f,f,f,t,f,t,t,t,f,z,t,z,t,t,f,t,t,z,t,t,f,f,f,t,z,t,t,t,t,f,t,f,f,f,z,f,z,z,z,t,t,z,f,z,f,f,t,f,f,z,t,z,t,f,t,t,z,z,t,f,z,f,z,f,t,f,z,t,z,z,f,z,f,z,z,z,f,f,f,f,z,z,z,z,z,t,f,t,z,t,z,z,f,t,t,t,z,t,t,z,t,t,f,z,f,z,f,t,t,t,z,t,t,z,t,f,z,z,z,z,f,t,t,f,t,t,t,f,z,t,f,f,t,z,f,f,f,z,t,t,t,t,z,z,f,z,t,t,f,f,z,t,t,f,t,z,t,z,f,f,f,f,z,f,f,t,z,f,t,z,f,t,f,t,f,t,t,t,t,f,f,z,z,f,z,z,z,f,f,z,f,z,t,z,z,t,t,z,f,z,f,t,t,f,f,f,t,t,z,z,t,f,z,f,f,t,f,t,f,f,z,z,f,z,t,t,z,z,t,f,t,f,f,t,f,f,t,f,z,f,z,z,z,t,t,z,f,z,f,t,z,t,t,f,z,t,z,f,z,z,z,z,t,f,f,z,t,z,f,t,z,t,z,z,f,t,t,f,z,f,t,f,t,t,f,t,f,f,f,z,z,t,f,f,t,f,z,t,z,f,z,t,f,z,z,f,z,t,z,f,t,z,f,t,f,t,t,t,z,z,z,z,f,f,z,t,t,z,f,t,f,z,f,f,z,z,t,z,t,t,f,t,z,t,f,t,z,t,z,f,f,z,t,z,z,f,t,t,t,f,z,t,z,t,t,f,z,t,t,f,z,t,t,f,f,f,f,f,f,f,f,f,t,z,f,f,t,z,t,z,f,t,t,f,t,t,t,z,z,f,t,z,t,z,z,z,z,z,t,f,z,z,t,f,t,z,f,z,f,f,t,z,f,t,t,z,t,t,f,t,z,z,z,t,f,t,f,f,z,z,z,t,f,z,f,f,f,t,f,f,u])))))))))))))
theorem leg489 : Path 79973174788753841125145109836509692116692884656227473930574280282848640701564758278415920733478769549426726038672497227909518889754534891307305266235990425477010749372620730882460284118433430999260815056001509251264206 cp488 cp489 :=
  verified cp488 cp489 79973174788753841125145109836509692116692884656227473930574280282848640701564758278415920733478769549426726038672497227909518889754534891307305266235990425477010749372620730882460284118433430999260815056001509251264206 (by decide +kernel)
def cp490 := entry (gaps 362 (t::(gaps 241 (t::(gaps 54 (f::(gaps 28 (z::z::d::z::(gaps 38 (t::(gaps 3 (t::(gaps 6 [f,z,d,z,z,f,z,t,t,f,f,z,f,t,z,t,z,z,t,f,t,z,z,z,f,t,f,f,z,z,z,z,z,f,z,f,t,t,z,z,t,z,f,t,t,z,z,z,t,t,f,t,z,t,f,f,z,f,t,t,f,f,t,f,f,t,z,z,z,t,f,f,f,t,t,t,t,z,z,z,t,f,t,f,z,z,t,f,z,t,t,t,z,t,t,z,z,t,z,f,t,f,z,t,z,z,z,t,f,f,f,t,f,f,f,t,t,z,f,t,f,z,f,f,f,f,z,z,t,t,f,f,z,f,t,t,z,t,t,f,z,f,z,t,t,z,z,f,t,z,f,z,f,t,f,z,t,t,f,t,z,z,f,z,f,z,f,t,f,t,z,t,f,t,z,f,z,f,z,z,t,f,z,f,t,f,t,z,z,f,z,f,z,z,z,f,z,z,z,f,f,z,z,z,z,t,t,f,z,f,t,f,f,f,z,t,t,z,z,t,f,z,z,z,z,f,t,f,z,t,z,z,t,t,z,t,f,t,t,f,f,f,z,t,z,f,t,z,z,z,f,z,t,z,t,z,f,z,f,z,z,f,f,t,z,f,t,z,z,t,f,z,f,z,t,z,f,t,f,z,t,z,z,t,z,t,z,f,z,f,f,f,f,t,t,t,t,z,f,t,f,f,f,z,t,z,t,z,f,z,z,z,z,t,f,z,t,t,z,t,f,t,f,f,t,t,t,t,z,z,f,t,z,z,z,z,z,f,t,t,z,t,t,z,f,t,t,z,t,f,z,f,t,t,t,f,f,t,f,f,z,f,f,f,t,z,z,f,t,z,f,t,z,t,t,z,t,z,f,t,z,z,t,z,z,f,t,z,t,z,z,t,t,f,z,z,f,t,z,t,t,t,f,z,t,f,f,z,t,z,z,z,z,f,z,t,z,z,t,z,z,t,t,z,z,f,t,t,t,t,z,z,z,z,f,f,t,f,f,z,f,z,f,f,z,z,t,f,f,f,z,f,f,z,t,z,f,z,f,u])))))))))))))
theorem leg490 : Path 319892699155015364500580439346038768400379289522814008386098595312335984390059893397784692533984560922656459210124049539632590689509687101332706867859059850486275718030984141333786309582131427958818304360033962378836584 cp489 cp490 :=
  verified cp489 cp490 319892699155015364500580439346038768400379289522814008386098595312335984390059893397784692533984560922656459210124049539632590689509687101332706867859059850486275718030984141333786309582131427958818304360033962378836584 (by decide +kernel)
def cp491 := entry (gaps 363 (f::(gaps 242 (t::(gaps 54 (z::(gaps 28 (z::z::d::t::(gaps 38 (f::(gaps 3 (z::(gaps 6 [f,z,d,z,z,f,f,f,z,z,z,z,t,t,f,t,f,f,z,t,f,z,z,z,f,t,t,f,t,z,f,z,z,t,t,f,t,t,f,f,t,t,f,t,t,t,f,z,f,t,f,t,f,z,z,f,t,f,f,f,f,f,t,z,f,t,f,z,f,t,z,z,t,f,f,t,z,z,f,f,f,t,z,z,f,z,f,f,t,z,z,f,t,z,z,z,z,f,f,t,f,f,z,t,f,z,f,z,f,z,z,f,f,t,f,f,z,z,z,t,f,f,t,f,t,f,t,f,z,t,z,f,z,z,f,f,f,t,f,f,t,z,t,t,t,t,t,z,t,t,z,t,f,z,z,t,f,f,z,f,f,z,z,t,f,f,f,t,f,z,f,t,f,f,t,z,z,t,t,f,z,f,f,t,f,z,f,z,t,f,z,t,t,f,z,t,f,t,f,t,z,z,t,f,f,t,f,f,f,t,f,z,z,f,t,z,f,t,t,z,f,f,t,z,f,t,t,t,z,z,t,t,t,t,z,f,z,z,f,t,f,z,f,f,t,f,z,t,t,t,f,t,t,t,t,f,f,f,t,f,f,z,f,z,f,f,f,z,f,f,z,t,t,t,f,z,f,t,t,t,f,t,t,z,f,z,f,f,f,f,t,f,t,f,z,t,t,t,t,z,t,f,z,f,t,z,t,f,f,t,t,z,t,t,z,z,t,t,z,t,z,z,t,z,f,t,f,f,f,f,f,z,t,f,f,t,z,f,f,t,t,t,t,z,f,z,t,t,z,f,t,t,f,z,t,z,t,f,z,z,z,z,z,z,z,t,f,z,z,f,z,z,t,z,t,f,z,t,z,z,t,t,z,z,f,t,t,z,t,z,z,f,t,z,t,z,t,t,f,f,t,z,t,z,t,f,z,f,f,z,f,z,t,f,f,f,f,z,t,t,f,z,z,f,t,z,f,t,f,t,t,z,f,t,f,f,f,f,f,f,t,t,f,t,z,z,t,f,f,t,f,z,t,t,f,t,f,f,f,z,u])))))))))))))
theorem leg491 : Path 1279570796620061458002321757384155073535124908989160146208195855430285359144040433875259779736007726415575391361892937989091526586398458783538635416332808366301402627655112629585290955140152652145984599809150528409742322 cp490 cp491 :=
  verified cp490 cp491 1279570796620061458002321757384155073535124908989160146208195855430285359144040433875259779736007726415575391361892937989091526586398458783538635416332808366301402627655112629585290955140152652145984599809150528409742322 (by decide +kernel)
def cp492 := Y (gaps 363 (f::(gaps 242 (t::(gaps 54 (z::(gaps 28 (z::z::d::t::(gaps 38 (f::(gaps 3 (z::(gaps 6 [f,z,d,z,z,f,f,f,z,z,z,z,t,t,f,t,f,f,z,t,f,z,z,z,f,t,t,f,t,z,f,z,z,t,t,f,t,t,f,f,t,t,f,t,t,t,f,z,f,t,f,t,f,z,z,f,t,f,f,f,f,f,t,z,f,t,f,z,f,t,z,z,t,f,f,t,z,z,f,f,f,t,z,z,f,z,f,f,t,z,z,f,t,z,z,z,z,f,f,t,f,f,z,t,f,z,f,z,f,z,z,f,f,t,f,f,z,z,z,t,f,f,t,f,t,f,t,f,z,t,z,f,z,z,f,f,f,t,f,f,t,z,t,t,t,t,t,z,t,t,z,t,f,z,z,t,f,f,z,f,f,z,z,t,f,f,f,t,f,z,f,t,f,f,t,z,z,t,t,f,z,f,f,t,f,z,f,z,t,f,z,t,t,f,z,t,f,t,f,t,z,z,t,f,f,t,f,f,f,t,f,z,z,f,t,z,f,t,t,z,f,f,t,z,f,t,t,t,z,z,t,t,t,t,z,f,z,z,f,t,f,z,f,f,t,f,z,t,t,t,f,t,t,t,t,f,f,f,t,f,f,z,f,z,f,f,f,z,f,f,z,t,t,t,f,z,f,t,t,t,f,t,t,z,f,z,f,f,f,f,t,f,t,f,z,t,t,t,t,z,t,f,z,f,t,z,t,f,f,t,t,z,t,t,z,z,t,t,z,t,z,z,t,z,f,t,f,f,f,f,f,z,t,f,f,t,z,f,f,t,t,t,t,z,f,z,t,t,z,f,t,t,f,z,t,z,t,f,z,z,z,z,z,z,z,t,f,z,z,f,z,z,t,z,t,f,z,t,z,z,t,t,z,z,f,t,t,z,t,z,z,f,t,z,t,z,t,t,f,f,t,z,t,z,t,f,z,f,f,z,f,z,t,f,f,f,f,z,t,t,f,z,z,f,t,z,f,t,f,t,t,z,f,t,f,f,f,f,f,f,t,t,f,t,z,z,t,f,f,t,f,z,t,t,f,t,f,f,f,z,u]))))))))))))) [f,f,d,f,f,t,d]
theorem leg492 : Path 20 cp491 cp492 :=
  Path.of_run rfl
def cp493 := A (z::d::t::(gaps 364 (t::(gaps 242 (t::(gaps 54 (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u])))))))))))))) [t,d]
theorem leg493 : Path 1023656637296049166401857405907324058828099927191328116966556684344228287315232347100207823788806181132460313165038840756842681575512961080957900835501303734251033093235368449327406000550174491134915051411399956266396128 cp492 cp493 :=
  verified cp492 cp493 1023656637296049166401857405907324058828099927191328116966556684344228287315232347100207823788806181132460313165038840756842681575512961080957900835501303734251033093235368449327406000550174491134915051411399956266396128 (by decide +kernel)
def cp494 := X (gaps 364 (t::(gaps 242 (t::(gaps 54 (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u]))))))))))))) [d,d,d,f,d]
theorem leg494 : Path 8 cp493 cp494 :=
  Path.of_run rfl
def cp495 := X (t::(gaps 242 (t::(gaps 54 (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u])))))))))))) (d::d::(pairs 364 [d,f,d]))
theorem leg495 : Path 2184 cp494 cp495 :=
  verified cp494 cp495 2184 (by decide +kernel)
def cp496 := X (gaps 242 (t::(gaps 54 (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u]))))))))))) (d::d::d::(pairs 364 [d,f,d]))
theorem leg496 : Path 1 cp495 cp496 :=
  Path.of_run rfl
def cp497 := X (t::(gaps 54 (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u])))))))))) (d::d::(pairs 242 (d::(pairs 364 [d,f,d]))))
theorem leg497 : Path 1452 cp496 cp497 :=
  verified cp496 cp497 1452 (by decide +kernel)
def cp498 := X (gaps 54 (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u]))))))))) (d::d::d::(pairs 242 (d::(pairs 364 [d,f,d]))))
theorem leg498 : Path 1 cp497 cp498 :=
  Path.of_run rfl
def cp499 := X (t::(gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u])))))))) (d::d::(pairs 54 (d::(pairs 242 (d::(pairs 364 [d,f,d]))))))
theorem leg499 : Path 324 cp498 cp499 :=
  verified cp498 cp499 324 (by decide +kernel)
def cp500 := X (gaps 28 (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u]))))))) (d::d::d::(pairs 54 (d::(pairs 242 (d::(pairs 364 [d,f,d]))))))
theorem leg500 : Path 1 cp499 cp500 :=
  Path.of_run rfl
def cp501 := X (z::z::d::z::(gaps 38 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u])))))) (d::d::(pairs 28 (d::(pairs 54 (d::(pairs 242 (d::(pairs 364 [d,f,d]))))))))
theorem leg501 : Path 168 cp500 cp501 :=
  verified cp500 cp501 168 (by decide +kernel)
def cp502 := X (t::(gaps 37 (z::(gaps 3 (t::(gaps 6 [f,z,d,t,z,f,t,t,f,f,t,z,t,t,t,z,f,f,f,z,z,t,t,f,t,f,f,f,f,f,f,z,t,f,z,f,f,z,f,t,t,t,f,f,f,f,f,z,f,t,t,z,t,t,z,t,z,f,f,t,z,z,f,z,z,f,z,t,t,t,f,z,z,z,z,t,t,f,z,t,z,f,f,z,f,t,z,z,f,f,z,t,t,f,z,t,z,z,z,z,f,t,f,f,t,f,z,f,z,z,f,f,t,t,z,f,t,t,f,f,t,t,z,f,t,f,z,z,t,t,z,f,f,f,f,t,z,z,f,z,t,f,f,f,f,f,f,z,z,t,f,f,f,f,z,f,t,z,z,z,z,f,t,z,z,f,z,z,f,z,t,f,t,f,f,f,z,f,z,t,f,t,z,t,t,f,z,f,f,f,f,t,f,f,f,t,f,f,z,f,t,z,z,z,z,t,z,z,f,t,z,t,t,t,t,f,t,z,f,f,t,z,f,z,t,t,z,f,t,f,z,z,t,z,t,f,z,f,f,f,t,t,t,f,t,t,z,z,f,z,t,t,t,t,t,t,f,z,f,t,t,f,f,z,z,t,z,z,z,t,z,t,t,f,z,f,t,f,z,f,t,f,t,f,z,z,t,t,t,t,z,z,f,f,t,t,f,t,f,f,f,t,t,t,f,t,t,f,z,f,f,z,f,z,t,z,z,t,t,t,t,f,f,z,z,t,t,t,f,z,f,f,f,z,t,t,z,z,z,f,f,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,f,f,f,f,f,t,f,f,z,t,z,z,z,t,z,f,t,f,z,t,t,z,z,z,f,t,f,z,t,z,t,f,t,z,z,t,f,z,f,f,t,t,t,t,z,f,f,z,f,z,f,f,f,t,f,t,t,f,f,f,t,t,f,t,f,z,f,z,f,z,t,t,t,f,t,t,f,z,f,f,t,z,t,f,z,z,z,z,f,z,f,z,t,f,t,t,z,t,f,z,z,z,t,f,u])))))) (d::d::f::d::d::f::f::f::d::f::f::(pairs 26 (d::(pairs 54 (d::(pairs 242 (d::(pairs 364 [d,f,d]))))))))
theorem leg502 : Path 59 cp501 cp502 :=
  Path.of_run rfl
def cp503 := entry (gaps 364 (t::(gaps 242 (z::(gaps 54 (f::(gaps 29 (f::z::d::f::(gaps 38 (f::(gaps 2 (t::(gaps 6 (t::(gaps 2 [f,f,z,z,z,z,f,f,f,t,t,z,z,t,f,f,f,t,t,f,f,z,z,z,z,z,t,z,t,z,z,f,f,t,z,t,t,t,t,t,z,z,f,z,f,f,t,z,z,f,t,z,f,z,t,z,z,f,f,f,f,f,f,z,t,t,f,z,t,f,t,t,t,z,t,f,t,z,t,z,f,f,f,t,f,f,z,f,z,f,z,t,f,z,z,f,t,z,t,z,t,t,z,f,f,z,t,f,t,z,f,z,z,f,f,z,z,z,t,z,t,f,f,f,t,f,f,f,f,t,z,z,f,f,z,f,f,z,t,f,t,f,f,f,f,z,t,f,f,z,t,f,z,t,z,t,f,z,z,t,f,z,t,f,t,z,t,t,f,t,t,z,f,f,z,z,z,z,t,f,f,z,f,f,f,f,z,t,z,f,z,t,z,t,z,f,f,t,t,f,t,t,t,f,z,t,f,t,t,z,f,t,z,t,z,f,z,f,f,t,f,t,z,t,z,t,f,z,t,f,z,f,z,f,t,t,z,t,t,z,f,z,f,t,f,z,t,t,t,t,t,t,z,z,z,t,f,f,f,z,f,t,f,z,t,f,f,f,t,t,z,f,z,f,t,z,z,f,f,f,t,z,t,t,f,t,t,z,z,f,t,z,t,f,f,z,f,f,t,t,z,z,f,t,t,t,f,f,f,t,t,z,t,f,t,z,t,t,t,t,t,f,z,z,t,z,z,z,t,f,f,f,z,f,t,z,f,f,t,z,f,f,f,t,z,f,t,z,z,z,f,t,f,f,f,f,z,f,f,z,z,t,z,f,f,z,t,t,t,z,z,z,t,t,f,f,z,f,z,t,f,f,f,f,f,t,z,z,z,f,t,t,t,z,f,z,t,f,f,z,f,t,f,t,z,f,t,f,f,f,f,z,t,f,f,t,f,t,z,t,f,f,t,t,z,z,f,f,z,z,z,t,t,z,z,f,t,f,z,t,f,t,z,t,f,f,z,f,f,t,t,z,f,f,z,z,t,t,f,u])))))))))))))))
theorem leg503 : Path 3056443091113137284009780480066732065355577704202557018131605250891444184205690230127341891159376048397437993707733681803291350964365751415747965382476324388894667355792218625128549540434978503844135884223186464518700056 cp502 cp503 :=
  verified cp502 cp503 3056443091113137284009780480066732065355577704202557018131605250891444184205690230127341891159376048397437993707733681803291350964365751415747965382476324388894667355792218625128549540434978503844135884223186464518700056 (by decide +kernel)
def cp504 := entry (gaps 365 (f::(gaps 243 (f::(gaps 54 (t::(gaps 29 (f::z::d::t::(gaps 38 (f::(gaps 2 (f::(gaps 6 (z::(gaps 2 [z,f,t,t,f,f,z,f,f,t,f,z,z,t,f,f,t,t,t,z,f,t,f,z,t,t,z,t,f,z,t,z,z,f,t,f,z,t,f,z,f,f,t,f,t,z,f,f,z,t,f,f,t,z,z,z,t,t,z,f,z,t,z,z,z,f,f,z,t,f,f,f,f,z,t,z,f,f,z,t,t,f,z,z,t,f,z,z,f,f,t,t,z,f,f,z,z,z,f,z,t,t,z,f,t,t,t,t,t,f,f,f,z,t,f,z,f,t,z,f,t,z,t,f,z,t,z,t,t,f,t,z,t,f,z,t,t,t,t,t,f,t,z,z,t,f,z,t,f,z,t,z,f,z,t,t,t,f,f,z,z,t,z,z,z,f,f,f,z,z,t,z,f,f,f,f,z,z,z,z,t,z,t,t,z,f,f,z,f,f,f,f,t,f,t,t,f,f,f,f,z,z,f,f,t,f,f,z,z,t,z,z,z,t,t,z,t,f,t,z,t,t,f,z,z,t,z,t,t,z,f,t,t,z,t,z,f,f,t,t,z,f,f,z,z,f,t,t,z,z,z,z,z,f,z,z,f,f,t,z,f,f,z,z,z,f,t,t,z,z,t,f,t,z,t,f,f,z,t,f,t,f,z,z,f,f,t,z,z,f,f,f,t,z,t,t,f,z,t,t,t,z,t,t,z,t,t,t,z,z,z,f,f,z,t,z,t,f,f,z,z,t,t,t,z,z,f,z,t,t,z,f,f,t,z,f,t,f,z,f,t,f,t,z,t,t,z,z,t,f,t,t,t,f,z,t,f,t,z,t,z,f,f,t,f,f,z,z,t,t,f,z,z,t,z,t,f,z,z,f,f,z,f,t,z,z,f,z,t,f,t,f,t,f,f,z,f,f,f,t,t,t,f,f,t,z,f,f,z,t,z,t,f,t,t,z,f,t,f,f,f,f,z,z,f,z,f,f,f,f,t,t,z,f,f,t,t,f,z,z,f,z,z,z,t,f,f,f,f,z,z,z,t,t,f,z,t,f,f,f,u])))))))))))))))
theorem leg504 : Path 15282215455565686420048902400333660326777888521012785090658026254457220921028451150636709455796880241987189967111682337981622400321273375686458981361646555357690740788962489044662573704751881507841212946721412493489472564 cp503 cp504 :=
  verified cp503 cp504 15282215455565686420048902400333660326777888521012785090658026254457220921028451150636709455796880241987189967111682337981622400321273375686458981361646555357690740788962489044662573704751881507841212946721412493489472564 (by decide +kernel)
def cp505 := entry (gaps 366 (t::(gaps 244 (f::(gaps 54 (t::(gaps 28 (z::(gaps 2 (z::(gaps 38 (f::(gaps 2 (z::(gaps 6 (f::(gaps 2 [f,t,f,f,z,f,z,t,f,z,z,t,z,t,t,f,f,t,t,t,f,z,z,f,f,z,f,z,f,t,z,t,z,t,t,f,f,t,z,f,f,t,t,t,f,z,z,t,z,t,z,f,f,f,f,z,z,f,t,f,z,t,z,f,t,z,t,f,t,z,t,z,f,t,f,t,z,f,f,t,f,z,t,t,z,f,z,z,z,t,z,t,t,f,t,f,f,t,f,z,t,t,t,f,z,z,t,z,f,z,z,t,f,z,t,f,f,f,z,t,z,t,z,z,f,f,t,t,t,z,t,z,t,z,t,z,z,f,t,t,z,f,f,z,t,t,f,z,t,z,f,f,f,z,t,z,z,t,z,t,f,z,t,z,z,z,z,z,z,t,f,t,z,t,f,f,t,t,t,f,z,t,z,f,f,f,t,t,z,z,f,f,t,z,t,f,z,z,z,f,t,t,f,z,f,z,f,f,t,f,z,f,f,f,z,f,t,z,t,t,f,z,f,t,z,z,t,f,t,z,t,z,z,z,t,f,t,z,f,f,t,f,t,f,t,t,t,t,f,f,z,z,t,z,f,f,f,z,z,t,f,z,f,f,z,f,t,f,z,t,z,z,t,t,f,t,z,f,t,t,t,t,t,f,z,t,z,z,z,f,z,f,z,z,t,t,f,z,f,t,f,z,f,f,t,t,t,f,f,z,f,f,z,f,z,z,t,z,t,t,z,t,f,f,t,f,f,f,t,z,f,z,t,f,z,z,f,z,t,t,z,z,f,z,t,t,z,f,z,t,t,f,f,z,z,t,z,t,f,z,z,f,f,f,z,z,z,t,f,z,t,t,f,t,f,f,z,f,t,t,t,f,t,t,z,z,t,z,f,f,z,f,f,t,t,z,z,z,f,f,z,t,t,z,z,t,t,t,f,f,z,z,z,z,t,z,t,f,t,f,z,f,f,f,f,z,f,f,t,z,z,z,z,z,z,t,f,t,z,f,f,z,z,z,z,t,t,t,f,f,f,t,f,f,f,t,t,z,z,z,f,u])))))))))))))))))
theorem leg505 : Path 61128861822258179590003293304887383503393776194584516803775487679409180315274335216996232718307213965747130017471933133134956368027517703953209148061825755565900265496763620863621165335745490485904046492384029811658459508 cp504 cp505 :=
  verified cp504 cp505 61128861822258179590003293304887383503393776194584516803775487679409180315274335216996232718307213965747130017471933133134956368027517703953209148061825755565900265496763620863621165335745490485904046492384029811658459508 (by decide +kernel)
def cp506 := entry (gaps 367 (f::(gaps 245 (z::(gaps 54 (f::(gaps 28 (t::(gaps 2 (f::(gaps 38 (f::(gaps 2 (t::(gaps 6 (z::(gaps 2 [z,t,t,z,z,z,f,z,f,t,f,z,t,z,f,t,t,f,z,t,f,f,f,z,z,t,t,f,f,t,t,f,f,f,z,z,z,t,z,t,t,t,t,f,t,z,z,f,t,t,f,f,z,t,t,f,t,z,z,f,f,f,t,f,z,z,z,f,z,f,z,z,f,z,t,z,z,t,z,f,z,f,t,t,f,f,f,t,z,f,t,t,f,f,f,z,z,t,f,t,z,f,t,t,f,z,z,f,f,z,t,z,f,t,f,z,f,z,t,f,z,z,t,z,z,f,z,f,f,z,z,z,t,t,t,z,t,z,z,f,z,f,f,f,t,f,f,f,f,z,t,t,f,z,z,z,z,z,f,t,f,z,f,t,f,z,z,z,z,f,z,f,z,t,t,t,t,t,t,f,t,t,f,z,t,t,t,z,f,t,z,f,z,t,f,f,f,f,t,t,z,t,t,f,z,z,t,t,z,t,t,z,z,z,t,f,z,t,z,f,f,f,z,t,t,f,f,z,z,f,t,f,t,t,z,t,f,f,t,f,t,z,f,f,z,f,t,z,z,f,t,z,f,t,f,z,z,z,z,f,z,z,f,z,t,f,t,z,t,z,f,z,z,f,z,z,f,f,z,f,f,f,z,z,t,t,t,z,t,z,t,t,z,z,f,t,f,z,z,f,z,t,t,f,t,f,z,f,f,f,t,t,t,z,t,z,f,t,f,t,z,z,f,t,t,f,z,z,f,t,t,t,f,f,t,f,f,z,t,t,z,z,f,f,f,t,z,t,t,z,z,f,t,z,f,f,t,z,t,t,z,z,f,z,f,z,f,z,z,f,z,t,t,f,z,t,f,z,t,z,z,t,t,f,f,z,z,t,z,z,f,f,t,f,f,t,t,z,t,t,t,f,t,z,z,f,t,t,f,t,t,z,t,f,f,t,t,f,t,t,t,t,f,z,z,f,f,f,z,f,z,f,t,z,z,z,z,t,f,t,t,z,z,z,f,z,f,t,z,z,f,z,f,z,z,f,t,z,f,z,f,z,u])))))))))))))))))
theorem leg506 : Path 244515447289028152269820856923102276209857326888871443656245333379217017892257871482434325768348548860786890212191813362788507780273854941142275687845013583874986485894291027435595868955593716710250797721960567624033110228 cp505 cp506 :=
  verified cp505 cp506 244515447289028152269820856923102276209857326888871443656245333379217017892257871482434325768348548860786890212191813362788507780273854941142275687845013583874986485894291027435595868955593716710250797721960567624033110228 (by decide +kernel)
def cp507 := entry (gaps 368 (t::(gaps 245 (t::(gaps 55 (t::(gaps 28 (z::(gaps 2 (z::(gaps 38 (t::(gaps 2 (z::(gaps 6 (z::(gaps 2 [f,f,f,z,f,f,z,f,z,f,t,t,f,f,f,t,t,z,t,z,f,t,z,t,f,z,t,t,t,z,z,f,f,z,z,t,z,t,f,f,z,f,t,f,f,f,t,t,f,f,t,f,z,f,t,t,z,z,z,f,f,t,t,z,z,t,t,t,z,f,f,z,f,z,t,t,z,z,t,z,z,t,f,f,z,z,t,z,f,z,t,z,z,z,z,f,t,z,z,z,f,t,t,t,f,t,z,z,z,z,f,z,f,z,t,f,t,t,t,t,f,z,t,f,t,t,z,z,z,f,z,t,t,t,z,z,z,f,z,z,z,z,z,t,z,f,f,z,f,t,f,t,t,t,t,t,t,t,f,z,t,z,z,t,z,t,f,z,z,t,z,f,f,t,z,t,t,t,z,z,f,z,t,z,f,t,t,t,z,f,t,f,t,z,f,z,z,t,t,t,z,z,f,t,z,z,z,t,f,z,z,z,f,t,f,f,t,t,z,f,t,t,f,f,z,f,f,z,t,t,z,z,t,f,t,f,f,f,f,z,z,z,t,t,z,z,z,f,t,f,z,z,f,z,f,z,f,f,t,t,z,f,z,t,t,z,z,z,z,f,z,f,f,z,z,t,f,f,f,z,f,f,t,f,f,f,t,z,t,t,z,z,z,f,z,f,f,z,t,f,z,t,t,z,z,f,z,f,z,t,f,t,z,z,f,z,f,z,z,t,z,f,f,t,z,t,t,z,f,t,t,z,f,f,f,t,z,f,t,t,z,z,f,t,f,f,z,z,z,t,t,z,t,f,t,f,z,f,f,t,z,z,z,t,z,f,t,t,t,t,f,t,t,f,f,f,z,f,f,f,f,t,t,z,f,f,f,f,f,f,z,t,z,t,t,t,z,f,f,t,z,f,t,z,z,z,f,t,f,z,z,f,t,t,t,z,t,t,t,z,z,f,f,z,f,z,t,f,f,t,z,t,t,z,f,f,t,t,f,f,t,t,z,z,t,t,z,z,t,z,t,z,f,f,z,f,z,z,t,f,f,f,t,f,u])))))))))))))))))
theorem leg507 : Path 978061789156112609079283427692409104771443644474939585992714043078152087270843566860677216903865345753495905187023519640683322509882162791819911758051617886396154404588826226764331559465507833552965610883532681508085041320 cp506 cp507 :=
  verified cp506 cp507 978061789156112609079283427692409104771443644474939585992714043078152087270843566860677216903865345753495905187023519640683322509882162791819911758051617886396154404588826226764331559465507833552965610883532681508085041320 (by decide +kernel)
def cp508 := entry (gaps 369 (f::(gaps 246 (t::(gaps 55 (f::(gaps 28 (z::(gaps 2 (z::(gaps 38 (t::(gaps 2 (f::(gaps 6 (t::(gaps 2 [f,f,z,t,z,t,f,t,z,z,t,t,t,f,z,t,f,f,t,z,f,z,z,z,z,t,z,f,f,f,t,z,z,t,z,z,z,t,f,f,z,f,t,f,f,f,z,f,f,t,z,t,f,f,f,z,z,t,f,t,f,z,t,t,t,t,f,t,z,z,z,z,t,z,f,z,t,t,z,t,t,f,f,f,t,f,f,z,f,f,z,f,z,f,z,t,t,f,f,t,z,z,z,t,t,t,z,t,t,t,f,z,f,f,z,f,z,f,t,z,f,f,t,f,z,f,z,t,z,f,z,z,t,z,t,z,z,z,t,f,f,f,z,t,t,t,f,z,f,z,f,t,f,t,t,f,t,f,f,z,z,f,f,t,t,f,t,f,t,t,t,f,z,f,f,z,f,t,z,f,z,f,f,f,f,z,t,f,f,f,f,t,z,t,t,z,t,t,z,z,t,t,f,t,z,f,z,z,f,t,t,z,t,t,t,f,f,t,z,f,f,z,f,z,t,z,z,f,z,t,z,f,t,z,z,z,f,f,z,f,t,t,f,f,t,t,t,f,f,f,t,z,z,f,f,t,f,z,z,f,z,z,f,z,t,z,z,z,z,t,t,z,z,f,t,z,f,t,t,z,z,f,f,t,t,t,z,z,t,f,f,t,t,z,z,t,t,t,z,f,f,t,t,t,t,z,t,z,t,f,f,f,f,z,t,f,z,f,t,t,t,f,t,t,f,z,t,z,t,t,t,f,f,z,z,t,z,f,z,z,f,z,f,z,z,f,t,z,f,z,z,z,t,t,f,z,t,t,z,f,z,z,t,t,f,f,f,z,t,f,t,f,z,t,t,f,f,z,f,f,z,f,z,z,z,t,z,t,f,z,f,t,t,z,f,f,t,t,z,f,f,f,f,z,z,t,f,z,f,f,f,f,t,z,t,z,z,z,f,t,f,t,f,t,f,z,t,t,t,f,t,z,f,f,t,z,z,z,z,f,f,f,z,f,z,z,z,f,f,t,z,t,f,t,f,f,f,z,t,z,z,z,f,f,f,u])))))))))))))))))
theorem leg508 : Path 3912247156624450436317133710769636419017788914819212155338588881873892364785186348373648781445932533324331965059465852948423990406682029643999812657721637157476956023109954324943503530416980491781417526068630873309444048766 cp507 cp508 :=
  verified cp507 cp508 3912247156624450436317133710769636419017788914819212155338588881873892364785186348373648781445932533324331965059465852948423990406682029643999812657721637157476956023109954324943503530416980491781417526068630873309444048766 (by decide +kernel)
def cp509 := entry (gaps 370 (t::(gaps 246 (z::(gaps 55 (z::(gaps 29 (t::(gaps 2 (t::(gaps 38 (t::(gaps 2 (f::(gaps 6 (t::(gaps 2 [f,f,z,t,z,f,f,z,t,t,t,z,t,f,f,t,z,z,f,z,f,z,t,f,f,z,f,z,t,t,t,z,t,f,t,z,t,t,f,z,z,f,f,f,f,z,t,z,z,z,t,f,f,t,t,z,f,t,f,f,t,z,t,z,f,z,t,t,t,f,z,f,z,f,t,f,f,z,t,z,t,t,f,f,z,z,t,t,f,f,z,z,f,z,f,z,z,z,f,f,f,f,f,z,z,t,z,f,z,z,t,z,t,z,f,z,z,f,f,f,z,z,f,t,z,z,f,z,t,z,z,z,z,f,f,t,z,t,z,f,z,z,f,f,f,z,t,z,t,z,z,f,z,t,t,f,f,z,t,z,t,t,t,t,t,f,z,t,z,t,f,f,z,z,t,t,f,z,z,f,f,f,z,t,z,f,f,f,t,t,t,t,f,t,z,f,t,f,z,z,t,t,t,t,f,t,t,f,t,z,f,t,z,t,t,z,t,t,f,f,z,f,z,z,t,t,f,z,z,z,t,z,z,t,t,f,f,z,t,z,t,f,f,z,z,f,t,t,f,z,f,z,z,f,t,f,f,z,z,z,f,f,z,t,t,t,t,t,t,t,t,t,f,z,t,f,t,t,f,t,t,t,t,f,f,t,z,f,f,z,f,t,f,z,z,z,t,z,t,t,f,z,z,t,f,z,f,t,z,z,f,z,f,f,z,f,f,f,t,t,t,f,f,f,z,z,z,z,z,f,z,z,z,z,f,z,z,f,f,f,f,z,f,f,t,f,z,z,z,z,t,t,z,z,t,f,t,t,f,t,f,t,z,t,z,z,f,z,t,t,f,f,z,z,f,z,z,f,z,f,t,f,t,t,z,f,z,t,t,t,z,z,t,f,f,f,t,t,f,t,z,t,z,t,t,z,f,t,f,f,z,z,z,t,t,t,z,f,t,f,f,t,z,t,f,f,t,z,t,t,z,f,f,z,f,f,z,f,f,f,t,f,f,f,t,f,t,z,f,z,f,t,z,f,f,z,z,t,t,t,z,z,f,t,t,z,u])))))))))))))))))
theorem leg509 : Path 15648988626497801745262002998664335885611339887430610259490187561609012430140264153541292675939077268785962065863720285323116922569105432431738287563463147388977961652701117481654284904589140749046145590103553889430285585050 cp508 cp509 :=
  verified cp508 cp509 15648988626497801745262002998664335885611339887430610259490187561609012430140264153541292675939077268785962065863720285323116922569105432431738287563463147388977961652701117481654284904589140749046145590103553889430285585050 (by decide +kernel)
def cp510 := entry (gaps 371 (f::(gaps 247 (f::(gaps 55 (t::(gaps 29 (t::(gaps 2 (t::(gaps 38 (t::(gaps 2 (f::(gaps 6 (t::(gaps 2 [t,t,t,t,f,z,z,z,t,t,z,f,t,f,t,z,z,f,f,z,t,f,t,z,z,f,f,f,f,f,t,z,z,z,z,f,t,f,z,t,t,f,t,z,f,f,t,z,t,f,t,f,t,t,z,t,z,t,f,f,f,f,z,f,z,f,t,z,t,t,t,z,f,z,t,f,f,f,f,f,z,t,f,z,t,t,t,z,f,t,f,f,f,t,t,f,f,t,t,z,z,t,t,z,f,z,f,t,z,f,z,t,t,f,f,f,f,t,t,f,f,t,t,t,z,z,f,f,z,t,t,z,t,f,z,z,z,z,f,z,f,z,z,t,z,f,t,z,z,z,z,z,t,z,t,f,t,t,f,z,f,t,f,t,t,f,f,z,z,f,z,f,f,z,f,t,f,f,t,z,z,f,z,f,t,f,z,z,t,t,t,f,z,z,z,t,z,f,f,z,z,t,z,f,f,t,z,z,z,z,t,f,z,t,f,t,t,z,t,f,z,z,f,t,z,t,f,t,t,f,t,f,z,f,f,z,f,z,z,t,f,z,z,t,t,t,t,t,t,t,f,f,t,z,z,t,z,z,z,t,z,z,f,z,t,t,f,t,t,z,f,t,t,f,f,t,f,f,f,z,f,f,z,z,z,f,z,t,f,f,t,f,z,t,t,z,t,z,f,t,z,t,f,f,t,f,t,t,z,z,t,f,t,f,t,f,f,t,t,t,t,f,z,t,z,f,z,z,z,z,t,f,t,z,f,t,z,z,t,z,z,f,f,t,t,f,t,z,f,f,z,f,t,t,t,t,z,z,z,t,f,z,t,z,t,z,t,t,f,z,t,z,z,f,z,z,z,z,z,z,f,f,t,f,f,f,t,f,z,z,z,f,t,f,t,f,t,t,t,f,f,t,z,z,f,t,t,z,f,t,t,z,t,z,f,t,z,z,t,t,z,t,t,z,f,t,z,t,t,t,t,t,f,t,f,z,f,t,z,z,f,z,z,z,t,t,z,z,f,f,t,t,t,f,t,f,z,t,f,t,z,f,f,z,t,z,z,u])))))))))))))))))
theorem leg510 : Path 62595954505991206981041480150243133751985543777876202676096582280549492691560575374211868253911656210632482468973200047606534287132298177956190965443933176600105351074534446488249947189551127950291260669319613991067309835770 cp509 cp510 :=
  verified cp509 cp510 62595954505991206981041480150243133751985543777876202676096582280549492691560575374211868253911656210632482468973200047606534287132298177956190965443933176600105351074534446488249947189551127950291260669319613991067309835770 (by decide +kernel)
def cp511 := entry (gaps 372 (t::(gaps 248 (f::(gaps 54 (z::(gaps 30 (f::(gaps 2 (t::(gaps 38 (f::(gaps 2 (z::(gaps 6 (t::(gaps 2 [f,f,f,z,f,t,f,t,f,t,f,z,z,f,t,t,z,t,f,t,f,t,t,t,t,f,t,f,z,z,f,t,z,z,t,z,t,t,f,z,z,f,t,t,z,t,t,z,t,t,f,t,f,f,t,t,t,z,f,z,z,t,t,t,f,f,t,t,t,f,z,z,z,z,z,f,z,t,t,z,t,t,t,t,f,z,z,t,t,t,z,t,z,z,f,f,z,t,z,z,f,z,t,f,t,f,z,z,f,t,t,t,z,t,t,t,f,t,f,t,t,z,z,z,f,t,z,t,f,t,f,t,f,t,z,z,z,z,z,z,t,f,t,f,f,z,f,f,f,z,z,z,t,f,f,t,f,z,z,z,t,t,z,z,t,z,f,f,t,f,f,z,f,t,t,t,t,z,z,t,f,z,t,t,f,f,f,f,z,f,t,z,f,t,f,f,f,f,f,z,f,z,f,z,t,t,t,z,z,f,t,t,t,f,t,f,z,t,z,f,f,z,f,z,z,f,t,f,t,f,f,f,z,t,z,z,t,t,z,f,t,f,z,t,z,f,t,z,f,z,t,z,z,z,f,z,z,t,t,z,t,f,z,t,t,f,z,f,t,f,z,z,z,f,t,t,f,t,t,z,z,f,t,f,t,z,f,t,t,t,f,t,f,t,z,f,z,f,z,f,t,t,f,t,t,z,t,f,f,z,z,f,t,z,t,f,t,z,f,z,z,t,t,f,f,t,f,z,z,t,t,f,z,f,t,f,z,z,t,z,f,z,t,z,f,t,f,z,z,f,z,f,t,z,z,t,z,t,f,t,z,f,f,z,t,t,z,z,f,f,z,z,t,f,z,t,t,f,f,f,f,t,f,z,f,t,f,z,f,f,t,z,z,t,z,z,z,z,f,t,f,z,f,f,z,t,t,z,t,t,t,z,t,f,f,z,z,t,z,z,f,f,f,f,t,t,t,f,f,z,t,z,f,t,f,z,f,f,f,f,f,z,z,z,z,z,z,f,z,t,f,f,t,f,f,f,t,t,z,f,z,t,t,f,t,t,z,t,f,u])))))))))))))))))
theorem leg511 : Path 250383818023964827924113665845658856688614731373889859881938091983183337529322478397640898931739248306576709483272631099018450587765175769096508577608479649968674675324651332509185233205773432790404336072841244115669883029280 cp510 cp511 :=
  verified cp510 cp511 250383818023964827924113665845658856688614731373889859881938091983183337529322478397640898931739248306576709483272631099018450587765175769096508577608479649968674675324651332509185233205773432790404336072841244115669883029280 (by decide +kernel)
def cp512 := entry (gaps 373 (f::(gaps 249 (z::(gaps 54 (f::(gaps 30 (z::(gaps 2 (f::(gaps 38 (z::(gaps 2 (f::(gaps 6 (t::(gaps 2 [t,z,f,f,f,t,t,t,z,f,z,z,f,f,f,f,f,f,t,f,f,t,f,f,z,t,z,z,f,f,f,z,z,z,f,t,f,z,t,f,f,z,f,t,t,t,f,t,z,f,f,t,z,f,z,f,z,z,z,t,t,t,f,z,z,t,z,f,t,z,z,f,z,t,f,f,t,f,z,t,f,f,t,z,z,t,z,f,z,f,f,t,z,z,f,z,f,f,z,z,t,z,z,f,f,t,f,f,t,f,f,t,z,f,t,z,f,f,t,t,z,z,t,z,t,f,z,t,f,z,t,f,t,z,f,z,z,f,t,f,t,t,t,f,f,z,z,z,z,z,t,f,f,f,t,t,z,f,f,z,f,t,z,t,f,z,t,f,z,f,t,t,t,z,f,f,f,z,f,z,z,f,t,t,z,z,t,t,f,z,f,t,z,f,t,t,f,z,f,z,f,z,t,t,t,f,t,z,f,f,z,f,t,t,f,f,f,t,t,t,z,f,f,t,t,f,f,f,t,t,t,f,z,z,t,z,z,z,f,f,t,z,t,t,f,z,z,f,z,t,t,t,t,t,z,t,z,z,f,t,t,f,f,z,t,f,f,f,z,t,z,z,f,z,t,z,t,z,t,t,t,t,z,t,z,z,t,z,f,t,t,t,z,f,t,t,f,t,t,f,t,f,t,z,f,z,f,z,f,f,f,f,f,t,z,f,z,z,f,t,z,t,f,z,t,f,f,t,z,f,t,t,f,t,z,t,t,t,f,z,t,z,t,t,z,f,f,t,f,t,t,z,t,f,f,f,t,z,t,f,z,f,f,t,f,f,f,t,z,f,t,z,z,f,f,f,f,z,t,f,z,f,t,f,t,t,f,f,z,z,z,z,f,z,t,t,f,z,t,z,t,f,t,t,z,f,t,z,z,f,z,f,t,t,t,f,z,z,f,t,f,z,t,z,f,f,t,z,z,z,t,z,f,f,f,z,f,z,f,z,z,f,z,z,f,f,t,z,z,t,f,t,z,f,z,z,f,t,z,t,f,t,f,f,f,t,z,z,f,f,u])))))))))))))))))
theorem leg512 : Path 1001535272095859311696402408627321748435131481757944488705304130793718716880370090491357021643049616690353617540040203435804698333950796745166448870521583345179245762611372381783693501115501159471225419209400538228662967731552 cp511 cp512 :=
  verified cp511 cp512 1001535272095859311696402408627321748435131481757944488705304130793718716880370090491357021643049616690353617540040203435804698333950796745166448870521583345179245762611372381783693501115501159471225419209400538228662967731552 (by decide +kernel)
def cp513 := entry (gaps 374 (t::(gaps 249 (t::(gaps 55 (f::(gaps 30 (z::(gaps 2 (z::(gaps 38 (t::(gaps 2 (t::(gaps 6 (z::(gaps 2 [z,t,t,f,z,z,t,z,z,t,t,f,f,f,f,f,z,t,t,f,f,t,t,z,t,t,z,z,t,t,t,z,z,t,f,t,t,z,f,z,t,f,f,t,t,f,z,z,f,t,t,z,t,t,z,t,z,z,z,z,f,z,f,z,t,t,t,f,f,f,t,z,t,z,z,z,t,f,f,f,t,f,t,z,t,z,t,t,t,z,z,f,t,f,t,f,f,f,z,z,z,z,f,f,f,z,z,f,z,f,t,f,z,f,t,z,t,z,f,f,z,f,z,z,f,z,f,f,z,f,t,z,z,z,f,f,z,t,z,f,z,z,t,t,t,z,t,f,z,f,f,f,z,f,t,z,z,z,z,f,t,f,t,z,t,f,z,z,t,t,t,f,f,f,f,t,f,f,z,t,f,z,z,t,f,z,z,z,t,z,f,t,f,t,z,z,t,f,t,f,t,z,f,z,z,z,f,z,t,t,z,t,f,z,f,f,t,f,f,t,f,z,f,z,f,f,z,t,z,z,z,f,z,f,f,z,f,f,f,f,t,t,t,f,z,f,z,t,t,t,f,t,f,t,z,f,z,t,z,t,f,t,t,t,t,z,t,t,f,z,f,z,t,z,f,f,z,t,t,z,f,f,f,f,t,z,t,t,z,z,z,f,z,t,t,t,f,t,z,t,z,f,t,t,z,f,t,z,t,f,z,z,f,z,f,t,z,z,z,f,z,z,f,f,f,f,z,f,z,f,f,z,f,t,z,f,t,f,f,z,z,t,t,f,t,t,t,z,t,t,z,z,t,t,z,t,z,f,f,f,t,z,f,f,z,z,f,t,t,z,f,z,t,f,f,f,t,z,f,t,t,f,f,z,t,f,t,t,z,f,t,t,z,t,f,z,z,z,f,z,f,z,t,t,t,z,f,z,f,z,t,f,t,z,t,f,t,f,t,f,f,z,t,z,t,f,z,t,z,f,f,z,f,z,z,z,f,t,t,f,z,z,f,z,t,z,z,z,z,t,f,z,z,t,f,z,f,z,z,z,f,f,f,z,z,f,z,f,f,t,z,u])))))))))))))))))
theorem leg513 : Path 4006141088383437246785609634509286993670908608037298657661774817765629699600135932838710558334600924679211174762107691191560379706333870578236134285208926467748427395860920596140873252227451317323901954263795471286727904071468 cp512 cp513 :=
  verified cp512 cp513 4006141088383437246785609634509286993670908608037298657661774817765629699600135932838710558334600924679211174762107691191560379706333870578236134285208926467748427395860920596140873252227451317323901954263795471286727904071468 (by decide +kernel)
def cp514 := entry (gaps 375 (f::(gaps 250 (t::(gaps 55 (f::(gaps 30 (f::(gaps 2 (f::(gaps 38 (z::(gaps 2 (t::(gaps 6 (t::(gaps 2 [t,f,z,t,f,z,f,t,f,t,f,z,z,f,z,t,z,t,f,z,z,z,f,t,z,z,f,t,f,t,t,z,t,t,z,f,f,f,f,t,t,z,z,f,t,t,z,z,t,f,t,z,f,f,f,f,t,f,t,t,t,z,z,z,z,z,z,z,z,z,f,t,f,f,z,z,z,t,t,t,z,f,z,t,z,f,t,t,t,z,t,t,t,f,z,f,f,t,z,t,f,t,t,f,z,t,z,z,t,t,f,t,t,f,z,z,t,t,f,z,f,z,t,z,z,t,f,f,f,z,z,t,z,z,z,f,f,f,f,t,z,z,z,z,t,f,t,t,f,z,f,z,z,f,f,t,t,z,z,t,t,t,t,z,z,t,f,t,t,t,t,f,z,z,z,f,t,f,z,z,z,z,t,z,t,f,z,z,z,t,f,z,z,f,t,f,t,z,t,z,f,t,z,t,f,z,t,f,t,z,f,z,f,f,f,f,z,f,z,f,t,t,t,f,z,f,f,f,z,f,f,f,f,t,t,f,z,f,z,t,t,f,t,f,f,z,f,z,z,z,t,f,z,f,z,z,t,z,t,f,z,t,f,z,z,f,t,f,f,z,z,f,z,t,z,f,t,f,f,t,z,f,z,f,z,z,z,t,t,z,f,t,z,t,z,z,t,t,f,z,t,f,f,f,t,f,f,t,z,z,z,f,t,z,t,z,t,z,t,f,f,z,f,f,f,z,t,f,f,z,z,z,f,f,z,z,f,z,z,z,f,f,f,f,z,z,z,f,f,z,t,z,f,z,f,t,t,t,z,z,f,t,z,z,f,z,t,f,f,t,t,f,z,f,t,f,z,t,z,t,t,f,f,f,z,z,t,f,t,t,t,f,z,f,z,f,t,z,t,f,t,z,z,t,f,t,t,f,f,z,z,f,z,t,t,z,f,t,t,t,z,z,t,z,z,z,t,f,t,t,f,t,z,t,z,f,z,f,z,t,t,t,z,f,z,f,z,z,t,f,f,f,z,t,z,t,f,f,z,z,f,t,t,f,z,f,f,f,t,z,z,z,u])))))))))))))))))
theorem leg514 : Path 16024564353533748987142438538037147974614017113154715333487657565653273630479199302228124705100806156634641403648657034739137435370482706134276419376331822067095369526797777504504685699708009478516696044158703484726523688124932 cp513 cp514 :=
  verified cp513 cp514 16024564353533748987142438538037147974614017113154715333487657565653273630479199302228124705100806156634641403648657034739137435370482706134276419376331822067095369526797777504504685699708009478516696044158703484726523688124932 (by decide +kernel)
def cp515 := entry (gaps 376 (t::(gaps 250 (z::(gaps 56 (f::(gaps 30 (z::z::d::f::(gaps 39 (z::(gaps 2 (f::(gaps 6 (f::(gaps 2 [t,z,z,f,z,f,t,t,z,z,f,f,f,z,f,f,t,z,t,t,z,f,z,f,z,t,f,t,t,z,z,f,f,f,z,z,z,f,f,z,f,z,f,f,t,z,t,z,z,f,t,z,f,z,t,z,t,t,t,t,f,z,t,z,z,z,z,t,f,z,t,z,z,f,f,z,t,t,f,f,t,f,f,t,t,f,f,f,f,f,t,f,f,t,f,t,z,f,z,z,z,t,f,z,t,z,f,t,z,t,z,z,f,z,t,f,f,z,t,z,z,t,z,z,z,f,z,z,f,t,f,t,t,f,z,f,t,f,t,z,t,z,z,t,t,t,z,t,t,f,f,t,f,f,t,f,z,z,z,t,f,z,f,z,z,f,t,z,z,t,f,f,t,f,z,t,t,t,t,t,z,z,f,z,t,f,z,f,z,f,f,z,t,z,f,t,f,z,t,z,t,f,z,t,t,z,f,z,f,t,f,t,f,z,t,f,t,t,f,t,t,z,f,t,t,f,t,f,t,t,z,f,t,z,t,t,f,t,f,f,z,f,f,f,t,z,f,t,f,z,t,z,f,f,f,f,t,z,t,t,f,z,z,z,f,f,t,z,z,z,t,z,t,f,f,z,f,z,z,z,t,z,t,t,z,z,z,t,z,z,z,t,t,t,f,f,t,t,t,t,f,z,f,t,t,z,f,z,f,z,f,f,f,t,z,z,t,t,f,f,z,t,f,f,f,t,t,z,z,f,f,f,z,z,t,f,f,z,z,f,f,f,t,t,z,f,z,f,z,z,f,t,z,z,t,t,f,z,t,f,f,t,f,f,z,f,z,t,t,t,t,f,z,t,t,t,f,f,f,f,t,f,f,t,t,t,t,t,t,t,f,f,t,t,z,z,t,z,f,f,t,t,f,t,t,t,t,f,z,f,f,f,z,f,f,z,t,f,z,f,f,t,f,z,f,t,f,t,z,z,f,t,t,z,z,z,f,t,t,t,f,f,z,t,t,t,z,z,f,z,f,t,f,t,t,t,z,z,t,z,f,z,t,f,t,f,t,t,z,z,f,z,t,f,u])))))))))))))))
theorem leg515 : Path 64098257414131804020176755316906272032038348121846124113440672364505280592089898142283351062199129093120555102921759411480473436835999501303353706526639208152676956989302655060181572439018280518381064072942390844850747230652890 cp514 cp515 :=
  verified cp514 cp515 64098257414131804020176755316906272032038348121846124113440672364505280592089898142283351062199129093120555102921759411480473436835999501303353706526639208152676956989302655060181572439018280518381064072942390844850747230652890 (by decide +kernel)
def cp516 := entry (gaps 377 (f::(gaps 251 (f::(gaps 56 (t::(gaps 30 (z::z::d::t::(gaps 39 (f::(gaps 2 (t::(gaps 6 (f::(gaps 2 [f,f,f,f,z,f,f,f,z,z,t,t,z,f,z,t,f,z,t,z,z,t,f,f,f,t,z,f,f,t,z,t,t,t,f,z,t,f,t,z,f,t,t,f,t,f,z,z,z,f,t,t,t,f,t,f,f,t,z,z,t,t,z,t,t,f,t,z,t,t,z,t,t,t,z,z,z,f,t,t,t,t,f,t,t,z,f,t,z,z,f,t,z,t,f,t,f,z,t,t,f,t,z,t,z,z,t,f,f,z,z,z,f,f,f,t,z,f,f,t,z,f,t,z,z,t,z,t,t,z,t,z,t,z,z,f,t,z,z,t,t,f,f,z,z,f,z,f,t,z,z,f,z,z,t,t,z,t,f,z,f,t,t,t,z,z,t,z,t,t,z,f,t,t,t,f,z,t,f,f,t,z,z,t,z,t,t,t,z,t,f,f,t,f,z,z,f,z,z,z,f,z,t,z,z,t,f,z,t,f,f,z,z,z,z,f,z,z,t,z,t,f,t,f,z,f,z,z,z,f,t,t,z,z,t,z,t,f,t,t,z,f,t,t,t,f,f,f,t,t,t,t,z,t,t,z,f,f,t,z,f,z,z,f,f,t,t,t,z,f,z,t,z,z,t,z,t,z,z,t,z,f,z,z,z,f,z,t,f,z,f,z,f,t,z,f,f,z,f,z,f,t,t,t,z,z,z,f,t,z,t,t,z,z,f,f,f,f,z,f,t,t,z,t,f,f,t,z,f,z,z,f,f,f,t,f,z,f,z,t,t,f,z,t,t,t,f,f,t,f,t,t,f,t,t,z,f,z,f,f,z,z,z,f,f,f,t,z,f,f,z,t,z,z,f,f,f,t,f,f,f,f,f,z,z,t,z,t,f,z,f,z,f,z,z,z,f,z,z,z,t,f,t,f,f,f,z,t,t,z,z,z,f,z,t,f,t,f,z,z,z,t,z,z,t,t,z,z,z,t,z,f,f,f,f,f,z,f,z,z,t,t,f,t,t,z,z,f,z,f,t,t,z,f,t,t,z,f,t,t,f,f,t,z,f,f,f,t,z,f,f,f,t,z,f,u])))))))))))))))
theorem leg516 : Path 256393029656524024152314022432382768261735672156611759233252731559913308438532693502504256490592420839064209900007286488544035012257059751519621313017692229983654838167156566017711989051160830151509792582303733793998997689469290 cp515 cp516 :=
  verified cp515 cp516 256393029656524024152314022432382768261735672156611759233252731559913308438532693502504256490592420839064209900007286488544035012257059751519621313017692229983654838167156566017711989051160830151509792582303733793998997689469290 (by decide +kernel)
def cp517 := entry (gaps 378 (t::(gaps 252 (f::(gaps 56 (t::(gaps 29 (z::(gaps 2 (f::(gaps 39 (z::(gaps 2 (t::(gaps 6 (f::(gaps 2 [t,z,f,z,t,z,t,t,f,z,t,z,t,t,t,t,f,t,t,z,z,z,t,f,z,t,t,t,f,f,z,t,z,f,t,t,z,t,z,z,f,z,t,z,z,z,t,z,z,f,f,z,f,z,z,t,f,t,z,t,t,f,z,z,t,f,t,f,f,t,f,z,z,z,f,t,z,t,z,z,f,z,f,t,z,f,z,z,f,z,z,f,f,z,f,z,f,t,t,z,t,z,t,t,f,z,f,t,f,t,z,z,t,f,t,t,f,z,f,f,t,f,t,z,f,f,t,f,t,z,f,t,f,z,f,z,f,z,f,f,z,z,z,z,f,t,t,z,z,f,t,t,z,f,z,f,z,z,z,f,f,z,t,t,f,t,z,z,t,z,z,f,f,f,f,t,z,f,t,t,t,z,z,z,f,z,t,t,t,t,z,t,f,t,t,t,f,t,f,t,z,z,z,f,f,t,f,z,t,f,t,z,z,z,t,z,f,z,f,z,t,f,z,z,t,z,t,t,f,z,z,f,f,t,t,f,f,z,f,f,t,f,z,t,f,z,z,f,t,t,t,t,t,t,f,f,t,z,z,t,f,t,t,f,t,z,f,t,z,z,z,t,z,z,f,f,z,t,z,f,f,z,t,f,t,z,f,t,t,f,t,t,z,z,t,t,t,t,t,f,z,z,z,t,t,z,f,z,f,t,z,t,f,z,t,t,f,t,z,t,z,t,z,t,t,z,f,z,t,z,f,t,f,z,f,t,t,z,f,z,t,z,t,t,z,z,t,z,t,t,t,f,z,z,z,z,t,t,t,t,f,t,f,f,f,t,f,f,f,f,t,t,z,f,z,f,t,t,t,f,z,z,f,f,f,f,z,t,t,t,z,f,f,t,t,f,t,f,f,z,z,z,t,f,t,f,t,t,f,t,f,z,z,z,t,z,f,t,z,t,z,z,t,f,t,z,z,z,z,z,t,t,f,z,z,f,f,t,t,z,t,z,f,f,z,t,z,f,z,f,f,f,z,t,z,t,z,t,z,t,f,z,f,z,t,t,t,z,z,t,t,t,z,z,t,z,u])))))))))))))))))
theorem leg517 : Path 1025572118626057793468540103706623234656613307280644202814197835181647002716657050406632135574729900995132229818169645156375974109222201759747541139069718719278781960436060594829725339395987440728137979674398337841712641886652752 cp516 cp517 :=
  verified cp516 cp517 1025572118626057793468540103706623234656613307280644202814197835181647002716657050406632135574729900995132229818169645156375974109222201759747541139069718719278781960436060594829725339395987440728137979674398337841712641886652752 (by decide +kernel)
def cp518 := entry (gaps 379 (f::(gaps 253 (z::(gaps 56 (t::(gaps 29 (z::(gaps 2 (t::(gaps 39 (z::(gaps 2 (f::(gaps 6 (t::(gaps 2 [t,t,t,z,z,t,f,t,z,t,f,t,t,z,z,f,f,z,z,t,t,f,f,f,z,f,f,t,t,t,z,z,t,z,f,z,t,t,t,f,f,z,t,t,f,f,z,f,f,f,t,t,t,f,f,f,f,f,f,z,t,f,f,f,f,t,f,t,f,f,z,f,z,z,z,f,f,z,f,z,t,z,f,f,z,t,f,t,z,t,t,z,z,f,z,t,f,f,z,t,t,f,t,z,z,z,t,z,t,f,f,t,f,t,f,f,t,t,f,t,t,z,z,t,t,f,t,f,f,f,z,t,f,z,z,z,z,f,f,t,t,f,t,z,f,f,t,z,f,f,f,t,t,t,t,f,f,t,z,f,f,f,f,z,z,t,t,t,t,t,t,t,t,z,t,t,f,z,f,t,f,f,t,z,f,f,t,f,f,z,f,t,f,z,z,f,z,z,t,f,z,t,f,z,f,z,z,f,t,f,z,f,z,f,f,f,f,t,t,t,t,z,t,f,z,t,f,t,z,z,f,t,t,t,f,z,f,t,f,t,t,z,t,t,t,z,z,t,f,t,t,t,f,t,f,f,f,f,z,f,z,t,f,t,f,z,f,z,z,t,f,f,z,z,z,f,t,f,t,z,f,z,z,t,z,z,t,z,f,f,t,z,z,f,f,t,t,z,f,t,f,z,f,f,z,z,z,f,t,t,z,z,t,f,z,t,z,f,t,z,z,z,z,t,z,f,t,f,t,f,t,f,z,z,t,f,t,t,f,t,t,f,t,f,t,f,t,t,z,z,f,f,f,t,z,t,f,t,z,z,t,z,z,f,t,z,t,f,t,f,f,t,f,t,z,z,z,f,f,z,z,f,t,f,z,t,t,f,z,z,z,t,t,f,f,z,z,t,f,t,f,t,t,z,z,z,t,t,f,z,t,t,t,f,f,t,f,f,f,f,z,t,f,f,f,t,z,t,t,z,f,t,z,z,f,t,f,f,z,f,z,t,f,t,t,z,t,f,z,f,z,t,f,t,t,t,t,t,t,t,z,t,f,f,t,f,t,z,f,t,f,t,z,f,t,t,t,f,u])))))))))))))))))
theorem leg518 : Path 4102288474504192870733444428803585100236123847776773977137978249668581779829154478023143651911279821619404309490791550108096601895191113159721159553558324003686231626005688689020905056337622663095118000899282816172132699937440956 cp517 cp518 :=
  verified cp517 cp518 4102288474504192870733444428803585100236123847776773977137978249668581779829154478023143651911279821619404309490791550108096601895191113159721159553558324003686231626005688689020905056337622663095118000899282816172132699937440956 (by decide +kernel)
def cp519 := entry (gaps 380 (t::(gaps 253 (t::(gaps 57 (f::(gaps 29 (t::(gaps 2 (z::(gaps 39 (f::(gaps 2 (t::(gaps 6 (z::(gaps 2 [t,t,z,f,f,t,f,f,z,z,f,z,z,z,t,t,t,z,z,t,f,f,z,z,t,f,z,z,t,z,z,f,f,f,t,z,t,f,f,t,f,f,f,t,f,t,t,t,f,z,z,z,f,f,t,t,f,t,z,f,f,t,f,z,f,t,f,t,z,f,t,z,t,t,z,z,t,f,z,t,t,z,z,z,t,f,t,z,z,z,t,f,t,z,t,z,z,f,f,z,z,f,f,z,z,f,z,t,f,f,f,z,z,f,t,z,z,z,f,t,f,z,z,f,z,t,f,t,t,t,t,z,z,f,z,f,z,z,f,t,t,f,t,t,z,t,t,z,z,f,f,f,z,t,t,z,z,z,z,z,f,f,z,f,f,t,t,z,f,t,t,f,z,t,f,z,f,t,z,f,f,t,z,f,t,f,t,t,z,f,f,t,f,f,t,z,z,z,f,f,z,t,t,t,t,f,t,z,f,z,z,f,f,t,t,t,t,f,f,f,f,z,t,f,t,t,z,f,z,z,f,f,f,z,f,z,f,f,t,t,z,z,z,t,f,t,z,z,t,f,t,t,z,f,f,f,z,f,f,z,f,z,z,t,f,t,z,f,z,z,t,t,t,t,f,t,z,z,f,t,z,z,f,z,t,z,t,t,z,t,f,f,z,f,f,f,t,f,z,f,z,t,t,f,z,z,f,z,f,f,f,f,z,z,z,z,t,f,t,z,f,z,z,f,f,t,z,f,f,z,t,t,f,f,t,f,f,f,f,t,t,z,f,f,z,t,f,t,f,t,t,f,f,t,z,t,z,t,f,f,t,f,t,f,t,t,z,t,z,z,f,f,t,f,t,t,t,t,z,z,f,f,f,z,z,t,t,z,f,f,t,f,f,t,t,z,t,t,f,f,t,z,z,f,z,t,t,f,f,f,z,t,f,z,z,f,f,f,f,f,t,z,z,f,z,z,z,t,f,f,f,f,t,f,f,f,z,f,z,t,f,f,z,f,z,t,t,z,f,f,t,f,z,f,t,t,t,t,t,t,z,z,f,z,f,f,f,z,t,z,f,f,z,t,z,t,t,f,f,u])))))))))))))))))
theorem leg519 : Path 16409153898016771482933777715214340400873207256456749108260644692335260067365161216666815858729819403385441063475532440435185059298411076234412605207305424074821285317116598805518395030486630357088278771658616024557404039648644430 cp518 cp519 :=
  verified cp518 cp519 16409153898016771482933777715214340400873207256456749108260644692335260067365161216666815858729819403385441063475532440435185059298411076234412605207305424074821285317116598805518395030486630357088278771658616024557404039648644430 (by decide +kernel)
def cp520 := entry (gaps 381 (f::(gaps 254 (t::(gaps 57 (t::(gaps 29 (f::(gaps 2 (t::(gaps 39 (z::(gaps 2 (f::(gaps 6 (f::(gaps 2 [t,t,z,t,f,t,t,t,f,f,f,z,t,f,t,z,z,f,z,f,t,t,f,z,f,t,z,f,f,t,f,f,f,f,f,f,t,t,f,f,t,f,t,t,z,t,z,z,z,z,t,f,z,t,f,z,z,t,z,z,t,z,f,t,t,t,t,f,z,t,f,z,z,z,f,f,t,f,f,f,z,z,z,t,f,f,f,f,t,z,f,f,f,f,f,f,t,z,f,z,z,t,t,f,f,t,f,f,z,z,t,z,t,f,f,f,t,f,z,t,t,f,t,z,f,z,z,z,z,z,t,f,f,t,t,t,f,t,f,t,t,z,t,f,t,t,t,z,z,t,t,f,f,f,f,z,t,f,z,f,z,z,f,f,t,z,z,f,z,z,z,z,z,z,t,t,t,z,f,t,z,z,t,f,t,f,t,z,f,t,z,z,t,z,f,t,t,z,t,t,z,f,z,t,z,z,f,f,z,f,f,t,z,t,z,t,f,z,z,t,z,t,f,f,t,f,t,f,z,f,t,t,z,z,f,f,t,t,t,f,z,f,z,t,t,t,t,f,z,f,f,t,t,f,t,z,t,t,f,z,f,t,t,t,z,f,t,f,f,f,z,f,z,t,z,z,f,z,f,t,f,t,f,t,f,t,t,f,t,t,f,f,f,f,f,z,f,t,z,t,z,t,t,z,f,z,t,z,t,f,z,z,z,z,f,z,f,z,z,f,t,f,z,z,f,f,z,t,t,z,z,z,f,f,f,t,z,t,t,f,t,t,f,t,z,z,f,f,t,t,z,f,t,t,z,t,t,z,t,z,f,z,z,t,z,t,f,f,t,t,f,t,f,f,z,f,t,f,t,t,f,t,z,f,f,f,t,t,z,z,z,f,z,t,f,t,f,t,t,z,t,t,f,f,z,f,t,f,z,t,t,t,t,z,z,f,t,z,f,f,f,f,z,t,f,t,t,z,z,f,t,z,z,t,z,f,f,t,t,t,z,t,f,f,t,z,f,z,f,t,f,z,t,f,z,t,t,t,t,t,z,f,f,f,f,t,t,f,t,t,f,t,f,t,t,t,f,f,z,f,u])))))))))))))))))
theorem leg520 : Path 65636615592067085931735110860857361603421540891176649632751310463001973217509188171241504686003977730449588079414385882865110375623596673090328249542137309328759115796945306517560653703050050084527260405771945982515207330745811634 cp519 cp520 :=
  verified cp519 cp520 65636615592067085931735110860857361603421540891176649632751310463001973217509188171241504686003977730449588079414385882865110375623596673090328249542137309328759115796945306517560653703050050084527260405771945982515207330745811634 (by decide +kernel)
def cp521 := entry (gaps 382 (t::(gaps 254 (z::(gaps 58 (z::(gaps 28 (z::(gaps 2 (z::(gaps 40 (z::(gaps 2 (z::(gaps 6 (z::(gaps 2 [f,f,z,z,z,t,z,z,f,t,t,t,f,t,z,f,f,f,f,z,z,z,t,z,f,t,f,z,z,f,t,t,t,f,t,z,z,z,z,t,z,z,t,z,z,z,t,f,z,t,z,f,f,t,f,z,t,t,t,z,t,f,t,t,f,z,f,f,t,z,f,z,f,f,f,t,t,z,f,t,f,z,z,t,t,t,z,z,z,z,f,t,f,f,z,f,t,f,f,z,f,t,t,t,t,t,t,t,f,f,f,t,f,f,t,t,f,f,f,f,f,f,z,z,z,t,t,z,z,f,t,z,t,f,t,f,z,t,z,f,f,f,f,z,z,t,z,z,t,t,z,f,t,t,t,f,f,f,f,t,z,t,z,f,z,t,z,z,z,z,f,t,z,z,t,z,f,z,z,z,z,z,f,t,z,f,z,t,t,z,t,t,t,t,t,f,t,t,z,f,f,z,t,z,f,t,f,f,t,z,z,t,z,t,t,f,f,f,f,t,f,z,f,t,z,z,t,f,f,f,t,f,z,z,t,z,t,f,z,f,z,f,f,t,z,f,t,t,z,t,t,z,f,f,f,f,z,z,f,f,f,f,f,z,f,t,t,z,z,f,z,f,t,f,f,t,f,z,f,t,t,t,f,t,z,f,t,f,z,t,t,f,t,t,f,t,f,f,f,z,t,t,t,t,z,f,z,t,z,z,z,f,f,t,f,f,z,f,t,f,z,f,t,t,t,t,f,t,f,t,f,f,z,z,z,t,z,t,f,t,f,f,f,f,t,f,f,t,f,z,t,f,t,z,f,t,f,f,f,z,t,z,t,t,f,t,f,f,z,f,t,f,t,z,f,z,z,z,z,f,t,f,f,f,z,t,f,f,t,f,t,z,f,z,z,z,z,t,z,f,f,f,t,z,f,z,f,f,t,f,t,t,f,t,z,f,z,f,z,f,z,f,f,z,f,z,t,t,z,t,t,z,z,z,z,z,t,f,z,z,f,t,z,z,t,f,f,f,z,z,t,f,t,z,t,t,f,t,t,t,z,t,t,t,t,z,t,f,f,t,f,f,f,f,t,t,f,z,t,f,z,u])))))))))))))))))
theorem leg521 : Path 262546462368256903855579935617920972013870816592224044338522918871970828784566280338682328156918430191871726133574292378739502674404356547717510709028847674931278447968517588565284396023126011488333697309948645516335258758182603230 cp520 cp521 :=
  verified cp520 cp521 262546462368256903855579935617920972013870816592224044338522918871970828784566280338682328156918430191871726133574292378739502674404356547717510709028847674931278447968517588565284396023126011488333697309948645516335258758182603230 (by decide +kernel)
def cp522 := entry (gaps 383 (f::(gaps 255 (f::(gaps 58 (f::(gaps 28 (t::(gaps 2 (f::(gaps 40 (f::(gaps 2 (t::(gaps 6 (t::(gaps 2 [t,z,z,f,t,f,t,f,f,f,t,z,f,z,f,t,z,z,f,z,z,z,z,t,t,f,z,t,t,z,f,t,f,f,t,f,z,f,t,f,f,t,t,z,f,z,f,f,f,f,z,z,t,z,f,f,f,z,z,z,f,z,t,t,z,f,t,t,t,f,t,t,t,z,z,t,t,z,f,t,t,f,f,z,f,z,t,f,t,f,t,f,f,t,f,z,f,z,f,f,f,z,t,f,f,f,f,f,t,f,t,z,t,f,f,z,z,f,z,z,z,t,z,f,z,f,z,f,z,f,t,z,t,f,t,t,f,z,f,f,t,t,t,z,t,f,t,f,z,t,z,t,t,t,f,t,f,f,t,t,z,t,z,z,f,z,t,f,z,t,t,t,t,t,z,z,f,z,f,f,z,z,t,t,t,f,f,z,t,f,f,t,z,f,z,f,f,t,f,z,f,z,t,t,f,t,t,z,z,z,t,t,z,f,z,f,t,f,f,f,t,t,t,t,z,z,f,t,z,z,z,t,z,t,z,z,t,f,z,z,t,t,t,z,t,z,z,z,t,z,t,z,f,t,t,z,t,f,z,f,t,z,t,t,f,z,f,z,f,t,t,z,f,z,t,t,f,f,f,t,z,f,t,t,t,f,z,f,f,t,t,t,z,t,z,t,f,f,f,t,f,f,z,t,t,f,t,f,z,z,f,f,z,z,t,z,f,f,t,f,t,f,z,f,f,z,t,f,f,z,t,f,f,f,z,z,z,t,z,t,f,t,t,t,t,f,z,f,t,z,f,z,z,t,t,t,z,f,f,t,t,f,f,t,z,f,t,f,f,z,f,f,t,z,f,z,z,t,f,t,z,f,f,t,t,f,f,t,t,f,z,z,t,t,t,f,f,t,z,t,z,t,f,z,f,z,t,t,z,z,t,t,z,z,z,t,f,t,t,t,f,t,f,t,f,z,t,z,z,f,f,f,z,f,z,f,f,f,z,f,f,t,t,z,z,t,t,t,z,z,z,z,f,z,z,t,f,f,t,t,z,z,t,t,t,z,z,f,z,f,f,z,z,z,f,t,f,t,t,z,t,t,f,u])))))))))))))))))
theorem leg522 : Path 1050185849473016175550959234646175413655667919396413623161609352507846251052794649008445622040576240037560278350213477886723357830312808531338955081768038483239536517426637582695772702119152978053880801706120236801245602104664394558 cp521 cp522 :=
  verified cp521 cp522 1050185849473016175550959234646175413655667919396413623161609352507846251052794649008445622040576240037560278350213477886723357830312808531338955081768038483239536517426637582695772702119152978053880801706120236801245602104664394558 (by decide +kernel)
def cp523 := entry (gaps 384 (t::(gaps 256 (f::(gaps 57 (z::(gaps 29 (t::(gaps 2 (f::(gaps 39 (z::(gaps 3 (f::(gaps 5 (z::(gaps 3 [f,z,f,t,t,z,t,f,f,z,z,z,t,z,t,z,f,z,t,t,f,f,z,f,t,z,z,z,f,f,t,z,t,f,f,f,z,z,t,t,z,z,f,z,z,t,z,z,f,f,t,f,z,z,t,z,z,z,t,f,f,t,t,f,z,f,t,t,f,z,z,z,f,t,z,z,z,t,t,t,t,f,z,z,t,z,z,f,z,z,t,f,f,t,z,z,t,t,f,t,z,t,t,f,f,z,z,z,t,z,t,f,t,t,f,t,t,t,t,t,z,t,f,t,t,z,t,z,t,f,f,f,z,z,f,z,z,z,z,f,t,f,f,z,t,z,f,f,f,f,f,t,z,z,t,t,z,t,f,t,z,z,t,f,t,z,t,f,f,t,z,z,f,t,f,t,t,t,z,t,t,f,t,t,f,f,z,f,z,t,t,f,z,z,z,f,z,f,z,t,z,f,z,t,z,f,t,z,f,t,t,f,z,z,t,f,z,t,z,z,t,f,t,f,f,f,f,f,f,z,t,t,f,z,z,f,z,f,f,z,z,z,t,z,t,f,z,f,z,z,z,z,f,z,t,f,z,t,f,z,z,f,t,t,f,t,z,f,f,f,z,z,z,f,f,z,t,t,t,t,f,z,f,z,t,f,t,f,f,z,z,f,z,z,t,z,f,f,f,f,z,z,z,t,z,f,t,z,z,z,t,t,t,t,t,t,z,t,t,f,f,f,t,z,f,t,t,z,z,f,z,t,t,z,t,f,z,f,t,z,f,z,t,t,f,t,t,f,f,f,z,f,t,z,t,f,z,z,f,f,t,z,t,f,t,f,f,t,t,z,t,t,f,z,f,z,z,f,t,t,z,t,z,z,z,f,f,z,f,t,f,z,t,t,f,z,t,f,f,z,f,t,f,t,z,z,z,t,z,z,z,t,t,t,t,f,z,t,z,f,t,t,z,t,f,f,t,f,z,t,f,z,f,t,f,t,f,z,z,t,t,t,f,z,t,z,f,t,t,z,f,t,z,f,z,t,z,z,f,t,z,f,t,f,t,z,f,f,f,f,t,f,z,z,f,z,f,f,t,z,z,t,f,f,u])))))))))))))))))
theorem leg523 : Path 3636384969277952400674620041878827524535374442096889650714639092857276622491213718883516090606797601690950778864751583009132874465470132293915366596975175473669127907731908061797182952026850916605015556810501625499585401047484467640 cp522 cp523 :=
  verified cp522 cp523 3636384969277952400674620041878827524535374442096889650714639092857276622491213718883516090606797601690950778864751583009132874465470132293915366596975175473669127907731908061797182952026850916605015556810501625499585401047484467640 (by decide +kernel)
def cp524 := entry (gaps 385 (f::(gaps 257 (z::(gaps 57 (f::(gaps 29 (z::(gaps 2 (z::(gaps 39 (f::(gaps 3 (t::(gaps 5 (z::(gaps 3 [t,z,f,f,f,f,f,f,z,f,z,z,f,z,t,z,t,z,z,t,z,f,t,z,t,t,t,t,z,t,z,f,f,z,z,z,f,f,f,f,z,t,t,f,z,f,z,f,f,z,f,z,z,f,f,t,t,t,t,t,f,z,z,z,z,f,t,f,f,f,f,f,t,f,z,z,z,t,f,f,f,t,t,z,f,z,z,t,z,f,f,t,f,f,t,f,t,t,z,z,f,t,z,t,f,f,z,t,t,t,z,t,t,z,t,f,z,t,t,f,z,z,t,t,z,f,t,f,t,f,f,z,z,z,t,t,f,f,z,f,t,z,z,z,f,t,z,z,f,t,t,f,t,t,t,t,t,f,t,t,t,t,t,f,f,f,f,z,z,t,t,t,f,z,t,t,t,z,t,f,t,f,t,z,t,z,z,f,f,f,f,z,t,z,t,z,t,f,f,f,f,t,f,z,t,z,t,t,f,f,z,f,t,f,z,z,f,f,z,t,t,f,f,f,t,f,f,z,f,z,t,z,z,f,f,f,t,z,z,f,z,z,f,z,t,t,f,t,t,z,z,z,z,f,t,f,t,z,z,f,z,t,t,t,f,f,t,f,t,z,z,z,f,z,f,z,z,f,t,f,z,f,t,t,f,z,f,f,t,f,f,t,z,z,f,z,t,z,f,z,f,z,f,f,f,f,f,t,f,t,t,f,z,t,z,z,z,z,f,t,z,z,f,t,z,f,t,z,f,z,t,z,f,f,z,t,t,z,z,f,t,z,t,f,z,t,t,f,f,f,z,f,t,f,z,z,t,f,t,t,z,t,f,f,z,f,f,t,f,t,z,t,t,t,z,z,z,z,t,z,f,z,f,z,f,z,z,f,z,f,z,t,t,t,z,f,f,f,f,t,t,t,f,f,t,t,z,t,t,t,z,t,z,f,t,f,t,z,f,z,f,z,z,f,f,t,z,z,t,z,z,z,f,f,f,t,z,z,t,t,f,f,f,t,z,f,f,z,f,z,z,z,z,t,f,t,t,z,f,z,z,t,z,f,f,z,t,t,t,t,z,f,t,z,f,f,f,t,z,z,f,t,z,z,f,u])))))))))))))))))
theorem leg524 : Path 13981181448497697301169263270809435968054200532898793760926758054254998108244889998383797964871683048304512780922902413473780151446885958451264748203655156236529803430451639140716393977564039233513184908008218823586250796526507570536 cp523 cp524 :=
  verified cp523 cp524 13981181448497697301169263270809435968054200532898793760926758054254998108244889998383797964871683048304512780922902413473780151446885958451264748203655156236529803430451639140716393977564039233513184908008218823586250796526507570536 (by decide +kernel)
def cp525 := entry (gaps 386 (t::(gaps 257 (t::(gaps 58 (z::(gaps 29 (z::(gaps 2 (f::(gaps 39 (z::(gaps 3 (z::(gaps 5 (t::(gaps 3 [z,f,f,z,t,f,t,z,t,z,f,f,t,t,z,t,z,z,f,t,z,z,z,f,z,z,t,f,t,z,f,t,f,f,t,z,t,f,z,z,z,z,t,f,t,f,t,t,t,t,z,t,t,f,z,f,t,t,t,z,t,t,f,f,f,f,z,f,f,f,z,t,f,f,f,z,z,f,z,z,t,t,f,f,f,f,z,t,f,t,z,z,t,z,t,z,z,t,f,z,f,f,t,t,z,f,t,f,f,f,f,f,z,f,t,f,z,f,f,f,t,t,f,z,z,f,t,z,f,f,f,t,z,t,t,z,f,z,t,z,z,f,t,z,z,z,t,z,t,f,f,z,z,f,f,t,z,t,f,z,z,t,t,z,t,f,z,t,t,t,f,t,f,f,z,z,z,f,z,z,f,z,z,z,t,t,f,f,z,t,z,t,f,f,t,z,t,t,f,f,z,z,f,t,f,f,z,t,f,f,t,z,t,z,t,t,f,f,z,t,f,f,f,f,t,z,f,z,z,z,f,f,z,z,f,f,z,f,t,t,t,z,t,z,f,z,f,t,z,f,f,z,t,z,z,t,f,f,z,z,f,z,f,z,t,z,z,f,f,f,t,t,f,z,z,z,f,z,z,z,f,z,f,z,f,t,f,t,t,z,f,t,t,z,z,t,t,z,z,t,z,f,t,f,f,t,z,z,t,z,z,t,z,t,z,f,t,t,t,z,z,f,f,t,f,t,z,z,t,z,z,f,f,z,t,z,t,t,z,t,z,t,t,z,f,z,t,f,f,f,z,f,t,t,t,t,f,f,t,t,z,t,t,z,f,f,z,t,z,z,f,z,z,z,z,z,z,t,z,f,t,f,t,z,t,z,f,z,z,t,z,t,f,z,z,f,f,z,f,f,z,t,t,z,z,f,f,z,t,f,f,z,t,z,z,f,f,f,z,z,t,t,t,f,t,t,t,t,f,z,z,f,z,z,z,t,t,f,z,t,f,t,t,z,f,z,t,f,z,f,f,t,t,f,z,f,t,z,t,f,z,t,t,f,t,f,t,f,t,t,z,t,z,z,t,t,t,z,z,f,f,z,z,f,f,z,u])))))))))))))))))
theorem leg525 : Path 55924725793990789204677053083237743872143803081713219920208773471328787771781268337419214900597465112931662721016270674642114927378984614317788400368876610529373398563776770166693217633193197692456550123648246222593401510720852810164 cp524 cp525 :=
  verified cp524 cp525 55924725793990789204677053083237743872143803081713219920208773471328787771781268337419214900597465112931662721016270674642114927378984614317788400368876610529373398563776770166693217633193197692456550123648246222593401510720852810164 (by decide +kernel)
def cp526 := entry (gaps 387 (f::(gaps 258 (t::(gaps 58 (f::(gaps 29 (f::(gaps 2 (t::(gaps 39 (t::(gaps 3 (f::(gaps 5 (t::(gaps 3 [t,t,t,z,z,z,f,t,z,t,f,f,t,f,z,f,z,t,t,z,t,f,f,t,z,z,t,z,f,t,t,z,f,t,t,f,f,f,f,z,f,f,f,t,f,t,f,z,z,z,f,z,t,f,f,z,t,t,t,z,z,t,t,t,t,z,t,z,f,t,z,z,f,f,t,f,t,z,z,t,f,t,t,f,z,z,t,f,z,f,t,z,t,t,t,f,t,f,z,t,t,f,z,z,z,t,t,f,f,t,f,f,t,z,f,z,t,t,z,z,t,t,t,z,f,f,f,z,z,t,f,z,z,z,f,f,t,t,t,t,t,t,t,t,z,t,t,f,z,t,f,z,f,f,t,z,f,z,t,t,f,t,f,f,f,z,z,z,z,t,z,z,t,t,z,t,t,t,t,t,f,f,f,z,t,t,z,t,t,f,f,f,z,z,z,t,t,z,f,t,f,z,f,z,f,f,z,f,z,z,f,t,z,t,z,f,z,t,f,z,f,f,z,z,t,t,t,z,f,z,t,t,f,t,z,f,f,f,t,f,t,f,t,t,f,z,f,f,f,t,t,f,f,t,z,z,f,f,f,t,z,t,z,t,t,t,t,z,t,z,t,f,t,f,t,f,f,z,z,t,t,t,f,t,z,z,f,f,f,z,z,t,f,z,z,z,t,f,t,t,f,f,f,z,t,z,f,z,z,t,f,t,z,t,z,t,t,f,f,f,f,f,t,t,t,f,z,f,t,f,f,t,f,t,t,z,z,f,z,f,z,t,f,z,f,t,t,z,f,f,z,f,t,z,z,t,f,f,t,t,z,t,z,f,f,t,t,z,t,t,f,f,f,z,t,f,t,z,f,z,f,f,t,t,z,t,t,z,t,t,f,t,z,z,z,z,f,t,t,t,t,f,t,z,z,z,z,t,t,t,z,t,f,f,z,f,t,z,z,t,t,t,f,t,f,f,t,f,f,z,z,t,z,f,z,z,f,t,z,z,f,z,t,z,z,z,t,z,f,f,z,z,t,f,t,f,z,z,z,f,t,t,f,f,f,f,f,f,f,t,z,z,z,f,t,f,t,z,f,f,t,f,z,f,t,f,t,f,u])))))))))))))))))
theorem leg526 : Path 223698903175963156818708212332950975488502213276970924557336835139623946425926781693560882643500593371440262481389737617031086972735636257571458008375387024098510258234394584620701476688433647259404745411602615655524103976396229272506 cp525 cp526 :=
  verified cp525 cp526 223698903175963156818708212332950975488502213276970924557336835139623946425926781693560882643500593371440262481389737617031086972735636257571458008375387024098510258234394584620701476688433647259404745411602615655524103976396229272506 (by decide +kernel)
def cp527 := entry (gaps 388 (t::(gaps 258 (z::(gaps 58 (z::(gaps 30 (t::(gaps 2 (z::(gaps 39 (t::(gaps 3 (z::(gaps 5 (z::(gaps 3 [z,z,f,z,z,z,f,t,z,z,z,t,z,f,f,t,z,f,z,f,t,z,f,z,z,z,t,t,t,z,z,t,f,z,f,f,z,t,z,z,t,t,z,z,t,t,z,f,z,z,z,z,z,f,z,z,f,t,t,t,f,z,t,f,z,f,z,z,z,t,f,t,t,t,f,f,t,f,z,f,z,z,f,f,f,z,t,t,z,f,f,t,t,z,f,f,z,f,t,f,t,f,f,f,z,t,t,t,z,f,f,f,f,f,z,z,z,t,z,t,f,f,f,f,f,t,f,t,t,z,f,f,t,f,t,z,z,z,f,f,f,z,t,z,f,z,z,z,t,t,z,f,t,f,f,t,t,f,z,z,z,z,f,f,z,z,f,z,f,z,t,f,z,t,z,f,f,z,t,f,t,f,z,f,t,z,t,t,f,t,z,f,t,f,f,t,z,t,f,z,t,t,t,t,t,t,f,t,f,z,z,f,t,t,z,t,f,z,t,t,t,f,f,t,z,f,z,z,f,t,t,z,t,f,f,z,t,t,f,z,t,f,z,z,z,f,f,z,f,f,t,f,t,z,z,t,f,z,t,t,t,z,t,z,t,t,f,z,z,f,f,z,t,z,z,z,f,f,z,f,z,f,t,t,t,z,f,t,f,f,f,z,z,t,t,z,t,f,t,t,z,z,f,f,f,t,t,z,f,f,f,f,f,t,z,z,f,f,t,z,z,z,f,f,f,t,t,f,z,z,f,t,z,t,t,f,f,z,f,t,f,f,z,t,z,f,t,z,z,f,z,f,t,f,f,f,z,f,t,t,z,t,f,t,f,z,z,t,t,z,t,z,f,t,f,t,z,t,z,z,t,t,f,f,f,t,t,t,f,t,z,f,z,t,t,f,t,z,z,z,f,f,t,z,z,t,z,t,f,f,f,z,z,t,f,f,z,f,t,z,t,z,f,t,f,t,z,z,z,z,z,z,t,t,f,f,z,f,f,f,f,z,t,t,f,f,f,t,z,t,t,t,f,z,f,f,t,z,z,f,z,t,f,z,z,z,z,z,z,f,z,f,z,f,z,f,f,z,t,t,z,f,t,f,z,f,f,f,f,u])))))))))))))))))
theorem leg527 : Path 894795612703852627274776741215520719302680956816744002535595400301736034559619478529016315093242401314700730261102611588229525605716197148250645428968450856067358192375234591533628243585617922964638628351612083978150341068034911766918 cp526 cp527 :=
  verified cp526 cp527 894795612703852627274776741215520719302680956816744002535595400301736034559619478529016315093242401314700730261102611588229525605716197148250645428968450856067358192375234591533628243585617922964638628351612083978150341068034911766918 (by decide +kernel)
def cp528 := entry (gaps 389 (f::(gaps 259 (f::(gaps 58 (f::(gaps 30 (f::(gaps 2 (t::(gaps 39 (z::(gaps 3 (f::(gaps 5 (f::(gaps 3 [z,z,t,z,z,t,z,f,t,f,z,f,f,t,z,z,t,f,z,z,f,t,z,z,f,z,z,z,t,t,z,t,f,f,f,t,t,t,z,f,z,z,z,z,f,f,z,f,t,f,z,z,z,f,t,t,z,t,z,t,z,z,t,f,t,z,t,t,t,f,t,z,z,z,t,z,t,f,z,t,z,f,t,t,t,t,t,t,f,f,z,f,f,f,t,z,z,f,t,t,z,f,f,t,t,z,z,f,f,f,f,t,t,f,z,t,z,z,f,z,t,t,f,f,t,t,z,t,z,z,z,t,f,z,t,f,t,t,z,t,f,t,z,f,t,f,t,t,z,f,t,t,t,z,f,t,z,t,f,t,f,z,t,t,z,t,t,f,f,z,t,f,t,z,f,f,f,z,t,f,z,t,z,f,t,f,f,f,t,f,f,t,t,z,t,f,z,t,f,z,z,t,f,f,t,z,t,f,t,z,f,f,f,z,t,f,t,z,f,f,t,t,z,f,z,f,t,z,z,t,z,f,z,t,t,f,t,z,t,z,z,z,z,z,z,f,t,t,t,t,z,f,z,z,f,z,f,z,t,z,t,f,t,z,z,t,z,t,z,t,z,f,z,t,t,f,f,f,f,z,z,z,f,z,t,z,t,z,z,z,f,z,z,t,z,f,z,t,t,t,t,z,t,f,f,z,z,z,z,t,z,z,f,z,f,f,z,t,t,z,f,z,f,f,f,f,t,f,t,t,f,f,t,z,t,t,z,f,f,f,f,t,f,t,f,t,z,z,t,t,t,z,t,t,z,t,f,t,f,t,z,t,t,f,z,t,f,z,f,t,z,z,z,f,z,z,z,t,f,t,t,f,t,t,z,z,z,t,z,t,t,f,f,z,f,z,z,f,t,z,t,f,f,z,z,f,z,z,f,t,z,t,t,z,z,z,t,t,f,f,z,f,f,f,f,z,z,z,z,f,t,z,f,t,f,f,f,t,z,z,z,f,t,f,t,f,t,z,t,t,t,f,f,t,f,t,z,z,f,f,f,t,z,t,z,z,z,z,z,f,f,f,f,f,f,f,t,f,t,f,z,t,z,f,t,f,t,t,t,z,u])))))))))))))))))
theorem leg528 : Path 3579182450815410509099050856745799694559395930975836314448629660950184387094390265870838044892209633087742601379954083063885811904151468791185688626683659630184381690441760669047016911543145193143470028704351975151676550157352783489904 cp527 cp528 :=
  verified cp527 cp528 3579182450815410509099050856745799694559395930975836314448629660950184387094390265870838044892209633087742601379954083063885811904151468791185688626683659630184381690441760669047016911543145193143470028704351975151676550157352783489904 (by decide +kernel)
def cp529 := entry (gaps 390 (t::(gaps 260 (f::(gaps 57 (z::(gaps 31 (z::(gaps 2 (f::(gaps 39 (z::(gaps 2 (f::(gaps 6 (t::(gaps 3 [z,z,z,f,f,f,t,t,t,t,z,t,f,f,f,z,f,t,z,z,z,t,f,z,t,t,z,z,t,z,f,z,f,t,f,f,t,t,z,f,z,t,z,t,z,z,f,f,f,z,f,t,t,t,z,f,z,z,t,t,f,t,z,z,t,t,t,z,z,f,t,z,t,t,f,z,t,f,f,z,f,z,z,t,t,f,t,z,t,f,f,z,f,t,f,z,z,f,t,t,f,t,z,t,z,z,t,t,t,f,z,f,f,t,z,f,z,t,z,f,t,f,z,t,f,t,z,t,t,z,t,t,t,f,f,t,t,z,f,t,z,z,z,f,t,t,f,f,z,t,t,f,t,t,t,f,z,z,z,f,f,f,f,f,f,t,f,f,z,z,t,f,f,z,z,z,f,t,f,f,z,f,f,t,z,z,t,t,f,t,f,t,f,t,t,t,z,f,f,f,z,f,f,f,z,t,f,t,t,t,f,z,f,t,f,z,t,t,f,z,f,t,f,z,f,f,f,z,f,t,z,z,f,t,z,t,z,t,t,t,f,t,t,t,f,f,t,t,z,z,f,t,z,z,f,t,f,t,f,f,t,f,z,f,f,t,f,t,t,z,f,f,t,f,z,z,f,t,t,z,t,f,f,t,f,t,t,t,t,t,f,t,t,f,f,t,f,z,z,z,t,z,f,z,t,f,f,t,z,f,z,f,t,z,t,t,z,t,z,f,t,f,f,f,f,z,f,f,f,f,t,f,z,f,z,z,f,f,t,z,z,z,f,f,z,t,z,f,z,z,f,z,t,z,f,t,z,t,t,f,z,t,z,t,f,t,f,z,f,t,z,f,f,f,z,t,t,z,t,t,t,f,t,f,f,z,f,f,f,z,f,f,z,z,f,z,t,f,f,z,f,z,f,t,t,t,f,z,f,t,z,z,f,t,z,z,t,t,t,f,t,t,f,z,z,f,z,t,t,f,t,z,f,f,f,f,t,f,f,f,z,z,z,f,t,t,z,z,t,f,z,f,z,f,f,f,z,f,f,t,t,z,z,z,z,f,z,z,z,f,t,t,t,t,t,t,z,f,f,f,t,t,t,f,z,f,f,t,t,z,z,u])))))))))))))))))
theorem leg529 : Path 14212053027853186006792952586995445078902707305505603037115872222248596971661659189991783681296410350611595343918836710254784764849836330337567205947798728693938897861553377061527666389900057254545309618407827424560736424542283181502250 cp528 cp529 :=
  verified cp528 cp529 14212053027853186006792952586995445078902707305505603037115872222248596971661659189991783681296410350611595343918836710254784764849836330337567205947798728693938897861553377061527666389900057254545309618407827424560736424542283181502250 (by decide +kernel)
def cp530 := entry (gaps 391 (f::(gaps 261 (z::(gaps 57 (t::(gaps 31 (t::(gaps 2 (f::(gaps 39 (f::(gaps 2 (t::(gaps 6 (z::(gaps 3 [z,t,t,t,f,f,t,f,t,t,z,f,t,f,z,f,t,f,t,z,t,t,t,f,t,t,z,z,z,f,z,t,t,f,t,f,z,z,t,z,t,z,z,f,f,f,t,f,z,z,t,f,t,f,f,t,z,f,t,t,f,t,z,f,f,t,f,f,t,f,f,z,f,f,t,t,z,t,z,z,z,z,z,t,z,z,z,f,t,f,t,f,z,f,t,t,z,z,f,f,f,z,z,t,z,t,f,z,z,z,f,t,t,f,t,z,t,f,f,t,f,t,z,t,t,z,z,z,f,z,z,z,f,f,t,f,t,t,t,t,f,z,t,t,t,z,z,t,t,f,t,f,f,z,f,t,t,f,z,t,t,z,t,z,t,t,t,f,f,f,t,f,t,f,z,z,z,f,f,z,f,f,f,t,t,f,z,f,z,z,z,z,t,z,f,t,z,t,f,f,t,t,z,t,t,t,t,f,z,f,f,f,f,f,t,z,z,z,t,t,t,z,f,t,z,z,z,z,z,t,z,t,f,z,f,z,f,f,z,f,f,t,t,t,z,f,t,z,t,f,f,z,t,z,f,f,f,t,z,t,z,t,f,t,t,z,z,f,t,f,z,t,f,z,f,t,f,t,f,t,f,t,z,t,z,f,t,t,f,t,t,t,f,f,t,f,f,z,t,z,f,t,t,z,f,z,f,z,f,f,t,f,f,t,z,t,t,t,f,t,z,f,z,t,f,t,f,t,t,f,f,t,f,t,f,f,f,f,z,f,f,t,z,t,z,z,z,t,t,f,t,z,f,f,t,t,t,z,z,t,t,f,f,z,z,f,t,z,f,t,z,t,z,z,f,f,f,t,f,z,z,t,t,z,f,f,t,f,f,t,z,t,f,f,z,z,f,f,f,t,t,z,t,z,f,f,t,t,f,t,z,f,z,t,t,z,t,t,z,z,t,z,f,z,f,z,f,f,f,t,z,f,f,z,z,f,z,t,f,z,t,t,t,z,f,z,z,f,f,z,z,f,f,f,t,t,f,f,t,z,t,z,f,z,z,f,f,z,z,f,z,t,t,t,t,t,z,t,t,t,z,t,t,f,t,f,t,z,t,z,f,t,f,u])))))))))))))))))
theorem leg530 : Path 56743535336004287997568559507994026616275952803624669927784842467442247309930734886475566226913213220707006314074367121879949893144405008765898711329295627893574678094113834036384864545951142482658543131083445283487289586794208156104360 cp529 cp530 :=
  verified cp529 cp530 56743535336004287997568559507994026616275952803624669927784842467442247309930734886475566226913213220707006314074367121879949893144405008765898711329295627893574678094113834036384864545951142482658543131083445283487289586794208156104360 (by decide +kernel)
def cp531 := entry (gaps 392 (t::(gaps 261 (t::(gaps 58 (t::(gaps 31 (f::(gaps 2 (f::(gaps 39 (z::(gaps 2 (t::(gaps 6 (f::(gaps 3 [z,f,t,f,f,z,t,z,f,f,f,f,t,z,t,f,z,f,z,t,z,f,t,t,t,t,f,t,z,f,f,z,f,f,f,z,t,f,z,t,z,t,z,t,f,t,f,z,f,z,z,z,f,t,f,z,f,z,z,f,z,t,f,t,f,t,t,f,t,f,z,f,f,z,t,f,t,t,f,t,z,z,t,z,t,t,f,z,f,t,z,f,t,z,f,t,z,f,t,z,z,z,f,z,z,z,f,z,f,f,f,z,t,z,t,f,z,z,z,t,z,t,t,t,f,t,t,f,t,t,f,z,t,z,f,z,t,z,z,t,z,f,f,t,z,t,t,f,t,f,t,z,z,z,t,z,f,f,t,f,f,f,f,z,z,z,z,f,t,t,t,f,z,z,f,f,t,t,z,f,t,f,t,z,f,f,f,f,z,z,z,z,f,f,z,t,t,z,t,t,f,f,t,z,t,z,f,t,t,f,t,f,z,z,t,z,t,f,f,f,t,z,t,t,t,f,f,f,t,t,z,f,f,z,f,t,t,t,f,z,f,t,f,t,t,t,f,z,f,f,z,t,f,t,f,z,z,t,t,f,t,z,z,t,t,z,z,f,z,t,z,t,f,f,z,t,f,z,f,z,z,z,f,f,t,f,z,t,z,f,z,f,f,z,z,t,z,z,f,z,f,z,z,z,f,f,t,z,t,f,f,f,f,z,f,z,f,t,z,t,z,t,f,f,t,f,f,f,t,z,f,t,z,t,f,f,z,t,f,t,t,t,t,t,f,f,z,t,t,t,t,t,z,f,f,f,t,f,t,t,f,z,t,t,t,z,f,f,f,t,z,z,f,f,z,f,t,t,t,z,f,t,t,t,t,f,f,z,t,f,t,t,z,f,f,t,t,t,z,f,z,z,f,z,f,f,f,t,f,z,f,t,z,f,f,z,z,z,t,t,t,z,f,t,f,z,f,f,t,f,t,t,f,t,z,t,z,z,t,t,t,z,t,z,z,z,z,f,f,f,f,z,t,t,z,t,f,z,f,z,z,z,t,f,z,f,t,f,z,f,f,t,f,t,t,t,z,z,t,t,z,z,t,f,f,f,f,z,z,z,t,z,f,f,u])))))))))))))))))
theorem leg531 : Path 226974141344017151990274238031976106465029060187419557664677152914181195666655888890039504501750243392614763531957921507443697604208971740428906212779755564280753876589908533627631313545260508856926350539536060287627334008804059381062716 cp530 cp531 :=
  verified cp530 cp531 226974141344017151990274238031976106465029060187419557664677152914181195666655888890039504501750243392614763531957921507443697604208971740428906212779755564280753876589908533627631313545260508856926350539536060287627334008804059381062716 (by decide +kernel)
def cp532 := entry (gaps 393 (f::(gaps 262 (t::(gaps 58 (t::(gaps 31 (z::(gaps 2 (f::(gaps 39 (f::(gaps 2 (z::(gaps 6 (z::(gaps 3 [t,f,z,t,t,z,t,f,z,t,t,z,z,z,z,f,f,f,t,f,t,z,f,f,z,t,f,t,t,f,f,f,t,t,f,f,f,f,f,f,z,z,t,t,z,f,f,t,f,t,z,z,z,z,t,t,f,f,f,z,t,f,f,f,f,t,f,f,z,t,z,t,t,f,f,z,f,f,f,t,z,t,z,f,z,z,t,z,f,z,t,t,f,z,f,f,f,t,t,f,f,f,f,f,z,f,f,f,t,t,t,t,z,z,t,z,z,f,z,z,f,z,t,t,z,f,z,f,z,z,f,f,z,z,t,t,z,z,t,f,z,z,f,z,t,t,f,f,t,f,z,t,f,z,t,t,t,t,t,t,f,z,f,f,z,t,f,z,z,f,t,z,f,f,f,f,z,t,z,t,f,t,t,f,f,z,z,t,f,f,z,z,f,t,t,z,z,f,f,t,t,t,t,t,t,z,t,z,f,z,z,f,t,t,t,z,t,z,t,t,z,f,t,f,z,z,t,f,t,t,t,t,z,f,z,z,t,f,z,t,z,t,t,f,f,z,t,t,z,z,t,t,t,z,f,z,f,z,f,z,f,f,z,z,t,z,z,f,f,z,f,t,f,t,z,f,f,f,f,z,t,f,f,z,z,f,t,t,f,f,t,t,f,f,t,t,t,f,t,f,z,f,f,t,t,f,f,t,z,z,f,z,f,f,t,f,z,z,t,z,z,z,f,t,t,f,z,z,f,t,t,f,t,z,f,f,t,f,z,t,t,f,t,t,z,f,t,t,t,z,f,t,t,z,z,t,z,t,t,t,f,f,f,t,f,z,z,f,t,t,z,f,t,t,z,z,z,f,f,t,t,z,z,t,z,f,f,f,f,f,z,t,z,z,t,t,z,z,t,t,t,t,f,f,z,f,z,f,f,f,t,z,t,z,t,f,z,f,z,z,z,t,f,f,f,f,f,f,z,t,z,z,f,t,z,f,t,f,z,t,t,t,t,t,f,f,t,z,f,t,z,f,t,f,z,z,f,t,f,f,z,z,t,z,t,f,z,f,t,f,t,z,f,f,t,t,z,f,t,f,z,f,t,z,z,z,z,t,z,z,t,t,f,t,z,u])))))))))))))))))
theorem leg532 : Path 907896565376068607961096952127904425860041489722599108612246394701136989093556504904295257601098364080245792403492138661892144498683221275932653370607827991568641149358253082165470462411858627521864858693675945474529799842906405503414070 cp531 cp532 :=
  verified cp531 cp532 907896565376068607961096952127904425860041489722599108612246394701136989093556504904295257601098364080245792403492138661892144498683221275932653370607827991568641149358253082165470462411858627521864858693675945474529799842906405503414070 (by decide +kernel)
def cp533 := entry (gaps 394 (t::(gaps 262 (z::(gaps 59 (z::(gaps 31 (f::z::d::z::(gaps 40 (z::z::d::f::(gaps 6 (t::(gaps 4 [f,f,z,z,z,z,f,f,t,t,f,f,t,z,t,z,z,f,f,z,f,z,f,f,t,f,f,z,f,z,z,z,t,z,z,f,z,f,f,t,z,t,t,t,t,z,z,t,t,z,f,z,f,t,f,t,t,f,t,t,z,z,t,t,t,t,z,t,f,t,f,f,z,f,f,f,f,f,z,t,f,z,t,t,t,t,t,t,f,z,t,t,z,t,f,t,z,t,t,t,z,f,z,z,f,f,t,t,z,t,f,t,f,t,z,z,f,f,t,t,z,t,t,t,z,t,z,f,f,t,z,t,f,t,t,t,z,f,t,t,t,z,f,t,f,t,z,f,z,z,z,f,z,t,f,z,t,z,z,t,z,t,f,z,t,f,z,f,z,f,z,z,z,t,z,f,t,z,t,z,z,f,f,t,z,f,z,t,z,t,f,z,f,f,t,z,f,t,z,f,f,z,z,f,z,t,z,t,t,z,f,f,f,f,t,z,t,z,f,z,t,f,t,t,t,t,f,z,f,z,t,f,t,t,t,f,t,f,f,f,f,f,z,f,t,t,t,z,f,f,t,f,f,z,t,t,f,t,z,z,f,z,f,f,t,t,t,z,t,t,t,t,f,z,t,z,z,t,t,z,f,t,z,z,z,f,z,t,z,z,t,z,f,z,z,z,z,z,z,t,f,f,z,z,f,f,f,z,f,z,t,f,t,f,f,f,f,z,f,z,f,z,f,t,z,t,t,z,f,t,t,t,z,f,t,z,f,z,t,z,t,z,f,t,t,t,z,t,z,t,z,z,f,t,f,f,t,z,z,z,t,t,f,f,z,t,f,t,t,z,f,t,f,t,t,t,t,t,z,t,t,z,t,f,z,f,z,t,f,z,f,t,t,f,f,z,t,f,z,t,z,t,t,z,f,z,t,f,t,f,f,z,t,f,t,z,t,t,t,f,z,z,z,f,z,t,t,f,f,z,t,f,z,f,z,z,z,t,z,z,t,f,t,t,t,f,z,z,f,z,f,f,z,f,t,z,f,z,f,z,t,z,t,t,t,z,t,f,z,f,f,z,t,t,z,t,z,t,z,f,t,f,z,z,f,z,z,t,t,z,t,f,f,f,z,z,u])))))))))))))
theorem leg533 : Path 3332350252869913291640941480483017235805507823507406758513520480919429362504316933992457747770632503563053655222309464227736363232259757503955602039769236925891460906057051796369965068931100537011150712761651114480242616848133987274940960 cp532 cp533 :=
  verified cp532 cp533 3332350252869913291640941480483017235805507823507406758513520480919429362504316933992457747770632503563053655222309464227736363232259757503955602039769236925891460906057051796369965068931100537011150712761651114480242616848133987274940960 (by decide +kernel)
def cp534 := entry (gaps 395 (f::(gaps 263 (f::(gaps 59 (t::(gaps 31 (t::z::d::f::(gaps 40 (f::z::d::f::(gaps 6 (z::(gaps 4 [z,f,t,t,t,f,z,f,t,f,f,t,f,f,f,t,t,z,t,z,f,f,z,z,z,t,f,f,z,z,z,f,t,z,t,z,f,z,z,t,f,f,f,z,t,f,z,f,z,t,f,f,z,z,z,z,t,t,f,f,t,z,f,z,f,t,z,f,f,z,t,z,t,f,z,z,f,t,z,z,t,t,t,f,t,f,f,z,t,f,z,z,t,t,z,z,z,z,f,t,f,z,t,t,f,t,f,f,z,z,t,f,f,t,f,f,z,f,z,t,t,t,t,f,z,z,t,f,z,t,t,f,f,f,f,t,z,t,z,t,t,t,f,z,z,f,t,f,f,t,f,t,z,t,f,z,f,z,f,z,z,f,z,t,f,z,f,t,t,f,f,t,f,t,z,z,z,z,t,t,z,z,t,f,t,t,z,z,z,f,t,t,t,t,f,t,z,z,f,z,z,z,f,f,z,z,t,z,f,z,z,t,z,z,t,z,f,z,f,t,z,f,z,f,t,z,t,t,z,f,t,t,t,f,f,f,t,t,t,z,t,f,t,z,z,z,t,f,z,f,f,f,t,f,t,t,f,t,t,t,z,t,z,z,f,t,f,z,z,z,f,t,t,f,f,f,f,f,f,t,z,t,z,t,t,z,f,t,f,z,z,f,f,f,t,z,z,f,f,t,t,t,t,t,t,f,z,f,t,z,z,f,t,z,f,z,t,f,z,t,f,f,f,t,f,z,t,z,t,t,t,z,z,z,f,f,t,z,t,z,z,t,f,z,f,z,f,z,f,f,f,z,z,t,f,t,z,f,t,z,t,z,z,f,f,t,f,t,f,t,t,z,t,f,f,f,t,f,t,f,t,z,f,z,z,f,t,f,t,t,z,z,t,t,t,z,f,f,z,z,f,t,t,z,f,z,z,f,f,z,f,t,f,t,z,z,z,z,f,z,z,t,t,f,f,f,f,z,z,z,t,f,f,t,f,f,t,t,z,f,t,t,z,t,z,z,t,z,z,f,t,f,f,f,z,z,t,f,f,f,t,t,t,f,t,z,z,f,t,f,t,f,t,f,z,z,z,z,z,t,z,f,t,z,f,f,z,t,f,z,z,f,z,z,t,z,t,f,u])))))))))))))
theorem leg534 : Path 13030165002845292026360319593903468475587373158646637358118616825792598856147358650345107708448769061494285106497578765028884357548424987600329795814632099464600333622457232806346865923282453957634995463764479465957396555502819396418537692 cp533 cp534 :=
  verified cp533 cp534 13030165002845292026360319593903468475587373158646637358118616825792598856147358650345107708448769061494285106497578765028884357548424987600329795814632099464600333622457232806346865923282453957634995463764479465957396555502819396418537692 (by decide +kernel)
def cp535 := entry (gaps 396 (t::(gaps 264 (f::(gaps 58 (z::(gaps 32 (f::z::d::z::(gaps 40 (t::z::d::f::(gaps 6 (f::(gaps 4 [f,z,t,t,z,f,f,z,t,t,f,z,z,t,f,t,z,f,f,t,f,f,t,z,t,t,t,f,z,f,z,z,f,z,t,z,f,z,t,z,z,f,z,z,f,f,t,z,f,f,f,z,z,z,z,t,z,f,z,f,z,z,z,t,f,z,f,f,t,t,f,t,z,f,f,t,f,z,f,f,z,f,t,t,t,t,z,t,t,t,t,t,f,f,z,z,t,z,t,z,f,z,z,f,f,t,z,t,z,t,f,f,f,t,t,z,f,t,f,f,z,f,f,t,f,t,t,f,f,z,z,t,f,f,f,f,t,f,f,f,f,z,t,t,f,t,t,z,t,t,t,z,f,f,z,f,z,f,z,f,f,f,f,t,f,t,f,f,t,t,f,f,z,z,f,t,t,f,f,f,t,t,z,f,z,t,z,t,f,z,t,f,z,f,z,t,t,t,t,t,f,z,f,t,t,f,f,t,f,z,f,f,t,t,t,z,f,t,z,t,f,t,f,f,f,f,t,f,t,z,f,t,t,t,t,z,f,z,t,f,f,t,f,f,t,z,f,z,f,f,t,t,t,z,f,z,t,t,f,f,z,f,t,f,f,z,z,t,z,f,t,t,t,z,t,f,z,t,t,t,f,f,z,f,f,z,t,z,z,t,f,t,f,t,t,z,f,t,z,f,f,t,z,t,f,f,z,f,f,t,f,f,f,t,t,f,f,z,f,z,f,z,z,z,z,z,z,z,z,f,z,t,z,f,f,z,f,t,t,z,f,f,z,t,z,t,f,f,t,z,f,f,t,z,f,z,z,z,t,z,z,t,t,f,f,z,t,t,z,z,z,f,f,f,t,f,z,z,z,z,t,z,z,f,f,z,f,z,z,z,z,f,t,t,f,t,z,z,z,f,t,t,t,z,f,z,f,f,t,z,t,z,z,z,z,f,z,f,t,t,z,z,f,t,z,t,t,z,z,f,f,f,t,f,f,f,z,z,t,t,z,f,z,z,f,t,f,t,t,z,f,z,z,z,t,z,t,z,z,z,f,t,t,f,f,z,f,f,z,f,f,f,f,f,t,z,z,z,z,t,t,f,z,z,t,t,f,t,z,t,z,f,f,z,t,t,t,z,f,u])))))))))))))
theorem leg535 : Path 52120660011381168105440359100236690237799704513218644280175199284318881239197285056481061467313838876673785649323324425060993097787393603916926942037471876613067592982763001368912304540950866674389631306617759490273549559490074084605169290 cp534 cp535 :=
  verified cp534 cp535 52120660011381168105440359100236690237799704513218644280175199284318881239197285056481061467313838876673785649323324425060993097787393603916926942037471876613067592982763001368912304540950866674389631306617759490273549559490074084605169290 (by decide +kernel)
def cp536 := entry (gaps 397 (f::(gaps 265 (z::(gaps 58 (z::(gaps 32 (z::z::d::t::(gaps 40 (z::z::d::t::(gaps 6 (z::(gaps 4 [t,f,t,z,f,t,f,t,f,f,t,t,z,f,t,f,z,z,z,z,t,z,t,f,t,f,t,t,t,f,z,z,f,z,t,f,z,z,t,f,z,f,f,f,f,z,t,z,z,t,t,t,t,f,t,f,f,t,t,f,f,t,z,t,f,f,z,z,t,z,f,f,t,f,t,z,f,t,z,f,f,f,f,f,f,t,f,f,t,f,f,z,f,t,f,f,f,z,f,z,f,z,f,t,t,z,f,t,z,f,t,z,f,f,z,f,z,t,f,f,z,f,z,z,f,t,t,t,z,z,f,f,f,z,f,z,f,t,f,t,t,z,f,z,f,f,z,t,f,f,t,f,z,f,z,t,f,t,t,t,z,z,f,t,t,z,f,t,f,t,z,z,f,f,z,t,z,f,f,f,t,z,t,z,z,z,f,f,z,f,t,t,f,z,z,z,t,f,t,f,t,f,t,t,z,f,f,f,f,z,z,f,t,f,t,z,f,z,z,t,f,t,t,z,z,t,t,f,t,t,f,f,t,t,f,z,f,z,t,z,f,z,f,z,z,t,z,t,t,z,t,t,f,z,t,t,t,t,z,t,f,t,t,f,z,t,t,f,t,t,f,f,z,z,t,t,t,f,f,f,z,t,t,t,f,f,t,t,t,f,f,t,z,f,f,f,t,f,f,t,f,z,f,t,t,t,t,z,z,z,t,z,f,z,z,t,t,f,z,t,f,f,z,t,f,z,z,z,z,z,t,z,t,t,t,t,f,t,f,f,t,f,f,t,f,z,f,z,t,f,z,t,t,f,t,z,z,f,z,z,f,f,z,t,t,f,z,z,z,z,f,f,z,z,z,z,t,t,f,f,t,t,f,z,z,f,t,z,t,z,t,z,z,z,f,z,t,f,f,f,f,f,z,f,f,z,t,t,z,t,z,z,z,t,t,z,f,t,f,z,f,t,z,f,z,t,f,t,z,t,f,z,z,t,z,f,f,f,z,t,z,f,f,z,t,f,z,f,f,z,z,f,z,z,t,t,t,t,z,z,f,z,t,f,z,t,f,t,f,f,t,t,t,t,z,z,f,z,z,t,f,f,t,z,t,f,f,f,z,z,z,t,t,f,t,f,t,z,t,z,u])))))))))))))
theorem leg536 : Path 208482640045524672421760517125569577286649029931506671968401529118424010771396990681024876502774118137391787820626307059474008479042197142043826770642017805646734924808497848242486368132537875610935267110773868192790701523747629795840623788 cp535 cp536 :=
  verified cp535 cp536 208482640045524672421760517125569577286649029931506671968401529118424010771396990681024876502774118137391787820626307059474008479042197142043826770642017805646734924808497848242486368132537875610935267110773868192790701523747629795840623788 (by decide +kernel)
def cp537 := entry (gaps 398 (t::(gaps 265 (t::(gaps 59 (t::(gaps 32 (f::z::d::z::(gaps 40 (f::z::d::z::(gaps 6 (t::(gaps 4 [t,t,z,z,f,f,f,t,f,f,t,t,z,t,t,f,f,t,z,t,f,f,t,z,f,t,f,t,f,f,z,t,t,t,z,f,z,t,z,t,z,f,f,z,t,f,z,z,t,t,t,z,f,f,f,f,z,f,f,z,f,z,t,z,t,t,t,t,t,f,t,z,z,t,z,z,z,t,f,f,z,z,t,f,z,t,t,t,z,z,t,z,z,f,f,f,f,t,t,f,z,t,f,f,f,z,t,z,t,z,t,t,f,f,z,t,t,t,z,f,t,t,f,f,f,t,t,z,f,z,z,t,t,z,z,t,f,t,t,z,z,f,z,f,z,z,t,f,f,f,z,z,z,z,z,t,f,f,f,f,f,f,t,t,t,t,z,f,f,f,f,z,t,f,f,z,f,z,z,t,f,z,z,z,t,t,f,f,t,t,f,z,z,t,z,t,z,t,z,f,z,f,f,f,f,f,f,t,t,t,z,t,z,f,t,z,z,z,f,t,t,t,f,z,f,z,z,f,t,z,f,z,f,t,t,z,f,t,f,t,f,t,z,z,z,t,z,t,t,z,t,f,z,t,t,t,t,z,z,t,z,t,f,t,t,t,z,f,f,z,z,z,z,z,f,z,z,f,z,t,z,f,t,z,f,z,f,t,f,f,f,t,t,f,f,z,f,t,f,f,z,t,t,t,z,t,z,z,t,t,t,t,t,z,f,t,z,f,f,z,f,z,t,f,t,t,z,z,z,t,t,z,t,t,t,z,t,z,f,f,f,z,z,f,z,z,t,f,z,t,z,t,z,z,t,t,z,t,t,z,f,f,z,z,f,f,z,t,t,f,f,t,t,z,t,f,f,z,z,t,f,t,t,f,f,z,f,t,f,z,t,t,z,f,z,z,f,f,f,z,f,t,t,f,f,z,z,t,z,t,z,f,t,z,f,z,t,f,t,z,t,f,t,t,f,f,z,z,z,f,z,z,z,z,z,z,t,z,z,z,z,f,t,f,z,t,f,f,f,f,f,z,f,z,t,f,t,t,z,f,f,f,t,z,t,t,z,f,f,z,f,t,t,t,z,f,f,f,z,t,z,z,f,z,z,f,z,z,t,z,z,t,f,f,f,f,f,z,z,z,z,u])))))))))))))
theorem leg537 : Path 833930560182098689687042068502278309146519574674297666898028806311174142466767302852496039355452200431588771276781532139148687258626625288331916955191226297890206708994601693756779413001083362382505793195997153861202470410111861425149314238 cp536 cp537 :=
  verified cp536 cp537 833930560182098689687042068502278309146519574674297666898028806311174142466767302852496039355452200431588771276781532139148687258626625288331916955191226297890206708994601693756779413001083362382505793195997153861202470410111861425149314238 (by decide +kernel)
def cp538 := entry (gaps 399 (f::(gaps 266 (t::(gaps 59 (z::(gaps 32 (t::z::d::z::(gaps 40 (t::z::d::t::(gaps 6 (t::(gaps 4 [f,t,z,t,f,z,f,f,f,f,z,z,f,f,z,f,f,t,f,z,f,z,t,t,z,t,t,t,f,f,t,z,z,t,t,f,f,z,f,f,t,z,t,z,f,f,f,z,z,f,z,f,f,t,f,t,f,z,z,z,z,f,t,f,f,z,z,f,f,t,z,t,t,t,z,t,f,t,f,f,t,t,t,z,z,t,t,z,t,z,t,z,z,z,f,t,z,t,z,t,z,z,t,z,t,f,z,t,f,z,z,z,f,f,t,t,f,t,f,t,t,z,t,t,t,t,f,f,z,t,f,t,t,z,f,t,f,z,z,f,z,z,t,z,z,f,t,t,f,f,z,t,t,f,z,t,f,z,z,z,z,f,z,f,t,f,f,z,f,t,z,f,t,f,z,t,t,t,t,z,t,f,z,f,z,f,f,f,z,f,z,f,z,f,z,t,t,t,z,z,z,t,f,f,z,f,f,t,t,t,z,f,f,f,f,f,z,z,f,f,z,f,z,f,f,t,f,z,f,f,f,f,t,t,f,z,t,z,f,z,z,z,z,f,t,z,f,t,t,f,t,t,f,t,f,z,z,t,z,f,t,z,z,t,t,t,t,f,t,t,f,t,z,t,t,t,z,z,f,f,f,z,f,f,f,f,f,z,z,z,f,t,f,f,t,t,f,f,t,z,f,t,t,f,t,t,z,z,z,f,z,z,f,z,z,f,t,f,f,t,f,f,t,t,t,t,z,f,z,f,t,f,t,t,t,f,z,t,f,z,z,f,z,f,z,f,t,z,z,f,f,t,f,t,t,z,z,f,z,f,t,f,z,f,z,t,t,z,f,z,f,f,z,f,t,t,t,z,t,z,f,f,z,f,f,f,t,t,t,t,f,f,z,z,f,t,t,t,z,t,t,t,t,f,t,z,f,t,t,f,z,t,t,f,f,f,t,f,t,f,z,t,z,z,t,t,f,t,t,f,z,f,t,z,z,f,f,z,t,z,z,z,z,f,z,f,z,z,t,t,z,f,f,f,t,z,f,t,z,t,t,t,z,z,z,t,z,t,t,f,f,z,t,t,z,t,t,t,f,t,t,z,f,f,z,f,f,z,t,t,z,t,z,z,z,z,z,t,z,z,z,t,f,u])))))))))))))
theorem leg538 : Path 3335722240728394758748168274009113236586001753645461646616537915082174669248248551538380690766164529608376705101402432434985724058160054164926425195618531752308664837511508446218066599039778618091552981126092895690149362528823006341323821680 cp537 cp538 :=
  verified cp537 cp538 3335722240728394758748168274009113236586001753645461646616537915082174669248248551538380690766164529608376705101402432434985724058160054164926425195618531752308664837511508446218066599039778618091552981126092895690149362528823006341323821680 (by decide +kernel)
def cp539 := entry (gaps 400 (t::(gaps 266 (z::(gaps 59 (t::(gaps 33 (t::z::d::f::(gaps 40 (t::z::d::f::(gaps 6 (f::(gaps 4 [z,f,t,t,f,z,t,z,f,t,f,f,z,t,z,t,t,f,t,z,t,z,z,f,f,f,f,t,f,z,f,t,z,z,t,t,t,t,z,z,f,t,f,z,z,z,z,f,z,f,f,z,z,z,t,f,z,f,t,z,z,t,f,z,z,z,z,t,z,z,t,z,f,t,f,z,z,t,t,f,z,z,z,t,t,z,t,z,t,f,t,f,z,z,t,z,z,z,f,z,f,z,t,t,z,t,f,f,f,f,f,z,f,z,z,z,t,z,f,f,z,z,t,t,f,z,z,t,z,f,f,z,z,t,f,f,t,t,t,f,f,f,z,t,t,f,z,f,z,z,t,f,f,t,t,f,f,t,z,f,t,z,z,f,z,t,t,z,f,t,t,t,f,t,f,t,f,t,z,z,t,f,t,t,z,t,z,f,z,f,f,f,t,t,z,f,f,z,f,z,f,f,t,z,f,f,f,t,f,t,t,f,t,f,t,t,z,f,z,t,t,f,f,z,f,z,f,z,f,t,z,f,z,f,z,z,t,t,z,z,f,t,z,t,f,z,f,f,f,f,z,f,z,f,f,z,f,z,t,z,z,f,z,z,t,t,f,f,f,z,z,f,f,t,z,f,f,z,f,f,f,z,t,z,t,t,t,f,t,t,f,f,z,z,z,z,t,f,t,z,f,z,z,f,z,t,f,z,f,z,t,z,t,z,f,f,t,z,t,f,f,z,f,f,f,z,f,t,f,z,f,t,z,z,z,z,z,t,z,z,f,z,f,f,z,t,z,z,t,t,z,z,z,z,z,z,f,t,t,f,z,z,f,t,z,t,t,f,f,z,t,t,t,f,t,z,t,t,f,f,t,t,t,z,z,t,f,f,f,z,f,z,t,f,z,t,z,z,t,z,z,t,z,t,z,t,t,z,t,z,z,z,f,z,z,z,f,t,t,t,t,z,t,f,t,z,f,z,t,t,f,t,t,z,f,t,f,t,z,z,f,t,t,z,t,t,z,z,f,f,f,f,t,t,z,z,t,z,z,z,t,t,z,f,z,t,t,t,f,f,z,t,t,f,z,z,t,t,f,f,t,z,t,t,f,f,t,f,t,f,z,z,z,f,z,z,z,t,t,z,z,t,z,f,u])))))))))))))
theorem leg539 : Path 13342888962913579034992555428788173437281021774632922559167226872615529656312233785433575750909905558218850368946445359704728821453358579902369392796625982840255027152360869023902453675752181733328005843864763567914848719653142379756653643414 cp538 cp539 :=
  verified cp538 cp539 13342888962913579034992555428788173437281021774632922559167226872615529656312233785433575750909905558218850368946445359704728821453358579902369392796625982840255027152360869023902453675752181733328005843864763567914848719653142379756653643414 (by decide +kernel)

theorem cells1 : tally fresh 98 cp0 = 4 :=
  jump_stamp (cp0.l.drop 3) 98 (by decide +kernel)
theorem cells2 : tally fresh 186 cp1 = 4 :=
  jump_stamp (cp1.l.drop 3) 186 (by decide +kernel)
theorem cells3 : tally fresh 458 cp2 = 4 :=
  jump_stamp (cp2.l.drop 3) 458 (by decide +kernel)
theorem cells4 : tally fresh 1298 cp3 = 4 :=
  jump_stamp (cp3.l.drop 3) 1298 (by decide +kernel)
theorem cells5 : tally fresh 3862 cp4 = 4 :=
  jump_stamp (cp4.l.drop 3) 3862 (by decide +kernel)
theorem cells6 : tally fresh 13094 cp5 = 4 :=
  jump_stamp (cp5.l.drop 3) 13094 (by decide +kernel)
theorem cells7 : tally fresh 20 cp6 = 4 :=
  enter_fresh (cp6.l.drop 3)
theorem cells8 : tally fresh 10380 cp7 = 0 :=
  sweep_stamp cp7 10380 (by decide +kernel)
theorem cells9 : tally fresh 57 cp8 = 0 :=
  inside_stamp 57 cp8 (by decide +kernel)
theorem cells10 : tally fresh 80 cp9 = 0 :=
  inside_stamp 80 cp9 (by decide +kernel)
theorem receipt10 : Receipt 29573 32 cp10 :=
  receipt0 |>.then leg1 cells1 |>.then leg2 cells2 |>.then leg3 cells3 |>.then leg4 cells4 |>.then leg5 cells5 |>.then leg6 cells6 |>.then leg7 cells7 |>.then leg8 cells8 |>.then leg9 cells9 |>.then leg10 cells10
theorem cells11 : tally fresh 79 cp10 = 0 :=
  inside_stamp 79 cp10 (by decide +kernel)
theorem cells12 : tally fresh 80 cp11 = 0 :=
  inside_stamp 80 cp11 (by decide +kernel)
theorem cells13 : tally fresh 80 cp12 = 0 :=
  inside_stamp 80 cp12 (by decide +kernel)
theorem cells14 : tally fresh 41 cp13 = 0 :=
  inside_stamp 41 cp13 (by decide +kernel)
theorem cells15 : tally fresh 89 cp14 = 0 :=
  carry_stamp cp14 89 (by decide +kernel)
theorem cells16 : tally fresh 23 cp15 = 0 :=
  inside_stamp 23 cp15 (by decide +kernel)
theorem cells17 : tally fresh 227 cp16 = 0 :=
  carry_stamp cp16 227 (by decide +kernel)
theorem cells18 : tally fresh 5 cp17 = 0 :=
  inside_stamp 5 cp17 (by decide +kernel)
theorem cells19 : tally fresh 101 cp18 = 0 :=
  carry_stamp cp18 101 (by decide +kernel)
theorem cells20 : tally fresh 80 cp19 = 0 :=
  inside_stamp 80 cp19 (by decide +kernel)
theorem receipt20 : Receipt 30378 32 cp20 :=
  receipt10 |>.then leg11 cells11 |>.then leg12 cells12 |>.then leg13 cells13 |>.then leg14 cells14 |>.then leg15 cells15 |>.then leg16 cells16 |>.then leg17 cells17 |>.then leg18 cells18 |>.then leg19 cells19 |>.then leg20 cells20
theorem cells21 : tally fresh 25 cp20 = 0 :=
  inside_stamp 25 cp20 (by decide +kernel)
theorem cells22 : tally fresh 39845 cp21 = 0 :=
  mark_stamp cp21 39845 (by decide +kernel)
theorem cells23 : tally fresh 198886 cp22 = 4 :=
  jump_stamp (cp22.l.drop 3) 198886 (by decide +kernel)
theorem cells24 : tally fresh 657552 cp23 = 4 :=
  jump_stamp (cp23.l.drop 3) 657552 (by decide +kernel)
theorem cells25 : tally fresh 2474468 cp24 = 4 :=
  jump_stamp (cp24.l.drop 3) 2474468 (by decide +kernel)
theorem cells26 : tally fresh 8470662 cp25 = 4 :=
  jump_stamp (cp25.l.drop 3) 8470662 (by decide +kernel)
theorem cells27 : tally fresh 32390986 cp26 = 4 :=
  jump_stamp (cp26.l.drop 3) 32390986 (by decide +kernel)
theorem cells28 : tally fresh 112665326 cp27 = 4 :=
  jump_stamp (cp27.l.drop 3) 112665326 (by decide +kernel)
theorem cells29 : tally fresh 433523232 cp28 = 4 :=
  jump_stamp (cp28.l.drop 3) 433523232 (by decide +kernel)
theorem cells30 : tally fresh 20 cp29 = 4 :=
  enter_fresh (cp29.l.drop 3)
theorem receipt30 : Receipt 590451380 64 cp30 :=
  receipt20 |>.then leg21 cells21 |>.then leg22 cells22 |>.then leg23 cells23 |>.then leg24 cells24 |>.then leg25 cells25 |>.then leg26 cells26 |>.then leg27 cells27 |>.then leg28 cells28 |>.then leg29 cells29 |>.then leg30 cells30
theorem cells31 : tally fresh 346798210 cp30 = 0 :=
  sweep_stamp cp30 346798210 (by decide +kernel)
theorem cells32 : tally fresh 8 cp31 = 0 :=
  inside_stamp 8 cp31 (by decide +kernel)
theorem cells33 : tally fresh 96 cp32 = 0 :=
  gaps_cells 16 cp33.l (cp32.r.drop 2)
theorem cells34 : tally fresh 79 cp33 = 0 :=
  inside_stamp 79 cp33 (by decide +kernel)
theorem cells35 : tally fresh 33 cp34 = 0 :=
  inside_stamp 33 cp34 (by decide +kernel)
theorem cells36 : tally fresh 61 cp35 = 0 :=
  inside_stamp 61 cp35 (by decide +kernel)
theorem cells37 : tally fresh 2321933409 cp36 = 0 :=
  front_stamp cp36 2321933409 (by decide +kernel)
theorem cells38 : tally fresh 11608456972 cp37 = 4 :=
  jump_stamp (cp37.l.drop 3) 11608456972 (by decide +kernel)
theorem cells39 : tally fresh 43568771914 cp38 = 4 :=
  jump_stamp (cp38.l.drop 3) 43568771914 (by decide +kernel)
theorem cells40 : tally fresh 171405466724 cp39 = 4 :=
  jump_stamp (cp39.l.drop 3) 171405466724 (by decide +kernel)
theorem receipt40 : Receipt 229841878886 76 cp40 :=
  receipt30 |>.then leg31 cells31 |>.then leg32 cells32 |>.then leg33 cells33 |>.then leg34 cells34 |>.then leg35 cells35 |>.then leg36 cells36 |>.then leg37 cells37 |>.then leg38 cells38 |>.then leg39 cells39 |>.then leg40 cells40
theorem cells41 : tally fresh 668434882122 cp40 = 4 :=
  jump_stamp (cp40.l.drop 3) 668434882122 (by decide +kernel)
theorem cells42 : tally fresh 2656534670034 cp41 = 4 :=
  jump_stamp (cp41.l.drop 3) 2656534670034 (by decide +kernel)
theorem cells43 : tally fresh 10122166982158 cp42 = 4 :=
  jump_stamp (cp42.l.drop 3) 10122166982158 (by decide +kernel)
theorem cells44 : tally fresh 39984626481768 cp43 = 4 :=
  jump_stamp (cp43.l.drop 3) 39984626481768 (by decide +kernel)
theorem cells45 : tally fresh 20 cp44 = 4 :=
  enter_fresh (cp44.l.drop 3)
theorem cells46 : tally fresh 31987697982140 cp45 = 0 :=
  sweep_stamp cp45 31987697982140 (by decide +kernel)
theorem cells47 : tally fresh 8 cp46 = 0 :=
  inside_stamp 8 cp46 (by decide +kernel)
theorem cells48 : tally fresh 144 cp47 = 0 :=
  gaps_cells 24 cp48.l (cp47.r.drop 2)
theorem cells49 : tally fresh 1 cp48 = 0 :=
  inside_stamp 1 cp48 (by decide +kernel)
theorem cells50 : tally fresh 90 cp49 = 0 :=
  gaps_cells 15 cp50.l (cp49.r.drop 2)
theorem receipt50 : Receipt 85649302877371 96 cp50 :=
  receipt40 |>.then leg41 cells41 |>.then leg42 cells42 |>.then leg43 cells43 |>.then leg44 cells44 |>.then leg45 cells45 |>.then leg46 cells46 |>.then leg47 cells47 |>.then leg48 cells48 |>.then leg49 cells49 |>.then leg50 cells50
theorem cells51 : tally fresh 80 cp50 = 0 :=
  inside_stamp 80 cp50 (by decide +kernel)
theorem cells52 : tally fresh 80 cp51 = 0 :=
  inside_stamp 80 cp51 (by decide +kernel)
theorem cells53 : tally fresh 80 cp52 = 0 :=
  inside_stamp 80 cp52 (by decide +kernel)
theorem cells54 : tally fresh 80 cp53 = 0 :=
  inside_stamp 80 cp53 (by decide +kernel)
theorem cells55 : tally fresh 53 cp54 = 0 :=
  inside_stamp 53 cp54 (by decide +kernel)
theorem cells56 : tally fresh 80 cp55 = 0 :=
  inside_stamp 80 cp55 (by decide +kernel)
theorem cells57 : tally fresh 235 cp56 = 0 :=
  carry_stamp cp56 235 (by decide +kernel)
theorem cells58 : tally fresh 95420828968565 cp57 = 0 :=
  front_stamp cp57 95420828968565 (by decide +kernel)
theorem cells59 : tally fresh 477103875270822 cp58 = 4 :=
  jump_stamp (cp58.l.drop 3) 477103875270822 (by decide +kernel)
theorem cells60 : tally fresh 1890822812912020 cp59 = 4 :=
  jump_stamp (cp59.l.drop 3) 1890822812912020 (by decide +kernel)
theorem receipt60 : Receipt 2548996820029466 104 cp60 :=
  receipt50 |>.then leg51 cells51 |>.then leg52 cells52 |>.then leg53 cells53 |>.then leg54 cells54 |>.then leg55 cells55 |>.then leg56 cells56 |>.then leg57 cells57 |>.then leg58 cells58 |>.then leg59 cells59 |>.then leg60 cells60
theorem cells61 : tally fresh 7545697587260984 cp60 = 4 :=
  jump_stamp (cp60.l.drop 3) 7545697587260984 (by decide +kernel)
theorem cells62 : tally fresh 23814851317348886 cp61 = 4 :=
  jump_stamp (cp61.l.drop 3) 23814851317348886 (by decide +kernel)
theorem cells63 : tally fresh 88891462622245990 cp62 = 4 :=
  jump_stamp (cp62.l.drop 3) 88891462622245990 (by decide +kernel)
theorem cells64 : tally fresh 20 cp63 = 4 :=
  enter_fresh (cp63.l.drop 3)
theorem cells65 : tally fresh 71113169691975670 cp64 = 0 :=
  sweep_stamp cp64 71113169691975670 (by decide +kernel)
theorem cells66 : tally fresh 8 cp65 = 0 :=
  inside_stamp 8 cp65 (by decide +kernel)
theorem cells67 : tally fresh 180 cp66 = 0 :=
  gaps_cells 30 cp67.l (cp66.r.drop 2)
theorem cells68 : tally fresh 1 cp67 = 0 :=
  inside_stamp 1 cp67 (by decide +kernel)
theorem cells69 : tally fresh 114 cp68 = 0 :=
  gaps_cells 19 cp69.l (cp68.r.drop 2)
theorem cells70 : tally fresh 80 cp69 = 0 :=
  inside_stamp 80 cp69 (by decide +kernel)
theorem receipt70 : Receipt 193914178038861399 120 cp70 :=
  receipt60 |>.then leg61 cells61 |>.then leg62 cells62 |>.then leg63 cells63 |>.then leg64 cells64 |>.then leg65 cells65 |>.then leg66 cells66 |>.then leg67 cells67 |>.then leg68 cells68 |>.then leg69 cells69 |>.then leg70 cells70
theorem cells71 : tally fresh 80 cp70 = 0 :=
  inside_stamp 80 cp70 (by decide +kernel)
theorem cells72 : tally fresh 188244087513993427 cp71 = 0 :=
  mark_stamp cp71 188244087513993427 (by decide +kernel)
theorem cells73 : tally fresh 941220422581276622 cp72 = 4 :=
  jump_stamp (cp72.l.drop 3) 941220422581276622 (by decide +kernel)
theorem cells74 : tally fresh 3746867256308220340 cp73 = 4 :=
  jump_stamp (cp73.l.drop 3) 3746867256308220340 (by decide +kernel)
theorem cells75 : tally fresh 14969454541040759978 cp74 = 4 :=
  jump_stamp (cp74.l.drop 3) 14969454541040759978 (by decide +kernel)
theorem cells76 : tally fresh 20 cp75 = 4 :=
  enter_fresh (cp75.l.drop 3)
theorem cells77 : tally fresh 11975563625034136712 cp76 = 0 :=
  sweep_stamp cp76 11975563625034136712 (by decide +kernel)
theorem cells78 : tally fresh 8 cp77 = 0 :=
  inside_stamp 8 cp77 (by decide +kernel)
theorem cells79 : tally fresh 204 cp78 = 0 :=
  gaps_cells 34 cp79.l (cp78.r.drop 2)
theorem cells80 : tally fresh 1 cp79 = 0 :=
  inside_stamp 1 cp79 (by decide +kernel)
theorem receipt80 : Receipt 32015264110517248791 136 cp80 :=
  receipt70 |>.then leg71 cells71 |>.then leg72 cells72 |>.then leg73 cells73 |>.then leg74 cells74 |>.then leg75 cells75 |>.then leg76 cells76 |>.then leg77 cells77 |>.then leg78 cells78 |>.then leg79 cells79 |>.then leg80 cells80
theorem cells81 : tally fresh 132 cp80 = 0 :=
  gaps_cells 22 cp81.l (cp80.r.drop 2)
theorem cells82 : tally fresh 80 cp81 = 0 :=
  inside_stamp 80 cp81 (by decide +kernel)
theorem cells83 : tally fresh 29 cp82 = 0 :=
  inside_stamp 29 cp82 (by decide +kernel)
theorem cells84 : tally fresh 36181478832140839078 cp83 = 0 :=
  mark_stamp cp83 36181478832140839078 (by decide +kernel)
theorem cells85 : tally fresh 180907393929273295970 cp84 = 4 :=
  jump_stamp (cp84.l.drop 3) 180907393929273295970 (by decide +kernel)
theorem cells86 : tally fresh 699033916370864694208 cp85 = 4 :=
  jump_stamp (cp85.l.drop 3) 699033916370864694208 (by decide +kernel)
theorem cells87 : tally fresh 2771540005384051392050 cp86 = 4 :=
  jump_stamp (cp86.l.drop 3) 2771540005384051392050 (by decide +kernel)
theorem cells88 : tally fresh 11067713275133653019568 cp87 = 4 :=
  jump_stamp (cp87.l.drop 3) 11067713275133653019568 (by decide +kernel)
theorem cells89 : tally fresh 44252406351126591611568 cp88 = 4 :=
  jump_stamp (cp88.l.drop 3) 44252406351126591611568 (by decide +kernel)
theorem cells90 : tally fresh 149253373870546828141748 cp89 = 4 :=
  jump_stamp (cp89.l.drop 3) 149253373870546828141748 (by decide +kernel)
theorem receipt90 : Receipt 208293171555433920243222 160 cp90 :=
  receipt80 |>.then leg81 cells81 |>.then leg82 cells82 |>.then leg83 cells83 |>.then leg84 cells84 |>.then leg85 cells85 |>.then leg86 cells86 |>.then leg87 cells87 |>.then leg88 cells88 |>.then leg89 cells89 |>.then leg90 cells90
theorem cells91 : tally fresh 569257243936510040601424 cp90 = 4 :=
  jump_stamp (cp90.l.drop 3) 569257243936510040601424 (by decide +kernel)
theorem cells92 : tally fresh 2008378793571615165982814 cp91 = 4 :=
  jump_stamp (cp91.l.drop 3) 2008378793571615165982814 (by decide +kernel)
theorem cells93 : tally fresh 7764864992066352135615498 cp92 = 4 :=
  jump_stamp (cp92.l.drop 3) 7764864992066352135615498 (by decide +kernel)
theorem cells94 : tally fresh 31040570502181954032960700 cp93 = 4 :=
  jump_stamp (cp93.l.drop 3) 31040570502181954032960700 (by decide +kernel)
theorem cells95 : tally fresh 124143392542462739891005018 cp94 = 4 :=
  jump_stamp (cp94.l.drop 3) 124143392542462739891005018 (by decide +kernel)
theorem cells96 : tally fresh 489974850070513006653077852 cp95 = 4 :=
  jump_stamp (cp95.l.drop 3) 489974850070513006653077852 (by decide +kernel)
theorem cells97 : tally fresh 1953300680181988731385052270 cp96 = 4 :=
  jump_stamp (cp96.l.drop 3) 1953300680181988731385052270 (by decide +kernel)
theorem cells98 : tally fresh 7761621885755297035184895086 cp97 = 4 :=
  jump_stamp (cp97.l.drop 3) 7761621885755297035184895086 (by decide +kernel)
theorem cells99 : tally fresh 30994906708045632768064545470 cp98 = 4 :=
  jump_stamp (cp98.l.drop 3) 30994906708045632768064545470 (by decide +kernel)
theorem cells100 : tally fresh 123960284019058960289646175000 cp99 = 4 :=
  jump_stamp (cp99.l.drop 3) 123960284019058960289646175000 (by decide +kernel)
theorem receipt100 : Receipt 165325822900358166436120154354 200 cp100 :=
  receipt90 |>.then leg91 cells91 |>.then leg92 cells92 |>.then leg93 cells93 |>.then leg94 cells94 |>.then leg95 cells95 |>.then leg96 cells96 |>.then leg97 cells97 |>.then leg98 cells98 |>.then leg99 cells99 |>.then leg100 cells100
theorem cells101 : tally fresh 495821793263100683951386068122 cp100 = 4 :=
  jump_stamp (cp100.l.drop 3) 495821793263100683951386068122 (by decide +kernel)
theorem cells102 : tally fresh 20 cp101 = 4 :=
  enter_fresh (cp101.l.drop 3)
theorem cells103 : tally fresh 396657434610478162073648522272 cp102 = 0 :=
  sweep_stamp cp102 396657434610478162073648522272 (by decide +kernel)
theorem cells104 : tally fresh 8 cp103 = 0 :=
  inside_stamp 8 cp103 (by decide +kernel)
theorem cells105 : tally fresh 312 cp104 = 0 :=
  gaps_cells 52 cp105.l (cp104.r.drop 2)
theorem cells106 : tally fresh 1 cp105 = 0 :=
  inside_stamp 1 cp105 (by decide +kernel)
theorem cells107 : tally fresh 204 cp106 = 0 :=
  gaps_cells 34 cp107.l (cp106.r.drop 2)
theorem cells108 : tally fresh 64 cp107 = 0 :=
  inside_stamp 64 cp107 (by decide +kernel)
theorem cells109 : tally fresh 79 cp108 = 0 :=
  inside_stamp 79 cp108 (by decide +kernel)
theorem cells110 : tally fresh 10 cp109 = 0 :=
  inside_stamp 10 cp109 (by decide +kernel)
theorem receipt110 : Receipt 1057805050773937012461154745446 208 cp110 :=
  receipt100 |>.then leg101 cells101 |>.then leg102 cells102 |>.then leg103 cells103 |>.then leg104 cells104 |>.then leg105 cells105 |>.then leg106 cells106 |>.then leg107 cells107 |>.then leg108 cells108 |>.then leg109 cells109 |>.then leg110 cells110
theorem cells111 : tally fresh 1294341524279440476690403264176 cp110 = 0 :=
  mark_stamp cp110 1294341524279440476690403264176 (by decide +kernel)
theorem cells112 : tally fresh 6471707621397144891437859169924 cp111 = 4 :=
  jump_stamp (cp111.l.drop 3) 6471707621397144891437859169924 (by decide +kernel)
theorem cells113 : tally fresh 23633229418516014534309786963648 cp112 = 4 :=
  jump_stamp (cp112.l.drop 3) 23633229418516014534309786963648 (by decide +kernel)
theorem cells114 : tally fresh 92279316606991313508908331047170 cp113 = 4 :=
  jump_stamp (cp113.l.drop 3) 92279316606991313508908331047170 (by decide +kernel)
theorem cells115 : tally fresh 369097459387336057873450800179222 cp114 = 4 :=
  jump_stamp (cp114.l.drop 3) 369097459387336057873450800179222 (by decide +kernel)
theorem cells116 : tally fresh 1476370030508714319199162353735922 cp115 = 4 :=
  jump_stamp (cp115.l.drop 3) 1476370030508714319199162353735922 (by decide +kernel)
theorem cells117 : tally fresh 5232246147010867086104346863975828 cp116 = 4 :=
  jump_stamp (cp116.l.drop 3) 5232246147010867086104346863975828 (by decide +kernel)
theorem cells118 : tally fresh 20255750613019475317229194169218890 cp117 = 4 :=
  jump_stamp (cp117.l.drop 3) 20255750613019475317229194169218890 (by decide +kernel)
theorem cells119 : tally fresh 67826804914834541481080067646663820 cp118 = 4 :=
  jump_stamp (cp118.l.drop 3) 67826804914834541481080067646663820 (by decide +kernel)
theorem cells120 : tally fresh 258111022122094794969894012710466532 cp119 = 4 :=
  jump_stamp (cp119.l.drop 3) 258111022122094794969894012710466532 (by decide +kernel)
theorem receipt120 : Receipt 353396027687077687081804042079430578 244 cp120 :=
  receipt110 |>.then leg111 cells111 |>.then leg112 cells112 |>.then leg113 cells113 |>.then leg114 cells114 |>.then leg115 cells115 |>.then leg116 cells116 |>.then leg117 cells117 |>.then leg118 cells118 |>.then leg119 cells119 |>.then leg120 cells120
theorem cells121 : tally fresh 1032423806078775487509921390722216428 cp120 = 4 :=
  jump_stamp (cp120.l.drop 3) 1032423806078775487509921390722216428 (by decide +kernel)
theorem cells122 : tally fresh 4129674941905498213209751266887612542 cp121 = 4 :=
  jump_stamp (cp121.l.drop 3) 4129674941905498213209751266887612542 (by decide +kernel)
theorem cells123 : tally fresh 16463153008520791981968298971731120400 cp122 = 4 :=
  jump_stamp (cp122.l.drop 3) 16463153008520791981968298971731120400 (by decide +kernel)
theorem cells124 : tally fresh 65797065274981966879197584762558486776 cp123 = 4 :=
  jump_stamp (cp123.l.drop 3) 65797065274981966879197584762558486776 (by decide +kernel)
theorem cells125 : tally fresh 250142134474631470334842473820065356086 cp124 = 4 :=
  jump_stamp (cp124.l.drop 3) 250142134474631470334842473820065356086 (by decide +kernel)
theorem cells126 : tally fresh 987522411273229483448378307285563329122 cp125 = 4 :=
  jump_stamp (cp125.l.drop 3) 987522411273229483448378307285563329122 (by decide +kernel)
theorem cells127 : tally fresh 3950068875905483791874848147270900528570 cp126 = 4 :=
  jump_stamp (cp126.l.drop 3) 3950068875905483791874848147270900528570 (by decide +kernel)
theorem cells128 : tally fresh 15800254734434501022747736004315705388348 cp127 = 4 :=
  jump_stamp (cp127.l.drop 3) 15800254734434501022747736004315705388348 (by decide +kernel)
theorem cells129 : tally fresh 20 cp128 = 4 :=
  enter_fresh (cp128.l.drop 3)
theorem cells130 : tally fresh 12640203787547600817528377839667138614690 cp129 = 0 :=
  sweep_stamp cp129 12640203787547600817528377839667138614690 (by decide +kernel)
theorem receipt130 : Receipt 33715967656694620696183150132793352083560 280 cp130 :=
  receipt120 |>.then leg121 cells121 |>.then leg122 cells122 |>.then leg123 cells123 |>.then leg124 cells124 |>.then leg125 cells125 |>.then leg126 cells126 |>.then leg127 cells127 |>.then leg128 cells128 |>.then leg129 cells129 |>.then leg130 cells130
theorem cells131 : tally fresh 8 cp130 = 0 :=
  inside_stamp 8 cp130 (by decide +kernel)
theorem cells132 : tally fresh 420 cp131 = 0 :=
  gaps_cells 70 cp132.l (cp131.r.drop 2)
theorem cells133 : tally fresh 1 cp132 = 0 :=
  inside_stamp 1 cp132 (by decide +kernel)
theorem cells134 : tally fresh 276 cp133 = 0 :=
  gaps_cells 46 cp134.l (cp133.r.drop 2)
theorem cells135 : tally fresh 80 cp134 = 0 :=
  inside_stamp 80 cp134 (by decide +kernel)
theorem cells136 : tally fresh 79 cp135 = 0 :=
  inside_stamp 79 cp135 (by decide +kernel)
theorem cells137 : tally fresh 18 cp136 = 0 :=
  inside_stamp 18 cp136 (by decide +kernel)
theorem cells138 : tally fresh 43868895893565314493924171403773583187976 cp137 = 0 :=
  mark_stamp cp137 43868895893565314493924171403773583187976 (by decide +kernel)
theorem cells139 : tally fresh 219344479467826572455007856768080757492094 cp138 = 4 :=
  jump_stamp (cp138.l.drop 3) 219344479467826572455007856768080757492094 (by decide +kernel)
theorem cells140 : tally fresh 876470498226183787208962930002777299299482 cp139 = 4 :=
  jump_stamp (cp139.l.drop 3) 876470498226183787208962930002777299299482 (by decide +kernel)
theorem receipt140 : Receipt 1173399841244270294854078108307424992063994 288 cp140 :=
  receipt130 |>.then leg131 cells131 |>.then leg132 cells132 |>.then leg133 cells133 |>.then leg134 cells134 |>.then leg135 cells135 |>.then leg136 cells136 |>.then leg137 cells137 |>.then leg138 cells138 |>.then leg139 cells139 |>.then leg140 cells140
theorem cells141 : tally fresh 3504974573259612646179831776026765659631812 cp140 = 4 :=
  jump_stamp (cp140.l.drop 3) 3504974573259612646179831776026765659631812 (by decide +kernel)
theorem cells142 : tally fresh 14019877025390518025898027393607546647123898 cp141 = 4 :=
  jump_stamp (cp141.l.drop 3) 14019877025390518025898027393607546647123898 (by decide +kernel)
theorem cells143 : tally fresh 56079486833914139544591007548546791967353564 cp142 = 4 :=
  jump_stamp (cp142.l.drop 3) 56079486833914139544591007548546791967353564 (by decide +kernel)
theorem cells144 : tally fresh 224201627479897417379600797218980591393553594 cp143 = 4 :=
  jump_stamp (cp143.l.drop 3) 224201627479897417379600797218980591393553594 (by decide +kernel)
theorem cells145 : tally fresh 896690190063830528718920765133212144471401314 cp144 = 4 :=
  jump_stamp (cp144.l.drop 3) 896690190063830528718920765133212144471401314 (by decide +kernel)
theorem cells146 : tally fresh 20 cp145 = 4 :=
  enter_fresh (cp145.l.drop 3)
theorem cells147 : tally fresh 717352152051064422974963817902640238772018934 cp146 = 0 :=
  sweep_stamp cp146 717352152051064422974963817902640238772018934 (by decide +kernel)
theorem cells148 : tally fresh 8 cp147 = 0 :=
  inside_stamp 8 cp147 (by decide +kernel)
theorem cells149 : tally fresh 468 cp148 = 0 :=
  gaps_cells 78 cp149.l (cp148.r.drop 2)
theorem cells150 : tally fresh 1 cp149 = 0 :=
  inside_stamp 1 cp149 (by decide +kernel)
theorem receipt150 : Receipt 1913021707868600909585008325081321503903147607 312 cp150 :=
  receipt140 |>.then leg141 cells141 |>.then leg142 cells142 |>.then leg143 cells143 |>.then leg144 cells144 |>.then leg145 cells145 |>.then leg146 cells146 |>.then leg147 cells147 |>.then leg148 cells148 |>.then leg149 cells149 |>.then leg150 cells150
theorem cells151 : tally fresh 306 cp150 = 0 :=
  gaps_cells 51 cp151.l (cp150.r.drop 2)
theorem cells152 : tally fresh 21 cp151 = 0 :=
  inside_stamp 21 cp151 (by decide +kernel)
theorem cells153 : tally fresh 80 cp152 = 0 :=
  inside_stamp 80 cp152 (by decide +kernel)
theorem cells154 : tally fresh 79 cp153 = 0 :=
  inside_stamp 79 cp153 (by decide +kernel)
theorem cells155 : tally fresh 74 cp154 = 0 :=
  inside_stamp 74 cp154 (by decide +kernel)
theorem cells156 : tally fresh 80 cp155 = 0 :=
  inside_stamp 80 cp155 (by decide +kernel)
theorem cells157 : tally fresh 3 cp156 = 0 :=
  inside_stamp 3 cp156 (by decide +kernel)
theorem cells158 : tally fresh 2744108399242417592600742971347973721848618182 cp157 = 0 :=
  mark_stamp cp157 2744108399242417592600742971347973721848618182 (by decide +kernel)
theorem cells159 : tally fresh 13720541996212087962999979125364228053685155868 cp158 = 4 :=
  jump_stamp (cp158.l.drop 3) 13720541996212087962999979125364228053685155868 (by decide +kernel)
theorem cells160 : tally fresh 54882146206776868911927537943944671124107139770 cp159 = 4 :=
  jump_stamp (cp159.l.drop 3) 54882146206776868911927537943944671124107139770 (by decide +kernel)
theorem receipt160 : Receipt 73259818310099975377113268365738194403544062070 320 cp160 :=
  receipt150 |>.then leg151 cells151 |>.then leg152 cells152 |>.then leg153 cells153 |>.then leg154 cells154 |>.then leg155 cells155 |>.then leg156 cells156 |>.then leg157 cells157 |>.then leg158 cells158 |>.then leg159 cells159 |>.then leg160 cells160
theorem cells161 : tally fresh 219528563049035992707626293639563702850932678252 cp160 = 4 :=
  jump_stamp (cp160.l.drop 3) 219528563049035992707626293639563702850932678252 (by decide +kernel)
theorem cells162 : tally fresh 837516810267935915137644418226854342180075354748 cp161 = 4 :=
  jump_stamp (cp161.l.drop 3) 837516810267935915137644418226854342180075354748 (by decide +kernel)
theorem cells163 : tally fresh 3309469799143535604857671099005780843234054729486 cp162 = 4 :=
  jump_stamp (cp162.l.drop 3) 3309469799143535604857671099005780843234054729486 (by decide +kernel)
theorem cells164 : tally fresh 12480063532772933498880453893975942068360494836570 cp163 = 4 :=
  jump_stamp (cp163.l.drop 3) 12480063532772933498880453893975942068360494836570 (by decide +kernel)
theorem cells165 : tally fresh 49162438467290525074971402424829837453013533903112 cp164 = 4 :=
  jump_stamp (cp164.l.drop 3) 49162438467290525074971402424829837453013533903112 (by decide +kernel)
theorem cells166 : tally fresh 196649731568416901769261780972226995020665021188422 cp165 = 4 :=
  jump_stamp (cp165.l.drop 3) 196649731568416901769261780972226995020665021188422 (by decide +kernel)
theorem cells167 : tally fresh 786598903972922408546422565270918814100906135131200 cp166 = 4 :=
  jump_stamp (cp166.l.drop 3) 786598903972922408546422565270918814100906135131200 (by decide +kernel)
theorem cells168 : tally fresh 2752800416291452536586440884391682999006869082786142 cp167 = 4 :=
  jump_stamp (cp167.l.drop 3) 2752800416291452536586440884391682999006869082786142 (by decide +kernel)
theorem cells169 : tally fresh 10617606465565573048746511256572453852481126448646644 cp168 = 4 :=
  jump_stamp (cp168.l.drop 3) 10617606465565573048746511256572453852481126448646644 (by decide +kernel)
theorem cells170 : tally fresh 42462631186863194046088947689215461157330892109877394 cp169 = 4 :=
  jump_stamp (cp169.l.drop 3) 42462631186863194046088947689215461157330892109877394 (by decide +kernel)
theorem receipt170 : Receipt 56882368981252393007799516087820787534544501433194040 360 cp170 :=
  receipt160 |>.then leg161 cells161 |>.then leg162 cells162 |>.then leg163 cells163 |>.then leg164 cells164 |>.then leg165 cells165 |>.then leg166 cells166 |>.then leg167 cells167 |>.then leg168 cells168 |>.then leg169 cells169 |>.then leg170 cells170
theorem cells171 : tally fresh 169842730072053678035458681825545848951555131415789632 cp170 = 4 :=
  jump_stamp (cp170.l.drop 3) 169842730072053678035458681825545848951555131415789632 (by decide +kernel)
theorem cells172 : tally fresh 679370897452251628846476586297678774198532918712370084 cp171 = 4 :=
  jump_stamp (cp171.l.drop 3) 679370897452251628846476586297678774198532918712370084 (by decide +kernel)
theorem cells173 : tally fresh 2717483566973043432090548157809357301621565862443183066 cp172 = 4 :=
  jump_stamp (cp172.l.drop 3) 2717483566973043432090548157809357301621565862443183066 (by decide +kernel)
theorem cells174 : tally fresh 10670279537381880387671826015992552035851428483325543336 cp173 = 4 :=
  jump_stamp (cp173.l.drop 3) 10670279537381880387671826015992552035851428483325543336 (by decide +kernel)
theorem cells175 : tally fresh 42481463419017228209996937263338878216709175986796596340 cp174 = 4 :=
  jump_stamp (cp174.l.drop 3) 42481463419017228209996937263338878216709175986796596340 (by decide +kernel)
theorem cells176 : tally fresh 169244744546795184458495149669272542773004087587521815408 cp175 = 4 :=
  jump_stamp (cp175.l.drop 3) 169244744546795184458495149669272542773004087587521815408 (by decide +kernel)
theorem cells177 : tally fresh 676297869057907009452487998551745991426658562687629321030 cp176 = 4 :=
  jump_stamp (cp176.l.drop 3) 676297869057907009452487998551745991426658562687629321030 (by decide +kernel)
theorem cells178 : tally fresh 2705191452847601840515505300126542676658017791933745740464 cp177 = 4 :=
  jump_stamp (cp177.l.drop 3) 2705191452847601840515505300126542676658017791933745740464 (by decide +kernel)
theorem cells179 : tally fresh 10820765788006381164767574503460839322687708411761080746628 cp178 = 4 :=
  jump_stamp (cp178.l.drop 3) 10820765788006381164767574503460839322687708411761080746628 (by decide +kernel)
theorem cells180 : tally fresh 43281019637565493895570246676449559203634226261155777432736 cp179 = 4 :=
  jump_stamp (cp179.l.drop 3) 43281019637565493895570246676449559203634226261155777432736 (by decide +kernel)
theorem receipt180 : Receipt 57709294814544056804493958674479311570144481918009881732764 400 cp180 :=
  receipt170 |>.then leg171 cells171 |>.then leg172 cells172 |>.then leg173 cells173 |>.then leg174 cells174 |>.then leg175 cells175 |>.then leg176 cells176 |>.then leg177 cells177 |>.then leg178 cells178 |>.then leg179 cells179 |>.then leg180 cells180
theorem cells181 : tally fresh 173122035035801944818780935356544897693749479308572702787132 cp180 = 4 :=
  jump_stamp (cp180.l.drop 3) 173122035035801944818780935356544897693749479308572702787132 (by decide +kernel)
theorem cells182 : tally fresh 692471793524105209793967919012746208560198054813607755292334 cp181 = 4 :=
  jump_stamp (cp181.l.drop 3) 692471793524105209793967919012746208560198054813607755292334 (by decide +kernel)
theorem cells183 : tally fresh 2769870827477318269694715853590113355593811312998958473228228 cp182 = 4 :=
  jump_stamp (cp182.l.drop 3) 2769870827477318269694715853590113355593811312998958473228228 (by decide +kernel)
theorem cells184 : tally fresh 11079483285964030252749350002330705975243916168174669890136612 cp183 = 4 :=
  jump_stamp (cp183.l.drop 3) 11079483285964030252749350002330705975243916168174669890136612 (by decide +kernel)
theorem cells185 : tally fresh 44317933119910878184967886597103324126158217854489093606602578 cp184 = 4 :=
  jump_stamp (cp184.l.drop 3) 44317933119910878184967886597103324126158217854489093606602578 (by decide +kernel)
theorem cells186 : tally fresh 175962375363129800277490136647286267564927216795257305784453356 cp185 = 4 :=
  jump_stamp (cp185.l.drop 3) 175962375363129800277490136647286267564927216795257305784453356 (by decide +kernel)
theorem cells187 : tally fresh 702540144336005488647579136847259225678150028003894115438034078 cp186 = 4 :=
  jump_stamp (cp186.l.drop 3) 702540144336005488647579136847259225678150028003894115438034078 (by decide +kernel)
theorem cells188 : tally fresh 2467064976914909034964040394095723790884554140891900299068027448 cp187 = 4 :=
  jump_stamp (cp187.l.drop 3) 2467064976914909034964040394095723790884554140891900299068027448 (by decide +kernel)
theorem cells189 : tally fresh 9525164307230523220229885423086559766585403463604482444082831000 cp188 = 4 :=
  jump_stamp (cp188.l.drop 3) 9525164307230523220229885423086559766585403463604482444082831000 (by decide +kernel)
theorem cells190 : tally fresh 38100657204402164227065319958601109630048113317111365497879229318 cp189 = 4 :=
  jump_stamp (cp189.l.drop 3) 38100657204402164227065319958601109630048113317111365497879229318 (by decide +kernel)
theorem receipt190 : Receipt 51030479598603458449103144244544006594635968203758602574562354848 440 cp190 :=
  receipt180 |>.then leg181 cells181 |>.then leg182 cells182 |>.then leg183 cells183 |>.then leg184 cells184 |>.then leg185 cells185 |>.then leg186 cells186 |>.then leg187 cells187 |>.then leg188 cells188 |>.then leg189 cells189 |>.then leg190 cells190
theorem cells191 : tally fresh 152402628793088728254407058100647238973809121723038381617706292580 cp190 = 4 :=
  jump_stamp (cp190.l.drop 3) 152402628793088728254407058100647238973809121723038381617706292580 (by decide +kernel)
theorem cells192 : tally fresh 608879179617386058879170027784870961239638860992250133364653111226 cp191 = 4 :=
  jump_stamp (cp191.l.drop 3) 608879179617386058879170027784870961239638860992250133364653111226 (by decide +kernel)
theorem cells193 : tally fresh 2434785382914575381378221906521717571552800087698570066957407450332 cp192 = 4 :=
  jump_stamp (cp192.l.drop 3) 2434785382914575381378221906521717571552800087698570066957407450332 (by decide +kernel)
theorem cells194 : tally fresh 9707800764302655962284065666748532548731846151043349538111383080860 cp193 = 4 :=
  jump_stamp (cp193.l.drop 3) 9707800764302655962284065666748532548731846151043349538111383080860 (by decide +kernel)
theorem cells195 : tally fresh 38799862289854978285907440707655599363090738062511118402161034462874 cp194 = 4 :=
  jump_stamp (cp194.l.drop 3) 38799862289854978285907440707655599363090738062511118402161034462874 (by decide +kernel)
theorem cells196 : tally fresh 155199449134311506202083039775278498794108152957946341982976606769476 cp195 = 4 :=
  jump_stamp (cp195.l.drop 3) 155199449134311506202083039775278498794108152957946341982976606769476 (by decide +kernel)
theorem cells197 : tally fresh 620797796512137617866785436045769324167910701847459589471866814116838 cp196 = 4 :=
  jump_stamp (cp196.l.drop 3) 620797796512137617866785436045769324167910701847459589471866814116838 (by decide +kernel)
theorem cells198 : tally fresh 2483173633799071789736984973402381792861808823266648664986480660084116 cp197 = 4 :=
  jump_stamp (cp197.l.drop 3) 2483173633799071789736984973402381792861808823266648664986480660084116 (by decide +kernel)
theorem cells199 : tally fresh 9932676982946808477217783122828828578236966704168329600362692484621556 cp198 = 4 :=
  jump_stamp (cp198.l.drop 3) 9932676982946808477217783122828828578236966704168329600362692484621556 (by decide +kernel)
theorem cells200 : tally fresh 30995298247946911057304687426957034481226545555315289504431600893903258 cp199 = 4 :=
  jump_stamp (cp199.l.drop 3) 30995298247946911057304687426957034481226545555315289504431600893903258 (by decide +kernel)
theorem receipt200 : Receipt 44238900871064321736203476407520348586977523405807845786360404206247964 480 cp200 :=
  receipt190 |>.then leg191 cells191 |>.then leg192 cells192 |>.then leg193 cells193 |>.then leg194 cells194 |>.then leg195 cells195 |>.then leg196 cells196 |>.then leg197 cells197 |>.then leg198 cells198 |>.then leg199 cells199 |>.then leg200 cells200
theorem cells201 : tally fresh 115245783307947321377652304643469845814445575258062930492442647863710714 cp200 = 4 :=
  jump_stamp (cp200.l.drop 3) 115245783307947321377652304643469845814445575258062930492442647863710714 (by decide +kernel)
theorem cells202 : tally fresh 460983133206078276802465374165207942240240498833729544168325497342175778 cp201 = 4 :=
  jump_stamp (cp201.l.drop 3) 460983133206078276802465374165207942240240498833729544168325497342175778 (by decide +kernel)
theorem cells203 : tally fresh 1843932532798602098501717652252160278946755303339708042635119022385022608 cp202 = 4 :=
  jump_stamp (cp202.l.drop 3) 1843932532798602098501717652252160278946755303339708042635119022385022608 (by decide +kernel)
theorem cells204 : tally fresh 7369595245347128712086222292972801310737597245864967297381973295127041332 cp203 = 4 :=
  jump_stamp (cp203.l.drop 3) 7369595245347128712086222292972801310737597245864967297381973295127041332 (by decide +kernel)
theorem cells205 : tally fresh 29472246095541235166424240855855365241917766988221375247536719508493700004 cp204 = 4 :=
  jump_stamp (cp204.l.drop 3) 29472246095541235166424240855855365241917766988221375247536719508493700004 (by decide +kernel)
theorem cells206 : tally fresh 117888696809400491058872486975260531997630685556385073518277495478495571418 cp205 = 4 :=
  jump_stamp (cp205.l.drop 3) 117888696809400491058872486975260531997630685556385073518277495478495571418 (by decide +kernel)
theorem cells207 : tally fresh 471554499664837514628665471452881198236554800579913177774903802387515943728 cp206 = 4 :=
  jump_stamp (cp206.l.drop 3) 471554499664837514628665471452881198236554800579913177774903802387515943728 (by decide +kernel)
theorem cells208 : tally fresh 1886217998633021985597522589137045282982715439367918507168731554647171426656 cp207 = 4 :=
  jump_stamp (cp207.l.drop 3) 1886217998633021985597522589137045282982715439367918507168731554647171426656 (by decide +kernel)
theorem cells209 : tally fresh 7544871994505759869472951059873701618831647818371590335423170671501394202246 cp208 = 4 :=
  jump_stamp (cp208.l.drop 3) 7544871994505759869472951059873701618831647818371590335423170671501394202246 (by decide +kernel)
theorem cells210 : tally fresh 30179451168498565344881156880734371596986492662691835714568142245950672398562 cp209 = 4 :=
  jump_stamp (cp209.l.drop 3) 30179451168498565344881156880734371596986492662691835714568142245950672398562 (by decide +kernel)
theorem receipt210 : Receipt 40239290599802657261536096990129556754003285189702566459361226710340667441010 520 cp210 :=
  receipt200 |>.then leg201 cells201 |>.then leg202 cells202 |>.then leg203 cells203 |>.then leg204 cells204 |>.then leg205 cells205 |>.then leg206 cells206 |>.then leg207 cells207 |>.then leg208 cells208 |>.then leg209 cells209 |>.then leg210 cells210
theorem cells211 : tally fresh 120717767864469787246513980164177051497063031659901222524894391891704442662626 cp210 = 4 :=
  jump_stamp (cp210.l.drop 3) 120717767864469787246513980164177051497063031659901222524894391891704442662626 (by decide +kernel)
theorem cells212 : tally fresh 471434815730736808697308169050911869361465807431757340283617892168517140708050 cp211 = 4 :=
  jump_stamp (cp211.l.drop 3) 471434815730736808697308169050911869361465807431757340283617892168517140708050 (by decide +kernel)
theorem cells213 : tally fresh 1874303007195804894500484924597851140768930755586929451195371264110161814304924 cp212 = 4 :=
  jump_stamp (cp212.l.drop 3) 1874303007195804894500484924597851140768930755586929451195371264110161814304924 (by decide +kernel)
theorem cells214 : tally fresh 7497212028756259631334789058596737547793940066663254569868673209344937620551570 cp213 = 4 :=
  jump_stamp (cp213.l.drop 3) 7497212028756259631334789058596737547793940066663254569868673209344937620551570 (by decide +kernel)
theorem cells215 : tally fresh 29988848114998078578672005594592283175693430500391440563623508050874292187587604 cp214 = 4 :=
  jump_stamp (cp214.l.drop 3) 29988848114998078578672005594592283175693430500391440563623508050874292187587604 (by decide +kernel)
theorem cells216 : tally fresh 119680922322325218574420871221472684503424087613178363533112183008968191602384398 cp215 = 4 :=
  jump_stamp (cp215.l.drop 3) 119680922322325218574420871221472684503424087613178363533112183008968191602384398 (by decide +kernel)
theorem cells217 : tally fresh 478449219151633778557416333728994289813544566631169529585068759222450536649081008 cp216 = 4 :=
  jump_stamp (cp216.l.drop 3) 478449219151633778557416333728994289813544566631169529585068759222450536649081008 (by decide +kernel)
theorem cells218 : tally fresh 1881744863888597515180401636415465293268171474169848586908376670896621639311637978 cp217 = 4 :=
  jump_stamp (cp217.l.drop 3) 1881744863888597515180401636415465293268171474169848586908376670896621639311637978 (by decide +kernel)
theorem cells219 : tally fresh 7494927442836452461672342847161349307083471667122850632886303308468425720808678640 cp218 = 4 :=
  jump_stamp (cp218.l.drop 3) 7494927442836452461672342847161349307083471667122850632886303308468425720808678640 (by decide +kernel)
theorem cells220 : tally fresh 29979709771318202861302209133495658204872311831300217446392005576501483313594053076 cp219 = 4 :=
  jump_stamp (cp219.l.drop 3) 29979709771318202861302209133495658204872311831300217446392005576501483313594053076 (by decide +kernel)
theorem receipt220 : Receipt 39994504974542356987644503459846931869882792460284187545018821924133049355839090884 560 cp220 :=
  receipt210 |>.then leg211 cells211 |>.then leg212 cells212 |>.then leg213 cells213 |>.then leg214 cells214 |>.then leg215 cells215 |>.then leg216 cells216 |>.then leg217 cells217 |>.then leg218 cells218 |>.then leg219 cells219 |>.then leg220 cells220
theorem cells221 : tally fresh 119918839085245204459821674278832893796014844394928604287737735395698847845196672144 cp220 = 4 :=
  jump_stamp (cp220.l.drop 3) 119918839085245204459821674278832893796014844394928604287737735395698847845196672144 (by decide +kernel)
theorem cells222 : tally fresh 479569651029073985304900503606041287457425260653122437590382001093136282253334300690 cp221 = 4 :=
  jump_stamp (cp221.l.drop 3) 479569651029073985304900503606041287457425260653122437590382001093136282253334300690 (by decide +kernel)
theorem cells223 : tally fresh 1918172898804389108685215820914874862103015613541092975260664553516290566117972047038 cp222 = 4 :=
  jump_stamp (cp222.l.drop 3) 1918172898804389108685215820914874862103015613541092975260664553516290566117972047038 (by decide +kernel)
theorem cells224 : tally fresh 7672689124986319371995360914145152596403162116297096116233316563740385826511277024920 cp223 = 4 :=
  jump_stamp (cp223.l.drop 3) 7672689124986319371995360914145152596403162116297096116233316563740385826511277024920 (by decide +kernel)
theorem cells225 : tally fresh 30690754029714040425235941287066263533603542879084498014589362092039720454942364547794 cp224 = 4 :=
  jump_stamp (cp224.l.drop 3) 30690754029714040425235941287066263533603542879084498014589362092039720454942364547794 (by decide +kernel)
theorem cells226 : tally fresh 122763016118827892147907310998991721374401486947653232954134557167235464816661051141468 cp225 = 4 :=
  jump_stamp (cp225.l.drop 3) 122763016118827892147907310998991721374401486947653232954134557167235464816661051141468 (by decide +kernel)
theorem cells227 : tally fresh 491052064475283299038592789846693552737592442228983723895973716592124299838181589386846 cp226 = 4 :=
  jump_stamp (cp226.l.drop 3) 491052064475283299038592789846693552737592442228983723895973716592124299838181589386846 (by decide +kernel)
theorem cells228 : tally fresh 1947835160265719012006296959581275568599974030845134248081839247074624868429153118369472 cp227 = 4 :=
  jump_stamp (cp227.l.drop 3) 1947835160265719012006296959581275568599974030845134248081839247074624868429153118369472 (by decide +kernel)
theorem cells229 : tally fresh 7774967543427461863877113638519603632049497101888604867311547869995509676410900084304332 cp228 = 4 :=
  jump_stamp (cp228.l.drop 3) 7774967543427461863877113638519603632049497101888604867311547869995509676410900084304332 (by decide +kernel)
theorem cells230 : tally fresh 30670084660763118258584050142099680468851902423428839258841745093526501053909275532921688 cp229 = 4 :=
  jump_stamp (cp229.l.drop 3) 30670084660763118258584050142099680468851902423428839258841745093526501053909275532921688 (by decide +kernel)
theorem receipt230 : Receipt 41047623544099003936106629725749715955718600528845646353420746966123704728431197359807276 600 cp230 :=
  receipt220 |>.then leg221 cells221 |>.then leg222 cells222 |>.then leg223 cells223 |>.then leg224 cells224 |>.then leg225 cells225 |>.then leg226 cells226 |>.then leg227 cells227 |>.then leg228 cells228 |>.then leg229 cells229 |>.then leg230 cells230
theorem cells231 : tally fresh 122250553130105743837411796156419987816061510580344767067214215280293728783688446146421778 cp230 = 4 :=
  jump_stamp (cp230.l.drop 3) 122250553130105743837411796156419987816061510580344767067214215280293728783688446146421778 (by decide +kernel)
theorem cells232 : tally fresh 489002212520394027327337855576824058517993819271855935613462539327313145168899929180236662 cp231 = 4 :=
  jump_stamp (cp231.l.drop 3) 489002212520394027327337855576824058517993819271855935613462539327313145168899929180236662 (by decide +kernel)
theorem cells233 : tally fresh 1956008850081547161287042093258440341325723001526340890781055156595009190566505438338193340 cp232 = 4 :=
  jump_stamp (cp232.l.drop 3) 1956008850081547161287042093258440341325723001526340890781055156595009190566505438338193340 (by decide +kernel)
theorem cells234 : tally fresh 7824034752769659652393336767488945282159905545197138021757671806113056953773945292125675876 cp233 = 4 :=
  jump_stamp (cp233.l.drop 3) 7824034752769659652393336767488945282159905545197138021757671806113056953773945292125675876 (by decide +kernel)
theorem cells235 : tally fresh 31296138363522109616818515464410965045496635509834088009877115574743023331947234403637143876 cp234 = 4 :=
  jump_stamp (cp234.l.drop 3) 31296138363522109616818515464410965045496635509834088009877115574743023331947234403637143876 (by decide +kernel)
theorem cells236 : tally fresh 125184548273638059198663206072412108652602790175757156900737367653523717803663513390195347904 cp235 = 4 :=
  jump_stamp (cp235.l.drop 3) 125184548273638059198663206072412108652602790175757156900737367653523717803663513390195347904 (by decide +kernel)
theorem cells237 : tally fresh 500738187914101857526041968504416683081027407999264479512018751415848651978749149163412973054 cp236 = 4 :=
  jump_stamp (cp236.l.drop 3) 500738187914101857526041968504416683081027407999264479512018751415848651978749149163412973054 (by decide +kernel)
theorem cells238 : tally fresh 2002952751656377787329323121071638298151947404624003649699267009322365106906318377238955468998 cp237 = 4 :=
  jump_stamp (cp237.l.drop 3) 2002952751656377787329323121071638298151947404624003649699267009322365106906318377238955468998 (by decide +kernel)
theorem cells239 : tally fresh 8011811006625481506542447731340524758435627387762220519660469617055715917439770837568636974758 cp238 = 4 :=
  jump_stamp (cp238.l.drop 3) 8011811006625481506542447731340524758435627387762220519660469617055715917439770837568636974758 (by decide +kernel)
theorem cells240 : tally fresh 32043622629210427575373222331681143776967786912439167747726728252391125548638936660510670085228 cp239 = 4 :=
  jump_stamp (cp239.l.drop 3) 32043622629210427575373222331681143776967786912439167747726728252391125548638936660510670085228 (by decide +kernel)
theorem receipt240 : Receipt 42726037606035594701175298109276752969720263940987352166770670937877603762822407242578658328750 640 cp240 :=
  receipt230 |>.then leg231 cells231 |>.then leg232 cells232 |>.then leg233 cells233 |>.then leg234 cells234 |>.then leg235 cells235 |>.then leg236 cells236 |>.then leg237 cells237 |>.then leg238 cells238 |>.then leg239 cells239 |>.then leg240 cells240
theorem cells241 : tally fresh 128170869119550211850696320733043619851096424997704027151167535879770906164499973295283834502412 cp240 = 4 :=
  jump_stamp (cp240.l.drop 3) 128170869119550211850696320733043619851096424997704027151167535879770906164499973295283834502412 (by decide +kernel)
theorem cells242 : tally fresh 512345479397683125266989629721653219620626048886531595425412384166117639262895656327966886006278 cp241 = 4 :=
  jump_stamp (cp241.l.drop 3) 512345479397683125266989629721653219620626048886531595425412384166117639262895656327966886006278 (by decide +kernel)
theorem cells243 : tally fresh 2049043920510214778932162865676091618698744544388070888889547001701401476018137011959925174524806 cp242 = 4 :=
  jump_stamp (cp242.l.drop 3) 2049043920510214778932162865676091618698744544388070888889547001701401476018137011959925174524806 (by decide +kernel)
theorem cells244 : tally fresh 8196175682040828761527210435687633358202684059860172843645028653614471434318369510786956195396118 cp243 = 4 :=
  jump_stamp (cp243.l.drop 3) 8196175682040828761527210435687633358202684059860172843645028653614471434318369510786956195396118 (by decide +kernel)
theorem cells245 : tally fresh 32784702728163284691907400715733800316218442121533497784837018772498976065570602899824938610773420 cp244 = 4 :=
  jump_stamp (cp244.l.drop 3) 32784702728163284691907400715733800316218442121533497784837018772498976065570602899824938610773420 (by decide +kernel)
theorem cells246 : tally fresh 131099255597172879080640389059650048330013143239464314651603678229994945184730568666496976587956094 cp245 = 4 :=
  jump_stamp (cp245.l.drop 3) 131099255597172879080640389059650048330013143239464314651603678229994945184730568666496976587956094 (by decide +kernel)
theorem cells247 : tally fresh 524357467073211256635572342435315040385191947710327255682009033113950859408763671266983515528927418 cp246 = 4 :=
  jump_stamp (cp246.l.drop 3) 524357467073211256635572342435315040385191947710327255682009033113950859408763671266983515528927418 (by decide +kernel)
theorem cells248 : tally fresh 2097054049339017371299498182936481572787205434833258611494621235699274200901125202371440034796691332 cp247 = 4 :=
  jump_stamp (cp247.l.drop 3) 2097054049339017371299498182936481572787205434833258611494621235699274200901125202371440034796691332 (by decide +kernel)
theorem cells249 : tally fresh 8387840378402241829955201544941147702395259383321542748664120254826875137003021517300748273643073650 cp248 = 4 :=
  jump_stamp (cp248.l.drop 3) 8387840378402241829955201544941147702395259383321542748664120254826875137003021517300748273643073650 (by decide +kernel)
theorem cells250 : tally fresh 33551361513608936237118530568099456098190528356970276224462940791309298026743505103366577508379824742 cp249 = 4 :=
  jump_stamp (cp249.l.drop 3) 33551361513608936237118530568099456098190528356970276224462940791309298026743505103366577508379824742 (by decide +kernel)
theorem receipt250 : Receipt 44735425828737417171253628662737711960973759579538476119447409938198191784366243390431683958296005020 680 cp250 :=
  receipt240 |>.then leg241 cells241 |>.then leg242 cells242 |>.then leg243 cells243 |>.then leg244 cells244 |>.then leg245 cells245 |>.then leg246 cells246 |>.then leg247 cells247 |>.then leg248 cells248 |>.then leg249 cells249 |>.then leg250 cells250
theorem cells251 : tally fresh 134205446054435713865771846660732689681371604251551445001414985241771304188102719855622618048409884034 cp250 = 4 :=
  jump_stamp (cp250.l.drop 3) 134205446054435713865771846660732689681371604251551445001414985241771304188102719855622618048409884034 (by decide +kernel)
theorem cells252 : tally fresh 536821778655276367424099175512573987884487045151189148840396300585351546671638718058403187818900747476 cp251 = 4 :=
  jump_stamp (cp251.l.drop 3) 536821778655276367424099175512573987884487045151189148840396300585351546671638718058403187818900747476 (by decide +kernel)
theorem cells253 : tally fresh 2147287109058638981657408490919939180696948808749684903691359761551273346199176451402381245673757953620 cp252 = 4 :=
  jump_stamp (cp252.l.drop 3) 2147287109058638981657408490919939180696948808749684903691359761551273346199176451402381245673757953620 (by decide +kernel)
theorem cells254 : tally fresh 8551632091237313280331724986694474281083475933088424351050655420953433074078374620082851665035768676648 cp253 = 4 :=
  jump_stamp (cp253.l.drop 3) 8551632091237313280331724986694474281083475933088424351050655420953433074078374620082851665035768676648 (by decide +kernel)
theorem cells255 : tally fresh 34169012019952010475028990969792614682629584430443161917269075637539503642667851622465770901923382949830 cp254 = 4 :=
  jump_stamp (cp254.l.drop 3) 34169012019952010475028990969792614682629584430443161917269075637539503642667851622465770901923382949830 (by decide +kernel)
theorem cells256 : tally fresh 136676048079808010071428833652825360786054456325238024348213199149883436517648122005147773569497618220330 cp255 = 4 :=
  jump_stamp (cp255.l.drop 3) 136676048079808010071428833652825360786054456325238024348213199149883436517648122005147773569497618220330 (by decide +kernel)
theorem cells257 : tally fresh 546704192319232008457028204384956345199753943904416593207316245597749954954823481891981426470380221130774 cp256 = 4 :=
  jump_stamp (cp256.l.drop 3) 546704192319232008457028204384956345199753943904416593207316245597749954954823481891981426470380221130774 (by decide +kernel)
theorem cells258 : tally fresh 2186785661711064198584580255697390035517219701591264554807557520193886593116870657224579053998217207687836 cp257 = 4 :=
  jump_stamp (cp257.l.drop 3) 2186785661711064198584580255697390035517219701591264554807557520193886593116870657224579053998217207687836 (by decide +kernel)
theorem cells259 : tally fresh 8747111539278392959094788460947124796787082732338652877750803162597297519020168003484535763370986211377318 cp258 = 4 :=
  jump_stamp (cp258.l.drop 3) 8747111539278392959094788460947124796787082732338652877750803162597297519020168003484535763370986211377318 (by decide +kernel)
theorem cells260 : tally fresh 34988446065978124970420323661600906390580774039639204846851188274153753668772589814379226086548212709065892 cp259 = 4 :=
  jump_stamp (cp259.l.drop 3) 34988446065978124970420323661600906390580774039639204846851188274153753668772589814379226086548212709065892 (by decide +kernel)
theorem receipt260 : Receipt 46651307201237408558863628665381446001404821715380040447207050751208380703487689589360725565259752483698778 720 cp260 :=
  receipt250 |>.then leg251 cells251 |>.then leg252 cells252 |>.then leg253 cells253 |>.then leg254 cells254 |>.then leg255 cells255 |>.then leg256 cells256 |>.then leg257 cells257 |>.then leg258 cells258 |>.then leg259 cells259 |>.then leg260 cells260
theorem cells261 : tally fresh 139953784172777053015722464464216032765755539268841398629423313111716224979752817915894809689338466899963988 cp260 = 4 :=
  jump_stamp (cp260.l.drop 3) 139953784172777053015722464464216032765755539268841398629423313111716224979752817915894809689338466899963988 (by decide +kernel)
theorem cells262 : tally fresh 559815136691108179470314236505086750767891142525314962853126261763218362585216669674859292615746271005484682 cp261 = 4 :=
  jump_stamp (cp261.l.drop 3) 559815136691108179470314236505086750767891142525314962853126261763218362585216669674859292615746271005484682 (by decide +kernel)
theorem cells263 : tally fresh 2239260546764432685288681324668569622776433555551209163372620395005009333187367948612140887310860014821769822 cp262 = 4 :=
  jump_stamp (cp262.l.drop 3) 2239260546764432685288681324668569622776433555551209163372620395005009333187367948612140887310860014821769822 (by decide +kernel)
theorem cells264 : tally fresh 8957042175392393281571390064540047570784038823920861521441103427443256038940814280755796126062518198221780654 cp263 = 4 :=
  jump_stamp (cp263.l.drop 3) 8957042175392393281571390064540047570784038823920861521441103427443256038940814280755796126062518198221780654 (by decide +kernel)
theorem cells265 : tally fresh 35828168689904235666702225024025959362814459897399470728213764917448363536809925913035122261138014111754287758 cp264 = 4 :=
  jump_stamp (cp264.l.drop 3) 35828168689904235666702225024025959362814459897399470728213764917448363536809925913035122261138014111754287758 (by decide +kernel)
theorem cells266 : tally fresh 142074563037618681017043025672047344591613010802441112003224925654351966881157421810712152827533455163384137542 cp265 = 4 :=
  jump_stamp (cp265.l.drop 3) 142074563037618681017043025672047344591613010802441112003224925654351966881157421810712152827533455163384137542 (by decide +kernel)
theorem cells267 : tally fresh 567060140428476462418406228264132885506807214422607676201415968350627785627438454383107638174369321994818106944 cp266 = 4 :=
  jump_stamp (cp266.l.drop 3) 567060140428476462418406228264132885506807214422607676201415968350627785627438454383107638174369321994818106944 (by decide +kernel)
theorem cells268 : tally fresh 2268240561713905816298827476792311504605014698791178910628349835807088853455110467810293504048222292574489085104 cp267 = 4 :=
  jump_stamp (cp267.l.drop 3) 2268240561713905816298827476792311504605014698791178910628349835807088853455110467810293504048222292574489085104 (by decide +kernel)
theorem cells269 : tally fresh 9072962246855623231820512470905025980997844636265463844728898128076212901744947547839838221514929863380542046772 cp268 = 4 :=
  jump_stamp (cp268.l.drop 3) 9072962246855623231820512470905025980997844636265463844728898128076212901744947547839838221514929863380542046772 (by decide +kernel)
theorem cells270 : tally fresh 36290457258484552610963439590189727721190035239764784257391697620334950720345733299601749518004859897512181265488 cp269 = 4 :=
  jump_stamp (cp269.l.drop 3) 36290457258484552610963439590189727721190035239764784257391697620334950720345733299601749518004859897512181265488 (by decide +kernel)
theorem receipt270 : Receipt 48388565662160302986792835988566114697677224783826856878768543723588754999931593756765284208672296567440601627532 760 cp270 :=
  receipt260 |>.then leg261 cells261 |>.then leg262 cells262 |>.then leg263 cells263 |>.then leg264 cells264 |>.then leg265 cells265 |>.then leg266 cells266 |>.then leg267 cells267 |>.then leg268 cells268 |>.then leg269 cells269 |>.then leg270 cells270
theorem cells271 : tally fresh 145160437305000270127535148067328534681958797653762065893614157521473166008244398086456808796705424557222376334990 cp270 = 4 :=
  jump_stamp (cp270.l.drop 3) 145160437305000270127535148067328534681958797653762065893614157521473166008244398086456808796705424557222376334990 (by decide +kernel)
theorem cells272 : tally fresh 8385711649491729837366341051064051767040312692707847862825869313871090295845916683647408075974528715692667558066348 cp271 = 4 :=
  jump_stamp (cp271.l.drop 3) 8385711649491729837366341051064051767040312692707847862825869313871090295845916683647408075974528715692667558066348 (by decide +kernel)
theorem cells273 : tally fresh 41347916498238648106321564663050944696473728272924191050482253970492731568128426276757116367230552667215776136790716 cp272 = 4 :=
  jump_stamp (cp272.l.drop 3) 41347916498238648106321564663050944696473728272924191050482253970492731568128426276757116367230552667215776136790716 (by decide +kernel)
theorem cells274 : tally fresh 165391665992954592391110466077469217467574565792983930368083481433064150108085314009743062468125011053436796294399430 cp273 = 4 :=
  jump_stamp (cp273.l.drop 3) 165391665992954592391110466077469217467574565792983930368083481433064150108085314009743062468125011053436796294399430 (by decide +kernel)
theorem cells275 : tally fresh 661566663971818369530266071735142308551977915873222887638175465859539411998939130620580070188907877782103258722206496 cp274 = 4 :=
  jump_stamp (cp274.l.drop 3) 661566663971818369530266071735142308551977915873222887638175465859539411998939130620580070188907877782103258722206496 (by decide +kernel)
theorem cells276 : tally fresh 1928039480417177498264829603607569581685153233282236920149896747292090632446370973530134813787781149375341385794890718 cp275 = 4 :=
  jump_stamp (cp275.l.drop 3) 1928039480417177498264829603607569581685153233282236920149896747292090632446370973530134813787781149375341385794890718 (by decide +kernel)
theorem cells277 : tally fresh 6993930746198614013203083731097278674217854502918293050195615986469823634036681729853949322211275768483308101505335336 cp276 = 4 :=
  jump_stamp (cp276.l.drop 3) 6993930746198614013203083731097278674217854502918293050195615986469823634036681729853949322211275768483308101505335336 (by decide +kernel)
theorem cells278 : tally fresh 27975722984011608525221057181759287831274972335881278017809659072803500352125810911710953883045865811684836088148793548 cp277 = 4 :=
  jump_stamp (cp277.l.drop 3) 27975722984011608525221057181759287831274972335881278017809659072803500352125810911710953883045865811684836088148793548 (by decide +kernel)
theorem cells279 : tally fresh 111902891935263586573292950984407324459503443667733217888261296594642497741025539204787452021238272886097102516659811742 cp278 = 4 :=
  jump_stamp (cp278.l.drop 3) 111902891935263586573292950984407324459503443667733217888261296594642497741025539204787452021238272886097102516659811742 (by decide +kernel)
theorem cells280 : tally fresh 447611567741054346258175792341101107048053739037050929707381015819585117053893900484408789136596634446847504305475523442 cp279 = 4 :=
  jump_stamp (cp279.l.drop 3) 447611567741054346258175792341101107048053739037050929707381015819585117053893900484408789136596634446847504305475523442 (by decide +kernel)
theorem receipt280 : Receipt 597289038394060803368595892613483350011867608935520232029639823674071241859420310267873850056073073410427665559273780298 800 cp280 :=
  receipt270 |>.then leg271 cells271 |>.then leg272 cells272 |>.then leg273 cells273 |>.then leg274 cells274 |>.then leg275 cells275 |>.then leg276 cells276 |>.then leg277 cells277 |>.then leg278 cells278 |>.then leg279 cells279 |>.then leg280 cells280
theorem cells281 : tally fresh 1790446270964217384997707157767876237402254920514321776983841753425372791447579749144015889346622191332771769619252877372 cp280 = 4 :=
  jump_stamp (cp280.l.drop 3) 1790446270964217384997707157767876237402254920514321776983841753425372791447579749144015889346622191332771769619252877372 (by decide +kernel)
theorem cells282 : tally fresh 5801581779775811683021937085753652839290116472489995264258642438342152164240635982987578937448861536719854991628670597340 cp281 = 4 :=
  jump_stamp (cp281.l.drop 3) 5801581779775811683021937085753652839290116472489995264258642438342152164240635982987578937448861536719854991628670597340 (by decide +kernel)
theorem cells283 : tally fresh 21846123815022188875118856797696759246841562680392689213357775160203121132069896597827094290609543158798175203261357704604 cp282 = 4 :=
  jump_stamp (cp282.l.drop 3) 21846123815022188875118856797696759246841562680392689213357775160203121132069896597827094290609543158798175203261357704604 (by decide +kernel)
theorem cells284 : tally fresh 87384460236083247594271682942751392415265090650691405328589398856414742242372524828636416999695513811359860371761800007000 cp283 = 4 :=
  jump_stamp (cp283.l.drop 3) 87384460236083247594271682942751392415265090650691405328589398856414742242372524828636416999695513811359860371761800007000 (by decide +kernel)
theorem cells285 : tally fresh 349537805920327482470882987522969925088959202531886269789515617379107653241446028460833817038590265512035013845714347519602 cp284 = 4 :=
  jump_stamp (cp284.l.drop 3) 349537805920327482470882987522969925088959202531886269789515617379107653241446028460833817038590265512035013845714347519602 (by decide +kernel)
theorem cells286 : tally fresh 1398151223681309929847696034217034832986917733638449970708115264905892621954847976480558569832020115299044898777149474421648 cp285 = 4 :=
  jump_stamp (cp285.l.drop 3) 1398151223681309929847696034217034832986917733638449970708115264905892621954847976480558569832020115299044898777149474421648 (by decide +kernel)
theorem cells287 : tally fresh 5592604894725239719354948220993294464578751858064704774382512749964442722968561589798421476092869234787503130634302018865038 cp286 = 4 :=
  jump_stamp (cp286.l.drop 3) 5592604894725239719354948220993294464578751858064704774382512749964442722968561589798421476092869234787503130634302018865038 (by decide +kernel)
theorem cells288 : tally fresh 22370419578695740094860217644410465585508740165111267921230136001530370661785404250424830721719844223557561935843569616493532 cp287 = 4 :=
  jump_stamp (cp287.l.drop 3) 22370419578695740094860217644410465585508740165111267921230136001530370661785404250424830721719844223557561935843569616493532 (by decide +kernel)
theorem cells289 : tally fresh 89481678314577741596881295338079150069228693393297520508620624587599723327679508899028565674074277571443800502257625751145790 cp288 = 4 :=
  jump_stamp (cp288.l.drop 3) 89481678314577741596881295338079150069228693393297520508620624587599723327679508899028565674074277571443800502257625751145790 (by decide +kernel)
theorem cells290 : tally fresh 357926713256669216129342078051804973606075456331311759564879757379424510165992313212598520563000196294791269494648173770311178 cp289 = 4 :=
  jump_stamp (cp289.l.drop 3) 357926713256669216129342078051804973606075456331311759564879757379424510165992313212598520563000196294791269494648173770311178 (by decide +kernel)
theorem receipt290 : Receipt 477236524975409814479097897056904471647556329576288612941425880898836106613194072014260593801724954319162836066008365333723402 840 cp290 :=
  receipt280 |>.then leg281 cells281 |>.then leg282 cells282 |>.then leg283 cells283 |>.then leg284 cells284 |>.then leg285 cells285 |>.then leg286 cells286 |>.then leg287 cells287 |>.then leg288 cells288 |>.then leg289 cells289 |>.then leg290 cells290
theorem cells291 : tally fresh 1431706853025035114259185208906708267753462508083368715789916270865946221182702553976590725407631506038343004671930874505501448 cp290 = 4 :=
  jump_stamp (cp290.l.drop 3) 1431706853025035114259185208906708267753462508083368715789916270865946221182702553976590725407631506038343004671930874505501448 (by decide +kernel)
theorem cells292 : tally fresh 5726827412100140457000044857770991926828076898008641472106919987531186236396169674048696032327622522274030362927613573561560448 cp291 = 4 :=
  jump_stamp (cp291.l.drop 3) 5726827412100140457000044857770991926828076898008641472106919987531186236396169674048696032327622522274030362927613573561560448 (by decide +kernel)
theorem cells293 : tally fresh 22907309648400561827963483453228126563126534457709732497374934783469036551921833180562391171817775875266427353211401960179168094 cp292 = 4 :=
  jump_stamp (cp292.l.drop 3) 22907309648400561827963483453228126563126534457709732497374934783469036551921833180562391171817775875266427353211401960179168094 (by decide +kernel)
theorem cells294 : tally fresh 62866069514300495529686428169752053811126665902491987249400696010556581647960912371208584758430819190841850881929896894737395610 cp293 = 4 :=
  jump_stamp (cp293.l.drop 3) 62866069514300495529686428169752053811126665902491987249400696010556581647960912371208584758430819190841850881929896894737395610 (by decide +kernel)
theorem cells295 : tally fresh 222701108977900230336578207035847762803127191681621006257503740649124208838416566735653716657173721267959393874097932536774550046 cp294 = 4 :=
  jump_stamp (cp294.l.drop 3) 222701108977900230336578207035847762803127191681621006257503740649124208838416566735653716657173721267959393874097932536774550046 (by decide +kernel)
theorem cells296 : tally fresh 890804142108948125680268849514365258869824398546624929793917501835228491839906290510393944091861660853223621752302272624303953958 cp295 = 4 :=
  jump_stamp (cp295.l.drop 3) 890804142108948125680268849514365258869824398546624929793917501835228491839906290510393944091861660853223621752302272624303953958 (by decide +kernel)
theorem cells297 : tally fresh 3563216274633139707055031419428435243136613226006640623939572545520180273230356694324382053991471467348818645226320432383744428418 cp296 = 4 :=
  jump_stamp (cp296.l.drop 3) 3563216274633139707055031419428435243136613226006640623939572545520180273230356694324382053991471467348818645226320432383744428418 (by decide +kernel)
theorem cells298 : tally fresh 14252865098532558828182548996389359640900221214477933103320279257628750616424913589969984403187996559900034092114381685034589419192 cp297 = 4 :=
  jump_stamp (cp297.l.drop 3) 14252865098532558828182548996389359640900221214477933103320279257628750616424913589969984403187996559900034092114381685034589419192 (by decide +kernel)
theorem cells299 : tally fresh 57011460394130235312692619304233057231954653168363103020843106101825170636957921090507019147073373978295173310726101105088368318334 cp298 = 4 :=
  jump_stamp (cp298.l.drop 3) 57011460394130235312692619304233057231954653168363103020843106101825170636957921090507019147073373978295173310726101105088368318334 (by decide +kernel)
theorem cells300 : tally fresh 183906220947142933404721461646254614751976292532883465848693396195243441748543565467661067037845058878292390090925406541777619905848 cp299 = 4 :=
  jump_stamp (cp299.l.drop 3) 183906220947142933404721461646254614751976292532883465848693396195243441748543565467661067037845058878292390090925406541777619905848 (by decide +kernel)
theorem receipt300 : Receipt 259940677115478517251411896662442394674681214028055258551395389235635217562599154511560310826128721840006338969057416821113717924798 880 cp300 :=
  receipt290 |>.then leg291 cells291 |>.then leg292 cells292 |>.then leg293 cells293 |>.then leg294 cells294 |>.then leg295 cells295 |>.then leg296 cells296 |>.then leg297 cells297 |>.then leg298 cells298 |>.then leg299 cells299 |>.then leg300 cells300
theorem cells301 : tally fresh 691485263159193725772836831014340844832062849990964917160094556552279428854374059377484949733435923848894989893028817097231208558498 cp300 = 4 :=
  jump_stamp (cp300.l.drop 3) 691485263159193725772836831014340844832062849990964917160094556552279428854374059377484949733435923848894989893028817097231208558498 (by decide +kernel)
theorem cells302 : tally fresh 20 cp301 = 4 :=
  enter_fresh (cp301.l.drop 3)
theorem cells303 : tally fresh 553188210527354980618269464811472675865650279992771933728075645238075023115695171519865384363069080571291248200855904915202159587704 cp302 = 0 :=
  sweep_stamp cp302 553188210527354980618269464811472675865650279992771933728075645238075023115695171519865384363069080571291248200855904915202159587704 (by decide +kernel)
theorem cells304 : tally fresh 8 cp303 = 0 :=
  inside_stamp 8 cp303 (by decide +kernel)
theorem cells305 : tally fresh 1332 cp304 = 0 :=
  gaps_cells 222 cp305.l (cp304.r.drop 2)
theorem cells306 : tally fresh 1 cp305 = 0 :=
  inside_stamp 1 cp305 (by decide +kernel)
theorem cells307 : tally fresh 882 cp306 = 0 :=
  gaps_cells 147 cp307.l (cp306.r.drop 2)
theorem cells308 : tally fresh 21 cp307 = 0 :=
  inside_stamp 21 cp307 (by decide +kernel)
theorem cells309 : tally fresh 198 cp308 = 0 :=
  gaps_cells 33 cp309.l (cp308.r.drop 2)
theorem cells310 : tally fresh 1 cp309 = 0 :=
  inside_stamp 1 cp309 (by decide +kernel)
theorem receipt310 : Receipt 1504614150802027223642518192488255915372394344011792109439565591025989669532668385408910644922633726260192577062942138833547086073463 888 cp310 :=
  receipt300 |>.then leg301 cells301 |>.then leg302 cells302 |>.then leg303 cells303 |>.then leg304 cells304 |>.then leg305 cells305 |>.then leg306 cells306 |>.then leg307 cells307 |>.then leg308 cells308 |>.then leg309 cells309 |>.then leg310 cells310
theorem cells311 : tally fresh 96 cp310 = 0 :=
  gaps_cells 16 cp311.l (cp310.r.drop 2)
theorem cells312 : tally fresh 40 cp311 = 0 :=
  inside_stamp 40 cp311 (by decide +kernel)
theorem cells313 : tally fresh 102 cp312 = 0 :=
  gaps_cells 17 cp313.l (cp312.r.drop 2)
theorem cells314 : tally fresh 70 cp313 = 0 :=
  inside_stamp 70 cp313 (by decide +kernel)
theorem cells315 : tally fresh 43 cp314 = 0 :=
  inside_stamp 43 cp314 (by decide +kernel)
theorem cells316 : tally fresh 2915811131830118962583346827880546259222870252650313188812081190707870043356656269416150843837873696190776170255747759875646073193436 cp315 = 0 :=
  mark_stamp cp315 2915811131830118962583346827880546259222870252650313188812081190707870043356656269416150843837873696190776170255747759875646073193436 (by decide +kernel)
theorem cells317 : tally fresh 14579055659150594812916734139402731296114351263251565944060405953453279011381304405805543358060451403972738962618220613209400191455554 cp316 = 4 :=
  jump_stamp (cp316.l.drop 3) 14579055659150594812916734139402731296114351263251565944060405953453279011381304405805543358060451403972738962618220613209400191455554 (by decide +kernel)
theorem cells318 : tally fresh 58316222636602379251628458035934758700851663802908467278385100630696949660859981142629398453097553060611095872841534968351781451902976 cp317 = 4 :=
  jump_stamp (cp317.l.drop 3) 58316222636602379251628458035934758700851663802908467278385100630696949660859981142629398453097553060611095872841534968351781451902976 (by decide +kernel)
theorem cells319 : tally fresh 233264890546409517006475353622062868319800913961536072615683879339400440229067444711371178837161875465339094408571686310005286440127452 cp318 = 4 :=
  jump_stamp (cp318.l.drop 3) 233264890546409517006475353622062868319800913961536072615683879339400440229067444711371178837161875465339094408571686310005286440127452 (by decide +kernel)
theorem cells320 : tally fresh 933059562183875252108819590050970367255603669739152839325311915308852776272497045098801558538770066571938612630589515880577179399197788 cp319 = 4 :=
  jump_stamp (cp319.l.drop 3) 933059562183875252108819590050970367255603669739152839325311915308852776272497045098801558538770066571938612630589515880577179399197788 (by decide +kernel)
theorem receipt320 : Receipt 1243640156308669889366066000868739527746965863363511050461692948014137304886695100013432740675850453924312510621939647670852840641951020 904 cp320 :=
  receipt310 |>.then leg311 cells311 |>.then leg312 cells312 |>.then leg313 cells313 |>.then leg314 cells314 |>.then leg315 cells315 |>.then leg316 cells316 |>.then leg317 cells317 |>.then leg318 cells318 |>.then leg319 cells319 |>.then leg320 cells320
theorem cells321 : tally fresh 3732238248733738192518196535766600362998814692849619906163824059185577352327386669293737808139043457629769448785812869495485009991304128 cp320 = 4 :=
  jump_stamp (cp320.l.drop 3) 3732238248733738192518196535766600362998814692849619906163824059185577352327386669293737808139043457629769448785812869495485009991304128 (by decide +kernel)
theorem cells322 : tally fresh 14785379913578508140901690704730636239625642843894521942474233012864302934599313000243608891848242544448888624150561848840442159474236378 cp321 = 4 :=
  jump_stamp (cp321.l.drop 3) 14785379913578508140901690704730636239625642843894521942474233012864302934599313000243608891848242544448888624150561848840442159474236378 (by decide +kernel)
theorem cells323 : tally fresh 58997946572957587934435667380586779746132955448074130087715868827574870185277876812387850015383984216446701539692056800552517048965545722 cp322 = 4 :=
  jump_stamp (cp322.l.drop 3) 58997946572957587934435667380586779746132955448074130087715868827574870185277876812387850015383984216446701539692056800552517048965545722 (by decide +kernel)
theorem cells324 : tally fresh 235991786291830351737703267516150724505319542752196376737058395571013978745142469457483275282314050484920027013478863372893717031213218492 cp323 = 4 :=
  jump_stamp (cp323.l.drop 3) 235991786291830351737703267516150724505319542752196376737058395571013978745142469457483275282314050484920027013478863372893717031213218492 (by decide +kernel)
theorem cells325 : tally fresh 943967145167321406950773668058406503542065891968685363334428502544753078662063533946531134730699661471210601273230190667686620543360028416 cp324 = 4 :=
  jump_stamp (cp324.l.drop 3) 943967145167321406950773668058406503542065891968685363334428502544753078662063533946531134730699661471210601273230190667686620543360028416 (by decide +kernel)
theorem cells326 : tally fresh 3136744191543029474406615333249126018645492001564742153263356587701104202485946575992464301439446857359574749814145281478029231509942716266 cp325 = 4 :=
  jump_stamp (cp325.l.drop 3) 3136744191543029474406615333249126018645492001564742153263356587701104202485946575992464301439446857359574749814145281478029231509942716266 (by decide +kernel)
theorem cells327 : tally fresh 11907852377045861744229981994012004079059196439948969312979068928326440471730758520490654046747683132217623065518563116243808696242891872258 cp326 = 4 :=
  jump_stamp (cp326.l.drop 3) 11907852377045861744229981994012004079059196439948969312979068928326440471730758520490654046747683132217623065518563116243808696242891872258 (by decide +kernel)
theorem cells328 : tally fresh 47631409508154565000939502821260741168485295304551747699047777623980827139643670841582296275646552965905548225618328712487728400427801293394 cp327 = 4 :=
  jump_stamp (cp327.l.drop 3) 47631409508154565000939502821260741168485295304551747699047777623980827139643670841582296275646552965905548225618328712487728400427801293394 (by decide +kernel)
theorem cells329 : tally fresh 190525638032589378027777586130255689526189690762962861243322612406598102573951582744780585642717691951780723878102085010758990114086086042580 cp328 = 4 :=
  jump_stamp (cp328.l.drop 3) 190525638032589378027777586130255689526189690762962861243322612406598102573951582744780585642717691951780723878102085010758990114086086042580 (by decide +kernel)
theorem cells330 : tally fresh 762102552130357512111069996866677650158045389314788897912754047973378484671826508175851846814318149920126269809245749096695727014221328505882 cp329 = 4 :=
  jump_stamp (cp329.l.drop 3) 762102552130357512111069996866677650158045389314788897912754047973378484671826508175851846814318149920126269809245749096695727014221328505882 (by decide +kernel)
theorem receipt330 : Receipt 1016562914376041076621269381701651720934348953637386281844425166036948365004822764133683800120338585660018320028708830642871423091121696714536 944 cp330 :=
  receipt320 |>.then leg321 cells321 |>.then leg322 cells322 |>.then leg323 cells323 |>.then leg324 cells324 |>.then leg325 cells325 |>.then leg326 cells326 |>.then leg327 cells327 |>.then leg328 cells328 |>.then leg329 cells329 |>.then leg330 cells330
theorem cells331 : tally fresh 3048410208521430048444239639812365492685468183522093044590479790240498928113951260394295078517167167601502430606393231848158683769489739889074 cp330 = 4 :=
  jump_stamp (cp330.l.drop 3) 3048410208521430048444239639812365492685468183522093044590479790240498928113951260394295078517167167601502430606393231848158683769489739889074 (by decide +kernel)
theorem cells332 : tally fresh 12193640834082023300851141358201929888255974965920623219110460192304327544049514339060501435102549109307666415331946024932775524877870296060140 cp331 = 4 :=
  jump_stamp (cp331.l.drop 3) 12193640834082023300851141358201929888255974965920623219110460192304327544049514339060501435102549109307666415331946024932775524877870296060140 (by decide +kernel)
theorem cells333 : tally fresh 48774563336324396310478748231760187470538002095514743917190381800559637667994266855802393237291398278777645373936909859023194891593130716300294 cp332 = 4 :=
  jump_stamp (cp332.l.drop 3) 48774563336324396310478748231760187470538002095514743917190381800559637667994266855802393237291398278777645373936909859023194891593130716300294 (by decide +kernel)
theorem cells334 : tally fresh 195098225779265967512231440241574850722276335118031074046032129859795425502144491603867698830728854190586591105925812301297218157167893080194318 cp333 = 4 :=
  jump_stamp (cp333.l.drop 3) 195098225779265967512231440241574850722276335118031074046032129859795425502144491603867698830728854190586591105925812301297218157167893080194318 (by decide +kernel)
theorem cells335 : tally fresh 780392875551032252319242208280833503729229667208096394561399122096738559479555578626439692362306749155743140821437372356683580739124224060993010 cp334 = 4 :=
  jump_stamp (cp334.l.drop 3) 780392875551032252319242208280833503729229667208096394561399122096738559479555578626439692362306749155743140821437372356683580739124224060993010 (by decide +kernel)
theorem cells336 : tally fresh 3121571502204129009276927517125284624379484174125633530055607213094268908325594865122620963420592961188014146476204652300229038075255554185220246 cp335 = 4 :=
  jump_stamp (cp335.l.drop 3) 3121571502204129009276927517125284624379484174125633530055607213094268908325594865122620963420592961188014146476204652300229038075255554185220246 (by decide +kernel)
theorem cells337 : tally fresh 12486286008816516037107668752503089106980502201795782072032439577084390234272993044061366915104284774448780276040057533799829040559026192897161654 cp336 = 4 :=
  jump_stamp (cp336.l.drop 3) 12486286008816516037107668752503089106980502201795782072032439577084390234272993044061366915104284774448780276040057533799829040559026192897161654 (by decide +kernel)
theorem cells338 : tally fresh 49945138742587993544331102366418508664926403582835754791045799816247001492597042419887471557178414932950927445990860318972289141414854003528479120 cp337 = 4 :=
  jump_stamp (cp337.l.drop 3) 49945138742587993544331102366418508664926403582835754791045799816247001492597042419887471557178414932950927445990860318972289141414854003528479120 (by decide +kernel)
theorem cells339 : tally fresh 199780549677673903573224836822080186896710009106995645667099240772897446248146206301670195857830685182012573396899354195388613499866823203407179702 cp338 = 4 :=
  jump_stamp (cp338.l.drop 3) 199780549677673903573224836822080186896710009106995645667099240772897446248146206301670195857830685182012573396899354195388613499866823203407179702 (by decide +kernel)
theorem cells340 : tally fresh 799122099914038296349713494463610964997845623449706583252534803016273678958356228333867347642825605805859104179181571933236221465974730843187084176 cp339 = 4 :=
  jump_stamp (cp339.l.drop 3) 799122099914038296349713494463610964997845623449706583252534803016273678958356228333867347642825605805859104179181571933236221465974730843187084176 (by decide +kernel)
theorem receipt340 : Receipt 1065496170123944440624221898968871918779865942311984121627838057394502461239184927590058701201103650712947076009055315776301609985310313526795276270 984 cp340 :=
  receipt330 |>.then leg331 cells331 |>.then leg332 cells332 |>.then leg333 cells333 |>.then leg334 cells334 |>.then leg335 cells335 |>.then leg336 cells336 |>.then leg337 cells337 |>.then leg338 cells338 |>.then leg339 cells339 |>.then leg340 cells340
theorem cells341 : tally fresh 3196488300859495867455668125029734077402388080820550333594277051989778608688208195830986214997973947254909318427839780221687578595384952537633492966 cp340 = 4 :=
  jump_stamp (cp340.l.drop 3) 3196488300859495867455668125029734077402388080820550333594277051989778608688208195830986214997973947254909318427839780221687578595384952537633492966 (by decide +kernel)
theorem cells342 : tally fresh 12785953203437983469822630192536933733699219400702487237030559190059404716785747518429098686645393956923583506678133239534176213946664800592490311802 cp341 = 4 :=
  jump_stamp (cp341.l.drop 3) 12785953203437983469822630192536933733699219400702487237030559190059404716785747518429098686645393956923583506678133239534176213946664800592490311802 (by decide +kernel)
theorem cells343 : tally fresh 51143812813751933879290478462565732358886544680230234850775687742337909144731952342021505169933622967401952895052316832850612358261420163144918560306 cp342 = 4 :=
  jump_stamp (cp342.l.drop 3) 51143812813751933879290478462565732358886544680230234850775687742337909144731952342021505169933622967401952895052316832850612358261420163144918560306 (by decide +kernel)
theorem cells344 : tally fresh 201207552798411848485467554637722595021916085036582644579764903753496905062127069970674767212205058866546751437740739246767009942993583915070121019410 cp343 = 4 :=
  jump_stamp (cp343.l.drop 3) 201207552798411848485467554637722595021916085036582644579764903753496905062127069970674767212205058866546751437740739246767009942993583915070121019410 (by decide +kernel)
theorem cells345 : tally fresh 801462512737051506910175859338350045674034246461992283495721767798132888713954067138930311970666451687598091240541507940188881710053070421136039101378 cp344 = 4 :=
  jump_stamp (cp344.l.drop 3) 801462512737051506910175859338350045674034246461992283495721767798132888713954067138930311970666451687598091240541507940188881710053070421136039101378 (by decide +kernel)
theorem cells346 : tally fresh 3205850050947957933356143870201426013503044546966909757731772466627955472804290955472829956409594593935589363700814773131552043861800601738465823601426 cp345 = 4 :=
  jump_stamp (cp345.l.drop 3) 3205850050947957933356143870201426013503044546966909757731772466627955472804290955472829956409594593935589363700814773131552043861800601738465823601426 (by decide +kernel)
theorem cells347 : tally fresh 12823400203791583639140015913653729884819085748986579654675975261947245809094658120204262937202821267607364928140424106749924165841565995261604979598012 cp346 = 4 :=
  jump_stamp (cp346.l.drop 3) 12823400203791583639140015913653729884819085748986579654675975261947245809094658120204262937202821267607364928140424106749924165841565995261604979598012 (by decide +kernel)
theorem cells348 : tally fresh 51293600815166334556560020331650948901544162083224691383021034853459680488990492155916743295945597670873381430898772767135639724910321129999648186378272 cp347 = 4 :=
  jump_stamp (cp347.l.drop 3) 51293600815166334556560020331650948901544162083224691383021034853459680488990492155916743295945597670873381430898772767135639724910321129999648186378272 (by decide +kernel)
theorem cells349 : tally fresh 205174403260665338226240038003639824968444467420177138296401273219509419208289906744350002960130968716067887267961811017983498260077361155417065952699026 cp348 = 4 :=
  jump_stamp (cp348.l.drop 3) 205174403260665338226240038003639824968444467420177138296401273219509419208289906744350002960130968716067887267961811017983498260077361155417065952699026 (by decide +kernel)
theorem cells350 : tally fresh 818111204441143437675701321217736757575085793239138848505585370174796412271476544618394346818497198470828082987181514643300224244601370170311501285544490 cp349 = 4 :=
  jump_stamp (cp349.l.drop 3) 818111204441143437675701321217736757575085793239138848505585370174796412271476544618394346818497198470828082987181514643300224244601370170311501285544490 (by decide +kernel)
theorem receipt350 : Receipt 1091679320587738288744050375749537861256181271388096807782033941009934124639363418824431662696141830324388744213357786900656177108706254487294294225583358 1024 cp350 :=
  receipt340 |>.then leg341 cells341 |>.then leg342 cells342 |>.then leg343 cells343 |>.then leg344 cells344 |>.then leg345 cells345 |>.then leg346 cells346 |>.then leg347 cells347 |>.then leg348 cells348 |>.then leg349 cells349 |>.then leg350 cells350
theorem cells351 : tally fresh 3269858409163055835473546454074124488001651096514985689342321757995944384523087677936832695826625141810867415583413244981287691419760368185138742279101290 cp350 = 4 :=
  jump_stamp (cp350.l.drop 3) 3269858409163055835473546454074124488001651096514985689342321757995944384523087677936832695826625141810867415583413244981287691419760368185138742279101290 (by decide +kernel)
theorem cells352 : tally fresh 13079433547855820132905962345886621193445429466988706699343440963101090686522154397346324056954627835665733919418665804566250835402168334667755040135038940 cp351 = 4 :=
  jump_stamp (cp351.l.drop 3) 13079433547855820132905962345886621193445429466988706699343440963101090686522154397346324056954627835665733919418665804566250835402168334667755040135038940 (by decide +kernel)
theorem cells353 : tally fresh 52317734102626877322635625913136608015220542948883590739347917783521675894513880004335525408867596506813313307278440089620558089257631519420402942869739630 cp352 = 4 :=
  jump_stamp (cp352.l.drop 3) 52317734102626877322635625913136608015220542948883590739347917783521675894513880004335525408867596506813313307278440089620558089257631519420402942869739630 (by decide +kernel)
theorem cells354 : tally fresh 209270936410507509290542459289831326127844418540907416668052416151093497564974049871111756078047133891723027974212042175621824074794665710284767229608430098 cp353 = 4 :=
  jump_stamp (cp353.l.drop 3) 209270936410507509290542459289831326127844418540907416668052416151093497564974049871111756078047133891723027974212042175621824074794665710284767229608430098 (by decide +kernel)
theorem cells355 : tally fresh 837083745642030037162169792796610198578339920909002720382870409621380784246796564255625073257542510296455400423864999380153122349975680230930705957778009330 cp354 = 4 :=
  jump_stamp (cp354.l.drop 3) 837083745642030037162169792796610198578339920909002720382870409621380784246796564255625073257542510296455400423864999380153122349975680230930705957778009330 (by decide +kernel)
theorem cells356 : tally fresh 3348334982568055112220547233113232830240103633300958882088795411722601256445940703615660339663408778094752238852207886594795201601001428598134003363814049674 cp355 = 4 :=
  jump_stamp (cp355.l.drop 3) 3348334982568055112220547233113232830240103633300958882088795411722601256445940703615660339663408778094752238852207886594795201601001428598134003363814049674 (by decide +kernel)
theorem cells357 : tally fresh 13393339930272155412454056994379723356887158482868783528912495420127483145242444600725434983403295048417876534589864898142436553493377705879679476281764512770 cp356 = 4 :=
  jump_stamp (cp356.l.drop 3) 13393339930272155412454056994379723356887158482868783528912495420127483145242444600725434983403295048417876534589864898142436553493377705879679476281764512770 (by decide +kernel)
theorem cells358 : tally fresh 53573359721088101358391175312146996494677001737090842682626204185318122721476247228915023747574370371998496769784992132709161776938663914743824125947329873812 cp357 = 4 :=
  jump_stamp (cp357.l.drop 3) 53573359721088101358391175312146996494677001737090842682626204185318122721476247228915023747574370371998496769784992132709161776938663914743824125947329873812 (by decide +kernel)
theorem cells359 : tally fresh 214293438884351885142139648583216089045836374753979079297481039246080681026411167100351913117092949483681537660847093081108027893592214340458042867920974676988 cp358 = 4 :=
  jump_stamp (cp358.l.drop 3) 214293438884351885142139648583216089045836374753979079297481039246080681026411167100351913117092949483681537660847093081108027893592214340458042867920974676988 (by decide +kernel)
theorem cells360 : tally fresh 857173755537407540568558548905444087707914839683178324189640759881737681148264859693482552111165611278617586051196976435485710655610091227450892299572859401026 cp359 = 4 :=
  jump_stamp (cp359.l.drop 3) 857173755537407540568558548905444087707914839683178324189640759881737681148264859693482552111165611278617586051196976435485710655610091227450892299572859401026 (by decide +kernel)
theorem receipt360 : Receipt 1142898342443120508631796448465475417851819586434651674097736032685204672224742628426715764242059569596313041987055705352521975780453307229548548837293638416916 1064 cp360 :=
  receipt350 |>.then leg351 cells351 |>.then leg352 cells352 |>.then leg353 cells353 |>.then leg354 cells354 |>.then leg355 cells355 |>.then leg356 cells356 |>.then leg357 cells357 |>.then leg358 cells358 |>.then leg359 cells359 |>.then leg360 cells360
theorem cells361 : tally fresh 3428695022149630162274234150194356082356228699399975303758279642424365681635678467500719245339109306602814288460439229643150388933206368487485966886683083161754 cp360 = 4 :=
  jump_stamp (cp360.l.drop 3) 3428695022149630162274234150194356082356228699399975303758279642424365681635678467500719245339109306602814288460439229643150388933206368487485966886683083161754 (by decide +kernel)
theorem cells362 : tally fresh 13599067114539669782214320424682435742044218231256207203481070591802328879207118793818786298900222035861905414170899173085731819133347258751485113450994997158110 cp361 = 4 :=
  jump_stamp (cp361.l.drop 3) 13599067114539669782214320424682435742044218231256207203481070591802328879207118793818786298900222035861905414170899173085731819133347258751485113450994997158110 (by decide +kernel)
theorem cells363 : tally fresh 54280555484099828261974665522634754380796176358681134802372234389314181669492875451757596847259215939890548324973930675644291800595099624551573893615963384377254 cp362 = 4 :=
  jump_stamp (cp362.l.drop 3) 54280555484099828261974665522634754380796176358681134802372234389314181669492875451757596847259215939890548324973930675644291800595099624551573893615963384377254 (by decide +kernel)
theorem cells364 : tally fresh 150563073609438852318805770528425195205093994937623818283682425975408447023555531018639967704994319735978611575044797693264925180105415972070000838531779928155634 cp363 = 4 :=
  jump_stamp (cp363.l.drop 3) 150563073609438852318805770528425195205093994937623818283682425975408447023555531018639967704994319735978611575044797693264925180105415972070000838531779928155634 (by decide +kernel)
theorem cells365 : tally fresh 535693146110794948546130190551586958502285269253394552208923192319785508439806135122234979107449537073602441536429859406865975803120292402164848809737491343922780 cp364 = 4 :=
  jump_stamp (cp364.l.drop 3) 535693146110794948546130190551586958502285269253394552208923192319785508439806135122234979107449537073602441536429859406865975803120292402164848809737491343922780 (by decide +kernel)
theorem cells366 : tally fresh 2142772584443179794184520715688669479090300081856854504003402570646094949770868615193142899521839979757535419350410367735914744141848217406310550788346974136153024 cp365 = 4 :=
  jump_stamp (cp365.l.drop 3) 2142772584443179794184520715688669479090300081856854504003402570646094949770868615193142899521839979757535419350410367735914744141848217406310550788346974136153024 (by decide +kernel)
theorem cells367 : tally fresh 8571090337772719176738082816236999561442359332270694311181320083951332715095118463452548438001553060126874868682645231634660006527646640875762127931095107212880266 cp366 = 4 :=
  jump_stamp (cp366.l.drop 3) 8571090337772719176738082816236999561442359332270694311181320083951332715095118463452548438001553060126874868682645231634660006527646640875762127931095107212880266 (by decide +kernel)
theorem cells368 : tally fresh 34284361255746464760693862629169060308066025794642386215187716949595628366452193617820291741701937236486787194799401048236027898081000900420667643249610576092496716 cp367 = 4 :=
  jump_stamp (cp367.l.drop 3) 34284361255746464760693862629169060308066025794642386215187716949595628366452193617820291741701937236486787194799401048236027898081000900420667643249610576092496716 (by decide +kernel)
theorem cells369 : tally fresh 137137444927641447096516981880897303294560691644129153831213304412172810971880493947194360421484816562399732606807939851623290095606588533643406450239360574199409924 cp368 = 4 :=
  jump_stamp (cp368.l.drop 3) 137137444927641447096516981880897303294560691644129153831213304412172810971880493947194360421484816562399732606807939851623290095606588533643406450239360574199409924 (by decide +kernel)
theorem cells370 : tally fresh 504313544371628740380761324630473515803284960951602873441329296890582688713941258510751702990936846500103786107115134698535035347820726701054408820217305205866545462 cp369 = 4 :=
  jump_stamp (cp369.l.drop 3) 504313544371628740380761324630473515803284960951602873441329296890582688713941258510751702990936846500103786107115134698535035347820726701054408820217305205866545462 (by decide +kernel)
theorem receipt370 : Receipt 687207920912916017258474803650091537621774765511568752642391355845899975753505855235894425256615177802536248830936598179648784689145478808333810535596778643882677840 1104 cp370 :=
  receipt360 |>.then leg361 cells361 |>.then leg362 cells362 |>.then leg363 cells363 |>.then leg364 cells364 |>.then leg365 cells365 |>.then leg366 cells366 |>.then leg367 cells367 |>.then leg368 cells368 |>.then leg369 cells369 |>.then leg370 cells370
theorem cells371 : tally fresh 1973017942147577913517738695628778365838182038181497751881793266804222199682184315616965459709019475945328448558120874175348080152620474671823278901243808040926963018 cp370 = 4 :=
  jump_stamp (cp370.l.drop 3) 1973017942147577913517738695628778365838182038181497751881793266804222199682184315616965459709019475945328448558120874175348080152620474671823278901243808040926963018 (by decide +kernel)
theorem cells372 : tally fresh 7892071768590311654070954734881010827915834973685505933778907903816648584724660859547614985083619245306741782751670443306685240976256134465957917356908019017669714908 cp371 = 4 :=
  jump_stamp (cp371.l.drop 3) 7892071768590311654070954734881010827915834973685505933778907903816648584724660859547614985083619245306741782751670443306685240976256134465957917356908019017669714908 (by decide +kernel)
theorem cells373 : tally fresh 31568287074361246616283818891889940676226446715701538661367366451866354124894567030684708639128831411239439362380332165622867052414701656131814447102726877403574248810 cp372 = 4 :=
  jump_stamp (cp372.l.drop 3) 31568287074361246616283818891889940676226446715701538661367366451866354124894567030684708639128831411239439362380332165622867052414701656131814447102726877403574248810 (by decide +kernel)
theorem cells374 : tally fresh 126273148297444427806471527578274459370369049520226962415240819817206089639152168509792293969705284814619598336280797608430887717001387556681790940514584981341333966082 cp373 = 4 :=
  jump_stamp (cp373.l.drop 3) 126273148297444427806471527578274459370369049520226962415240819817206089639152168509792293969705284814619598336280797608430887717001387556681790940514584981341333966082 (by decide +kernel)
theorem cells375 : tally fresh 505092593189777152567222362323812534146939460738328657430734633278565031696182574407880617502198354232961584602701754894051743437703705723397344070783141397722943725186 cp374 = 4 :=
  jump_stamp (cp374.l.drop 3) 505092593189777152567222362323812534146939460738328657430734633278565031696182574407880617502198354232961584602701754894051743437703705723397344070783141397722943725186 (by decide +kernel)
theorem cells376 : tally fresh 1791723811076820344418885066430333952054228342277438107647533078762935208388651972492892138741409374085157739630019888159846022312007444878555693089580283558370675030614 cp375 = 4 :=
  jump_stamp (cp375.l.drop 3) 1791723811076820344418885066430333952054228342277438107647533078762935208388651972492892138741409374085157739630019888159846022312007444878555693089580283558370675030614 (by decide +kernel)
theorem cells377 : tally fresh 6938248682624993111825535882856419623683383868433875908514726860700415915158529564759923243942170511721336178970092118778848149475472514888102778423516106128272858746144 cp376 = 4 :=
  jump_stamp (cp376.l.drop 3) 6938248682624993111825535882856419623683383868433875908514726860700415915158529564759923243942170511721336178970092118778848149475472514888102778423516106128272858746144 (by decide +kernel)
theorem cells378 : tally fresh 27752994730499972447302143482648357396046156858398046918540683915479817681493944026588835514261491296922374629283299453894890990508456406105276703269392854388021290264124 cp377 = 4 :=
  jump_stamp (cp377.l.drop 3) 27752994730499972447302143482648357396046156858398046918540683915479817681493944026588835514261491296922374629283299453894890990508456406105276703269392854388021290264124 (by decide +kernel)
theorem cells379 : tally fresh 111011978921999889789208573881816108485497248818254730958644512134597424746835601873612954313619194715383801693954763297582594465766001434162079399920467492363200917234602 cp378 = 4 :=
  jump_stamp (cp378.l.drop 3) 111011978921999889789208573881816108485497248818254730958644512134597424746835601873612954313619194715383801693954763297582594465766001434162079399920467492363200917234602 (by decide +kernel)
theorem cells380 : tally fresh 444047914888192662349154938192950130452759858106817560190091525546347273801005443738797678264019961090396565434634450474723812063884718701073215303202830744826329677692664 cp379 = 4 :=
  jump_stamp (cp379.l.drop 3) 444047914888192662349154938192950130452759858106817560190091525546347273801005443738797678264019961090396565434634450474723812063884718701073215303202830744826329677692664 (by decide +kernel)
theorem receipt380 : Receipt 592216347360587571674484901383729486724965786742933287814384627447961971599102560837231041569565308712867110905254128845723758872259594318131386942370981683126365750263992 1144 cp380 :=
  receipt370 |>.then leg371 cells371 |>.then leg372 cells372 |>.then leg373 cells373 |>.then leg374 cells374 |>.then leg375 cells375 |>.then leg376 cells376 |>.then leg377 cells377 |>.then leg378 cells378 |>.then leg379 cells379 |>.then leg380 cells380
theorem cells381 : tally fresh 1776191658752963752588940395437486218321810295261068877115879579193346670017684811198370452938021902427234924248042694087743496320784481400191043044290528633109200058292118 cp380 = 4 :=
  jump_stamp (cp380.l.drop 3) 1776191658752963752588940395437486218321810295261068877115879579193346670017684811198370452938021902427234924248042694087743496320784481400191043044290528633109200058292118 (by decide +kernel)
theorem cells382 : tally fresh 7104766635011845857292214740936991564086175739186652482549784792366174154119460330731479468732796870208906068652195051931270697605812051366531679770198342949040352922530198 cp381 = 4 :=
  jump_stamp (cp381.l.drop 3) 7104766635011845857292214740936991564086175739186652482549784792366174154119460330731479468732796870208906068652195051931270697605812051366531679770198342949040352922530198 (by decide +kernel)
theorem cells383 : tally fresh 28419066540047374276105312122935012947143637514888986904285405645057484090526562408859251047401608036992833060964340569021738113831214512325697409016194781578603488694499974 cp382 = 4 :=
  jump_stamp (cp382.l.drop 3) 28419066540047374276105312122935012947143637514888986904285405645057484090526562408859251047401608036992833060964340569021738113831214512325697409016194781578603488694499974 (by decide +kernel)
theorem cells384 : tally fresh 113676266160189497104421248441792074983518674357450391940450961688252366079466711221672794917688932688988984767082389690493785270849401820693207961873635814008323443170981428 cp383 = 4 :=
  jump_stamp (cp383.l.drop 3) 113676266160189497104421248441792074983518674357450391940450961688252366079466711221672794917688932688988984767082389690493785270849401820693207961873635814008323443170981428 (by decide +kernel)
theorem cells385 : tally fresh 454705064640757988417684993717220323129018821727696012085113185861031894035227306472908312460797076479933845074982978881927575185329281118148429740823512144931328044532607884 cp384 = 4 :=
  jump_stamp (cp384.l.drop 3) 454705064640757988417684993717220323129018821727696012085113185861031894035227306472908312460797076479933845074982978881927575185329281118148429740823512144931328044532607884 (by decide +kernel)
theorem cells386 : tally fresh 1818820258563030782078605978845239454497891904736163855609969565184183810558029217582220400806194954548867843306091636224742603798873343074053802706356901440366259869673512246 cp385 = 4 :=
  jump_stamp (cp385.l.drop 3) 1818820258563030782078605978845239454497891904736163855609969565184183810558029217582220400806194954548867843306091636224742603798873343074053802706356901440366259869673512246 (by decide +kernel)
theorem cells387 : tally fresh 7275281034252121956722289919357315979973384236770035229709395082476791476649236862019394122435621847558211697229019275300859965861789354082066595951133067936967332722081472720 cp386 = 4 :=
  jump_stamp (cp386.l.drop 3) 7275281034252121956722289919357315979973384236770035229709395082476791476649236862019394122435621847558211697229019275300859965861789354082066595951133067936967332722081472720 (by decide +kernel)
theorem cells388 : tally fresh 29035983619748081694461702223333554371900745151432085125609185121718090094223210660015975419094725495304554861630485309619220927404605261454923431444715284553177758580194561030 cp387 = 4 :=
  jump_stamp (cp387.l.drop 3) 29035983619748081694461702223333554371900745151432085125609185121718090094223210660015975419094725495304554861630485309619220927404605261454923431444715284553177758580194561030 (by decide +kernel)
theorem cells389 : tally fresh 116078793961731920645419351439238507939610188810080284709208345278683284564519105852002002103281653777611534772364884936322493425719584698865542415560172333712345079017856661462 cp388 = 4 :=
  jump_stamp (cp388.l.drop 3) 116078793961731920645419351439238507939610188810080284709208345278683284564519105852002002103281653777611534772364884936322493425719584698865542415560172333712345079017856661462 (by decide +kernel)
theorem cells390 : tally fresh 464315175846927682581677405705807303510063538521365049823902144361348106288653536072330448083039426984212279535703268559034479951690145250829088607969388064212251727562080819022 cp389 = 4 :=
  jump_stamp (cp389.l.drop 3) 464315175846927682581677405705807303510063538521365049823902144361348106288653536072330448083039426984212279535703268559034479951690145250829088607969388064212251727562080819022 (by decide +kernel)
theorem receipt390 : Receipt 619130328293204957917339122460901626874374562709804844789616369011603805461604075491756247568046751060522713381240584917518104710997806661883927042853235854448891688647016202074 1184 cp390 :=
  receipt380 |>.then leg381 cells381 |>.then leg382 cells382 |>.then leg383 cells383 |>.then leg384 cells384 |>.then leg385 cells385 |>.then leg386 cells386 |>.then leg387 cells387 |>.then leg388 cells388 |>.then leg389 cells389 |>.then leg390 cells390
theorem cells391 : tally fresh 1857260703387710730326709622772082485791876937366504110282677340692007393185191256953643038029111332828478475909377042283735935670781495893827629371215730890590089604915423522668 cp390 = 4 :=
  jump_stamp (cp390.l.drop 3) 1857260703387710730326709622772082485791876937366504110282677340692007393185191256953643038029111332828478475909377042283735935670781495893827629371215730890590089604915423522668 (by decide +kernel)
theorem cells392 : tally fresh 7404028854922846966454694828306403650751257966185514304427555708796344205033867002513610126642546552248360745263167090787651086604688687505276419744368665338352371506180746275226 cp391 = 4 :=
  jump_stamp (cp391.l.drop 3) 7404028854922846966454694828306403650751257966185514304427555708796344205033867002513610126642546552248360745263167090787651086604688687505276419744368665338352371506180746275226 (by decide +kernel)
theorem cells393 : tally fresh 29591101461063391910966635650443688310588782081461555081007069181213691452428569984753473705793870814040571304884505737896696189195166478123551973242889834955383566694613892591288 cp392 = 4 :=
  jump_stamp (cp392.l.drop 3) 29591101461063391910966635650443688310588782081461555081007069181213691452428569984753473705793870814040571304884505737896696189195166478123551973242889834955383566694613892591288 (by decide +kernel)
theorem cells394 : tally fresh 118364405593774283744599798038187130681948541195360189694907489774848777289708409605431256590206617491317199680123570240881136176483740109551284433401011265631387082514151732414710 cp393 = 4 :=
  jump_stamp (cp393.l.drop 3) 118364405593774283744599798038187130681948541195360189694907489774848777289708409605431256590206617491317199680123570240881136176483740109551284433401011265631387082514151732414710 (by decide +kernel)
theorem cells395 : tally fresh 473457622124617851079132447589160900167387577650954728150509172149389120638827768088142369027532069410487740968105201713972461199166795910561524096687538317065534732177628147493966 cp394 = 4 :=
  jump_stamp (cp394.l.drop 3) 473457622124617851079132447589160900167387577650954728150509172149389120638827768088142369027532069410487740968105201713972461199166795910561524096687538317065534732177628147493966 (by decide +kernel)
theorem cells396 : tally fresh 1893830488498471404316529790304269350943212040683607877452795102162090209818622035720836741724024167650227318451961998981302554368125171685198889497954448251418141439412524822771810 cp395 = 4 :=
  jump_stamp (cp395.l.drop 3) 1893830488498471404316529790304269350943212040683607877452795102162090209818622035720836741724024167650227318451961998981302554368125171685198889497954448251418141439412524822771810 (by decide +kernel)
theorem cells397 : tally fresh 7575321953993885617266119161164703154046509892814220474661938822212894566537799106251614156108690423662768927943710652095455068241905049090264437714839165308049119242973918997743918 cp396 = 4 :=
  jump_stamp (cp396.l.drop 3) 7575321953993885617266119161164703154046509892814220474661938822212894566537799106251614156108690423662768927943710652095455068241905049090264437714839165308049119242973918997743918 (by decide +kernel)
theorem cells398 : tally fresh 30301287802234954781420410112559073766013212641882104126793042212106284960503931403054568411426979213180370888115240629923633825092559682335684623152471013768711517459679034998240476 cp397 = 4 :=
  jump_stamp (cp397.l.drop 3) 30301287802234954781420410112559073766013212641882104126793042212106284960503931403054568411426979213180370888115240629923633825092559682335684623152471013768711517459679034998240476 (by decide +kernel)
theorem cells399 : tally fresh 121205151195199231438037573918136556213880023638153638735317455771679846536368460590266385127094925828524149119033937852669515377668669419712867567582221378951323993443581778510026020 cp398 = 4 :=
  jump_stamp (cp398.l.drop 3) 121205151195199231438037573918136556213880023638153638735317455771679846536368460590266385127094925828524149119033937852669515377668669419712867567582221378951323993443581778510026020 (by decide +kernel)
theorem cells400 : tally fresh 484820604780796847127933111890434719823132990630345994172077731077543794974509253910562156178666896004213283306722337109387596472730077171206811596807985355844110140923566095438679312 cp399 = 4 :=
  jump_stamp (cp399.l.drop 3) 484820604780796847127933111890434719823132990630345994172077731077543794974509253910562156178666896004213283306722337109387596472730077171206811596807985355844110140923566095438679312 (by decide +kernel)
theorem receipt400 : Receipt 646427489769789449658363142497450653414939291254273603682488886566228862792522712455868846723757287899582782434154855305468242496793168664519124463234961239173348609243399489725961468 1224 cp400 :=
  receipt390 |>.then leg391 cells391 |>.then leg392 cells392 |>.then leg393 cells393 |>.then leg394 cells394 |>.then leg395 cells395 |>.then leg396 cells396 |>.then leg397 cells397 |>.then leg398 cells398 |>.then leg399 cells399 |>.then leg400 cells400
theorem cells401 : tally fresh 1939282419123187309887515263779627374260144858599115415919118832300999588727072427191745239162533942543651864643422757896962008558648823648754462232177056497051963599459445128069228816 cp400 = 4 :=
  jump_stamp (cp400.l.drop 3) 1939282419123187309887515263779627374260144858599115415919118832300999588727072427191745239162533942543651864643422757896962008558648823648754462232177056497051963599459445128069228816 (by decide +kernel)
theorem cells402 : tally fresh 7757129676492749239550061055064878265320809045998165563683651944694080891625920135256086706235468491992007110096222524535292279888389886821477417352644302795956213577225286885124471744 cp401 = 4 :=
  jump_stamp (cp401.l.drop 3) 7757129676492749239550061055064878265320809045998165563683651944694080891625920135256086706235468491992007110096222524535292279888389886821477417352644302795956213577225286885124471744 (by decide +kernel)
theorem cells403 : tally fresh 31028518705970996958200244220205881829563465795594366154741784394266406103221310967513452569637523353132156281106717252131049165407817350494764324039356401297954755099276788565241052354 cp402 = 4 :=
  jump_stamp (cp402.l.drop 3) 31028518705970996958200244220205881829563465795594366154741784394266406103221310967513452569637523353132156281106717252131049165407817350494764324039356401297954755099276788565241052354 (by decide +kernel)
theorem cells404 : tally fresh 123904242455383625994072981656523847380184764080910435385583217166399135203970110380230860684478893896063653720503350336164298960044669115238013498017462803278003203540414402337810909360 cp403 = 4 :=
  jump_stamp (cp403.l.drop 3) 123904242455383625994072981656523847380184764080910435385583217166399135203970110380230860684478893896063653720503350336164298960044669115238013498017462803278003203540414402337810909360 (by decide +kernel)
theorem cells405 : tally fresh 495407137453034142137563931401795709582669957222174712308948948254930051606965308031100493124286849854038680927254764363149137074402313278499019630389318684429769682151358957976273076480 cp404 = 4 :=
  jump_stamp (cp404.l.drop 3) 495407137453034142137563931401795709582669957222174712308948948254930051606965308031100493124286849854038680927254764363149137074402313278499019630389318684429769682151358957976273076480 (by decide +kernel)
theorem cells406 : tally fresh 20 cp405 = 4 :=
  enter_fresh (cp405.l.drop 3)
theorem cells407 : tally fresh 396325709962427313710051145121436567666135965777739769847159158603944041285572246424880394494594260263652193631495330792632547031695523200166104293861553061324878354187559324588295891054 cp406 = 0 :=
  sweep_stamp cp406 396325709962427313710051145121436567666135965777739769847159158603944041285572246424880394494594260263652193631495330792632547031695523200166104293861553061324878354187559324588295891054 (by decide +kernel)
theorem cells408 : tally fresh 8 cp407 = 0 :=
  inside_stamp 8 cp407 (by decide +kernel)
theorem cells409 : tally fresh 1872 cp408 = 0 :=
  gaps_cells 312 cp409.l (cp408.r.drop 2)
theorem cells410 : tally fresh 1 cp409 = 0 :=
  inside_stamp 1 cp409 (by decide +kernel)
theorem receipt410 : Receipt 1057008448162201804798984241861303962751550046072270838279718368083100943542874491078628901665119287089321926317533962881814754762494154823532652750355747270862787520764537604970540593177 1248 cp410 :=
  receipt400 |>.then leg401 cells401 |>.then leg402 cells402 |>.then leg403 cells403 |>.then leg404 cells404 |>.then leg405 cells405 |>.then leg406 cells406 |>.then leg407 cells407 |>.then leg408 cells408 |>.then leg409 cells409 |>.then leg410 cells410
theorem cells411 : tally fresh 1242 cp410 = 0 :=
  gaps_cells 207 cp411.l (cp410.r.drop 2)
theorem cells412 : tally fresh 21 cp411 = 0 :=
  inside_stamp 21 cp411 (by decide +kernel)
theorem cells413 : tally fresh 270 cp412 = 0 :=
  gaps_cells 45 cp413.l (cp412.r.drop 2)
theorem cells414 : tally fresh 21 cp413 = 0 :=
  inside_stamp 21 cp413 (by decide +kernel)
theorem cells415 : tally fresh 138 cp414 = 0 :=
  gaps_cells 23 cp415.l (cp414.r.drop 2)
theorem cells416 : tally fresh 48 cp415 = 0 :=
  inside_stamp 48 cp415 (by decide +kernel)
theorem cells417 : tally fresh 132 cp416 = 0 :=
  gaps_cells 22 cp417.l (cp416.r.drop 2)
theorem cells418 : tally fresh 80 cp417 = 0 :=
  inside_stamp 80 cp417 (by decide +kernel)
theorem cells419 : tally fresh 54 cp418 = 0 :=
  inside_stamp 54 cp418 (by decide +kernel)
theorem cells420 : tally fresh 80 cp419 = 0 :=
  inside_stamp 80 cp419 (by decide +kernel)
theorem receipt420 : Receipt 1057008448162201804798984241861303962751550046072270838279718368083100943542874491078628901665119287089321926317533962881814754762494154823532652750355747270862787520764537604970540595263 1248 cp420 :=
  receipt410 |>.then leg411 cells411 |>.then leg412 cells412 |>.then leg413 cells413 |>.then leg414 cells414 |>.then leg415 cells415 |>.then leg416 cells416 |>.then leg417 cells417 |>.then leg418 cells418 |>.then leg419 cells419 |>.then leg420 cells420
theorem cells421 : tally fresh 79 cp420 = 0 :=
  inside_stamp 79 cp420 (by decide +kernel)
theorem cells422 : tally fresh 78 cp421 = 0 :=
  inside_stamp 78 cp421 (by decide +kernel)
theorem cells423 : tally fresh 73 cp422 = 0 :=
  inside_stamp 73 cp422 (by decide +kernel)
theorem cells424 : tally fresh 11 cp423 = 0 :=
  inside_stamp 11 cp423 (by decide +kernel)
theorem cells425 : tally fresh 1863161093399820753551098825447338903132813999110087715532128910508553226016795601206969113791387359846398087707279222550768451413883334333146542727413774196337402804054420846374302815894 cp424 = 0 :=
  front_stamp cp424 1863161093399820753551098825447338903132813999110087715532128910508553226016795601206969113791387359846398087707279222550768451413883334333146542727413774196337402804054420846374302815894 (by decide +kernel)
theorem cells426 : tally fresh 9315805466999103767755494127236694515664069995550438577660644552542766130083978006034845568854132788188313200135956866844024988216209133974678564540191519128930714135057075218480145664854 cp425 = 4 :=
  jump_stamp (cp425.l.drop 3) 9315805466999103767755494127236694515664069995550438577660644552542766130083978006034845568854132788188313200135956866844024988216209133974678564540191519128930714135057075218480145664854 (by decide +kernel)
theorem cells427 : tally fresh 37263221867996415071021976508891859681375235104481899104249927064432909037934765580864226567446693058462020439222305967970391029521706844347472881342715924559391511283531387331224011368734 cp426 = 4 :=
  jump_stamp (cp426.l.drop 3) 37263221867996415071021976508891859681375235104481899104249927064432909037934765580864226567446693058462020439222305967970391029521706844347472881342715924559391511283531387331224011368734 (by decide +kernel)
theorem cells428 : tally fresh 149052887471985660284087906035512520344219895540207741210607057111993480669337915880181750561501823059588606234645953126163624350535748519224028434628347737655177086620354005140951605047834 cp427 = 4 :=
  jump_stamp (cp427.l.drop 3) 149052887471985660284087906035512520344219895540207741210607057111993480669337915880181750561501823059588606234645953126163624350535748519224028434628347737655177086620354005140951605047834 (by decide +kernel)
theorem cells429 : tally fresh 596211549887942620525484834716232895951421138168472953597007927514415352646221150899756997705778404952954015395733943227425010103472931759205110061044125846496018424731722873845098723595116 cp428 = 4 :=
  jump_stamp (cp428.l.drop 3) 596211549887942620525484834716232895951421138168472953597007927514415352646221150899756997705778404952954015395733943227425010103472931759205110061044125846496018424731722873845098723595116 (by decide +kernel)
theorem cells430 : tally fresh 2384846199551770461491072549439114398380226108681533803142611409124102840553754090978057986281624288206542679398251580075018757976358411303463726745367362210824318508409411725448460484614388 cp429 = 4 :=
  jump_stamp (cp429.l.drop 3) 2384846199551770461491072549439114398380226108681533803142611409124102840553754090978057986281624288206542679398251580075018757976358411303463726745367362210824318508409411725448460484614388 (by decide +kernel)
theorem receipt430 : Receipt 3179609833788256283697772843894297011738790811535429194185948812646079003206891571437181404700661848712671354682014552448854391654281385049371695882400512760131036435504896025435559813702324 1268 cp430 :=
  receipt420 |>.then leg421 cells421 |>.then leg422 cells422 |>.then leg423 cells423 |>.then leg424 cells424 |>.then leg425 cells425 |>.then leg426 cells426 |>.then leg427 cells427 |>.then leg428 cells428 |>.then leg429 cells429 |>.then leg430 cells430
theorem cells431 : tally fresh 9539384798207081681077355882353434886519223754961341855816212902355184752839645635314081874100510712634051858954440436260846004513449999204069082556354797472403250502814182394766119407251698 cp430 = 4 :=
  jump_stamp (cp430.l.drop 3) 9539384798207081681077355882353434886519223754961341855816212902355184752839645635314081874100510712634051858954440436260846004513449999204069082556354797472403250502814182394766119407251698 (by decide +kernel)
theorem cells432 : tally fresh 38157539192828326559422489214010716839075214340080574066510618875279512401983211812658177425371014633064596686618342923771637576288247375867731706933618725440531392500896604165476493627178336 cp431 = 4 :=
  jump_stamp (cp431.l.drop 3) 38157539192828326559422489214010716839075214340080574066510618875279512401983211812658177425371014633064596686618342923771637576288247375867731706933618725440531392500896604165476493627178336 (by decide +kernel)
theorem cells433 : tally fresh 152630156771313306237689956855986630933869067405537164534696400727882178393954073292718950256807443922575253876851819000234130878046278085773679583827878378106874383353407496587925132130216406 cp432 = 4 :=
  jump_stamp (cp432.l.drop 3) 152630156771313306237689956855986630933869067405537164534696400727882178393954073292718950256807443922575253876851819000234130878046278085773679583827878378106874383353407496587925132130216406 (by decide +kernel)
theorem cells434 : tally fresh 610520627085253224950759827423890287313044479667363526407439528138292842361837519212962041582532993971499915075547869577437425920901331438594413009269213746734313796311704120244968343216100660 cp433 = 4 :=
  jump_stamp (cp433.l.drop 3) 610520627085253224950759827423890287313044479667363526407439528138292842361837519212962041582532993971499915075547869577437425920901331438594413009269213746734313796311704120244968343216100660 (by decide +kernel)
theorem cells435 : tally fresh 2442082507868890239521468555304366185381640374738201391577183360412222943557383387534447208337983812443585189986012931555673017854031415604451071482028127749992630749457211450289519359726992070 cp434 = 4 :=
  jump_stamp (cp434.l.drop 3) 2442082507868890239521468555304366185381640374738201391577183360412222943557383387534447208337983812443585189986012931555673017854031415604451071482028127749992630749457211450289519359726992070 (by decide +kernel)
theorem cells436 : tally fresh 9768330031003438297804303466826269777656023955021552852256158689507943348339566860820387875359706417895455082476570310936218214545286732601636067314194657937037352488138830594036390935724829322 cp435 = 4 :=
  jump_stamp (cp435.l.drop 3) 9768330031003438297804303466826269777656023955021552852256158689507943348339566860820387875359706417895455082476570310936218214545286732601636067314194657937037352488138830594036390935724829322 (by decide +kernel)
theorem cells437 : tally fresh 39054544634372137892016894900626350024034242111166250282073797482683718517617668131903503259435843250531212919521689674758839230282157463689822134358760386968444766047015555422425009499079140250 cp436 = 4 :=
  jump_stamp (cp436.l.drop 3) 39054544634372137892016894900626350024034242111166250282073797482683718517617668131903503259435843250531212919521689674758839230282157463689822134358760386968444766047015555422425009499079140250 (by decide +kernel)
theorem cells438 : tally fresh 156199403047846936268867260635826671009547114735745040001344352655386819194730073216235964795740067913920917876462326711910006743062425017329893375327636865689856091638910831964251700274864445796 cp437 = 4 :=
  jump_stamp (cp437.l.drop 3) 156199403047846936268867260635826671009547114735745040001344352655386819194730073216235964795740067913920917876462326711910006743062425017329893375327636865689856091638910831964251700274864445796 (by decide +kernel)
theorem cells439 : tally fresh 624797612191387745075469042543249097941618306029280185112479030053753744655806028332040169511629626259807053005085460354017606453296547128993424974935936748765863901325541360449788480688752762988 cp438 = 4 :=
  jump_stamp (cp438.l.drop 3) 624797612191387745075469042543249097941618306029280185112479030053753744655806028332040169511629626259807053005085460354017606453296547128993424974935936748765863901325541360449788480688752762988 (by decide +kernel)
theorem cells440 : tally fresh 2499190448765550980301876170172938805669903071203420765557017739647221446500109848795256988375186568984627124118696980604516220832047470776828002191780445193346101131762997180953730700186453752342 cp439 = 4 :=
  jump_stamp (cp439.l.drop 3) 2499190448765550980301876170172938805669903071203420765557017739647221446500109848795256988375186568984627124118696980604516220832047470776828002191780445193346101131762997180953730700186453752342 (by decide +kernel)
theorem receipt440 : Receipt 3332266448495711518271267787676991695975124645185351473232806910598422350957074390065316551458233309264313834681081695074184717385859322123331719080277471446617810127871165298133940372592796372192 1308 cp440 :=
  receipt430 |>.then leg431 cells431 |>.then leg432 cells432 |>.then leg433 cells433 |>.then leg434 cells434 |>.then leg435 cells435 |>.then leg436 cells436 |>.then leg437 cells437 |>.then leg438 cells438 |>.then leg439 cells439 |>.then leg440 cells440
theorem cells441 : tally fresh 9990753642808545063306413425901894973314599073346389686221569751060003504103974757256556081810675684924085086206904607254574358368195680614757758827598743423211857766591021185565322899266187533628 cp440 = 4 :=
  jump_stamp (cp440.l.drop 3) 9990753642808545063306413425901894973314599073346389686221569751060003504103974757256556081810675684924085086206904607254574358368195680614757758827598743423211857766591021185565322899266187533628 (by decide +kernel)
theorem cells442 : tally fresh 39957006418980521395324562448817719643893383081918265368879777796711131734519434391101752455552626986178870108556267234508698394519365399512423882574992880268996935539979794155990352534379004601914 cp441 = 4 :=
  jump_stamp (cp441.l.drop 3) 39957006418980521395324562448817719643893383081918265368879777796711131734519434391101752455552626986178870108556267234508698394519365399512423882574992880268996935539979794155990352534379004601914 (by decide +kernel)
theorem cells443 : tally fresh 159828025647559472755931124288500679089893250092293836308633596342566561646775803616452447619263973705358980834592138402119013286988940948089875484411099255204009165863362702279635264978334492587802 cp442 = 4 :=
  jump_stamp (cp442.l.drop 3) 159828025647559472755931124288500679089893250092293836308633596342566561646775803616452447619263973705358980834592138402119013286988940948089875484411099255204009165863362702279635264978334492587802 (by decide +kernel)
theorem cells444 : tally fresh 639312102561875278198357371647232516873892718133796120067648870525988281295801280517855228274109339932265013167728758269498980805592273451615120432773356089680514362577742531470543662000638333025154 cp443 = 4 :=
  jump_stamp (cp443.l.drop 3) 639312102561875278198357371647232516873892718133796120067648870525988281295801280517855228274109339932265013167728758269498980805592273451615120432773356089680514362577742531470543662000638333025154 (by decide +kernel)
theorem cells445 : tally fresh 2557248410247501112793429486588871099332683035951555705980267540402532548289136115189727534872995944162741551300904945791747460851745457312051731961129306867480395081196599167913614955317875647414272 cp444 = 4 :=
  jump_stamp (cp444.l.drop 3) 2557248410247501112793429486588871099332683035951555705980267540402532548289136115189727534872995944162741551300904945791747460851745457312051731961129306867480395081196599167913614955317875647414272 (by decide +kernel)
theorem cells446 : tally fresh 10228993640990004451173717946355425429167844307222594049630742219908709616262475453877216761268542278485390061782992620339648283934729870546291408739211950078294569899028161849083524010147851071721098 cp445 = 4 :=
  jump_stamp (cp445.l.drop 3) 10228993640990004451173717946355425429167844307222594049630742219908709616262475453877216761268542278485390061782992620339648283934729870546291408739211950078294569899028161849083524010147851071721098 (by decide +kernel)
theorem cells447 : tally fresh 40915974563960017627648874179832197074838872352065136894335972770346166116749303693654133399002557187111969310605579516212098706825519985133032308640673708234825411458170858789836427064880940883433062 cp446 = 4 :=
  jump_stamp (cp446.l.drop 3) 40915974563960017627648874179832197074838872352065136894335972770346166116749303693654133399002557187111969310605579516212098706825519985133032308640673708234825411458170858789836427064880940883433062 (by decide +kernel)
theorem cells448 : tally fresh 163663898255840070333549499113739283657522984531435308273156894972095992118696616652761799949938616491221255737693458858245930892036483700323158500857965937493034811975844209842605770953697470323108480 cp447 = 4 :=
  jump_stamp (cp447.l.drop 3) 163663898255840070333549499113739283657522984531435308273156894972095992118696616652761799949938616491221255737693458858245930892036483700323158500857965937493034811975844209842605770953697470323108480 (by decide +kernel)
theorem cells449 : tally fresh 654576842927896302002009987698421368299293673537632997229266805565690699339214060419779865620335876999340913104291384584010734686312516457852122020038340314042307976063813566313714086736472832051394492 cp448 = 4 :=
  jump_stamp (cp448.l.drop 3) 654576842927896302002009987698421368299293673537632997229266805565690699339214060419779865620335876999340913104291384584010734686312516457852122020038340314042307976063813566313714086736472832051394492 (by decide +kernel)
theorem cells450 : tally fresh 2618228621616121228675851942037149706866376429562423753053706447940069528221283835487852128301924917710238171075336534901296582196548276885100094752763123268324198964377383245581152001337825204781620852 cp449 = 4 :=
  jump_stamp (cp449.l.drop 3) 2618228621616121228675851942037149706866376429562423753053706447940069528221283835487852128301924917710238171075336534901296582196548276885100094752763123268324198964377383245581152001337825204781620852 (by decide +kernel)
theorem receipt450 : Receipt 3491023999569774843731958641201684982228809456401757885168981747629840552361027585390787602868325701460178432104042620576105197678072126991068706232278111809480165478987312188758695293601127385572812946 1348 cp450 :=
  receipt440 |>.then leg441 cells441 |>.then leg442 cells442 |>.then leg443 cells443 |>.then leg444 cells444 |>.then leg445 cells445 |>.then leg446 cells446 |>.then leg447 cells447 |>.then leg448 cells448 |>.then leg449 cells449 |>.then leg450 cells450
theorem cells451 : tally fresh 10472914486464484914703407768148538444066708573588059147341529979458023442145608678904554493906895735882262291814689221320256485967444922049879078813778390106032512966323861075561350551173101480139802214 cp450 = 4 :=
  jump_stamp (cp450.l.drop 3) 10472914486464484914703407768148538444066708573588059147341529979458023442145608678904554493906895735882262291814689221320256485967444922049879078813778390106032512966323861075561350551173101480139802214 (by decide +kernel)
theorem cells452 : tally fresh 41891657945857939658813631072594093392868037149690600724492824105529839097842908052571363956326779003284043414956908737086484489436747999671298043483733099130265914900584049671470175939782489415022548728 cp451 = 4 :=
  jump_stamp (cp451.l.drop 3) 41891657945857939658813631072594093392868037149690600724492824105529839097842908052571363956326779003284043414956908737086484489436747999671298043483733099130265914900584049671470175939782489415022548728 (by decide +kernel)
theorem cells453 : tally fresh 167566631779376255864034795207139293521437068041564223972541765540964259009544952090614021549562095387739577748103170312850239767881341229791696804428062255219919484916404623887685708901926206979389211638 cp452 = 4 :=
  jump_stamp (cp452.l.drop 3) 167566631779376255864034795207139293521437068041564223972541765540964259009544952090614021549562095387739577748103170312850239767881341229791696804428062255219919484916404623887685708901926206979389211638 (by decide +kernel)
theorem cells454 : tally fresh 670266527113449520684919451745320094035713191609058716964737531282701938656353128242784651922503360904416453641449180080014382286789448088069910743600987946529772287990347674425656213528549427190111958360 cp453 = 4 :=
  jump_stamp (cp453.l.drop 3) 670266527113449520684919451745320094035713191609058716964737531282701938656353128242784651922503360904416453641449180080014382286789448088069910743600987946529772287990347674425656213528549427190111958360 (by decide +kernel)
theorem cells455 : tally fresh 2681066108453798079838956182211309661166115041051019537802932244850910744725514926212667966103279061858632861638244878966643797633692541438044367257445381301131957062083412000735265711804570130904604805900 cp454 = 4 :=
  jump_stamp (cp454.l.drop 3) 2681066108453798079838956182211309661166115041051019537802932244850910744725514926212667966103279061858632861638244878966643797633692541438044367257445381301131957062083412000735265711804570130904604805900 (by decide +kernel)
theorem cells456 : tally fresh 10724264433815192316455103104075267929687722438818862821155711099123745969002162118092201222826381865590917447868504120949104634203655607744214462828321382726979291439439601599349696455297867269064313656750 cp455 = 4 :=
  jump_stamp (cp455.l.drop 3) 10724264433815192316455103104075267929687722438818862821155711099123745969002162118092201222826381865590917447868504120949104634203655607744214462828321382726979291439439601599349696455297867269064313656750 (by decide +kernel)
theorem cells457 : tally fresh 42897057735260769265820412416301009886150521479141936158992589484697475093171373169408826375541504237739179262948372027811370884249354706180239108994764593112242218616326780478484934043486519900497254938050 cp456 = 4 :=
  jump_stamp (cp456.l.drop 3) 42897057735260769265820412416301009886150521479141936158992589484697475093171373169408826375541504237739179262948372027811370884249354706180239108994764593112242218616326780478484934043486519900497254938050 (by decide +kernel)
theorem cells458 : tally fresh 171588230941043077063281649665203977712001717640434229510340103026992391589848217374675326986401993725993902340240149441010036591838231079467424197814693065707243115796043891193841447520385863278748848684282 cp457 = 4 :=
  jump_stamp (cp457.l.drop 3) 171588230941043077063281649665203977712001717640434229510340103026992391589848217374675326986401993725993902340240149441010036591838231079467424197814693065707243115796043891193841447520385863278748848684282 (by decide +kernel)
theorem cells459 : tally fresh 686352923764172307881834230690259164670181495503361234789148084137762678829507775969937237696393788253279167398147473990666182360087321153554528509954496422994495217490075531856121919641462682016793026562618 cp458 = 4 :=
  jump_stamp (cp458.l.drop 3) 686352923764172307881834230690259164670181495503361234789148084137762678829507775969937237696393788253279167398147473990666182360087321153554528509954496422994495217490075531856121919641462682016793026562618 (by decide +kernel)
theorem cells460 : tally fresh 2745411695056689231156044554790479912502900606955069255904380008580843827788146010350984880536360966361066930897665995332320250964983613105678339806940428446930515441488477258278789050255978711727433859609844 cp459 = 4 :=
  jump_stamp (cp459.l.drop 3) 2745411695056689231156044554790479912502900606955069255904380008580843827788146010350984880536360966361066930897665995332320250964983613105678339806940428446930515441488477258278789050255978711727433859609844 (by decide +kernel)
theorem receipt460 : Receipt 3660548926794759093739241110092965046066464492872706842080513711206927313915159301533961406163153080962261512724037167782695436701223621248429364307166708132575402712258699122928571445772631246675892144591330 1388 cp460 :=
  receipt450 |>.then leg451 cells451 |>.then leg452 cells452 |>.then leg453 cells453 |>.then leg454 cells454 |>.then leg455 cells455 |>.then leg456 cells456 |>.then leg457 cells457 |>.then leg458 cells458 |>.then leg459 cells459 |>.then leg460 cells460
theorem cells461 : tally fresh 10981646779739490970330641916297098013587466544123946822438044795847106041614285393857262975001359936249924779392857818115524583866799804644864169167254349787544866339825819936930839009772746429535992172717752 cp460 = 4 :=
  jump_stamp (cp460.l.drop 3) 10981646779739490970330641916297098013587466544123946822438044795847106041614285393857262975001359936249924779392857818115524583866799804644864169167254349787544866339825819936930839009772746429535992172717752 (by decide +kernel)
theorem cells462 : tally fresh 43926587118470697927029031362323570417925730292799457088572703944912154896918842927882375352861355815799942986445192199675278673500089149549964288447142896398705316884884623114264888932650713709898883710525986 cp461 = 4 :=
  jump_stamp (cp461.l.drop 3) 43926587118470697927029031362323570417925730292799457088572703944912154896918842927882375352861355815799942986445192199675278673500089149549964288447142896398705316884884623114264888932650713709898883710525986 (by decide +kernel)
theorem cells463 : tally fresh 175706348473882791708116125449294218355120144056437108865645434749967970594050001801298483411303063481489778984306991380799472161924211137953020186776211662795408505077092555197147839906233087493139632903542912 cp462 = 4 :=
  jump_stamp (cp462.l.drop 3) 175706348473882791708116125449294218355120144056437108865645434749967970594050001801298483411303063481489778984306991380799472161924211137953020186776211662795408505077092555197147839906233087493139632903542912 (by decide +kernel)
theorem cells464 : tally fresh 702825393895531166832464501797176810103897799110987715973936357970191233382574637294962915645069894144227470228040471763786151435492314558738110974250035957667225895779344011648350210269236810449144415851856096 cp463 = 4 :=
  jump_stamp (cp463.l.drop 3) 702825393895531166832464501797176810103897799110987715973936357970191233382574637294962915645069894144227470228040471763786151435492314558738110974250035957667225895779344011648350210269236810449144415851856096 (by decide +kernel)
theorem cells465 : tally fresh 2811301575536764636675623354994745156092173057261770369258602143261528856853366697617294720008636885278784712850933372222889257404517912397279908369289859972220130002994642183307073623220776464907239377731260874 cp464 = 4 :=
  jump_stamp (cp464.l.drop 3) 2811301575536764636675623354994745156092173057261770369258602143261528856853366697617294720008636885278784712850933372222889257404517912397279908369289859972220130002994642183307073623220776464907239377731260874 (by decide +kernel)
theorem cells466 : tally fresh 11245206302101698516048258767785018540045274089864900982397265284426879350736534938906621937462904849816927072351650168026234522585386832149678787044343351072319758319917885921098926237884649472980660926112042060 cp465 = 4 :=
  jump_stamp (cp465.l.drop 3) 11245206302101698516048258767785018540045274089864900982397265284426879350736534938906621937462904849816927072351650168026234522585386832149678787044343351072319758319917885921098926237884649472980660926112042060 (by decide +kernel)
theorem cells467 : tally fresh 44980825208043913818959157853588381537855048981346846019765219214653190325122708617380817361287588894911168941363936751314771214697051688174274226322145343617214118067882651589969873997597644161114579945878099774 cp466 = 4 :=
  jump_stamp (cp466.l.drop 3) 44980825208043913818959157853588381537855048981346846019765219214653190325122708617380817361287588894911168941363936751314771214697051688174274226322145343617214118067882651589969873997597644161114579945878099774 (by decide +kernel)
theorem cells468 : tally fresh 179923300831812775030602754196801833529094148547274626169237034935558434222667403331277599056586325075287789973449664068002055618451257458715909135548879077079340549686288221653408318270251484897082778871680196370 cp467 = 4 :=
  jump_stamp (cp467.l.drop 3) 179923300831812775030602754196801833529094148547274626169237034935558434222667403331277599056586325075287789973449664068002055618451257458715909135548879077079340549686288221653408318270251484897082778871680196370 (by decide +kernel)
theorem cells469 : tally fresh 719693203327251100122411016787207269280195830423583527920575269567840752321197234537033833794199523884699678162992658206307033560433899283119406829102206065860286049678286176033961960778782096114466997154033420310 cp468 = 4 :=
  jump_stamp (cp468.l.drop 3) 719693203327251100122411016787207269280195830423583527920575269567840752321197234537033833794199523884699678162992658206307033560433899283119406829102206065860286049678286176033961960778782096114466997154033420310 (by decide +kernel)
theorem cells470 : tally fresh 2878772813309004400489644067148829012284602557928819134925928208096970024715316559360058772744652319122345845145310958871658415529670492166096852933767961777328390775709090274240519978958337822368985622043756613830 cp469 = 4 :=
  jump_stamp (cp469.l.drop 3) 2878772813309004400489644067148829012284602557928819134925928208096970024715316559360058772744652319122345845145310958871658415529670492166096852933767961777328390775709090274240519978958337822368985622043756613830 (by decide +kernel)
theorem receipt470 : Receipt 3838363751078945071520872557650841444989821630632648027322754272297882935184122880408994474612987697538798923386810710987861558825534089978925536209137773286504552841451253257331285754215638139468866273135974867294 1428 cp470 :=
  receipt460 |>.then leg461 cells461 |>.then leg462 cells462 |>.then leg463 cells463 |>.then leg464 cells464 |>.then leg465 cells465 |>.then leg466 cells466 |>.then leg467 cells467 |>.then leg468 cells468 |>.then leg469 cells469 |>.then leg470 cells470
theorem cells471 : tally fresh 20 cp470 = 4 :=
  enter_fresh (cp470.l.drop 3)
theorem cells472 : tally fresh 2303018250647203520391715253719063209827682046343055307940742566477576019772253247488047018195721855297876337955730630791072259976015954695063010499031869311632860682502058402964107126273526923070207795965073914908 cp471 = 0 :=
  sweep_stamp cp471 2303018250647203520391715253719063209827682046343055307940742566477576019772253247488047018195721855297876337955730630791072259976015954695063010499031869311632860682502058402964107126273526923070207795965073914908 (by decide +kernel)
theorem cells473 : tally fresh 8 cp472 = 0 :=
  inside_stamp 8 cp472 (by decide +kernel)
theorem cells474 : tally fresh 2148 cp473 = 0 :=
  gaps_cells 358 cp474.l (cp473.r.drop 2)
theorem cells475 : tally fresh 1 cp474 = 0 :=
  inside_stamp 1 cp474 (by decide +kernel)
theorem cells476 : tally fresh 1428 cp475 = 0 :=
  gaps_cells 238 cp476.l (cp475.r.drop 2)
theorem cells477 : tally fresh 1 cp476 = 0 :=
  inside_stamp 1 cp476 (by decide +kernel)
theorem cells478 : tally fresh 324 cp477 = 0 :=
  gaps_cells 54 cp478.l (cp477.r.drop 2)
theorem cells479 : tally fresh 1 cp478 = 0 :=
  inside_stamp 1 cp478 (by decide +kernel)
theorem cells480 : tally fresh 156 cp479 = 0 :=
  gaps_cells 26 cp480.l (cp479.r.drop 2)
theorem receipt480 : Receipt 6141382001726148591912587811369904654817503676975703335263496838775458954956376127897041492808709552836675261342541341778933818801550044673988546708169642598137413523953311660295392880489165062539074069101048786289 1432 cp480 :=
  receipt470 |>.then leg471 cells471 |>.then leg472 cells472 |>.then leg473 cells473 |>.then leg474 cells474 |>.then leg475 cells475 |>.then leg476 cells476 |>.then leg477 cells477 |>.then leg478 cells478 |>.then leg479 cells479 |>.then leg480 cells480
theorem cells481 : tally fresh 60 cp480 = 0 :=
  inside_stamp 60 cp480 (by decide +kernel)
theorem cells482 : tally fresh 156 cp481 = 0 :=
  gaps_cells 26 cp482.l (cp481.r.drop 2)
theorem cells483 : tally fresh 10 cp482 = 0 :=
  inside_stamp 10 cp482 (by decide +kernel)
theorem cells484 : tally fresh 720521 cp483 = 0 :=
  mark_stamp cp483 720521 (by decide +kernel)
theorem cells485 : tally fresh 6 cp484 = 0 :=
  inside_stamp 6 cp484 (by decide +kernel)
theorem cells486 : tally fresh 999664684859423014065871186020519527426623911444255790237742058866082183892530509526308628425558514582428100292881286372192331693265215560127027153175826060315028051470796242341296895379348017109872968976658542621312 cp485 = 0 :=
  front_stamp cp485 999664684859423014065871186020519527426623911444255790237742058866082183892530509526308628425558514582428100292881286372192331693265215560127027153175826060315028051470796242341296895379348017109872968976658542621312 (by decide +kernel)
theorem cells487 : tally fresh 4998323424297115070329355930102597637133119557221278951188710294330410919462652547631543142127792572912140473987424691831491288488303978780600210481677177291361474389727772325214478144355449916019683959857606230541770 cp486 = 4 :=
  jump_stamp (cp486.l.drop 3) 4998323424297115070329355930102597637133119557221278951188710294330410919462652547631543142127792572912140473987424691831491288488303978780600210481677177291361474389727772325214478144355449916019683959857606230541770 (by decide +kernel)
theorem cells488 : tally fresh 19993293697188460281292506711384016533045072577022517947065824292034056875883073693788418660397987968215057613626305238918764373857690625319793022303282580772129328766615381592667088154497210617973418305970033023168796 cp487 = 4 :=
  jump_stamp (cp487.l.drop 3) 19993293697188460281292506711384016533045072577022517947065824292034056875883073693788418660397987968215057613626305238918764373857690625319793022303282580772129328766615381592667088154497210617973418305970033023168796 (by decide +kernel)
theorem cells489 : tally fresh 79973174788753841125145109836509692116692884656227473930574280282848640701564758278415920733478769549426726038672497227909518889754534891307305266235990425477010749372620730882460284118433430999260815056001509251264206 cp488 = 4 :=
  jump_stamp (cp488.l.drop 3) 79973174788753841125145109836509692116692884656227473930574280282848640701564758278415920733478769549426726038672497227909518889754534891307305266235990425477010749372620730882460284118433430999260815056001509251264206 (by decide +kernel)
theorem cells490 : tally fresh 319892699155015364500580439346038768400379289522814008386098595312335984390059893397784692533984560922656459210124049539632590689509687101332706867859059850486275718030984141333786309582131427958818304360033962378836584 cp489 = 4 :=
  jump_stamp (cp489.l.drop 3) 319892699155015364500580439346038768400379289522814008386098595312335984390059893397784692533984560922656459210124049539632590689509687101332706867859059850486275718030984141333786309582131427958818304360033962378836584 (by decide +kernel)
theorem receipt490 : Receipt 425863297132115930140005195597866964119331807728406510708500415737253950529817864803274780739907478237345648111964500526006336507122283362345206382579894029729690436024942775688129752287677356674244633724908870475939710 1448 cp490 :=
  receipt480 |>.then leg481 cells481 |>.then leg482 cells482 |>.then leg483 cells483 |>.then leg484 cells484 |>.then leg485 cells485 |>.then leg486 cells486 |>.then leg487 cells487 |>.then leg488 cells488 |>.then leg489 cells489 |>.then leg490 cells490
theorem cells491 : tally fresh 1279570796620061458002321757384155073535124908989160146208195855430285359144040433875259779736007726415575391361892937989091526586398458783538635416332808366301402627655112629585290955140152652145984599809150528409742322 cp490 = 4 :=
  jump_stamp (cp490.l.drop 3) 1279570796620061458002321757384155073535124908989160146208195855430285359144040433875259779736007726415575391361892937989091526586398458783538635416332808366301402627655112629585290955140152652145984599809150528409742322 (by decide +kernel)
theorem cells492 : tally fresh 20 cp491 = 4 :=
  enter_fresh (cp491.l.drop 3)
theorem cells493 : tally fresh 1023656637296049166401857405907324058828099927191328116966556684344228287315232347100207823788806181132460313165038840756842681575512961080957900835501303734251033093235368449327406000550174491134915051411399956266396128 cp492 = 0 :=
  sweep_stamp cp492 1023656637296049166401857405907324058828099927191328116966556684344228287315232347100207823788806181132460313165038840756842681575512961080957900835501303734251033093235368449327406000550174491134915051411399956266396128 (by decide +kernel)
theorem cells494 : tally fresh 8 cp493 = 0 :=
  inside_stamp 8 cp493 (by decide +kernel)
theorem cells495 : tally fresh 2184 cp494 = 0 :=
  gaps_cells 364 cp495.l (cp494.r.drop 2)
theorem cells496 : tally fresh 1 cp495 = 0 :=
  inside_stamp 1 cp495 (by decide +kernel)
theorem cells497 : tally fresh 1452 cp496 = 0 :=
  gaps_cells 242 cp497.l (cp496.r.drop 2)
theorem cells498 : tally fresh 1 cp497 = 0 :=
  inside_stamp 1 cp497 (by decide +kernel)
theorem cells499 : tally fresh 324 cp498 = 0 :=
  gaps_cells 54 cp499.l (cp498.r.drop 2)
theorem cells500 : tally fresh 1 cp499 = 0 :=
  inside_stamp 1 cp499 (by decide +kernel)
theorem receipt500 : Receipt 2729090731048226554544184358889346096482556643908894773883252955511767596989090645778742384264721385785381352638896279271940544669033703226841742634414006130282126156915423854600826707978004499955144284945459355152082151 1456 cp500 :=
  receipt490 |>.then leg491 cells491 |>.then leg492 cells492 |>.then leg493 cells493 |>.then leg494 cells494 |>.then leg495 cells495 |>.then leg496 cells496 |>.then leg497 cells497 |>.then leg498 cells498 |>.then leg499 cells499 |>.then leg500 cells500
theorem cells501 : tally fresh 168 cp500 = 0 :=
  gaps_cells 28 cp501.l (cp500.r.drop 2)
theorem cells502 : tally fresh 59 cp501 = 0 :=
  inside_stamp 59 cp501 (by decide +kernel)
theorem cells503 : tally fresh 3056443091113137284009780480066732065355577704202557018131605250891444184205690230127341891159376048397437993707733681803291350964365751415747965382476324388894667355792218625128549540434978503844135884223186464518700056 cp502 = 0 :=
  mark_stamp cp502 3056443091113137284009780480066732065355577704202557018131605250891444184205690230127341891159376048397437993707733681803291350964365751415747965382476324388894667355792218625128549540434978503844135884223186464518700056 (by decide +kernel)
theorem cells504 : tally fresh 15282215455565686420048902400333660326777888521012785090658026254457220921028451150636709455796880241987189967111682337981622400321273375686458981361646555357690740788962489044662573704751881507841212946721412493489472564 cp503 = 4 :=
  jump_stamp (cp503.l.drop 3) 15282215455565686420048902400333660326777888521012785090658026254457220921028451150636709455796880241987189967111682337981622400321273375686458981361646555357690740788962489044662573704751881507841212946721412493489472564 (by decide +kernel)
theorem cells505 : tally fresh 61128861822258179590003293304887383503393776194584516803775487679409180315274335216996232718307213965747130017471933133134956368027517703953209148061825755565900265496763620863621165335745490485904046492384029811658459508 cp504 = 4 :=
  jump_stamp (cp504.l.drop 3) 61128861822258179590003293304887383503393776194584516803775487679409180315274335216996232718307213965747130017471933133134956368027517703953209148061825755565900265496763620863621165335745490485904046492384029811658459508 (by decide +kernel)
theorem cells506 : tally fresh 244515447289028152269820856923102276209857326888871443656245333379217017892257871482434325768348548860786890212191813362788507780273854941142275687845013583874986485894291027435595868955593716710250797721960567624033110228 cp505 = 4 :=
  jump_stamp (cp505.l.drop 3) 244515447289028152269820856923102276209857326888871443656245333379217017892257871482434325768348548860786890212191813362788507780273854941142275687845013583874986485894291027435595868955593716710250797721960567624033110228 (by decide +kernel)
theorem cells507 : tally fresh 978061789156112609079283427692409104771443644474939585992714043078152087270843566860677216903865345753495905187023519640683322509882162791819911758051617886396154404588826226764331559465507833552965610883532681508085041320 cp506 = 4 :=
  jump_stamp (cp506.l.drop 3) 978061789156112609079283427692409104771443644474939585992714043078152087270843566860677216903865345753495905187023519640683322509882162791819911758051617886396154404588826226764331559465507833552965610883532681508085041320 (by decide +kernel)
theorem cells508 : tally fresh 3912247156624450436317133710769636419017788914819212155338588881873892364785186348373648781445932533324331965059465852948423990406682029643999812657721637157476956023109954324943503530416980491781417526068630873309444048766 cp507 = 4 :=
  jump_stamp (cp507.l.drop 3) 3912247156624450436317133710769636419017788914819212155338588881873892364785186348373648781445932533324331965059465852948423990406682029643999812657721637157476956023109954324943503530416980491781417526068630873309444048766 (by decide +kernel)
theorem cells509 : tally fresh 15648988626497801745262002998664335885611339887430610259490187561609012430140264153541292675939077268785962065863720285323116922569105432431738287563463147388977961652701117481654284904589140749046145590103553889430285585050 cp508 = 4 :=
  jump_stamp (cp508.l.drop 3) 15648988626497801745262002998664335885611339887430610259490187561609012430140264153541292675939077268785962065863720285323116922569105432431738287563463147388977961652701117481654284904589140749046145590103553889430285585050 (by decide +kernel)
theorem cells510 : tally fresh 62595954505991206981041480150243133751985543777876202676096582280549492691560575374211868253911656210632482468973200047606534287132298177956190965443933176600105351074534446488249947189551127950291260669319613991067309835770 cp509 = 4 :=
  jump_stamp (cp509.l.drop 3) 62595954505991206981041480150243133751985543777876202676096582280549492691560575374211868253911656210632482468973200047606534287132298177956190965443933176600105351074534446488249947189551127950291260669319613991067309835770 (by decide +kernel)
theorem receipt510 : Receipt 83461964136658585153818327304836794559587983350553544874260766472630036204666624881713460280418408098998976434626531764313738841062223848299173510948454955258274177440627069301435676168267261096379584733705566091063976335640 1484 cp510 :=
  receipt500 |>.then leg501 cells501 |>.then leg502 cells502 |>.then leg503 cells503 |>.then leg504 cells504 |>.then leg505 cells505 |>.then leg506 cells506 |>.then leg507 cells507 |>.then leg508 cells508 |>.then leg509 cells509 |>.then leg510 cells510
theorem cells511 : tally fresh 250383818023964827924113665845658856688614731373889859881938091983183337529322478397640898931739248306576709483272631099018450587765175769096508577608479649968674675324651332509185233205773432790404336072841244115669883029280 cp510 = 4 :=
  jump_stamp (cp510.l.drop 3) 250383818023964827924113665845658856688614731373889859881938091983183337529322478397640898931739248306576709483272631099018450587765175769096508577608479649968674675324651332509185233205773432790404336072841244115669883029280 (by decide +kernel)
theorem cells512 : tally fresh 1001535272095859311696402408627321748435131481757944488705304130793718716880370090491357021643049616690353617540040203435804698333950796745166448870521583345179245762611372381783693501115501159471225419209400538228662967731552 cp511 = 4 :=
  jump_stamp (cp511.l.drop 3) 1001535272095859311696402408627321748435131481757944488705304130793718716880370090491357021643049616690353617540040203435804698333950796745166448870521583345179245762611372381783693501115501159471225419209400538228662967731552 (by decide +kernel)
theorem cells513 : tally fresh 4006141088383437246785609634509286993670908608037298657661774817765629699600135932838710558334600924679211174762107691191560379706333870578236134285208926467748427395860920596140873252227451317323901954263795471286727904071468 cp512 = 4 :=
  jump_stamp (cp512.l.drop 3) 4006141088383437246785609634509286993670908608037298657661774817765629699600135932838710558334600924679211174762107691191560379706333870578236134285208926467748427395860920596140873252227451317323901954263795471286727904071468 (by decide +kernel)
theorem cells514 : tally fresh 16024564353533748987142438538037147974614017113154715333487657565653273630479199302228124705100806156634641403648657034739137435370482706134276419376331822067095369526797777504504685699708009478516696044158703484726523688124932 cp513 = 4 :=
  jump_stamp (cp513.l.drop 3) 16024564353533748987142438538037147974614017113154715333487657565653273630479199302228124705100806156634641403648657034739137435370482706134276419376331822067095369526797777504504685699708009478516696044158703484726523688124932 (by decide +kernel)
theorem cells515 : tally fresh 64098257414131804020176755316906272032038348121846124113440672364505280592089898142283351062199129093120555102921759411480473436835999501303353706526639208152676956989302655060181572439018280518381064072942390844850747230652890 cp514 = 4 :=
  jump_stamp (cp514.l.drop 3) 64098257414131804020176755316906272032038348121846124113440672364505280592089898142283351062199129093120555102921759411480473436835999501303353706526639208152676956989302655060181572439018280518381064072942390844850747230652890 (by decide +kernel)
theorem cells516 : tally fresh 256393029656524024152314022432382768261735672156611759233252731559913308438532693502504256490592420839064209900007286488544035012257059751519621313017692229983654838167156566017711989051160830151509792582303733793998997689469290 cp515 = 4 :=
  jump_stamp (cp515.l.drop 3) 256393029656524024152314022432382768261735672156611759233252731559913308438532693502504256490592420839064209900007286488544035012257059751519621313017692229983654838167156566017711989051160830151509792582303733793998997689469290 (by decide +kernel)
theorem cells517 : tally fresh 1025572118626057793468540103706623234656613307280644202814197835181647002716657050406632135574729900995132229818169645156375974109222201759747541139069718719278781960436060594829725339395987440728137979674398337841712641886652752 cp516 = 4 :=
  jump_stamp (cp516.l.drop 3) 1025572118626057793468540103706623234656613307280644202814197835181647002716657050406632135574729900995132229818169645156375974109222201759747541139069718719278781960436060594829725339395987440728137979674398337841712641886652752 (by decide +kernel)
theorem cells518 : tally fresh 4102288474504192870733444428803585100236123847776773977137978249668581779829154478023143651911279821619404309490791550108096601895191113159721159553558324003686231626005688689020905056337622663095118000899282816172132699937440956 cp517 = 4 :=
  jump_stamp (cp517.l.drop 3) 4102288474504192870733444428803585100236123847776773977137978249668581779829154478023143651911279821619404309490791550108096601895191113159721159553558324003686231626005688689020905056337622663095118000899282816172132699937440956 (by decide +kernel)
theorem cells519 : tally fresh 16409153898016771482933777715214340400873207256456749108260644692335260067365161216666815858729819403385441063475532440435185059298411076234412605207305424074821285317116598805518395030486630357088278771658616024557404039648644430 cp518 = 4 :=
  jump_stamp (cp518.l.drop 3) 16409153898016771482933777715214340400873207256456749108260644692335260067365161216666815858729819403385441063475532440435185059298411076234412605207305424074821285317116598805518395030486630357088278771658616024557404039648644430 (by decide +kernel)
theorem cells520 : tally fresh 65636615592067085931735110860857361603421540891176649632751310463001973217509188171241504686003977730449588079414385882865110375623596673090328249542137309328759115796945306517560653703050050084527260405771945982515207330745811634 cp519 = 4 :=
  jump_stamp (cp519.l.drop 3) 65636615592067085931735110860857361603421540891176649632751310463001973217509188171241504686003977730449588079414385882865110375623596673090328249542137309328759115796945306517560653703050050084527260405771945982515207330745811634 (by decide +kernel)
theorem receipt520 : Receipt 87515487456780937576002066268905523631849227582886949206195435579484549091871477202411721486416889020736160229083677268557022354078353718270107605146235726831166996487198149176891812564122894658757884621997927732029755105557964824 1524 cp520 :=
  receipt510 |>.then leg511 cells511 |>.then leg512 cells512 |>.then leg513 cells513 |>.then leg514 cells514 |>.then leg515 cells515 |>.then leg516 cells516 |>.then leg517 cells517 |>.then leg518 cells518 |>.then leg519 cells519 |>.then leg520 cells520
theorem cells521 : tally fresh 262546462368256903855579935617920972013870816592224044338522918871970828784566280338682328156918430191871726133574292378739502674404356547717510709028847674931278447968517588565284396023126011488333697309948645516335258758182603230 cp520 = 4 :=
  jump_stamp (cp520.l.drop 3) 262546462368256903855579935617920972013870816592224044338522918871970828784566280338682328156918430191871726133574292378739502674404356547717510709028847674931278447968517588565284396023126011488333697309948645516335258758182603230 (by decide +kernel)
theorem cells522 : tally fresh 1050185849473016175550959234646175413655667919396413623161609352507846251052794649008445622040576240037560278350213477886723357830312808531338955081768038483239536517426637582695772702119152978053880801706120236801245602104664394558 cp521 = 4 :=
  jump_stamp (cp521.l.drop 3) 1050185849473016175550959234646175413655667919396413623161609352507846251052794649008445622040576240037560278350213477886723357830312808531338955081768038483239536517426637582695772702119152978053880801706120236801245602104664394558 (by decide +kernel)
theorem cells523 : tally fresh 3636384969277952400674620041878827524535374442096889650714639092857276622491213718883516090606797601690950778864751583009132874465470132293915366596975175473669127907731908061797182952026850916605015556810501625499585401047484467640 cp522 = 4 :=
  jump_stamp (cp522.l.drop 3) 3636384969277952400674620041878827524535374442096889650714639092857276622491213718883516090606797601690950778864751583009132874465470132293915366596975175473669127907731908061797182952026850916605015556810501625499585401047484467640 (by decide +kernel)
theorem cells524 : tally fresh 13981181448497697301169263270809435968054200532898793760926758054254998108244889998383797964871683048304512780922902413473780151446885958451264748203655156236529803430451639140716393977564039233513184908008218823586250796526507570536 cp523 = 4 :=
  jump_stamp (cp523.l.drop 3) 13981181448497697301169263270809435968054200532898793760926758054254998108244889998383797964871683048304512780922902413473780151446885958451264748203655156236529803430451639140716393977564039233513184908008218823586250796526507570536 (by decide +kernel)
theorem cells525 : tally fresh 55924725793990789204677053083237743872143803081713219920208773471328787771781268337419214900597465112931662721016270674642114927378984614317788400368876610529373398563776770166693217633193197692456550123648246222593401510720852810164 cp524 = 4 :=
  jump_stamp (cp524.l.drop 3) 55924725793990789204677053083237743872143803081713219920208773471328787771781268337419214900597465112931662721016270674642114927378984614317788400368876610529373398563776770166693217633193197692456550123648246222593401510720852810164 (by decide +kernel)
theorem cells526 : tally fresh 223698903175963156818708212332950975488502213276970924557336835139623946425926781693560882643500593371440262481389737617031086972735636257571458008375387024098510258234394584620701476688433647259404745411602615655524103976396229272506 cp525 = 4 :=
  jump_stamp (cp525.l.drop 3) 223698903175963156818708212332950975488502213276970924557336835139623946425926781693560882643500593371440262481389737617031086972735636257571458008375387024098510258234394584620701476688433647259404745411602615655524103976396229272506 (by decide +kernel)
theorem cells527 : tally fresh 894795612703852627274776741215520719302680956816744002535595400301736034559619478529016315093242401314700730261102611588229525605716197148250645428968450856067358192375234591533628243585617922964638628351612083978150341068034911766918 cp526 = 4 :=
  jump_stamp (cp526.l.drop 3) 894795612703852627274776741215520719302680956816744002535595400301736034559619478529016315093242401314700730261102611588229525605716197148250645428968450856067358192375234591533628243585617922964638628351612083978150341068034911766918 (by decide +kernel)
theorem cells528 : tally fresh 3579182450815410509099050856745799694559395930975836314448629660950184387094390265870838044892209633087742601379954083063885811904151468791185688626683659630184381690441760669047016911543145193143470028704351975151676550157352783489904 cp527 = 4 :=
  jump_stamp (cp527.l.drop 3) 3579182450815410509099050856745799694559395930975836314448629660950184387094390265870838044892209633087742601379954083063885811904151468791185688626683659630184381690441760669047016911543145193143470028704351975151676550157352783489904 (by decide +kernel)
theorem cells529 : tally fresh 14212053027853186006792952586995445078902707305505603037115872222248596971661659189991783681296410350611595343918836710254784764849836330337567205947798728693938897861553377061527666389900057254545309618407827424560736424542283181502250 cp528 = 4 :=
  jump_stamp (cp528.l.drop 3) 14212053027853186006792952586995445078902707305505603037115872222248596971661659189991783681296410350611595343918836710254784764849836330337567205947798728693938897861553377061527666389900057254545309618407827424560736424542283181502250 (by decide +kernel)
theorem cells530 : tally fresh 56743535336004287997568559507994026616275952803624669927784842467442247309930734886475566226913213220707006314074367121879949893144405008765898711329295627893574678094113834036384864545951142482658543131083445283487289586794208156104360 cp529 = 4 :=
  jump_stamp (cp529.l.drop 3) 56743535336004287997568559507994026616275952803624669927784842467442247309930734886475566226913213220707006314074367121879949893144405008765898711329295627893574678094113834036384864545951142482658543131083445283487289586794208156104360 (by decide +kernel)
theorem receipt530 : Receipt 75728207870563764790477551382916202093803273976220104634390833084407789013803777207022001219466336056414662546561167060522540130312994777524334004429687304161988400408582443613803522311141886990298141874930944416315105854862538511946890 1564 cp530 :=
  receipt520 |>.then leg521 cells521 |>.then leg522 cells522 |>.then leg523 cells523 |>.then leg524 cells524 |>.then leg525 cells525 |>.then leg526 cells526 |>.then leg527 cells527 |>.then leg528 cells528 |>.then leg529 cells529 |>.then leg530 cells530
theorem cells531 : tally fresh 226974141344017151990274238031976106465029060187419557664677152914181195666655888890039504501750243392614763531957921507443697604208971740428906212779755564280753876589908533627631313545260508856926350539536060287627334008804059381062716 cp530 = 4 :=
  jump_stamp (cp530.l.drop 3) 226974141344017151990274238031976106465029060187419557664677152914181195666655888890039504501750243392614763531957921507443697604208971740428906212779755564280753876589908533627631313545260508856926350539536060287627334008804059381062716 (by decide +kernel)
theorem cells532 : tally fresh 907896565376068607961096952127904425860041489722599108612246394701136989093556504904295257601098364080245792403492138661892144498683221275932653370607827991568641149358253082165470462411858627521864858693675945474529799842906405503414070 cp531 = 4 :=
  jump_stamp (cp531.l.drop 3) 907896565376068607961096952127904425860041489722599108612246394701136989093556504904295257601098364080245792403492138661892144498683221275932653370607827991568641149358253082165470462411858627521864858693675945474529799842906405503414070 (by decide +kernel)
theorem cells533 : tally fresh 3332350252869913291640941480483017235805507823507406758513520480919429362504316933992457747770632503563053655222309464227736363232259757503955602039769236925891460906057051796369965068931100537011150712761651114480242616848133987274940960 cp532 = 4 :=
  jump_stamp (cp532.l.drop 3) 3332350252869913291640941480483017235805507823507406758513520480919429362504316933992457747770632503563053655222309464227736363232259757503955602039769236925891460906057051796369965068931100537011150712761651114480242616848133987274940960 (by decide +kernel)
theorem cells534 : tally fresh 13030165002845292026360319593903468475587373158646637358118616825792598856147358650345107708448769061494285106497578765028884357548424987600329795814632099464600333622457232806346865923282453957634995463764479465957396555502819396418537692 cp533 = 4 :=
  jump_stamp (cp533.l.drop 3) 13030165002845292026360319593903468475587373158646637358118616825792598856147358650345107708448769061494285106497578765028884357548424987600329795814632099464600333622457232806346865923282453957634995463764479465957396555502819396418537692 (by decide +kernel)
theorem cells535 : tally fresh 52120660011381168105440359100236690237799704513218644280175199284318881239197285056481061467313838876673785649323324425060993097787393603916926942037471876613067592982763001368912304540950866674389631306617759490273549559490074084605169290 cp534 = 4 :=
  jump_stamp (cp534.l.drop 3) 52120660011381168105440359100236690237799704513218644280175199284318881239197285056481061467313838876673785649323324425060993097787393603916926942037471876613067592982763001368912304540950866674389631306617759490273549559490074084605169290 (by decide +kernel)
theorem cells536 : tally fresh 208482640045524672421760517125569577286649029931506671968401529118424010771396990681024876502774118137391787820626307059474008479042197142043826770642017805646734924808497848242486368132537875610935267110773868192790701523747629795840623788 cp535 = 4 :=
  jump_stamp (cp535.l.drop 3) 208482640045524672421760517125569577286649029931506671968401529118424010771396990681024876502774118137391787820626307059474008479042197142043826770642017805646734924808497848242486368132537875610935267110773868192790701523747629795840623788 (by decide +kernel)
theorem cells537 : tally fresh 833930560182098689687042068502278309146519574674297666898028806311174142466767302852496039355452200431588771276781532139148687258626625288331916955191226297890206708994601693756779413001083362382505793195997153861202470410111861425149314238 cp536 = 4 :=
  jump_stamp (cp536.l.drop 3) 833930560182098689687042068502278309146519574674297666898028806311174142466767302852496039355452200431588771276781532139148687258626625288331916955191226297890206708994601693756779413001083362382505793195997153861202470410111861425149314238 (by decide +kernel)
theorem cells538 : tally fresh 3335722240728394758748168274009113236586001753645461646616537915082174669248248551538380690766164529608376705101402432434985724058160054164926425195618531752308664837511508446218066599039778618091552981126092895690149362528823006341323821680 cp537 = 4 :=
  jump_stamp (cp537.l.drop 3) 3335722240728394758748168274009113236586001753645461646616537915082174669248248551538380690766164529608376705101402432434985724058160054164926425195618531752308664837511508446218066599039778618091552981126092895690149362528823006341323821680 (by decide +kernel)
theorem cells539 : tally fresh 13342888962913579034992555428788173437281021774632922559167226872615529656312233785433575750909905558218850368946445359704728821453358579902369392796625982840255027152360869023902453675752181733328005843864763567914848719653142379756653643414 cp538 = 4 :=
  jump_stamp (cp538.l.drop 3) 13342888962913579034992555428788173437281021774632922559167226872615529656312233785433575750909905558218850368946445359704728821453358579902369392796625982840255027152360869023902453675752181733328005843864763567914848719653142379756653643414 (by decide +kernel)
theorem receipt539 : Receipt 17790718178051284178797709757341300532983803592203447471817913774099033114230269607317297341221151961781468032774780855219884713449988740034486659951557449179964204394613111042150822096757014271605404752131879518679880915087372477790662474738 1600 cp539 :=
  receipt530 |>.then leg531 cells531 |>.then leg532 cells532 |>.then leg533 cells533 |>.then leg534 cells534 |>.then leg535 cells535 |>.then leg536 cells536 |>.then leg537 cells537 |>.then leg538 cells538 |>.then leg539 cells539

/-- Whole exact seed and its visible 360 trits, not a hash. -/
def seed400_rows : Rows := [
  (400,0),(266,2),(59,0),(33,0),(1,1),(40,0),(1,1),(6,1),(4,2),(0,1),
  (0,0),(0,0),(0,1),(0,2),(0,0),(0,2),(0,1),(0,0),(0,1),(0,1),
  (0,2),(0,0),(0,2),(0,0),(0,0),(0,1),(0,0),(0,2),(0,0),(0,2),
  (0,2),(0,1),(0,1),(0,1),(0,1),(0,0),(0,1),(0,2),(0,1),(0,0),
  (0,2),(0,2),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,1),(0,0),
  (0,1),(0,2),(0,2),(0,2),(0,2),(0,1),(0,2),(0,1),(0,1),(0,2),
  (0,2),(0,2),(0,0),(0,1),(0,2),(0,1),(0,0),(0,2),(0,2),(0,0),
  (0,1),(0,2),(0,2),(0,2),(0,2),(0,0),(0,2),(0,2),(0,0),(0,2),
  (0,1),(0,0),(0,1),(0,2),(0,2),(0,0),(0,0),(0,1),(0,2),(0,2),
  (0,2),(0,0),(0,0),(0,2),(0,0),(0,2),(0,0),(0,1),(0,0),(0,1),
  (0,2),(0,2),(0,0),(0,2),(0,2),(0,2),(0,1),(0,2),(0,1),(0,2),
  (0,0),(0,0),(0,2),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),
  (0,1),(0,2),(0,2),(0,2),(0,0),(0,2),(0,1),(0,1),(0,2),(0,2),
  (0,0),(0,0),(0,1),(0,2),(0,2),(0,0),(0,2),(0,1),(0,1),(0,2),
  (0,2),(0,0),(0,1),(0,1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),
  (0,2),(0,0),(0,0),(0,1),(0,2),(0,1),(0,2),(0,2),(0,0),(0,1),
  (0,1),(0,0),(0,0),(0,1),(0,1),(0,0),(0,2),(0,1),(0,0),(0,2),
  (0,2),(0,1),(0,2),(0,0),(0,0),(0,2),(0,1),(0,0),(0,0),(0,0),
  (0,1),(0,0),(0,1),(0,0),(0,1),(0,0),(0,2),(0,2),(0,0),(0,1),
  (0,0),(0,0),(0,2),(0,0),(0,2),(0,1),(0,2),(0,1),(0,1),(0,1),
  (0,0),(0,0),(0,2),(0,1),(0,1),(0,2),(0,1),(0,2),(0,1),(0,1),
  (0,0),(0,2),(0,1),(0,1),(0,1),(0,0),(0,1),(0,0),(0,0),(0,1),
  (0,0),(0,1),(0,0),(0,0),(0,2),(0,1),(0,2),(0,0),(0,0),(0,1),
  (0,1),(0,2),(0,1),(0,2),(0,1),(0,2),(0,1),(0,0),(0,2),(0,1),
  (0,2),(0,1),(0,2),(0,2),(0,0),(0,0),(0,2),(0,2),(0,1),(0,0),
  (0,2),(0,0),(0,1),(0,2),(0,1),(0,1),(0,1),(0,1),(0,2),(0,1),
  (0,2),(0,1),(0,1),(0,2),(0,1),(0,2),(0,0),(0,2),(0,2),(0,1),
  (0,2),(0,2),(0,0),(0,0),(0,1),(0,1),(0,1),(0,2),(0,2),(0,1),
  (0,1),(0,0),(0,2),(0,1),(0,1),(0,2),(0,1),(0,1),(0,1),(0,2),
  (0,0),(0,2),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,1),(0,1),
  (0,2),(0,2),(0,2),(0,2),(0,0),(0,1),(0,0),(0,2),(0,1),(0,2),
  (0,2),(0,1),(0,2),(0,0),(0,1),(0,2),(0,1),(0,2),(0,0),(0,2),
  (0,0),(0,2),(0,1),(0,1),(0,0),(0,2),(0,0),(0,1),(0,1),(0,2),
  (0,1),(0,1),(0,1),(0,2),(0,1),(0,0),(0,1),(0,2),(0,1),(0,0),
  (0,2),(0,2),(0,2),(0,2),(0,2),(0,0),(0,2),(0,2),(0,1),(0,2),
  (0,1),(0,1),(0,2),(0,0),(0,2),(0,2),(0,0),(0,0),(0,2),(0,2)]

def seed400_tail : W := [z,z,z,z,f,t,t,f,z,z,f,t,z,t,t,f,f,z,t,t,t,f,t,z,t,t,f,f,t,t,t,z,z,t,f,f,f,z,f,z,t,f,z,t,z,z,t,z,z,t,z,t,z,t,t,z,t,z,z,z,f,z,z,z,f,t,t,t,t,z,t,f,t,z,f,z,t,t,f,t,t,z,f,t,f,t,z,z,f,t,t,z,t,t,z,z,f,f,f,f,t,t,z,z,t,z,z,z,t,t,z,f,z,t,t,t,f,f,z,t,t,f,z,z,t,t,f,f,t,z,t,t,f,f,t,f,t,f,z,z,z,f,z,z,z,t,t,z,z,t,z,f,u]

theorem seed400_view : cp539 = entry (openRows seed400_rows 0 seed400_tail) := by
  have e : atRun 0 cp539 (entry (openRows seed400_rows 0 seed400_tail)) = true := by decide +kernel
  exact Option.some.inj (atRun_ok e).eq

theorem seed400_tail_ok : Core seed400_tail := stemCheck_ok (by decide +kernel)

theorem seed400_reach : FourCut 400 (openRows seed400_rows 0 seed400_tail) := by
  have a := receipt539
  rw [seed400_view] at a
  exact ⟨_,a⟩

theorem seed400_blank : run 17790718178051284178797709757341300532983803592203447471817913774099033114230269607317297341221151961781468032774780855219884713449988740034486659951557449179964204394613111042150822096757014271605404752131879518679880915087372477790662474738 blank = some cp539 := receipt539.1.eq

theorem seed400_avoidance : ∀ j < 8895359089025642089398854878670650266491901796101723735908956887049516557115134803658648670610575980890734016387390427609942356724994370017243329975778724589982102197306555521075411048378507135802702376065939759339940457543686238895331236300, ¬risk (orbit j) := by
  intro j hj
  apply bounded_guard receipt539.1
  have w : width cp539 = 2136 := by decide +kernel
  rw [w]; omega
end Seven.Counter

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
