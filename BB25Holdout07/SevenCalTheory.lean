/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenCalPrimitives
public import BB25Holdout07.CalendarColumn

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenCalTheory`

Theory of the calendar operators. `Op.mk c f e` is the affine map `w ↦ c + f * w` on the weight of a
column, modulo `3^378`, that also grows the far count by `e`; `Op.seq`, `Op.pass`, `Op.rep` and
`Op.repBin` compose, step and repeat such maps, and `zipSeq`, `zipRep` and `zipRepBin` apply them to
lists of operators. `ColWf`, `DeepWf` and `BaseWf` say that columns have the weights that
`Bank.ofRows` gives them, `ShiftOK` that a prefix of operators shifts a bank by a multiple of `3^D`,
and `TraceOK` that a list of scan hits is valid for every such shift. These are the statements that
`SevenCalExec` implements.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.ShardedCal
open Seven Seven.Counter Seven.Calendar

/-! ### Section 1: 3-Field `Op` (Affine Column Operator) & Basic Algebra -/

inductive Op where
  | mk (c f e : Nat)
  | err
  deriving BEq

def Op.id : Op := .mk 0 1 0
def Op.root : Op := .mk 8 4 2

def Op.seq : Op → Op → Op
  | .mk c1 f1 e1, .mk c2 f2 e2 =>
    .mk (Nat.mod (Nat.add c1 (Nat.mul f1 c2)) MOD3C)
        (Nat.mod (Nat.mul f1 f2) MOD3C)
        (Nat.add e1 e2)
  | _, _ => .err

def Op.pass (y : Nat) : Op → Op
  | .mk c f e =>
    match y with
    | 0 => .mk (Nat.mod (Nat.add c (Nat.mul 4 f)) MOD3C) (Nat.mod (Nat.mul 2 f) MOD3C) (Nat.add e 1)
    | 1 => .mk c (Nat.mod (Nat.mul 2 f) MOD3C) (Nat.add e 1)
    | _ => .mk (Nat.mod (Nat.sub (Nat.add TWO_MOD3C c) (Nat.mul 2 f)) MOD3C) f e
  | .err => .err

def Op.rep : Nat → Op → Op
  | 0, _ => .id
  | n + 1, m => m.seq (Op.rep n m)

def Op.repBin : Nat → Nat → Op → Op
  | 0, _, _ => .id
  | k + 1, n, m =>
    match Nat.beq n 0 with
    | true => .id
    | false =>
      strictNat (Nat.div n 2) fun half =>
      let r := Op.repBin k half (m.seq m)
      match Nat.beq (Nat.mod n 2) 0 with
      | true => r
      | false => m.seq r

def Op.c : Op → Nat | .mk c _ _ => c | .err => 0
def Op.f : Op → Nat | .mk _ f _ => f | .err => 0
def Op.e : Op → Nat | .mk _ _ e => e | .err => 0

def Op.wf : Op → Prop
  | .mk c f e => c < MOD3 ∧ f = 2 ^ e % MOD3
  | .err => False

def Op.checkWf : Op → Bool
  | .mk c f e => Nat.blt c MOD3C && Nat.beq f (pow2mod 40 e)
  | .err => false

theorem Op.checkWf_sound {p : Op} (h : p.checkWf = true) : p.wf := by
  cases p with
  | err => cases h
  | mk c f e =>
    unfold Op.checkWf at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [← MOD3C_eq]; exact (nat_blt_true _ _).mp h1
    · rw [← pow2mod_ok 40 e]; exact (nat_beq_true _ _).mp h2

theorem Op.wf_id : Op.wf Op.id := by
  refine ⟨by rw [← MOD3C_eq]; decide +kernel, ?_⟩
  rw [← MOD3C_eq]; decide +kernel

theorem Op.wf_root : Op.wf Op.root := by
  refine ⟨by rw [← MOD3C_eq]; decide +kernel, ?_⟩
  rw [← MOD3C_eq]; decide +kernel

theorem Op.wf_seq {a b : Op} (ha : a.wf) (hb : b.wf) : (a.seq b).wf := by
  cases a with
  | err => cases ha
  | mk c1 f1 e1 =>
    cases b with
    | err => cases hb
    | mk c2 f2 e2 =>
      rcases ha with ⟨_, hf1⟩
      rcases hb with ⟨_, hf2⟩
      unfold Op.seq Op.wf
      rw [MOD3C_eq]
      refine ⟨Nat.mod_lt _ MOD3_pos, ?_⟩
      change (f1 * f2) % MOD3 = 2 ^ (e1 + e2) % MOD3
      rw [hf1, hf2, Nat.pow_add, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem Op.wf_pass (y : Nat) {a : Op} (ha : a.wf) : (a.pass y).wf := by
  cases a with
  | err => cases ha
  | mk c f e =>
    rcases ha with ⟨hc, hf⟩
    unfold Op.pass
    match y with
    | 0 =>
      unfold Op.wf; rw [MOD3C_eq]
      refine ⟨Nat.mod_lt _ MOD3_pos, ?_⟩
      change (2 * f) % MOD3 = 2 ^ (e + 1) % MOD3
      rw [hf, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm]
    | 1 =>
      unfold Op.wf; rw [MOD3C_eq]
      refine ⟨hc, ?_⟩
      change (2 * f) % MOD3 = 2 ^ (e + 1) % MOD3
      rw [hf, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm]
    | _ + 2 =>
      unfold Op.wf; rw [MOD3C_eq]
      exact ⟨Nat.mod_lt _ MOD3_pos, hf⟩

theorem Op.wf_rep (n : Nat) {a : Op} (ha : a.wf) : (Op.rep n a).wf := by
  induction n with
  | zero => exact Op.wf_id
  | succ k ih => exact Op.wf_seq ha ih

theorem Op.wf_c_lt {a : Op} (ha : a.wf) : a.c < MOD3 := by
  cases a with
  | err => cases ha
  | mk c f e => exact ha.1

theorem Op.wf_f_eq {a : Op} (ha : a.wf) : a.f = 2 ^ a.e % MOD3 := by
  cases a with
  | err => cases ha
  | mk c f e => exact ha.2

theorem Op.wf_f_lt {a : Op} (ha : a.wf) : a.f < MOD3 := by
  rw [Op.wf_f_eq ha]; exact Nat.mod_lt _ MOD3_pos

theorem Op.seq_c {a b : Op} (ha : a.wf) (hb : b.wf) :
    (a.seq b).c = (a.c + a.f * b.c) % MOD3 := by
  cases a with
  | err => cases ha
  | mk c1 f1 e1 =>
    cases b with
    | err => cases hb
    | mk c2 f2 e2 =>
      dsimp only [Op.seq, Op.c, Op.f]; rw [MOD3C_eq]; rfl

theorem Op.seq_f {a b : Op} (ha : a.wf) (hb : b.wf) :
    (a.seq b).f = (a.f * b.f) % MOD3 := by
  cases a with
  | err => cases ha
  | mk c1 f1 e1 =>
    cases b with
    | err => cases hb
    | mk c2 f2 e2 =>
      dsimp only [Op.seq, Op.f]; rw [MOD3C_eq]; rfl

theorem Op.seq_e {a b : Op} (ha : a.wf) (hb : b.wf) :
    (a.seq b).e = a.e + b.e := by
  cases a with
  | err => cases ha
  | mk c1 f1 e1 =>
    cases b with
    | err => cases hb
    | mk c2 f2 e2 => rfl

theorem Op.pass0_c {o : Op} (ho : o.wf) : Cong MOD3 (o.pass 0).c (o.c + 4 * o.f) := by
  cases o with
  | err => cases ho
  | mk oc of oe =>
    unfold Op.pass Op.c Op.f
    rw [MOD3C_eq]
    exact Cong.reduce (Nat.dvd_refl MOD3) _

theorem Op.pass1_c {o : Op} (ho : o.wf) : (o.pass 1).c = o.c := by
  cases o with
  | err => cases ho
  | mk oc of oe => rfl

theorem Op.pass2_c {o : Op} (ho : o.wf) : Cong MOD3 ((o.pass 2).c + 2 * o.f) o.c := by
  cases o with
  | err => cases ho
  | mk oc of oe =>
    have hlt : of < MOD3 := ho.2 ▸ Nat.mod_lt _ MOD3_pos
    have hsub : 2 * of ≤ 2 * MOD3 + oc :=
      Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hlt)) (Nat.le_add_right (2 * MOD3) oc)
    have h0 : ((Op.mk oc of oe).pass 2).c = (TWO_MOD3C + oc - 2 * of) % MOD3C := rfl
    have h1 : (TWO_MOD3C + oc - 2 * of) % MOD3C = (2 * MOD3 + oc - 2 * of) % MOD3 :=
      congr (congrArg (fun a b => a % b) (congrArg (fun x => x + oc - 2 * of) TWO_MOD3C_eq)) MOD3C_eq
    rw [h0, h1]
    dsimp only [Op.c, Op.f]
    have heq : 2 * MOD3 + oc - 2 * of + 2 * of = oc + MOD3 * 2 := by
      rw [Nat.sub_add_cancel hsub, Nat.add_comm, Nat.mul_comm 2 MOD3]
    exact ((Cong.reduce (Nat.dvd_refl MOD3) (2 * MOD3 + oc - 2 * of)).plus (2 * of)).trans
      ((Cong.ofEq heq).trans (Cong.bump oc 2))

theorem Op.seq_id_left {a : Op} (ha : a.wf) : Op.id.seq a = a := by
  cases a with
  | err => cases ha
  | mk c f e =>
    rcases ha with ⟨hc, hf⟩
    dsimp only [Op.id, Op.seq]
    rw [MOD3C_eq]
    have h1 : (0 + 1 * c) % MOD3 = c := by rw [Nat.one_mul, Nat.zero_add, Nat.mod_eq_of_lt hc]
    have h2 : (1 * f) % MOD3 = f := by rw [Nat.one_mul, hf, Nat.mod_mod]
    have h3 : 0 + e = e := Nat.zero_add e
    exact congr (congr (congrArg Op.mk h1) h2) h3

theorem Op.seq_id_right {a : Op} (ha : a.wf) : a.seq Op.id = a := by
  cases a with
  | err => cases ha
  | mk c f e =>
    rcases ha with ⟨hc, hf⟩
    dsimp only [Op.id, Op.seq]
    rw [MOD3C_eq]
    have h1 : (c + f * 0) % MOD3 = c := by rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hc]
    have h2 : (f * 1) % MOD3 = f := by rw [Nat.mul_one, hf, Nat.mod_mod]
    have h3 : e + 0 = e := Nat.add_zero e
    exact congr (congr (congrArg Op.mk h1) h2) h3

theorem Op.seq_assoc {a b d : Op} (ha : a.wf) (hb : b.wf) (hd : d.wf) :
    (a.seq b).seq d = a.seq (b.seq d) := by
  cases a with
  | err => cases ha
  | mk c1 f1 e1 =>
    cases b with
    | err => cases hb
    | mk c2 f2 e2 =>
      cases d with
      | err => cases hd
      | mk c3 f3 e3 =>
        dsimp only [Op.seq]
        rw [MOD3C_eq]
        have h1 : ((c1 + f1 * c2) % MOD3 + (f1 * f2) % MOD3 * c3) % MOD3 =
                  (c1 + f1 * ((c2 + f2 * c3) % MOD3)) % MOD3 := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod ((f1 * f2) % MOD3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          rw [Nat.add_mod c1, Nat.mul_mod f1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          exact congrArg (· % MOD3) (by grind only)
        have h2 : ((f1 * f2) % MOD3 * f3) % MOD3 = (f1 * ((f2 * f3) % MOD3)) % MOD3 := by
          rw [Nat.mul_mod ((f1 * f2) % MOD3), Nat.mod_mod, ← Nat.mul_mod]
          rw [Nat.mul_mod f1, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
        have h3 : e1 + e2 + e3 = e1 + (e2 + e3) := Nat.add_assoc e1 e2 e3
        exact congr (congr (congrArg Op.mk h1) h2) h3

theorem Op.seq_pass (y : Nat) {a b : Op} (ha : a.wf) (hb : b.wf) :
    (a.seq b).pass y = a.seq (b.pass y) := by
  cases a with
  | err => cases ha
  | mk c1 f1 e1 =>
    cases b with
    | err => cases hb
    | mk c2 f2 e2 =>
      rcases ha with ⟨hc1, hf1⟩
      rcases hb with ⟨hc2, hf2⟩
      have hf2_lt : f2 < MOD3 := hf2 ▸ Nat.mod_lt _ MOD3_pos
      dsimp only [Op.seq, Op.pass]
      rw [MOD3C_eq, TWO_MOD3C_eq]
      match y with
      | 0 =>
        have h1 : ((c1 + f1 * c2) % MOD3 + 4 * ((f1 * f2) % MOD3)) % MOD3 =
                  (c1 + f1 * ((c2 + 4 * f2) % MOD3)) % MOD3 := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod 4, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          rw [Nat.add_mod c1, Nat.mul_mod f1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          exact congrArg (· % MOD3) (by grind only)
        have h2 : (2 * ((f1 * f2) % MOD3)) % MOD3 = (f1 * ((2 * f2) % MOD3)) % MOD3 := by
          rw [Nat.mul_mod_mod, Nat.mul_mod_mod, Nat.mul_left_comm 2 f1 f2]
        have h3 : e1 + e2 + 1 = e1 + (e2 + 1) := Nat.add_assoc e1 e2 1
        exact congr (congr (congrArg Op.mk h1) h2) h3
      | 1 =>
        have h2 : (2 * ((f1 * f2) % MOD3)) % MOD3 = (f1 * ((2 * f2) % MOD3)) % MOD3 := by
          rw [Nat.mul_mod_mod, Nat.mul_mod_mod, Nat.mul_left_comm 2 f1 f2]
        have h3 : e1 + e2 + 1 = e1 + (e2 + 1) := Nat.add_assoc e1 e2 1
        exact congr (congr (congrArg Op.mk rfl) h2) h3
      | _ + 2 =>
        have hsub1 : 2 * ((f1 * f2) % MOD3) ≤ 2 * MOD3 + (c1 + f1 * c2) % MOD3 := by
          have : (f1 * f2) % MOD3 < MOD3 := Nat.mod_lt _ MOD3_pos
          omega
        have hsub2 : 2 * f2 ≤ 2 * MOD3 + c2 := by omega
        have h1 : ((2 * MOD3 + (c1 + f1 * c2) % MOD3) - 2 * ((f1 * f2) % MOD3)) % MOD3 =
                  (c1 + f1 * (((2 * MOD3 + c2) - 2 * f2) % MOD3)) % MOD3 := by
          apply Cong.eq _ (Nat.mod_lt _ MOD3_pos) (Nat.mod_lt _ MOD3_pos)
          apply Cong.cancel (z := 2 * (f1 * f2))
          have hl : Cong MOD3 (((2 * MOD3 + (c1 + f1 * c2) % MOD3) - 2 * ((f1 * f2) % MOD3)) % MOD3 + 2 * (f1 * f2))
              (c1 + f1 * c2) := by
            have hstep : (2 * MOD3 + (c1 + f1 * c2) % MOD3 - 2 * ((f1 * f2) % MOD3)) + 2 * ((f1 * f2) % MOD3) =
                (c1 + f1 * c2) % MOD3 + MOD3 * 2 := by omega
            have hm : Cong MOD3 (2 * (f1 * f2)) (2 * ((f1 * f2) % MOD3)) :=
              (Cong.reduce (Nat.dvd_refl MOD3) _).symm.times 2
            exact ((Cong.reduce (Nat.dvd_refl MOD3) _).add hm).trans
              ((Cong.ofEq hstep).trans ((Cong.bump _ _).trans (Cong.reduce (Nat.dvd_refl MOD3) _)))
          have hr : Cong MOD3 ((c1 + f1 * (((2 * MOD3 + c2) - 2 * f2) % MOD3)) % MOD3 + 2 * (f1 * f2))
              (c1 + f1 * c2) := by
            have hadd : c1 + f1 * (2 * MOD3 + c2 - 2 * f2) + 2 * (f1 * f2) =
                        c1 + f1 * c2 + MOD3 * (2 * f1) := by
              have hd : f1 * (2 * MOD3 + c2 - 2 * f2) + f1 * (2 * f2) = f1 * (2 * MOD3 + c2) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hsub2]
              have he : 2 * (f1 * f2) = f1 * (2 * f2) := by rw [Nat.mul_left_comm]
              rw [Nat.add_assoc, he, hd, Nat.mul_add, Nat.add_comm (f1 * (2 * MOD3)), ← Nat.add_assoc]
              have hf : f1 * (2 * MOD3) = MOD3 * (2 * f1) := by grind only
              rw [hf]
            have hred : Cong MOD3 (c1 + f1 * (((2 * MOD3 + c2) - 2 * f2) % MOD3))
                (c1 + f1 * (2 * MOD3 + c2 - 2 * f2)) :=
              (Cong.refl c1).add ((Cong.reduce (Nat.dvd_refl MOD3) _).times f1)
            exact ((Cong.reduce (Nat.dvd_refl MOD3) _).plus _).trans
              ((hred.plus _).trans ((Cong.ofEq hadd).trans (Cong.bump _ _)))
          exact hl.trans hr.symm
        exact congr (congr (congrArg Op.mk h1) rfl) rfl

theorem Op.rep_add (a b : Nat) {m : Op} (hm : m.wf) :
    Op.rep (a + b) m = (Op.rep a m).seq (Op.rep b m) := by
  induction a with
  | zero => rw [Nat.zero_add, Op.rep, Op.seq_id_left (Op.wf_rep b hm)]
  | succ k ih =>
    rw [Nat.succ_add, Op.rep, Op.rep, ih, Op.seq_assoc hm (Op.wf_rep k hm) (Op.wf_rep b hm)]

theorem Op.rep_mul (a b : Nat) {m : Op} (hm : m.wf) :
    Op.rep (a * b) m = Op.rep a (Op.rep b m) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, Op.rep_add b (k * b) hm, Op.rep, ih]

theorem Op.repBin_eq (k n : Nat) {m : Op} (hm : m.wf) (hn : n < 2 ^ k) :
    Op.repBin k n m = Op.rep n m := by
  induction k generalizing n m with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst this; rfl
  | succ k ih =>
    unfold Op.repBin
    cases e0 : Nat.beq n 0 with
    | true =>
      have : n = 0 := (nat_beq_true _ _).mp e0
      subst this; rfl
    | false =>
      simp only [strictNat_eq]
      have hhalf : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      have hsq : (m.seq m).wf := Op.wf_seq hm hm
      have ihr := ih (n / 2) hsq hhalf
      have hrep2 : Op.rep 2 m = m.seq m := by
        simp only [Op.rep]; rw [Op.seq_id_right hm]
      have hmul : Op.rep (n / 2) (m.seq m) = Op.rep (2 * (n / 2)) m := by
        rw [← hrep2, ← Op.rep_mul (n / 2) 2 hm, Nat.mul_comm]
      cases e1 : Nat.beq (Nat.mod n 2) 0 with
      | true =>
        have hmod : n % 2 = 0 := (nat_beq_true _ _).mp e1
        have heq : 2 * (n / 2) = n := by omega
        change Op.repBin k (n / 2) (m.seq m) = Op.rep n m
        rw [ihr, hmul, heq]
      | false =>
        have hmod : n % 2 = 1 := by
          have : n % 2 ≠ 0 := fun h => by
            have : Nat.beq (Nat.mod n 2) 0 = true := (nat_beq_true _ _).mpr h
            rw [this] at e1; cases e1
          omega
        have heq : 2 * (n / 2) + 1 = n := by omega
        change m.seq (Op.repBin k (n / 2) (m.seq m)) = Op.rep n m
        rw [ihr, hmul]; change Op.rep (2 * (n / 2) + 1) m = Op.rep n m; rw [heq]

/-! ### Section 2: `List Op` Utilities, `ColWf`, `BaseWf`, `DeepWf`, `ShiftOK` -/

def idOps : Nat → List Op
  | 0 => []
  | k + 1 => Op.id :: idOps k

def zipSeq : List Op → List Op → List Op
  | a :: as, b :: bs => a.seq b :: zipSeq as bs
  | _, _ => []

def zipRep (n : Nat) : List Op → List Op
  | [] => []
  | m :: ms => Op.rep n m :: zipRep n ms

def zipRepBin (k n : Nat) : List Op → List Op
  | [] => []
  | m :: ms => Op.repBin k n m :: zipRepBin k n ms

def lastCol : List Column → Column
  | [] => ⟨0, 0⟩
  | [c] => c
  | _ :: cs => lastCol cs

def lastOp : List Op → Op
  | [] => .id
  | [o] => o
  | _ :: os => lastOp os

def sumOps : List Column → List Op → Nat
  | c :: cs, op :: os => op.c * c.w + sumOps cs os
  | _, _ => 0

theorem idOps_length (n : Nat) : (idOps n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [idOps, ih]

theorem idOps_wf (n : Nat) : ∀ p ∈ idOps n, p.wf := by
  induction n with
  | zero => intro p hp; cases hp
  | succ k ih =>
    intro p hp
    cases hp with
    | head => exact Op.wf_id
    | tail _ h => exact ih p h

theorem zipSeq_length (a b : List Op) (h : a.length = b.length) : (zipSeq a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [zipSeq, List.length_cons] at h ⊢
      exact congrArg (· + 1) (ih ys (by omega))

theorem zipSeq_wf {a b : List Op} (ha : ∀ p ∈ a, p.wf) (hb : ∀ p ∈ b, p.wf) :
    ∀ p ∈ zipSeq a b, p.wf := by
  induction a generalizing b with
  | nil => intro p hp; cases hp
  | cons x xs ih =>
    cases b with
    | nil => intro p hp; cases hp
    | cons y ys =>
      intro p hp
      cases hp with
      | head => exact Op.wf_seq (ha x (.head _)) (hb y (.head _))
      | tail _ h => exact ih (fun u hu => ha u (.tail _ hu)) (fun u hu => hb u (.tail _ hu)) p h

theorem zipSeq_assoc {a b c : List Op}
    (ha : ∀ p ∈ a, p.wf) (hb : ∀ p ∈ b, p.wf) (hc : ∀ p ∈ c, p.wf) :
    zipSeq (zipSeq a b) c = zipSeq a (zipSeq b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [zipSeq]
        rw [Op.seq_assoc (ha x (.head _)) (hb y (.head _)) (hc z (.head _))]
        rw [ih (fun u hu => ha u (.tail _ hu)) (fun u hu => hb u (.tail _ hu)) (fun u hu => hc u (.tail _ hu))]

theorem zipSeq_id_left {a : List Op} (ha : ∀ p ∈ a, p.wf) :
    zipSeq (idOps a.length) a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, idOps, zipSeq]
    rw [Op.seq_id_left (ha x (.head _)), ih (fun u hu => ha u (.tail _ hu))]

theorem zipSeq_id_right {a : List Op} (ha : ∀ p ∈ a, p.wf) :
    zipSeq a (idOps a.length) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, idOps, zipSeq]
    rw [Op.seq_id_right (ha x (.head _)), ih (fun u hu => ha u (.tail _ hu))]

theorem zipSeq_append {a1 a2 b1 b2 : List Op} (h : a1.length = b1.length) :
    zipSeq (a1 ++ a2) (b1 ++ b2) = zipSeq a1 b1 ++ zipSeq a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, zipSeq]
      exact congrArg (x.seq y :: ·) (ih (by simp at h; omega))

theorem lastOp_append (xs : List Op) (x : Op) : lastOp (xs ++ [x]) = x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simpa only [List.cons_append, lastOp] using ih

theorem lastCol_append (xs : List Column) (x : Column) : lastCol (xs ++ [x]) = x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simpa only [List.cons_append, lastCol] using ih

theorem lastOp_zipSeq {a b : List Op} (h : a.length = b.length) (hne : a ≠ []) :
    lastOp (zipSeq a b) = (lastOp a).seq (lastOp b) := by
  induction a generalizing b with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil => rfl
        | cons => simp at h
      | cons x2 xs2 =>
        cases ys with
        | nil => simp at h
        | cons y2 ys2 =>
          simp only [zipSeq, lastOp]
          have h' : (x2 :: xs2).length = (y2 :: ys2).length := by
            simp only [List.length_cons] at h ⊢; omega
          exact ih h' (by simp)

theorem lastOp_mem {a : List Op} (hne : a ≠ []) : lastOp a ∈ a := by
  induction a with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact .head _
    | cons y ys => exact .tail _ (ih (by simp))

theorem lastOp_idOps (n : Nat) : lastOp (idOps (n + 1)) = Op.id := by
  induction n with
  | zero => rfl
  | succ k ih => simpa only [idOps, lastOp] using ih

theorem sumOps_append {cs1 cs2 : List Column} {os1 os2 : List Op} (h : cs1.length = os1.length) :
    sumOps (cs1 ++ cs2) (os1 ++ os2) = sumOps cs1 os1 + sumOps cs2 os2 := by
  induction cs1 generalizing os1 with
  | nil =>
    cases os1 with
    | nil => simp [sumOps]
    | cons => simp at h
  | cons c cs ih =>
    cases os1 with
    | nil => simp at h
    | cons o os =>
      simp only [List.cons_append, sumOps]
      rw [ih (by simp at h; omega), Nat.add_assoc]

theorem sumOps_idOps (cs : List Column) : sumOps cs (idOps cs.length) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [idOps, sumOps, Op.id, Op.c, ih]

theorem zipRep_length (n : Nat) (ms : List Op) : (zipRep n ms).length = ms.length := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => simp [zipRep, ih]

theorem zipRep_wf (n : Nat) {ms : List Op} (h : ∀ p ∈ ms, p.wf) : ∀ p ∈ zipRep n ms, p.wf := by
  induction ms with
  | nil => intro p hp; cases hp
  | cons m ms ih =>
    intro p hp
    cases hp with
    | head => exact Op.wf_rep n (h m (.head _))
    | tail _ ht => exact ih (fun u hu => h u (.tail _ hu)) p ht

theorem zipRepBin_eq (k n : Nat) {ms : List Op} (hm : ∀ p ∈ ms, p.wf) (hn : n < 2 ^ k) :
    zipRepBin k n ms = zipRep n ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [zipRepBin, zipRep]
    rw [Op.repBin_eq k n (hm m (.head _)) hn, ih (fun u hu => hm u (.tail _ hu))]

/-! #### Columns, `ColWf`, `BaseWf`, `DeepWf`, `shiftCol`, `mkBank` -/

def ColWf (d : Nat) (c : Column) : Prop :=
  c.w = (d * 2 ^ c.far) % MOD3

def checkColWf (d : Nat) (c : Column) : Bool :=
  Nat.beq c.w (Nat.mod (Nat.mul d (pow2mod 40 c.far)) MOD3C)

theorem checkColWf_sound {d : Nat} {c : Column} (h : checkColWf d c = true) : ColWf d c := by
  unfold checkColWf at h
  have heq := (nat_beq_true _ _).mp h
  unfold ColWf
  rw [heq, MOD3C_eq, pow2mod_ok]
  change (d * (2 ^ c.far % MOD3)) % MOD3 = (d * 2 ^ c.far) % MOD3
  rw [Nat.mul_mod_mod]

theorem ColWf.lt {d : Nat} {c : Column} (h : ColWf d c) : c.w < MOD3 :=
  h ▸ Nat.mod_lt _ MOD3_pos

theorem ColWf.grow {d : Nat} {c : Column} (h : ColWf d c) : ColWf d c.grow := by
  unfold ColWf Column.grow at *
  rw [h, Nat.mul_mod_mod, Nat.pow_succ]
  exact congrArg (· % MOD3) (by grind only)

theorem ColWf.dvd_of_dvd {m d : Nat} {c : Column} (h : ColWf d c)
    (hmd : m ∣ d) (hmM : m ∣ MOD3) : m ∣ c.w := by
  rw [h]
  exact (Nat.dvd_mod_iff hmM).mpr (Nat.dvd_trans hmd (Nat.dvd_mul_right d _))

theorem ColWf.dvd {d : Nat} {c : Column} (h : ColWf d c) (hd : d ∣ MOD3) : d ∣ c.w :=
  h.dvd_of_dvd (Nat.dvd_refl d) hd

theorem pow2_mod3 (n : Nat) : Cong 3 (2 ^ n) (par n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact (ih.times 2).trans (by
      unfold Cong par
      have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases h with h | h <;> rw [h, show (k + 1) % 2 = (1 - k % 2) by omega, h] <;> decide)

theorem pow3_dvd_MOD3 {i : Nat} (hi : i ≤ 72) : 3 ^ i ∣ MOD3 :=
  Nat.dvd_trans (pow3_dvd_MODLO hi) MODLO_dvd_MOD3

theorem ColWf.phase {D : Nat} {c : Column} (hc : ColWf (3 ^ D) c) (hD : D + 1 ≤ 72) :
    Cong (3 * 3 ^ D) c.w (3 ^ D * par c.far) := by
  have hm : 3 * 3 ^ D ∣ MOD3 := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact pow3_dvd_MOD3 hD
  rw [hc]
  have h1 : Cong (3 * 3 ^ D) ((3 ^ D * 2 ^ c.far) % MOD3) (3 ^ D * 2 ^ c.far) :=
    Cong.reduce hm _
  have h2 : Cong (3 ^ D * 3) (3 ^ D * 2 ^ c.far) (3 ^ D * par c.far) :=
    (pow2_mod3 c.far).scale (3 ^ D)
  rw [Nat.mul_comm (3 ^ D) 3] at h2
  exact h1.trans h2

theorem ColWf.phase_ne {D : Nat} {c : Column} (hc : ColWf (3 ^ D) c) (hD : D + 1 ≤ 72) :
    c.w % (3 * 3 ^ D) ≠ 0 ∧ (2 * c.w) % (3 * 3 ^ D) ≠ 0 ∧
    (2 * c.w) % (3 * 3 ^ D) ≠ c.w % (3 * 3 ^ D) := by
  have pos : 0 < 3 ^ D := Nat.pow_pos (by decide)
  have e := hc.phase hD
  have e' := e.times 2
  unfold Cong at e e'
  rw [e', e]
  have u : par c.far = 1 ∨ par c.far = 2 := by unfold par; omega
  have h1 : (3 ^ D) % (3 * 3 ^ D) = 3 ^ D := Nat.mod_eq_of_lt (by omega)
  have h2 : (2 * 3 ^ D) % (3 * 3 ^ D) = 2 * 3 ^ D := Nat.mod_eq_of_lt (by omega)
  rcases u with u | u
  · rw [u, Nat.mul_one, h1, h2]; omega
  · rw [u, Nat.mul_comm (3 ^ D), show 2 * (2 * 3 ^ D) = 3 ^ D + 3 * 3 ^ D by omega, Nat.add_mod_right, h1, h2]; omega

def DeepWf (D : Nat) : List Column → Prop
  | [] => True
  | c :: cs => ColWf (3 ^ D) c ∧ DeepWf (D + 1) cs

def checkDeepWf (d : Nat) : List Column → Bool
  | [] => true
  | c :: cs => checkColWf d c && checkDeepWf (Nat.mul 3 d) cs

theorem checkDeepWf_sound (D : Nat) (cs : List Column) (h : checkDeepWf (3 ^ D) cs = true) :
    DeepWf D cs := by
  induction cs generalizing D with
  | nil => trivial
  | cons c cs ih =>
    unfold checkDeepWf at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨checkColWf_sound h1, ih (D + 1) ?_⟩
    have hm : 3 * 3 ^ D = 3 ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    change checkDeepWf (3 * 3 ^ D) cs = true at h2
    rw [hm] at h2
    exact h2

theorem DeepWf.quiet {D : Nat} {cs : List Column} (hD : D ≤ 72) (hwf : DeepWf D cs) :
    ∀ c ∈ cs, Cong (3 ^ D) c.w 0 := by
  have haux : ∀ (k : Nat) (xs : List Column), D ≤ k → DeepWf k xs → ∀ c ∈ xs, Cong (3 ^ D) c.w 0 := by
    intro k xs hle hwf
    induction xs generalizing k with
    | nil => intro c hc; cases hc
    | cons x xs ih =>
      intro c hc
      cases hc with
      | head =>
        have hd : 3 ^ D ∣ x.w := hwf.1.dvd_of_dvd (Nat.pow_dvd_pow 3 hle) (pow3_dvd_MOD3 hD)
        exact Nat.mod_eq_zero_of_dvd hd
      | tail _ ht => exact ih (k + 1) (by omega) hwf.2 c ht
  exact haux D cs (Nat.le_refl D) hwf

theorem DeepWf.append {D : Nat} {a b : List Column}
    (ha : DeepWf D a) (hb : DeepWf (D + a.length) b) : DeepWf D (a ++ b) := by
  induction a generalizing D with
  | nil => simpa using hb
  | cons x xs ih =>
    refine ⟨ha.1, ih ha.2 ?_⟩
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hb

def BaseWfAux (D : Nat) : List Column → Prop
  | [] => True
  | c :: cs => ColWf (3 ^ D) c ∧ BaseWfAux (D + 1) cs

def BaseWf (D : Nat) (cs : List Column) : Prop :=
  match cs with
  | [] => False
  | r0 :: rest => rest.length = D ∧ ColWf 1 r0 ∧ BaseWfAux 0 rest

def checkBaseWf (D : Nat) (cs : List Column) : Bool :=
  match cs with
  | [] => false
  | r0 :: rest => Nat.beq rest.length D && checkColWf 1 r0 && checkDeepWf 1 rest

theorem deepWf_to_baseWfAux (D : Nat) (cs : List Column) (h : DeepWf D cs) : BaseWfAux D cs := by
  induction cs generalizing D with
  | nil => trivial
  | cons c cs ih => exact ⟨h.1, ih (D + 1) h.2⟩

theorem checkBaseWf_sound {D : Nat} {cs : List Column} (h : checkBaseWf D cs = true) : BaseWf D cs := by
  cases cs with
  | nil => cases h
  | cons r0 rest =>
    unfold checkBaseWf at h
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact ⟨(nat_beq_true _ _).mp h1, checkColWf_sound h2, deepWf_to_baseWfAux 0 rest (checkDeepWf_sound 0 rest h3)⟩

theorem BaseWf.length {D : Nat} {cs : List Column} (h : BaseWf D cs) : cs.length = D + 1 := by
  cases cs with
  | nil => cases h
  | cons r0 rest => simp [h.1]

theorem BaseWfAux.append {k : Nat} {cs : List Column} {c : Column}
    (h : BaseWfAux k cs) (hc : ColWf (3 ^ (k + cs.length)) c) : BaseWfAux k (cs ++ [c]) := by
  induction cs generalizing k with
  | nil => exact ⟨by simpa using hc, trivial⟩
  | cons x xs ih =>
    refine ⟨h.1, ih h.2 ?_⟩
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hc

theorem BaseWf.append {D : Nat} {cs : List Column} {c : Column}
    (h : BaseWf D cs) (hc : ColWf (3 ^ D) c) : BaseWf (D + 1) (cs ++ [c]) := by
  cases cs with
  | nil => cases h
  | cons r0 rest =>
    rcases h with ⟨hlen, hr0, hrest⟩
    refine ⟨by simp [hlen], hr0, ?_⟩
    apply hrest.append
    simpa [hlen] using hc

theorem cols_deepWf (D : Nat) (xs : BankRows) : DeepWf D (Calendar.cols (3 ^ D) xs) := by
  induction xs generalizing D with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨rfl, ?_⟩
    have hm : 3 * 3 ^ D = 3 ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    simpa only [hm] using ih (D + 1)

def shiftCol (c : Column) (op : Op) (delta : Nat) : Column :=
  ⟨c.far + op.e + delta, (c.w * op.f * (2 ^ delta % MOD3)) % MOD3⟩

theorem ColWf.shift {d : Nat} {c : Column} {op : Op} (hc : ColWf d c) (hop : op.wf) (delta : Nat) :
    ColWf d (shiftCol c op delta) := by
  cases op with
  | err => cases hop
  | mk oc of oe =>
    rcases hop with ⟨_, hof⟩
    unfold ColWf shiftCol at *
    dsimp only [Op.f, Op.e] at *
    rw [hc, hof]
    have h1 : Cong MOD3 ((d * 2 ^ c.far) % MOD3 * (2 ^ oe % MOD3) * (2 ^ delta % MOD3))
                        (d * 2 ^ (c.far + oe + delta)) := by
      have ha := ((Cong.reduce (Nat.dvd_refl MOD3) (d * 2 ^ c.far)).mul
                  (Cong.reduce (Nat.dvd_refl MOD3) (2 ^ oe))).mul
                  (Cong.reduce (Nat.dvd_refl MOD3) (2 ^ delta))
      refine ha.trans (Cong.ofEq ?_)
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    exact h1

theorem shiftCol_pass01 {c : Column} {op : Op} (hop : op.wf) (delta : Nat) :
    shiftCol c (op.pass 0) delta = (shiftCol c op delta).grow ∧
    shiftCol c (op.pass 1) delta = (shiftCol c op delta).grow := by
  cases op with
  | err => cases hop
  | mk oc of oe =>
    have haux : Column.mk (c.far + (oe + 1) + delta) (c.w * ((2 * of) % MOD3) * (2 ^ delta % MOD3) % MOD3) =
                (shiftCol c (Op.mk oc of oe) delta).grow := by
      unfold shiftCol Column.grow
      dsimp only [Op.f, Op.e]
      have hf : c.far + (oe + 1) + delta = c.far + oe + delta + 1 := by omega
      have hw : (c.w * ((2 * of) % MOD3) * (2 ^ delta % MOD3)) % MOD3 =
                (2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3)) % MOD3 := by
        have h1 : Cong MOD3 (c.w * ((2 * of) % MOD3) * (2 ^ delta % MOD3))
                            (c.w * (2 * of) * (2 ^ delta % MOD3)) :=
          ((Cong.refl c.w).mul (Cong.reduce (Nat.dvd_refl MOD3) (2 * of))).mul (Cong.refl _)
        have h2 : Cong MOD3 (2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3))
                            (2 * (c.w * of * (2 ^ delta % MOD3))) :=
          (Cong.reduce (Nat.dvd_refl MOD3) _).times 2
        exact h1.trans ((Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only)).trans h2.symm)
      exact congr (congrArg Column.mk hf) hw
    constructor
    · unfold Op.pass shiftCol; dsimp only [Op.f, Op.e]; rw [MOD3C_eq]; exact haux
    · unfold Op.pass shiftCol; dsimp only [Op.f, Op.e]; rw [MOD3C_eq]; exact haux

theorem shiftCol_pass0 {c : Column} {op : Op} (hop : op.wf) (delta : Nat) :
    shiftCol c (op.pass 0) delta = (shiftCol c op delta).grow :=
  (shiftCol_pass01 hop delta).1

theorem shiftCol_pass1 {c : Column} {op : Op} (hop : op.wf) (delta : Nat) :
    shiftCol c (op.pass 1) delta = (shiftCol c op delta).grow :=
  (shiftCol_pass01 hop delta).2

theorem shiftCol_pass2 {c : Column} {op : Op} (hop : op.wf) (delta : Nat) :
    shiftCol c (op.pass 2) delta = shiftCol c op delta := by
  cases op with
  | err => cases hop
  | mk oc of oe =>
    have h2 : (Op.mk oc of oe).pass 2 = Op.mk (Nat.mod (Nat.sub (Nat.add TWO_MOD3C oc) (Nat.mul 2 of)) MOD3C) of oe := rfl
    rw [h2]; unfold shiftCol; dsimp only [Op.f, Op.e]

theorem shiftCol_root {c : Column} {op : Op} (hop : op.wf) (delta : Nat) :
    shiftCol c (op.seq Op.root) delta = (shiftCol c op delta).grow.grow := by
  cases op with
  | err => cases hop
  | mk oc of oe =>
    unfold Op.seq Op.root shiftCol Column.grow
    dsimp only [Op.f, Op.e]
    rw [MOD3C_eq]
    have hf : c.far + (oe + 2) + delta = c.far + oe + delta + 1 + 1 := by omega
    have hw : (c.w * ((of * 4) % MOD3) * (2 ^ delta % MOD3)) % MOD3 =
              (2 * ((2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3)) % MOD3)) % MOD3 := by
      have hmul4 : ∀ a b s : Nat, a * (b * 4) * s = 2 * (2 * (a * b * s)) := by intros; grind only
      have h1 : Cong MOD3 (c.w * ((of * 4) % MOD3) * (2 ^ delta % MOD3)) (c.w * (of * 4) * (2 ^ delta % MOD3)) :=
        ((Cong.refl c.w).mul (Cong.reduce (Nat.dvd_refl MOD3) (of * 4))).mul (Cong.refl _)
      have ha : Cong MOD3 ((2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3)) % MOD3) (2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3)) :=
        Cong.reduce (Nat.dvd_refl MOD3) _
      have hb : Cong MOD3 (2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3)) (2 * (c.w * of * (2 ^ delta % MOD3))) :=
        (Cong.reduce (Nat.dvd_refl MOD3) _).times 2
      have h2 : Cong MOD3 (2 * ((2 * ((c.w * of * (2 ^ delta % MOD3)) % MOD3)) % MOD3)) (2 * (2 * (c.w * of * (2 ^ delta % MOD3)))) :=
        (ha.trans hb).times 2
      exact h1.trans ((Cong.ofEq (hmul4 c.w of (2 ^ delta % MOD3))).trans h2.symm)
    exact congr (congrArg Column.mk hf) hw

def shiftCols (delta : Nat) : List Column → List Op → List Column
  | c :: cs, op :: os => shiftCol c op delta :: shiftCols delta cs os
  | _, _ => []

theorem shiftCols_append (delta : Nat) {cs1 cs2 : List Column} {os1 os2 : List Op}
    (h : cs1.length = os1.length) :
    shiftCols delta (cs1 ++ cs2) (os1 ++ os2) = shiftCols delta cs1 os1 ++ shiftCols delta cs2 os2 := by
  induction cs1 generalizing os1 with
  | nil =>
    cases os1 with
    | nil => rfl
    | cons => simp at h
  | cons c cs ih =>
    cases os1 with
    | nil => simp at h
    | cons o os =>
      simp only [List.cons_append, shiftCols]
      exact congrArg (shiftCol c o delta :: ·) (ih (by simp at h; omega))

def mkBank (baseA : Nat) (baseCols : List Column) (ops : List Op) (delta res : Nat) (deep : List Column) : Bank :=
  match baseCols, ops with
  | r0 :: cs, op0 :: os =>
    let a := (res + (baseA + sumOps (r0 :: cs) (op0 :: os)) * (2 ^ delta % MOD3)) % MOD3
    ⟨a, shiftCol r0 op0 delta, shiftCols delta cs os ++ deep⟩
  | _, _ => ⟨0, ⟨0, 0⟩, []⟩

def edgeBase (D : Nat) (baseCols : List Column) : Nat :=
  (lastCol baseCols).far + (if D == 0 then 1 else 0)

/-! #### `scanCols` DeepWf & Inert-Append Preservation -/

theorem scanCols_deepWf (D edge paid z acc : Nat) (cs : List Column)
    {r1 : Nat} {r2 : List Column}
    (hwf : DeepWf D cs) (he : scanCols (3 ^ D) edge paid z acc cs = some (r1, r2)) :
    DeepWf D r2 := by
  induction cs generalizing D edge paid z acc r1 r2 with
  | nil => cases he
  | cons c cs ih =>
    unfold scanCols at he
    split at he
    · cases he
    split at he
    · cases he
    simp only [strictNat_eq] at he
    have hm : 3 * 3 ^ D = 3 ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    split at he
    · cases he; exact ⟨hwf.1.grow, hwf.2⟩
    split at he
    · obtain ⟨⟨a, b⟩, hrec, hp⟩ := Option.map_eq_some_iff.mp he
      cases hp
      rw [hm] at hrec
      exact ⟨hwf.1.grow, ih (D + 1) _ _ _ _ hwf.2 hrec⟩
    split at he
    · obtain ⟨⟨a, b⟩, hrec, hp⟩ := Option.map_eq_some_iff.mp he
      cases hp
      rw [hm] at hrec
      exact ⟨hwf.1, ih (D + 1) _ _ _ _ hwf.2 hrec⟩
    cases he

theorem scanCols_preserves {D edge paid z acc r1 : Nat} {cs r2 : List Column}
    (hD : D ≤ 72) (hres : acc % 3 ^ D = 0) (hwf : DeepWf D cs)
    (he : scanCols (3 ^ D) edge paid z acc cs = some (r1, r2)) :
    r1 % 3 ^ D = 0 ∧ DeepWf D r2 := by
  have hq : Quiet (3 ^ D) ⟨acc, cs⟩ := ⟨hres, hwf.quiet hD⟩
  have hq' := scan_quiet (pow3_dvd_MOD3 hD) hq he
  exact ⟨hq'.1, scanCols_deepWf D edge paid z acc cs hwf he⟩

theorem scanCols_append (d edge paid z acc : Nat) (active inert : List Column)
    {r1 : Nat} {active' : List Column}
    (he : scanCols d edge paid z acc active = some (r1, active')) :
    scanCols d edge paid z acc (active ++ inert) = some (r1, active' ++ inert) := by
  induction active generalizing d edge paid z acc r1 active' with
  | nil => cases he
  | cons c cs ih =>
    rw [List.cons_append]
    unfold scanCols at he ⊢
    split at he
    · cases he
    next h1 =>
      rw [ite_eq_right h1]
      split at he
      · cases he
      next h2 =>
        rw [ite_eq_right h2]
        simp only [strictNat_eq] at he ⊢
        split at he
        next h3 =>
          rw [ite_eq_left h3]; cases he; rfl
        next h3 =>
          rw [ite_eq_right h3]
          split at he
          next h4 =>
            rw [ite_eq_left h4]
            obtain ⟨⟨a, b⟩, hrec, hp⟩ := Option.map_eq_some_iff.mp he
            cases hp
            rw [ih _ _ _ _ _ hrec]; rfl
          next h4 =>
            rw [ite_eq_right h4]
            split at he
            next h5 =>
              rw [ite_eq_left h5]
              obtain ⟨⟨a, b⟩, hrec, hp⟩ := Option.map_eq_some_iff.mp he
              cases hp
              rw [ih _ _ _ _ _ hrec]; rfl
            next h5 => cases he

/-! #### `ShiftOK` & Closure Theorems -/

def MonotoneE : List Op → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.e ≤ a.e ∧ MonotoneE (b :: rest)

def FixedMod (m : Nat) : List Column → List Op → Prop
  | [], [] => True
  | c :: cs, p :: ps => Cong m (p.f * c.w) c.w ∧ FixedMod m cs ps
  | _, _ => False

def ShiftOK (D : Nat) (baseCols : List Column) (pref : List Op) : Prop :=
  pref.length = D + 1 ∧
  (∀ p ∈ pref, p.wf) ∧
  Cong (3 ^ D) (sumOps baseCols pref) 0 ∧
  FixedMod (3 ^ D) baseCols pref ∧
  MonotoneE pref

def checkMonotoneE : List Op → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble b.e a.e && checkMonotoneE (b :: rest)

def checkFixedMod (m : Nat) : List Column → List Op → Bool
  | [], [] => true
  | c :: cs, p :: ps => Nat.beq (Nat.mod (Nat.mul p.f c.w) m) (Nat.mod c.w m) && checkFixedMod m cs ps
  | _, _ => false

def checkShiftOK (D : Nat) (baseCols : List Column) (pref : List Op) : Bool :=
  let m := Nat.pow 3 D
  Nat.beq pref.length (Nat.add D 1) &&
  pref.all Op.checkWf &&
  Nat.beq (Nat.mod (sumOps baseCols pref) m) 0 &&
  checkFixedMod m baseCols pref &&
  checkMonotoneE pref

theorem checkMonotoneE_sound {ps : List Op} (h : checkMonotoneE ps = true) : MonotoneE ps := by
  induction ps with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      unfold checkMonotoneE at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨(nat_ble_true _ _).mp h1, ih h2⟩

theorem checkFixedMod_sound {m : Nat} {cs : List Column} {ps : List Op}
    (h : checkFixedMod m cs ps = true) : FixedMod m cs ps := by
  induction cs generalizing ps with
  | nil =>
    cases ps with
    | nil => trivial
    | cons => cases h
  | cons c cs ih =>
    cases ps with
    | nil => cases h
    | cons p ps =>
      unfold checkFixedMod at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨(nat_beq_true _ _).mp h1, ih h2⟩

theorem all_checkWf_sound {ps : List Op} (h : ps.all Op.checkWf = true) : ∀ p ∈ ps, p.wf := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro p hp
    cases hp with
    | head => exact Op.checkWf_sound h.1
    | tail _ ht => exact ih h.2 p ht

theorem checkShiftOK_sound {D : Nat} {baseCols : List Column} {pref : List Op}
    (h : checkShiftOK D baseCols pref = true) : ShiftOK D baseCols pref := by
  unfold checkShiftOK at h
  dsimp only at h
  obtain ⟨h1234, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h1234
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  refine ⟨(nat_beq_true _ _).mp h1, all_checkWf_sound h2, ?_, checkFixedMod_sound h4, checkMonotoneE_sound h5⟩
  exact (nat_beq_true _ _).mp h3

theorem FixedMod.id (m : Nat) (cs : List Column) : FixedMod m cs (idOps cs.length) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, ih⟩
    change Cong m (1 * c.w) c.w
    rw [Nat.one_mul]; exact Cong.refl _

theorem MonotoneE.idOps (n : Nat) : MonotoneE (idOps n) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => trivial
    | succ k' => exact ⟨Nat.le_refl 0, ih⟩

theorem ShiftOK.id {D : Nat} {baseCols : List Column} (hbw : BaseWf D baseCols) :
    ShiftOK D baseCols (idOps (D + 1)) := by
  have hlen : baseCols.length = D + 1 := hbw.length
  refine ⟨idOps_length (D + 1), idOps_wf (D + 1), ?_, ?_, MonotoneE.idOps (D + 1)⟩
  · rw [← hlen, sumOps_idOps]; exact Cong.refl _
  · rw [← hlen]; exact FixedMod.id (3 ^ D) baseCols

theorem FixedMod.zipSeq {m : Nat} (hm : m ∣ MOD3) {cs : List Column} {p q : List Op}
    (hpwf : ∀ x ∈ p, x.wf) (hqwf : ∀ x ∈ q, x.wf)
    (hp : FixedMod m cs p) (hq : FixedMod m cs q) :
    FixedMod m cs (zipSeq p q) := by
  induction cs generalizing p q with
  | nil =>
    cases p with
    | nil =>
      cases q with
      | nil => trivial
      | cons => cases hq
    | cons => cases hp
  | cons c cs ih =>
    cases p with
    | nil => cases hp
    | cons a as =>
      cases q with
      | nil => cases hq
      | cons b bs =>
        have ha := hpwf a (.head _)
        have hb := hqwf b (.head _)
        refine ⟨?_, ih (fun u hu => hpwf u (.tail _ hu)) (fun u hu => hqwf u (.tail _ hu)) hp.2 hq.2⟩
        rw [Op.seq_f ha hb]
        have h1 : Cong m ((a.f * b.f) % MOD3 * c.w) (a.f * (b.f * c.w)) := by
          have := (Cong.reduce hm (a.f * b.f)).mul (Cong.refl c.w)
          exact this.trans (Cong.ofEq (Nat.mul_assoc a.f b.f c.w))
        exact h1.trans ((hq.1.times a.f).trans hp.1)

theorem MonotoneE.zipSeq {p q : List Op}
    (hpwf : ∀ x ∈ p, x.wf) (hqwf : ∀ x ∈ q, x.wf)
    (hp : MonotoneE p) (hq : MonotoneE q) :
    MonotoneE (zipSeq p q) := by
  induction p generalizing q with
  | nil => trivial
  | cons a as ih =>
    cases q with
    | nil => trivial
    | cons b bs =>
      cases as with
      | nil => trivial
      | cons a2 as2 =>
        cases bs with
        | nil => trivial
        | cons b2 bs2 =>
          have ha1 := hpwf a (.head _)
          have ha2 := hpwf a2 (.tail _ (.head _))
          have hb1 := hqwf b (.head _)
          have hb2 := hqwf b2 (.tail _ (.head _))
          refine ⟨?_, ih (fun u hu => hpwf u (.tail _ hu)) (fun u hu => hqwf u (.tail _ hu)) hp.2 hq.2⟩
          rw [Op.seq_e ha2 hb2, Op.seq_e ha1 hb1]
          exact Nat.add_le_add hp.1 hq.1

theorem sumOps_zipSeq {m : Nat} (hm : m ∣ MOD3) {cs : List Column} {p q : List Op}
    (hpwf : ∀ x ∈ p, x.wf) (hqwf : ∀ x ∈ q, x.wf)
    (hp : FixedMod m cs p) (hlen : p.length = q.length) :
    Cong m (sumOps cs (zipSeq p q)) (sumOps cs p + sumOps cs q) := by
  induction cs generalizing p q with
  | nil => exact Cong.refl 0
  | cons c cs ih =>
    cases p with
    | nil => cases hp
    | cons a as =>
      cases q with
      | nil => simp at hlen
      | cons b bs =>
        have ha := hpwf a (.head _)
        have hb := hqwf b (.head _)
        simp only [zipSeq, sumOps]
        rw [Op.seq_c ha hb]
        have hhead : Cong m (((a.c + a.f * b.c) % MOD3) * c.w) (a.c * c.w + b.c * c.w) := by
          have h1 : Cong m (((a.c + a.f * b.c) % MOD3) * c.w) ((a.c + a.f * b.c) * c.w) :=
            (Cong.reduce hm _).mul (Cong.refl c.w)
          have h2 : (a.c + a.f * b.c) * c.w = a.c * c.w + b.c * (a.f * c.w) := by grind only
          exact h1.trans ((Cong.ofEq h2).trans ((Cong.refl _).add (hp.1.times b.c)))
        have htail := ih (fun u hu => hpwf u (.tail _ hu)) (fun u hu => hqwf u (.tail _ hu)) hp.2 (by simp at hlen; omega)
        exact (hhead.add htail).trans (Cong.ofEq (by grind only))

theorem ShiftOK.seq {D : Nat} {baseCols : List Column} {p q : List Op}
    (hD : D ≤ 72) (hp : ShiftOK D baseCols p) (hq : ShiftOK D baseCols q) :
    ShiftOK D baseCols (zipSeq p q) := by
  rcases hp with ⟨hpl, hpwf, hpsum, hpfm, hpmo⟩
  rcases hq with ⟨hql, hqwf, hqsum, hqfm, hqmo⟩
  have hlen : p.length = q.length := hpl.trans hql.symm
  refine ⟨by rw [zipSeq_length p q hlen, hpl], zipSeq_wf hpwf hqwf, ?_, ?_, MonotoneE.zipSeq hpwf hqwf hpmo hqmo⟩
  · have hsum := sumOps_zipSeq (pow3_dvd_MOD3 hD) hpwf hqwf hpfm hlen
    exact hsum.trans (hpsum.add hqsum)
  · exact FixedMod.zipSeq (pow3_dvd_MOD3 hD) hpwf hqwf hpfm hqfm

theorem ShiftOK.rep {D : Nat} {baseCols : List Column} {p : List Op}
    (hD : D ≤ 72) (hbw : BaseWf D baseCols) (hp : ShiftOK D baseCols p) (n : Nat) :
    ShiftOK D baseCols (zipRep n p) := by
  induction n with
  | zero =>
    have h0 : zipRep 0 p = idOps (D + 1) := by
      have hl : p.length = D + 1 := hp.1
      clear hp hbw hD
      induction p generalizing D with
      | nil => simp at hl
      | cons x xs ih =>
        cases D with
        | zero =>
          cases xs with
          | nil => rfl
          | cons => simp at hl
        | succ d =>
          simp only [zipRep, Op.rep, idOps]
          exact congrArg (Op.id :: ·) (ih (by simp at hl; omega))
    rw [h0]; exact ShiftOK.id hbw
  | succ k ih =>
    have hsucc : zipRep (k + 1) p = zipSeq p (zipRep k p) := by
      clear hp ih hbw hD
      induction p with
      | nil => rfl
      | cons x xs ih => simp only [zipRep, Op.rep, zipSeq, ih]
    rw [hsucc]; exact hp.seq hD ih

theorem list_snoc_of_len {α : Type} (xs : List α) (n : Nat) (h : xs.length = n + 1) :
    ∃ ys y, xs = ys ++ [y] ∧ ys.length = n := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil =>
      have : n = 0 := by simp at h; omega
      subst this; exact ⟨[], a, rfl, rfl⟩
    | cons b bs =>
      cases n with
      | zero => simp at h
      | succ n' =>
        obtain ⟨ys, y, heq, hlen⟩ := ih n' (by simp only [List.length_cons] at h ⊢; omega)
        exact ⟨a :: ys, y, by simp [heq], by simp [hlen]⟩

theorem MonotoneE.append_one {ps : List Op} {p : Op} (hne : ps ≠ [])
    (h : MonotoneE (ps ++ [p])) : MonotoneE ps ∧ p.e ≤ (lastOp ps).e := by
  induction ps with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨trivial, h.1⟩
    | cons b bs =>
      have ⟨hm, hle⟩ := ih (by simp) h.2
      exact ⟨⟨h.1, hm⟩, hle⟩

theorem FixedMod.append_one {m : Nat} {cs : List Column} {c : Column} {ps : List Op} {p : Op}
    (hlen : cs.length = ps.length) (h : FixedMod m (cs ++ [c]) (ps ++ [p])) :
    FixedMod m cs ps ∧ Cong m (p.f * c.w) c.w := by
  induction cs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨trivial, h.1⟩
    | cons => simp at hlen
  | cons x xs ih =>
    cases ps with
    | nil => simp at hlen
    | cons y ys =>
      have ⟨hfm, hc⟩ := ih (by simp at hlen; omega) h.2
      exact ⟨⟨h.1, hfm⟩, hc⟩

theorem FixedMod.weaken {m n : Nat} (hdvd : n ∣ m) {cs : List Column} {ps : List Op}
    (h : FixedMod m cs ps) : FixedMod n cs ps := by
  induction cs generalizing ps with
  | nil =>
    cases ps with
    | nil => trivial
    | cons => cases h
  | cons c cs ih =>
    cases ps with
    | nil => cases h
    | cons p ps => exact ⟨h.1.weaken hdvd, ih h.2⟩

theorem ShiftOK.restrict {D : Nat} {baseCols : List Column} {cD : Column} {pref : List Op} {pD : Op}
    (hD : D + 1 ≤ 72) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (hlen : pref.length = D + 1)
    (h : ShiftOK (D + 1) (baseCols ++ [cD]) (pref ++ [pD])) :
    ShiftOK D baseCols pref ∧
    pD.wf ∧
    pD.e ≤ (lastOp pref).e ∧
    Cong (3 ^ (D + 1)) (pD.f * cD.w) cD.w ∧
    Cong (3 ^ (D + 1)) (sumOps baseCols pref + pD.c * cD.w) 0 ∧
    FixedMod (3 ^ (D + 1)) baseCols pref := by
  rcases h with ⟨_, hwf, hsum, hfm, hmo⟩
  have hne : pref ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  have hcb_len : baseCols.length = pref.length := hbw.length.trans hlen.symm
  have hpD_wf : pD.wf := hwf pD (List.mem_append_right pref (.head _))
  have hpref_wf : ∀ q ∈ pref, q.wf := fun q hq => hwf q (List.mem_append_left [pD] hq)
  have ⟨hfm_pref, hfm_pD⟩ := FixedMod.append_one hcb_len hfm
  have ⟨hmo_pref, hle_pD⟩ := MonotoneE.append_one hne hmo
  have hsum' : Cong (3 ^ (D + 1)) (sumOps baseCols pref + pD.c * cD.w) 0 := by
    rw [sumOps_append hcb_len] at hsum
    simpa only [sumOps, Nat.add_zero] using hsum
  have hdvd : 3 ^ D ∣ 3 ^ (D + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ D)
  have hsum_D : Cong (3 ^ D) (sumOps baseCols pref) 0 := by
    have h1 := hsum'.weaken hdvd
    have hc_dvd : 3 ^ D ∣ pD.c * cD.w :=
      Nat.dvd_mul_left_of_dvd (hcD.dvd (pow3_dvd_MOD3 (by omega))) pD.c
    have h2 : Cong (3 ^ D) (pD.c * cD.w) 0 := Nat.mod_eq_zero_of_dvd hc_dvd
    have h3 : Cong (3 ^ D) (sumOps baseCols pref + pD.c * cD.w) (sumOps baseCols pref + 0) :=
      (Cong.refl _).add h2
    rw [Nat.add_zero] at h3
    exact h3.symm.trans h1
  exact ⟨⟨hlen, hpref_wf, hsum_D, hfm_pref.weaken hdvd, hmo_pref⟩,
         hpD_wf, hle_pD, hfm_pD, hsum', hfm_pref⟩

/-! ### Section 3: `SHit`, `scanHitsSpec`, `buildSpec`, and `TraceOK` -/

structure SHit where
  edge : Nat
  bor : Nat
  taps : List Nat

def shiftTap (op : Op) (t : Nat) : Nat :=
  (op.c + op.f * t) % MODLO

theorem shiftTap_id (t : Nat) : shiftTap Op.id t = t % MODLO := by
  unfold shiftTap Op.id Op.c Op.f
  rw [Nat.one_mul, Nat.zero_add]

theorem shiftTap_seq {p a : Op} (hp : p.wf) (ha : a.wf) (t : Nat) :
    shiftTap (p.seq a) t = shiftTap p (shiftTap a t) := by
  unfold shiftTap
  rw [Op.seq_c hp ha, Op.seq_f hp ha]
  apply Cong.eq _ (Nat.mod_lt _ MODLO_pos) (Nat.mod_lt _ MODLO_pos)
  have h1 : Cong MODLO (((p.c + p.f * a.c) % MOD3) + ((p.f * a.f) % MOD3) * t)
      (p.c + p.f * (a.c + a.f * t)) := by
    have ha1 := Cong.reduce MODLO_dvd_MOD3 (p.c + p.f * a.c)
    have ha2 := (Cong.reduce MODLO_dvd_MOD3 (p.f * a.f)).mul (Cong.refl t)
    exact (ha1.add ha2).trans (Cong.ofEq (by grind only))
  have h2 : Cong MODLO (p.c + p.f * ((a.c + a.f * t) % MODLO)) (p.c + p.f * (a.c + a.f * t)) :=
    (Cong.refl p.c).add ((Cong.reduce (Nat.dvd_refl MODLO) _).times p.f)
  exact ((Cong.reduce (Nat.dvd_refl MODLO) _).trans h1).trans (h2.symm.trans (Cong.reduce (Nat.dvd_refl MODLO) _).symm)

def dotAff : List Column → List Op → List Nat → Nat
  | c :: cs, op :: os, t :: ts => shiftTap op t * c.w + dotAff cs os ts
  | _, _, _ => 0

theorem dotAff_append {cs1 cs2 : List Column} {os1 os2 : List Op} {ts1 ts2 : List Nat}
    (h1 : cs1.length = os1.length) (h2 : os1.length = ts1.length) :
    dotAff (cs1 ++ cs2) (os1 ++ os2) (ts1 ++ ts2) = dotAff cs1 os1 ts1 + dotAff cs2 os2 ts2 := by
  induction cs1 generalizing os1 ts1 with
  | nil =>
    cases os1 with
    | nil =>
      cases ts1 with
      | nil => simp [dotAff]
      | cons => simp at h2
    | cons => simp at h1
  | cons c cs ih =>
    cases os1 with
    | nil => simp at h1
    | cons o os =>
      cases ts1 with
      | nil => simp at h2
      | cons t ts =>
        simp only [List.cons_append, dotAff]
        rw [ih (by simp at h1; omega) (by simp at h2; omega), Nat.add_assoc]

theorem dotAff_zipSeq_equiv {m : Nat} (hm : m ∣ MODLO)
    {cs : List Column} {pref aff : List Op} {ts : List Nat}
    (hpwf : ∀ x ∈ pref, x.wf) (hawf : ∀ x ∈ aff, x.wf)
    (hfm : FixedMod m cs pref) (h1 : cs.length = aff.length) (h2 : aff.length = ts.length) :
    Cong m (dotAff cs (zipSeq pref aff) ts) (sumOps cs pref + dotAff cs aff ts) := by
  induction cs generalizing pref aff ts with
  | nil =>
    cases pref with
    | nil => exact Cong.refl 0
    | cons => cases hfm
  | cons c cs ih =>
    cases pref with
    | nil => cases hfm
    | cons p ps =>
      cases aff with
      | nil => simp at h1
      | cons a as =>
        cases ts with
        | nil => simp at h2
        | cons t ts =>
          have hp := hpwf p (.head _)
          have ha := hawf a (.head _)
          simp only [zipSeq, dotAff, sumOps]
          rw [shiftTap_seq hp ha]
          have hhead : Cong m (shiftTap p (shiftTap a t) * c.w) (p.c * c.w + shiftTap a t * c.w) := by
            unfold shiftTap
            have hr := (Cong.reduce hm (p.c + p.f * ((a.c + a.f * t) % MODLO))).mul (Cong.refl c.w)
            have heq : (p.c + p.f * ((a.c + a.f * t) % MODLO)) * c.w =
                       p.c * c.w + ((a.c + a.f * t) % MODLO) * (p.f * c.w) := by generalize ((a.c + a.f * t) % MODLO) = u; grind only
            exact hr.trans ((Cong.ofEq heq).trans ((Cong.refl _).add (hfm.1.times _)))
          have htail := ih (fun u hu => hpwf u (.tail _ hu)) (fun u hu => hawf u (.tail _ hu))
            hfm.2 (by simp at h1; omega) (by simp at h2; omega)
          exact (hhead.add htail).trans (Cong.ofEq (by grind only))

def materializeTaps : List Op → List Nat → List Nat
  | o :: os, t :: ts => shiftTap o t :: materializeTaps os ts
  | _, _ => []

def materializeHit (aff : List Op) (h : SHit) : SHit :=
  ⟨h.edge + (lastOp aff).e, h.bor, materializeTaps aff h.taps⟩

theorem dotAff_materialize {cs : List Column} {pref aff : List Op} {ts : List Nat}
    (hpwf : ∀ x ∈ pref, x.wf) (hawf : ∀ x ∈ aff, x.wf) :
    dotAff cs pref (materializeTaps aff ts) = dotAff cs (zipSeq pref aff) ts := by
  induction cs generalizing pref aff ts with
  | nil => rfl
  | cons c cs ih =>
    cases pref with
    | nil => rfl
    | cons p ps =>
      cases aff with
      | nil => rfl
      | cons a as =>
        cases ts with
        | nil => rfl
        | cons t ts =>
          simp only [materializeTaps, dotAff, zipSeq]
          rw [shiftTap_seq (hpwf p (.head _)) (hawf a (.head _))]
          rw [ih (fun u hu => hpwf u (.tail _ hu)) (fun u hu => hawf u (.tail _ hu))]

def sourceZSpec (baseA : Nat) (baseCols : List Column) (aff : List Op) (delta res : Nat) (h : SHit) : Nat :=
  (res + (baseA + dotAff baseCols aff h.taps) * (2 ^ delta % MOD3)) % MOD3

def scanOneSpec (D baseA : Nat) (baseCols : List Column) (aff : List Op)
    (delta res : Nat) (deep : List Column) (h : SHit) : Option (Nat × List Column) :=
  scanCols (3 ^ D) (edgeBase D baseCols + (lastOp aff).e + delta + h.edge) h.bor
    (sourceZSpec baseA baseCols aff delta res h) res deep

def scanHitsSpec (D baseA : Nat) (baseCols : List Column) (aff : List Op)
    (delta res : Nat) (deep : List Column) : List SHit → Option (Nat × List Column)
  | [] => some (res, deep)
  | h :: hs =>
    (scanOneSpec D baseA baseCols aff delta res deep h).bind fun r =>
      scanHitsSpec D baseA baseCols aff delta r.1 r.2 hs

theorem scanHitsSpec_append {D baseA : Nat} {baseCols : List Column} {aff : List Op}
    {delta res res1 res2 : Nat} {deep deep1 deep2 : List Column} {hs1 hs2 : List SHit}
    (h1 : scanHitsSpec D baseA baseCols aff delta res deep hs1 = some (res1, deep1))
    (h2 : scanHitsSpec D baseA baseCols aff delta res1 deep1 hs2 = some (res2, deep2)) :
    scanHitsSpec D baseA baseCols aff delta res deep (hs1 ++ hs2) = some (res2, deep2) := by
  induction hs1 generalizing res deep with
  | nil => cases h1; exact h2
  | cons h hs ih =>
    simp only [List.cons_append, scanHitsSpec] at h1 ⊢
    obtain ⟨⟨r, d⟩, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h1
    rw [hstep]
    exact ih hrest

theorem scanHitsSpec_split {D baseA : Nat} {baseCols : List Column} {aff : List Op}
    {delta res res2 : Nat} {deep deep2 : List Column} {hs1 hs2 : List SHit}
    (h : scanHitsSpec D baseA baseCols aff delta res deep (hs1 ++ hs2) = some (res2, deep2)) :
    ∃ res1 deep1,
      scanHitsSpec D baseA baseCols aff delta res deep hs1 = some (res1, deep1) ∧
      scanHitsSpec D baseA baseCols aff delta res1 deep1 hs2 = some (res2, deep2) := by
  induction hs1 generalizing res deep with
  | nil => exact ⟨res, deep, rfl, h⟩
  | cons x xs ih =>
    simp only [List.cons_append, scanHitsSpec] at h
    obtain ⟨⟨r, d⟩, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r1, d1, h1, h2⟩ := ih hrest
    exact ⟨r1, d1, by simp only [scanHitsSpec, hstep]; exact h1, h2⟩

theorem scanHitsSpec_preserves {D baseA : Nat} {baseCols : List Column} {aff : List Op}
    {delta res res' : Nat} {deep deep' : List Column} {hs : List SHit}
    (hD : D ≤ 72) (hres : res % 3 ^ D = 0) (hwf : DeepWf D deep)
    (he : scanHitsSpec D baseA baseCols aff delta res deep hs = some (res', deep')) :
    res' % 3 ^ D = 0 ∧ DeepWf D deep' := by
  induction hs generalizing res deep with
  | nil => cases he; exact ⟨hres, hwf⟩
  | cons h hs ih =>
    simp only [scanHitsSpec] at he
    obtain ⟨⟨r, d⟩, hstep, hrest⟩ := Option.bind_eq_some_iff.mp he
    have ⟨hr, hd⟩ := scanCols_preserves hD hres hwf hstep
    exact ih hr hd hrest

theorem scanHitsSpec_append_inert {D baseA : Nat} {baseCols : List Column} {aff : List Op}
    {delta res res' : Nat} {active active' inert : List Column} {hs : List SHit}
    (he : scanHitsSpec D baseA baseCols aff delta res active hs = some (res', active')) :
    scanHitsSpec D baseA baseCols aff delta res (active ++ inert) hs = some (res', active' ++ inert) := by
  induction hs generalizing res active with
  | nil => cases he; rfl
  | cons h hs ih =>
    simp only [scanHitsSpec] at he ⊢
    obtain ⟨⟨r, d⟩, hstep, hrest⟩ := Option.bind_eq_some_iff.mp he
    have hstep' := scanCols_append _ _ _ _ _ active inert hstep
    rw [scanOneSpec] at hstep ⊢
    rw [hstep']
    exact ih hrest

def buildSpec (D baseA : Nat) (baseCols : List Column) (cD : Column)
    (aff : List Op) (m : Op) : List SHit → Option (Op × List SHit)
  | [] => some (m, [])
  | h :: hs =>
    if h.bor ≤ 1 ∧ h.taps.length = D + 1 then
      if edgeBase D baseCols + (lastOp aff).e + h.edge < cD.far + m.e + 2 then none
      else
        let a := baseA + dotAff baseCols aff h.taps + m.c * cD.w
        if a % 3 ^ D != 0 then none
        else
          let y := ((a / 3 ^ D) * par (cD.far + m.e)) % 3
          let m' := m.pass y
          if y == 1 then buildSpec D baseA baseCols cD aff m' hs
          else
            let tD := (TWO_MOD3C + m.c - y * m.f) % MODLO
            let h' : SHit := ⟨m.e, y / 2, h.taps ++ [tD]⟩
            (buildSpec D baseA baseCols cD aff m' hs).map fun r => (r.1, h' :: r.2)
    else none

/-- Core invariant `TraceOK`: universally quantified over `pref` (`ShiftOK`) and `delta`. -/
def TraceOK (D : Nat) (baseA : Nat) (baseCols : List Column)
    (aff ops_in ops_out : List Op) (len : Nat) (hs : List SHit) : Prop :=
  ∀ (pref : List Op) (delta res res' : Nat) (deep deep' : List Column),
    ShiftOK D baseCols pref →
    DeepWf D deep →
    res % 3 ^ D = 0 →
    scanHitsSpec D baseA baseCols (zipSeq pref aff) delta res deep hs = some (res', deep') →
    ScalarSteps len
      (mkBank baseA baseCols (zipSeq pref ops_in) delta res deep)
      (mkBank baseA baseCols (zipSeq pref ops_out) delta res' deep')

theorem TraceOK.nil (D baseA : Nat) (baseCols : List Column) (aff ops : List Op) :
    TraceOK D baseA baseCols aff ops ops 0 [] := by
  intro pref delta res res' deep deep' _ _ _ hscan
  cases hscan
  exact .refl _

theorem TraceOK.reops {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out ops_in' ops_out' : List Op} {len : Nat} {hs : List SHit}
    (h : TraceOK D baseA baseCols aff ops_in ops_out len hs)
    (h1 : ops_in = ops_in') (h2 : ops_out = ops_out') :
    TraceOK D baseA baseCols aff ops_in' ops_out' len hs := h1 ▸ h2 ▸ h

theorem TraceOK.reaff {D baseA : Nat} {baseCols : List Column}
    {aff aff' ops_in ops_out : List Op} {len : Nat} {hs : List SHit}
    (h : TraceOK D baseA baseCols aff ops_in ops_out len hs) (ha : aff = aff') :
    TraceOK D baseA baseCols aff' ops_in ops_out len hs := ha ▸ h

theorem TraceOK.step0 (baseA : Nat) (r0 : Column) (op : Op) (hop : op.wf) :
    TraceOK 0 baseA [r0] [Op.id] [op] [op.seq Op.root] 1 [⟨op.e, 0, [op.c % MODLO]⟩] := by
  intro pref delta res res' deep deep' hsh _ _ hscan
  rcases hsh with ⟨hlen, hpwf, _, _, _⟩
  cases pref with
  | nil => simp at hlen
  | cons p0 rest =>
    cases rest with
    | cons => simp at hlen
    | nil =>
      have hp0 : p0.wf := hpwf p0 (.head _)
      simp only [scanHitsSpec, scanOneSpec, zipSeq, Op.seq_id_right hp0] at hscan
      obtain ⟨⟨r1, d1⟩, hstep, hnil⟩ := Option.bind_eq_some_iff.mp hscan
      cases hnil
      have hedge : edgeBase 0 [r0] + (lastOp [p0]).e + delta + op.e =
          (shiftCol r0 (p0.seq op) delta).far + 1 := by
        unfold edgeBase lastCol lastOp shiftCol
        rw [Op.seq_e hp0 hop]; simp; omega
      have hz : Cong T (sourceZSpec baseA [r0] [p0] delta res ⟨op.e, 0, [op.c % MODLO]⟩)
          (mkBank baseA [r0] [p0.seq op] delta res deep).a := by
        have hT : T = MODLO := MODLO_eq.symm
        rw [hT]
        unfold sourceZSpec mkBank dotAff sumOps shiftTap
        dsimp only
        rw [Op.seq_c hp0 hop]
        have h1 : Cong MODLO ((p0.c + p0.f * (op.c % MODLO)) % MODLO) ((p0.c + p0.f * op.c) % MOD3) := by
          have ha : Cong MODLO ((p0.c + p0.f * (op.c % MODLO)) % MODLO) (p0.c + p0.f * op.c) :=
            (Cong.reduce (Nat.dvd_refl MODLO) _).trans ((Cong.refl _).add ((Cong.reduce (Nat.dvd_refl MODLO) op.c).times p0.f))
          exact ha.trans (Cong.reduce MODLO_dvd_MOD3 _).symm
        have h2 := ((Cong.refl baseA).add (h1.mul (Cong.refl r0.w))).mul (Cong.refl (2 ^ delta % MOD3))
        exact (Cong.reduce MODLO_dvd_MOD3 _).trans (((Cong.refl res).add h2).trans (Cong.reduce MODLO_dvd_MOD3 _).symm)
      let addA := (baseA + (p0.seq (op.seq Op.root)).c * r0.w) * (2 ^ delta % MOD3)
      have htrans := scan_translate ⟨0, rfl⟩ hz hstep addA
      have hacc : ((mkBank baseA [r0] [p0.seq op] delta res deep).a +
          8 * (mkBank baseA [r0] [p0.seq op] delta res deep).root.w) % MOD3 =
          (res + addA) % MOD3 := by
        unfold mkBank sumOps shiftCol
        simp only [addA]
        rw [← Op.seq_assoc hp0 hop Op.wf_root]
        have hpo := Op.wf_seq hp0 hop
        rw [Op.seq_c hpo Op.wf_root]
        change ((res + (baseA + (p0.seq op).c * r0.w) * (2 ^ delta % MOD3)) % MOD3 +
                8 * ((r0.w * (p0.seq op).f * (2 ^ delta % MOD3)) % MOD3)) % MOD3 =
               (res + (baseA + ((p0.seq op).c + (p0.seq op).f * 8) % MOD3 * r0.w) * (2 ^ delta % MOD3)) % MOD3
        apply Cong.eq _ (Nat.mod_lt _ MOD3_pos) (Nat.mod_lt _ MOD3_pos)
        have hl : Cong MOD3 ((res + (baseA + (p0.seq op).c * r0.w) * (2 ^ delta % MOD3)) % MOD3 +
            8 * ((r0.w * (p0.seq op).f * (2 ^ delta % MOD3)) % MOD3))
            (res + (baseA + ((p0.seq op).c + (p0.seq op).f * 8) * r0.w) * (2 ^ delta % MOD3)) := by
          have ha := Cong.reduce (Nat.dvd_refl MOD3) (res + (baseA + (p0.seq op).c * r0.w) * (2 ^ delta % MOD3))
          have hb := (Cong.reduce (Nat.dvd_refl MOD3) (r0.w * (p0.seq op).f * (2 ^ delta % MOD3))).times 8
          exact (ha.add hb).trans (Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only))
        have hr : Cong MOD3 (res + (baseA + ((p0.seq op).c + (p0.seq op).f * 8) % MOD3 * r0.w) * (2 ^ delta % MOD3))
            (res + (baseA + ((p0.seq op).c + (p0.seq op).f * 8) * r0.w) * (2 ^ delta % MOD3)) :=
          (Cong.refl res).add (((Cong.refl baseA).add ((Cong.reduce (Nat.dvd_refl MOD3) _).mul (Cong.refl r0.w))).mul (Cong.refl _))
        exact ((Cong.reduce (Nat.dvd_refl MOD3) _).trans hl).trans (hr.symm.trans (Cong.reduce (Nat.dvd_refl MOD3) _).symm)
      have hsc : scalarStep (mkBank baseA [r0] [p0.seq op] delta res deep) =
          some (mkBank baseA [r0] [p0.seq (op.seq Op.root)] delta r1 d1) := by
        unfold scalarStep
        simp only [strictNat_eq]
        rw [hacc]
        change (scanCols 1 ((shiftCol r0 (p0.seq op) delta).far + 1) 0
          (mkBank baseA [r0] [p0.seq op] delta res deep).a ((res + addA) % MOD3) deep).map _ = _
        rw [← hedge]
        have h1 : (3 ^ 0 : Nat) = 1 := rfl
        rw [h1] at htrans
        rw [htrans]
        simp only [Option.map_some]
        unfold mkBank sumOps shiftCols
        simp only [List.nil_append, addA, sumOps, Nat.add_zero]
        rw [← Op.seq_assoc hp0 hop Op.wf_root, shiftCol_root (Op.wf_seq hp0 hop) delta]
      exact .step hsc (.refl _)

theorem TraceOK.trans {D baseA : Nat} {baseCols : List Column}
    {aff ops0 ops1 ops2 : List Op} {len1 len2 : Nat} {hs1 hs2 : List SHit}
    (hD : D ≤ 72)
    (h1 : TraceOK D baseA baseCols aff ops0 ops1 len1 hs1)
    (h2 : TraceOK D baseA baseCols aff ops1 ops2 len2 hs2) :
    TraceOK D baseA baseCols aff ops0 ops2 (len1 + len2) (hs1 ++ hs2) := by
  intro pref delta res res' deep deep' hsh hwf hres hscan
  obtain ⟨r1, d1, hs1_ok, hs2_ok⟩ := scanHitsSpec_split hscan
  have ⟨hr1, hd1⟩ := scanHitsSpec_preserves hD hres hwf hs1_ok
  exact (h1 pref delta res r1 deep d1 hsh hwf hres hs1_ok).trans
        (h2 pref delta r1 res' d1 deep' hsh hd1 hr1 hs2_ok)

theorem TraceOK.shift {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out sh : List Op} {len : Nat} {hs : List SHit}
    (hD : D ≤ 72)
    (haff : ∀ p ∈ aff, p.wf) (hin : ∀ p ∈ ops_in, p.wf) (hout : ∀ p ∈ ops_out, p.wf)
    (h : TraceOK D baseA baseCols aff ops_in ops_out len hs)
    (hsh : ShiftOK D baseCols sh) :
    TraceOK D baseA baseCols (zipSeq sh aff) (zipSeq sh ops_in) (zipSeq sh ops_out) len hs := by
  intro pref delta res res' deep deep' hpref hwf hres hscan
  have hsh_wf := hsh.2.1
  have hpref_wf := hpref.2.1
  rw [← zipSeq_assoc hpref_wf hsh_wf haff] at hscan
  rw [← zipSeq_assoc hpref_wf hsh_wf hin, ← zipSeq_assoc hpref_wf hsh_wf hout]
  exact h (zipSeq pref sh) delta res res' deep deep' (hpref.seq hD hsh) hwf hres hscan

theorem TraceOK.materialize {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out : List Op} {len : Nat} {hs : List SHit}
    (haff_len : aff.length = D + 1) (haff_wf : ∀ p ∈ aff, p.wf)
    (h : TraceOK D baseA baseCols aff ops_in ops_out len hs) :
    TraceOK D baseA baseCols (idOps (D + 1)) ops_in ops_out len (hs.map (materializeHit aff)) := by
  intro pref delta res res' deep deep' hpref hwf hres hscan
  have hpref_len : pref.length = D + 1 := hpref.1
  have hpref_wf := hpref.2.1
  have hpref_ne : pref ≠ [] := by intro e; rw [e] at hpref_len; simp at hpref_len
  have hscan_eq : scanHitsSpec D baseA baseCols (zipSeq pref (idOps (D + 1))) delta res deep (hs.map (materializeHit aff)) =
      scanHitsSpec D baseA baseCols (zipSeq pref aff) delta res deep hs := by
    rw [← hpref_len, zipSeq_id_right hpref_wf]
    clear h hwf hres hscan
    induction hs generalizing res deep with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, scanHitsSpec]
      have hone : scanOneSpec D baseA baseCols pref delta res deep (materializeHit aff x) =
          scanOneSpec D baseA baseCols (zipSeq pref aff) delta res deep x := by
        unfold scanOneSpec materializeHit sourceZSpec
        have hlen_pa : pref.length = aff.length := hpref_len.trans haff_len.symm
        rw [lastOp_zipSeq hlen_pa hpref_ne,
            Op.seq_e (hpref_wf _ (lastOp_mem hpref_ne)) (haff_wf _ (lastOp_mem (by intro e; rw [e] at haff_len; simp at haff_len)))]
        rw [dotAff_materialize hpref_wf haff_wf]
        have he : edgeBase D baseCols + (lastOp pref).e + delta + (x.edge + (lastOp aff).e) =
            edgeBase D baseCols + ((lastOp pref).e + (lastOp aff).e) + delta + x.edge := by omega
        rw [he]
      rw [hone]
      cases scanOneSpec D baseA baseCols (zipSeq pref aff) delta res deep x with
      | none => rfl
      | some r => exact ih r.1 r.2
  rw [hscan_eq] at hscan
  exact h pref delta res res' deep deep' hpref hwf hres hscan

/-! #### Core `build_lowers_scan` & `TraceOK.lift` -/

theorem parity_even_of_fixed {D : Nat} {cD : Column} {pD : Op}
    (hD : D + 1 ≤ 72) (hcD : ColWf (3 ^ D) cD) (hpD : pD.wf)
    (hfix : Cong (3 ^ (D + 1)) (pD.f * cD.w) cD.w) :
    par (cD.far + pD.e) = par cD.far := by
  have hm3 : 3 ^ (D + 1) = 3 * 3 ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hm3] at hfix
  have hc1 : ColWf (3 ^ D) (shiftCol cD pD 0) := hcD.shift hpD 0
  have hshw : (shiftCol cD pD 0).w = (pD.f * cD.w) % MOD3 := by
    unfold shiftCol
    have h1 : 2 ^ 0 % MOD3 = 1 := by rw [← MOD3C_eq]; decide +kernel
    rw [h1, Nat.mul_one, Nat.mul_comm]
  have hshf : (shiftCol cD pD 0).far = cD.far + pD.e := by unfold shiftCol; simp
  have hp1 := hc1.phase hD
  have hp2 := hcD.phase hD
  rw [hshw, hshf] at hp1
  have hdvd : 3 * 3 ^ D ∣ MOD3 := by rw [← hm3]; exact pow3_dvd_MOD3 hD
  have hcong : Cong (3 * 3 ^ D) (3 ^ D * par (cD.far + pD.e)) (3 ^ D * par cD.far) :=
    hp1.symm.trans ((Cong.reduce hdvd _).trans (hfix.trans hp2))
  rw [Nat.mul_comm 3 (3 ^ D)] at hcong
  have h3 : Cong 3 (par (cD.far + pD.e)) (par cD.far) := hcong.factor (Nat.pow_pos (by decide))
  unfold par at h3 ⊢
  have hlt1 : 1 + (cD.far + pD.e) % 2 < 3 := by omega
  have hlt2 : 1 + cD.far % 2 < 3 := by omega
  exact Cong.eq h3 hlt1 hlt2

theorem par_add_shift (a b c : Nat) (h : par (a + b) = par a) :
    par (a + b + c) = par (a + c) := by
  unfold par at h ⊢
  omega

theorem mkBank_append_col {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {ops : List Op} {opD : Op} {delta res : Nat} {deep : List Column}
    (hbw : BaseWf D baseCols) (hlen : ops.length = D + 1) :
    mkBank baseA (baseCols ++ [cD]) (ops ++ [opD]) delta res deep =
    mkBank baseA baseCols ops delta ((res + opD.c * cD.w * (2 ^ delta % MOD3)) % MOD3) (shiftCol cD opD delta :: deep) := by
  cases baseCols with
  | nil => cases hbw
  | cons r0 cs =>
    cases ops with
    | nil => simp at hlen
    | cons op0 os =>
      have hcs : cs.length = os.length := by
        have h1 := hbw.1
        simp only [List.length_cons] at hlen
        omega
      simp only [List.cons_append, mkBank]
      have hcols : shiftCols delta (cs ++ [cD]) (os ++ [opD]) ++ deep =
          shiftCols delta cs os ++ (shiftCol cD opD delta :: deep) := by
        rw [shiftCols_append delta hcs, shiftCols, List.append_assoc]; rfl
      have ha : (res + (baseA + sumOps (r0 :: (cs ++ [cD])) (op0 :: (os ++ [opD]))) * (2 ^ delta % MOD3)) % MOD3 =
                ((res + opD.c * cD.w * (2 ^ delta % MOD3)) % MOD3 +
                 (baseA + sumOps (r0 :: cs) (op0 :: os)) * (2 ^ delta % MOD3)) % MOD3 := by
        have hs : sumOps (r0 :: (cs ++ [cD])) (op0 :: (os ++ [opD])) =
            sumOps (r0 :: cs) (op0 :: os) + opD.c * cD.w := by
          have := sumOps_append (cs1 := r0 :: cs) (cs2 := [cD]) (os1 := op0 :: os) (os2 := [opD]) (by simp [hcs])
          simpa only [List.cons_append, sumOps, Nat.add_zero] using this
        rw [hs, Nat.mod_add_mod]
        exact congrArg (· % MOD3) (by generalize (2 ^ delta % MOD3) = s; grind only)
      rw [hcols, ha]

theorem build_lowers_scan {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff pref : List Op} {pD m_in m_out : Op} {delta res res' : Nat}
    {deep deep' : List Column} {hs hs' : List SHit}
    (hD : D + 1 ≤ 72) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (haff_len : aff.length = D + 1) (haff_wf : ∀ q ∈ aff, q.wf)
    (hpref_len : pref.length = D + 1)
    (hsh_full : ShiftOK (D + 1) (baseCols ++ [cD]) (pref ++ [pD]))
    (hm_in : m_in.wf)
    (hdeep : DeepWf (D + 1) deep) (hres : res % 3 ^ (D + 1) = 0)
    (hbuild : buildSpec D baseA baseCols cD aff m_in hs = some (m_out, hs'))
    (hscan : scanHitsSpec (D + 1) baseA (baseCols ++ [cD])
      (zipSeq (pref ++ [pD]) (aff ++ [Op.id])) delta res deep hs' = some (res', deep')) :
    m_out.wf ∧
    scanHitsSpec D baseA baseCols (zipSeq pref aff) delta
      ((res + (pD.seq m_in).c * cD.w * (2 ^ delta % MOD3)) % MOD3)
      (shiftCol cD (pD.seq m_in) delta :: deep) hs =
    some (((res' + (pD.seq m_out).c * cD.w * (2 ^ delta % MOD3)) % MOD3),
          shiftCol cD (pD.seq m_out) delta :: deep') := by
  obtain ⟨hsh_pref, hpD_wf, hle_pD, hfix_pD, hsum_full, hfm_pref⟩ :=
    ShiftOK.restrict hD hbw hcD hpref_len hsh_full
  have hpref_wf := hsh_pref.2.1
  have hpref_ne : pref ≠ [] := by intro e; rw [e] at hpref_len; simp at hpref_len
  have haff_ne : aff ≠ [] := by intro e; rw [e] at haff_len; simp at haff_len
  have hpar_pD : par (cD.far + pD.e) = par cD.far :=
    parity_even_of_fixed hD hcD hpD_wf hfix_pD
  have hzip_full : zipSeq (pref ++ [pD]) (aff ++ [Op.id]) = zipSeq pref aff ++ [pD] := by
    rw [zipSeq_append (hpref_len.trans haff_len.symm)]; change zipSeq pref aff ++ [pD.seq Op.id] = _; rw [Op.seq_id_right hpD_wf]
  rw [hzip_full] at hscan
  have h3d : 3 * 3 ^ D = 3 ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdvd_3D1_T : 3 ^ (D + 1) ∣ MODLO := pow3_dvd_MODLO hD
  have hdvd_3D1_M : 3 ^ (D + 1) ∣ MOD3 := pow3_dvd_MOD3 hD
  have hT_eq : T = MODLO := MODLO_eq.symm
  induction hs generalizing m_in hs' res deep with
  | nil =>
    cases hbuild; cases hscan
    exact ⟨hm_in, rfl⟩
  | cons h hs ih =>
    unfold buildSpec at hbuild
    split at hbuild
    · next hfit =>
      rcases hfit with ⟨hbor, htlen⟩
      split at hbuild
      · cases hbuild
      next hmargin =>
        have hmargin' : cD.far + m_in.e + 2 ≤ edgeBase D baseCols + (lastOp aff).e + h.edge :=
          Nat.le_of_not_lt hmargin
        dsimp only at hbuild
        split at hbuild
        · cases hbuild
        next ha_div =>
          have ha_zero : (baseA + dotAff baseCols aff h.taps + m_in.c * cD.w) % 3 ^ D = 0 := by
            by_cases h0 : (baseA + dotAff baseCols aff h.taps + m_in.c * cD.w) % 3 ^ D = 0
            · exact h0
            · exact False.elim (ha_div (bne_iff_ne.mpr h0))
          let a := baseA + dotAff baseCols aff h.taps + m_in.c * cD.w
          let y := ((a / 3 ^ D) * par (cD.far + m_in.e)) % 3
          let opD := pD.seq m_in
          have hopD_wf : opD.wf := Op.wf_seq hpD_wf hm_in
          let colD := shiftCol cD opD delta
          have hcolD_wf : ColWf (3 ^ D) colD := hcD.shift hopD_wf delta
          let resD := (res + opD.c * cD.w * (2 ^ delta % MOD3)) % MOD3
          let z := sourceZSpec baseA baseCols (zipSeq pref aff) delta resD h
          have hS_eq : (2 ^ delta % MOD3) % (3 * 3 ^ D) = 2 ^ delta % (3 * 3 ^ D) :=
            Nat.mod_mod_of_dvd _ (h3d ▸ hdvd_3D1_M)
          -- Edge inequality for `colD`
          have hedge_lt : colD.far + h.bor < edgeBase D baseCols + (lastOp (zipSeq pref aff)).e + delta + h.edge := by
            have hlo : (lastOp (zipSeq pref aff)).e = (lastOp pref).e + (lastOp aff).e := by
              rw [lastOp_zipSeq (hpref_len.trans haff_len.symm) hpref_ne]
              exact Op.seq_e (hpref_wf _ (lastOp_mem hpref_ne)) (haff_wf _ (lastOp_mem haff_ne))
            have hcf : colD.far = cD.far + (pD.e + m_in.e) + delta := by
              unfold colD shiftCol; rw [Op.seq_e hpD_wf hm_in]
            omega
          -- Key congruence: `z ≡ y * colD.w (mod 3 * 3^D)`.
          have hz_eq_y : Cong (3 * 3 ^ D) z (y * colD.w) := by
            have hdot_sh : Cong (3 ^ (D + 1)) (dotAff baseCols (zipSeq pref aff) h.taps)
                (sumOps baseCols pref + dotAff baseCols aff h.taps) :=
              dotAff_zipSeq_equiv hdvd_3D1_T hpref_wf haff_wf hfm_pref
                (hbw.length.trans haff_len.symm) (haff_len.trans htlen.symm)
            have hopD_c : Cong (3 ^ (D + 1)) (opD.c * cD.w) (pD.c * cD.w + m_in.c * cD.w) := by
              change Cong (3 ^ (D + 1)) ((pD.seq m_in).c * cD.w) _
              rw [Op.seq_c hpD_wf hm_in]
              have h1 := (Cong.reduce hdvd_3D1_M (pD.c + pD.f * m_in.c)).mul (Cong.refl cD.w)
              have h2 : (pD.c + pD.f * m_in.c) * cD.w = pD.c * cD.w + m_in.c * (pD.f * cD.w) := by grind only
              exact h1.trans ((Cong.ofEq h2).trans ((Cong.refl _).add (hfix_pD.times m_in.c)))
            have hz_a : Cong (3 ^ (D + 1)) z (a * 2 ^ delta) := by
              unfold z sourceZSpec resD
              have hres0 : Cong (3 ^ (D + 1)) res 0 := hres
              have h1 : Cong (3 ^ (D + 1))
                  ((res + opD.c * cD.w * (2 ^ delta % MOD3)) % MOD3 +
                   (baseA + dotAff baseCols (zipSeq pref aff) h.taps) * (2 ^ delta % MOD3))
                  ((baseA + dotAff baseCols (zipSeq pref aff) h.taps + opD.c * cD.w) * (2 ^ delta % MOD3)) := by
                have hred := Cong.reduce hdvd_3D1_M (res + opD.c * cD.w * (2 ^ delta % MOD3))
                exact (hred.plus _).trans (((hres0.plus _).plus _).trans (Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only)))
              have h2 : Cong (3 ^ (D + 1)) (baseA + dotAff baseCols (zipSeq pref aff) h.taps + opD.c * cD.w) a := by
                have hsum0 := ((Cong.refl baseA).add hdot_sh).add hopD_c
                have hrearr : baseA + (sumOps baseCols pref + dotAff baseCols aff h.taps) + (pD.c * cD.w + m_in.c * cD.w) =
                    (sumOps baseCols pref + pD.c * cD.w) + a := by unfold a; grind only
                exact hsum0.trans ((Cong.ofEq hrearr).trans ((hsum_full.plus a).trans (Cong.ofEq (Nat.zero_add a))))
              have h3 : Cong (3 ^ (D + 1)) (2 ^ delta % MOD3) (2 ^ delta) := Cong.reduce hdvd_3D1_M _
              exact (Cong.reduce hdvd_3D1_M _).trans (h1.trans (h2.mul h3))
            rw [← h3d] at hz_a
            have hdig : Cong (3 * 3 ^ D) a (y * (3 ^ D * par (cD.far + m_in.e))) :=
              digit_formula ha_zero (cD.far + m_in.e)
            have hcol_par : Cong (3 * 3 ^ D) colD.w ((3 ^ D * par (cD.far + m_in.e)) * 2 ^ delta) := by
              have hp := hcolD_wf.phase hD
              have hfar : colD.far = cD.far + pD.e + m_in.e + delta := by
                unfold colD shiftCol; dsimp only; rw [Op.seq_e hpD_wf hm_in]; omega
              rw [hfar] at hp
              have hpe : par (cD.far + pD.e + m_in.e + delta) = par (cD.far + m_in.e + delta) := by
                have := par_add_shift cD.far pD.e (m_in.e + delta) hpar_pD
                rwa [← Nat.add_assoc (cD.far + pD.e) m_in.e delta, ← Nat.add_assoc cD.far m_in.e delta] at this
              have hpar_mul : Cong 3 (par (cD.far + m_in.e + delta)) (par (cD.far + m_in.e) * 2 ^ delta) := by
                have h1 := (pow2_mod3 (cD.far + m_in.e + delta)).symm
                rw [Nat.pow_add] at h1
                exact h1.trans ((pow2_mod3 (cD.far + m_in.e)).mul (Cong.refl _))
              have hsc := hpar_mul.scale (3 ^ D)
              rw [Nat.mul_comm (3 ^ D) 3] at hsc
              rw [hpe] at hp
              exact hp.trans (hsc.trans (Cong.ofEq (Nat.mul_assoc _ _ _).symm))
            exact hz_a.trans ((hdig.mul (Cong.refl (2 ^ delta))).trans
              ((Cong.ofEq (Nat.mul_assoc y _ _)).trans (hcol_par.symm.times y)))
          -- Split on `y = 0, 1, 2`
          have hy3 : y < 3 := Nat.mod_lt _ (by decide)
          have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by omega
          have hne_lt : ¬ (3 ^ 72 ≤ 3 ^ D) :=
            Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
          have hne_edge : ¬ (edgeBase D baseCols + (lastOp (zipSeq pref aff)).e + delta + h.edge < colD.far + h.bor) :=
            Nat.not_lt_of_ge (Nat.le_of_lt hedge_lt)
          obtain ⟨hne0, hne20, hne21⟩ := hcolD_wf.phase_ne hD
          -- Helper for `opD.pass y`
          have hpass_eq : pD.seq (m_in.pass y) = opD.pass y := (Op.seq_pass y hpD_wf hm_in).symm
          have hcredit0 : Cong MOD3 ((resD + 4 * colD.w) % MOD3) (res + (opD.pass 0).c * cD.w * (2 ^ delta % MOD3)) := by
            have hpc : Cong MOD3 ((opD.pass 0).c) (opD.c + 4 * opD.f) := Op.pass0_c hopD_wf
            have hcw : Cong MOD3 colD.w (cD.w * opD.f * (2 ^ delta % MOD3)) := Cong.reduce (Nat.dvd_refl MOD3) _
            have h1 : Cong MOD3 (resD + 4 * colD.w) (res + (opD.c + 4 * opD.f) * cD.w * (2 ^ delta % MOD3)) :=
              ((Cong.reduce (Nat.dvd_refl MOD3) _).add (hcw.times 4)).trans (Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only))
            have h2 : Cong MOD3 (res + (opD.pass 0).c * cD.w * (2 ^ delta % MOD3))
                (res + (opD.c + 4 * opD.f) * cD.w * (2 ^ delta % MOD3)) :=
              (Cong.refl res).add ((hpc.mul (Cong.refl cD.w)).mul (Cong.refl _))
            exact (Cong.reduce (Nat.dvd_refl MOD3) _).trans (h1.trans h2.symm)
          have hcredit2 : Cong MOD3 ((resD + 2 * (MOD3 - colD.w)) % MOD3)
              (res + (opD.pass 2).c * cD.w * (2 ^ delta % MOD3)) := by
            apply Cong.cancel (z := 2 * colD.w)
            have hl : Cong MOD3 ((resD + 2 * (MOD3 - colD.w)) % MOD3 + 2 * colD.w)
                (res + opD.c * cD.w * (2 ^ delta % MOD3)) :=
              (borrow_sub (Nat.dvd_refl MOD3) hcolD_wf.lt resD).trans (Cong.reduce (Nat.dvd_refl MOD3) _)
            have hpc : Cong MOD3 ((opD.pass 2).c + 2 * opD.f) opD.c := Op.pass2_c hopD_wf
            have hcw : Cong MOD3 colD.w (cD.w * opD.f * (2 ^ delta % MOD3)) := Cong.reduce (Nat.dvd_refl MOD3) _
            have hr : Cong MOD3 (res + (opD.pass 2).c * cD.w * (2 ^ delta % MOD3) + 2 * colD.w)
                (res + opD.c * cD.w * (2 ^ delta % MOD3)) := by
              have h1 := (Cong.refl (res + (opD.pass 2).c * cD.w * (2 ^ delta % MOD3))).add (hcw.times 2)
              have h2 : res + (opD.pass 2).c * cD.w * (2 ^ delta % MOD3) + 2 * (cD.w * opD.f * (2 ^ delta % MOD3)) =
                  res + ((opD.pass 2).c + 2 * opD.f) * cD.w * (2 ^ delta % MOD3) := by generalize (2 ^ delta % MOD3) = s; grind only
              exact h1.trans ((Cong.ofEq h2).trans ((Cong.refl res).add ((hpc.mul (Cong.refl cD.w)).mul (Cong.refl _))))
            exact hl.trans hr.symm
          -- Helper for tap congruence at column `cD` (`y = 0` or `y = 2`)
          have htap_z : ∀ (y0 : Nat), y0 ≤ 2 →
              let tD := (TWO_MOD3C + m_in.c - y0 * m_in.f) % MODLO
              let h' : SHit := ⟨m_in.e, y0 / 2, h.taps ++ [tD]⟩
              Cong T (sourceZSpec baseA (baseCols ++ [cD]) (zipSeq pref aff ++ [pD]) delta res h' + y0 * colD.w) z := by
            intro y0 hy0 tD h'
            rw [hT_eq]
            have hsub_m : y0 * m_in.f ≤ 2 * MOD3 + m_in.c := by
              have := Op.wf_f_lt hm_in; have : y0 * m_in.f ≤ 2 * m_in.f := Nat.mul_le_mul_right _ hy0; omega
            have htD_cong : Cong MODLO (shiftTap pD tD + y0 * opD.f) opD.c := by
              unfold shiftTap tD
              rw [TWO_MOD3C_eq]
              change Cong MODLO ((pD.c + pD.f * ((2 * MOD3 + m_in.c - y0 * m_in.f) % MODLO)) % MODLO + y0 * (pD.seq m_in).f) (pD.seq m_in).c
              rw [Op.seq_c hpD_wf hm_in, Op.seq_f hpD_wf hm_in]
              have h1 := (Cong.reduce (Nat.dvd_refl MODLO) (pD.c + pD.f * ((2 * MOD3 + m_in.c - y0 * m_in.f) % MODLO))).add ((Cong.reduce MODLO_dvd_MOD3 (pD.f * m_in.f)).times y0)
              have h2 : Cong MODLO (pD.c + pD.f * ((2 * MOD3 + m_in.c - y0 * m_in.f) % MODLO) + y0 * (pD.f * m_in.f))
                  (pD.c + pD.f * (2 * MOD3 + m_in.c - y0 * m_in.f) + y0 * (pD.f * m_in.f)) :=
                (((Cong.refl pD.c).add ((Cong.reduce (Nat.dvd_refl MODLO) _).times pD.f)).plus _)
              have h3 : pD.c + pD.f * (2 * MOD3 + m_in.c - y0 * m_in.f) + y0 * (pD.f * m_in.f) =
                  pD.c + pD.f * m_in.c + MOD3 * (2 * pD.f) := by
                have hd : pD.f * (2 * MOD3 + m_in.c - y0 * m_in.f) + pD.f * (y0 * m_in.f) = pD.f * (2 * MOD3 + m_in.c) := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel hsub_m]
                have he : y0 * (pD.f * m_in.f) = pD.f * (y0 * m_in.f) := by grind only
                rw [Nat.add_assoc, he, hd, Nat.mul_add, Nat.add_comm (pD.f * (2 * MOD3)), ← Nat.add_assoc]
                have hf : pD.f * (2 * MOD3) = MOD3 * (2 * pD.f) := by grind only
                rw [hf]
              have hb : Cong MODLO (pD.c + pD.f * m_in.c + MOD3 * (2 * pD.f)) (pD.c + pD.f * m_in.c) :=
                (Cong.bump _ _).weaken MODLO_dvd_MOD3
              exact (h1.trans (h2.trans ((Cong.ofEq h3).trans hb))).trans (Cong.reduce MODLO_dvd_MOD3 _).symm
            have hdot_ap : dotAff (baseCols ++ [cD]) (zipSeq pref aff ++ [pD]) (h.taps ++ [tD]) =
                dotAff baseCols (zipSeq pref aff) h.taps + shiftTap pD tD * cD.w := by
              have h1 : baseCols.length = (zipSeq pref aff).length := by
                rw [hbw.length, zipSeq_length pref aff (hpref_len.trans haff_len.symm), hpref_len]
              have h2 : (zipSeq pref aff).length = h.taps.length := by
                rw [zipSeq_length pref aff (hpref_len.trans haff_len.symm), hpref_len, htlen]
              rw [dotAff_append h1 h2]; simp only [dotAff, Nat.add_zero]
            unfold sourceZSpec z resD
            simp only [h']
            rw [hdot_ap]
            have hcw : Cong MODLO colD.w (cD.w * opD.f * (2 ^ delta % MOD3)) := Cong.reduce MODLO_dvd_MOD3 _
            have hL := ((Cong.reduce MODLO_dvd_MOD3 _).add (hcw.times y0)).trans
              (Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only :
                res + (baseA + (dotAff baseCols (zipSeq pref aff) h.taps + shiftTap pD tD * cD.w)) * (2 ^ delta % MOD3) +
                y0 * (cD.w * opD.f * (2 ^ delta % MOD3)) =
                res + (baseA + dotAff baseCols (zipSeq pref aff) h.taps) * (2 ^ delta % MOD3) +
                (shiftTap pD tD + y0 * opD.f) * cD.w * (2 ^ delta % MOD3)))
            have hM := (Cong.refl (res + (baseA + dotAff baseCols (zipSeq pref aff) h.taps) * (2 ^ delta % MOD3))).add ((htD_cong.mul (Cong.refl cD.w)).mul (Cong.refl (2 ^ delta % MOD3)))
            have hR : Cong MODLO ((res + opD.c * cD.w * (2 ^ delta % MOD3)) % MOD3 +
                (baseA + dotAff baseCols (zipSeq pref aff) h.taps) * (2 ^ delta % MOD3))
                (res + (baseA + dotAff baseCols (zipSeq pref aff) h.taps) * (2 ^ delta % MOD3) +
                 opD.c * cD.w * (2 ^ delta % MOD3)) :=
              ((Cong.reduce MODLO_dvd_MOD3 _).plus _).trans (Cong.ofEq (by omega))
            exact hL.trans (hM.trans (hR.symm.trans (Cong.reduce MODLO_dvd_MOD3 _).symm))
          -- Edge equality for recursive call into `D + 1`
          have hedge_D1 : edgeBase (D + 1) (baseCols ++ [cD]) + (lastOp (zipSeq pref aff ++ [pD])).e + delta + m_in.e = colD.far := by
            unfold edgeBase colD shiftCol
            rw [lastCol_append, lastOp_append, Op.seq_e hpD_wf hm_in]
            simp; omega
          change (if (y == 1) = true then buildSpec D baseA baseCols cD aff (m_in.pass y) hs
                  else Option.map (fun r => (r.1, ⟨m_in.e, y / 2, h.taps ++ [(TWO_MOD3C + m_in.c - y * m_in.f) % MODLO]⟩ :: r.2))
                    (buildSpec D baseA baseCols cD aff (m_in.pass y) hs)) = some (m_out, hs') at hbuild
          rcases hy_cases with hy0 | hy1 | hy2
          · -- Case `y = 0` (pass)
            rw [hy0] at hbuild hpass_eq hz_eq_y
            simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hbuild
            obtain ⟨⟨mo, hs1⟩, hrec_b, hp_b⟩ := Option.map_eq_some_iff.mp hbuild
            cases hp_b
            simp only [scanHitsSpec] at hscan
            obtain ⟨⟨r1, d1⟩, hstep1, hrest1⟩ := Option.bind_eq_some_iff.mp hscan
            have ⟨hr1, hd1⟩ := scanCols_preserves hD hres hdeep hstep1
            have ⟨hmo_wf, hrec_s⟩ := ih (Op.wf_pass 0 hm_in) hd1 hr1 hrec_b hrest1
            rw [Nat.zero_mul] at hz_eq_y
            have hz0 : z % (3 * 3 ^ D) = 0 := Eq.trans hz_eq_y (Nat.zero_mod _)
            have hnot1 : (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) = false := by
              cases e : (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) with
              | false => rfl
              | true => exact False.elim (hne0 (Eq.trans (Eq.symm (eq_of_beq e)) hz0))
            have hz_pass : Cong T (sourceZSpec baseA (baseCols ++ [cD]) (zipSeq pref aff ++ [pD]) delta res
                ⟨m_in.e, 0, h.taps ++ [(TWO_MOD3C + m_in.c - 0 * m_in.f) % MODLO]⟩) z := by
              have := htap_z 0 (by decide)
              simpa only [Nat.zero_mul, Nat.add_zero] using this
            have hstep1' : scanCols (3 * 3 ^ D) colD.far 0
                (sourceZSpec baseA (baseCols ++ [cD]) (zipSeq pref aff ++ [pD]) delta res
                  ⟨m_in.e, 0, h.taps ++ [(TWO_MOD3C + m_in.c - 0 * m_in.f) % MODLO]⟩)
                res deep = some (r1, d1) := by
              unfold scanOneSpec at hstep1
              rw [h3d, ← hedge_D1]
              exact hstep1
            have htrans := scan_translate ⟨D + 1, h3d⟩ hz_pass hstep1'
              ((opD.pass 0).c * cD.w * (2 ^ delta % MOD3))
            have hacc0 : (resD + 4 * colD.w) % MOD3 = (res + (opD.pass 0).c * cD.w * (2 ^ delta % MOD3)) % MOD3 :=
              Cong.canon hcredit0 (Nat.mod_lt _ MOD3_pos)
            refine ⟨hmo_wf, ?_⟩
            simp only [scanHitsSpec]
            have hone : scanOneSpec D baseA baseCols (zipSeq pref aff) delta resD (colD :: deep) h =
                some ((r1 + (opD.pass 0).c * cD.w * (2 ^ delta % MOD3)) % MOD3, colD.grow :: d1) := by
              unfold scanOneSpec scanCols
              rw [ite_eq_right hne_lt, ite_eq_right hne_edge]
              simp only [strictNat_eq]
              change (if (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) = true then _ else _) = _
              rw [hnot1, ite_eq_right (by decide), ite_eq_left (beq_iff_eq.mpr hz0)]
              rw [hacc0, htrans]; rfl
            rw [hone]
            simp only [Option.bind_some]
            have hcol_g : colD.grow = shiftCol cD (pD.seq (m_in.pass 0)) delta := by
              rw [hpass_eq, shiftCol_pass0 hopD_wf delta]
            rw [hcol_g, ← hpass_eq]
            exact hrec_s
          · -- Case `y = 1` (stop)
            rw [hy1] at hbuild hpass_eq hz_eq_y
            simp only [show ((1 : Nat) == 1) = true from rfl, ↓reduceIte] at hbuild
            have ⟨hmo_wf, hrec_s⟩ := ih (Op.wf_pass 1 hm_in) hdeep hres hbuild hscan
            rw [Nat.one_mul] at hz_eq_y
            refine ⟨hmo_wf, ?_⟩
            simp only [scanHitsSpec]
            have hone : scanOneSpec D baseA baseCols (zipSeq pref aff) delta resD (colD :: deep) h =
                some (resD, colD.grow :: deep) := by
              unfold scanOneSpec scanCols
              rw [ite_eq_right hne_lt, ite_eq_right hne_edge]
              simp only [strictNat_eq]
              change (if (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) = true then _ else _) = _
              rw [ite_eq_left (beq_iff_eq.mpr hz_eq_y)]
            rw [hone]
            simp only [Option.bind_some]
            have hcol_g : colD.grow = shiftCol cD (pD.seq (m_in.pass 1)) delta := by
              rw [hpass_eq, shiftCol_pass1 hopD_wf delta]
            have hres_same : resD = (res + (pD.seq (m_in.pass 1)).c * cD.w * (2 ^ delta % MOD3)) % MOD3 := by
              rw [hpass_eq, Op.pass1_c hopD_wf]
            rw [hcol_g, hres_same]
            exact hrec_s
          · -- Case `y = 2` (borrow)
            rw [hy2] at hbuild hpass_eq hz_eq_y
            simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hbuild
            obtain ⟨⟨mo, hs1⟩, hrec_b, hp_b⟩ := Option.map_eq_some_iff.mp hbuild
            cases hp_b
            simp only [scanHitsSpec] at hscan
            obtain ⟨⟨r1, d1⟩, hstep1, hrest1⟩ := Option.bind_eq_some_iff.mp hscan
            have ⟨hr1, hd1⟩ := scanCols_preserves hD hres hdeep hstep1
            have ⟨hmo_wf, hrec_s⟩ := ih (Op.wf_pass 2 hm_in) hd1 hr1 hrec_b hrest1
            have hnot1 : (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) = false := by
              cases e : (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) with
              | false => rfl
              | true => exact False.elim (hne21 (Eq.trans (Eq.symm hz_eq_y) (eq_of_beq e)))
            have hnot0 : (z % (3 * 3 ^ D) == 0) = false := by
              cases e : (z % (3 * 3 ^ D) == 0) with
              | false => rfl
              | true => exact False.elim (hne20 (Eq.trans (Eq.symm hz_eq_y) (eq_of_beq e)))
            have hyes2 : ((z % (3 * 3 ^ D) == (2 * colD.w) % (3 * 3 ^ D)) &&
                decide (colD.far + h.bor < edgeBase D baseCols + (lastOp (zipSeq pref aff)).e + delta + h.edge)) = true :=
              Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hz_eq_y, decide_eq_true hedge_lt⟩
            have hz_bor : Cong T (sourceZSpec baseA (baseCols ++ [cD]) (zipSeq pref aff ++ [pD]) delta res
                ⟨m_in.e, 1, h.taps ++ [(TWO_MOD3C + m_in.c - 2 * m_in.f) % MODLO]⟩)
                ((z + 2 * (MOD3 - colD.w)) % MOD3) := by
              have h1 := htap_z 2 (by decide)
              have h2 := borrow_sub T_dvd hcolD_wf.lt z
              exact (h1.trans h2.symm).cancel
            have hstep1' : scanCols (3 * 3 ^ D) colD.far 1
                (sourceZSpec baseA (baseCols ++ [cD]) (zipSeq pref aff ++ [pD]) delta res
                  ⟨m_in.e, 1, h.taps ++ [(TWO_MOD3C + m_in.c - 2 * m_in.f) % MODLO]⟩)
                res deep = some (r1, d1) := by
              unfold scanOneSpec at hstep1
              rw [h3d, ← hedge_D1]
              exact hstep1
            have htrans := scan_translate ⟨D + 1, h3d⟩ hz_bor hstep1'
              ((opD.pass 2).c * cD.w * (2 ^ delta % MOD3))
            have hacc2 : (resD + 2 * (MOD3 - colD.w)) % MOD3 = (res + (opD.pass 2).c * cD.w * (2 ^ delta % MOD3)) % MOD3 :=
              Cong.canon hcredit2 (Nat.mod_lt _ MOD3_pos)
            refine ⟨hmo_wf, ?_⟩
            simp only [scanHitsSpec]
            have hone : scanOneSpec D baseA baseCols (zipSeq pref aff) delta resD (colD :: deep) h =
                some ((r1 + (opD.pass 2).c * cD.w * (2 ^ delta % MOD3)) % MOD3, colD :: d1) := by
              unfold scanOneSpec scanCols
              rw [ite_eq_right hne_lt, ite_eq_right hne_edge]
              simp only [strictNat_eq]
              change (if (z % (3 * 3 ^ D) == colD.w % (3 * 3 ^ D)) = true then _ else _) = _
              rw [hnot1, ite_eq_right (by decide), hnot0, ite_eq_right (by decide), ite_eq_left hyes2]
              rw [hacc2, htrans]; rfl
            rw [hone]
            simp only [Option.bind_some]
            have hcol_same : colD = shiftCol cD (pD.seq (m_in.pass 2)) delta := by
              rw [hpass_eq, shiftCol_pass2 hopD_wf delta]
            rw [hcol_same, ← hpass_eq]
            exact hrec_s
    · cases hbuild

theorem TraceOK.lift {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff ops_in ops_out : List Op} {m_in m_out : Op} {len : Nat} {hs hs' : List SHit}
    (hD : D + 1 ≤ 72) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (haff_len : aff.length = D + 1) (haff_wf : ∀ q ∈ aff, q.wf)
    (hin_len : ops_in.length = D + 1) (hout_len : ops_out.length = D + 1)
    (hm_in : m_in.wf)
    (h : TraceOK D baseA baseCols aff ops_in ops_out len hs)
    (hbuild : buildSpec D baseA baseCols cD aff m_in hs = some (m_out, hs')) :
    TraceOK (D + 1) baseA (baseCols ++ [cD]) (aff ++ [Op.id]) (ops_in ++ [m_in]) (ops_out ++ [m_out]) len hs' := by
  intro pref' delta res res' deep deep' hsh' hdeep hres hscan
  obtain ⟨pref, pD, rfl, hpref_len⟩ := list_snoc_of_len pref' (D + 1) hsh'.1
  obtain ⟨hsh_pref, hpD_wf, _, _, _, _⟩ := ShiftOK.restrict hD hbw hcD hpref_len hsh'
  have ⟨hmo_wf, hscanD⟩ := build_lowers_scan hD hbw hcD haff_len haff_wf hpref_len hsh' hm_in hdeep hres hbuild hscan
  have hcol_in : ColWf (3 ^ D) (shiftCol cD (pD.seq m_in) delta) :=
    hcD.shift (Op.wf_seq hpD_wf hm_in) delta
  have hresD : ((res + (pD.seq m_in).c * cD.w * (2 ^ delta % MOD3)) % MOD3) % 3 ^ D = 0 := by
    have hdM := pow3_dvd_MOD3 (by omega : D ≤ 72)
    have hr0 : res % 3 ^ D = 0 := by
      have h1 : 3 ^ D ∣ 3 ^ (D + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ D)
      rw [← Nat.mod_mod_of_dvd res h1, hres]; rfl
    have hcw : 3 ^ D ∣ cD.w := hcD.dvd hdM
    have hmul : 3 ^ D ∣ (pD.seq m_in).c * cD.w * (2 ^ delta % MOD3) :=
      Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hcw _) _
    rw [Nat.mod_mod_of_dvd _ hdM, Nat.add_mod, hr0, Nat.mod_eq_zero_of_dvd hmul]; rfl
  have hdeepD : DeepWf D (shiftCol cD (pD.seq m_in) delta :: deep) := ⟨hcol_in, hdeep⟩
  have hsteps := h pref delta _ _ _ _ hsh_pref hdeepD hresD hscanD
  have hz_in : zipSeq (pref ++ [pD]) (ops_in ++ [m_in]) = zipSeq pref ops_in ++ [pD.seq m_in] := by
    rw [zipSeq_append (hpref_len.trans hin_len.symm)]; rfl
  have hz_out : zipSeq (pref ++ [pD]) (ops_out ++ [m_out]) = zipSeq pref ops_out ++ [pD.seq m_out] := by
    rw [zipSeq_append (hpref_len.trans hout_len.symm)]; rfl
  rw [hz_in, hz_out]
  rw [mkBank_append_col hbw (by rw [zipSeq_length _ _ (hpref_len.trans hin_len.symm), hpref_len]),
      mkBank_append_col hbw (by rw [zipSeq_length _ _ (hpref_len.trans hout_len.symm), hpref_len])]
  exact hsteps

theorem TraceOK.apply {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out pref : List Op} {len delta res res' : Nat}
    {deep deep' : List Column} {hs : List SHit}
    (h : TraceOK D baseA baseCols aff ops_in ops_out len hs)
    (hsh : ShiftOK D baseCols pref)
    (hdeep : DeepWf D deep) (hres : res % 3 ^ D = 0)
    (hscan : scanHitsSpec D baseA baseCols (zipSeq pref aff) delta res deep hs = some (res', deep')) :
    ScalarSteps len
      (mkBank baseA baseCols (zipSeq pref ops_in) delta res deep)
      (mkBank baseA baseCols (zipSeq pref ops_out) delta res' deep') :=
  h pref delta res res' deep deep' hsh hdeep hres hscan

end Seven.ShardedCal

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
