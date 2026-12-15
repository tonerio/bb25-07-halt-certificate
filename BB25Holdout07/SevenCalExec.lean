/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenCalTheory

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenCalExec`

Executable checkers for the calendar. `HList` and `HTree` are compact lists and trees of scan hits;
`toSpec` maps them to the specification of `SevenCalTheory` and `valid` is their well-formedness.
`checkLevelStep`, `checkLift3`, `checkWork6`, `ScanJob` and `ScanJobOK` are the checks that the
generated `Tier` modules evaluate with `decide +kernel`, and the soundness theorems for them are
proved here.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.ShardedCal
open Seven Seven.Counter Seven.Calendar

/-! ### Section 1: Packed Hit Lists/Trees (`HList`, `HTree`) & `ValidT` -/

inductive HList where
  | nil
  | cons (edge bor T : Nat) (rest : HList)

inductive HTree where
  | empty
  | leaf (hs : HList)
  | node (l r : HTree)

def HList.beq : HList → HList → Bool
  | .nil, .nil => true
  | .cons e1 b1 t1 r1, .cons e2 b2 t2 r2 =>
    Nat.beq e1 e2 && Nat.beq b1 b2 && Nat.beq t1 t2 && HList.beq r1 r2
  | _, _ => false

def HTree.beq : HTree → HTree → Bool
  | .empty, .empty => true
  | .leaf a, .leaf b => HList.beq a b
  | .node l1 r1, .node l2 r2 => HTree.beq l1 l2 && HTree.beq r1 r2
  | _, _ => false

theorem HList.beq_eq {a b : HList} (h : HList.beq a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => cases h
  | cons e1 b1 t1 r1 ih =>
    cases b with
    | nil => cases h
    | cons e2 b2 t2 r2 =>
      unfold HList.beq at h
      obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      rw [(nat_beq_true _ _).mp h1, (nat_beq_true _ _).mp h2, (nat_beq_true _ _).mp h3, ih h4]

theorem HTree.beq_eq {a b : HTree} (h : HTree.beq a b = true) : a = b := by
  induction a generalizing b with
  | empty =>
    cases b with
    | empty => rfl
    | leaf => cases h
    | node => cases h
  | leaf hs1 =>
    cases b with
    | empty => cases h
    | leaf hs2 => exact congrArg HTree.leaf (HList.beq_eq h)
    | node => cases h
  | node l1 r1 ihl ihr =>
    cases b with
    | empty => cases h
    | leaf => cases h
    | node l2 r2 =>
      unfold HTree.beq at h
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      rw [ihl hl, ihr hr]

def Op.beqFast : Op → Op → Bool
  | .mk c1 f1 e1, .mk c2 f2 e2 => Nat.beq c1 c2 && Nat.beq f1 f2 && Nat.beq e1 e2
  | .err, .err => true
  | _, _ => false

theorem Op.beqFast_eq {a b : Op} (h : Op.beqFast a b = true) : a = b := by
  cases a with
  | err =>
    cases b with
    | err => rfl
    | mk => cases h
  | mk c1 f1 e1 =>
    cases b with
    | err => cases h
    | mk c2 f2 e2 =>
      unfold Op.beqFast at h
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      rw [(nat_beq_true _ _).mp h1, (nat_beq_true _ _).mp h2, (nat_beq_true _ _).mp h3]

def colsBeqFast : List Column → List Column → Bool
  | [], [] => true
  | c1 :: cs1, c2 :: cs2 => Nat.beq c1.far c2.far && Nat.beq c1.w c2.w && colsBeqFast cs1 cs2
  | _, _ => false

theorem colsBeqFast_eq {a b : List Column} (h : colsBeqFast a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => cases h
  | cons c1 cs1 ih =>
    cases b with
    | nil => cases h
    | cons c2 cs2 =>
      rcases c1 with ⟨f1, w1⟩; rcases c2 with ⟨f2, w2⟩
      unfold colsBeqFast at h
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      dsimp only at h1 h2
      rw [(nat_beq_true _ _).mp h1, (nat_beq_true _ _).mp h2, ih h3]

def unpackS : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, T => (T % KSTRIDE) :: unpackS k (T / KSTRIDE)

def ValidT : Nat → Nat → Prop
  | 0, T => T = 0
  | k + 1, T => T % KSTRIDE < MODLO ∧ ValidT k (T / KSTRIDE)

def HList.toSpec (k : Nat) : HList → List SHit
  | .nil => []
  | .cons edge bor T rest => ⟨edge, bor, unpackS k T⟩ :: rest.toSpec k

def HTree.toSpec (k : Nat) : HTree → List SHit
  | .empty => []
  | .leaf hs => hs.toSpec k
  | .node l r => l.toSpec k ++ r.toSpec k

def HList.valid (k : Nat) : HList → Prop
  | .nil => True
  | .cons _ bor T rest => bor ≤ 1 ∧ ValidT k T ∧ rest.valid k

def HTree.valid (k : Nat) : HTree → Prop
  | .empty => True
  | .leaf hs => hs.valid k
  | .node l r => l.valid k ∧ r.valid k

def mkNode : HTree → HTree → HTree
  | .empty, r => r
  | l, .empty => l
  | l, r => .node l r

theorem mkNode_valid {k : Nat} {l r : HTree} (hl : l.valid k) (hr : r.valid k) :
    (mkNode l r).valid k := by
  cases l with
  | empty => exact hr
  | leaf a =>
    cases r with
    | empty => exact hl
    | leaf b => exact ⟨hl, hr⟩
    | node rl rr => exact ⟨hl, hr⟩
  | node ll lr =>
    cases r with
    | empty => exact hl
    | leaf b => exact ⟨hl, hr⟩
    | node rl rr => exact ⟨hl, hr⟩

theorem mkNode_toSpec (k : Nat) (l r : HTree) :
    (mkNode l r).toSpec k = l.toSpec k ++ r.toSpec k := by
  cases l with
  | empty => simp [mkNode, HTree.toSpec]
  | leaf a =>
    cases r with
    | empty => simp [mkNode, HTree.toSpec]
    | leaf b => rfl
    | node rl rr => rfl
  | node ll lr =>
    cases r with
    | empty => simp [mkNode, HTree.toSpec]
    | leaf b => rfl
    | node rl rr => rfl

def HList.append : HList → HList → HList
  | .nil, acc => acc
  | .cons e b T rest, acc => .cons e b T (rest.append acc)

theorem HList.append_toSpec (k : Nat) (a b : HList) :
    (a.append b).toSpec k = a.toSpec k ++ b.toSpec k := by
  induction a with
  | nil => rfl
  | cons e b0 T rest ih => simp only [HList.append, HList.toSpec, List.cons_append, ih]

theorem HList.append_valid (k : Nat) (a b : HList) :
    (a.append b).valid k ↔ a.valid k ∧ b.valid k := by
  induction a with
  | nil => simp [HList.append, HList.valid]
  | cons e b0 T rest ih =>
    simp only [HList.append, HList.valid, ih]
    constructor
    · intro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · intro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

def HTree.toFlat : HTree → HList → HList
  | .empty, acc => acc
  | .leaf hs, acc => hs.append acc
  | .node l r, acc => l.toFlat (r.toFlat acc)

theorem HTree.toFlat_toSpec (k : Nat) (t : HTree) (acc : HList) :
    (t.toFlat acc).toSpec k = t.toSpec k ++ acc.toSpec k := by
  induction t generalizing acc with
  | empty => rfl
  | leaf hs => exact HList.append_toSpec k hs acc
  | node l r ihl ihr =>
    simp only [HTree.toFlat, HTree.toSpec, ihl, ihr, List.append_assoc]

theorem HTree.toFlat_valid (k : Nat) (t : HTree) (acc : HList) :
    (t.toFlat acc).valid k ↔ t.valid k ∧ acc.valid k := by
  induction t generalizing acc with
  | empty => simp [HTree.toFlat, HTree.valid]
  | leaf hs => exact HList.append_valid k hs acc
  | node l r ihl ihr =>
    simp only [HTree.toFlat, HTree.valid, ihl, ihr]
    constructor
    · intro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem HTree.eq_of_flat_beq {k : Nat} {a b : HTree}
    (h : HList.beq (a.toFlat .nil) (b.toFlat .nil) = true) (ha : a.valid k) :
    b.valid k ∧ b.toSpec k = a.toSpec k := by
  have heq := HList.beq_eq h
  have hv_a : (a.toFlat .nil).valid k := (HTree.toFlat_valid k a .nil).mpr ⟨ha, trivial⟩
  have hv_b : b.valid k := ((HTree.toFlat_valid k b .nil).mp (heq ▸ hv_a)).1
  have hsp_a : (a.toFlat .nil).toSpec k = a.toSpec k := by
    rw [HTree.toFlat_toSpec, HList.toSpec, List.append_nil]
  have hsp_b : (b.toFlat .nil).toSpec k = b.toSpec k := by
    rw [HTree.toFlat_toSpec, HList.toSpec, List.append_nil]
  exact ⟨hv_b, by rw [← hsp_b, ← heq, hsp_a]⟩

theorem MODLO_lt_KSTRIDE : MODLO < KSTRIDE := by decide +kernel

theorem unpackS_length (k T : Nat) : (unpackS k T).length = k := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih => simp [unpackS, ih]

theorem packS_unpackS {k T : Nat} (hv : ValidT k T) : packS (unpackS k T) = T := by
  induction k generalizing T with
  | zero => simp [ValidT] at hv; subst hv; rfl
  | succ k ih =>
    simp only [unpackS, packS]
    change T % KSTRIDE + KSTRIDE * packS (unpackS k (T / KSTRIDE)) = T
    rw [ih hv.2, Nat.mod_add_div]

theorem unpackS_lt_modlo {k T : Nat} (hv : ValidT k T) : ∀ x ∈ unpackS k T, x < MODLO := by
  induction k generalizing T with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx
    cases hx with
    | head => exact hv.1
    | tail _ ht => exact ih hv.2 x ht

theorem unpackS_packS {xs : List Nat} (hlt : ∀ x ∈ xs, x < KSTRIDE) :
    unpackS xs.length (packS xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < KSTRIDE := hlt x (.head _)
    have hxs : ∀ y ∈ xs, y < KSTRIDE := fun y hy => hlt y (.tail _ hy)
    simp only [List.length_cons, packS, unpackS]
    have hmod : (Nat.add x (Nat.mul KSTRIDE (packS xs))) % KSTRIDE = x := by
      change (x + KSTRIDE * packS xs) % KSTRIDE = x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (Nat.add x (Nat.mul KSTRIDE (packS xs))) / KSTRIDE = packS xs := by
      change (x + KSTRIDE * packS xs) / KSTRIDE = packS xs
      rw [Nat.add_mul_div_left _ _ KSTRIDE_pos, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hmod, hdiv, ih hxs]

theorem validT_packS {xs : List Nat} (hlt : ∀ x ∈ xs, x < MODLO) :
    ValidT xs.length (packS xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < MODLO := hlt x (.head _)
    have hxK : x < KSTRIDE := Nat.lt_trans hx MODLO_lt_KSTRIDE
    have hxs : ∀ y ∈ xs, y < MODLO := fun y hy => hlt y (.tail _ hy)
    simp only [List.length_cons, packS, ValidT]
    have hmod : (Nat.add x (Nat.mul KSTRIDE (packS xs))) % KSTRIDE = x := by
      change (x + KSTRIDE * packS xs) % KSTRIDE = x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxK]
    have hdiv : (Nat.add x (Nat.mul KSTRIDE (packS xs))) / KSTRIDE = packS xs := by
      change (x + KSTRIDE * packS xs) / KSTRIDE = packS xs
      rw [Nat.add_mul_div_left _ _ KSTRIDE_pos, Nat.div_eq_of_lt hxK, Nat.zero_add]
    rw [hmod, hdiv]
    exact ⟨hx, ih hxs⟩

theorem validT_append {k T tD : Nat} (hv : ValidT k T) (ht : tD < MODLO) :
    ValidT (k + 1) (T + tD * KSTRIDE ^ k) ∧
    unpackS (k + 1) (T + tD * KSTRIDE ^ k) = unpackS k T ++ [tD] := by
  have heq : T + tD * KSTRIDE ^ k = packS (unpackS k T ++ [tD]) := by
    rw [packS_append_one, packS_unpackS hv, unpackS_length]
  have hlen : (unpackS k T ++ [tD]).length = k + 1 := by simp [unpackS_length]
  have hltM : ∀ x ∈ unpackS k T ++ [tD], x < MODLO := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact unpackS_lt_modlo hv x h1
    · cases h2 with
      | head => exact ht
      | tail _ h => cases h
  have hltK : ∀ x ∈ unpackS k T ++ [tD], x < KSTRIDE :=
    fun x hx => Nat.lt_trans (hltM x hx) MODLO_lt_KSTRIDE
  rw [heq, ← hlen]
  exact ⟨validT_packS hltM, unpackS_packS hltK⟩

theorem validT_kronDot {D T : Nat} {ws : List Nat}
    (hD : D + 1 ≤ 24) (hv : ValidT (D + 1) T)
    (hw_len : ws.length = D + 1) (hw_lt : ∀ w ∈ ws, w < MODLO) :
    (T * packRevS ws / KSTRIDE ^ D) % KSTRIDE = dotList (unpackS (D + 1) T) ws := by
  have h := kronDot_eq (unpackS (D + 1) T) ws D (unpackS_length (D + 1) T) hw_len hD
    (unpackS_lt_modlo hv) hw_lt
  rwa [packS_unpackS hv] at h

/-! ### Section 2: Kronecker Affine Weights & Congruence Bridges -/

def affWeights (m : Nat) : List Column → List Op → List Nat
  | c :: cs, o :: os => (o.f * c.w) % m :: affWeights m cs os
  | _, _ => []

def pow2modLo : Nat → Nat → Nat
  | 0, n => Nat.mod (Nat.pow 2 n) MODLO
  | k + 1, n =>
    match Nat.beq n 0 with
    | true => 1
    | false =>
      strictNat (pow2modLo k (Nat.div n 2)) fun x =>
      Nat.mod (Nat.mul (Nat.mul x x) (Nat.add 1 (Nat.mod n 2))) MODLO

theorem pow2modLo_ok (k n : Nat) : pow2modLo k n = 2 ^ n % MODLO := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    unfold pow2modLo
    cases eb : Nat.beq n 0 with
    | true =>
      have hn : n = 0 := (nat_beq_true _ _).mp eb
      subst hn
      change 1 = 1 % MODLO
      have h1 : 1 < MODLO := by decide +kernel
      exact (Nat.mod_eq_of_lt h1).symm
    | false =>
      simp only [strictNat_eq, ih]
      change ((2 ^ (n / 2) % MODLO) * (2 ^ (n / 2) % MODLO) * (1 + n % 2)) % MODLO = 2 ^ n % MODLO
      have h1 : Cong MODLO (2 ^ (n / 2) % MODLO * (2 ^ (n / 2) % MODLO)) (2 ^ (n / 2) * 2 ^ (n / 2)) :=
        (Cong.reduce (Nat.dvd_refl MODLO) _).mul (Cong.reduce (Nat.dvd_refl MODLO) _)
      have hmul : (2 ^ (n / 2) % MODLO * (2 ^ (n / 2) % MODLO) * (1 + n % 2)) % MODLO =
                  (2 ^ (n / 2) * 2 ^ (n / 2) * (1 + n % 2)) % MODLO :=
        h1.mul (Cong.refl (1 + n % 2))
      rw [hmul, ← Nat.pow_add]
      have hpar : 1 + n % 2 = 2 ^ (n % 2) := by
        cases h2 : n % 2 with
        | zero => rfl
        | succ m =>
          have hm : m = 0 := by have := Nat.mod_lt n (by decide : 0 < 2); omega
          subst hm; rfl
      rw [hpar, ← Nat.pow_add]
      have hdiv : n / 2 + n / 2 + n % 2 = n := by omega
      rw [hdiv]

def affWeightsSMod (sMod : Nat) : List Column → List Op → List Nat
  | c :: cs, o :: os =>
    ((o.f * c.w) % MODLO * sMod) % MODLO ::
    affWeightsSMod sMod cs os
  | _, _ => []

def affWeightsDelta (delta : Nat) (cs : List Column) (os : List Op) : List Nat :=
  affWeightsSMod (pow2modLo 40 delta) cs os

theorem affWeights_length (m : Nat) {cs : List Column} {os : List Op} (h : cs.length = os.length) :
    (affWeights m cs os).length = cs.length := by
  induction cs generalizing os with
  | nil => rfl
  | cons c cs ih =>
    cases os with
    | nil => simp at h
    | cons o os =>
      simp only [affWeights, List.length_cons]
      exact congrArg (· + 1) (ih (by simp at h; omega))

theorem affWeights_lt {m : Nat} (hm : m ≤ MODLO) (hmpos : 0 < m) (cs : List Column) (os : List Op) :
    ∀ w ∈ affWeights m cs os, w < MODLO := by
  induction cs generalizing os with
  | nil => intro w hw; cases hw
  | cons c cs ih =>
    cases os with
    | nil => intro w hw; cases hw
    | cons o os =>
      intro w hw
      cases hw with
      | head => exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hmpos) hm
      | tail _ ht => exact ih os w ht

theorem affWeightsSMod_length (sMod : Nat) {cs : List Column} {os : List Op} (h : cs.length = os.length) :
    (affWeightsSMod sMod cs os).length = cs.length := by
  induction cs generalizing os with
  | nil => rfl
  | cons c cs ih =>
    cases os with
    | nil => simp at h
    | cons o os =>
      simp only [affWeightsSMod, List.length_cons]
      exact congrArg (· + 1) (ih (by simp at h; omega))

theorem affWeightsSMod_lt (sMod : Nat) (cs : List Column) (os : List Op) :
    ∀ w ∈ affWeightsSMod sMod cs os, w < MODLO := by
  induction cs generalizing os with
  | nil => intro w hw; cases hw
  | cons c cs ih =>
    cases os with
    | nil => intro w hw; cases hw
    | cons o os =>
      intro w hw
      cases hw with
      | head => exact Nat.mod_lt _ MODLO_pos
      | tail _ ht => exact ih os w ht

theorem affWeightsDelta_length (delta : Nat) {cs : List Column} {os : List Op} (h : cs.length = os.length) :
    (affWeightsDelta delta cs os).length = cs.length :=
  affWeightsSMod_length (pow2modLo 40 delta) h

theorem affWeightsDelta_lt (delta : Nat) (cs : List Column) (os : List Op) :
    ∀ w ∈ affWeightsDelta delta cs os, w < MODLO :=
  affWeightsSMod_lt (pow2modLo 40 delta) cs os

theorem dotAff_eq_sumOps_dotList {m : Nat} (hm : m ∣ MODLO)
    {cs : List Column} {os : List Op} {ts : List Nat}
    (h1 : cs.length = os.length) (h2 : os.length = ts.length) :
    Cong m (dotAff cs os ts) (sumOps cs os + dotList ts (affWeights m cs os)) := by
  induction cs generalizing os ts with
  | nil => simp [dotAff, sumOps, affWeights, dotList]; exact Cong.refl 0
  | cons c cs ih =>
    cases os with
    | nil => simp at h1
    | cons o os =>
      cases ts with
      | nil => simp at h2
      | cons t ts =>
        simp only [dotAff, sumOps, affWeights, dotList]
        have hhead : Cong m (shiftTap o t * c.w) (o.c * c.w + t * ((o.f * c.w) % m)) := by
          unfold shiftTap
          have ha := (Cong.reduce hm (o.c + o.f * t)).mul (Cong.refl c.w)
          have hb : (o.c + o.f * t) * c.w = o.c * c.w + t * (o.f * c.w) := by grind only
          have hc : Cong m (o.c * c.w + t * (o.f * c.w)) (o.c * c.w + t * ((o.f * c.w) % m)) :=
            (Cong.refl _).add ((Cong.reduce (Nat.dvd_refl m) (o.f * c.w)).symm.times t)
          exact ha.trans ((Cong.ofEq hb).trans hc)
        have htail := ih (by simp at h1; omega) (by simp at h2; omega)
        exact (hhead.add htail).trans (Cong.ofEq (by grind only))

theorem dotAff_delta_eq {delta : Nat} {cs : List Column} {os : List Op} {ts : List Nat}
    (h1 : cs.length = os.length) (h2 : os.length = ts.length) :
    Cong MODLO (dotAff cs os ts * (2 ^ delta % MOD3))
               (sumOps cs os * (2 ^ delta % MOD3) + dotList ts (affWeightsDelta delta cs os)) := by
  unfold affWeightsDelta
  induction cs generalizing os ts with
  | nil => simp [dotAff, sumOps, affWeightsSMod, dotList]; exact Cong.refl 0
  | cons c cs ih =>
    cases os with
    | nil => simp at h1
    | cons o os =>
      cases ts with
      | nil => simp at h2
      | cons t ts =>
        simp only [dotAff, sumOps, affWeightsSMod, dotList]
        rw [Nat.add_mul, Nat.add_mul]
        have hhead : Cong MODLO (shiftTap o t * c.w * (2 ^ delta % MOD3))
            (o.c * c.w * (2 ^ delta % MOD3) +
             t * (((o.f * c.w) % MODLO * pow2modLo 40 delta) % MODLO)) := by
          unfold shiftTap
          rw [pow2modLo_ok]
          have ha : Cong MODLO (((o.c + o.f * t) % MODLO) * c.w * (2 ^ delta % MOD3))
              ((o.c + o.f * t) * c.w * (2 ^ delta % MOD3)) :=
            ((Cong.reduce (Nat.dvd_refl MODLO) (o.c + o.f * t)).mul (Cong.refl c.w)).mul (Cong.refl _)
          have hb : (o.c + o.f * t) * c.w * (2 ^ delta % MOD3) =
              o.c * c.w * (2 ^ delta % MOD3) + t * ((o.f * c.w) * (2 ^ delta % MOD3)) := by
            generalize (2 ^ delta % MOD3) = s; grind only
          have hs_cong : Cong MODLO (2 ^ delta % MOD3) (2 ^ delta % MODLO) :=
            (Cong.reduce MODLO_dvd_MOD3 _).trans (Cong.reduce (Nat.dvd_refl MODLO) _).symm
          have hw : Cong MODLO ((o.f * c.w) * (2 ^ delta % MOD3))
              (((o.f * c.w) % MODLO * (2 ^ delta % MODLO)) % MODLO) := by
            have h1 := ((Cong.reduce (Nat.dvd_refl MODLO) (o.f * c.w)).symm).mul hs_cong
            exact h1.trans (Cong.reduce (Nat.dvd_refl MODLO) _).symm
          exact ha.trans ((Cong.ofEq hb).trans ((Cong.refl _).add (hw.times t)))
        have htail := ih (by simp at h1; omega) (by simp at h2; omega)
        exact (hhead.add htail).trans (Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only))

/-! ### Section 3: Fast Kronecker Builder (`kBuildChunk`, `kBuildTree`) & Soundness -/

inductive BuildListRes where
  | ok (m : Op) (out : HList)
  | err

inductive BuildTreeRes where
  | ok (m : Op) (out : HTree)
  | err

def forceOp {α : Type} (m : Op) (k : Op → α) : α :=
  match m with
  | .err => k .err
  | .mk c f e =>
    strictNat c fun c => strictNat f fun f => strictNat e fun e => k (.mk c f e)

theorem forceOp_eq {α : Type} (m : Op) (k : Op → α) : forceOp m k = k m := by
  cases m <;> rfl

def strictCol {α : Type} (c : Column) (k : Column → α) : α :=
  strictNat c.far fun f => strictNat c.w fun w => k ⟨f, w⟩

theorem strictCol_eq {α : Type} (c : Column) (k : Column → α) : strictCol c k = k c := by
  cases c; simp [strictCol, strictNat_eq]

def forceOps {α : Type} : List Op → (List Op → α) → α
  | [], k => k []
  | o :: os, k => forceOp o fun o' => forceOps os fun os' => k (o' :: os')

theorem forceOps_eq {α : Type} (os : List Op) (k : List Op → α) : forceOps os k = k os := by
  induction os generalizing k with
  | nil => rfl
  | cons o os ih => simp [forceOps, forceOp_eq, ih]

/-- `KSTRIDE ^ n` with `KSTRIDE` in the first argument of `Nat.mul` (avoids kernel peeling `KSTRIDE` on symbolic `n + 1`). -/
def powK : Nat → Nat
  | 0 => 1
  | n + 1 => strictNat (powK n) fun p => Nat.mul KSTRIDE p

theorem powK_eq (n : Nat) : powK n = KSTRIDE ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold powK
    rw [strictNat_eq, ih, Nat.pow_succ, Nat.mul_comm]; rfl

def mapBuildCons (edge bor T : Nat) : BuildListRes → BuildListRes
  | .err => .err
  | .ok m out => .ok m (.cons edge bor T out)

theorem mapBuildCons_eq_ok {e b T : Nat} {r : BuildListRes} {m' : Op} {out : HList}
    (h : mapBuildCons e b T r = .ok m' out) :
    ∃ out1, r = .ok m' out1 ∧ out = .cons e b T out1 := by
  cases r with
  | err => cases h
  | ok mo o => cases h; exact ⟨o, rfl, rfl⟩

def kBuildChunk (pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext : Nat)
    (m : Op) : HList → BuildListRes
  | .nil => .ok m .nil
  | .cons edge _bor T rest =>
    match m with
    | .err => .err
    | .mk mc mf me =>
      match Nat.blt (Nat.add edgeOff edge) (Nat.add (Nat.add cFar me) 2) with
      | true => .err
      | false =>
        let kdot := Nat.mod (Nat.div (Nat.mul T wRev) sPow) KSTRIDE
        let a := Nat.mod (Nat.add (Nat.add qConst kdot) (Nat.mul (Nat.mod mc pow3D1) cWmod)) pow3D1
        match Nat.beq (Nat.mod a pow3D) 0 with
        | false => .err
        | true =>
          let y := Nat.mod (Nat.mul (Nat.div a pow3D) (Nat.add 1 (Nat.mod (Nat.add cFar me) 2))) 3
          match y with
          | 1 =>
            strictNat (Nat.mod (Nat.mul 2 mf) MOD3C) fun mf' =>
            strictNat (Nat.add me 1) fun me' =>
            kBuildChunk pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext (Op.mk mc mf' me') rest
          | 0 =>
            strictNat (Nat.mod (Nat.add mc (Nat.mul 4 mf)) MOD3C) fun mc' =>
            strictNat (Nat.mod (Nat.mul 2 mf) MOD3C) fun mf' =>
            strictNat (Nat.add me 1) fun me' =>
            strictNat (Nat.add T (Nat.mul (Nat.mod mc MODLO) sNext)) fun T' =>
            mapBuildCons me 0 T' (kBuildChunk pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext (Op.mk mc' mf' me') rest)
          | _ =>
            let sub := Nat.sub (Nat.add TWO_MOD3C mc) (Nat.mul 2 mf)
            strictNat (Nat.mod sub MOD3C) fun mc' =>
            strictNat (Nat.add T (Nat.mul (Nat.mod sub MODLO) sNext)) fun T' =>
            mapBuildCons me 1 T' (kBuildChunk pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext (Op.mk mc' mf me) rest)

def kBuildTree (pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext : Nat)
    (m : Op) : HTree → BuildTreeRes
  | .empty => .ok m .empty
  | .leaf hs =>
    match kBuildChunk pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext m hs with
    | .err => .err
    | .ok m' out =>
      forceOp m' fun m' =>
      match out with
      | .nil => .ok m' .empty
      | _ => .ok m' (.leaf out)
  | .node l r =>
    match kBuildTree pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext m l with
    | .err => .err
    | .ok m1 l' =>
      match kBuildTree pow3D pow3D1 cFar cWmod edgeOff qConst wRev sPow sNext m1 r with
      | .err => .err
      | .ok m2 r' => .ok m2 (mkNode l' r')

def runBuildTree (D baseA : Nat) (baseCols : List Column) (cD : Column)
    (aff : List Op) (m : Op) (t : HTree) : BuildTreeRes :=
  strictNat (Nat.pow 3 D) fun pow3D =>
  strictNat (Nat.mul 3 pow3D) fun pow3D1 =>
  strictNat (Nat.mod cD.w pow3D1) fun cWmod =>
  strictNat (Nat.add (edgeBase D baseCols) (lastOp aff).e) fun edgeOff =>
  strictNat (Nat.mod (Nat.add baseA (sumOps baseCols aff)) pow3D1) fun qConst =>
  strictNat (packRevS (affWeights pow3D1 baseCols aff)) fun wRev =>
  strictNat (powK D) fun sPow =>
  strictNat (Nat.mul KSTRIDE sPow) fun sNext =>
  forceOp m fun m =>
  kBuildTree pow3D pow3D1 cD.far cWmod edgeOff qConst wRev sPow sNext m t

theorem div_mod_mul_left (a d k : Nat) (_hd : 0 < d) :
    (a % (k * d)) / d = (a / d) % k := by
  rw [Nat.mul_comm k d, Nat.mod_mul_right_div_self]

theorem kBuildChunk_sound {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff : List Op} {m m' : Op} {hs out : HList}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols)
    (haff_len : aff.length = D + 1) (hm : m.wf) (hhs : hs.valid (D + 1))
    (he : kBuildChunk (3 ^ D) (3 * 3 ^ D) cD.far (cD.w % (3 * 3 ^ D))
            (edgeBase D baseCols + (lastOp aff).e)
            ((baseA + sumOps baseCols aff) % (3 * 3 ^ D))
            (packRevS (affWeights (3 * 3 ^ D) baseCols aff))
            (KSTRIDE ^ D) (KSTRIDE * KSTRIDE ^ D) m hs = .ok m' out) :
    m'.wf ∧ out.valid (D + 2) ∧
    buildSpec D baseA baseCols cD aff m (hs.toSpec (D + 1)) = some (m', out.toSpec (D + 2)) := by
  have hD72 : D + 1 ≤ 72 := by omega
  have h3d : 3 * 3 ^ D = 3 ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdvd : 3 * 3 ^ D ∣ MODLO := by rw [h3d]; exact pow3_dvd_MODLO hD72
  have hposD : 0 < 3 ^ D := Nat.pow_pos (by decide)
  have hpos3D : 0 < 3 * 3 ^ D := by omega
  have hleM : 3 * 3 ^ D ≤ MODLO := Nat.le_of_dvd MODLO_pos hdvd
  have hcb_len : baseCols.length = aff.length := hbw.length.trans haff_len.symm
  have hw_len : (affWeights (3 * 3 ^ D) baseCols aff).length = D + 1 := by
    rw [affWeights_length _ hcb_len, hbw.length]
  have hw_lt : ∀ w ∈ affWeights (3 * 3 ^ D) baseCols aff, w < MODLO :=
    affWeights_lt hleM hpos3D baseCols aff
  have hsNext : KSTRIDE * KSTRIDE ^ D = KSTRIDE ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  induction hs generalizing m m' out with
  | nil => cases he; exact ⟨hm, trivial, rfl⟩
  | cons edge bor T rest ih =>
    rcases hhs with ⟨hbor, hT, hrest⟩
    cases m with
    | err => cases hm
    | mk mc mf me =>
      unfold kBuildChunk at he
      simp only [strictNat_eq] at he
      cases e1 : Nat.blt (Nat.add (edgeBase D baseCols + (lastOp aff).e) edge) (Nat.add (Nat.add cD.far me) 2) with
      | true => rw [e1] at he; cases he
      | false =>
        rw [e1] at he; dsimp only at he
        have hnot_lt : ¬ (edgeBase D baseCols + (lastOp aff).e + edge < cD.far + me + 2) := fun h => by
          have : Nat.blt (Nat.add (edgeBase D baseCols + (lastOp aff).e) edge) (Nat.add (Nat.add cD.far me) 2) = true :=
            (nat_blt_true _ _).mpr h
          rw [this] at e1; cases e1
        -- Establish `a_fast = a_spec % (3 * 3^D)`
        let kdot := (T * packRevS (affWeights (3 * 3 ^ D) baseCols aff) / KSTRIDE ^ D) % KSTRIDE
        let a_fast := ((baseA + sumOps baseCols aff) % (3 * 3 ^ D) + kdot + (mc % (3 * 3 ^ D)) * (cD.w % (3 * 3 ^ D))) % (3 * 3 ^ D)
        let a_spec := baseA + dotAff baseCols aff (unpackS (D + 1) T) + mc * cD.w
        have hkdot : kdot = dotList (unpackS (D + 1) T) (affWeights (3 * 3 ^ D) baseCols aff) :=
          validT_kronDot hD24 hT hw_len hw_lt
        have ha_cong : a_fast = a_spec % (3 * 3 ^ D) := by
          apply Cong.canon _ (Nat.mod_lt _ hpos3D)
          have hdot := dotAff_eq_sumOps_dotList hdvd hcb_len (haff_len.trans (unpackS_length (D + 1) T).symm)
          have h1 : Cong (3 * 3 ^ D) a_fast
              ((baseA + sumOps baseCols aff) + kdot + mc * cD.w) := by
            unfold a_fast
            have hr1 := Cong.reduce (Nat.dvd_refl (3 * 3 ^ D)) (baseA + sumOps baseCols aff)
            have hr2 := (Cong.reduce (Nat.dvd_refl (3 * 3 ^ D)) mc).mul (Cong.reduce (Nat.dvd_refl (3 * 3 ^ D)) cD.w)
            exact (Cong.reduce (Nat.dvd_refl (3 * 3 ^ D)) _).trans ((hr1.plus kdot).add hr2)
          have h2 : Cong (3 * 3 ^ D) (baseA + sumOps baseCols aff + kdot + mc * cD.w) a_spec := by
            unfold a_spec
            rw [hkdot]
            have hr : baseA + sumOps baseCols aff + dotList (unpackS (D + 1) T) (affWeights (3 * 3 ^ D) baseCols aff) + mc * cD.w =
                baseA + (sumOps baseCols aff + dotList (unpackS (D + 1) T) (affWeights (3 * 3 ^ D) baseCols aff)) + mc * cD.w := by omega
            rw [hr]
            exact ((Cong.refl baseA).add hdot.symm).plus (mc * cD.w)
          exact h1.trans h2
        have ha_modD : a_fast % 3 ^ D = a_spec % 3 ^ D := by
          rw [ha_cong, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left (3 ^ D) 3)]
        have ha_div3 : (a_fast / 3 ^ D) % 3 = (a_spec / 3 ^ D) % 3 := by
          rw [ha_cong, div_mod_mul_left a_spec (3 ^ D) 3 hposD, Nat.mod_mod]
        have hy_eq : (a_fast / 3 ^ D * par (cD.far + me)) % 3 = (a_spec / 3 ^ D * par (cD.far + me)) % 3 := by
          rw [Nat.mul_mod, ha_div3, ← Nat.mul_mod]
        cases e2 : Nat.beq (Nat.mod a_fast (3 ^ D)) 0 with
        | false =>
          change (match Nat.beq (Nat.mod a_fast (3 ^ D)) 0 with | false => _ | true => _) = _ at he
          rw [e2] at he; cases he
        | true =>
          change (match Nat.beq (Nat.mod a_fast (3 ^ D)) 0 with | false => _ | true => _) = _ at he
          rw [e2] at he; dsimp only at he
          have ha0 : a_spec % 3 ^ D = 0 := ha_modD.symm.trans ((nat_beq_true _ _).mp e2)
          have hne_bne : ¬ ((a_spec % 3 ^ D != 0) = true) := by simp [ha0]
          let y := (a_fast / 3 ^ D * par (cD.far + me)) % 3
          have hy3 : y < 3 := Nat.mod_lt _ (by decide)
          have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by omega
          have hfit : bor ≤ 1 ∧ (unpackS (D + 1) T).length = D + 1 := ⟨hbor, unpackS_length (D + 1) T⟩
          have hspec_step : buildSpec D baseA baseCols cD aff (Op.mk mc mf me) ((HList.cons edge bor T rest).toSpec (D + 1)) =
              (if (y == 1) = true then buildSpec D baseA baseCols cD aff ((Op.mk mc mf me).pass y) (rest.toSpec (D + 1))
               else Option.map (fun r => (r.1, ⟨me, y / 2, unpackS (D + 1) T ++ [(TWO_MOD3C + mc - y * mf) % MODLO]⟩ :: r.2))
                 (buildSpec D baseA baseCols cD aff ((Op.mk mc mf me).pass y) (rest.toSpec (D + 1)))) := by
            rw [HList.toSpec, buildSpec]
            rw [ite_eq_left hfit]
            change (if edgeBase D baseCols + (lastOp aff).e + edge < cD.far + me + 2 then none else _) = _
            rw [ite_eq_right hnot_lt]
            change (if (a_spec % 3 ^ D != 0) = true then none else _) = _
            rw [ite_eq_right hne_bne]
            let ys := (a_spec / 3 ^ D * par (cD.far + me)) % 3
            change (if (ys == 1) = true then buildSpec D baseA baseCols cD aff ((Op.mk mc mf me).pass ys) (rest.toSpec (D + 1))
                    else Option.map (fun r => (r.1, ⟨me, ys / 2, unpackS (D + 1) T ++ [(TWO_MOD3C + mc - ys * mf) % MODLO]⟩ :: r.2))
                      (buildSpec D baseA baseCols cD aff ((Op.mk mc mf me).pass ys) (rest.toSpec (D + 1)))) = _
            have hys : ys = y := hy_eq.symm
            rw [hys]
          rw [hspec_step]
          rcases hy_cases with hy0 | hy1 | hy2
          · -- `y = 0`
            change (match y with | 1 => _ | 0 => _ | _ => _) = BuildListRes.ok m' out at he
            rw [hy0] at he ⊢
            obtain ⟨out1, erec, rfl⟩ := mapBuildCons_eq_ok he
            have hm0 : (Op.mk mc mf me).pass 0 =
                Op.mk (Nat.mod (Nat.add mc (Nat.mul 4 mf)) MOD3C) (Nat.mod (Nat.mul 2 mf) MOD3C) (Nat.add me 1) := rfl
            have hm0_wf : (Op.mk (Nat.mod (Nat.add mc (Nat.mul 4 mf)) MOD3C) (Nat.mod (Nat.mul 2 mf) MOD3C) (Nat.add me 1)).wf :=
              hm0 ▸ Op.wf_pass 0 hm
            have ⟨hmf_wf, hout1_v, hrec_spec⟩ := ih hm0_wf hrest erec
            have ht0 : (TWO_MOD3C + mc - 0 * mf) % MODLO = mc % MODLO := by
              rw [Nat.zero_mul, Nat.sub_zero]
              have hdiv : MODLO ∣ TWO_MOD3C := by
                rw [TWO_MOD3C_eq]; exact Nat.dvd_mul_left_of_dvd MODLO_dvd_MOD3 2
              rcases hdiv with ⟨q, hq⟩
              rw [hq, Nat.mul_add_mod_self_left]
            have ⟨hT'_v, hT'_unp⟩ := validT_append hT (Nat.mod_lt mc MODLO_pos)
            rw [← hsNext] at hT'_v hT'_unp
            have hT0_eq : Nat.add T (Nat.mul (Nat.mod mc MODLO) (KSTRIDE * KSTRIDE ^ D)) =
                T + mc % MODLO * (KSTRIDE * KSTRIDE ^ D) := rfl
            refine ⟨hmf_wf, ⟨by decide, hT0_eq ▸ hT'_v, hout1_v⟩, ?_⟩
            simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            rw [hm0, hrec_spec, Option.map_some, ht0, HList.toSpec, hT0_eq, hT'_unp]
          · -- `y = 1`
            change (match y with | 1 => _ | 0 => _ | _ => _) = BuildListRes.ok m' out at he
            rw [hy1] at he ⊢
            have hm1 : (Op.mk mc mf me).pass 1 =
                Op.mk mc (Nat.mod (Nat.mul 2 mf) MOD3C) (Nat.add me 1) := rfl
            have hm1_wf : (Op.mk mc (Nat.mod (Nat.mul 2 mf) MOD3C) (Nat.add me 1)).wf :=
              hm1 ▸ Op.wf_pass 1 hm
            have ⟨hmf_wf, hout_v, hrec_spec⟩ := ih hm1_wf hrest he
            refine ⟨hmf_wf, hout_v, ?_⟩
            simp only [show ((1 : Nat) == 1) = true from rfl, ↓reduceIte]
            rw [hm1, hrec_spec]
          · -- `y = 2`
            change (match y with | 1 => _ | 0 => _ | _ => _) = BuildListRes.ok m' out at he
            rw [hy2] at he ⊢
            obtain ⟨out1, erec, rfl⟩ := mapBuildCons_eq_ok he
            have hm2 : (Op.mk mc mf me).pass 2 =
                Op.mk (Nat.mod (Nat.sub (Nat.add TWO_MOD3C mc) (Nat.mul 2 mf)) MOD3C) mf me := rfl
            have hm2_wf : (Op.mk (Nat.mod (Nat.sub (Nat.add TWO_MOD3C mc) (Nat.mul 2 mf)) MOD3C) mf me).wf :=
              hm2 ▸ Op.wf_pass 2 hm
            have ⟨hmf_wf, hout1_v, hrec_spec⟩ := ih hm2_wf hrest erec
            have ⟨hT'_v, hT'_unp⟩ := validT_append hT (Nat.mod_lt (TWO_MOD3C + mc - 2 * mf) MODLO_pos)
            rw [← hsNext] at hT'_v hT'_unp
            have hT2_eq : Nat.add T (Nat.mul (Nat.mod (Nat.sub (Nat.add TWO_MOD3C mc) (Nat.mul 2 mf)) MODLO) (KSTRIDE * KSTRIDE ^ D)) =
                T + (TWO_MOD3C + mc - 2 * mf) % MODLO * (KSTRIDE * KSTRIDE ^ D) := rfl
            refine ⟨hmf_wf, ⟨by decide, hT2_eq ▸ hT'_v, hout1_v⟩, ?_⟩
            simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            rw [hm2, hrec_spec, Option.map_some, HList.toSpec, hT2_eq, hT'_unp]

theorem buildSpec_append {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff : List Op} {m0 m1 m2 : Op} {hs1 hs2 out1 out2 : List SHit}
    (h1 : buildSpec D baseA baseCols cD aff m0 hs1 = some (m1, out1))
    (h2 : buildSpec D baseA baseCols cD aff m1 hs2 = some (m2, out2)) :
    buildSpec D baseA baseCols cD aff m0 (hs1 ++ hs2) = some (m2, out1 ++ out2) := by
  induction hs1 generalizing m0 out1 with
  | nil => cases h1; exact h2
  | cons h hs ih =>
    simp only [List.cons_append]
    unfold buildSpec at h1 ⊢
    split at h1
    · next hfit =>
      rw [ite_eq_left hfit]
      split at h1
      · cases h1
      next hm =>
        rw [ite_eq_right hm]
        dsimp only at h1 ⊢
        split at h1
        · cases h1
        next ha =>
          rw [ite_eq_right ha]
          split at h1
          · next hy1 =>
            rw [ite_eq_left hy1]
            exact ih h1
          · next hyne1 =>
            rw [ite_eq_right hyne1]
            obtain ⟨⟨r1, r2⟩, hrec, hp⟩ := Option.map_eq_some_iff.mp h1
            cases hp
            rw [ih hrec]
            rfl
    · cases h1

theorem kBuildTree_sound {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff : List Op} {m m' : Op} {t t' : HTree}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols)
    (haff_len : aff.length = D + 1) (hm : m.wf) (ht : t.valid (D + 1))
    (he : runBuildTree D baseA baseCols cD aff m t = .ok m' t') :
    m'.wf ∧ t'.valid (D + 2) ∧
    buildSpec D baseA baseCols cD aff m (t.toSpec (D + 1)) = some (m', t'.toSpec (D + 2)) := by
  unfold runBuildTree at he
  simp only [strictNat_eq, forceOp_eq, powK_eq] at he
  change kBuildTree (3 ^ D) (3 * 3 ^ D) cD.far (cD.w % (3 * 3 ^ D))
    (edgeBase D baseCols + (lastOp aff).e)
    ((baseA + sumOps baseCols aff) % (3 * 3 ^ D))
    (packRevS (affWeights (3 * 3 ^ D) baseCols aff))
    (KSTRIDE ^ D) (KSTRIDE * KSTRIDE ^ D) m t = .ok m' t' at he
  induction t generalizing m m' t' with
  | empty => cases he; exact ⟨hm, trivial, rfl⟩
  | leaf hs =>
    unfold kBuildTree at he
    split at he
    · cases he
    next mo out ec =>
      rw [forceOp_eq] at he
      have ⟨hmo, hout, hspec⟩ := kBuildChunk_sound hD24 hbw haff_len hm ht ec
      cases out with
      | nil => cases he; exact ⟨hmo, trivial, hspec⟩
      | cons e b T rest => cases he; exact ⟨hmo, hout, hspec⟩
  | node l r ihl ihr =>
    unfold kBuildTree at he
    split at he
    · cases he
    next m1 l' el =>
      split at he
      · cases he
      next m2 r' er =>
        cases he
        have ⟨hm1, hl', hsp1⟩ := ihl hm ht.1 el
        have ⟨hm2, hr', hsp2⟩ := ihr hm1 ht.2 er
        rw [mkNode_toSpec]; exact ⟨hm2, mkNode_valid hl' hr', buildSpec_append hsp1 hsp2⟩

theorem kBuildTree_trace {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff ops_in ops_out : List Op} {m_in m_out : Op} {len : Nat} {t t' : HTree}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (haff_len : aff.length = D + 1) (haff_wf : ∀ q ∈ aff, q.wf)
    (hin_len : ops_in.length = D + 1) (hout_len : ops_out.length = D + 1)
    (hm_in : m_in.wf) (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (he : runBuildTree D baseA baseCols cD aff m_in t = .ok m_out t') :
    m_out.wf ∧ t'.valid (D + 2) ∧
    TraceOK (D + 1) baseA (baseCols ++ [cD]) (aff ++ [Op.id]) (ops_in ++ [m_in]) (ops_out ++ [m_out]) len (t'.toSpec (D + 2)) := by
  have ⟨hmo, ht', hspec⟩ := kBuildTree_sound hD24 hbw haff_len hm_in ht_v he
  exact ⟨hmo, ht', htr.lift (by omega) hbw hcD haff_len haff_wf hin_len hout_len hm_in hspec⟩

/-! ### Section 4: Fast Materializer (`kMatTree`) for Levels `0..11` -/

def kMatTaps : List Op → Nat → Nat
  | [], _ => 0
  | o :: os, T =>
    strictNat (Nat.mod (Nat.add o.c (Nat.mul o.f (Nat.mod T KSTRIDE))) MODLO) fun t' =>
    strictNat (kMatTaps os (Nat.div T KSTRIDE)) fun rest =>
    Nat.add t' (Nat.mul KSTRIDE rest)

def kMatList (aff : List Op) (eShift : Nat) : HList → HList
  | .nil => .nil
  | .cons edge bor T rest =>
    strictNat (Nat.add edge eShift) fun e' =>
    strictNat (kMatTaps aff T) fun T' =>
    .cons e' bor T' (kMatList aff eShift rest)

def kMatTree (aff : List Op) (eShift : Nat) : HTree → HTree
  | .empty => .empty
  | .leaf hs => .leaf (kMatList aff eShift hs)
  | .node l r => .node (kMatTree aff eShift l) (kMatTree aff eShift r)

theorem kMatTaps_sound (aff : List Op) (T : Nat) :
    ValidT aff.length (kMatTaps aff T) ∧
    unpackS aff.length (kMatTaps aff T) = materializeTaps aff (unpackS aff.length T) := by
  induction aff generalizing T with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    simp only [kMatTaps, strictNat_eq, List.length_cons, unpackS, materializeTaps]
    have ht_lt : (o.c + o.f * (T % KSTRIDE)) % MODLO < MODLO := Nat.mod_lt _ MODLO_pos
    have ht_ltK : (o.c + o.f * (T % KSTRIDE)) % MODLO < KSTRIDE := Nat.lt_trans ht_lt MODLO_lt_KSTRIDE
    have hmod : (Nat.add (Nat.mod (Nat.add o.c (Nat.mul o.f (Nat.mod T KSTRIDE))) MODLO)
                         (Nat.mul KSTRIDE (kMatTaps os (Nat.div T KSTRIDE)))) % KSTRIDE =
                (o.c + o.f * (T % KSTRIDE)) % MODLO := by
      change ((o.c + o.f * (T % KSTRIDE)) % MODLO + KSTRIDE * kMatTaps os (T / KSTRIDE)) % KSTRIDE = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_ltK]
    have hdiv : (Nat.add (Nat.mod (Nat.add o.c (Nat.mul o.f (Nat.mod T KSTRIDE))) MODLO)
                         (Nat.mul KSTRIDE (kMatTaps os (Nat.div T KSTRIDE)))) / KSTRIDE =
                kMatTaps os (T / KSTRIDE) := by
      change ((o.c + o.f * (T % KSTRIDE)) % MODLO + KSTRIDE * kMatTaps os (T / KSTRIDE)) / KSTRIDE = _
      rw [Nat.add_mul_div_left _ _ KSTRIDE_pos, Nat.div_eq_of_lt ht_ltK, Nat.zero_add]
    have ⟨hv, hu⟩ := ih (T / KSTRIDE)
    refine ⟨?_, ?_⟩
    · simp only [ValidT, hmod, hdiv]; exact ⟨ht_lt, hv⟩
    · rw [hmod, hdiv, hu]; rfl

theorem kMatList_sound {D : Nat} {aff : List Op} (haff : aff.length = D + 1) (hs : HList) (hv : hs.valid (D + 1)) :
    (kMatList aff (lastOp aff).e hs).valid (D + 1) ∧
    (kMatList aff (lastOp aff).e hs).toSpec (D + 1) = (hs.toSpec (D + 1)).map (materializeHit aff) := by
  induction hs with
  | nil => exact ⟨trivial, rfl⟩
  | cons edge bor T rest ih =>
    rcases hv with ⟨hbor, _, hrest⟩
    have ⟨hvr, hsr⟩ := ih hrest
    have ⟨hvt, hst⟩ := kMatTaps_sound aff T
    rw [haff] at hvt hst
    simp only [kMatList, strictNat_eq, HList.valid, HList.toSpec, List.map_cons, materializeHit]
    exact ⟨⟨hbor, hvt, hvr⟩, by rw [hst, hsr]; rfl⟩

theorem kMatTree_sound {D : Nat} {aff : List Op} (haff : aff.length = D + 1) (t : HTree) (hv : t.valid (D + 1)) :
    (kMatTree aff (lastOp aff).e t).valid (D + 1) ∧
    (kMatTree aff (lastOp aff).e t).toSpec (D + 1) = (t.toSpec (D + 1)).map (materializeHit aff) := by
  induction t with
  | empty => exact ⟨trivial, rfl⟩
  | leaf hs => exact kMatList_sound haff hs hv
  | node l r ihl ihr =>
    have ⟨hvl, hsl⟩ := ihl hv.1
    have ⟨hvr, hsr⟩ := ihr hv.2
    exact ⟨⟨hvl, hvr⟩, by simp only [kMatTree, HTree.toSpec, List.map_append, hsl, hsr]⟩

theorem kMatTree_trace {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out : List Op} {len : Nat} {t : HTree}
    (haff_len : aff.length = D + 1) (haff_wf : ∀ p ∈ aff, p.wf)
    (hv : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1))) :
    (kMatTree aff (lastOp aff).e t).valid (D + 1) ∧
    TraceOK D baseA baseCols (idOps (D + 1)) ops_in ops_out len ((kMatTree aff (lastOp aff).e t).toSpec (D + 1)) := by
  have ⟨hv', hsp⟩ := kMatTree_sound haff_len t hv
  exact ⟨hv', hsp ▸ htr.materialize haff_len haff_wf⟩

/-! ### Section 5: Fast Direct-Nat Deep Scanner (`kScanCols`, `kScanTree`) & Soundness -/

def kGrow (c : Column) : Column :=
  strictNat (Nat.add c.far 1) fun f =>
  strictNat (Nat.mod (Nat.mul 2 c.w) MOD3C) fun w => ⟨f, w⟩

theorem kGrow_eq (c : Column) : kGrow c = c.grow := by
  unfold kGrow Column.grow; simp only [strictNat_eq]; rw [MOD3C_eq]; rfl

def kScanCols (d edge paid z acc : Nat) : List Column → FScanRes
  | [] => .err
  | c :: cs =>
    match Nat.ble MODLO d with
    | true => .err
    | false =>
      match Nat.blt edge (Nat.add c.far paid) with
      | true => .err
      | false =>
        let m := Nat.mul 3 d
        let t := Nat.mod z m
        match Nat.beq t (Nat.mod c.w m) with
        | true =>
          strictNat (Nat.add c.far 1) fun cf =>
          strictNat (Nat.mod (Nat.mul 2 c.w) MOD3C) fun cw =>
          .ok acc (⟨cf, cw⟩ :: cs)
        | false =>
          match Nat.beq t 0 with
          | true =>
            strictNat (Nat.mod (Nat.add acc (Nat.mul 4 c.w)) MOD3C) fun a =>
            strictNat (Nat.add c.far 1) fun cf =>
            strictNat (Nat.mod (Nat.mul 2 c.w) MOD3C) fun cw =>
            match kScanCols m c.far 0 z a cs with
            | .err => .err
            | .ok r1 r2 => .ok r1 (⟨cf, cw⟩ :: r2)
          | false =>
            match Nat.beq t (Nat.mod (Nat.mul 2 c.w) m) with
            | true =>
              match Nat.blt (Nat.add c.far paid) edge with
              | true =>
                let sub := Nat.mul 2 (Nat.sub MOD3C c.w)
                strictNat (Nat.mod (Nat.add z sub) MODLO) fun b =>
                strictNat (Nat.mod (Nat.add acc sub) MOD3C) fun a =>
                match kScanCols m c.far 1 b a cs with
                | .err => .err
                | .ok r1 r2 => .ok r1 (c :: r2)
              | false => .err
            | false => .err

theorem kScanCols_eq (i edge paid z zSpec acc : Nat) (cs : List Column)
    (hz : z % MODLO = zSpec % MODLO) :
    kScanCols (3 ^ i) edge paid z acc cs = optToFScan (scanCols (3 ^ i) edge paid zSpec acc cs) := by
  induction cs generalizing i edge paid z zSpec acc with
  | nil => rfl
  | cons c cs ih =>
    unfold kScanCols scanCols
    rw [MODLO_eq, MOD3C_eq]
    cases e1 : Nat.ble (3 ^ 72) (3 ^ i) with
    | true =>
      have h1 : 3 ^ 72 ≤ 3 ^ i := (nat_ble_true _ _).mp e1
      rw [ite_eq_left h1]; rfl
    | false =>
      have h1 : ¬ (3 ^ 72 ≤ 3 ^ i) := fun h => by rw [(nat_ble_true _ _).mpr h] at e1; cases e1
      rw [ite_eq_right h1]
      have hi : i + 1 ≤ 72 := pow3_lt_72 h1
      have h3i : 3 * 3 ^ i = 3 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdvd : 3 * 3 ^ i ∣ MODLO := by rw [h3i]; exact pow3_dvd_MODLO hi
      have hzm : z % (3 * 3 ^ i) = zSpec % (3 * 3 ^ i) := by
        rw [← Nat.mod_mod_of_dvd z hdvd, ← Nat.mod_mod_of_dvd zSpec hdvd, hz]
      cases e2 : Nat.blt edge (Nat.add c.far paid) with
      | true =>
        have h2 : edge < c.far + paid := (nat_blt_true _ _).mp e2
        rw [ite_eq_left h2]; rfl
      | false =>
        have h2 : ¬ (edge < c.far + paid) := fun h => by
          have : Nat.blt edge (Nat.add c.far paid) = true := (nat_blt_true _ _).mpr h
          rw [this] at e2; cases e2
        rw [ite_eq_right h2]
        simp only [strictNat_eq]
        change (match Nat.beq (z % (3 * 3 ^ i)) (c.w % (3 * 3 ^ i)) with
                | true => FScanRes.ok acc (⟨c.far + 1, (2 * c.w) % MOD3⟩ :: cs)
                | false =>
                  match Nat.beq (z % (3 * 3 ^ i)) 0 with
                  | true =>
                    match kScanCols (3 * 3 ^ i) c.far 0 z ((acc + 4 * c.w) % MOD3) cs with
                    | FScanRes.err => FScanRes.err
                    | FScanRes.ok r1 r2 => FScanRes.ok r1 (⟨c.far + 1, (2 * c.w) % MOD3⟩ :: r2)
                  | false =>
                    match Nat.beq (z % (3 * 3 ^ i)) ((2 * c.w) % (3 * 3 ^ i)) with
                    | true =>
                      match Nat.blt (Nat.add c.far paid) edge with
                      | true =>
                        match kScanCols (3 * 3 ^ i) c.far 1 ((z + 2 * (MOD3 - c.w)) % (3 ^ 72)) ((acc + 2 * (MOD3 - c.w)) % MOD3) cs with
                        | FScanRes.err => FScanRes.err
                        | FScanRes.ok r1 r2 => FScanRes.ok r1 (c :: r2)
                      | false => FScanRes.err
                    | false => FScanRes.err) = _
        rw [hzm]
        cases e3 : Nat.beq (zSpec % (3 * 3 ^ i)) (c.w % (3 * 3 ^ i)) with
        | true =>
          have h3 : (zSpec % (3 * 3 ^ i) == c.w % (3 * 3 ^ i)) = true := (nat_beq_to_beq _ _).mp e3
          rw [ite_eq_left h3]; rfl
        | false =>
          have h3 : ¬ ((zSpec % (3 * 3 ^ i) == c.w % (3 * 3 ^ i)) = true) := fun h => by
            have : Nat.beq (zSpec % (3 * 3 ^ i)) (c.w % (3 * 3 ^ i)) = true := (nat_beq_to_beq _ _).mpr h
            rw [this] at e3; cases e3
          rw [ite_eq_right h3]
          cases e4 : Nat.beq (zSpec % (3 * 3 ^ i)) 0 with
          | true =>
            have h4 : (zSpec % (3 * 3 ^ i) == 0) = true := (nat_beq_to_beq _ _).mp e4
            rw [ite_eq_left h4]
            rw [h3i, ih (i + 1) c.far 0 z zSpec ((acc + 4 * c.w) % MOD3) hz]
            cases scanCols (3 ^ (i + 1)) c.far 0 zSpec ((acc + 4 * c.w) % MOD3) cs with
            | none => rfl
            | some r => rfl
          | false =>
            have h4 : ¬ ((zSpec % (3 * 3 ^ i) == 0) = true) := fun h => by
              have : Nat.beq (zSpec % (3 * 3 ^ i)) 0 = true := (nat_beq_to_beq _ _).mpr h
              rw [this] at e4; cases e4
            rw [ite_eq_right h4]
            cases e5 : Nat.beq (zSpec % (3 * 3 ^ i)) ((2 * c.w) % (3 * 3 ^ i)) with
            | false =>
              have h5 : ¬ (((zSpec % (3 * 3 ^ i) == (2 * c.w) % (3 * 3 ^ i)) && decide (c.far + paid < edge)) = true) := by
                rw [Bool.and_eq_true]; intro h
                have : Nat.beq (zSpec % (3 * 3 ^ i)) ((2 * c.w) % (3 * 3 ^ i)) = true := (nat_beq_to_beq _ _).mpr h.1
                rw [this] at e5; cases e5
              rw [ite_eq_right h5]; rfl
            | true =>
              cases e6 : Nat.blt (Nat.add c.far paid) edge with
              | false =>
                have h6 : ¬ (c.far + paid < edge) := fun h => by
                  have : Nat.blt (Nat.add c.far paid) edge = true := (nat_blt_true _ _).mpr h
                  rw [this] at e6; cases e6
                have h56 : ¬ (((zSpec % (3 * 3 ^ i) == (2 * c.w) % (3 * 3 ^ i)) && decide (c.far + paid < edge)) = true) := by
                  rw [Bool.and_eq_true, decide_eq_true_eq]; intro h; exact h6 h.2
                rw [ite_eq_right h56]; rfl
              | true =>
                have h6 : c.far + paid < edge := (nat_blt_true _ _).mp e6
                have h56 : ((zSpec % (3 * 3 ^ i) == (2 * c.w) % (3 * 3 ^ i)) && decide (c.far + paid < edge)) = true := by
                  rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(nat_beq_to_beq _ _).mp e5, h6⟩
                rw [ite_eq_left h56]
                have hz' : ((z + 2 * (MOD3 - c.w)) % (3 ^ 72)) % MODLO = ((zSpec + 2 * (MOD3 - c.w)) % MOD3) % MODLO := by
                  rw [← MODLO_eq, Nat.mod_mod, Nat.mod_mod_of_dvd _ MODLO_dvd_MOD3, Nat.add_mod, Nat.add_mod zSpec, hz]
                rw [h3i, ih (i + 1) c.far 1 _ _ _ hz']
                cases scanCols (3 ^ (i + 1)) c.far 1 ((zSpec + 2 * (MOD3 - c.w)) % MOD3) ((acc + 2 * (MOD3 - c.w)) % MOD3) cs with
                | none => rfl
                | some r => rfl

def kScanChunk (pow3D edgeOff qConst wRev sPow : Nat) (res : Nat) (cols : List Column) : HList → FScanRes
  | .nil => .ok res cols
  | .cons edge bor T rest =>
    let kdot := Nat.mod (Nat.div (Nat.mul T wRev) sPow) KSTRIDE
    strictNat (Nat.mod (Nat.add (Nat.add (Nat.mod res MODLO) qConst) kdot) MODLO) fun zLo =>
    match kScanCols pow3D (Nat.add edgeOff edge) bor zLo res cols with
    | .err => .err
    | .ok r1 cs1 => kScanChunk pow3D edgeOff qConst wRev sPow r1 cs1 rest

def kScanTree (pow3D edgeOff qConst wRev sPow : Nat) (res : Nat) (cols : List Column) : HTree → FScanRes
  | .empty => .ok res cols
  | .leaf hs =>
    match kScanChunk pow3D edgeOff qConst wRev sPow res cols hs with
    | .err => .err
    | .ok r1 cs1 => strictNat r1 fun r1 => .ok r1 cs1
  | .node l r =>
    match kScanTree pow3D edgeOff qConst wRev sPow res cols l with
    | .err => .err
    | .ok r1 cs1 => kScanTree pow3D edgeOff qConst wRev sPow r1 cs1 r

def runScanTree (D baseA : Nat) (baseCols : List Column) (aff : List Op) (delta res : Nat)
    (cols : List Column) (t : HTree) : FScanRes :=
  strictNat (Nat.pow 3 D) fun pow3D =>
  strictNat (Nat.add (Nat.add (edgeBase D baseCols) (lastOp aff).e) delta) fun edgeOff =>
  strictNat (pow2modLo 40 delta) fun sMod =>
  strictNat (Nat.mod (Nat.mul (Nat.mod (Nat.add baseA (sumOps baseCols aff)) MODLO) sMod) MODLO) fun qConst =>
  strictNat (packRevS (affWeightsSMod sMod baseCols aff)) fun wRev =>
  strictNat (powK D) fun sPow =>
  strictNat res fun res =>
  kScanTree pow3D edgeOff qConst wRev sPow res cols t

theorem kScanChunk_sound {D baseA : Nat} {baseCols : List Column} {aff : List Op}
    {delta res res' : Nat} {cols cols' : List Column} {hs : HList}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (haff_len : aff.length = D + 1)
    (hhs : hs.valid (D + 1))
    (he : kScanChunk (3 ^ D) (edgeBase D baseCols + (lastOp aff).e + delta)
            (((baseA + sumOps baseCols aff) % MODLO * pow2modLo 40 delta) % MODLO)
            (packRevS (affWeightsDelta delta baseCols aff)) (KSTRIDE ^ D)
            res cols hs = .ok res' cols') :
    scanHitsSpec D baseA baseCols aff delta res cols (hs.toSpec (D + 1)) = some (res', cols') := by
  have hcb_len : baseCols.length = aff.length := hbw.length.trans haff_len.symm
  have hw_len : (affWeightsDelta delta baseCols aff).length = D + 1 := by
    rw [affWeightsDelta_length delta hcb_len, hbw.length]
  have hw_lt : ∀ w ∈ affWeightsDelta delta baseCols aff, w < MODLO :=
    affWeightsDelta_lt delta baseCols aff
  induction hs generalizing res cols with
  | nil => cases he; rfl
  | cons edge bor T rest ih =>
    rcases hhs with ⟨_, hT, hrest⟩
    unfold kScanChunk at he
    simp only [strictNat_eq] at he
    let kdot := (T * packRevS (affWeightsDelta delta baseCols aff) / KSTRIDE ^ D) % KSTRIDE
    let qC := ((baseA + sumOps baseCols aff) % MODLO * pow2modLo 40 delta) % MODLO
    let zLo := (res % MODLO + qC + kdot) % MODLO
    have hkdot : kdot = dotList (unpackS (D + 1) T) (affWeightsDelta delta baseCols aff) :=
      validT_kronDot hD24 hT hw_len hw_lt
    have hz : zLo % MODLO = sourceZSpec baseA baseCols aff delta res ⟨edge, bor, unpackS (D + 1) T⟩ % MODLO := by
      unfold zLo qC sourceZSpec
      rw [Nat.mod_mod, pow2modLo_ok]
      have hdot := dotAff_delta_eq (delta := delta) hcb_len (haff_len.trans (unpackS_length (D + 1) T).symm)
      have hs_cong : Cong MODLO (2 ^ delta % MODLO) (2 ^ delta % MOD3) :=
        (Cong.reduce (Nat.dvd_refl MODLO) _).trans (Cong.reduce MODLO_dvd_MOD3 _).symm
      have hq : Cong MODLO ((baseA + sumOps baseCols aff) % MODLO * (2 ^ delta % MODLO) % MODLO)
          ((baseA + sumOps baseCols aff) * (2 ^ delta % MOD3)) :=
        (Cong.reduce (Nat.dvd_refl MODLO) _).trans
          ((Cong.reduce (Nat.dvd_refl MODLO) _).mul hs_cong)
      have h1 : Cong MODLO (res % MODLO + ((baseA + sumOps baseCols aff) % MODLO * (2 ^ delta % MODLO) % MODLO) + kdot)
          (res + (baseA + sumOps baseCols aff) * (2 ^ delta % MOD3) + kdot) :=
        (((Cong.reduce (Nat.dvd_refl MODLO) res).add hq).plus kdot)
      have h2 : res + (baseA + sumOps baseCols aff) * (2 ^ delta % MOD3) + kdot =
          res + baseA * (2 ^ delta % MOD3) + (sumOps baseCols aff * (2 ^ delta % MOD3) + kdot) := by
        generalize (2 ^ delta % MOD3) = s; grind only
      have h3 : Cong MODLO (res + baseA * (2 ^ delta % MOD3) + (sumOps baseCols aff * (2 ^ delta % MOD3) + kdot))
          (res + (baseA + dotAff baseCols aff (unpackS (D + 1) T)) * (2 ^ delta % MOD3)) := by
        rw [hkdot]
        exact ((Cong.refl _).add hdot.symm).trans (Cong.ofEq (by generalize (2 ^ delta % MOD3) = s; grind only))
      exact Cong.canon ((Cong.reduce (Nat.dvd_refl MODLO) _).trans (h1.trans ((Cong.ofEq h2).trans (h3.trans (Cong.reduce MODLO_dvd_MOD3 _).symm)))) (Nat.mod_lt _ MODLO_pos)
    have hsc := kScanCols_eq D (edgeBase D baseCols + (lastOp aff).e + delta + edge) bor zLo
      (sourceZSpec baseA baseCols aff delta res ⟨edge, bor, unpackS (D + 1) T⟩) res cols hz
    change (match kScanCols (3 ^ D) (edgeBase D baseCols + (lastOp aff).e + delta + edge) bor zLo res cols with
            | FScanRes.err => FScanRes.err | FScanRes.ok r1 cs1 => _) = FScanRes.ok res' cols' at he
    rw [hsc] at he
    cases es : scanCols (3 ^ D) (edgeBase D baseCols + (lastOp aff).e + delta + edge) bor
        (sourceZSpec baseA baseCols aff delta res ⟨edge, bor, unpackS (D + 1) T⟩) res cols with
    | none => rw [es] at he; cases he
    | some r =>
      rw [es] at he
      simp only [optToFScan] at he
      simp only [HList.toSpec, scanHitsSpec, scanOneSpec, es, Option.bind_some]
      exact ih hrest he

theorem kScanTree_sound {D baseA : Nat} {baseCols : List Column} {aff : List Op}
    {delta res res' : Nat} {cols cols' : List Column} {t : HTree}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (haff_len : aff.length = D + 1)
    (ht : t.valid (D + 1))
    (he : runScanTree D baseA baseCols aff delta res cols t = .ok res' cols') :
    scanHitsSpec D baseA baseCols aff delta res cols (t.toSpec (D + 1)) = some (res', cols') := by
  unfold runScanTree at he
  simp only [strictNat_eq, powK_eq] at he
  change kScanTree (3 ^ D) (edgeBase D baseCols + (lastOp aff).e + delta)
    (((baseA + sumOps baseCols aff) % MODLO * pow2modLo 40 delta) % MODLO)
    (packRevS (affWeightsDelta delta baseCols aff)) (KSTRIDE ^ D) res cols t = .ok res' cols' at he
  induction t generalizing res cols res' cols' with
  | empty => cases he; rfl
  | leaf hs =>
    unfold kScanTree at he
    split at he
    · cases he
    next r1 cs1 ec =>
      simp only [strictNat_eq] at he; cases he
      exact kScanChunk_sound hD24 hbw haff_len ht ec
  | node l r ihl ihr =>
    unfold kScanTree at he
    split at he
    · cases he
    next r1 cs1 el =>
      exact scanHitsSpec_append (ihl ht.1 el) (ihr ht.2 he)

theorem runScanTree_steps {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out pref : List Op} {len delta res res' : Nat}
    {active active' inert : List Column} {t : HTree}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols)
    (haff_len : aff.length = D + 1)
    (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (hsh : ShiftOK D baseCols pref)
    (hactive : DeepWf D active) (hinert : DeepWf (D + active.length) inert)
    (hres : res % 3 ^ D = 0)
    (he : runScanTree D baseA baseCols (zipSeq pref aff) delta res active t = .ok res' active') :
    ScalarSteps len
      (mkBank baseA baseCols (zipSeq pref ops_in) delta res (active ++ inert))
      (mkBank baseA baseCols (zipSeq pref ops_out) delta res' (active' ++ inert)) := by
  have hlen_z : (zipSeq pref aff).length = D + 1 := by
    rw [zipSeq_length pref aff (hsh.1.trans haff_len.symm), hsh.1]
  have hscan := kScanTree_sound hD24 hbw hlen_z ht_v he
  exact htr.apply hsh (hactive.append hinert) hres (scanHitsSpec_append_inert hscan)

/-! ### Section 6: Composable Checkers for `H12` Levels, `H15` Shards, and `Work` Shards -/

/-- Check one full level build `D -> D + 1` (3 shifted periods + materialize) for `D = 0..11`. -/
def checkLevelStep (D baseA : Nat) (baseCols : List Column) (cD : Column)
    (cyc : List Op) (m1 m2 m3 : Op) (tIn tOut : HTree) : Bool :=
  let sh1 := cyc
  let sh2 := zipSeq cyc cyc
  match runBuildTree D baseA baseCols cD (idOps (D + 1)) Op.id tIn with
  | .err => false
  | .ok o1 r0 =>
    if !Op.beqFast o1 m1 then false else
    match runBuildTree D baseA baseCols cD sh1 m1 tIn with
    | .err => false
    | .ok o2 r1 =>
      if !Op.beqFast o2 m2 then false else
      match runBuildTree D baseA baseCols cD sh2 m2 tIn with
      | .err => false
      | .ok o3 r2 =>
        if !Op.beqFast o3 m3 then false else
        let m1' := kMatTree (sh1 ++ [Op.id]) (lastOp (sh1 ++ [Op.id])).e r1
        let m2' := kMatTree (sh2 ++ [Op.id]) (lastOp (sh2 ++ [Op.id])).e r2
        HList.beq ((HTree.node (HTree.node r0 m1') m2').toFlat .nil) (tOut.toFlat .nil)

theorem checkLevelStep_sound {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {cyc : List Op} {m1 m2 m3 : Op} {len : Nat} {tIn tOut : HTree}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (hsh : ShiftOK D baseCols cyc) (hvIn : tIn.valid (D + 1))
    (htr : TraceOK D baseA baseCols (idOps (D + 1)) (idOps (D + 1)) cyc len (tIn.toSpec (D + 1)))
    (hchk : checkLevelStep D baseA baseCols cD cyc m1 m2 m3 tIn tOut = true) :
    m3.wf ∧ tOut.valid (D + 2) ∧
    TraceOK (D + 1) baseA (baseCols ++ [cD]) (idOps (D + 2)) (idOps (D + 2))
      (zipSeq cyc (zipSeq cyc cyc) ++ [m3]) (3 * len) (tOut.toSpec (D + 2)) := by
  unfold checkLevelStep at hchk
  dsimp only at hchk
  have hcyc_len : cyc.length = D + 1 := hsh.1
  have hcyc_wf : ∀ p ∈ cyc, p.wf := hsh.2.1
  have hsh2 : ShiftOK D baseCols (zipSeq cyc cyc) := hsh.seq (by omega) hsh
  have hsh2_len : (zipSeq cyc cyc).length = D + 1 := hsh2.1
  have hsh2_wf : ∀ p ∈ zipSeq cyc cyc, p.wf := hsh2.2.1
  have hid_len : (idOps (D + 1)).length = D + 1 := idOps_length (D + 1)
  have hid_wf : ∀ p ∈ idOps (D + 1), p.wf := idOps_wf (D + 1)
  have hid_app : idOps (D + 1) ++ [Op.id] = idOps (D + 2) := by
    have haux : ∀ n, idOps n ++ [Op.id] = idOps (n + 1) := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => simp only [idOps, List.cons_append, ih]
    exact haux (D + 1)
  cases e0 : runBuildTree D baseA baseCols cD (idOps (D + 1)) Op.id tIn with
  | err => rw [e0] at hchk; cases hchk
  | ok o1 r0 =>
    rw [e0] at hchk; dsimp only at hchk
    cases eb1 : Op.beqFast o1 m1 with
    | false => rw [eb1] at hchk; cases hchk
    | true =>
      rw [eb1] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have ho1 : o1 = m1 := Op.beqFast_eq eb1; subst o1
      have ⟨hm1_wf, hr0_v, htr0⟩ :=
        kBuildTree_trace hD24 hbw hcD hid_len hid_wf hid_len hcyc_len Op.wf_id hvIn htr e0
      cases e1 : runBuildTree D baseA baseCols cD cyc m1 tIn with
      | err => rw [e1] at hchk; cases hchk
      | ok o2 r1 =>
        rw [e1] at hchk; dsimp only at hchk
        cases eb2 : Op.beqFast o2 m2 with
        | false => rw [eb2] at hchk; cases hchk
        | true =>
          rw [eb2] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have ho2 : o2 = m2 := Op.beqFast_eq eb2; subst o2
          have htr_sh1 := htr.shift (by omega) hid_wf hid_wf hcyc_wf hsh
          have hz1 : zipSeq cyc (idOps (D + 1)) = cyc := by rw [← hcyc_len]; exact zipSeq_id_right hcyc_wf
          rw [hz1] at htr_sh1
          have ⟨hm2_wf, hr1_v, htr1⟩ :=
            kBuildTree_trace hD24 hbw hcD hcyc_len hcyc_wf hcyc_len hsh2_len hm1_wf hvIn htr_sh1 e1
          cases e2 : runBuildTree D baseA baseCols cD (zipSeq cyc cyc) m2 tIn with
          | err => rw [e2] at hchk; cases hchk
          | ok o3 r2 =>
            rw [e2] at hchk; dsimp only at hchk
            cases eb3 : Op.beqFast o3 m3 with
            | false => rw [eb3] at hchk; cases hchk
            | true =>
              rw [eb3] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
              have ho3 : o3 = m3 := Op.beqFast_eq eb3; subst o3
              have htr_sh2 := htr.shift (by omega) hid_wf hid_wf hcyc_wf hsh2
              have hz2 : zipSeq (zipSeq cyc cyc) (idOps (D + 1)) = zipSeq cyc cyc := by
                rw [← hsh2_len]; exact zipSeq_id_right hsh2_wf
              rw [hz2] at htr_sh2
              have hsh3_len : (zipSeq (zipSeq cyc cyc) cyc).length = D + 1 := by
                rw [zipSeq_length _ _ (hsh2_len.trans hcyc_len.symm), hsh2_len]
              have ⟨hm3_wf, hr2_v, htr2⟩ :=
                kBuildTree_trace hD24 hbw hcD hsh2_len hsh2_wf hsh2_len hsh3_len hm2_wf hvIn htr_sh2 e2
              have haff1_len : (cyc ++ [Op.id]).length = D + 2 := by simp [hcyc_len]
              have haff1_wf : ∀ p ∈ cyc ++ [Op.id], p.wf := fun p hp => by
                rcases List.mem_append.mp hp with h | h
                · exact hcyc_wf p h
                · cases h with | head => exact Op.wf_id | tail _ h' => cases h'
              have haff2_len : (zipSeq cyc cyc ++ [Op.id]).length = D + 2 := by simp [hsh2_len]
              have haff2_wf : ∀ p ∈ zipSeq cyc cyc ++ [Op.id], p.wf := fun p hp => by
                rcases List.mem_append.mp hp with h | h
                · exact hsh2_wf p h
                · cases h with | head => exact Op.wf_id | tail _ h' => cases h'
              have ⟨hm1'_v, htr1'⟩ := kMatTree_trace haff1_len haff1_wf hr1_v htr1
              have ⟨hm2'_v, htr2'⟩ := kMatTree_trace haff2_len haff2_wf hr2_v htr2
              rw [hid_app] at htr0
              have htr01 := htr0.trans (by omega) htr1'
              have htr012 := htr01.trans (by omega) htr2'
              have ⟨htOut_v, htOut_sp⟩ := HTree.eq_of_flat_beq hchk (⟨⟨hr0_v, hm1'_v⟩, hm2'_v⟩ :
                (HTree.node (HTree.node r0 (kMatTree (cyc ++ [Op.id]) (lastOp (cyc ++ [Op.id])).e r1))
                  (kMatTree (zipSeq cyc cyc ++ [Op.id]) (lastOp (zipSeq cyc cyc ++ [Op.id])).e r2)).valid (D + 2))
              have hlen3 : len + len + len = 3 * len := by omega
              have hassoc : zipSeq (zipSeq cyc cyc) cyc = zipSeq cyc (zipSeq cyc cyc) :=
                zipSeq_assoc hcyc_wf hcyc_wf hcyc_wf
              rw [hlen3, hassoc] at htr012
              rw [htOut_sp]
              exact ⟨hm3_wf, htOut_v, htr012⟩

/-- Lifts one branch `d ∈ {0, 1, 2}` from depth `D` to `D + 1`, without `shiftTaps`. -/
def shPow (cyc : List Op) : Nat → List Op
  | 0 => idOps cyc.length
  | 1 => cyc
  | _ => zipSeq cyc cyc

theorem shPow_shiftOK {D : Nat} {baseCols : List Column} {cyc : List Op}
    (hD : D ≤ 72) (hbw : BaseWf D baseCols) (hsh : ShiftOK D baseCols cyc) (d : Nat) :
    ShiftOK D baseCols (shPow cyc d) := by
  match d with
  | 0 => unfold shPow; rw [hsh.1]; exact ShiftOK.id hbw
  | 1 => exact hsh
  | _ + 2 => exact hsh.seq hD hsh

theorem liftBranch_trace {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {aff ops_in ops_out cyc : List Op} {d : Nat} {m_in m_out : Op} {len : Nat} {t t' : HTree}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (hsh : ShiftOK D baseCols cyc)
    (haff_len : aff.length = D + 1) (haff_wf : ∀ p ∈ aff, p.wf)
    (hin_len : ops_in.length = D + 1) (hin_wf : ∀ p ∈ ops_in, p.wf)
    (hout_len : ops_out.length = D + 1) (hout_wf : ∀ p ∈ ops_out, p.wf)
    (hm_in : m_in.wf) (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (he : runBuildTree D baseA baseCols cD (zipSeq (shPow cyc d) aff) m_in t = .ok m_out t') :
    m_out.wf ∧ t'.valid (D + 2) ∧
    (zipSeq (shPow cyc d) aff ++ [Op.id]).length = D + 2 ∧
    (∀ p ∈ zipSeq (shPow cyc d) aff ++ [Op.id], p.wf) ∧
    (zipSeq (shPow cyc d) ops_in ++ [m_in]).length = D + 2 ∧
    (∀ p ∈ zipSeq (shPow cyc d) ops_in ++ [m_in], p.wf) ∧
    (zipSeq (shPow cyc d) ops_out ++ [m_out]).length = D + 2 ∧
    (∀ p ∈ zipSeq (shPow cyc d) ops_out ++ [m_out], p.wf) ∧
    TraceOK (D + 1) baseA (baseCols ++ [cD])
      (zipSeq (shPow cyc d) aff ++ [Op.id])
      (zipSeq (shPow cyc d) ops_in ++ [m_in])
      (zipSeq (shPow cyc d) ops_out ++ [m_out]) len (t'.toSpec (D + 2)) := by
  have hshd := shPow_shiftOK (by omega) hbw hsh d
  have hshd_len := hshd.1
  have hshd_wf := hshd.2.1
  have htr_sh := htr.shift (by omega) haff_wf hin_wf hout_wf hshd
  have hza_len : (zipSeq (shPow cyc d) aff).length = D + 1 := by
    rw [zipSeq_length _ _ (hshd_len.trans haff_len.symm), hshd_len]
  have hzi_len : (zipSeq (shPow cyc d) ops_in).length = D + 1 := by
    rw [zipSeq_length _ _ (hshd_len.trans hin_len.symm), hshd_len]
  have hzo_len : (zipSeq (shPow cyc d) ops_out).length = D + 1 := by
    rw [zipSeq_length _ _ (hshd_len.trans hout_len.symm), hshd_len]
  have hza_wf := zipSeq_wf hshd_wf haff_wf
  have hzi_wf := zipSeq_wf hshd_wf hin_wf
  have hzo_wf := zipSeq_wf hshd_wf hout_wf
  have ⟨hmo, ht', htr'⟩ := kBuildTree_trace hD24 hbw hcD hza_len hza_wf hzi_len hzo_len hm_in ht_v htr_sh he
  have hmem_app : ∀ {xs : List Op} {x : Op}, (∀ p ∈ xs, p.wf) → x.wf → ∀ p ∈ xs ++ [x], p.wf := by
    intro xs x hxs hx p hp
    rcases List.mem_append.mp hp with h | h
    · exact hxs p h
    · cases h with | head => exact hx | tail _ h' => cases h'
  exact ⟨hmo, ht',
    by simp [hza_len], hmem_app hza_wf Op.wf_id,
    by simp [hzi_len], hmem_app hzi_wf hm_in,
    by simp [hzo_len], hmem_app hzo_wf hmo,
    htr'⟩

/-- Scan job for one active block `b` on a fixed depth-`D` leaf trace. -/
structure ScanJob where
  pref : List Op
  delta : Nat
  resIn : Nat
  resOut : Nat
  activeIn : List Column
  activeOut : List Column

def checkScanJob (D baseA : Nat) (baseCols : List Column) (aff : List Op) (t : HTree) (j : ScanJob) : Bool :=
  forceOps (zipSeq j.pref aff) fun affFull =>
  match runScanTree D baseA baseCols affFull j.delta j.resIn j.activeIn t with
  | .err => false
  | .ok r cs => Nat.beq r j.resOut && colsBeqFast cs j.activeOut

def checkScanJobs (D baseA : Nat) (baseCols : List Column) (aff : List Op) (t : HTree) : List ScanJob → Bool
  | [] => true
  | j :: js => checkScanJob D baseA baseCols aff t j && checkScanJobs D baseA baseCols aff t js

def ScanJobOK (D baseA : Nat) (baseCols : List Column) (ops_in ops_out : List Op) (len : Nat) (j : ScanJob) : Prop :=
  ShiftOK D baseCols j.pref →
  DeepWf D j.activeIn →
  j.resIn % 3 ^ D = 0 →
  j.resOut % 3 ^ D = 0 ∧ DeepWf D j.activeOut ∧
  ∀ inert : List Column, DeepWf (D + j.activeIn.length) inert →
    ScalarSteps len
      (mkBank baseA baseCols (zipSeq j.pref ops_in) j.delta j.resIn (j.activeIn ++ inert))
      (mkBank baseA baseCols (zipSeq j.pref ops_out) j.delta j.resOut (j.activeOut ++ inert))

def ScanJobsOK (D baseA : Nat) (baseCols : List Column) (ops_in ops_out : List Op) (len : Nat) : List ScanJob → Prop
  | [] => True
  | j :: js => ScanJobOK D baseA baseCols ops_in ops_out len j ∧ ScanJobsOK D baseA baseCols ops_in ops_out len js

theorem checkScanJob_sound {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out : List Op} {len : Nat} {t : HTree} {j : ScanJob}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (haff_len : aff.length = D + 1)
    (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (hchk : checkScanJob D baseA baseCols aff t j = true) :
    ScanJobOK D baseA baseCols ops_in ops_out len j := by
  intro hsh hact hres
  unfold checkScanJob at hchk
  simp only [forceOps_eq] at hchk
  cases es : runScanTree D baseA baseCols (zipSeq j.pref aff) j.delta j.resIn j.activeIn t with
  | err => rw [es] at hchk; cases hchk
  | ok r cs =>
    rw [es] at hchk; dsimp only at hchk
    obtain ⟨hr, hcs⟩ := Bool.and_eq_true_iff.mp hchk
    have hr' : r = j.resOut := (nat_beq_true _ _).mp hr
    have hcs' : cs = j.activeOut := colsBeqFast_eq hcs
    subst hr'; subst hcs'
    have hlen_z : (zipSeq j.pref aff).length = D + 1 := by
      rw [zipSeq_length j.pref aff (hsh.1.trans haff_len.symm), hsh.1]
    have hscan := kScanTree_sound hD24 hbw hlen_z ht_v es
    have ⟨hr_out, hact_out⟩ := scanHitsSpec_preserves (by omega) hres hact hscan
    refine ⟨hr_out, hact_out, fun inert hinert => ?_⟩
    exact htr.apply hsh (hact.append hinert) hres (scanHitsSpec_append_inert hscan)

theorem checkScanJobs_sound {D baseA : Nat} {baseCols : List Column}
    {aff ops_in ops_out : List Op} {len : Nat} {t : HTree} {js : List ScanJob}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols) (haff_len : aff.length = D + 1)
    (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (hchk : checkScanJobs D baseA baseCols aff t js = true) :
    ScanJobsOK D baseA baseCols ops_in ops_out len js := by
  induction js with
  | nil => trivial
  | cons j js ih =>
    unfold checkScanJobs at hchk
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
    exact ⟨checkScanJob_sound hD24 hbw haff_len ht_v htr h1, ih h2⟩

/-! ### Section 7: Tier-2 Sharded Drivers (`checkLift3` for `H15`, `checkWork6` for `15 -> 21` + Scan) -/

/-- Check 3 consecutive single-branch lifts `D -> D+1 -> D+2 -> D+3` and match output tree `tOut`. -/
def checkLift3 (D baseA : Nat) (baseCols : List Column) (c0 c1 c2 : Column)
    (cyc0 cyc1 cyc2 aff0 : List Op) (d0 d1 d2 : Nat)
    (m0i m0o m1i m1o m2i m2o : Op) (tIn tOut : HTree) : Bool :=
  let aff1 := zipSeq (shPow cyc0 d0) aff0
  match runBuildTree D baseA baseCols c0 aff1 m0i tIn with
  | .err => false
  | .ok o0 t1 =>
    if !Op.beqFast o0 m0o then false else
    let bc1 := baseCols ++ [c0]
    let aff2 := zipSeq (shPow cyc1 d1) (aff1 ++ [Op.id])
    match runBuildTree (D + 1) baseA bc1 c1 aff2 m1i t1 with
    | .err => false
    | .ok o1 t2 =>
      if !Op.beqFast o1 m1o then false else
      let bc2 := bc1 ++ [c1]
      let aff3 := zipSeq (shPow cyc2 d2) (aff2 ++ [Op.id])
      match runBuildTree (D + 2) baseA bc2 c2 aff3 m2i t2 with
      | .err => false
      | .ok o2 t3 =>
        Op.beqFast o2 m2o && HList.beq (t3.toFlat .nil) (tOut.toFlat .nil)

theorem checkLift3_sound {D baseA : Nat} {baseCols : List Column} {c0 c1 c2 : Column}
    {cyc0 cyc1 cyc2 aff0 ops_in ops_out : List Op} {d0 d1 d2 len : Nat}
    {m0i m0o m1i m1o m2i m2o : Op} {tIn tOut : HTree}
    (hD24 : D + 3 ≤ 24) (hbw : BaseWf D baseCols)
    (hc0 : ColWf (3 ^ D) c0) (hc1 : ColWf (3 ^ (D + 1)) c1) (hc2 : ColWf (3 ^ (D + 2)) c2)
    (hsh0 : ShiftOK D baseCols cyc0)
    (hsh1 : ShiftOK (D + 1) (baseCols ++ [c0]) cyc1)
    (hsh2 : ShiftOK (D + 2) ((baseCols ++ [c0]) ++ [c1]) cyc2)
    (haff_len : aff0.length = D + 1) (haff_wf : ∀ p ∈ aff0, p.wf)
    (hin_len : ops_in.length = D + 1) (hin_wf : ∀ p ∈ ops_in, p.wf)
    (hout_len : ops_out.length = D + 1) (hout_wf : ∀ p ∈ ops_out, p.wf)
    (hm0i : m0i.wf) (hm1i : m1i.wf) (hm2i : m2i.wf)
    (htIn_v : tIn.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff0 ops_in ops_out len (tIn.toSpec (D + 1)))
    (hchk : checkLift3 D baseA baseCols c0 c1 c2 cyc0 cyc1 cyc2 aff0 d0 d1 d2 m0i m0o m1i m1o m2i m2o tIn tOut = true) :
    let aff1 := zipSeq (shPow cyc0 d0) aff0
    let aff2 := zipSeq (shPow cyc1 d1) (aff1 ++ [Op.id])
    let aff3 := zipSeq (shPow cyc2 d2) (aff2 ++ [Op.id]) ++ [Op.id]
    let in1 := zipSeq (shPow cyc0 d0) ops_in ++ [m0i]
    let in2 := zipSeq (shPow cyc1 d1) in1 ++ [m1i]
    let in3 := zipSeq (shPow cyc2 d2) in2 ++ [m2i]
    let out1 := zipSeq (shPow cyc0 d0) ops_out ++ [m0o]
    let out2 := zipSeq (shPow cyc1 d1) out1 ++ [m1o]
    let out3 := zipSeq (shPow cyc2 d2) out2 ++ [m2o]
    tOut.valid (D + 4) ∧
    aff3.length = D + 4 ∧ (∀ p ∈ aff3, p.wf) ∧
    in3.length = D + 4 ∧ (∀ p ∈ in3, p.wf) ∧
    out3.length = D + 4 ∧ (∀ p ∈ out3, p.wf) ∧
    TraceOK (D + 3) baseA (((baseCols ++ [c0]) ++ [c1]) ++ [c2]) aff3 in3 out3 len (tOut.toSpec (D + 4)) := by
  unfold checkLift3 at hchk
  dsimp only at hchk
  cases e0 : runBuildTree D baseA baseCols c0 (zipSeq (shPow cyc0 d0) aff0) m0i tIn with
  | err => rw [e0] at hchk; cases hchk
  | ok o0 t1 =>
    rw [e0] at hchk; dsimp only at hchk
    cases eb0 : Op.beqFast o0 m0o with
    | false => rw [eb0] at hchk; cases hchk
    | true =>
      rw [eb0] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have ho0 : o0 = m0o := Op.beqFast_eq eb0; subst o0
      obtain ⟨_, ht1_v, ha1_l, ha1_w, hi1_l, hi1_w, ho1_l, ho1_w, htr1⟩ :=
        liftBranch_trace (by omega) hbw hc0 hsh0 haff_len haff_wf hin_len hin_wf hout_len hout_wf hm0i htIn_v htr e0
      have hbw1 := hbw.append hc0
      cases e1 : runBuildTree (D + 1) baseA (baseCols ++ [c0]) c1
          (zipSeq (shPow cyc1 d1) (zipSeq (shPow cyc0 d0) aff0 ++ [Op.id])) m1i t1 with
      | err => rw [e1] at hchk; cases hchk
      | ok o1 t2 =>
        rw [e1] at hchk; dsimp only at hchk
        cases eb1 : Op.beqFast o1 m1o with
        | false => rw [eb1] at hchk; cases hchk
        | true =>
          rw [eb1] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have ho1 : o1 = m1o := Op.beqFast_eq eb1; subst o1
          obtain ⟨_, ht2_v, ha2_l, ha2_w, hi2_l, hi2_w, ho2_l, ho2_w, htr2⟩ :=
            liftBranch_trace (by omega) hbw1 hc1 hsh1 ha1_l ha1_w hi1_l hi1_w ho1_l ho1_w hm1i ht1_v htr1 e1
          have hbw2 := hbw1.append hc1
          cases e2 : runBuildTree (D + 2) baseA ((baseCols ++ [c0]) ++ [c1]) c2
              (zipSeq (shPow cyc2 d2) (zipSeq (shPow cyc1 d1) (zipSeq (shPow cyc0 d0) aff0 ++ [Op.id]) ++ [Op.id])) m2i t2 with
          | err => rw [e2] at hchk; cases hchk
          | ok o2 t3 =>
            rw [e2] at hchk; dsimp only at hchk
            obtain ⟨eb2, ebt⟩ := Bool.and_eq_true_iff.mp hchk
            have ho2 : o2 = m2o := Op.beqFast_eq eb2; subst o2
            obtain ⟨_, ht3_v, ha3_l, ha3_w, hi3_l, hi3_w, ho3_l, ho3_w, htr3⟩ :=
              liftBranch_trace (by omega) hbw2 hc2 hsh2 ha2_l ha2_w hi2_l hi2_w ho2_l ho2_w hm2i ht2_v htr2 e2
            have ⟨htOut_v, htOut_sp⟩ := HTree.eq_of_flat_beq ebt ht3_v
            rw [← htOut_sp] at htr3
            exact ⟨htOut_v, ha3_l, ha3_w, hi3_l, hi3_w, ho3_l, ho3_w, htr3⟩

/-- One `(d21)` leaf branch inside a `(d20)` branch. -/
structure LeafBranch where
  d : Nat
  mIn : Op
  mOut : Op
  jobs : List ScanJob

/-- One `(d20)` branch containing its `d21` leaf branches. -/
structure MidBranch where
  d : Nat
  mIn : Op
  mOut : Op
  leaves : List LeafBranch

def checkLeafBranch (D baseA : Nat) (baseCols : List Column) (cD : Column)
    (cyc aff : List Op) (t : HTree) (lb : LeafBranch) : Bool :=
  forceOps (zipSeq (shPow cyc lb.d) aff) fun aff' =>
  match runBuildTree D baseA baseCols cD aff' lb.mIn t with
  | .err => false
  | .ok o t' =>
    if !Op.beqFast o lb.mOut then false else
    checkScanJobs (D + 1) baseA (baseCols ++ [cD]) (aff' ++ [Op.id]) t' lb.jobs

def checkLeafBranches (D baseA : Nat) (baseCols : List Column) (cD : Column)
    (cyc aff : List Op) (t : HTree) : List LeafBranch → Bool
  | [] => true
  | lb :: lbs => checkLeafBranch D baseA baseCols cD cyc aff t lb &&
                 checkLeafBranches D baseA baseCols cD cyc aff t lbs

def checkMidBranch (D baseA : Nat) (baseCols : List Column) (c0 c1 : Column)
    (cyc0 cyc1 aff : List Op) (t : HTree) (mb : MidBranch) : Bool :=
  forceOps (zipSeq (shPow cyc0 mb.d) aff) fun aff' =>
  match runBuildTree D baseA baseCols c0 aff' mb.mIn t with
  | .err => false
  | .ok o t' =>
    if !Op.beqFast o mb.mOut then false else
    checkLeafBranches (D + 1) baseA (baseCols ++ [c0]) c1 cyc1 (aff' ++ [Op.id]) t' mb.leaves

def checkMidBranches (D baseA : Nat) (baseCols : List Column) (c0 c1 : Column)
    (cyc0 cyc1 aff : List Op) (t : HTree) : List MidBranch → Bool
  | [] => true
  | mb :: mbs => checkMidBranch D baseA baseCols c0 c1 cyc0 cyc1 aff t mb &&
                 checkMidBranches D baseA baseCols c0 c1 cyc0 cyc1 aff t mbs

/-- Complete Tier-2 `(g, c)` work unit:
    Lifts `H15_c` along `g = (d16, d17, d18, d19)` (`4` single-branch lifts),
    then expands `d20 ∈ {0,1,2}` × `d21 ∈ {0,1,2}` and checks all active `ScanJob`s. -/
def checkWork6 (D baseA : Nat) (baseCols : List Column) (c0 c1 c2 c3 c4 c5 : Column)
    (cyc0 cyc1 cyc2 cyc3 cyc4 cyc5 aff0 : List Op)
    (d0 d1 d2 d3 : Nat)
    (m0i m0o m1i m1o m2i m2o m3i m3o : Op)
    (tIn : HTree) (mbs : List MidBranch) : Bool :=
  forceOps (zipSeq (shPow cyc0 d0) aff0) fun a0 =>
  match runBuildTree D baseA baseCols c0 a0 m0i tIn with
  | .err => false
  | .ok o0 t1 =>
    if !Op.beqFast o0 m0o then false else
    let bc1 := baseCols ++ [c0]
    forceOps (zipSeq (shPow cyc1 d1) (a0 ++ [Op.id])) fun a1 =>
    match runBuildTree (D + 1) baseA bc1 c1 a1 m1i t1 with
    | .err => false
    | .ok o1 t2 =>
      if !Op.beqFast o1 m1o then false else
      let bc2 := bc1 ++ [c1]
      forceOps (zipSeq (shPow cyc2 d2) (a1 ++ [Op.id])) fun a2 =>
      match runBuildTree (D + 2) baseA bc2 c2 a2 m2i t2 with
      | .err => false
      | .ok o2 t3 =>
        if !Op.beqFast o2 m2o then false else
        let bc3 := bc2 ++ [c2]
        forceOps (zipSeq (shPow cyc3 d3) (a2 ++ [Op.id])) fun a3 =>
        match runBuildTree (D + 3) baseA bc3 c3 a3 m3i t3 with
        | .err => false
        | .ok o3 t4 =>
          if !Op.beqFast o3 m3o then false else
          checkMidBranches (D + 4) baseA (bc3 ++ [c3]) c4 c5 cyc4 cyc5 (a3 ++ [Op.id]) t4 mbs

def LeafBranchesOK (D baseA : Nat) (baseCols : List Column) (cD : Column)
    (cyc ops_in ops_out : List Op) (len : Nat) : List LeafBranch → Prop
  | [] => True
  | lb :: lbs =>
    (lb.mIn.wf →
      ScanJobsOK (D + 1) baseA (baseCols ++ [cD])
        (zipSeq (shPow cyc lb.d) ops_in ++ [lb.mIn])
        (zipSeq (shPow cyc lb.d) ops_out ++ [lb.mOut]) len lb.jobs) ∧
    LeafBranchesOK D baseA baseCols cD cyc ops_in ops_out len lbs

def MidBranchesOK (D baseA : Nat) (baseCols : List Column) (c0 c1 : Column)
    (cyc0 cyc1 ops_in ops_out : List Op) (len : Nat) : List MidBranch → Prop
  | [] => True
  | mb :: mbs =>
    (mb.mIn.wf →
      LeafBranchesOK (D + 1) baseA (baseCols ++ [c0]) c1 cyc1
        (zipSeq (shPow cyc0 mb.d) ops_in ++ [mb.mIn])
        (zipSeq (shPow cyc0 mb.d) ops_out ++ [mb.mOut]) len mb.leaves) ∧
    MidBranchesOK D baseA baseCols c0 c1 cyc0 cyc1 ops_in ops_out len mbs

theorem MidBranchesOK.reops {D baseA : Nat} {baseCols : List Column} {c0 c1 : Column}
    {cyc0 cyc1 in1 out1 in2 out2 : List Op} {len : Nat} {mbs : List MidBranch}
    (h : MidBranchesOK D baseA baseCols c0 c1 cyc0 cyc1 in1 out1 len mbs)
    (h1 : in1 = in2) (h2 : out1 = out2) :
    MidBranchesOK D baseA baseCols c0 c1 cyc0 cyc1 in2 out2 len mbs := h1 ▸ h2 ▸ h

theorem checkLeafBranches_sound {D baseA : Nat} {baseCols : List Column} {cD : Column}
    {cyc aff ops_in ops_out : List Op} {len : Nat} {t : HTree} {lbs : List LeafBranch}
    (hD24 : D + 2 ≤ 24) (hbw : BaseWf D baseCols) (hcD : ColWf (3 ^ D) cD)
    (hsh : ShiftOK D baseCols cyc)
    (haff_len : aff.length = D + 1) (haff_wf : ∀ p ∈ aff, p.wf)
    (hin_len : ops_in.length = D + 1) (hin_wf : ∀ p ∈ ops_in, p.wf)
    (hout_len : ops_out.length = D + 1) (hout_wf : ∀ p ∈ ops_out, p.wf)
    (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (hchk : checkLeafBranches D baseA baseCols cD cyc aff t lbs = true) :
    LeafBranchesOK D baseA baseCols cD cyc ops_in ops_out len lbs := by
  induction lbs with
  | nil => trivial
  | cons lb lbs ih =>
    unfold checkLeafBranches at hchk
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
    refine ⟨?_, ih h2⟩
    intro hmIn
    unfold checkLeafBranch at h1
    simp only [forceOps_eq] at h1
    cases eb : runBuildTree D baseA baseCols cD (zipSeq (shPow cyc lb.d) aff) lb.mIn t with
    | err => rw [eb] at h1; cases h1
    | ok o t' =>
      rw [eb] at h1; dsimp only at h1
      cases ebo : Op.beqFast o lb.mOut with
      | false => rw [ebo] at h1; cases h1
      | true =>
        rw [ebo] at h1; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        have ho : o = lb.mOut := Op.beqFast_eq ebo; subst o
        obtain ⟨_, ht'_v, ha_l, _, _, _, _, _, htr'⟩ :=
          liftBranch_trace (by omega) hbw hcD hsh haff_len haff_wf hin_len hin_wf hout_len hout_wf hmIn ht_v htr eb
        exact checkScanJobs_sound (by omega) (hbw.append hcD) ha_l ht'_v htr' h1

theorem checkMidBranches_sound {D baseA : Nat} {baseCols : List Column} {c0 c1 : Column}
    {cyc0 cyc1 aff ops_in ops_out : List Op} {len : Nat} {t : HTree} {mbs : List MidBranch}
    (hD24 : D + 3 ≤ 24) (hbw : BaseWf D baseCols)
    (hc0 : ColWf (3 ^ D) c0) (hc1 : ColWf (3 ^ (D + 1)) c1)
    (hsh0 : ShiftOK D baseCols cyc0) (hsh1 : ShiftOK (D + 1) (baseCols ++ [c0]) cyc1)
    (haff_len : aff.length = D + 1) (haff_wf : ∀ p ∈ aff, p.wf)
    (hin_len : ops_in.length = D + 1) (hin_wf : ∀ p ∈ ops_in, p.wf)
    (hout_len : ops_out.length = D + 1) (hout_wf : ∀ p ∈ ops_out, p.wf)
    (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff ops_in ops_out len (t.toSpec (D + 1)))
    (hchk : checkMidBranches D baseA baseCols c0 c1 cyc0 cyc1 aff t mbs = true) :
    MidBranchesOK D baseA baseCols c0 c1 cyc0 cyc1 ops_in ops_out len mbs := by
  induction mbs with
  | nil => trivial
  | cons mb mbs ih =>
    unfold checkMidBranches at hchk
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
    refine ⟨?_, ih h2⟩
    intro hmIn
    unfold checkMidBranch at h1
    simp only [forceOps_eq] at h1
    cases eb : runBuildTree D baseA baseCols c0 (zipSeq (shPow cyc0 mb.d) aff) mb.mIn t with
    | err => rw [eb] at h1; cases h1
    | ok o t' =>
      rw [eb] at h1; dsimp only at h1
      cases ebo : Op.beqFast o mb.mOut with
      | false => rw [ebo] at h1; cases h1
      | true =>
        rw [ebo] at h1; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        have ho : o = mb.mOut := Op.beqFast_eq ebo; subst o
        obtain ⟨_, ht'_v, ha_l, ha_w, hi_l, hi_w, ho_l, ho_w, htr'⟩ :=
          liftBranch_trace (by omega) hbw hc0 hsh0 haff_len haff_wf hin_len hin_wf hout_len hout_wf hmIn ht_v htr eb
        exact checkLeafBranches_sound (by omega) (hbw.append hc0) hc1 hsh1 ha_l ha_w hi_l hi_w ho_l ho_w ht'_v htr' h1

theorem checkWork6_sound {D baseA : Nat} {baseCols : List Column} {c0 c1 c2 c3 c4 c5 : Column}
    {cyc0 cyc1 cyc2 cyc3 cyc4 cyc5 aff0 ops_in ops_out : List Op}
    {d0 d1 d2 d3 len : Nat}
    {m0i m0o m1i m1o m2i m2o m3i m3o : Op}
    {tIn : HTree} {mbs : List MidBranch}
    (hD24 : D + 7 ≤ 24) (hbw : BaseWf D baseCols)
    (hc0 : ColWf (3 ^ D) c0) (hc1 : ColWf (3 ^ (D + 1)) c1)
    (hc2 : ColWf (3 ^ (D + 2)) c2) (hc3 : ColWf (3 ^ (D + 3)) c3)
    (hc4 : ColWf (3 ^ (D + 4)) c4) (hc5 : ColWf (3 ^ (D + 5)) c5)
    (hsh0 : ShiftOK D baseCols cyc0)
    (hsh1 : ShiftOK (D + 1) (baseCols ++ [c0]) cyc1)
    (hsh2 : ShiftOK (D + 2) ((baseCols ++ [c0]) ++ [c1]) cyc2)
    (hsh3 : ShiftOK (D + 3) (((baseCols ++ [c0]) ++ [c1]) ++ [c2]) cyc3)
    (hsh4 : ShiftOK (D + 4) ((((baseCols ++ [c0]) ++ [c1]) ++ [c2]) ++ [c3]) cyc4)
    (hsh5 : ShiftOK (D + 5) (((((baseCols ++ [c0]) ++ [c1]) ++ [c2]) ++ [c3]) ++ [c4]) cyc5)
    (haff_len : aff0.length = D + 1) (haff_wf : ∀ p ∈ aff0, p.wf)
    (hin_len : ops_in.length = D + 1) (hin_wf : ∀ p ∈ ops_in, p.wf)
    (hout_len : ops_out.length = D + 1) (hout_wf : ∀ p ∈ ops_out, p.wf)
    (hm0i : m0i.wf) (hm1i : m1i.wf) (hm2i : m2i.wf) (hm3i : m3i.wf)
    (htIn_v : tIn.valid (D + 1))
    (htr : TraceOK D baseA baseCols aff0 ops_in ops_out len (tIn.toSpec (D + 1)))
    (hchk : checkWork6 D baseA baseCols c0 c1 c2 c3 c4 c5 cyc0 cyc1 cyc2 cyc3 cyc4 cyc5 aff0
              d0 d1 d2 d3 m0i m0o m1i m1o m2i m2o m3i m3o tIn mbs = true) :
    let in1 := zipSeq (shPow cyc0 d0) ops_in ++ [m0i]
    let in2 := zipSeq (shPow cyc1 d1) in1 ++ [m1i]
    let in3 := zipSeq (shPow cyc2 d2) in2 ++ [m2i]
    let in4 := zipSeq (shPow cyc3 d3) in3 ++ [m3i]
    let out1 := zipSeq (shPow cyc0 d0) ops_out ++ [m0o]
    let out2 := zipSeq (shPow cyc1 d1) out1 ++ [m1o]
    let out3 := zipSeq (shPow cyc2 d2) out2 ++ [m2o]
    let out4 := zipSeq (shPow cyc3 d3) out3 ++ [m3o]
    MidBranchesOK (D + 4) baseA ((((baseCols ++ [c0]) ++ [c1]) ++ [c2]) ++ [c3]) c4 c5 cyc4 cyc5 in4 out4 len mbs := by
  unfold checkWork6 at hchk
  simp only [forceOps_eq] at hchk
  cases e0 : runBuildTree D baseA baseCols c0 (zipSeq (shPow cyc0 d0) aff0) m0i tIn with
  | err => rw [e0] at hchk; cases hchk
  | ok o0 t1 =>
    rw [e0] at hchk; dsimp only at hchk
    cases eb0 : Op.beqFast o0 m0o with
    | false => rw [eb0] at hchk; cases hchk
    | true =>
      rw [eb0] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have ho0 : o0 = m0o := Op.beqFast_eq eb0; subst o0
      obtain ⟨_, ht1_v, ha1_l, ha1_w, hi1_l, hi1_w, ho1_l, ho1_w, htr1⟩ :=
        liftBranch_trace (by omega) hbw hc0 hsh0 haff_len haff_wf hin_len hin_wf hout_len hout_wf hm0i htIn_v htr e0
      have hbw1 := hbw.append hc0
      cases e1 : runBuildTree (D + 1) baseA (baseCols ++ [c0]) c1
          (zipSeq (shPow cyc1 d1) (zipSeq (shPow cyc0 d0) aff0 ++ [Op.id])) m1i t1 with
      | err => rw [e1] at hchk; cases hchk
      | ok o1 t2 =>
        rw [e1] at hchk; dsimp only at hchk
        cases eb1 : Op.beqFast o1 m1o with
        | false => rw [eb1] at hchk; cases hchk
        | true =>
          rw [eb1] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have ho1 : o1 = m1o := Op.beqFast_eq eb1; subst o1
          obtain ⟨_, ht2_v, ha2_l, ha2_w, hi2_l, hi2_w, ho2_l, ho2_w, htr2⟩ :=
            liftBranch_trace (by omega) hbw1 hc1 hsh1 ha1_l ha1_w hi1_l hi1_w ho1_l ho1_w hm1i ht1_v htr1 e1
          have hbw2 := hbw1.append hc1
          cases e2 : runBuildTree (D + 2) baseA ((baseCols ++ [c0]) ++ [c1]) c2
              (zipSeq (shPow cyc2 d2) (zipSeq (shPow cyc1 d1) (zipSeq (shPow cyc0 d0) aff0 ++ [Op.id]) ++ [Op.id])) m2i t2 with
          | err => rw [e2] at hchk; cases hchk
          | ok o2 t3 =>
            rw [e2] at hchk; dsimp only at hchk
            cases eb2 : Op.beqFast o2 m2o with
            | false => rw [eb2] at hchk; cases hchk
            | true =>
              rw [eb2] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
              have ho2 : o2 = m2o := Op.beqFast_eq eb2; subst o2
              obtain ⟨_, ht3_v, ha3_l, ha3_w, hi3_l, hi3_w, ho3_l, ho3_w, htr3⟩ :=
                liftBranch_trace (by omega) hbw2 hc2 hsh2 ha2_l ha2_w hi2_l hi2_w ho2_l ho2_w hm2i ht2_v htr2 e2
              have hbw3 := hbw2.append hc2
              cases e3 : runBuildTree (D + 3) baseA (((baseCols ++ [c0]) ++ [c1]) ++ [c2]) c3
                  (zipSeq (shPow cyc3 d3) (zipSeq (shPow cyc2 d2) (zipSeq (shPow cyc1 d1) (zipSeq (shPow cyc0 d0) aff0 ++ [Op.id]) ++ [Op.id]) ++ [Op.id])) m3i t3 with
              | err => rw [e3] at hchk; cases hchk
              | ok o3 t4 =>
                rw [e3] at hchk; dsimp only at hchk
                cases eb3 : Op.beqFast o3 m3o with
                | false => rw [eb3] at hchk; cases hchk
                | true =>
                  rw [eb3] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                  have ho3 : o3 = m3o := Op.beqFast_eq eb3; subst o3
                  obtain ⟨_, ht4_v, ha4_l, ha4_w, hi4_l, hi4_w, ho4_l, ho4_w, htr4⟩ :=
                    liftBranch_trace (by omega) hbw3 hc3 hsh3 ha3_l ha3_w hi3_l hi3_w ho3_l ho3_w hm3i ht3_v htr3 e3
                  exact checkMidBranches_sound (by omega) (hbw3.append hc3) hc4 hc5 hsh4 hsh5
                    ha4_l ha4_w hi4_l hi4_w ho4_l ho4_w ht4_v htr4 hchk

/-- Seed depth-0 trace `H0` (2 root steps). -/
def H0Tree : HTree :=
  .leaf (.cons 0 0 0 (.cons 2 0 8 .nil))

theorem H0Tree_valid : H0Tree.valid 1 := by
  refine ⟨by decide, ?_, by decide, ?_, trivial⟩
  · refine ⟨by decide +kernel, rfl⟩
  · refine ⟨by decide +kernel, rfl⟩

theorem H0Tree_trace (baseA : Nat) (r0 : Column) :
    TraceOK 0 baseA [r0] (idOps 1) (idOps 1) [Op.root.seq Op.root] 2 (H0Tree.toSpec 1) := by
  have h1 := TraceOK.step0 baseA r0 Op.id Op.wf_id
  have h2 := TraceOK.step0 baseA r0 Op.root Op.wf_root
  rw [Op.seq_id_left Op.wf_root] at h1
  have h12 := h1.trans (by decide) h2
  have hsp : [⟨Op.id.e, 0, [Op.id.c % MODLO]⟩] ++ [⟨Op.root.e, 0, [Op.root.c % MODLO]⟩] = H0Tree.toSpec 1 := by
    change [SHit.mk 0 0 [0 % MODLO], SHit.mk 2 0 [8 % MODLO]] = [SHit.mk 0 0 [0 % KSTRIDE], SHit.mk 2 0 [8 % KSTRIDE]]
    rw [show 0 % MODLO = 0 by decide +kernel, show 8 % MODLO = 8 by decide +kernel,
        show 0 % KSTRIDE = 0 by decide +kernel, show 8 % KSTRIDE = 8 by decide +kernel]
  rw [hsp] at h12
  exact h12

end Seven.ShardedCal

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
