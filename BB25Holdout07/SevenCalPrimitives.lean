/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenScalarSoundness
public import BB25Holdout07.SevenSplice

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenCalPrimitives`

Constants and fast primitives for the calendar checkers. `MOD3C`, `TWO_MOD3C`, `MODLO` and `KSTRIDE`
are literal values of `MOD3`, `2 * MOD3`, `3^72` and of the stride that packs several residues into
one `Nat`; `MOD3C_eq`, `TWO_MOD3C_eq`, `MODLO_eq` and `KSTRIDE_bound` identify them. `ScalarSteps`
is the run relation of the scalar checker, and `fScalarStep`, `fScalarPow2`, `fScalarBin` and
`fScalarCheck` are versions that return `Except`-style results and are cheap under `decide +kernel`,
with soundness `fScalarBin_sound` and `fScalarCheck_lifts`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.ShardedCal
open Seven Seven.Counter Seven.Calendar

/-! ### Section 1: Exact Precomputed Moduli & ScalarSteps Bridge -/

def MOD3C : Nat := 2248196586272044059213853793611548797861625119632120060285731800677963702203390889858568718333526752332901198907548842668747559086663107287625721818070915638085147532143687888829289
def TWO_MOD3C : Nat := 4496393172544088118427707587223097595723250239264240120571463601355927404406781779717137436667053504665802397815097685337495118173326214575251443636141831276170295064287375777658578
def MODLO : Nat := 22528399544939174411840147874772641
def KSTRIDE : Nat := 55213970774324510299478046898216203619608871777363092441300193790394368

theorem MOD3C_eq : MOD3C = MOD3 := by
  change MOD3C = BASE ^ 21
  have h1 : MOD3C = BASE ^ 10 * (BASE ^ 11) := by decide +kernel
  rw [h1, ← Nat.pow_add]

theorem TWO_MOD3C_eq : TWO_MOD3C = 2 * MOD3 := by
  rw [← MOD3C_eq]; decide +kernel

theorem MODLO_eq : MODLO = 3 ^ 72 := by decide +kernel
theorem MODLO_base : MODLO = BASE ^ 4 := by decide +kernel
theorem MODLO_pos : 0 < MODLO := by decide +kernel
theorem KSTRIDE_pos : 0 < KSTRIDE := by decide +kernel

theorem MODLO_dvd_MOD3 : MODLO ∣ MOD3 := by
  rw [MODLO_base]
  change BASE ^ 4 ∣ BASE ^ 21
  exact Nat.pow_dvd_pow BASE (by decide)

theorem KSTRIDE_bound : 24 * (MODLO * MODLO) < KSTRIDE := by decide +kernel

theorem pow3_dvd_MODLO {i : Nat} (hi : i ≤ 72) : 3 ^ i ∣ MODLO := by
  rw [MODLO_eq]
  exact Nat.pow_dvd_pow 3 hi

theorem pow3_lt_72 {i : Nat} (h : ¬ (3 ^ 72 ≤ 3 ^ i)) : i + 1 ≤ 72 := by
  by_cases hi : 72 ≤ i
  · exact False.elim (h (Nat.pow_le_pow_right (by decide) hi))
  · omega

inductive ScalarSteps : Nat → Bank → Bank → Prop where
  | refl (x : Bank) : ScalarSteps 0 x x
  | step {n : Nat} {x y z : Bank} :
      scalarStep x = some y → ScalarSteps n y z → ScalarSteps (n + 1) x z

theorem ScalarSteps.trans {m n : Nat} {x y z : Bank}
    (h1 : ScalarSteps m x y) (h2 : ScalarSteps n y z) : ScalarSteps (m + n) x z := by
  induction h1 with
  | refl => rw [Nat.zero_add]; exact h2
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h2)

theorem ScalarSteps.run_sound {n : Nat} {x y : Bank} {xs : BankRows}
    (hx : Represents x xs) (h : ScalarSteps n x y) :
    ∃ ys, Represents y ys ∧ Lifts xs ys := by
  induction h generalizing xs with
  | refl => exact ⟨xs, hx, fun p hp => ⟨p, hp, .refl _⟩⟩
  | step hs _ ih =>
    obtain ⟨zs, hz, l1⟩ := scalar_sound hx hs
    obtain ⟨ys, hy, l2⟩ := ih hz
    exact ⟨ys, hy, l1.trans l2⟩

theorem scalarSteps_lifts {n : Nat} {xs ys : BankRows} {r : Bank}
    (hx : Suitable xs) (hy : Suitable ys)
    (h : ScalarSteps n (Bank.ofRows xs) r) (hm : r.matches (Bank.ofRows ys) = true) :
    Lifts xs ys := by
  obtain ⟨zs, hz, l⟩ := h.run_sound (ofRows_rep hx)
  rw [matches_unique hz (ofRows_rep hy) hm] at l
  exact l

/-! ### Section 2: Direct-Nat Fast Scalar Stepper (Tier 0) -/

inductive FScanRes where
  | ok (acc : Nat) (cols : List Column)
  | err

inductive FBankRes where
  | ok (b : Bank)
  | err

def optToFScan : Option (Nat × List Column) → FScanRes
  | none => .err
  | some (a, cs) => .ok a cs

def optToFBank : Option Bank → FBankRes
  | none => .err
  | some b => .ok b

def fGrow (c : Column) : Column :=
  ⟨Nat.add c.far 1, Nat.mod (Nat.mul 2 c.w) MOD3C⟩

theorem fGrow_eq (c : Column) : fGrow c = c.grow := by
  unfold fGrow Column.grow; rw [MOD3C_eq]; rfl

theorem nat_beq_true (a b : Nat) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem nat_beq_to_beq (a b : Nat) : Nat.beq a b = true ↔ (a == b) = true := by
  rw [Nat.beq_eq, beq_iff_eq]
theorem nat_ble_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem nat_blt_true (a b : Nat) : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

def fScanCols (d edge paid z acc : Nat) : List Column → FScanRes
  | [] => .err
  | c :: cs =>
    match Nat.ble MODLO d with
    | true => .err
    | false =>
      match Nat.blt edge (Nat.add c.far paid) with
      | true => .err
      | false =>
        strictNat (Nat.mul 3 d) fun m =>
        strictNat (Nat.mod z m) fun t =>
        match Nat.beq t (Nat.mod c.w m) with
        | true => .ok acc (fGrow c :: cs)
        | false =>
          match Nat.beq t 0 with
          | true =>
            strictNat (Nat.mod (Nat.add acc (Nat.mul 4 c.w)) MOD3C) fun a =>
            match fScanCols m c.far 0 z a cs with
            | .err => .err
            | .ok r1 r2 => .ok r1 (fGrow c :: r2)
          | false =>
            match Nat.beq t (Nat.mod (Nat.mul 2 c.w) m) with
            | true =>
              match Nat.blt (Nat.add c.far paid) edge with
              | true =>
                strictNat (Nat.mul 2 (Nat.sub MOD3C c.w)) fun sub =>
                strictNat (Nat.mod (Nat.add z sub) MOD3C) fun b =>
                strictNat (Nat.mod (Nat.add acc sub) MOD3C) fun a =>
                match fScanCols m c.far 1 b a cs with
                | .err => .err
                | .ok r1 r2 => .ok r1 (c :: r2)
              | false => .err
            | false => .err

theorem fScanCols_eq (d edge paid z acc : Nat) (cs : List Column) :
    fScanCols d edge paid z acc cs = optToFScan (scanCols d edge paid z acc cs) := by
  induction cs generalizing d edge paid z acc with
  | nil => rfl
  | cons c cs ih =>
    unfold fScanCols scanCols
    rw [MODLO_eq, MOD3C_eq]
    cases e1 : Nat.ble (3 ^ 72) d with
    | true =>
      have h1 : 3 ^ 72 ≤ d := (nat_ble_true _ _).mp e1
      rw [ite_eq_left h1]; rfl
    | false =>
      have h1 : ¬ (3 ^ 72 ≤ d) := fun h => by rw [(nat_ble_true _ _).mpr h] at e1; cases e1
      rw [ite_eq_right h1]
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
        cases e3 : Nat.beq (Nat.mod z (Nat.mul 3 d)) (Nat.mod c.w (Nat.mul 3 d)) with
        | true =>
          have h3 : (z % (3 * d) == c.w % (3 * d)) = true := (nat_beq_to_beq _ _).mp e3
          rw [ite_eq_left h3, fGrow_eq]; rfl
        | false =>
          have h3 : ¬ ((z % (3 * d) == c.w % (3 * d)) = true) := fun h => by
            have : Nat.beq (Nat.mod z (Nat.mul 3 d)) (Nat.mod c.w (Nat.mul 3 d)) = true := (nat_beq_to_beq _ _).mpr h
            rw [this] at e3; cases e3
          rw [ite_eq_right h3]
          cases e4 : Nat.beq (Nat.mod z (Nat.mul 3 d)) 0 with
          | true =>
            have h4 : (z % (3 * d) == 0) = true := (nat_beq_to_beq _ _).mp e4
            rw [ite_eq_left h4]
            rw [ih, fGrow_eq]
            cases scanCols (3 * d) c.far 0 z ((acc + 4 * c.w) % MOD3) cs with
            | none => rfl
            | some r => rfl
          | false =>
            have h4 : ¬ ((z % (3 * d) == 0) = true) := fun h => by
              have : Nat.beq (Nat.mod z (Nat.mul 3 d)) 0 = true := (nat_beq_to_beq _ _).mpr h
              rw [this] at e4; cases e4
            rw [ite_eq_right h4]
            cases e5 : Nat.beq (Nat.mod z (Nat.mul 3 d)) (Nat.mod (Nat.mul 2 c.w) (Nat.mul 3 d)) with
            | false =>
              have h5 : ¬ (((z % (3 * d) == (2 * c.w) % (3 * d)) && decide (c.far + paid < edge)) = true) := by
                rw [Bool.and_eq_true]; intro h
                have : Nat.beq (Nat.mod z (Nat.mul 3 d)) (Nat.mod (Nat.mul 2 c.w) (Nat.mul 3 d)) = true := (nat_beq_to_beq _ _).mpr h.1
                rw [this] at e5; cases e5
              rw [ite_eq_right h5]; rfl
            | true =>
              cases e6 : Nat.blt (Nat.add c.far paid) edge with
              | false =>
                have h6 : ¬ (c.far + paid < edge) := fun h => by
                  have : Nat.blt (Nat.add c.far paid) edge = true := (nat_blt_true _ _).mpr h
                  rw [this] at e6; cases e6
                have h56 : ¬ (((z % (3 * d) == (2 * c.w) % (3 * d)) && decide (c.far + paid < edge)) = true) := by
                  rw [Bool.and_eq_true, decide_eq_true_eq]; intro h; exact h6 h.2
                rw [ite_eq_right h56]; rfl
              | true =>
                have h6 : c.far + paid < edge := (nat_blt_true _ _).mp e6
                have h56 : ((z % (3 * d) == (2 * c.w) % (3 * d)) && decide (c.far + paid < edge)) = true := by
                  rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(nat_beq_to_beq _ _).mp e5, h6⟩
                rw [ite_eq_left h56]
                dsimp only
                rw [ih]
                cases scanCols (3 * d) c.far 1 ((z + 2 * (MOD3 - c.w)) % MOD3) ((acc + 2 * (MOD3 - c.w)) % MOD3) cs with
                | none => rfl
                | some r => rfl

def fScalarStep (p : Bank) : FBankRes :=
  strictNat (Nat.mod (Nat.add p.a (Nat.mul 8 p.root.w)) MOD3C) fun a =>
  match fScanCols 1 (Nat.add p.root.far 1) 0 p.a a p.cols with
  | .err => .err
  | .ok r1 r2 => .ok ⟨r1, fGrow (fGrow p.root), r2⟩

theorem fScalarStep_eq (p : Bank) : fScalarStep p = optToFBank (scalarStep p) := by
  unfold fScalarStep scalarStep
  rw [MOD3C_eq]
  simp only [strictNat_eq]
  rw [fScanCols_eq, fGrow_eq, fGrow_eq]
  cases scanCols 1 (p.root.far + 1) 0 p.a ((p.a + 8 * p.root.w) % MOD3) p.cols with
  | none => rfl
  | some r => rfl

def fScalarPow2 : Nat → Bank → FBankRes
  | 0, b => fScalarStep b
  | k + 1, b =>
    match fScalarPow2 k b with
    | .err => .err
    | .ok b1 => fScalarPow2 k b1

theorem fScalarPow2_sound (k : Nat) (x y : Bank) (h : fScalarPow2 k x = .ok y) :
    ScalarSteps (2 ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    rw [fScalarPow2, fScalarStep_eq] at h
    cases e : scalarStep x with
    | none => rw [e] at h; cases h
    | some z =>
      rw [e] at h; cases h
      exact .step e (.refl _)
  | succ k ih =>
    rw [fScalarPow2] at h
    cases e : fScalarPow2 k x with
    | err => rw [e] at h; cases h
    | ok mid =>
      rw [e] at h
      have h1 := ih x mid e
      have h2 := ih mid y h
      have hs := h1.trans h2
      have hp : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hp] at hs
      exact hs

/-- Run exact `n` scalar steps using binary decomposition (recursion depth <= 32). -/
def fScalarBin (fuel n : Nat) (b : Bank) : FBankRes :=
  match fuel with
  | 0 => if Nat.beq n 0 then .ok b else .err
  | k + 1 =>
    match Nat.beq n 0 with
    | true => .ok b
    | false =>
      let pow := Nat.pow 2 k
      match Nat.ble pow n with
      | true =>
        match fScalarPow2 k b with
        | .err => .err
        | .ok b1 => fScalarBin k (Nat.sub n pow) b1
      | false => fScalarBin k n b

theorem fScalarBin_sound (fuel n : Nat) (x y : Bank) (h : fScalarBin fuel n x = .ok y) :
    ScalarSteps n x y := by
  induction fuel generalizing n x y with
  | zero =>
    unfold fScalarBin at h
    cases e : Nat.beq n 0 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h; cases h
      have hn : n = 0 := (nat_beq_true _ _).mp e
      subst hn; exact .refl _
  | succ k ih =>
    unfold fScalarBin at h
    cases e0 : Nat.beq n 0 with
    | true =>
      rw [e0] at h; cases h
      have hn : n = 0 := (nat_beq_true _ _).mp e0
      subst hn; exact .refl _
    | false =>
      rw [e0] at h
      dsimp only at h
      cases e1 : Nat.ble (Nat.pow 2 k) n with
      | false =>
        rw [e1] at h
        exact ih n x y h
      | true =>
        rw [e1] at h
        have hle : 2 ^ k ≤ n := (nat_ble_true _ _).mp e1
        cases e2 : fScalarPow2 k x with
        | err => rw [e2] at h; cases h
        | ok mid =>
          rw [e2] at h
          have h1 := fScalarPow2_sound k x mid e2
          have h2 := ih (n - 2 ^ k) mid y h
          have hs := h1.trans h2
          have hadd : 2 ^ k + (n - 2 ^ k) = n := Nat.add_sub_of_le hle
          rw [hadd] at hs
          exact hs

def fScalarCheck (fuel n : Nat) (x y : Bank) : Bool :=
  match fScalarBin fuel n x with
  | .err => false
  | .ok r => r.matches y

theorem fScalarCheck_lifts {fuel n : Nat} {xs ys : BankRows}
    (hx : Suitable xs) (hy : Suitable ys)
    (h : fScalarCheck fuel n (Bank.ofRows xs) (Bank.ofRows ys) = true) :
    Lifts xs ys := by
  unfold fScalarCheck at h
  cases e : fScalarBin fuel n (Bank.ofRows xs) with
  | err => rw [e] at h; cases h
  | ok r =>
    rw [e] at h
    exact scalarSteps_lifts hx hy (fScalarBin_sound fuel n _ _ e) h

/-! ### Section 3: Kronecker Packing & `kronDot_eq` -/

def packS : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul KSTRIDE (packS xs))

def packRevS (xs : List Nat) : Nat := packS xs.reverse

def dotList : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def polyScale (c : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => (c * b) :: polyScale c bs

def polyAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

def getD0 : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getD0 xs k

theorem packS_polyScale (c : Nat) (bs : List Nat) :
    packS (polyScale c bs) = c * packS bs := by
  induction bs with
  | nil => simp [polyScale, packS]
  | cons b bs ih =>
    simp only [polyScale, packS, ih]
    change c * b + KSTRIDE * (c * packS bs) = c * (b + KSTRIDE * packS bs)
    rw [Nat.mul_add, Nat.mul_left_comm KSTRIDE c]

theorem packS_polyAdd (xs ys : List Nat) :
    packS (polyAdd xs ys) = packS xs + packS ys := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, packS]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAdd, packS]
    | cons y ys =>
      simp only [polyAdd, packS, ih]
      change x + y + KSTRIDE * (packS xs + packS ys) = (x + KSTRIDE * packS xs) + (y + KSTRIDE * packS ys)
      rw [Nat.mul_add]; omega

theorem packS_polyMul (xs ys : List Nat) :
    packS (polyMul xs ys) = packS xs * packS ys := by
  induction xs with
  | nil => simp [polyMul, packS]
  | cons x xs ih =>
    simp only [polyMul, packS_polyAdd, packS_polyScale, packS, ih]
    change x * packS ys + (0 + KSTRIDE * (packS xs * packS ys)) = (x + KSTRIDE * packS xs) * packS ys
    rw [Nat.zero_add, Nat.add_mul, Nat.mul_assoc]

theorem packS_extract (cs : List Nat) (hbound : ∀ c ∈ cs, c < KSTRIDE) (k : Nat) :
    (packS cs / KSTRIDE ^ k) % KSTRIDE = getD0 cs k := by
  induction k generalizing cs with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one]
    cases cs with
    | nil => simp [packS, getD0]
    | cons c cs =>
      simp only [packS, getD0]
      change (c + KSTRIDE * packS cs) % KSTRIDE = c
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hbound c (List.Mem.head _))]
  | succ k ih =>
    cases cs with
    | nil =>
      simp only [packS, getD0, Nat.zero_div, Nat.zero_mod]
    | cons c cs =>
      simp only [packS, getD0]
      have hlt : c < KSTRIDE := hbound c (List.Mem.head _)
      have hdiv : (c + KSTRIDE * packS cs) / KSTRIDE ^ (k + 1) = packS cs / KSTRIDE ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (KSTRIDE ^ k) KSTRIDE, ← Nat.div_div_eq_div_mul]
        have h1 : (c + KSTRIDE * packS cs) / KSTRIDE = packS cs := by
          rw [Nat.add_mul_div_left _ _ KSTRIDE_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        rw [h1]
      change (c + KSTRIDE * packS cs) / KSTRIDE ^ (k + 1) % KSTRIDE = _
      rw [hdiv]
      exact ih cs (fun x hx => hbound x (List.Mem.tail _ hx))

theorem getD0_polyAdd (xs ys : List Nat) (k : Nat) :
    getD0 (polyAdd xs ys) k = getD0 xs k + getD0 ys k := by
  induction xs generalizing ys k with
  | nil => simp [polyAdd, getD0]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAdd, getD0]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k => exact ih ys k

theorem getD0_polyScale (c : Nat) (bs : List Nat) (k : Nat) :
    getD0 (polyScale c bs) k = c * getD0 bs k := by
  induction bs generalizing k with
  | nil => simp [polyScale, getD0]
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem getD0_le (ys : List Nat) (B : Nat) (hy : ∀ y ∈ ys, y < B) (k : Nat) :
    getD0 ys k ≤ B := by
  induction ys generalizing k with
  | nil => simp [getD0]
  | cons y ys ihy =>
    cases k with
    | zero => exact Nat.le_of_lt (hy y (List.Mem.head _))
    | succ k => exact ihy (fun a ha => hy a (List.Mem.tail _ ha)) k

theorem getD0_polyMul_bound (xs ys : List Nat) (B : Nat)
    (hx : ∀ x ∈ xs, x < B) (hy : ∀ y ∈ ys, y < B) (k : Nat) :
    getD0 (polyMul xs ys) k ≤ xs.length * (B * B) := by
  induction xs generalizing k with
  | nil => simp [polyMul, getD0]
  | cons x xs ih =>
    simp only [polyMul, getD0_polyAdd, getD0_polyScale, List.length_cons]
    have hx0 : x < B := hx x (List.Mem.head _)
    have hrest : ∀ a ∈ xs, a < B := fun a ha => hx a (List.Mem.tail _ ha)
    have h1 : x * getD0 ys k ≤ B * B :=
      Nat.mul_le_mul (Nat.le_of_lt hx0) (getD0_le ys B hy k)
    cases k with
    | zero =>
      simp only [getD0, Nat.add_zero]
      have hge : 1 * (B * B) ≤ (xs.length + 1) * (B * B) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    | succ k =>
      simp only [getD0]
      have h2 := ih hrest k
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem mem_getD0 (cs : List Nat) (c : Nat) (h : c ∈ cs) : ∃ k, getD0 cs k = c := by
  induction cs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ hm =>
      obtain ⟨k, hk⟩ := ih hm
      exact ⟨k + 1, hk⟩

theorem getD0_append_left (xs ys : List Nat) (k : Nat) (hk : k < xs.length) :
    getD0 (xs ++ ys) k = getD0 xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, getD0]
      exact ih k (by rw [List.length_cons] at hk; omega)

theorem getD0_append_right (xs ys : List Nat) (k : Nat) :
    getD0 (xs ++ ys) (xs.length + k) = getD0 ys k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.succ_add, List.cons_append, getD0]
    exact ih

theorem getD0_reverse_last (b : Nat) (bs : List Nat) :
    getD0 (bs.reverse ++ [b]) bs.length = b := by
  have h := getD0_append_right bs.reverse [b] 0
  rw [List.length_reverse, Nat.add_zero] at h
  exact h

theorem getD0_polyMul_rev (ts ws : List Nat) (hlen : ts.length = ws.length) :
    ∀ k, ts.length = k + 1 → getD0 (polyMul ts ws.reverse) k = dotList ts ws := by
  induction ts generalizing ws with
  | nil => intro k hk; simp at hk
  | cons t ts ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      intro k hk
      simp only [List.length_cons] at hlen hk
      have hlen' : ts.length = ws.length := by omega
      have hk' : ts.length = k := by omega
      simp only [polyMul, List.reverse_cons, getD0_polyAdd, getD0_polyScale, dotList]
      have hhead : getD0 (ws.reverse ++ [w]) k = w := by
        rw [← hk', hlen']
        exact getD0_reverse_last w ws
      rw [hhead]
      cases k with
      | zero =>
        have hts : ts = [] := List.eq_nil_of_length_eq_zero hk'
        have hws : ws = [] := List.eq_nil_of_length_eq_zero (hlen'.symm.trans hk')
        subst hts; subst hws; rfl
      | succ k' =>
        simp only [getD0]
        have htail : getD0 (polyMul ts (ws.reverse ++ [w])) k' = getD0 (polyMul ts ws.reverse) k' := by
          clear hhead hk
          have hsub : ∀ (xs a b : List Nat) (m : Nat), m < a.length →
              getD0 (polyMul xs (a ++ b)) m = getD0 (polyMul xs a) m := by
            intro xs
            induction xs with
            | nil => intros; rfl
            | cons x xs ihx =>
              intro a b m hm
              simp only [polyMul, getD0_polyAdd, getD0_polyScale]
              rw [getD0_append_left a b m hm]
              cases m with
              | zero => rfl
              | succ m' =>
                simp only [getD0]
                rw [ihx a b m' (by omega)]
          apply hsub ts ws.reverse [w] k'
          rw [List.length_reverse]; omega
        rw [htail, ih ws hlen' k' hk']

theorem kronDot_eq (ts ws : List Nat) (j : Nat)
    (ht : ts.length = j + 1) (hw : ws.length = j + 1) (hj : j + 1 ≤ 24)
    (ht_lt : ∀ x ∈ ts, x < MODLO) (hw_lt : ∀ w ∈ ws, w < MODLO) :
    (packS ts * packRevS ws / KSTRIDE ^ j) % KSTRIDE = dotList ts ws := by
  unfold packRevS
  rw [← packS_polyMul]
  have hrev_lt : ∀ w ∈ ws.reverse, w < MODLO := by
    intro w hm
    exact hw_lt w (List.mem_reverse.mp hm)
  have hbound : ∀ c ∈ polyMul ts ws.reverse, c < KSTRIDE := by
    intro c hc
    obtain ⟨k, rfl⟩ := mem_getD0 _ c hc
    have h1 := getD0_polyMul_bound ts ws.reverse MODLO ht_lt hrev_lt k
    rw [ht] at h1
    have h2 : (j + 1) * (MODLO * MODLO) ≤ 24 * (MODLO * MODLO) :=
      Nat.mul_le_mul_right _ hj
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) KSTRIDE_bound
  rw [packS_extract _ hbound j]
  exact getD0_polyMul_rev ts ws (ht.trans hw.symm) j ht

theorem packS_append_one (ts : List Nat) (x : Nat) :
    packS (ts ++ [x]) = packS ts + x * KSTRIDE ^ ts.length := by
  induction ts with
  | nil => simp [packS]
  | cons a ts ih =>
    simp only [List.cons_append, packS, ih, List.length_cons, Nat.pow_succ]
    change a + KSTRIDE * (packS ts + x * KSTRIDE ^ ts.length) = (a + KSTRIDE * packS ts) + x * (KSTRIDE ^ ts.length * KSTRIDE)
    rw [Nat.mul_add, Nat.mul_left_comm KSTRIDE x, Nat.mul_comm KSTRIDE (KSTRIDE ^ ts.length)]
    omega

end Seven.ShardedCal

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
