/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenCalExec

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenCalBridge`

Bridges from the checkers to `Lifts`. `checkScalarBridge` and `checkScalarActive` check a run of
scalar steps on the active columns of a bank, and `closeInterval_active` turns such a run into
`Lifts` of the whole bank. `checkCalStep` and `scanJobOK_step` do the same for a calendar scan.
`bankBeqFast`, `mkBank_eq_mkBank` and the related lemmas compare banks without touching the inert
columns, the columns beyond the first `K` active ones.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven.ShardedCal
open Seven Seven.Counter Seven.Calendar

/-! ### Active/Inert Bridges for Scalar Stepping, `Bank.ofRows`, and Interval Closure -/

theorem fScalarStep_inert {a a' : Nat} {root root' : Column} {active active' : List Column}
    (h : fScalarStep ⟨a, root, active⟩ = .ok ⟨a', root', active'⟩) (inert : List Column) :
    scalarStep ⟨a, root, active ++ inert⟩ = some ⟨a', root', active' ++ inert⟩ := by
  rw [fScalarStep_eq] at h
  cases es : scalarStep ⟨a, root, active⟩ with
  | none => rw [es] at h; cases h
  | some b =>
    rw [es] at h; cases h
    unfold scalarStep at es ⊢
    simp only [strictNat_eq] at es ⊢
    obtain ⟨⟨r1, r2⟩, hsc, hp⟩ := Option.map_eq_some_iff.mp es
    cases hp
    rw [scanCols_append _ _ _ _ _ active inert hsc]
    rfl

theorem fScalarPow2_inert (k : Nat) {a a' : Nat} {root root' : Column} {active active' : List Column}
    (h : fScalarPow2 k ⟨a, root, active⟩ = .ok ⟨a', root', active'⟩) (inert : List Column) :
    ScalarSteps (2 ^ k) ⟨a, root, active ++ inert⟩ ⟨a', root', active' ++ inert⟩ := by
  induction k generalizing a root active a' root' active' with
  | zero =>
    exact .step (fScalarStep_inert h inert) (.refl _)
  | succ k ih =>
    unfold fScalarPow2 at h
    cases e1 : fScalarPow2 k ⟨a, root, active⟩ with
    | err => rw [e1] at h; cases h
    | ok mid =>
      rw [e1] at h; dsimp only at h
      rcases mid with ⟨am, rm, cm⟩
      have h1 := ih e1
      have h2 := ih h
      have hs := h1.trans h2
      have hp : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hp] at hs
      exact hs

theorem fScalarBin_inert (fuel n : Nat) {a a' : Nat} {root root' : Column} {active active' : List Column}
    (h : fScalarBin fuel n ⟨a, root, active⟩ = .ok ⟨a', root', active'⟩) (inert : List Column) :
    ScalarSteps n ⟨a, root, active ++ inert⟩ ⟨a', root', active' ++ inert⟩ := by
  induction fuel generalizing n a root active a' root' active' with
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
      rw [e0] at h; dsimp only at h; cases h
      have hn : n = 0 := (nat_beq_true _ _).mp e0
      subst hn; exact .refl _
    | false =>
      rw [e0] at h; dsimp only at h
      cases e1 : Nat.ble (Nat.pow 2 k) n with
      | false =>
        rw [e1] at h; dsimp only at h
        exact ih n h
      | true =>
        rw [e1] at h; dsimp only at h
        have hle : 2 ^ k ≤ n := (nat_ble_true _ _).mp e1
        cases e2 : fScalarPow2 k ⟨a, root, active⟩ with
        | err => rw [e2] at h; cases h
        | ok mid =>
          rw [e2] at h; dsimp only at h
          rcases mid with ⟨am, rm, cm⟩
          have h1 := fScalarPow2_inert k e2 inert
          have h2 := ih (n - 2 ^ k) h
          have hs := h1.trans h2
          have hadd : 2 ^ k + (n - 2 ^ k) = n := Nat.add_sub_of_le hle
          rw [hadd] at hs
          exact hs

theorem DeepWf.drop {D : Nat} {cs : List Column} (h : DeepWf D cs) (n : Nat) :
    DeepWf (D + n) (cs.drop n) := by
  induction n generalizing D cs with
  | zero => simpa using h
  | succ k ih =>
    cases cs with
    | nil => trivial
    | cons c cs =>
      have := ih h.2
      simpa only [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1] using this

theorem bank_ofRows_deepWf (xs : BankRows) (k : Nat) :
    DeepWf k ((Bank.ofRows xs).cols.drop k) := by
  have h0 : DeepWf 0 (Bank.ofRows xs).cols := by
    rw [bank_eq]
    exact cols_deepWf 0 xs
  simpa only [Nat.zero_add] using h0.drop k

theorem mkBank_append_inert {baseA : Nat} {baseCols : List Column} {ops : List Op}
    (delta res : Nat) (active inert : List Column)
    (hbw : baseCols ≠ []) (hops : ops ≠ []) :
    mkBank baseA baseCols ops delta res (active ++ inert) =
    ⟨(mkBank baseA baseCols ops delta res active).a,
     (mkBank baseA baseCols ops delta res active).root,
     (mkBank baseA baseCols ops delta res active).cols ++ inert⟩ := by
  cases baseCols with
  | nil => exact False.elim (hbw rfl)
  | cons r0 cs =>
    cases ops with
    | nil => exact False.elim (hops rfl)
    | cons op0 os =>
      unfold mkBank
      simp only [List.append_assoc]

def bankBeqFast (x y : Bank) : Bool :=
  Nat.beq x.a y.a && Nat.beq x.root.far y.root.far && Nat.beq x.root.w y.root.w && colsBeqFast x.cols y.cols

theorem bankBeqFast_eq {x y : Bank} (h : bankBeqFast x y = true) : x = y := by
  rcases x with ⟨xa, ⟨xrf, xrw⟩, xcs⟩
  rcases y with ⟨ya, ⟨yrf, yrw⟩, ycs⟩
  unfold bankBeqFast at h
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  dsimp only at h1 h2 h3 h4
  rw [(nat_beq_true _ _).mp h1, (nat_beq_true _ _).mp h2, (nat_beq_true _ _).mp h3, colsBeqFast_eq h4]

def checkSuitable (xs : BankRows) : Bool :=
  validRows xs && Nat.ble 73 xs.length && Nat.ble xs.length 378

theorem checkSuitable_sound {xs : BankRows} (h : checkSuitable xs = true) : Suitable xs := by
  unfold checkSuitable at h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  exact ⟨h1, (nat_ble_true _ _).mp h2, (nat_ble_true _ _).mp h3⟩

/-- Fast scalar check on `K` active columns (leaves `cols.drop K` inert). -/
def checkScalarActive (fuel n K : Nat) (xs ys : BankRows) : Bool :=
  let bx := Bank.ofRows xs
  let act := bx.cols.take K
  let inert := bx.cols.drop K
  match fScalarBin fuel n ⟨bx.a, bx.root, act⟩ with
  | .err => false
  | .ok r => Bank.matches ⟨r.a, r.root, r.cols ++ inert⟩ (Bank.ofRows ys)

theorem checkScalarActive_lifts {fuel n K : Nat} {xs ys : BankRows}
    (hx : checkSuitable xs = true) (hy : checkSuitable ys = true)
    (h : checkScalarActive fuel n K xs ys = true) : Lifts xs ys := by
  unfold checkScalarActive at h
  dsimp only at h
  cases eb : fScalarBin fuel n ⟨(Bank.ofRows xs).a, (Bank.ofRows xs).root, (Bank.ofRows xs).cols.take K⟩ with
  | err => rw [eb] at h; cases h
  | ok r =>
    rw [eb] at h; dsimp only at h
    rcases r with ⟨ra, rr, rcs⟩
    have hst := fScalarBin_inert fuel n eb ((Bank.ofRows xs).cols.drop K)
    have hbx : (⟨(Bank.ofRows xs).a, (Bank.ofRows xs).root,
                (Bank.ofRows xs).cols.take K ++ (Bank.ofRows xs).cols.drop K⟩ : Bank) = Bank.ofRows xs := by
      rw [List.take_append_drop]
    rw [hbx] at hst
    exact scalarSteps_lifts (checkSuitable_sound hx) (checkSuitable_sound hy) hst h

/-- Fast active-only scalar step bridge between two concrete active banks (`a, root, active`). -/
def checkScalarBridge (fuel n : Nat) (bIn bOut : Bank) : Bool :=
  match fScalarBin fuel n bIn with
  | .err => false
  | .ok r => bankBeqFast r bOut

theorem checkScalarBridge_sound {fuel n : Nat} {bIn bOut : Bank}
    (h : checkScalarBridge fuel n bIn bOut = true) (inert : List Column) :
    ScalarSteps n ⟨bIn.a, bIn.root, bIn.cols ++ inert⟩ ⟨bOut.a, bOut.root, bOut.cols ++ inert⟩ := by
  unfold checkScalarBridge at h
  cases eb : fScalarBin fuel n bIn with
  | err => rw [eb] at h; cases h
  | ok r =>
    rw [eb] at h; dsimp only at h
    have hr : r = bOut := bankBeqFast_eq h
    subst r
    exact fScalarBin_inert fuel n eb inert

/-- Fast active-only bank equality bridge: if `mkBank ... active = b`, then `mkBank ... (active ++ inert) = ⟨b.a, b.root, b.cols ++ inert⟩`. -/
theorem mkBank_eq_active {baseA : Nat} {baseCols : List Column} {ops : List Op}
    {delta res : Nat} {active : List Column} {b : Bank}
    (hbw : baseCols ≠ []) (hops : ops ≠ [])
    (heq : bankBeqFast (mkBank baseA baseCols ops delta res active) b = true)
    (inert : List Column) :
    mkBank baseA baseCols ops delta res (active ++ inert) = ⟨b.a, b.root, b.cols ++ inert⟩ := by
  rw [mkBank_append_inert delta res active inert hbw hops, bankBeqFast_eq heq]

/-- Check that `Bank.ofRows xs` matches active prefix `bIn` on its first `K` columns. -/
def checkStartActive (K : Nat) (xs : BankRows) (bIn : Bank) : Bool :=
  let bx := Bank.ofRows xs
  bankBeqFast ⟨bx.a, bx.root, bx.cols.take K⟩ bIn

theorem checkStartActive_eq {K : Nat} {xs : BankRows} {bIn : Bank}
    (h : checkStartActive K xs bIn = true) :
    Bank.ofRows xs = ⟨bIn.a, bIn.root, bIn.cols ++ (Bank.ofRows xs).cols.drop K⟩ := by
  unfold checkStartActive at h
  have heq := bankBeqFast_eq h
  rcases hbx : Bank.ofRows xs with ⟨xa, xr, xcs⟩
  rw [hbx] at heq
  cases heq
  simp only [List.take_append_drop]

/-- Check that active bank `bOut` reattached with `(Bank.ofRows xs).cols.drop K` matches `Bank.ofRows ys`. -/
def checkEndActive (K : Nat) (xs ys : BankRows) (bOut : Bank) : Bool :=
  Bank.matches ⟨bOut.a, bOut.root, bOut.cols ++ (Bank.ofRows xs).cols.drop K⟩ (Bank.ofRows ys)

theorem closeInterval_active {K n : Nat} {xs ys : BankRows} {bIn bOut : Bank}
    (hsteps : ∀ inert : List Column, DeepWf K inert →
      ScalarSteps n ⟨bIn.a, bIn.root, bIn.cols ++ inert⟩
                    ⟨bOut.a, bOut.root, bOut.cols ++ inert⟩)
    (hx : checkSuitable xs = true) (hy : checkSuitable ys = true)
    (hstart : checkStartActive K xs bIn = true)
    (hend : checkEndActive K xs ys bOut = true) :
    Lifts xs ys := by
  have hst := hsteps ((Bank.ofRows xs).cols.drop K) (bank_ofRows_deepWf xs K)
  rw [← checkStartActive_eq hstart] at hst
  exact scalarSteps_lifts (checkSuitable_sound hx) (checkSuitable_sound hy) hst hend

/-- Single boundary calendar scan step: runs `H_D` shifted by `pref = zipRepBin k q cyc` on `active`,
    and checks the active start and end banks `bIn`, `bOut`. -/
def checkCalStep (D baseA : Nat) (baseCols : List Column) (cyc : List Op) (k q delta : Nat)
    (resIn resOut : Nat) (activeIn activeOut : List Column) (t : HTree) (bIn bOut : Bank) : Bool :=
  let pref := zipRepBin k q cyc
  let okIn := bankBeqFast (mkBank baseA baseCols pref delta resIn activeIn) bIn
  let okOut := bankBeqFast (mkBank baseA baseCols (zipSeq pref cyc) delta resOut activeOut) bOut
  okIn && okOut &&
  match runScanTree D baseA baseCols pref delta resIn activeIn t with
  | .err => false
  | .ok r cs => Nat.beq r resOut && colsBeqFast cs activeOut

theorem checkCalStep_sound {D baseA : Nat} {baseCols : List Column} {cyc : List Op}
    {k q len delta resIn resOut : Nat} {activeIn activeOut : List Column}
    {t : HTree} {bIn bOut : Bank}
    (hD24 : D + 1 ≤ 24) (hbw : BaseWf D baseCols)
    (hsh : ShiftOK D baseCols cyc) (hq : q < 2 ^ k)
    (ht_v : t.valid (D + 1))
    (htr : TraceOK D baseA baseCols (idOps (D + 1)) (idOps (D + 1)) cyc len (t.toSpec (D + 1)))
    (hact : checkDeepWf (3 ^ D) activeIn = true)
    (hres : Nat.beq (Nat.mod resIn (3 ^ D)) 0 = true)
    (hchk : checkCalStep D baseA baseCols cyc k q delta resIn resOut activeIn activeOut t bIn bOut = true)
    (inert : List Column) (hinert : DeepWf (D + activeIn.length) inert) :
    ScalarSteps len ⟨bIn.a, bIn.root, bIn.cols ++ inert⟩ ⟨bOut.a, bOut.root, bOut.cols ++ inert⟩ := by
  unfold checkCalStep at hchk
  dsimp only at hchk
  obtain ⟨h12, hsc⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hokIn, hokOut⟩ := Bool.and_eq_true_iff.mp h12
  have hpref_eq : zipRepBin k q cyc = zipRep q cyc := zipRepBin_eq k q hsh.2.1 hq
  have hsh_p : ShiftOK D baseCols (zipRepBin k q cyc) := hpref_eq ▸ hsh.rep (by omega) hbw q
  have hpwf := hsh_p.2.1
  have hplen := hsh_p.1
  have hpid : zipSeq (zipRepBin k q cyc) (idOps (D + 1)) = zipRepBin k q cyc := by
    rw [← hplen]; exact zipSeq_id_right hpwf
  cases er : runScanTree D baseA baseCols (zipRepBin k q cyc) delta resIn activeIn t with
  | err => rw [er] at hsc; cases hsc
  | ok r cs =>
    rw [er] at hsc; dsimp only at hsc
    obtain ⟨hr, hcs⟩ := Bool.and_eq_true_iff.mp hsc
    have hr' : r = resOut := (nat_beq_true _ _).mp hr
    have hcs' : cs = activeOut := colsBeqFast_eq hcs
    subst hr'; subst hcs'
    have hsteps := runScanTree_steps hD24 hbw (idOps_length (D + 1)) ht_v htr hsh_p
      (checkDeepWf_sound D activeIn hact) hinert ((nat_beq_true _ _).mp hres) (hpid.symm ▸ er)
    rw [hpid] at hsteps
    have hbc_ne : baseCols ≠ [] := by intro e; rw [e] at hbw; cases hbw
    have hp_ne : zipRepBin k q cyc ≠ [] := by intro e; rw [e] at hplen; simp at hplen
    have hpc_ne : zipSeq (zipRepBin k q cyc) cyc ≠ [] := by
      intro e
      have hl : (zipSeq (zipRepBin k q cyc) cyc).length = D + 1 := by
        rw [zipSeq_length _ _ (hplen.trans hsh.1.symm), hplen]
      rw [e] at hl; simp at hl
    rw [mkBank_eq_active hbc_ne hp_ne hokIn inert, mkBank_eq_active hbc_ne hpc_ne hokOut inert] at hsteps
    exact hsteps

/-- Converts a `ScanJobOK` directly into `ScalarSteps` and the output invariants. -/
theorem scanJobOK_step {D baseA : Nat} {baseCols : List Column}
    {ops_in ops_out : List Op} {len : Nat} {j : ScanJob}
    (hjob : ScanJobOK D baseA baseCols ops_in ops_out len j)
    (hsh : ShiftOK D baseCols j.pref)
    (hact : DeepWf D j.activeIn) (hres : j.resIn % 3 ^ D = 0) :
    j.resOut % 3 ^ D = 0 ∧ DeepWf D j.activeOut ∧
    ∀ inert : List Column, DeepWf (D + j.activeIn.length) inert →
      ScalarSteps len
        (mkBank baseA baseCols (zipSeq j.pref ops_in) j.delta j.resIn (j.activeIn ++ inert))
        (mkBank baseA baseCols (zipSeq j.pref ops_out) j.delta j.resOut (j.activeOut ++ inert)) :=
  hjob hsh hact hres

/-- Fast active-only equality of two `mkBank` states, for chaining `c -> c + 1` inside
    `Tier2_Work_g` without touching the inert columns. -/
theorem mkBank_eq_mkBank {baseA : Nat} {baseCols : List Column} {ops1 ops2 : List Op}
    {delta res1 res2 : Nat} {act1 act2 : List Column}
    (hbw : baseCols ≠ []) (ho1 : ops1 ≠ []) (ho2 : ops2 ≠ [])
    (heq : bankBeqFast (mkBank baseA baseCols ops1 delta res1 act1) (mkBank baseA baseCols ops2 delta res2 act2) = true)
    (inert : List Column) :
    mkBank baseA baseCols ops1 delta res1 (act1 ++ inert) =
    mkBank baseA baseCols ops2 delta res2 (act2 ++ inert) := by
  rw [mkBank_append_inert delta res1 act1 inert hbw ho1,
      mkBank_append_inert delta res2 act2 inert hbw ho2,
      bankBeqFast_eq heq]

/-- Same for `BaseWf D` and `D + 1` operators; avoids repeating the `ne` proofs at every
    link. -/
theorem mkBank_eq_of_len {D baseA : Nat} {baseCols : List Column} {ops1 ops2 : List Op}
    {delta res1 res2 : Nat} {act1 act2 : List Column}
    (hbw : BaseWf D baseCols) (hl1 : ops1.length = D + 1) (hl2 : ops2.length = D + 1)
    (heq : bankBeqFast (mkBank baseA baseCols ops1 delta res1 act1) (mkBank baseA baseCols ops2 delta res2 act2) = true)
    (inert : List Column) :
    mkBank baseA baseCols ops1 delta res1 (act1 ++ inert) =
    mkBank baseA baseCols ops2 delta res2 (act2 ++ inert) :=
  mkBank_eq_mkBank
    (by intro e; rw [e] at hbw; cases hbw)
    (by intro e; rw [e] at hl1; simp at hl1)
    (by intro e; rw [e] at hl2; simp at hl2)
    heq inert

theorem mkBank_eq_active_len {D baseA : Nat} {baseCols : List Column} {ops : List Op}
    {delta res : Nat} {active : List Column} {b : Bank}
    (hbw : BaseWf D baseCols) (hl : ops.length = D + 1)
    (heq : bankBeqFast (mkBank baseA baseCols ops delta res active) b = true)
    (inert : List Column) :
    mkBank baseA baseCols ops delta res (active ++ inert) = ⟨b.a, b.root, b.cols ++ inert⟩ :=
  mkBank_eq_active
    (by intro e; rw [e] at hbw; cases hbw)
    (by intro e; rw [e] at hl; simp at hl)
    heq inert


def opsBeqFast : List Op → List Op → Bool
  | [], [] => true
  | a :: as, b :: bs => Op.beqFast a b && opsBeqFast as bs
  | _, _ => false

theorem opsBeqFast_eq {a b : List Op} (h : opsBeqFast a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      unfold opsBeqFast at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rw [Op.beqFast_eq h1, ih h2]

theorem mkBank_eq_ops {baseA : Nat} {baseCols : List Column} {pref ops1 ops2 : List Op}
    {delta res : Nat} {deep : List Column}
    (h : opsBeqFast ops1 ops2 = true) :
    mkBank baseA baseCols (zipSeq pref ops1) delta res deep =
    mkBank baseA baseCols (zipSeq pref ops2) delta res deep := by
  rw [opsBeqFast_eq h]

theorem scalarSteps_rw_right {n : Nat} {x y y' : Bank}
    (h : ScalarSteps n x y) (heq : y = y') : ScalarSteps n x y' := heq ▸ h

theorem scalarSteps_rw_left {n : Nat} {x x' y : Bank}
    (h : ScalarSteps n x y) (heq : x = x') : ScalarSteps n x' y := heq ▸ h

theorem scalarSteps_chain_ops {n1 n2 baseA : Nat} {baseCols : List Column}
    {pref ops1 ops2 : List Op} {delta res : Nat} {deep : List Column} {x z : Bank}
    (h1 : ScalarSteps n1 x (mkBank baseA baseCols (zipSeq pref ops1) delta res deep))
    (h2 : ScalarSteps n2 (mkBank baseA baseCols (zipSeq pref ops2) delta res deep) z)
    (heq : opsBeqFast ops1 ops2 = true) :
    ScalarSteps (n1 + n2) x z :=
  (scalarSteps_rw_right h1 (mkBank_eq_ops heq)).trans h2

theorem scalarSteps_chain_bank {n1 n2 : Nat} {x z b1 b2 : Bank} {inert : List Column}
    (h1 : ScalarSteps n1 x ⟨b1.a, b1.root, b1.cols ++ inert⟩)
    (h2 : ScalarSteps n2 ⟨b2.a, b2.root, b2.cols ++ inert⟩ z)
    (heq : bankBeqFast b1 b2 = true) :
    ScalarSteps (n1 + n2) x z :=
  (scalarSteps_rw_right h1
    (congrArg (fun b : Bank => Bank.mk b.a b.root (b.cols ++ inert)) (bankBeqFast_eq heq))).trans h2

end Seven.ShardedCal

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
