/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.WallLogic
public import BB25Holdout07.SevenTerminalHalt

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `BankArithmetic`

Arithmetic of banks. `Cong m x y` is congruence of natural numbers. A bank is a list of rows `(g,
x)`; `far`, `size`, `value` and `modRows` measure it, `col` and `cols` give its columns, and
`bank_eq` expresses `Bank.ofRows` through them. `cols_injective` says that a valid bank is
determined by its far count, its columns and its value modulo `modRows`. `MOD3_eq` unfolds `MOD3` to
`3^378`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
open Counter

/-- Congruences in this file are over naturals. In particular, `a-b` is
    never used to represent a ring subtraction without a funding proof. -/
def Cong (m x y : Nat) := x%m = y%m
namespace Cong
variable {m n x y z a b : Nat}
theorem refl (x) : Cong m x x := rfl
theorem symm (e : Cong m x y) : Cong m y x := Eq.symm e
theorem trans (e : Cong m x y) (f : Cong m y z) : Cong m x z := Eq.trans e f
theorem ofEq (e : x = y) : Cong m x y := congrArg (·%m) e
theorem weaken (e : Cong m x y) (h : n ∣ m) : Cong n x y := by
  unfold Cong; rw [← Nat.mod_mod_of_dvd x h, ← Nat.mod_mod_of_dvd y h,e]
theorem reduce (h : m ∣ n) (x) : Cong m (x%n) x := Nat.mod_mod_of_dvd x h
theorem add (e : Cong m x y) (f : Cong m a b) : Cong m (x+a) (y+b) := by
  unfold Cong; rw [Nat.add_mod,Nat.add_mod y,e,f]
theorem mul (e : Cong m x y) (f : Cong m a b) : Cong m (x*a) (y*b) := by
  unfold Cong; rw [Nat.mul_mod,Nat.mul_mod y,e,f]
theorem plus (e : Cong m x y) (a) : Cong m (x+a) (y+a) := e.add (.refl a)
theorem times (e : Cong m x y) (a) : Cong m (a*x) (a*y) := (refl a).mul e
theorem cancel (e : Cong m (x+z) (y+z)) : Cong m x y := by
  obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
theorem factor (h : 0 < n) (e : Cong (n*m) (n*x) (n*y)) : Cong m x y := by
  unfold Cong at e; rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at e
  exact Nat.mul_left_cancel h e
theorem scale (n) (e : Cong m x y) : Cong (n*m) (n*x) (n*y) := by
  unfold Cong; rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,e]
theorem bump (a b) : Cong m (a+m*b) a := Nat.add_mul_mod_self_left _ _ _
theorem cross (e : Cong m (x+a) (y+b)) (f : Cong m (a+z) (b+n)) : Cong m (x+n) (y+z) := by
  apply cancel (z:=a+b)
  exact (ofEq (by grind only : x+n+(a+b) = (x+a)+(b+n))).trans
    ((e.add f.symm).trans (.ofEq (by grind only)))
end Cong

namespace Calendar

def far : BankRows → Nat
  | [] => 0
  | (g,_)::xs => g + far xs

def size (xs : BankRows) := 2 ^ far xs

def value : BankRows → Nat
  | [] => 0
  | (_,x)::xs => 3*value xs + x*size xs

def modRows (xs : BankRows) := 3^xs.length

def col (d : Nat) (xs : BankRows) : Column := ⟨far xs,d*size xs%MOD3⟩

def cols (d : Nat) : BankRows → List Column
  | [] => []
  | _::xs => col d xs :: cols (3*d) xs

theorem mcons (y : BankRow) (xs) : modRows (y::xs) = 3*modRows xs := by
  unfold modRows; rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem size_cons (g x xs) : size ((g,x)::xs) = 2^g * size xs := by
  unfold size; rw [far,Nat.pow_add]

theorem col_len (d xs) : (cols d xs).length = xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons _ _ ih => rw [cols,List.length_cons,ih,List.length_cons]

theorem size_unit (xs) : size xs%3 = 1 ∨ size xs%3 = 2 := by
  unfold size
  generalize far xs = n
  induction n with
  | zero => exact .inl rfl
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide

theorem col_digit {x y : Nat} (xs) (hx : x < 3) (hy : y < 3)
    (h : Cong 3 (x*size xs) (y*size xs)) : x = y := by
  unfold Cong at h
  rw [Nat.mul_mod,Nat.mul_mod y,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  rcases size_unit xs with a|a <;> rw [a] at h <;> omega

theorem valid_cons {g x xs} (h : validRows ((g,x)::xs) = true) :
    x < 3 ∧ validRows xs = true := by simpa only [validRows,Bool.and_eq_true,decide_eq_true_eq] using h

theorem front_meta (k) {xs} (ne : xs ≠ ([] : BankRows)) :
    far (frontG k xs) = k + far xs ∧ value (frontG k xs) = value xs ∧
    validRows (frontG k xs) = validRows xs ∧ (frontG k xs).length = xs.length ∧
    ∀ d, cols d (frontG k xs) = cols d xs := by
  cases xs with
  | nil => contradiction
  | cons y xs => rcases y with ⟨g,x⟩; simp [frontG,far,Nat.add_assoc,value,validRows,cols]

theorem peel_cong (x s u m : Nat) :
    Cong (3*m) (3*(u + (x/3)*s) + (x%3)*s) (3*u+x*s) := by
  apply Cong.ofEq
  have := Nat.mod_add_div x 3
  grind only

theorem carry_cons (g x xs n) : carryRows ((g,x)::xs) n =
    (g,(2^g*n+x)%3)::carryRows xs ((2^g*n+x)/3) := by
  rw [carryRows,row_residue,Nat.pow_succ 3 xs.length,
    Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self,row_period]

theorem carry_meta (xs n) :
    validRows (carryRows xs n) = true ∧ far (carryRows xs n) = far xs ∧
    (carryRows xs n).length = xs.length ∧ (∀ d, cols d (carryRows xs n) = cols d xs) ∧
    Cong (modRows xs) (value (carryRows xs n)) (value xs + n*size xs) := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,rfl,rfl,fun _ => rfl,by simp [Cong,modRows,Nat.mod_one]⟩
  | cons y xs ih =>
    rcases y with ⟨g,x⟩
    let a := 2^g*n+x
    obtain ⟨v,f,l,c,u⟩ := ih (a/3)
    have s : size (carryRows xs (a/3)) = size xs := congrArg (2^·) f
    rw [carry_cons]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [validRows,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨Nat.mod_lt _ (by decide),v⟩
    · rw [far,far,f]
    · rw [List.length_cons,l,List.length_cons]
    · intro d; rw [cols,cols,c]; unfold col; rw [s,f]
    · rw [mcons,value,value,s,size_cons]
      exact ((u.scale 3).plus _).trans ((peel_cong a _ _ _).trans (.ofEq (by unfold a; grind only)))

theorem cols_injective {p q : BankRows} {d} (vp : validRows p = true) (vq : validRows q = true)
    (hf : far p = far q) (hc : cols d p = cols d q) (e : Cong (modRows p) (value p) (value q)) : p = q := by
  induction p generalizing q d with
  | nil => cases q with
    | nil => rfl
    | cons => contradiction
  | cons y p ih =>
    cases q with
    | nil => contradiction
    | cons v q =>
      rcases y with ⟨g,x⟩; rcases v with ⟨j,t⟩
      obtain ⟨hx,hvp⟩ := valid_cons vp
      obtain ⟨ht,hvq⟩ := valid_cons vq
      rw [cols,cols,List.cons.injEq] at hc
      have f : far p = far q := congrArg Column.far hc.1
      have s : size q = size p := congrArg (2^·) f.symm
      rw [far,far,f] at hf
      have : g = j := by omega
      subst j
      rw [mcons,value,value,s] at e
      have c := e.weaken (Nat.dvd_mul_right _ _)
      have ep : Cong 3 (3*value p+x*size p) (x*size p) := by rw [Nat.add_comm]; exact Cong.bump _ _
      have eq : Cong 3 (3*value q+t*size p) (t*size p) := by rw [Nat.add_comm]; exact Cong.bump _ _
      have := col_digit p hx ht (ep.symm.trans (c.trans eq))
      subst t
      rw [ih hvp hvq f hc.2 (e.cancel.factor (by decide))]

theorem MOD3_eq : MOD3 = 3^378 := by decide +kernel
theorem MOD3_pos : 0 < MOD3 := by decide +kernel

theorem pow2mod_ok (k n) : pow2mod k n = 2^n % MOD3 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pow2mod]; split
    next h => simp only [beq_iff_eq] at h; subst n; rfl
    next =>
      have e : 1+n%2 = 2^(n%2) := by
        have : n%2=0 ∨ n%2=1 := by omega
        rcases this with h|h <;> rw [h] <;> rfl
      rw [strictNat_eq,ih,e]
      have h₀ := Cong.reduce (Nat.dvd_refl MOD3) (2^(n/2))
      apply Cong.trans ((h₀.mul h₀).mul (.refl _))
      rw [← Nat.pow_add,← Nat.pow_add,show n/2+n/2+n%2=n by omega]; rfl

theorem build_ok (xs d) : buildCols xs d = (far xs,d*value xs%MOD3,cols d xs) := by
  induction xs generalizing d with
  | nil => simp [buildCols,far,value,cols]
  | cons c xs ih =>
    rcases c with ⟨g,x⟩
    simp only [buildCols,ih,strictNat_eq,pow2mod_ok,Nat.mul_mod_mod,far,cols,value]
    have a : ((3*d*value xs)%MOD3 + x*(d*size xs%MOD3))%MOD3 = d*(3*value xs+x*size xs)%MOD3 := by
      rw [Nat.mod_add_mod,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod]
      exact congrArg (·%MOD3) (by grind only)
    exact congrArg (fun u => (g+far xs,u,col d xs::cols (3*d) xs)) a

theorem bank_eq (xs) : Bank.ofRows xs =
    ⟨(value xs+size xs)%MOD3,col 1 xs,cols 1 xs⟩ := by
  unfold Bank.ofRows
  simp only [build_ok,strictNat_eq,pow2mod_ok,Nat.one_mul,Nat.mod_add_mod,Nat.add_mod_mod,col,size]
end Calendar
end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
