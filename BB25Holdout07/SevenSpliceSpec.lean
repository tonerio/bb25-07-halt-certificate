/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenSpliceSpec`

The zipper model of the machine and the data formats of the certificate. This file has no imports.

`Seven.step` (also `sevenTM`) moves a configuration `C`: a mode (`ar`, `br`, `al`, `bl`, that is
state `A` or `B` with the head pointing right or left) and two stacks of tape symbols. All lists are
nearest first, and the stack on the pointing side includes the head. `Halts`, `Reaches` and `Lifts`
are the notions the certificate is stated with. `Counter.Core` describes the tails that occur and
`openRows` expands a bank, a list of rows `(gaps, trit)`, into a tape. The structures `Bank`,
`Column`, `OpBlock`, `Lo3`, `Bypass`, `Origin` and `Residual` and the functions `scanCols`,
`scalarStep`, `buildChunk` and `scanChunk` are the data and the checkers that the later modules
prove sound. All arithmetic is on `Nat`; there are no fixed-width types. `Bridge.lean` relates the
model to `BusyBeaver.step`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
inductive S where | z | u | d | t | f
open S
inductive Mode where | ar | br | al | bl
open Mode
abbrev W := List S
structure C where
  m : Mode
  l : W
  r : W

def hd : W → S | [] => z | a :: _ => a
def tl : W → W | [] => [] | _ :: l => l

def actA (l r : W) : S → Option C
  | z => some ⟨br, u::l, r⟩
  | u => none
  | d => some ⟨ar, t::l, r⟩
  | t => some ⟨al, l, d::r⟩
  | f => some ⟨br, d::l, r⟩

def actB (l r : W) : S → Option C
  | z => some ⟨bl, l, d::r⟩
  | u => some ⟨al, l, t::r⟩
  | d => some ⟨bl, l, f::r⟩
  | t => some ⟨ar, f::l, r⟩
  | f => some ⟨ar, z::l, r⟩

def step : C → Option C
  | ⟨ar,l,r⟩ => actA l (tl r) (hd r)
  | ⟨br,l,r⟩ => actB l (tl r) (hd r)
  | ⟨al,l,r⟩ => actA (tl l) r (hd l)
  | ⟨bl,l,r⟩ => actB (tl l) r (hd l)

def blank : C := ⟨ar,[],[]⟩

end Seven

namespace Seven.Counter
open S Mode

def A (p r : W) : C := ⟨ar,p,r⟩

def gap (p : W) : W := z::d::p
def gaps : Nat → W → W
  | 0,p => p
  | k+1,p => gap (gaps k p)

def trit : Nat → S | 0 => t | 1 => f | _ => z

inductive Core : W → Prop where
  | root : Core [u]
  | push {p} (i : Fin 3) : Core p → Core (trit i.val::p)
  | sep {p} : Core p → Core (gap p)

def entry (p : W) := A (gap (f::p)) []

abbrev Rows := List (Nat × Nat)

def validRows : Rows → Bool
  | [] => true
  | (_,x)::l => decide (x<3) && validRows l

def openRows : Rows → Nat → W → W
  | [],_,p => p
  | (n,x)::l,i,p => gaps (n-i) (trit x::openRows l 0 p)


end Seven.Counter

namespace Seven
abbrev Sym := S
abbrev Cfg := C
inductive Dir where | L | R
inductive State where | A | B

def Mode.state : Mode → State
  | .ar | .al => .A
  | .br | .bl => .B

def Mode.dir : Mode → Dir
  | .ar | .br => .R
  | .al | .bl => .L

abbrev sevenTM := step
abbrev blankCfg := blank
inductive stepStar (tm : C → Option C) : C → C → Prop where
  | refl (x) : stepStar tm x x
  | more {x y z} : tm x = some y → stepStar tm y z → stepStar tm x z
abbrev Reaches := stepStar sevenTM
def Halts (tm : C → Option C) (x : C) := ∃ y, stepStar tm x y ∧ tm y = none
abbrev BankRow := Nat × Nat
abbrev BankRows := List BankRow

def configOfRows (rows : BankRows) (tail : List Sym) : Cfg :=
  Counter.entry (Counter.openRows rows 0 tail)

/-- A finite bank is a projection, not a closed tape. A sweep can propagate into
    the high continuation. Never discard this obligation or assume it unchanged. -/
def Lifts (before after : BankRows) : Prop :=
  ∀ tail, Counter.Core tail → ∃ rest, Counter.Core rest ∧
    Reaches (configOfRows before tail) (configOfRows after rest)

def strictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (Nat.add n 1) (k 0) (fun m => k m)
theorem strictNat_eq {α : Type} (n : Nat) (k : Nat → α) : strictNat n k = k n := rfl

structure EventRow where
  cut : Nat
  pre : BankRows
  post : BankRows

end Seven

namespace Seven

/-- Radix 3^18, 21 limbs, 378 trits of precision. Least significant first.
    Native Nat operations on the packed value are the reference specification;
    no UInt, bitvector, floating-point or fixed-width truncation. -/
def BASE : Nat := 387420489
def MOD3 : Nat := BASE ^ 21
abbrev Ring3 := List Nat

def Ring3.unpack : Nat → Nat → Ring3
  | 0, _ => []
  | n+1, x => strictNat (x % BASE) fun t => strictNat (x / BASE) fun hi =>
      t :: Ring3.unpack n hi

def Ring3.ofNat (x : Nat) : Ring3 := Ring3.unpack 21 x

def Ring3.toNat : Ring3 → Nat
  | [] => 0
  | x::xs => x + BASE * Ring3.toNat xs

def Ring3.ok (x : Ring3) : Bool := x.length == 21 && x.all (fun n => decide (n < BASE))
def Ring3.plus (x y : Ring3) := Ring3.ofNat (Ring3.toNat x + Ring3.toNat y)
def Ring3.times (x y : Ring3) := Ring3.ofNat (Ring3.toNat x * Ring3.toNat y)
def Ring3.minus (x y : Ring3) := Ring3.ofNat (Ring3.toNat x + MOD3 - Ring3.toNat y % MOD3)

/-- Four 18-trit limbs, not three: the deepest observed regular stop
    needs more than 54 trits. Lo3 refers to the radix, not the limb count. -/
structure Lo3 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  deriving BEq

def Lo3.ofNat (n : Nat) : Lo3 :=
  strictNat (n / BASE) fun hi => strictNat (hi / BASE) fun top =>
    ⟨n % BASE, hi % BASE, top % BASE, top / BASE % BASE⟩

def Lo3.toNat (x : Lo3) := x.l0 + BASE * (x.l1 + BASE * (x.l2 + BASE * x.l3))

structure OpBlock where
  c : Nat
  f : Nat
  e : Nat
  stops : Nat
  deriving BEq

def OpBlock.id : OpBlock := ⟨0,1,0,0⟩
def OpBlock.root : OpBlock := ⟨8,4,2,0⟩

def OpBlock.seq (x y : OpBlock) : OpBlock :=
  strictNat ((x.c + x.f * y.c) % MOD3) fun c =>
  strictNat ((x.f * y.f) % MOD3) fun f => ⟨c,f,x.e+y.e,x.stops+y.stops⟩

def OpBlock.rep : Nat → Nat → OpBlock → OpBlock
  | 0, _, _ => .id
  | k+1, n, m => if n == 0 then .id else
      let sq := m.seq m
      let r := OpBlock.rep k (n / 2) sq
      if n % 2 == 0 then r else m.seq r

def OpBlock.pass (x : OpBlock) (y : Nat) : OpBlock :=
  if y == 2 then ⟨(x.c + 2 * MOD3 - 2 * x.f) % MOD3, x.f, x.e, x.stops⟩
  else ⟨if y == 0 then (x.c + 4*x.f) % MOD3 else x.c,
        2*x.f % MOD3, x.e+1, if y == 1 then x.stops+1 else x.stops⟩

def Lo3.after (x : Lo3) (m : OpBlock) := Lo3.ofNat (m.c + m.f * x.toNat)

/-- `w` is the packed residue; use Ring3.ofNat to project it to limbs. -/
structure Column where
  far : Nat
  w : Nat
  deriving BEq

structure Bank where
  a : Nat
  root : Column
  cols : List Column
  deriving BEq

def pow2mod : Nat → Nat → Nat
  | 0, n => 2^n % MOD3
  | k+1, n => if n == 0 then 1 else
    strictNat (pow2mod k (n/2)) fun x => (x*x * (1+n%2)) % MOD3

def buildCols : BankRows → Nat → Nat × Nat × List Column
  | [], _ => (0,0,[])
  | (g,x)::xs, d =>
    let (f,u,cs) := buildCols xs (3*d)
    strictNat (d * pow2mod 40 f % MOD3) fun w =>
    (g+f,(u+x*w)%MOD3,⟨f,w⟩::cs)

def Bank.ofRows (xs : BankRows) : Bank :=
  let (f,u,cs) := buildCols xs 1
  strictNat (pow2mod 40 f) fun w => ⟨(u+w)%MOD3,⟨f,w⟩,cs⟩

def Column.grow (x : Column) := Column.mk (x.far+1) (2*x.w%MOD3)

def Bank.matches (x y : Bank) : Bool :=
  x.root == y.root && x.cols == y.cols &&
  x.a % 3^x.cols.length == y.a % 3^x.cols.length

/-- Input `(z,acc)` is the current digit source and new accumulated A.
    `d` is 3^i. Check the full low congruence instead of trusting a mask. -/
def scanCols (d edge paid z acc : Nat) : List Column → Option (Nat × List Column)
  | [] => none
  | c::cs =>
    if 3^72 ≤ d then none else
    if edge < c.far + paid then none else
    strictNat (3*d) fun m => strictNat (z % m) fun t =>
    if t == c.w % m then some (acc, c.grow::cs)
    else if t == 0 then
      strictNat ((acc + 4*c.w)%MOD3) fun a =>
      (scanCols m c.far 0 z a cs).map fun r => (r.1,c.grow::r.2)
    else if t == (2*c.w)%m && decide (c.far + paid < edge) then
      strictNat (2*(MOD3-c.w)) fun sub =>
      strictNat ((z+sub)%MOD3) fun b => strictNat ((acc+sub)%MOD3) fun a =>
      (scanCols m c.far 1 b a cs).map fun r => (r.1,c::r.2)
    else none

def scalarStep (p : Bank) : Option Bank :=
  strictNat ((p.a+8*p.root.w)%MOD3) fun a =>
  (scanCols 1 (p.root.far+1) 0 p.a a p.cols).map fun r =>
    ⟨r.1,p.root.grow.grow,r.2⟩

def checkScalarStep (p q : Bank) : Bool := scalarStep p == some q
abbrev checkRegularStep := checkScalarStep

def scalarRun : Nat → Bank → Option Bank
  | 0, p => some p
  | n+1, p => (scalarStep p).bind (scalarRun n)

def checkScalarInterval (n : Nat) (p q : Bank) : Bool :=
  match scalarRun n p with
  | some r => r.matches q
  | none => false

structure Bypass where
  t : Nat
  edge : Nat
  borrow : Nat
  tap : List Lo3
  deriving BEq

def dotLo : List Lo3 → List Column → Nat
  | c::cs, w::ws => c.toNat*w.w + dotLo cs ws
  | _, _ => 0

structure BuildCtx where
  baseA : Nat
  shallow : List Column
  outer : Nat
  col : Column
  d : Nat

def buildChunk (b : BuildCtx) (op : OpBlock) : List Bypass → Option (OpBlock × List Bypass)
  | [] => some (op,[])
  | h::hs =>
    if b.outer + h.edge < b.col.far + op.e + 2 then none else
    strictNat (b.baseA + dotLo h.tap b.shallow + op.c*b.col.w) fun a =>
    if a % b.d != 0 then none else
    strictNat ((a/b.d * (1+(b.col.far+op.e)%2)) % 3) fun y =>
    let m := op.pass y
    if y == 1 then buildChunk b m hs else
      let c := Lo3.ofNat (op.c + 2*MOD3 - y*op.f)
      let hit : Bypass := ⟨h.t,op.e,y/2,h.tap ++ [c]⟩
      (buildChunk b m hs).map fun r => (r.1,hit::r.2)

def checkCalendarBuildChunk (b : BuildCtx) (p : OpBlock) (hs : List Bypass)
    (q : OpBlock) (out : List Bypass) : Bool :=
  buildChunk b p hs == some (q,out)

structure Origin where
  a : Nat
  shallow : List Column
  edge : Nat
  d : Nat

structure Residual where
  a : Nat
  cols : List Column
  deriving BEq

def scanChunk (b : Origin) (p : Residual) : List Bypass → Option Residual
  | [] => some p
  | h::hs =>
    strictNat ((p.a + b.a + dotLo h.tap b.shallow) % MOD3) fun z =>
    (scanCols b.d (b.edge+h.edge) h.borrow z p.a p.cols).bind fun r =>
      scanChunk b ⟨r.1,r.2⟩ hs

def checkCalendarScanChunk (b : Origin) (p : Residual) (hs : List Bypass)
    (q : Residual) : Bool := scanChunk b p hs == some q

abbrev checkCalendarSlice := checkCalendarScanChunk
abbrev checkCalendarInterval := checkCalendarSlice
end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
