/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactRationalCert

/-!
# Zero-Mathlib Pure-`Nat` Definitions for the `GroverFindAllRelCost` Exact Verifier

All computable checkers (`UTree` lookup/flattening, fixed-point power/`sin²` brackets, the four
Bellman actions, partitions, chunked `checkChunk`) shared by `GroverFindAllExactChecks1..6`
(`decide +kernel` leaves) and `GroverFindAllExactVerifier` (real-valued soundness proofs).
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

def UTree.isComplete : Nat → UTree → Bool
  | 0, .l _ => true
  | d + 1, .n lt rt => lt.isComplete d && rt.isComplete d
  | _, _ => false

def UTree.toList : UTree → List Nat
  | .l v => [v]
  | .n lt rt => lt.toList ++ rt.toList

def UTree.toListAcc : UTree → List Nat → List Nat
  | .l v, acc => v :: acc
  | .n lt rt, acc => lt.toListAcc (rt.toListAcc acc)

/-- `O(log N) = 10`-step pure-kernel lookup on a depth-10 `UTree`! -/
def UTree.getAux : UTree → Nat → Nat → Nat
  | .l v, _, _ => v
  | .n lt rt, half, idx =>
      if idx < half then lt.getAux (half / 2) idx
      else rt.getAux (half / 2) (idx - half)

/-- `O(1)` (`10`-step) pure-kernel lookup for `r ∈ [0 .. 1024]`. -/
def RowTree.getU (row : RowTree) (idx : Nat) : Nat :=
  if idx == 1024 then row.u1024 else row.tree.getAux 512 idx

/-- `O(N)` flattening of `row` to its `1,025`-element list `[U[0], ..., U[1024]]`. -/
def RowTree.toList1025 (row : RowTree) : List Nat :=
  row.tree.toListAcc [row.u1024]

end QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

def gridVal (idx : Fin 11) : Nat := 2 ^ idx.val

/-- `O(N)` list-recursive concavity check (`a + c ≤ 2 * b` for all consecutive triples). -/
def checkConcaveList : List Nat → Bool
  | a :: b :: c :: rest => (a + c <= 2 * b) && checkConcaveList (b :: c :: rest)
  | _ => true

/-- `O(N)` list-recursive monotonicity check (`a ≤ b` for all consecutive pairs). -/
def checkMonotoneList : List Nat → Bool
  | a :: b :: rest => (a <= b) && checkMonotoneList (b :: rest)
  | _ => true

/-- Cap a `Nat` at `10^9` without `Min Nat` typeclass diamonds across zero-Mathlib / Mathlib modules. -/
def capS9 (x : Nat) : Nat :=
  if x ≤ 1000000000 then x else 1000000000

theorem capS9_le (x : Nat) : capS9 x ≤ 1000000000 := by
  unfold capS9
  split
  next h => exact h
  next => exact Nat.le_refl _

theorem capS9_eq_self {x : Nat} (h : x ≤ 1000000000) : capS9 x = x := by
  unfold capS9
  exact if_pos h

theorem capS9_eq_S9 {x : Nat} (h : ¬ x ≤ 1000000000) : capS9 x = 1000000000 := by
  unfold capS9
  exact if_neg h

/-- Fixed-point upper bound step `x ↦ min(10^9, ceil(x^2 / 10^9))`.

The ceiling offset is written literal-first (`999999999 + x * x`, not `x * x + 999999999`):
`Nat.add` recurses on its second argument, so the literal-last form lets the kernel peel
`10^9` successors off a symbolic `x` whenever it tries to unfold `pow2CeilS9Step x`
(the source of the `(kernel) deep recursion detected` errors on `pow2CeilS9Aux_succ` /
`pow2CeilS9Aux_le_S9`, whose same-head check compares `x` with `pow2CeilS9Step x` first).
With the symbolic summand last, that unfolding gets stuck immediately. -/
def pow2CeilS9Step (x : Nat) : Nat :=
  capS9 ((999999999 + x * x) / 1000000000)

def pow2CeilS9Aux : Nat → Nat → Nat
  | 0, x => capS9 x
  | k + 1, x => pow2CeilS9Aux k (pow2CeilS9Step x)

theorem pow2CeilS9Aux_zero (x : Nat) : pow2CeilS9Aux 0 x = capS9 x := rfl

theorem pow2CeilS9Aux_succ (k x : Nat) :
    pow2CeilS9Aux (k + 1) x = pow2CeilS9Aux k (pow2CeilS9Step x) := rfl

theorem pow2CeilS9Aux_le_S9 : ∀ k x, pow2CeilS9Aux k x ≤ 1000000000
  | 0, x => capS9_le x
  | k + 1, x => pow2CeilS9Aux_le_S9 k (pow2CeilS9Step x)

/-- Sound `O(log B)` fixed-point upper bound on `(num / den)^(2 ^ logB)` scaled by `10^9`. -/
def pow2CeilS9 (num den logB : Nat) : Nat :=
  pow2CeilS9Aux logB ((num * 1000000000 + den - 1) / den)

/-- Fuel-bounded structural binary exponentiation lower bound scaled by `10^9` (zero `termination_by`). -/
def powFloorS9Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * base) / 1000000000 else acc
        let base' := (base * base) / 1000000000
        powFloorS9Aux fuel base' (e / 2) acc'

/-- Sound `O(log e)` fixed-point lower bound on `(num / den)^e` scaled by `10^9` for `e < 2048`. -/
def powFloorS9 (num den e : Nat) : Nat :=
  powFloorS9Aux 11 ((num * 1000000000) / den) e 1000000000

/-- Clean unrolled 6-step pure-`Nat` lower bound on `sin²((phiBps / 10000) * √c) * 10^9`. -/
def sinSqLoStep (yNum fac lo : Nat) : Nat :=
  (lo * yNum) / (100000000 * fac)

def sinSqHiStep (yNum fac hi : Nat) : Nat :=
  let d := 100000000 * fac
  (hi * yNum + d - 1) / d

def sinSqLoS9 (phiBps c : Nat) : Nat :=
  let yNum := 4 * phiBps * phiBps * c
  if yNum > 1800000000 then 0
  else
    let lo1 := sinSqLoStep yNum 2 1000000000
    let lo2 := sinSqLoStep yNum 12 lo1
    let lo3 := sinSqLoStep yNum 30 lo2
    let lo4 := sinSqLoStep yNum 56 lo3
    let lo5 := sinSqLoStep yNum 90 lo4
    let hi1 := sinSqHiStep yNum 2 1000000000
    let hi2 := sinSqHiStep yNum 12 hi1
    let hi3 := sinSqHiStep yNum 30 hi2
    let hi4 := sinSqHiStep yNum 56 hi3
    let hi5 := sinSqHiStep yNum 90 hi4
    let hi6 := sinSqHiStep yNum 132 hi5
    let pos := lo1 + lo3 + lo5
    let neg := hi2 + hi4 + hi6
    if pos <= neg then 0 else min 1000000000 ((pos - neg) / 2)

def wmHi : Nat := 642700

def mbPBps : Nat → Nat
  | 0 => 1500 | 1 => 3000 | 2 => 4500 | 3 => 6000 | 4 => 7500
  | 5 => 8500 | 6 => 9200 | 7 => 9600 | 8 => 9900 | _ => 10000

def mbHalfAsinHi : Nat → Nat
  | 0 => 198852 | 1 => 289822 | 2 => 367660 | 3 => 443041 | 4 => 523601
  | 5 => 586551 | 6 => 642022 | 7 => 684722 | 8 => 735317 | _ => 785401

/-- `10^9`-scaled exact lower bounds on `H_sqrt (gridVal ki)` via `15` constants + telescoping! -/
def hSqrtLoTable : Fin 11 → Nat
  | ⟨0, _⟩  => 1000000000
  | ⟨1, _⟩  => 1707106781
  | ⟨2, _⟩  => 2784457050
  | ⟨3, _⟩  => 4371436798
  | ⟨4, _⟩  => 6663994603
  | ⟨5, _⟩  => 9941091446
  | ⟨6, _⟩  => 14601494603
  | ⟨7, _⟩  => 21210605768
  | ⟨8, _⟩  => 30570244603
  | ⟨9, _⟩  => 43815925673
  | ⟨10, _⟩ => 62554619603

structure PartEntry where
  mult  : Nat
  parts : List Nat
  deriving Repr, DecidableEq

/-- Exact integer partitions of `r ∈ {2..8}` with multinomial symmetry counts (`∑ W_P = m^r`). -/
def partitionsOf : Nat → List PartEntry
  | 2 => [⟨1, [2]⟩, ⟨1, [1, 1]⟩]
  | 3 => [⟨1, [3]⟩, ⟨3, [2, 1]⟩, ⟨1, [1, 1, 1]⟩]
  | 4 => [⟨1, [4]⟩, ⟨4, [3, 1]⟩, ⟨3, [2, 2]⟩, ⟨6, [2, 1, 1]⟩, ⟨1, [1, 1, 1, 1]⟩]
  | 5 => [⟨1, [5]⟩, ⟨5, [4, 1]⟩, ⟨10, [3, 2]⟩, ⟨10, [3, 1, 1]⟩, ⟨15, [2, 2, 1]⟩, ⟨10, [2, 1, 1, 1]⟩, ⟨1, [1, 1, 1, 1, 1]⟩]
  | 6 => [⟨1, [6]⟩, ⟨6, [5, 1]⟩, ⟨15, [4, 2]⟩, ⟨15, [4, 1, 1]⟩, ⟨10, [3, 3]⟩, ⟨60, [3, 2, 1]⟩, ⟨20, [3, 1, 1, 1]⟩, ⟨15, [2, 2, 2]⟩, ⟨45, [2, 2, 1, 1]⟩, ⟨15, [2, 1, 1, 1, 1]⟩, ⟨1, [1, 1, 1, 1, 1, 1]⟩]
  | 7 => [⟨1, [7]⟩, ⟨7, [6, 1]⟩, ⟨21, [5, 2]⟩, ⟨21, [5, 1, 1]⟩, ⟨35, [4, 3]⟩, ⟨105, [4, 2, 1]⟩, ⟨35, [4, 1, 1, 1]⟩, ⟨70, [3, 3, 1]⟩, ⟨105, [3, 2, 2]⟩, ⟨210, [3, 2, 1, 1]⟩, ⟨35, [3, 1, 1, 1, 1]⟩, ⟨105, [2, 2, 2, 1]⟩, ⟨105, [2, 2, 1, 1, 1]⟩, ⟨21, [2, 1, 1, 1, 1, 1]⟩, ⟨1, [1, 1, 1, 1, 1, 1, 1]⟩]
  | 8 => [⟨1, [8]⟩, ⟨8, [7, 1]⟩, ⟨28, [6, 2]⟩, ⟨28, [6, 1, 1]⟩, ⟨56, [5, 3]⟩, ⟨168, [5, 2, 1]⟩, ⟨56, [5, 1, 1, 1]⟩, ⟨35, [4, 4]⟩, ⟨280, [4, 3, 1]⟩, ⟨210, [4, 2, 2]⟩, ⟨420, [4, 2, 1, 1]⟩, ⟨70, [4, 1, 1, 1, 1]⟩, ⟨280, [3, 3, 2]⟩, ⟨280, [3, 3, 1, 1]⟩, ⟨840, [3, 2, 2, 1]⟩, ⟨560, [3, 2, 1, 1, 1]⟩, ⟨56, [3, 1, 1, 1, 1, 1]⟩, ⟨105, [2, 2, 2, 2]⟩, ⟨420, [2, 2, 2, 1, 1]⟩, ⟨210, [2, 2, 1, 1, 1, 1]⟩, ⟨28, [2, 1, 1, 1, 1, 1, 1]⟩, ⟨1, [1, 1, 1, 1, 1, 1, 1, 1]⟩]
  | _ => []

def fallingNat : Nat → Nat → Nat
  | _, 0 => 1
  | m, k + 1 => m * fallingNat (m - 1) k

def convStepS6Go (qj oneM prev : Nat) : List Nat → List Nat
  | [] => [(prev * qj) / 1000000]
  | cur :: rest => ((cur * oneM + prev * qj) / 1000000) :: convStepS6Go qj oneM cur rest

def convStepS6 (qj : Nat) (conv : List Nat) : List Nat :=
  convStepS6Go qj (1000000 - qj) 0 conv

def convPartsS6 (phiBps : Nat) (parts : List Nat) : List Nat :=
  parts.foldl (fun conv cj ↦ convStepS6 (sinSqLoS9 phiBps cj / 1000) conv) [1000000]

def sumConvGainAux (row : RowTree) (r ur h : Nat) : List Nat → Nat
  | [] => 0
  | ch :: rest =>
      let term := if h == 0 then 0 else ch * (ur - row.getU (r - h))
      term + sumConvGainAux row r ur (h + 1) rest

def checkAct0 (row : RowTree) (r : Nat) : Bool :=
  let ur := row.getU r
  let up := row.getU (r - 1)
  (up <= ur) && ((ur - up) * (ur - up) * r >= wmHi * wmHi)

def checkAct1 (m : Nat) (row : RowTree) (r logB pIdx anc : Nat) : Bool :=
  if !(1 <= logB && 2 ^ logB <= m && pIdx < 10 && anc < r) then false
  else
    let ua := row.getU anc
    let ua1 := row.getU (anc + 1)
    let ur := row.getU r
    if ua1 < ua then false
    else
      let B := 2 ^ logB
      let qB := pow2CeilS9 (r * 10000 - mbPBps pIdx) (r * 10000) logB
      let edS9 := r * (1000000000 - qB)
      let dU := ua1 - ua
      let lhs := ur * 1000000000 + dU * edS9
      let rhs := ua * 1000000000 + dU * (r - anc) * 1000000000
      if lhs < rhs then false
      else
        let margin := (lhs - rhs) / 1000000000
        let hAsin := mbHalfAsinHi pIdx
        margin * margin * r >= hAsin * hAsin * B

def checkMonoUpTo (row : RowTree) (r ur : Nat) : Nat → Bool
  | 0 => true
  | h + 1 => (row.getU (r - (h + 1)) <= ur) && checkMonoUpTo row r ur h

def checkAct2 (m : Nat) (row : RowTree) (r phiBps : Nat) : Bool :=
  if !(2 <= m && 2 <= r && r <= 8 && 100 <= phiBps) then false
  else
    let ur := row.getU r
    if !checkMonoUpTo row r ur r then false
    else
      let mr := m ^ r
      let gainS6 := (partitionsOf r).foldl (fun acc P ↦
        let k := P.parts.length
        if k > m then acc
        else
          let pPartS6 := (P.mult * fallingNat m k * 1000000) / mr
          if pPartS6 == 0 then acc
          else
            let conv := convPartsS6 phiBps P.parts
            let partGain := sumConvGainAux row r ur 0 conv
            acc + (pPartS6 * partGain) / 1000000) 0
      gainS6 >= 50 * phiBps * 1000000

def smallBinLoop (m r phiBps : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, c, t, acc =>
      let tNext := (t * (r + 1 - c)) / (c * (m - 1))
      if tNext < 1000 then acc
      else
        let pc := sinSqLoS9 phiBps c
        let acc' := if pc > 0 then acc + (tNext * pc) / 1000000000 else acc
        smallBinLoop m r phiBps rem (c + 1) tNext acc'

def checkAct4 (m : Nat) (row : RowTree) (r phiBps anc : Nat) : Bool :=
  if !(2 <= m && anc < r) then false
  else
    let ua := row.getU anc
    let ua1 := row.getU (anc + 1)
    let ur := row.getU r
    if ua1 < ua then false
    else
      let t0 := powFloorS9 (m - 1) m r
      if t0 == 0 then false
      else
        let K := min r 16
        let sumS9 := smallBinLoop m r phiBps K 1 t0 0
        let ehS9 := m * sumS9
        let dU := ua1 - ua
        let lhs := ur * 1000000000 + dU * ehS9
        let rhs := 50 * phiBps * 1000000000 + ua * 1000000000 + dU * (r - anc) * 1000000000
        lhs >= rhs

def checkStepNat (m : Nat) (row : RowTree) (r : Nat) (st : PolicyStep) : Bool :=
  match st.act with
  | 0 => checkAct0 row r
  | 1 => checkAct1 m row r st.p1 st.p2 st.anc
  | 2 => checkAct2 m row r st.p1
  | 4 => checkAct4 m row r st.p1 st.anc
  | _ => false

def checkChunk (m : Nat) (row : RowTree) (rStart : Nat) : List PolicyStep → Bool
  | [] => true
  | st :: rest => checkStepNat m row rStart st && checkChunk m row (rStart + 1) rest

def checkPartitionSums : Bool :=
  (List.range 7).all fun i ↦
    let r := i + 2
    (List.range 10).all fun j ↦
      let m := 2 ^ (j + 1)
      let tot := (partitionsOf r).foldl (fun acc P ↦
        if P.parts.length > m then acc else acc + P.mult * fallingNat m P.parts.length) 0
      tot == m ^ r

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
