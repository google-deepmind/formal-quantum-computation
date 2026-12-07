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

public import QuantumComputation.QuantumHoareLogic.ResourceCounting.CostBounds
public import QuantumComputation.Circuits.DynamicCircuit
public import Mathlib.Data.Finset.Powerset
public import QuantumComputation.QuantumHoareLogic.WP

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageCMaster

/-!
# Grover Search Specifications

Query-model specifications for parallel multi-target marking-oracle search on a domain of size
`2 ^ n`, using adaptive dynamic circuits (allowing mid-circuit measurements, `.qIf`, and `.qWhile`)
in Zalka's shared-memory synchronous parallel query model (`m` disjoint `(n + 1)`-qubit
marking-oracle slots per round via `groverParallelMarkingOracle m S` on an unconstrained shared
qubit register), succeeding with probability `1` on claimed cells `(m, k)` of `groverGrid`:

1. **Find any marked item** (`groverFindAny*`): return some `x ∈ S`, with uniform-average expected
   parallel oracle rounds bounded relative to `vanillaFindAnyCost`.
2. **Find all marked items** (`groverFindAll*`): recover the full target set `S` via
   `decodeTargets`, with uniform-average expected parallel oracle rounds bounded relative to
   `vanillaFindAllCost`.

Expected query costs are evaluated semantically on the compiled programs via
`CostModel.ofEmbeddedOracle`, charging `1` per oracle call and `0` for all other operations (except
any unitary step whose matrix happens to coincide with an embedded oracle call; see
`CostModel.ofEmbeddedOracle`).
-/

@[expose] public section

namespace QuantumComputation.Specs

open Operator ResourceCounting Real
open scoped NNReal NNRat

/-- By default we allow only a single variable. -/
inductive Grover.Var where | res deriving DecidableEq, Inhabited

open Grover (Var)
open Grover.Var (res)

/-! ## Parallel and multi-target search with a marking oracle -/

/-- Marking oracle for a subset `S ⊆ Fin (2 ^ n)` acting on `n + 1` qubits.

Under `tableAddPerm` (`finProdFinEquiv : (x, b) ↦ b + 2 * x`) and the little-endian `QRegister`
convention, logical wire `0` is the marker bit `b` and logical wires `1..n` hold the `n`-bit index
`x`, mapping basis state `(b, x)` to `(b ⊕ [x ∈ S], x)`. A phase flip (`b` in `|−⟩`), a candidate
check, and a weak measurement each take one call, without uncomputation. -/
noncomputable def groverSetMarkingOracle {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    Unitary (2 ^ (n + 1)) :=
  permutationUnitary (tableAddPerm fun x ↦ if x ∈ S then (1 : Fin (2 ^ 1)) else 0)

/-- Synchronous `m`-slot parallel marking oracle for `S ⊆ Fin (2 ^ n)` on `(n + 1) * m` qubits
(`n + 1` wires at `m = 1`), representing one parallel query round of `m` independent copies of
`groverSetMarkingOracle S` on pairwise disjoint `(n + 1)`-qubit subregisters of a shared quantum
state (Zalka's parallel query model).

Within the `((n + 1) * m)`-wire oracle register, slot `i : Fin m` occupies logical wires
`i * (n + 1) .. i * (n + 1) + n`: logical wire `i * (n + 1)` is the marker bit `b_i` and the next
`n` wires are `x_i`. Rounds using fewer than `m` active queries route unused marker wires to
ancillas in `|+⟩`, on which `groverSetMarkingOracle S` acts as the identity for every `S`. -/
noncomputable def groverParallelMarkingOracle {n : ℕ} (m : ℕ)
    (S : Finset (Fin (2 ^ n))) : Unitary (2 ^ ((n + 1) * m)) :=
  (List.ofFn fun i : Fin m ↦
    (QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt])).embedUnitary
      (groverSetMarkingOracle S)).prod

/-- All `k`-element target subsets of `Fin (2 ^ n)`. -/
def groverTargetSets (n k : ℕ) : Finset (Finset (Fin (2 ^ n))) :=
  (Finset.univ : Finset (Fin (2 ^ n))).powersetCard k

/-- Decode up to `k` indices in `Fin (2 ^ n)` from the first `k` base-`2 ^ n` digits (`n`-bit
chunks) of `z.toNat`. -/
def decodeTargets (n k : ℕ) (z : ℤ) : Finset (Fin (2 ^ n)) :=
  (Finset.range k).image fun i ↦
    ⟨(z.toNat / (2 ^ n) ^ i) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

/-- The predicate that `bound` is the uniform-average expected oracle cost bound across all
`S ∈ groverTargetSets n k`. -/
def AvgOracleCostBound {Var : Type} [DecidableEq Var] {d n : ℕ} [NeZero d] (k : ℕ)
    (costModel : Finset (Fin (2 ^ n)) → CostModel d)
    (prog : Finset (Fin (2 ^ n)) → QProg Var d) (bound : ℝ) : Prop :=
  ∃ q : Finset (Fin (2 ^ n)) → ℝ≥0,
    (∀ S ∈ groverTargetSets n k, CostBound (costModel S) (prog S) (q S)) ∧
    (∑ S ∈ groverTargetSets n k, (q S : ℝ)) / (groverTargetSets n k).card ≤ bound

/-- Harmonic inverse-square-root sum `∑_{r=1}^k 1 / √r` appearing in sequential coupon-collecting
multi-target Grover search. -/
noncomputable def groverHarmonicSqrtSum (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 k, 1 / √r

/-- Reference parallel single-find query scale `(π / 4) * √(2 ^ n / (m * k))` for finding any one
of `k` marked items with `m` parallel queries per round. -/
noncomputable def vanillaFindAnyCost (n m k : ℕ) : ℝ :=
  (π / 4) * √((2 ^ n : ℝ) / (m * k))

/-- Reference unpartitioned coupon-collecting parallel query scale
`(π / 4) * (∑_{r=1}^k 1 / √r) * √(2 ^ n / m)` for finding all `k` marked items sequentially across
`k` stages with `m` parallel queries per round. -/
noncomputable def vanillaFindAllCost (n m k : ℕ) : ℝ :=
  (π / 4) * groverHarmonicSqrtSum k * √((2 ^ n : ℝ) / m)

/-! ### Finding at least one marked item (`groverFindAny`) -/

/-- Dyadic parameter grid `{1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024}` (`2 ^ 0 .. 2 ^ 10`)
for parallel oracle slots `m` and marked target count `k`. -/
def groverGrid : Finset ℕ :=
  (Finset.range 11).image (fun i : ℕ ↦ 2 ^ i)

open QuantumComputation.Algorithms.Grover

private lemma mem_groverGrid_exists_idx {x : ℕ} (hx : x ∈ groverGrid) :
    ∃ i : Fin 11, FindAllExactVerifier.gridVal i = x := by
  simp only [groverGrid, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨⟨i, hi⟩, rfl⟩

private instance : Subsingleton Var where
  allEq a b := by cases a; cases b; rfl

def groverFindAllCells (m k : ℕ) : Bool :=
  decide (m ∈ groverGrid ∧ k ∈ groverGrid)

theorem groverFindAllCells_nonempty : ∃ m k, groverFindAllCells m k = true :=
  ⟨1, 1, by decide⟩

theorem groverFindAllCells_mem_grid {m k : ℕ} (hmk : groverFindAllCells m k = true) :
    m ∈ groverGrid ∧ k ∈ groverGrid := by
  simpa [groverFindAllCells] using hmk

/-- Height-rule wrapper (see header): `abbrev` hints do not count in definitional height. -/
abbrev groverFindAllStageCQubits (n m k : ℕ) : ℕ :=
  FindAllStageCCircuit.stageCQubits n m k

def groverFindAllQubits (n m k : ℕ) : ℕ :=
  groverFindAllStageCQubits n m k

noncomputable abbrev groverFindAllCircuit (n m k : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ groverFindAllQubits n m k)) Var
      (groverFindAllQubits n m k) ((n + 1) * m) :=
  FindAllStageCMaster.findAllStageCCircuit res n m k

open QProg.Notation in
/-- Reset all qubits, then run `groverFindAllCircuit` compiled with `oracle`. -/
noncomputable def groverFindAllProgram (n m k : ℕ)
    (oracle : Unitary (2 ^ ((n + 1) * m))) : QProg Var (2 ^ groverFindAllQubits n m k) :=
  qset ;; (groverFindAllCircuit n m k).compile QProg.qAssign oracle

theorem groverFindAll_correctness {n m k : ℕ} (hn : 1 ≤ n)
    (hmk : groverFindAllCells m k = true) (hkN : k ≤ 2 ^ n)
    {S : Finset (Fin (2 ^ n))} (hS : S ∈ groverTargetSets n k) :
    ⦃ ⊤ ⦄
    groverFindAllProgram n m k (groverParallelMarkingOracle m S)
    ⦃ fun σ ↦ ⌜decodeTargets n k (σ res) = S⌝ ⦄ := by
  have _ := hn
  have _ := hkN
  obtain ⟨hmG, hkG⟩ := groverFindAllCells_mem_grid hmk
  obtain ⟨mi, rfl⟩ := mem_groverGrid_exists_idx hmG
  obtain ⟨ki, rfl⟩ := mem_groverGrid_exists_idx hkG
  have hScard : S.card = FindAllExactVerifier.gridVal ki := (Finset.mem_powersetCard.mp hS).2
  exact FindAllStageCMaster.findAllStageCCircuit_correctness res mi ki hScard

def groverFindAllRelCost (m k : ℕ) : ℚ≥0 :=
  FindAllStageCMaster.stageCRelCost m k

theorem groverFindAll_rel_cost {m k : ℕ} (hmk : groverFindAllCells m k = true) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, k ≤ 2 ^ n →
      AvgOracleCostBound k
        (fun S ↦ CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (fun S ↦ groverFindAllProgram n m k (groverParallelMarkingOracle m S))
        (groverFindAllRelCost m k * vanillaFindAllCost n m k) := by
  obtain ⟨hmG, hkG⟩ := groverFindAllCells_mem_grid hmk
  obtain ⟨mi, rfl⟩ := mem_groverGrid_exists_idx hmG
  obtain ⟨ki, rfl⟩ := mem_groverGrid_exists_idx hkG
  refine ⟨FindAllStageCMaster.stageCN0 mi ki, fun n hn hkN ↦ ?_⟩
  have hne : (groverTargetSets n (FindAllExactVerifier.gridVal ki)).Nonempty := by
    rw [groverTargetSets, Finset.powersetCard_nonempty]
    simpa using hkN
  have hcard_pos : (0 : ℝ) < ((groverTargetSets n (FindAllExactVerifier.gridVal ki)).card : ℝ) := by
    exact_mod_cast hne.card_pos
  let qConst : ℝ≥0 :=
    ⟨FindAllStageCMath.stageCPotential mi ki (FindAllExactVerifier.gridVal ki) *
        Real.sqrt ((2 ^ n : ℝ) / (FindAllExactVerifier.gridVal mi : ℝ)), by
      have hk1024 : FindAllExactVerifier.gridVal ki ≤ 1024 := by
        simp only [FindAllExactVerifier.gridVal]
        calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
      have hpot : 0 ≤ FindAllStageCMath.stageCPotential mi ki (FindAllExactVerifier.gridVal ki) := by
        have := FindAllStageCMath.stageCPotential_monotone mi ki (Nat.zero_le _) hk1024
        rwa [FindAllStageCMath.stageCPotential_zero] at this
      positivity⟩
  refine ⟨fun _ ↦ qConst, ?_, ?_⟩
  · intro S hS
    have hScard : S.card = FindAllExactVerifier.gridVal ki := (Finset.mem_powersetCard.mp hS).2
    exact (FindAllStageCMaster.findAllStageCCircuit_costBound res mi ki hn hScard).1
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
    obtain ⟨S₀, hS₀⟩ := hne
    have hScard : S₀.card = FindAllExactVerifier.gridVal ki := (Finset.mem_powersetCard.mp hS₀).2
    simpa [qConst, groverFindAllRelCost, vanillaFindAllCost, groverHarmonicSqrtSum] using
      (FindAllStageCMaster.findAllStageCCircuit_costBound res mi ki hn hScard).2

end QuantumComputation.Specs
