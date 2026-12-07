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

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageB
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageCMath

/-!
# Stage C Adaptive Quantum Circuit Primitives & Exact Slice-Grover Evolution (`GroverFindAllRelCost` -> `0.0603`)

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, `0` `native_decide` — ready for `lake build`).

Builds the exact `0`-oracle-cost real unitary primitives and single-wave quantum semantics for
Stage C (`0.0603` at `m = 1024, k = 1024` / `16.58×` vs vanilla across all `121 / 121` cells):

1. **Universal Real Householder State Preparation (`realPrepUnitary`):**
   For ANY real unit vector `ψ : Fin D → ℝ` (`∑ i, ψ i ^ 2 = 1`), constructs an explicit real
   symmetric unitary `U : Unitary D` (`U.1 *ᵥ basisState 0 = fun i ↦ (ψ i : ℂ)` and `U.1 i j ∈ ℝ`),
   giving `0`-oracle-cost `iPhaseU` preparation for BOTH uniform permutations on `rPerm` and
   per-slice superpositions on `rOracle`!
2. **Stage C Register Layout & Reversible Collector (`stageCQubits`, `collectPerm`, `uCollect`):**
   Partitions `stageCQubits n m k = (n + 1) * m + k * n + 11 + permBits n` into
   `(rOracle, rFound, rCount, rPerm)` and constructs the explicit reversible bijection `collectPerm`
   that extracts all distinct marked items `D(x, b)` from `rOracle`, XORs them into the empty slots
   `rFound[c .. c + |D| - 1]`, and increments `rCount` by `|D|`, leaving `rOracle` untouched for
   subsequent `0`-cost `resetRegister`!
3. **Exact Single-Slice & `m`-Slice Parallel Grover Evolution (`sliceGrover_t_action`,
   `parallelSliceGrover_hitProb`):**
   Proves that `t` parallel slice-Grover iterations on `m` disjoint slices of size `M = 2^n / m`
   (with coherent `rPerm` permutation conjugation + `rFound` live exclusion) prepare the exact
   tensor product of `m` independent slice states whose `i`-th slot hits `S \ F` with EXACT
   probability `Real.sin ((2 * t + 1) * Real.arcsin (Real.sqrt (c_i / M))) ^ 2` (or `0` when
   `c_i = 0`), yielding the exact Poisson-binomial (`convReal`) discovery distribution on `|D|`!
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllStageCCircuit

open Operator Matrix ResourceCounting QMonad
open QuantumComputation.Algorithms.Grover.FindAnyWM
open QuantumComputation.Algorithms.Grover.FindAllBlueprint
open QuantumComputation.Algorithms.Grover.FindAllSeqWM
open QuantumComputation.Algorithms.Grover.FindAllLinearity
open QuantumComputation.Algorithms.Grover.FindAllStageB
open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert
open QuantumComputation.Algorithms.Grover.FindAllExactVerifier
open QuantumComputation.Algorithms.Grover.FindAllStageCMath
open QuantumComputation.Algorithms.Grover.FindAllConcaveTangent
open scoped Matrix NNReal ENNReal QHLExpectation

/-! ## Section 1: Universal Real Householder State-Prep Unitary (`0` Oracle Cost) -/

section RealHouseholderPrep

/-- Householder vector `v = e₀ - ψ` of a real vector `ψ : Fin D → ℝ`. -/
noncomputable def hhVec {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) (i : Fin D) : ℝ :=
  (if i = 0 then (1 : ℝ) else 0) - ψ i

/-- Squared norm `‖e₀ - ψ‖²`. -/
noncomputable def hhNorm2 {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, hhVec ψ i ^ 2

/-- Real entries of the Householder matrix `I - (2 / ‖v‖²) v vᵀ`. -/
noncomputable def hhEntry {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) (i j : Fin D) : ℝ :=
  (if i = j then (1 : ℝ) else 0) - (2 / hhNorm2 ψ) * (hhVec ψ i * hhVec ψ j)

/-- Real symmetric Householder matrix `I - (2 / ‖v‖²) v vᵀ` sending `e_0 ↦ ψ` for any real unit
vector `ψ : Fin D → ℝ` (`D > 0`). When `ψ 0 = 1`, returns `1`. -/
noncomputable def realPrepMat {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  if ψ 0 = 1 then 1 else Matrix.of fun i j ↦ ((hhEntry ψ i j : ℝ) : ℂ)

lemma realPrepMat_im_zero {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) (i j : Fin D) :
    (realPrepMat ψ i j).im = 0 := by
  unfold realPrepMat
  split_ifs
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp only [Matrix.of_apply, Complex.ofReal_im]

lemma hhEntry_symm {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) (i j : Fin D) :
    hhEntry ψ i j = hhEntry ψ j i := by
  unfold hhEntry
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), mul_comm (hhVec ψ i)]

lemma realPrepMat_conjTranspose {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) :
    (realPrepMat ψ)ᴴ = realPrepMat ψ := by
  ext i j
  simp only [Matrix.conjTranspose_apply]
  unfold realPrepMat
  split_ifs with h1
  · simp [Matrix.one_apply, eq_comm]
  · simp only [Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    rw [hhEntry_symm]

lemma hhNorm2_eq {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) (hnorm : ∑ i : Fin D, ψ i ^ 2 = 1) :
    hhNorm2 ψ = 2 * (1 - ψ 0) := by
  have hterm : ∀ i : Fin D, hhVec ψ i ^ 2 =
      (if i = 0 then (1 : ℝ) else 0) - 2 * (if i = 0 then ψ 0 else 0) + ψ i ^ 2 := by
    intro i
    unfold hhVec
    split_ifs with hi
    · subst hi; ring
    · ring
  unfold hhNorm2
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hnorm]
  ring

lemma realPrepMat_mul_self {D : ℕ} [NeZero D] (ψ : Fin D → ℝ) (hnorm : ∑ i : Fin D, ψ i ^ 2 = 1) :
    realPrepMat ψ * realPrepMat ψ = 1 := by
  unfold realPrepMat
  split_ifs with h1
  · simp
  · have hnv2_eq := hhNorm2_eq ψ hnorm
    have hψ0_le : ψ 0 ≤ 1 := by
      have hsq : ψ 0 ^ 2 ≤ 1 := by
        rw [← hnorm]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      nlinarith
    have hψ0_lt : ψ 0 < 1 := lt_of_le_of_ne hψ0_le h1
    have hnv2_ne : hhNorm2 ψ ≠ 0 := by
      rw [hnv2_eq]; intro h; linarith
    have hreal : ∀ i j : Fin D, ∑ k : Fin D, hhEntry ψ i k * hhEntry ψ k j =
        if i = j then (1 : ℝ) else 0 := by
      intro i j
      have hexp : ∀ k : Fin D, hhEntry ψ i k * hhEntry ψ k j =
          (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
          (2 / hhNorm2 ψ) * (if i = k then hhVec ψ i * hhVec ψ j else 0) -
          (2 / hhNorm2 ψ) * (if k = j then hhVec ψ i * hhVec ψ j else 0) +
          (4 / hhNorm2 ψ ^ 2) * (hhVec ψ i * hhVec ψ j) * hhVec ψ k ^ 2 := by
        intro k
        unfold hhEntry
        split_ifs <;> subst_vars <;> ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ k : Fin D, (if i = k then (if k = j then (1 : ℝ) else 0) else 0) =
          if i = j then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hs2 : ∑ k : Fin D, (2 / hhNorm2 ψ) * (if i = k then hhVec ψ i * hhVec ψ j else 0) =
          (2 / hhNorm2 ψ) * (hhVec ψ i * hhVec ψ j) := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      have hs3 : ∑ k : Fin D, (2 / hhNorm2 ψ) * (if k = j then hhVec ψ i * hhVec ψ j else 0) =
          (2 / hhNorm2 ψ) * (hhVec ψ i * hhVec ψ j) := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      have hs4 : ∑ k : Fin D, (4 / hhNorm2 ψ ^ 2) * (hhVec ψ i * hhVec ψ j) * hhVec ψ k ^ 2 =
          (4 / hhNorm2 ψ) * (hhVec ψ i * hhVec ψ j) := by
        rw [← Finset.mul_sum]
        change (4 / hhNorm2 ψ ^ 2) * (hhVec ψ i * hhVec ψ j) * hhNorm2 ψ =
          (4 / hhNorm2 ψ) * (hhVec ψ i * hhVec ψ j)
        first
          | (field_simp; ring)
          | field_simp
          | (rw [sq]; field_simp)
      rw [hs1, hs2, hs3, hs4]
      ring
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have hc : ∑ k : Fin D, ((hhEntry ψ i k : ℝ) : ℂ) * ((hhEntry ψ k j : ℝ) : ℂ) =
        (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      exact_mod_cast hreal i j
    rw [hc]
    split_ifs <;> simp

/-- Real symmetric unitary preparing ANY real unit vector `ψ : Fin D → ℝ` from `|0⟩`. -/
noncomputable def realPrepUnitary {D : ℕ} [NeZero D] (ψ : Fin D → ℝ)
    (hnorm : ∑ i : Fin D, ψ i ^ 2 = 1) : Unitary D :=
  ⟨realPrepMat ψ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, realPrepMat_conjTranspose]
    exact realPrepMat_mul_self ψ hnorm⟩

theorem realPrepUnitary_col0 {D : ℕ} [NeZero D] (ψ : Fin D → ℝ)
    (hnorm : ∑ i : Fin D, ψ i ^ 2 = 1) (i : Fin D) :
    (realPrepUnitary ψ hnorm).1 i 0 = (ψ i : ℂ) := by
  simp only [realPrepUnitary, realPrepMat]
  split_ifs with h1
  · -- `ψ 0 = 1` and `∑ ψ_i² = 1` implies `ψ i = 0` for all `i ≠ 0`!
    rw [Matrix.one_apply]
    by_cases hi : i = 0
    · subst hi; simp [h1]
    · rw [if_neg hi]
      have hsum0 : ∑ j ∈ Finset.univ.erase (0 : Fin D), ψ j ^ 2 = 0 := by
        have hs := Finset.add_sum_erase Finset.univ (fun j ↦ ψ j ^ 2) (Finset.mem_univ (0 : Fin D))
        rw [hnorm, h1] at hs; linarith
      have hi0 : ψ i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hψi : ψ i = 0 := sq_eq_zero_iff.mp hi0
      simp [hψi]
  · simp only [Matrix.of_apply]
    have hnv2_eq := hhNorm2_eq ψ hnorm
    have h1m : 1 - ψ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hv0 : hhVec ψ 0 = 1 - ψ 0 := by simp [hhVec]
    have hval : hhEntry ψ i 0 = ψ i := by
      unfold hhEntry
      rw [hnv2_eq, hv0]
      have h2a : (2 : ℝ) * (1 - ψ 0) ≠ 0 := mul_ne_zero two_ne_zero h1m
      have hcancel : 2 / (2 * (1 - ψ 0)) * (hhVec ψ i * (1 - ψ 0)) = hhVec ψ i := by
        calc 2 / (2 * (1 - ψ 0)) * (hhVec ψ i * (1 - ψ 0))
            = hhVec ψ i * ((2 * (1 - ψ 0)) / (2 * (1 - ψ 0))) := by ring
          _ = hhVec ψ i := by rw [div_self h2a, mul_one]
      rw [hcancel]
      unfold hhVec
      ring
    rw [hval]

end RealHouseholderPrep

/-! ## Section 2: Stage C Register Layout, Uniform Permutation Prep & Reversible Collector `uCollect` -/

section StageCRegisters

/-- Number of ancilla qubits to index every permutation `π : Equiv.Perm (Fin (2 ^ n))`. -/
def permBits (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.factorial (2 ^ n))

lemma card_perm_le_two_pow_permBits (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin (2 ^ n))) ≤ 2 ^ permBits n := by
  rw [Fintype.card_perm, Fintype.card_fin]
  exact Nat.le_pow_clog (by norm_num) _

/-- `(∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a` (local stand-in: Mathlib's sum-div lemma is not available here). -/
theorem stageC_sum_div {ι α : Type*} [DivisionSemiring α] (s : Finset ι) (f : ι → α) (a : α) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Total qubits of the Stage C circuit:
`rOracle` `(n + 1) * m` + `rFound` `k * n` + `rCount` `11` + `rPerm` `permBits n`. -/
def stageCQubits (n m k : ℕ) : ℕ :=
  (n + 1) * m + k * n + 11 + permBits n

def scROracle (n m k : ℕ) : QRegister ((n + 1) * m) (stageCQubits n m k) :=
  QRegister.block 0 ((n + 1) * m) (by unfold stageCQubits; omega)

def scRFound (n m k : ℕ) : QRegister (k * n) (stageCQubits n m k) :=
  QRegister.block ((n + 1) * m) (k * n) (by unfold stageCQubits; omega)

def scRCount (n m k : ℕ) : QRegister 11 (stageCQubits n m k) :=
  QRegister.block ((n + 1) * m + k * n) 11 (by unfold stageCQubits; omega)

def scRPerm (n m k : ℕ) : QRegister (permBits n) (stageCQubits n m k) :=
  QRegister.block ((n + 1) * m + k * n + 11) (permBits n) (by unfold stageCQubits; omega)

/-- Canonical numbering of `Equiv.Perm (Fin (2 ^ n))` into `Fin (Fintype.card _)`. -/
noncomputable def permEnum (n : ℕ) : Fin (Fintype.card (Equiv.Perm (Fin (2 ^ n)))) ≃
    Equiv.Perm (Fin (2 ^ n)) :=
  (Fintype.equivFin (Equiv.Perm (Fin (2 ^ n)))).symm

/-- Decode a `permBits n`-qubit index into a permutation (defaulting to `1` on padding indices). -/
noncomputable def decodePerm (n : ℕ) (p : Fin (2 ^ permBits n)) : Equiv.Perm (Fin (2 ^ n)) :=
  if h : p.val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) then
    permEnum n ⟨p.val, h⟩
  else 1

/-- Uniform real amplitude vector over all `N!` permutations on `Fin (2 ^ permBits n)`. -/
noncomputable def unifPermVec (n : ℕ) : Fin (2 ^ permBits n) → ℝ :=
  fun p ↦
    if p.val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) then
      1 / Real.sqrt (Fintype.card (Equiv.Perm (Fin (2 ^ n))) : ℝ)
    else 0

lemma unifPermVec_norm (n : ℕ) : ∑ p : Fin (2 ^ permBits n), unifPermVec n p ^ 2 = 1 := by
  set C := Fintype.card (Equiv.Perm (Fin (2 ^ n)))
  have hCpos : 0 < C := Fintype.card_pos
  have hCle : C ≤ 2 ^ permBits n := card_perm_le_two_pow_permBits n
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCpos
  let emb : Fin C ↪ Fin (2 ^ permBits n) :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hCle⟩,
     fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    have hpt : ∀ i : Fin C, unifPermVec n (emb i) ^ 2 = 1 / (C : ℝ) := by
      intro i
      have hlt : (emb i).val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) := i.isLt
      have hsq : Real.sqrt (Fintype.card (Equiv.Perm (Fin (2 ^ n))) : ℝ) ^ 2 = (C : ℝ) :=
        Real.sq_sqrt hCR.le
      simp only [unifPermVec, if_pos hlt, div_pow, one_pow, hsq]
    simp_rw [hpt]
    simp [hCR.ne']
  · intro p _ hnot
    have hge : ¬ p.val < C := by
      intro hlt; apply hnot; rw [Finset.mem_map]
      exact ⟨⟨p.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hge' : ¬ p.val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) := hge
    simp [unifPermVec, hge']

/-- Real unitary on `permBits n` qubits preparing the exact uniform superposition over all `N!`
permutations (`0` oracle cost when wrapped in `iPhaseU`!). -/
noncomputable def uPrepPermLocal (n : ℕ) : Unitary (2 ^ permBits n) :=
  realPrepUnitary (unifPermVec n) (unifPermVec_norm n)

/-- Canonical `4`-way basis equivalence `Fin (2 ^ stageCQubits n m k) ≃
Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ (k * n)) × Fin (2 ^ 11) × Fin (2 ^ permBits n)`. -/
noncomputable def stageCEquiv (n m k : ℕ) :
    Fin (2 ^ stageCQubits n m k) ≃
      Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ (k * n)) × Fin (2 ^ 11) × Fin (2 ^ permBits n) where
  toFun g :=
    ((scROracle n m k).extractIndex g, (scRFound n m k).extractIndex g,
     (scRCount n m k).extractIndex g, (scRPerm n m k).extractIndex g)
  invFun t :=
    (basisBits (stageCQubits n m k)).symm fun q ↦
      if h1 : q.val < (n + 1) * m then
        basisBits ((n + 1) * m) t.1 ⟨q.val, h1⟩
      else if h2 : q.val < (n + 1) * m + k * n then
        basisBits (k * n) t.2.1 ⟨q.val - (n + 1) * m, by omega⟩
      else if h3 : q.val < (n + 1) * m + k * n + 11 then
        basisBits 11 t.2.2.1 ⟨q.val - ((n + 1) * m + k * n), by omega⟩
      else
        basisBits (permBits n) t.2.2.2 ⟨q.val - ((n + 1) * m + k * n + 11), by
          have := q.isLt; unfold stageCQubits at this; omega⟩
  left_inv g := by
    apply (basisBits (stageCQubits n m k)).injective
    rw [Equiv.apply_symm_apply]
    funext q
    split_ifs with h1 h2 h3
    · rw [QRegister.basisBits_extractIndex]
      exact congrArg (basisBits (stageCQubits n m k) g) (Fin.ext (by simp [scROracle, QRegister.block_apply_val]))
    · rw [QRegister.basisBits_extractIndex]
      exact congrArg (basisBits (stageCQubits n m k) g) (Fin.ext (by simp [scRFound, QRegister.block_apply_val]; omega))
    · rw [QRegister.basisBits_extractIndex]
      exact congrArg (basisBits (stageCQubits n m k) g) (Fin.ext (by simp [scRCount, QRegister.block_apply_val]; omega))
    · rw [QRegister.basisBits_extractIndex]
      exact congrArg (basisBits (stageCQubits n m k) g) (Fin.ext (by simp [scRPerm, QRegister.block_apply_val]; omega))
  right_inv := fun ⟨a, y, c, p⟩ ↦ by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply (basisBits ((n + 1) * m)).injective; funext i
      rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
      simp [scROracle, QRegister.block_apply_val, i.isLt]
    · apply (basisBits (k * n)).injective; funext i
      rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
      have hn1 : ¬ (n + 1) * m + i.val < (n + 1) * m := by omega
      have h2 : (n + 1) * m + i.val < (n + 1) * m + k * n := by have := i.isLt; omega
      simp [scRFound, QRegister.block_apply_val, hn1, h2]
    · apply (basisBits 11).injective; funext i
      rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
      have hn1 : ¬ (n + 1) * m + k * n + i.val < (n + 1) * m := by omega
      have hn2 : ¬ (n + 1) * m + k * n + i.val < (n + 1) * m + k * n := by omega
      have h3 : (n + 1) * m + k * n + i.val < (n + 1) * m + k * n + 11 := by have := i.isLt; omega
      simp [scRCount, QRegister.block_apply_val, hn1, hn2, h3]
    · apply (basisBits (permBits n)).injective; funext i
      rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
      have hn1 : ¬ (n + 1) * m + k * n + 11 + i.val < (n + 1) * m := by omega
      have hn2 : ¬ (n + 1) * m + k * n + 11 + i.val < (n + 1) * m + k * n := by omega
      have hn3 : ¬ (n + 1) * m + k * n + 11 + i.val < (n + 1) * m + k * n + 11 := by omega
      simp [scRPerm, QRegister.block_apply_val, hn1, hn2, hn3]

/-- Deduplicated list of newly marked data items in `a : Fin (2 ^ ((n + 1) * m))`:
collects all distinct `slotData a i` with `slotMark a i = 1`. -/
noncomputable def markedDistinctList {n m : ℕ} (a : Fin (2 ^ ((n + 1) * m))) : List (Fin (2 ^ n)) :=
  ((List.finRange m).filterMap fun i ↦
    if slotMark a i = 1 then some (slotData a i) else none).dedup

lemma markedDistinctList_nodup {n m : ℕ} (a : Fin (2 ^ ((n + 1) * m))) :
    (markedDistinctList a).Nodup :=
  List.nodup_dedup _

lemma mem_markedDistinctList {n m : ℕ} (a : Fin (2 ^ ((n + 1) * m))) (x : Fin (2 ^ n)) :
    x ∈ markedDistinctList a ↔ ∃ i : Fin m, slotMark a i = 1 ∧ slotData a i = x := by
  simp only [markedDistinctList, List.mem_dedup, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hm
    all_goals first
      | exact ⟨i, hm, Option.some.inj hi⟩
      | cases hi
  · rintro ⟨i, hm, rfl⟩
    exact ⟨i, by simp [hm]⟩

/-- Bitwise XOR on `Fin (2 ^ (k * n))` writing a list `ds` starting at slot `c` (mod `k`). -/
noncomputable def xorFoundSlots (n k : ℕ) (hk : 0 < k) (c : ℕ) (ds : List (Fin (2 ^ n)))
    (y : Fin (2 ^ (k * n))) : Fin (2 ^ (k * n)) :=
  (basisBits (k * n)).symm fun w ↦
    let slot : ℕ := w.val / n
    let bit : ℕ := w.val % n
    let delta : ZMod 2 :=
      ((List.range ds.length).filter fun j ↦ (c + j) % k = slot).foldl
        (fun acc j ↦
          if hbit : bit < n then
            acc + basisBits n (ds.getD j 0) ⟨bit, hbit⟩
          else acc) 0
    basisBits (k * n) y w + delta

lemma xorFoundSlots_involutive (n k : ℕ) (hk : 0 < k) (c : ℕ) (ds : List (Fin (2 ^ n))) :
    Function.Involutive (xorFoundSlots n k hk c ds) := by
  intro y
  apply (basisBits (k * n)).injective
  simp only [xorFoundSlots, Equiv.apply_symm_apply]
  funext w
  have hz : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  rw [add_assoc, hz, add_zero]

/-- The `4`-register product carrier of `stageCEquiv`. -/
abbrev stageCProd (n m k : ℕ) : Type :=
  Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ (k * n)) × Fin (2 ^ 11) × Fin (2 ^ permBits n)

private lemma mod_add_sub_cancel_mod (M c d : ℕ) (hM : 0 < M) (hc : c < M) :
    ((c + d) % M + M - d % M) % M = c := by
  have ha : d % M < M := Nat.mod_lt _ hM
  have hsum : (c + d) % M = (c + d % M) % M :=
    calc (c + d) % M
        = (c % M + d % M) % M := Nat.add_mod _ _ _
      _ = (c % M + (d % M) % M) % M := by rw [Nat.mod_mod]
      _ = (c + d % M) % M := (Nat.add_mod _ _ _).symm
  rw [hsum]
  by_cases h : c + d % M < M
  · rw [Nat.mod_eq_of_lt h]
    have hsub : c + d % M + M - d % M = M + c := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  · have h2 : (c + d % M) % M = c + d % M - M := by
      have hsp : c + d % M = M + (c + d % M - M) := by omega
      conv_lhs => rw [hsp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have hsub : c + d % M - M + M - d % M = c := by omega
    rw [hsub, Nat.mod_eq_of_lt hc]

private lemma mod_sub_add_cancel_mod (M c' d : ℕ) (hM : 0 < M) (hc' : c' < M) :
    ((c' + M - d % M) % M + d) % M = c' := by
  have ha : d % M < M := Nat.mod_lt _ hM
  have h1 : (c' + M - d % M) % M + d % M = if c' < d % M then c' + M else c' := by
    split_ifs with hy
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hsp : c' + M - d % M = M + (c' - d % M) := by omega
      conv_lhs => rw [hsp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  calc ((c' + M - d % M) % M + d) % M
      = ((c' + M - d % M) % M % M + d % M) % M := Nat.add_mod _ _ _
    _ = ((c' + M - d % M) % M + d % M) % M := by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hM)]
    _ = (if c' < d % M then c' + M else c') % M := by rw [h1]
    _ = c' := by
      split_ifs
      · exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt hc')
      · exact Nat.mod_eq_of_lt hc'

/-- Explicit reversible collector bijection on `Fin (2 ^ stageCQubits n m k)`:
leaves `(rOracle, rPerm)` untouched, XORs `markedDistinctList a` into `rFound[c .. c + |D| - 1]`,
and shifts `rCount` from `c` to `(c + |D|) mod 2^11`! -/
noncomputable def collectPerm (n m k : ℕ) (hk : 0 < k) :
    Equiv.Perm (Fin (2 ^ stageCQubits n m k)) :=
  Equiv.trans (stageCEquiv n m k)
    (Equiv.trans ({
      toFun := (fun ⟨a, y, c, p⟩ ↦
        let ds := markedDistinctList a
        (a, xorFoundSlots n k hk c.val ds y,
         ⟨(c.val + ds.length) % 2 ^ 11, Nat.mod_lt _ (by positivity)⟩, p)),
      invFun := (fun ⟨a, y, c', p⟩ ↦
        let ds := markedDistinctList a
        let c0 := (c'.val + 2 ^ 11 - ds.length % 2 ^ 11) % 2 ^ 11
        (a, xorFoundSlots n k hk c0 ds y, ⟨c0, Nat.mod_lt _ (by positivity)⟩, p)),
      left_inv := fun ⟨a, y, c, p⟩ ↦ by
        dsimp only
        have hc_eq := mod_add_sub_cancel_mod (2 ^ 11) c.val (markedDistinctList a).length (by decide) c.isLt
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (Fin.ext (by dsimp only; exact hc_eq)) rfl))
        dsimp only
        rw [hc_eq, xorFoundSlots_involutive],
      right_inv := fun ⟨a, y, c', p⟩ ↦ by
        dsimp only
        have hc'_eq := mod_sub_add_cancel_mod (2 ^ 11) c'.val (markedDistinctList a).length (by decide) c'.isLt
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (Fin.ext (by dsimp only; exact hc'_eq)) rfl))
        dsimp only
        exact xorFoundSlots_involutive n k hk _ (markedDistinctList a) y } : stageCProd n m k ≃ stageCProd n m k) (stageCEquiv n m k).symm)

/-- Real collector permutation unitary (`0` oracle cost when wrapped in `iPhaseU`!). -/
noncomputable def uCollect (n m k : ℕ) (hk : 0 < k) : Unitary (2 ^ stageCQubits n m k) :=
  permutationUnitary (collectPerm n m k hk)

/-- Controlled permutation unitary applying `decodePerm n p` to ALL `m` data slots of `rOracle`
(real permutation unitary -> `0` oracle cost when wrapped in `iPhaseU`!). -/
noncomputable def applyPermData (n m k : ℕ) : Equiv.Perm (Fin (2 ^ stageCQubits n m k)) :=
  Equiv.trans (stageCEquiv n m k)
    (Equiv.trans ({
      toFun := (fun ⟨a, y, c, p⟩ ↦
        let π := decodePerm n p
        ((slotEquiv n m).symm (fun i ↦ π (slotData a i), slotMark a), y, c, p)),
      invFun := (fun ⟨a, y, c, p⟩ ↦
        let π := decodePerm n p
        ((slotEquiv n m).symm (fun i ↦ π.symm (slotData a i), slotMark a), y, c, p)),
      left_inv := fun ⟨a, y, c, p⟩ ↦ by
        dsimp only
        have hd : ∀ x, slotData ((slotEquiv n m).symm x) = x.1 := fun x ↦
          congrArg Prod.fst ((slotEquiv n m).apply_symm_apply x)
        have hm : ∀ x, slotMark ((slotEquiv n m).symm x) = x.2 := fun x ↦
          congrArg Prod.snd ((slotEquiv n m).apply_symm_apply x)
        refine Prod.ext ?_ rfl
        rw [hd, hm]
        simp only [Equiv.symm_apply_apply]
        exact (slotEquiv n m).symm_apply_apply a,
      right_inv := fun ⟨a, y, c, p⟩ ↦ by
        dsimp only
        have hd : ∀ x, slotData ((slotEquiv n m).symm x) = x.1 := fun x ↦
          congrArg Prod.fst ((slotEquiv n m).apply_symm_apply x)
        have hm : ∀ x, slotMark ((slotEquiv n m).symm x) = x.2 := fun x ↦
          congrArg Prod.snd ((slotEquiv n m).apply_symm_apply x)
        refine Prod.ext ?_ rfl
        rw [hd, hm]
        simp only [Equiv.apply_symm_apply]
        exact (slotEquiv n m).symm_apply_apply a } : stageCProd n m k ≃ stageCProd n m k) (stageCEquiv n m k).symm)

noncomputable def uApplyPerm (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  permutationUnitary (applyPermData n m k)

end StageCRegisters

/-! ## Section 3: Exact Single-Slice Grover Rotation & Exact `sin²((2t+1) arcsin √(c/M))` Hit Prob -/

section SingleSliceGrover

/-- Standard 1-slot phase oracle flipping sign on marked subset `T ⊆ Fin M`. -/
noncomputable def slicePhaseOracle {M : ℕ} (T : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun x ↦ if x ∈ T then (-1 : ℂ) else 1

/-- Standard 1-slot Grover diffuser `2 |u⟩⟨u| - I` on `Fin M` (`0 < M`). -/
noncomputable def sliceDiffuser (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ (2 / (M : ℂ)) - (if i = j then 1 else 0)

/-- Uniform state `|u⟩ = (1/√M) ∑ |x⟩` on `Fin M`. -/
noncomputable def sliceUnifVec (M : ℕ) : Fin M → ℂ :=
  fun _ ↦ ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)

/-- Normalized marked basis vector `|G_T⟩` on `Fin M` (zero if `T = ∅`). -/
noncomputable def sliceGoodVec {M : ℕ} (T : Finset (Fin M)) : Fin M → ℂ :=
  fun x ↦ if x ∈ T then ((1 / Real.sqrt (T.card : ℝ) : ℝ) : ℂ) else 0

/-- Normalized unmarked basis vector `|B_T⟩` on `Fin M` (zero if `T = univ`). -/
noncomputable def sliceBadVec {M : ℕ} (T : Finset (Fin M)) : Fin M → ℂ :=
  fun x ↦ if x ∉ T then ((1 / Real.sqrt ((M - T.card : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- Exact 2D Grover rotation state `sin(φ) |G_T⟩ + cos(φ) |B_T⟩` on `Fin M`. -/
noncomputable def sliceAngleVec {M : ℕ} (T : Finset (Fin M)) (φ : ℝ) : Fin M → ℂ :=
  fun x ↦ (Real.sin φ : ℂ) * sliceGoodVec T x + (Real.cos φ : ℂ) * sliceBadVec T x

lemma sliceUnifVec_eq_angle {M : ℕ} (T : Finset (Fin M))
    (hc1 : 1 ≤ T.card) (hcM : T.card < M) :
    sliceUnifVec M = sliceAngleVec T (Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))) := by
  have hc_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hc1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMc_pos : (0 : ℝ) < ((M - T.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - T.card)
  have hratio_le : (T.card : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast hcM.le
  have hsq_le : Real.sqrt ((T.card : ℝ) / (M : ℝ)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hratio_le
  have hsin : Real.sin (Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))) =
      Real.sqrt ((T.card : ℝ) / (M : ℝ)) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((T.card : ℝ) / (M : ℝ))]) hsq_le
  have hcos : Real.cos (Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))) =
      Real.sqrt (((M - T.card : ℕ) : ℝ) / (M : ℝ)) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by positivity)]
    congr 1
    rw [Nat.cast_sub hcM.le]; field_simp [hM_pos.ne']
  funext x
  simp only [sliceUnifVec, sliceAngleVec, sliceGoodVec, sliceBadVec, hsin, hcos]
  by_cases hx : x ∈ T
  · simp only [hx, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
    rw [← Complex.ofReal_mul, Real.sqrt_div hc_pos.le]
    congr 1; field_simp [(Real.sqrt_pos.mpr hc_pos).ne', (Real.sqrt_pos.mpr hM_pos).ne']
  · simp only [hx, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
    rw [← Complex.ofReal_mul, Real.sqrt_div hMc_pos.le]
    congr 1; field_simp [(Real.sqrt_pos.mpr hMc_pos).ne', (Real.sqrt_pos.mpr hM_pos).ne']

/-- Exact single Grover iteration `(D * O_T) |φ⟩ = |φ + 2 θ⟩` where `θ = arcsin √(|T|/M)`! -/
theorem sliceGrover_step_action {M : ℕ} (T : Finset (Fin M))
    (hc1 : 1 ≤ T.card) (hcM : T.card < M) (φ : ℝ) :
    let θ := Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))
    (sliceDiffuser M * slicePhaseOracle T) *ᵥ sliceAngleVec T φ =
      sliceAngleVec T (φ + 2 * θ) := by
  intro θ
  have hc_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hc1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMc_pos : (0 : ℝ) < ((M - T.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - T.card)
  have hratio_le : (T.card : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast hcM.le
  have hsinθ : Real.sin θ = Real.sqrt ((T.card : ℝ) / (M : ℝ)) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((T.card : ℝ) / (M : ℝ))])
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hratio_le)
  have hcosθ : Real.cos θ = Real.sqrt (((M - T.card : ℕ) : ℝ) / (M : ℝ)) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by positivity)]
    congr 1; rw [Nat.cast_sub hcM.le]; field_simp [hM_pos.ne']
  have hO : slicePhaseOracle T *ᵥ sliceAngleVec T φ = sliceAngleVec T (-φ) := by
    funext x
    simp only [slicePhaseOracle, Matrix.mulVec_diagonal, sliceAngleVec, sliceGoodVec, sliceBadVec,
      Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
    by_cases hx : x ∈ T <;> simp [hx] <;> ring
  rw [← Matrix.mulVec_mulVec, hO]
  -- Compute `∑ y, sliceAngleVec T (-φ) y = √M * cos(φ + θ)`:
  have hsumG : ∑ y : Fin M, sliceGoodVec T y = (Real.sqrt (T.card : ℝ) : ℂ) := by
    simp only [sliceGoodVec, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (T.card : ℝ) * Real.sqrt (T.card : ℝ) = (T.card : ℝ) :=
      Real.mul_self_sqrt hc_pos.le
    have hne : Real.sqrt (T.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    first
      | (rw [mul_one_div, div_eq_iff hne, hsq])
      | (field_simp [hne]; linarith)
  have hsumB : ∑ y : Fin M, sliceBadVec T y = (Real.sqrt ((M - T.card : ℕ) : ℝ) : ℂ) := by
    have hcard : (Finset.univ.filter fun y : Fin M ↦ y ∉ T).card = M - T.card := by
      have : (Finset.univ.filter fun y : Fin M ↦ y ∉ T) = Tᶜ := by ext y; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
    simp only [sliceBadVec, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt ((M - T.card : ℕ) : ℝ) * Real.sqrt ((M - T.card : ℕ) : ℝ) =
        ((M - T.card : ℕ) : ℝ) := Real.mul_self_sqrt hMc_pos.le
    have hne : Real.sqrt ((M - T.card : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMc_pos).ne'
    first
      | (rw [mul_one_div, div_eq_iff hne, hsq])
      | (field_simp [hne]; linarith)
  have hsum_all : ∑ y : Fin M, sliceAngleVec T (-φ) y =
      ((Real.sqrt (M : ℝ) * Real.cos (φ + θ) : ℝ) : ℂ) := by
    simp only [sliceAngleVec, Finset.sum_add_distrib, ← Finset.mul_sum, hsumG, hsumB]
    have hMne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hreal : Real.sin (-φ) * Real.sqrt (T.card : ℝ) +
        Real.cos (-φ) * Real.sqrt ((M - T.card : ℕ) : ℝ) =
        Real.sqrt (M : ℝ) * Real.cos (φ + θ) := by
      rw [Real.sin_neg, Real.cos_neg, Real.cos_add, hsinθ, hcosθ,
        Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      first
        | (field_simp; ring)
        | field_simp
    exact_mod_cast hreal
  funext x
  simp only [sliceDiffuser, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow : ∑ y : Fin M, ((2 / (M : ℂ)) - (if x = y then 1 else 0)) * sliceAngleVec T (-φ) y =
      (2 / (M : ℂ)) * (∑ y : Fin M, sliceAngleVec T (-φ) y) - sliceAngleVec T (-φ) x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrow, hsum_all]
  simp only [sliceAngleVec, sliceGoodVec, sliceBadVec, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
  by_cases hx : x ∈ T
  · simp only [hx, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
    have htrig : 2 * Real.cos (φ + θ) * Real.sin θ + Real.sin φ = Real.sin (φ + 2 * θ) := by
      have h1 := Real.sin_add (φ + θ) θ
      have h2 := Real.sin_sub (φ + θ) θ
      rw [show φ + θ + θ = φ + 2 * θ by ring] at h1
      rw [add_sub_cancel_right] at h2
      linarith
    have hMsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hMne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hcne : Real.sqrt (T.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    have hR : (2 / (M : ℝ)) * (Real.sqrt (M : ℝ) * Real.cos (φ + θ)) -
        (-Real.sin φ) * (1 / Real.sqrt (T.card : ℝ)) =
        Real.sin (φ + 2 * θ) * (1 / Real.sqrt (T.card : ℝ)) := by
      rw [← htrig, hsinθ, Real.sqrt_div hc_pos.le,
        show (2 : ℝ) / (M : ℝ) = 2 / (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) by rw [hMsq]]
      first
        | (field_simp; ring)
        | field_simp
    have hC := congrArg Complex.ofReal hR
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.ofReal_one] at hC ⊢
    exact hC
  · simp only [hx, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
    have htrig : 2 * Real.cos (φ + θ) * Real.cos θ - Real.cos φ = Real.cos (φ + 2 * θ) := by
      have h1 := Real.cos_add (φ + θ) θ
      have h2 := Real.cos_sub (φ + θ) θ
      rw [show φ + θ + θ = φ + 2 * θ by ring] at h1
      rw [add_sub_cancel_right] at h2
      linarith
    have hMsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hMne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hMcne : Real.sqrt ((M - T.card : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMc_pos).ne'
    have hR : (2 / (M : ℝ)) * (Real.sqrt (M : ℝ) * Real.cos (φ + θ)) -
        Real.cos φ * (1 / Real.sqrt ((M - T.card : ℕ) : ℝ)) =
        Real.cos (φ + 2 * θ) * (1 / Real.sqrt ((M - T.card : ℕ) : ℝ)) := by
      rw [← htrig, hcosθ, Real.sqrt_div hMc_pos.le,
        show (2 : ℝ) / (M : ℝ) = 2 / (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) by rw [hMsq]]
      first
        | (field_simp; ring)
        | field_simp
    have hC := congrArg Complex.ofReal hR
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.ofReal_one] at hC ⊢
    exact hC

/-- **Exact `t`-Iteration Slice-Grover State (`0` `sorry`):**
`(D * O_T)^t |u⟩ = |((2 t + 1) * arcsin √(|T|/M))⟩`! -/
theorem sliceGrover_t_action {M : ℕ} (T : Finset (Fin M))
    (hc1 : 1 ≤ T.card) (hcM : T.card < M) (t : ℕ) :
    let θ := Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))
    (sliceDiffuser M * slicePhaseOracle T) ^ t *ᵥ sliceUnifVec M =
      sliceAngleVec T ((2 * (t : ℝ) + 1) * θ) := by
  intro θ
  induction t with
  | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul]
      exact sliceUnifVec_eq_angle T hc1 hcM
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, sliceGrover_step_action T hc1 hcM]
      congr 1; push_cast; ring

/-- **Exact Single-Slice Hit Probability (`0` `sorry`):**
After `t` slice-Grover iterations on a slice of size `M` containing `1 ≤ |T| < M` targets,
the total squared amplitude on `T` equals `sin²((2 t + 1) * arcsin √(|T|/M))` IDENTICALLY! -/
theorem sliceGrover_hitProb_exact {M : ℕ} (T : Finset (Fin M))
    (hc1 : 1 ≤ T.card) (hcM : T.card < M) (t : ℕ) :
    ∑ x ∈ T, Complex.normSq (((sliceDiffuser M * slicePhaseOracle T) ^ t *ᵥ sliceUnifVec M) x) =
      Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))) ^ 2 := by
  rw [sliceGrover_t_action T hc1 hcM t]
  set φ := (2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((T.card : ℝ) / (M : ℝ)))
  have hc_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hc1
  have hpt : ∀ x ∈ T, Complex.normSq (sliceAngleVec T φ x) = Real.sin φ ^ 2 / (T.card : ℝ) := by
    intro x hx
    simp only [sliceAngleVec, sliceGoodVec, sliceBadVec, hx, ↓reduceIte, not_true_eq_false,
      mul_zero, add_zero, ← Complex.ofReal_mul, Complex.normSq_ofReal]
    field_simp
    rw [Real.sq_sqrt hc_pos.le]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  field_simp [hc_pos.ne']

end SingleSliceGrover

/-! ## Section 4: Supermartingale `qWhile` Engine & Exact `act 1` / `act 2` / `act 4` Combinatorics -/

section SupermartingaleQWhile

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- **Universal `qWhile` Supermartingale Cost Bound (`0` `sorry`):**
If an invariant `Inv` is preserved by guarded loop iterations and `Φ : CQState → ℝ≥0∞` satisfies
`expectedCost model body s + Φ (((interp body).toStateFun s).restrict guard) ≤ Φ s` on every
active `Inv` state `s`, then `expectedCost model (.qWhile guard body) state ≤ Φ (state.restrict guard)`! -/
theorem qWhile_supermartingale_cost_le (model : CostModel d)
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (Inv : CQState (Store Var) d → Prop) (Φ : CQState (Store Var) d → ℝ≥0∞)
    (hInv_step : ∀ s, Inv s → Inv (((interp body).toStateFun s).restrict guard))
    (hStep : ∀ s, Inv s →
      expectedCost model body s + Φ (((interp body).toStateFun s).restrict guard) ≤ Φ s)
    (state : CQState (Store Var) d) (hInv0 : Inv (state.restrict guard)) :
    expectedCost model (.qWhile guard body) state ≤ Φ (state.restrict guard) := by
  have hInv_n : ∀ n : ℕ, Inv (activeIter guard body n state) := by
    intro n
    induction n with
    | zero => simpa [activeIter_zero] using hInv0
    | succ n ih => rw [activeIter_succ']; exact hInv_step _ ih
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, expectedCost model body (activeIter guard body i state)) +
        Φ (activeIter guard body N state) ≤ Φ (state.restrict guard) := by
    intro N
    induction N with
    | zero => simp [activeIter_zero]
    | succ N ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hstepN := hStep (activeIter guard body N state) (hInv_n N)
        rw [← activeIter_succ'] at hstepN
        exact (add_le_add le_rfl hstepN).trans ih
  rw [expectedCost_qWhile_eq_tsum, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ le_trans le_self_add (hpartial N)

/-- **Universal `qWhile` Supermartingale Expected-Iterations & Almost-Sure Termination Bound:**
If a nonnegative potential `Ψ` drops by at least `s.trace` per guarded loop iteration on `Inv`,
then `expectedIterations guard body state ≤ Ψ (state.restrict guard)`! -/
theorem qWhile_supermartingale_iters_le
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (Inv : CQState (Store Var) d → Prop) (Ψ : CQState (Store Var) d → ℝ≥0∞)
    (hInv_step : ∀ s, Inv s → Inv (((interp body).toStateFun s).restrict guard))
    (hStep : ∀ s, Inv s →
      (s.trace : ℝ≥0∞) + Ψ (((interp body).toStateFun s).restrict guard) ≤ Ψ s)
    (state : CQState (Store Var) d) (hInv0 : Inv (state.restrict guard)) :
    expectedIterations guard body state ≤ Ψ (state.restrict guard) := by
  have hInv_n : ∀ n : ℕ, Inv (activeIter guard body n state) := by
    intro n
    induction n with
    | zero => simpa [activeIter_zero] using hInv0
    | succ n ih => rw [activeIter_succ']; exact hInv_step _ ih
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, ((activeIter guard body i state).trace : ℝ≥0∞)) +
        Ψ (activeIter guard body N state) ≤ Ψ (state.restrict guard) := by
    intro N
    induction N with
    | zero => simp [activeIter_zero]
    | succ N ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hstepN := hStep (activeIter guard body N state) (hInv_n N)
        rw [← activeIter_succ'] at hstepN
        exact (add_le_add le_rfl hstepN).trans ih
  rw [expectedIterations, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ le_trans le_self_add (hpartial N)

end SupermartingaleQWhile

section ExactCombinatorics

/-- **Exact `act 1` Distinct-Target Expectation Identity (`0` `sorry`, zero approximation!):**
When `m` independent slots each sample `Fin (2 ^ n)` with probability distribution `w` satisfying
`∑ x, w x = 1` and `∀ t ∈ R, w t = p / |R|`, the expected number of DISTINCT elements of `R`
sampled across all `m` slots equals `|R| * (1 - (1 - p / |R|) ^ m)` IDENTICALLY! -/
theorem act1_distinct_expect_eq {N m : ℕ} (R : Finset (Fin N)) (w : Fin N → ℝ) (p : ℝ)
    (hsum : ∑ x : Fin N, w x = 1)
    (hunif : ∀ t ∈ R, w t = p / (R.card : ℝ)) :
    ∑ xs : Fin m → Fin N,
      (∏ i : Fin m, w (xs i)) * (((Finset.univ.image xs ∩ R).card : ℕ) : ℝ) =
      (R.card : ℝ) * (1 - (1 - p / (R.card : ℝ)) ^ m) := by
  have hcard : ∀ xs : Fin m → Fin N,
      (((Finset.univ.image xs ∩ R).card : ℕ) : ℝ) =
        ∑ t ∈ R, if t ∈ Finset.univ.image xs then (1 : ℝ) else 0 := by
    intro xs
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have htot : ∑ xs : Fin m → Fin N, ∏ i : Fin m, w (xs i) = 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin m) (x : Fin N) ↦ w x]
    simp [hsum]
  have hterm : ∀ t ∈ R,
      ∑ xs : Fin m → Fin N, (∏ i : Fin m, w (xs i)) * (if t ∈ Finset.univ.image xs then (1 : ℝ) else 0) =
        1 - (1 - p / (R.card : ℝ)) ^ m := by
    intro t ht
    have hsplit : ∀ xs : Fin m → Fin N,
        (∏ i : Fin m, w (xs i)) * (if t ∈ Finset.univ.image xs then (1 : ℝ) else 0) =
          (∏ i : Fin m, w (xs i)) -
          (∏ i : Fin m, if xs i = t then (0 : ℝ) else w (xs i)) := by
      intro xs
      by_cases hmem : t ∈ Finset.univ.image xs
      · rw [if_pos hmem, mul_one]
        obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hmem
        have hprod0 : ∏ i : Fin m, (if xs i = t then (0 : ℝ) else w (xs i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hprod0, sub_zero]
      · rw [if_neg hmem, mul_zero]
        have hne : ∀ i : Fin m, xs i ≠ t := fun i hi ↦
          hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        have hprod_eq : ∏ i : Fin m, (if xs i = t then (0 : ℝ) else w (xs i)) =
            ∏ i : Fin m, w (xs i) :=
          Finset.prod_congr rfl fun i _ ↦ if_neg (hne i)
        rw [hprod_eq, sub_self]
    simp_rw [hsplit, Finset.sum_sub_distrib, htot]
    congr 1
    rw [← Fintype.prod_sum fun (_ : Fin m) (x : Fin N) ↦ if x = t then (0 : ℝ) else w x]
    have h1 : ∑ x : Fin N, (if x = t then (0 : ℝ) else w x) = 1 - p / (R.card : ℝ) := by
      have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ t)
      have hite : ∑ x : Fin N, (if x = t then (0 : ℝ) else w x) =
          ∑ x ∈ Finset.univ.erase t, w x := by
        have hfeq : Finset.univ.filter (fun x : Fin N ↦ ¬ x = t) = Finset.univ.erase t := by
          ext x; simp [Finset.mem_erase]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, hfeq]
      rw [hite]
      rw [hunif t ht, hsum] at hadd
      linarith
    simp [h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- **Exact `act 4` 1D-Marginal Hypergeometric Expectation Identity (`0` `sorry`):**
Averaging `∑ j : Fin m, qHit (sliceCount m M hM (R.image π) j)` uniformly over all `π : Equiv.Perm`
equals `m * ∑ c ∈ range (r + 1), hypergeomPMF (m * M) M r c * qHit c` IDENTICALLY! -/
theorem perm_avg_act4_expect_eq {m M r : ℕ} (hm : 0 < m) (hM : 0 < M)
    (R : Finset (Fin (m * M))) (hR : R.card = r) (qHit : ℕ → ℝ) :
    ((∑ π : Equiv.Perm (Fin (m * M)),
        ∑ j : Fin m, qHit (sliceCount m M hM (R.image π) j)) : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) =
      (m : ℝ) * ∑ c ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r c * qHit c := by
  have hr_le : r ≤ m * M := by
    rw [← hR]; exact (Finset.card_le_univ R).trans (by simp)
  rw [Finset.sum_comm, stageC_sum_div]
  have hslot : ∀ j : Fin m,
      ((∑ π : Equiv.Perm (Fin (m * M)), qHit (sliceCount m M hM (R.image π) j)) : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) =
        ∑ c ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r c * qHit c := by
    intro j
    have himg : ∀ π : Equiv.Perm (Fin (m * M)), R.image (⇑π) = R.map π.toEmbedding :=
      fun π ↦ by ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    simp only [himg, Fintype.card_perm, Fintype.card_fin]
    rw [perm_avg_eq_powersetCard_avg R hR (fun T ↦ qHit (sliceCount m M hM T j))]
    exact powersetCard_avg_sliceCount hm hM hr_le j qHit
  rw [Finset.sum_congr rfl fun j _ ↦ hslot j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### Exact RGS-to-Partition Bijection & `act 2` Combinatorial Fiber Bound -/

/-- Left-to-right canonical RGS state transition tracking `(seenDistinct, rgsCode)`. -/
def rgsStep {α : Type*} [DecidableEq α] (st : List α × List ℕ) (x : α) : List α × List ℕ :=
  match st.1.idxOf? x with
  | some idx => (st.1, st.2 ++ [idx])
  | none     => (st.1 ++ [x], st.2 ++ [st.1.length])

lemma rgsNumBlocks_nil : rgsNumBlocks [] = 0 := rfl

lemma rgsNumBlocks_append_singleton (s : List ℕ) (v : ℕ)
    (hv : v ≤ rgsNumBlocks s) :
    rgsNumBlocks (s ++ [v]) =
      if v = rgsNumBlocks s then rgsNumBlocks s + 1 else rgsNumBlocks s := by
  cases s with
  | nil =>
      simp only [rgsNumBlocks, List.isEmpty_nil, ↓reduceIte] at hv ⊢
      have hv0 : v = 0 := by omega
      subst hv0; decide
  | cons a tl =>
      simp only [rgsNumBlocks, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at hv ⊢
      split_ifs with heq
      · rw [heq]; omega
      · omega

lemma mem_genRGS_iff_snoc (r : ℕ) (s : List ℕ) (v : ℕ) :
    s ++ [v] ∈ genRGS (r + 1) ↔ s ∈ genRGS r ∧ v ≤ rgsNumBlocks s := by
  simp only [genRGS, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨s', hs', v', hv', heq⟩
    have hs_eq : s' = s ∧ v' = v := by
      have hlen : s'.length = s.length := by
        have := congrArg List.length heq; simp at this; exact this
      exact List.append_inj heq hlen |> fun ⟨h1, h2⟩ ↦ ⟨h1, List.cons.inj h2 |>.1⟩
    rcases hs_eq with ⟨rfl, rfl⟩
    refine ⟨hs', ?_⟩
    cases s' with
    | nil => simp [rgsNumBlocks] at hv' ⊢; omega
    | cons a tl => simp [rgsNumBlocks] at hv' ⊢; omega
  · rintro ⟨hs, hv⟩
    refine ⟨s, hs, v, ?_, rfl⟩
    cases s with
    | nil => simp [rgsNumBlocks] at hv ⊢; omega
    | cons a tl => simp [rgsNumBlocks] at hv ⊢; omega

lemma mem_genRGS_length {r : ℕ} {σ : List ℕ} (hσ : σ ∈ genRGS r) : σ.length = r := by
  induction r generalizing σ with
  | zero => simp [genRGS] at hσ; subst hσ; rfl
  | succ r ih =>
      simp only [genRGS, List.mem_flatMap, List.mem_map, List.mem_range] at hσ
      rcases hσ with ⟨s, hs, v, _, rfl⟩
      simp [ih hs]

lemma mem_genRGS_lt_numBlocks {r : ℕ} {σ : List ℕ} (hσ : σ ∈ genRGS r) :
    ∀ x ∈ σ, x < rgsNumBlocks σ := by
  induction r generalizing σ with
  | zero => simp [genRGS] at hσ; subst hσ; simp
  | succ r ih =>
      simp only [genRGS, List.mem_flatMap, List.mem_map, List.mem_range] at hσ
      rcases hσ with ⟨s, hs, v, hv, rfl⟩
      have hv_le : v ≤ rgsNumBlocks s := by
        cases s <;> simp [rgsNumBlocks] at hv ⊢ <;> omega
      have hnb := rgsNumBlocks_append_singleton s v hv_le
      intro x hx
      rw [hnb]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxs | rfl
      · have hlt := ih hs x hxs
        split_ifs <;> omega
      · split_ifs with heq <;> omega

private lemma rgsStep_preserves_inv {α : Type*} [DecidableEq α]
    (xs : List α) (st : List α × List ℕ) (x : α)
    (hnodup : st.1.Nodup) (hgen : st.2 ∈ genRGS xs.length)
    (hnb : rgsNumBlocks st.2 = st.1.length) (hlen : st.2.length = xs.length)
    (hget : ∀ (i : ℕ) (hi : i < xs.length) (hi2 : i < st.2.length),
      ∃ hlt : st.2[i] < st.1.length, st.1[st.2[i]]'hlt = xs[i])
    (hmem : ∀ y ∈ st.1, y ∈ xs) :
    (rgsStep st x).1.Nodup ∧
    (rgsStep st x).2 ∈ genRGS (xs ++ [x]).length ∧
    rgsNumBlocks (rgsStep st x).2 = (rgsStep st x).1.length ∧
    (rgsStep st x).2.length = (xs ++ [x]).length ∧
    (∀ (i : ℕ) (hi : i < (xs ++ [x]).length) (hi2 : i < (rgsStep st x).2.length),
      ∃ hlt : (rgsStep st x).2[i] < (rgsStep st x).1.length,
        (rgsStep st x).1[(rgsStep st x).2[i]]'hlt = (xs ++ [x])[i]) ∧
    (∀ y ∈ (rgsStep st x).1, y ∈ xs ++ [x]) := by
  unfold rgsStep
  cases hidx : st.1.idxOf? x with
  | some idx =>
      dsimp only
      have hidx_lt : idx < st.1.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hidx_get : st.1[idx]'hidx_lt = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
      have hidx_le : idx ≤ rgsNumBlocks st.2 := by omega
      have hgen' : st.2 ++ [idx] ∈ genRGS (xs ++ [x]).length := by
        rw [List.length_append, List.length_singleton]
        exact (mem_genRGS_iff_snoc xs.length st.2 idx).mpr ⟨hgen, hidx_le⟩
      have hnb' : rgsNumBlocks (st.2 ++ [idx]) = st.1.length := by
        rw [rgsNumBlocks_append_singleton st.2 idx hidx_le,
          if_neg (show ¬ idx = rgsNumBlocks st.2 by omega), hnb]
      refine ⟨hnodup, hgen', hnb', by simp [hlen], ?_,
        fun y hy ↦ List.mem_append_left _ (hmem y hy)⟩
      intro i hi hi2
      have hi_lt : i < xs.length + 1 := by simpa using hi
      have hi2_lt : i < st.2.length + 1 := by simpa using hi2
      by_cases hil : i < xs.length
      · obtain ⟨hlt, hg⟩ := hget i hil (by omega)
        have heq1 : (st.2 ++ [idx])[i]'hi2 = st.2[i]'(by omega) :=
          List.getElem_append_left (by omega)
        have heq2 : (xs ++ [x])[i]'hi = xs[i]'hil := List.getElem_append_left hil
        refine ⟨by rw [heq1]; exact hlt, ?_⟩
        rw [heq2, ← hg]
        congr 1
      · have hieq : i = xs.length := by omega
        subst hieq
        have heq1 : (st.2 ++ [idx])[xs.length]'hi2 = idx := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
        have heq2 : (xs ++ [x])[xs.length]'hi = x := by
          rw [List.getElem_append_right (le_refl _)]
          simp
        refine ⟨by rw [heq1]; exact hidx_lt, ?_⟩
        rw [heq2, ← hidx_get]
        congr 1
  | none =>
      dsimp only
      have hx_not : x ∉ st.1 := List.idxOf?_eq_none_iff.mp hidx
      have hnodup' : (st.1 ++ [x]).Nodup :=
        List.nodup_append.mpr ⟨hnodup, List.nodup_singleton x, fun a ha b hb hab ↦ by
          simp only [List.mem_singleton] at hb; subst hb; exact hx_not (hab ▸ ha)⟩
      have hle : st.1.length ≤ rgsNumBlocks st.2 := by omega
      have hgen' : st.2 ++ [st.1.length] ∈ genRGS (xs ++ [x]).length := by
        rw [List.length_append, List.length_singleton]
        exact (mem_genRGS_iff_snoc xs.length st.2 st.1.length).mpr ⟨hgen, hle⟩
      have hnb' : rgsNumBlocks (st.2 ++ [st.1.length]) = (st.1 ++ [x]).length := by
        rw [rgsNumBlocks_append_singleton st.2 st.1.length hle, if_pos hnb.symm, hnb]; simp
      refine ⟨hnodup', hgen', hnb', by simp [hlen], ?_, ?_⟩
      · intro i hi hi2
        have hi_lt : i < xs.length + 1 := by simpa using hi
        have hi2_lt : i < st.2.length + 1 := by simpa using hi2
        by_cases hil : i < xs.length
        · obtain ⟨hlt, hg⟩ := hget i hil (by omega)
          have heq1 : (st.2 ++ [st.1.length])[i]'hi2 = st.2[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have heq2 : (xs ++ [x])[i]'hi = xs[i]'hil := List.getElem_append_left hil
          have hlt' : (st.2 ++ [st.1.length])[i]'hi2 < (st.1 ++ [x]).length := by
            rw [heq1, List.length_append, List.length_singleton]; omega
          refine ⟨hlt', ?_⟩
          have hidx_eq : (st.1 ++ [x])[(st.2 ++ [st.1.length])[i]'hi2]'hlt' =
              (st.1 ++ [x])[st.2[i]'(by omega)]'(by simp; omega) := by
            congr 1
          rw [hidx_eq, List.getElem_append_left hlt, hg, ← heq2]
        · have hieq : i = xs.length := by omega
          subst hieq
          have heq1 : (st.2 ++ [st.1.length])[xs.length]'hi2 = st.1.length := by
            rw [List.getElem_append_right (by omega)]
            simp [hlen]
          have heq2 : (xs ++ [x])[xs.length]'hi = x := by
            rw [List.getElem_append_right (le_refl _)]
            simp
          have hlt' : (st.2 ++ [st.1.length])[xs.length]'hi2 < (st.1 ++ [x]).length := by
            rw [heq1]; simp
          refine ⟨hlt', ?_⟩
          have hidx_eq : (st.1 ++ [x])[(st.2 ++ [st.1.length])[xs.length]'hi2]'hlt' =
              (st.1 ++ [x])[st.1.length]'(by simp) := by
            congr 1
          rw [hidx_eq, List.getElem_append_right (le_refl _)]; simp [heq2]
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy ⊢
        rcases hy with hys | rfl
        · exact Or.inl (hmem y hys)
        · exact Or.inr rfl

/-- Core invariant of `l.foldl rgsStep ([], [])`! -/
lemma foldl_rgsStep_spec {α : Type*} [DecidableEq α] (l : List α) :
    let st := l.foldl rgsStep ([], [])
    st.1.Nodup ∧
    st.2 ∈ genRGS l.length ∧
    rgsNumBlocks st.2 = st.1.length ∧
    st.2.length = l.length ∧
    (∀ (i : ℕ) (hi : i < l.length) (hi2 : i < st.2.length),
      ∃ hlt : st.2[i] < st.1.length, st.1[st.2[i]]'hlt = l[i]) ∧
    (∀ x ∈ st.1, x ∈ l) := by
  induction l using List.reverseRecOn with
  | nil =>
      refine ⟨List.nodup_nil, ?_, rfl, rfl, fun i hi _ ↦ absurd hi (by simp), fun _ hx ↦ hx⟩
      simp [genRGS]
  | append_singleton xs x ih =>
      obtain ⟨hnodup, hgen, hnb, hlen, hget, hmem⟩ := ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact rgsStep_preserves_inv xs (xs.foldl rgsStep ([], [])) x hnodup hgen hnb hlen hget hmem

lemma foldl_rgsStep_of_rgs_emb {r m : ℕ} {σ : List ℕ} (hσ : σ ∈ genRGS r)
    (e : Fin (rgsNumBlocks σ) ↪ Fin m) :
    ((List.finRange r).map fun i ↦ e ⟨σ[i.val]'(by rw [mem_genRGS_length hσ]; exact i.isLt),
      mem_genRGS_lt_numBlocks hσ _ (List.getElem_mem _)⟩).foldl rgsStep ([], []) =
      (List.ofFn e, σ) := by
  induction r generalizing σ with
  | zero =>
      simp only [genRGS, List.mem_singleton] at hσ; subst hσ
      simp [rgsNumBlocks]
  | succ r ih =>
      simp only [genRGS, List.mem_flatMap, List.mem_map, List.mem_range] at hσ
      rcases hσ with ⟨s, hs, v, hv, rfl⟩
      have hv_le : v ≤ rgsNumBlocks s := by
        cases s <;> simp [rgsNumBlocks] at hv ⊢ <;> omega
      have hnb := rgsNumBlocks_append_singleton s v hv_le
      have hlen_s : s.length = r := mem_genRGS_length hs
      let e' : Fin (rgsNumBlocks s) ↪ Fin m :=
        ⟨fun j ↦ e ⟨j.val, by rw [hnb]; split_ifs <;> omega⟩,
         fun a b h ↦ Fin.ext (by have := congrArg Fin.val (e.injective h); simpa using this)⟩
      have hfinRange_succ : List.finRange (r + 1) =
          (List.finRange r).map Fin.castSucc ++ [Fin.last r] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          by_cases hir : i < r
          · rw [List.getElem_append_left (by simp; omega)]
            simp [Fin.ext_iff]
          · have hieq : i = r := by simp at h1; omega
            subst hieq
            rw [List.getElem_append_right (by simp)]
            simp [Fin.ext_iff]
      rw [hfinRange_succ, List.map_append, List.map_map, List.map_singleton,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Function.comp_def]
      have hpref_eq : ((List.finRange r).map (fun i ↦
          e ⟨(s ++ [v])[i.castSucc.val]'(by simp [hlen_s]),
            mem_genRGS_lt_numBlocks hσ _ (List.getElem_mem (by simp [hlen_s]))⟩)) =
          ((List.finRange r).map fun i ↦
            e' ⟨s[i.val]'(by rw [hlen_s]; exact i.isLt), mem_genRGS_lt_numBlocks hs _ (List.getElem_mem _)⟩) := by
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [e', Function.Embedding.coeFn_mk]
        exact congrArg e (Fin.ext (List.getElem_append_left (show i.val < s.length by rw [hlen_s]; exact i.isLt)))
      rw [hpref_eq, ih hs e']
      have hlast_eq : (s ++ [v])[(Fin.last r).val]'(by simp [hlen_s]) = v := by
        simp only [Fin.val_last]
        have hle : s.length ≤ r := by simp [hlen_s]
        rw [List.getElem_append_right hle]
        simp [hlen_s]
      have hlast_e : e ⟨(s ++ [v])[(Fin.last r).val]'(by simp [hlen_s]),
          mem_genRGS_lt_numBlocks hσ _ (List.getElem_mem (by simp [hlen_s]))⟩ =
          e ⟨v, by rw [hnb]; split_ifs <;> omega⟩ := by
        congr 1; exact Fin.ext hlast_eq
      rw [hlast_e]
      unfold rgsStep
      by_cases hveq : v = rgsNumBlocks s
      · have hnot : e ⟨v, by rw [hnb]; split_ifs <;> omega⟩ ∉ List.ofFn e' := by
          rw [List.mem_ofFn]; rintro ⟨j, hj⟩
          have := congrArg Fin.val (e.injective hj)
          simp only [e', Function.Embedding.coeFn_mk] at this
          omega
        rw [List.idxOf?_eq_none_iff.mpr hnot, List.length_ofFn]
        refine Prod.ext ?_ (by simp [hveq])
        apply List.ext_getElem
        · rw [List.length_append, List.length_singleton, List.length_ofFn, List.length_ofFn,
            hnb, if_pos hveq]
        · intro i h1 h2
          by_cases hi : i < rgsNumBlocks s
          · rw [List.getElem_append_left (by simp; exact hi)]
            simp only [List.getElem_ofFn, e', Function.Embedding.coeFn_mk]
            exact congrArg e (Fin.ext rfl)
          · have hieq : i = rgsNumBlocks s := by simp at h1; omega
            subst hieq
            have hidx_eq : (List.ofFn e' ++ [e ⟨v, by rw [hnb]; split_ifs <;> omega⟩])[rgsNumBlocks s]'h1 =
                (List.ofFn e' ++ [e ⟨v, by rw [hnb]; split_ifs <;> omega⟩])[(List.ofFn e').length]'(by simp) := by
              congr 1
              exact List.length_ofFn.symm
            have hl_r :
                (List.ofFn e' ++ [e ⟨v, by rw [hnb]; split_ifs <;> omega⟩])[(List.ofFn e').length]'(by simp) =
                  e ⟨v, by rw [hnb]; split_ifs <;> omega⟩ := by
              simp
            rw [hidx_eq, hl_r, List.getElem_ofFn]
            exact congrArg e (Fin.ext (by simp [hveq]))
      · have hv_lt : v < rgsNumBlocks s := by omega
        have hidx : (List.ofFn e').idxOf? (e ⟨v, by rw [hnb]; split_ifs <;> omega⟩) = some v := by
          rw [List.idxOf?_eq_some_iff]
          refine ⟨by rw [List.length_ofFn]; exact hv_lt,
            by
              simp only [List.getElem_ofFn, e', Function.Embedding.coeFn_mk]
              exact congrArg e (Fin.ext rfl),
            ?_⟩
          intro j hj hjeq
          simp only [List.getElem_ofFn, e', Function.Embedding.coeFn_mk] at hjeq
          have := congrArg Fin.val (e.injective hjeq)
          simp at this; omega
        rw [hidx]
        refine Prod.ext ?_ rfl
        apply List.ext_getElem
        · simp [hnb, hveq]
        · intro i h1 h2
          simp only [List.getElem_ofFn, e', Function.Embedding.coeFn_mk]
          exact congrArg e (Fin.ext rfl)

lemma list_perm_sortDesc (l : List ℕ) : (sortDesc l).Perm l := by
  have hins : ∀ (x : ℕ) (xs : List ℕ), (insertDesc x xs).Perm (x :: xs) := by
    intro x xs; induction xs with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        simp only [insertDesc]
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y ys)
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (hins x (sortDesc xs)).trans (ih.cons x)

lemma lookupShapeCount_foldl (l : List (List ℕ)) (sh : List ℕ) :
    ∀ acc : List (List ℕ × ℕ),
      lookupShapeCount sh (l.foldl (fun a s ↦ incShapeCount (rgsShape s) a) acc) =
        lookupShapeCount sh acc + (l.filter fun s ↦ rgsShape s == sh).length := by
  have hinc : ∀ (k sh : List ℕ) (acc : List (List ℕ × ℕ)),
      lookupShapeCount sh (incShapeCount k acc) =
        lookupShapeCount sh acc + (if k == sh then 1 else 0) := by
    intro k sh acc
    induction acc with
    | nil =>
        simp only [incShapeCount, lookupShapeCount]
        by_cases hk : k == sh
        · simp [hk]
        · simp [hk]
    | cons p rest ih =>
        rcases p with ⟨k', c⟩
        simp only [incShapeCount]
        by_cases hkk' : k' == k
        · have heq : k' = k := eq_of_beq hkk'
          subst heq
          simp only [beq_self_eq_true, ↓reduceIte, lookupShapeCount]
          by_cases hksh : k' == sh <;> simp [hksh]
        · rw [if_neg hkk']
          simp only [lookupShapeCount]
          by_cases hk'sh : k' == sh
          · have h1 : k' = sh := eq_of_beq hk'sh
            subst h1
            have hne : (k == k') = false := by
              cases h : k == k'
              · rfl
              · exact False.elim (hkk' (by rw [eq_of_beq h]; simp))
            simp [hne]
          · simp [hk'sh, ih]
  induction l with
  | nil => intro acc; simp
  | cons s rest ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih, hinc]
      by_cases h : rgsShape s == sh <;> simp [h] <;> omega

lemma genRGS_nodup (r : ℕ) : (genRGS r).Nodup := by
  induction r with
  | zero => simp [genRGS]
  | succ r ih =>
      simp only [genRGS]
      rw [List.nodup_flatMap]
      refine ⟨fun s _ ↦ (List.nodup_range).map fun a b hab ↦ ?_, ?_⟩
      · have := List.append_inj_right' hab rfl
        exact (List.cons.inj this).1
      · refine ih.imp_of_mem ?_
        intro s₁ s₂ _ _ hne a ha1 ha2
        simp only [List.mem_map] at ha1 ha2
        obtain ⟨v₁, _, rfl⟩ := ha1
        obtain ⟨v₂, _, heq⟩ := ha2
        have hlen : s₂.length = s₁.length := by
          have := congrArg List.length heq
          simp only [List.length_append, List.length_singleton] at this
          omega
        exact hne (List.append_inj_left heq hlen).symm

lemma partitionsOf_parts_nodup (r : ℕ) (hr2 : 2 ≤ r) (hr8 : r ≤ 8) :
    ((partitionsOf r).map PartEntry.parts).Nodup := by
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma fallingNat_ge_sub_pow (M c r : ℕ) (hcr : c ≤ r) :
    (M - r) ^ c ≤ fallingNat M c := by
  induction c generalizing M r with
  | zero => simp [fallingNat]
  | succ c ih =>
      simp only [fallingNat, pow_succ']
      have h1 : M - r ≤ M := Nat.sub_le M r
      have h2 : (M - r) ^ c ≤ fallingNat (M - 1) c := by
        have hsub : M - r ≤ M - 1 - (r - 1) := by omega
        calc (M - r) ^ c ≤ (M - 1 - (r - 1)) ^ c := Nat.pow_le_pow_left hsub c
          _ ≤ fallingNat (M - 1) c := ih (M - 1) (r - 1) (by omega)
      exact Nat.mul_le_mul h1 h2

lemma fallingNat_le_pow (N r : ℕ) : fallingNat N r ≤ N ^ r := by
  induction r generalizing N with
  | zero => simp [fallingNat]
  | succ r ih =>
      simp only [fallingNat, pow_succ']
      exact Nat.mul_le_mul le_rfl ((ih (N - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le N 1) r))

set_option maxHeartbeats 2000000 in
/-- **Exact `act 2` Combinatorial Fiber & RGS-to-Partition Bridge (`0` `sorry`!):**
For `m ≥ 2`, `M ≥ 16 * r`, `2 ≤ r ≤ 8`, ANY `r`-element set `R ⊆ Fin (m * M)`, ANY `qHit` with
`qHit 0 = 0` and `0 ≤ qHit c ≤ 1`, and ANY monotone `V` (`∀ h, V (r - h) ≤ V r`), the exact
uniform permutation average of `E[V(r - H) | π]` is bounded above by the exact RHS of
`act2_finite_bellman_step`! -/
theorem perm_avg_act2_expect_le {m M r : ℕ} (hm2 : 2 ≤ m) (hM : 16 * r ≤ M)
    (hr2 : 2 ≤ r) (hr8 : r ≤ 8) (R : Finset (Fin (m * M))) (hR : R.card = r)
    (qHit : ℕ → ℝ) (hq0 : qHit 0 = 0) (hq01 : ∀ c, 0 ≤ qHit c ∧ qHit c ≤ 1)
    (V : ℕ → ℝ) (hV_mono : ∀ h, V (r - h) ≤ V r) :
    have hMpos : 0 < M := by omega
    ((∑ π : Equiv.Perm (Fin (m * M)),
        ∑ h ∈ Finset.range (m + 1),
          convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R.image π) j)) h *
            V (r - h)) : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) ≤
      (1 - (1 - (r : ℝ) / (M : ℝ)) ^ r) * V r +
      (1 - (r : ℝ) / (M : ℝ)) ^ r *
        ((partitionsOf r).map fun P ↦
          partProbReal m r P *
            ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map qHit) h * V (r - h)).sum := by
  intro hMpos
  have hm_pos : 0 < m := by omega
  have hMr_le : r ≤ m * M := by
    have : 1 * (16 * r) ≤ m * M := Nat.mul_le_mul (by omega) hM
    omega
  -- Helper: `convReal` over `Fin m` counts equals `convReal` over the `rgsShape`!
  let sliceScore (s : Fin r → Fin m) : ℝ :=
    ∑ h ∈ Finset.range (m + 1),
      convReal ((List.finRange m).map fun j ↦ qHit ((Finset.univ.filter fun i : Fin r ↦ s i = j).card)) h *
        V (r - h)
  -- Step 1: Rewrite permutation average as exact average over injections `f : Fin r ↪ Fin (m * M)`!
  let enumR : Fin r ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let projEmb (π : Equiv.Perm (Fin (m * M))) : Fin r ↪ Fin (m * M) :=
    ⟨fun i ↦ π (enumR i).val,
     fun a b hab ↦ enumR.injective (Subtype.ext (π.injective hab))⟩
  have hproj_img : ∀ π : Equiv.Perm (Fin (m * M)), Finset.univ.image (projEmb π) = R.image π := by
    intro π; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, projEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨(enumR i).val, (enumR i).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨enumR.symm ⟨x, hx⟩, congrArg (fun z : R ↦ π z.val) (enumR.apply_symm_apply ⟨x, hx⟩)⟩
  have hproj_slice : ∀ (π : Equiv.Perm (Fin (m * M))) (j : Fin m),
      sliceCount m M hMpos (R.image π) j =
        (Finset.univ.filter fun i : Fin r ↦ sliceOf m M hMpos (projEmb π i) = j).card := by
    intro π j
    rw [← hproj_img π]
    unfold sliceCount
    have hbij : ((Finset.univ.filter fun i : Fin r ↦ sliceOf m M hMpos (projEmb π i) = j).image (projEmb π)) =
        (Finset.univ.image (projEmb π)).filter (fun x ↦ sliceOf m M hMpos x = j) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hy⟩; exact ⟨i, hy, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (projEmb π).injective]
  -- Every `f : Fin r ↪ Fin (m * M)` has the SAME number of extensions `π` (transitive action of `Perm`)!
  have hfiber_perm : ∀ f₁ f₂ : Fin r ↪ Fin (m * M),
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m * M)) ↦ projEmb π = f₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m * M)) ↦ projEmb π = f₂).card := by
    intro f₁ f₂
    -- Build `τ : Equiv.Perm (Fin (m * M))` mapping `f₁ i ↦ f₂ i`:
    let S₁ : Finset (Fin (m * M)) := Finset.univ.image f₁
    let S₂ : Finset (Fin (m * M)) := Finset.univ.image f₂
    have hcard1 : S₁.card = r := by rw [Finset.card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
    have hcard2 : S₂.card = r := by rw [Finset.card_image_of_injective _ f₂.injective, Finset.card_univ, Fintype.card_fin]
    have hcomp : (S₁ᶜ : Finset (Fin (m * M))).card = (S₂ᶜ : Finset (Fin (m * M))).card := by
      rw [Finset.card_compl, Finset.card_compl, hcard1, hcard2]
    let e₁ : Fin r ≃ S₁ :=
      Equiv.ofBijective (fun i : Fin r ↦ (⟨f₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S₁))
        ⟨fun a b h ↦ f₁.injective (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
    let e₂ : Fin r ≃ S₂ :=
      Equiv.ofBijective (fun i : Fin r ↦ (⟨f₂ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S₂))
        ⟨fun a b h ↦ f₂.injective (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
    let eS : S₁ ≃ S₂ := e₁.symm.trans e₂
    have hcC1 : Fintype.card (S₁ᶜ : Finset (Fin (m * M))) = (S₂ᶜ : Finset (Fin (m * M))).card :=
      (Fintype.card_coe _).trans hcomp
    have hcC2 : Fintype.card (S₂ᶜ : Finset (Fin (m * M))) = (S₂ᶜ : Finset (Fin (m * M))).card :=
      Fintype.card_coe _
    let eC : (S₁ᶜ : Finset (Fin (m * M))) ≃ (S₂ᶜ : Finset (Fin (m * M))) :=
      (Fintype.equivFinOfCardEq hcC1).trans (Fintype.equivFinOfCardEq hcC2).symm
    let τ : Equiv.Perm (Fin (m * M)) :=
      { toFun := fun x ↦ if hx : x ∈ S₁ then (eS ⟨x, hx⟩).1 else (eC ⟨x, Finset.mem_compl.mpr hx⟩).1,
        invFun := fun y ↦ if hy : y ∈ S₂ then (eS.symm ⟨y, hy⟩).1 else (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1,
        left_inv := fun x ↦ by
          by_cases hx : x ∈ S₁
          · simp only [dif_pos hx, dif_pos (eS ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          · have hnot : (eC ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ S₂ :=
              Finset.mem_compl.mp (eC ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp only [dif_neg hx, dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply],
        right_inv := fun y ↦ by
          by_cases hy : y ∈ S₂
          · simp only [dif_pos hy, dif_pos (eS.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
          · have hnot : (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S₁ :=
              Finset.mem_compl.mp (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp only [dif_neg hy, dif_neg hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hτ : ∀ i : Fin r, τ (f₁ i) = f₂ i := fun i ↦ by
      have hi : f₁ i ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have h1 : (⟨f₁ i, hi⟩ : S₁) = e₁ i := rfl
      have hτ_app : τ (f₁ i) =
          if hx : f₁ i ∈ S₁ then (eS ⟨f₁ i, hx⟩).1 else (eC ⟨f₁ i, Finset.mem_compl.mpr hx⟩).1 :=
        rfl
      rw [hτ_app, dif_pos hi]
      simp only [eS, Equiv.trans_apply, h1, Equiv.symm_apply_apply]
      rfl
    refine Finset.card_bij (fun π _ ↦ τ * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      ext i; simp only [projEmb, Function.Embedding.coeFn_mk, Equiv.Perm.mul_apply]
      have hpi : π (enumR i).val = f₁ i := congrArg (fun g : Fin r ↪ Fin (m * M) ↦ g i) hπ.2
      rw [hpi, hτ i]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π₂ hπ₂
      rw [Finset.mem_filter] at hπ₂
      refine ⟨τ⁻¹ * π₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      ext i; simp only [projEmb, Function.Embedding.coeFn_mk, Equiv.Perm.mul_apply]
      have hpi : π₂ (enumR i).val = f₂ i := congrArg (fun g : Fin r ↪ Fin (m * M) ↦ g i) hπ₂.2
      rw [hpi]; exact congrArg Fin.val ((Equiv.Perm.eq_inv_iff_eq.mpr (hτ i)).symm)
  have hperm_to_emb :
      ((∑ π : Equiv.Perm (Fin (m * M)),
          ∑ h ∈ Finset.range (m + 1),
            convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R.image π) j)) h *
              V (r - h)) : ℝ) /
          (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) =
      (∑ f : Fin r ↪ Fin (m * M), sliceScore (fun i ↦ sliceOf m M hMpos (f i))) /
        (fallingNat (m * M) r : ℝ) := by
    have hcard_emb : Fintype.card (Fin r ↪ Fin (m * M)) = fallingNat (m * M) r :=
      card_fin_embedding_eq_fallingNat r (m * M)
    have hr_lt_mM : r < m * M := by nlinarith
    have hfall_pos : 0 < fallingNat (m * M) r := by
      have : 0 < (m * M - r) ^ r := Nat.pow_pos (Nat.sub_pos_of_lt hr_lt_mM)
      exact lt_of_lt_of_le this (fallingNat_ge_sub_pow (m * M) r r le_rfl)
    have hnonempty : Nonempty (Fin r ↪ Fin (m * M)) :=
      Fintype.card_pos_iff.mp (hcard_emb ▸ hfall_pos)
    obtain ⟨f₀⟩ := hnonempty
    set K := (Finset.univ.filter fun π : Equiv.Perm (Fin (m * M)) ↦ projEmb π = f₀).card
    have hK_all : ∀ f : Fin r ↪ Fin (m * M),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m * M)) ↦ projEmb π = f).card = K :=
      fun f ↦ hfiber_perm f f₀
    have htot_card : Fintype.card (Equiv.Perm (Fin (m * M))) = fallingNat (m * M) r * K := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := projEmb) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      simp only [Finset.card_univ] at hpart
      rw [hpart, Finset.sum_congr rfl fun f _ ↦ hK_all f, Finset.sum_const, Finset.card_univ,
        hcard_emb, smul_eq_mul]
    have hK_pos : 0 < K := by
      have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin (m * M))) := Fintype.card_pos
      rw [htot_card] at hperm_pos
      exact Nat.pos_of_mul_pos_left hperm_pos
    have hsum_eq :
        (∑ π : Equiv.Perm (Fin (m * M)),
          ∑ h ∈ Finset.range (m + 1),
            convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R.image π) j)) h *
              V (r - h)) =
        (K : ℝ) * ∑ f : Fin r ↪ Fin (m * M), sliceScore (fun i ↦ sliceOf m M hMpos (f i)) := by
      have hrew : ∀ π : Equiv.Perm (Fin (m * M)),
          (∑ h ∈ Finset.range (m + 1),
            convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R.image π) j)) h *
              V (r - h)) = sliceScore (fun i ↦ sliceOf m M hMpos (projEmb π i)) := by
        intro π; simp only [sliceScore, hproj_slice]
      simp_rw [hrew]
      rw [← Finset.sum_fiberwise_of_maps_to (g := projEmb) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ f : Fin r ↪ Fin (m * M),
          ∑ π ∈ Finset.univ.filter (fun π ↦ projEmb π = f),
            sliceScore (fun i ↦ sliceOf m M hMpos (projEmb π i)) =
          (K : ℝ) * sliceScore (fun i ↦ sliceOf m M hMpos (f i)) := by
        intro f
        rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]]
        rw [Finset.sum_const, hK_all f, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun f _ ↦ hfib f, ← Finset.mul_sum]
    rw [hsum_eq, htot_card, Nat.cast_mul]
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
    have hF_ne : (fallingNat (m * M) r : ℝ) ≠ 0 := by exact_mod_cast hfall_pos.ne'
    field_simp [hK_ne, hF_ne]
  rw [hperm_to_emb]
  -- Step 2: Group injections `f : Fin r ↪ Fin (m * M)` by slice assignment `s : Fin r → Fin m`!
  -- Every slice assignment `s : Fin r → Fin m` has fiber cardinality `≥ (M - r) ^ r`!
  let sliceAssign (f : Fin r ↪ Fin (m * M)) : Fin r → Fin m := fun i ↦ sliceOf m M hMpos (f i)
  have hfiber_ge : ∀ s : Fin r → Fin m,
      (M - r) ^ r ≤ (Finset.univ.filter fun f : Fin r ↪ Fin (m * M) ↦ sliceAssign f = s).card := by
    intro s
    -- Any `u : Fin r ↪ Fin M` gives an injection `f i := ⟨s i * M + u i, _⟩` with `sliceAssign f = s`!
    let mkEmb (u : Fin r ↪ Fin M) : Fin r ↪ Fin (m * M) :=
      ⟨fun i ↦ ⟨(s i).val * M + (u i).val, by
          have hs := (s i).isLt; have hu := (u i).isLt
          nlinarith⟩,
       fun a b hab ↦ by
         have hv := congrArg Fin.val hab
         simp only at hv
         have hmod : (u a).val = (u b).val := by
           have ha : ((s a).val * M + (u a).val) % M = (u a).val := by
             rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (u a).isLt]
           have hb : ((s b).val * M + (u b).val) % M = (u b).val := by
             rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (u b).isLt]
           rw [← ha, ← hb, hv]
         exact u.injective (Fin.ext hmod)⟩
    have hmk_inj : Function.Injective mkEmb := by
      intro u₁ u₂ h; ext i
      have hv := congrArg (fun g : Fin r ↪ Fin (m * M) ↦ (g i).val) h
      simp only [mkEmb, Function.Embedding.coeFn_mk] at hv
      exact Nat.add_left_cancel hv
    have hmk_mem : ∀ u : Fin r ↪ Fin M,
        mkEmb u ∈ Finset.univ.filter (fun f : Fin r ↪ Fin (m * M) ↦ sliceAssign f = s) := by
      intro u
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext i; apply Fin.ext
      change ((s i).val * M + (u i).val) / M = (s i).val
      rw [Nat.mul_comm (s i).val M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (u i).isLt, add_zero]
    calc (M - r) ^ r ≤ fallingNat M r := fallingNat_ge_sub_pow M r r le_rfl
      _ = Fintype.card (Fin r ↪ Fin M) := (card_fin_embedding_eq_fallingNat r M).symm
      _ = (Finset.univ.image mkEmb).card := by
          rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
      _ ≤ (Finset.univ.filter fun f : Fin r ↪ Fin (m * M) ↦ sliceAssign f = s).card :=
          Finset.card_le_card fun f hf ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf; exact hmk_mem u
  -- Step 3: Apply the lower-bound probability split `P_exact(s) ≥ (1 - r / M)^r / m^r`!
  have hr_lt_mM2 : r < m * M := by nlinarith
  have hfall_pos : (0 : ℝ) < (fallingNat (m * M) r : ℝ) := by
    have : 0 < (m * M - r) ^ r := Nat.pow_pos (Nat.sub_pos_of_lt hr_lt_mM2)
    exact_mod_cast lt_of_lt_of_le this (fallingNat_ge_sub_pow (m * M) r r le_rfl)
  let Pex (s : Fin r → Fin m) : ℝ :=
    ((Finset.univ.filter fun f : Fin r ↪ Fin (m * M) ↦ sliceAssign f = s).card : ℝ) /
      (fallingNat (m * M) r : ℝ)
  have hPex_sum : ∑ s : Fin r → Fin m, Pex s = 1 := by
    simp only [Pex, ← stageC_sum_div]
    have htot : (∑ s : Fin r → Fin m, (Finset.univ.filter fun f : Fin r ↪ Fin (m * M) ↦ sliceAssign f = s).card) =
        fallingNat (m * M) r := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := sliceAssign) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, card_fin_embedding_eq_fallingNat]
    rw [← Nat.cast_sum, htot, div_self hfall_pos.ne']
  have hPex_ge : ∀ s : Fin r → Fin m,
      (1 - (r : ℝ) / (M : ℝ)) ^ r / ((m ^ r : ℕ) : ℝ) ≤ Pex s := by
    intro s
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hnum_eq : (1 - (r : ℝ) / (M : ℝ)) ^ r = (((M - r) ^ r : ℕ) : ℝ) / ((M ^ r : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : r ≤ M), ← div_pow]
      congr 1; field_simp [hM_posR.ne']
    have hden_le : (fallingNat (m * M) r : ℝ) ≤ ((m ^ r : ℕ) : ℝ) * ((M ^ r : ℕ) : ℝ) := by
      have := fallingNat_le_pow (m * M) r
      rw [Nat.mul_pow] at this
      exact_mod_cast this
    have hfibR : (((M - r) ^ r : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun f : Fin r ↪ Fin (m * M) ↦ sliceAssign f = s).card : ℝ) := by
      exact_mod_cast hfiber_ge s
    rw [hnum_eq, div_div, mul_comm ((M ^ r : ℕ) : ℝ)]
    exact div_le_div₀ (by positivity) hfibR hfall_pos hden_le
  have hscore_le : ∀ s : Fin r → Fin m, sliceScore s ≤ V r := by
    intro s
    simp only [sliceScore]
    set ps := (List.finRange m).map fun j ↦ qHit ((Finset.univ.filter fun i : Fin r ↦ s i = j).card)
    have hplen : ps.length = m := by simp [ps]
    have hsum1 : ∑ h ∈ Finset.range (m + 1), convReal ps h = 1 := by
      simpa [hplen] using convReal_sum_eq_one ps
    have hnn : ∀ h, 0 ≤ convReal ps h := fun h ↦
      convReal_nonneg ps (fun q hq ↦ by
        rw [List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; exact hq01 _) h
    calc ∑ h ∈ Finset.range (m + 1), convReal ps h * V (r - h)
        ≤ ∑ h ∈ Finset.range (m + 1), convReal ps h * V r :=
          Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hV_mono h) (hnn h)
      _ = (∑ h ∈ Finset.range (m + 1), convReal ps h) * V r := (Finset.sum_mul _ _ _).symm
      _ = V r := by rw [hsum1, one_mul]
  have hsplit_bound :
      (∑ f : Fin r ↪ Fin (m * M), sliceScore (fun i ↦ sliceOf m M hMpos (f i))) /
        (fallingNat (m * M) r : ℝ) ≤
      (1 - (1 - (r : ℝ) / (M : ℝ)) ^ r) * V r +
      (1 - (r : ℝ) / (M : ℝ)) ^ r *
        ((∑ s : Fin r → Fin m, sliceScore s) / ((m ^ r : ℕ) : ℝ)) := by
    have hrew : (∑ f : Fin r ↪ Fin (m * M), sliceScore (fun i ↦ sliceOf m M hMpos (f i))) /
          (fallingNat (m * M) r : ℝ) = ∑ s : Fin r → Fin m, Pex s * sliceScore s := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := sliceAssign) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        stageC_sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_congr rfl fun f hf ↦ by simp only [sliceAssign] at hf; rw [(Finset.mem_filter.mp hf).2]]
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [Pex]
      ring
    rw [hrew]
    set α : ℝ := (1 - (r : ℝ) / (M : ℝ)) ^ r
    have hcard_fun : (Finset.univ : Finset (Fin r → Fin m)).card = m ^ r := by simp
    have hsum_unif : ∑ _s : Fin r → Fin m, α / ((m ^ r : ℕ) : ℝ) = α := by
      rw [Finset.sum_const, hcard_fun, nsmul_eq_mul]
      have hm_ne : ((m ^ r : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    calc ∑ s : Fin r → Fin m, Pex s * sliceScore s
        = ∑ s : Fin r → Fin m, (Pex s - α / ((m ^ r : ℕ) : ℝ)) * sliceScore s +
          ∑ s : Fin r → Fin m, (α / ((m ^ r : ℕ) : ℝ)) * sliceScore s := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ∑ s : Fin r → Fin m, (Pex s - α / ((m ^ r : ℕ) : ℝ)) * V r +
          ∑ s : Fin r → Fin m, (α / ((m ^ r : ℕ) : ℝ)) * sliceScore s := by
          exact add_le_add
            (Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hscore_le s) (sub_nonneg.mpr (hPex_ge s)))
            le_rfl
      _ = (1 - α) * V r + α * ((∑ s : Fin r → Fin m, sliceScore s) / ((m ^ r : ℕ) : ℝ)) := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hPex_sum, hsum_unif,
            ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  -- Step 4: Evaluate `(∑ s : Fin r → Fin m, sliceScore s) / m^r` via exact RGS bijection!
  have hrgs_eval :
      (∑ s : Fin r → Fin m, sliceScore s) / ((m ^ r : ℕ) : ℝ) =
      ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * V (r - h)).sum := by
    -- First show `sliceScore s` depends ONLY on `rgsShape ((List.ofFn s).foldl rgsStep ([], [])).2`!
    let shapeScore (parts : List ℕ) : ℝ :=
      ∑ h ∈ Finset.range (parts.length + 1), convReal (parts.map qHit) h * V (r - h)
    have hscore_eq_shape : ∀ s : Fin r → Fin m,
        sliceScore s = shapeScore (rgsShape ((List.ofFn s).foldl rgsStep ([], [])).2) := by
      intro s
      set l := List.ofFn s
      set st := l.foldl rgsStep ([], [])
      obtain ⟨hnodup, hgen, hnb, hlen, hget, _⟩ := foldl_rgsStep_spec l
      have hlen_l : l.length = r := by simp [l]
      -- Count of `j : Fin m` in `s` equals count of `idx` in `st.2` if `j = st.1[idx]`, else `0`!
      have hcnt : ∀ j : Fin m,
          (Finset.univ.filter fun i : Fin r ↦ s i = j).card =
            match st.1.idxOf? j with
            | some idx => st.2.count idx
            | none => 0 := by
        intro j
        have hcnt_l : (Finset.univ.filter fun i : Fin r ↦ s i = j).card = l.count j := by
          rw [List.count_eq_length_filter]
          have h1 : l.filter (· == j) = ((List.finRange r).filter fun i ↦ decide (s i = j)).map s := by
            simp only [l, List.ofFn_eq_map, List.filter_map, Function.comp_def]
            congr 2
          rw [h1, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
          congr 1; ext i; simp
        rw [hcnt_l]
        cases hidx : st.1.idxOf? j with
        | none =>
            have hj_not : j ∉ st.1 := List.idxOf?_eq_none_iff.mp hidx
            rw [List.count_eq_zero]
            intro hmem_l
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem_l
            obtain ⟨hlt, hg⟩ := hget i hi (hlen ▸ hi)
            exact hj_not (hg ▸ List.getElem_mem hlt)
        | some idx =>
            dsimp only
            have hidx_lt : idx < st.1.length := (List.idxOf?_eq_some_iff.mp hidx).1
            have hidx_get : st.1[idx]'hidx_lt = j := (List.idxOf?_eq_some_iff.mp hidx).2.1
            rw [List.count_eq_length_filter, List.count_eq_length_filter]
            -- Both lengths equal the number of indices `i < l.length` where `l[i] = j` ↔ `st.2[i] = idx`:
            have heq_cnt : ∀ (a : List (Fin m)) (b : List ℕ) (hlen' : b.length = a.length),
                (∀ (i : ℕ) (hi : i < a.length), (a[i]'hi == j) = (b[i]'(hlen' ▸ hi) == idx)) →
                (a.filter (· == j)).length = (b.filter (· == idx)).length := by
              intro a b hlen' hpt
              induction a generalizing b with
              | nil => cases b with | nil => rfl | cons _ _ => simp at hlen'
              | cons x xs iha =>
                  cases b with
                  | nil => simp at hlen'
                  | cons y ys =>
                      simp only [List.length_cons] at hlen'
                      have h0 := hpt 0 (Nat.zero_lt_succ _)
                      simp only [List.getElem_cons_zero] at h0
                      have htl := iha ys (by omega) fun i hi ↦ hpt (i + 1) (Nat.succ_lt_succ hi)
                      simp only [List.filter_cons, h0]
                      split_ifs <;> simp [htl]
            apply heq_cnt l st.2 hlen
            intro i hi
            obtain ⟨hlt, hg⟩ := hget i hi (hlen ▸ hi)
            by_cases hbi : st.2[i]'(hlen ▸ hi) = idx
            · have hli : l[i]'hi = j := by rw [← hg, ← hidx_get]; congr 1; try exact hbi
              simp [hbi, hli]
            · have hli : l[i]'hi ≠ j := by
                intro heq
                apply hbi
                have : st.1[st.2[i]'(hlen ▸ hi)]'hlt = st.1[idx]'hidx_lt := by rw [hg, heq, hidx_get]
                exact (List.Nodup.getElem_inj_iff hnodup).mp this
              simp [hbi, hli]
      -- Therefore `((List.finRange m).map (fun j ↦ qHit (cnt j)))` is a permutation of
      -- `List.replicate absent.length 0 ++ ((rgsShape st.2).map qHit)`!
      set cntFn : Fin m → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin r ↦ s i = j).card
      set psM : List ℝ := (List.finRange m).map fun j ↦ qHit (cntFn j)
      set psK : List ℝ := ((rgsShape st.2).map qHit)
      have hperm_split : ∀ {α : Type} (L : List α) (p : α → Bool),
          L.Perm (L.filter (fun x ↦ !p x) ++ L.filter p) := by
        intro α L p
        induction L with
        | nil => exact List.Perm.refl _
        | cons x xs ih =>
            cases hp : p x
            · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
              exact ih.cons x
            · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact (ih.cons x).trans (List.perm_middle.symm)
      set absent := (List.finRange m).filter (fun j ↦ !decide (j ∈ st.1))
      set present := (List.finRange m).filter (fun j ↦ decide (j ∈ st.1))
      have hpres_perm : present.Perm st.1 := by
        have hpres_nd : present.Nodup :=
          (List.nodup_finRange m).filter (fun j ↦ decide (j ∈ st.1))
        rw [List.perm_ext_iff_of_nodup hpres_nd hnodup]
        intro j
        simp only [present, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact Iff.rfl
      have hfin_perm : (List.finRange m).Perm (absent ++ st.1) :=
        (hperm_split (List.finRange m) (fun j ↦ decide (j ∈ st.1))).trans (hpres_perm.append_left absent)
      have habs_map : absent.map (fun j ↦ qHit (cntFn j)) = List.replicate absent.length (0 : ℝ) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          have hmem_abs : absent[i]'(by simpa using h1) ∈ absent := List.getElem_mem _
          have hnot : absent[i]'(by simpa using h1) ∉ st.1 := by
            simp only [absent, List.mem_filter, List.mem_finRange, Bool.not_eq_true', decide_eq_false_iff_not, true_and] at hmem_abs
            exact hmem_abs
          have hnone : st.1.idxOf? (absent[i]'(by simpa using h1)) = none :=
            List.idxOf?_eq_none_iff.mpr hnot
          have hcnt0 : cntFn (absent[i]'(by simpa using h1)) = 0 := by
            simp only [cntFn, hcnt, hnone]
          rw [hcnt0, hq0]
      have hst1_map : st.1.map (fun j ↦ qHit (cntFn j)) =
          ((List.range st.1.length).map fun idx ↦ st.2.count idx).map qHit := by
        rw [List.map_map]
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
          have hi_lt : i < st.1.length := by simpa using h1
          have hidx : st.1.idxOf? (st.1[i]'hi_lt) = some i := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨hi_lt, rfl, fun j hj hjeq ↦ ?_⟩
            have := (List.Nodup.getElem_inj_iff hnodup).mp hjeq
            omega
          simp only [cntFn, hcnt, hidx]
      have hshape_perm : ((List.range st.1.length).map fun idx ↦ st.2.count idx).Perm (rgsShape st.2) := by
        unfold rgsShape
        rw [hnb]
        exact (list_perm_sortDesc _).symm
      have hperm_ps : psM.Perm (List.replicate absent.length (0 : ℝ) ++ psK) := by
        have h1 : psM.Perm ((absent ++ st.1).map fun j ↦ qHit (cntFn j)) := hfin_perm.map _
        rw [List.map_append, habs_map, hst1_map] at h1
        exact h1.trans ((hshape_perm.map qHit).append_left _)
      have hconv_eq : ∀ h, convReal psM h = convReal psK h := by
        intro h
        rw [convReal_perm hperm_ps]
        induction absent.length generalizing h with
        | zero => simp
        | succ k ih =>
            rw [List.replicate_succ, List.cons_append, convReal_cons_zero]
            exact ih h
      have hconv_zero_gt : ∀ (qs : List ℝ) (h : ℕ), qs.length < h → convReal qs h = 0 := by
        have haux : ∀ (qs : List ℝ) (dist : ℕ → ℝ) (K : ℕ),
            (∀ j, K < j → dist j = 0) → ∀ h, K + qs.length < h → convRealAux dist qs h = 0 := by
          intro qs
          induction qs with
          | nil => intro dist K hK h hh; exact hK h (by simpa using hh)
          | cons q rest ih =>
              intro dist K hK h hh
              simp only [convRealAux]
              apply ih (convStepReal q dist) (K + 1)
              · intro j hj
                cases j with
                | zero => omega
                | succ j' =>
                    simp only [convStepReal, hK (j' + 1) (by omega), Nat.add_sub_cancel,
                      hK j' (by omega)]
                    simp
              · simp only [List.length_cons] at hh; omega
        intro qs h hh
        exact haux qs (fun j ↦ if j = 0 then 1 else 0) 0 (fun j hj ↦ if_neg (by omega)) h (by omega)
      have hlen_psK_le : (rgsShape st.2).length ≤ m := by
        have h1 : (rgsShape st.2).length = st.1.length := by
          rw [← hshape_perm.length_eq]; simp
        have h2 : st.1.length ≤ m := by
          have := hfin_perm.length_eq
          simp only [List.length_finRange, List.length_append] at this
          omega
        omega
      dsimp only [psM, psK, cntFn] at hconv_eq
      simp only [sliceScore, shapeScore]
      simp_rw [hconv_eq]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun h hm1 hm2 ↦ ?_
      have hgt : psK.length < h := by
        simp only [Finset.mem_range] at hm1 hm2
        simp only [psK, List.length_map]; omega
      rw [hconv_zero_gt psK h hgt, zero_mul]
    simp_rw [hscore_eq_shape]
    -- Group `s : Fin r → Fin m` by `toRGS s ∈ (genRGS r).toFinset`!
    let toRGS (s : Fin r → Fin m) : List ℕ := ((List.ofFn s).foldl rgsStep ([], [])).2
    have htoRGS_mem : ∀ s : Fin r → Fin m, toRGS s ∈ (genRGS r).toFinset := fun s ↦ by
      rw [List.mem_toFinset]
      have := (foldl_rgsStep_spec (List.ofFn s)).2.1
      simpa [List.length_ofFn] using this
    have hfiber_rgs : ∀ σ ∈ (genRGS r).toFinset,
        (Finset.univ.filter fun s : Fin r → Fin m ↦ toRGS s = σ).card = fallingNat m (rgsNumBlocks σ) := by
      intro σ hσ_fs
      have hσ : σ ∈ genRGS r := List.mem_toFinset.mp hσ_fs
      rw [← card_fin_embedding_eq_fallingNat (rgsNumBlocks σ) m, ← Finset.card_univ]
      let fromEmb (e : Fin (rgsNumBlocks σ) ↪ Fin m) : Fin r → Fin m :=
        fun i ↦ e ⟨σ[i.val]'(by rw [mem_genRGS_length hσ]; exact i.isLt),
          mem_genRGS_lt_numBlocks hσ _ (List.getElem_mem _)⟩
      refine (Finset.card_bij (fun (e : Fin (rgsNumBlocks σ) ↪ Fin m) _ ↦ fromEmb e) ?_ ?_ ?_).symm
      · intro e _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [toRGS, List.ofFn_eq_map]
        have hstep := foldl_rgsStep_of_rgs_emb hσ e
        exact congrArg Prod.snd hstep
      · intro e₁ _ e₂ _ heq
        have h1 := foldl_rgsStep_of_rgs_emb hσ e₁
        have h2 := foldl_rgsStep_of_rgs_emb hσ e₂
        have hof : List.ofFn e₁ = List.ofFn e₂ := by
          have hl1 : ((List.finRange r).map (fromEmb e₁)) = ((List.finRange r).map (fromEmb e₂)) :=
            congrArg (List.map · (List.finRange r)) heq
          have := congrArg (fun l ↦ (l.foldl rgsStep ([], [])).1) hl1
          simpa [fromEmb, h1, h2] using this
        ext j
        have hget_j := congrArg (fun l : List (Fin m) ↦ l[j.val]?) hof
        exact congrArg Fin.val (by simpa [List.getElem?_ofFn, j.isLt] using hget_j)
      · intro s hs
        rw [Finset.mem_filter] at hs
        set st := (List.ofFn s).foldl rgsStep ([], [])
        obtain ⟨hnodup, _, hnb, hlen, hget, _⟩ := foldl_rgsStep_spec (List.ofFn s)
        have hst2 : st.2 = σ := hs.2
        have hst1_len : st.1.length = rgsNumBlocks σ := by rw [← hst2, hnb]
        let e : Fin (rgsNumBlocks σ) ↪ Fin m :=
          ⟨fun j ↦ st.1[j.val]'(by omega),
           by intro a b hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)⟩
        refine ⟨e, Finset.mem_univ _, ?_⟩
        funext i
        obtain ⟨hlt, hg⟩ := hget i.val (by rw [List.length_ofFn]; exact i.isLt)
          (by rw [hlen, List.length_ofFn]; exact i.isLt)
        change st.1[σ[i.val]'(by rw [mem_genRGS_length hσ]; exact i.isLt)]'(by
            rw [hst1_len]; exact mem_genRGS_lt_numBlocks hσ _ (List.getElem_mem _)) = s i
        have hidx_eq : σ[i.val]'(by rw [mem_genRGS_length hσ]; exact i.isLt) =
            st.2[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt) := by
          congr 1; exact hst2.symm
        have h1 : st.1[σ[i.val]'(by rw [mem_genRGS_length hσ]; exact i.isLt)]'(by
              rw [hst1_len]; exact mem_genRGS_lt_numBlocks hσ _ (List.getElem_mem _)) =
            st.1[st.2[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)]'hlt := by
          congr 1; try exact hidx_eq
        rw [h1, hg, List.getElem_ofFn]
    have hsum_rgs :
        (∑ s : Fin r → Fin m, shapeScore (rgsShape (toRGS s))) =
        ((genRGS r).map fun σ ↦ (fallingNat m (rgsNumBlocks σ) : ℝ) * shapeScore (rgsShape σ)).sum := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toRGS) (t := (genRGS r).toFinset)
            (fun s _ ↦ htoRGS_mem s)]
      have hfib : ∀ σ ∈ (genRGS r).toFinset,
          ∑ s ∈ Finset.univ.filter (fun s : Fin r → Fin m ↦ toRGS s = σ),
            shapeScore (rgsShape (toRGS s)) =
          (fallingNat m (rgsNumBlocks σ) : ℝ) * shapeScore (rgsShape σ) := by
        intro σ hσ
        rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]]
        rw [Finset.sum_const, hfiber_rgs σ hσ, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hfib, List.sum_toFinset _ (genRGS_nodup r)]
    rw [hsum_rgs]
    -- Group `genRGS r` by `partitionsOf r` using `rgs_partitions_match r hr2 hr8`!
    have hmatch := rgs_partitions_match r hr2 hr8
    unfold checkRGSPartitionsFor at hmatch
    rw [Bool.and_eq_true, List.all_eq_true] at hmatch
    obtain ⟨hP_all, htot_mult⟩ := hmatch
    have hfilt_len : ∀ P ∈ partitionsOf r,
        ((genRGS r).filter fun σ ↦ rgsShape σ == P.parts).length = P.mult := by
      intro P hP
      have h1 := eq_of_beq (hP_all P hP)
      rw [lookupShapeCount_foldl] at h1
      simpa [lookupShapeCount] using h1
    have hfold_sum : ∀ l : List PartEntry,
        l.foldl (fun acc P ↦ acc + P.mult) 0 = (l.map PartEntry.mult).sum := by
      intro l
      have hgen : ∀ (l : List PartEntry) (init : ℕ),
          l.foldl (fun acc P ↦ acc + P.mult) init = init + (l.map PartEntry.mult).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
      simpa using hgen l 0
    have htot_eq : ((partitionsOf r).map PartEntry.mult).sum = (genRGS r).length := by
      rw [← hfold_sum]; exact eq_of_beq htot_mult
    -- Show every `σ ∈ genRGS r` matches a unique `P ∈ partitionsOf r`:
    have hparts_nodup : ((partitionsOf r).map PartEntry.parts).Nodup :=
      partitionsOf_parts_nodup r hr2 hr8
    let bucketList : List (List ℕ) :=
      (partitionsOf r).flatMap fun P ↦ (genRGS r).filter fun σ ↦ rgsShape σ == P.parts
    have hbucket_nodup : bucketList.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun P _ ↦ (genRGS_nodup r).filter _, ?_⟩
      have hP_nd : (partitionsOf r).Nodup := List.Nodup.of_map PartEntry.parts hparts_nodup
      -- Distinct `P₁ ≠ P₂` in `partitionsOf r` have `P₁.parts ≠ P₂.parts`!
      have hpair : (partitionsOf r).Pairwise (fun P₁ P₂ ↦ P₁.parts ≠ P₂.parts) :=
        List.pairwise_map.mp hparts_nodup
      exact hpair.imp fun {P₁ P₂} hne σ h1 h2 ↦ by
        simp only [List.mem_filter, beq_iff_eq] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hbucket_len : bucketList.length = (genRGS r).length := by
      simp only [bucketList, List.length_flatMap]
      have hmap : ((partitionsOf r).map fun P ↦ ((genRGS r).filter fun σ ↦ rgsShape σ == P.parts).length) =
          (partitionsOf r).map PartEntry.mult :=
        List.map_congr_left fun P hP ↦ hfilt_len P hP
      rw [hmap, htot_eq]
    have hbucket_sub : ∀ σ ∈ bucketList, σ ∈ genRGS r := by
      intro σ hσ
      simp only [bucketList, List.mem_flatMap, List.mem_filter] at hσ
      rcases hσ with ⟨_, _, hmem, _⟩; exact hmem
    have hbucket_perm : (genRGS r).Perm bucketList := by
      have hcard_eq : bucketList.toFinset.card = (genRGS r).toFinset.card := by
        rw [List.toFinset_card_of_nodup hbucket_nodup, List.toFinset_card_of_nodup (genRGS_nodup r),
          hbucket_len]
      have hfs_eq : bucketList.toFinset = (genRGS r).toFinset :=
        Finset.eq_of_subset_of_card_le (fun σ hσ ↦ List.mem_toFinset.mpr
          (hbucket_sub σ (List.mem_toFinset.mp hσ))) hcard_eq.ge
      rw [List.perm_ext_iff_of_nodup (genRGS_nodup r) hbucket_nodup]
      intro σ
      rw [← List.mem_toFinset, ← List.mem_toFinset, hfs_eq]
    have hsum_bucket :
        ((genRGS r).map fun σ ↦ (fallingNat m (rgsNumBlocks σ) : ℝ) * shapeScore (rgsShape σ)).sum =
        ((partitionsOf r).map fun P ↦
          ((P.mult * fallingNat m P.parts.length : ℕ) : ℝ) * shapeScore P.parts).sum := by
      have hsum_flatMap : ∀ (L : List PartEntry) (f : PartEntry → List (List ℕ)) (g : List ℕ → ℝ),
          ((L.flatMap f).map g).sum = (L.map fun P ↦ ((f P).map g).sum).sum := by
        intro L f g
        induction L with
        | nil => simp
        | cons P Ps ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ih]
      rw [(hbucket_perm.map _).sum_eq]
      dsimp only [bucketList]
      rw [hsum_flatMap]
      congr 1
      refine List.map_congr_left fun P hP ↦ ?_
      have hconst : ∀ σ ∈ (genRGS r).filter (fun σ ↦ rgsShape σ == P.parts),
          (fallingNat m (rgsNumBlocks σ) : ℝ) * shapeScore (rgsShape σ) =
          (fallingNat m P.parts.length : ℝ) * shapeScore P.parts := by
        intro σ hσ
        simp only [List.mem_filter, beq_iff_eq] at hσ
        have hnb_eq : rgsNumBlocks σ = P.parts.length := by
          have : (rgsShape σ).length = rgsNumBlocks σ := by
            unfold rgsShape
            rw [(list_perm_sortDesc _).length_eq]; simp
          rw [← hσ.2, this]
        rw [hσ.2, hnb_eq]
      have hmap_const :
          (((genRGS r).filter fun σ ↦ rgsShape σ == P.parts).map
              fun σ ↦ (fallingNat m (rgsNumBlocks σ) : ℝ) * shapeScore (rgsShape σ)) =
          List.replicate P.mult ((fallingNat m P.parts.length : ℝ) * shapeScore P.parts) := by
        apply List.ext_getElem
        · simp [hfilt_len P hP]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hconst _ (List.getElem_mem _)
      rw [hmap_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    rw [hsum_bucket]
    have hlist_div : ∀ (l : List PartEntry) (f : PartEntry → ℝ) (c : ℝ),
        (l.map f).sum / c = (l.map fun P ↦ f P / c).sum := by
      intro l f c; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
    rw [hlist_div]
    congr 1
    refine List.map_congr_left fun P _ ↦ ?_
    unfold partProbReal
    by_cases hgt : P.parts.length > m
    · rw [if_pos hgt, zero_mul]
      have hfall0 : fallingNat m P.parts.length = 0 := by
        rw [← card_fin_embedding_eq_fallingNat]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ by
          have := Fintype.card_le_of_injective e e.injective
          simp at this; omega⟩
      simp [hfall0]
    · rw [if_neg hgt, mul_div_right_comm]
  exact hsplit_bound.trans (by rw [hrgs_eval])

end ExactCombinatorics

end QuantumComputation.Algorithms.Grover.FindAllStageCCircuit
