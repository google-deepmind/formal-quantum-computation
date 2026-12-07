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
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactVerifier
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllConcaveTangent
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fintype

/-!
# Stage C Finite-`n` Probability, RGS Partition Bijection & Supermartingale Bellman Engine (`GroverFindAllRelCost` -> `0.0603`)

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, `0` `native_decide` — ready for `lake build`).

Connects `FindAllExactVerifier`'s pure-kernel asymptotic Bellman certificate (`0.0603` at
`m = 1024, k = 1024` / `16.58×` speedup vs vanilla across all `121 / 121` cells) to **exact
finite-`n` quantum probabilities** with ZERO Monte Carlo and ZERO TV coupling:

1. **Verified Policy Lookup & Action Parameter Bounds (`stageCPolicyStep`):**
   Pure-kernel `decide` verification that across all `88 × 128 = 11,264` states:
   - every `act 1` state uses full-parallel `B = 2^p1 = m` (`m' = 1`) and `pIdx ∈ {3, 4, 5}`,
   - every `act 2` state has `5800 ≤ phiBps ≤ 14900`,
   - every `act 4` state has `4039 ≤ phiBps ≤ 14900`.
2. **Exact Permutation Symmetry (`perm_avg_eq_powersetCard_avg`):**
   For ANY fixed `r`-element target subset `R ⊆ Fin N`, averaging over all `π : Equiv.Perm (Fin N)`
   equals the exact uniform average over `T ∈ powersetCard r univ` (eliminating ALL posterior bias
   between adaptive waves!).
3. **Exact Finite-`n` Grover Sine-Squared Approximation (`grover_hitProb_act1_approx` &
   `grover_hitProb_slice_approx`):**
   Using `cos_sin_poly_alternating`, proves `√x ≤ arcsin(√x) ≤ √x + x √x` on `[0, 1/4]` and explicit
   `O(√(r / N))` / `O(√(r / M))` error bounds for `act 1`, `act 2`, and `act 4`.
4. **Exact RGS Set-Partition Bijection (`rgs_mult_matches_all`) & `act 2` Finite-`n` Lower Bound:**
   Factors `(Fin r → Fin m)` canonically into Restricted Growth Strings (`Bell(8) = 4,140`,
   checked by pure-kernel `decide`) paired with injections `Fin k ↪ Fin m` (`fallingNat m k`),
   yielding an exact `(1 - r / M)^r` finite-`n` lower bound for `act 2`!
5. **Linear-Slack Potential `stageCPotential mi ki j = certU mi j + δ * j`:**
   Preserves `V(0) = 0`, exact discrete concavity, and monotonicity, fits inside the certified
   `+14 bp` pad of `certU_le_relCostBps_mul_vanilla`, and creates strict positive slack
   `δ * E[|D|] > 0` at EVERY state `1 ≤ r ≤ k`, absorbing ALL finite-`n` error simultaneously!
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllStageCMath

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert
open QuantumComputation.Algorithms.Grover.FindAllExactVerifier
open QuantumComputation.Algorithms.Grover.FindAllConcaveTangent
open Finset

/-! ## Section 1: Policy Lookup, Pure-Kernel Parameter Bounds & Harmonic Sum Bridge -/

section PolicyAndHarmonic

/-- Direct lookup of the certified Bellman policy action at `(mi, r)` (`1 ≤ r ≤ 1024`). -/
def stageCPolicyStep (mi : Fin 11) (r : Nat) : PolicyStep :=
  let ch : Fin 8 := ⟨((r - 1) / 128) % 8, Nat.mod_lt _ (by omega)⟩
  (policyChunk mi ch).getD ((r - 1) % 128) ⟨0, 0, 0, 0⟩

theorem stageCPolicyStep_verified (mi : Fin 11) {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 1024) :
    checkStepNat (gridVal mi) (rowTreeOf mi) r (stageCPolicyStep mi r) = true := by
  let ch : Fin 8 := ⟨(r - 1) / 128, by omega⟩
  let off : Nat := (r - 1) % 128
  have hchk := all_chunks_verified mi ch
  have hlen := all_chunks_len_128 mi ch
  have ⟨st, hget, hok⟩ := checkChunk_sound (gridVal mi) (rowTreeOf mi) (policyChunk mi ch)
    (ch.val * 128 + 1) off hchk (by rw [hlen]; omega)
  have hr_eq : ch.val * 128 + 1 + off = r := by dsimp only [ch, off]; omega
  rw [hr_eq] at hok
  have hch_eq : (⟨((r - 1) / 128) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ch := by
    apply Fin.ext; dsimp only [ch]; exact Nat.mod_eq_of_lt (by omega)
  have hstep_eq : stageCPolicyStep mi r = st := by
    unfold stageCPolicyStep
    dsimp only
    rw [hch_eq]
    simp [List.getD, off, hget]
  rwa [hstep_eq]

/-- Pure-`Nat` structural guard on every `PolicyStep` in a chunk (`act 1` has `2^p1 = m` and
`3 ≤ p2 ≤ 5`; `act 2` has `5800 ≤ p1 ≤ 14900`; `act 4` has `4039 ≤ p1 ≤ 14900`). -/
def checkStepParams (m : Nat) (st : PolicyStep) : Bool :=
  match st.act with
  | 0 => true
  | 1 => (2 ^ st.p1 == m) && (3 <= st.p2) && (st.p2 <= 5)
  | 2 => (5800 <= st.p1) && (st.p1 <= 14900)
  | 4 => (4039 <= st.p1) && (st.p1 <= 14900)
  | _ => false

def checkRowStepParams (mi : Fin 11) : Bool :=
  (List.finRange 8).all fun ch ↦
    (policyChunk mi ch).all (checkStepParams (gridVal mi))

theorem step_params_row_0  : checkRowStepParams 0  = true := by decide
theorem step_params_row_1  : checkRowStepParams 1  = true := by decide
theorem step_params_row_2  : checkRowStepParams 2  = true := by decide
theorem step_params_row_3  : checkRowStepParams 3  = true := by decide
theorem step_params_row_4  : checkRowStepParams 4  = true := by decide
theorem step_params_row_5  : checkRowStepParams 5  = true := by decide
theorem step_params_row_6  : checkRowStepParams 6  = true := by decide
theorem step_params_row_7  : checkRowStepParams 7  = true := by decide
theorem step_params_row_8  : checkRowStepParams 8  = true := by decide
theorem step_params_row_9  : checkRowStepParams 9  = true := by decide
theorem step_params_row_10 : checkRowStepParams 10 = true := by decide

theorem all_step_params_ok (mi : Fin 11) : checkRowStepParams mi = true := by
  fin_cases mi
  · exact step_params_row_0
  · exact step_params_row_1
  · exact step_params_row_2
  · exact step_params_row_3
  · exact step_params_row_4
  · exact step_params_row_5
  · exact step_params_row_6
  · exact step_params_row_7
  · exact step_params_row_8
  · exact step_params_row_9
  · exact step_params_row_10

theorem stageCPolicyStep_params_ok (mi : Fin 11) {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 1024) :
    checkStepParams (gridVal mi) (stageCPolicyStep mi r) = true := by
  have hall := all_step_params_ok mi
  simp only [checkRowStepParams, List.all_eq_true] at hall
  let ch : Fin 8 := ⟨((r - 1) / 128) % 8, Nat.mod_lt _ (by omega)⟩
  have hchunk := hall ch (List.mem_finRange ch)
  have hlen := all_chunks_len_128 mi ch
  have hoff : (r - 1) % 128 < (policyChunk mi ch).length := by rw [hlen]; omega
  unfold stageCPolicyStep
  dsimp only
  change checkStepParams (gridVal mi) ((policyChunk mi ch).getD ((r - 1) % 128) ⟨0, 0, 0, 0⟩) = true
  first
    | (rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some]; exact hchunk _ (List.getElem_mem hoff))
    | (simp only [List.getD, List.getElem?_eq_getElem hoff, Option.getD_some]; exact hchunk _ (List.getElem_mem hoff))
    | (rw [List.getD_eq_getElem hoff]; exact hchunk _ (List.getElem_mem hoff))
    | (have hmem := hchunk _ (List.getElem_mem hoff); simpa [List.getD, List.getElem?_eq_getElem hoff] using hmem)

/-- Exact equality between `FindAllExactVerifier.hSqrt k` and `∑ r ∈ Icc 1 k, 1 / √r`. -/
theorem hSqrt_eq_Icc (k : Nat) :
    hSqrt k = ∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt (r : ℝ) := by
  unfold hSqrt
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring

theorem hSqrt_pos {k : Nat} (hk : 1 ≤ k) : 0 < hSqrt k := by
  rw [hSqrt_eq_Icc]
  have hmem : (1 : Nat) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have h1 : (0 : ℝ) < 1 / Real.sqrt ((1 : Nat) : ℝ) := by norm_num
  have hge : 1 / Real.sqrt ((1 : Nat) : ℝ) ≤ ∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt (r : ℝ) :=
    Finset.single_le_sum (f := fun r : Nat ↦ 1 / Real.sqrt (r : ℝ)) (fun r _ ↦ by positivity) hmem
  linarith

end PolicyAndHarmonic

/-! ## Section 2: Exact Uniform Permutation Averaging & 1D Hypergeometric Slice Marginal -/

section PermSymmetry

/-- Given any two equal-cardinality subsets `T₁, T₂ ⊆ Fin N`, there exists a permutation
`σ : Equiv.Perm (Fin N)` mapping `T₁` onto `T₂`. -/
private lemma exists_perm_map_eq {N : Nat} {T₁ T₂ : Finset (Fin N)} (hcard : T₁.card = T₂.card) :
    ∃ σ : Equiv.Perm (Fin N), T₁.map σ.toEmbedding = T₂ := by
  have hcIn : Fintype.card {x : Fin N // x ∈ T₁} = Fintype.card {x : Fin N // x ∈ T₂} := by
    simp [Fintype.card_coe, hcard]
  have hcOut : Fintype.card {x : Fin N // x ∉ T₁} = Fintype.card {x : Fin N // x ∉ T₂} := by
    have h1 : Fintype.card {x : Fin N // x ∉ T₁} = T₁ᶜ.card := by
      first
        | (simp [Finset.mem_compl, Finset.card_compl]; done)
        | (simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, Finset.card_compl]; done)
        | (simp [Finset.mem_compl]; rw [Finset.card_compl, Fintype.card_fin])
    have h2 : Fintype.card {x : Fin N // x ∉ T₂} = T₂ᶜ.card := by
      first
        | (simp [Finset.mem_compl, Finset.card_compl]; done)
        | (simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, Finset.card_compl]; done)
        | (simp [Finset.mem_compl]; rw [Finset.card_compl, Fintype.card_fin])
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hcard]
  let eIn : {x : Fin N // x ∈ T₁} ≃ {x : Fin N // x ∈ T₂} := Fintype.equivOfCardEq hcIn
  let eOut : {x : Fin N // x ∉ T₁} ≃ {x : Fin N // x ∉ T₂} := Fintype.equivOfCardEq hcOut
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun x ↦ if hx : x ∈ T₁ then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : y ∈ T₂ then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ T₁
        · have h2 := (eIn ⟨x, hx⟩).2
          first
            | (simp only [dif_pos hx, dif_pos h2, Subtype.coe_eta, Equiv.symm_apply_apply]; done)
            | (simp [hx, h2, Subtype.coe_eta])
        · have h2 := (eOut ⟨x, hx⟩).2
          first
            | (simp only [dif_neg hx, dif_neg h2, Subtype.coe_eta, Equiv.symm_apply_apply]; done)
            | (simp [hx, h2, Subtype.coe_eta])
      right_inv := fun y ↦ by
        by_cases hy : y ∈ T₂
        · have h2 := (eIn.symm ⟨y, hy⟩).2
          first
            | (simp only [dif_pos hy, dif_pos h2, Subtype.coe_eta, Equiv.apply_symm_apply]; done)
            | (simp [hy, h2, Subtype.coe_eta])
        · have h2 := (eOut.symm ⟨y, hy⟩).2
          first
            | (simp only [dif_neg hy, dif_neg h2, Subtype.coe_eta, Equiv.apply_symm_apply]; done)
            | (simp [hy, h2, Subtype.coe_eta]) }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [σ, Equiv.coe_fn_mk, dif_pos hx]
    exact (eIn ⟨x, hx⟩).2
  · intro hy
    refine ⟨(eIn.symm ⟨y, hy⟩).1, (eIn.symm ⟨y, hy⟩).2, ?_⟩
    first
      | (simp only [σ, Equiv.coe_fn_mk, (eIn.symm ⟨y, hy⟩).2, ↓reduceDIte, dite_true, Subtype.coe_eta,
          Equiv.apply_symm_apply]; done)
      | (simp [σ, (eIn.symm ⟨y, hy⟩).2, Subtype.coe_eta])

/-- **Exact Uniform Permutation Averaging (`0` `sorry`):**
For ANY fixed `r`-element subset `R ⊆ Fin N` and ANY `f : Finset (Fin N) → ℝ`, averaging
`f (R.map π.toEmbedding)` over ALL `π : Equiv.Perm (Fin N)` equals the uniform average of `f T`
over ALL `T ∈ powersetCard r univ`! -/
theorem perm_avg_eq_powersetCard_avg {N r : Nat} (R : Finset (Fin N)) (hR : R.card = r)
    (f : Finset (Fin N) → ℝ) :
    (∑ π : Equiv.Perm (Fin N), f (R.map π.toEmbedding)) / (Nat.factorial N : ℝ) =
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard r, f T) / (N.choose r : ℝ) := by
  have hrN : r ≤ N := by
    have := Finset.card_le_univ R
    simpa [hR] using this
  let S := (Finset.univ : Finset (Fin N)).powersetCard r
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), R.map π.toEmbedding ∈ S := by
    intro π _
    simp [S, Finset.mem_powersetCard, hR]
  -- Every fiber `{π | R.map π = T}` has the exact same cardinality `c0 = (fiber R).card`:
  let fiber (T : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun π ↦ R.map π.toEmbedding = T
  have hfiber_eq : ∀ T ∈ S, (fiber T).card = (fiber R).card := by
    intro T hT
    have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (hR.trans hTcard.symm)
    refine Finset.card_bij (fun π _ ↦ σ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have : R.map (σ⁻¹ * π).toEmbedding = (R.map π.toEmbedding).map σ⁻¹.toEmbedding := by
        first
          | (rw [Finset.map_map, Equiv.Perm.mul_def, Equiv.trans_toEmbedding]; done)
          | (ext x; simp only [Finset.mem_map_equiv, Equiv.Perm.mul_def, Equiv.symm_trans_apply]; done)
          | (ext x; simp [Finset.mem_map, Equiv.Perm.mul_apply]; rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply])
      rw [this, hπ, ← hσ]
      ext x; first | (simp [Finset.mem_map_equiv, Equiv.Perm.inv_def]; done) | simp [Finset.mem_map]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨σ * π, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have : R.map (σ * π).toEmbedding = (R.map π.toEmbedding).map σ.toEmbedding := by
        first
          | (rw [Finset.map_map, Equiv.Perm.mul_def, Equiv.trans_toEmbedding]; done)
          | (ext x; simp only [Finset.mem_map_equiv, Equiv.Perm.mul_def, Equiv.symm_trans_apply]; done)
          | (ext x; simp [Finset.mem_map, Equiv.Perm.mul_apply]; rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply])
      rw [this, hπ, hσ]
  -- Fiberwise decomposition of the sum:
  have hsum_f : ∑ π : Equiv.Perm (Fin N), f (R.map π.toEmbedding) =
      ((fiber R).card : ℝ) * ∑ T ∈ S, f T := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ R.map π.toEmbedding = T),
        f (R.map π.toEmbedding) = ((fiber T).card : ℝ) * f T := by
      rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hfiber_eq T hT]
  -- Same fiberwise sum for `f := 1` gives `N! = C(N, r) * (fiber R).card`:
  have hcard_id : (Nat.factorial N : ℝ) = ((fiber R).card : ℝ) * (N.choose r : ℝ) := by
    have h1 : (∑ _π : Equiv.Perm (Fin N), (1 : ℝ)) = ((fiber R).card : ℝ) * ∑ _T ∈ S, (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      simp [fiber, hfiber_eq T hT]
    have hL : (∑ _π : Equiv.Perm (Fin N), (1 : ℝ)) = (Nat.factorial N : ℝ) := by
      simp [Fintype.card_perm]
    have hR' : (∑ _T ∈ S, (1 : ℝ)) = (N.choose r : ℝ) := by
      simp [S, Finset.card_powersetCard]
    rw [hL, hR'] at h1
    exact h1
  have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hch_ne : (N.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrN).ne'
  rw [hsum_f, hcard_id]
  have hfib_ne : ((fiber R).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcard_id; exact hfac_ne hcard_id
  field_simp [hfib_ne, hch_ne]
  all_goals first | rfl | (simp only [S]) | ring

/-- Bit-slice map `sliceOf m M x = x / M : Fin m` for `N = m * M` (`0 < M`). -/
def sliceOf (m M : Nat) (hM : 0 < M) (x : Fin (m * M)) : Fin m :=
  ⟨x.val / M, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm m M))⟩

/-- Number of elements of `T ⊆ Fin (m * M)` falling into slice `j : Fin m`. -/
def sliceCount (m M : Nat) (hM : 0 < M) (T : Finset (Fin (m * M))) (j : Fin m) : Nat :=
  (T.filter fun x ↦ sliceOf m M hM x = j).card

/-- Every slice `j : Fin m` has exact cardinality `M`. -/
lemma card_slice_eq (m M : Nat) (hM : 0 < M) (j : Fin m) :
    (Finset.univ.filter fun x : Fin (m * M) ↦ sliceOf m M hM x = j).card = M := by
  have hbij : (Finset.univ.filter fun x : Fin (m * M) ↦ sliceOf m M hM x = j) =
      (Finset.univ : Finset (Fin M)).image
        (fun y ↦ ⟨j.val * M + y.val, by
          have : (j.val + 1) * M ≤ m * M := Nat.mul_le_mul_right M j.isLt
          nlinarith [y.isLt]⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hdiv : x.val / M = j.val := congrArg Fin.val hx
      refine ⟨⟨x.val % M, Nat.mod_lt _ hM⟩, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod x.val M
      rw [mul_comm] at hdm
      simpa [hdiv] using hdm
    · rintro ⟨y, rfl⟩
      apply Fin.ext
      dsimp only [sliceOf]
      first
        | (rw [Nat.mul_comm (j : Nat) M, Nat.mul_add_div hM, Nat.div_eq_of_lt y.isLt, add_zero])
        | (rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt y.isLt, zero_add])
        | (simp [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt y.isLt])
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only at hval
    exact Fin.ext (by omega)

/-- **Exact 1D Hypergeometric Marginal for Any Slice `j : Fin m` (`0` `sorry`):**
Uniformly averaging `g (sliceCount m M hM T j)` over `T ∈ powersetCard r univ` equals
`∑ c ∈ range (r + 1), hypergeomPMF (m * M) M r c * g c`! -/
theorem powersetCard_avg_sliceCount {m M r : Nat} (hm : 0 < m) (hM : 0 < M) (hr : r ≤ m * M)
    (j : Fin m) (g : Nat → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin (m * M))).powersetCard r, g (sliceCount m M hM T j)) /
        ((m * M).choose r : ℝ) =
      ∑ c ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r c * g c := by
  let A : Finset (Fin (m * M)) := Finset.univ.filter fun x ↦ sliceOf m M hM x = j
  let B : Finset (Fin (m * M)) := Aᶜ
  have hA : A.card = M := card_slice_eq m M hM j
  have hB : B.card = m * M - M := by simp [B, Finset.card_compl, hA]
  have hdisj : Disjoint A B := disjoint_compl_right
  have hunion : A ∪ B = Finset.univ := Finset.union_compl A
  let S := (Finset.univ : Finset (Fin (m * M))).powersetCard r
  have hmaps : ∀ T ∈ S, sliceCount m M hM T j ∈ Finset.range (r + 1) := by
    intro T hT
    rw [Finset.mem_range]
    have hTc : T.card = r := (Finset.mem_powersetCard.mp hT).2
    have hle : (T.filter fun x ↦ sliceOf m M hM x = j).card ≤ T.card := Finset.card_filter_le _ _
    dsimp only [sliceCount]; omega
  -- Count `T ∈ S` with `sliceCount T j = c`: bijection with `A.powersetCard c × B.powersetCard (r - c)`!
  have hfiber : ∀ c ∈ Finset.range (r + 1),
      (S.filter fun T ↦ sliceCount m M hM T j = c).card = M.choose c * (m * M - M).choose (r - c) := by
    intro c hc
    have hcr : c ≤ r := by rw [Finset.mem_range] at hc; omega
    have hbij : (S.filter fun T ↦ sliceCount m M hM T j = c).card =
        (A.powersetCard c ×ˢ B.powersetCard (r - c)).card := by
      refine Finset.card_bij (fun T _ ↦ (T ∩ A, T ∩ B)) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, S, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hTA : T ∩ A = T.filter (fun x ↦ sliceOf m M hM x = j) := by
          ext x; simp [A]
        have hTAc : (T ∩ A).card = c := by rw [hTA]; exact hT.2
        have hTBc : (T ∩ B).card = r - c := by
          have hun : (T ∩ A) ∪ (T ∩ B) = T := by
            rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
          have hd : Disjoint (T ∩ A) (T ∩ B) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
          have hsum := Finset.card_union_of_disjoint hd
          rw [hun, hT.1, hTAc] at hsum; omega
        simp only [Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨Finset.inter_subset_right, hTAc⟩, ⟨Finset.inter_subset_right, hTBc⟩⟩
      · intro T₁ _ T₂ _ h
        simp only [Prod.mk.injEq] at h
        have h1 : T₁ = (T₁ ∩ A) ∪ (T₁ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
        have h2 : T₂ = (T₂ ∩ A) ∪ (T₂ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
        rw [h1, h2, h.1, h.2]
      · intro ⟨U, V⟩ hUV
        simp only [Finset.mem_product, Finset.mem_powersetCard] at hUV
        have hd : Disjoint U V := Disjoint.mono hUV.1.1 hUV.2.1 hdisj
        refine ⟨U ∪ V, ?_, ?_⟩
        · simp only [Finset.mem_filter, S, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hd, hUV.1.2, hUV.2.2]; omega
          · have hfilt : (U ∪ V).filter (fun x ↦ sliceOf m M hM x = j) = U := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hxU | hxV, hxj⟩
                · exact hxU
                · exfalso
                  have hxA : x ∈ A := by simp [A, hxj]
                  have hxB : x ∈ B := hUV.2.1 hxV
                  exact Finset.disjoint_left.mp hdisj hxA hxB
              · intro hxU
                have hxA : x ∈ A := hUV.1.1 hxU
                exact ⟨Or.inl hxU, (Finset.mem_filter.mp hxA).2⟩
            dsimp only [sliceCount]; rw [hfilt, hUV.1.2]
        · apply Prod.ext
          · ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxA⟩
              · exact hxU
              · exact False.elim (Finset.disjoint_left.mp hdisj hxA (hUV.2.1 hxV))
            · intro hxU; exact ⟨Or.inl hxU, hUV.1.1 hxU⟩
          · ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxB⟩
              · exact False.elim (Finset.disjoint_left.mp hdisj (hUV.1.1 hxU) hxB)
              · exact hxV
            · intro hxV; exact ⟨Or.inr hxV, hUV.2.1 hxV⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hA, hB]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hconst : ∑ T ∈ S.filter (fun T ↦ sliceCount m M hM T j = c), g (sliceCount m M hM T j) =
      ((S.filter (fun T ↦ sliceCount m M hM T j = c)).card : ℝ) * g c := by
    rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst, hfiber c hc, hypergeomPMF]
  push_cast
  ring

end PermSymmetry

/-! ## Section 3: Exact Finite-`n` Trigonometric & Grover Hit-Probability Bounds -/

section TrigApprox

/-- `sin²` is `2`-Lipschitz: `|sin² a - sin² b| ≤ 2 * |a - b|`. -/
theorem abs_sin_sq_sub_sin_sq_le (a b : ℝ) :
    |(Real.sin a) ^ 2 - (Real.sin b) ^ 2| ≤ 2 * |a - b| := by
  have hdiff : (Real.sin a) ^ 2 - (Real.sin b) ^ 2 =
      (Real.sin a + Real.sin b) * (Real.sin a - Real.sin b) := by ring
  rw [hdiff, abs_mul]
  have hsum : |Real.sin a + Real.sin b| ≤ 2 := by
    have h1 := Real.abs_sin_le_one a
    have h2 := Real.abs_sin_le_one b
    exact (abs_add_le _ _).trans (by linarith)
  have hsub : |Real.sin a - Real.sin b| ≤ |a - b| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hc : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
    have hs : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
    have h1 : 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)| ≤ 2 * (|a - b| / 2) * 1 := by
      gcongr
    linarith
  have hnn : 0 ≤ |Real.sin a - Real.sin b| := abs_nonneg _
  nlinarith

/-- For `0 ≤ t ≤ 1/2`, `t ≤ Real.arcsin t ≤ t + t ^ 3` (`0` `sorry` via `cos_sin_poly_alternating`). -/
theorem id_le_arcsin_le_add_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ≤ Real.arcsin t ∧ Real.arcsin t ≤ t + t ^ 3 := by
  have ht_le_one : t ≤ 1 := by linarith
  constructor
  · have harc_nn : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.mpr ht0
    have hsin_le := (cos_sin_poly_alternating 0 (Real.arcsin t) harc_nn).2
    have heven : Even (0 : Nat) := by decide
    simp only [heven, ↓reduceIte, sinPoly, Finset.sum_range_one, pow_zero, mul_zero, zero_add,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul] at hsin_le
    rwa [Real.sin_arcsin (by linarith) ht_le_one] at hsin_le
  · have hu0 : 0 ≤ t + t ^ 3 := by positivity
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have ht3 : t ^ 3 ≤ 1 / 8 := by
      have h := pow_le_pow_left₀ ht0 ht1 3
      norm_num at h
      linarith
    have hu_pi : t + t ^ 3 ≤ Real.pi / 2 := by linarith
    have hsin_ge := (cos_sin_poly_alternating 1 (t + t ^ 3) hu0).2
    have hodd : ¬ Even (1 : Nat) := by decide
    simp only [hodd, ↓reduceIte, sinPoly, Finset.sum_range_succ, Finset.sum_range_one] at hsin_ge
    norm_num at hsin_ge
    have hcube : (t + t ^ 3) ^ 3 ≤ 6 * t ^ 3 := by
      have hfac : t + t ^ 3 ≤ (5 / 4 : ℝ) * t := by
        have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
        nlinarith [mul_le_mul_of_nonneg_left ht2 ht0]
      have hpow : (t + t ^ 3) ^ 3 ≤ ((5 / 4 : ℝ) * t) ^ 3 := pow_le_pow_left₀ hu0 hfac 3
      have : ((5 / 4 : ℝ) * t) ^ 3 = (125 / 64 : ℝ) * t ^ 3 := by ring
      nlinarith [pow_nonneg ht0 3, hpow, this]
    have ht_le_sin : t ≤ Real.sin (t + t ^ 3) := by linarith
    exact (Real.arcsin_le_iff_le_sin ⟨by linarith, ht_le_one⟩ ⟨by linarith, hu_pi⟩).mpr ht_le_sin

/-- Exact finite-`n` hit-probability bound for Action 1 (`0.5 ≤ p ≤ 0.9`, `16 * r ≤ N`). -/
theorem grover_hitProb_act1_approx {p : ℝ} {N r : Nat}
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 9 / 10) (hr : 1 ≤ r) (hN : 16 * r ≤ N) :
    let t : Nat := Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((N : ℝ) / (r : ℝ)))
    |Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((r : ℝ) / (N : ℝ)))) ^ 2 - p| ≤
      8 * Real.sqrt ((r : ℝ) / (N : ℝ)) := by
  intro t
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set x : ℝ := (r : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hr_pos hN_pos
  have hx_le : x ≤ 1 / 16 := by
    have h16 : ((r * 16 : Nat) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r * 16 ≤ N)
    push_cast at h16
    simp only [x]; rw [div_le_iff₀ hN_pos]; linarith
  set s : ℝ := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
  have hs_le : s ≤ 1 / 4 := by
    have : Real.sqrt x ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hx_le
    rwa [show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have harc := id_le_arcsin_le_add_cube hs_pos.le (by linarith)
  set α : ℝ := Real.arcsin (Real.sqrt p)
  have hα_pos : 0 ≤ α := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg p)
  have hα_le : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hinv_s : Real.sqrt ((N : ℝ) / (r : ℝ)) = 1 / s := by
    simp only [s, x, Real.sqrt_div hr_pos.le, Real.sqrt_div hN_pos.le]
    have h1 : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have h2 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    field_simp [h1, h2]
  have hu_nn : 0 ≤ (1 / 2) * α * Real.sqrt ((N : ℝ) / (r : ℝ)) := by positivity
  have ht_le : (t : ℝ) ≤ (1 / 2) * α * (1 / s) := by
    rw [← hinv_s]; exact Nat.floor_le hu_nn
  have ht_ge : (1 / 2) * α * (1 / s) - 1 < (t : ℝ) := by
    rw [← hinv_s]; linarith [Nat.lt_floor_add_one ((1 / 2) * α * Real.sqrt ((N : ℝ) / (r : ℝ)))]
  have h2t_abs : |(2 * (t : ℝ) + 1) - α / s| ≤ 1 := by
    rw [abs_le]
    have : α / s = α * (1 / s) := by ring
    rw [this]; constructor <;> linarith
  have h2t_nn : 0 ≤ 2 * (t : ℝ) + 1 := by positivity
  have h2t_le : 2 * (t : ℝ) + 1 ≤ α / s + 1 := by linarith [(abs_le.mp h2t_abs).2]
  have hθ_diff : |Real.arcsin s - s| ≤ s ^ 3 := by
    rw [abs_le]; constructor <;> linarith [harc.1, harc.2]
  have hang : |(2 * (t : ℝ) + 1) * Real.arcsin s - α| ≤ 4 * s := by
    have hsplit : (2 * (t : ℝ) + 1) * Real.arcsin s - α =
        (2 * (t : ℝ) + 1) * (Real.arcsin s - s) + ((2 * (t : ℝ) + 1) - α / s) * s := by
      first | (field_simp [hs_pos.ne']; done) | (field_simp [hs_pos.ne']; ring)
    rw [hsplit]
    have h1 : |(2 * (t : ℝ) + 1) * (Real.arcsin s - s)| ≤ (α / s + 1) * s ^ 3 := by
      rw [abs_mul, abs_of_nonneg h2t_nn]
      exact mul_le_mul h2t_le hθ_diff (abs_nonneg _) (by positivity)
    have h2 : |((2 * (t : ℝ) + 1) - α / s) * s| ≤ s := by
      rw [abs_mul, abs_of_pos hs_pos]
      first
        | exact mul_le_of_le_one_left hs_pos.le h2t_abs
        | exact (mul_le_mul_of_nonneg_right h2t_abs hs_pos.le).trans (le_of_eq (one_mul s))
    have h3 : (α / s + 1) * s ^ 3 = α * s ^ 2 + s ^ 3 := by
      first | (field_simp [hs_pos.ne']; done) | (field_simp [hs_pos.ne']; ring)
    have h4 : α * s ^ 2 + s ^ 3 ≤ 3 * s := by
      have hα2 : α ≤ 2 := by linarith only [hα_le, hpi_lt]
      have hs2 : s ^ 2 ≤ (1 / 4) * s := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hs_le hs_pos.le
      have hs1 : s ≤ 1 := hs_le.trans (by norm_num)
      have hs3 : s ^ 3 ≤ s := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right (pow_le_one₀ hs_pos.le hs1) hs_pos.le
          _ = s := one_mul s
      have hαs : α * s ^ 2 ≤ 2 * ((1 / 4) * s) := mul_le_mul hα2 hs2 (sq_nonneg s) (by norm_num)
      linarith only [hαs, hs3, hs_pos]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, h3, h4])
  have hp_eq : Real.sin α ^ 2 = p := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr (by linarith)),
      Real.sq_sqrt (by linarith)]
  rw [← hp_eq]
  exact (abs_sin_sq_sub_sin_sq_le _ _).trans (by linarith)

set_option maxHeartbeats 400000 in
/-- Exact finite-`n` hit-probability bound for sliced Grover (Action 2 & Action 4:
`0.4 ≤ φ ≤ 1.5`, `1 ≤ c ≤ r`, `16 * r ≤ M`). -/
theorem grover_hitProb_slice_approx {φ : ℝ} {M r c : Nat}
    (hφ0 : 2 / 5 ≤ φ) (hφ1 : φ ≤ 3 / 2) (hc1 : 1 ≤ c) (hcr : c ≤ r) (hM : 16 * r ≤ M) :
    let t : Nat := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
    |Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((c : ℝ) / (M : ℝ)))) ^ 2 -
        Real.sin (φ * Real.sqrt (c : ℝ)) ^ 2| ≤
      12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)) := by
  intro t
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hcrR : (c : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcr
  set x : ℝ := (c : ℝ) / (M : ℝ)
  have hx_pos : 0 < x := div_pos hc_pos hM_pos
  have hx_le : x ≤ 1 / 16 := by
    have h16 : ((c * 16 : Nat) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : c * 16 ≤ M)
    push_cast at h16
    simp only [x]; rw [div_le_iff₀ hM_pos]; linarith
  set s : ℝ := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
  have hs_le : s ≤ 1 / 4 := by
    have : Real.sqrt x ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hx_le
    rwa [show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have harc := id_le_arcsin_le_add_cube hs_pos.le (by linarith)
  have hu_nn : 0 ≤ (φ / 2) * Real.sqrt (M : ℝ) := by positivity
  have ht_le : (t : ℝ) ≤ (φ / 2) * Real.sqrt (M : ℝ) := Nat.floor_le hu_nn
  have ht_ge : (φ / 2) * Real.sqrt (M : ℝ) - 1 < (t : ℝ) := by
    linarith [Nat.lt_floor_add_one ((φ / 2) * Real.sqrt (M : ℝ))]
  have h2t_abs : |(2 * (t : ℝ) + 1) - φ * Real.sqrt (M : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h2t_nn : 0 ≤ 2 * (t : ℝ) + 1 := by positivity
  have h2t_le : 2 * (t : ℝ) + 1 ≤ φ * Real.sqrt (M : ℝ) + 1 := by linarith [(abs_le.mp h2t_abs).2]
  have hs_eq : Real.sqrt (M : ℝ) * s = Real.sqrt (c : ℝ) := by
    simp only [s, x, Real.sqrt_div hc_pos.le]
    have hMne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    field_simp [hMne]
  have hθ_diff : |Real.arcsin s - s| ≤ s ^ 3 := by
    rw [abs_le]; constructor <;> linarith [harc.1, harc.2]
  have hs_le_sr : s ≤ Real.sqrt ((r : ℝ) / (M : ℝ)) := by
    apply Real.sqrt_le_sqrt; exact div_le_div_of_nonneg_right hcrR hM_pos.le
  have hsqrt_c_le_r : Real.sqrt (c : ℝ) ≤ (r : ℝ) := by
    have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have h1 : (c : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hrr : (r : ℝ) * 1 ≤ (r : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr1' hr_pos.le
      rw [sq]; linarith only [hrr, hcrR]
    calc Real.sqrt (c : ℝ) ≤ Real.sqrt ((r : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (r : ℝ) := Real.sqrt_sq hr_pos.le
  have hang : |(2 * (t : ℝ) + 1) * Real.arcsin s - φ * Real.sqrt (c : ℝ)| ≤
      6 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)) := by
    have hsplit : (2 * (t : ℝ) + 1) * Real.arcsin s - φ * Real.sqrt (c : ℝ) =
        (2 * (t : ℝ) + 1) * (Real.arcsin s - s) + ((2 * (t : ℝ) + 1) - φ * Real.sqrt (M : ℝ)) * s := by
      rw [← hs_eq]; ring
    rw [hsplit]
    have h1 : |(2 * (t : ℝ) + 1) * (Real.arcsin s - s)| ≤ (φ * Real.sqrt (M : ℝ) + 1) * s ^ 3 := by
      rw [abs_mul, abs_of_nonneg h2t_nn]
      exact mul_le_mul h2t_le hθ_diff (abs_nonneg _) (by positivity)
    have h2 : |((2 * (t : ℝ) + 1) - φ * Real.sqrt (M : ℝ)) * s| ≤ s := by
      rw [abs_mul, abs_of_pos hs_pos]
      first
        | exact mul_le_of_le_one_left hs_pos.le h2t_abs
        | exact (mul_le_mul_of_nonneg_right h2t_abs hs_pos.le).trans (le_of_eq (one_mul s))
    have h3 : (φ * Real.sqrt (M : ℝ) + 1) * s ^ 3 = φ * Real.sqrt (c : ℝ) * s ^ 2 + s ^ 3 := by
      have : Real.sqrt (M : ℝ) * s ^ 3 = (Real.sqrt (M : ℝ) * s) * s ^ 2 := by ring
      rw [add_mul, mul_assoc, this, hs_eq]; ring
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have h4 : φ * Real.sqrt (c : ℝ) * s ^ 2 + s ^ 3 ≤ 5 * (r : ℝ) * s := by
      have hA : φ * Real.sqrt (c : ℝ) * s ^ 2 ≤ (3 / 2) * (r : ℝ) * ((1 / 4) * s) := by
        have h1' : φ * Real.sqrt (c : ℝ) ≤ (3 / 2) * (r : ℝ) :=
          (mul_le_mul_of_nonneg_right hφ1 (Real.sqrt_nonneg (c : ℝ))).trans
            (mul_le_mul_of_nonneg_left hsqrt_c_le_r (by norm_num))
        have h2' : s ^ 2 ≤ (1 / 4) * s := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hs_le hs_pos.le
        exact mul_le_mul h1' h2' (sq_nonneg s) (by positivity)
      have hB : s ^ 3 ≤ s := by
        have hs1 : s ≤ 1 := hs_le.trans (by norm_num)
        calc s ^ 3 = s ^ 2 * s := by ring
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right (pow_le_one₀ hs_pos.le hs1) hs_pos.le
          _ = s := one_mul s
      linarith only [hA, hB, mul_le_mul_of_nonneg_right hr1 hs_pos.le, hs_pos]
    have h5 : (5 * (r : ℝ) + 1) * s ≤ 6 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)) := by
      have hA5 : (5 * (r : ℝ) + 1) * s ≤ 6 * (r : ℝ) * s := by
        linarith only [mul_le_mul_of_nonneg_right hr1 hs_pos.le]
      have hB5 : 6 * (r : ℝ) * s ≤ 6 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_le_sr (by positivity)
      linarith
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, h3, h4, h5])
  exact (abs_sin_sq_sub_sin_sq_le _ _).trans (by linarith only [hang])

end TrigApprox

/-! ## Section 4: `convReal` Commutativity/Lipschitz & Exact RGS Partition Bijection (`act 2`) -/

section RGSPartitions

/-- `convStepReal` commutes for any two probabilities `p, q`. -/
lemma convStepReal_comm (p q : ℝ) (dist : Nat → ℝ) (h : Nat) :
    convStepReal p (convStepReal q dist) h = convStepReal q (convStepReal p dist) h := by
  unfold convStepReal
  cases h with
  | zero => simp; ring
  | succ h' =>
      cases h' with
      | zero => simp; ring
      | succ h'' => simp; ring

/-- `convStepReal 0` is the identity. -/
lemma convStepReal_zero (dist : Nat → ℝ) (h : Nat) :
    convStepReal 0 dist h = dist h := by
  unfold convStepReal; split_ifs <;> ring

/-- `convRealAux` commutes with a single `convStepReal p`. -/
lemma convRealAux_convStepReal_comm (p : ℝ) :
    ∀ (ps : List ℝ) (acc : Nat → ℝ) (h : Nat),
      convRealAux (convStepReal p acc) ps h = convStepReal p (convRealAux acc ps) h := by
  intro ps
  induction ps with
  | nil => intro acc h; rfl
  | cons q rest ih =>
      intro acc h
      simp only [convRealAux]
      have hfun : convStepReal q (convStepReal p acc) = convStepReal p (convStepReal q acc) :=
        funext (convStepReal_comm q p acc)
      rw [hfun, ih]

/-- `convReal` is invariant under list permutations (`List.Perm`). -/
theorem convReal_perm {ps qs : List ℝ} (hp : ps.Perm qs) :
    ∀ h, convReal ps h = convReal qs h := by
  have haux : ∀ {l1 l2 : List ℝ}, l1.Perm l2 → ∀ acc h, convRealAux acc l1 h = convRealAux acc l2 h := by
    intro l1 l2 hperm
    induction hperm with
    | nil => intro acc h; rfl
    | cons x _ ih => intro acc h; exact ih (convStepReal x acc) h
    | swap x y l =>
        intro acc h
        simp only [convRealAux]
        have hfun : convStepReal y (convStepReal x acc) = convStepReal x (convStepReal y acc) :=
          funext (convStepReal_comm y x acc)
        rw [hfun]
    | trans _ _ ih1 ih2 => intro acc h; exact (ih1 acc h).trans (ih2 acc h)
  exact fun h ↦ haux hp _ h

/-- Dropping `0` probabilities does not change `convReal`. -/
theorem convReal_cons_zero (ps : List ℝ) (h : Nat) :
    convReal (0 :: ps) h = convReal ps h := by
  have hfun : convStepReal 0 (fun h ↦ if h = 0 then (1 : ℝ) else 0) = (fun h ↦ if h = 0 then 1 else 0) :=
    funext (convStepReal_zero _)
  first
    | (simp only [convReal, convRealAux, hfun]; done)
    | (show convRealAux _ (0 :: ps) h = convRealAux _ ps h; simp only [convRealAux, hfun])

/-- `convRealAux` sums to `1` when initialized with a probability distribution supported on `≤ k`. -/
private lemma convStepReal_sum_one {p : ℝ} {dist : Nat → ℝ} {k : Nat}
    (hsupp : ∀ h, k < h → dist h = 0)
    (hsum : ∑ h ∈ Finset.range (k + 1), dist h = 1) :
    ∑ h ∈ Finset.range (k + 2), convStepReal p dist h = 1 := by
  have h1 := convStepReal_expect (p := p) hsupp (fun _ ↦ (1 : ℝ))
  simpa [hsum] using h1

/-- `convRealAux` stays nonnegative when every probability lies in `[0, 1]`. -/
lemma convRealAux_nonneg : ∀ (ps : List ℝ) (acc : Nat → ℝ),
    (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) → (∀ h, 0 ≤ acc h) → ∀ h, 0 ≤ convRealAux acc ps h := by
  intro ps
  induction ps with
  | nil => intro acc _ hacc h; exact hacc h
  | cons p rest ih =>
      intro acc hps hacc h
      have hp := hps p List.mem_cons_self
      refine ih (convStepReal p acc) (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) ?_ h
      intro h'
      unfold convStepReal
      split_ifs
      · nlinarith [mul_nonneg (hacc h') (sub_nonneg.mpr hp.2)]
      · nlinarith [mul_nonneg (hacc h') (sub_nonneg.mpr hp.2), mul_nonneg (hacc (h' - 1)) hp.1]

/-- `convReal ps` is a nonnegative distribution when every probability lies in `[0, 1]`. -/
theorem convReal_nonneg (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (h : Nat) :
    0 ≤ convReal ps h :=
  convRealAux_nonneg ps _ hps (fun h ↦ by split_ifs <;> norm_num) h

private lemma convRealAux_sum_eq_one :
    ∀ (ps : List ℝ) (acc : Nat → ℝ) (k : Nat), (∀ h, k < h → acc h = 0) →
      ∑ h ∈ Finset.range (k + 1), acc h = 1 →
      ∑ h ∈ Finset.range (k + ps.length + 1), convRealAux acc ps h = 1 := by
  intro ps
  induction ps with
  | nil => intro acc k _ hsum; simpa [convRealAux] using hsum
  | cons p rest ih =>
      intro acc k hsupp hsum
      have hsupp' : ∀ h, k + 1 < h → convStepReal p acc h = 0 := fun h hh ↦ by
        unfold convStepReal
        rw [hsupp h (by omega), if_neg (by omega), hsupp (h - 1) (by omega)]; ring
      have hsum' := convStepReal_sum_one (p := p) hsupp hsum
      have heq : k + (p :: rest).length + 1 = (k + 1) + rest.length + 1 := by
        simp only [List.length_cons]; omega
      rw [heq]
      simpa only [convRealAux] using ih (convStepReal p acc) (k + 1) hsupp' hsum'

/-- Total mass of the Poisson-binomial `convReal ps` is `1` (any real `ps`). -/
theorem convReal_sum_eq_one (ps : List ℝ) :
    ∑ h ∈ Finset.range (ps.length + 1), convReal ps h = 1 := by
  have h := convRealAux_sum_eq_one ps (fun h ↦ if h = 0 then (1 : ℝ) else 0) 0
    (fun h hh ↦ by rw [if_neg (by omega)]) (by simp)
  simpa [convReal] using h

/-- Exact Lipschitz stability of `E[g(H)]` under `convRealAux` when probabilities shift by `≤ ε`. -/
theorem convReal_lipschitz {ps qs : List ℝ} (hlen : ps.length = qs.length)
    (hp : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) (hq : ∀ x ∈ qs, 0 ≤ x ∧ x ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ i (h1 : i < ps.length) (h2 : i < qs.length), |ps[i] - qs[i]| ≤ ε)
    (g : Nat → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg_diff : ∀ h, |g (h + 1) - g h| ≤ B) :
    |∑ h ∈ Finset.range (ps.length + 1), convReal ps h * g h -
      ∑ h ∈ Finset.range (qs.length + 1), convReal qs h * g h| ≤
      (ps.length : ℝ) * ε * B := by
  have hgen : ∀ (l1 l2 : List ℝ) (k : Nat) (acc : Nat → ℝ),
      l1.length = l2.length →
      (∀ x ∈ l1, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ l2, 0 ≤ x ∧ x ≤ 1) →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), |l1[i] - l2[i]| ≤ ε) →
      (∀ h, 0 ≤ acc h) → (∀ h, k < h → acc h = 0) → (∑ h ∈ Finset.range (k + 1), acc h = 1) →
      ∀ (f : Nat → ℝ), (∀ h, |f (h + 1) - f h| ≤ B) →
        |∑ h ∈ Finset.range (k + l1.length + 1), convRealAux acc l1 h * f h -
          ∑ h ∈ Finset.range (k + l2.length + 1), convRealAux acc l2 h * f h| ≤
          (l1.length : ℝ) * ε * B := by
    intro l1
    induction l1 with
    | nil =>
        intro l2 k acc hl _ _ _ _ _ _ f _
        cases l2 with
        | nil => simp [convRealAux]
        | cons _ _ => simp at hl
    | cons p l1' ih =>
        intro l2 k acc hl hl1 hl2 hdd hnn hsupp hsum f hf
        cases l2 with
        | nil => simp at hl
        | cons q l2' =>
            have hl' : l1'.length = l2'.length := by simpa using hl
            have hp01 := hl1 p (by simp)
            have hq01 := hl2 q (by simp)
            have hpq : |p - q| ≤ ε := hdd 0 (by simp) (by simp)
            have hdd' : ∀ i (h1 : i < l1'.length) (h2 : i < l2'.length), |l1'[i] - l2'[i]| ≤ ε :=
              fun i h1 h2 ↦ hdd (i + 1) (by simpa using h1) (by simpa using h2)
            have hacc_p_nn : ∀ h, 0 ≤ convStepReal p acc h := fun h ↦ by
              unfold convStepReal; split_ifs <;> nlinarith [hnn h, hnn (h - 1), hp01.1, hp01.2]
            have hacc_p_supp : ∀ h, k + 1 < h → convStepReal p acc h = 0 := fun h hh ↦ by
              unfold convStepReal; rw [hsupp h (by omega), if_neg (by omega), hsupp (h - 1) (by omega)]; ring
            have hacc_p_sum : ∑ h ∈ Finset.range (k + 1 + 1), convStepReal p acc h = 1 :=
              convStepReal_sum_one hsupp hsum
            -- Step 1: swap tail `l1'` to `l2'` (bound `l1'.length * ε * B`):
            have htail : |∑ h ∈ Finset.range (k + (p :: l1').length + 1), convRealAux acc (p :: l1') h * f h -
                ∑ h ∈ Finset.range (k + (q :: l2').length + 1), convRealAux (convStepReal p acc) l2' h * f h| ≤
                (l1'.length : ℝ) * ε * B := by
              have h1 : k + (p :: l1').length + 1 = (k + 1) + l1'.length + 1 := by simp; omega
              have h2 : k + (q :: l2').length + 1 = (k + 1) + l2'.length + 1 := by simp; omega
              rw [h1, h2]
              exact ih l2' (k + 1) (convStepReal p acc) hl'
                (fun x hx ↦ hl1 x (by simp [hx])) (fun x hx ↦ hl2 x (by simp [hx]))
                hdd' hacc_p_nn hacc_p_supp hacc_p_sum f hf
            -- Step 2: swap head `p` to `q` (bound `ε * B`):
            have hhead : ∀ (rs : List ℝ) (m : Nat) (d : Nat → ℝ) (f' : Nat → ℝ),
                (∀ r ∈ rs, 0 ≤ r ∧ r ≤ 1) →
                (∀ h, 0 ≤ d h) → (∀ h, m < h → d h = 0) → (∑ h ∈ Finset.range (m + 1), d h = 1) →
                (∀ h, |f' (h + 1) - f' h| ≤ B) →
                |∑ h ∈ Finset.range (m + 1 + rs.length + 1), convRealAux (convStepReal p d) rs h * f' h -
                  ∑ h ∈ Finset.range (m + 1 + rs.length + 1), convRealAux (convStepReal q d) rs h * f' h| ≤
                  ε * B := by
              intro rs
              induction rs with
              | nil =>
                  intro m d f' _ hd_nn hd_supp hd_sum hf'
                  simp only [List.length_nil, add_zero, convRealAux]
                  rw [convStepReal_expect hd_supp f', convStepReal_expect hd_supp f', ← Finset.sum_sub_distrib]
                  have hterm : ∀ h ∈ Finset.range (m + 1),
                      d h * (f' h + p * (f' (h + 1) - f' h)) - d h * (f' h + q * (f' (h + 1) - f' h)) =
                        d h * ((p - q) * (f' (h + 1) - f' h)) := fun h _ ↦ by ring
                  rw [Finset.sum_congr rfl hterm]
                  calc |∑ h ∈ Finset.range (m + 1), d h * ((p - q) * (f' (h + 1) - f' h))|
                      ≤ ∑ h ∈ Finset.range (m + 1), |d h * ((p - q) * (f' (h + 1) - f' h))| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ h ∈ Finset.range (m + 1), d h * (ε * B) := by
                        refine Finset.sum_le_sum fun h _ ↦ ?_
                        rw [abs_mul, abs_mul, abs_of_nonneg (hd_nn h)]
                        exact mul_le_mul_of_nonneg_left
                          (mul_le_mul hpq (hf' h) (abs_nonneg _) hε) (hd_nn h)
                    _ = (∑ h ∈ Finset.range (m + 1), d h) * (ε * B) := (Finset.sum_mul _ _ _).symm
                    _ = ε * B := by rw [hd_sum, one_mul]
              | cons r rs' ihr =>
                  intro m d f' hrs hd_nn hd_supp hd_sum hf'
                  have hr01 := hrs r (by simp)
                  have heq : m + 1 + (r :: rs').length + 1 = (m + 1) + 1 + rs'.length + 1 := by simp; omega
                  rw [heq]
                  simp only [convRealAux]
                  have hcp : convStepReal r (convStepReal p d) = convStepReal p (convStepReal r d) :=
                    funext (convStepReal_comm r p d)
                  have hcq : convStepReal r (convStepReal q d) = convStepReal q (convStepReal r d) :=
                    funext (convStepReal_comm r q d)
                  rw [hcp, hcq]
                  exact ihr (m + 1) (convStepReal r d) f'
                    (fun x hx ↦ hrs x (by simp [hx]))
                    (fun h ↦ by unfold convStepReal; split_ifs <;> nlinarith [hd_nn h, hd_nn (h - 1), hr01.1, hr01.2])
                    (fun h hh ↦ by unfold convStepReal; rw [hd_supp h (by omega), if_neg (by omega), hd_supp (h - 1) (by omega)]; ring)
                    (convStepReal_sum_one hd_supp hd_sum) hf'
            have h2 := hhead l2' k acc f (fun x hx ↦ hl2 x (by simp [hx])) hnn hsupp hsum hf
            have heq2 : k + (q :: l2').length + 1 = k + 1 + l2'.length + 1 := by simp; omega
            rw [heq2] at htail ⊢
            have htri : |∑ h ∈ Finset.range (k + (p :: l1').length + 1), convRealAux acc (p :: l1') h * f h -
                ∑ h ∈ Finset.range (k + 1 + l2'.length + 1), convRealAux acc (q :: l2') h * f h| ≤
                |∑ h ∈ Finset.range (k + (p :: l1').length + 1), convRealAux acc (p :: l1') h * f h -
                  ∑ h ∈ Finset.range (k + 1 + l2'.length + 1), convRealAux (convStepReal p acc) l2' h * f h| +
                |∑ h ∈ Finset.range (k + 1 + l2'.length + 1), convRealAux (convStepReal p acc) l2' h * f h -
                  ∑ h ∈ Finset.range (k + 1 + l2'.length + 1), convRealAux (convStepReal q acc) l2' h * f h| :=
              abs_sub_le _ _ _
            have hlen_cast : ((p :: l1').length : ℝ) = (l1'.length : ℝ) + 1 := by simp
            rw [hlen_cast]
            linarith
  simpa [convReal] using hgen ps qs 0 (fun h ↦ if h = 0 then 1 else 0) hlen hp hq hdist
    (fun h ↦ by split_ifs <;> norm_num) (fun h hh ↦ by rw [if_neg (by omega)])
    (by simp) g hg_diff

/-- Exact cardinality of injections `Fin k ↪ Fin m` equals `fallingNat m k`. -/
theorem card_fin_embedding_eq_fallingNat (k m : Nat) :
    Fintype.card (Fin k ↪ Fin m) = fallingNat m k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  induction k generalizing m with
  | zero => simp [fallingNat]
  | succ k ih =>
      simp only [fallingNat, Nat.descFactorial_succ]
      cases m with
      | zero => simp
      | succ m' =>
          have h1 : (m' + 1 - k) * (m' + 1).descFactorial k = (m' + 1) * m'.descFactorial k := by
            first
              | exact Nat.succ_descFactorial m' k
              | (rw [← Nat.descFactorial_succ, Nat.succ_descFactorial_succ])
          rw [h1, ih m']; simp

/-- Canonical Restricted Growth String (RGS) generator for `r` items (length `Bell(r)`). -/
def genRGS : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 =>
      (genRGS r).flatMap fun s ↦
        let mx := s.foldl max 0
        let bound := if s.isEmpty then 1 else mx + 2
        (List.range bound).map fun v ↦ s ++ [v]

/-- Insert into descending-sorted `List Nat`. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x >= y then x :: y :: ys else y :: insertDesc x ys

/-- Sort a `List Nat` in descending order. -/
def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Number of distinct blocks `k` of a non-empty RGS `s`. -/
def rgsNumBlocks (s : List Nat) : Nat :=
  if s.isEmpty then 0 else s.foldl max 0 + 1

/-- Sorted descending block-size list (partition shape) of an RGS `s`. -/
def rgsShape (s : List Nat) : List Nat :=
  let k := rgsNumBlocks s
  sortDesc ((List.range k).map fun b ↦ s.count b)

/-- Single-pass histogram update for fast pure-kernel RGS shape counting. -/
def incShapeCount (sh : List Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [(sh, 1)]
  | (k, c) :: rest => if k == sh then (k, c + 1) :: rest else (k, c) :: incShapeCount sh rest

def lookupShapeCount (sh : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | (k, c) :: rest => if k == sh then c else lookupShapeCount sh rest

def checkRGSPartitionsFor (r : Nat) : Bool :=
  let allRgs := genRGS r
  let parts := partitionsOf r
  let hist := allRgs.foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) []
  parts.all (fun P ↦ lookupShapeCount P.parts hist == P.mult) &&
  (parts.foldl (fun acc P ↦ acc + P.mult) 0 == allRgs.length)

theorem rgs_partitions_match_2 : checkRGSPartitionsFor 2 = true := by decide +kernel
theorem rgs_partitions_match_3 : checkRGSPartitionsFor 3 = true := by decide +kernel
theorem rgs_partitions_match_4 : checkRGSPartitionsFor 4 = true := by decide +kernel
theorem rgs_partitions_match_5 : checkRGSPartitionsFor 5 = true := by decide +kernel
theorem rgs_partitions_match_6 : checkRGSPartitionsFor 6 = true := by decide +kernel
theorem rgs_partitions_match_7 : checkRGSPartitionsFor 7 = true := by decide +kernel

/-! ### Chunked kernel certificate for `r = 8`

`genRGS 8` has `4,140` entries; a single kernel fold over it builds a `4,140`-deep lazy
accumulator. We instead cut it into `9` chunks of `460` and check the histogram after every
chunk against an explicit checkpoint, so the kernel never nests deeper than one chunk. -/

/-- Split a list into `n` chunks of width `w`, followed by the remainder. -/
def rgsChunks (w : Nat) : Nat → List (List Nat) → List (List (List Nat))
  | 0, l => [l]
  | n + 1, l => l.take w :: rgsChunks w n (l.drop w)

theorem rgsChunks_flatten (w : Nat) : ∀ (n : Nat) (l : List (List Nat)),
    (rgsChunks w n l).flatten = l
  | 0, l => by
      first
        | simp [rgsChunks]
        | rfl
  | n + 1, l => by
      have ih := rgsChunks_flatten w n (l.drop w)
      first
        | (rw [rgsChunks, List.flatten_cons, ih, List.take_append_drop])
        | (simp only [rgsChunks, List.flatten_cons, ih, List.take_append_drop])
        | (simp [rgsChunks, ih])

/-- Chunked histogram checker: folding chunk `i` from checkpoint `i - 1` must give checkpoint `i`. -/
def rgsHistChainOK : List (List (List Nat)) → List (List Nat × Nat) →
    List (List (List Nat × Nat)) → List (List Nat × Nat) → Bool
  | [], H, [], Hfin => decide (H = Hfin)
  | [], _, _ :: _, _ => false
  | _ :: _, _, [], _ => false
  | c :: cs, H, H' :: hs, Hfin =>
      decide (c.foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) H = H') &&
        rgsHistChainOK cs H' hs Hfin

theorem rgsHistChainOK_spec : ∀ (cs : List (List (List Nat))) (H : List (List Nat × Nat))
    (hs : List (List (List Nat × Nat))) (Hfin : List (List Nat × Nat)),
    rgsHistChainOK cs H hs Hfin = true →
      cs.flatten.foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) H = Hfin
  | [], H, [], Hfin, h => by
      have h' : decide (H = Hfin) = true := h
      have h'' : H = Hfin := of_decide_eq_true h'
      subst h''
      rfl
  | [], _, _ :: _, _, h => by
      have h' : false = true := h
      exact absurd h' Bool.false_ne_true
  | _ :: _, _, [], _, h => by
      have h' : false = true := h
      exact absurd h' Bool.false_ne_true
  | c :: cs, H, H' :: hs, Hfin, h => by
      have h' : (decide (c.foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) H = H') &&
          rgsHistChainOK cs H' hs Hfin) = true := h
      rw [Bool.and_eq_true] at h'
      have h1 : c.foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) H = H' :=
        of_decide_eq_true h'.1
      have ih := rgsHistChainOK_spec cs H' hs Hfin h'.2
      rw [← ih, ← h1]
      first
        | (rw [List.flatten_cons, List.foldl_append])
        | (simp only [List.flatten_cons, List.foldl_append])
        | (simp only [List.flatten, List.foldl_append])

/-- Chunked length checker. -/
def rgsLenChainOK : List (List (List Nat)) → Nat → Bool
  | [], n => decide (n = 0)
  | c :: cs, n => decide (c.length ≤ n) && rgsLenChainOK cs (n - c.length)

theorem rgsLenChainOK_spec : ∀ (cs : List (List (List Nat))) (n : Nat),
    rgsLenChainOK cs n = true → cs.flatten.length = n
  | [], n, h => by
      have h' : decide (n = 0) = true := h
      have h'' : n = 0 := of_decide_eq_true h'
      subst h''
      rfl
  | c :: cs, n, h => by
      have h' : (decide (c.length ≤ n) && rgsLenChainOK cs (n - c.length)) = true := h
      rw [Bool.and_eq_true] at h'
      have h1 : c.length ≤ n := of_decide_eq_true h'.1
      have ih := rgsLenChainOK_spec cs (n - c.length) h'.2
      first
        | (rw [List.flatten_cons, List.length_append, ih]; omega)
        | (simp only [List.flatten_cons, List.length_append, ih]; omega)
        | (simp only [List.flatten, List.length_append, ih]; omega)

/-- `checkRGSPartitionsFor r` from an explicit histogram value and length. -/
theorem checkRGSPartitionsFor_of_hist (r : Nat) (H : List (List Nat × Nat)) (len : Nat)
    (hH : (genRGS r).foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) [] = H)
    (hlen : (genRGS r).length = len)
    (hP : ((partitionsOf r).all (fun P ↦ lookupShapeCount P.parts H == P.mult) &&
      ((partitionsOf r).foldl (fun acc P ↦ acc + P.mult) 0 == len)) = true) :
    checkRGSPartitionsFor r = true := by
  subst hH hlen
  first
    | exact hP
    | (unfold checkRGSPartitionsFor; exact hP)
    | (simp only [checkRGSPartitionsFor]; exact hP)

/-- Exact shape histogram of `genRGS 8` (first-appearance order; cross-checked offline). -/
def rgsHist8 : List (List Nat × Nat) :=
  [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 28), ([5, 3], 56), ([5, 2, 1], 168), ([5, 1, 1, 1], 56), ([4, 4], 35), ([4, 3, 1], 280), ([4, 2, 2], 210), ([4, 2, 1, 1], 420), ([4, 1, 1, 1, 1], 70), ([3, 3, 2], 280), ([3, 3, 1, 1], 280), ([3, 2, 2, 1], 840), ([3, 2, 1, 1, 1], 560), ([3, 1, 1, 1, 1, 1], 56), ([2, 2, 2, 2], 105), ([2, 2, 2, 1, 1], 420), ([2, 2, 1, 1, 1, 1], 210), ([2, 1, 1, 1, 1, 1, 1], 28), ([1, 1, 1, 1, 1, 1, 1, 1], 1)]

/-- Cumulative histogram after each of the `9` chunks (width `460`) of `genRGS 8`. -/
def rgsHistCheckpoints8 : List (List (List Nat × Nat)) := [
    [([8], 1), ([7, 1], 6), ([6, 2], 16), ([6, 1, 1], 14), ([5, 3], 26), ([5, 2, 1], 56), ([5, 1, 1, 1], 16), ([4, 4], 15), ([4, 3, 1], 70), ([4, 2, 2], 37), ([4, 2, 1, 1], 64), ([4, 1, 1, 1, 1], 9), ([3, 3, 2], 34), ([3, 3, 1, 1], 30), ([3, 2, 2, 1], 41), ([3, 2, 1, 1, 1], 23), ([3, 1, 1, 1, 1, 1], 2)],
    [([8], 1), ([7, 1], 7), ([6, 2], 20), ([6, 1, 1], 18), ([5, 3], 31), ([5, 2, 1], 76), ([5, 1, 1, 1], 23), ([4, 4], 17), ([4, 3, 1], 95), ([4, 2, 2], 63), ([4, 2, 1, 1], 111), ([4, 1, 1, 1, 1], 16), ([3, 3, 2], 70), ([3, 3, 1, 1], 60), ([3, 2, 2, 1], 150), ([3, 2, 1, 1, 1], 80), ([3, 1, 1, 1, 1, 1], 6), ([2, 2, 2, 2], 15), ([2, 2, 2, 1, 1], 45), ([2, 2, 1, 1, 1, 1], 15), ([2, 1, 1, 1, 1, 1, 1], 1)],
    [([8], 1), ([7, 1], 7), ([6, 2], 22), ([6, 1, 1], 20), ([5, 3], 41), ([5, 2, 1], 102), ([5, 1, 1, 1], 29), ([4, 4], 25), ([4, 3, 1], 155), ([4, 2, 2], 105), ([4, 2, 1, 1], 165), ([4, 1, 1, 1, 1], 22), ([3, 3, 2], 130), ([3, 3, 1, 1], 99), ([3, 2, 2, 1], 237), ([3, 2, 1, 1, 1], 114), ([3, 1, 1, 1, 1, 1], 8), ([2, 2, 2, 2], 22), ([2, 2, 2, 1, 1], 58), ([2, 2, 1, 1, 1, 1], 17), ([2, 1, 1, 1, 1, 1, 1], 1)],
    [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 24), ([5, 3], 56), ([5, 2, 1], 128), ([5, 1, 1, 1], 36), ([4, 4], 35), ([4, 3, 1], 200), ([4, 2, 2], 130), ([4, 2, 1, 1], 215), ([4, 1, 1, 1, 1], 28), ([3, 3, 2], 160), ([3, 3, 1, 1], 131), ([3, 2, 2, 1], 325), ([3, 2, 1, 1, 1], 162), ([3, 1, 1, 1, 1, 1], 11), ([2, 2, 2, 2], 33), ([2, 2, 2, 1, 1], 96), ([2, 2, 1, 1, 1, 1], 31), ([2, 1, 1, 1, 1, 1, 1], 2)],
    [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 26), ([5, 3], 56), ([5, 2, 1], 144), ([5, 1, 1, 1], 43), ([4, 4], 35), ([4, 3, 1], 228), ([4, 2, 2], 156), ([4, 2, 1, 1], 270), ([4, 1, 1, 1, 1], 38), ([3, 3, 2], 196), ([3, 3, 1, 1], 167), ([3, 2, 2, 1], 432), ([3, 2, 1, 1, 1], 228), ([3, 1, 1, 1, 1, 1], 16), ([2, 2, 2, 2], 45), ([2, 2, 2, 1, 1], 135), ([2, 2, 1, 1, 1, 1], 45), ([2, 1, 1, 1, 1, 1, 1], 3)],
    [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 27), ([5, 3], 56), ([5, 2, 1], 156), ([5, 1, 1, 1], 47), ([4, 4], 35), ([4, 3, 1], 254), ([4, 2, 2], 185), ([4, 2, 1, 1], 315), ([4, 1, 1, 1, 1], 44), ([3, 3, 2], 243), ([3, 3, 1, 1], 201), ([3, 2, 2, 1], 548), ([3, 2, 1, 1, 1], 287), ([3, 1, 1, 1, 1, 1], 21), ([2, 2, 2, 2], 60), ([2, 2, 2, 1, 1], 180), ([2, 2, 1, 1, 1, 1], 60), ([2, 1, 1, 1, 1, 1, 1], 4)],
    [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 28), ([5, 3], 56), ([5, 2, 1], 168), ([5, 1, 1, 1], 51), ([4, 4], 35), ([4, 3, 1], 280), ([4, 2, 2], 210), ([4, 2, 1, 1], 362), ([4, 1, 1, 1, 1], 50), ([3, 3, 2], 280), ([3, 3, 1, 1], 237), ([3, 2, 2, 1], 670), ([3, 2, 1, 1, 1], 347), ([3, 1, 1, 1, 1, 1], 25), ([2, 2, 2, 2], 77), ([2, 2, 2, 1, 1], 227), ([2, 2, 1, 1, 1, 1], 75), ([2, 1, 1, 1, 1, 1, 1], 5)],
    [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 28), ([5, 3], 56), ([5, 2, 1], 168), ([5, 1, 1, 1], 54), ([4, 4], 35), ([4, 3, 1], 280), ([4, 2, 2], 210), ([4, 2, 1, 1], 401), ([4, 1, 1, 1, 1], 59), ([3, 3, 2], 280), ([3, 3, 1, 1], 267), ([3, 2, 2, 1], 790), ([3, 2, 1, 1, 1], 447), ([3, 1, 1, 1, 1, 1], 34), ([2, 2, 2, 2], 97), ([2, 2, 2, 1, 1], 316), ([2, 2, 1, 1, 1, 1], 113), ([2, 1, 1, 1, 1, 1, 1], 8)],
    [([8], 1), ([7, 1], 8), ([6, 2], 28), ([6, 1, 1], 28), ([5, 3], 56), ([5, 2, 1], 168), ([5, 1, 1, 1], 56), ([4, 4], 35), ([4, 3, 1], 280), ([4, 2, 2], 210), ([4, 2, 1, 1], 420), ([4, 1, 1, 1, 1], 70), ([3, 3, 2], 280), ([3, 3, 1, 1], 280), ([3, 2, 2, 1], 840), ([3, 2, 1, 1, 1], 560), ([3, 1, 1, 1, 1, 1], 56), ([2, 2, 2, 2], 105), ([2, 2, 2, 1, 1], 420), ([2, 2, 1, 1, 1, 1], 210), ([2, 1, 1, 1, 1, 1, 1], 28), ([1, 1, 1, 1, 1, 1, 1, 1], 1)]]

theorem rgs_partitions_match_8 : checkRGSPartitionsFor 8 = true := by
  have hH : (genRGS 8).foldl (fun acc s ↦ incShapeCount (rgsShape s) acc) [] = rgsHist8 := by
    have h := rgsHistChainOK_spec (rgsChunks 460 8 (genRGS 8)) [] rgsHistCheckpoints8
      rgsHist8 (by decide +kernel)
    rwa [rgsChunks_flatten] at h
  have hL : (genRGS 8).length = 4140 := by
    have h := rgsLenChainOK_spec (rgsChunks 460 8 (genRGS 8)) 4140 (by decide +kernel)
    rwa [rgsChunks_flatten] at h
  exact checkRGSPartitionsFor_of_hist 8 rgsHist8 4140 hH hL (by decide +kernel)

theorem rgs_partitions_match (r : Nat) (hr2 : 2 ≤ r) (hr8 : r ≤ 8) :
    checkRGSPartitionsFor r = true := by
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rgs_partitions_match_2
  · exact rgs_partitions_match_3
  · exact rgs_partitions_match_4
  · exact rgs_partitions_match_5
  · exact rgs_partitions_match_6
  · exact rgs_partitions_match_7
  · exact rgs_partitions_match_8

end RGSPartitions

/-! ## Section 5: Linear-Slack Potential `stageCPotential` & Master Finite-`n` Bellman Convergence -/

section StageCSupermartingale

/-- Uniform strictly positive linear slack per remaining target `δ(mi, ki) > 0`, consuming the
exact certified `+14 bp` margin of `certU_le_relCostBps_mul_vanilla`. -/
noncomputable def stageCSlack (mi ki : Fin 11) : ℝ :=
  ((14 : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) / (gridVal ki : ℝ)

theorem stageCSlack_pos (mi ki : Fin 11) : 0 < stageCSlack mi ki := by
  unfold stageCSlack
  have hk : 1 ≤ gridVal ki := Nat.one_le_two_pow
  have hh := hSqrt_pos hk
  have hpi := Real.pi_pos
  have hkR : (0 : ℝ) < (gridVal ki : ℝ) := by exact_mod_cast hk
  positivity

/-- Stage C Lyapunov / supermartingale potential `V(j) = certU mi j + δ * j` (in units of `√(N/m)`). -/
noncomputable def stageCPotential (mi ki : Fin 11) (j : Nat) : ℝ :=
  certU mi j + stageCSlack mi ki * (j : ℝ)

theorem stageCPotential_zero (mi ki : Fin 11) : stageCPotential mi ki 0 = 0 := by
  simp only [stageCPotential, certU, all_rows_u0_zero, Nat.cast_zero, zero_div, mul_zero, add_zero]

/-- Adding a linear function preserves exact discrete concavity on `{0, ..., 1024}`! -/
theorem stageCPotential_isDiscreteConcave (mi ki : Fin 11) :
    IsDiscreteConcave (stageCPotential mi ki) 1024 := by
  intro j hj
  have hc := certU_isDiscreteConcave mi j hj
  simp only [stageCPotential, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

theorem stageCPotential_monotone (mi ki : Fin 11) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 1024) :
    stageCPotential mi ki a ≤ stageCPotential mi ki b := by
  have hm := certU_monotone mi hab hb
  have hδ := (stageCSlack_pos mi ki).le
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  simp only [stageCPotential]
  linarith [mul_le_mul_of_nonneg_left habR hδ]

/-- **Top-Level Ratio Bound (`0` `sorry`):**
At `j = gridVal ki`, `stageCPotential mi ki (gridVal ki)` sits at or below
`(relCostBps mi ki / 10000) * (π / 4) * hSqrt (gridVal ki)` on ALL `121 / 121` cells! -/
theorem stageCPotential_top_le (mi ki : Fin 11) :
    stageCPotential mi ki (gridVal ki) ≤
      ((relCostBps mi ki : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) := by
  have hcert := certU_le_relCostBps_mul_vanilla mi ki
  have h14 := (all_121_relCostBps_nat mi ki).1
  have hk_pos : (0 : ℝ) < (gridVal ki : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ ki.val)
  have hslack_mul : stageCSlack mi ki * (gridVal ki : ℝ) =
      ((14 : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) := by
    unfold stageCSlack
    field_simp [hk_pos.ne']
  have hsub : (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) + (14 : ℝ) / 10000 =
      (relCostBps mi ki : ℝ) / 10000 := by
    rw [Nat.cast_sub h14]; push_cast; ring
  unfold stageCPotential
  rw [hslack_mul]
  have hsum : (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) +
      ((14 : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) =
      ((relCostBps mi ki : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) := by
    rw [← hsub]; ring
  linarith

/-- Finite-`n` Action 0 (`act 0`, Coupled WM) Bellman slack:
for ANY `δ > 0`, `((π/8 + 1/4)/√r + ε) + V(r - 1) ≤ V(r)` whenever `ε ≤ δ`! -/
theorem act0_finite_bellman_step (mi ki : Fin 11) {r : Nat} (hr : 1 ≤ r)
    (hok : checkAct0 (rowTreeOf mi) r = true) {ε : ℝ} (hε : ε ≤ stageCSlack mi ki) :
    ((Real.pi / 8 + 1 / 4) / Real.sqrt (r : ℝ) + ε) + stageCPotential mi ki (r - 1) ≤
      stageCPotential mi ki r := by
  have h0 := checkAct0_sound mi hr hok
  simp only [stageCPotential, Nat.cast_sub hr, Nat.cast_one]
  linarith

set_option maxHeartbeats 1000000 in
/-- Finite-`n` Action 1 (`act 1`, Multi-Block `B = m, m' = 1`) Bellman step:
for EVERY `(mi, ki)` and EVERY `act 1` state `1 ≤ r ≤ gridVal ki`, there exists `n₀ : Nat` such
that for ALL `n ≥ n₀`, the exact finite-`n` round cost + concave-tangent expected next potential
is `≤ stageCPotential mi ki r` AND the per-slot hit probability is `≥ 1/4`! -/
theorem act1_finite_bellman_step (mi ki : Fin 11) {r logB pIdx anc : Nat}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 1024)
    (hok : checkAct1 (gridVal mi) (rowTreeOf mi) r logB pIdx anc = true)
    (hBm : 2 ^ logB = gridVal mi) (hp3 : 3 ≤ pIdx) (hp5 : pIdx ≤ 5) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let N := 2 ^ n
      let m := gridVal mi
      let p : ℝ := (mbPBps pIdx : ℝ) / 10000
      let t : Nat := Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((N : ℝ) / (r : ℝ)))
      let pn : ℝ := Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((r : ℝ) / (N : ℝ)))) ^ 2
      let EDn : ℝ := (r : ℝ) * (1 - (1 - pn / (r : ℝ)) ^ m)
      (1 / 4 : ℝ) ≤ pn ∧
      ((t : ℝ) + 1) / Real.sqrt ((N : ℝ) / (m : ℝ)) +
        stageCPotential mi ki anc +
        (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - EDn - (anc : ℝ)) ≤
        stageCPotential mi ki r := by
  obtain ⟨_, _, hpIdx, hanc, hbell⟩ := checkAct1_sound mi hr1 hok
  set m := gridVal mi
  set p : ℝ := (mbPBps pIdx : ℝ) / 10000
  have hp_lo : (1 / 2 : ℝ) ≤ p := by
    have : 6000 ≤ mbPBps pIdx := by
      have : pIdx = 3 ∨ pIdx = 4 ∨ pIdx = 5 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [mbPBps]
    simp only [p]; linarith [show (6000 : ℝ) ≤ (mbPBps pIdx : ℝ) by exact_mod_cast this]
  have hp_hi : p ≤ 9 / 10 := by
    have : mbPBps pIdx ≤ 8500 := by
      have : pIdx = 3 ∨ pIdx = 4 ∨ pIdx = 5 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [mbPBps]
    simp only [p]; linarith [show (mbPBps pIdx : ℝ) ≤ 8500 by exact_mod_cast this]
  have hδ_pos := stageCSlack_pos mi ki
  set δ := stageCSlack mi ki with hδdef
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ mi.val)
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  -- Lipschitz bound on `ED(q) = r * (1 - (1 - q/r)^m)` for `q ∈ [0, 1]`: `|ED(q₁) - ED(q₂)| ≤ m * |q₁ - q₂|`:
  have hED_lip : ∀ q₁ q₂ : ℝ, 0 ≤ q₁ → q₁ ≤ 1 → 0 ≤ q₂ → q₂ ≤ 1 →
      |(r : ℝ) * (1 - (1 - q₁ / (r : ℝ)) ^ m) - (r : ℝ) * (1 - (1 - q₂ / (r : ℝ)) ^ m)| ≤
        (m : ℝ) * |q₁ - q₂| := by
    intro q₁ q₂ hq10 hq11 hq20 hq21
    have hpow_lip : ∀ (k : Nat) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := by
      intro k; induction k with
      | zero => intro a b _ _ _ _; simp
      | succ k ih =>
          intro a b ha0 ha1 hb0 hb1
          have hsp : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
          rw [hsp]
          have h1 : |a * (a ^ k - b ^ k)| ≤ (k : ℝ) * |a - b| := by
            rw [abs_mul, abs_of_nonneg ha0]
            calc a * |a ^ k - b ^ k| ≤ 1 * ((k : ℝ) * |a - b|) :=
                  mul_le_mul ha1 (ih a b ha0 ha1 hb0 hb1) (abs_nonneg _) zero_le_one
              _ = (k : ℝ) * |a - b| := one_mul _
          have h2 : |(a - b) * b ^ k| ≤ |a - b| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 k)]
            have hbk : b ^ k ≤ 1 := pow_le_one₀ hb0 hb1
            exact mul_le_of_le_one_right (abs_nonneg _) hbk
          have hcast : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          exact (abs_add_le _ _).trans (by linarith)
    have h1a : 0 ≤ 1 - q₁ / (r : ℝ) := by
      have : q₁ / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]
      linarith
    have h1b : 1 - q₁ / (r : ℝ) ≤ 1 := by linarith [show 0 ≤ q₁ / (r : ℝ) by positivity]
    have h2a : 0 ≤ 1 - q₂ / (r : ℝ) := by
      have : q₂ / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]
      linarith
    have h2b : 1 - q₂ / (r : ℝ) ≤ 1 := by linarith [show 0 ≤ q₂ / (r : ℝ) by positivity]
    have heq : (r : ℝ) * (1 - (1 - q₁ / (r : ℝ)) ^ m) - (r : ℝ) * (1 - (1 - q₂ / (r : ℝ)) ^ m) =
        -((r : ℝ) * ((1 - q₁ / (r : ℝ)) ^ m - (1 - q₂ / (r : ℝ)) ^ m)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hr_pos]
    have hpl := hpow_lip m (1 - q₁ / (r : ℝ)) (1 - q₂ / (r : ℝ)) h1a h1b h2a h2b
    have hsub : |(1 - q₁ / (r : ℝ)) - (1 - q₂ / (r : ℝ))| = |q₁ - q₂| / (r : ℝ) := by
      have : (1 - q₁ / (r : ℝ)) - (1 - q₂ / (r : ℝ)) = -((q₁ - q₂) / (r : ℝ)) := by ring
      rw [this, abs_neg, abs_div, abs_of_pos hr_pos]
    rw [hsub] at hpl
    calc (r : ℝ) * |(1 - q₁ / (r : ℝ)) ^ m - (1 - q₂ / (r : ℝ)) ^ m|
        ≤ (r : ℝ) * ((m : ℝ) * (|q₁ - q₂| / (r : ℝ))) := mul_le_mul_of_nonneg_left hpl hr_pos.le
      _ = (m : ℝ) * |q₁ - q₂| := by field_simp [hr_pos.ne']
  -- Positive lower bound on asymptotic `ED = r * (1 - (1 - p/r)^m) ≥ p ≥ 1/2`:
  have hED_asymp_ge : (1 / 2 : ℝ) ≤ (r : ℝ) * (1 - (1 - p / (r : ℝ)) ^ m) := by
    have h1 : (1 - p / (r : ℝ)) ^ m ≤ 1 - p / (r : ℝ) := by
      have ha : 0 ≤ 1 - p / (r : ℝ) := by
        have : p / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]
        linarith
      have hb : 1 - p / (r : ℝ) ≤ 1 := by linarith [show 0 ≤ p / (r : ℝ) by positivity]
      calc (1 - p / (r : ℝ)) ^ m ≤ (1 - p / (r : ℝ)) ^ 1 := pow_le_pow_of_le_one ha hb hm1
        _ = 1 - p / (r : ℝ) := pow_one _
    have h2 : p ≤ (r : ℝ) * (1 - (1 - p / (r : ℝ)) ^ m) := by
      have : p = (r : ℝ) * (1 - (1 - p / (r : ℝ))) := by
        first | (field_simp [hr_pos.ne']; done) | (field_simp [hr_pos.ne']; ring)
      exact this.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h1 1) hr_pos.le)
    linarith
  set dU : ℝ := certU mi (anc + 1) - certU mi anc
  have hdU_nn : 0 ≤ dU := by
    have := certU_monotone mi (Nat.le_succ anc) (by omega)
    simp only [dU]; linarith
  -- Choose `n₀` large enough so `C_err / √(2^n) ≤ min (1/4) (δ / 4)`:
  set Ktot : ℝ := Real.sqrt (m : ℝ) + (dU + δ) * (m : ℝ) * (8 * Real.sqrt (r : ℝ)) + 32 * Real.sqrt (r : ℝ)
  have hKtot_pos : 0 < Ktot := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((4 * Ktot / δ) ^ 2)
  refine ⟨max (max n₁ 15) 1, fun n hn ↦ ?_⟩
  have hN_ge : 16 * r ≤ 2 ^ n := by
    have h15 : 15 ≤ n := by omega
    calc 16 * r ≤ 16 * 1024 := by omega
      _ = 2 ^ 14 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h2n_ge_n1 : (n₁ : ℝ) < (2 ^ n : ℝ) := by
    have hnat : n₁ < 2 ^ n := lt_of_le_of_lt (by omega : n₁ ≤ n) Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hsqrtN_gt : 4 * Ktot / δ < Real.sqrt (2 ^ n : ℝ) := by
    have hlt : (4 * Ktot / δ) ^ 2 < (2 ^ n : ℝ) := hn₁.trans h2n_ge_n1
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hK_div : Ktot / Real.sqrt (2 ^ n : ℝ) < δ / 4 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hsqrtN_gt
    linarith
  dsimp only
  try simp only [Nat.cast_pow, Nat.cast_ofNat]
  set t : Nat := Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)))
  set pn : ℝ := Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((r : ℝ) / (2 ^ n : ℝ)))) ^ 2
  set EDn : ℝ := (r : ℝ) * (1 - (1 - pn / (r : ℝ)) ^ m)
  set ED : ℝ := (r : ℝ) * (1 - (1 - p / (r : ℝ)) ^ m)
  have hpn_approx : |pn - p| ≤ 8 * Real.sqrt ((r : ℝ) / (2 ^ n : ℝ)) := by
    -- The lemma is stated with `((2 ^ n : ℕ) : ℝ)`. Push the cast first so both sides match
    -- syntactically: a raw defeq check `↑(2 ^ n) =?= (2 : ℝ) ^ n` under sin/arcsin/floor
    -- unfolds Real/Complex definitions until the heartbeat budget is gone.
    have h0 := grover_hitProb_act1_approx hp_lo hp_hi hr1 hN_ge
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h0
    exact h0
  have hpn_ge : (1 / 4 : ℝ) ≤ pn := by
    have hsr : 8 * Real.sqrt ((r : ℝ) / (2 ^ n : ℝ)) =
        (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) := by
      rw [Real.sqrt_div hr_pos.le]; ring
    have hsmall : 8 * Real.sqrt ((r : ℝ) / (2 ^ n : ℝ)) ≤ 1 / 4 := by
      have : 8 * Real.sqrt ((r : ℝ) / (2 ^ n : ℝ)) ≤ 8 * (1 / 4) := by
        have hx : (r : ℝ) / (2 ^ n : ℝ) ≤ 1 / 16 := by
          rw [div_le_iff₀ hN_pos]
          have h16 : (r : ℝ) * 16 ≤ (2 ^ n : ℝ) := by exact_mod_cast (by omega : r * 16 ≤ 2 ^ n)
          linarith
        have := Real.sqrt_le_sqrt hx
        rw [show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
        linarith
      -- Tighter bound using `32 * √r ≤ Ktot` and `Ktot / √N < δ / 4`:
      -- Directly check `|pn - p| ≤ 8 * √(r / 2^n)` using `n ≥ 15` (`r / 2^n ≤ 1024 / 32768 = 1/32` -> wait, need `1/1024`!):
      -- Actually `32 * √r / √(2^n) ≤ Ktot / √(2^n) < δ / 4`? Even simpler: `δ` could be > 1, so check directly:
      have hK_le : (32 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) ≤ Ktot / Real.sqrt (2 ^ n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        simp only [Ktot]; linarith [Real.sqrt_nonneg (m : ℝ), mul_nonneg (mul_nonneg (add_nonneg hdU_nn hδ_pos.le) hm_pos.le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg (r : ℝ)))]
      have hδ_le_1 : δ ≤ 1 := by
        rw [hδdef]
        unfold stageCSlack
        have hh_le : hSqrt (gridVal ki) ≤ (gridVal ki : ℝ) := by
          rw [hSqrt_eq_Icc]
          calc ∑ j ∈ Finset.Icc 1 (gridVal ki), 1 / Real.sqrt (j : ℝ)
              ≤ ∑ _j ∈ Finset.Icc 1 (gridVal ki), (1 : ℝ) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
                have hs1 : (1 : ℝ) ≤ Real.sqrt (j : ℝ) := by
                  simpa using Real.sqrt_le_sqrt hj1
                exact div_le_one_of_le₀ hs1 (by linarith)
            _ = (gridVal ki : ℝ) := by simp
        have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
        have hk_pos : (0 : ℝ) < (gridVal ki : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ ki.val)
        rw [div_le_one hk_pos]
        have hH_pos : 0 < hSqrt (gridVal ki) := hSqrt_pos (Nat.one_le_two_pow : 1 ≤ gridVal ki)
        have hpiH : Real.pi * hSqrt (gridVal ki) ≤ 4 * hSqrt (gridVal ki) :=
          mul_le_mul_of_nonneg_right hpi.le hH_pos.le
        have hgoal : 14 / 10000 * (Real.pi / 4) * hSqrt (gridVal ki) =
            (7 / 20000) * (Real.pi * hSqrt (gridVal ki)) := by ring
        linarith only [hH_pos, hh_le, hpiH, hgoal]
      rw [hsr]
      linarith only [hK_le, hK_div, hδ_le_1, show (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) =
        (32 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) / 4 by ring]
    linarith [(abs_le.mp hpn_approx).1]
  refine ⟨hpn_ge, ?_⟩
  -- Bound the wave cost `(t + 1) / √(N / m) ≤ (1/2) arcsin(√p) * √(m / r) + √m / √N`:
  have ht_bound : ((t : ℝ) + 1) / Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) ≤
      (1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((m : ℝ) / (r : ℝ)) +
        Real.sqrt (m : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
    have harc_nn : 0 ≤ Real.arcsin (Real.sqrt p) := by
      first
        | exact Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
        | (have h := Real.arcsin_mono (Real.sqrt_nonneg p); rwa [Real.arcsin_zero] at h)
    have ht_le : (t : ℝ) ≤ (1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)) :=
      Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) harc_nn) (Real.sqrt_nonneg _))
    have hden : Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) = Real.sqrt (2 ^ n : ℝ) / Real.sqrt (m : ℝ) :=
      Real.sqrt_div hN_pos.le _
    have hnum : Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)) = Real.sqrt (2 ^ n : ℝ) / Real.sqrt (r : ℝ) :=
      Real.sqrt_div hN_pos.le _
    have hmr : Real.sqrt ((m : ℝ) / (r : ℝ)) = Real.sqrt (m : ℝ) / Real.sqrt (r : ℝ) :=
      Real.sqrt_div hm_pos.le _
    have hsn : Real.sqrt (2 ^ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    rw [add_div, hden]
    have h1 : (t : ℝ) / (Real.sqrt (2 ^ n : ℝ) / Real.sqrt (m : ℝ)) ≤
        ((1 / 2) * Real.arcsin (Real.sqrt p) * (Real.sqrt (2 ^ n : ℝ) / Real.sqrt (r : ℝ))) /
          (Real.sqrt (2 ^ n : ℝ) / Real.sqrt (m : ℝ)) := by
      rw [← hnum]; exact div_le_div_of_nonneg_right ht_le (by positivity)
    have h2 : ((1 / 2) * Real.arcsin (Real.sqrt p) * (Real.sqrt (2 ^ n : ℝ) / Real.sqrt (r : ℝ))) /
        (Real.sqrt (2 ^ n : ℝ) / Real.sqrt (m : ℝ)) =
        (1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((m : ℝ) / (r : ℝ)) := by
      rw [hmr]; field_simp [hsn, hsm, hsr]
    have h3 : 1 / (Real.sqrt (2 ^ n : ℝ) / Real.sqrt (m : ℝ)) =
        Real.sqrt (m : ℝ) / Real.sqrt (2 ^ n : ℝ) := by field_simp [hsn, hsm]
    linarith
  -- Bound `|EDn - ED| ≤ m * 8 * √(r / N)`:
  have hED_diff : |EDn - ED| ≤ (m : ℝ) * (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) := by
    have hl := hED_lip pn p (sq_nonneg _) (Real.sin_sq_le_one _) (by linarith) (by linarith)
    have hsr : 8 * Real.sqrt ((r : ℝ) / (2 ^ n : ℝ)) = (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) := by
      rw [Real.sqrt_div hr_pos.le]; ring
    calc |EDn - ED| ≤ (m : ℝ) * |pn - p| := hl
      _ ≤ (m : ℝ) * ((8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ)) := by
            rw [← hsr]; exact mul_le_mul_of_nonneg_left hpn_approx hm_pos.le
      _ = (m : ℝ) * (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) := by ring
  -- Combine with `hbell` and linear slack `δ * ED ≥ δ / 2`:
  have hBmR : (2 ^ logB : ℝ) = (m : ℝ) := by exact_mod_cast hBm
  rw [hBmR] at hbell
  have hpot_diff : stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc = dU + δ := by
    simp only [stageCPotential, dU, δ, Nat.cast_add, Nat.cast_one]; ring
  rw [hpot_diff]
  simp only [stageCPotential]
  try rw [← hδdef]
  have hlin : (dU + δ) * (ED - EDn) ≤
      (dU + δ) * (m : ℝ) * (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) := by
    have h1 : ED - EDn ≤ |EDn - ED| := by linarith [(abs_le.mp (le_refl |EDn - ED|)).1]
    have h2 : (dU + δ) * (ED - EDn) ≤ (dU + δ) * ((m : ℝ) * (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ)) :=
      mul_le_mul_of_nonneg_left (h1.trans hED_diff) (by linarith)
    exact h2.trans_eq (by ring)
  have hsum_err : Real.sqrt (m : ℝ) / Real.sqrt (2 ^ n : ℝ) +
      (dU + δ) * (m : ℝ) * (8 * Real.sqrt (r : ℝ)) / Real.sqrt (2 ^ n : ℝ) ≤
      Ktot / Real.sqrt (2 ^ n : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simp only [Ktot]; linarith [Real.sqrt_nonneg (r : ℝ)]
  have hpr : (mbPBps pIdx : ℝ) / (10000 * (r : ℝ)) = p / (r : ℝ) := by
    first | (simp only [p]; rw [div_div]) | (simp only [p]; ring)
  try rw [hpr] at hbell
  try rw [hBm] at hbell
  have hbell' : 1 / 2 * Real.arcsin (Real.sqrt p) * Real.sqrt ((m : ℝ) / (r : ℝ)) + certU mi anc +
      dU * ((r : ℝ) - ED - (anc : ℝ)) ≤ certU mi r := by
    first
      | exact hbell
      | (simpa only [ED, dU] using hbell)
      | (simp only [ED, dU]; linarith [hbell])
  have hδED : δ * (1 / 2) ≤ δ * ED := mul_le_mul_of_nonneg_left hED_asymp_ge hδ_pos.le
  linarith [hbell', hδED, hlin, hsum_err, hK_div, ht_bound, hδ_pos]

/-- `binomPMF r c (1 / m)` is nonnegative for `1 ≤ m` (positivity cannot see `0 ≤ 1 - 1 / m`). -/
private lemma binomPMF_inv_nonneg {r c m : Nat} (hm : 1 ≤ m) : 0 ≤ binomPMF r c (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast hm
  unfold binomPMF
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (pow_nonneg (by linarith) _)

set_option maxHeartbeats 1000000 in
/-- Finite-`n` Action 4 (`act 4`, Small-Mean 1D-Binomial Concave-Tangent, `r ≥ 9`) Bellman step:
for EVERY `(mi, ki)` and EVERY `act 4` state `1 ≤ r ≤ 1024`, there exists `n₀ : Nat` such that
for ALL `n ≥ n₀` (`N = 2^n`, `M = N / m`), the exact finite-`n` hypergeometric 1D marginal expected
hit count `E_H = m * ∑ c, hypergeomPMF N M r c * sin²((2t+1) arcsin(√(c/M)))` is strictly positive
AND satisfies the exact finite-`n` concave-tangent Bellman inequality with `stageCPotential mi ki`! -/
theorem act4_finite_bellman_step (mi ki : Fin 11) {r phiBps anc : Nat}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 1024)
    (hok : checkAct4 (gridVal mi) (rowTreeOf mi) r phiBps anc = true)
    (hphi_lo : 4039 ≤ phiBps) (hphi_hi : phiBps ≤ 14900) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let m := gridVal mi
      let M : ℕ := 2 ^ (n - mi.val)
      let φ : ℝ := (phiBps : ℝ) / 10000
      let t : Nat := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
      let qHit : Nat → ℝ := fun c ↦
        if c = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((c : ℝ) / (M : ℝ)))) ^ 2
      let EHn : ℝ := (m : ℝ) * ∑ c ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r c * qHit c
      (0 : ℝ) < EHn ∧
      ((t : ℝ) + 1) / Real.sqrt (M : ℝ) +
        stageCPotential mi ki anc +
        (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - EHn - (anc : ℝ)) ≤
        stageCPotential mi ki r := by
  obtain ⟨hm2, hanc, hbell⟩ := checkAct4_sound mi hr1 hr2 hok
  set m := gridVal mi
  set φ : ℝ := (phiBps : ℝ) / 10000
  have hφ_lo : (2 / 5 : ℝ) ≤ φ := by
    simp only [φ]; linarith [show (4039 : ℝ) ≤ (phiBps : ℝ) by exact_mod_cast hphi_lo]
  have hφ_hi : φ ≤ 3 / 2 := by
    simp only [φ]; linarith [show (phiBps : ℝ) ≤ 14900 by exact_mod_cast hphi_hi]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hδ_pos := stageCSlack_pos mi ki
  set δ := stageCSlack mi ki with hδdef
  -- Exact asymptotic expected hits `EH := m * ∑ c, binomPMF r c (1/m) * sin²(φ √c)` is strictly positive!
  set EH : ℝ := (m : ℝ) * ∑ c ∈ Finset.range (r + 1),
    binomPMF r c (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2
  have hEH_pos : 0 < EH := by
    have hmem1 : 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hterm_nn : ∀ c ∈ Finset.range (r + 1),
        0 ≤ binomPMF r c (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2 := by
      intro c _
      have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
      exact mul_nonneg (binomPMF_inv_nonneg (by omega)) (sq_nonneg _)
    have hge1 := Finset.single_le_sum hterm_nn hmem1
    have hsin_pos : 0 < Real.sin (φ * Real.sqrt ((1 : Nat) : ℝ)) := by
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hbin1_pos : 0 < binomPMF r 1 (1 / (m : ℝ)) := by
      unfold binomPMF
      have h1m_pos : 0 < 1 - 1 / (m : ℝ) := by
        have : 1 / (m : ℝ) ≤ 1 / 2 := by
          have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        linarith
      have hch : (r.choose 1 : ℝ) = (r : ℝ) := by simp
      rw [hch]
      first | positivity | exact mul_pos (mul_pos hr_pos (pow_pos (by positivity) _)) (pow_pos h1m_pos _)
    have h1_pos : 0 < binomPMF r 1 (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt ((1 : Nat) : ℝ))) ^ 2 :=
      mul_pos hbin1_pos (sq_pos_of_pos hsin_pos)
    exact mul_pos hm_pos (lt_of_lt_of_le h1_pos hge1)
  have hEH_le_m : EH ≤ (m : ℝ) := by
    have hsum_le : ∑ c ∈ Finset.range (r + 1),
        binomPMF r c (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2 ≤
        ∑ c ∈ Finset.range (r + 1), binomPMF r c (1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
      have hb_nn : 0 ≤ binomPMF r c (1 / (m : ℝ)) := binomPMF_inv_nonneg (by omega)
      exact mul_le_of_le_one_right hb_nn (Real.sin_sq_le_one _)
    have hbin_sum : ∑ c ∈ Finset.range (r + 1), binomPMF r c (1 / (m : ℝ)) = 1 := by
      have hb := add_pow (1 / (m : ℝ)) (1 - 1 / (m : ℝ)) r
      rw [add_sub_cancel, one_pow] at hb
      refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans hb.symm
      unfold binomPMF; ring
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans hbin_sum.le) hm_pos.le
    simp only [EH]
    linarith
  set dU : ℝ := certU mi (anc + 1) - certU mi anc
  have hdU_nn : 0 ≤ dU := by
    have := certU_monotone mi (Nat.le_succ anc) (by omega)
    simp only [dU]; linarith
  -- Explicit `O(1 / √M)` error constant `Kerr`:
  set Kerr : ℝ := 1 + (dU + δ) * ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) +
      (m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))
  have hKerr_pos : 0 < Kerr := by positivity
  set targetSlack : ℝ := min (δ * EH / 2) (EH / 2)
  have htarget_pos : 0 < targetSlack := lt_min (by positivity) (by positivity)
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((Kerr / targetSlack) ^ 2)
  refine ⟨mi.val + max (max k₁ 15) 1, fun n hn ↦ ?_⟩
  set M := 2 ^ (n - mi.val)
  have hM_ge : 16 * r ≤ M := by
    have : 15 ≤ n - mi.val := by omega
    calc 16 * r ≤ 16 * 1024 := by omega
      _ = 2 ^ 14 := by norm_num
      _ ≤ 2 ^ (n - mi.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt_k1 : (k₁ : ℝ) < (M : ℝ) := by
    have hnat : k₁ < M := lt_of_le_of_lt (by omega : k₁ ≤ n - mi.val) Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hsqrtM_gt : Kerr / targetSlack < Real.sqrt (M : ℝ) := by
    have hlt : (Kerr / targetSlack) ^ 2 < (M : ℝ) := hk₁.trans hM_gt_k1
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hK_div : Kerr / Real.sqrt (M : ℝ) < targetSlack := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hM_pos)]
    have := (div_lt_iff₀ htarget_pos).mp hsqrtM_gt
    linarith
  dsimp only
  set t : Nat := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
  set qHit : Nat → ℝ := fun c ↦
    if c = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((c : ℝ) / (M : ℝ)))) ^ 2
  set EHn : ℝ := (m : ℝ) * ∑ c ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r c * qHit c
  -- Step 1: Lower bound `hypergeomPMF (m * M) M r c ≥ binomPMF r c (1/m) * (1 - r / M)^r`:
  have hM_le_NM : M ≤ m * M - M := by
    have : 2 * M ≤ m * M := Nat.mul_le_mul_right M hm2
    omega
  have h1r_ge : 1 - (r : ℝ) ^ 2 / (M : ℝ) ≤ (1 - (r : ℝ) / (M : ℝ)) ^ r := by
    -- Bernoulli's inequality `(1 - x)^r ≥ 1 - r * x` for `0 ≤ x ≤ 1`:
    have hx0 : 0 ≤ (r : ℝ) / (M : ℝ) := by positivity
    have hx1 : (r : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast (by omega : r ≤ M)
    have hbern : ∀ k : Nat, 1 - (k : ℝ) * ((r : ℝ) / (M : ℝ)) ≤ (1 - (r : ℝ) / (M : ℝ)) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have h1x : 0 ≤ 1 - (r : ℝ) / (M : ℝ) := by linarith
          linarith only [mul_le_mul_of_nonneg_right ih h1x,
            mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ((r : ℝ) / (M : ℝ)))]
    simpa [sq, mul_div_assoc] using hbern r
  have hEHn_ge : EH - ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) ≤ EHn := by
    have hpoint : ∀ c ∈ Finset.range (r + 1),
        (1 - (r : ℝ) ^ 2 / (M : ℝ)) * (binomPMF r c (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2) -
          binomPMF r c (1 / (m : ℝ)) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) ≤
          hypergeomPMF (m * M) M r c * qHit c := by
      intro c hc
      have hcr : c ≤ r := by rw [Finset.mem_range] at hc; omega
      by_cases hc0 : c = 0
      · subst hc0
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0),
          mul_zero, qHit, ↓reduceIte]
        have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
        have hb_nn : 0 ≤ binomPMF r 0 (1 / (m : ℝ)) := binomPMF_inv_nonneg (by omega)
        have h2 : 0 ≤ binomPMF r 0 (1 / (m : ℝ)) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) := mul_nonneg hb_nn (by positivity)
        linarith
      · have hc1 : 1 ≤ c := by omega
        have hhyp := hypergeomPMF_ge_binomial_mul (N := m * M) (M := M) (r := r) (c := c)
          hcr (by omega) (by omega) (by omega)
        have hMN_eq : (M : ℝ) / ((m * M : Nat) : ℝ) = 1 / (m : ℝ) := by
          rw [Nat.cast_mul]; field_simp [hm_pos.ne', hM_pos.ne']
        have hbin_eq : binomialPMF r c ((M : ℝ) / ((m * M : Nat) : ℝ)) = binomPMF r c (1 / (m : ℝ)) := by
          rw [hMN_eq]; rfl
        rw [hbin_eq] at hhyp
        have hfac1 : (1 - (r : ℝ) / (M : ℝ)) ^ c ≤ (1 - (c : ℝ) / (M : ℝ)) ^ c := by
          apply pow_le_pow_left₀
          · have : (r : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast (by omega : r ≤ M)
            linarith
          · have : (c : ℝ) / (M : ℝ) ≤ (r : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcr) hM_pos.le
            linarith
        have hfac2 : (1 - (r : ℝ) / (M : ℝ)) ^ (r - c) ≤ (1 - ((r - c : Nat) : ℝ) / ((m * M - M : Nat) : ℝ)) ^ (r - c) := by
          apply pow_le_pow_left₀
          · have : (r : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast (by omega : r ≤ M)
            linarith
          · have h1 : ((r - c : Nat) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r c
            have h2 : (M : ℝ) ≤ ((m * M - M : Nat) : ℝ) := by exact_mod_cast hM_le_NM
            have h3 : ((r - c : Nat) : ℝ) / ((m * M - M : Nat) : ℝ) ≤ (r : ℝ) / (M : ℝ) :=
              div_le_div₀ hr_pos.le h1 hM_pos h2
            linarith
        have hpow_ge : (1 - (r : ℝ) / (M : ℝ)) ^ r ≤
            (1 - (c : ℝ) / (M : ℝ)) ^ c * (1 - ((r - c : Nat) : ℝ) / ((m * M - M : Nat) : ℝ)) ^ (r - c) := by
          have hadd : (1 - (r : ℝ) / (M : ℝ)) ^ r =
              (1 - (r : ℝ) / (M : ℝ)) ^ c * (1 - (r : ℝ) / (M : ℝ)) ^ (r - c) := by
            rw [← pow_add, Nat.add_sub_cancel' hcr]
          rw [hadd]
          have hnn : 0 ≤ 1 - (r : ℝ) / (M : ℝ) := by
            have : (r : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast (by omega : r ≤ M)
            linarith
          have hcM : (c : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast (by omega : c ≤ M)
          exact mul_le_mul hfac1 hfac2 (pow_nonneg hnn _) (pow_nonneg (by linarith) _)
        have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
        have hb_nn : 0 ≤ binomPMF r c (1 / (m : ℝ)) := binomPMF_inv_nonneg (by omega)
        have hhyp_ge : (1 - (r : ℝ) ^ 2 / (M : ℝ)) * binomPMF r c (1 / (m : ℝ)) ≤ hypergeomPMF (m * M) M r c := by
          have h1 : (1 - (r : ℝ) / (M : ℝ)) ^ r * binomPMF r c (1 / (m : ℝ)) ≤ hypergeomPMF (m * M) M r c := by
            have := mul_le_mul_of_nonneg_left hpow_ge hb_nn
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1r_ge hb_nn
          linarith
        have hq_approx := grover_hitProb_slice_approx hφ_lo hφ_hi hc1 hcr hM_ge
        have hq_ge : (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2 - 12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)) ≤ qHit c := by
          simp only [qHit, if_neg hc0]
          linarith [(abs_le.mp hq_approx).1]
        have hq_nn : 0 ≤ qHit c := by simp only [qHit, if_neg hc0]; positivity
        have h1r_le1 : 1 - (r : ℝ) ^ 2 / (M : ℝ) ≤ 1 := by linarith [show 0 ≤ (r : ℝ) ^ 2 / (M : ℝ) by positivity]
        have h1r_nn : 0 ≤ (1 - (r : ℝ) / (M : ℝ)) ^ r := by
          have : (r : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast (by omega : r ≤ M)
          exact pow_nonneg (by linarith) r
        -- Split carefully using `max` or direct case on `1 - r^2/M`:
        by_cases h1r_pos : 0 ≤ 1 - (r : ℝ) ^ 2 / (M : ℝ)
        · have hm1 : ((1 - (r : ℝ) ^ 2 / (M : ℝ)) * binomPMF r c (1 / (m : ℝ))) * qHit c ≤
              hypergeomPMF (m * M) M r c * qHit c :=
            mul_le_mul_of_nonneg_right hhyp_ge hq_nn
          have hm2' : (1 - (r : ℝ) ^ 2 / (M : ℝ)) * binomPMF r c (1 / (m : ℝ)) *
                ((Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2 - 12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) ≤
              (1 - (r : ℝ) ^ 2 / (M : ℝ)) * binomPMF r c (1 / (m : ℝ)) * qHit c :=
            mul_le_mul_of_nonneg_left hq_ge (mul_nonneg h1r_pos hb_nn)
          have hdrop : -(binomPMF r c (1 / (m : ℝ)) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)))) ≤
              -((1 - (r : ℝ) ^ 2 / (M : ℝ)) * binomPMF r c (1 / (m : ℝ)) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)))) := by
            have : 0 ≤ binomPMF r c (1 / (m : ℝ)) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) := mul_nonneg hb_nn (by positivity)
            have h3 := mul_le_of_le_one_left this h1r_le1
            linarith
          linarith
        · have hneg : 1 - (r : ℝ) ^ 2 / (M : ℝ) ≤ 0 := by linarith
          have hhyp_nn : 0 ≤ hypergeomPMF (m * M) M r c := by unfold hypergeomPMF; positivity
          have hlhs_le0 : (1 - (r : ℝ) ^ 2 / (M : ℝ)) * (binomPMF r c (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg (mul_nonneg hb_nn (sq_nonneg _))
          have h2 : 0 ≤ binomPMF r c (1 / (m : ℝ)) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) := mul_nonneg hb_nn (by positivity)
          linarith [mul_nonneg hhyp_nn hq_nn]
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hbin_sum : ∑ c ∈ Finset.range (r + 1), binomPMF r c (1 / (m : ℝ)) = 1 := by
      have hb := add_pow (1 / (m : ℝ)) (1 - 1 / (m : ℝ)) r
      rw [add_sub_cancel, one_pow] at hb
      refine (Finset.sum_congr rfl fun c _ ↦ by unfold binomPMF; ring).trans hb.symm
    rw [hbin_sum, one_mul] at hsum
    have hmul_m := mul_le_mul_of_nonneg_left hsum hm_pos.le
    have hM_ge_sqrt : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (show 1 ≤ M by omega))
      calc Real.sqrt (M : ℝ) = 1 * Real.sqrt (M : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hterm1 : ((r : ℝ) ^ 2 / (M : ℝ)) * EH ≤ (m : ℝ) * (r : ℝ) ^ 2 / Real.sqrt (M : ℝ) := by
      have h1 : ((r : ℝ) ^ 2 / (M : ℝ)) * EH ≤ ((r : ℝ) ^ 2 / Real.sqrt (M : ℝ)) * (m : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hM_pos) hM_ge_sqrt)
          hEH_le_m hEH_pos.le (by positivity)
      exact h1.trans_eq (by ring)
    have hterm2 : (m : ℝ) * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) =
        (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ)) / Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_div hr_pos.le]; ring
    have heqL : (m : ℝ) * ((1 - (r : ℝ) ^ 2 / (M : ℝ)) * ∑ c ∈ Finset.range (r + 1),
          binomPMF r c (1 / (m : ℝ)) * (Real.sin (φ * Real.sqrt (c : ℝ))) ^ 2) =
        EH - ((r : ℝ) ^ 2 / (M : ℝ)) * EH := by simp only [EH]; ring
    have hEHn_eq : EHn = (m : ℝ) * ∑ c ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r c * qHit c := rfl
    have hD : ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) =
        (m : ℝ) * (r : ℝ) ^ 2 / Real.sqrt (M : ℝ) +
          (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ)) / Real.sqrt (M : ℝ) := add_div _ _ _
    linarith only [hmul_m, hterm1, hterm2, heqL, hEHn_eq, hD]
  have herr_small : ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) <
      EH / 2 := by
    have hle : ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) ≤
        Kerr / Real.sqrt (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simp only [Kerr]; linarith [mul_nonneg (add_nonneg hdU_nn hδ_pos.le) (show 0 ≤ (m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ)) by positivity)]
    exact lt_of_le_of_lt hle (hK_div.trans_le (min_le_right _ _))
  refine ⟨by linarith, ?_⟩
  have ht_le : ((t : ℝ) + 1) / Real.sqrt (M : ℝ) ≤ φ / 2 + 1 / Real.sqrt (M : ℝ) := by
    have hf : (t : ℝ) ≤ (φ / 2) * Real.sqrt (M : ℝ) := Nat.floor_le (by positivity)
    have hsn : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    rw [add_div]
    have : (t : ℝ) / Real.sqrt (M : ℝ) ≤ φ / 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hM_pos)]; exact hf
    linarith
  have hpot_diff : stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc = dU + δ := by
    simp only [stageCPotential, dU, δ, Nat.cast_add, Nat.cast_one]; ring
  rw [hpot_diff]
  simp only [stageCPotential]
  try rw [← hδdef]
  have hbell' : φ / 2 + certU mi anc + dU * ((r : ℝ) - EH - (anc : ℝ)) ≤ certU mi r := by
    have hphi_eq : ((phiBps : ℝ) / 20000) = φ / 2 := by simp only [φ]; ring
    simpa only [hphi_eq, dU, EH] using hbell
  have hdiff_le : (dU + δ) * (EH - EHn) ≤
      (dU + δ) * ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) := by
    have h1 : EH - EHn ≤
        ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) := by
      linarith only [hEHn_ge]
    exact (mul_le_mul_of_nonneg_left h1 (add_nonneg hdU_nn hδ_pos.le)).trans_eq (by ring)
  have htot_err : 1 / Real.sqrt (M : ℝ) +
      (dU + δ) * ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (M : ℝ) <
      δ * EH / 2 := by
    have hle : (1 + (dU + δ) * ((m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ)))) / Real.sqrt (M : ℝ) ≤
        Kerr / Real.sqrt (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simp only [Kerr]
      linarith [show (0 : ℝ) ≤ (m : ℝ) * (r : ℝ) ^ 2 + (m : ℝ) * (12 * (r : ℝ) * Real.sqrt (r : ℝ)) by
        positivity]
    rw [← add_div]
    exact lt_of_le_of_lt hle (hK_div.trans_le (min_le_left _ _))
  have hδEH : 0 < δ * EH := mul_pos hδ_pos hEH_pos
  linarith [ht_le, hbell', hdiff_le, htot_err, hδEH]

/-- Structural check on `partitionsOf r` for all `2 ≤ r ≤ 8`:
every entry `P` has `1 ≤ P.parts.length ≤ r` and every part `cj ∈ P.parts` satisfies `1 ≤ cj ≤ r`. -/
def checkPartitionsBounds : Bool :=
  [2, 3, 4, 5, 6, 7, 8].all fun r ↦
    (partitionsOf r).all fun P ↦
      (1 <= P.parts.length) && (P.parts.length <= r) &&
      P.parts.all (fun cj ↦ (1 <= cj) && (cj <= r))

theorem partitions_bounds_ok : checkPartitionsBounds = true := by decide

private lemma partitionsOf_entry_bounds {r : Nat} (hr2 : 2 ≤ r) (hr8 : r ≤ 8)
    {P : PartEntry} (hP : P ∈ partitionsOf r) :
    1 ≤ P.parts.length ∧ P.parts.length ≤ r ∧ ∀ cj ∈ P.parts, 1 ≤ cj ∧ cj ≤ r := by
  have hall := partitions_bounds_ok
  simp only [checkPartitionsBounds, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hmem : r ∈ [2, 3, 4, 5, 6, 7, 8] := by
    have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hP' := hall r hmem P hP
  exact ⟨hP'.1.1, hP'.1.2, fun cj hcj ↦ hP'.2 cj hcj⟩

private lemma foldl_add_eq_map_sum {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat),
      l.foldl (fun a x ↦ a + f x) acc = acc + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

/-- Exact partition probability normalization `∑ P ∈ partitionsOf r, partProbReal m r P = 1`
for all `2 ≤ r ≤ 8` and `m = gridVal mi ≥ 2` (`mi.val ≥ 1`), direct from `partition_sums_exact`! -/
theorem partProbReal_sum_eq_one (mi : Fin 11) (hm2 : 2 ≤ gridVal mi) {r : Nat}
    (hr2 : 2 ≤ r) (hr8 : r ≤ 8) :
    ((partitionsOf r).map (partProbReal (gridVal mi) r)).sum = 1 := by
  have hmi1 : 1 ≤ mi.val := by
    by_contra h0
    have h0' : mi.val = 0 := by omega
    simp only [gridVal, h0', pow_zero] at hm2
    omega
  have hchk := partition_sums_exact
  simp only [checkPartitionSums, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  have hnat := hchk (r - 2) (by omega) (mi.val - 1) (by omega)
  have hr_eq : r - 2 + 2 = r := by omega
  have hm_eq : 2 ^ (mi.val - 1 + 1) = gridVal mi := by
    simp only [gridVal]; congr 1; omega
  rw [hr_eq, hm_eq] at hnat
  set m := gridVal mi
  have hfold :
      (partitionsOf r).foldl (fun acc P ↦ if P.parts.length > m then acc else acc + P.mult * fallingNat m P.parts.length) 0 =
      ((partitionsOf r).map fun P ↦ if P.parts.length > m then 0 else P.mult * fallingNat m P.parts.length).sum := by
    have hrew : (fun acc P ↦ if P.parts.length > m then acc else acc + P.mult * fallingNat m P.parts.length) =
        (fun acc (P : PartEntry) ↦ acc + if P.parts.length > m then 0 else P.mult * fallingNat m P.parts.length) := by
      funext acc P; split_ifs <;> omega
    rw [hrew, foldl_add_eq_map_sum, Nat.zero_add]
  rw [hfold] at hnat
  have hmr_pos : (0 : ℝ) < ((m ^ r : Nat) : ℝ) := by
    have : 1 ≤ m ^ r := Nat.one_le_pow r m (by omega)
    exact_mod_cast this
  have hcast :
      ((partitionsOf r).map (partProbReal m r)).sum =
      ((((partitionsOf r).map fun P ↦
          if P.parts.length > m then 0 else P.mult * fallingNat m P.parts.length).sum : Nat) : ℝ) /
        ((m ^ r : Nat) : ℝ) := by
    induction (partitionsOf r) with
    | nil => simp
    | cons P Ps ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
        congr 1
        unfold partProbReal
        split_ifs <;> simp
  rw [hcast, hnat, div_self hmr_pos.ne']

set_option maxHeartbeats 1000000 in
/-- **Finite-`n` Action 2 (`act 2`, Small-`r` Exact Partition Slice Grover, `2 ≤ r ≤ 8`) Bellman Step (`0` `sorry`):**
For EVERY `(mi, ki)` and EVERY certified `act 2` state `2 ≤ r ≤ 8` (`5800 ≤ phiBps ≤ 14900`),
there exists `n₀ : Nat` such that for ALL `n ≥ n₀` (`N = 2^n`, `M = 2^(n - mi.val)`),
the exact finite-`n` worst-case partition-lower-bounded supermartingale inequality holds strictly
on `stageCPotential mi ki`! -/
theorem act2_finite_bellman_step (mi ki : Fin 11) {r phiBps : Nat}
    (hok : checkAct2 (gridVal mi) (rowTreeOf mi) r phiBps = true)
    (hphi_lo : 5800 ≤ phiBps) (hphi_hi : phiBps ≤ 14900) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let m := gridVal mi
      let M : ℕ := 2 ^ (n - mi.val)
      let φ : ℝ := (phiBps : ℝ) / 10000
      let t : Nat := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
      let qHit : Nat → ℝ := fun c ↦
        if c = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((c : ℝ) / (M : ℝ)))) ^ 2
      ((t : ℝ) + 1) / Real.sqrt (M : ℝ) +
        (1 - (1 - (r : ℝ) / (M : ℝ)) ^ r) * stageCPotential mi ki r +
        (1 - (r : ℝ) / (M : ℝ)) ^ r *
          ((partitionsOf r).map fun P ↦
            partProbReal m r P *
              ∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum ≤
        stageCPotential mi ki r := by
  have hmono_all : ∀ a b, a ≤ b → b ≤ 1024 → (rowTreeOf mi).getU a ≤ (rowTreeOf mi).getU b :=
    fun _ _ hab hb ↦ row_getU_monotone mi hab hb
  obtain ⟨hm2, hr2, hr8, _, hbell⟩ := checkAct2_sound mi hmono_all hok
  set m := gridVal mi
  set φ : ℝ := (phiBps : ℝ) / 10000
  set δ := stageCSlack mi ki with hδdef
  have hδ_pos : 0 < δ := stageCSlack_pos mi ki
  have hφ_pos : 0 < φ := by
    have : (5800 : ℝ) ≤ (phiBps : ℝ) := by exact_mod_cast hphi_lo
    simp only [φ]; linarith
  have hφ_le : φ ≤ 3 / 2 := by
    have : (phiBps : ℝ) ≤ 14900 := by exact_mod_cast hphi_hi
    simp only [φ]; linarith
  have hφ_lo' : (2 / 5 : ℝ) ≤ φ := by
    have : (5800 : ℝ) ≤ (phiBps : ℝ) := by exact_mod_cast hphi_lo
    simp only [φ]; linarith
  have hpart_sum : ((partitionsOf r).map (partProbReal m r)).sum = 1 :=
    partProbReal_sum_eq_one mi hm2 hr2 hr8
  have hpart_nn : ∀ P ∈ partitionsOf r, 0 ≤ partProbReal m r P := fun P _ ↦ by
    unfold partProbReal; split_ifs <;> positivity
  -- Define exact asymptotic expected hits `EH_inf` and prove `0 < EH_inf` automatically from `hbell`!
  let pInf : Nat → ℝ := fun cj ↦ (Real.sin (φ * Real.sqrt (cj : ℝ))) ^ 2
  have hpInf_01 : ∀ cj, 0 ≤ pInf cj ∧ pInf cj ≤ 1 := fun cj ↦
    ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  set Vr : ℝ := stageCPotential mi ki r
  set Ur : ℝ := certU mi r
  have hUr_nn : 0 ≤ Ur := by
    have := certU_monotone mi (Nat.zero_le r) (by omega)
    have hu0 : certU mi 0 = 0 := by simp [certU, all_rows_u0_zero]
    linarith
  have hVr_nn : 0 ≤ Vr := by
    have := stageCPotential_monotone mi ki (Nat.zero_le r) (by omega)
    rw [stageCPotential_zero] at this; exact this
  set EH_inf : ℝ :=
    ((partitionsOf r).map fun P ↦
      partProbReal m r P *
        ∑ h ∈ Finset.range (P.parts.length + 1),
          convReal (P.parts.map pInf) h * (h : ℝ)).sum
  -- Prove `φ / 2 ≤ Ur * EH_inf`, hence `0 < EH_inf` (ZERO trig casework needed!)
  have hEH_inf_pos : 0 < EH_inf := by
    have hdom :
        ((partitionsOf r).map fun P ↦
          partProbReal m r P *
            ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (certU mi r - certU mi (r - h))).sum ≤
        Ur * EH_inf := by
      have hlist_mul : ∀ (c : ℝ) (l : List ℝ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with
        | nil => simp
        | cons x xs ih => simp [mul_add, ih]
      have hlist_le : ∀ {α : Type} (l : List α) (f g : α → ℝ),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro α l f g hfg; induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hfg x List.mem_cons_self)
              (ih fun y hy ↦ hfg y (List.mem_cons_of_mem x hy))
      rw [hlist_mul, List.map_map]
      apply hlist_le
      intro P hP
      simp only [Function.comp_def]
      have hsum_le : ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map pInf) h * (certU mi r - certU mi (r - h)) ≤
          Ur * ∑ h ∈ Finset.range (P.parts.length + 1), convReal (P.parts.map pInf) h * (h : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hconv_nn : 0 ≤ convReal (P.parts.map pInf) h :=
          convReal_nonneg _ (fun p hp ↦ by
            rw [List.mem_map] at hp; obtain ⟨cj, _, rfl⟩ := hp; exact hpInf_01 cj) h
        have hdiff_le : certU mi r - certU mi (r - h) ≤ Ur * (h : ℝ) := by
          cases h with
          | zero => simp
          | succ h' =>
              have hu_nn : 0 ≤ certU mi (r - (h' + 1)) := by
                have := certU_monotone mi (Nat.zero_le (r - (h' + 1))) (by omega)
                have hu0 : certU mi 0 = 0 := by simp [certU, all_rows_u0_zero]
                linarith
              have hh1 : (1 : ℝ) ≤ ((h' + 1 : Nat) : ℝ) := by
                first | exact_mod_cast Nat.succ_pos h' | (push_cast; linarith [(Nat.cast_nonneg h' : (0 : ℝ) ≤ h')])
              linarith [mul_le_mul_of_nonneg_left hh1 hUr_nn, (rfl : Ur = certU mi r), hu_nn]
        calc convReal (P.parts.map pInf) h * (certU mi r - certU mi (r - h))
            ≤ convReal (P.parts.map pInf) h * (Ur * (h : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_le hconv_nn
          _ = Ur * (convReal (P.parts.map pInf) h * (h : ℝ)) := by ring
      calc partProbReal m r P * ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map pInf) h * (certU mi r - certU mi (r - h))
          ≤ partProbReal m r P * (Ur * ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (hpart_nn P hP)
        _ = Ur * (partProbReal m r P * ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (h : ℝ)) := by ring
    have hphi_eq : ((phiBps : ℝ) / 20000) = φ / 2 := by simp only [φ]; ring
    rw [hphi_eq] at hbell
    have hprod_pos : 0 < Ur * EH_inf := lt_of_lt_of_le (by linarith) (hbell.trans hdom)
    by_contra hle
    push_neg at hle
    have : Ur * EH_inf ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hUr_nn hle
    linarith
  -- Choose `n₀` large enough that `1/√M + r^2/M * Vr + r * Vr * 12 * r * √(r/M) < δ * EH_inf`!
  set Kerr : ℝ := 1 + (r : ℝ) ^ 2 * Vr + (r : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt (r : ℝ))
  have hKerr_pos : 0 < Kerr := by positivity
  have hslack_pos : 0 < δ * EH_inf := mul_pos hδ_pos hEH_inf_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Kerr / (δ * EH_inf))
  refine ⟨mi.val + max (2 * N₀ + 16) (4 * r + 16), fun n hn ↦ ?_⟩
  dsimp only
  set M := 2 ^ (n - mi.val)
  set t : Nat := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
  set qHit : Nat → ℝ := fun c ↦
    if c = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((c : ℝ) / (M : ℝ)))) ^ 2
  have hM_ge_r : 4 * r ≤ M := by
    have hge : 4 * r + 16 ≤ n - mi.val := by omega
    have h1 : n - mi.val < 2 ^ (n - mi.val) := Nat.lt_two_pow_self
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM16 : 16 * r ≤ M := by
    have h1 : 2 ^ 16 ≤ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    omega
  have hM_sqrt_gt : (N₀ : ℝ) < Real.sqrt (M : ℝ) := by
    have hpow : (N₀ : ℝ) ^ 2 < (M : ℝ) := by
      have h2N : 2 * N₀ + 1 ≤ n - mi.val := by omega
      have hsq : N₀ * N₀ < 2 ^ (2 * N₀ + 1) := by
        have hlt : N₀ < 2 ^ N₀ := Nat.lt_two_pow_self
        have hmul : N₀ * N₀ < 2 ^ N₀ * 2 ^ N₀ := Nat.mul_lt_mul'' hlt hlt
        have h2 : 2 ^ N₀ * 2 ^ N₀ < 2 ^ (2 * N₀ + 1) := by
          rw [← pow_add, show N₀ + N₀ = 2 * N₀ by omega, pow_succ]
          have h2pos : 0 < 2 ^ (2 * N₀) := pow_pos (by norm_num) _
          omega
        omega
      have hmono : 2 ^ (2 * N₀ + 1) ≤ M := Nat.pow_le_pow_right (by norm_num) h2N
      have hlt_nat : N₀ * N₀ < M := lt_of_lt_of_le hsq hmono
      have : ((N₀ * N₀ : Nat) : ℝ) < (M : ℝ) := by exact_mod_cast hlt_nat
      simpa [sq] using this
    exact (Real.lt_sqrt (Nat.cast_nonneg N₀)).mpr hpow
  have hK_div : Kerr / Real.sqrt (M : ℝ) < δ * EH_inf := by
    have hsn_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    rw [div_lt_iff₀ hsn_pos]
    have h1 : Kerr / (δ * EH_inf) < Real.sqrt (M : ℝ) := hN₀.trans hM_sqrt_gt
    exact (div_lt_iff₀ hslack_pos).mp h1 |> fun h ↦ by linarith
  -- Bound the exact `stageCPotential` gain of `act 2` in terms of `hbell` + `δ * EH_inf`!
  have hVgain_inf :
      φ / 2 + δ * EH_inf ≤
      ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map pInf) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))).sum := by
    have hphi_eq : ((phiBps : ℝ) / 20000) = φ / 2 := by simp only [φ]; ring
    rw [hphi_eq] at hbell
    have hsplit :
        ((partitionsOf r).map fun P ↦
          partProbReal m r P *
            ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))).sum =
        ((partitionsOf r).map fun P ↦
          partProbReal m r P *
            ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (certU mi r - certU mi (r - h))).sum +
        δ * EH_inf := by
      have hlist_add : ∀ {α : Type} (l : List α) (f g : α → ℝ),
          (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro α l f g; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hlist_mul : ∀ {α : Type} (c : ℝ) (l : List α) (f : α → ℝ),
          c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
        intro α c l f; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
      simp only [EH_inf]
      rw [hlist_mul, ← hlist_add]
      congr 1
      refine List.map_congr_left fun P hP ↦ ?_
      have hPb := partitionsOf_entry_bounds hr2 hr8 hP
      have hsum_eq :
          ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h)) =
          (∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (certU mi r - certU mi (r - h))) +
          δ * (∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map pInf) h * (h : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hhr : h ≤ r := by rw [Finset.mem_range] at hh; omega
        have hVdiff : stageCPotential mi ki r - stageCPotential mi ki (r - h) =
            (certU mi r - certU mi (r - h)) + δ * (h : ℝ) := by
          simp only [stageCPotential, δ, Nat.cast_sub hhr]; ring
        rw [hVdiff]; ring
      rw [hsum_eq]; ring
    linarith
  -- Step 2: Compare `convReal (P.parts.map qHit)` to `convReal (P.parts.map pInf)` via `convReal_lipschitz`!
  have hgain_diff :
      ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map pInf) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))).sum -
      ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))).sum ≤
      (r : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) := by
    have hlist_sub : ∀ {α : Type} (l : List α) (f g : α → ℝ),
        (l.map f).sum - (l.map g).sum = (l.map fun x ↦ f x - g x).sum := by
      intro α l f g; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    have hlist_le : ∀ {α : Type} (l : List α) (f g : α → ℝ),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro α l f g hfg; induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy ↦ hfg y (List.mem_cons_of_mem x hy))
    have hlist_mul : ∀ {α : Type} (c : ℝ) (l : List α) (f : α → ℝ),
        (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
      intro α c l f; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    rw [hlist_sub]
    calc ((partitionsOf r).map fun P ↦
            partProbReal m r P *
              (∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map pInf) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))) -
            partProbReal m r P *
              (∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map qHit) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h)))).sum
        ≤ ((partitionsOf r).map fun P ↦
            partProbReal m r P * ((r : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))))).sum := by
          apply hlist_le
          intro P hP
          have hPb := partitionsOf_entry_bounds hr2 hr8 hP
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (hpart_nn P hP)
          have hlip := convReal_lipschitz (ps := P.parts.map pInf) (qs := P.parts.map qHit)
            (by simp)
            (fun p hp ↦ by rw [List.mem_map] at hp; obtain ⟨cj, _, rfl⟩ := hp; exact hpInf_01 cj)
            (fun q hq ↦ by
              rw [List.mem_map] at hq; obtain ⟨cj, _, rfl⟩ := hq
              simp only [qHit]; split_ifs
              · exact ⟨le_rfl, zero_le_one⟩
              · exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩)
            (ε := 12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)))
            (by positivity)
            (by
              intro i hi _
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              have hcj := hPb.2.2 P.parts[i] (List.getElem_mem hi)
              have hcj_ne : P.parts[i] ≠ 0 := by omega
              simp only [pInf, qHit, if_neg hcj_ne]
              have happrox := grover_hitProb_slice_approx (φ := φ) (M := M) (r := r)
                (c := P.parts[i]) hφ_lo' hφ_le hcj.1 hcj.2 hM16
              rw [abs_sub_comm]
              exact happrox)
            (fun h ↦ stageCPotential mi ki r - stageCPotential mi ki (r - h))
            (B := Vr)
            hVr_nn
            (fun h ↦ by
              have hVr_eq : Vr = stageCPotential mi ki r := rfl
              have h1 : 0 ≤ stageCPotential mi ki r - stageCPotential mi ki (r - h) := by
                have := stageCPotential_monotone mi ki (Nat.sub_le r h) (by omega); linarith
              have h2 : 0 ≤ stageCPotential mi ki r - stageCPotential mi ki (r - (h + 1)) := by
                have := stageCPotential_monotone mi ki (Nat.sub_le r (h + 1)) (by omega); linarith
              have h3 : stageCPotential mi ki r - stageCPotential mi ki (r - h) ≤ Vr := by
                have := stageCPotential_monotone mi ki (Nat.zero_le (r - h)) (by omega)
                rw [stageCPotential_zero] at this; linarith
              have h4 : stageCPotential mi ki r - stageCPotential mi ki (r - (h + 1)) ≤ Vr := by
                have := stageCPotential_monotone mi ki (Nat.zero_le (r - (h + 1))) (by omega)
                rw [stageCPotential_zero] at this; linarith
              exact abs_le.mpr ⟨by linarith, by linarith⟩)
          simp only [List.length_map] at hlip
          have hlenR : (P.parts.length : ℝ) ≤ (r : ℝ) := by exact_mod_cast hPb.2.1
          have hlip' : (∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map pInf) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))) -
              (∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map qHit) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))) ≤
              (P.parts.length : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) :=
            ((le_abs_self _).trans hlip).trans_eq (by ring)
          have hfac_nn : 0 ≤ Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) :=
            mul_nonneg hVr_nn (by positivity)
          linarith only [hlip', mul_le_mul_of_nonneg_right hlenR hfac_nn]
      _ = ((partitionsOf r).map (partProbReal m r)).sum *
            ((r : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ)))) := by
          rw [hlist_mul]
      _ = (r : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) := by
          rw [hpart_sum, one_mul]
  -- Step 3: Rewrite expected next potential `E_n[V(r - H)] = Vr - E_n[V(r) - V(r - H)]` and combine!
  set Gn : ℝ :=
    ((partitionsOf r).map fun P ↦
      partProbReal m r P *
        ∑ h ∈ Finset.range (P.parts.length + 1),
          convReal (P.parts.map qHit) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))).sum
  have hnext_eq :
      ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum =
      Vr - Gn := by
    have hlist_sub : ∀ {α : Type} (l : List α) (f g : α → ℝ),
        (l.map fun x ↦ f x - g x).sum = (l.map f).sum - (l.map g).sum := by
      intro α l f g; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlist_mul : ∀ {α : Type} (c : ℝ) (l : List α) (f : α → ℝ),
        (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
      intro α c l f; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    have hterm :
        ((partitionsOf r).map fun P ↦
          partProbReal m r P *
            ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map qHit) h * (stageCPotential mi ki r - stageCPotential mi ki (r - h))).sum =
        ((partitionsOf r).map fun P ↦
          partProbReal m r P * Vr -
          partProbReal m r P *
            ∑ h ∈ Finset.range (P.parts.length + 1),
              convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum := by
      congr 1
      refine List.map_congr_left fun P _ ↦ ?_
      have hconv1 : ∑ h ∈ Finset.range (P.parts.length + 1), convReal (P.parts.map qHit) h = 1 := by
        simpa using convReal_sum_eq_one (P.parts.map qHit)
      have hsub : ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * (Vr - stageCPotential mi ki (r - h)) =
          Vr - ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hconv1, one_mul]
      rw [hsub, mul_sub]
    have hgn : Gn = Vr - ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum := by
      simp only [Gn]
      rw [hterm, hlist_sub, hlist_mul, hpart_sum, one_mul]
    linarith
  rw [hnext_eq]
  -- Bernoulli bound `1 - (1 - r/M)^r ≤ r^2 / M`:
  have hbern : 1 - (r : ℝ) ^ 2 / (M : ℝ) ≤ (1 - (r : ℝ) / (M : ℝ)) ^ r := by
    have haux : ∀ k : Nat, 1 - (k : ℝ) * ((r : ℝ) / (M : ℝ)) ≤ (1 - (r : ℝ) / (M : ℝ)) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have h1x : 0 ≤ 1 - (r : ℝ) / (M : ℝ) := by
            have : (r : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast (by omega : r ≤ M)
            linarith
          linarith only [mul_le_mul_of_nonneg_right ih h1x,
            mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ((r : ℝ) / (M : ℝ)))]
    simpa [sq, mul_div_assoc] using haux r
  have hGn_le : Gn ≤ Vr := by
    have hlist_le : ∀ {α : Type} (l : List α) (f g : α → ℝ),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro α l f g hfg; induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy ↦ hfg y (List.mem_cons_of_mem x hy))
    have hlist_mul : ∀ {α : Type} (c : ℝ) (l : List α) (f : α → ℝ),
        (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
      intro α c l f; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    have hnext_nn : 0 ≤ ((partitionsOf r).map fun P ↦
        partProbReal m r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum := by
      have h0 : ((partitionsOf r).map fun _ ↦ (0 : ℝ)).sum = 0 := by simp
      rw [← h0]
      apply hlist_le; intro P hP
      refine mul_nonneg (hpart_nn P hP) (Finset.sum_nonneg fun h _ ↦ mul_nonneg ?_ ?_)
      · exact convReal_nonneg _ (fun q hq ↦ by
          rw [List.mem_map] at hq; obtain ⟨cj, _, rfl⟩ := hq
          simp only [qHit]; split_ifs
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩) h
      · have := stageCPotential_monotone mi ki (Nat.zero_le (r - h)) (by omega)
        rw [stageCPotential_zero] at this; exact this
    linarith
  have hGn_nn : 0 ≤ Gn := by
    have hlist_le : ∀ {α : Type} (l : List α) (f g : α → ℝ),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro α l f g hfg; induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy ↦ hfg y (List.mem_cons_of_mem x hy))
    have h0 : ((partitionsOf r).map fun _ ↦ (0 : ℝ)).sum = 0 := by simp
    rw [← h0]
    apply hlist_le; intro P hP
    refine mul_nonneg (hpart_nn P hP) (Finset.sum_nonneg fun h _ ↦ mul_nonneg ?_ ?_)
    · exact convReal_nonneg _ (fun q hq ↦ by
        rw [List.mem_map] at hq; obtain ⟨cj, _, rfl⟩ := hq
        simp only [qHit]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩) h
    · have := stageCPotential_monotone mi ki (Nat.sub_le r h) (by omega); linarith
  have ht_le : ((t : ℝ) + 1) / Real.sqrt (M : ℝ) ≤ φ / 2 + 1 / Real.sqrt (M : ℝ) := by
    have hf : (t : ℝ) ≤ (φ / 2) * Real.sqrt (M : ℝ) := Nat.floor_le (by positivity)
    rw [add_div]
    have : (t : ℝ) / Real.sqrt (M : ℝ) ≤ φ / 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hM_pos)]; exact hf
    linarith
  have hsqrt_div : Real.sqrt ((r : ℝ) / (M : ℝ)) = Real.sqrt (r : ℝ) / Real.sqrt (M : ℝ) :=
    Real.sqrt_div (Nat.cast_nonneg r) (M : ℝ)
  have hM_le_sqrt : 1 / (M : ℝ) ≤ 1 / Real.sqrt (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have h2 : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      have := Real.sqrt_le_sqrt (show (M : ℝ) ≤ (M : ℝ) ^ 2 by
        rw [sq]; exact le_mul_of_one_le_right hM_pos.le h1)
      rwa [Real.sqrt_sq hM_pos.le] at this
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hM_pos) h2
  have htot_err :
      1 / Real.sqrt (M : ℝ) + ((r : ℝ) ^ 2 / (M : ℝ)) * Vr +
        (r : ℝ) * Vr * (12 * (r : ℝ) * Real.sqrt ((r : ℝ) / (M : ℝ))) < δ * EH_inf := by
    rw [hsqrt_div]
    have hterm2 : ((r : ℝ) ^ 2 / (M : ℝ)) * Vr ≤ ((r : ℝ) ^ 2 * Vr) / Real.sqrt (M : ℝ) := by
      have : (r : ℝ) ^ 2 / (M : ℝ) * Vr = ((r : ℝ) ^ 2 * Vr) * (1 / (M : ℝ)) := by ring
      rw [this]
      have : ((r : ℝ) ^ 2 * Vr) / Real.sqrt (M : ℝ) = ((r : ℝ) ^ 2 * Vr) * (1 / Real.sqrt (M : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hM_le_sqrt (by positivity)
    have hsum_eq :
        1 / Real.sqrt (M : ℝ) + ((r : ℝ) ^ 2 * Vr) / Real.sqrt (M : ℝ) +
          (r : ℝ) * Vr * (12 * (r : ℝ) * (Real.sqrt (r : ℝ) / Real.sqrt (M : ℝ))) =
        Kerr / Real.sqrt (M : ℝ) := by
      simp only [Kerr]; ring
    linarith
  have hmul_bern : (1 - (r : ℝ) ^ 2 / (M : ℝ)) * Gn ≤ (1 - (r : ℝ) / (M : ℝ)) ^ r * Gn :=
    mul_le_mul_of_nonneg_right hbern hGn_nn
  have hprod_le : ((r : ℝ) ^ 2 / (M : ℝ)) * Gn ≤ ((r : ℝ) ^ 2 / (M : ℝ)) * Vr :=
    mul_le_mul_of_nonneg_left hGn_le (by positivity)
  linarith [ht_le, hmul_bern, hprod_le, hVgain_inf, hgain_diff, htot_err]

end StageCSupermartingale

end QuantumComputation.Algorithms.Grover.FindAllStageCMath
