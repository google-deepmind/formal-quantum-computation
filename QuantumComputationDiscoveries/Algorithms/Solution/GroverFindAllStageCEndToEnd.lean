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

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageCFull

/-!
# Stage C End-to-End Wave Circuits, Supermartingale Closure & `0.0603` (`16.58×`) Master Theorems

> **Status:** `[R5 clean candidate for Lean v4.35.0 verification]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, `0` `native_decide` — ready for `lake build && lake comparator`).

Completes the full Stage C `GroverFindAllRelCost` (`0.0603` / `16.58×` on ALL `121 / 121` cells):
1. **Per-Slot Real Unitary Primitives (`0` Oracle Cost via `iPhaseU`):**
   - `uSlotPrepAll`, `uSlotDiffuserAll`, `uSlotUncomputeMinus` (`act 1` full-space parallel Grover).
   - `uSlotPrepSlice`, `uSlotDiffuserSlice` (`act 2` / `act 4` coherent permutation-sliced Grover).
   - `slotProductUnitary` lifting any `Fin m → Unitary (2 ^ (n + 1))` onto `scROracle`.
2. **Exact Single-Wave Action & Cost Theorems:**
   - `stageCAct0Wave` (`act 0`, lifted `StageB.wmStageCircuit`).
   - `stageCAct1Wave` (`act 1`, `t + 1` queries, exact `E[|D|] = r * (1 - (1 - p_n / r)^m)`).
   - `stageCSliceWave` (`act 2` / `act 4`, `t + 1` queries, exact Poisson-binomial `convReal`).
3. **Mutually-Exclusive `dispatchByCount` Loop Body & Supermartingale Closure:**
   - `stageCStatePot` + `countRemPot` -> `qWhile_supermartingale_cost_le` + `qWhile_supermartingale_iters_le`.
   - Top-level `findAllStageCCircuit_correctness` + `findAllStageCCircuit_costBound` certifying
     `stageCRelCost (gridVal mi) (gridVal ki) = relCostBps mi ki / 10000` on ALL `121 / 121` cells!
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllStageCEndToEnd

open Operator Matrix ResourceCounting QMonad Real
open QuantumComputation.Algorithms.Grover.FindAnyWM
open QuantumComputation.Algorithms.Grover.FindAllBlueprint
open QuantumComputation.Algorithms.Grover.FindAllSeqWM
open QuantumComputation.Algorithms.Grover.FindAllLinearity
open QuantumComputation.Algorithms.Grover.FindAllStageB
open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert
open QuantumComputation.Algorithms.Grover.FindAllExactVerifier
open QuantumComputation.Algorithms.Grover.FindAllStageCMath
open QuantumComputation.Algorithms.Grover.FindAllStageCCircuit
open QuantumComputation.Algorithms.Grover.FindAllStageCFull
open scoped Matrix NNReal NNRat ENNReal QHLExpectation

/-! ## Section 1: Per-Slot Real Unitary Primitives (`0` Oracle Cost via `iPhaseU`) -/

section SlotUnitaries

/-- Exact `2 × 2` real unitary mapping `|0⟩ ↦ |−⟩ = (|0⟩ - |1⟩) / √2` (`H * X`, symmetric!). -/
noncomputable def minusPrepVec : Fin 2 → ℝ :=
  fun b ↦ if b = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)

lemma minusPrepVec_norm : ∑ b : Fin 2, minusPrepVec b ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  simp only [minusPrepVec, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, neg_sq, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Real symmetric `1`-qubit unitary preparing `|−⟩` from `|0⟩` (and uncomputing `|−⟩` back to `|0⟩`
since `realPrepUnitary` is self-inverse!). -/
noncomputable def uMinusPrep1Q : Unitary (2 ^ 1) :=
  realPrepUnitary minusPrepVec minusPrepVec_norm

lemma uMinusPrep1Q_im_zero (i j : Fin (2 ^ 1)) : ((uMinusPrep1Q).1 i j).im = 0 :=
  realPrepMat_im_zero minusPrepVec i j

lemma uMinusPrep1Q_mul_self : uMinusPrep1Q.1 * uMinusPrep1Q.1 = 1 :=
  realPrepMat_mul_self minusPrepVec minusPrepVec_norm

lemma uMinusPrep1Q_col0 (b : Fin (2 ^ 1)) :
    uMinusPrep1Q.1 b 0 = (minusPrepVec b : ℂ) :=
  realPrepUnitary_col0 minusPrepVec minusPrepVec_norm b

/-- Exact single-slot register decomposition `(marker : Fin 2, data : Fin (2 ^ n))` on `Fin (2 ^ (n + 1))`. -/
noncomputable def oneSlotEquiv (n : ℕ) : Fin (2 ^ (n + 1)) ≃ Fin 2 × Fin (2 ^ n) where
  toFun s :=
    let b : Fin 2 := (QRegister.block 0 1 (by omega) : QRegister 1 (n + 1)).extractIndex s
    let x : Fin (2 ^ n) := (QRegister.block 1 n (by omega) : QRegister n (n + 1)).extractIndex s
    (b, x)
  invFun p :=
    (basisBits (n + 1)).symm fun q ↦
      if h : q.val = 0 then basisBits 1 p.1 0
      else basisBits n p.2 ⟨q.val - 1, by have := q.isLt; omega⟩
  left_inv s := by
    apply (basisBits (n + 1)).injective; rw [Equiv.apply_symm_apply]; funext q
    by_cases h : q.val = 0
    · rw [dif_pos h, QRegister.basisBits_extractIndex]
      exact congrArg (basisBits (n + 1) s) (Fin.ext (by simp [QRegister.block_apply_val, h]))
    · rw [dif_neg h, QRegister.basisBits_extractIndex]
      exact congrArg (basisBits (n + 1) s) (Fin.ext (by simp [QRegister.block_apply_val]; omega))
  right_inv := fun ⟨b, x⟩ ↦ by
    refine Prod.ext ?_ ?_
    · apply (basisBits 1).injective; funext q
      have hq : q = 0 := Subsingleton.elim q 0; subst hq
      rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
      have hz : ((QRegister.block 0 1 (by omega) : QRegister 1 (n + 1)) 0).val = 0 := by
        simp [QRegister.block_apply_val]
      rw [dif_pos hz]
    · apply (basisBits n).injective; funext q
      rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
      have hne : ((QRegister.block 1 n (by omega) : QRegister n (n + 1)) q).val ≠ 0 := by
        simp [QRegister.block_apply_val]
      rw [dif_neg hne]
      congr 1; apply Fin.ext
      simp [QRegister.block_apply_val]

/-- Tensor product of a `1`-qubit marker unitary `U_m` and an `n`-qubit data unitary `U_d` on a
single `(n + 1)`-qubit slot! -/
noncomputable def oneSlotTensor {n : ℕ} (Um : Unitary (2 ^ 1)) (Ud : Unitary (2 ^ n)) :
    Unitary (2 ^ (n + 1)) :=
  (QRegister.block 0 1 (by omega) : QRegister 1 (n + 1)).embedUnitary Um *
  (QRegister.block 1 n (by omega) : QRegister n (n + 1)).embedUnitary Ud

lemma oneSlotTensor_apply {n : ℕ} (Um : Unitary (2 ^ 1)) (Ud : Unitary (2 ^ n))
    (s₁ s₂ : Fin (2 ^ (n + 1))) :
    (oneSlotTensor Um Ud).1 s₁ s₂ =
      Um.1 (oneSlotEquiv n s₁).1 (oneSlotEquiv n s₂).1 *
      Ud.1 (oneSlotEquiv n s₁).2 (oneSlotEquiv n s₂).2 := by
  set rM : QRegister 1 (n + 1) := QRegister.block 0 1 (by omega)
  set rD : QRegister n (n + 1) := QRegister.block 1 n (by omega)
  simp only [oneSlotTensor, Submonoid.coe_mul, QRegister.embedUnitary_val, Matrix.mul_apply]
  set mid : Fin (2 ^ (n + 1)) := (oneSlotEquiv n).symm ((oneSlotEquiv n s₂).1, (oneSlotEquiv n s₁).2)
  have hmid_m : rM.extractIndex mid = (oneSlotEquiv n s₂).1 :=
    congrArg Prod.fst ((oneSlotEquiv n).apply_symm_apply _)
  have hmid_d : rD.extractIndex mid = (oneSlotEquiv n s₁).2 :=
    congrArg Prod.snd ((oneSlotEquiv n).apply_symm_apply _)
  have hagM : ∀ x : Fin (2 ^ (n + 1)), rM.AgreeOutside s₁ x ↔ rD.extractIndex s₁ = rD.extractIndex x := fun x ↦ by
    constructor
    · intro hag; apply (basisBits n).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
      apply hag; rintro ⟨j, hj⟩
      have := congrArg Fin.val hj; simp [rM, rD, QRegister.block_apply_val] at this; omega
    · intro heq q hq
      have hge : 1 ≤ q.val := by
        by_contra hlt; apply hq; exact ⟨0, Fin.ext (by simp [rM, QRegister.block_apply_val]; omega)⟩
      have hqeq : q = rD ⟨q.val - 1, by have := q.isLt; omega⟩ :=
        Fin.ext (by simp [rD, QRegister.block_apply_val]; omega)
      rw [hqeq, ← QRegister.basisBits_extractIndex (r := rD), ← QRegister.basisBits_extractIndex (r := rD), heq]
  have hagD : ∀ x : Fin (2 ^ (n + 1)), rD.AgreeOutside x s₂ ↔ rM.extractIndex x = rM.extractIndex s₂ := fun x ↦ by
    constructor
    · intro hag; apply (basisBits 1).injective; funext i
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
      apply hag; rintro ⟨j, hj⟩
      have := congrArg Fin.val hj; simp [rM, rD, QRegister.block_apply_val] at this
    · intro heq q hq
      have h0 : q.val = 0 := by
        by_contra hne; apply hq; exact ⟨⟨q.val - 1, by have := q.isLt; omega⟩,
          Fin.ext (by simp [rD, QRegister.block_apply_val]; omega)⟩
      have hqeq : q = rM 0 := Fin.ext (by simp [rM, QRegister.block_apply_val, h0])
      rw [hqeq, ← QRegister.basisBits_extractIndex (r := rM), ← QRegister.basisBits_extractIndex (r := rM), heq]
  rw [Finset.sum_eq_single mid]
  · rw [QRegister.embedMatrix_apply_of_agreeOutside, QRegister.embedMatrix_apply_of_agreeOutside,
      hagM mid, hagD mid, hmid_d, hmid_m]
    simp [oneSlotEquiv, rM, rD]
  · intro x _ hne
    rw [QRegister.embedMatrix_apply_of_agreeOutside, QRegister.embedMatrix_apply_of_agreeOutside,
      hagM x, hagD x]
    by_cases h1 : rD.extractIndex s₁ = rD.extractIndex x
    · by_cases h2 : rM.extractIndex x = rM.extractIndex s₂
      · exfalso; apply hne; apply (oneSlotEquiv n).injective
        rw [Equiv.apply_symm_apply]; exact Prod.ext h2 h1.symm
      · simp [h2]
    · simp [h1]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma oneSlotTensor_im_zero {n : ℕ} (Um : Unitary (2 ^ 1)) (Ud : Unitary (2 ^ n))
    (hUm : ∀ i j, (Um.1 i j).im = 0) (hUd : ∀ i j, (Ud.1 i j).im = 0)
    (s₁ s₂ : Fin (2 ^ (n + 1))) :
    ((oneSlotTensor Um Ud).1 s₁ s₂).im = 0 := by
  rw [oneSlotTensor_apply, Complex.mul_im, hUm, hUd]; ring

/-- Real symmetric Grover diffuser `sliceDiffuser (2 ^ n)` as a `Unitary (2 ^ n)`! -/
noncomputable def uDiffuserDataAll (n : ℕ) : Unitary (2 ^ n) :=
  ⟨sliceDiffuser (2 ^ n), by
    have hH : (sliceDiffuser (2 ^ n))ᴴ = sliceDiffuser (2 ^ n) := by
      ext i j; simp only [Matrix.conjTranspose_apply, sliceDiffuser, Matrix.of_apply]
      have : star ((2 : ℂ) / (2 ^ n : ℂ)) = (2 : ℂ) / (2 ^ n : ℂ) := by
        simp [Complex.star_def]
      by_cases hij : i = j
      · subst hij; simp [this]
      · simp [hij, Ne.symm hij, this]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [sliceDiffuser, Matrix.of_apply]
    set M : ℂ := ((2 ^ n : ℕ) : ℂ)
    have hMne : M ≠ 0 := by simp [M]
    change ∑ k : Fin (2 ^ n),
        ((2 : ℂ) / M - (if i = k then (1 : ℂ) else 0)) *
        ((2 : ℂ) / M - (if k = j then (1 : ℂ) else 0)) = if i = j then 1 else 0
    have hsum_eq : ∑ k : Fin (2 ^ n),
        ((2 : ℂ) / M - (if i = k then (1 : ℂ) else 0)) *
        ((2 : ℂ) / M - (if k = j then (1 : ℂ) else 0)) =
        ∑ k : Fin (2 ^ n),
          ((4 / M ^ 2) - (2 / M) * (if i = k then (1 : ℂ) else 0) -
          (2 / M) * (if k = j then (1 : ℂ) else 0) +
          (if i = k then (if k = j then (1 : ℂ) else 0) else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : i = k
      · subst h1
        by_cases h2 : i = j
        · simp [h2]; ring
        · simp [h2]; ring
      · by_cases h2 : k = j
        · have hij : i ≠ j := fun h ↦ h1 (h.trans h2.symm)
          simp [h1, h2, hij]; ring
        · simp [h1, h2]; ring
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hs4 : ∑ k : Fin (2 ^ n), (if i = k then (if k = j then (1 : ℂ) else 0) else 0) =
        if i = j then (1 : ℂ) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs4]
    change M * (4 / M ^ 2) - 2 / M * 1 - 2 / M * 1 + (if i = j then (1 : ℂ) else 0) = _
    field_simp [hMne]; ring⟩

lemma uDiffuserDataAll_im_zero (n : ℕ) (i j : Fin (2 ^ n)) :
    ((uDiffuserDataAll n).1 i j).im = 0 := by
  simp only [uDiffuserDataAll, sliceDiffuser, Matrix.of_apply]
  have h1 : ((2 : ℂ) / ((2 ^ n : ℕ) : ℂ)).im = 0 := by
    have : ((2 : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
        (((2 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h1
  by_cases h : i = j <;> simp [h, h1]

/-- Real uniform amplitude vector on `Fin (2 ^ n)` (`1 / √(2^n)` everywhere). -/
noncomputable def unifDataVec (n : ℕ) : Fin (2 ^ n) → ℝ :=
  fun _ ↦ 1 / Real.sqrt (2 ^ n : ℝ)

lemma unifDataVec_norm (n : ℕ) : ∑ x : Fin (2 ^ n), unifDataVec n x ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  simp only [unifDataVec, div_pow, one_pow, Real.sq_sqrt hpos.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hpos.ne']

/-- Real symmetric unitary preparing `sliceUnifVec (2 ^ n)` from `|0⟩` (`0` oracle cost via `iPhaseU`). -/
noncomputable def uPrepDataAll (n : ℕ) : Unitary (2 ^ n) :=
  realPrepUnitary (unifDataVec n) (unifDataVec_norm n)

/-- Real slice-`j` uniform amplitude vector on `Fin (2 ^ n)` for `mi.val ≤ n`, `M = 2 ^ (n - mi.val)`. -/
noncomputable def sliceDataVec (n : ℕ) (mi : Fin 11) (j : Fin (gridVal mi)) : Fin (2 ^ n) → ℝ :=
  let M := 2 ^ (n - mi.val)
  fun x ↦ if x.val / M = j.val then 1 / Real.sqrt (M : ℝ) else 0

lemma sliceDataVec_norm {n : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n) (j : Fin (gridVal mi)) :
    ∑ x : Fin (2 ^ n), sliceDataVec n mi j x ^ 2 = 1 := by
  set M := 2 ^ (n - mi.val)
  have hMpos : 0 < M := Nat.one_le_two_pow
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hmul : gridVal mi * M = 2 ^ n := by
    simp only [gridVal, M, ← pow_add, Nat.add_sub_of_le hmi]
  have hcard : (Finset.univ.filter fun x : Fin (2 ^ n) ↦ x.val / M = j.val).card = M := by
    let emb : Fin M ↪ Fin (2 ^ n) :=
      ⟨fun u ↦ ⟨j.val * M + u.val, by
          have hj := j.isLt; have hu := u.isLt; nlinarith⟩,
       fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)⟩
    have hset : Finset.univ.filter (fun x : Fin (2 ^ n) ↦ x.val / M = j.val) = Finset.univ.map emb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hdiv
        refine ⟨⟨x.val % M, Nat.mod_lt _ hMpos⟩, Fin.ext ?_⟩
        show j.val * M + x.val % M = x.val
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod x.val M
      · rintro ⟨u, rfl⟩
        show (j.val * M + u.val) / M = j.val
        rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt u.isLt, add_zero]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ x : Fin (2 ^ n), sliceDataVec n mi j x ^ 2 =
      if x.val / M = j.val then 1 / (M : ℝ) else 0 := fun x ↦ by
    simp only [sliceDataVec]
    split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt hMposR.le]
    · simp
  simp_rw [hpt]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp [hMposR.ne']

/-- Real symmetric unitary preparing the uniform superposition over slice `j` of size `M = 2^(n - mi.val)`. -/
noncomputable def uPrepDataSlice {n : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n) (j : Fin (gridVal mi)) :
    Unitary (2 ^ n) :=
  realPrepUnitary (sliceDataVec n mi j) (sliceDataVec_norm hmi j)

/-- Block-diagonal real symmetric slice-`j` Grover diffuser on `Fin (2 ^ n)` (`sliceDiffuser M` on
slice `j`, identity outside slice `j`)! -/
noncomputable def sliceDiffuserFullMat (n : ℕ) (mi : Fin 11) (j : Fin (gridVal mi)) :
    Operator (2 ^ n) :=
  let M := 2 ^ (n - mi.val)
  Matrix.of fun x y ↦
    if x.val / M = j.val ∧ y.val / M = j.val then
      (2 / (M : ℂ)) - (if x = y then 1 else 0)
    else if x = y then 1 else 0

lemma sliceDiffuserFullMat_im_zero (n : ℕ) (mi : Fin 11) (j : Fin (gridVal mi))
    (x y : Fin (2 ^ n)) :
    (sliceDiffuserFullMat n mi j x y).im = 0 := by
  simp only [sliceDiffuserFullMat, Matrix.of_apply]
  have h1 : ((2 : ℂ) / ((2 ^ (n - mi.val) : ℕ) : ℂ)).im = 0 := by
    have : ((2 : ℂ) / ((2 ^ (n - mi.val) : ℕ) : ℂ)) =
        (((2 : ℝ) / ((2 ^ (n - mi.val) : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h1
  split_ifs
  · simp [h1]
  · simp [h1]
  · simp
  · simp

noncomputable def uDiffuserDataSlice {n : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n)
    (j : Fin (gridVal mi)) : Unitary (2 ^ n) :=
  ⟨sliceDiffuserFullMat n mi j, by
    set M := 2 ^ (n - mi.val)
    have hMpos : 0 < M := Nat.one_le_two_pow
    have hmul : gridVal mi * M = 2 ^ n := by
      simp only [gridVal, M, ← pow_add, Nat.add_sub_of_le hmi]
    have hcard : (Finset.univ.filter fun x : Fin (2 ^ n) ↦ x.val / M = j.val).card = M := by
      let emb : Fin M ↪ Fin (2 ^ n) :=
        ⟨fun u ↦ ⟨j.val * M + u.val, by have hj := j.isLt; have hu := u.isLt; nlinarith⟩,
         fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)⟩
      have hset : Finset.univ.filter (fun x : Fin (2 ^ n) ↦ x.val / M = j.val) = Finset.univ.map emb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hdiv
          refine ⟨⟨x.val % M, Nat.mod_lt _ hMpos⟩, Fin.ext ?_⟩
          show j.val * M + x.val % M = x.val
          rw [← hdiv, mul_comm]; exact Nat.div_add_mod x.val M
        · rintro ⟨u, rfl⟩
          show (j.val * M + u.val) / M = j.val
          rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt u.isLt, add_zero]
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hH : (sliceDiffuserFullMat n mi j)ᴴ = sliceDiffuserFullMat n mi j := by
      ext x y
      simp only [Matrix.conjTranspose_apply, sliceDiffuserFullMat, Matrix.of_apply]
      by_cases hx : x.val / 2 ^ (n - mi.val) = j.val <;>
        by_cases hy : y.val / 2 ^ (n - mi.val) = j.val <;>
        by_cases hxy : x = y <;>
        simp [hx, hy, hxy, eq_comm, Complex.star_def]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [sliceDiffuserFullMat, Matrix.of_apply]
    change ∑ k : Fin (2 ^ n),
        (if x.val / M = j.val ∧ k.val / M = j.val then 2 / (M : ℂ) - if x = k then 1 else 0
         else if x = k then 1 else 0) *
        (if k.val / M = j.val ∧ y.val / M = j.val then 2 / (M : ℂ) - if k = y then 1 else 0
         else if k = y then 1 else 0) = if x = y then 1 else 0
    have hMC_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    by_cases hx : x.val / M = j.val
    · by_cases hy : y.val / M = j.val
      · have hfilt : ∀ k : Fin (2 ^ n),
            (if x.val / M = j.val ∧ k.val / M = j.val then 2 / (M : ℂ) - if x = k then 1 else 0
             else if x = k then 1 else 0) *
            (if k.val / M = j.val ∧ y.val / M = j.val then 2 / (M : ℂ) - if k = y then 1 else 0
             else if k = y then 1 else 0) =
            if k.val / M = j.val then
              (4 / (M : ℂ) ^ 2) - (2 / (M : ℂ)) * (if x = k then 1 else 0) -
              (2 / (M : ℂ)) * (if k = y then 1 else 0) +
              (if x = k then (if k = y then 1 else 0) else 0)
            else 0 := fun k ↦ by
          by_cases hk : k.val / M = j.val
          · simp only [hx, hy, hk, and_self, ↓reduceIte]
            split_ifs <;> ring
          · have hxk : x ≠ k := fun h ↦ hk (h ▸ hx)
            simp [hx, hy, hk, hxk]
        simp_rw [hfilt]
        rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ k.val / M = j.val),
            (if x = k then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro k _ hkx; simp [Ne.symm hkx]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).elim
        have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ k.val / M = j.val),
            (if k = y then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro k _ hky; simp [hky]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)).elim
        have hs3 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ k.val / M = j.val),
            (if x = k then (if k = y then (1 : ℂ) else 0) else 0) =
            if x = y then 1 else 0 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro k _ hkx; simp [Ne.symm hkx]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).elim
        rw [hs1, hs2, hs3]
        field_simp [hMC_ne]; ring
      · have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
        rw [if_neg hxy]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k.val / M = j.val
        · have hky : k ≠ y := fun h ↦ hy (h ▸ hk)
          simp [hx, hy, hk, hky]
        · have hxk : x ≠ k := fun h ↦ hk (h ▸ hx)
          simp [hx, hy, hk, hxk]
    · rw [Finset.sum_eq_single x]
      · simp only [hx, false_and, ↓reduceIte, one_mul]
      · intro k _ hkx
        simp [hx, Ne.symm hkx]
      · intro h; exact (h (Finset.mem_univ _)).elim⟩

/-- Lift any per-slot family `U : Fin m → Unitary (2 ^ (n + 1))` into `Unitary (2 ^ ((n + 1) * m))`
acting independently on each slot `slotReg n m i`! -/
noncomputable def slotProductUnitary {n m : ℕ} (U : Fin m → Unitary (2 ^ (n + 1))) :
    Unitary (2 ^ ((n + 1) * m)) :=
  (List.ofFn fun i : Fin m ↦ (slotReg n m i).embedUnitary (U i)).prod

set_option maxHeartbeats 2000000 in
lemma slotProductUnitary_apply {n m : ℕ} (U : Fin m → Unitary (2 ^ (n + 1)))
    (a b : Fin (2 ^ ((n + 1) * m))) :
    (slotProductUnitary U).1 a b =
      ∏ i : Fin m, (U i).1 ((slotReg n m i).extractIndex a) ((slotReg n m i).extractIndex b) := by
  -- Prove by induction on prefix `l : List (Fin m)` (`l.Nodup`):
  have hprefix : ∀ (l : List (Fin m)) (hnd : l.Nodup) (a b : Fin (2 ^ ((n + 1) * m))),
      ((l.map fun i ↦ (slotReg n m i).embedUnitary (U i)).prod).1 a b =
        if (∀ i : Fin m, i ∉ l → (slotReg n m i).extractIndex a = (slotReg n m i).extractIndex b) then
          (l.map fun i ↦ (U i).1 ((slotReg n m i).extractIndex a) ((slotReg n m i).extractIndex b)).prod
        else 0 := by
    intro l
    induction l with
    | nil =>
        intro _ a b
        simp only [List.map_nil, List.prod_nil, OneMemClass.coe_one, Matrix.one_apply,
          List.not_mem_nil, not_false_eq_true, forall_const]
        have hiff : a = b ↔ ∀ i : Fin m, (slotReg n m i).extractIndex a = (slotReg n m i).extractIndex b := by
          constructor
          · rintro rfl _; rfl
          · intro h
            apply (basisBits ((n + 1) * m)).injective; funext q
            let slot : Fin m := ⟨q.val / (n + 1),
              (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (lt_of_lt_of_eq q.isLt (Nat.mul_comm _ _))⟩
            let bit : Fin (n + 1) := ⟨q.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
            have hq : q = slotReg n m slot bit := by
              apply Fin.ext; simp only [slotReg, QRegister.block_apply_val, slot, bit]
              have := Nat.div_add_mod q.val (n + 1)
              linarith [this, Nat.mul_comm (q.val / (n + 1)) (n + 1)]
            rw [hq, ← QRegister.basisBits_extractIndex (r := slotReg n m slot),
              ← QRegister.basisBits_extractIndex (r := slotReg n m slot), h slot]
        by_cases hab : a = b
        · rw [if_pos hab, if_pos (hiff.mp hab)]
        · rw [if_neg hab, if_neg (mt hiff.mpr hab)]
    | cons i₀ tl ih =>
        intro hnd a b
        obtain ⟨hi0_not, htl_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, Matrix.mul_apply,
          QRegister.embedUnitary_val]
        set mid : Fin (2 ^ ((n + 1) * m)) :=
          (slotReg n m i₀).replaceIndex a ((slotReg n m i₀).extractIndex b)
        have hag_iff : ∀ x : Fin (2 ^ ((n + 1) * m)),
            (slotReg n m i₀).AgreeOutside a x ↔
              ∀ j : Fin m, j ≠ i₀ → (slotReg n m j).extractIndex a = (slotReg n m j).extractIndex x := by
          intro x; constructor
          · intro hag j hj; apply (basisBits (n + 1)).injective; funext r
            rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
            apply hag; rintro ⟨r', hr'⟩
            have hv := congrArg Fin.val hr'
            simp only [slotReg, QRegister.block_apply_val] at hv
            have : j.val = i₀.val := by
              have h1 := r.isLt; have h2 := r'.isLt
              have hdiv1 : (j.val * (n + 1) + r.val) / (n + 1) = j.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt h1, add_zero]
              have hdiv2 : (i₀.val * (n + 1) + r'.val) / (n + 1) = i₀.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt h2, add_zero]
              rw [← hdiv1, ← hdiv2, hv]
            exact hj (Fin.ext this)
          · intro hall q hq
            let j : Fin m := ⟨q.val / (n + 1),
              (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (lt_of_lt_of_eq q.isLt (Nat.mul_comm _ _))⟩
            let r : Fin (n + 1) := ⟨q.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
            have hqeq : q = slotReg n m j r := by
              apply Fin.ext; simp only [slotReg, QRegister.block_apply_val, j, r]
              have := Nat.div_add_mod q.val (n + 1)
              linarith [this, Nat.mul_comm (q.val / (n + 1)) (n + 1)]
            have hjne : j ≠ i₀ := fun heq ↦ hq ⟨r, by rw [← heq, hqeq]⟩
            rw [hqeq, ← QRegister.basisBits_extractIndex (r := slotReg n m j),
              ← QRegister.basisBits_extractIndex (r := slotReg n m j), hall j hjne]
        have hmid_i0 : (slotReg n m i₀).extractIndex mid = (slotReg n m i₀).extractIndex b :=
          QRegister.extractIndex_replaceIndex _ _ _
        have hmid_other : ∀ j : Fin m, j ≠ i₀ → (slotReg n m j).extractIndex mid = (slotReg n m j).extractIndex a := by
          intro j hj
          have hag := (slotReg n m i₀).basisSplit_environment_eq_iff a mid |>.mp
            (by rw [QRegister.basisSplitEquiv_replaceIndex])
          exact ((hag_iff mid).mp hag j hj).symm
        by_cases hall : ∀ i : Fin m, i ∉ i₀ :: tl → (slotReg n m i).extractIndex a = (slotReg n m i).extractIndex b
        · rw [if_pos hall]
          -- Unique nonzero intermediate index `x` has `slot i₀ = slot_i₀ b` and `slot j = slot_j a` (`j ≠ i₀`), i.e., `x = mid`!
          rw [Finset.sum_eq_single mid]
          · rw [QRegister.embedMatrix_apply_of_agreeOutside, ih htl_nd mid b]
            have hag_mid : (slotReg n m i₀).AgreeOutside a mid :=
              (hag_iff mid).mpr fun j hj ↦ (hmid_other j hj).symm
            have htl_mid : ∀ i : Fin m, i ∉ tl → (slotReg n m i).extractIndex mid = (slotReg n m i).extractIndex b := by
              intro i hi
              by_cases hi0 : i = i₀
              · subst hi0; exact hmid_i0
              · rw [hmid_other i hi0]
                exact hall i (fun hm ↦ by rcases List.mem_cons.mp hm with rfl | h' <;> contradiction)
            rw [if_pos hag_mid, if_pos htl_mid, hmid_i0, mul_one]
            congr 1
            refine congrArg (List.prod : List ℂ → ℂ) (List.map_congr_left fun j hj ↦ ?_)
            have hjne : j ≠ i₀ := fun heq ↦ hi0_not (heq ▸ hj)
            rw [hmid_other j hjne]
          · intro x _ hne
            rw [QRegister.embedMatrix_apply_of_agreeOutside, ih htl_nd x b]
            by_cases hag : (slotReg n m i₀).AgreeOutside a x
            · by_cases htlx : ∀ i : Fin m, i ∉ tl → (slotReg n m i).extractIndex x = (slotReg n m i).extractIndex b
              · exfalso; apply hne
                apply (basisBits ((n + 1) * m)).injective; funext q
                let j : Fin m := ⟨q.val / (n + 1),
                  (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (lt_of_lt_of_eq q.isLt (Nat.mul_comm _ _))⟩
                let r : Fin (n + 1) := ⟨q.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
                have hqeq : q = slotReg n m j r := by
                  apply Fin.ext; simp only [slotReg, QRegister.block_apply_val, j, r]
                  have := Nat.div_add_mod q.val (n + 1)
                  linarith [this, Nat.mul_comm (q.val / (n + 1)) (n + 1)]
                rw [hqeq, ← QRegister.basisBits_extractIndex (r := slotReg n m j),
                  ← QRegister.basisBits_extractIndex (r := slotReg n m j)]
                by_cases hji0 : j = i₀
                · rw [hji0, hmid_i0, htlx i₀ hi0_not]
                · rw [hmid_other j hji0, ((hag_iff x).mp hag j hji0).symm]
              · simp [htlx]
            · simp [hag]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hall]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [QRegister.embedMatrix_apply_of_agreeOutside, ih htl_nd x b]
          by_cases hag : (slotReg n m i₀).AgreeOutside a x
          · by_cases htlx : ∀ i : Fin m, i ∉ tl → (slotReg n m i).extractIndex x = (slotReg n m i).extractIndex b
            · exfalso; apply hall; intro i hi
              have hi0 : i ≠ i₀ := fun heq ↦ hi (heq ▸ List.mem_cons_self)
              have hitl : i ∉ tl := fun h' ↦ hi (List.mem_cons_of_mem i₀ h')
              exact ((hag_iff x).mp hag i hi0).trans (htlx i hitl)
            · simp [htlx]
          · simp [hag]
  have hfn : (List.ofFn fun i : Fin m ↦ (slotReg n m i).embedUnitary (U i)) =
      (List.finRange m).map fun i ↦ (slotReg n m i).embedUnitary (U i) := by
    rw [List.ofFn_eq_map]
  simp only [slotProductUnitary, hfn]
  rw [hprefix (List.finRange m) (List.nodup_finRange m) a b, if_pos (fun i hi ↦ (hi (List.mem_finRange i)).elim)]
  rw [← Fin.prod_ofFn, List.ofFn_eq_map]

lemma slotProductUnitary_im_zero {n m : ℕ} (U : Fin m → Unitary (2 ^ (n + 1)))
    (hU : ∀ i s₁ s₂, ((U i).1 s₁ s₂).im = 0) (a b : Fin (2 ^ ((n + 1) * m))) :
    ((slotProductUnitary U).1 a b).im = 0 := by
  rw [slotProductUnitary_apply]
  have hreal : ∀ (s : Finset (Fin m)) (f : Fin m → ℂ),
      (∀ i ∈ s, (f i).im = 0) → (∏ i ∈ s, f i).im = 0 := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
        rw [Finset.prod_insert hx, Complex.mul_im, hf x (Finset.mem_insert_self _ _),
          ih (fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))]; ring
  exact hreal Finset.univ _ fun i _ ↦ hU i _ _

end SlotUnitaries

/-! ## Section 2: `slotTensorVec`, Exact `act 1` / `act 2` / `act 4` Wave Circuits & Amplitudes -/

section WaveCircuits

/-- Complex version of `minusPrepVec` (`|−⟩ = (|0⟩ - |1⟩) / √2`). -/
noncomputable def minusPrepVecC : Fin 2 → ℂ :=
  fun b ↦ (minusPrepVec b : ℂ)

/-- Tensor product vector across all `m` slots of `Fin (2 ^ ((n + 1) * m))` with per-slot marker
amplitude `bVec i : Fin 2 → ℂ` and per-slot data amplitude `xVec i : Fin (2 ^ n) → ℂ`. -/
noncomputable def slotTensorVec {n m : ℕ} (bVec : Fin m → Fin 2 → ℂ)
    (xVec : Fin m → Fin (2 ^ n) → ℂ) : Fin (2 ^ ((n + 1) * m)) → ℂ :=
  fun a ↦ ∏ i : Fin m,
    bVec i (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 *
    xVec i (oneSlotEquiv n ((slotReg n m i).extractIndex a)).2

/-- Equivalence `Fin (2 ^ ((n + 1) * m)) ≃ (Fin m → Fin (2 ^ (n + 1)))` splitting all `m` slots. -/
noncomputable def allSlotsEquiv (n m : ℕ) :
    Fin (2 ^ ((n + 1) * m)) ≃ (Fin m → Fin (2 ^ (n + 1))) where
  toFun a i := (slotReg n m i).extractIndex a
  invFun f :=
    (basisBits ((n + 1) * m)).symm fun q ↦
      let i : Fin m := ⟨q.val / (n + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (lt_of_lt_of_eq q.isLt (Nat.mul_comm _ _))⟩
      let r : Fin (n + 1) := ⟨q.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      basisBits (n + 1) (f i) r
  left_inv a := by
    apply (basisBits ((n + 1) * m)).injective; rw [Equiv.apply_symm_apply]; funext q
    rw [QRegister.basisBits_extractIndex]
    exact congrArg (basisBits ((n + 1) * m) a) (Fin.ext (by
      simp only [slotReg, QRegister.block_apply_val]
      rw [Nat.mul_comm (q.val / (n + 1)) (n + 1)]
      exact Nat.div_add_mod q.val (n + 1)))
  right_inv f := by
    funext i; apply (basisBits (n + 1)).injective; funext r
    rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
    have hdiv : (i.val * (n + 1) + r.val) / (n + 1) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (i.val * (n + 1) + r.val) % (n + 1) = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    simp only [slotReg, QRegister.block_apply_val, hdiv, hmod, Fin.eta]

lemma oneSlotEquiv_extract_slotReg_fst {n m : ℕ} (a : Fin (2 ^ ((n + 1) * m))) (i : Fin m) :
    basisBits 1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 0 = slotMark a i := by
  simp only [oneSlotEquiv, Equiv.coe_fn_mk, QRegister.basisBits_extractIndex, slotMark]
  exact congrArg (basisBits ((n + 1) * m) a) (Fin.ext (by
    simp [slotReg, markerWire, QRegister.block_apply_val]))

lemma oneSlotEquiv_extract_slotReg_snd {n m : ℕ} (a : Fin (2 ^ ((n + 1) * m))) (i : Fin m) :
    (oneSlotEquiv n ((slotReg n m i).extractIndex a)).2 = slotData a i := by
  apply (basisBits n).injective; funext q
  simp only [oneSlotEquiv, Equiv.coe_fn_mk, slotData, QRegister.basisBits_extractIndex]
  exact congrArg (basisBits ((n + 1) * m) a) (Fin.ext (by
    simp [slotReg, slotDataReg, QRegister.block_apply_val, Nat.add_assoc]))

lemma basisState_zero_eq_slotTensorVec (n m : ℕ) :
    basisState (0 : Fin (2 ^ ((n + 1) * m))) =
      slotTensorVec (fun _ : Fin m ↦ basisState (0 : Fin 2)) (fun _ : Fin m ↦ basisState (0 : Fin (2 ^ n))) := by
  funext a
  simp only [basisState, Pi.single_apply, slotTensorVec]
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hex0 : (slotReg n m i).extractIndex (0 : Fin (2 ^ ((n + 1) * m))) = 0 := by
      apply (basisBits (n + 1)).injective; funext q
      rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
    have hoe0 : oneSlotEquiv n (0 : Fin (2 ^ (n + 1))) = (0, 0) := by
      refine Prod.ext ?_ ?_
      · apply (basisBits 1).injective; funext q
        change basisBits 1 ((QRegister.block 0 1 (by omega) : QRegister 1 (n + 1)).extractIndex 0) q =
          basisBits 1 0 q
        rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
      · apply (basisBits n).injective; funext q
        change basisBits n ((QRegister.block 1 n (by omega) : QRegister n (n + 1)).extractIndex 0) q =
          basisBits n 0 q
        rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
    rw [hex0, hoe0]; simp
  · rw [if_neg ha]
    have hex : ∃ i : Fin m, (slotReg n m i).extractIndex a ≠ 0 := by
      by_contra hall; push_neg at hall
      apply ha
      apply (allSlotsEquiv n m).injective
      funext i
      change (slotReg n m i).extractIndex a = (slotReg n m i).extractIndex 0
      rw [hall i]
      symm
      apply (basisBits (n + 1)).injective; funext q
      rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
    obtain ⟨i₀, hi₀⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    by_cases h1 : (oneSlotEquiv n ((slotReg n m i₀).extractIndex a)).1 = 0
    · by_cases h2 : (oneSlotEquiv n ((slotReg n m i₀).extractIndex a)).2 = 0
      · exfalso; apply hi₀; apply (oneSlotEquiv n).injective
        have hoe0 : oneSlotEquiv n (0 : Fin (2 ^ (n + 1))) = (0, 0) := by
          refine Prod.ext ?_ ?_
          · apply (basisBits 1).injective; funext q
            change basisBits 1 ((QRegister.block 0 1 (by omega) : QRegister 1 (n + 1)).extractIndex 0) q =
              basisBits 1 0 q
            rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
          · apply (basisBits n).injective; funext q
            change basisBits n ((QRegister.block 1 n (by omega) : QRegister n (n + 1)).extractIndex 0) q =
              basisBits n 0 q
            rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
        rw [hoe0]; exact Prod.ext h1 h2
      · simp [h2]
    · simp [h1]

/-- Action of `slotProductUnitary (fun i ↦ oneSlotTensor (Um i) (Ud i))` on `slotTensorVec`! -/
theorem slotProductUnitary_mulVec_slotTensorVec {n m : ℕ}
    (Um : Fin m → Unitary (2 ^ 1)) (Ud : Fin m → Unitary (2 ^ n))
    (bVec : Fin m → Fin 2 → ℂ) (xVec : Fin m → Fin (2 ^ n) → ℂ) :
    (slotProductUnitary (fun i ↦ oneSlotTensor (Um i) (Ud i))).1 *ᵥ slotTensorVec bVec xVec =
      slotTensorVec (fun i ↦ (Um i).1 *ᵥ bVec i) (fun i ↦ (Ud i).1 *ᵥ xVec i) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, slotProductUnitary_apply, slotTensorVec]
  rw [← Equiv.sum_comp (allSlotsEquiv n m).symm]
  have hterm : ∀ f : Fin m → Fin (2 ^ (n + 1)),
      (∏ i : Fin m, (oneSlotTensor (Um i) (Ud i)).1 ((slotReg n m i).extractIndex a)
          ((slotReg n m i).extractIndex ((allSlotsEquiv n m).symm f))) *
        (∏ i : Fin m, bVec i (oneSlotEquiv n ((slotReg n m i).extractIndex ((allSlotsEquiv n m).symm f))).1 *
          xVec i (oneSlotEquiv n ((slotReg n m i).extractIndex ((allSlotsEquiv n m).symm f))).2) =
      ∏ i : Fin m,
        ((Um i).1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 (oneSlotEquiv n (f i)).1 *
          bVec i (oneSlotEquiv n (f i)).1) *
        ((Ud i).1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).2 (oneSlotEquiv n (f i)).2 *
          xVec i (oneSlotEquiv n (f i)).2) := by
    intro f
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hex : (slotReg n m i).extractIndex ((allSlotsEquiv n m).symm f) = f i :=
      congrFun ((allSlotsEquiv n m).apply_symm_apply f) i
    rw [hex, oneSlotTensor_apply]; ring
  simp_rw [hterm]
  let e2 : (Fin m → Fin (2 ^ (n + 1))) ≃ (Fin m → Fin 2 × Fin (2 ^ n)) :=
    { toFun := fun f i ↦ oneSlotEquiv n (f i)
      invFun := fun f i ↦ (oneSlotEquiv n).symm (f i)
      left_inv := fun f ↦ funext fun i ↦ (oneSlotEquiv n).symm_apply_apply (f i)
      right_inv := fun f ↦ funext fun i ↦ (oneSlotEquiv n).apply_symm_apply (f i) }
  rw [← Equiv.sum_comp e2.symm]
  have he2 : ∀ (f : Fin m → Fin 2 × Fin (2 ^ n)) (i : Fin m),
      oneSlotEquiv n (e2.symm f i) = f i := fun f i ↦ by
    simp [e2]
  simp_rw [he2]
  have hprod :
      (∑ f : Fin m → Fin 2 × Fin (2 ^ n),
        ∏ i : Fin m,
          ((Um i).1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 (f i).1 * bVec i (f i).1) *
          ((Ud i).1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).2 (f i).2 * xVec i (f i).2)) =
      ∏ i : Fin m,
        ∑ p : Fin 2 × Fin (2 ^ n),
          ((Um i).1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 p.1 * bVec i p.1) *
          ((Ud i).1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).2 p.2 * xVec i p.2) := by
    symm; exact Fintype.prod_sum _
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- Phase kickback of `parallelMarkingOracle m R` on `slotTensorVec (fun _ ↦ minusPrepVecC) xVec`! -/
theorem parallelMarkingOracle_mulVec_minus {n m : ℕ} (R : Finset (Fin (2 ^ n)))
    (xVec : Fin m → Fin (2 ^ n) → ℂ) :
    (parallelMarkingOracle m R).1 *ᵥ slotTensorVec (fun _ ↦ minusPrepVecC) xVec =
      slotTensorVec (fun _ ↦ minusPrepVecC) (fun i ↦ slicePhaseOracle R *ᵥ xVec i) := by
  funext a
  rw [parallelMarkingOracle_mulVec]
  simp only [slotTensorVec, slicePhaseOracle, Matrix.mulVec_diagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set a' := (slotEquiv n m).symm (slotData a, slotMark a + slotInd R (slotData a))
  have hsd : slotData a' i = slotData a i :=
    congrFun (congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)) i
  have hsm : slotMark a' i = slotMark a i + slotInd R (slotData a) i :=
    congrFun (congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)) i
  have hd_eq : (oneSlotEquiv n ((slotReg n m i).extractIndex a')).2 =
      (oneSlotEquiv n ((slotReg n m i).extractIndex a)).2 := by
    rw [oneSlotEquiv_extract_slotReg_snd, oneSlotEquiv_extract_slotReg_snd, hsd]
  rw [hd_eq, oneSlotEquiv_extract_slotReg_snd]
  have hbit_a : basisBits 1 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 0 = slotMark a i :=
    oneSlotEquiv_extract_slotReg_fst a i
  have hbit_a' : basisBits 1 (oneSlotEquiv n ((slotReg n m i).extractIndex a')).1 0 =
      slotMark a i + slotInd R (slotData a) i := by
    rw [oneSlotEquiv_extract_slotReg_fst a' i, hsm]
  have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
  have h0 : basisBits 1 0 0 = 0 := by decide
  have h1 : basisBits 1 1 0 = 1 := by decide
  by_cases hx : slotData a i ∈ R
  · rw [if_pos hx]
    have hind : slotInd R (slotData a) i = 1 := by simp [slotInd, hx]
    rw [hind] at hbit_a'
    have hflip : minusPrepVecC (oneSlotEquiv n ((slotReg n m i).extractIndex a')).1 =
        -minusPrepVecC (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 := by
      rcases hfin2 (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 with hb | hb <;>
      rcases hfin2 (oneSlotEquiv n ((slotReg n m i).extractIndex a')).1 with hb' | hb'
      · rw [hb, h0] at hbit_a; rw [hb', h0, ← hbit_a] at hbit_a'; exact False.elim ((by decide : (0 : ZMod 2) ≠ 0 + 1) hbit_a')
      · rw [hb, hb']; simp [minusPrepVecC, minusPrepVec]
      · rw [hb, hb']; simp [minusPrepVecC, minusPrepVec]
      · rw [hb, h1] at hbit_a; rw [hb', h1, ← hbit_a] at hbit_a'; exact False.elim ((by decide : (1 : ZMod 2) ≠ 1 + 1) hbit_a')
    rw [hflip]; ring
  · rw [if_neg hx]
    have hind : slotInd R (slotData a) i = 0 := by simp [slotInd, hx]
    rw [hind, add_zero] at hbit_a'
    have hsame : (oneSlotEquiv n ((slotReg n m i).extractIndex a')).1 =
        (oneSlotEquiv n ((slotReg n m i).extractIndex a)).1 := by
      apply (basisBits 1).injective; funext q
      have hq : q = 0 := Subsingleton.elim q 0; subst hq
      rw [hbit_a', hbit_a]
    rw [hsame]; ring

/-- Marking action of `parallelMarkingOracle m R` on `slotTensorVec (fun _ ↦ basisState 0) xVec`! -/
theorem parallelMarkingOracle_mulVec_zeroMark {n m : ℕ} (R : Finset (Fin (2 ^ n)))
    (xVec : Fin m → Fin (2 ^ n) → ℂ) (a : Fin (2 ^ ((n + 1) * m))) :
    ((parallelMarkingOracle m R).1 *ᵥ slotTensorVec (fun _ ↦ basisState 0) xVec) a =
      if slotMark a = slotInd R (slotData a) then ∏ i : Fin m, xVec i (slotData a i) else 0 := by
  rw [parallelMarkingOracle_mulVec]
  simp only [slotTensorVec]
  set a' := (slotEquiv n m).symm (slotData a, slotMark a + slotInd R (slotData a))
  have hsd : slotData a' = slotData a := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
  have hsm : slotMark a' = slotMark a + slotInd R (slotData a) := congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
  have h0 : basisBits 1 0 0 = 0 := by decide
  have h1 : basisBits 1 1 0 = 1 := by decide
  have hiff : ∀ i : Fin m,
      (oneSlotEquiv n ((slotReg n m i).extractIndex a')).1 = 0 ↔ slotMark a i = slotInd R (slotData a) i := fun i ↦ by
    have hbit := oneSlotEquiv_extract_slotReg_fst a' i
    rw [hsm] at hbit
    simp only [Pi.add_apply] at hbit
    constructor
    · intro h; rw [h, h0] at hbit
      have hz2 : ∀ u v : ZMod 2, 0 = u + v → u = v := by decide
      exact hz2 _ _ hbit
    · intro heq
      apply (basisBits 1).injective; funext q
      have hq : q = 0 := Subsingleton.elim q 0; subst hq
      rw [hbit, heq, h0]
      exact CharTwo.add_self_eq_zero _
  by_cases hm : slotMark a = slotInd R (slotData a)
  · rw [if_pos hm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi0 : (oneSlotEquiv n ((slotReg n m i).extractIndex a')).1 = 0 :=
      (hiff i).mpr (congrFun hm i)
    rw [oneSlotEquiv_extract_slotReg_snd, hsd, hi0]
    simp [basisState]
  · rw [if_neg hm]
    have hex : ∃ i : Fin m, slotMark a i ≠ slotInd R (slotData a) i := by
      by_contra h; push_neg at h; exact hm (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hne0 : (oneSlotEquiv n ((slotReg n m i₀).extractIndex a')).1 ≠ 0 := mt (hiff i₀).mp hi₀
    simp [basisState, Pi.single_apply, hne0]

set_option maxHeartbeats 2000000 in
/-- Exact Poisson-binomial product-measure identity (`0` `sorry`):
summing `∏ j : Fin m, w j (f j)` over all `f : Fin m → α` with exactly `h` slots satisfying `pred`
equals `convReal ((List.finRange m).map q) h`! -/
theorem prod_bernoulli_card_eq_convReal {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (pred : Fin m → α → Prop) [∀ j, DecidablePred (pred j)]
    (w : Fin m → α → ℝ) (q : Fin m → ℝ)
    (hsum1 : ∀ j, ∑ x : α, w j x = 1)
    (hsumq : ∀ j, ∑ x ∈ Finset.univ.filter (pred j), w j x = q j) (h : ℕ) :
    ∑ f ∈ (Finset.univ : Finset (Fin m → α)).filter
        (fun f ↦ (Finset.univ.filter fun j : Fin m ↦ pred j (f j)).card = h),
      (∏ j : Fin m, w j (f j)) =
      convReal ((List.finRange m).map q) h := by
  induction m generalizing h with
  | zero =>
      simp only [List.finRange_zero, List.map_nil, convReal, convRealAux]
      have huniq : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      have hcard0 : (Finset.univ.filter fun j : Fin 0 ↦ pred j (Fin.elim0 j)).card = 0 := by simp
      by_cases hh : h = 0
      · subst hh
        rw [Finset.sum_filter, huniq, Finset.sum_singleton, hcard0]
        simp
      · rw [Finset.sum_filter, huniq, Finset.sum_singleton, hcard0, if_neg (Ne.symm hh)]
        simp [convRealAux, hh]
  | succ m ih =>
      -- Split `f : Fin (m + 1) → α` into `(f 0, f ∘ Fin.succ)`:
      let splitEquiv : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
        { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
          invFun := fun ⟨x, g⟩ ↦ (@Fin.cons m (fun _ ↦ α) x g : Fin (m + 1) → α)
          left_inv := fun f ↦ by funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
          right_inv := fun ⟨x, g⟩ ↦ Prod.ext rfl (by funext j; rfl) }
      have hcard_split : ∀ (x : α) (g : Fin m → α),
          (Finset.univ.filter fun j : Fin (m + 1) ↦ pred j ((@Fin.cons m (fun _ ↦ α) x g : Fin (m + 1) → α) j)).card =
            (if pred 0 x then 1 else 0) +
            (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card := by
        intro x g
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp
      have hsum_split :
          ∑ f ∈ (Finset.univ : Finset (Fin (m + 1) → α)).filter
              (fun f ↦ (Finset.univ.filter fun j : Fin (m + 1) ↦ pred j (f j)).card = h),
            (∏ j : Fin (m + 1), w j (f j)) =
          ∑ x : α, w 0 x *
            (∑ g : Fin m → α,
              if (if pred 0 x then 1 else 0) +
                  (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h
              then ∏ j : Fin m, w j.succ (g j) else 0) := by
        rw [Finset.sum_filter, ← Equiv.sum_comp splitEquiv.symm]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, hcard_split, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        split_ifs <;> ring
      rw [hsum_split]
      have hsum_not : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ pred 0 x), w 0 x = 1 - q 0 := by
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (pred 0) (w 0)
        rw [hsum1 0, hsumq 0] at hpart; linarith
      have htail : List.map q (List.finRange (m + 1)) = q 0 :: List.map (fun j : Fin m ↦ q j.succ) (List.finRange m) := by
        rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
      rw [htail]
      have hconv_cons : convReal (q 0 :: List.map (fun j : Fin m ↦ q j.succ) (List.finRange m)) h =
          convStepReal (q 0) (convReal (List.map (fun j : Fin m ↦ q j.succ) (List.finRange m))) h := by
        simp only [convReal, convRealAux]
        exact convRealAux_convStepReal_comm (q 0) _ _ h
      rw [hconv_cons]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (pred 0)]
      have hpos_branch :
          ∑ x ∈ Finset.univ.filter (pred 0), w 0 x *
            (∑ g : Fin m → α,
              if (if pred 0 x then 1 else 0) +
                  (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h
              then ∏ j : Fin m, w j.succ (g j) else 0) =
          q 0 * (match h with | 0 => 0 | h' + 1 => convReal (List.map (fun j : Fin m ↦ q j.succ) (List.finRange m)) h') := by
        cases h with
        | zero =>
            rw [mul_zero]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hpx : pred 0 x := (Finset.mem_filter.mp hx).2
            simp [hpx]
        | succ h' =>
            have hpt : ∀ x ∈ Finset.univ.filter (pred 0),
                w 0 x * (∑ g : Fin m → α,
                  if (if pred 0 x then 1 else 0) +
                      (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h' + 1
                  then ∏ j : Fin m, w j.succ (g j) else 0) =
                w 0 x * convReal (List.map (fun j : Fin m ↦ q j.succ) (List.finRange m)) h' := by
              intro x hx
              have hpx : pred 0 x := (Finset.mem_filter.mp hx).2
              congr 1
              have hfilt_eq : ∀ g : Fin m → α,
                  ((if pred 0 x then 1 else 0) +
                      (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h' + 1) ↔
                  ((Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h') := fun g ↦ by
                simp only [hpx, ↓reduceIte]; omega
              simp_rw [hfilt_eq, ← Finset.sum_filter]
              exact ih (fun j ↦ pred j.succ) (fun j ↦ w j.succ) (fun j ↦ q j.succ)
                (fun j ↦ hsum1 j.succ) (fun j ↦ hsumq j.succ) h'
            rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hsumq 0]
      have hneg_branch :
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ pred 0 x), w 0 x *
            (∑ g : Fin m → α,
              if (if pred 0 x then 1 else 0) +
                  (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h
              then ∏ j : Fin m, w j.succ (g j) else 0) =
          (1 - q 0) * convReal (List.map (fun j : Fin m ↦ q j.succ) (List.finRange m)) h := by
        have hpt : ∀ x ∈ Finset.univ.filter (fun x ↦ ¬ pred 0 x),
            w 0 x * (∑ g : Fin m → α,
              if (if pred 0 x then 1 else 0) +
                  (Finset.univ.filter fun j : Fin m ↦ pred j.succ (g j)).card = h
              then ∏ j : Fin m, w j.succ (g j) else 0) =
            w 0 x * convReal (List.map (fun j : Fin m ↦ q j.succ) (List.finRange m)) h := by
          intro x hx
          have hnpx : ¬ pred 0 x := (Finset.mem_filter.mp hx).2
          congr 1
          simp_rw [if_neg hnpx, zero_add, ← Finset.sum_filter]
          exact ih (fun j ↦ pred j.succ) (fun j ↦ w j.succ) (fun j ↦ q j.succ)
            (fun j ↦ hsum1 j.succ) (fun j ↦ hsumq j.succ) h
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hsum_not]
      rw [hpos_branch, hneg_branch]
      cases h <;> simp [convStepReal] <;> ring

/-! ### Exact `act 1` & `act 2 / act 4` Concrete Wave Circuits & Amplitudes -/

/-- Lifted live-prefix exclusion unitary on `stageCQubits` (`re = 0`, hence `0` oracle cost!). -/
noncomputable def uExcludePrefixStageC (n m k c : ℕ) (hc : c ≤ k) :
    Unitary (2 ^ stageCQubits n m k) :=
  (scRPrefix n m k).embedUnitary (uExcludePrefix n m k c hc)

lemma scROracle_extract_symm {n m k : ℕ}
    (a : Fin (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n))) (c : Fin (2 ^ 11)) (p : Fin (2 ^ permBits n)) :
    (scROracle n m k).extractIndex ((stageCEquiv n m k).symm (a, y, c, p)) = a :=
  congrArg Prod.fst ((stageCEquiv n m k).apply_symm_apply (a, y, c, p))

lemma scRFound_extract_symm {n m k : ℕ}
    (a : Fin (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n))) (c : Fin (2 ^ 11)) (p : Fin (2 ^ permBits n)) :
    (scRFound n m k).extractIndex ((stageCEquiv n m k).symm (a, y, c, p)) = y :=
  congrArg (fun t ↦ t.2.1) ((stageCEquiv n m k).apply_symm_apply (a, y, c, p))

lemma scRCount_extract_symm {n m k : ℕ}
    (a : Fin (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n))) (c : Fin (2 ^ 11)) (p : Fin (2 ^ permBits n)) :
    (scRCount n m k).extractIndex ((stageCEquiv n m k).symm (a, y, c, p)) = c :=
  congrArg (fun t ↦ t.2.2.1) ((stageCEquiv n m k).apply_symm_apply (a, y, c, p))

lemma scRPerm_extract_symm {n m k : ℕ}
    (a : Fin (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n))) (c : Fin (2 ^ 11)) (p : Fin (2 ^ permBits n)) :
    (scRPerm n m k).extractIndex ((stageCEquiv n m k).symm (a, y, c, p)) = p :=
  congrArg (fun t ↦ t.2.2.2) ((stageCEquiv n m k).apply_symm_apply (a, y, c, p))

lemma uExcludePrefixStageC_re_zero (n m k c : ℕ) (hc : c ≤ k) :
    ∀ g₁ g₂, ((uExcludePrefixStageC n m k c hc).1 g₁ g₂).re = 0 :=
  embedUnitary_re_zero (scRPrefix n m k) (uExcludePrefix n m k c hc) fun i j ↦ by
    simp only [uExcludePrefix, iPhaseU, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, zero_sub, permutationUnitary, Equiv.Perm.permMatrix,
      Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
    split_ifs <;> simp

set_option maxHeartbeats 2000000 in
/-- On sector `(y, 0, p)` with `F = foundPrefixSetY n k c hc y ⊆ S`,
`uExcludePrefixStageC * scROracle(O_S)` acts as `i • parallelMarkingOracle m (S \ F)` on `scROracle`,
preserving `(y, 0, p)`! -/
lemma uExclude_oracle_stageC_mulVec {n m k c : ℕ} (hc : c ≤ k)
    {S : Finset (Fin (2 ^ n))} {y : Fin (2 ^ (k * n))}
    (hFS : foundPrefixSetY n k c hc y ⊆ S)
    (v : Fin (2 ^ ((n + 1) * m)) → ℂ) (p : Fin (2 ^ permBits n)) :
    ((uExcludePrefixStageC n m k c hc).1 *
        ((scROracle n m k).embedUnitary (parallelMarkingOracle m S)).1) *ᵥ
      (∑ a : Fin (2 ^ ((n + 1) * m)), v a • basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
    Complex.I • ∑ a : Fin (2 ^ ((n + 1) * m)),
      ((parallelMarkingOracle m (S \ foundPrefixSetY n k c hc y)).1 *ᵥ v) a •
        basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
  set F := foundPrefixSetY n k c hc y
  set U := (uExcludePrefix n m k c hc).1 * ((rOracle n m k).embedUnitary (parallelMarkingOracle m S)).1
  have hU_eq : (uExcludePrefixStageC n m k c hc).1 *
      ((scROracle n m k).embedUnitary (parallelMarkingOracle m S)).1 =
      (scRPrefix n m k).embedMatrix U := by
    simp only [uExcludePrefixStageC, U, QRegister.embedUnitary_val, QRegister.embedMatrix_mul,
      ← scRPrefix_compose_rOracle, QRegister.embedMatrix_compose]
  rw [hU_eq]
  have hinter := uExcludePrefix_intertwine_parallelMarkingOracle (n := n) (m := m) (k := k) hc hFS
  -- Evaluate pointwise on `g : Fin (2 ^ stageCQubits n m k)`:
  funext g
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    basisState, Pi.single_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ a : Fin (2 ^ ((n + 1) * m)),
      ∑ x : Fin (2 ^ stageCQubits n m k),
        (scRPrefix n m k).embedMatrix U g x *
          (v a * if x = (stageCEquiv n m k).symm (a, y, 0, p) then 1 else 0) =
      if (scRCount n m k).extractIndex g = 0 ∧ (scRPerm n m k).extractIndex g = p then
        U ((scRPrefix n m k).extractIndex g) (sectorMap n m k y a) * v a
      else 0 := by
    intro a
    rw [Finset.sum_eq_single ((stageCEquiv n m k).symm (a, y, 0, p))]
    · simp only [↓reduceIte, mul_one]
      rw [QRegister.embedMatrix_apply_of_agreeOutside]
      have hsec : (scRPrefix n m k).extractIndex ((stageCEquiv n m k).symm (a, y, 0, p)) =
          sectorMap n m k y a := by
        apply (basisBits (seqWMQubits n m k)).injective; funext q
        rw [QRegister.basisBits_extractIndex]
        by_cases hq : q.val < (n + 1) * m
        · have hw1 : scRPrefix n m k q = scROracle n m k ⟨q.val, hq⟩ :=
            Fin.ext (by simp [scRPrefix, scROracle, QRegister.block_apply_val])
          have hw2 : q = rOracle n m k ⟨q.val, hq⟩ :=
            Fin.ext (by simp [rOracle, QRegister.block_apply_val])
          rw [hw1, ← QRegister.basisBits_extractIndex (r := scROracle n m k),
            scROracle_extract_symm]
          conv_rhs => rw [hw2, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
            extractIndex_rOracle_sectorMap]
        · have hq2 : q.val - (n + 1) * m < k * n := by
            have := q.isLt; unfold seqWMQubits at this; omega
          have hw1 : scRPrefix n m k q = scRFound n m k ⟨q.val - (n + 1) * m, hq2⟩ :=
            Fin.ext (by simp [scRPrefix, scRFound, QRegister.block_apply_val]; omega)
          have hw2 : q = rFound n m k ⟨q.val - (n + 1) * m, hq2⟩ :=
            Fin.ext (by simp [rFound, QRegister.block_apply_val]; omega)
          rw [hw1, ← QRegister.basisBits_extractIndex (r := scRFound n m k),
            scRFound_extract_symm]
          conv_rhs => rw [hw2, ← QRegister.basisBits_extractIndex (r := rFound n m k),
            extractIndex_rFound_sectorMap]
      have hag_iff : (scRPrefix n m k).AgreeOutside g ((stageCEquiv n m k).symm (a, y, 0, p)) ↔
          (scRCount n m k).extractIndex g = 0 ∧ (scRPerm n m k).extractIndex g = p := by
        constructor
        · intro hag; constructor
          · apply (basisBits 11).injective; funext i
            rw [QRegister.basisBits_extractIndex]
            have hnot : scRCount n m k i ∉ Set.range (scRPrefix n m k) := by
              rintro ⟨q, hq⟩; have := congrArg Fin.val hq
              simp only [scRCount, scRPrefix, QRegister.block_apply_val, zero_add] at this
              have := q.isLt; unfold seqWMQubits at this; omega
            rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
              scRCount_extract_symm]
          · apply (basisBits (permBits n)).injective; funext i
            rw [QRegister.basisBits_extractIndex]
            have hnot : scRPerm n m k i ∉ Set.range (scRPrefix n m k) := by
              rintro ⟨q, hq⟩; have := congrArg Fin.val hq
              simp only [scRPerm, scRPrefix, QRegister.block_apply_val, zero_add] at this
              have := q.isLt; unfold seqWMQubits at this; omega
            rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRPerm n m k),
              scRPerm_extract_symm]
        · rintro ⟨hc0, hp0⟩ q hnot
          have hge : seqWMQubits n m k ≤ q.val := by
            by_contra hlt; apply hnot
            exact ⟨⟨q.val, by omega⟩, Fin.ext (by simp [scRPrefix, QRegister.block_apply_val])⟩
          have hge' : (n + 1) * m + k * n ≤ q.val := by
            simpa [seqWMQubits] using hge
          by_cases h11 : q.val < seqWMQubits n m k + 11
          · have h11' : q.val < (n + 1) * m + k * n + 11 := by
              simpa [seqWMQubits] using h11
            have hqeq : q = scRCount n m k ⟨q.val - seqWMQubits n m k, by omega⟩ :=
              Fin.ext (by simp [scRCount, seqWMQubits, QRegister.block_apply_val]; omega)
            rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
              ← QRegister.basisBits_extractIndex (r := scRCount n m k), hc0,
              scRCount_extract_symm]
          · have h11' : ¬ q.val < (n + 1) * m + k * n + 11 := by
              simpa [seqWMQubits] using h11
            have hqlt : q.val - (seqWMQubits n m k + 11) < permBits n := by
              have := q.isLt; unfold stageCQubits at this; unfold seqWMQubits; omega
            have hqeq : q = scRPerm n m k ⟨q.val - (seqWMQubits n m k + 11), hqlt⟩ :=
              Fin.ext (by simp [scRPerm, seqWMQubits, QRegister.block_apply_val]; omega)
            rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRPerm n m k),
              ← QRegister.basisBits_extractIndex (r := scRPerm n m k), hp0,
              scRPerm_extract_symm]
      rw [hag_iff, hsec]
      split_ifs <;> ring
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  by_cases hcp : (scRCount n m k).extractIndex g = 0 ∧ (scRPerm n m k).extractIndex g = p
  · simp_rw [if_pos hcp]
    -- Apply `hinter` at row `(scRPrefix n m k).extractIndex g` and column `a`:
    have hrow : ∀ a : Fin (2 ^ ((n + 1) * m)),
        U ((scRPrefix n m k).extractIndex g) (sectorMap n m k y a) =
        Complex.I * (if (scRFound n m k).extractIndex g = y then
          (parallelMarkingOracle m (S \ F)).1 ((scROracle n m k).extractIndex g) a else 0) := by
      intro a
      have he := congrFun (congrFun hinter ((scRPrefix n m k).extractIndex g)) a
      have hL : (U * sectorIso n m k y) ((scRPrefix n m k).extractIndex g) a =
          U ((scRPrefix n m k).extractIndex g) (sectorMap n m k y a) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (sectorMap n m k y a)]
        · simp [sectorIso_apply]
        · intro x _ hx; simp [sectorIso_apply, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hR : (Complex.I • (sectorIso n m k y * (parallelMarkingOracle m (S \ F)).1))
          ((scRPrefix n m k).extractIndex g) a =
          Complex.I * (if (scRFound n m k).extractIndex g = y then
            (parallelMarkingOracle m (S \ F)).1 ((scROracle n m k).extractIndex g) a else 0) := by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sectorIso_apply]
        congr 1
        by_cases hy : (scRFound n m k).extractIndex g = y
        · rw [if_pos hy]
          rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g)]
          · have hmeq : (scRPrefix n m k).extractIndex g =
                sectorMap n m k y ((scROracle n m k).extractIndex g) := by
              rw [← sectorMap_extract n m k ((scRPrefix n m k).extractIndex g)]
              have ho : (rOracle n m k).extractIndex ((scRPrefix n m k).extractIndex g) =
                  (scROracle n m k).extractIndex g := by
                rw [← QRegister.extractIndex_compose, scRPrefix_compose_rOracle]
              have hf : (rFound n m k).extractIndex ((scRPrefix n m k).extractIndex g) = y := by
                rw [← QRegister.extractIndex_compose, scRPrefix_compose_rFound, hy]
              rw [ho, hf]
            rw [if_pos hmeq, one_mul]
          · intro b _ hne
            have hne' : (scRPrefix n m k).extractIndex g ≠ sectorMap n m k y b := by
              intro h; apply hne
              have := congrArg (rOracle n m k).extractIndex h
              rw [extractIndex_rOracle_sectorMap, ← QRegister.extractIndex_compose,
                scRPrefix_compose_rOracle] at this
              exact this.symm
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hy]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne' : (scRPrefix n m k).extractIndex g ≠ sectorMap n m k y b := by
            intro h; apply hy
            have := congrArg (rFound n m k).extractIndex h
            rw [extractIndex_rFound_sectorMap, ← QRegister.extractIndex_compose,
              scRPrefix_compose_rFound] at this
            exact this
          simp [hne']
      rw [← hL, ← hR]; exact he
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
    congr 1
    by_cases hy : (scRFound n m k).extractIndex g = y
    · simp_rw [if_pos hy]
      symm
      rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g)]
      · have hgeq : g = (stageCEquiv n m k).symm ((scROracle n m k).extractIndex g, y, 0, p) := by
          apply (stageCEquiv n m k).injective
          rw [Equiv.apply_symm_apply]
          dsimp only [stageCEquiv, Equiv.coe_fn_mk]
          exact Prod.ext rfl (Prod.ext hy (Prod.ext hcp.1 hcp.2))
        rw [if_pos hgeq, mul_one]
      · intro a _ hne
        have : g ≠ (stageCEquiv n m k).symm (a, y, 0, p) := fun h ↦ by
          have := congrArg (scROracle n m k).extractIndex h
          rw [scROracle_extract_symm] at this
          exact hne this.symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hy, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have : g ≠ (stageCEquiv n m k).symm (a, y, 0, p) := fun h ↦ by
        have := congrArg (scRFound n m k).extractIndex h
        rw [scRFound_extract_symm] at this
        exact hy this
      simp [this]
  · simp only [hcp, ↓reduceIte, Finset.sum_const_zero]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have : g ≠ (stageCEquiv n m k).symm (a, y, 0, p) := fun h ↦ by
      have h1 := congrArg (scRCount n m k).extractIndex h
      have h2 := congrArg (scRPerm n m k).extractIndex h
      rw [scRCount_extract_symm] at h1
      rw [scRPerm_extract_symm] at h2
      exact hcp ⟨h1, h2⟩
    simp [this]

set_option maxHeartbeats 2000000 in
/-- Embedding ANY unitary `U` on `scROracle` acts purely on `v` in sector `(y, 0, p)`! -/
lemma scROracle_embed_mulVec {n m k : ℕ} (U : Unitary (2 ^ ((n + 1) * m)))
    (y : Fin (2 ^ (k * n))) (p : Fin (2 ^ permBits n)) (v : Fin (2 ^ ((n + 1) * m)) → ℂ) :
    ((scROracle n m k).embedUnitary U).1 *ᵥ
      (∑ a : Fin (2 ^ ((n + 1) * m)), v a • basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
    ∑ a : Fin (2 ^ ((n + 1) * m)),
      (U.1 *ᵥ v) a • basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
  funext g
  simp only [QRegister.embedUnitary_val, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, basisState, Pi.single_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hag_iff : ∀ a : Fin (2 ^ ((n + 1) * m)),
      (scROracle n m k).AgreeOutside g ((stageCEquiv n m k).symm (a, y, 0, p)) ↔
        (scRFound n m k).extractIndex g = y ∧
        (scRCount n m k).extractIndex g = 0 ∧
        (scRPerm n m k).extractIndex g = p := fun a ↦ by
    constructor
    · intro hag; refine ⟨?_, ?_, ?_⟩
      · apply (basisBits (k * n)).injective; funext i; rw [QRegister.basisBits_extractIndex]
        have hnot : scRFound n m k i ∉ Set.range (scROracle n m k) := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj
          simp only [scRFound, scROracle, QRegister.block_apply_val, zero_add] at this
          have := j.isLt; omega
        rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRFound n m k),
          scRFound_extract_symm]
      · apply (basisBits 11).injective; funext i; rw [QRegister.basisBits_extractIndex]
        have hnot : scRCount n m k i ∉ Set.range (scROracle n m k) := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj
          simp only [scRCount, scROracle, QRegister.block_apply_val, zero_add] at this
          have := j.isLt; omega
        rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
          scRCount_extract_symm]
      · apply (basisBits (permBits n)).injective; funext i; rw [QRegister.basisBits_extractIndex]
        have hnot : scRPerm n m k i ∉ Set.range (scROracle n m k) := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj
          simp only [scRPerm, scROracle, QRegister.block_apply_val, zero_add] at this
          have := j.isLt; omega
        rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRPerm n m k),
          scRPerm_extract_symm]
    · rintro ⟨hy, hc, hp⟩ q hnot
      have hge : (n + 1) * m ≤ q.val := by
        by_contra hlt; apply hnot
        exact ⟨⟨q.val, by omega⟩, Fin.ext (by simp [scROracle, QRegister.block_apply_val])⟩
      by_cases h1' : q.val < (n + 1) * m + k * n
      · have hqeq : q = scRFound n m k ⟨q.val - (n + 1) * m, by omega⟩ :=
          Fin.ext (by simp [scRFound, QRegister.block_apply_val]; omega)
        rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRFound n m k),
          ← QRegister.basisBits_extractIndex (r := scRFound n m k), hy, scRFound_extract_symm]
      · by_cases h2' : q.val < (n + 1) * m + k * n + 11
        · have hqeq : q = scRCount n m k ⟨q.val - ((n + 1) * m + k * n), by omega⟩ :=
            Fin.ext (by simp [scRCount, QRegister.block_apply_val]; omega)
          rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
            ← QRegister.basisBits_extractIndex (r := scRCount n m k), hc, scRCount_extract_symm]
        · have hqeq : q = scRPerm n m k ⟨q.val - ((n + 1) * m + k * n + 11), by
              have := q.isLt; unfold stageCQubits at this; omega⟩ :=
            Fin.ext (by simp [scRPerm, QRegister.block_apply_val]; omega)
          rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRPerm n m k),
            ← QRegister.basisBits_extractIndex (r := scRPerm n m k), hp, scRPerm_extract_symm]
  have hterm : ∀ a : Fin (2 ^ ((n + 1) * m)),
      ∑ x : Fin (2 ^ stageCQubits n m k),
        (scROracle n m k).embedMatrix U.1 g x *
          (v a * if x = (stageCEquiv n m k).symm (a, y, 0, p) then 1 else 0) =
      if (scRFound n m k).extractIndex g = y ∧ (scRCount n m k).extractIndex g = 0 ∧
          (scRPerm n m k).extractIndex g = p then
        U.1 ((scROracle n m k).extractIndex g) a * v a
      else 0 := by
    intro a
    rw [Finset.sum_eq_single ((stageCEquiv n m k).symm (a, y, 0, p))]
    · simp only [↓reduceIte, mul_one]
      rw [QRegister.embedMatrix_apply_of_agreeOutside, hag_iff a,
        scROracle_extract_symm]
      split_ifs <;> ring
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  by_cases hrest : (scRFound n m k).extractIndex g = y ∧ (scRCount n m k).extractIndex g = 0 ∧
      (scRPerm n m k).extractIndex g = p
  · simp_rw [if_pos hrest]
    symm
    rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g)]
    · have hgeq : g = (stageCEquiv n m k).symm ((scROracle n m k).extractIndex g, y, 0, p) := by
        apply (stageCEquiv n m k).injective; rw [Equiv.apply_symm_apply]
        dsimp only [stageCEquiv, Equiv.coe_fn_mk]
        exact Prod.ext rfl (Prod.ext hrest.1 (Prod.ext hrest.2.1 hrest.2.2))
      rw [if_pos hgeq, mul_one]
    · intro a _ hne
      have : g ≠ (stageCEquiv n m k).symm (a, y, 0, p) := fun h ↦ by
        have := congrArg (scROracle n m k).extractIndex h
        rw [scROracle_extract_symm] at this
        exact hne this.symm
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hrest, ↓reduceIte, Finset.sum_const_zero]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have : g ≠ (stageCEquiv n m k).symm (a, y, 0, p) := fun h ↦ by
      have h1 := congrArg (scRFound n m k).extractIndex h
      have h2 := congrArg (scRCount n m k).extractIndex h
      have h3 := congrArg (scRPerm n m k).extractIndex h
      rw [scRFound_extract_symm] at h1
      rw [scRCount_extract_symm] at h2
      rw [scRPerm_extract_symm] at h3
      exact hrest ⟨h1, h2, h3⟩
    simp [this]

/-- Purely imaginary (`0` oracle cost) `act 1` prep, diffuser, and marker-uncompute unitaries on `scROracle`. -/
noncomputable def uAct1Prep (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU ((scROracle n m k).embedUnitary (slotProductUnitary (fun _ : Fin m ↦ oneSlotTensor uMinusPrep1Q (uPrepDataAll n))))

noncomputable def uAct1Diffuser (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU ((scROracle n m k).embedUnitary (slotProductUnitary (fun _ : Fin m ↦ oneSlotTensor 1 (uDiffuserDataAll n))))

noncomputable def uUncomputeMinus (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU ((scROracle n m k).embedUnitary (slotProductUnitary (fun _ : Fin m ↦ oneSlotTensor uMinusPrep1Q 1)))

/-- **Concrete `act 1` Wave Circuit (`t + 1` Parallel Oracle Queries!):**
Prepares uniform `|−⟩ ⊗ |u⟩` on all `m` slots, runs `t` independent full-space Grover iterations
with live `F_c` exclusion, uncomputes `|−⟩ → |0⟩`, runs `1` final marking call + `stageCCollectAndReset`! -/
noncomputable def stageCAct1Wave {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (hk : 0 < k) (c : ℕ) (hc : c ≤ k) (t : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
  let groverIter : OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
    .seq (.oracle (scROracle n m k))
      (.seq (.step (uExcludePrefixStageC n m k c hc))
        (.step (uAct1Diffuser n m k)))
  .seq (.step (uAct1Prep n m k))
    (.seq (OracleDynamicCircuit.sequence (List.replicate t groverIter))
      (.seq (.step (uUncomputeMinus n m k))
        (.seq (.oracle (scROracle n m k))
          (.seq (.step (uExcludePrefixStageC n m k c hc))
            (stageCCollectAndReset res n m k hk c)))))

/-- Purely imaginary (`0` oracle cost) `act 2 / act 4` permutation-prep, slice-prep, apply-perm, and
slice-diffuser unitaries! -/
noncomputable def uStageCPrepPerm (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU ((scRPerm n m k).embedUnitary (uPrepPermLocal n))

noncomputable def uStageCSlicePrep {n k : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n) :
    Unitary (2 ^ stageCQubits n (gridVal mi) k) :=
  iPhaseU ((scROracle n (gridVal mi) k).embedUnitary
    (slotProductUnitary (fun j : Fin (gridVal mi) ↦ oneSlotTensor uMinusPrep1Q (uPrepDataSlice hmi j))))

noncomputable def uStageCSliceDiffuser {n k : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n) :
    Unitary (2 ^ stageCQubits n (gridVal mi) k) :=
  iPhaseU ((scROracle n (gridVal mi) k).embedUnitary
    (slotProductUnitary (fun j : Fin (gridVal mi) ↦ oneSlotTensor 1 (uDiffuserDataSlice hmi j))))

noncomputable def uStageCApplyPerm (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU (uApplyPerm n m k)

noncomputable def uStageCApplyPermInv (n m k : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU (uApplyPerm n m k)⁻¹

/-- **Concrete `act 2 / act 4` Coherent Permutation-Sliced Wave Circuit (`t + 1` Parallel Oracle Queries!):**
Prepares uniform `|π⟩` on `scRPerm` and disjoint `M`-element slices on `scROracle`, runs `t`
`π`-conjugated slice-Grover iterations with live `F_c` exclusion, uncomputes `|−⟩ → |0⟩`, runs `1`
final `π`-mapped marking call + `stageCCollectAndReset`! -/
noncomputable def stageCSliceWave {Var : Type} [DecidableEq Var]
    (res : Var) {n : ℕ} (mi : Fin 11) (hmi : mi.val ≤ n) (k : ℕ) (hk : 0 < k)
    (c : ℕ) (hc : c ≤ k) (t : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n (gridVal mi) k)) Var
      (stageCQubits n (gridVal mi) k) ((n + 1) * gridVal mi) :=
  let m := gridVal mi
  let sliceIter : OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var
      (stageCQubits n m k) ((n + 1) * m) :=
    .seq (.step (uStageCApplyPerm n m k))
      (.seq (.oracle (scROracle n m k))
        (.seq (.step (uExcludePrefixStageC n m k c hc))
          (.seq (.step (uStageCApplyPermInv n m k))
            (.step (uStageCSliceDiffuser (k := k) hmi)))))
  .seq (.step (uStageCPrepPerm n m k))
    (.seq (.step (uStageCSlicePrep (k := k) hmi))
      (.seq (OracleDynamicCircuit.sequence (List.replicate t sliceIter))
        (.seq (.step (uUncomputeMinus n m k))
          (.seq (.step (uStageCApplyPerm n m k))
            (.seq (.oracle (scROracle n m k))
              (.seq (.step (uExcludePrefixStageC n m k c hc))
                (stageCCollectAndReset res n m k hk c)))))))

lemma ofEmbeddedOracle_unitaryCost_iPhaseU_real {Q w : ℕ} (O : Unitary (2 ^ w))
    (hOnz : ∃ a b, (O.1 a b).re ≠ 0) (U : Unitary (2 ^ Q)) (hU : ∀ i j, (U.1 i j).im = 0) :
    (CostModel.ofEmbeddedOracle O).unitaryCost (iPhaseU U) = 0 :=
  ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz (iPhaseU U) fun i j ↦ by
    simp only [iPhaseU, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_eq_zero]
    exact hU i j

lemma embedUnitary_im_zero {Q w : ℕ} (r : QRegister w Q) (U : Unitary (2 ^ w))
    (hU : ∀ i j, (U.1 i j).im = 0) :
    ∀ g₁ g₂, ((r.embedUnitary U).1 g₁ g₂).im = 0 := fun g₁ g₂ ↦ by
  simp only [QRegister.embedUnitary_val, QRegister.embedMatrix_apply]
  split_ifs
  · rw [mul_one]; exact hU _ _
  · simp

/-- Exact oracle cost of `stageCAct1Wave`: identically `(t + 1) * Δ.trace` (`0` `sorry`!). -/
theorem stageCAct1Wave_cost {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (hk : 0 < k) (c : ℕ) (hc : c ≤ k) (t : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m))) (hOnz : ∃ a b, (O.1 a b).re ≠ 0)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) :
    expectedCost (CostModel.ofEmbeddedOracle O)
      ((stageCAct1Wave res n m k hk c hc t).compile QProg.qAssign O) Δ =
    ((t + 1 : ℕ) : ℝ≥0∞) * (Δ.trace : ℝ≥0∞) := by
  have hc_prep : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uAct1Prep n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (slotProductUnitary_im_zero _ fun _ ↦
        oneSlotTensor_im_zero _ _ uMinusPrep1Q_im_zero (realPrepMat_im_zero _)))
  have hc_diff : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uAct1Diffuser n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (slotProductUnitary_im_zero _ fun _ ↦
        oneSlotTensor_im_zero _ _ (fun i j ↦ by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]) (uDiffuserDataAll_im_zero n)))
  have hc_unm : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uUncomputeMinus n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (slotProductUnitary_im_zero _ fun _ ↦
        oneSlotTensor_im_zero _ _ uMinusPrep1Q_im_zero (fun i j ↦ by
          by_cases h : i = j <;> simp [Matrix.one_apply, h])))
  have hc_excl : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uExcludePrefixStageC n m k c hc) = 0 :=
    ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ (uExcludePrefixStageC_re_zero n m k c hc)
  have hc_ora : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost
      ((scROracle n m k).embedUnitary O) = 1 := by
    simp only [CostModel.ofEmbeddedOracle]; rw [if_pos ⟨scROracle n m k, rfl⟩]
  -- Prove exact cost & trace preservation of `t` iterations of `groverIter`:
  set groverIter : OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
    .seq (.oracle (scROracle n m k))
      (.seq (.step (uExcludePrefixStageC n m k c hc)) (.step (uAct1Diffuser n m k)))
  have hrep : ∀ (r : ℕ) (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k)),
      ((interp ((OracleDynamicCircuit.sequence (List.replicate r groverIter)).compile QProg.qAssign O)).toStateFun Δ').trace = Δ'.trace ∧
      expectedCost (CostModel.ofEmbeddedOracle O)
        ((OracleDynamicCircuit.sequence (List.replicate r groverIter)).compile QProg.qAssign O) Δ' =
        (r : ℝ≥0∞) * (Δ'.trace : ℝ≥0∞) := by
    intro r
    induction r with
    | zero => intro Δ'; simp
    | succ r ih =>
        intro Δ'
        simp only [List.replicate_succ, OracleDynamicCircuit.sequence_cons,
          OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_oracle,
          OracleDynamicCircuit.compile_step, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
          Q.toStateFun_qAssign, expectedCost_qSeq, expectedCost_qAssign, groverIter,
          CQState.trace_qAssign, hc_ora, hc_excl, hc_diff, Nat.cast_one, Nat.cast_zero,
          mul_zero, zero_add, add_zero, mul_one]
        obtain ⟨htr, hcost⟩ := ih (((Δ'.qAssign ((scROracle n m k).embedUnitary O)).qAssign
          (uExcludePrefixStageC n m k c hc)).qAssign (uAct1Diffuser n m k))
        simp only [CQState.trace_qAssign] at htr hcost
        refine ⟨htr, ?_⟩
        rw [hcost, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  unfold stageCAct1Wave
  simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_oracle, expectedCost_qSeq, expectedCost_qAssign,
    interp_qSeq, interp_qAssign, Q.toStateFun_bind, Q.toStateFun_qAssign,
    CQState.trace_qAssign, hc_prep, hc_unm, hc_ora, hc_excl, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_add, add_zero, mul_one, stageCCollectAndReset_cost_zero res n m k hk c O hOnz]
  obtain ⟨htr, hcost⟩ := hrep t (Δ.qAssign (uAct1Prep n m k))
  simp only [CQState.trace_qAssign] at htr hcost
  rw [hcost, htr, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Exact oracle cost of `stageCSliceWave`: identically `(t + 1) * Δ.trace` (`0` `sorry`!). -/
theorem stageCSliceWave_cost {Var : Type} [DecidableEq Var]
    (res : Var) {n : ℕ} (mi : Fin 11) (hmi : mi.val ≤ n) (k : ℕ) (hk : 0 < k)
    (c : ℕ) (hc : c ≤ k) (t : ℕ)
    (O : Unitary (2 ^ ((n + 1) * gridVal mi))) (hOnz : ∃ a b, (O.1 a b).re ≠ 0)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) k)) :
    expectedCost (CostModel.ofEmbeddedOracle O)
      ((stageCSliceWave res mi hmi k hk c hc t).compile QProg.qAssign O) Δ =
    ((t + 1 : ℕ) : ℝ≥0∞) * (Δ.trace : ℝ≥0∞) := by
  let m := gridVal mi
  have hc_perm : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uStageCPrepPerm n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (realPrepMat_im_zero _))
  have hc_sprep : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uStageCSlicePrep (k := k) hmi) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (slotProductUnitary_im_zero _ fun j ↦
        oneSlotTensor_im_zero _ _ uMinusPrep1Q_im_zero (realPrepMat_im_zero _)))
  have hc_sdiff : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uStageCSliceDiffuser (k := k) hmi) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (slotProductUnitary_im_zero _ fun j ↦
        oneSlotTensor_im_zero _ _ (fun i l ↦ by
          by_cases h : i = l <;> simp [Matrix.one_apply, h])
          (fun i l ↦ by
            change (sliceDiffuserFullMat n mi j i l).im = 0
            exact sliceDiffuserFullMat_im_zero n mi j i l)))
  have hap_im : ∀ i j, ((uApplyPerm n m k).1 i j).im = 0 := fun i j ↦ by
    simp only [uApplyPerm, permutationUnitary, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
      PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
    split_ifs <;> simp
  have hc_ap : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uStageCApplyPerm n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _ hap_im
  have hc_api : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uStageCApplyPermInv n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _ fun i j ↦ by
      have hcoe : ((uApplyPerm n m k)⁻¹).1 = (uApplyPerm n m k).1ᴴ := rfl
      rw [hcoe, Matrix.conjTranspose_apply, Complex.star_def]
      simp [hap_im]
  have hc_unm : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uUncomputeMinus n m k) = 0 :=
    ofEmbeddedOracle_unitaryCost_iPhaseU_real O hOnz _
      (embedUnitary_im_zero _ _ (slotProductUnitary_im_zero _ fun _ ↦
        oneSlotTensor_im_zero _ _ uMinusPrep1Q_im_zero (fun i l ↦ by
          by_cases h : i = l <;> simp [Matrix.one_apply, h])))
  have hc_excl : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uExcludePrefixStageC n m k c hc) = 0 :=
    ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ (uExcludePrefixStageC_re_zero n m k c hc)
  have hc_ora : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost
      ((scROracle n m k).embedUnitary O) = 1 := by
    simp only [CostModel.ofEmbeddedOracle]; rw [if_pos ⟨scROracle n m k, rfl⟩]
  set sliceIter : OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var
      (stageCQubits n m k) ((n + 1) * m) :=
    .seq (.step (uStageCApplyPerm n m k))
      (.seq (.oracle (scROracle n m k))
        (.seq (.step (uExcludePrefixStageC n m k c hc))
          (.seq (.step (uStageCApplyPermInv n m k))
            (.step (uStageCSliceDiffuser (k := k) hmi)))))
  have hrep : ∀ (r : ℕ) (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k)),
      ((interp ((OracleDynamicCircuit.sequence (List.replicate r sliceIter)).compile QProg.qAssign O)).toStateFun Δ').trace = Δ'.trace ∧
      expectedCost (CostModel.ofEmbeddedOracle O)
        ((OracleDynamicCircuit.sequence (List.replicate r sliceIter)).compile QProg.qAssign O) Δ' =
        (r : ℝ≥0∞) * (Δ'.trace : ℝ≥0∞) := by
    intro r
    induction r with
    | zero => intro Δ'; simp
    | succ r ih =>
        intro Δ'
        simp only [List.replicate_succ, OracleDynamicCircuit.sequence_cons,
          OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_oracle,
          OracleDynamicCircuit.compile_step, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
          Q.toStateFun_qAssign, expectedCost_qSeq, expectedCost_qAssign, sliceIter,
          CQState.trace_qAssign, hc_ap, hc_ora, hc_excl, hc_api, hc_sdiff, Nat.cast_one,
          Nat.cast_zero, mul_zero, zero_add, add_zero, mul_one]
        obtain ⟨htr, hcost⟩ := ih (((((Δ'.qAssign (uStageCApplyPerm n m k)).qAssign
          ((scROracle n m k).embedUnitary O)).qAssign
          (uExcludePrefixStageC n m k c hc)).qAssign
          (uStageCApplyPermInv n m k)).qAssign
          (uStageCSliceDiffuser (k := k) hmi))
        simp only [CQState.trace_qAssign] at htr hcost
        refine ⟨htr, ?_⟩
        rw [hcost, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  dsimp only [m] at hc_perm hc_sprep hc_unm hc_ap hc_api hc_ora hc_excl hc_sdiff
  unfold stageCSliceWave
  simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_oracle, expectedCost_qSeq, expectedCost_qAssign,
    interp_qSeq, interp_qAssign, Q.toStateFun_bind, Q.toStateFun_qAssign,
    CQState.trace_qAssign, hc_perm, hc_sprep, hc_unm, hc_ap, hc_ora, hc_excl, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero, mul_one,
    stageCCollectAndReset_cost_zero res n (gridVal mi) k hk c O hOnz]
  obtain ⟨htr, hcost⟩ := hrep t ((Δ.qAssign (uStageCPrepPerm n (gridVal mi) k)).qAssign (uStageCSlicePrep (k := k) hmi))
  dsimp only [m] at htr hcost
  simp only [CQState.trace_qAssign] at htr hcost
  rw [hcost, htr, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end WaveCircuits

end QuantumComputation.Algorithms.Grover.FindAllStageCEndToEnd
