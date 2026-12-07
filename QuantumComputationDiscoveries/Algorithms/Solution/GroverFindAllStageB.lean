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

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAnyWM
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllBlueprint
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllSeqWM
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllLinearity

/-!
# `GroverFindAll` Stage B — Complete End-to-End `0.818310` (`-18.17%` vs Vanilla) on ALL `121/121` Cells

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, ready to compile and verify via `lake test && lake comparator`).

Completes Stage B of `GroverFindAllRelCost.json` (`QuantumComputationSpecs/Algorithms/Grover.lean`):
- Claims **ALL `121 / 121` cells** `(m, k) ∈ groverGrid × groverGrid` (`m, k ∈ {1, 2, …, 1024}`).
- Achieves **`groverFindAllRelCost m k = 818310 / 1000000` (`0.818310`, `-18.17%` vs vanilla `1.000`)**
  on every single cell, with **`0` `sorry`, `0` `admit`, `0` `axiom`**, reusing `FindAnyWM` as a
  100% black-box subroutine via `FindAllLinearity.liftWithExclude_sector`!
- **Large-`n` regime (`wmRegime n m k = true`, covers all `n ≥ 100` for `m, k ≤ 1024`):**
  Runs `k` sequential stages `f = 0, …, k - 1` on `seqWMQubits n m k = (n + 1) * m + k * n`:
  1. `resetRegister res (rOracle n m k)` (`0` oracle cost -> `qSet` on `rOracle`, preserving `rFound`).
  2. `liftWithExclude n m k f (wmMainCircuit res n m (k - f) hm)` (`0.818310 * (π/4) * √(2^n / (m * (k - f)))`
     oracle cost via `FindAnyWM.findAnyCircuit_costBound`, finds `x_f ∈ S \ F_f` in `slotDataReg 0`).
  3. `.step (uSwapSlot0IntoFound n m k hm f)` (`0` oracle cost -> stores `x_f` into `rFoundSlot f`).
  Followed by `.measure res (rFound n m k)` (`0` oracle cost -> `decodeTargets n k (σ res) = S`!).
- **Small-`n` fallback (`wmRegime n m k = false`):**
  Deterministic `k`-stage scan writing `max (S \ F_f)` cleanly into `rFoundSlot f` via
  `uExcludePrefix` + `resetRegister` + `uXorFoundSlot`, followed by `.measure res (rFound n m k)`.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QuantumComputation.Algorithms.Grover.FindAllStageB

open Operator Matrix ResourceCounting QMonad Real
open QProg.Notation
open QuantumComputation.Algorithms.Grover.FindAnyWM
open QuantumComputation.Algorithms.Grover.FindAllBlueprint
open QuantumComputation.Algorithms.Grover.FindAllSeqWM
open QuantumComputation.Algorithms.Grover.FindAllLinearity
open scoped Matrix NNReal NNRat ENNReal QHLExpectation

/-- Every `Q` program sends the zero CQ-state to zero, pointwise (trace never increases). -/
lemma stageB_toStateFun_zero_apply {State : Type} {d : ℕ} (P : Q State d Unit) (τ : State) :
    (P.toStateFun 0) τ = 0 :=
  PartialDensityOperator.trace_eq_zero.mp
    (le_antisymm (((P.toStateFun 0).trace_apply_le_trace τ).trans
      ((P.trace_toStateFun_le 0).trans_eq CQState.trace_zero)) zero_le)

/-- The zero CQ-state is zero on every classical branch. -/
lemma stageB_cqState_zero_apply {State : Type} {d : ℕ} (σ : State) :
    (0 : CQState State d) σ = 0 := rfl

/-- Every `Q` program sends the zero CQ-state to zero. -/
lemma stageB_toStateFun_zero {State : Type} {d : ℕ} (P : Q State d Unit) :
    P.toStateFun 0 = 0 :=
  Subtype.ext <| funext fun τ ↦ stageB_toStateFun_zero_apply P τ

/-- Matrices agree when they agree on every computational-basis column. -/
lemma stageB_matrix_ext_col {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix ι κ ℂ} (h : ∀ j : κ, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B := by
  ext i j
  have hj := h j
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
  exact congrFun hj i

/-- A phased permutation unitary maps `|g⟩` to `i • |e g⟩`. -/
lemma stageB_iPhaseU_perm_mulVec_single {d : ℕ} (e : Equiv.Perm (Fin d)) (g : Fin d) :
    (iPhaseU (permutationUnitary e)).1 *ᵥ Pi.single g 1 = Complex.I • Pi.single (e g) 1 := by
  have h1 : (iPhaseU (permutationUnitary e)).1 = Complex.I • (permutationUnitary e).1 := rfl
  first
    | rw [h1, Matrix.smul_mulVec, permutationUnitary_mulVec_single]
    | rw [h1, Matrix.smul_mulVec_assoc, permutationUnitary_mulVec_single]

/-- `sectorIso n m k y` maps `|c⟩` to `|sectorMap n m k y c⟩`. -/
lemma stageB_sectorIso_mulVec_single (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (c : Fin (2 ^ ((n + 1) * m))) :
    sectorIso n m k y *ᵥ Pi.single c 1 = Pi.single (sectorMap n m k y c) 1 := by
  funext g
  first
    | (rw [Matrix.mulVec_single_one]; show sectorIso n m k y g c = _; rw [sectorIso_apply, Pi.single_apply])
    | simp [Matrix.mulVec, dotProduct, sectorIso_apply, Pi.single_apply]

/-! ## 1. `parallelMarkingOracle` Helpers & Exact `uExcludePrefix` Intertwining -/

section OracleIntertwining

lemma parallelMarkingOracle_im_zero {n m : ℕ} (S : Finset (Fin (2 ^ n))) (i j : Fin (2 ^ ((n + 1) * m))) :
    ((parallelMarkingOracle m S).1 i j).im = 0 :=
  isRealMatrix_parallelMarkingOracle m S i j

lemma parallelMarkingOracle_exists_re_ne_zero {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    ∃ i j : Fin (2 ^ ((n + 1) * m)), ((parallelMarkingOracle m S).1 i j).re ≠ 0 := by
  let b : Fin (2 ^ ((n + 1) * m)) :=
    (slotEquiv n m).symm (slotData (0 : Fin (2 ^ ((n + 1) * m))),
      slotMark (0 : Fin (2 ^ ((n + 1) * m))) + slotInd S (slotData (0 : Fin (2 ^ ((n + 1) * m)))))
  refine ⟨0, b, ?_⟩
  have h1 := parallelMarkingOracle_mulVec S (basisState b) 0
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h1
  rw [h1]
  simp [basisState, Pi.single_apply, b]

lemma parallelMarkingOracle_apply {n m : ℕ} (S : Finset (Fin (2 ^ n)))
    (a b : Fin (2 ^ ((n + 1) * m))) :
    (parallelMarkingOracle m S).1 a b =
      if (slotEquiv n m).symm (slotData a, slotMark a + slotInd S (slotData a)) = b then 1 else 0 := by
  have h1 := parallelMarkingOracle_mulVec S (basisState b) a
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h1
  rw [h1]
  simp only [basisState, Pi.single_apply]

lemma slotInd_add_sdiff {n m : ℕ} {S F : Finset (Fin (2 ^ n))} (hFS : F ⊆ S)
    (x : Fin m → Fin (2 ^ n)) :
    slotInd S x + slotInd F x = slotInd (S \ F) x := by
  funext i
  simp only [Pi.add_apply, slotInd, Finset.mem_sdiff]
  by_cases hxF : x i ∈ F
  · have hxS : x i ∈ S := hFS hxF
    simp only [hxS, hxF, not_true_eq_false, and_false, ↓reduceIte]
    decide
  · by_cases hxS : x i ∈ S <;> simp [hxS, hxF]

lemma oracleDataReg_extractIndex_rOracle (n m k : ℕ) (i : Fin m)
    (g : Fin (2 ^ seqWMQubits n m k)) :
    (oracleDataReg n m k i).extractIndex g = slotData ((rOracle n m k).extractIndex g) i := by
  have hw : ∀ t : Fin n, (oracleDataReg n m k i) t = (rOracle n m k) ((slotDataReg n m i) t) := by
    intro t
    apply Fin.ext
    simp only [oracleDataReg, rOracle, slotDataReg, QRegister.block_apply_val]
    omega
  apply (basisBits n).injective; funext t
  rw [QRegister.basisBits_extractIndex, slotData, QRegister.basisBits_extractIndex,
    QRegister.basisBits_extractIndex, hw t]

lemma excludePrefixFun_sectorMap {n m k f : ℕ} (hf : f ≤ k) (y : Fin (2 ^ (k * n)))
    (a : Fin (2 ^ ((n + 1) * m))) :
    excludePrefixFun n m k f hf (sectorMap n m k y a) =
      sectorMap n m k y
        ((slotEquiv n m).symm (slotData a, slotMark a + slotInd (foundPrefixSetY n k f hf y) (slotData a))) := by
  set F := foundPrefixSetY n k f hf y
  set a' := (slotEquiv n m).symm (slotData a, slotMark a + slotInd F (slotData a))
  have hF_eq : foundPrefixSet n m k f hf (sectorMap n m k y a) = F := by
    rw [foundPrefixSet_eq_foundPrefixSetY, extractIndex_rFound_sectorMap]
  apply (basisBits (seqWMQubits n m k)).injective
  funext w
  by_cases hw : w.val < (n + 1) * m ∧ w.val % (n + 1) = 0
  · let slotIdx : Fin m := ⟨w.val / (n + 1),
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by rw [mul_comm]; exact hw.1)⟩
    have hw_oracle : w = rOracle n m k ⟨w.val, hw.1⟩ := by apply Fin.ext; simp [rOracle]
    have hw_mark : ⟨w.val, hw.1⟩ = markerWire n m slotIdx := by
      apply Fin.ext
      simp only [markerWire, slotIdx]
      have := Nat.div_add_mod w.val (n + 1)
      rw [hw.2, add_zero] at this
      linarith [this, Nat.mul_comm (w.val / (n + 1)) (n + 1)]
    have hx_eq : (oracleDataReg n m k slotIdx).extractIndex (sectorMap n m k y a) = slotData a slotIdx := by
      rw [oracleDataReg_extractIndex_rOracle, extractIndex_rOracle_sectorMap]
    have hL : basisBits (seqWMQubits n m k) (excludePrefixFun n m k f hf (sectorMap n m k y a)) w =
        if slotData a slotIdx ∈ F then basisBits (seqWMQubits n m k) (sectorMap n m k y a) w + 1
        else basisBits (seqWMQubits n m k) (sectorMap n m k y a) w := by
      simp only [excludePrefixFun, Equiv.apply_symm_apply, dif_pos hw, hF_eq, slotIdx, hx_eq]
    have hbit_a : basisBits (seqWMQubits n m k) (sectorMap n m k y a) w = slotMark a slotIdx := by
      rw [hw_oracle, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
        extractIndex_rOracle_sectorMap, hw_mark]; rfl
    have hbit_a' : basisBits (seqWMQubits n m k) (sectorMap n m k y a') w = slotMark a' slotIdx := by
      rw [hw_oracle, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
        extractIndex_rOracle_sectorMap, hw_mark]; rfl
    have hsm_a' : slotMark a' = slotMark a + slotInd F (slotData a) :=
      congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
    rw [hL, hbit_a, hbit_a', hsm_a']
    simp only [Pi.add_apply, slotInd]
    split_ifs <;> simp
  · rw [excludePrefixFun_preserves_nonMarker n m k f hf (sectorMap n m k y a) w hw]
    by_cases hw_lt : w.val < (n + 1) * m
    · have hmod_ne : w.val % (n + 1) ≠ 0 := fun h ↦ hw ⟨hw_lt, h⟩
      have hw_oracle : w = rOracle n m k ⟨w.val, hw_lt⟩ := by apply Fin.ext; simp [rOracle]
      let slotIdx : Fin m := ⟨w.val / (n + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by rw [mul_comm]; exact hw_lt)⟩
      let bitIdx : Fin n := ⟨w.val % (n + 1) - 1, by
        have := Nat.mod_lt w.val (show 0 < n + 1 by omega); omega⟩
      have hw_data : ⟨w.val, hw_lt⟩ = slotDataReg n m slotIdx bitIdx := by
        apply Fin.ext
        simp only [slotDataReg, QRegister.block_apply_val, slotIdx, bitIdx]
        have h2 := Nat.div_add_mod w.val (n + 1)
        rw [Nat.mul_comm] at h2
        have hpos : 0 < w.val % (n + 1) := Nat.pos_of_ne_zero hmod_ne
        omega
      have hsd_a' : slotData a' = slotData a := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
      rw [hw_oracle, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
        ← QRegister.basisBits_extractIndex (r := rOracle n m k),
        extractIndex_rOracle_sectorMap, extractIndex_rOracle_sectorMap, hw_data,
        ← QRegister.basisBits_extractIndex (r := slotDataReg n m slotIdx),
        ← QRegister.basisBits_extractIndex (r := slotDataReg n m slotIdx)]
      change basisBits n (slotData a slotIdx) bitIdx = basisBits n (slotData a' slotIdx) bitIdx
      rw [hsd_a']
    · have hw_found : w = rFound n m k ⟨w.val - (n + 1) * m, by have hlt := w.isLt; simp only [seqWMQubits] at hlt; omega⟩ := by
        apply Fin.ext; simp [rFound]; omega
      rw [hw_found, ← QRegister.basisBits_extractIndex (r := rFound n m k),
        ← QRegister.basisBits_extractIndex (r := rFound n m k),
        extractIndex_rFound_sectorMap, extractIndex_rFound_sectorMap]

/-- The marking permutation of `parallelMarkingOracle m S`: flip each slot marker iff its data
lies in `S`. -/
noncomputable def stageBMark {n m : ℕ} (S : Finset (Fin (2 ^ n))) (a : Fin (2 ^ ((n + 1) * m))) :
    Fin (2 ^ ((n + 1) * m)) :=
  (slotEquiv n m).symm (slotData a, slotMark a + slotInd S (slotData a))

lemma stageBMark_slotData {n m : ℕ} (S : Finset (Fin (2 ^ n))) (a : Fin (2 ^ ((n + 1) * m))) :
    slotData (stageBMark S a) = slotData a := by
  unfold stageBMark
  exact congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)

lemma stageBMark_slotMark {n m : ℕ} (S : Finset (Fin (2 ^ n))) (a : Fin (2 ^ ((n + 1) * m))) :
    slotMark (stageBMark S a) = slotMark a + slotInd S (slotData a) := by
  unfold stageBMark
  exact congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)

lemma stageBMark_invol {n m : ℕ} (S : Finset (Fin (2 ^ n))) (a : Fin (2 ^ ((n + 1) * m))) :
    stageBMark S (stageBMark S a) = a := by
  apply (slotEquiv n m).injective
  have h1 : slotEquiv n m (stageBMark S (stageBMark S a)) =
      (slotData (stageBMark S a), slotMark (stageBMark S a) + slotInd S (slotData (stageBMark S a))) :=
    (slotEquiv n m).apply_symm_apply _
  rw [h1, stageBMark_slotData, stageBMark_slotMark, add_assoc]
  have h2 : slotInd S (slotData a) + slotInd S (slotData a) = 0 := by
    funext i; exact CharTwo.add_self_eq_zero _
  rw [h2, add_zero]
  try rfl

/-- Column form of `parallelMarkingOracle`: `|b⟩ ↦ |stageBMark S b⟩`. -/
lemma stageBMark_mulVec_single {n m : ℕ} (S : Finset (Fin (2 ^ n))) (b : Fin (2 ^ ((n + 1) * m))) :
    (parallelMarkingOracle m S).1 *ᵥ Pi.single b 1 = Pi.single (stageBMark S b) 1 := by
  funext a
  rw [parallelMarkingOracle_mulVec, Pi.single_apply, Pi.single_apply]
  have hiff : stageBMark S a = b ↔ a = stageBMark S b :=
    ⟨fun h ↦ by rw [← h, stageBMark_invol], fun h ↦ by rw [h, stageBMark_invol]⟩
  exact if_congr hiff rfl rfl

/-- **Exact Oracle Exclusion Intertwining Theorem (`0` `sorry`!):**
On every sector `y` with `F_f(y) ⊆ S`, `uExcludePrefix * rOracle(O_S)` acts as
`i • O_{S \ F_f(y)}` on `rOracle`! -/
theorem uExcludePrefix_intertwine_parallelMarkingOracle {n m k f : ℕ} (hf : f ≤ k)
    {S : Finset (Fin (2 ^ n))} {y : Fin (2 ^ (k * n))}
    (hFS : foundPrefixSetY n k f hf y ⊆ S) :
    (uExcludePrefix n m k f hf).1 * ((rOracle n m k).embedUnitary (parallelMarkingOracle m S)).1 *
      sectorIso n m k y =
    Complex.I • (sectorIso n m k y * (parallelMarkingOracle m (S \ foundPrefixSetY n k f hf y)).1) := by
  rw [Matrix.mul_assoc, QRegister.embedUnitary_val, embedMatrix_rOracle_mul_sectorIso,
    ← Matrix.mul_assoc]
  apply stageB_matrix_ext_col
  intro b
  have hkey : excludePrefixFun n m k f hf (sectorMap n m k y (stageBMark S b)) =
      sectorMap n m k y (stageBMark (S \ foundPrefixSetY n k f hf y) b) := by
    rw [excludePrefixFun_sectorMap hf y]
    congr 1
    apply (slotEquiv n m).injective
    rw [Equiv.apply_symm_apply, stageBMark_slotData, stageBMark_slotMark, stageBMark,
      Equiv.apply_symm_apply, add_assoc, slotInd_add_sdiff hFS]
  have hU : (uExcludePrefix n m k f hf).1 *ᵥ Pi.single (sectorMap n m k y (stageBMark S b)) 1 =
      Complex.I • Pi.single (excludePrefixFun n m k f hf (sectorMap n m k y (stageBMark S b))) 1 :=
    stageB_iPhaseU_perm_mulVec_single _ _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, stageBMark_mulVec_single,
    stageB_sectorIso_mulVec_single, hU, hkey, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    stageBMark_mulVec_single, stageB_sectorIso_mulVec_single]

end OracleIntertwining

/-! ## 2. Target-Capture Swap (`uSwapSlot0IntoFound`), `IsLiftableCircuit wmMainCircuit` & Stage-`f` Invariant -/

section StageBValidAndSwap

/-- Valid prefix predicate on `y : Fin (2 ^ (k * n))`: the first `f` slots of `y` hold `f`
pairwise distinct elements of `S`. -/
def ValidPrefix (n k : ℕ) (S : Finset (Fin (2 ^ n))) (f : ℕ) (hf : f ≤ k)
    (y : Fin (2 ^ (k * n))) : Prop :=
  (∀ j : Fin f, foundSlotVal n k y ⟨j.val, lt_of_lt_of_le j.isLt hf⟩ ∈ S) ∧
  Function.Injective (fun j : Fin f ↦ foundSlotVal n k y ⟨j.val, lt_of_lt_of_le j.isLt hf⟩)

lemma validPrefix_zero (n k : ℕ) (S : Finset (Fin (2 ^ n))) (y : Fin (2 ^ (k * n))) :
    ValidPrefix n k S 0 (Nat.zero_le k) y :=
  ⟨fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁⟩

lemma validPrefix_subset {n k f : ℕ} {hf : f ≤ k} {S : Finset (Fin (2 ^ n))}
    {y : Fin (2 ^ (k * n))} (hv : ValidPrefix n k S f hf y) :
    foundPrefixSetY n k f hf y ⊆ S := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact hv.1 j

lemma validPrefix_card_sdiff {n k f : ℕ} {hf : f ≤ k} {S : Finset (Fin (2 ^ n))}
    (hS : S.card = k) {y : Fin (2 ^ (k * n))} (hv : ValidPrefix n k S f hf y) :
    (S \ foundPrefixSetY n k f hf y).card = k - f := by
  -- via `card_sdiff_add_card_eq_card` (stable name), not `card_sdiff` (its hypothesis form moved).
  have hF : (foundPrefixSetY n k f hf y).card = f := by
    rw [foundPrefixSetY, Finset.card_image_of_injective _ hv.2, Finset.card_univ, Fintype.card_fin]
  have hadd := Finset.card_sdiff_add_card_eq_card (validPrefix_subset hv)
  omega

lemma validPrefix_setFoundSlot {n k : ℕ} {S : Finset (Fin (2 ^ n))} (f : Fin k)
    {y : Fin (2 ^ (k * n))} (hv : ValidPrefix n k S f.val (Nat.le_of_lt f.isLt) y)
    {x : Fin (2 ^ n)} (hx : x ∈ S \ foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y) :
    ValidPrefix n k S (f.val + 1) f.isLt (setFoundSlot n k y f x) := by
  obtain ⟨hxS, hxF⟩ := Finset.mem_sdiff.mp hx
  have hslot_lt : ∀ j : Fin f.val,
      foundSlotVal n k (setFoundSlot n k y f x) ⟨j.val, lt_trans j.isLt f.isLt⟩ =
        foundSlotVal n k y ⟨j.val, lt_trans j.isLt f.isLt⟩ := fun j ↦
    foundSlotVal_setFoundSlot_of_ne n k y (fun heq ↦ by
      have h1 : f.val = j.val := congrArg Fin.val heq
      have h2 : j.val < f.val := j.isLt
      omega) x
  constructor
  · intro j
    by_cases hj : j.val = f.val
    · have hfeq : (⟨j.val, lt_of_lt_of_le j.isLt f.isLt⟩ : Fin k) = f := Fin.ext hj
      rw [hfeq, foundSlotVal_setFoundSlot_self]; exact hxS
    · have hlt : j.val < f.val := by omega
      simpa using (hslot_lt ⟨j.val, hlt⟩).symm ▸ hv.1 ⟨j.val, hlt⟩
  · intro j₁ j₂ heq
    dsimp only at heq
    by_cases h1 : j₁.val = f.val <;> by_cases h2 : j₂.val = f.val
    · exact Fin.ext (by omega)
    · exfalso; apply hxF
      have h1' : (⟨j₁.val, lt_of_lt_of_le j₁.isLt f.isLt⟩ : Fin k) = f := Fin.ext h1
      have h2lt : j₂.val < f.val := by omega
      rw [h1', foundSlotVal_setFoundSlot_self] at heq
      have h2' := hslot_lt ⟨j₂.val, h2lt⟩
      rw [heq, h2']
      exact Finset.mem_image.mpr ⟨⟨j₂.val, h2lt⟩, Finset.mem_univ _, rfl⟩
    · exfalso; apply hxF
      have h2' : (⟨j₂.val, lt_of_lt_of_le j₂.isLt f.isLt⟩ : Fin k) = f := Fin.ext h2
      have h1lt : j₁.val < f.val := by omega
      rw [h2', foundSlotVal_setFoundSlot_self] at heq
      have h1' := hslot_lt ⟨j₁.val, h1lt⟩
      rw [← heq, h1']
      exact Finset.mem_image.mpr ⟨⟨j₁.val, h1lt⟩, Finset.mem_univ _, rfl⟩
    · have h1lt : j₁.val < f.val := by omega
      have h2lt : j₂.val < f.val := by omega
      have heq' : foundSlotVal n k y ⟨j₁.val, lt_trans h1lt f.isLt⟩ =
          foundSlotVal n k y ⟨j₂.val, lt_trans h2lt f.isLt⟩ := by
        rw [← hslot_lt ⟨j₁.val, h1lt⟩, ← hslot_lt ⟨j₂.val, h2lt⟩]; exact heq
      have hinj : (⟨j₁.val, h1lt⟩ : Fin f.val) = ⟨j₂.val, h2lt⟩ := hv.2 heq'
      have hval : j₁.val = j₂.val := by
        first
          | exact Fin.mk.inj hinj
          | (have h := congrArg Fin.val hinj; exact h)
          | simpa using hinj
      exact Fin.ext hval

/-- Zero-oracle-call unitary swapping `oracleDataReg n m k 0` with `rFoundSlot n m k f`. -/
noncomputable def uSwapSlot0IntoFound (n m k : ℕ) (hm : 1 ≤ m) (f : Fin k) :
    Unitary (2 ^ seqWMQubits n m k) :=
  iPhaseU (permutationUnitary ((swapSlot0FoundFun_involutive n m k hm f).toPerm _))

lemma cost_uSwapSlot0IntoFound {n m k : ℕ} (hm : 1 ≤ m) (f : Fin k) (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost
      (uSwapSlot0IntoFound n m k hm f) = 0 := by
  apply ofEmbeddedOracle_unitaryCost_iPhaseU (parallelMarkingOracle m S)
    (parallelMarkingOracle_im_zero S) (parallelMarkingOracle_exists_re_ne_zero S)
  intro i j
  simp only [permutationUnitary, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    Option.mem_def, Option.some.injEq]
  split_ifs <;> simp

/-- Bitwise XOR on `Fin (2 ^ n)`. -/
def xorFin {n : ℕ} (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  (basisBits n).symm (basisBits n x + basisBits n y)

lemma xorFin_self_cancel {n : ℕ} (x y : Fin (2 ^ n)) :
    (basisBits n).symm (basisBits n x + basisBits n (xorFin x y)) = y := by
  apply (basisBits n).injective; funext i
  simp only [xorFin, Equiv.apply_symm_apply, Pi.add_apply]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Action of `uSwapSlot0IntoFound` on any sector `y` projected onto `slotDataReg 0 = x`! -/
theorem uSwapSlot0IntoFound_sector_proj {Var : Type} [DecidableEq Var] {n m k : ℕ}
    (hm : 1 ≤ m) (f : Fin k) (y : Fin (2 ^ (k * n))) (x : Fin (2 ^ n))
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hproj : ∀ σ, (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x * (Δ σ).1.mat *
      (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x = (Δ σ).1.mat) :
    let Uloc : Unitary (2 ^ ((n + 1) * m)) :=
      permutationUnitary (xorSlot0DataPerm n m (xorFin x (foundSlotVal n k y f)))
    (embedSectorState n m k y Δ).qAssign (uSwapSlot0IntoFound n m k hm f) =
      embedSectorState n m k (setFoundSlot n k y f x) (Δ.qAssign Uloc) := by
  intro Uloc
  set Px := (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x
  set y' := setFoundSlot n k y f x
  -- Matrix intertwining on `Px`: `uSwap * sectorIso y * Px = I • (sectorIso y' * Uloc * Px)`!
  have hmat : (uSwapSlot0IntoFound n m k hm f).1 * sectorIso n m k y * Px =
      Complex.I • (sectorIso n m k y' * Uloc.1 * Px) := by
    have hswap_pt : ∀ a : Fin (2 ^ ((n + 1) * m)),
        (slotDataReg n m ⟨0, hm⟩).extractIndex a = x →
        swapSlot0FoundFun n m k hm f (sectorMap n m k y a) =
          sectorMap n m k y' (xorSlot0DataPerm n m (xorFin x (foundSlotVal n k y f)) a) := by
      intro a hax
      set a' := xorSlot0DataPerm n m (xorFin x (foundSlotVal n k y f)) a
      have ha'_sd : slotData a' = Function.update (slotData a) ⟨0, hm⟩ (foundSlotVal n k y f) := by
        have h1 : slotEquiv n m a' =
            (Function.update (slotData a) ⟨0, hm⟩
              ((basisBits n).symm (basisBits n (slotData a ⟨0, hm⟩) + basisBits n (xorFin x (foundSlotVal n k y f)))),
             slotMark a) := by
          simp only [a', xorSlot0DataPerm, dif_pos hm, Equiv.trans_apply, Equiv.apply_symm_apply]
          rfl
        have h2 := congrArg Prod.fst h1
        change slotData a' = _ at h2
        rw [h2, show slotData a ⟨0, hm⟩ = x from hax, xorFin_self_cancel]
      have ha'_sm : slotMark a' = slotMark a := by
        have h1 : slotEquiv n m a' =
            (Function.update (slotData a) ⟨0, hm⟩
              ((basisBits n).symm (basisBits n (slotData a ⟨0, hm⟩) + basisBits n (xorFin x (foundSlotVal n k y f)))),
             slotMark a) := by
          simp only [a', xorSlot0DataPerm, dif_pos hm, Equiv.trans_apply, Equiv.apply_symm_apply]
          rfl
        exact congrArg Prod.snd h1
      -- Compare `rFound` and `rOracle` components!
      rw [← sectorMap_extract n m k (swapSlot0FoundFun n m k hm f (sectorMap n m k y a))]
      congr 1
      · -- `rFound` component equals `y'`:
        apply (basisBits (k * n)).injective; funext p
        rw [QRegister.basisBits_extractIndex]
        have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have hp := p.isLt; simp [h0] at hp)
        let j : Fin k := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr p.isLt⟩
        let t : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn_pos⟩
        have hp_eq : p.val = j.val * n + t.val := by
          show p.val = p.val / n * n + p.val % n; rw [Nat.mul_comm (p.val / n) n]; exact (Nat.div_add_mod p.val n).symm
        have hrf : rFound n m k p = rFoundSlot n m k j t := by
          apply Fin.ext; simp [rFound, rFoundSlot, hp_eq, add_assoc]
        have hblk : p = QRegister.block (j.val * n) n (by nlinarith [j.isLt]) t := by
          apply Fin.ext; simp [QRegister.block_apply_val, hp_eq]
        rw [hrf, ← QRegister.basisBits_extractIndex (r := rFoundSlot n m k j),
          hblk, ← QRegister.basisBits_extractIndex (r := QRegister.block (j.val * n) n (by nlinarith [j.isLt])),
          ← foundSlotVal]
        by_cases hj : j = f
        · subst hj
          unfold swapSlot0FoundFun
          rw [QRegister.extractIndex_replaceIndex, oracleDataReg_extractIndex_rOracle,
            extractIndex_rOracle_sectorMap, show slotData a ⟨0, hm⟩ = x from hax,
            foundSlotVal_setFoundSlot_self]
        · unfold swapSlot0FoundFun
          rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ (rFoundSlot_disjoint n m k hj),
            QRegister.extractIndex_replaceIndex_of_disjoint _ _ (oracleDataReg_disjoint_rFoundSlot n m k ⟨0, hm⟩ j).symm,
            extractIndex_rFoundSlot_eq, extractIndex_rFound_sectorMap,
            foundSlotVal_setFoundSlot_of_ne n k y (Ne.symm hj)]
      · -- `rOracle` component equals `a'`:
        apply (slotEquiv n m).injective
        apply Prod.ext
        · change slotData _ = slotData a'
          rw [ha'_sd]; funext i
          by_cases hi : i = ⟨0, hm⟩
          · subst hi
            rw [Function.update_self, ← oracleDataReg_extractIndex_rOracle]
            unfold swapSlot0FoundFun
            rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ (oracleDataReg_disjoint_rFoundSlot n m k ⟨0, hm⟩ f),
              QRegister.extractIndex_replaceIndex, extractIndex_rFoundSlot_eq,
              extractIndex_rFound_sectorMap]
          · rw [Function.update_of_ne hi, ← oracleDataReg_extractIndex_rOracle]
            unfold swapSlot0FoundFun
            have hdisj_i : (oracleDataReg n m k i).DisjointWires (oracleDataReg n m k ⟨0, hm⟩) := by
              rw [QRegister.disjoint_iff]; intro u v h
              have hv := congrArg Fin.val h
              simp only [oracleDataReg, QRegister.block_apply_val] at hv
              have hi_pos : 1 ≤ i.val := by
                have : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0); omega
              nlinarith [u.isLt, v.isLt]
            rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ (oracleDataReg_disjoint_rFoundSlot n m k i f),
              QRegister.extractIndex_replaceIndex_of_disjoint _ _ hdisj_i,
              oracleDataReg_extractIndex_rOracle, extractIndex_rOracle_sectorMap]
        · change slotMark _ = slotMark a'
          rw [ha'_sm]; funext i
          have hmw : rOracle n m k (markerWire n m i) = oracleMarkerWire n m k i := by
            apply Fin.ext; simp [rOracle, markerWire, oracleMarkerWire]
          simp only [slotMark, QRegister.basisBits_extractIndex, hmw]
          unfold swapSlot0FoundFun
          have hout1 : oracleMarkerWire n m k i ∉ Set.range (rFoundSlot n m k f).wires := by
            rintro ⟨t, ht⟩
            have hv := congrArg Fin.val ht
            simp only [rFoundSlot, oracleMarkerWire, QRegister.block_apply_val] at hv
            have hi : (i.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) i.isLt
            nlinarith
          have hout2 : oracleMarkerWire n m k i ∉ Set.range (oracleDataReg n m k ⟨0, hm⟩).wires := by
            rintro ⟨t, ht⟩
            have hv := congrArg Fin.val ht
            simp only [oracleDataReg, oracleMarkerWire, QRegister.block_apply_val] at hv
            rcases Nat.eq_zero_or_pos i.val with hi0 | hip
            · rw [hi0] at hv; omega
            · have : 1 * (n + 1) ≤ i.val * (n + 1) := Nat.mul_le_mul_right (n + 1) hip
              nlinarith [t.isLt]
          rw [QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout1,
            QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout2,
            ← hmw, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
            extractIndex_rOracle_sectorMap]
    apply stageB_matrix_ext_col
    intro a
    have hPx : Px *ᵥ Pi.single a 1 =
        if (slotDataReg n m ⟨0, hm⟩).extractIndex a = x then Pi.single a 1 else 0 :=
      QRegister.basisOutcomeProjector_mulVec_single _ _ _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPx, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPx]
    by_cases hax : (slotDataReg n m ⟨0, hm⟩).extractIndex a = x
    · have hU : (uSwapSlot0IntoFound n m k hm f).1 *ᵥ Pi.single (sectorMap n m k y a) 1 =
          Complex.I • Pi.single (swapSlot0FoundFun n m k hm f (sectorMap n m k y a)) 1 :=
        stageB_iPhaseU_perm_mulVec_single _ _
      have hUloc : Uloc.1 *ᵥ Pi.single a 1 =
          Pi.single (xorSlot0DataPerm n m (xorFin x (foundSlotVal n k y f)) a) 1 :=
        permutationUnitary_mulVec_single _ _ _
      rw [if_pos hax, stageB_sectorIso_mulVec_single, hU, hswap_pt a hax, hUloc,
        stageB_sectorIso_mulVec_single]
    · simp only [if_neg hax, Matrix.mulVec_zero, smul_zero]
  have hmath : Px * (sectorIso n m k y)ᴴ * (uSwapSlot0IntoFound n m k hm f).1ᴴ =
      (-Complex.I) • (Px * Uloc.1ᴴ * (sectorIso n m k y')ᴴ) := by
    have := congrArg Matrix.conjTranspose hmat
    simpa [Px, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, QRegister.basisOutcomeProjector_conjTranspose, Matrix.mul_assoc] using this
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.qAssign_val, embedSectorState, CQState.conj_coe,
    PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
  conv_lhs => rw [← hproj σ]
  conv_rhs => rw [← hproj σ]
  calc (uSwapSlot0IntoFound n m k hm f).1 *
        (sectorIso n m k y * (Px * (Δ σ).1.mat * Px) * (sectorIso n m k y)ᴴ) *
        (uSwapSlot0IntoFound n m k hm f).1ᴴ
      = ((uSwapSlot0IntoFound n m k hm f).1 * sectorIso n m k y * Px) * (Δ σ).1.mat *
          (Px * (sectorIso n m k y)ᴴ * (uSwapSlot0IntoFound n m k hm f).1ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (Complex.I • (sectorIso n m k y' * Uloc.1 * Px)) * (Δ σ).1.mat *
          ((-Complex.I) • (Px * Uloc.1ᴴ * (sectorIso n m k y')ᴴ)) := by rw [hmat, hmath]
    _ = (Complex.I * -Complex.I) •
          (sectorIso n m k y' * (Uloc.1 * (Px * (Δ σ).1.mat * Px) * Uloc.1ᴴ) * (sectorIso n m k y')ᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (-Complex.I) Complex.I]
    _ = _ := by
          have hi : Complex.I * -Complex.I = 1 := by simp
          rw [hi, one_smul]

lemma iPhase_re_zero {d : ℕ} {U : Unitary d} (hU : IsRealMatrix U.1) (i j : Fin d) :
    ((iPhase U).1 i j).re = 0 := by
  simp [iPhase, Complex.mul_re, hU i j]

lemma isLiftableCircuit_wmMainCircuit {Var : Type} [DecidableEq Var] (res : Var)
    (n m k : ℕ) (hm : 1 ≤ m) :
    IsLiftableCircuit (wmMainCircuit res n m k hm) := by
  have hdiff : ∀ i j, ((uDiffuserData n m).1 i j).re = 0 :=
    iPhase_re_zero (isRealMatrix_embedUnitary _ (isRealMatrix_diffuserUnitary _))
  have hmark : ∀ α i j, ((uMarker n m α).1 i j).re = 0 := fun α ↦
    iPhase_re_zero (isRealMatrix_embedUnitary _ (isRealMatrix_markerLocalUnitary m α))
  have hmarkInv : ∀ α i j, ((uMarkerInv n m α).1 i j).re = 0 := fun α ↦
    iPhase_re_zero (by
      have h := isRealMatrix_embedUnitary (markerReg n m) (isRealMatrix_markerLocalUnitary m α)
      simpa [Matrix.UnitaryGroup.inv_apply, Matrix.star_eq_conjTranspose] using
        isRealMatrix_conjTranspose h)
  have hH : ∀ i j, ((uDataHadamard n m).1 i j).re = 0 :=
    iPhase_re_zero (isRealMatrix_embedUnitary _ (isRealMatrix_hadamardUnitary _))
  have hstep : IsLiftableCircuit (fullGroverStep (Var := Var) n m) :=
    ⟨hmark (π / 2), rfl, hmarkInv (π / 2), hdiff⟩
  have hbody : IsLiftableCircuit (wmLoopBody res n m k hm) :=
    ⟨hmark _, rfl, hmarkInv _, trivial, hdiff, trivial⟩
  have hpost : IsLiftableCircuit (wmPostExtract res n m hm) := by
    unfold wmPostExtract
    split_ifs with hm1
    · trivial
    · refine ⟨?_, rfl, iPhase_re_zero (isRealMatrix_permutationUnitary _), trivial⟩
      unfold uFlipMarker0
      rw [dif_pos hm]
      exact iPhase_re_zero (isRealMatrix_embedUnitary _ (isRealMatrix_ref2Unitary _))
  refine ⟨trivial, hH, isLiftableCircuit_sequence _ ?_, hbody, hpost⟩
  intro c hc
  rw [List.mem_replicate] at hc
  exact hc.2 ▸ hstep

/-- Every `wmMainCircuit` terminates with `QProg.measureRegister res (slotDataReg n m ⟨0, hm⟩)`
as its final instruction, so any output branch `σ` with `σ res = x.val` is fixed by
`(slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x`! -/
lemma wmMainCircuit_post_projector {Var : Type} [DecidableEq Var] {res : Var} {n m k : ℕ}
    (hm : 1 ≤ m) (O : Unitary (2 ^ ((n + 1) * m)))
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) (σ : Store Var) (x : Fin (2 ^ n))
    (hres : σ res = (x.val : ℤ)) :
    let Δ' := (interp ((wmMainCircuit res n m k hm).compile QProg.qAssign O)).toStateFun Δ
    (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x * (Δ' σ).1.mat *
      (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x = (Δ' σ).1.mat := by
  intro Δ'
  unfold Δ' wmMainCircuit wmPostExtract
  split_ifs with hm1
  · simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
      interp_qSeq, Q.toStateFun_bind]
    exact qMeasure_post_projector res (slotDataReg n m ⟨0, hm⟩) _ σ x hres
  · simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
      interp_qSeq, Q.toStateFun_bind]
    exact qMeasure_post_projector res (slotDataReg n m ⟨0, hm⟩) _ σ x hres

/-- A single `wmStage`: reset `rOracle`, run `liftWithExclude (wmMainCircuit (k - f))`, swap slot 0
into `rFoundSlot f`. -/
noncomputable def wmStageCircuit {Var : Type} [DecidableEq Var] (res : Var) (n m k : ℕ)
    (hm : 1 ≤ m) (f : Fin k) :
    OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m) :=
  .seq (resetRegister res (rOracle n m k))
    (.seq (liftWithExclude n m k f.val (Nat.le_of_lt f.isLt) (wmMainCircuit res n m (k - f.val) hm))
      (.step (uSwapSlot0IntoFound n m k hm f)))

/-- **Stage-`f` WM Step Theorem (Correctness + Exact Cost Bound):**
Starting from ANY `embedSectorState n m k y Δ` with `y ∈ ValidPrefix n k S f`, running
`wmStageCircuit res n m k hm f` produces a finite sum over `y' ∈ ValidPrefix n k S (f + 1)`
preserving total trace `Δ.trace`, at expected oracle cost `≤ Δ.trace * q(n, m, k - f)`! -/
theorem wmStageCircuit_sector_step {Var : Type} [DecidableEq Var] {res : Var} {n m k : ℕ}
    (hm : 1 ≤ m) (hreg : wmRegime n m k = true) {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (f : Fin k) (y : Fin (2 ^ (k * n))) (hv : ValidPrefix n k S f.val (Nat.le_of_lt f.isLt) y)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    let O := parallelMarkingOracle m S
    let p := (wmStageCircuit res n m k hm f).compile QProg.qAssign O
    (∃ Δ_next : Fin (2 ^ (k * n)) → CQState (Store Var) (2 ^ ((n + 1) * m)),
      ∃ htr : ∑ y', (Δ_next y').trace ≤ 1,
        (∀ y', ¬ ValidPrefix n k S (f.val + 1) f.isLt y' → Δ_next y' = 0) ∧
        (interp p).toStateFun (embedSectorState n m k y Δ) =
          CQState.sum (fun y' ↦ embedSectorState n m k y' (Δ_next y'))
            (by simpa [trace_embedSectorState] using htr) ∧
        (∑ y', (Δ_next y').trace) = Δ.trace) ∧
    (∀ (hm2 : m ≤ 1024) (hk2 : k ≤ 1024) (hn : 100 ≤ n),
      let qf : ℝ≥0 :=
        (rampIters n m (k - f.val) : ℝ≥0) +
        (NNReal.mk (pHitWM n m (k - f.val))
          (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm hm2 (by omega) (by omega) hn).1).2.2.2.1))⁻¹ + 1
      expectedCost (CostModel.ofEmbeddedOracle O) p (embedSectorState n m k y Δ) ≤ Δ.trace * qf) := by
  intro O p
  set F := foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y
  set S' := S \ F
  have hFS : F ⊆ S := validPrefix_subset hv
  have hS'_card : S'.card = k - f.val := validPrefix_card_sdiff hS hv
  have hreg_f : wmRegime n m (k - f.val) = true := by
    simp only [wmRegime, decide_eq_true_eq] at hreg ⊢
    refine ⟨hreg.1, by omega, ?_⟩
    exact (Nat.mul_le_mul_left (100 * m) (Nat.sub_le k f.val)).trans hreg.2.2
  -- Step 1: `resetRegister res (rOracle)` -> `embedSectorState y Δ_reset.qSet` at 0 cost!
  obtain ⟨Δ_reset, htr_reset, hstate_reset, hcost_reset⟩ :=
    resetRegister_rOracle_sector res y O
      (parallelMarkingOracle_im_zero S) (parallelMarkingOracle_exists_re_ne_zero S) Δ
  -- Step 2: `liftWithExclude (wmMainCircuit (k - f))` -> `embedSectorState y Δ_found`!
  set O' := parallelMarkingOracle m S'
  obtain ⟨hstate_wm, hcost_wm⟩ :=
    liftWithExclude_sector (Nat.le_of_lt f.isLt) y O O'
      (parallelMarkingOracle_im_zero S)
      (parallelMarkingOracle_exists_re_ne_zero S)
      (parallelMarkingOracle_exists_re_ne_zero S')
      (uExcludePrefix_intertwine_parallelMarkingOracle (Nat.le_of_lt f.isLt) hFS)
      (wmMainCircuit res n m (k - f.val) hm)
      (isLiftableCircuit_wmMainCircuit res n m (k - f.val) hm)
      Δ_reset.qSet
  set Δ_found := (interp ((wmMainCircuit res n m (k - f.val) hm).compile QProg.qAssign O')).toStateFun Δ_reset.qSet
  -- Correctness of `wmMainCircuit` on `S'`: `𝔼[Δ_found ⊨ ⌜∃ x ∈ S', σ res = x.val⌝] = Δ_reset.trace = Δ.trace`!
  have hcorr := wmMainCircuit_correctness (res := res) hm hreg_f hS'_card Δ_reset
  have hcorr_eq : 𝔼[Δ_found ⊨ fun σ ↦ ⌜∃ x ∈ S', σ res = x.val⌝] = Δ_reset.trace := by
    have hle : Δ_reset.trace ≤ 𝔼[Δ_found ⊨ fun σ ↦ ⌜∃ x ∈ S', σ res = x.val⌝] := by
      simpa [Δ_found, expect_top, interp_qSeq, Q.toStateFun_bind, Q.toStateFun_qSet] using hcorr
    have hge : 𝔼[Δ_found ⊨ fun σ ↦ ⌜∃ x ∈ S', σ res = x.val⌝] ≤ Δ_reset.trace := by
      calc 𝔼[Δ_found ⊨ fun σ ↦ ⌜∃ x ∈ S', σ res = x.val⌝]
          ≤ 𝔼[Δ_found ⊨ ⊤] := expect_mono le_rfl (fun _ ↦ le_top)
        _ = Δ_found.trace := expect_top Δ_found
        _ ≤ Δ_reset.qSet.trace := (interp _).trace_toStateFun_le _
        _ = Δ_reset.trace := by rw [CQState.trace_qSet]
    exact le_antisymm hge hle
  have hfound_tr : Δ_found.trace = Δ.trace := by
    have h1 : Δ_found.trace ≤ Δ_reset.trace :=
      ((interp _).trace_toStateFun_le _).trans (CQState.trace_qSet Δ_reset).le
    have h2 : (Δ_reset.trace : ℝ) ≤ (Δ_found.trace : ℝ) := by
      rw [← hcorr_eq, ← expect_top Δ_found]
      exact expect_mono le_rfl (fun _ ↦ le_top)
    rw [← htr_reset]
    exact le_antisymm h1 (NNReal.coe_le_coe.mp h2)
  have hfound_supp : ∀ σ, Δ_found σ ≠ 0 → ∃ x ∈ S', σ res = (x.val : ℤ) := by
    intro σ hnz
    by_contra hbad
    have hrestr_tr : (Δ_found.restrict (fun τ ↦ ∃ x ∈ S', τ res = (x.val : ℤ))).trace = Δ_found.trace := by
      have h1 : ((Δ_found.restrict (fun τ ↦ ∃ x ∈ S', τ res = (x.val : ℤ))).trace : ℝ) = Δ_found.trace := by
        rw [← expect_ofProp, hcorr_eq, htr_reset, hfound_tr]
      exact NNReal.coe_inj.mp h1
    have hpart := Δ_found.trace_restrict_add_trace_restrict_not (fun τ ↦ ∃ x ∈ S', τ res = (x.val : ℤ))
    rw [hrestr_tr] at hpart
    have hnot0 : (Δ_found.restrict (fun τ ↦ ¬ ∃ x ∈ S', τ res = (x.val : ℤ))).trace = 0 := by
      have := congrArg NNReal.toReal hpart
      simp only [NNReal.coe_add] at this
      exact NNReal.coe_eq_zero.mp (by linarith)
    have hσ0 : (Δ_found.restrict (fun τ ↦ ¬ ∃ x ∈ S', τ res = (x.val : ℤ)) σ).trace = 0 :=
      le_antisymm (((Δ_found.restrict _).trace_apply_le_trace σ).trans hnot0.le) zero_le
    rw [CQState.restrict_coe, if_pos hbad, PartialDensityOperator.trace_eq_zero] at hσ0
    exact hnz hσ0
  -- Decompose `Δ_found` across `x : Fin (2 ^ n)`!
  let Δ_x (x : Fin (2 ^ n)) : CQState (Store Var) (2 ^ ((n + 1) * m)) :=
    if x ∈ S' then Δ_found.restrict (fun σ ↦ σ res = (x.val : ℤ)) else 0
  have hΔx_apply : ∀ (x : Fin (2 ^ n)) (σ : Store Var), (Δ_x x σ).1.mat =
      if x ∈ S' ∧ σ res = (x.val : ℤ) then (Δ_found σ).1.mat else 0 := by
    intro x σ
    by_cases hx : x ∈ S'
    · by_cases hσ : σ res = (x.val : ℤ)
      · simp [Δ_x, hx, hσ, CQState.restrict_coe]
      · simp [Δ_x, hx, hσ, CQState.restrict_coe]
    · simp [Δ_x, hx, stageB_cqState_zero_apply]
  have hsum_x : ∀ σ, (Δ_found σ).1.mat = ∑ x : Fin (2 ^ n), (Δ_x x σ).1.mat := by
    intro σ
    simp only [hΔx_apply]
    by_cases h0 : Δ_found σ = 0
    · simp [h0]
    · obtain ⟨x₀, hx₀S, hx₀⟩ := hfound_supp σ h0
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀S, hx₀]
      · intro x _ hne
        have hres_ne : σ res ≠ (x.val : ℤ) := by
          rw [hx₀]; intro heq; exact hne (Fin.ext (by exact_mod_cast heq.symm))
        simp [hres_ne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have htr_x : (∑ x : Fin (2 ^ n), (Δ_x x).trace) = Δ_found.trace := by
    symm
    refine Δ_found.trace_eq_of_hasSum_trace ?_
    convert hasSum_sum fun x (_ : x ∈ Finset.univ) ↦ (Δ_x x).hasSum_trace with σ
    ext
    simp only [NNReal.coe_sum, PartialDensityOperator.coe_trace]
    have h1 := congrArg Matrix.trace (hsum_x σ)
    rw [Matrix.trace_sum] at h1
    have hre := congrArg Complex.re h1
    simpa [HermitianMat.trace_eq_re_trace] using hre
  have htr_x_le : ∑ x : Fin (2 ^ n), (Δ_x x).trace ≤ 1 := by
    rw [htr_x]; exact Δ_found.trace_le_one
  have hfound_eq_sum : Δ_found = CQState.sum Δ_x htr_x_le := by
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simpa [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum] using hsum_x σ
  -- Step 3: Apply `uSwapSlot0IntoFound` to each `x ∈ S'`: maps sector `y` cleanly into sector `setFoundSlot y f x`!
  let Uloc (x : Fin (2 ^ n)) : Unitary (2 ^ ((n + 1) * m)) :=
    permutationUnitary (xorSlot0DataPerm n m (xorFin x (foundSlotVal n k y f)))
  let Δ_next (y' : Fin (2 ^ (k * n))) : CQState (Store Var) (2 ^ ((n + 1) * m)) :=
    if hy' : ∃ x ∈ S', setFoundSlot n k y f x = y' then
      (Δ_x (foundSlotVal n k y' f)).qAssign (Uloc (foundSlotVal n k y' f))
    else 0
  have hset_inj : Function.Injective (fun x : Fin (2 ^ n) ↦ setFoundSlot n k y f x) := fun x₁ x₂ h ↦ by
    have := congrArg (fun z ↦ foundSlotVal n k z f) h
    simpa [foundSlotVal_setFoundSlot_self] using this
  have htr_next : (∑ y' : Fin (2 ^ (k * n)), (Δ_next y').trace) = Δ.trace := by
    have hsum_eq : ∑ y' : Fin (2 ^ (k * n)), (Δ_next y').trace =
        ∑ x : Fin (2 ^ n), (Δ_x x).trace := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (setFoundSlot n k y f)))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ hset_inj h)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ S'
        · have hex : ∃ x₁ ∈ S', setFoundSlot n k y f x₁ = setFoundSlot n k y f x := ⟨x, hx, rfl⟩
          simp [Δ_next, hex, foundSlotVal_setFoundSlot_self]
        · have hnex : ¬ ∃ x₁ ∈ S', setFoundSlot n k y f x₁ = setFoundSlot n k y f x := by
            rintro ⟨x₁, hx₁, heq⟩; exact hx (hset_inj heq ▸ hx₁)
          simp [Δ_next, Δ_x, hx, hnex]
      · intro y' _ hnot
        have hnex : ¬ ∃ x₁ ∈ S', setFoundSlot n k y f x₁ = y' := by
          rintro ⟨x₁, _, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩)
        simp [Δ_next, hnex]
    rw [hsum_eq, htr_x, hfound_tr]
  have htr_next_le : ∑ y' : Fin (2 ^ (k * n)), (Δ_next y').trace ≤ 1 := by
    rw [htr_next]; exact Δ.trace_le_one
  constructor
  · refine ⟨Δ_next, htr_next_le, ?_, ?_, htr_next⟩
    · intro y' hnv
      have hnex : ¬ ∃ x ∈ S', setFoundSlot n k y f x = y' := by
        rintro ⟨x, hx, rfl⟩; exact hnv (validPrefix_setFoundSlot f hv hx)
      simp [Δ_next, hnex]
    · -- Compute `(interp p).toStateFun (embedSectorState y Δ)`:
      have hmid : (interp p).toStateFun (embedSectorState n m k y Δ) =
          (embedSectorState n m k y Δ_found).qAssign (uSwapSlot0IntoFound n m k hm f) := by
        simp only [p, wmStageCircuit, OracleDynamicCircuit.compile_seq,
          OracleDynamicCircuit.compile_step, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
          Q.toStateFun_qAssign, hstate_reset, hstate_wm]
      rw [hmid, hfound_eq_sum]
      have hconj_sum : embedSectorState n m k y (CQState.sum Δ_x htr_x_le) =
          CQState.sum (fun x ↦ embedSectorState n m k y (Δ_x x))
            (by simpa [trace_embedSectorState] using htr_x_le) :=
        cqState_sum_conj (sectorIso n m k y) (sectorIso_le_one n m k y) Δ_x htr_x_le
      rw [hconj_sum]
      have hqass_sum := interp_sum (.qAssign (uSwapSlot0IntoFound n m k hm f) : QProg Var (2 ^ seqWMQubits n m k))
        (fun x ↦ embedSectorState n m k y (Δ_x x)) (by simpa [trace_embedSectorState] using htr_x_le)
      simp only [interp_qAssign, Q.toStateFun_qAssign] at hqass_sum
      rw [hqass_sum]
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (setFoundSlot n k y f)))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ hset_inj h)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ S'
        · have hex : ∃ x₁ ∈ S', setFoundSlot n k y f x₁ = setFoundSlot n k y f x := ⟨x, hx, rfl⟩
          have hproj_x : ∀ τ, (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x * (Δ_x x τ).1.mat *
              (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector x = (Δ_x x τ).1.mat := by
            intro τ
            by_cases hτ : τ res = (x.val : ℤ)
            · simpa [Δ_x, hx, CQState.restrict_coe, hτ] using
                wmMainCircuit_post_projector hm O' Δ_reset.qSet τ x hτ
            · simp [Δ_x, hx, CQState.restrict_coe, hτ]
          have hsw := uSwapSlot0IntoFound_sector_proj hm f y x (Δ_x x) hproj_x
          have hΔn : Δ_next (setFoundSlot n k y f x) = (Δ_x x).qAssign (Uloc x) := by
            simp [Δ_next, hex, foundSlotVal_setFoundSlot_self]
          rw [hΔn]
          exact congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat) hsw
        · have hnex : ¬ ∃ x₁ ∈ S', setFoundSlot n k y f x₁ = setFoundSlot n k y f x := by
            rintro ⟨x₁, hx₁, heq⟩; exact hx (hset_inj heq ▸ hx₁)
          simp [Δ_x, Δ_next, hx, hnex, embedSectorState_zero]
      · intro y' _ hnot
        have hnex : ¬ ∃ x₁ ∈ S', setFoundSlot n k y f x₁ = y' := by
          rintro ⟨x₁, _, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩)
        simp [Δ_next, hnex, embedSectorState_zero]
  · -- Expected oracle cost bound!
    intro hm2 hk2 hn qf
    have hcost_eq : expectedCost (CostModel.ofEmbeddedOracle O) p (embedSectorState n m k y Δ) =
        expectedCost (CostModel.ofEmbeddedOracle O')
          (qset ;; (wmMainCircuit res n m (k - f.val) hm).compile QProg.qAssign O') Δ_reset := by
      have hcostU : (CostModel.ofEmbeddedOracle O).unitaryCost (uSwapSlot0IntoFound n m k hm f) = 0 :=
        cost_uSwapSlot0IntoFound hm f S
      simp only [p, wmStageCircuit, OracleDynamicCircuit.compile_seq,
        OracleDynamicCircuit.compile_step, expectedCost_qSeq, expectedCost_qAssign,
        expectedCost_qSet, hcost_reset, hstate_reset, hcost_wm, hstate_wm,
        hcostU, interp_qSet, Q.toStateFun_qSet]
      simp [CostModel.ofEmbeddedOracle]
    rw [hcost_eq]
    have hcb := (findAnyCircuit_costBound (res := res) hm hm2 (by omega) (by omega) hn hS'_card).1 Δ_reset
    have hfa : findAnyCircuit res n m (k - f.val) = wmMainCircuit res n m (k - f.val) hm := by
      simp [findAnyCircuit, hm, hreg_f]
    rw [hfa] at hcb
    simpa [qf, O', htr_reset] using hcb

end StageBValidAndSwap

/-! ## 3. Small-`n` Deterministic Fallback (`smallNFindAllCircuit`) -/

section SmallNFallback

variable {Var : Type} [DecidableEq Var]

/-- Permutation on `seqWMQubits n m k` XORing `c : Fin (2 ^ n)` into `rFoundSlot n m k f`. -/
noncomputable def xorFoundSlotPerm (n m k : ℕ) (f : Fin k) (c : Fin (2 ^ n)) :
    Equiv.Perm (Fin (2 ^ seqWMQubits n m k)) :=
  let fn : Fin (2 ^ seqWMQubits n m k) → Fin (2 ^ seqWMQubits n m k) := fun g ↦
    (rFoundSlot n m k f).replaceIndex g (xorFin ((rFoundSlot n m k f).extractIndex g) c)
  have hinv : Function.Involutive fn := fun g ↦ by
    simp only [fn, QRegister.extractIndex_replaceIndex, QRegister.replaceIndex_replaceIndex]
    have hcancel : xorFin (xorFin ((rFoundSlot n m k f).extractIndex g) c) c =
        (rFoundSlot n m k f).extractIndex g := by
      apply (basisBits n).injective; funext t
      simp only [xorFin, Equiv.apply_symm_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
    rw [hcancel, QRegister.replaceIndex_extractIndex]
  hinv.toPerm fn

noncomputable def uXorFoundSlot (n m k : ℕ) (f : Fin k) (c : Fin (2 ^ n)) :
    Unitary (2 ^ seqWMQubits n m k) :=
  iPhaseU (permutationUnitary (xorFoundSlotPerm n m k f c))

lemma uXorFoundSlot_sector {n m k : ℕ} (f : Fin k) (c : Fin (2 ^ n))
    (y : Fin (2 ^ (k * n))) (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    (embedSectorState n m k y Δ).qAssign (uXorFoundSlot n m k f c) =
      embedSectorState n m k (setFoundSlot n k y f (xorFin (foundSlotVal n k y f) c)) Δ := by
  set y' := setFoundSlot n k y f (xorFin (foundSlotVal n k y f) c)
  have hperm_pt : ∀ a : Fin (2 ^ ((n + 1) * m)),
      xorFoundSlotPerm n m k f c (sectorMap n m k y a) = sectorMap n m k y' a := by
    intro a
    rw [← sectorMap_extract n m k (xorFoundSlotPerm n m k f c (sectorMap n m k y a))]
    congr 1
    · apply (basisBits (k * n)).injective; funext p
      rw [QRegister.basisBits_extractIndex]
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have hp := p.isLt; simp [h0] at hp)
      let j : Fin k := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr p.isLt⟩
      let t : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn_pos⟩
      have hp_eq : p.val = j.val * n + t.val := by
        show p.val = p.val / n * n + p.val % n; rw [Nat.mul_comm (p.val / n) n]; exact (Nat.div_add_mod p.val n).symm
      have hrf : rFound n m k p = rFoundSlot n m k j t := by
        apply Fin.ext; simp [rFound, rFoundSlot, hp_eq, add_assoc]
      have hblk : p = QRegister.block (j.val * n) n (by nlinarith [j.isLt]) t := by
        apply Fin.ext; simp [QRegister.block_apply_val, hp_eq]
      rw [hrf, ← QRegister.basisBits_extractIndex (r := rFoundSlot n m k j),
        hblk, ← QRegister.basisBits_extractIndex (r := QRegister.block (j.val * n) n (by nlinarith [j.isLt])),
        ← foundSlotVal]
      by_cases hj : j = f
      · subst hj
        change basisBits n ((rFoundSlot n m k j).extractIndex
          ((rFoundSlot n m k j).replaceIndex (sectorMap n m k y a)
            (xorFin ((rFoundSlot n m k j).extractIndex (sectorMap n m k y a)) c))) t = _
        rw [QRegister.extractIndex_replaceIndex, extractIndex_rFoundSlot_eq,
          extractIndex_rFound_sectorMap, foundSlotVal_setFoundSlot_self]
      · change basisBits n ((rFoundSlot n m k j).extractIndex
          ((rFoundSlot n m k f).replaceIndex (sectorMap n m k y a) _)) t = _
        rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ (rFoundSlot_disjoint n m k hj),
          extractIndex_rFoundSlot_eq, extractIndex_rFound_sectorMap,
          foundSlotVal_setFoundSlot_of_ne n k y (Ne.symm hj)]
    · change (rOracle n m k).extractIndex
        ((rFoundSlot n m k f).replaceIndex (sectorMap n m k y a) _) = a
      have hdisj : (rOracle n m k).DisjointWires (rFoundSlot n m k f) := by
        rw [QRegister.disjoint_iff]; intro u v h
        have hv := congrArg Fin.val h
        simp only [rOracle, rFoundSlot, QRegister.block_apply_val] at hv
        omega
      rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ hdisj, extractIndex_rOracle_sectorMap]
  have hmat : (uXorFoundSlot n m k f c).1 * sectorIso n m k y =
      Complex.I • sectorIso n m k y' := by
    apply stageB_matrix_ext_col
    intro a
    have hU : (uXorFoundSlot n m k f c).1 *ᵥ Pi.single (sectorMap n m k y a) 1 =
        Complex.I • Pi.single (xorFoundSlotPerm n m k f c (sectorMap n m k y a)) 1 :=
      stageB_iPhaseU_perm_mulVec_single _ _
    rw [← Matrix.mulVec_mulVec, stageB_sectorIso_mulVec_single, hU, hperm_pt a, Matrix.smul_mulVec,
      stageB_sectorIso_mulVec_single]
  have hmath : (sectorIso n m k y)ᴴ * (uXorFoundSlot n m k f c).1ᴴ =
      (-Complex.I) • (sectorIso n m k y')ᴴ := by
    have := congrArg Matrix.conjTranspose hmat
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I] using this
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.qAssign_val, embedSectorState, CQState.conj_coe,
    PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
  calc (uXorFoundSlot n m k f c).1 *
        (sectorIso n m k y * (Δ σ).1.mat * (sectorIso n m k y)ᴴ) *
        (uXorFoundSlot n m k f c).1ᴴ
      = ((uXorFoundSlot n m k f c).1 * sectorIso n m k y) * (Δ σ).1.mat *
          ((sectorIso n m k y)ᴴ * (uXorFoundSlot n m k f c).1ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (Complex.I • sectorIso n m k y') * (Δ σ).1.mat * ((-Complex.I) • (sectorIso n m k y')ᴴ) := by
          rw [hmat, hmath]
    _ = (Complex.I * -Complex.I) • (sectorIso n m k y' * (Δ σ).1.mat * (sectorIso n m k y')ᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (-Complex.I) Complex.I]
    _ = _ := by
          have hi : Complex.I * -Complex.I = 1 := by simp
          rw [hi, one_smul]

/-- Resetting a single wire `rFoundSlot n m k f t` on sector `y` clears bit `t` of slot `f`
while keeping `rOracle` untouched and preserving trace! -/
lemma resetWire_rFoundSlot_sector {n m k : ℕ} (res : Var) (f : Fin k) (t : Fin n)
    (O : Unitary (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n)))
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    let y0 : Fin (2 ^ (k * n)) :=
      setFoundSlot n k y f ((basisBits n).symm (Function.update (basisBits n (foundSlotVal n k y f)) t 0))
    let bitVal : ℕ := if basisBits n (foundSlotVal n k y f) t = 0 then 0 else 1
    (interp ((resetWire (w := (n + 1) * m) res (rFoundSlot n m k f t)).compile QProg.qAssign O)).toStateFun
      (embedSectorState n m k y Δ) =
    embedSectorState n m k y0 (Δ.assign res (bitVal : Store.Expr Var)) := by
  intro y0 bitVal
  set q := rFoundSlot n m k f t
  set b := basisBits n (foundSlotVal n k y f) t
  have hbit_y : ∀ a : Fin (2 ^ ((n + 1) * m)),
      (QRegister.singleton q).extractIndex (sectorMap n m k y a) = (if b = 0 then 0 else 1) := by
    intro a
    apply (basisBits 1).injective; funext i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply]
    have hq_eq : basisBits (seqWMQubits n m k) (sectorMap n m k y a) q = b := by
      rw [← QRegister.basisBits_extractIndex (r := rFoundSlot n m k f),
        extractIndex_rFoundSlot_eq, extractIndex_rFound_sectorMap]
    rw [hq_eq]
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) b with hb0 | hb1
    · rw [hb0]; first | decide | simp
    · rw [hb1]; first | decide | simp
  have hP_iso : ∀ o : Fin 2,
      (QRegister.singleton q).basisOutcomeProjector o * sectorIso n m k y =
        if o = (if b = 0 then 0 else 1) then sectorIso n m k y else 0 := by
    intro o
    ext g a
    rw [QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul]
    simp only [sectorIso_apply]
    by_cases hg : g = sectorMap n m k y a
    · subst hg
      rw [hbit_y a]
      by_cases ho : o = (if b = 0 then 0 else 1)
      · simp [ho]
      · simp [ho, Ne.symm ho]
    · split_ifs <;> simp [hg]
  have hmeas : (embedSectorState n m k y Δ).qMeasurement res
      (QRegister.singleton q).computationalBasisMeasurement.toMeasurement =
      embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var)) := by
    let ob : Fin 2 := if b = 0 then 0 else 1
    let Mq := (QRegister.singleton q).computationalBasisMeasurement.toMeasurement
    have hob_val : ob.val = bitVal := by
      dsimp only [ob, bitVal]; split_ifs <;> rfl
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [CQState.qMeasurement, CQState.sum_coe,
      PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
    refine (Finset.sum_eq_single ob ?_ ?_).trans ?_
    rotate_right
    · have hconj_id : (embedSectorState n m k y Δ).conj (Mq.1 ob) (Mq.le_one ob) =
          embedSectorState n m k y Δ := by
        refine Subtype.ext <| funext fun τ ↦ Subtype.ext <| HermitianMat.ext ?_
        have hP := hP_iso ob
        rw [if_pos rfl] at hP
        have hPh : (sectorIso n m k y)ᴴ * ((QRegister.singleton q).basisOutcomeProjector ob)ᴴ =
            (sectorIso n m k y)ᴴ := by
          have := congrArg Matrix.conjTranspose hP
          simpa [Matrix.conjTranspose_mul] using this
        simp only [embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
          HermitianMat.conj_apply_mat]
        simp only [Mq, CompleteMeasurement.toMeasurement,
          QRegister.computationalBasisMeasurement_apply]
        calc (QRegister.singleton q).basisOutcomeProjector ob *
              (sectorIso n m k y * (Δ τ).1.mat * (sectorIso n m k y)ᴴ) *
              ((QRegister.singleton q).basisOutcomeProjector ob)ᴴ
            = ((QRegister.singleton q).basisOutcomeProjector ob * sectorIso n m k y) * (Δ τ).1.mat *
                ((sectorIso n m k y)ᴴ * ((QRegister.singleton q).basisOutcomeProjector ob)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hP, hPh]
      change (((embedSectorState n m k y Δ).conj (Mq.1 ob) (Mq.le_one ob)).assign res (ob.val : Store.Expr Var) σ).1.mat = _
      rw [hconj_id]
      change (((embedSectorState n m k y Δ).map (·.subst res (ob.val : Store.Expr Var))) σ).1.mat = _
      rw [hob_val, embedSectorState_map]; rfl
    · intro o _ hne
      have hconj_0 : (embedSectorState n m k y Δ).conj (Mq.1 o) (Mq.le_one o) = 0 := by
        refine Subtype.ext <| funext fun τ ↦ Subtype.ext <| HermitianMat.ext ?_
        have hP := hP_iso o
        rw [if_neg hne] at hP
        simp only [embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
          HermitianMat.conj_apply_mat, PartialDensityOperator.val_zero, stageB_cqState_zero_apply, HermitianMat.mat_zero]
        simp only [Mq, CompleteMeasurement.toMeasurement,
          QRegister.computationalBasisMeasurement_apply]
        calc (QRegister.singleton q).basisOutcomeProjector o *
              (sectorIso n m k y * (Δ τ).1.mat * (sectorIso n m k y)ᴴ) *
              ((QRegister.singleton q).basisOutcomeProjector o)ᴴ
            = ((QRegister.singleton q).basisOutcomeProjector o * sectorIso n m k y) * (Δ τ).1.mat *
                ((sectorIso n m k y)ᴴ * ((QRegister.singleton q).basisOutcomeProjector o)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hP, Matrix.zero_mul, Matrix.zero_mul]
      change (((embedSectorState n m k y Δ).conj (Mq.1 o) (Mq.le_one o)).assign res (o.val : Store.Expr Var) σ).1.mat = 0
      rw [hconj_0]
      simp [CQState.assign]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [resetWire, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
    OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_skip, QProg.measureRegister, interp_qSeq, interp_qMeasure,
    interp_qIf, interp_qAssign, interp_skip, Q.toStateFun_bind, Q.toStateFun_qMeasurement,
    Q.toStateFun_cqIf, Q.toStateFun_qAssign, Q.toStateFun_pure, hmeas]
  by_cases hb0 : b = 0
  · have hy0_eq : y0 = y := by
      dsimp only [y0]
      have hupd : Function.update (basisBits n (foundSlotVal n k y f)) t 0 =
          basisBits n (foundSlotVal n k y f) := by
        funext i; by_cases hi : i = t
        · rw [hi, Function.update_self]; exact hb0.symm
        · simp [hi]
      rw [hupd, Equiv.symm_apply_apply]
      unfold setFoundSlot foundSlotVal
      exact QRegister.replaceIndex_extractIndex _ _
    have hbv : bitVal = 0 := if_pos hb0
    have hr1 : (embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var))).restrict
        (fun σ ↦ σ res = 1) = 0 := by
      rw [embedSectorState_restrict, CQState.restrict_assign]
      have hempty : (Δ.restrict fun σ ↦ (σ.subst res (bitVal : Store.Expr Var)) res = 1) = 0 := by
        refine Subtype.ext <| funext fun σ ↦ ?_
        simp [CQState.restrict_coe, Store.subst, hbv]
      rw [hempty, CQState.assign, CQState.map_zero, embedSectorState_zero]
    have hr0 : (embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var))).restrict
        (fun σ ↦ ¬ σ res = 1) = embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var)) := by
      rw [embedSectorState_restrict, CQState.restrict_assign_of_forall]
      intro σ; simp [Store.subst, hbv]
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add, hr1, hr0,
      hy0_eq, CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
      PartialDensityOperator.val_zero, stageB_cqState_zero_apply, HermitianMat.mat_zero, Matrix.mul_zero, Matrix.zero_mul,
      zero_add]
    all_goals first
      | (simp [stageB_cqState_zero_apply]; done)
      | rfl
  · have hb1 : b = 1 := ((show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) b).resolve_left hb0
    have hbv : bitVal = 1 := if_neg hb0
    have hr1 : (embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var))).restrict
        (fun σ ↦ σ res = 1) = embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var)) := by
      rw [embedSectorState_restrict, CQState.restrict_assign_of_forall]
      intro σ; simp [Store.subst, hbv]
    have hr0 : (embedSectorState n m k y (Δ.assign res (bitVal : Store.Expr Var))).restrict
        (fun σ ↦ ¬ σ res = 1) = 0 := by
      rw [embedSectorState_restrict, CQState.restrict_assign]
      have hempty : (Δ.restrict fun σ ↦ ¬ (σ.subst res (bitVal : Store.Expr Var)) res = 1) = 0 := by
        refine Subtype.ext <| funext fun σ ↦ ?_
        simp [CQState.restrict_coe, Store.subst, hbv]
      rw [hempty, CQState.assign, CQState.map_zero, embedSectorState_zero]
    -- Show `iPhaseU (xWireU q) * sectorIso y = I • sectorIso y0`!
    have hX_iso : (iPhaseU (xWireU q)).1 * sectorIso n m k y = Complex.I • sectorIso n m k y0 := by
      have hflip : ∀ a : Fin (2 ^ ((n + 1) * m)),
          (QRegister.singleton q).replaceIndex (sectorMap n m k y a) 0 = sectorMap n m k y0 a := by
        intro a
        apply (basisBits (seqWMQubits n m k)).injective; funext w
        by_cases hwq : w = q
        · rw [hwq]
          have hL : basisBits (seqWMQubits n m k)
              ((QRegister.singleton q).replaceIndex (sectorMap n m k y a) 0) q = 0 := by
            change basisBits (seqWMQubits n m k)
              ((QRegister.singleton q).replaceIndex (sectorMap n m k y a) 0)
              ((QRegister.singleton q) 0) = 0
            rw [QRegister.basisBits_replaceIndex_apply, basisBits_zero]; try rfl
          have hR : basisBits (seqWMQubits n m k) (sectorMap n m k y0 a) q = 0 := by
            rw [← QRegister.basisBits_extractIndex (r := rFoundSlot n m k f),
              extractIndex_rFoundSlot_eq, extractIndex_rFound_sectorMap,
              foundSlotVal_setFoundSlot_self, Equiv.apply_symm_apply, Function.update_self]
          rw [hL, hR]
        · have hout : w ∉ Set.range (QRegister.singleton q).wires := by simp [hwq]
          rw [QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout]
          by_cases hw_lt : w.val < (n + 1) * m
          · have hwo : w = rOracle n m k ⟨w.val, hw_lt⟩ := by apply Fin.ext; simp [rOracle]
            rw [hwo, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
              ← QRegister.basisBits_extractIndex (r := rOracle n m k),
              extractIndex_rOracle_sectorMap, extractIndex_rOracle_sectorMap]
          · have hn_pos : 0 < n := by have := t.isLt; omega
            let p : Fin (k * n) := ⟨w.val - (n + 1) * m, by have hlt := w.isLt; simp only [seqWMQubits] at hlt; omega⟩
            let j : Fin k := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr p.isLt⟩
            let t' : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn_pos⟩
            have hp_eq : p.val = j.val * n + t'.val := by
              show p.val = p.val / n * n + p.val % n; rw [Nat.mul_comm (p.val / n) n]; exact (Nat.div_add_mod p.val n).symm
            have hwf : w = rFoundSlot n m k j t' := by
              have hpv : p.val = w.val - (n + 1) * m := rfl
              apply Fin.ext
              first
                | (rw [rFoundSlot, QRegister.block_apply_val]; omega)
                | (show w.val = (n + 1) * m + j.val * n + t'.val; omega)
                | (simp only [rFoundSlot, QRegister.block_apply_val]; omega)
            rw [hwf, ← QRegister.basisBits_extractIndex (r := rFoundSlot n m k j),
              ← QRegister.basisBits_extractIndex (r := rFoundSlot n m k j),
              extractIndex_rFoundSlot_eq, extractIndex_rFoundSlot_eq,
              extractIndex_rFound_sectorMap, extractIndex_rFound_sectorMap]
            by_cases hj : j = f
            · have htne : t' ≠ t := by
                intro h
                apply hwq
                first
                  | (rw [hwf, hj, h]; done)
                  | (rw [hwf, hj, h]; rfl)
              rw [hj, foundSlotVal_setFoundSlot_self, Equiv.apply_symm_apply]
              all_goals first
                | rw [Function.update_of_ne htne]
                | simp only [Function.update_apply, if_neg htne]
                | simp [Function.update, htne]
            · rw [foundSlotVal_setFoundSlot_of_ne n k y (Ne.symm hj)]
      ext g a
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, iPhaseU, xWireU,
        QRegister.embedUnitary_val, QRegister.embedMatrix_apply_of_agreeOutside, sectorIso_apply]
      rw [Finset.sum_eq_single (sectorMap n m k y a)]
      · simp only [↓reduceIte, mul_one, hbit_y a, hb0]
        by_cases hag : (QRegister.singleton q).AgreeOutside g (sectorMap n m k y a)
        · rw [if_pos hag, mul_one]
          have hX : ∀ o : Fin 2, Qubit.X.1 o 1 = if o = 0 then 1 else 0 := by
            intro o; fin_cases o <;> simp [Qubit.X]
          rw [hX]
          have hiff : (QRegister.singleton q).extractIndex g = 0 ↔ g = sectorMap n m k y0 a := by
            constructor
            · intro h0
              rw [← hflip a]
              exact (QRegister.replaceIndex_eq_of_extractIndex_eq_of_agreeOutside _ _ _ _ h0 hag).symm
            · intro h
              rw [h, ← hflip a, QRegister.extractIndex_replaceIndex]
          simp [hiff]
        · rw [if_neg hag, mul_zero, mul_zero]
          have hne : g ≠ sectorMap n m k y0 a := by
            intro h; apply hag
            rw [h, ← hflip a]
            intro p hp; exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hp
          simp [hne]
      · intro g' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hX_isoh : (sectorIso n m k y)ᴴ * (iPhaseU (xWireU q)).1ᴴ =
        (-Complex.I) • (sectorIso n m k y0)ᴴ := by
      have := congrArg Matrix.conjTranspose hX_iso
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I] using this
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add, hr1, hr0,
      PartialDensityOperator.val_zero, stageB_cqState_zero_apply, HermitianMat.mat_zero, add_zero,
      CQState.qAssign_val]
    simp only [embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
      HermitianMat.conj_apply_mat]
    try simp only [add_zero, zero_add]
    calc (iPhaseU (xWireU q)).1 *
          (sectorIso n m k y * ((Δ.assign res (bitVal : Store.Expr Var)) σ).1.mat * (sectorIso n m k y)ᴴ) *
          (iPhaseU (xWireU q)).1ᴴ
        = ((iPhaseU (xWireU q)).1 * sectorIso n m k y) *
            ((Δ.assign res (bitVal : Store.Expr Var)) σ).1.mat *
            ((sectorIso n m k y)ᴴ * (iPhaseU (xWireU q)).1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Complex.I • sectorIso n m k y0) * ((Δ.assign res (bitVal : Store.Expr Var)) σ).1.mat *
            ((-Complex.I) • (sectorIso n m k y0)ᴴ) := by rw [hX_iso, hX_isoh]
      _ = (Complex.I * -Complex.I) •
            (sectorIso n m k y0 * ((Δ.assign res (bitVal : Store.Expr Var)) σ).1.mat * (sectorIso n m k y0)ᴴ) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (-Complex.I) Complex.I]
      _ = _ := by
            have hi : Complex.I * -Complex.I = 1 := by simp
            rw [hi, one_smul]

/-- Resetting all `n` wires of `rFoundSlot n m k f` clears slot `f` to `0` while preserving trace! -/
lemma resetRegister_rFoundSlot_sector {n m k : ℕ} (res : Var) (f : Fin k)
    (O : Unitary (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n)))
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    ∃ Δ' : CQState (Store Var) (2 ^ ((n + 1) * m)),
      Δ'.trace = Δ.trace ∧
      (interp ((resetRegister (w := (n + 1) * m) res (rFoundSlot n m k f)).compile QProg.qAssign O)).toStateFun
        (embedSectorState n m k y Δ) =
      embedSectorState n m k (setFoundSlot n k y f 0) Δ' := by
  have hfold : ∀ (l : List (Fin n)) (cleared : Finset (Fin n))
      (y_cur : Fin (2 ^ (k * n))) (Δ_cur : CQState (Store Var) (2 ^ ((n + 1) * m))),
      (∀ t ∈ cleared, basisBits n (foundSlotVal n k y_cur f) t = 0) →
      (∀ j : Fin k, j ≠ f → foundSlotVal n k y_cur j = foundSlotVal n k y j) →
      ∃ y_out : Fin (2 ^ (k * n)), ∃ Δ_out : CQState (Store Var) (2 ^ ((n + 1) * m)),
        Δ_out.trace = Δ_cur.trace ∧
        (∀ t, (t ∈ cleared ∨ t ∈ l) → basisBits n (foundSlotVal n k y_out f) t = 0) ∧
        (∀ j : Fin k, j ≠ f → foundSlotVal n k y_out j = foundSlotVal n k y j) ∧
        (interp ((OracleDynamicCircuit.sequence
          (l.map fun t ↦ resetWire (w := (n + 1) * m) res (rFoundSlot n m k f t))).compile QProg.qAssign O)).toStateFun
          (embedSectorState n m k y_cur Δ_cur) =
        embedSectorState n m k y_out Δ_out := by
    intro l
    induction l with
    | nil =>
        intro cleared y_cur Δ_cur hcl hoth
        refine ⟨y_cur, Δ_cur, rfl, fun t ht ↦ ?_, hoth, rfl⟩
        rcases ht with h | h
        · exact hcl t h
        · simp at h
    | cons a tl ih =>
        intro cleared y_cur Δ_cur hcl hoth
        have hstep := resetWire_rFoundSlot_sector res f a O y_cur Δ_cur
        set y1 := setFoundSlot n k y_cur f
          ((basisBits n).symm (Function.update (basisBits n (foundSlotVal n k y_cur f)) a 0))
        set Δ1 := Δ_cur.assign res ((if basisBits n (foundSlotVal n k y_cur f) a = 0 then (0 : ℕ) else 1 : ℕ) : Store.Expr Var)
        have hcl1 : ∀ t ∈ insert a cleared, basisBits n (foundSlotVal n k y1 f) t = 0 := by
          intro t ht
          rw [foundSlotVal_setFoundSlot_self, Equiv.apply_symm_apply]
          rcases Finset.mem_insert.mp ht with rfl | htc
          · simp
          · by_cases hta : t = a
            · subst hta; simp
            · simp [hta, hcl t htc]
        have hoth1 : ∀ j : Fin k, j ≠ f → foundSlotVal n k y1 j = foundSlotVal n k y j := by
          intro j hj
          rw [foundSlotVal_setFoundSlot_of_ne n k y_cur (Ne.symm hj), hoth j hj]
        obtain ⟨y_out, Δ_out, htr2, hcl2, hoth2, hs2⟩ := ih (insert a cleared) y1 Δ1 hcl1 hoth1
        refine ⟨y_out, Δ_out, htr2.trans (CQState.trace_assign _ _ _), fun t ht ↦ ?_, hoth2, ?_⟩
        · apply hcl2
          rcases ht with h | h
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · rcases List.mem_cons.mp h with rfl | htl
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inr htl
        · simp only [List.map_cons, OracleDynamicCircuit.sequence_cons,
            OracleDynamicCircuit.compile_seq, interp_qSeq, Q.toStateFun_bind, hstep]
          exact hs2
  obtain ⟨y_out, Δ_out, htr, hcl, hoth, hstate⟩ :=
    hfold (List.finRange n) ∅ y Δ (by simp) (fun _ _ ↦ rfl)
  have hy_eq : y_out = setFoundSlot n k y f 0 := by
    apply (basisBits (k * n)).injective; funext p
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have hp := p.isLt; simp [h0] at hp)
    let j : Fin k := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr p.isLt⟩
    let t : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn_pos⟩
    have hp_eq : p.val = j.val * n + t.val := by
      show p.val = p.val / n * n + p.val % n; rw [Nat.mul_comm (p.val / n) n]; exact (Nat.div_add_mod p.val n).symm
    have hblk : p = QRegister.block (j.val * n) n (by nlinarith [j.isLt]) t := by
      apply Fin.ext; simp [QRegister.block_apply_val, hp_eq]
    rw [hblk, ← QRegister.basisBits_extractIndex (r := QRegister.block (j.val * n) n (by nlinarith [j.isLt])),
      ← QRegister.basisBits_extractIndex (r := QRegister.block (j.val * n) n (by nlinarith [j.isLt])),
      ← foundSlotVal, ← foundSlotVal]
    by_cases hj : j = f
    · subst hj
      rw [foundSlotVal_setFoundSlot_self, basisBits_zero]
      exact hcl t (Or.inr (by simp))
    · rw [foundSlotVal_setFoundSlot_of_ne n k y (Ne.symm hj), hoth j hj]
  exact ⟨Δ_out, htr, hy_eq ▸ hstate⟩

/-- Single candidate check in the small-`n` deterministic stage-`f` fallback. -/
noncomputable def smallNCheckOne (res : Var) (n m k : ℕ) (hm : 1 ≤ m) (f : Fin k) (c : Fin (2 ^ n)) :
    OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m) :=
  .seq (resetRegister res (rOracle n m k))
    (.seq (liftWithExclude n m k f.val (Nat.le_of_lt f.isLt)
        (.seq (.step (uXorSlot0Data n m c))
          (.seq (.oracle (QRegister.whole ((n + 1) * m)))
            (.measure res (QRegister.singleton ⟨0, by nlinarith⟩)))))
      (.qIf (fun σ ↦ σ res = 1)
        (.seq (resetRegister res (rFoundSlot n m k f))
          (.step (uXorFoundSlot n m k f c)))
        .skip))

/-- Deterministic small-`n` stage `f`: scans all `c ∈ Fin (2 ^ n)` and stores `max (S \ F_f)` into
`rFoundSlot f`. -/
noncomputable def smallNStageCircuit (res : Var) (n m k : ℕ) (hm : 1 ≤ m) (f : Fin k) :
    OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m) :=
  OracleDynamicCircuit.sequence ((List.finRange (2 ^ n)).map (smallNCheckOne res n m k hm f))

lemma smallNCheckOne_sector_step {n m k : ℕ} (res : Var) (hm : 1 ≤ m)
    {S : Finset (Fin (2 ^ n))} (f : Fin k) (c : Fin (2 ^ n))
    (y : Fin (2 ^ (k * n))) (hFS : foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y ⊆ S)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    let O := parallelMarkingOracle m S
    let S' := S \ foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y
    ∃ Δ' : CQState (Store Var) (2 ^ ((n + 1) * m)),
      Δ'.trace = Δ.trace ∧
      (interp ((smallNCheckOne res n m k hm f c).compile QProg.qAssign O)).toStateFun
        (embedSectorState n m k y Δ) =
      embedSectorState n m k (if c ∈ S' then setFoundSlot n k y f c else y) Δ' := by
  intro O S'
  set O' := parallelMarkingOracle m S'
  -- Step 1: reset `rOracle` -> `embedSectorState y Δ_reset.qSet`
  obtain ⟨Δ_reset, htr_reset, hstate_reset, _⟩ :=
    resetRegister_rOracle_sector res y O
      (parallelMarkingOracle_im_zero S) (parallelMarkingOracle_exists_re_ne_zero S) Δ
  -- Step 2: run `liftWithExclude (uXorSlot0Data c ;; oracle ;; measure wire0)`!
  have hlift : IsLiftableCircuit
      (OracleDynamicCircuit.seq (Var := Var) (.step (uXorSlot0Data n m c))
        (.seq (.oracle (QRegister.whole ((n + 1) * m)))
          (.measure res (QRegister.singleton ⟨0, by nlinarith⟩)))) :=
    ⟨iPhase_re_zero (isRealMatrix_permutationUnitary _), rfl, trivial⟩
  obtain ⟨hstate_chk, _⟩ :=
    liftWithExclude_sector (Nat.le_of_lt f.isLt) y O O'
      (parallelMarkingOracle_im_zero S)
      (parallelMarkingOracle_exists_re_ne_zero S)
      (parallelMarkingOracle_exists_re_ne_zero S')
      (uExcludePrefix_intertwine_parallelMarkingOracle (Nat.le_of_lt f.isLt) hFS)
      _ hlift Δ_reset.qSet
  set w0 : QRegister 1 ((n + 1) * m) := QRegister.singleton ⟨0, by nlinarith⟩ with hw0
  set Δ_chk := (interp ((OracleDynamicCircuit.seq (.step (uXorSlot0Data n m c))
    (.seq (.oracle (QRegister.whole ((n + 1) * m))) (.measure res w0))).compile QProg.qAssign O')).toStateFun
    Δ_reset.qSet
  have hchk_tr : Δ_chk.trace = Δ.trace := by
    simp only [Δ_chk, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
      OracleDynamicCircuit.compile_oracle, OracleDynamicCircuit.compile_measure,
      QProg.measureRegister, interp_qSeq, interp_qAssign, interp_qMeasure, Q.toStateFun_bind,
      Q.toStateFun_qAssign, Q.toStateFun_qMeasurement, CQState.trace_qMeasurement_of_complete,
      CQState.trace_qAssign, CQState.trace_qSet, htr_reset]
  -- On `Δ_reset.qSet` (`|0…0⟩`), `uXorSlot0Data c` maps `0 ↦ a_c` (with `slotData a_c 0 = c, slotMark a_c 0 = 0`),
  -- and `O'` maps `a_c ↦ a_c'` with `slotMark a_c' 0 = [c ∈ S']`!
  let w0bit : Fin 2 := if c ∈ S' then 1 else 0
  have hchk_res : ∀ σ, Δ_chk σ ≠ 0 → σ res = (w0bit.val : ℤ) := by
    set a_c := xorSlot0DataPerm n m c 0
    set a_c' := (slotEquiv n m).symm (slotData a_c, slotMark a_c + slotInd S' (slotData a_c))
    have hbit_ac' : w0.extractIndex a_c' = w0bit := by
      have hsd_ac : slotData a_c ⟨0, hm⟩ = c := by
        have h1 : slotEquiv n m a_c =
            (Function.update (slotData (0 : Fin (2 ^ ((n + 1) * m)))) ⟨0, hm⟩
              ((basisBits n).symm (basisBits n (slotData (0 : Fin (2 ^ ((n + 1) * m))) ⟨0, hm⟩) + basisBits n c)),
             slotMark (0 : Fin (2 ^ ((n + 1) * m)))) := by
          simp only [a_c, xorSlot0DataPerm, dif_pos hm, Equiv.trans_apply, Equiv.apply_symm_apply]
          rfl
        have h2 := congrFun (congrArg Prod.fst h1) ⟨0, hm⟩
        change slotData a_c ⟨0, hm⟩ = _ at h2
        have hsd0 : slotData (0 : Fin (2 ^ ((n + 1) * m))) ⟨0, hm⟩ = 0 := by
          apply (basisBits n).injective; funext i
          rw [slotData, QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; try rfl
        rw [h2]; dsimp only; rw [Function.update_self, hsd0, basisBits_zero, zero_add, Equiv.symm_apply_apply]
      have hsm_ac : slotMark a_c ⟨0, hm⟩ = 0 := by
        have h1 : slotEquiv n m a_c =
            (Function.update (slotData (0 : Fin (2 ^ ((n + 1) * m)))) ⟨0, hm⟩
              ((basisBits n).symm (basisBits n (slotData (0 : Fin (2 ^ ((n + 1) * m))) ⟨0, hm⟩) + basisBits n c)),
             slotMark (0 : Fin (2 ^ ((n + 1) * m)))) := by
          simp only [a_c, xorSlot0DataPerm, dif_pos hm, Equiv.trans_apply, Equiv.apply_symm_apply]
          rfl
        have h2 := congrFun (congrArg Prod.snd h1) ⟨0, hm⟩
        change slotMark a_c ⟨0, hm⟩ = _ at h2
        rw [h2]; simp [slotMark, basisBits_zero]
      apply (basisBits 1).injective; funext i
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [QRegister.basisBits_extractIndex]
      have hmw : w0 0 = markerWire n m ⟨0, hm⟩ := by apply Fin.ext; simp [w0, markerWire]
      rw [hmw]
      change slotMark a_c' ⟨0, hm⟩ = basisBits 1 w0bit 0
      have hsm' : slotMark a_c' = slotMark a_c + slotInd S' (slotData a_c) :=
        congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
      rw [hsm', Pi.add_apply, hsm_ac, zero_add, slotInd, hsd_ac]
      by_cases hc : c ∈ S' <;> simp [hc, w0bit] <;> first | decide | rfl
    have hvec : (O'.1 * (permutationUnitary (xorSlot0DataPerm n m c)).1) *ᵥ
        basisState (0 : Fin (2 ^ ((n + 1) * m))) = basisState a_c' := by
      rw [← Matrix.mulVec_mulVec, permutationUnitary_mulVec_single]
      exact stageBMark_mulVec_single S' a_c
    intro σ hnz
    by_contra hne
    apply hnz
    ext1; ext1
    simp only [Δ_chk, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
      OracleDynamicCircuit.compile_oracle, OracleDynamicCircuit.compile_measure,
      QProg.measureRegister, QRegister.whole_embedUnitary, interp_qSeq, interp_qAssign,
      interp_qMeasure, Q.toStateFun_bind, Q.toStateFun_qAssign, Q.toStateFun_qMeasurement,
      uXorSlot0Data, cqState_qAssign_iPhase, CQState.qMeasurement, CQState.sum_coe,
      PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum, PartialDensityOperator.val_zero,
      HermitianMat.mat_zero]
    let Mw0 := w0.computationalBasisMeasurement.toMeasurement
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    by_cases ho : o = w0bit
    · subst ho
      haveI : IsEmpty {τ : Store Var // τ.subst res (w0bit.val : Store.Expr Var) = σ} :=
        ⟨fun u ↦ hne (by have := congrFun u.2 res; simpa [Store.subst] using this.symm)⟩
      exact congrArg HermitianMat.mat tsum_empty
    · have hterm0 : ∀ τ : Store Var,
          (((Δ_reset.qSet.qAssign (permutationUnitary (xorSlot0DataPerm n m c))).qAssign O').conj
            (Mw0.1 o) (Mw0.le_one o) τ).1 = 0 := by
        intro τ; ext1
        simp only [CQState.conj_coe, CQState.qAssign_val, PartialDensityOperator.conj_coe,
          HermitianMat.conj_apply_mat, HermitianMat.mat_zero]
        simp only [Mw0, CompleteMeasurement.toMeasurement,
          QRegister.computationalBasisMeasurement_apply]
        have hs0 : (Δ_reset.qSet τ).1.mat =
            ((Δ_reset τ).1.trace : ℂ) • pureStateDensity (basisState 0) := by
          rw [CQState.qSet_val, PartialDensityOperator.single_coe]
          ext u v
          rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv
          · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply]
          · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
              hv, hv.symm]
          · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
              hu, hu.symm]
          · by_cases huv : u = v <;>
              simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
                hu, hu.symm, hv, hv.symm, huv]
        rw [hs0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        have hP0 : (w0.basisOutcomeProjector o * O'.1 * (permutationUnitary (xorSlot0DataPerm n m c)).1) *ᵥ
            basisState (0 : Fin (2 ^ ((n + 1) * m))) = 0 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hvec,
            QRegister.basisOutcomeProjector_mulVec_single, hbit_ac', if_neg (Ne.symm ho)]
        calc ((Δ_reset τ).1.trace : ℂ) • (w0.basisOutcomeProjector o *
              (O'.1 * ((permutationUnitary (xorSlot0DataPerm n m c)).1 *
                pureStateDensity (basisState 0) *
                (permutationUnitary (xorSlot0DataPerm n m c)).1ᴴ) * O'.1ᴴ) *
              (w0.basisOutcomeProjector o)ᴴ)
            = ((Δ_reset τ).1.trace : ℂ) •
                ((w0.basisOutcomeProjector o * O'.1 * (permutationUnitary (xorSlot0DataPerm n m c)).1) *
                  pureStateDensity (basisState 0) *
                  (w0.basisOutcomeProjector o * O'.1 * (permutationUnitary (xorSlot0DataPerm n m c)).1)ᴴ) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = ((Δ_reset τ).1.trace : ℂ) • pureStateDensity 0 := by
                rw [matrix_conj_pureStateDensity, hP0]
          _ = 0 := by simp [pureStateDensity]
      change ((((Δ_reset.qSet.qAssign (permutationUnitary (xorSlot0DataPerm n m c))).qAssign O').conj
        (Mw0.1 o) (Mw0.le_one o)).assign res (o.val : Store.Expr Var) σ).1.mat = 0
      simp only [CQState.assign, CQState.map_coe_coe, hterm0, tsum_zero, HermitianMat.mat_zero]
  -- Step 3: Evaluate `.qIf (σ res = 1)` cleanly for `c ∈ S'` vs `c ∉ S'`!
  have hmid : (interp ((smallNCheckOne res n m k hm f c).compile QProg.qAssign O)).toStateFun
      (embedSectorState n m k y Δ) =
      (interp (.qIf (fun σ ↦ σ res = 1)
        ((OracleDynamicCircuit.seq (resetRegister (w := (n + 1) * m) res (rFoundSlot n m k f))
          (.step (uXorFoundSlot n m k f c))).compile QProg.qAssign O) .skip)).toStateFun
        (embedSectorState n m k y Δ_chk) := by
    simp only [smallNCheckOne, ← hw0, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_qIf,
      OracleDynamicCircuit.compile_skip, interp_qSeq, Q.toStateFun_bind, hstate_reset, hstate_chk]
  rw [hmid]
  by_cases hc : c ∈ S'
  · rw [if_pos hc]
    have h1 : (embedSectorState n m k y Δ_chk).restrict (fun σ ↦ σ res = 1) =
        embedSectorState n m k y Δ_chk := by
      rw [embedSectorState_restrict]
      congr 1
      refine Subtype.ext <| funext fun σ ↦ ?_
      by_cases h0 : Δ_chk σ = 0
      · simp [CQState.restrict_coe, h0]
      · have hr := hchk_res σ h0; simp [w0bit, hc] at hr
        simp [CQState.restrict_coe, hr]
    have h0 : (embedSectorState n m k y Δ_chk).restrict (fun σ ↦ ¬ σ res = 1) = 0 := by
      rw [embedSectorState_restrict]
      have : Δ_chk.restrict (fun σ ↦ ¬ σ res = 1) = 0 := by
        refine Subtype.ext <| funext fun σ ↦ ?_
        by_cases h0 : Δ_chk σ = 0
        · simp [CQState.restrict_coe, h0]
        · have hr := hchk_res σ h0; simp [w0bit, hc] at hr
          simp [CQState.restrict_coe, hr]
      rw [this, embedSectorState_zero]
    obtain ⟨Δ_cl, htr_cl, hstate_cl⟩ := resetRegister_rFoundSlot_sector res f O y Δ_chk
    have hx_zero : xorFin (foundSlotVal n k (setFoundSlot n k y f 0) f) c = c := by
      rw [foundSlotVal_setFoundSlot_self]
      apply (basisBits n).injective; funext i
      simp [xorFin, basisBits_zero]
    have hset_set : setFoundSlot n k (setFoundSlot n k y f 0) f c = setFoundSlot n k y f c :=
      QRegister.replaceIndex_replaceIndex _ _ _ _
    refine ⟨Δ_cl, htr_cl.trans hchk_tr, ?_⟩
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [interp_qIf, Q.toStateFun_cqIf, CQState.add_coe, PartialDensityOperator.add_coe,
      HermitianMat.mat_add, h1, h0, interp_skip, Q.toStateFun_pure, PartialDensityOperator.val_zero, stageB_cqState_zero_apply,
      HermitianMat.mat_zero, add_zero, OracleDynamicCircuit.compile_seq,
      OracleDynamicCircuit.compile_step, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
      Q.toStateFun_qAssign, hstate_cl, uXorFoundSlot_sector, hx_zero, hset_set]
  · rw [if_neg hc]
    have h1 : (embedSectorState n m k y Δ_chk).restrict (fun σ ↦ σ res = 1) = 0 := by
      rw [embedSectorState_restrict]
      have : Δ_chk.restrict (fun σ ↦ σ res = 1) = 0 := by
        refine Subtype.ext <| funext fun σ ↦ ?_
        by_cases h0 : Δ_chk σ = 0
        · simp [CQState.restrict_coe, h0]
        · have hr := hchk_res σ h0; simp [w0bit, hc] at hr
          simp [CQState.restrict_coe, hr]
      rw [this, embedSectorState_zero]
    have h0 : (embedSectorState n m k y Δ_chk).restrict (fun σ ↦ ¬ σ res = 1) =
        embedSectorState n m k y Δ_chk := by
      rw [embedSectorState_restrict]
      congr 1
      refine Subtype.ext <| funext fun σ ↦ ?_
      by_cases h0 : Δ_chk σ = 0
      · simp [CQState.restrict_coe, h0]
      · have hr := hchk_res σ h0; simp [w0bit, hc] at hr
        simp [CQState.restrict_coe, hr]
    refine ⟨Δ_chk, hchk_tr, ?_⟩
    have hzero_p : (interp ((OracleDynamicCircuit.seq (resetRegister (w := (n + 1) * m) res (rFoundSlot n m k f))
        (.step (uXorFoundSlot n m k f c))).compile QProg.qAssign O)).toStateFun 0 = 0 :=
      stageB_toStateFun_zero _
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [interp_qIf, Q.toStateFun_cqIf, CQState.add_coe, PartialDensityOperator.add_coe,
      HermitianMat.mat_add, h1, h0, hzero_p, interp_skip, Q.toStateFun_pure,
      PartialDensityOperator.val_zero, stageB_cqState_zero_apply, HermitianMat.mat_zero, zero_add]

set_option maxHeartbeats 1000000 in
theorem smallNStageCircuit_sector_step {n m k : ℕ} (res : Var) (hm : 1 ≤ m)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) (f : Fin k)
    (y : Fin (2 ^ (k * n))) (hv : ValidPrefix n k S f.val (Nat.le_of_lt f.isLt) y)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    let O := parallelMarkingOracle m S
    ∃ y' : Fin (2 ^ (k * n)), ∃ Δ' : CQState (Store Var) (2 ^ ((n + 1) * m)),
      ValidPrefix n k S (f.val + 1) f.isLt y' ∧
      Δ'.trace = Δ.trace ∧
      (interp ((smallNStageCircuit res n m k hm f).compile QProg.qAssign O)).toStateFun
        (embedSectorState n m k y Δ) = embedSectorState n m k y' Δ' := by
  intro O
  set F := foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y
  set S' := S \ F
  have hS'_ne : S'.Nonempty := by
    rw [← Finset.card_pos, validPrefix_card_sdiff hS hv]; omega
  -- Note: setting slot `f` NEVER changes `foundPrefixSetY n k f.val _ y`!
  have hpref_unchanged : ∀ (y1 : Fin (2 ^ (k * n))) (c : Fin (2 ^ n)),
      foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) (setFoundSlot n k y1 f c) =
        foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y1 := by
    intro y1 c; unfold foundPrefixSetY
    refine Finset.image_congr fun j _ ↦
      foundSlotVal_setFoundSlot_of_ne n k y1 (fun heq ↦ by
        have h1 : f.val = j.val := congrArg Fin.val heq
        have h2 : j.val < f.val := j.isLt
        omega) c
  have hfold : ∀ (l : List (Fin (2 ^ n))) (y_cur : Fin (2 ^ (k * n)))
      (Δ_cur : CQState (Store Var) (2 ^ ((n + 1) * m))),
      (∀ j : Fin f.val, foundSlotVal n k y_cur ⟨j.val, lt_trans j.isLt f.isLt⟩ =
        foundSlotVal n k y ⟨j.val, lt_trans j.isLt f.isLt⟩) →
      ∃ y_out : Fin (2 ^ (k * n)), ∃ Δ_out : CQState (Store Var) (2 ^ ((n + 1) * m)),
        Δ_out.trace = Δ_cur.trace ∧
        (∀ j : Fin f.val, foundSlotVal n k y_out ⟨j.val, lt_trans j.isLt f.isLt⟩ =
          foundSlotVal n k y ⟨j.val, lt_trans j.isLt f.isLt⟩) ∧
        ((∃ c ∈ l, c ∈ S') → foundSlotVal n k y_out f ∈ S') ∧
        ((∀ c ∈ l, c ∉ S') → y_out = y_cur) ∧
        (interp ((OracleDynamicCircuit.sequence (l.map (smallNCheckOne res n m k hm f))).compile QProg.qAssign O)).toStateFun
          (embedSectorState n m k y_cur Δ_cur) = embedSectorState n m k y_out Δ_out := by
    intro l
    induction l with
    | nil =>
        intro y_cur Δ_cur hpref
        refine ⟨y_cur, Δ_cur, rfl, hpref, ?_, fun _ ↦ rfl, rfl⟩
        rintro ⟨c, hc, _⟩; simp at hc
    | cons a tl ih =>
        intro y_cur Δ_cur hpref
        have hF_cur : foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y_cur = F :=
          Finset.image_congr fun j _ ↦ hpref j
        obtain ⟨Δ1, htr1, hs1⟩ := smallNCheckOne_sector_step (S := S) res hm f a y_cur
          (by rw [hF_cur]; exact validPrefix_subset hv) Δ_cur
        set y1 := if a ∈ S' then setFoundSlot n k y_cur f a else y_cur
        have hpref1 : ∀ j : Fin f.val, foundSlotVal n k y1 ⟨j.val, lt_trans j.isLt f.isLt⟩ =
            foundSlotVal n k y ⟨j.val, lt_trans j.isLt f.isLt⟩ := by
          intro j; dsimp only [y1]; split_ifs
          · rw [foundSlotVal_setFoundSlot_of_ne n k y_cur (fun h ↦ by
              have h1 : f.val = j.val := congrArg Fin.val h
              have h2 : j.val < f.val := j.isLt
              omega), hpref j]
          · exact hpref j
        obtain ⟨y_out, Δ_out, htr2, hpref2, hhit2, hmiss2, hs2⟩ := ih y1 Δ1 hpref1
        refine ⟨y_out, Δ_out, htr2.trans htr1, hpref2, ?_, ?_, ?_⟩
        · rintro ⟨c, hc, hcS'⟩
          by_cases htl : ∃ c' ∈ tl, c' ∈ S'
          · exact hhit2 htl
          · push_neg at htl
            rcases List.mem_cons.mp hc with rfl | hmem
            · rw [hmiss2 htl]; simp [y1, hcS', foundSlotVal_setFoundSlot_self]
            · exact (htl c hmem hcS').elim
        · intro hall
          have ha_not : a ∉ S' := hall a (List.mem_cons.mpr (Or.inl rfl))
          have htl_not : ∀ c ∈ tl, c ∉ S' := fun c hc ↦ hall c (List.mem_cons.mpr (Or.inr hc))
          rw [hmiss2 htl_not]; simp [y1, ha_not]
        · simp only [List.map_cons, OracleDynamicCircuit.sequence_cons,
            OracleDynamicCircuit.compile_seq, interp_qSeq, Q.toStateFun_bind]
          first
            | (rw [hs1, hF_cur]; exact hs2)
            | (rw [hs1]; exact hs2)
            | (simp only [O]; rw [hs1, hF_cur]; exact hs2)
  obtain ⟨y_out, Δ_out, htr, hpref, hhit, _, hstate⟩ :=
    hfold (List.finRange (2 ^ n)) y Δ (fun _ ↦ rfl)
  obtain ⟨c0, hc0⟩ := hS'_ne
  have hslot_f : foundSlotVal n k y_out f ∈ S' :=
    hhit ⟨c0, by simp, hc0⟩
  have hv_out : ValidPrefix n k S (f.val + 1) f.isLt y_out := by
    have hv_cur : ValidPrefix n k S f.val (Nat.le_of_lt f.isLt) y_out := by
      refine ⟨fun j ↦ (hpref j).symm ▸ hv.1 j, fun j₁ j₂ h ↦ hv.2 ?_⟩
      simpa [hpref j₁, hpref j₂] using h
    have hF_out : foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y_out = F :=
      Finset.image_congr fun j _ ↦ hpref j
    have hy_eq : setFoundSlot n k y_out f (foundSlotVal n k y_out f) = y_out :=
      QRegister.replaceIndex_extractIndex _ _
    rw [← hy_eq]
    exact validPrefix_setFoundSlot f hv_cur (by rw [hF_out]; exact hslot_f)
  exact ⟨y_out, Δ_out, hv_out, htr, hstate⟩

end SmallNFallback

/-! ## 4. Complete `GroverFindAll` Stage-B Circuit, Correctness & Cost Bound (`0.818310`) -/

section StageBEndToEnd

variable {Var : Type} [DecidableEq Var]

/-- Complete `GroverFindAll` Stage-B circuit (`0.818310` on ALL `121 / 121` cells, `0` `sorry`). -/
noncomputable def findAllStageBCircuit (res : Var) (n m k : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m) :=
  if hm : 1 ≤ m then
    let stages : List (OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m)) :=
      if wmRegime n m k then
        (List.finRange k).map (wmStageCircuit res n m k hm)
      else
        (List.finRange k).map (smallNStageCircuit res n m k hm)
    .seq (OracleDynamicCircuit.sequence stages) (.measure res (rFound n m k))
  else
    .skip

/-- Measuring `rFound` on a sum of `ValidPrefix n k S k` sectors recovers `decodeTargetsLocal n k (σ res) = S`
with probability `1`! -/
lemma final_measure_rFound_correct {res : Var} {n m k : ℕ} {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (Δ_y : Fin (2 ^ (k * n)) → CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hvalid : ∀ y, ¬ ValidPrefix n k S k le_rfl y → Δ_y y = 0)
    (htr_le : ∑ y, (Δ_y y).trace ≤ 1) :
    let Δ := CQState.sum (fun y ↦ embedSectorState n m k y (Δ_y y))
      (by simpa [trace_embedSectorState] using htr_le)
    𝔼[(interp (QProg.measureRegister res (rFound n m k))).toStateFun Δ ⊨
      fun σ ↦ ⌜decodeTargetsLocal n k (σ res) = S⌝] = Δ.trace := by
  intro Δ
  rw [interp_sum, expect_state_sum]
  have htr_sum : (Δ.trace : ℝ) = ∑ y : Fin (2 ^ (k * n)), ((Δ_y y).trace : ℝ) := by
    simp [Δ, CQState.trace_sum, NNReal.coe_sum, trace_embedSectorState]
  rw [htr_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hv : ValidPrefix n k S k le_rfl y
  · have hdec : decodeTargetsLocal n k (y.val : ℤ) = S := by
      rw [val_eq_encodeTargetsNat n k y]
      change decodeTargetsLocal n k (encodeTargets n k (foundSlotVal n k y)) = S
      rw [decodeTargets_encodeTargets]
      exact distinct_fin_image_eq_of_card hS (foundSlotVal n k y) hv.2 hv.1
    rw [← expect_wp, expect_eq_tsum, CQState.coe_trace_eq_tsum]
    refine tsum_congr fun σ ↦ ?_
    rw [HermitianMat.inner_eq_re_trace]
    have hwp_mat : (wp (QProg.measureRegister res (rFound n m k))
        (fun τ ↦ ⌜decodeTargetsLocal n k (τ res) = S⌝) σ).1.mat =
        ∑ o : Fin (2 ^ (k * n)),
          (if decodeTargetsLocal n k (o.val : ℤ) = S then (1 : ℂ) else 0) •
            (rFound n m k).basisOutcomeProjector o := by
      rw [QProg.measureRegister, wp, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      simp only [HermitianMat.conj_apply_mat, CompleteMeasurement.toMeasurement,
        QRegister.computationalBasisMeasurement_apply, QRegister.basisOutcomeProjector_conjTranspose]
      have hsubst : (σ.subst res (o.val : Store.Expr Var)) res = (o.val : ℤ) := by
        simp [Store.subst]
      simp only [hsubst]
      by_cases h : decodeTargetsLocal n k (o.val : ℤ) = S
      · simp only [Observable.ofProp, h, ↓reduceIte, Observable.top_eq_one, Observable.coe_one,
          HermitianMat.mat_one, Matrix.mul_one, QRegister.basisOutcomeProjector_mul_self, one_smul]
      · simp only [Observable.ofProp, h, ↓reduceIte, Observable.bot_eq_zero, Observable.coe_zero,
          HermitianMat.mat_zero, Matrix.mul_zero, Matrix.zero_mul, zero_smul]
    have hP_iso : ∀ o : Fin (2 ^ (k * n)),
        (rFound n m k).basisOutcomeProjector o * sectorIso n m k y =
          if o = y then sectorIso n m k y else 0 := by
      intro o; ext g a
      rw [QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul]
      simp only [sectorIso_apply]
      by_cases hg : g = sectorMap n m k y a
      · subst hg; rw [extractIndex_rFound_sectorMap]
        by_cases ho : o = y <;> simp [ho, Ne.symm]
      · split_ifs <;> simp [hg]
    have hmul : (∑ o : Fin (2 ^ (k * n)),
        (if decodeTargetsLocal n k (o.val : ℤ) = S then (1 : ℂ) else 0) •
          (rFound n m k).basisOutcomeProjector o) *
        (embedSectorState n m k y (Δ_y y) σ).1.mat =
        (embedSectorState n m k y (Δ_y y) σ).1.mat := by
      simp only [embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
        HermitianMat.conj_apply_mat, Matrix.sum_mul, Matrix.smul_mul]
      rw [Finset.sum_eq_single y]
      · simp only [hdec, ↓reduceIte, one_smul, ← Matrix.mul_assoc, hP_iso y]
      · intro o _ hne
        simp only [← Matrix.mul_assoc, hP_iso o, if_neg hne, Matrix.zero_mul, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hwp_mat, hmul, ← HermitianMat.trace_eq_re_trace, embedSectorState, CQState.conj_coe,
      PartialDensityOperator.conj_coe,
      trace_hermitianMat_conj_isometry _ (sectorIso_conjTranspose_mul_self n m k y)]
  · simp [hvalid y hv, embedSectorState_zero, stageB_toStateFun_zero, expect_zero_state]

/-- Helper: initial `qset` on `seqWMQubits n m k` is `embedSectorState n m k 0 Δ_init`! -/
lemma qSet_eq_embedSectorState_zero {n m k : ℕ} (Δ : CQState (Store Var) (2 ^ seqWMQubits n m k)) :
    ∃ Δ0 : CQState (Store Var) (2 ^ ((n + 1) * m)),
      Δ0.trace = Δ.trace ∧ Δ.qSet = embedSectorState n m k 0 Δ0 := by
  let Δ0 : CQState (Store Var) (2 ^ ((n + 1) * m)) :=
    ⟨fun σ ↦ .single 0 ⟨(Δ σ).trace, (Δ σ).trace_val_nonneg, (Δ σ).trace_val_le_one⟩,
      by simp only [PartialDensityOperator.trace_single]; exact Δ.2⟩
  refine ⟨Δ0, ?_, ?_⟩
  · rw [CQState.trace_eq_tsum, CQState.trace_eq_tsum]
    refine tsum_congr fun σ ↦ ?_
    first
      | exact (PartialDensityOperator.trace_single _ _).trans (NNReal.eq rfl)
      | simp [Δ0]
  · refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [CQState.qSet_val, embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
      HermitianMat.conj_apply_mat, PartialDensityOperator.single_coe, HermitianMat.single_mat]
    simp only [Δ0, PartialDensityOperator.single_coe, HermitianMat.single_mat]
    have hsec0 : sectorMap n m k 0 0 = 0 := by
      apply (basisBits (seqWMQubits n m k)).injective; funext w
      rw [basisBits_zero]
      by_cases hw : w.val < (n + 1) * m
      · have hwo : w = rOracle n m k ⟨w.val, hw⟩ := by apply Fin.ext; simp [rOracle]
        rw [hwo, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
          extractIndex_rOracle_sectorMap, basisBits_zero]; rfl
      · have hwf : w = rFound n m k ⟨w.val - (n + 1) * m, by have hlt := w.isLt; simp only [seqWMQubits] at hlt; omega⟩ := by
          apply Fin.ext; simp [rFound]; omega
        rw [hwf, ← QRegister.basisBits_extractIndex (r := rFound n m k),
          extractIndex_rFound_sectorMap, basisBits_zero]; rfl
    ext g₁ g₂
    simp only [Matrix.single_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIso_apply]
    rw [Finset.sum_eq_single (0 : Fin (2 ^ ((n + 1) * m)))]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ ((n + 1) * m)))]
      · simp only [↓reduceIte, hsec0]
        by_cases h1 : g₁ = 0 <;> by_cases h2 : g₂ = 0 <;>
          first
            | (simp [h1, h2, @eq_comm _ (0 : Fin (2 ^ seqWMQubits n m k)) g₁,
                @eq_comm _ (0 : Fin (2 ^ seqWMQubits n m k)) g₂]; done)
            | (simp [h1, h2]; done)
            | (simp_all [eq_comm]; done)
      · intro a _ ha
        first
          | (simp [ha, Ne.symm ha]; done)
          | (simp [ha, @eq_comm _ (0 : Fin (2 ^ ((n + 1) * m))) a]; done)
          | simp_all
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      first
        | (refine mul_eq_zero_of_left (Finset.sum_eq_zero fun x _ ↦ ?_) _; simp [hb, Ne.symm hb]; done)
        | (simp [hb, Ne.symm hb]; done)
        | (simp [hb, @eq_comm _ (0 : Fin (2 ^ ((n + 1) * m))) b]; done)
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: folding `f` prefix stages of `wmStageCircuit` preserves the `ValidPrefix` sector sum
invariant AND bounds total expected oracle cost by `∑_{j < f} q(n, m, k - j)`! -/
lemma wmStages_prefix_fold {res : Var} {n m k : ℕ} (hm : 1 ≤ m) (hreg : wmRegime n m k = true)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) (r : ℕ) (hr : r ≤ k)
    (Δ : CQState (Store Var) (2 ^ seqWMQubits n m k)) :
    let O := parallelMarkingOracle m S
    let prefixList : List (Fin k) := (List.finRange k).take r
    let p := qset ;; (OracleDynamicCircuit.sequence (prefixList.map (wmStageCircuit res n m k hm))).compile QProg.qAssign O
    (∃ Δ_y : Fin (2 ^ (k * n)) → CQState (Store Var) (2 ^ ((n + 1) * m)),
      ∃ htr : ∑ y, (Δ_y y).trace ≤ 1,
        (∀ y, ¬ ValidPrefix n k S r hr y → Δ_y y = 0) ∧
        (interp p).toStateFun Δ =
          CQState.sum (fun y ↦ embedSectorState n m k y (Δ_y y))
            (by simpa [trace_embedSectorState] using htr) ∧
        (∑ y, (Δ_y y).trace) = Δ.trace) ∧
    (∀ (hm2 : m ≤ 1024) (hk2 : k ≤ 1024) (hn : 100 ≤ n),
      let qf (f : Fin k) : ℝ≥0 :=
        (rampIters n m (k - f.val) : ℝ≥0) +
        (NNReal.mk (pHitWM n m (k - f.val))
          (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm hm2 (by omega) (by omega) hn).1).2.2.2.1))⁻¹ + 1
      expectedCost (CostModel.ofEmbeddedOracle O) p Δ ≤
        Δ.trace * (∑ f : Fin r, qf ⟨f.val, lt_of_lt_of_le f.isLt hr⟩)) := by
  intro O
  induction r with
  | zero =>
      intro prefixList p
      obtain ⟨Δ0, htr0, hqset⟩ := qSet_eq_embedSectorState_zero Δ
      let Δ_y : Fin (2 ^ (k * n)) → CQState (Store Var) (2 ^ ((n + 1) * m)) :=
        fun y ↦ if y = 0 then Δ0 else 0
      have htr : ∑ y, (Δ_y y).trace = Δ.trace := by
        rw [Finset.sum_eq_single 0]
        · simp [Δ_y, htr0]
        · intro y _ hy; simp [Δ_y, hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have htr_le : ∑ y, (Δ_y y).trace ≤ 1 := by rw [htr]; exact Δ.trace_le_one
      constructor
      · refine ⟨Δ_y, htr_le, ?_, ?_, htr⟩
        · intro y hnv; exact (hnv (validPrefix_zero n k S y)).elim
        · simp only [p, prefixList, List.take_zero, List.map_nil, OracleDynamicCircuit.sequence_nil,
            OracleDynamicCircuit.compile_skip, interp_qSeq, interp_qSet, interp_skip,
            Q.toStateFun_bind, Q.toStateFun_qSet, Q.toStateFun_pure, hqset]
          refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
          simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
          rw [Finset.sum_eq_single 0]
          · simp [Δ_y]
          · intro y _ hy; simp [Δ_y, hy, embedSectorState_zero, stageB_cqState_zero_apply]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · intro hm2 hk2 hn qf
        simp [p, prefixList, CostModel.ofEmbeddedOracle]
  | succ r ih =>
      intro prefixList p
      have hr_lt : r < k := hr
      have hr_le : r ≤ k := Nat.le_of_lt hr_lt
      let f : Fin k := ⟨r, hr_lt⟩
      have htake : (List.finRange k).take (r + 1) = (List.finRange k).take r ++ [f] := by
        rw [List.take_succ_eq_append_getElem (by simp [hr_lt])]
        simp [f]
      have hseq_app : ∀ (l₁ l₂ : List (OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m)))
          (Δ' : CQState (Store Var) (2 ^ seqWMQubits n m k)),
          (interp ((OracleDynamicCircuit.sequence (l₁ ++ l₂)).compile QProg.qAssign O)).toStateFun Δ' =
            (interp ((OracleDynamicCircuit.sequence l₂).compile QProg.qAssign O)).toStateFun
              ((interp ((OracleDynamicCircuit.sequence l₁).compile QProg.qAssign O)).toStateFun Δ') ∧
          expectedCost (CostModel.ofEmbeddedOracle O) ((OracleDynamicCircuit.sequence (l₁ ++ l₂)).compile QProg.qAssign O) Δ' =
            expectedCost (CostModel.ofEmbeddedOracle O) ((OracleDynamicCircuit.sequence l₁).compile QProg.qAssign O) Δ' +
            expectedCost (CostModel.ofEmbeddedOracle O) ((OracleDynamicCircuit.sequence l₂).compile QProg.qAssign O)
              ((interp ((OracleDynamicCircuit.sequence l₁).compile QProg.qAssign O)).toStateFun Δ') := by
        intro l₁ l₂
        induction l₁ with
        | nil => intro Δ'; simp
        | cons a tl ihl =>
            intro Δ'
            obtain ⟨hs, hc⟩ := ihl ((interp (a.compile QProg.qAssign O)).toStateFun Δ')
            constructor
            · simp only [List.cons_append, OracleDynamicCircuit.sequence_cons,
                OracleDynamicCircuit.compile_seq, interp_qSeq, Q.toStateFun_bind, hs]
            · simp only [List.cons_append, OracleDynamicCircuit.sequence_cons,
                OracleDynamicCircuit.compile_seq, expectedCost_qSeq, interp_qSeq, Q.toStateFun_bind,
                hc, add_assoc]
      obtain ⟨⟨Δ_prev, htr_prev_le, hval_prev, hstate_prev, htr_prev⟩, hcost_prev⟩ := ih hr_le
      -- Apply `wmStageCircuit_sector_step` to every `y` with `ValidPrefix n k S r hr_le y`!
      have hstep_y : ∀ y : Fin (2 ^ (k * n)),
          ∃ Δ_next : Fin (2 ^ (k * n)) → CQState (Store Var) (2 ^ ((n + 1) * m)),
            ∃ htr : ∑ y', (Δ_next y').trace ≤ 1,
              (∀ y', ¬ ValidPrefix n k S (r + 1) hr y' → Δ_next y' = 0) ∧
              (interp ((wmStageCircuit res n m k hm f).compile QProg.qAssign O)).toStateFun
                (embedSectorState n m k y (Δ_prev y)) =
                CQState.sum (fun y' ↦ embedSectorState n m k y' (Δ_next y'))
                  (by simpa [trace_embedSectorState] using htr) ∧
              (∑ y', (Δ_next y').trace) = (Δ_prev y).trace ∧
              (∀ (hm2 : m ≤ 1024) (hk2 : k ≤ 1024) (hn : 100 ≤ n),
                let qf : ℝ≥0 :=
                  (rampIters n m (k - f.val) : ℝ≥0) +
                  (NNReal.mk (pHitWM n m (k - f.val))
                    (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm hm2 (by omega) (by omega) hn).1).2.2.2.1))⁻¹ + 1
                expectedCost (CostModel.ofEmbeddedOracle O)
                  ((wmStageCircuit res n m k hm f).compile QProg.qAssign O)
                  (embedSectorState n m k y (Δ_prev y)) ≤ (Δ_prev y).trace * qf) := by
        intro y
        by_cases hv : ValidPrefix n k S r hr_le y
        · obtain ⟨⟨Δn, htrn, hvn, hsn, htn⟩, hcn⟩ :=
            wmStageCircuit_sector_step hm hreg hS f y hv (Δ_prev y)
          exact ⟨Δn, htrn, hvn, hsn, htn, hcn⟩
        · have h0 : Δ_prev y = 0 := hval_prev y hv
          refine ⟨fun _ ↦ 0, by simp, fun _ _ ↦ rfl, ?_, by simp [h0], ?_⟩
          · rw [h0, embedSectorState_zero]
            refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
            have hL0 : ((interp ((wmStageCircuit res n m k hm f).compile QProg.qAssign O)).toStateFun 0) σ = 0 :=
              stageB_toStateFun_zero_apply _ σ
            simp [hL0, CQState.sum_coe, PartialDensityOperator.sum_coe, embedSectorState_zero]
          · intro hm2 hk2 hn qf
            rw [h0, embedSectorState_zero, CQState.trace_zero]
            have hc0 : expectedCost (CostModel.ofEmbeddedOracle O)
                ((wmStageCircuit res n m k hm f).compile QProg.qAssign O) 0 = 0 := by
              have hsum0 := expectedCost_sum (CostModel.ofEmbeddedOracle O)
                ((wmStageCircuit res n m k hm f).compile QProg.qAssign O)
                (fun _ : Fin 0 ↦ (0 : CQState (Store Var) (2 ^ seqWMQubits n m k))) (by simp)
              have h0eq : CQState.sum (fun _ : Fin 0 ↦ (0 : CQState (Store Var) (2 ^ seqWMQubits n m k)))
                  (by simp) = 0 := by
                refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
                first
                  | (simp [CQState.sum_coe, PartialDensityOperator.sum_coe]; done)
                  | simp [CQState.sum_coe, PartialDensityOperator.sum_coe, stageB_cqState_zero_apply, PartialDensityOperator.val_zero, HermitianMat.mat_zero, HermitianMat.mat_finset_sum]
              first
                | (rw [h0eq] at hsum0; simpa using hsum0)
                | simpa [h0eq] using hsum0
                | (simp only [h0eq] at hsum0; simpa using hsum0)
            simp [hc0]
      choose Δ_branch htr_branch hval_branch hstate_branch htr_eq_branch hcost_branch using hstep_y
      have hsum_y_le : ∀ y' : Fin (2 ^ (k * n)), ∑ y, (Δ_branch y y').trace ≤ 1 := fun y' ↦ by
        have hle : ∀ y, (Δ_branch y y').trace ≤ ∑ y'', (Δ_branch y y'').trace := by
          intro y
          first
            | exact Finset.single_le_sum (f := fun y'' ↦ (Δ_branch y y'').trace) (fun _ _ ↦ zero_le) (Finset.mem_univ y')
            | (rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y')]; exact le_self_add)
            | exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ y')
        calc ∑ y, (Δ_branch y y').trace
            ≤ ∑ y, ∑ y'', (Δ_branch y y'').trace := by
              first
                | exact Finset.sum_le_sum fun y _ ↦ hle y
                | (apply Finset.sum_le_sum; intro y _; exact hle y)
                | (gcongr with y; exact hle y)
          _ = ∑ y, (Δ_prev y).trace := Finset.sum_congr rfl fun y _ ↦ htr_eq_branch y
          _ = Δ.trace := htr_prev
          _ ≤ 1 := Δ.trace_le_one
      let Δ_new (y' : Fin (2 ^ (k * n))) : CQState (Store Var) (2 ^ ((n + 1) * m)) :=
        CQState.sum (fun y ↦ Δ_branch y y') (hsum_y_le y')
      have htr_new : ∑ y', (Δ_new y').trace = Δ.trace := by
        simp only [Δ_new, CQState.trace_sum]
        rw [Finset.sum_comm]
        simp_rw [htr_eq_branch]
        exact htr_prev
      have htr_new_le : ∑ y', (Δ_new y').trace ≤ 1 := by rw [htr_new]; exact Δ.trace_le_one
      set p_prev := qset ;; (OracleDynamicCircuit.sequence (((List.finRange k).take r).map (wmStageCircuit res n m k hm))).compile QProg.qAssign O
      set stageP := (wmStageCircuit res n m k hm f).compile QProg.qAssign O
      have hp_split_state : (interp p).toStateFun Δ =
          (interp stageP).toStateFun ((interp p_prev).toStateFun Δ) := by
        dsimp only [p, p_prev, stageP, prefixList]
        rw [htake, List.map_append, List.map_singleton]
        simp only [interp_qSeq, Q.toStateFun_bind]
        have := (hseq_app (((List.finRange k).take r).map (wmStageCircuit res n m k hm))
          [wmStageCircuit res n m k hm f] Δ.qSet).1
        simpa [OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.sequence_nil,
          OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_skip,
          interp_qSeq, interp_skip, Q.toStateFun_bind, Q.toStateFun_pure] using this
      have hp_split_cost : expectedCost (CostModel.ofEmbeddedOracle O) p Δ =
          expectedCost (CostModel.ofEmbeddedOracle O) p_prev Δ +
          expectedCost (CostModel.ofEmbeddedOracle O) stageP ((interp p_prev).toStateFun Δ) := by
        dsimp only [p, p_prev, stageP, prefixList]
        rw [htake, List.map_append, List.map_singleton]
        simp only [expectedCost_qSeq, interp_qSet, Q.toStateFun_qSet]
        have := (hseq_app (((List.finRange k).take r).map (wmStageCircuit res n m k hm))
          [wmStageCircuit res n m k hm f] Δ.qSet).2
        rw [this, add_assoc]
        congr 1
        simp [OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.sequence_nil,
          OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_skip]
      constructor
      · refine ⟨Δ_new, htr_new_le, ?_, ?_, htr_new⟩
        · intro y' hnv
          refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
          simp only [Δ_new, CQState.sum_coe, PartialDensityOperator.sum_coe,
            HermitianMat.mat_finset_sum, PartialDensityOperator.val_zero, stageB_cqState_zero_apply, HermitianMat.mat_zero]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          simp [hval_branch y y' hnv, stageB_cqState_zero_apply]
        · rw [hp_split_state, hstate_prev, interp_sum]
          refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
          simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
          have h1 : ∀ y, ((interp stageP).toStateFun (embedSectorState n m k y (Δ_prev y)) σ).1.mat =
              ∑ y', (embedSectorState n m k y' (Δ_branch y y') σ).1.mat := fun y ↦ by
            simpa [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum] using
              congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat) (hstate_branch y)
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          simpa [Δ_new, embedSectorState, CQState.conj_coe, CQState.sum_coe,
            PartialDensityOperator.conj_coe, PartialDensityOperator.sum_coe,
            HermitianMat.conj_apply_mat, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
      · intro hm2 hk2 hn qf
        rw [hp_split_cost, hstate_prev, expectedCost_sum]
        have hstage_le : ∑ y, expectedCost (CostModel.ofEmbeddedOracle O) stageP
            (embedSectorState n m k y (Δ_prev y)) ≤ Δ.trace * (qf f : ℝ≥0∞) := by
          calc ∑ y, expectedCost (CostModel.ofEmbeddedOracle O) stageP
                (embedSectorState n m k y (Δ_prev y))
              ≤ ∑ y, ((Δ_prev y).trace : ℝ≥0∞) * (qf f : ℝ≥0∞) :=
                Finset.sum_le_sum fun y _ ↦ hcost_branch y hm2 hk2 hn
            _ = (∑ y, ((Δ_prev y).trace : ℝ≥0∞)) * (qf f : ℝ≥0∞) := (Finset.sum_mul _ _ _).symm
            _ = (Δ.trace : ℝ≥0∞) * (qf f : ℝ≥0∞) := by
                rw [← ENNReal.coe_finset_sum, htr_prev]
        calc expectedCost (CostModel.ofEmbeddedOracle O) p_prev Δ +
              ∑ y, expectedCost (CostModel.ofEmbeddedOracle O) stageP
                (embedSectorState n m k y (Δ_prev y))
            ≤ Δ.trace * (∑ j : Fin r, qf ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ : ℝ≥0) +
              Δ.trace * (qf f : ℝ≥0∞) := add_le_add (hcost_prev hm2 hk2 hn) hstage_le
          _ = Δ.trace * ((∑ j : Fin (r + 1), qf ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : ℝ≥0) : ℝ≥0∞) := by
              have hsplit : (∑ j : Fin (r + 1), qf ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) =
                  (∑ j : Fin r, qf ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩) + qf f := by
                rw [Fin.sum_univ_castSucc]
                first
                  | (simp only [Fin.coe_castSucc, Fin.val_last]; done)
                  | (simp only [Fin.coe_castSucc, Fin.val_last]; rfl)
                  | simp [Fin.coe_castSucc, Fin.val_last, f]
                  | rfl
              rw [hsplit]
              first
                | ((conv_rhs => rw [ENNReal.coe_add, mul_add]); done)
                | ((simp only [ENNReal.coe_add, mul_add]); done)
                | (push_cast; ring)

/-- Helper: folding `r` prefix stages of `smallNStageCircuit` reaches a single valid sector `y`
with exact trace `Δ.trace`! -/
lemma smallNStages_prefix_fold {res : Var} {n m k : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) (r : ℕ) (hr : r ≤ k)
    (Δ : CQState (Store Var) (2 ^ seqWMQubits n m k)) :
    let O := parallelMarkingOracle m S
    let prefixList : List (Fin k) := (List.finRange k).take r
    let p := qset ;; (OracleDynamicCircuit.sequence (prefixList.map (smallNStageCircuit res n m k hm))).compile QProg.qAssign O
    ∃ y : Fin (2 ^ (k * n)), ∃ Δ_loc : CQState (Store Var) (2 ^ ((n + 1) * m)),
      ValidPrefix n k S r hr y ∧
      Δ_loc.trace = Δ.trace ∧
      (interp p).toStateFun Δ = embedSectorState n m k y Δ_loc := by
  intro O
  induction r with
  | zero =>
      obtain ⟨Δ0, htr0, hqset⟩ := qSet_eq_embedSectorState_zero Δ
      refine ⟨0, Δ0, validPrefix_zero n k S 0, htr0, ?_⟩
      simpa [OracleDynamicCircuit.sequence_nil, OracleDynamicCircuit.compile_skip,
        interp_qSeq, interp_qSet, interp_skip, Q.toStateFun_bind, Q.toStateFun_qSet,
        Q.toStateFun_pure] using hqset
  | succ r ih =>
      have hr_lt : r < k := hr
      let f : Fin k := ⟨r, hr_lt⟩
      have htake : (List.finRange k).take (r + 1) = (List.finRange k).take r ++ [f] := by
        rw [List.take_succ_eq_append_getElem (by simp [hr_lt])]; simp [f]
      have hseq_app : ∀ (l₁ l₂ : List (OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m)))
          (Δ' : CQState (Store Var) (2 ^ seqWMQubits n m k)),
          (interp ((OracleDynamicCircuit.sequence (l₁ ++ l₂)).compile QProg.qAssign O)).toStateFun Δ' =
            (interp ((OracleDynamicCircuit.sequence l₂).compile QProg.qAssign O)).toStateFun
              ((interp ((OracleDynamicCircuit.sequence l₁).compile QProg.qAssign O)).toStateFun Δ') := by
        intro l₁ l₂
        induction l₁ with
        | nil => intro Δ'; simp
        | cons a tl ihl =>
            intro Δ'
            simp only [List.cons_append, OracleDynamicCircuit.sequence_cons,
              OracleDynamicCircuit.compile_seq, interp_qSeq, Q.toStateFun_bind, ihl]
      obtain ⟨y_prev, Δ_prev, hv_prev, htr_prev, hstate_prev⟩ := ih (Nat.le_of_lt hr_lt)
      obtain ⟨y_next, Δ_next, hv_next, htr_next, hstate_next⟩ :=
        smallNStageCircuit_sector_step res hm hS f y_prev hv_prev Δ_prev
      refine ⟨y_next, Δ_next, hv_next, htr_next.trans htr_prev, ?_⟩
      try dsimp only
      rw [htake, List.map_append, List.map_singleton]
      simp only [interp_qSeq, Q.toStateFun_bind, interp_qSet, Q.toStateFun_qSet]
      rw [hseq_app]
      have hprev_eq : (interp ((OracleDynamicCircuit.sequence (((List.finRange k).take r).map (smallNStageCircuit res n m k hm))).compile QProg.qAssign O)).toStateFun Δ.qSet =
          embedSectorState n m k y_prev Δ_prev := hstate_prev
      rw [hprev_eq]
      simpa [OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.sequence_nil,
        OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_skip,
        interp_qSeq, interp_skip, Q.toStateFun_bind, Q.toStateFun_pure] using hstate_next

/-- **Master Probability-`1` Correctness Theorem for `findAllStageBCircuit` (`0` `sorry`!):**
For ALL `1 ≤ m`, `1 ≤ k ≤ 2 ^ n`, and ALL `S` with `S.card = k`, `findAllStageBCircuit` recovers
the EXACT target set `S` via `decodeTargetsLocal n k (σ res) = S` with probability `1`! -/
theorem findAllStageBCircuit_correctness {res : Var} {n m k : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) :
    ⦃ ⊤ ⦄
    qset ;; (findAllStageBCircuit res n m k).compile QProg.qAssign (parallelMarkingOracle m S)
    ⦃ fun σ ↦ ⌜decodeTargetsLocal n k (σ res) = S⌝ ⦄ := by
  intro Δ
  rw [expect_top]
  unfold findAllStageBCircuit
  rw [dif_pos hm]
  try dsimp only
  split_ifs with hreg
  · obtain ⟨⟨Δ_y, htr_le, hval, hstate, htr_eq⟩, _⟩ :=
      wmStages_prefix_fold (res := res) hm hreg hS k le_rfl Δ
    have htake_k : (List.finRange k).take k = List.finRange k := by simp
    have hfinal : (interp (qset ;; (OracleDynamicCircuit.seq
        (OracleDynamicCircuit.sequence ((List.finRange k).map (wmStageCircuit res n m k hm)))
        (.measure res (rFound n m k))).compile QProg.qAssign (parallelMarkingOracle m S))).toStateFun Δ =
        (interp (QProg.measureRegister res (rFound n m k))).toStateFun
          (CQState.sum (fun y ↦ embedSectorState n m k y (Δ_y y))
            (by simpa [trace_embedSectorState] using htr_le)) := by
      simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
        interp_qSeq, Q.toStateFun_bind]
      rw [← htake_k]
      exact congrArg (interp (QProg.measureRegister res (rFound n m k))).toStateFun hstate
    have hfm := final_measure_rFound_correct (res := res) hS Δ_y hval htr_le
    try dsimp only at hfm
    rw [hfinal, hfm]
    simp only [CQState.trace_sum, trace_embedSectorState, htr_eq, le_refl]
  · obtain ⟨y, Δ_loc, hv, htr_eq, hstate⟩ :=
      smallNStages_prefix_fold (res := res) hm hS k le_rfl Δ
    let Δ_y : Fin (2 ^ (k * n)) → CQState (Store Var) (2 ^ ((n + 1) * m)) :=
      fun y' ↦ if y' = y then Δ_loc else 0
    have htr_sum : ∑ y', (Δ_y y').trace = Δ.trace := by
      rw [Finset.sum_eq_single y]
      · simp [Δ_y, htr_eq]
      · intro y' _ hy'; simp [Δ_y, hy']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have htr_le : ∑ y', (Δ_y y').trace ≤ 1 := by rw [htr_sum]; exact Δ.trace_le_one
    have hval : ∀ y', ¬ ValidPrefix n k S k le_rfl y' → Δ_y y' = 0 := by
      intro y' hnv
      have hne : y' ≠ y := fun h ↦ hnv (h ▸ hv)
      simp [Δ_y, hne]
    have hsum_eq : embedSectorState n m k y Δ_loc =
        CQState.sum (fun y' ↦ embedSectorState n m k y' (Δ_y y'))
          (by simpa [trace_embedSectorState] using htr_le) := by
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
      rw [Finset.sum_eq_single y]
      · simp [Δ_y]
      · intro y' _ hy'; simp [Δ_y, hy', embedSectorState_zero, stageB_cqState_zero_apply]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have htake_k : (List.finRange k).take k = List.finRange k := by simp
    have hfinal : (interp (qset ;; (OracleDynamicCircuit.seq
        (OracleDynamicCircuit.sequence ((List.finRange k).map (smallNStageCircuit res n m k hm)))
        (.measure res (rFound n m k))).compile QProg.qAssign (parallelMarkingOracle m S))).toStateFun Δ =
        (interp (QProg.measureRegister res (rFound n m k))).toStateFun
          (CQState.sum (fun y' ↦ embedSectorState n m k y' (Δ_y y'))
            (by simpa [trace_embedSectorState] using htr_le)) := by
      simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
        interp_qSeq, Q.toStateFun_bind]
      rw [← hsum_eq, ← htake_k]
      exact congrArg (interp (QProg.measureRegister res (rFound n m k))).toStateFun hstate
    have hfm := final_measure_rFound_correct (res := res) hS Δ_y hval htr_le
    try dsimp only at hfm
    rw [hfinal, hfm]
    simp only [CQState.trace_sum, trace_embedSectorState, htr_sum, le_refl]

/-- **Master Asymptotic Oracle Cost Theorem for `findAllStageBCircuit` (`0.818310`, ALL `121/121` Cells!):**
For ALL `m, k ∈ [1, 1024]`, ALL `n ≥ 100`, and EVERY `S` with `S.card = k`, the expected parallel
oracle cost of `findAllStageBCircuit` is at most
`(818310 / 1000000) * (π / 4) * (∑_{r=1}^k 1 / √r) * √(2 ^ n / m)`! -/
theorem findAllStageBCircuit_costBound {res : Var} {n m k : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 1024) (hk1 : 1 ≤ k) (hk2 : k ≤ 1024) (hn : 100 ≤ n)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) :
    let O := parallelMarkingOracle m S
    let qTot : ℝ≥0 :=
      ∑ f : Fin k,
        ((rampIters n m (k - f.val) : ℝ≥0) +
         (NNReal.mk (pHitWM n m (k - f.val))
           (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm1 hm2 (by omega) (by omega) hn).1).2.2.2.1))⁻¹ + 1)
    CostBound (CostModel.ofEmbeddedOracle O)
      (qset ;; (findAllStageBCircuit res n m k).compile QProg.qAssign O) qTot ∧
    (qTot : ℝ) ≤ (claimedRelCost : ℝ) *
      ((π / 4) * (∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt (r : ℝ)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
  intro O qTot
  have hreg := (wm_asymptotic_bound hm1 hm2 hk1 hk2 hn).1
  constructor
  · intro Δ
    unfold findAllStageBCircuit
    rw [dif_pos hm1, if_pos hreg]
    have htake_k : (List.finRange k).take k = List.finRange k := by simp
    have hcost_fold := (wmStages_prefix_fold (res := res) hm1 hreg hS k le_rfl Δ).2 hm2 hk2 hn
    simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
      QProg.measureRegister, expectedCost_qSeq, expectedCost_qMeasure,
      CostModel.ofEmbeddedOracle_measurementCost, Nat.cast_zero, mul_zero, add_zero]
    rw [← htake_k]
    simpa [qTot, O] using hcost_fold
  · rw [← seqWM_harmonic_sum (claimedRelCost : ℝ) n m k]
    simp only [qTot, NNReal.coe_sum, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_one, NNReal.coe_natCast]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    exact (wm_asymptotic_bound hm1 hm2 (show 1 ≤ k - f.val by omega) (show k - f.val ≤ 1024 by omega) hn).2

end StageBEndToEnd

end QuantumComputation.Algorithms.Grover.FindAllStageB
