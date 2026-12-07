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

public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.Maths.Tsum
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.CostBounds
public import QuantumComputation.QuantumHoareLogic.WP
public import QuantumComputation.Registers.Embed
public import QuantumComputation.Registers.Measurement
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllBlueprint
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllSeqWM

/-!
# Universal `QProg` Linearity, Sector-Isometry Embedding & Black-Box `liftWithExclude` Engine

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, ready to compile in `lake build`).

Provides the shared, fully general semantic lifting machinery for `GroverFindAll` (Stage B
`0.818310` AND Stage C/D/E):
1. **Universal `CQState` Continuity & `QProg` Additivity (`interp_sum`, `expectedCost_sum`):**
   - `CQState.conj_ωSup` and `CQState.sum_ωSup` via `OmegaCompletePartialOrder.tendsto_ωSup` +
     `tendsto_nhds_unique`.
   - Every `QProg` `p` commutes with `CQState.sum` for BOTH `(interp p).toStateFun` and
     `expectedCost model p`.
2. **Exact Sector Isometry (`sectorMap`, `sectorIso`, `embedSectorState`):**
   - Canonical partition of `seqWMQubits n m k = (n + 1) * m + k * n` into `rOracle ⊕ rFound`.
   - `embedSectorState n m k y Δ := Δ.conj (sectorIso n m k y) _` preserves trace, `restrict`,
     `add`, `sum`, `ωSup`, and intertwines every `rOracle`-local unitary and measurement!
   - Exact little-endian encoding theorem `val_eq_encodeTargetsNat`: for any `y : Fin (2 ^ (k * n))`,
     `y.val = FindAllBlueprint.encodeTargetsNat n k (foundSlotVal n k y)`.
3. **Universal Black-Box Lifting Functor (`liftWithExclude`):**
   - Lifts any `OracleDynamicCircuit` on `(n + 1) * m` qubits (with imaginary `.step` unitaries
     and whole-register `.oracle` calls) to `seqWMQubits n m k` qubits with coherent live exclusion
     `uExcludePrefix n m k f hf`, proving **exact equality** of both output state and expected
     oracle cost on every sector `y`!
4. **Mid-Circuit Reset & Post-Measurement Projection Lemmas:**
   - `resetRegister_rOracle_sector`: `resetRegister res (rOracle n m k)` resets `rOracle` to
     `|0⟩⟨0|` (`qSet`) on sector `y` at exact `0` oracle cost.
   - `resetRegister_rFoundSlot_sector`: `resetRegister res (rFoundSlot n m k f)` clears slot `f`
     of `y` to `0` at exact `0` oracle cost.
   - `qMeasure_post_projector`: after `QProg.measureRegister res r`, every branch `σ` with
     `σ res = x.val` is fixed by `r.basisOutcomeProjector x`.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QuantumComputation.Algorithms.Grover.FindAllLinearity

open Operator Matrix ResourceCounting QMonad
open QuantumComputation.Algorithms.Grover.FindAllSeqWM
open QuantumComputation.Algorithms.Grover.FindAllBlueprint
open scoped Matrix MatrixOrder NNReal ENNReal Topology QHLExpectation

/-! ## 1. Universal `CQState` Continuity, `QProg` Additivity & Post-Measurement Projector -/

section QProgLinearity

variable {State Var : Type} [DecidableEq Var]

/-- Conjugating a `PartialDensityOperator` by a fixed contraction `M` is continuous. -/
lemma continuous_pdo_conj {d d' : ℕ} (M : Matrix (Fin d) (Fin d') ℂ) (hM : Mᴴ * M ≤ 1) :
    Continuous (fun ρ : 𝒟 (Fin d') ↦ ρ.conj M hM) := by
  refine Continuous.subtype_mk ?_ _
  exact (HermitianMat.continuous_conj_right M).comp continuous_subtype_val

/-- `CQState.conj` commutes with `ωSup` of chains. -/
theorem cqState_conj_ωSup {d d' : ℕ} (M : Matrix (Fin d) (Fin d') ℂ) (hM : Mᴴ * M ≤ 1)
    (ch : OmegaCompletePartialOrder.Chain (CQState State d')) :
    (OmegaCompletePartialOrder.ωSup ch).conj M hM =
      OmegaCompletePartialOrder.ωSup
        (ch.map ⟨fun Δ ↦ Δ.conj M hM, fun _ _ h ↦ CQState.conj_mono h⟩) := by
  refine Subtype.ext <| funext fun σ ↦ ?_
  let cσ : OmegaCompletePartialOrder.Chain (𝒟 (Fin d')) :=
    (ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ)
  let cσ' : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
    ((ch.map ⟨fun Δ ↦ Δ.conj M hM, fun _ _ h ↦ CQState.conj_mono h⟩).map
      (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ)
  have h1 : Filter.Tendsto (fun i ↦ (cσ i).conj M hM) Filter.atTop
      (𝓝 ((OmegaCompletePartialOrder.ωSup cσ).conj M hM)) :=
    ((continuous_pdo_conj M hM).tendsto _).comp (OmegaCompletePartialOrder.tendsto_ωSup cσ)
  have h2 : Filter.Tendsto (fun i ↦ (cσ i).conj M hM) Filter.atTop
      (𝓝 (OmegaCompletePartialOrder.ωSup cσ')) :=
    OmegaCompletePartialOrder.tendsto_ωSup cσ'
  exact tendsto_nhds_unique h1 h2

/-- Finite sum of chain suprema has total trace `≤ 1` whenever every finite level does. -/
lemma sum_trace_ωSup_le_one {ι : Type*} [Fintype ι] {d : ℕ}
    (ch : ι → OmegaCompletePartialOrder.Chain (CQState State d))
    (h_tr : ∀ n, ∑ i, (ch i n).trace ≤ 1) :
    ∑ i, (OmegaCompletePartialOrder.ωSup (ch i)).trace ≤ 1 := by
  have hfin : ∀ s : Finset State,
      ∑ σ ∈ s, ∑ i, (OmegaCompletePartialOrder.ωSup (ch i) σ).trace ≤ 1 := by
    intro s
    have htend : Filter.Tendsto
        (fun n ↦ ∑ σ ∈ s, ∑ i, (ch i n σ).trace) Filter.atTop
        (𝓝 (∑ σ ∈ s, ∑ i, (OmegaCompletePartialOrder.ωSup (ch i) σ).trace)) := by
      refine tendsto_finset_sum s fun σ _ ↦ tendsto_finset_sum Finset.univ fun i _ ↦ ?_
      exact PartialDensityOperator.tendsto_trace_ωSup
        (((ch i).map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ))
    refine le_of_tendsto' htend fun n ↦ ?_
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ ↦ (ch i n).finsetSum_trace_le_trace s).trans (h_tr n)
  have hhas : HasSum (fun σ ↦ ∑ i, (OmegaCompletePartialOrder.ωSup (ch i) σ).trace)
      (∑ i, (OmegaCompletePartialOrder.ωSup (ch i)).trace) :=
    hasSum_sum fun i _ ↦ (OmegaCompletePartialOrder.ωSup (ch i)).hasSum_trace
  rw [← hhas.tsum_eq]
  exact tsum_le_of_sum_le' zero_le hfin

/-- `CQState.sum` commutes with `ωSup` of chains. -/
theorem cqState_sum_ωSup {ι : Type*} [Fintype ι] {d : ℕ}
    (ch : ι → OmegaCompletePartialOrder.Chain (CQState State d))
    (h_tr : ∀ n, ∑ i, (ch i n).trace ≤ 1) :
    let sumCh : OmegaCompletePartialOrder.Chain (CQState State d) :=
      ⟨fun n ↦ CQState.sum (fun i ↦ ch i n) (h_tr n),
       fun _ _ hle ↦ CQState.sum_mono fun i ↦ (ch i).monotone hle⟩
    CQState.sum (fun i ↦ OmegaCompletePartialOrder.ωSup (ch i))
      (sum_trace_ωSup_le_one ch h_tr) =
    OmegaCompletePartialOrder.ωSup sumCh := by
  intro sumCh
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  have h1 : Filter.Tendsto (fun n ↦ ∑ i, (ch i n σ).1.mat) Filter.atTop
      (𝓝 (∑ i, (OmegaCompletePartialOrder.ωSup (ch i) σ).1.mat)) := by
    refine tendsto_finset_sum Finset.univ fun i _ ↦ ?_
    have hc : Continuous (fun ρ : 𝒟 (Fin d) ↦ ρ.1.mat) :=
      HermitianMat.continuous_mat.comp continuous_subtype_val
    exact (hc.tendsto _).comp (OmegaCompletePartialOrder.tendsto_ωSup
      (((ch i).map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ)))
  have h2 : Filter.Tendsto (fun n ↦ (sumCh n σ).1.mat) Filter.atTop
      (𝓝 ((OmegaCompletePartialOrder.ωSup sumCh σ).1.mat)) := by
    have hc : Continuous (fun ρ : 𝒟 (Fin d) ↦ ρ.1.mat) :=
      HermitianMat.continuous_mat.comp continuous_subtype_val
    exact (hc.tendsto _).comp (OmegaCompletePartialOrder.tendsto_ωSup
      ((sumCh.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ)))
  have heq : (fun n ↦ (sumCh n σ).1.mat) = (fun n ↦ ∑ i, (ch i n σ).1.mat) := by
    funext n
    change (CQState.sum (fun i ↦ ch i n) (h_tr n) σ).1.mat = ∑ i, (ch i n σ).1.mat
    simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
  rw [heq] at h2
  simpa [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum] using
    tendsto_nhds_unique h1 h2

lemma cqState_sum_restrict {ι : Type*} [Fintype ι] {d : ℕ}
    (cond : State → Prop) [DecidablePred cond]
    (Δ : ι → CQState State d) (h : ∑ i, (Δ i).trace ≤ 1) :
    (CQState.sum Δ h).restrict cond =
      CQState.sum (fun i ↦ (Δ i).restrict cond)
        ((Finset.sum_le_sum fun i _ ↦ (Δ i).trace_restrict_le cond).trans h) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.restrict_coe, CQState.sum_coe, PartialDensityOperator.sum_coe,
    HermitianMat.mat_finset_sum]
  split_ifs <;> simp

lemma cqState_sum_conj {ι : Type*} [Fintype ι] {d d' : ℕ}
    (M : Matrix (Fin d) (Fin d') ℂ) (hM : Mᴴ * M ≤ 1)
    (Δ : ι → CQState State d') (h : ∑ i, (Δ i).trace ≤ 1) :
    (CQState.sum Δ h).conj M hM =
      CQState.sum (fun i ↦ (Δ i).conj M hM)
        ((Finset.sum_le_sum fun i _ ↦ (Δ i).trace_conj_le M hM).trans h) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.conj_coe, CQState.sum_coe, PartialDensityOperator.conj_coe,
    PartialDensityOperator.sum_coe, HermitianMat.conj_apply_mat, HermitianMat.mat_finset_sum,
    Matrix.mul_sum, Matrix.sum_mul]

lemma cqState_sum_map {ι : Type*} [Fintype ι] {d : ℕ} {State' : Type*}
    (f : State → State') (Δ : ι → CQState State d) (h : ∑ i, (Δ i).trace ≤ 1) :
    (CQState.sum Δ h).map f =
      CQState.sum (fun i ↦ (Δ i).map f) (by simpa [CQState.trace_map] using h) := by
  refine Subtype.ext <| funext fun σ' ↦ Subtype.ext ?_
  simp only [CQState.map_coe_coe, CQState.sum_coe, PartialDensityOperator.sum_coe]
  exact Summable.tsum_finsetSum fun i _ ↦ (Δ i).summable.subtype _

lemma cqState_sum_qSet {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
    (Δ : ι → CQState State d) (h : ∑ i, (Δ i).trace ≤ 1) :
    (CQState.sum Δ h).qSet =
      CQState.sum (fun i ↦ (Δ i).qSet) (by simpa [CQState.trace_qSet] using h) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.qSet_val, CQState.sum_coe, PartialDensityOperator.single_coe,
    PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum, HermitianMat.single_mat,
    PartialDensityOperator.trace_sum, NNReal.coe_sum, PartialDensityOperator.coe_trace]
  ext a b
  simp only [Matrix.sum_apply, Matrix.single_apply]
  split_ifs <;> simp

lemma cqState_sum_add {ι : Type*} [Fintype ι] {d : ℕ}
    (Δ₁ Δ₂ : ι → CQState State d)
    (h₁ : ∑ i, (Δ₁ i).trace ≤ 1) (h₂ : ∑ i, (Δ₂ i).trace ≤ 1)
    (h₁₂ : ∑ i, ((Δ₁ i).trace + (Δ₂ i).trace) ≤ 1) :
    (CQState.sum Δ₁ h₁).add (CQState.sum Δ₂ h₂) (by simpa [Finset.sum_add_distrib] using h₁₂) =
      CQState.sum (fun i ↦ (Δ₁ i).add (Δ₂ i)
        ((Finset.single_le_sum (f := fun j ↦ (Δ₁ j).trace + (Δ₂ j).trace)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans h₁₂))
        (by simpa [CQState.trace_add] using h₁₂) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.add_coe, CQState.sum_coe, PartialDensityOperator.add_coe,
    PartialDensityOperator.sum_coe, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
    Finset.sum_add_distrib]

set_option maxHeartbeats 1000000 in
/-- Every finite unrolling `Q.whileRec body b n` acts linearly over finite sums of `CQState`s
whenever its body does (generalized over the input family, as the induction requires). -/
theorem whileRec_toStateFun_sum {d : ℕ} (body : Q (Store Var) d Unit)
    (b : Store Var → Prop) [DecidablePred b] {ι : Type*} [Fintype ι]
    (hbody : ∀ (Δ : ι → CQState (Store Var) d) (h : ∑ i, (Δ i).trace ≤ 1),
      body.toStateFun (CQState.sum Δ h) =
        CQState.sum (fun i ↦ body.toStateFun (Δ i))
          ((Finset.sum_le_sum fun i _ ↦ body.trace_toStateFun_le (Δ i)).trans h)) :
    ∀ (n : ℕ) (Δ : ι → CQState (Store Var) d) (h : ∑ i, (Δ i).trace ≤ 1),
      (Q.whileRec body b n).toStateFun (CQState.sum Δ h) =
        CQState.sum (fun i ↦ (Q.whileRec body b n).toStateFun (Δ i))
          ((Finset.sum_le_sum fun i _ ↦ (Q.whileRec body b n).trace_toStateFun_le (Δ i)).trans h) := by
  intro n
  induction n with
  | zero =>
      intro Δ h
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp [Q.whileRec, CQState.sum_coe, PartialDensityOperator.sum_coe]
  | succ n ihn =>
      intro Δ h
      simp only [Q.whileRec, Q.toStateFun_cqIf, Q.toStateFun_pure, Q.toStateFun_bind]
      have htrA : ∑ i, ((Q.whileRec body b n).toStateFun
          (body.toStateFun ((Δ i).restrict b))).trace ≤ 1 :=
        (Finset.sum_le_sum fun i _ ↦ ((Q.whileRec body b n).trace_toStateFun_le _).trans
          ((body.trace_toStateFun_le _).trans ((Δ i).trace_restrict_le b))).trans h
      have hA : (Q.whileRec body b n).toStateFun (body.toStateFun ((CQState.sum Δ h).restrict b)) =
          CQState.sum (fun i ↦ (Q.whileRec body b n).toStateFun
            (body.toStateFun ((Δ i).restrict b))) htrA := by
        rw [cqState_sum_restrict b Δ h, hbody, ihn]
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      have hA' := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1.mat) hA
      have hB' := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1.mat)
        (cqState_sum_restrict (fun σ ↦ ¬ b σ) Δ h)
      simp only [CQState.add_coe, CQState.sum_coe, PartialDensityOperator.add_coe,
        PartialDensityOperator.sum_coe, HermitianMat.mat_add, HermitianMat.mat_finset_sum] at hA' hB' ⊢
      rw [hA', hB', Finset.sum_add_distrib]

set_option maxHeartbeats 1000000 in
/-- `QProg.qWhile` acts linearly over finite sums of `CQState`s whenever its body does. -/
theorem interp_qWhile_toStateFun_sum {d : ℕ} [NeZero d] (b : Store Var → Prop) [DecidablePred b]
    (body : QProg Var d) {ι : Type*} [Fintype ι]
    (hbody : ∀ (Δ : ι → CQState (Store Var) d) (h : ∑ i, (Δ i).trace ≤ 1),
      (interp body).toStateFun (CQState.sum Δ h) =
        CQState.sum (fun i ↦ (interp body).toStateFun (Δ i))
          ((Finset.sum_le_sum fun i _ ↦ (interp body).trace_toStateFun_le (Δ i)).trans h))
    (Δ : ι → CQState (Store Var) d) (h : ∑ i, (Δ i).trace ≤ 1) :
    (interp (QProg.qWhile b body)).toStateFun (CQState.sum Δ h) =
      CQState.sum (fun i ↦ (interp (QProg.qWhile b body)).toStateFun (Δ i))
        ((Finset.sum_le_sum fun i _ ↦
          (interp (QProg.qWhile b body)).trace_toStateFun_le (Δ i)).trans h) := by
  let C : OmegaCompletePartialOrder.Chain (Q (Store Var) d Unit) :=
    ⟨Q.whileRec (interp body) b, Q.whileRec_monotone (interp body) b⟩
  let ch : ι → OmegaCompletePartialOrder.Chain (CQState (Store Var) d) := fun i ↦
    (C.map Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (Δ i))
  have htr_ch : ∀ n, ∑ i, (ch i n).trace ≤ 1 := fun n ↦
    (Finset.sum_le_sum fun i _ ↦ (Q.whileRec (interp body) b n).trace_toStateFun_le (Δ i)).trans h
  have hsup : CQState.sum (fun i ↦ OmegaCompletePartialOrder.ωSup (ch i))
        (sum_trace_ωSup_le_one ch htr_ch) =
      OmegaCompletePartialOrder.ωSup
        ⟨fun n ↦ CQState.sum (fun i ↦ ch i n) (htr_ch n),
         fun _ _ hle ↦ CQState.sum_mono fun i ↦ (ch i).monotone hle⟩ :=
    cqState_sum_ωSup ch htr_ch
  have hchain : (C.map Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (CQState.sum Δ h)) =
      ⟨fun n ↦ CQState.sum (fun i ↦ ch i n) (htr_ch n),
       fun _ _ hle ↦ CQState.sum_mono fun i ↦ (ch i).monotone hle⟩ := by
    ext n : 2
    exact whileRec_toStateFun_sum (interp body) b hbody n Δ h
  have hL : (interp (QProg.qWhile b body)).toStateFun (CQState.sum Δ h) =
      OmegaCompletePartialOrder.ωSup
        ((C.map Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (CQState.sum Δ h))) := rfl
  have hR : ∀ i, (interp (QProg.qWhile b body)).toStateFun (Δ i) =
      OmegaCompletePartialOrder.ωSup (ch i) := fun _ ↦ rfl
  calc (interp (QProg.qWhile b body)).toStateFun (CQState.sum Δ h)
      = OmegaCompletePartialOrder.ωSup
          ((C.map Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (CQState.sum Δ h))) := hL
    _ = OmegaCompletePartialOrder.ωSup
          ⟨fun n ↦ CQState.sum (fun i ↦ ch i n) (htr_ch n),
           fun _ _ hle ↦ CQState.sum_mono fun i ↦ (ch i).monotone hle⟩ :=
        congrArg OmegaCompletePartialOrder.ωSup hchain
    _ = CQState.sum (fun i ↦ OmegaCompletePartialOrder.ωSup (ch i))
          (sum_trace_ωSup_le_one ch htr_ch) := hsup.symm
    _ = CQState.sum (fun i ↦ (interp (QProg.qWhile b body)).toStateFun (Δ i))
          ((Finset.sum_le_sum fun i _ ↦
            (interp (QProg.qWhile b body)).trace_toStateFun_le (Δ i)).trans h) := by
        simp only [hR]

set_option maxHeartbeats 1000000 in
/-- **Universal `QProg` Additivity (`interp_sum`):**
Every `QProg` acts linearly over finite sums of `CQState`s! -/
theorem interp_sum {d : ℕ} [NeZero d] (p : QProg Var d) :
    ∀ {ι : Type*} [Fintype ι] (Δ : ι → CQState (Store Var) d) (h : ∑ i, (Δ i).trace ≤ 1),
      (interp p).toStateFun (CQState.sum Δ h) =
        CQState.sum (fun i ↦ (interp p).toStateFun (Δ i))
          ((Finset.sum_le_sum fun i _ ↦ (interp p).trace_toStateFun_le (Δ i)).trans h) := by
  induction p with
  | skip =>
      intro ι _ Δ h; rfl
  | abort =>
      intro ι _ Δ h
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp [CQState.sum_coe, PartialDensityOperator.sum_coe]
  | assign x e =>
      intro ι _ Δ h
      exact cqState_sum_map (·.subst x e) Δ h
  | qMeasure x ℳ =>
      intro ι _ Δ h
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp only [interp_qMeasure, Q.toStateFun_qMeasurement, CQState.qMeasurement,
        CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      have h1 := cqState_sum_conj (ℳ.1 o) (ℳ.le_one o) Δ h
      have h2 := cqState_sum_map (·.subst x (o.val : Store.Expr Var))
        (fun i ↦ (Δ i).conj (ℳ.1 o) (ℳ.le_one o))
        ((Finset.sum_le_sum fun i _ ↦ (Δ i).trace_conj_le (ℳ.1 o) (ℳ.le_one o)).trans h)
      have htr_o : ∑ i, (((Δ i).conj (ℳ.1 o) (ℳ.le_one o)).assign x (o.val : Store.Expr Var)).trace ≤ 1 := by
        simpa only [CQState.assign, CQState.trace_map] using
          (Finset.sum_le_sum fun i _ ↦ (Δ i).trace_conj_le (ℳ.1 o) (ℳ.le_one o)).trans h
      have h12 : ((CQState.sum Δ h).conj (ℳ.1 o) (ℳ.le_one o)).assign x (o.val : Store.Expr Var) =
          CQState.sum (fun i ↦ ((Δ i).conj (ℳ.1 o) (ℳ.le_one o)).assign x (o.val : Store.Expr Var)) htr_o := by
        simp only [CQState.assign]
        rw [h1]
        exact h2
      have h3 := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1.mat) h12
      simpa only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum] using h3
  | qSet =>
      intro ι _ Δ h
      exact cqState_sum_qSet Δ h
  | qAssign U =>
      intro ι _ Δ h
      exact cqState_sum_conj U.1 (by simp [← Matrix.star_eq_conjTranspose]) Δ h
  | qSeq c₁ c₂ ih₁ ih₂ =>
      intro ι _ Δ h
      simp only [interp_qSeq, Q.toStateFun_bind]
      rw [ih₁ Δ h, ih₂]
  | qIf b t e iht ihe =>
      intro ι _ Δ h
      simp only [interp_qIf, Q.toStateFun_cqIf]
      have hr1 := cqState_sum_restrict b Δ h
      have hr2 := cqState_sum_restrict (fun σ ↦ ¬ b σ) Δ h
      have htr : ∑ i, (((interp t).toStateFun ((Δ i).restrict b)).trace +
          ((interp e).toStateFun ((Δ i).restrict (¬ b ·))).trace) ≤ 1 := by
        calc ∑ i, (((interp t).toStateFun ((Δ i).restrict b)).trace +
              ((interp e).toStateFun ((Δ i).restrict (¬ b ·))).trace)
            ≤ ∑ i, (((Δ i).restrict b).trace + ((Δ i).restrict (¬ b ·)).trace) :=
              Finset.sum_le_sum fun i _ ↦ add_le_add
                ((interp t).trace_toStateFun_le _) ((interp e).trace_toStateFun_le _)
          _ = ∑ i, (Δ i).trace := Finset.sum_congr rfl fun i _ ↦
              CQState.trace_restrict_add_trace_restrict_not b (Δ i)
          _ ≤ 1 := h
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      have hA_eq : (interp t).toStateFun ((CQState.sum Δ h).restrict b) =
          CQState.sum (fun i ↦ (interp t).toStateFun ((Δ i).restrict b))
            ((Finset.sum_le_sum fun i _ ↦ (interp t).trace_toStateFun_le _).trans
              ((Finset.sum_le_sum fun i _ ↦ (Δ i).trace_restrict_le b).trans h)) := by
        rw [hr1]
        exact iht _ _
      have hB_eq : (interp e).toStateFun ((CQState.sum Δ h).restrict (¬ b ·)) =
          CQState.sum (fun i ↦ (interp e).toStateFun ((Δ i).restrict (¬ b ·)))
            ((Finset.sum_le_sum fun i _ ↦ (interp e).trace_toStateFun_le _).trans
              ((Finset.sum_le_sum fun i _ ↦ (Δ i).trace_restrict_le (¬ b ·)).trans h)) := by
        rw [hr2]
        exact ihe _ _
      have hA := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1.mat) hA_eq
      have hB := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1.mat) hB_eq
      simp only [CQState.add_coe, CQState.sum_coe, PartialDensityOperator.add_coe,
        PartialDensityOperator.sum_coe, HermitianMat.mat_add, HermitianMat.mat_finset_sum] at hA hB ⊢
      rw [hA, hB, Finset.sum_add_distrib]
  | qWhile b body ihb =>
      intro ι _ Δ h
      exact interp_qWhile_toStateFun_sum b body (fun Δ' h' ↦ ihb Δ' h') Δ h

/-- `whileRecCost` is monotone in its step count `n`. -/
lemma whileRecCost_monotone {d : ℕ}
    (bodyCost : CQState State d → ℝ≥0∞) (bodySem : CQState State d → CQState State d)
    (cond : State → Prop) [DecidablePred cond] (Δ : CQState State d) :
    Monotone (fun n ↦ whileRecCost bodyCost bodySem cond n Δ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n generalizing Δ with
  | zero => exact bot_le
  | succ n ih =>
      simp only [whileRecCost_succ]
      exact add_le_add le_rfl (ih _)

/-- Supremum of a finite sum of monotone `ℕ → ℝ≥0∞` sequences equals the sum of suprema. -/
lemma iSup_finset_sum_monotone {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Monotone (f i)) :
    (⨆ n, ∑ i ∈ s, f i n) = ∑ i ∈ s, ⨆ n, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [← ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      apply le_antisymm
      · exact iSup_le fun n ↦ add_le_add (le_iSup (f a) n)
          (le_iSup (fun m ↦ ∑ i ∈ s, f i m) n)
      · rw [ENNReal.iSup_add]
        refine iSup_le fun n₁ ↦ ?_
        rw [ENNReal.add_iSup]
        refine iSup_le fun n₂ ↦ ?_
        have h1 : f a n₁ ≤ f a (max n₁ n₂) :=
          hf a (Finset.mem_insert_self a s) (le_max_left n₁ n₂)
        have h2 : (∑ i ∈ s, f i n₂) ≤ ∑ i ∈ s, f i (max n₁ n₂) :=
          Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) (le_max_right n₁ n₂)
        exact (add_le_add h1 h2).trans (le_iSup (fun m ↦ f a m + ∑ i ∈ s, f i m) (max n₁ n₂))

/-- **Universal `QProg` Expected-Cost Additivity (`expectedCost_sum`):**
Expected resource cost of any `QProg` is additive over finite sums of `CQState`s! -/
theorem expectedCost_sum {d : ℕ} [NeZero d] (model : CostModel d) (p : QProg Var d) :
    ∀ {ι : Type*} [Fintype ι] (Δ : ι → CQState (Store Var) d) (h : ∑ i, (Δ i).trace ≤ 1),
      expectedCost model p (CQState.sum Δ h) = ∑ i, expectedCost model p (Δ i) := by
  induction p with
  | skip => intro ι _ Δ h; simp
  | abort => intro ι _ Δ h; simp
  | assign x e =>
      intro ι _ Δ h
      simp only [expectedCost_assign, CQState.trace_sum, ENNReal.coe_finset_sum, Finset.sum_mul]
  | qMeasure x ℳ =>
      intro ι _ Δ h
      simp only [expectedCost_qMeasure, CQState.trace_sum, ENNReal.coe_finset_sum, Finset.sum_mul]
  | qSet =>
      intro ι _ Δ h
      simp only [expectedCost_qSet, CQState.trace_sum, ENNReal.coe_finset_sum, Finset.sum_mul]
  | qAssign U =>
      intro ι _ Δ h
      simp only [expectedCost_qAssign, CQState.trace_sum, ENNReal.coe_finset_sum, Finset.sum_mul]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      intro ι _ Δ h
      simp only [expectedCost_qSeq, ih₁ Δ h, interp_sum c₁ Δ h, ih₂, Finset.sum_add_distrib]
  | qIf b t e iht ihe =>
      intro ι _ Δ h
      simp only [expectedCost_qIf, cqState_sum_restrict, iht, ihe, Finset.sum_add_distrib]
  | qWhile b body ihb =>
      intro ι _ Δ h
      simp only [expectedCost_qWhile]
      have hrec : ∀ (n : ℕ) (Δ' : ι → CQState (Store Var) d) (h' : ∑ i, (Δ' i).trace ≤ 1),
          whileRecCost (expectedCost model body) (interp body).toStateFun b n (CQState.sum Δ' h') =
            ∑ i, whileRecCost (expectedCost model body) (interp body).toStateFun b n (Δ' i) := by
        intro n
        induction n with
        | zero => intro Δ' h'; simp
        | succ n ihn =>
            intro Δ' h'
            simp only [whileRecCost_succ, cqState_sum_restrict, ihb, interp_sum body, ihn,
              Finset.sum_add_distrib]
      simp_rw [hrec _ Δ h]
      exact iSup_finset_sum_monotone Finset.univ _ fun i _ ↦
        whileRecCost_monotone _ _ _ (Δ i)

/-- **Universal Post-Measurement Projector Lemma:**
Immediately after `QProg.measureRegister res r`, any classical branch `σ` with `σ res = (x.val : ℤ)`
has its density matrix fixed by `r.basisOutcomeProjector x`! -/
theorem qMeasure_post_projector {nQ k : ℕ} (res : Var) (r : QRegister k nQ)
    (Δ : CQState (Store Var) (2 ^ nQ)) (σ : Store Var) (x : Fin (2 ^ k))
    (hres : σ res = (x.val : ℤ)) :
    let Δ' := (interp (QProg.measureRegister res r)).toStateFun Δ
    r.basisOutcomeProjector x * (Δ' σ).1.mat * r.basisOutcomeProjector x = (Δ' σ).1.mat := by
  intro Δ'
  set Px := r.basisOutcomeProjector x
  let ℳ := r.computationalBasisMeasurement.toMeasurement
  have hterm0 : ∀ (o : Fin (2 ^ k)), o ≠ x →
      ((Δ.conj (ℳ.1 o) (ℳ.le_one o)).assign res (o.val : Store.Expr Var) σ).1 = 0 := by
    intro o ho
    haveI : IsEmpty {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ} :=
      ⟨fun u ↦ ho <| Fin.ext <| Int.ofNat.inj <| by
        have h1 : (o.val : ℤ) = σ res := by simpa [Store.subst] using congrFun u.2 res
        exact h1.trans hres⟩
    exact tsum_empty
  have hΔ'_eq : (Δ' σ).1.mat =
      (∑' τ : {τ : Store Var // τ.subst res (x.val : Store.Expr Var) = σ},
        (Δ.conj (ℳ.1 x) (ℳ.le_one x) τ.1).1).mat := by
    simp only [Δ', QProg.measureRegister, interp_qMeasure, QMonad.Q.toStateFun_qMeasurement,
      CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
      HermitianMat.mat_finset_sum]
    rw [Finset.sum_eq_single x]
    · rfl
    · intro o _ ho
      change ((Δ.conj (ℳ.1 o) (ℳ.le_one o)).assign res (o.val : Store.Expr Var) σ).1.mat = 0
      rw [hterm0 o ho, HermitianMat.mat_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hΔ'_eq, HermitianMat.mat_tsum]
  have hsum_m : Summable (fun τ : {τ : Store Var // τ.subst res (x.val : Store.Expr Var) = σ} ↦
      (Δ.conj (ℳ.1 x) (ℳ.le_one x) τ.1).1.mat) :=
    Summable.hermitianMatMat ((Δ.conj (ℳ.1 x) (ℳ.le_one x)).summable.subtype _)
  have hmap := ContinuousLinearMap.map_tsum
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun M ↦ Px * M * Px
         map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
        Operator (2 ^ nQ) →ₗ[ℂ] Operator (2 ^ nQ))) hsum_m
  have hmap' : Px * (∑' τ : {τ : Store Var // τ.subst res (x.val : Store.Expr Var) = σ},
        (Δ.conj (ℳ.1 x) (ℳ.le_one x) τ.1).1.mat) * Px =
      ∑' τ : {τ : Store Var // τ.subst res (x.val : Store.Expr Var) = σ},
        Px * (Δ.conj (ℳ.1 x) (ℳ.le_one x) τ.1).1.mat * Px := hmap
  rw [hmap']
  refine tsum_congr fun τ ↦ ?_
  simp only [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
  simp only [ℳ, CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply,
    QRegister.basisOutcomeProjector_conjTranspose, Px]
  calc r.basisOutcomeProjector x *
        (r.basisOutcomeProjector x * (Δ τ.1).1.mat * r.basisOutcomeProjector x) *
        r.basisOutcomeProjector x
      = (r.basisOutcomeProjector x * r.basisOutcomeProjector x) * (Δ τ.1).1.mat *
          (r.basisOutcomeProjector x * r.basisOutcomeProjector x) := by simp only [Matrix.mul_assoc]
    _ = r.basisOutcomeProjector x * (Δ τ.1).1.mat * r.basisOutcomeProjector x := by
          rw [QRegister.basisOutcomeProjector_mul_self]

end QProgLinearity

/-! ## 2. Exact Sector Partition (`sectorMap`, `sectorIso`, `embedSectorState`) & Encoding -/

section SectorPartition

/-- Unique global basis index on `seqWMQubits n m k` with `rOracle = a` and `rFound = y`. -/
noncomputable def sectorMap (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (a : Fin (2 ^ ((n + 1) * m))) : Fin (2 ^ seqWMQubits n m k) :=
  (rOracle n m k).replaceIndex ((rFound n m k).replaceIndex 0 y) a

@[simp]
lemma extractIndex_rOracle_sectorMap (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (a : Fin (2 ^ ((n + 1) * m))) :
    (rOracle n m k).extractIndex (sectorMap n m k y a) = a := by
  simp [sectorMap]

@[simp]
lemma extractIndex_rFound_sectorMap (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (a : Fin (2 ^ ((n + 1) * m))) :
    (rFound n m k).extractIndex (sectorMap n m k y a) = y := by
  unfold sectorMap
  rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ (rOracle_disjoint_rFound n m k).symm,
    QRegister.extractIndex_replaceIndex]

lemma sectorMap_extract (n m k : ℕ) (g : Fin (2 ^ seqWMQubits n m k)) :
    sectorMap n m k ((rFound n m k).extractIndex g) ((rOracle n m k).extractIndex g) = g := by
  apply (basisBits (seqWMQubits n m k)).injective
  funext w
  by_cases hw : w.val < (n + 1) * m
  · have hmem : w = rOracle n m k ⟨w.val, hw⟩ := by apply Fin.ext; simp [rOracle]
    rw [hmem, ← QRegister.basisBits_extractIndex (r := rOracle n m k),
      extractIndex_rOracle_sectorMap, QRegister.basisBits_extractIndex]
  · have hmem : w = rFound n m k ⟨w.val - (n + 1) * m, by
        have hwlt := w.isLt; simp only [seqWMQubits] at hwlt; omega⟩ := by
      apply Fin.ext; simp [rFound]; omega
    rw [hmem, ← QRegister.basisBits_extractIndex (r := rFound n m k),
      extractIndex_rFound_sectorMap, QRegister.basisBits_extractIndex]

lemma sectorMap_injective (n m k : ℕ) (y : Fin (2 ^ (k * n))) :
    Function.Injective (sectorMap n m k y) := fun a₁ a₂ h ↦ by
  have := congrArg (rOracle n m k).extractIndex h
  simpa using this

lemma sectorMap_eq_iff (n m k : ℕ) (y : Fin (2 ^ (k * n))) (a : Fin (2 ^ ((n + 1) * m)))
    (g : Fin (2 ^ seqWMQubits n m k)) :
    g = sectorMap n m k y a ↔
      (rFound n m k).extractIndex g = y ∧ (rOracle n m k).extractIndex g = a := by
  constructor
  · rintro rfl; simp
  · rintro ⟨hy, ha⟩; rw [← hy, ← ha, sectorMap_extract]

/-- Column isometry embedding `(n + 1) * m`-qubit operators/states into sector `rFound = y`. -/
noncomputable def sectorIso (n m k : ℕ) (y : Fin (2 ^ (k * n))) :
    Matrix (Fin (2 ^ seqWMQubits n m k)) (Fin (2 ^ ((n + 1) * m))) ℂ :=
  Matrix.of fun g a ↦ if g = sectorMap n m k y a then 1 else 0

@[simp]
lemma sectorIso_apply (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (g : Fin (2 ^ seqWMQubits n m k)) (a : Fin (2 ^ ((n + 1) * m))) :
    sectorIso n m k y g a = if g = sectorMap n m k y a then 1 else 0 := rfl

lemma sectorIso_conjTranspose_mul_self (n m k : ℕ) (y : Fin (2 ^ (k * n))) :
    (sectorIso n m k y)ᴴ * sectorIso n m k y = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIso_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (sectorMap n m k y a)]
  · simp only [↓reduceIte, star_one, one_mul]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : sectorMap n m k y a ≠ sectorMap n m k y b :=
        fun h ↦ hab (sectorMap_injective n m k y h)
      simp [hab, hne]
  · intro g _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sectorIso_le_one (n m k : ℕ) (y : Fin (2 ^ (k * n))) :
    (sectorIso n m k y)ᴴ * sectorIso n m k y ≤ 1 := by
  rw [sectorIso_conjTranspose_mul_self]

/-- Embed a local `((n + 1) * m)`-qubit `CQState` cleanly into sector `rFound = y`. -/
noncomputable def embedSectorState {State : Type*} (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (Δ : CQState State (2 ^ ((n + 1) * m))) : CQState State (2 ^ seqWMQubits n m k) :=
  Δ.conj (sectorIso n m k y) (sectorIso_le_one n m k y)

lemma trace_hermitianMat_conj_isometry {d d' : ℕ} (V : Matrix (Fin d) (Fin d') ℂ)
    (hV : Vᴴ * V = 1) (A : HermitianMat (Fin d') ℂ) :
    (A.conj V).trace = A.trace := by
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace,
    HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

@[simp]
lemma trace_embedSectorState {State : Type*} (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (Δ : CQState State (2 ^ ((n + 1) * m))) :
    (embedSectorState n m k y Δ).trace = Δ.trace := by
  ext
  simp only [CQState.coe_trace_eq_tsum, embedSectorState, CQState.conj_coe,
    PartialDensityOperator.conj_coe]
  exact tsum_congr fun σ ↦ trace_hermitianMat_conj_isometry _ (sectorIso_conjTranspose_mul_self n m k y) _

lemma embedSectorState_restrict {State : Type*} (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (cond : State → Prop) [DecidablePred cond]
    (Δ : CQState State (2 ^ ((n + 1) * m))) :
    (embedSectorState n m k y Δ).restrict cond =
      embedSectorState n m k y (Δ.restrict cond) := by
  refine Subtype.ext <| funext fun σ ↦ ?_
  simp only [embedSectorState, CQState.restrict_coe, CQState.conj_coe]
  split_ifs
  · rfl
  · ext1; simp [PartialDensityOperator.conj_coe]

lemma embedSectorState_add {State : Type*} (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (Δ₁ Δ₂ : CQState State (2 ^ ((n + 1) * m))) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (embedSectorState n m k y Δ₁).add (embedSectorState n m k y Δ₂)
        (by simpa [trace_embedSectorState] using h) =
      embedSectorState n m k y (Δ₁.add Δ₂ h) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp [embedSectorState, CQState.add_coe, CQState.conj_coe, PartialDensityOperator.add_coe,
    PartialDensityOperator.conj_coe, Matrix.mul_add, Matrix.add_mul]

lemma embedSectorState_zero {State : Type*} (n m k : ℕ) (y : Fin (2 ^ (k * n))) :
    embedSectorState (State := State) n m k y 0 = 0 := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp [embedSectorState]

lemma embedSectorState_map {State State' : Type*} (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (f : State → State') (Δ : CQState State (2 ^ ((n + 1) * m))) :
    (embedSectorState n m k y Δ).map f = embedSectorState n m k y (Δ.map f) :=
  (CQState.conj_map Δ f (sectorIso n m k y) (sectorIso_le_one n m k y)).symm

/-- Intertwining lemma for ANY `rOracle`-embedded matrix `A` with `sectorIso n m k y`. -/
lemma embedMatrix_rOracle_mul_sectorIso (n m k : ℕ) (y : Fin (2 ^ (k * n)))
    (A : Matrix (Fin (2 ^ ((n + 1) * m))) (Fin (2 ^ ((n + 1) * m))) ℂ) :
    (rOracle n m k).embedMatrix A * sectorIso n m k y = sectorIso n m k y * A := by
  ext g b
  simp only [Matrix.mul_apply, sectorIso_apply]
  rw [Finset.sum_eq_single (sectorMap n m k y b)]
  · simp only [↓reduceIte, mul_one, QRegister.embedMatrix_apply_of_agreeOutside,
      extractIndex_rOracle_sectorMap]
    by_cases hy : (rFound n m k).extractIndex g = y
    · have hag : (rOracle n m k).AgreeOutside g (sectorMap n m k y b) := by
        intro q hq
        have hge : (n + 1) * m ≤ q.val := by
          by_contra hlt
          push_neg at hlt
          exact hq ⟨⟨q.val, hlt⟩, by apply Fin.ext; simp [rOracle]⟩
        have hmem : q = rFound n m k ⟨q.val - (n + 1) * m, by
            have hqlt := q.isLt; simp only [seqWMQubits] at hqlt; omega⟩ := by
          apply Fin.ext; simp [rFound]; omega
        rw [hmem, ← QRegister.basisBits_extractIndex (r := rFound n m k),
          ← QRegister.basisBits_extractIndex (r := rFound n m k),
          extractIndex_rFound_sectorMap, hy]
      rw [if_pos hag, mul_one]
      rw [Finset.sum_eq_single ((rOracle n m k).extractIndex g)]
      · rw [if_pos (by rw [← hy, sectorMap_extract]), one_mul]
      · intro a _ hne
        have : g ≠ sectorMap n m k y a := fun h ↦ hne ((sectorMap_eq_iff n m k y a g).mp h).2.symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hnag : ¬ (rOracle n m k).AgreeOutside g (sectorMap n m k y b) := by
        intro hag; apply hy
        apply (basisBits (k * n)).injective; funext i
        rw [QRegister.basisBits_extractIndex, ← extractIndex_rFound_sectorMap n m k y b,
          QRegister.basisBits_extractIndex]
        exact hag (rFound n m k i) (by
          rintro ⟨j, hj⟩
          exact Set.disjoint_left.mp (rOracle_disjoint_rFound n m k) ⟨j, hj⟩ ⟨i, rfl⟩)
      rw [if_neg hnag, mul_zero]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have : g ≠ sectorMap n m k y a := fun h ↦ hy ((sectorMap_eq_iff n m k y a g).mp h).1
      simp [this]
  · intro g' _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Extracting slot `j : Fin k` from an `rFound` basis index `y : Fin (2 ^ (k * n))`. -/
def foundSlotVal (n k : ℕ) (y : Fin (2 ^ (k * n))) (j : Fin k) : Fin (2 ^ n) :=
  (QRegister.block (j.val * n) n (by nlinarith [j.isLt])).extractIndex y

/-- Replacing slot `j : Fin k` of `y : Fin (2 ^ (k * n))` with `x : Fin (2 ^ n)`. -/
noncomputable def setFoundSlot (n k : ℕ) (y : Fin (2 ^ (k * n))) (j : Fin k) (x : Fin (2 ^ n)) :
    Fin (2 ^ (k * n)) :=
  (QRegister.block (j.val * n) n (by nlinarith [j.isLt])).replaceIndex y x

@[simp]
lemma foundSlotVal_setFoundSlot_self (n k : ℕ) (y : Fin (2 ^ (k * n))) (j : Fin k)
    (x : Fin (2 ^ n)) :
    foundSlotVal n k (setFoundSlot n k y j x) j = x := by
  simp [foundSlotVal, setFoundSlot]

lemma foundSlotVal_setFoundSlot_of_ne (n k : ℕ) (y : Fin (2 ^ (k * n))) {j₁ j₂ : Fin k}
    (hne : j₁ ≠ j₂) (x : Fin (2 ^ n)) :
    foundSlotVal n k (setFoundSlot n k y j₁ x) j₂ = foundSlotVal n k y j₂ := by
  unfold foundSlotVal setFoundSlot
  apply QRegister.extractIndex_replaceIndex_of_disjoint
  rw [QRegister.disjoint_iff]
  intro a b h
  have hv := congrArg Fin.val h
  simp only [QRegister.block_apply_val] at hv
  have hne_v : j₂.val ≠ j₁.val := fun heq ↦ hne (Fin.ext heq.symm)
  rcases lt_or_gt_of_ne hne_v with hlt | hgt
  · have : (j₂.val + 1) * n ≤ j₁.val * n := Nat.mul_le_mul_right n hlt
    nlinarith [a.isLt, b.isLt]
  · have : (j₁.val + 1) * n ≤ j₂.val * n := Nat.mul_le_mul_right n hgt
    nlinarith [a.isLt, b.isLt]

lemma extractIndex_rFoundSlot_eq (n m k : ℕ) (g : Fin (2 ^ seqWMQubits n m k)) (j : Fin k) :
    (rFoundSlot n m k j).extractIndex g = foundSlotVal n k ((rFound n m k).extractIndex g) j := by
  have hw : ∀ a : Fin n, (rFoundSlot n m k j) a =
      (rFound n m k) ((QRegister.block (j.val * n) n (by nlinarith [j.isLt])) a) := by
    intro a
    apply Fin.ext
    simp only [rFoundSlot, rFound, QRegister.block_apply_val]
    omega
  apply (basisBits n).injective; funext a
  rw [QRegister.basisBits_extractIndex, foundSlotVal, QRegister.basisBits_extractIndex,
    QRegister.basisBits_extractIndex, hw a]

/-- Prefix set `F_f(y)` of elements stored in slots `0 .. f - 1` of `y : Fin (2 ^ (k * n))`. -/
def foundPrefixSetY (n k f : ℕ) (hf : f ≤ k) (y : Fin (2 ^ (k * n))) : Finset (Fin (2 ^ n)) :=
  (Finset.univ : Finset (Fin f)).image fun j ↦ foundSlotVal n k y ⟨j.val, lt_of_lt_of_le j.isLt hf⟩

lemma foundPrefixSet_eq_foundPrefixSetY (n m k f : ℕ) (hf : f ≤ k)
    (g : Fin (2 ^ seqWMQubits n m k)) :
    foundPrefixSet n m k f hf g = foundPrefixSetY n k f hf ((rFound n m k).extractIndex g) := by
  unfold foundPrefixSet foundPrefixSetY
  refine Finset.image_congr fun j _ ↦ extractIndex_rFoundSlot_eq n m k g _

/-- **Exact Little-Endian Base-`2 ^ n` Encoding Theorem:**
For every `y : Fin (2 ^ (k * n))`, its integer value `y.val` is literally
`encodeTargetsNat n k (foundSlotVal n k y)`! -/
theorem val_eq_encodeTargetsNat (n k : ℕ) (y : Fin (2 ^ (k * n))) :
    y.val = encodeTargetsNat n k (foundSlotVal n k y) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hy0 : y.val = 0 := by have hylt := y.isLt; simp at hylt; omega
    rw [hy0]
    unfold encodeTargetsNat
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : (foundSlotVal 0 k y j).val = 0 := by
      have hflt := (foundSlotVal 0 k y j).isLt; simp at hflt; omega
    simp [this]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hlt : encodeTargetsNat n k (foundSlotVal n k y) < 2 ^ (k * n) := by
    have hB : 0 < 2 ^ n := by positivity
    have hsum : encodeTargetsNat n k (foundSlotVal n k y) =
        ∑ t ∈ Finset.range k, (if ht : t < k then (foundSlotVal n k y ⟨t, ht⟩).val else 0) * (2 ^ n) ^ t := by
      unfold encodeTargetsNat
      rw [← Fin.sum_univ_eq_sum_range _ k]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hsum, Nat.mul_comm k n, pow_mul]
    apply sum_digits_lt_pow hB k
    intro t ht
    simp only [ht, ↓reduceDIte]
    exact (foundSlotVal n k y ⟨t, ht⟩).isLt
  let z : Fin (2 ^ (k * n)) := ⟨encodeTargetsNat n k (foundSlotVal n k y), hlt⟩
  suffices h : y = z from congrArg Fin.val h
  apply (basisBits (k * n)).injective
  funext p
  let j : ℕ := p.val / n
  let r : ℕ := p.val % n
  have hp_lt : p.val < k * n := p.isLt
  have hj : j < k := (Nat.div_lt_iff_lt_mul hn_pos).mpr hp_lt
  have hr : r < n := Nat.mod_lt p.val hn_pos
  have hp_eq : p.val = j * n + r := by
    dsimp only [j, r]
    rw [Nat.mul_comm (p.val / n) n]
    exact (Nat.div_add_mod p.val n).symm
  have hL : basisBits (k * n) y p = (((foundSlotVal n k y ⟨j, hj⟩).val / 2 ^ r) % 2 : ℕ) := by
    have hp_blk : p = QRegister.block ((⟨j, hj⟩ : Fin k).val * n) n (by nlinarith) ⟨r, hr⟩ := by
      apply Fin.ext; simp [QRegister.block_apply_val, hp_eq]
    rw [hp_blk, ← QRegister.basisBits_extractIndex (r := QRegister.block ((⟨j, hj⟩ : Fin k).val * n) n (by nlinarith))]
    change basisBits n (foundSlotVal n k y ⟨j, hj⟩) ⟨r, hr⟩ = _
    rw [basisBits_eq_div_mod]
  have hR : basisBits (k * n) z p = (((foundSlotVal n k y ⟨j, hj⟩).val / 2 ^ r) % 2 : ℕ) := by
    rw [basisBits_eq_div_mod]
    have hpow : 2 ^ p.val = (2 ^ n) ^ j * 2 ^ r := by
      rw [hp_eq, pow_add, ← pow_mul, Nat.mul_comm n j]
    have hmod_div : ∀ a : ℕ, ((a % 2 ^ n) / 2 ^ r) % 2 = (a / 2 ^ r) % 2 := by
      intro a
      have hdiv : 2 ^ r * 2 ∣ 2 ^ n := by
        rw [← pow_succ]
        exact pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdiv
      have hsplit : a = a % 2 ^ n + (a / 2 ^ n * c * 2) * 2 ^ r := by
        have := (Nat.div_add_mod a (2 ^ n)).symm
        calc a = a % 2 ^ n + 2 ^ n * (a / 2 ^ n) := by omega
          _ = a % 2 ^ n + (2 ^ r * 2 * c) * (a / 2 ^ n) := by rw [hc]
          _ = a % 2 ^ n + (a / 2 ^ n * c * 2) * 2 ^ r := by ring
      conv_rhs => rw [hsplit]
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ r), Nat.add_mul_mod_self_right]
    have hdig : (z.val / (2 ^ n) ^ j) % 2 ^ n = (foundSlotVal n k y ⟨j, hj⟩).val :=
      encodeTargetsNat_digit n k (foundSlotVal n k y) ⟨j, hj⟩
    rw [hpow, ← Nat.div_div_eq_div_mul, ← hmod_div, hdig]
  rw [hL, hR]

end SectorPartition

/-! ## 3. Universal Black-Box `liftWithExclude` Functor & Mid-Circuit Reset Theorems -/

section LiftAndReset

variable {Var : Type} [DecidableEq Var]

/-- Structural predicate: every `.step U` in `c` has purely imaginary matrix entries (`re = 0`),
and every `.oracle r` acts on the full oracle register `QRegister.whole ((n + 1) * m)`. -/
def IsLiftableCircuit {w : ℕ} :
    OracleDynamicCircuit (Unitary (2 ^ w)) Var w w → Prop
  | .skip => True
  | .step U => ∀ i j, (U.1 i j).re = 0
  | .oracle r => r = QRegister.whole w
  | .measure _ _ => True
  | @OracleDynamicCircuit.qIf _ _ _ _ _ _ t e => IsLiftableCircuit t ∧ IsLiftableCircuit e
  | @OracleDynamicCircuit.qWhile _ _ _ _ _ _ body => IsLiftableCircuit body
  | .seq c₁ c₂ => IsLiftableCircuit c₁ ∧ IsLiftableCircuit c₂

lemma isLiftableCircuit_sequence {w : ℕ}
    (cs : List (OracleDynamicCircuit (Unitary (2 ^ w)) Var w w))
    (h : ∀ c ∈ cs, IsLiftableCircuit c) :
    IsLiftableCircuit (OracleDynamicCircuit.sequence cs) := by
  induction cs with
  | nil => simp [OracleDynamicCircuit.sequence, IsLiftableCircuit]
  | cons a tl ih =>
      simp only [OracleDynamicCircuit.sequence, IsLiftableCircuit]
      exact ⟨h a (by simp), ih fun c hc ↦ h c (by simp [hc])⟩

/-- Lift ANY `((n + 1) * m)`-qubit `OracleDynamicCircuit` onto `rOracle` inside `seqWMQubits n m k`
with coherent live exclusion `uExcludePrefix n m k f hf` appended after every `.oracle` call! -/
noncomputable def liftWithExclude (n m k f : ℕ) (hf : f ≤ k) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) →
    OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m)
  | .skip => .skip
  | .step U => .step ((rOracle n m k).embedUnitary U)
  | .oracle r => .seq (.oracle ((rOracle n m k).compose r)) (.step (uExcludePrefix n m k f hf))
  | .measure v r => .measure v ((rOracle n m k).compose r)
  | @OracleDynamicCircuit.qIf _ _ _ _ b _ t e =>
      .qIf b (liftWithExclude n m k f hf t) (liftWithExclude n m k f hf e)
  | @OracleDynamicCircuit.qWhile _ _ _ _ b _ body =>
      .qWhile b (liftWithExclude n m k f hf body)
  | .seq c₁ c₂ => .seq (liftWithExclude n m k f hf c₁) (liftWithExclude n m k f hf c₂)

/-- Any unitary whose entries all have `re = 0` costs `0` under `CostModel.ofEmbeddedOracle O`
whenever `O` has at least one entry with `re ≠ 0`. -/
lemma ofEmbeddedOracle_unitaryCost_of_re_zero {Q w : ℕ} (O : Unitary (2 ^ w))
    (hOnz : ∃ a b, (O.1 a b).re ≠ 0) (U : Unitary (2 ^ Q)) (hU : ∀ i j, (U.1 i j).re = 0) :
    (CostModel.ofEmbeddedOracle O).unitaryCost U = 0 := by
  unfold CostModel.ofEmbeddedOracle
  simp only [ite_eq_right_iff]
  rintro ⟨r, hr⟩
  exfalso
  obtain ⟨a, b, hnz⟩ := hOnz
  have hEntry := congrFun (congrFun (congrArg Subtype.val hr) (r.replaceIndex 0 a)) (r.replaceIndex 0 b)
  simp only [QRegister.embedUnitary_val, QRegister.embedMatrix_apply,
    QRegister.extractIndex_replaceIndex, QRegister.basisSplitEquiv_replaceIndex, ↓reduceIte,
    mul_one] at hEntry
  have hre := congrArg Complex.re hEntry
  rw [hU] at hre
  exact hnz hre.symm

lemma embedUnitary_re_zero {Q w : ℕ} (r : QRegister w Q) (U : Unitary (2 ^ w))
    (hU : ∀ i j, (U.1 i j).re = 0) :
    ∀ g₁ g₂, ((r.embedUnitary U).1 g₁ g₂).re = 0 := by
  intro g₁ g₂
  simp only [QRegister.embedUnitary_val, QRegister.embedMatrix_apply]
  split_ifs
  · rw [mul_one]; exact hU _ _
  · simp

/-- **Universal Black-Box Lifting Theorem (`liftWithExclude_sector`):**
On any sector `y : Fin (2 ^ (k * n))` where `uExcludePrefix * rOracle(O_S)` intertwines with
`O_excl` up to global phase `i`, running `liftWithExclude n m k f hf c` on `embedSectorState y Δ`
produces the EXACT embedded output state AND EXACT expected oracle cost of running `c` with
`O_excl` on `Δ`! -/
theorem liftWithExclude_sector {n m k f : ℕ} (hf : f ≤ k)
    (y : Fin (2 ^ (k * n)))
    (O_S O_excl : Unitary (2 ^ ((n + 1) * m)))
    (hOS_real : ∀ i j, (O_S.1 i j).im = 0)
    (hOS_nz : ∃ i j, (O_S.1 i j).re ≠ 0)
    (hOexcl_nz : ∃ i j, (O_excl.1 i j).re ≠ 0)
    (hintertwine : (uExcludePrefix n m k f hf).1 * ((rOracle n m k).embedUnitary O_S).1 *
      sectorIso n m k y = Complex.I • (sectorIso n m k y * O_excl.1))
    (c : OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m))
    (hlift : IsLiftableCircuit c) :
    ∀ Δ : CQState (Store Var) (2 ^ ((n + 1) * m)),
      (interp ((liftWithExclude n m k f hf c).compile QProg.qAssign O_S)).toStateFun
        (embedSectorState n m k y Δ) =
      embedSectorState n m k y
        ((interp (c.compile QProg.qAssign O_excl)).toStateFun Δ) ∧
      expectedCost (CostModel.ofEmbeddedOracle O_S)
        ((liftWithExclude n m k f hf c).compile QProg.qAssign O_S)
        (embedSectorState n m k y Δ) =
      expectedCost (CostModel.ofEmbeddedOracle O_excl)
        (c.compile QProg.qAssign O_excl) Δ := by
  induction c with
  | skip =>
      intro Δ; exact ⟨rfl, rfl⟩
  | step U =>
      intro Δ
      constructor
      · refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp only [liftWithExclude, OracleDynamicCircuit.compile_step, interp_qAssign,
          Q.toStateFun_qAssign, CQState.qAssign_val, embedSectorState, CQState.conj_coe,
          PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, QRegister.embedUnitary_val]
        have hM := embedMatrix_rOracle_mul_sectorIso n m k y U.1
        have hMh : (sectorIso n m k y)ᴴ * ((rOracle n m k).embedMatrix U.1)ᴴ =
            U.1ᴴ * (sectorIso n m k y)ᴴ := by
          have := congrArg Matrix.conjTranspose hM
          simpa [Matrix.conjTranspose_mul] using this
        calc (rOracle n m k).embedMatrix U.1 *
              (sectorIso n m k y * (Δ σ).1.mat * (sectorIso n m k y)ᴴ) *
              ((rOracle n m k).embedMatrix U.1)ᴴ
            = ((rOracle n m k).embedMatrix U.1 * sectorIso n m k y) * (Δ σ).1.mat *
                ((sectorIso n m k y)ᴴ * ((rOracle n m k).embedMatrix U.1)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = (sectorIso n m k y * U.1) * (Δ σ).1.mat * (U.1ᴴ * (sectorIso n m k y)ᴴ) := by
                rw [hM, hMh]
          _ = _ := by simp only [Matrix.mul_assoc]
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_step, expectedCost_qAssign,
          trace_embedSectorState,
          ofEmbeddedOracle_unitaryCost_of_re_zero O_S hOS_nz _
            (embedUnitary_re_zero (rOracle n m k) U hlift),
          ofEmbeddedOracle_unitaryCost_of_re_zero O_excl hOexcl_nz U hlift]
  | oracle r =>
      intro Δ
      have hr : r = QRegister.whole ((n + 1) * m) := hlift
      subst hr
      have hcomp : (rOracle n m k).compose (QRegister.whole ((n + 1) * m)) = rOracle n m k := by
        ext i; rfl
      constructor
      · refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp only [liftWithExclude, hcomp, OracleDynamicCircuit.compile_seq,
          OracleDynamicCircuit.compile_oracle, OracleDynamicCircuit.compile_step,
          QRegister.whole_embedUnitary, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
          Q.toStateFun_qAssign, CQState.qAssign_val, embedSectorState, CQState.conj_coe,
          PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
        have hMh : (sectorIso n m k y)ᴴ * ((rOracle n m k).embedUnitary O_S).1ᴴ *
            (uExcludePrefix n m k f hf).1ᴴ =
            (-Complex.I) • (O_excl.1ᴴ * (sectorIso n m k y)ᴴ) := by
          have := congrArg Matrix.conjTranspose hintertwine
          simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_I, Matrix.mul_assoc] using this
        calc (uExcludePrefix n m k f hf).1 *
              (((rOracle n m k).embedUnitary O_S).1 *
                (sectorIso n m k y * (Δ σ).1.mat * (sectorIso n m k y)ᴴ) *
                ((rOracle n m k).embedUnitary O_S).1ᴴ) *
              (uExcludePrefix n m k f hf).1ᴴ
            = ((uExcludePrefix n m k f hf).1 * ((rOracle n m k).embedUnitary O_S).1 *
                sectorIso n m k y) * (Δ σ).1.mat *
              ((sectorIso n m k y)ᴴ * ((rOracle n m k).embedUnitary O_S).1ᴴ *
                (uExcludePrefix n m k f hf).1ᴴ) := by simp only [Matrix.mul_assoc]
          _ = (Complex.I • (sectorIso n m k y * O_excl.1)) * (Δ σ).1.mat *
              ((-Complex.I) • (O_excl.1ᴴ * (sectorIso n m k y)ᴴ)) := by rw [hintertwine, hMh]
          _ = (-Complex.I * Complex.I) •
              (sectorIso n m k y * (O_excl.1 * (Δ σ).1.mat * O_excl.1ᴴ) * (sectorIso n m k y)ᴴ) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = _ := by
                have hi : -Complex.I * Complex.I = 1 := by simp
                rw [hi, one_smul]
      · simp only [liftWithExclude, hcomp, OracleDynamicCircuit.compile_seq,
          OracleDynamicCircuit.compile_oracle, OracleDynamicCircuit.compile_step,
          QRegister.whole_embedUnitary, expectedCost_qSeq, expectedCost_qAssign,
          interp_qAssign, Q.toStateFun_qAssign, CQState.trace_qAssign, trace_embedSectorState,
          CostModel.ofEmbeddedOracle_unitaryCost_embedUnitary,
          ofEmbeddedOracle_unitaryCost_uExcludePrefix hf O_S hOS_real hOS_nz]
        have hself : (CostModel.ofEmbeddedOracle O_excl).unitaryCost O_excl = 1 := by
          simpa [QRegister.whole_embedUnitary] using
            CostModel.ofEmbeddedOracle_unitaryCost_embedUnitary O_excl (QRegister.whole ((n + 1) * m))
        simp [hself]
  | measure v r =>
      intro Δ
      constructor
      · refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp only [liftWithExclude, OracleDynamicCircuit.compile_measure, QProg.measureRegister,
          interp_qMeasure, QMonad.Q.toStateFun_qMeasurement, CQState.qMeasurement,
          embedSectorState, CQState.conj_coe, CQState.sum_coe, PartialDensityOperator.conj_coe,
          PartialDensityOperator.sum_coe, HermitianMat.conj_apply_mat, HermitianMat.mat_finset_sum,
          Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        let M1 := ((rOracle n m k).compose r).computationalBasisMeasurement.toMeasurement
        let M2 := r.computationalBasisMeasurement.toMeasurement
        have hP : ((rOracle n m k).compose r).basisOutcomeProjector o * sectorIso n m k y =
            sectorIso n m k y * r.basisOutcomeProjector o := by
          rw [QRegister.basisOutcomeProjector, QRegister.embedMatrix_compose,
            ← QRegister.basisOutcomeProjector]
          exact embedMatrix_rOracle_mul_sectorIso n m k y (r.basisOutcomeProjector o)
        have hPh : (sectorIso n m k y)ᴴ * (((rOracle n m k).compose r).basisOutcomeProjector o)ᴴ =
            (r.basisOutcomeProjector o)ᴴ * (sectorIso n m k y)ᴴ := by
          have := congrArg Matrix.conjTranspose hP
          simpa [Matrix.conjTranspose_mul] using this
        have hstep : ((embedSectorState n m k y Δ).conj (M1.1 o) (M1.le_one o)) =
            embedSectorState n m k y (Δ.conj (M2.1 o) (M2.le_one o)) := by
          refine Subtype.ext <| funext fun τ ↦ Subtype.ext <| HermitianMat.ext ?_
          simp only [embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
            HermitianMat.conj_apply_mat]
          simp only [M1, M2, CompleteMeasurement.toMeasurement,
            QRegister.computationalBasisMeasurement_apply]
          calc ((rOracle n m k).compose r).basisOutcomeProjector o *
                (sectorIso n m k y * (Δ τ).1.mat * (sectorIso n m k y)ᴴ) *
                (((rOracle n m k).compose r).basisOutcomeProjector o)ᴴ
              = (((rOracle n m k).compose r).basisOutcomeProjector o * sectorIso n m k y) *
                  (Δ τ).1.mat *
                  ((sectorIso n m k y)ᴴ * (((rOracle n m k).compose r).basisOutcomeProjector o)ᴴ) := by
                  simp only [Matrix.mul_assoc]
            _ = (sectorIso n m k y * r.basisOutcomeProjector o) * (Δ τ).1.mat *
                  ((r.basisOutcomeProjector o)ᴴ * (sectorIso n m k y)ᴴ) := by rw [hP, hPh]
            _ = _ := by simp only [Matrix.mul_assoc]
        have hmap_eq : ((embedSectorState n m k y Δ).conj (M1.1 o) (M1.le_one o)).assign v (o.val : Store.Expr Var) =
            embedSectorState n m k y ((Δ.conj (M2.1 o) (M2.le_one o)).assign v (o.val : Store.Expr Var)) := by
          simp only [CQState.assign]
          rw [hstep, embedSectorState_map]
        have hmap := congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat) hmap_eq
        simpa only [embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
          HermitianMat.conj_apply_mat] using hmap
      · simp [liftWithExclude, QProg.measureRegister, CostModel.ofEmbeddedOracle]
  | qIf b t e iht ihe =>
      intro Δ
      obtain ⟨ht, he⟩ := hlift
      constructor
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_qIf, interp_qIf, Q.toStateFun_cqIf]
        have h1 := (iht ht (Δ.restrict b)).1
        have h2 := (ihe he (Δ.restrict (¬ b ·))).1
        have hA_eq : (interp ((liftWithExclude n m k f hf t).compile QProg.qAssign O_S)).toStateFun
              ((embedSectorState n m k y Δ).restrict b) =
            embedSectorState n m k y
              ((interp (t.compile QProg.qAssign O_excl)).toStateFun (Δ.restrict b)) := by
          rw [embedSectorState_restrict]; exact h1
        have hB_eq : (interp ((liftWithExclude n m k f hf e).compile QProg.qAssign O_S)).toStateFun
              ((embedSectorState n m k y Δ).restrict (¬ b ·)) =
            embedSectorState n m k y
              ((interp (e.compile QProg.qAssign O_excl)).toStateFun (Δ.restrict (¬ b ·))) := by
          rw [embedSectorState_restrict]; exact h2
        refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        have hA := congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat) hA_eq
        have hB := congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat) hB_eq
        simp only [CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add,
          embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
          HermitianMat.conj_apply_mat] at hA hB ⊢
        rw [hA, hB, Matrix.mul_add, Matrix.add_mul]
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_qIf, expectedCost_qIf,
          embedSectorState_restrict, (iht ht _).2, (ihe he _).2]
  | seq c₁ c₂ ih₁ ih₂ =>
      intro Δ
      obtain ⟨h₁, h₂⟩ := hlift
      obtain ⟨hs₁, hc₁⟩ := ih₁ h₁ Δ
      obtain ⟨hs₂, hc₂⟩ := ih₂ h₂ ((interp (c₁.compile QProg.qAssign O_excl)).toStateFun Δ)
      constructor
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_seq, interp_qSeq, Q.toStateFun_bind,
          hs₁, hs₂]
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_seq, expectedCost_qSeq, hc₁, hs₁, hc₂]
  | qWhile b body ihb =>
      intro Δ
      set pL := (liftWithExclude n m k f hf body).compile QProg.qAssign O_S
      set pR := body.compile QProg.qAssign O_excl
      have hrec : ∀ (t : ℕ) (Δ' : CQState (Store Var) (2 ^ ((n + 1) * m))),
          (Q.whileRec (interp pL) b t).toStateFun (embedSectorState n m k y Δ') =
            embedSectorState n m k y ((Q.whileRec (interp pR) b t).toStateFun Δ') := by
        intro t
        induction t with
        | zero =>
            intro Δ'
            change (0 : CQState (Store Var) (2 ^ seqWMQubits n m k)) = embedSectorState n m k y 0
            exact (embedSectorState_zero n m k y).symm
        | succ t iht =>
            intro Δ'
            simp only [Q.whileRec, Q.toStateFun_cqIf, Q.toStateFun_pure, Q.toStateFun_bind]
            have h1 : (Q.whileRec (interp pL) b t).toStateFun
                ((interp pL).toStateFun ((embedSectorState n m k y Δ').restrict b)) =
              embedSectorState n m k y
                ((Q.whileRec (interp pR) b t).toStateFun ((interp pR).toStateFun (Δ'.restrict b))) := by
              rw [embedSectorState_restrict, (ihb hlift _).1, iht]
            refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
            have hA := congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat) h1
            have hB := congrArg (fun S : CQState (Store Var) (2 ^ seqWMQubits n m k) ↦ (S σ).1.mat)
              (embedSectorState_restrict n m k y (fun σ ↦ ¬ b σ) Δ')
            simp only [CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add,
              embedSectorState, CQState.conj_coe, PartialDensityOperator.conj_coe,
              HermitianMat.conj_apply_mat] at hA hB ⊢
            rw [hA, hB, Matrix.mul_add, Matrix.add_mul]
      have hcost : ∀ (t : ℕ) (Δ' : CQState (Store Var) (2 ^ ((n + 1) * m))),
          whileRecCost (expectedCost (CostModel.ofEmbeddedOracle O_S) pL)
            (interp pL).toStateFun b t (embedSectorState n m k y Δ') =
          whileRecCost (expectedCost (CostModel.ofEmbeddedOracle O_excl) pR)
            (interp pR).toStateFun b t Δ' := by
        intro t
        induction t with
        | zero => intro Δ'; rfl
        | succ t iht =>
            intro Δ'
            simp only [whileRecCost_succ, embedSectorState_restrict, (ihb hlift _).2,
              (ihb hlift _).1, iht]
      constructor
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_qWhile, interp_qWhile, Q.toStateFun_ωSup,
          OmegaCompletePartialOrder.Pi.ωSup_apply]
        let chR : OmegaCompletePartialOrder.Chain (CQState (Store Var) (2 ^ ((n + 1) * m))) :=
          ((⟨Q.whileRec (interp pR) b, Q.whileRec_monotone (interp pR) b⟩ :
            OmegaCompletePartialOrder.Chain (Q (Store Var) (2 ^ ((n + 1) * m)) Unit)).map
            Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom Δ)
        have hch :
            ((⟨Q.whileRec (interp pL) b, Q.whileRec_monotone (interp pL) b⟩ :
              OmegaCompletePartialOrder.Chain (Q (Store Var) (2 ^ seqWMQubits n m k) Unit)).map
              Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (embedSectorState n m k y Δ)) =
            chR.map ⟨fun S ↦ embedSectorState n m k y S, fun _ _ h ↦ CQState.conj_mono h⟩ := by
          ext t : 2; exact hrec t Δ
        exact (congrArg OmegaCompletePartialOrder.ωSup hch).trans
          (cqState_conj_ωSup (sectorIso n m k y) (sectorIso_le_one n m k y) chR).symm
      · simp only [liftWithExclude, OracleDynamicCircuit.compile_qWhile, expectedCost_qWhile]
        refine iSup_congr fun t ↦ hcost t Δ

/-- Helper: if a `CQState` is supported solely on `basisState 0`, then `Δ = Δ.qSet`! -/
lemma cqState_eq_qSet_of_all_wires_zero {d : ℕ} [NeZero (2 ^ d)]
    (Δ : CQState (Store Var) (2 ^ d))
    (hzero : ∀ (q : Wire d) (σ : Store Var),
      (QRegister.singleton q).basisOutcomeProjector 0 * (Δ σ).1.mat *
        (QRegister.singleton q).basisOutcomeProjector 0 = (Δ σ).1.mat) :
    Δ = Δ.qSet := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  have hdiag : ∀ a b : Fin (2 ^ d), (a ≠ 0 ∨ b ≠ 0) → (Δ σ).1.mat a b = 0 := by
    intro a b hab
    rcases hab with ha | hb
    · have hne : basisBits d a ≠ 0 := fun h ↦ ha ((basisBits d).injective (h.trans (basisBits_zero d).symm))
      obtain ⟨q, hq⟩ : ∃ q : Wire d, basisBits d a q ≠ 0 := Function.ne_iff.mp hne
      have hproj : (QRegister.singleton q).extractIndex a ≠ 0 := by
        intro h0
        have := congrFun (congrArg (basisBits 1) h0) 0
        rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply, basisBits_zero] at this
        exact hq this
      have hEntry := congrFun (congrFun (hzero q σ) a) b
      simp only [QRegister.basisOutcomeProjector_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hproj, ↓reduceIte, zero_mul] at hEntry
      exact hEntry.symm
    · have hne : basisBits d b ≠ 0 := fun h ↦ hb ((basisBits d).injective (h.trans (basisBits_zero d).symm))
      obtain ⟨q, hq⟩ : ∃ q : Wire d, basisBits d b q ≠ 0 := Function.ne_iff.mp hne
      have hproj : (QRegister.singleton q).extractIndex b ≠ 0 := by
        intro h0
        have := congrFun (congrArg (basisBits 1) h0) 0
        rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply, basisBits_zero] at this
        exact hq this
      have hEntry := congrFun (congrFun (hzero q σ) a) b
      simp only [QRegister.basisOutcomeProjector_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hproj, ↓reduceIte, mul_zero] at hEntry
      exact hEntry.symm
  have htr : ((Δ σ).1.mat 0 0) = ((Δ σ).1.trace : ℂ) := by
    have htr_eq : (Δ σ).1.mat.trace = (Δ σ).1.mat 0 0 := by
      unfold Matrix.trace Matrix.diag
      rw [Finset.sum_eq_single 0]
      · intro a _ ha; exact hdiag a a (Or.inl ha)
      · intro h; exact (h (Finset.mem_univ _)).elim
    have him : (Δ σ).1.mat.trace.im = 0 := by
      have hH : (Δ σ).1.matᴴ = (Δ σ).1.mat := by
        simpa [Matrix.star_eq_conjTranspose] using (Δ σ).1.2
      have hct := congrArg Matrix.trace hH
      rw [Matrix.trace_conjTranspose] at hct
      have hconj := congrArg Complex.im hct
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    rw [← htr_eq, HermitianMat.trace_eq_re_trace]
    exact Complex.ext rfl (by simp [him])
  ext a b
  rw [CQState.qSet_val, PartialDensityOperator.single_coe, HermitianMat.single_mat, Matrix.single_apply]
  change (Δ σ).1.mat a b = _
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      rw [if_pos ⟨rfl, rfl⟩]
      exact htr
    · rw [if_neg (fun h ↦ hb h.2.symm)]
      exact hdiag 0 b (Or.inr hb)
  · rw [if_neg (fun h ↦ ha h.1.symm)]
    exact hdiag a b (Or.inl ha)

/-- Single-wire reset `resetWire res q` on `d` qubits preserves trace, sets wire `q` to `|0⟩`,
and preserves any diagonal wire-0 projector on wires `q' ≠ q`! -/
lemma resetWire_whole_step {d w : ℕ} (res : Var) (q : Wire d) (O : Unitary (2 ^ w))
    (Δ : CQState (Store Var) (2 ^ d)) :
    let Δ' := (interp ((resetWire (w := w) res q).compile QProg.qAssign O)).toStateFun Δ
    Δ'.trace = Δ.trace ∧
    (∀ σ, (QRegister.singleton q).basisOutcomeProjector 0 * (Δ' σ).1.mat *
      (QRegister.singleton q).basisOutcomeProjector 0 = (Δ' σ).1.mat) ∧
    (∀ q' : Wire d, q' ≠ q →
      (∀ σ, (QRegister.singleton q').basisOutcomeProjector 0 * (Δ σ).1.mat *
        (QRegister.singleton q').basisOutcomeProjector 0 = (Δ σ).1.mat) →
      ∀ σ, (QRegister.singleton q').basisOutcomeProjector 0 * (Δ' σ).1.mat *
        (QRegister.singleton q').basisOutcomeProjector 0 = (Δ' σ).1.mat) := by
  intro Δ'
  have htr : Δ'.trace = Δ.trace := by
    simp only [Δ', resetWire, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
      OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
      OracleDynamicCircuit.compile_skip, QProg.measureRegister, interp_qSeq, interp_qMeasure,
      interp_qIf, interp_qAssign, interp_skip, Q.toStateFun_bind, Q.toStateFun_qMeasurement,
      Q.toStateFun_cqIf, Q.toStateFun_qAssign, Q.toStateFun_pure, CQState.trace_add,
      CQState.trace_qAssign, CQState.trace_restrict_add_trace_restrict_not,
      CQState.trace_qMeasurement_of_complete]
  set Δm := Δ.qMeasurement res (QRegister.singleton q).computationalBasisMeasurement.toMeasurement
  have hΔ'_def : ∀ σ, (Δ' σ).1.mat =
      ((Δm.restrict (fun τ ↦ τ res = 1)).qAssign (iPhaseU (xWireU q)) σ).1.mat +
      (Δm.restrict (fun τ ↦ ¬ τ res = 1) σ).1.mat := fun σ ↦ rfl
  -- Branch 1 has `P₁` on `Δm`, conjugated by `X_q` -> `P₀`!
  -- Branch 0 has `P₀` on `Δm` (since only outcomes `0` and `1` exist, and `¬ res = 1` forces `res = 0`)!
  have hΔm_supp : ∀ σ, Δm σ ≠ 0 → σ res = 0 ∨ σ res = 1 := by
    intro σ hnz
    by_contra h
    push_neg at h
    apply hnz
    ext1; ext1
    simp only [Δm, CQState.qMeasurement, CQState.sum_coe,
      PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum, PartialDensityOperator.val_zero,
      HermitianMat.mat_zero]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    haveI : IsEmpty {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ} :=
      ⟨fun u ↦ by
        have h1 : (o.val : ℤ) = σ res := by simpa [Store.subst] using congrFun u.2 res
        fin_cases o
        · exact h.1 h1.symm
        · exact h.2 h1.symm⟩
    exact congrArg HermitianMat.mat tsum_empty
  have hX_P1 : (xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1 =
      (QRegister.singleton q).basisOutcomeProjector 0 * (xWireU q).1 := by
    have h1 := xWireU_conj_proj0 q
    have hXunit : (xWireU q).1 * (xWireU q).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (xWireU q).2
    calc (xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1
        = (xWireU q).1 * ((xWireU q).1ᴴ * (QRegister.singleton q).basisOutcomeProjector 0 * (xWireU q).1) := by
            rw [h1]
      _ = ((xWireU q).1 * (xWireU q).1ᴴ) * (QRegister.singleton q).basisOutcomeProjector 0 * (xWireU q).1 := by
            simp only [Matrix.mul_assoc]
      _ = (QRegister.singleton q).basisOutcomeProjector 0 * (xWireU q).1 := by
            rw [hXunit, Matrix.one_mul]
  have hP0_q : ∀ σ, (QRegister.singleton q).basisOutcomeProjector 0 * (Δ' σ).1.mat *
      (QRegister.singleton q).basisOutcomeProjector 0 = (Δ' σ).1.mat := by
    intro σ
    rw [hΔ'_def σ, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · by_cases h1 : σ res = 1
      · have hP1 := qMeasure_post_projector res (QRegister.singleton q) Δ σ 1 h1
        simp only [CQState.qAssign_val, CQState.restrict_coe, h1, ↓reduceIte,
          PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, iPhaseU,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        have hX_P1h : (QRegister.singleton q).basisOutcomeProjector 1 * (xWireU q).1ᴴ =
            (xWireU q).1ᴴ * (QRegister.singleton q).basisOutcomeProjector 0 := by
          have := congrArg Matrix.conjTranspose hX_P1
          simpa [Matrix.conjTranspose_mul] using this
        have hΔm_P1 : (QRegister.singleton q).basisOutcomeProjector 1 * (Δm σ).1.mat *
            (QRegister.singleton q).basisOutcomeProjector 1 = (Δm σ).1.mat := hP1
        have hP0_sq : (QRegister.singleton q).basisOutcomeProjector 0 *
            (QRegister.singleton q).basisOutcomeProjector 0 =
            (QRegister.singleton q).basisOutcomeProjector 0 :=
          QRegister.basisOutcomeProjector_mul_self _ 0
        calc (QRegister.singleton q).basisOutcomeProjector 0 *
              ((xWireU q).1 * (Δm σ).1.mat * (xWireU q).1ᴴ) *
              (QRegister.singleton q).basisOutcomeProjector 0
            = (QRegister.singleton q).basisOutcomeProjector 0 *
                ((xWireU q).1 * ((QRegister.singleton q).basisOutcomeProjector 1 * (Δm σ).1.mat *
                  (QRegister.singleton q).basisOutcomeProjector 1) * (xWireU q).1ᴴ) *
                (QRegister.singleton q).basisOutcomeProjector 0 := by rw [hΔm_P1]
          _ = ((QRegister.singleton q).basisOutcomeProjector 0 *
                ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1)) * (Δm σ).1.mat *
                (((QRegister.singleton q).basisOutcomeProjector 1 * (xWireU q).1ᴴ) *
                  (QRegister.singleton q).basisOutcomeProjector 0) := by simp only [Matrix.mul_assoc]
          _ = (((QRegister.singleton q).basisOutcomeProjector 0 *
                  (QRegister.singleton q).basisOutcomeProjector 0) * (xWireU q).1) * (Δm σ).1.mat *
                ((xWireU q).1ᴴ * ((QRegister.singleton q).basisOutcomeProjector 0 *
                  (QRegister.singleton q).basisOutcomeProjector 0)) := by
                rw [hX_P1, hX_P1h]; simp only [Matrix.mul_assoc]
          _ = ((QRegister.singleton q).basisOutcomeProjector 0 * (xWireU q).1) * (Δm σ).1.mat *
                ((xWireU q).1ᴴ * (QRegister.singleton q).basisOutcomeProjector 0) := by rw [hP0_sq]
          _ = ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1) * (Δm σ).1.mat *
                ((QRegister.singleton q).basisOutcomeProjector 1 * (xWireU q).1ᴴ) := by
                rw [← hX_P1, ← hX_P1h]
          _ = (xWireU q).1 * ((QRegister.singleton q).basisOutcomeProjector 1 * (Δm σ).1.mat *
                (QRegister.singleton q).basisOutcomeProjector 1) * (xWireU q).1ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = (xWireU q).1 * (Δm σ).1.mat * (xWireU q).1ᴴ := by rw [hΔm_P1]
      · simp [CQState.qAssign_val, CQState.restrict_coe, h1]
    · by_cases h1 : σ res = 1
      · simp [CQState.restrict_coe, h1]
      · by_cases h0 : Δm σ = 0
        · simp [CQState.restrict_coe, h1, h0]
        · have hres0 : σ res = 0 := (hΔm_supp σ h0).resolve_right h1
          have hP0 := qMeasure_post_projector res (QRegister.singleton q) Δ σ 0 hres0
          change (QRegister.singleton q).basisOutcomeProjector 0 * (Δm σ).1.mat *
              (QRegister.singleton q).basisOutcomeProjector 0 = (Δm σ).1.mat at hP0
          simpa [CQState.restrict_coe, h1] using hP0
  refine ⟨htr, hP0_q, fun q' hne hq' σ ↦ ?_⟩
  -- For `q' ≠ q`: `(singleton q').basisOutcomeProjector 0` commutes with BOTH `xWireU q` and
  -- `(singleton q).basisOutcomeProjector o`!
  set Pq' := (QRegister.singleton q').basisOutcomeProjector 0
  have hcomm_proj : ∀ o : Fin 2,
      Pq' * (QRegister.singleton q).basisOutcomeProjector o =
        (QRegister.singleton q).basisOutcomeProjector o * Pq' := fun o ↦ by
    simp only [Pq', QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext g; ring
  have hcomm_X : Pq' * (xWireU q).1 = (xWireU q).1 * Pq' := by
    ext a b
    simp only [Pq', QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      xWireU, QRegister.embedUnitary_val, QRegister.embedMatrix_apply_of_agreeOutside]
    by_cases hag : (QRegister.singleton q).AgreeOutside a b
    · have heq : (QRegister.singleton q').extractIndex a = (QRegister.singleton q').extractIndex b := by
        apply (basisBits 1).injective; funext i
        rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
        exact hag q' (by simp [hne])
      rw [heq]; ring
    · simp [hag]
  have hcomm_Xh : (xWireU q).1ᴴ * Pq' = Pq' * (xWireU q).1ᴴ := by
    have := congrArg Matrix.conjTranspose hcomm_X
    simpa [Matrix.conjTranspose_mul, Pq'] using this
  have hΔm_q' : ∀ τ, Pq' * (Δm τ).1.mat * Pq' = (Δm τ).1.mat := by
    intro τ
    let Mq := (QRegister.singleton q).computationalBasisMeasurement.toMeasurement
    simp only [Δm, CQState.qMeasurement, CQState.sum_coe,
      PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [CQState.assign, CQState.map_coe_coe]
    rw [HermitianMat.mat_tsum]
    have hsum_m : Summable (fun u : {u : Store Var // u.subst res (o.val : Store.Expr Var) = τ} ↦
        (Δ.conj (Mq.1 o) (Mq.le_one o) u.1).1.mat) :=
      Summable.hermitianMatMat ((Δ.conj (Mq.1 o) (Mq.le_one o)).summable.subtype _)
    have hmap := ContinuousLinearMap.map_tsum
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun M ↦ Pq' * M * Pq'
           map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
          Operator (2 ^ d) →ₗ[ℂ] Operator (2 ^ d))) hsum_m
    have hmap' : Pq' * (∑' u : {u : Store Var // u.subst res (o.val : Store.Expr Var) = τ},
          (Δ.conj (Mq.1 o) (Mq.le_one o) u.1).1.mat) * Pq' =
        ∑' u : {u : Store Var // u.subst res (o.val : Store.Expr Var) = τ},
          Pq' * (Δ.conj (Mq.1 o) (Mq.le_one o) u.1).1.mat * Pq' := hmap
    rw [hmap']
    refine tsum_congr fun u ↦ ?_
    simp only [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
    simp only [Mq, CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply,
      QRegister.basisOutcomeProjector_conjTranspose]
    calc Pq' * ((QRegister.singleton q).basisOutcomeProjector o * (Δ u.1).1.mat *
            (QRegister.singleton q).basisOutcomeProjector o) * Pq'
        = (Pq' * (QRegister.singleton q).basisOutcomeProjector o) * (Δ u.1).1.mat *
            ((QRegister.singleton q).basisOutcomeProjector o * Pq') := by simp only [Matrix.mul_assoc]
      _ = ((QRegister.singleton q).basisOutcomeProjector o * Pq') * (Δ u.1).1.mat *
            (Pq' * (QRegister.singleton q).basisOutcomeProjector o) := by rw [hcomm_proj o]
      _ = (QRegister.singleton q).basisOutcomeProjector o * (Pq' * (Δ u.1).1.mat * Pq') *
            (QRegister.singleton q).basisOutcomeProjector o := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hq' u.1]
  rw [hΔ'_def σ, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · by_cases h1 : σ res = 1
    · simp only [CQState.qAssign_val, CQState.restrict_coe, h1, ↓reduceIte,
        PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, iPhaseU,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      calc Pq' * ((xWireU q).1 * (Δm σ).1.mat * (xWireU q).1ᴴ) * Pq'
          = (Pq' * (xWireU q).1) * (Δm σ).1.mat * ((xWireU q).1ᴴ * Pq') := by simp only [Matrix.mul_assoc]
        _ = ((xWireU q).1 * Pq') * (Δm σ).1.mat * (Pq' * (xWireU q).1ᴴ) := by rw [hcomm_X, hcomm_Xh]
        _ = (xWireU q).1 * (Pq' * (Δm σ).1.mat * Pq') * (xWireU q).1ᴴ := by simp only [Matrix.mul_assoc]
        _ = (xWireU q).1 * (Δm σ).1.mat * (xWireU q).1ᴴ := by rw [hΔm_q' σ]
    · simp [CQState.qAssign_val, CQState.restrict_coe, h1]
  · by_cases h1 : σ res = 1
    · simp [CQState.restrict_coe, h1]
    · simpa [CQState.restrict_coe, h1] using hΔm_q' σ

/-- Resetting ALL `d` wires of `QRegister.whole d` maps ANY `Δ` to a `qSet`-state with exact same trace! -/
theorem resetRegister_whole_qSet {d w : ℕ} [NeZero (2 ^ d)] (res : Var) (O : Unitary (2 ^ w))
    (Δ : CQState (Store Var) (2 ^ d)) :
    let Δ' := (interp ((resetRegister (w := w) res (QRegister.whole d)).compile QProg.qAssign O)).toStateFun Δ
    Δ'.trace = Δ.trace ∧ Δ' = Δ'.qSet := by
  intro Δ'
  have hfold : ∀ (l : List (Fin d)) (done : Finset (Fin d)) (Δ0 : CQState (Store Var) (2 ^ d)),
      (∀ q ∈ done, ∀ σ, (QRegister.singleton q).basisOutcomeProjector 0 * (Δ0 σ).1.mat *
        (QRegister.singleton q).basisOutcomeProjector 0 = (Δ0 σ).1.mat) →
      let Δ1 := (interp ((OracleDynamicCircuit.sequence
        (l.map fun i ↦ resetWire (w := w) res (QRegister.whole d i))).compile QProg.qAssign O)).toStateFun Δ0
      Δ1.trace = Δ0.trace ∧
      ∀ q, (q ∈ done ∨ q ∈ l) → ∀ σ,
        (QRegister.singleton q).basisOutcomeProjector 0 * (Δ1 σ).1.mat *
          (QRegister.singleton q).basisOutcomeProjector 0 = (Δ1 σ).1.mat := by
    intro l
    induction l with
    | nil =>
        intro done Δ0 hdone
        refine ⟨rfl, fun q hq σ ↦ ?_⟩
        rcases hq with h | h
        · exact hdone q h σ
        · simp at h
    | cons a tl ih =>
        intro done Δ0 hdone
        have hstep := resetWire_whole_step res (QRegister.whole d a) O Δ0
        set Δmid := (interp ((resetWire (w := w) res (QRegister.whole d a)).compile QProg.qAssign O)).toStateFun Δ0
        have hdone' : ∀ q ∈ insert a done, ∀ σ,
            (QRegister.singleton q).basisOutcomeProjector 0 * (Δmid σ).1.mat *
              (QRegister.singleton q).basisOutcomeProjector 0 = (Δmid σ).1.mat := by
          intro q hq σ
          rcases Finset.mem_insert.mp hq with rfl | hqd
          · exact hstep.2.1 σ
          · by_cases hqa : q = a
            · subst hqa; exact hstep.2.1 σ
            · exact hstep.2.2 q hqa (hdone q hqd) σ
        obtain ⟨htr2, hzero2⟩ := ih (insert a done) Δmid hdone'
        refine ⟨htr2.trans hstep.1, fun q hq σ ↦ ?_⟩
        apply hzero2 q _ σ
        rcases hq with hqd | hql
        · exact Or.inl (Finset.mem_insert_of_mem hqd)
        · rcases List.mem_cons.mp hql with rfl | htl
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr htl
  obtain ⟨htr, hzero⟩ := hfold (List.finRange d) ∅ Δ (by simp)
  refine ⟨htr, cqState_eq_qSet_of_all_wires_zero Δ' fun q σ ↦ ?_⟩
  exact hzero q (Or.inr (List.mem_finRange q)) σ

/-- **Mid-Circuit `rOracle` Reset on Sector `y` (`0` Oracle Cost!):**
Running `resetRegister res (rOracle n m k)` on `embedSectorState n m k y Δ` produces
`embedSectorState n m k y (Δ_out.qSet)` with `Δ_out.trace = Δ.trace` and `0` oracle cost! -/
theorem resetRegister_rOracle_sector {n m k : ℕ} (res : Var) (y : Fin (2 ^ (k * n)))
    (O_S : Unitary (2 ^ ((n + 1) * m)))
    (hOS_real : ∀ i j, (O_S.1 i j).im = 0) (hOS_nz : ∃ i j, (O_S.1 i j).re ≠ 0)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    ∃ Δ_out : CQState (Store Var) (2 ^ ((n + 1) * m)),
      Δ_out.trace = Δ.trace ∧
      (interp ((resetRegister (w := (n + 1) * m) res (rOracle n m k)).compile QProg.qAssign O_S)).toStateFun
        (embedSectorState n m k y Δ) = embedSectorState n m k y Δ_out.qSet ∧
      expectedCost (CostModel.ofEmbeddedOracle O_S)
        ((resetRegister (w := (n + 1) * m) res (rOracle n m k)).compile QProg.qAssign O_S)
        (embedSectorState n m k y Δ) = 0 := by
  -- Notice `resetRegister res (rOracle n m k)` equals `liftWithExclude n m k 0 (Nat.zero_le k)` of
  -- `resetRegister res (QRegister.whole ((n + 1) * m))` (which has NO `.oracle` calls)!
  have heq_circ : resetRegister (w := (n + 1) * m) res (rOracle n m k) =
      liftWithExclude n m k 0 (Nat.zero_le k)
        (resetRegister (w := (n + 1) * m) res (QRegister.whole ((n + 1) * m))) := by
    unfold resetRegister
    suffices ∀ l : List (Fin ((n + 1) * m)),
        OracleDynamicCircuit.sequence (l.map fun i ↦ resetWire (w := (n + 1) * m) res (rOracle n m k i)) =
        liftWithExclude n m k 0 (Nat.zero_le k)
          (OracleDynamicCircuit.sequence (l.map fun i ↦ resetWire (w := (n + 1) * m) res (QRegister.whole ((n + 1) * m) i))) from
      this (List.finRange _)
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
        simp only [List.map_cons, OracleDynamicCircuit.sequence_cons, liftWithExclude, ih]
        congr 1
        unfold resetWire
        have hsing : (rOracle n m k).compose (QRegister.singleton (QRegister.whole ((n + 1) * m) a)) =
            QRegister.singleton (rOracle n m k a) := by ext i; rfl
        have hX : (rOracle n m k).embedUnitary (iPhaseU (xWireU (QRegister.whole ((n + 1) * m) a))) =
            iPhaseU (xWireU (rOracle n m k a)) := by
          apply Subtype.ext
          simp only [iPhaseU, xWireU, QRegister.embedUnitary_val, QRegister.embedMatrix_smul,
            ← QRegister.embedMatrix_compose, hsing]
        simp only [liftWithExclude, hsing, hX]
  -- Prove `liftWithExclude` on oracle-free circuits directly using `liftWithExclude_sector` with
  -- `O_excl = O_S`? Even simpler: `uExcludePrefix n m k 0` is `iPhaseU 1`!
  have hu0 : (uExcludePrefix n m k 0 (Nat.zero_le k)).1 = Complex.I • (1 : Operator (2 ^ seqWMQubits n m k)) := by
    have hfun : excludePrefixFun n m k 0 (Nat.zero_le k) = id := by
      funext g
      apply (basisBits (seqWMQubits n m k)).injective; funext w
      simp [excludePrefixFun, foundPrefixSet]
    have hperm : excludePrefixPerm n m k 0 (Nat.zero_le k) = 1 :=
      Equiv.ext fun g ↦ congrFun hfun g
    simp [uExcludePrefix, iPhaseU, hperm, permutationUnitary]
  have hinter : (uExcludePrefix n m k 0 (Nat.zero_le k)).1 * ((rOracle n m k).embedUnitary O_S).1 *
      sectorIso n m k y = Complex.I • (sectorIso n m k y * O_S.1) := by
    rw [hu0, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, QRegister.embedUnitary_val,
      embedMatrix_rOracle_mul_sectorIso]
  have hlift : IsLiftableCircuit (resetRegister (w := (n + 1) * m) res (QRegister.whole ((n + 1) * m))) := by
    unfold resetRegister
    apply isLiftableCircuit_sequence
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    simp only [resetWire, IsLiftableCircuit]
    refine ⟨trivial, fun a b ↦ ?_, trivial⟩
    simp only [iPhaseU, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, neg_eq_zero]
    exact xWireU_im_zero _ a b
  obtain ⟨hs, _⟩ := liftWithExclude_sector (Nat.zero_le k) y O_S O_S hOS_real hOS_nz hOS_nz hinter _ hlift Δ
  obtain ⟨htr, hqset⟩ := resetRegister_whole_qSet res O_S Δ
  refine ⟨_, htr, ?_, ?_⟩
  · rw [heq_circ, hs, ← hqset]
  · have hcb := costBound_resetRegister (Var := Var) (w := (n + 1) * m) res (rOracle n m k) O_S hOS_real hOS_nz
      (embedSectorState n m k y Δ)
    exact le_antisymm (by simpa using hcb) zero_le

end LiftAndReset

end QuantumComputation.Algorithms.Grover.FindAllLinearity
