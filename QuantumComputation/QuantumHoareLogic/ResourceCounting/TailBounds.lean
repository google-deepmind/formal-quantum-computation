/-
Copyright 2026 Goutham Reddy Aenugu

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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.Loops

import QuantumComputation.Maths.Tsum

/-!
# Distributional Cost Semantics, Classical-Control Costing, and Tail-Risk Bounds

Extends `ResourceCounting` in two directions on top of `QProg Var d` and `CQState`:

1. **`ControlCostModel d`** extends `CostModel d` with explicit natural-number weights for
   classical control-flow overhead (`branchCost` for `qIf` and `loopGuardCost` for `qWhile`).
2. **Exact cost-tracked distributional semantics (`costInterp`)** lifts `QProg` execution to
   `CostState Var d := CQState (Store Var × ℕ) d`, preserving correlations between classical
   memory, quantum state, and accumulated execution cost across `qSeq`, `qIf`, and unbounded
   `qWhile` loops.

From `costInterp`, we define (over unnormalized terminating-output subprobability states `Δ`,
retaining surviving trace mass without renormalizing for abort or divergence):
* `costProb Δ k` — unnormalized terminating-output trace mass with accumulated cost `k`
* `exceedProb Δ B` — unnormalized terminating-output over-budget trace mass `Pr(C > B)`
* `stateExpectedCost Δ` — unnormalized terminating-output first moment `E[C]` in `ℝ≥0∞`
* `stateMGF t Δ` — unnormalized terminating-output exponential moment `E[exp(t · C)]` in `ℝ≥0∞`

We prove:
* **Exact Backward Compatibility (`expectedControlCost_toControl`)**: zero control overhead
  recovers upstream `expectedCost` identically on all programs including `qWhile`.
* **Exact Continuous State Erasure (`eraseCost_costInterp`)**: marginalizing out the cost counter
  recovers upstream `interp` semantics identically on **every** program, including unbounded
  `qWhile` loops.
* **Quantum Markov Inequality (`exceedProb_le_markov`)**:
  `(B + 1) · Pr(C > B) ≤ E[C]`.
* **Quantum Chernoff–Cramér Tail Inequality (`exceedProb_le_chernoff`)**:
  `Pr(C > B) ≤ exp(-t · (B + 1)) · stateMGF t Δ` for all `t : ℝ≥0`.
* **Compositional `MGFBound` Hoare Calculus**: modular rules for `skip`, `abort`, `assign`,
  `qAssign`, `qSet`, `qMeasure`, `qSeq`, `qIf`, and **unbounded `qWhile` loops**
  (`MGFBound.qWhile_geometric`), enabling closed-form symbolic exponential tail proofs on
  parameterized `n`-qubit algorithms without `4^n` state-space enumeration.
-/

@[expose] public section

open Operator QProg QMonad QMonad.Q
open scoped NNReal ENNReal
open Store (Expr)

namespace ResourceCounting

/-! ## Classical-control cost model -/

/-- Extension of `CostModel d` adding explicit natural-number weights for classical branching
(`qIf`) and loop-guard evaluation (`qWhile`). -/
structure ControlCostModel (d : ℕ) extends CostModel d where
  /-- Classical control cost of evaluating a `qIf` branch condition. -/
  branchCost : ℕ := 0
  /-- Classical control cost of evaluating a `qWhile` guard upon entering an iteration. -/
  loopGuardCost : ℕ := 0

/-- Embed a standard `CostModel` into `ControlCostModel` with zero control-flow overhead. -/
def CostModel.toControl {d : ℕ} (model : CostModel d) : ControlCostModel d where
  toCostModel := model
  branchCost := 0
  loopGuardCost := 0

@[simp] theorem CostModel.toControl_assignmentCost {d : ℕ} (m : CostModel d) :
    m.toControl.assignmentCost = m.assignmentCost := rfl
@[simp] theorem CostModel.toControl_measurementCost {d outcomes : ℕ} (m : CostModel d)
    (ℳ : Measurement d outcomes) :
    m.toControl.measurementCost ℳ = m.measurementCost ℳ := rfl
@[simp] theorem CostModel.toControl_resetCost {d : ℕ} (m : CostModel d) :
    m.toControl.resetCost = m.resetCost := rfl
@[simp] theorem CostModel.toControl_unitaryCost {d : ℕ} (m : CostModel d) (U : Unitary d) :
    m.toControl.unitaryCost U = m.unitaryCost U := rfl
@[simp] theorem CostModel.toControl_branchCost {d : ℕ} (m : CostModel d) :
    m.toControl.branchCost = 0 := rfl
@[simp] theorem CostModel.toControl_loopGuardCost {d : ℕ} (m : CostModel d) :
    m.toControl.loopGuardCost = 0 := rfl

section ExpectedControlCost
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Branch-weighted expected cost including classical `qIf` and `qWhile` control overhead. -/
noncomputable def expectedControlCost (model : ControlCostModel d) :
    QProg Var d → CQState (Store Var) d → ℝ≥0∞
  | .skip, _ => 0
  | .abort, _ => 0
  | .assign _ _, state => state.trace * model.assignmentCost
  | .qMeasure _ measurement, state => state.trace * model.measurementCost measurement
  | .qSet, state => state.trace * model.resetCost
  | .qAssign unitary, state => state.trace * model.unitaryCost unitary
  | .qSeq first second, state =>
      expectedControlCost model first state +
        expectedControlCost model second ((interp first).toStateFun state)
  | @QProg.qIf _ _ condition _ yes no, state =>
      state.trace * model.branchCost +
        expectedControlCost model yes (state.restrict condition) +
        expectedControlCost model no (state.restrict (¬ condition ·))
  | @QProg.qWhile _ _ condition _ body, state =>
      ⨆ n, whileRecCost
        (fun s ↦ s.trace * model.loopGuardCost + expectedControlCost model body s)
        ((interp body).toStateFun) condition n state

/-- With zero classical control overhead, `expectedControlCost` agrees identically with upstream
`expectedCost` on every program (including `qWhile`) and every input state. -/
theorem expectedControlCost_toControl (model : CostModel d) (program : QProg Var d)
    (state : CQState (Store Var) d) :
    expectedControlCost model.toControl program state = expectedCost model program state := by
  induction program generalizing state with
  | skip => rfl
  | abort => rfl
  | assign _ _ => rfl
  | qMeasure _ _ => rfl
  | qSet => rfl
  | qAssign _ => rfl
  | qSeq first second ih₁ ih₂ =>
      simp only [expectedControlCost, expectedCost, ih₁, ih₂]
  | qIf cond yes no ihy ihn =>
      simp only [expectedControlCost, expectedCost, CostModel.toControl_branchCost,
        Nat.cast_zero, mul_zero, zero_add, ihy, ihn]
  | qWhile cond body ih =>
      simp only [expectedControlCost, expectedCost, CostModel.toControl_loopGuardCost,
        Nat.cast_zero, mul_zero, zero_add]
      congr 1
      ext n
      induction n generalizing state with
      | zero => rfl
      | succ n ih_rec =>
          rw [whileRecCost_succ, whileRecCost_succ, ih, ih_rec]

end ExpectedControlCost

/-! ## Cost-tracked classical-quantum states -/

/-- Classical-quantum state augmented with an exact natural-number cost accumulator. -/
abbrev CostState (Var : Type) (d : ℕ) : Type :=
  CQState (Store Var × ℕ) d

section BasicCostOps
variable {Var : Type} {d : ℕ}

/-- Embed an input `CQState` at accumulated cost `0`. -/
noncomputable def liftCost (Δ : CQState (Store Var) d) : CostState Var d :=
  Δ.map (·, 0)

/-- Marginalize out the cost accumulator, recovering an ordinary `CQState (Store Var) d`. -/
noncomputable def eraseCost (Δ : CostState Var d) : CQState (Store Var) d :=
  Δ.map Prod.fst

@[simp] theorem trace_liftCost (Δ : CQState (Store Var) d) :
    (liftCost Δ).trace = Δ.trace :=
  CQState.trace_map _ _

@[simp] theorem trace_eraseCost (Δ : CostState Var d) :
    (eraseCost Δ).trace = Δ.trace :=
  CQState.trace_map _ _

@[simp] theorem eraseCost_liftCost (Δ : CQState (Store Var) d) :
    eraseCost (liftCost Δ) = Δ := by
  unfold eraseCost liftCost
  rw [CQState.map_map]
  exact CQState.map_id Δ

@[simp] theorem eraseCost_zero :
    eraseCost (0 : CostState Var d) = 0 :=
  CQState.map_zero Prod.fst

/-- Add a constant nonnegative weight `w` to the cost accumulator of every branch. -/
noncomputable def charge (w : ℕ) : Q (Store Var × ℕ) d Unit :=
  ⟨modify (CQState.map fun p ↦ (p.1, p.2 + w)),
    fun Δ ↦ (CQState.trace_map _ Δ).le⟩

@[simp] theorem toStateFun_charge (w : ℕ) (Δ : CostState Var d) :
    (charge w : Q (Store Var × ℕ) d Unit).toStateFun Δ =
      Δ.map (fun p ↦ (p.1, p.2 + w)) := rfl

theorem eraseCost_charge (w : ℕ) (Δ : CostState Var d) :
    eraseCost ((charge w).toStateFun Δ) = eraseCost Δ := by
  unfold eraseCost
  rw [toStateFun_charge, CQState.map_map]
  rfl

/-- Classical assignment on the `Store Var` component, leaving the cost counter untouched. -/
noncomputable def costAssign [DecidableEq Var] (x : Var) (e : Expr Var) :
    Q (Store Var × ℕ) d Unit :=
  ⟨modify (CQState.map fun p ↦ (p.1.subst x e, p.2)),
    fun Δ ↦ (CQState.trace_map _ Δ).le⟩

@[simp] theorem toStateFun_costAssign [DecidableEq Var] (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    (costAssign x e : Q (Store Var × ℕ) d Unit).toStateFun Δ =
      Δ.map (fun p ↦ (p.1.subst x e, p.2)) := rfl

theorem eraseCost_costAssign [DecidableEq Var] (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    eraseCost ((costAssign x e).toStateFun Δ) = (eraseCost Δ).assign x e := by
  unfold eraseCost CQState.assign
  rw [toStateFun_costAssign, CQState.map_map, CQState.map_map]
  rfl

/-- Post-measurement `CostState` updating `x` while preserving each branch's cost counter. -/
noncomputable def cqCostMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) : CostState Var d :=
  CQState.sum (fun o : Fin i ↦
    (Δ.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x (↑o.1), p.2))) <| by
    simpa only [CQState.trace_map] using (CQState.sum_trace_conj_le ℳ Δ).trans Δ.trace_le_one

lemma trace_cqCostMeasure_le [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    (cqCostMeasure x ℳ Δ).trace ≤ Δ.trace := by
  simpa only [cqCostMeasure, CQState.trace_sum, CQState.trace_map] using
    CQState.sum_trace_conj_le ℳ Δ

/-- Quantum measurement recording outcome `o` in `x` while preserving each branch's cost counter. -/
noncomputable def costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i) :
    Q (Store Var × ℕ) d Unit :=
  ⟨modify (cqCostMeasure x ℳ), trace_cqCostMeasure_le x ℳ⟩

@[simp] theorem toStateFun_costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    (costMeasure x ℳ : Q (Store Var × ℕ) d Unit).toStateFun Δ =
      cqCostMeasure x ℳ Δ := rfl

lemma trace_map_apply {State State' : Type*} (f : State → State') (Δ : CQState State d)
    (σ' : State') :
    ((Δ.map f) σ').trace = ∑' σ : f ⁻¹' {σ'}, (Δ σ.1).trace := by
  have hsum : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ σ.1).1) := Δ.summable.subtype _
  apply NNReal.coe_injective
  rw [PartialDensityOperator.coe_trace, NNReal.coe_tsum]
  have htr : ((Δ.map f) σ').1.trace = ∑' σ : {σ // f σ = σ'}, (Δ σ.1).1.trace :=
    HermitianMat.trace_tsum hsum
  exact htr

lemma coe_trace_map_apply {State State' : Type*} (f : State → State') (Δ : CQState State d)
    (σ' : State') :
    (((Δ.map f) σ').trace : ℝ≥0∞) = ∑' σ : f ⁻¹' {σ'}, ((Δ σ.1).trace : ℝ≥0∞) := by
  rw [trace_map_apply]
  exact ENNReal.coe_tsum
    (NNReal.summable_comp_injective Δ.summable_trace Subtype.val_injective)

lemma map_add {State State' : Type*} (f : State → State') (Δ₁ Δ₂ : CQState State d)
    (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (Δ₁.add Δ₂ h).map f = (Δ₁.map f).add (Δ₂.map f) (by simpa using h) := by
  refine Subtype.ext <| funext fun σ' ↦ Subtype.ext <| Subtype.ext ?_
  change (∑' σ : {σ // f σ = σ'}, ((Δ₁ σ.1).1 + (Δ₂ σ.1).1)).mat =
    (∑' σ : {σ // f σ = σ'}, (Δ₁ σ.1).1).mat + (∑' σ : {σ // f σ = σ'}, (Δ₂ σ.1).1).mat
  have h₁ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₁ σ.1).1) := Δ₁.summable.subtype _
  have h₂ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₂ σ.1).1) := Δ₂.summable.subtype _
  rw [h₁.tsum_add h₂]
  rfl

lemma map_sum {State State' ι : Type*} [Fintype ι] (f : State → State')
    (Δ : ι → CQState State d) (h : ∑ i, (Δ i).trace ≤ 1) :
    (CQState.sum Δ h).map f = CQState.sum (fun i ↦ (Δ i).map f) (by simpa using h) := by
  refine Subtype.ext <| funext fun σ' ↦ Subtype.ext <| Subtype.ext ?_
  have htsum :
      (∑' σ : {σ // f σ = σ'}, ∑ i : ι, (Δ i σ.1).1) =
        ∑ i : ι, ∑' σ : {σ // f σ = σ'}, (Δ i σ.1).1 :=
    Summable.tsum_finsetSum (s := Finset.univ) (f := fun i (σ : {σ // f σ = σ'}) ↦ (Δ i σ.1).1)
      fun i _ ↦ (Δ i).summable.subtype _
  simpa [CQState.map, CQState.sum] using congrArg HermitianMat.mat htsum

lemma eraseCost_qAssign (U : Unitary d) (Δ : CostState Var d) :
    eraseCost (Δ.qAssign U) = (eraseCost Δ).qAssign U := by
  simpa [eraseCost, CQState.qAssign] using (CQState.conj_map Δ Prod.fst U.1 _).symm

lemma eraseCost_qSet [NeZero d] (Δ : CostState Var d) :
    eraseCost Δ.qSet = (eraseCost Δ).qSet := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
  have hsumΔ : Summable (fun p : {p : Store Var × ℕ // p.1 = σ} ↦ (Δ p.1).1) :=
    Δ.summable.subtype _
  have htrR : (∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ p.1).1).trace =
      ∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ p.1).1.trace :=
    HermitianMat.trace_tsum hsumΔ
  have htrSum : Summable (fun p : {p : Store Var × ℕ // p.1 = σ} ↦ (Δ p.1).1.trace) :=
    NNReal.summable_coe.mpr
      (NNReal.summable_comp_injective Δ.summable_trace Subtype.val_injective)
  have hsingle_smul (r : ℝ) :
      HermitianMat.single (0 : Fin d) r = r • HermitianMat.single (0 : Fin d) (1 : ℝ) := by
    apply Subtype.ext
    ext i j
    change (HermitianMat.single (0 : Fin d) r).mat i j =
      r • (HermitianMat.single (0 : Fin d) (1 : ℝ)).mat i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [HermitianMat.single, Matrix.single_apply, hi, hj, Complex.real_smul]
  have hhas : HasSum
      (fun p : {p : Store Var × ℕ // p.1 = σ} ↦ (Δ.qSet p.1).1)
      ((∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ p.1).1.trace) •
        HermitianMat.single (0 : Fin d) (1 : ℝ)) := by
    have hsm := htrSum.hasSum.smul_const (HermitianMat.single (0 : Fin d) (1 : ℝ))
    refine hsm.congr_fun fun p ↦ ?_
    simpa [CQState.qSet_val, PartialDensityOperator.single] using hsingle_smul (Δ p.1).1.trace
  change (∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ.qSet p.1).1) =
    HermitianMat.single (0 : Fin d) (((eraseCost Δ) σ).trace : ℝ)
  rw [hhas.tsum_eq, ← hsingle_smul, ← htrR]
  rfl

lemma eraseCost_costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    eraseCost ((costMeasure x ℳ).toStateFun Δ) =
      (eraseCost Δ).qMeasurement x ℳ := by
  simp only [toStateFun_costMeasure, cqCostMeasure, eraseCost, map_sum, CQState.qMeasurement]
  congr 1
  ext o : 1
  rw [CQState.map_map, CQState.conj_map, CQState.assign, CQState.map_map]
  rfl

lemma eraseCost_restrict (cond : Store Var → Prop) [DecidablePred cond] (Δ : CostState Var d) :
    eraseCost (Δ.restrict fun p ↦ cond p.1) = (eraseCost Δ).restrict cond :=
  (CQState.restrict_map cond Prod.fst Δ).symm

@[gcongr]
theorem map_mono {State State' : Type*} (f : State → State') {Δ₁ Δ₂ : CQState State d}
    (h : Δ₁ ≤ Δ₂) :
    Δ₁.map f ≤ Δ₂.map f := fun σ' ↦ by
  change (∑' σ : {σ // f σ = σ'}, (Δ₁ σ.1).1) ≤ ∑' σ : {σ // f σ = σ'}, (Δ₂ σ.1).1
  have h₁ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₁ σ.1).1) := Δ₁.summable.subtype _
  have h₂ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₂ σ.1).1) := Δ₂.summable.subtype _
  rw [← sub_nonneg, ← h₂.tsum_sub h₁]
  exact tsum_nonneg fun σ ↦ sub_nonneg.mpr (h σ.1)

/-- `CQState.map f` bundled as an order homomorphism. -/
noncomputable def mapOrderHom {State State' : Type*} (f : State → State') :
    CQState State d →o CQState State' d where
  toFun := CQState.map f
  monotone' _ _ h := map_mono f h

private lemma hermitianMat_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → HermitianMat (Fin d) ℂ} {a b : HermitianMat (Fin d) ℂ}
    (htu : Filter.Tendsto u l (nhds a)) (hle : ∀ᶠ i in l, u i ≤ b) : a ≤ b :=
  sub_nonneg.mp <|
    HermitianMat.isClosed_nonneg.mem_of_tendsto (tendsto_const_nhds.sub htu)
      (hle.mono fun _ hi ↦ sub_nonneg.mpr hi)

theorem map_ωSup {State State' : Type*} (f : State → State')
    (ch : OmegaCompletePartialOrder.Chain (CQState State d)) :
    (OmegaCompletePartialOrder.ωSup ch).map f =
      OmegaCompletePartialOrder.ωSup (ch.map (mapOrderHom f)) := by
  refine le_antisymm ?_
    (OmegaCompletePartialOrder.ωSup_le _ _ fun i ↦
      map_mono f (OmegaCompletePartialOrder.le_ωSup ch i))
  intro σ'
  let supMap : HermitianMat (Fin d) ℂ :=
    ((OmegaCompletePartialOrder.ωSup (ch.map (mapOrderHom f))) σ').1
  have hfin : ∀ s : Finset {σ : State // f σ = σ'},
      ∑ σ ∈ s, ((OmegaCompletePartialOrder.ωSup ch) σ.1).1 ≤ supMap := by
    intro s
    have hpt : ∀ σ : {σ : State // f σ = σ'},
        Filter.Tendsto (fun i ↦ (ch i σ.1).1) Filter.atTop
          (nhds ((OmegaCompletePartialOrder.ωSup ch) σ.1).1) := fun σ ↦
      (continuous_subtype_val.tendsto _).comp
        (OmegaCompletePartialOrder.tendsto_ωSup
          ((ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ.1)))
    refine hermitianMat_le_of_tendsto (tendsto_finsetSum s fun σ _ ↦ hpt σ)
      (Filter.Eventually.of_forall fun i ↦ ?_)
    have hsum_le_tsum : ∑ σ ∈ s, (ch i σ.1).1 ≤ ((ch i).map f σ').1 := by
      have hhas : Filter.Tendsto
          (fun t : Finset {σ : State // f σ = σ'} ↦ ∑ σ ∈ t, (ch i σ.1).1)
          Filter.atTop (nhds (((ch i).map f σ').1)) :=
        ((ch i).summable.subtype {σ | f σ = σ'}).hasSum
      exact sub_nonneg.mp <|
        HermitianMat.isClosed_nonneg.mem_of_tendsto (hhas.sub tendsto_const_nhds)
          ((Filter.eventually_ge_atTop s).mono fun t hst ↦
            sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg hst fun σ _ _ ↦ (ch i σ.1).2.1))
    exact hsum_le_tsum.trans (OmegaCompletePartialOrder.le_ωSup (ch.map (mapOrderHom f)) i σ')
  have hhasSup : Filter.Tendsto
      (fun s : Finset {σ : State // f σ = σ'} ↦
        ∑ σ ∈ s, ((OmegaCompletePartialOrder.ωSup ch) σ.1).1)
      Filter.atTop (nhds (((OmegaCompletePartialOrder.ωSup ch).map f) σ').1) :=
    ((OmegaCompletePartialOrder.ωSup ch).summable.subtype {σ | f σ = σ'}).hasSum
  exact hermitianMat_le_of_tendsto hhasSup (Filter.Eventually.of_forall hfin)

/-- `eraseCost` bundled as an order homomorphism. -/
noncomputable def eraseCostOrderHom : CostState Var d →o CQState (Store Var) d :=
  mapOrderHom Prod.fst

theorem eraseCost_ωSup (ch : OmegaCompletePartialOrder.Chain (CostState Var d)) :
    eraseCost (OmegaCompletePartialOrder.ωSup ch) =
      OmegaCompletePartialOrder.ωSup (ch.map eraseCostOrderHom) :=
  map_ωSup Prod.fst ch

theorem eraseCost_whileRec
    (step : Q (Store Var × ℕ) d Unit) (body : Q (Store Var) d Unit)
    (hstep : ∀ Δ : CostState Var d, eraseCost (step.toStateFun Δ) = body.toStateFun (eraseCost Δ))
    (b : Store Var → Prop) [DecidablePred b]
    (n : ℕ) (Δ : CostState Var d) :
    eraseCost ((whileRec step (fun p ↦ b p.1) n).toStateFun Δ) =
      (whileRec body b n).toStateFun (eraseCost Δ) := by
  induction n generalizing Δ with
  | zero => exact eraseCost_zero
  | succ n ih =>
      simp only [whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure]
      unfold eraseCost
      rw [map_add]
      congr 1
      · change eraseCost ((whileRec step (fun p ↦ b p.1) n).toStateFun _) = _
        rw [ih, hstep, eraseCost_restrict]
        rfl
      · exact eraseCost_restrict (fun s ↦ ¬ b s) Δ

end BasicCostOps

section CostInterpSection
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Exact cost-tracked distributional semantics for the full `QProg` language
(including unbounded `qWhile` loops). -/
noncomputable def costInterp (model : ControlCostModel d) :
    QProg Var d → Q (Store Var × ℕ) d Unit
  | .skip => pure ()
  | .abort => QMonad.Q.abort d
  | .assign x e => do charge model.assignmentCost; costAssign x e
  | .qMeasure x ℳ => do charge (model.measurementCost ℳ); costMeasure x ℳ
  | .qSet => do charge model.resetCost; qSet
  | .qAssign U => do charge (model.unitaryCost U); qAssign U
  | .qSeq c₁ c₂ => do costInterp model c₁; costInterp model c₂
  | @QProg.qIf _ _ b _ c₁ c₂ =>
      letI : DecidablePred (fun p : Store Var × ℕ ↦ b p.1) :=
        fun p ↦ inferInstanceAs (Decidable (b p.1))
      do
        charge model.branchCost
        cqIf (fun p ↦ b p.1) (costInterp model c₁) (costInterp model c₂)
  | @QProg.qWhile _ _ b _ c =>
      letI : DecidablePred (fun p : Store Var × ℕ ↦ b p.1) :=
        fun p ↦ inferInstanceAs (Decidable (b p.1))
      OmegaCompletePartialOrder.ωSup
        ⟨whileRec (do charge model.loopGuardCost; costInterp model c) (fun p ↦ b p.1),
          whileRec_monotone _ _⟩

/-- **Theorem (Exact State Erasure):** For every program (including unbounded `qWhile` loops),
marginalizing out the cost counter from `costInterp` produces the exact same classical-quantum
state as upstream `interp`. -/
theorem eraseCost_costInterp (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) :
    eraseCost ((costInterp model prog).toStateFun Δ) =
      (interp prog).toStateFun (eraseCost Δ) := by
  induction prog generalizing Δ with
  | skip => rfl
  | abort =>
      rw [costInterp, interp, Q.toStateFun_abort, Q.toStateFun_abort]
      exact eraseCost_zero
  | assign x e =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_assign,
        eraseCost_costAssign, eraseCost_charge]
  | qMeasure x ℳ =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_qMeasurement,
        eraseCost_costMeasure, eraseCost_charge]
  | qSet =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_qSet, Q.toStateFun_qSet,
        eraseCost_qSet, eraseCost_charge]
  | qAssign U =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_qAssign, Q.toStateFun_qAssign,
        eraseCost_qAssign, eraseCost_charge]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, interp, Q.toStateFun_bind, ih₂, ih₁]
  | qIf b c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_cqIf]
      unfold eraseCost
      rw [map_add]
      congr 1
      · change eraseCost ((costInterp model c₁).toStateFun _) = _
        rw [ih₁, eraseCost_restrict, eraseCost_charge]
        rfl
      · change eraseCost ((costInterp model c₂).toStateFun _) = _
        rw [ih₂, eraseCost_restrict (fun s ↦ ¬ b s), eraseCost_charge]
        rfl
  | qWhile b body ih =>
      simp only [costInterp, interp, Q.toStateFun_ωSup]
      let loopStep : Q (Store Var × ℕ) d Unit :=
        do charge model.loopGuardCost; costInterp model body
      let chCost : OmegaCompletePartialOrder.Chain (CostState Var d) :=
        (OmegaCompletePartialOrder.Chain.map
          ⟨whileRec loopStep (fun p ↦ b p.1), whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom Δ)
      let chInterp : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
        (OmegaCompletePartialOrder.Chain.map
          ⟨whileRec (interp body) b, whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom (eraseCost Δ))
      change eraseCost (OmegaCompletePartialOrder.ωSup chCost) =
        OmegaCompletePartialOrder.ωSup chInterp
      rw [eraseCost_ωSup]
      congr 1
      exact DFunLike.ext _ _ fun n ↦ eraseCost_whileRec loopStep (interp body)
        (fun s ↦ by rw [Q.toStateFun_bind, ih, eraseCost_charge]) b n Δ

end CostInterpSection

/-! ## Exact cost distribution, exceedance probability, and MGF -/

section TailQuantities
variable {Var : Type} {d : ℕ}

/-- Unnormalized terminating-output trace mass with exact accumulated cost `k`
(retaining subprobability mass without renormalizing for abort or divergence). -/
noncomputable def costProb (Δ : CostState Var d) (k : ℕ) : ℝ≥0 :=
  (Δ.restrict fun p ↦ p.2 = k).trace

/-- Unnormalized terminating-output over-budget trace mass `Pr(C > B)` for strict threshold
`B : ℕ` (retaining subprobability mass without renormalizing for abort or divergence). -/
noncomputable def exceedProb (Δ : CostState Var d) (B : ℕ) : ℝ≥0 :=
  (Δ.restrict fun p ↦ B < p.2).trace

/-- Unnormalized terminating-output first cost moment `E[C]` of a cost-tracked subprobability
state `Δ` in `ℝ≥0∞` (integrating over surviving output traces without renormalizing). -/
noncomputable def stateExpectedCost (Δ : CostState Var d) : ℝ≥0∞ :=
  ∑' p : Store Var × ℕ, (p.2 : ℝ≥0∞) * ↑(Δ p).trace

/-- Unnormalized terminating-output exponential moment `E[exp(t · C)]` of a cost-tracked
subprobability state `Δ` in `ℝ≥0∞` for tilt parameter `t : ℝ≥0`. -/
noncomputable def stateMGF (t : ℝ≥0) (Δ : CostState Var d) : ℝ≥0∞ :=
  ∑' p : Store Var × ℕ, ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(Δ p).trace

lemma coe_exceedProb_eq_tsum (Δ : CostState Var d) (B : ℕ) :
    (exceedProb Δ B : ℝ≥0∞) =
      ∑' p : Store Var × ℕ, if B < p.2 then (↑(Δ p).trace : ℝ≥0∞) else 0 := by
  unfold exceedProb
  rw [CQState.trace_eq_tsum, ENNReal.coe_tsum (Δ.restrict _).summable_trace]
  refine tsum_congr fun p ↦ ?_
  by_cases h : B < p.2 <;> simp [h]

/-- **Theorem (Quantum Markov Tail Bound):** For any cost-tracked state `Δ` and budget `B`,
`(B + 1) · Pr(C > B) ≤ E[C]`. -/
theorem exceedProb_le_markov (Δ : CostState Var d) (B : ℕ) :
    ((B + 1 : ℕ) : ℝ≥0∞) * ↑(exceedProb Δ B) ≤ stateExpectedCost Δ := by
  rw [coe_exceedProb_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  by_cases h : B < p.2
  · simp only [h, ↓reduceIte]
    gcongr
    exact Nat.succ_le_of_lt h
  · simp [h]

/-- **Theorem (Quantum Chernoff–Cramér Tail Bound, Multiplicative Form):**
For any cost-tracked state `Δ`, tilt `t : ℝ≥0`, and integer budget `B : ℕ`,
`exp(t · (B + 1)) · Pr(C > B) ≤ stateMGF t Δ`. -/
theorem mul_exceedProb_le_stateMGF (t : ℝ≥0) (Δ : CostState Var d) (B : ℕ) :
    ENNReal.ofReal (Real.exp ((t : ℝ) * ((B + 1 : ℕ) : ℝ))) * ↑(exceedProb Δ B) ≤
      stateMGF t Δ := by
  rw [coe_exceedProb_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  by_cases h : B < p.2
  · simp only [h, ↓reduceIte]
    gcongr
    exact Nat.succ_le_of_lt h
  · simp [h]

/-- **Theorem (Quantum Chernoff–Cramér Tail Bound, Explicit Form):**
`Pr(C > B) ≤ exp(-t · (B + 1)) · stateMGF t Δ` for all `t : ℝ≥0` and `B : ℕ`. -/
theorem exceedProb_le_chernoff (t : ℝ≥0) (Δ : CostState Var d) (B : ℕ) :
    (exceedProb Δ B : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * stateMGF t Δ := by
  have hmul := mul_exceedProb_le_stateMGF t Δ B
  have hinv : ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
      ENNReal.ofReal (Real.exp ((t : ℝ) * ((B + 1 : ℕ) : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc (exceedProb Δ B : ℝ≥0∞)
      = 1 * ↑(exceedProb Δ B) := (one_mul _).symm
    _ = ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
          (ENNReal.ofReal (Real.exp ((t : ℝ) * ((B + 1 : ℕ) : ℝ))) * ↑(exceedProb Δ B)) := by
        rw [← mul_assoc, hinv]
    _ ≤ ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * stateMGF t Δ := by
        gcongr

/-! ## Algebraic properties of `stateMGF` -/

@[simp] theorem stateMGF_zero (t : ℝ≥0) :
    stateMGF t (0 : CostState Var d) = 0 := by
  simp [stateMGF]

@[gcongr] theorem stateMGF_mono (t : ℝ≥0) {Δ₁ Δ₂ : CostState Var d} (h : Δ₁ ≤ Δ₂) :
    stateMGF t Δ₁ ≤ stateMGF t Δ₂ := by
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  gcongr
  exact h p

lemma stateMGF_map_cost_preserved (t : ℝ≥0) (Δ : CostState Var d)
    (f : Store Var × ℕ → Store Var × ℕ) (hf : ∀ p, (f p).2 = p.2) :
    stateMGF t (Δ.map f) = stateMGF t Δ := by
  unfold stateMGF
  have hstep : ∀ q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map f) q).trace =
        ∑' p : f ⁻¹' {q},
          ENNReal.ofReal (Real.exp ((t : ℝ) * (p.1.2 : ℝ))) * ↑(Δ p.1).trace := by
    intro q
    rw [coe_trace_map_apply f Δ q, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hq : f p.1 = q := p.2
    rw [← hf p.1, hq]
  simp_rw [hstep]
  exact ENNReal.tsum_fiberwise
    (fun p ↦ ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(Δ p).trace) f

@[simp] theorem stateMGF_liftCost (t : ℝ≥0) (Δ : CQState (Store Var) d) :
    stateMGF t (liftCost Δ) = ↑Δ.trace := by
  unfold stateMGF liftCost
  let emb : Store Var → Store Var × ℕ := (·, 0)
  have hstep : ∀ q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map emb) q).trace =
        ∑' σ : emb ⁻¹' {q}, (↑(Δ σ.1).trace : ℝ≥0∞) := by
    intro q
    rw [coe_trace_map_apply emb Δ q, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ ↦ ?_
    have hq2 : q.2 = 0 := (congrArg Prod.snd (show emb σ.1 = q from σ.2)).symm
    simp [hq2]
  change ∑' q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map emb) q).trace = ↑Δ.trace
  simp_rw [hstep]
  rw [ENNReal.tsum_fiberwise (fun σ ↦ (↑(Δ σ).trace : ℝ≥0∞)) emb,
    CQState.trace_eq_tsum, ENNReal.coe_tsum Δ.summable_trace]

theorem stateMGF_charge (t : ℝ≥0) (w : ℕ) (Δ : CostState Var d) :
    stateMGF t ((charge w).toStateFun Δ) =
      ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ))) * stateMGF t Δ := by
  unfold stateMGF
  rw [← ENNReal.tsum_mul_left]
  let f : Store Var × ℕ → Store Var × ℕ := fun p ↦ (p.1, p.2 + w)
  have hstep : ∀ q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map f) q).trace =
        ∑' p : f ⁻¹' {q},
          ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ))) *
            (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.1.2 : ℝ))) * ↑(Δ p.1).trace) := by
    intro q
    rw [coe_trace_map_apply f Δ q, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hq2 : q.2 = p.1.2 + w := (congrArg Prod.snd (show f p.1 = q from p.2)).symm
    rw [hq2, Nat.cast_add, mul_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_comm (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.1.2 : ℝ)))), mul_assoc]
  change ∑' q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map f) q).trace = _
  simp_rw [hstep]
  exact ENNReal.tsum_fiberwise
    (fun p ↦ ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ))) *
      (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(Δ p).trace)) f

theorem stateMGF_costAssign [DecidableEq Var] (t : ℝ≥0) (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    stateMGF t ((costAssign x e).toStateFun Δ) = stateMGF t Δ :=
  stateMGF_map_cost_preserved t Δ (fun p ↦ (p.1.subst x e, p.2)) (fun _ ↦ rfl)

@[simp] theorem stateMGF_qAssign (t : ℝ≥0) (U : Unitary d) (Δ : CostState Var d) :
    stateMGF t (Δ.qAssign U) = stateMGF t Δ := by
  unfold stateMGF
  refine tsum_congr fun p ↦ ?_
  have htr : ((Δ.qAssign U) p).trace = (Δ p).trace := by
    apply NNReal.coe_injective
    simp [CQState.qAssign_val]
  rw [htr]

@[simp] theorem stateMGF_qSet [NeZero d] (t : ℝ≥0) (Δ : CostState Var d) :
    stateMGF t Δ.qSet = stateMGF t Δ := by
  unfold stateMGF
  refine tsum_congr fun p ↦ ?_
  have htr : (Δ.qSet p).trace = (Δ p).trace := by
    apply NNReal.coe_injective
    simp [CQState.qSet_val]
  rw [htr]

theorem stateMGF_add (t : ℝ≥0) (Δ₁ Δ₂ : CostState Var d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    stateMGF t (Δ₁.add Δ₂ h) = stateMGF t Δ₁ + stateMGF t Δ₂ := by
  unfold stateMGF
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun p ↦ ?_
  simp only [CQState.add_coe, PartialDensityOperator.trace_add, ENNReal.coe_add, mul_add]

theorem stateMGF_sum {ι : Type*} [Fintype ι] (t : ℝ≥0) (Δ : ι → CostState Var d)
    (h : ∑ i, (Δ i).trace ≤ 1) :
    stateMGF t (CQState.sum Δ h) = ∑ i, stateMGF t (Δ i) := by
  unfold stateMGF
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  refine tsum_congr fun p ↦ ?_
  simp only [CQState.sum_coe, PartialDensityOperator.trace_sum, ENNReal.ofNNReal_finsetSum,
    Finset.mul_sum]

theorem stateMGF_costMeasure_le [DecidableEq Var] {i : ℕ} (t : ℝ≥0) (x : Var)
    (ℳ : Measurement d i) (Δ : CostState Var d) :
    stateMGF t ((costMeasure x ℳ).toStateFun Δ) ≤ stateMGF t Δ := by
  rw [toStateFun_costMeasure, cqCostMeasure, stateMGF_sum]
  have hmap : ∀ o : Fin i,
      stateMGF t ((Δ.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2))) =
        stateMGF t (Δ.conj (ℳ.1 o) (ℳ.le_one o)) :=
    fun o ↦ stateMGF_map_cost_preserved t _ _ (fun _ ↦ rfl)
  simp_rw [hmap, stateMGF]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  rw [← Finset.mul_sum]
  gcongr
  have hsum : ∑ o : Fin i, ((Δ p).conj (ℳ.1 o) (ℳ.le_one o)).trace ≤ (Δ p).trace := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simpa [PartialDensityOperator.coe_trace] using ℳ.sum_trace_conj_le (Δ p).2.1
  exact_mod_cast hsum

theorem stateMGF_restrict_add_not (t : ℝ≥0) (cond : Store Var × ℕ → Prop) [DecidablePred cond]
    (Δ : CostState Var d) :
    stateMGF t (Δ.restrict cond) + stateMGF t (Δ.restrict (¬ cond ·)) = stateMGF t Δ := by
  unfold stateMGF
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun p ↦ ?_
  by_cases h : cond p <;> simp [h]

theorem stateMGF_ωSup (t : ℝ≥0) (ch : OmegaCompletePartialOrder.Chain (CostState Var d)) :
    stateMGF t (OmegaCompletePartialOrder.ωSup ch) = ⨆ i, stateMGF t (ch i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ stateMGF_mono t (OmegaCompletePartialOrder.le_ωSup ch i))
  rw [stateMGF, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hpt : ∀ p : Store Var × ℕ,
      Filter.Tendsto
        (fun i ↦ ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(ch i p).trace)
        Filter.atTop
        (nhds (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) *
          ↑((OmegaCompletePartialOrder.ωSup ch) p).trace)) := by
    intro p
    let cp : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
      (ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom p)
    have htr : Filter.Tendsto (fun i ↦ ((cp i).trace : ℝ≥0∞)) Filter.atTop
        (nhds (((OmegaCompletePartialOrder.ωSup cp).trace : ℝ≥0∞))) :=
      (ENNReal.continuous_coe.tendsto _).comp (PartialDensityOperator.tendsto_trace_ωSup cp)
    exact ENNReal.Tendsto.const_mul htr (Or.inr ENNReal.ofReal_ne_top)
  have htend := tendsto_finsetSum s fun p _ ↦ hpt p
  exact le_of_tendsto' htend fun i ↦
    (ENNReal.sum_le_tsum s).trans (le_iSup (fun j ↦ stateMGF t (ch j)) i)


end TailQuantities

/-! ## Compositional `MGFBound` Hoare Calculus -/

section MGFCalculus
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- A compositional exponential moment bound: executing `program` under `model` multiplies
`stateMGF t` by at most `M` for every cost-tracked input state `Δ`. -/
def MGFBound (t : ℝ≥0) (model : ControlCostModel d) (program : QProg Var d) (M : ℝ≥0∞) : Prop :=
  ∀ Δ : CostState Var d,
    stateMGF t ((costInterp model program).toStateFun Δ) ≤ M * stateMGF t Δ

namespace MGFBound

/-- Exponential weight `exp(t · w)` in `ℝ≥0∞`. -/
noncomputable abbrev expWeight (t : ℝ≥0) (w : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ)))

theorem mono {t : ℝ≥0} {model : ControlCostModel d} {prog : QProg Var d} {M₁ M₂ : ℝ≥0∞}
    (h : MGFBound t model prog M₁) (hM : M₁ ≤ M₂) : MGFBound t model prog M₂ :=
  fun Δ ↦ (h Δ).trans (by gcongr)

theorem skip (t : ℝ≥0) (model : ControlCostModel d) :
    MGFBound t model (.skip : QProg Var d) 1 := fun Δ ↦ by
  simp [costInterp]

theorem abort (t : ℝ≥0) (model : ControlCostModel d) :
    MGFBound t model (.abort : QProg Var d) 0 := fun Δ ↦ by
  simp [costInterp]

theorem assign (t : ℝ≥0) (model : ControlCostModel d) (x : Var) (e : Expr Var) :
    MGFBound t model (.assign x e) (expWeight t model.assignmentCost) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind, stateMGF_costAssign, stateMGF_charge]

theorem qAssign (t : ℝ≥0) (model : ControlCostModel d) (U : Unitary d) :
    MGFBound t model (.qAssign U : QProg Var d) (expWeight t (model.unitaryCost U)) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind, Q.toStateFun_qAssign, stateMGF_qAssign, stateMGF_charge]

theorem qSet (t : ℝ≥0) (model : ControlCostModel d) :
    MGFBound t model (.qSet : QProg Var d) (expWeight t model.resetCost) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind, Q.toStateFun_qSet, stateMGF_qSet, stateMGF_charge]

theorem qMeasure {i : ℕ} (t : ℝ≥0) (model : ControlCostModel d)
    (x : Var) (ℳ : Measurement d i) :
    MGFBound t model (.qMeasure x ℳ) (expWeight t (model.measurementCost ℳ)) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind]
  exact (stateMGF_costMeasure_le t x ℳ _).trans_eq (stateMGF_charge t _ Δ)

theorem seq {t : ℝ≥0} {model : ControlCostModel d} {c₁ c₂ : QProg Var d} {M₁ M₂ : ℝ≥0∞}
    (h₁ : MGFBound t model c₁ M₁) (h₂ : MGFBound t model c₂ M₂) :
    MGFBound t model (.qSeq c₁ c₂) (M₁ * M₂) := fun Δ ↦ by
  simp only [costInterp, Q.toStateFun_bind]
  calc stateMGF t ((costInterp model c₂).toStateFun ((costInterp model c₁).toStateFun Δ))
      ≤ M₂ * stateMGF t ((costInterp model c₁).toStateFun Δ) := h₂ _
    _ ≤ M₂ * (M₁ * stateMGF t Δ) := by gcongr; exact h₁ Δ
    _ = M₁ * M₂ * stateMGF t Δ := by rw [← mul_assoc, mul_comm M₂ M₁]

theorem qIf {t : ℝ≥0} {model : ControlCostModel d}
    (cond : Store Var → Prop) [DecidablePred cond]
    {yes no : QProg Var d} {M₁ M₂ : ℝ≥0∞}
    (hyes : MGFBound t model yes M₁) (hno : MGFBound t model no M₂) :
    MGFBound t model (.qIf cond yes no) (expWeight t model.branchCost * max M₁ M₂) := fun Δ ↦ by
  simp only [costInterp, Q.toStateFun_bind, Q.toStateFun_cqIf]
  rw [stateMGF_add]
  set Δ' := (charge model.branchCost).toStateFun Δ
  calc stateMGF t ((costInterp model yes).toStateFun (Δ'.restrict fun p ↦ cond p.1)) +
        stateMGF t ((costInterp model no).toStateFun (Δ'.restrict fun p ↦ ¬ cond p.1))
      ≤ max M₁ M₂ * stateMGF t (Δ'.restrict fun p ↦ cond p.1) +
        max M₁ M₂ * stateMGF t (Δ'.restrict fun p ↦ ¬ cond p.1) :=
        add_le_add ((hyes.mono (le_max_left _ _)) _) ((hno.mono (le_max_right _ _)) _)
    _ = max M₁ M₂ * stateMGF t Δ' := by
        rw [← mul_add, stateMGF_restrict_add_not]
    _ = expWeight t model.branchCost * max M₁ M₂ * stateMGF t Δ := by
        rw [stateMGF_charge, ← mul_assoc, mul_comm (max M₁ M₂) (expWeight t model.branchCost)]

/-- **Main Bridge Theorem (`MGFBound → Tail Bound`):** Any compositional `MGFBound` directly
certifies an exponential over-budget probability bound for every input state `initial` and
budget `B : ℕ`. -/
theorem exceedProb_le {t : ℝ≥0} {model : ControlCostModel d} {prog : QProg Var d} {M : ℝ≥0∞}
    (hM : MGFBound t model prog M) (initial : CQState (Store Var) d) (B : ℕ) :
    (exceedProb ((costInterp model prog).toStateFun (liftCost initial)) B : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * M * ↑initial.trace := by
  calc (exceedProb ((costInterp model prog).toStateFun (liftCost initial)) B : ℝ≥0∞)
      ≤ ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
          stateMGF t ((costInterp model prog).toStateFun (liftCost initial)) :=
        exceedProb_le_chernoff t _ B
    _ ≤ ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
          (M * stateMGF t (liftCost initial)) := by
        gcongr
        exact hM (liftCost initial)
    _ = ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * M * ↑initial.trace := by
        rw [stateMGF_liftCost, mul_assoc]

/-- **Unbounded `qWhile` Geometric Supermartingale / Cramér MGF Theorem:**
If each guarded iteration (charging `loopGuardCost` plus `body`) contracts the active-branch MGF
by ratio `r` and transfers at most `e` times its MGF to the exited branch, then the unbounded
`qWhile` loop satisfies the closed-form geometric MGF bound `max 1 (e * (1 - r)⁻¹)`.

For a uniform repeat-until-success loop with per-attempt cost `c` and exit probability `p`,
setting `e = p · exp(t · c)` and `r = (1 - p) · exp(t · c) < 1` yields a closed-form upper bound
matching `p · exp(t · c) / (1 - (1 - p) · exp(t · c))` (in `max 1` to cover initially exited
states) without `4^n` matrix enumeration. -/
theorem qWhile_geometric {t : ℝ≥0} {model : ControlCostModel d}
    {guard : Store Var → Prop} [DecidablePred guard] {body : QProg Var d}
    {r e : ℝ≥0∞}
    (hstay : ∀ Δ : CostState Var d,
      stateMGF t ((((do charge model.loopGuardCost; costInterp model body) :
        Q (Store Var × ℕ) d Unit).toStateFun Δ).restrict fun p ↦ guard p.1) ≤
        r * stateMGF t Δ)
    (hexit : ∀ Δ : CostState Var d,
      stateMGF t ((((do charge model.loopGuardCost; costInterp model body) :
        Q (Store Var × ℕ) d Unit).toStateFun Δ).restrict fun p ↦ ¬ guard p.1) ≤
        e * stateMGF t Δ) :
    MGFBound t model (.qWhile guard body) (max 1 (e * (1 - r)⁻¹)) := by
  intro Δ
  let loopStep : Q (Store Var × ℕ) d Unit := do charge model.loopGuardCost; costInterp model body
  let g : Store Var × ℕ → Prop := fun p ↦ guard p.1
  have hrec : ∀ (n : ℕ) (s : CostState Var d),
      stateMGF t ((whileRec loopStep g n).toStateFun s) ≤
        stateMGF t (s.restrict (¬ g ·)) +
          e * (1 - r)⁻¹ * stateMGF t (s.restrict g) := by
    intro n
    induction n with
    | zero =>
        intro s
        simp [whileRec]
    | succ n ih =>
        intro s
        simp only [whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure]
        rw [stateMGF_add]
        set s' := loopStep.toStateFun (s.restrict g)
        have hgeom : e + e * (1 - r)⁻¹ * r = e * (1 - r)⁻¹ := by
          have h1 : 1 + (1 - r)⁻¹ * r = (1 - r)⁻¹ := by
            conv_rhs => rw [← ENNReal.tsum_geometric, tsum_eq_zero_add' ENNReal.summable, pow_zero]
            congr 1
            rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
            exact tsum_congr fun k ↦ (pow_succ r k).symm
          calc e + e * (1 - r)⁻¹ * r
              = e * (1 + (1 - r)⁻¹ * r) := by rw [mul_add, mul_one, mul_assoc]
            _ = e * (1 - r)⁻¹ := by rw [h1]
        calc stateMGF t ((whileRec loopStep g n).toStateFun s') + stateMGF t (s.restrict (¬ g ·))
            ≤ (stateMGF t (s'.restrict (¬ g ·)) + e * (1 - r)⁻¹ * stateMGF t (s'.restrict g)) +
                stateMGF t (s.restrict (¬ g ·)) := by gcongr; exact ih s'
          _ ≤ (e * stateMGF t (s.restrict g) + e * (1 - r)⁻¹ * (r * stateMGF t (s.restrict g))) +
                stateMGF t (s.restrict (¬ g ·)) := by
              gcongr
              · exact hexit (s.restrict g)
              · exact hstay (s.restrict g)
          _ = stateMGF t (s.restrict (¬ g ·)) +
                (e + e * (1 - r)⁻¹ * r) * stateMGF t (s.restrict g) := by
              rw [add_comm, ← mul_assoc, ← add_mul]
          _ = stateMGF t (s.restrict (¬ g ·)) +
                e * (1 - r)⁻¹ * stateMGF t (s.restrict g) := by
              rw [hgeom]
  simp only [costInterp, Q.toStateFun_ωSup]
  let ch : OmegaCompletePartialOrder.Chain (CostState Var d) :=
    (OmegaCompletePartialOrder.Chain.map
      ⟨whileRec loopStep g, whileRec_monotone loopStep g⟩ Q.toStateFunEmb.toOrderHom).map
      (Pi.evalOrderHom Δ)
  change stateMGF t (OmegaCompletePartialOrder.ωSup ch) ≤ _
  rw [stateMGF_ωSup]
  refine iSup_le fun n ↦ ?_
  calc stateMGF t ((whileRec loopStep g n).toStateFun Δ)
      ≤ stateMGF t (Δ.restrict (¬ g ·)) + e * (1 - r)⁻¹ * stateMGF t (Δ.restrict g) :=
        hrec n Δ
    _ ≤ max 1 (e * (1 - r)⁻¹) * stateMGF t (Δ.restrict (¬ g ·)) +
        max 1 (e * (1 - r)⁻¹) * stateMGF t (Δ.restrict g) := by
        refine add_le_add ?_ ?_
        · calc stateMGF t (Δ.restrict (¬ g ·))
              = 1 * stateMGF t (Δ.restrict (¬ g ·)) := (one_mul _).symm
            _ ≤ max 1 (e * (1 - r)⁻¹) * stateMGF t (Δ.restrict (¬ g ·)) := by
                gcongr; exact le_max_left _ _
        · gcongr; exact le_max_right _ _
    _ = max 1 (e * (1 - r)⁻¹) * stateMGF t Δ := by
        rw [← mul_add, add_comm, stateMGF_restrict_add_not]

end MGFBound

end MGFCalculus

end ResourceCounting
