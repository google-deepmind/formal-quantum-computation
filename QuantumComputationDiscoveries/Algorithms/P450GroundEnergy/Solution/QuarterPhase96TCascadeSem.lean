/-
Copyright 2026 Contributors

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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TBridge
public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TGaugedTable

@[expose] public section

/-!
# Polymorphic Cascade Semantics and Reflection Equivalence (`QuarterPhase96TCascadeSem`)

Proves `DiagProjSimulates` and exact single-spin reflection equality for the `58`-mode
sign-gauged quarter-phase Givens cascade, matching `bal145` on all `145` orbital indices while
saving `648 T` per cascade (`0 TOFF`, `0` extra qubits).
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascadeSem

open Operator QProg Matrix
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Lac2Fused184Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CompactStepFast176Select
open CompactStepFast176Select.UnsignedGivens
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CompactStepFast175Core
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CompactOuter9Bound50Core
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.PhaseB154Pi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Balanced160Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Pi145SOSPermBridge
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OneHotSimulates
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.LowBitPi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.StepEncK
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96T
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TGaugedTable
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TBridge
open scoped Matrix BigOperators Circuit.Notation

/-! ## 1. General `genericCascadeDyn` Composition (Polymorphic in `N`) -/

noncomputable def genericTailPosUnitary {N k_ctrl : ℕ}
    (U_pos : (p : ℕ) → p + 1 < N → Fin (2 ^ k_ctrl) → Unitary (2 ^ N)) :
    (t : ℕ) → (ht : t + 1 < N) → Fin (2 ^ k_ctrl) → Unitary (2 ^ N)
  | 0, _, _ => 1
  | t + 1, ht, c =>
      genericTailPosUnitary U_pos t (by omega) c * U_pos (t + 1) ht c

noncomputable def genericTailNegUnitary {N k_ctrl : ℕ}
    (U_neg : (p : ℕ) → p + 1 < N → Fin (2 ^ k_ctrl) → Unitary (2 ^ N)) :
    (t : ℕ) → (ht : t + 1 < N) → Fin (2 ^ k_ctrl) → Unitary (2 ^ N)
  | 0, _, _ => 1
  | t + 1, ht, c =>
      U_neg (t + 1) ht c * genericTailNegUnitary U_neg t (by omega) c

noncomputable def genericCascadeUnitary {N k_ctrl : ℕ} (hN : 1 < N)
    (U_pos U_neg : (p : ℕ) → p + 1 < N → Fin (2 ^ k_ctrl) → Unitary (2 ^ N))
    (U_apex : Fin (2 ^ k_ctrl) → Unitary (2 ^ N))
    (c : Fin (2 ^ k_ctrl)) : Unitary (2 ^ N) :=
  genericTailNegUnitary U_neg (N - 2) (by omega) c *
    U_apex c *
    genericTailPosUnitary U_pos (N - 2) (by omega) c

theorem ctrlMuxCatalytic_genericCascadeDyn_any
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl b_cat m : ℕ} [NeZero (2 ^ n)]
    (hN : 1 < N)
    (φ_cat : Fin (2 ^ b_cat) → ℂ)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (rCat : QRegister b_cat n) (rWork : QRegister m n)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (planePos planeNeg : (p : ℕ) → p + 1 < N → DynamicCircuit Var n)
    (apex : DynamicCircuit Var n)
    (U_pos U_neg : (p : ℕ) → p + 1 < N → Fin (2 ^ k_ctrl) → Unitary (2 ^ N))
    (U_apex : Fin (2 ^ k_ctrl) → Unitary (2 ^ N))
    (hpos : ∀ p (hp : p + 1 < N),
      OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
        rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork (U_pos p hp) (planePos p hp))
    (hneg : ∀ p (hp : p + 1 < N),
      OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
        rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork (U_neg p hp) (planeNeg p hp))
    (hapex : OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
      rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork U_apex apex) :
    OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
      rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (genericCascadeUnitary hN U_pos U_neg U_apex)
      (UnsignedGivens.genericCascadeDyn hN planePos planeNeg apex) := by
  have hdw := OneHotMux.disj_sysCatCtrl_work_of hsc hac hdisj
  have htpos : ∀ t (ht : t + 1 < N),
      OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
        rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
        (genericTailPosUnitary U_pos t ht)
        (UnsignedGivens.genericTailPosDyn planePos t ht) := by
    intro t; induction t with
    | zero =>
        intro _
        exact OneHotMux.CtrlMuxCatalyticWith.identity φ_cat rSpin rCat _ rCtrl _ rWork
    | succ t ih =>
        intro ht
        exact (hpos (t + 1) ht).seq hdw (ih (by omega))
  have htneg : ∀ t (ht : t + 1 < N),
      OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
        rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
        (genericTailNegUnitary U_neg t ht)
        (UnsignedGivens.genericTailNegDyn planeNeg t ht) := by
    intro t; induction t with
    | zero =>
        intro _
        exact OneHotMux.CtrlMuxCatalyticWith.identity φ_cat rSpin rCat _ rCtrl _ rWork
    | succ t ih =>
        intro ht
        exact (ih (by omega)).seq hdw (hneg (t + 1) ht)
  exact ((htpos (N - 2) (by omega)).seq hdw (hapex.seq hdw (htneg (N - 2) (by omega)))).congrUnitary
    (funext fun c ↦ by simp [genericCascadeUnitary, mul_assoc])

theorem genericTailPosUnitary_eq_givensCascadeTail {N k_ctrl : ℕ}
    (U_pos : (p : ℕ) → p + 1 < N → Fin (2 ^ k_ctrl) → Unitary (2 ^ N))
    (φ : ℕ → ℝ) (c : Fin (2 ^ k_ctrl)) (t : ℕ) (ht : t + 1 < N)
    (hmatch : ∀ p (hp : p + 1 < N), 1 ≤ p → p ≤ t →
      U_pos p hp c = GivensOps.givensAdjUnitary N p hp (φ p)) :
    genericTailPosUnitary U_pos t ht c = GivensOps.givensCascadeTail N φ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
      dsimp only [genericTailPosUnitary, GivensOps.givensCascadeTail]
      rw [ih (by omega) (fun p hp h1 hle ↦ hmatch p hp h1 (by omega)),
        hmatch (t + 1) ht (by omega) le_rfl]

theorem genericTailNegUnitary_eq_inv_givensCascadeTail {N k_ctrl : ℕ}
    (U_neg : (p : ℕ) → p + 1 < N → Fin (2 ^ k_ctrl) → Unitary (2 ^ N))
    (φ : ℕ → ℝ) (c : Fin (2 ^ k_ctrl)) (t : ℕ) (ht : t + 1 < N)
    (hmatch : ∀ p (hp : p + 1 < N), 1 ≤ p → p ≤ t →
      U_neg p hp c = (GivensOps.givensAdjUnitary N p hp (φ p))⁻¹) :
    genericTailNegUnitary U_neg t ht c = (GivensOps.givensCascadeTail N φ t ht)⁻¹ := by
  induction t with
  | zero => simp [genericTailNegUnitary, GivensOps.givensCascadeTail]
  | succ t ih =>
      dsimp only [genericTailNegUnitary, GivensOps.givensCascadeTail]
      rw [_root_.mul_inv_rev, ih (by omega) (fun p hp h1 hle ↦ hmatch p hp h1 (by omega)),
        hmatch (t + 1) ht (by omega) le_rfl]

/-! ## 2. Polymorphic Quarter-Phase Cascade (`{N G' : ℕ}`, `hN : 1 < N`) and `DiagProjSimulates` -/

def v2GenPlanePosDyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10)
    (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (p : ℕ) (hp : p + 1 < N) : DynamicCircuit Var n :=
  if useQ p then
    compactQuarter96PlanePosDyn v hd p hp
      (fun g b ↦ table g b ⟨p, by omega⟩)
      (mA ⟨p, by omega⟩) (mB ⟨p, by omega⟩) (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩)
      rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj
  else
    compactLac2HalfTurnPlanePosDyn v hd p hp
      (fun g b ↦ table g b ⟨p, by omega⟩)
      (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩)
      rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj

def v2GenPlaneNegDyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10)
    (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (p : ℕ) (hp : p + 1 < N) : DynamicCircuit Var n :=
  if useQ p then
    compactQuarter96PlaneNegDyn v hd p hp
      (fun g b ↦ table g b ⟨p, by omega⟩)
      (mA ⟨p, by omega⟩) (mB ⟨p, by omega⟩) (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩)
      rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj
  else
    compactLac2HalfTurnPlaneNegDyn v hd p hp
      (fun g b ↦ table g b ⟨p, by omega⟩)
      (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩)
      rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj

noncomputable def v2GenPlanePosUnitary {N k_ctrl G' : ℕ} (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (p : ℕ) (hp : p + 1 < N) : Fin (2 ^ k_ctrl) → Unitary (2 ^ N) :=
  if useQ p then
    quarter96PlanePosUnitary p hp (fun g b ↦ table g b ⟨p, by omega⟩)
      (mA ⟨p, by omega⟩) (mB ⟨p, by omega⟩) (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩)
      selHot' subIdx
  else
    lac2HalfTurnPlanePosUnitary p hp (fun g b ↦ table g b ⟨p, by omega⟩)
      (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩) selHot' subIdx

noncomputable def v2GenPlaneNegUnitary {N k_ctrl G' : ℕ} (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (p : ℕ) (hp : p + 1 < N) : Fin (2 ^ k_ctrl) → Unitary (2 ^ N) :=
  if useQ p then
    quarter96PlaneNegUnitary p hp (fun g b ↦ table g b ⟨p, by omega⟩)
      (mA ⟨p, by omega⟩) (mB ⟨p, by omega⟩) (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩)
      selHot' subIdx
  else
    lac2HalfTurnPlaneNegUnitary p hp (fun g b ↦ table g b ⟨p, by omega⟩)
      (mH0 ⟨p, by omega⟩) (mH1 ⟨p, by omega⟩) selHot' subIdx

noncomputable def v2GenApexUnitary {N k_ctrl G' : ℕ} (hN : 1 < N)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (c : Fin (2 ^ k_ctrl)) : Unitary (2 ^ N) :=
  let z0 : Fin N := ⟨0, by omega⟩
  let act := basisBits k_ctrl c actIdx
  let α₀ := 2 * Real.pi *
    (affineApexEffK (fun g b ↦ table g b ⟨0, by omega⟩) selHot' subIdx (act * 0) c : ℝ) /
    (2 : ℝ) ^ 13
  let α₁ := 2 * Real.pi *
    (affineApexEffK (fun g b ↦ table g b ⟨0, by omega⟩) selHot' subIdx (act * 1) c : ℝ) /
    (2 : ℝ) ^ 13
  (if act = 0 then 1 else (QRegister.singleton z0).embedUnitary Qubit.Z) *
    (GivensOps.pairAdj N 0 hN).embedUnitary (UnsignedGivens.genGivensPosUnitary α₀ α₁)

def v2GenCascadeDyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10) (hN : 1 < N)
    (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  UnsignedGivens.genericCascadeDyn hN
    (v2GenPlanePosDyn v hd useQ table mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat rWork
      hm hac hdisj)
    (v2GenPlaneNegDyn v hd useQ table mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat rWork
      hm hac hdisj)
    (compactLac2ApexCtrlDyn v hd hN (fun g b ↦ table g b ⟨0, by omega⟩)
      rSpin rCtrl hsc actIdx selHot' subIdx rCat rWork (by omega) hac hdisj)

noncomputable def v2GenCascadeUnitary {N k_ctrl G' : ℕ} (hN : 1 < N) (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (c : Fin (2 ^ k_ctrl)) : Unitary (2 ^ N) :=
  genericCascadeUnitary hN
    (v2GenPlanePosUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (v2GenPlaneNegUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (v2GenApexUnitary hN table actIdx selHot' subIdx) c

@[simp] theorem count_v2GenCascadeDyn_toff {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var)
    (hd : d ≤ 10) (hN : 1 < N) (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (v2GenCascadeDyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrl hsc actIdx selHot' subIdx
      rCat rWork hm hac hdisj).count .TOFF = 0 := by
  refine UnsignedGivens.count_genericCascadeDyn_toff hN _ _ _
    (fun p hp ↦ by
      dsimp only [v2GenPlanePosDyn]; split_ifs
      · exact count_compactQuarter96PlanePosDyn_toff v hd p hp _ _ _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj
      · exact count_compactLac2HalfTurnPlanePosDyn_toff v hd p hp _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj)
    (fun p hp ↦ by
      dsimp only [v2GenPlaneNegDyn]; split_ifs
      · simp [compactQuarter96PlaneNegDyn, compactQuarter96PlaneKickDyn,
          UnsignedGivens.framedPlaneNegDyn, DynamicCircuit.count]
      · exact count_compactLac2HalfTurnPlaneNegDyn_toff v hd p hp _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj)
    (by rw [compactLac2ApexCtrlDyn, UnsignedGivens.count_framedCtrlApexDyn_toff]; simp)

theorem count_v2GenCascadeDyn_t {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var)
    (hd : d ≤ 10) (hN : 1 < N) (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (v2GenCascadeDyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrl hsc actIdx selHot' subIdx
      rCat rWork hm hac hdisj).count .T =
      2 * (∑ p ∈ Finset.range (N - 2), if useQ (p + 1) then 96 + 4 * d else 102 + 4 * d) +
        (98 + 4 * (d - 1)) := by
  unfold v2GenCascadeDyn
  exact count_genericCascadeDyn_t_perPlane hN _ _ _
    (fun p ↦ if useQ p then 96 + 4 * d else 102 + 4 * d) (98 + 4 * (d - 1))
    (fun p hp ↦ by
      dsimp only [v2GenPlanePosDyn]; split_ifs
      · exact count_compactQuarter96PlanePosDyn_t v hd p hp _ _ _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj
      · exact count_compactLac2HalfTurnPlanePosDyn_t v hd p hp _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj)
    (fun p hp ↦ by
      dsimp only [v2GenPlaneNegDyn]; split_ifs
      · exact count_compactQuarter96PlaneNegDyn_t v hd p hp _ _ _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj
      · exact count_compactLac2HalfTurnPlaneNegDyn_t v hd p hp _ _ _ rSpin rCtrl hsc selHot'
          subIdx rCat rWork hm hac hdisj)
    (by rw [compactLac2ApexCtrlDyn, UnsignedGivens.count_framedCtrlApexDyn_t]; simp; ring)

theorem ctrlMuxCatalytic_v2GenCascadeDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (hN : 1 < N) (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (v2GenCascadeUnitary hN useQ table mA mB mH0 mH1 actIdx selHot' subIdx)
      (v2GenCascadeDyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrl hsc actIdx selHot' subIdx
        rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_genericCascadeDyn_any hN (phaseGradientFineLow 11 3)
    rSpin rCtrl hsc rCat rWork hac hdisj
    (v2GenPlanePosDyn v hd useQ table mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat rWork
      hm hac hdisj)
    (v2GenPlaneNegDyn v hd useQ table mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat rWork
      hm hac hdisj)
    (compactLac2ApexCtrlDyn v hd hN (fun g b ↦ table g b ⟨0, by omega⟩)
      rSpin rCtrl hsc actIdx selHot' subIdx rCat rWork (by omega) hac hdisj)
    (v2GenPlanePosUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (v2GenPlaneNegUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (v2GenApexUnitary hN table actIdx selHot' subIdx)
    (fun p hp ↦ by
      dsimp only [v2GenPlanePosDyn, v2GenPlanePosUnitary]; split_ifs with hq
      · exact ctrlMuxCatalytic_compactQuarter96PlanePosDyn v hd p hp _ _ _ _ _ rSpin rCtrl hsc
          selHot' subIdx rCat rWork hm hac hdisj
      · exact ctrlMuxCatalytic_compactLac2HalfTurnPlanePosDyn v hd p hp _ _ _ rSpin rCtrl hsc
          selHot' subIdx rCat rWork hm hac hdisj)
    (fun p hp ↦ by
      dsimp only [v2GenPlaneNegDyn, v2GenPlaneNegUnitary]; split_ifs with hq
      · exact ctrlMuxCatalytic_compactQuarter96PlaneNegDyn v hd p hp _ _ _ _ _ rSpin rCtrl hsc
          selHot' subIdx rCat rWork hm hac hdisj
      · exact ctrlMuxCatalytic_compactLac2HalfTurnPlaneNegDyn v hd p hp _ _ _ rSpin rCtrl hsc
          selHot' subIdx rCat rWork hm hac hdisj)
    (ctrlMuxCatalytic_compactLac2ApexCtrlDyn v hd hN _ rSpin rCtrl hsc actIdx
      selHot' subIdx rCat rWork (by omega) hac hdisj)

attribute [irreducible] v2GenPlanePosDyn v2GenPlaneNegDyn v2GenCascadeDyn

/-- Polymorphic `22 - d ≤ m` quarter-phase cascade (reusing `wHot0`, `0` extra `T`). -/
def v2GenCascadeCtrl22Dyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10)
    (hN : 1 < N) (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool) (rSpin : QRegister N n)
    (rCtrlTail : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrlTail) (actIdx : Fin k_ctrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (wHot0 : Wire n) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 22 - d ≤ m)
    (hac : (rSpin.concat rCtrlTail hsc).DisjointWires rCat)
    (hWork0 : rWork.DisjointWires (QRegister.singleton wHot0))
    (hdisjPlus : ((rSpin.concat rCtrlTail hsc).concat rCat hac).DisjointWires
      (rWork.concat (QRegister.singleton wHot0) hWork0)) :
    DynamicCircuit Var n :=
  let rHot' := rCtrlTail.compose selHot'
  have hne0 (g : Fin G') : rHot' g ≠ wHot0 := by
    simpa [rHot'] using UnsignedGivens.ne_ctrl_work hsc hac hdisjPlus (selHot' g) (Fin.natAdd m 0)
  let cClear0 := clearHot0Circuit rHot' wHot0 hne0
  .seq (.circuit cClear0)
    (.seq (v2GenCascadeDyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrlTail hsc actIdx selHot'
      subIdx rCat (rWork.concat (QRegister.singleton wHot0) hWork0) (by omega) hac hdisjPlus)
      (.circuit cClear0))

@[simp] theorem count_v2GenCascadeCtrl22Dyn_toff {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var)
    (hd : d ≤ 10) (hN : 1 < N) (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool) (rSpin : QRegister N n)
    (rCtrlTail : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrlTail) (actIdx : Fin k_ctrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (wHot0 : Wire n) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 22 - d ≤ m)
    (hac : (rSpin.concat rCtrlTail hsc).DisjointWires rCat)
    (hWork0 : rWork.DisjointWires (QRegister.singleton wHot0))
    (hdisjPlus : ((rSpin.concat rCtrlTail hsc).concat rCat hac).DisjointWires
      (rWork.concat (QRegister.singleton wHot0) hWork0)) :
    (v2GenCascadeCtrl22Dyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrlTail hsc actIdx selHot'
      subIdx wHot0 rCat rWork hm hac hWork0 hdisjPlus).count .TOFF = 0 := by
  simp [v2GenCascadeCtrl22Dyn]

theorem count_v2GenCascadeCtrl22Dyn_t {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var)
    (hd : d ≤ 10) (hN : 1 < N) (useQ : ℕ → Bool) (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool) (rSpin : QRegister N n)
    (rCtrlTail : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrlTail) (actIdx : Fin k_ctrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (wHot0 : Wire n) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 22 - d ≤ m)
    (hac : (rSpin.concat rCtrlTail hsc).DisjointWires rCat)
    (hWork0 : rWork.DisjointWires (QRegister.singleton wHot0))
    (hdisjPlus : ((rSpin.concat rCtrlTail hsc).concat rCat hac).DisjointWires
      (rWork.concat (QRegister.singleton wHot0) hWork0)) :
    (v2GenCascadeCtrl22Dyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrlTail hsc actIdx selHot'
      subIdx wHot0 rCat rWork hm hac hWork0 hdisjPlus).count .T =
      2 * (∑ p ∈ Finset.range (N - 2), if useQ (p + 1) then 96 + 4 * d else 102 + 4 * d) +
        (98 + 4 * (d - 1)) := by
  simp only [v2GenCascadeCtrl22Dyn, DynamicCircuit.count, count_clearHot0Circuit_t,
    count_v2GenCascadeDyn_t, zero_add, add_zero]

theorem diagProjSimulates_v2GenCascadeCtrl22Dyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (hN : 1 < N) (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool) (rSpin : QRegister N n)
    (rCtrlTail : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrlTail) (actIdx : Fin k_ctrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (wHot0 : Wire n) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 22 - d ≤ m)
    (hac : (rSpin.concat rCtrlTail hsc).DisjointWires rCat)
    (hWork0 : rWork.DisjointWires (QRegister.singleton wHot0))
    (hdisjPlus : ((rSpin.concat rCtrlTail hsc).concat rCat hac).DisjointWires
      (rWork.concat (QRegister.singleton wHot0) hWork0)) :
    let rSC := rSpin.concat rCat (OneHotMux.disj_sys_cat_of hsc hac)
    let rHot' := rCtrlTail.compose selHot'
    let fullHot (β : BitAssignment n) : Fin (G' + 1) → ZMod 2 :=
      Fin.cases (β wHot0) (fun g ↦ β (rHot' g))
    let S_valid (β : BitAssignment n) : Prop :=
      (∃ g₀ : Fin (G' + 1), UnsignedGivens.IsOneHotBits g₀ (fullHot β)) ∧ ∀ j : Fin m,
        β (rWork j) = 0
    ∃ wAff : Fin (2 ^ k_ctrl) → Unitary (2 ^ (N + 11)),
      DiagProjSimulates (ketPredProj S_valid)
        ((rSC.concat rCtrlTail (OneHotMux.disj_sysCat_ctrl_of hsc hac)).embedUnitary
          (UnsignedGivens.muxCtrlUnitary wAff))
        (v2GenCascadeCtrl22Dyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrlTail hsc actIdx selHot'
          subIdx wHot0 rCat rWork hm hac hWork0 hdisjPlus) ∧
      ∀ (c : Fin (2 ^ k_ctrl)) (ψ : Fin (2 ^ N) → ℂ),
        (wAff c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
          prodState
            ((v2GenCascadeUnitary hN useQ table mA mB mH0 mH1 actIdx selHot' subIdx c).1 *ᵥ ψ)
            (phaseGradientFineLow 11 3) := by
  intro rSC rHot' fullHot S_valid
  let rWorkPlus := rWork.concat (QRegister.singleton wHot0) hWork0
  have hne0 (g : Fin G') : rHot' g ≠ wHot0 := by
    simpa [rHot', rWorkPlus] using
      UnsignedGivens.ne_ctrl_work hsc hac hdisjPlus (selHot' g) (Fin.natAdd m 0)
  let cClear0 := clearHot0Circuit rHot' wHot0 hne0
  obtain ⟨wAff, hwAff, hcatAff⟩ := ctrlMuxCatalytic_v2GenCascadeDyn v hd hN useQ table
    mA mB mH0 mH1 rSpin rCtrlTail hsc actIdx selHot' subIdx rCat rWorkPlus (by omega) hac hdisjPlus
  have hSimAff : DiagProjSimulates (rWorkPlus.basisOutcomeProjector 0)
      ((rSC.concat rCtrlTail (OneHotMux.disj_sysCat_ctrl_of hsc hac)).embedUnitary
        (UnsignedGivens.muxCtrlUnitary wAff))
      (v2GenCascadeDyn v hd hN useQ table mA mB mH0 mH1 rSpin rCtrlTail hsc actIdx selHot' subIdx
        rCat rWorkPlus (by omega) hac hdisjPlus) :=
    DiagProjSimulates.ofGlobalCleanSimulates <|
      GlobalCleanSimulates.ofRealizesEmbedded
        (OneHotMux.disj_sysCatCtrl_work_of hsc hac hdisjPlus) hwAff
  have hClearSq : cClear0.eval * cClear0.eval = 1 :=
    clearHot0Circuit_eval_mul_self rHot' wHot0 hne0
  have hConj := hSimAff.conjSelfInv cClear0 hClearSq
    (fun β ↦ ⟨_, evolve_clearHot0Circuit_ket rHot' wHot0 hne0 β⟩)
  have hNotSC0 : wHot0 ∉ Set.range rSC.wires := by
    rintro ⟨sc, hsc0⟩; revert hsc0; refine Fin.addCases (fun i hsc0 ↦ ?_) (fun j hsc0 ↦ ?_) sc
    · exact UnsignedGivens.ne_spin_work hsc hac hdisjPlus i (Fin.natAdd m 0)
        (by
          simpa [rSC, rWorkPlus, QRegister.concat_apply_left, QRegister.concat_apply_right] using
            hsc0)
    · exact UnsignedGivens.ne_cat_work hsc hac hdisjPlus j (Fin.natAdd m 0)
        (by simpa [rSC, rWorkPlus, QRegister.concat_apply_right] using hsc0)
  have hNotCtrl0 (j : Fin k_ctrl) : rCtrlTail j ≠ wHot0 := by
    simpa [rWorkPlus] using UnsignedGivens.ne_ctrl_work hsc hac hdisjPlus j (Fin.natAdd m 0)
  rw [OneHotMux.clearHot0Circuit_conj_muxCtrlUnitary_eq rSC rCtrlTail
    (OneHotMux.disj_sysCat_ctrl_of hsc hac) selHot' wHot0 hNotSC0 hNotCtrl0 wAff] at hConj
  refine ⟨wAff, hConj.tighten ⟨S_valid, rfl⟩ ?_ ?_, hcatAff⟩
  · apply UnsignedGivens.matrix_ext_ket; intro β; classical
    rw [← Matrix.mulVec_mulVec]
    have hket_eq : @UnsignedGivens.ket n = @OneHotSimulates.ket n := rfl
    by_cases hS : S_valid β
    · have ⟨⟨g₀, hg₀⟩, hw0⟩ := hS
      let β₁ := Function.update β wHot0 (β wHot0 + (1 + ∑ g : Fin G', β (rHot' g)))
      have hk1 : cClear0.eval.1.mulVec (UnsignedGivens.ket β) = UnsignedGivens.ket β₁ :=
        evolve_clearHot0Circuit_ket rHot' wHot0 hne0 β
      have hP0 : (rWorkPlus.basisOutcomeProjector 0).mulVec (UnsignedGivens.ket β₁) =
          UnsignedGivens.ket β₁ := by
        rw [UnsignedGivens.register_basisOutcomeProjector_zero_ket,
          ite_eq_left_of_eq_true _ _ (eq_true ?_)]
        intro idx; refine Fin.addCases (fun j ↦ ?_) (fun z ↦ ?_) idx
        · dsimp only [rWorkPlus, β₁]; rw [QRegister.concat_apply_left]
          rw [Function.update_of_ne (fun heq ↦ QRegister.disjoint_iff.mp hWork0 j 0
            (heq.trans (QRegister.singleton_apply _ _).symm)), hw0 j]
        · fin_cases z; dsimp only [rWorkPlus, β₁]
          rw [QRegister.concat_apply_right, QRegister.singleton_apply, Function.update_self]
          exact (clearHot0_zero_of_isOneHot hg₀).1
      have hClearMat : cClear0.eval.1 * cClear0.eval.1 = 1 := congrArg Subtype.val hClearSq
      have hk2 : cClear0.eval.1.mulVec (UnsignedGivens.ket β₁) = UnsignedGivens.ket β := by
        rw [← hk1, Matrix.mulVec_mulVec, hClearMat, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk1, hP0, hk2, hket_eq,
        ketPredProj_mulVec_ket, ite_posE hS]
    · have hcommP := (show IsDiagProj (ketPredProj S_valid) from ⟨S_valid, rfl⟩).comm hConj.1
      rw [Matrix.mulVec_mulVec, hcommP, ← Matrix.mulVec_mulVec, hket_eq, ketPredProj_mulVec_ket]
      simp only [hS, ↓reduceIte, Matrix.mulVec_zero]
  · apply UnsignedGivens.matrix_ext_ket; intro β; classical
    have hket_eq : @UnsignedGivens.ket n = @OneHotSimulates.ket n := rfl
    have hwreg_eq : @UnsignedGivens.writeReg n (N + 11) = @OneHotSimulates.writeReg n (N + 11) :=
      rfl
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hket_eq, ketPredProj_mulVec_ket]
    have hinv (γ : Fin (N + 11) → ZMod 2) : S_valid (UnsignedGivens.writeReg β rSC γ) ↔
        S_valid β := by
      have hf : fullHot (UnsignedGivens.writeReg β rSC γ) = fullHot β := by
        funext k; cases k using Fin.cases with
        | zero => exact UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hNotSC0
        | succ g =>
            exact UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ fun ⟨sc, hsc_eq⟩ ↦
              QRegister.disjoint_iff.mp (OneHotMux.disj_sysCat_ctrl_of hsc hac) sc
                (selHot' g) hsc_eq
      have hw (j : Fin m) : UnsignedGivens.writeReg β rSC γ (rWork j) = β (rWork j) :=
        UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ fun ⟨sc, hsc_eq⟩ ↦
          QRegister.disjoint_iff.mp (OneHotMux.disj_sysCatCtrl_work_of hsc hac hdisjPlus)
            (Fin.castAdd k_ctrl sc) (Fin.castAdd 1 j)
            (by simpa [rSC, rWorkPlus, QRegister.concat_apply_left] using hsc_eq)
      simp only [S_valid, hf, hw]
    by_cases hS : S_valid β
    · simp only [hS, ↓reduceIte]
      rw [← hket_eq, UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket,
        QRegister.embedUnitary_val, hket_eq, OneHotSimulates.embedMatrix_mulVec_ket, ← hwreg_eq,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, ketPredProj_mulVec_ket]; simp only [(hinv _).mpr hS, ↓reduceIte]
    · simp only [hS, ↓reduceIte, Matrix.mulVec_zero]
      rw [← hket_eq, UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket,
        QRegister.embedUnitary_val,
        hket_eq, OneHotSimulates.embedMatrix_mulVec_ket, ← hwreg_eq, Matrix.mulVec_sum]
      symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, ketPredProj_mulVec_ket]
      simp only [mt (hinv _).mp hS, ↓reduceIte, smul_zero]

attribute [irreducible] v2GenCascadeCtrl22Dyn

/-! ## 3. Polymorphic Reflection and Identity Theorems for `v2GenCascadeUnitary` -/

theorem v2GenCascadeUnitary_eq_one_of_act_zero
    {N k_ctrl G' : ℕ} (hN : 1 < N) (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hact0 : basisBits k_ctrl c actIdx = 0)
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt14 : ∀ (p : ℕ) (hp : p + 1 < N),
      table g₀ (decide (basisBits k_ctrl c subIdx = 1)) ⟨p, by omega⟩ < 16384)
    (hmid0 : ∀ (p : ℕ) (hp : p + 1 < N), 1 ≤ p → useQ p = true →
      (table g₀ (decide (basisBits k_ctrl c subIdx = 1)) ⟨p, by omega⟩ / 2048) % 2 = 0)
    (hmA : ∀ q : Fin N, mA q g₀ = ((table g₀ false q / 4096) % 2 == 1))
    (hmB : ∀ q : Fin N, mB q g₀ = ((table g₀ true q / 4096) % 2 == 1))
    (hmH0 : ∀ q : Fin N, mH0 q g₀ = ((table g₀ false q / 8192) % 2 == 1))
    (hmH1 : ∀ q : Fin N, mH1 q g₀ = ((table g₀ true q / 8192) % 2 == 1)) :
    v2GenCascadeUnitary hN useQ table mA mB mH0 mH1 actIdx selHot' subIdx c = 1 := by
  let b_sel := decide (basisBits k_ctrl c subIdx = 1)
  let k : Fin N → ℤ := fun j ↦ (table g₀ b_sel j : ℤ)
  have hAng : ∀ (p : ℕ) (hp : p + 1 < N),
      2 * Real.pi * (table g₀ b_sel ⟨p, by omega⟩ : ℝ) / (2 : ℝ) ^ 14 =
        GivensOps.givensLeafAngle N 15 k p := by
    intro p hp; dsimp only [GivensOps.givensLeafAngle, k]
    simp only [show p < N by omega, ↓reduceDIte]; push_cast; ring
  have hinv_neg : ∀ (p : ℕ) (hp : p + 1 < N) (θ : ℝ),
      (GivensOps.pairAdj N p hp).embedUnitary (UnsignedGivens.genGivensNegUnitary 0 θ) =
        (GivensOps.givensAdjUnitary N p hp θ)⁻¹ := by
    intro p hp θ
    rw [UnsignedGivens.genGivensNegUnitary_eq_inv 0 θ, UnsignedGivens.genGivensPosUnitary_zero_left]
    apply eq_inv_of_mul_eq_one_left; dsimp only [GivensOps.givensAdjUnitary]
    rw [← QRegister.embedUnitary_mul, inv_mul_cancel, UnsignedGivens.embedUnitary_one_eq]
  have hTailPos := genericTailPosUnitary_eq_givensCascadeTail
    (v2GenPlanePosUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (GivensOps.givensLeafAngle N 15 k) c (N - 2) (by omega) fun p hp h1 _ ↦ by
      dsimp only [v2GenPlanePosUnitary]; split_ifs with hq
      · rw [quarter96PlanePosUnitary_eq_of_isOneHot p hp _ _ _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmid0 p hp h1 hq) (hmA _) (hmB _) (hmH0 _) (hmH1 _),
          hAng p hp, UnsignedGivens.genGivensPosUnitary_zero_left]; rfl
      · rw [lac2HalfTurnPlanePosUnitary_eq_of_isOneHot p hp _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmH0 _) (hmH1 _), hAng p hp, UnsignedGivens.genGivensPosUnitary_zero_left]
        rfl
  have hTailNeg := genericTailNegUnitary_eq_inv_givensCascadeTail
    (v2GenPlaneNegUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (GivensOps.givensLeafAngle N 15 k) c (N - 2) (by omega) fun p hp h1 _ ↦ by
      dsimp only [v2GenPlaneNegUnitary]; split_ifs with hq
      · rw [quarter96PlaneNegUnitary_eq_of_isOneHot p hp _ _ _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmid0 p hp h1 hq) (hmA _) (hmB _) (hmH0 _) (hmH1 _),
          hAng p hp, hinv_neg p hp]
      · rw [lac2HalfTurnPlaneNegUnitary_eq_of_isOneHot p hp _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmH0 _) (hmH1 _), hAng p hp, hinv_neg p hp]
  have hatmost : UnsignedGivens.AtMostOneHotBits (UnsignedGivens.ctrlHotBits selHot' c) := by
    intro g₁ g₂ hne
    exact hoh.atMostOneHot g₁.succ g₂.succ (fun heq ↦ hne (Fin.succ_inj.mp heq))
  have h0_eff : affineApexEffK (fun g b ↦ table g b ⟨0, by omega⟩) selHot' subIdx 0 c = 0 :=
    affineApexEffK_zero_of_atMostOneHot _ selHot' subIdx hatmost
  dsimp only [v2GenCascadeUnitary, genericCascadeUnitary, v2GenApexUnitary]
  rw [hTailPos, hTailNeg, hact0, zero_mul, zero_mul, h0_eff]
  simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_div,
    UnsignedGivens.genGivensPosUnitary_zero_zero, UnsignedGivens.embedUnitary_one_eq,
    mul_one, inv_mul_cancel]

theorem v2GenCascadeUnitary_eq_singleSpinReflection
    {N k_ctrl G' : ℕ} (hN : 1 < N) (useQ : ℕ → Bool)
    (table : Fin (G' + 1) → Bool → Fin N → ℕ)
    (mA mB mH0 mH1 : Fin N → Fin (G' + 1) → Bool)
    (actIdx : Fin k_ctrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hact1 : basisBits k_ctrl c actIdx = 1)
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt14 : ∀ (p : ℕ) (hp : p + 1 < N),
      table g₀ (decide (basisBits k_ctrl c subIdx = 1)) ⟨p, by omega⟩ < 16384)
    (hmid0 : ∀ (p : ℕ) (hp : p + 1 < N), 1 ≤ p → useQ p = true →
      (table g₀ (decide (basisBits k_ctrl c subIdx = 1)) ⟨p, by omega⟩ / 2048) % 2 = 0)
    (hlo0 : 2048 ≤ table g₀ (decide (basisBits k_ctrl c subIdx = 1)) ⟨0, by omega⟩)
    (hhi0 : table g₀ (decide (basisBits k_ctrl c subIdx = 1)) ⟨0, by omega⟩ < 6144)
    (hmA : ∀ q : Fin N, mA q g₀ = ((table g₀ false q / 4096) % 2 == 1))
    (hmB : ∀ q : Fin N, mB q g₀ = ((table g₀ true q / 4096) % 2 == 1))
    (hmH0 : ∀ q : Fin N, mH0 q g₀ = ((table g₀ false q / 8192) % 2 == 1))
    (hmH1 : ∀ q : Fin N, mH1 q g₀ = ((table g₀ true q / 8192) % 2 == 1)) :
    let b_sel := decide (basisBits k_ctrl c subIdx = 1)
    let k : Fin N → ℤ := fun j ↦ (table g₀ b_sel j : ℤ)
    v2GenCascadeUnitary hN useQ table mA mB mH0 mH1 actIdx selHot' subIdx c =
      UnsignedGivens.singleSpinReflectionUnitary N hN 15 k := by
  intro b_sel k
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hAng : ∀ (p : ℕ) (hp : p + 1 < N),
      2 * Real.pi * (table g₀ b_sel ⟨p, by omega⟩ : ℝ) / (2 : ℝ) ^ 14 =
        GivensOps.givensLeafAngle N 15 k p := by
    intro p hp; dsimp only [GivensOps.givensLeafAngle, k]
    simp only [show p < N by omega, ↓reduceDIte]; push_cast; ring
  have h2Ang : 2 * Real.pi * (table g₀ b_sel ⟨0, by omega⟩ : ℝ) / (2 : ℝ) ^ 13 =
      2 * GivensOps.givensLeafAngle N 15 k 0 := by
    dsimp only [GivensOps.givensLeafAngle, k]
    simp only [show (0 : ℕ) < N by omega, ↓reduceDIte]; push_cast; ring
  have hinv_neg : ∀ (p : ℕ) (hp : p + 1 < N) (θ : ℝ),
      (GivensOps.pairAdj N p hp).embedUnitary (UnsignedGivens.genGivensNegUnitary 0 θ) =
        (GivensOps.givensAdjUnitary N p hp θ)⁻¹ := by
    intro p hp θ
    rw [UnsignedGivens.genGivensNegUnitary_eq_inv 0 θ, UnsignedGivens.genGivensPosUnitary_zero_left]
    apply eq_inv_of_mul_eq_one_left; dsimp only [GivensOps.givensAdjUnitary]
    rw [← QRegister.embedUnitary_mul, inv_mul_cancel, UnsignedGivens.embedUnitary_one_eq]
  have hTailPos := genericTailPosUnitary_eq_givensCascadeTail
    (v2GenPlanePosUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (GivensOps.givensLeafAngle N 15 k) c (N - 2) (by omega) fun p hp h1 _ ↦ by
      dsimp only [v2GenPlanePosUnitary]; split_ifs with hq
      · rw [quarter96PlanePosUnitary_eq_of_isOneHot p hp _ _ _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmid0 p hp h1 hq) (hmA _) (hmB _) (hmH0 _) (hmH1 _),
          hAng p hp, UnsignedGivens.genGivensPosUnitary_zero_left]; rfl
      · rw [lac2HalfTurnPlanePosUnitary_eq_of_isOneHot p hp _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmH0 _) (hmH1 _), hAng p hp, UnsignedGivens.genGivensPosUnitary_zero_left]
        rfl
  have hTailNeg := genericTailNegUnitary_eq_inv_givensCascadeTail
    (v2GenPlaneNegUnitary useQ table mA mB mH0 mH1 selHot' subIdx)
    (GivensOps.givensLeafAngle N 15 k) c (N - 2) (by omega) fun p hp h1 _ ↦ by
      dsimp only [v2GenPlaneNegUnitary]; split_ifs with hq
      · rw [quarter96PlaneNegUnitary_eq_of_isOneHot p hp _ _ _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmid0 p hp h1 hq) (hmA _) (hmB _) (hmH0 _) (hmH1 _),
          hAng p hp, hinv_neg p hp]
      · rw [lac2HalfTurnPlaneNegUnitary_eq_of_isOneHot p hp _ _ _ selHot' subIdx hoh
          (hlt14 p hp) (hmH0 _) (hmH1 _), hAng p hp, hinv_neg p hp]
  have hatmost : UnsignedGivens.AtMostOneHotBits (UnsignedGivens.ctrlHotBits selHot' c) := by
    intro g₁ g₂ hne
    exact hoh.atMostOneHot g₁.succ g₂.succ (fun heq ↦ hne (Fin.succ_inj.mp heq))
  have hap0 : affineApexEffK (fun g b ↦ table g b ⟨0, by omega⟩) selHot' subIdx 0 c = 0 :=
    affineApexEffK_zero_of_atMostOneHot _ selHot' subIdx hatmost
  have hap1 : affineApexEffK (fun g b ↦ table g b ⟨0, by omega⟩) selHot' subIdx 1 c =
      table g₀ b_sel ⟨0, by omega⟩ :=
    affineApexEffK_one_of_isOneHot _ selHot' subIdx hoh hlo0 hhi0
  dsimp only [v2GenCascadeUnitary, genericCascadeUnitary, v2GenApexUnitary,
    UnsignedGivens.singleSpinReflectionUnitary]
  rw [hTailPos, hTailNeg, hact1, mul_zero, mul_one, ite_eq_right_of_eq_false _ _ (eq_false h10),
    hap0, hap1, Nat.cast_zero, mul_zero, zero_div, h2Ang,
    UnsignedGivens.genGivensPosUnitary_zero_left]
  rfl

/-! ## 4. `N = 58` Instantiation for P450 (`v2OrbitalTable`) and Reflection Equality -/

theorem p450Split160Lac2Table_eq_rawOrbitalAngle (o : Fin 319) (q : Fin 57) :
    UnsignedGivens.p450Split160Lac2Table ⟨o.val / 2, by omega⟩
      (decide (o.val % 2 = 1)) ⟨q.val, by omega⟩ = rawOrbitalAngle o q := by
  unfold UnsignedGivens.p450Split160Lac2Table rawOrbitalAngle
  by_cases ho : o.val < 58
  · have hg : (⟨o.val / 2, by omega⟩ : Fin 160).val < 29 := by dsimp; omega
    simp only [hg, ↓reduceDIte, ho, UnsignedGivens.p450OneBodyLac2Table,
      UnsignedGivens.p450OneBodyEntry, q.isLt, ↓reduceIte]
    have hidx : 2 * (o.val / 2) + (if decide (o.val % 2 = 1) = true then 1 else 0) = o.val := by
      by_cases hmod : o.val % 2 = 1 <;> simp [hmod] <;> omega
    rw [hidx]
    exact DataArrays.oneBodyAngleTableArr_getD ⟨o.val, ho⟩ q 0
  · have hg : ¬ (⟨o.val / 2, by omega⟩ : Fin 160).val < 29 := by dsimp; omega
    simp only [hg, ↓reduceDIte, ho, UnsignedGivens.p450LeafLac2Table,
      UnsignedGivens.p450LeafEntry, q.isLt, ↓reduceIte]
    have hidx : 2 * (o.val / 2 - 29) + (if decide (o.val % 2 = 1) = true then 1 else 0) =
        o.val - 58 := by
      by_cases hmod : o.val % 2 = 1 <;> simp [hmod] <;> omega
    have hlt261 : o.val - 58 < 261 := by omega
    rw [hidx]; simp only [hlt261, ↓reduceIte]
    exact DataArrays.leafAngleTableArr_getD ⟨o.val - 58, hlt261⟩ q 0

theorem p450Bal145OrbitalTable_eq_rawOrbitalAngle (orbitalOf : Fin 145 → Bool → Fin 319)
    (g : Fin 145) (s : Bool) (q : Fin 57) :
    p450Bal145OrbitalTable orbitalOf g s ⟨q.val, by omega⟩ =
      rawOrbitalAngle (orbitalOf g s) q :=
  p450Split160Lac2Table_eq_rawOrbitalAngle (orbitalOf g s) q

theorem v2GaugedAngle_zero_eq_raw (o : Fin 319) :
    v2GaugedAngle o ⟨0, by decide⟩ = rawOrbitalAngle o ⟨0, by decide⟩ := by
  simp [v2GaugedAngle, v2Neg_zero, v2Neg_one]

theorem givensLeaf_v2Gauged_eq_raw (o : Fin 319) :
    givensLeaf 15 (fun q : Fin 58 ↦
        if h : q.val < 57 then (v2GaugedAngle o ⟨q.val, h⟩ : ℤ) else 0) =
      givensLeaf 15 (fun q : Fin 58 ↦
        if h : q.val < 57 then (rawOrbitalAngle o ⟨q.val, h⟩ : ℤ) else 0) := by
  let kV2 : Fin 58 → ℤ := fun q ↦ if h : q.val < 57 then (v2GaugedAngle o ⟨q.val, h⟩ : ℤ) else 0
  let kRaw : Fin 58 → ℤ := fun q ↦ if h : q.val < 57 then (rawOrbitalAngle o ⟨q.val, h⟩ : ℤ) else 0
  have hAngV2 : ∀ (q : Fin 58), q.val < 57 →
      2 * (2 * Real.pi * (kV2 q : ℝ) / 2 ^ 15) = gaugedThetaReal o q.val := by
    intro q hq; dsimp only [kV2, gaugedThetaReal]; simp only [hq, ↓reduceDIte]; push_cast; ring
  have hAngRaw : ∀ (q : Fin 58), q.val < 57 →
      2 * (2 * Real.pi * (kRaw q : ℝ) / 2 ^ 15) = rawThetaReal o q.val := by
    intro q hq; dsimp only [kRaw, rawThetaReal]; simp only [hq, ↓reduceDIte]; push_cast; ring
  have hLeafEq : ∀ (k : Fin 58 → ℤ) (θ : ℕ → ℝ),
      (∀ (q : Fin 58), q.val < 57 → 2 * (2 * Real.pi * (k q : ℝ) / 2 ^ 15) = θ q.val) →
      ∀ m : Fin 58, givensLeaf 15 k m = hypersphericalComp 57 θ m := by
    intro k θ hθ m
    have hmap : (Finset.univ.filter (· < m)).map Fin.valEmbedding = Finset.range m.val := by
      rw [Finset.filter_gt_eq_Iio, Fin.map_valEmbedding_Iio]; simp [Nat.Iio_eq_range]
    have hprod :
        ∏ q ∈ Finset.univ.filter (· < m), Real.sin (2 * (2 * Real.pi * (k q : ℝ) / 2 ^ 15)) =
          ∏ q ∈ Finset.range m.val, Real.sin (θ q) := by
      rw [← hmap, Finset.prod_map]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqm : q.val < m.val := (Finset.mem_filter.mp hq).2
      have hq57 : q.val < 57 := lt_of_lt_of_le hqm (by omega)
      simp only [Fin.valEmbedding_apply, hθ q hq57]
    dsimp only [givensLeaf, hypersphericalComp]
    by_cases hm : m.val < 57
    · have hne58 : m.val + 1 ≠ 58 := by omega
      simp only [hm, hne58, ↓reduceIte, hprod, hθ m hm]
    · have heq : m.val = 57 := by omega
      have h58 : m.val + 1 = 58 := by omega
      simp only [hm, h58, ↓reduceIte, hprod, mul_one]
      rw [heq]
  funext m
  rw [hLeafEq kV2 (gaugedThetaReal o) hAngV2 m, hLeafEq kRaw (rawThetaReal o) hAngRaw m]
  exact v2Gauged_hyperspherical_eq o m

def v2OrbitalTable (orbitalOf : Fin 145 → Bool → Fin 319)
    (g : Fin 145) (s : Bool) (q : Fin 58) : ℕ :=
  if h : q.val < 57 then v2GaugedAngle (orbitalOf g s) ⟨q.val, h⟩ else 0

def v2OrbitalMaskA (orbitalOf : Fin 145 → Bool → Fin 319) (q : Fin 58) (g : Fin 145) : Bool :=
  (v2OrbitalTable orbitalOf g false q / 4096) % 2 == 1
def v2OrbitalMaskB (orbitalOf : Fin 145 → Bool → Fin 319) (q : Fin 58) (g : Fin 145) : Bool :=
  (v2OrbitalTable orbitalOf g true q / 4096) % 2 == 1
def v2OrbitalMaskH0 (orbitalOf : Fin 145 → Bool → Fin 319) (q : Fin 58) (g : Fin 145) : Bool :=
  (v2OrbitalTable orbitalOf g false q / 8192) % 2 == 1
def v2OrbitalMaskH1 (orbitalOf : Fin 145 → Bool → Fin 319) (q : Fin 58) (g : Fin 145) : Bool :=
  (v2OrbitalTable orbitalOf g true q / 8192) % 2 == 1

theorem singleSpinReflection_v2Orbital_eq_raw (orbitalOf : Fin 145 → Bool → Fin 319)
    (g₀ : Fin 145) (b_sel : Bool) :
    UnsignedGivens.singleSpinReflectionUnitary 58 OneHotMux.h58_gt_1 15
        (fun q : Fin 58 ↦ (v2OrbitalTable orbitalOf g₀ b_sel q : ℤ)) =
      UnsignedGivens.singleSpinReflectionUnitary 58 OneHotMux.h58_gt_1 15
        (fun q : Fin 58 ↦ (p450Bal145OrbitalTable orbitalOf g₀ b_sel q : ℤ)) := by
  let o := orbitalOf g₀ b_sel
  have hkV2 : (fun q : Fin 58 ↦ (v2OrbitalTable orbitalOf g₀ b_sel q : ℤ)) =
      fun q : Fin 58 ↦ if h : q.val < 57 then (v2GaugedAngle o ⟨q.val, h⟩ : ℤ) else 0 := by
    funext q; dsimp only [v2OrbitalTable, o]; split_ifs <;> simp
  have hkRaw : (fun q : Fin 58 ↦ (p450Bal145OrbitalTable orbitalOf g₀ b_sel q : ℤ)) =
      fun q : Fin 58 ↦ if h : q.val < 57 then (rawOrbitalAngle o ⟨q.val, h⟩ : ℤ) else 0 := by
    funext q; dsimp only [o]
    by_cases hq : q.val < 57
    · simp only [hq, ↓reduceDIte]
      exact congrArg Nat.cast
        (p450Bal145OrbitalTable_eq_rawOrbitalAngle orbitalOf g₀ b_sel ⟨q.val, hq⟩)
    · simp only [hq, ↓reduceDIte]
      dsimp only [p450Bal145OrbitalTable, UnsignedGivens.p450Split160Lac2Table,
        UnsignedGivens.p450OneBodyLac2Table, UnsignedGivens.p450LeafLac2Table,
        UnsignedGivens.p450OneBodyEntry, UnsignedGivens.p450LeafEntry]
      split_ifs <;> simp
  apply Subtype.ext
  rw [UnsignedGivens.singleSpinReflectionUnitary_val,
    UnsignedGivens.singleSpinReflectionUnitary_val,
    hkV2, hkRaw, givensLeaf_v2Gauged_eq_raw o]

theorem count_p450V2CascadeCtrl22Dyn_t_58 {Var : Type} {n k_ctrl d m : ℕ} (v : Var)
    (hd : d ≤ 10) (orbitalOf : Fin 145 → Bool → Fin 319) (rSpin : QRegister 58 n)
    (rCtrlTail : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrlTail) (actIdx : Fin k_ctrl)
    (selHot' : QRegister 144 k_ctrl) (subIdx : Fin k_ctrl) (wHot0 : Wire n) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 22 - d ≤ m)
    (hac : (rSpin.concat rCtrlTail hsc).DisjointWires rCat)
    (hWork0 : rWork.DisjointWires (QRegister.singleton wHot0))
    (hdisjPlus : ((rSpin.concat rCtrlTail hsc).concat rCat hac).DisjointWires
      (rWork.concat (QRegister.singleton wHot0) hWork0)) :
    (v2GenCascadeCtrl22Dyn v hd OneHotMux.h58_gt_1 isQuarterPlane (v2OrbitalTable orbitalOf)
      (v2OrbitalMaskA orbitalOf) (v2OrbitalMaskB orbitalOf) (v2OrbitalMaskH0 orbitalOf)
      (v2OrbitalMaskH1 orbitalOf) rSpin rCtrlTail hsc actIdx selHot' subIdx wHot0 rCat rWork hm
      hac hWork0 hdisjPlus).count .T = 10874 + 448 * d + 4 * (d - 1) := by
  rw [count_v2GenCascadeCtrl22Dyn_t, show 58 - 2 = 56 by decide, sum_quarter_plane_costs d]
  ring

theorem v2OrbitalCascadeBranch_eq_bal145_ctrl10ToTail146Idx
    (orbitalOf : Fin 145 → Bool → Fin 319) (c10 : Fin (2 ^ 10)) :
    v2GenCascadeUnitary OneHotMux.h58_gt_1 isQuarterPlane (v2OrbitalTable orbitalOf)
        (v2OrbitalMaskA orbitalOf) (v2OrbitalMaskB orbitalOf) (v2OrbitalMaskH0 orbitalOf)
        (v2OrbitalMaskH1 orbitalOf) actIdx146 selHot144 subIdx146 (ctrl10ToTail146Idx c10) =
      phase2Bal145RawBranch orbitalOf c10 := by
  let c := ctrl10ToTail146Idx c10
  let j₀ := OneHotMux.oneHotDecodeIdx 8 145 h145Ge1
    (fun i ↦ basisBits 10 c10 (Lac2Fused184Select.selPair10 i))
  have hbits : basisBits (1 + (1 + 144)) c = ctrl10ToTail146Bits c10 :=
    UnsignedGivens.basisBits_symm_eq (ctrl10ToTail146Bits c10)
  have hact : basisBits (1 + (1 + 144)) c actIdx146 =
      basisBits 10 c10 Lac2Fused184Select.actIdx10 := by
    rw [hbits]; dsimp only [ctrl10ToTail146Bits, actIdx146]; rw [Fin.addCases_left]
  have hsub : basisBits (1 + (1 + 144)) c subIdx146 =
      basisBits 10 c10 Lac2Fused184Select.subIdx10 := by
    rw [hbits]; dsimp only [ctrl10ToTail146Bits, subIdx146]
    rw [Fin.addCases_right, Fin.addCases_left]
  have hhot : UnsignedGivens.ctrlHotBits selHot144 c =
      fun g : Fin 144 ↦ if g.succ = j₀ then (1 : ZMod 2) else 0 := by
    funext g; change basisBits (1 + (1 + 144)) c (Fin.natAdd 1 (Fin.natAdd 1 g)) = _
    rw [hbits]; dsimp only [ctrl10ToTail146Bits]
    rw [Fin.addCases_right, Fin.addCases_right]
  have hExtOh : UnsignedGivens.IsOneHotBits j₀
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot144 c)) := by
    rw [hhot]
    cases j₀ using Fin.cases with
    | zero =>
        exact isOneHotBits_extendHot0_of_zero fun g ↦
          ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero g))
    | succ g₀ =>
        exact isOneHotBits_extendHot0_of_succ
          ⟨by simp, fun g hne ↦
            ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hne (Fin.succ_inj.mp h)))⟩
  have hlt14 : ∀ (p : ℕ) (hp : p + 1 < 58),
      v2OrbitalTable orbitalOf j₀ (decide (basisBits (1 + (1 + 144)) c subIdx146 = 1))
        ⟨p, by omega⟩ < 16384 := by
    intro p hp; dsimp only [v2OrbitalTable]; simp only [show p < 57 by omega, ↓reduceDIte]
    exact v2GaugedAngle_lt_16384 _ _
  have hmid0 : ∀ (p : ℕ) (hp : p + 1 < 58), 1 ≤ p → isQuarterPlane p = true →
      (v2OrbitalTable orbitalOf j₀ (decide (basisBits (1 + (1 + 144)) c subIdx146 = 1))
        ⟨p, by omega⟩ / 2048) % 2 = 0 := by
    intro p hp h1 hq; dsimp only [v2OrbitalTable]; simp only [show p < 57 by omega, ↓reduceDIte]
    exact v2GaugedAngle_bitMid_zero _ ⟨p, by omega⟩ h1 hq
  dsimp only [phase2Bal145RawBranch]
  rcases UnsignedGivens.zmod2_eq_zero_or_one
      (basisBits 10 c10 Lac2Fused184Select.actIdx10) with ha0 | ha1
  · rw [OneHotMux.oneHotActiveLac2BranchUnitary_eq_one_of_act_zero OneHotMux.h58_gt_1 h145Ge1
      (p450Bal145OrbitalTable orbitalOf) Lac2Fused184Select.actIdx10
      Lac2Fused184Select.selPair10 Lac2Fused184Select.subIdx10 ha0]
    exact v2GenCascadeUnitary_eq_one_of_act_zero OneHotMux.h58_gt_1 isQuarterPlane
      (v2OrbitalTable orbitalOf) (v2OrbitalMaskA orbitalOf) (v2OrbitalMaskB orbitalOf)
      (v2OrbitalMaskH0 orbitalOf) (v2OrbitalMaskH1 orbitalOf) actIdx146 selHot144 subIdx146
      (hact.trans ha0) hExtOh hlt14 hmid0 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [OneHotMux.oneHotActiveLac2BranchUnitary_eq_singleSpinReflection_of_act_one
      OneHotMux.h58_gt_1 h145Ge1 (p450Bal145OrbitalTable orbitalOf) Lac2Fused184Select.actIdx10
      Lac2Fused184Select.selPair10 Lac2Fused184Select.subIdx10 ha1
      (p450Bal145OrbitalTable_bounds orbitalOf)]
    let b_sel := decide (basisBits (1 + (1 + 144)) c subIdx146 = 1)
    have hb := p450Bal145OrbitalTable_bounds orbitalOf j₀ b_sel
    have hv0_eq : v2OrbitalTable orbitalOf j₀ b_sel ⟨0, by decide⟩ =
        p450Bal145OrbitalTable orbitalOf j₀ b_sel ⟨0, by decide⟩ := by
      dsimp only [v2OrbitalTable]; simp only [show (0 : ℕ) < 57 by decide, ↓reduceDIte]
      rw [v2GaugedAngle_zero_eq_raw,
        ← p450Bal145OrbitalTable_eq_rawOrbitalAngle orbitalOf j₀ b_sel ⟨0, by decide⟩]
    have hres := v2GenCascadeUnitary_eq_singleSpinReflection OneHotMux.h58_gt_1 isQuarterPlane
      (v2OrbitalTable orbitalOf) (v2OrbitalMaskA orbitalOf) (v2OrbitalMaskB orbitalOf)
      (v2OrbitalMaskH0 orbitalOf) (v2OrbitalMaskH1 orbitalOf) actIdx146 selHot144 subIdx146
      (hact.trans ha1) hExtOh hlt14 hmid0 (by rw [hv0_eq]; exact hb.2.1)
      (by rw [hv0_eq]; exact hb.2.2) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    dsimp only at hres
    rw [hres, singleSpinReflection_v2Orbital_eq_raw orbitalOf j₀ b_sel]
    have hb_eq : b_sel = decide (basisBits 10 c10 Lac2Fused184Select.subIdx10 = 1) := by
      dsimp only [b_sel]; rw [hsub]
    rw [hb_eq]

attribute [irreducible] v2GenCascadeUnitary

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascadeSem
