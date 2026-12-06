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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96T

@[expose] public section

/-!
# Quarter-Phase Plane Kick and Cascade Helpers (`QuarterPhase96TCascade`)

Wires the `96 T` quarter-phase kick into `compactQuarter96PlanePosDyn` and
`compactQuarter96PlaneNegDyn` (`96 + 4 * d` `T`, `0 TOFF`, `0` extra qubits), together with
`RealizesCleanRef` correctness and per-plane `genericCascadeDyn` `T`-count lemmas.
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade

open Operator QProg Matrix
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CompactStepFast176Select
open CompactStepFast176Select.UnsignedGivens
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.PhaseB154Pi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.StepEncK
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96T
open scoped Matrix BigOperators Circuit.Notation

section WidenAndPlane

variable {Var : Type} {n B d G' : ℕ}

/-- Pure `Circuit n` reference for `compactQuarter96Lac2KickDyn`. -/
def compactQuarter96Lac2KickRef (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n)
    (rHot' : QRegister G' n) (rCat : QRegister B n) (rASh : QRegister (B - d) n)
    (rC : QRegister B n) (w_p : Wire n) (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    Circuit n :=
  (UnsignedGivens.inPlaceUVStep w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv).wrapCircuit
    (compactQuarter96RawKickRef hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd
      hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp hdk.hctrl_cat hdk.hv_cat
      hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C)

theorem compactQuarter96Lac2KickRef_phasedPerm (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    ∃ (φ : BitAssignment n → ℂ) (f : BitAssignment n → BitAssignment n),
      UnsignedGivens.PhasedPerm
        (compactQuarter96Lac2KickRef hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl sub w_v rHot'
          rCat rASh rC w_p hd hdk)
        φ f ∧ ∀ β (w : Wire n), w ∉ rCat.image → f β w = β w := by
  obtain ⟨_, _, hp_in, hfix_in⟩ :=
    compactQuarter96RawKickRef_phasedPerm hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp
      hdk.hctrl_cat hdk.hv_cat hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C
      hdk.hh_C
  have hc_not : w_ctrl ∉ rCat.image := fun h ↦
    let ⟨i, hi⟩ := QRegister.mem_image rCat _ |>.mp h; hdk.hctrl_cat i hi.symm
  have hs_not : sub ∉ rCat.image := fun h ↦
    let ⟨i, hi⟩ := QRegister.mem_image rCat _ |>.mp h; hdk.hsub_cat i hi.symm
  have hv_not : w_v ∉ rCat.image := fun h ↦
    let ⟨i, hi⟩ := QRegister.mem_image rCat _ |>.mp h; hdk.hv_cat i hi.symm
  have hwrap := UnsignedGivens.inPlaceUVStep_wrap_spec w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv hp_in
    (fun β ↦ hfix_in β w_ctrl hc_not) (fun β ↦ hfix_in β sub hs_not) (fun β ↦ hfix_in β w_v hv_not)
  refine ⟨_, _, hwrap.1, fun β w hw ↦ ?_⟩
  by_cases hwc : w = w_ctrl
  · subst w; exact hwrap.2.1 β
  · by_cases hwv : w = w_v
    · subst w; dsimp only
      rw [Function.update_self, hfix_in _ w_v hv_not, hfix_in _ w_ctrl hc_not, hfix_in _ sub hs_not]
      simp only [Function.update_self, Function.update_of_ne hdk.hcv.symm,
        Function.update_of_ne hdk.hcs.symm, Function.update_of_ne hdk.hsv,
        UnsignedGivens.zmod2_add_cancel_right]
    · dsimp only; rw [Function.update_of_ne hwv, Function.update_of_ne hwc, hfix_in _ w hw]
      simp only [Function.update_of_ne hwc, Function.update_of_ne hwv]

/-- `RealizesCleanRef rWork` measurement correctness (`0` extra wires)
for `compactQuarter96Lac2KickDyn`. -/
theorem realizesCleanRef_compactQuarter96Lac2KickDyn_widen [Fintype Var] [DecidableEq Var]
    {m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hdB : d < B) (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n) (rCat : QRegister B n)
    (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p)
    (rWork : QRegister m n) (hv_mem : w_v ∈ rWork.image) (hA_sub : rASh.image ⊆ rWork.image)
    (hC_sub : rC.image ⊆ rWork.image) (hcat_work : ∀ (i : Fin B) (j : Fin m), rCat i ≠ rWork j) :
    UnsignedGivens.RealizesCleanRef rWork
      (compactQuarter96Lac2KickRef hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl sub w_v rHot'
        rCat rASh rC w_p hd hdk)
      (compactQuarter96Lac2KickDyn v hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl sub w_v rHot'
        rCat rASh rC w_p hd hdk) := by
  let sUV := UnsignedGivens.inPlaceUVStep w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv
  let rRest := rASh.concat rC hd.disj_A_C
  obtain ⟨_, _, hp_in, hfix_in⟩ :=
    compactQuarter96RawKickRef_phasedPerm hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp
      hdk.hctrl_cat hdk.hv_cat hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C
      hdk.hh_C
  have hwrap_uv :=
    UnsignedGivens.inPlaceUVStep_wrap_spec w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv hp_in
    (fun β ↦ hfix_in β w_ctrl fun h ↦
      let ⟨i, hi⟩ := QRegister.mem_image rCat _ |>.mp h; hdk.hctrl_cat i hi.symm)
    (fun β ↦ hfix_in β sub fun h ↦
      let ⟨i, hi⟩ := QRegister.mem_image rCat _ |>.mp h; hdk.hsub_cat i hi.symm)
    (fun β ↦ hfix_in β w_v fun h ↦
      let ⟨i, hi⟩ := QRegister.mem_image rCat _ |>.mp h; hdk.hv_cat i hi.symm)
  obtain ⟨_, _, hp_all, hfix_all⟩ := compactQuarter96Lac2KickRef_phasedPerm hdB idxTop idxMid
    row mA mB mH0 mH1 w_ctrl sub w_v rHot' rCat rASh rC w_p hd hdk
  have hv_nr : w_v ∉ rRest.image := by
    rw [UnsignedGivens.image_concat_eq, Finset.mem_union, QRegister.mem_image, QRegister.mem_image]
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hdk.hv_A i hi.symm
    · exact hdk.hv_C i hi.symm
  have hc_nr : sUV.c₁ ∉ rRest.image := by
    change w_ctrl ∉ rRest.image
    rw [UnsignedGivens.image_concat_eq, Finset.mem_union, QRegister.mem_image, QRegister.mem_image]
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hdk.hctrl_A i hi.symm
    · exact hdk.hctrl_C i hi.symm
  have hs_nr : sUV.c₂ ∉ rRest.image := by
    change sub ∉ rRest.image
    rw [UnsignedGivens.image_concat_eq, Finset.mem_union, QRegister.mem_image, QRegister.mem_image]
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hdk.hsub_A i hi.symm
    · exact hdk.hsub_C i hi.symm
  have hd_anc : (QRegister.singleton sUV.anc).DisjointWires rRest := by
    rw [UnsignedGivens.disjointWires_iff_disjoint_image, QRegister.image_singleton,
      Finset.disjoint_singleton_left]; exact hv_nr
  have hmid_rest : Disjoint sUV.midPre.support rRest.image :=
    Finset.disjoint_left.mpr fun q hq ↦ by
    simp only [sUV, UnsignedGivens.inPlaceUVStep, Circuit.support_cnot, Finset.mem_insert,
      Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hv_nr
    · exact hc_nr
  let rTotal := (QRegister.singleton sUV.anc).concat rRest hd_anc
  have hsub_tot : rTotal.image ⊆ rWork.image := by
    rw [UnsignedGivens.image_concat_eq, QRegister.image_singleton, UnsignedGivens.image_concat_eq,
      Finset.union_subset_iff, Finset.singleton_subset_iff, Finset.union_subset_iff]
    exact ⟨hv_mem, hA_sub, hC_sub⟩
  have hcl_tot :=
    UnsignedGivens.cleanProjector_of_phasedPerm_fix rTotal _ hp_all fun β idx hidx ↦ by
    obtain ⟨j, hj⟩ := QRegister.mem_image rWork _ |>.mp
      (hsub_tot (QRegister.mem_image rTotal _ |>.mpr ⟨idx, rfl⟩))
    rw [hfix_all β (rTotal idx) (by rw [← hj, QRegister.mem_image]; rintro ⟨i, hi⟩
                                    exact hcat_work i j hi), hidx]
  have hcl_wrk := UnsignedGivens.cleanProjector_of_phasedPerm_fix rWork _ hp_all fun β j hj ↦ by
    rw [hfix_all β (rWork j) (by rw [QRegister.mem_image]; rintro ⟨i, hi⟩
                                 exact hcat_work i j hi), hj]
  exact (UnsignedGivens.RealizesCleanRef.wrapDynamic v sUV _ _ rRest hd_anc
    (by simp [sUV, UnsignedGivens.inPlaceUVStep]) (by simp [sUV, UnsignedGivens.inPlaceUVStep])
    hc_nr hs_nr hmid_rest hwrap_uv.2.2.2.2.2
    (realizesCleanRef_compactQuarter96RawKickDyn v hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl w_v
      rHot' rCat rASh rC w_p hd hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp
      hdk.hctrl_cat hdk.hv_cat hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C
      hdk.hh_C)
    hcl_tot).widenImage hsub_tot hcl_wrk

/-- Quarter-phase Givens plane kick (`96 + 4 * d` `T`, `0 TOFF`, `0` extra qubits). -/
def compactQuarter96PlaneKickDyn {N k_ctrl m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  let hdPair := compactPlaneKickDisj hd p hp rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj
  let rPair := rSpin.compose (GivensOps.pairAdj N p hp)
  compactQuarter96Lac2KickDyn v (by omega : d < 11) 12 11 row mA mB mH0 mH1
    (rPair 1) (rCtrl subIdx) (rWork ⟨22 - d, by omega⟩) (rCtrl.compose selHot') rCat
    (rWork.slice 0 (11 - d) (by omega)) (rWork.slice (11 - d) 11 (by omega)) (rPair 0)
    hdPair.1 hdPair.2

/-- Forward quarter-phase Givens plane (`96 + 4 * d` `T`, `0 TOFF`). -/
def compactQuarter96PlanePosDyn {N k_ctrl m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  UnsignedGivens.framedPlanePosDyn p hp rSpin
    (compactQuarter96PlaneKickDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
      rCat rWork hm hac hdisj)

/-- Backward quarter-phase Givens plane (`96 + 4 * d` `T`, `0 TOFF`). -/
def compactQuarter96PlaneNegDyn {N k_ctrl m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  UnsignedGivens.framedPlaneNegDyn p hp rSpin
    (compactQuarter96PlaneKickDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
      rCat rWork hm hac hdisj)

@[simp] theorem count_compactQuarter96PlanePosDyn_toff {N k_ctrl m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactQuarter96PlanePosDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
      rCat rWork hm hac hdisj).count .TOFF = 0 := by
  simp [compactQuarter96PlanePosDyn, compactQuarter96PlaneKickDyn,
    UnsignedGivens.framedPlanePosDyn, DynamicCircuit.count]

@[simp] theorem count_compactQuarter96PlanePosDyn_t {N k_ctrl m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactQuarter96PlanePosDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
      rCat rWork hm hac hdisj).count .T = 96 + 4 * d := by
  simp [compactQuarter96PlanePosDyn, compactQuarter96PlaneKickDyn,
    UnsignedGivens.framedPlanePosDyn, DynamicCircuit.count]

@[simp] theorem count_compactQuarter96PlaneNegDyn_t {N k_ctrl m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactQuarter96PlaneNegDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
      rCat rWork hm hac hdisj).count .T = 96 + 4 * d := by
  simp [compactQuarter96PlaneNegDyn, compactQuarter96PlaneKickDyn,
    UnsignedGivens.framedPlaneNegDyn, DynamicCircuit.count]

end WidenAndPlane

/-- Per-plane `T` count for `UnsignedGivens.genericCascadeDyn`. -/
theorem count_genericCascadeDyn_t_perPlane {Var : Type} {n N : ℕ} (hN : 1 < N)
    (planePos planeNeg : (p : ℕ) → p + 1 < N → DynamicCircuit Var n)
    (apex : DynamicCircuit Var n) (tPlane : ℕ → ℕ) (tApex : ℕ)
    (hpos : ∀ p hp, (planePos p hp).count .T = tPlane p)
    (hneg : ∀ p hp, (planeNeg p hp).count .T = tPlane p)
    (hapex : apex.count .T = tApex) :
    (UnsignedGivens.genericCascadeDyn hN planePos planeNeg apex).count .T =
      2 * (∑ p ∈ Finset.range (N - 2), tPlane (p + 1)) + tApex := by
  have htpos : ∀ t (ht : t + 1 < N),
      (UnsignedGivens.genericTailPosDyn planePos t ht).count .T =
        ∑ p ∈ Finset.range t, tPlane (p + 1) := by
    intro t; induction t with
    | zero => intro _; simp [UnsignedGivens.genericTailPosDyn]
    | succ t ih =>
        intro ht
        simp only [UnsignedGivens.genericTailPosDyn, DynamicCircuit.count, hpos, ih (by omega),
          Finset.sum_range_succ]
        ring
  have htneg : ∀ t (ht : t + 1 < N),
      (UnsignedGivens.genericTailNegDyn planeNeg t ht).count .T =
        ∑ p ∈ Finset.range t, tPlane (p + 1) := by
    intro t; induction t with
    | zero => intro _; simp [UnsignedGivens.genericTailNegDyn]
    | succ t ih =>
        intro ht
        simp only [UnsignedGivens.genericTailNegDyn, DynamicCircuit.count, hneg, ih (by omega),
          Finset.sum_range_succ]
  simp only [UnsignedGivens.genericCascadeDyn, DynamicCircuit.count, htpos, htneg, hapex]
  ring

/-- Predicate identifying the `54` regular quarter-phase planes (`p ∈ {1..55} \ {50}`). -/
def isQuarterPlane (p : ℕ) : Bool := p != 50 && p != 56

theorem sum_quarter_plane_costs (d : ℕ) :
    (∑ p ∈ Finset.range 56, if isQuarterPlane (p + 1) then 96 + 4 * d else 102 + 4 * d) =
      5388 + 224 * d := by
  have h54 : (∑ p ∈ Finset.range 56, if isQuarterPlane (p + 1) then 96 else 102) = 5388 := by
    decide
  have hlin : (∑ p ∈ Finset.range 56, if isQuarterPlane (p + 1) then 96 + 4 * d else 102 + 4 * d) =
      (∑ p ∈ Finset.range 56, if isQuarterPlane (p + 1) then 96 else 102) +
      (∑ _p ∈ Finset.range 56, 4 * d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> rfl
  rw [hlin, h54, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
