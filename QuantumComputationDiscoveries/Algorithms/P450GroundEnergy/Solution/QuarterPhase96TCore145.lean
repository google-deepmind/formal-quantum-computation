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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascadeSem
public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.CompactCore145Spec

@[expose] public section

/-!
# Drop-in `Core145Bundle` with `-648 T/core` (`QuarterPhase96TCore145`)

Packages the `58`-mode sign-gauged quarter-phase Givens cascade into a drop-in
`Core145Bundle (159 - d) (compactCoreTCount d - 648) actFlipMask orbitalOf negMask`
for all `0 ≤ d ≤ 10`, with `0 TOFF`, `0` extra qubits, and exact `simCore`.
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCore145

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
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BellRouter57
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BellRouter57Pure
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BellPersistCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CompactCore145Bundle
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.StepEncK
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.StepDecK
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascadeSem
open scoped Matrix BigOperators Circuit.Notation

/-- Canonical `mCanCore d`-wire quarter-phase cascade for `orbitalOf`. -/
def v2CascadeCanDyn (d : ℕ) (hd : d ≤ 10) (orbitalOf : Fin 145 → Bool → Fin 319) :
    DynamicCircuit Unit (mCanCore d) :=
  let L := extCanLayout d hd; let hlt := extCanLayout_lt d hd
  v2GenCascadeCtrl22Dyn () hd OneHotMux.h58_gt_1 isQuarterPlane
    (v2OrbitalTable orbitalOf) (v2OrbitalMaskA orbitalOf) (v2OrbitalMaskB orbitalOf)
    (v2OrbitalMaskH0 orbitalOf) (v2OrbitalMaskH1 orbitalOf)
    (projReg L.rSpin hlt.1) (projReg L.rCtrlTail146 hlt.2.1) (extCan_hsc d hd)
    actIdx146 selHot144 subIdx146 ⟨(L.wHot0).val, hlt.2.2.2.1⟩ (projReg L.rCat11 hlt.2.2.1)
    (projReg (L.rGivens22.slice 0 (22 - d) (by omega)) hlt.2.2.2.2) le_rfl
    (extCan_hac d hd) (extCan_hWork0 d hd) (extCan_hdisjPlus d hd)

/-- Canonical `mCanCore d`-wire Stage-2 core (`compactCoreTCount d - 648` `T`, `0 TOFF`). -/
def v2CanCoreUnitDyn (d : ℕ) (hd : d ≤ 10) (actFlipMask : Fin 145 → Bool)
    (orbitalOf : Fin 145 → Bool → Fin 319) (negMask : Fin 145 → Bool) :
    DynamicCircuit Unit (mCanCore d) :=
  .seq (trimDyn (mCanCore d) d (dEnc145Dyn () (extCanLayout d hd)))
    (.seq (.circuit (trimCircuit (mCanCore d) d (compactExtPreCircuit d hd actFlipMask negMask)))
      (.seq (v2CascadeCanDyn d hd orbitalOf)
        (.seq (.circuit (trimCircuit (mCanCore d) d (compactExtPostCircuit d hd actFlipMask)))
          (trimDyn (mCanCore d) d (dDec145Dyn () (extCanLayout d hd))))))

/-- Extended `(mCanCore d + d)`-wire Stage-2 core. -/
def v2ExtCoreDyn (d : ℕ) (hd : d ≤ 10) (actFlipMask : Fin 145 → Bool)
    (orbitalOf : Fin 145 → Bool → Fin 319) (negMask : Fin 145 → Bool) :
    DynamicCircuit Unit (mCanCore d + d) :=
  let L := extCanLayout d hd
  .seq (dEnc145Dyn () L)
    (.seq (.circuit (compactExtPreCircuit d hd actFlipMask negMask))
      (.seq ((v2CascadeCanDyn d hd orbitalOf).onRegister (trimLeftReg (mCanCore d) d))
        (.seq (.circuit (compactExtPostCircuit d hd actFlipMask)) (dDec145Dyn () L))))

theorem onRegister_trimLeftReg_v2CanCoreUnitDyn (d : ℕ) (hd : d ≤ 10)
    (actFlipMask : Fin 145 → Bool) (orbitalOf : Fin 145 → Bool → Fin 319)
    (negMask : Fin 145 → Bool) :
    (v2CanCoreUnitDyn d hd actFlipMask orbitalOf negMask).onRegister
        (trimLeftReg (mCanCore d) d) =
      v2ExtCoreDyn d hd actFlipMask orbitalOf negMask := by
  obtain ⟨h1, h2, h3, h4⟩ := inLeft_compactExtGlue d hd actFlipMask negMask
  simp only [v2CanCoreUnitDyn, v2ExtCoreDyn, DynamicCircuit.onRegister_seq,
    DynamicCircuit.onRegister_circuit, onRegister_trimLeftReg_trimDyn _ _ _ h1,
    onRegister_trimLeftReg_trimCircuit _ _ _ h2, onRegister_trimLeftReg_trimCircuit _ _ _ h3,
    onRegister_trimLeftReg_trimDyn _ _ _ h4]

@[simp] theorem count_v2CanCoreUnitDyn_toff (d : ℕ) (hd : d ≤ 10)
    (actFlipMask : Fin 145 → Bool) (orbitalOf : Fin 145 → Bool → Fin 319)
    (negMask : Fin 145 → Bool) :
    (v2CanCoreUnitDyn d hd actFlipMask orbitalOf negMask).count .TOFF = 0 := by
  rw [← DynamicCircuit.count_onRegister .TOFF (trimLeftReg (mCanCore d) d),
    onRegister_trimLeftReg_v2CanCoreUnitDyn]
  unfold v2ExtCoreDyn compactExtPreCircuit compactExtPostCircuit v2CascadeCanDyn
  simp [DynamicCircuit.count]

@[simp] theorem count_v2CanCoreUnitDyn_t (d : ℕ) (hd : d ≤ 10)
    (actFlipMask : Fin 145 → Bool) (orbitalOf : Fin 145 → Bool → Fin 319)
    (negMask : Fin 145 → Bool) :
    (v2CanCoreUnitDyn d hd actFlipMask orbitalOf negMask).count .T =
      compactCoreTCount d - 648 := by
  rw [← DynamicCircuit.count_onRegister .T (trimLeftReg (mCanCore d) d),
    onRegister_trimLeftReg_v2CanCoreUnitDyn]
  unfold v2ExtCoreDyn compactExtPreCircuit compactExtPostCircuit v2CascadeCanDyn compactCoreTCount
  dsimp only [DynamicCircuit.count]
  simp only [DynamicCircuit.count_onRegister, Circuit.count_seq, count_dEnc145Dyn_t,
    count_dDec145Dyn_t, count_flipAct145Circuit_t, count_zMaskAct145Circuit_t,
    Lac2Fused184Select.count_fanoutActIdxCircuit_t, count_p450V2CascadeCtrl22Dyn_t_58]
  have hX : (Circuit.X (extCanLayout d hd).wOne).count .T = 0 := rfl
  rw [hX]; omega

attribute [irreducible] v2CanCoreUnitDyn

theorem diagProjSimulates_v2ExtCoreDyn (d : ℕ) (hd : d ≤ 10)
    (actFlipMask : Fin 145 → Bool) (orbitalOf : Fin 145 → Bool → Fin 319)
    (negMask : Fin 145 → Bool) :
    let L := extCanLayout d hd
    let rSC := L.rSpin.concat L.rCat11 (OneHotMux.disj_sys_cat_of L.hsc L.hac)
    ∃ wPhased : Fin (2 ^ 10) → Unitary (2 ^ (58 + 11)),
      DiagProjSimulates (ketPredProj (sValid145 L))
        ((rSC.concat L.rCtrl10 (OneHotMux.disj_sysCat_ctrl_of L.hsc L.hac)).embedUnitary
          (UnsignedGivens.muxCtrlUnitary wPhased))
        (v2ExtCoreDyn d hd actFlipMask orbitalOf negMask) ∧
      ∀ (c10 : Fin (2 ^ 10)) (ψ : Fin (2 ^ 58) → ℂ),
        (wPhased c10).1 *ᵥ prodState ψ (phaseGradientLowFactor 11 3) =
          prodState
            ((phase2Bal145PhasedBranch actFlipMask orbitalOf negMask c10).1 *ᵥ ψ)
            (phaseGradientLowFactor 11 3) := by
  intro L rSC
  have : NeZero (2 ^ (mCanCore d)) := ⟨(Nat.two_pow_pos _).ne'⟩
  have : NeZero (2 ^ (mCanCore d + d)) := ⟨(Nat.two_pow_pos _).ne'⟩
  let hlt := extCanLayout_lt d hd
  let rSpinC := projReg L.rSpin hlt.1; let rTailC := projReg L.rCtrlTail146 hlt.2.1
  let rCatC := projReg L.rCat11 hlt.2.2.1
  let wHot0C : Wire (mCanCore d) := ⟨(L.wHot0).val, hlt.2.2.2.1⟩
  let rWorkC := projReg (L.rGivens22.slice 0 (22 - d) (by omega)) hlt.2.2.2.2
  let hscC := extCan_hsc d hd; let hacC := extCan_hac d hd
  let hWork0C := extCan_hWork0 d hd; let hdisjPlusC := extCan_hdisjPlus d hd
  obtain ⟨wAff, hSimCan, hcatAff⟩ := diagProjSimulates_v2GenCascadeCtrl22Dyn () hd
    OneHotMux.h58_gt_1 isQuarterPlane (v2OrbitalTable orbitalOf)
    (v2OrbitalMaskA orbitalOf) (v2OrbitalMaskB orbitalOf)
    (v2OrbitalMaskH0 orbitalOf) (v2OrbitalMaskH1 orbitalOf)
    rSpinC rTailC hscC actIdx146 selHot144 subIdx146 wHot0C rCatC rWorkC le_rfl hacC hWork0C
    hdisjPlusC
  change DiagProjSimulates _ _ (v2CascadeCanDyn d hd orbitalOf) at hSimCan
  let rCan := rSpinC.concat rCatC (OneHotMux.disj_sys_cat_of hscC hacC)
  let rActCan := rCan.concat rTailC (OneHotMux.disj_sysCat_ctrl_of hscC hacC)
  let sCan (γ : BitAssignment (mCanCore d)) : Prop :=
    (∃ g₀ : Fin (144 + 1), UnsignedGivens.IsOneHotBits g₀
      (Fin.cases (γ wHot0C) (fun g ↦ γ ((rTailC.compose selHot144) g)))) ∧
      ∀ j : Fin (22 - d), γ (rWorkC j) = 0
  have hSimPush := diagProjSimulates_onRegister (trimLeftReg (mCanCore d) d) sCan
    (rActCan.embedUnitary (UnsignedGivens.muxCtrlUnitary wAff))
      (v2CascadeCanDyn d hd orbitalOf) hSimCan
  let uAff : Unitary (2 ^ (mCanCore d + d)) :=
    (rSC.concat L.rCtrlTail146
      (OneHotMux.disj_sysCat_ctrl_of L.hSpinTail146 L.hSpinTail146Cat)).embedUnitary
      (UnsignedGivens.muxCtrlUnitary wAff)
  have huAffEq : (trimLeftReg (mCanCore d) d).embedUnitary
      (rActCan.embedUnitary (UnsignedGivens.muxCtrlUnitary wAff)) = uAff := by
    rw [← QRegister.embedUnitary_compose]; congr 1; refine CoherentAlias.qreg_ext fun idx ↦ ?_
    refine Fin.addCases (fun sc ↦ ?_) (fun j ↦ ?_) idx
    · rw [QRegister.compose_apply]; dsimp only [rActCan, rCan, rSC]
      rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
      refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) sc
      · rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
      · rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
    · rw [QRegister.compose_apply]; dsimp only [rActCan]
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
  rw [huAffEq] at hSimPush
  let wPhased : Fin (2 ^ 10) → Unitary (2 ^ (58 + 11)) := fun c10 ↦
    let cF := flipActCtrl10_145 actFlipMask c10
    (if ctrl10RawPhase145 negMask cF then negOneUnitary (58 + 11) else 1) *
      wAff (ctrl10ToTail146Idx cF)
  let uPhased : Unitary (2 ^ (mCanCore d + d)) :=
    (rSC.concat L.rCtrl10 (OneHotMux.disj_sysCat_ctrl_of L.hsc L.hac)).embedUnitary
      (UnsignedGivens.muxCtrlUnitary wPhased)
  have hcFanEq : Lac2Fused184Select.fanoutActIdxCircuit 8 145 L.wOne L.rSelPair8 L.rOneHot145
      (fun g ↦ oh145_ne_rest L g 0) (fun i g ↦ oh145_ne_pair L g i) = cFan145 L := by
    unfold cFan145; rfl
  obtain ⟨cFanU, hcFanU⟩ : ∃ cFanU, (cFan145 L).eval = cFanU := ⟨_, rfl⟩
  obtain ⟨hnotC, hnotI, _, _⟩ := rSC145_not_mem L
  have hsWr (β : BitAssignment (mCanCore d + d)) (l : Fin (2 ^ (58 + 11))) :
      sValid145 L (UnsignedGivens.writeReg β rSC (basisBits (58 + 11) l)) ↔ sValid145 L β := by
    have hpLoc : UnsignedGivens.localIdx L.rSelPair8 (UnsignedGivens.writeReg β rSC (basisBits (58 +
      11) l)) =
        UnsignedGivens.localIdx L.rSelPair8 β :=
      localIdx_congr L.rSelPair8 fun i ↦ UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _
        (hnotC (Lac2Fused184Select.selPair10 i))
    have hi (idx : Fin 159) : UnsignedGivens.writeReg β rSC (basisBits (58 +
      11) l) (L.rInner159 idx) =
        β (L.rInner159 idx) := UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ (hnotI idx)
    dsimp only [sValid145]; simp only [hpLoc, hi]
  have hCommTgt : uPhased.1 * ketPredProj (sValid145 L) = ketPredProj (sValid145 L) * uPhased.1 :=
    embed_muxCtrl_comm_ketPredProj rSC L.rCtrl10 (OneHotMux.disj_sysCat_ctrl_of L.hsc L.hac) wPhased
      (sValid145 L) hsWr
  refine ⟨wPhased, SubspaceStepU.toDiagProjSimulates ⟨sValid145 L, rfl⟩ hCommTgt ?_,
    fun c10 ψ ↦ ?_⟩
  · let R_enc := ketMapOp (sValid145 L) (fun β ↦ XMeasCircuit.ket (encAssign145 L β))
    let βFOf (β : BitAssignment (mCanCore d + d)) := flipAct145Assign actFlipMask L β
    let β₂Of (β : BitAssignment (mCanCore d + d)) :=
      Lac2Fused184Select.fanoutActIdxAssign 8 145 L.wOne L.rSelPair8 L.rOneHot145
        (Function.update (encAssign145 L (βFOf β)) L.wOne 1)
    let phOf (β : BitAssignment (mCanCore d + d)) : ℂ :=
      if ctrl10RawPhase145 negMask (UnsignedGivens.localIdx L.rCtrl10 (βFOf β)) then -1 else 1
    let R_mid1 := ketMapOp (sValid145 L) (fun β ↦ phOf β • XMeasCircuit.ket (β₂Of β))
    have hMid1 : (compactExtPreCircuit d hd actFlipMask negMask).eval.1 * R_enc = R_mid1 := by
      unfold compactExtPreCircuit; dsimp only; rw [hcFanEq, mul_ketMapOp]
      refine ketMapOp_congr fun β hS ↦ ?_
      have hSF : sValid145 L (βFOf β) := (sValid145_flipAct145Assign actFlipMask L β).mpr hS
      have ho0 : encAssign145 L (βFOf β) L.wOne = 0 := by
        dsimp only [encAssign145]; rw [Function.update_of_ne (oh145_ne_rest L _ 0).symm]
        exact rest14_zero_of_sValid hSF 0
      have hx1 :
        (Circuit.X L.wOne).eval.1.mulVec (XMeasCircuit.ket (encAssign145 L (βFOf β))) =
          OneHotSimulates.ket (Function.update (encAssign145 L (βFOf β)) L.wOne 1) := by
        simpa only [ho0,
          zero_add] using UnsignedGivens.evolve_X_ket L.wOne (encAssign145 L (βFOf β))
      have hf1 : cFanU.1.mulVec
          (OneHotSimulates.ket (Function.update (encAssign145 L (βFOf β)) L.wOne 1)) =
          XMeasCircuit.ket (β₂Of β) := by rw [← hcFanU]; exact ket_cFan145 L _
      rw [StepEncK.eval_seq_mulVec, StepEncK.eval_seq_mulVec,
        StepEncK.eval_seq_mulVec, hcFanU, flipAct145Circuit_enc_ket actFlipMask L hS, hx1,
        zMask145_enc_ket negMask L hSF, Matrix.mulVec_smul, hf1]
    let sPush (β : BitAssignment (mCanCore d + d)) : Prop := sCan fun u ↦ β (trimLeftReg _ _ u)
    have hCascClean : ketPredProj sPush * R_mid1 = R_mid1 := by
      classical
      rw [mul_ketMapOp]; refine ketMapOp_congr fun β hS ↦ ?_
      have hSF : sValid145 L (βFOf β) := (sValid145_flipAct145Assign actFlipMask L β).mpr hS
      obtain ⟨⟨g₀, hoh⟩, hgiv0⟩ := fanout_enc_sCascValid145 L hSF
      have hs2 : sPush (β₂Of β) := by
        dsimp only [sPush, sCan]
        refine ⟨⟨g₀, Eq.mp (congrArg (UnsignedGivens.IsOneHotBits g₀) ?_) hoh⟩, fun j ↦ ?_⟩
        · funext k; cases k using Fin.cases with
          | zero => exact congrArg (β₂Of β) (Fin.ext rfl)
          | succ g => exact congrArg (β₂Of β) (Fin.ext rfl)
        · have hjw : trimLeftReg (mCanCore d) d (rWorkC j) =
              L.rGivens22 ⟨0 + j.val, by omega⟩ := Fin.ext rfl
          rw [hjw]; exact hgiv0 ⟨0 + j.val, by omega⟩
      have hket2 : XMeasCircuit.ket (β₂Of β) = OneHotSimulates.ket (β₂Of β) := rfl
      rw [Matrix.mulVec_smul, hket2, ketPredProj_mulVec_ket, ite_posE hs2, ← hket2]
    have hFanSq : cFanU.1 * cFanU.1 = 1 := by rw [← hcFanU]; exact cFan145_eval_mul_self L
    have hMid3 : (compactExtPostCircuit d hd actFlipMask).eval.1 * (uAff.1 * R_mid1) =
        R_enc * uPhased.1 := by
      unfold compactExtPostCircuit; dsimp only; rw [hcFanEq]
      classical
      refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ketMapOp_mulVec_ket]
      by_cases hS : sValid145 L β
      · rw [ite_posE hS]
        have hSF : sValid145 L (βFOf β) := (sValid145_flipAct145Assign actFlipMask L β).mpr hS
        have hLocSC := (writeReg_fanout145_comm actFlipMask L β 0).1
        have hket2 : XMeasCircuit.ket (β₂Of β) = UnsignedGivens.ket (β₂Of β) := rfl
        have hket0 : XMeasCircuit.ket β = UnsignedGivens.ket β := rfl
        have hCtrlEq := localIdx_ctrl10_flipAct145Assign actFlipMask L β
        rw [Matrix.mulVec_smul, hket2, UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket,
          localIdx_tail146_fanout L hSF, hCtrlEq, QRegister.embedUnitary_val,
          UnsignedGivens.embedMatrix_mulVec_ket, hLocSC, Finset.smul_sum, Matrix.mulVec_sum]
        have hrhs : uPhased.1.mulVec (XMeasCircuit.ket β) =
            ∑ l : Fin (2 ^ (58 + 11)), phOf β •
              ((wAff (ctrl10ToTail146Idx (flipActCtrl10_145 actFlipMask
                (UnsignedGivens.localIdx L.rCtrl10 β)))).1 l (UnsignedGivens.localIdx rSC β) •
                UnsignedGivens.ket (UnsignedGivens.writeReg β rSC (basisBits (58 + 11) l))) := by
          rw [hket0, UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket]
          dsimp only [wPhased, phOf]; rw [hCtrlEq]
          by_cases hph : ctrl10RawPhase145 negMask
              (flipActCtrl10_145 actFlipMask (UnsignedGivens.localIdx L.rCtrl10 β)) = true
          · simp only [hph, ↓reduceIte, QRegister.embedUnitary_val, Submonoid.coe_mul,
              negOneUnitary_val, Matrix.smul_mul, Matrix.one_mul, rSC.embedMatrix_smul,
              Matrix.smul_mulVec, UnsignedGivens.embedMatrix_mulVec_ket, Finset.smul_sum]
          · simp only [hph, Bool.false_eq_true, ↓reduceIte, one_mul, one_smul,
              QRegister.embedUnitary_val, UnsignedGivens.embedMatrix_mulVec_ket]
        rw [hrhs, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
        congr 2
        let γL := UnsignedGivens.writeReg β rSC (basisBits (58 + 11) l)
        have hSγ : sValid145 L γL := (hsWr β l).mpr hS
        have hSFγ : sValid145 L (βFOf γL) := (sValid145_flipAct145Assign actFlipMask L γL).mpr hSγ
        have hfanBack : cFanU.1.mulVec (OneHotSimulates.ket (β₂Of γL)) =
            OneHotSimulates.ket (Function.update (encAssign145 L (βFOf γL)) L.wOne 1) := by
          have hf1 : cFanU.1.mulVec
              (OneHotSimulates.ket (Function.update (encAssign145 L (βFOf γL)) L.wOne 1)) =
              OneHotSimulates.ket (β₂Of γL) := by rw [← hcFanU]; exact ket_cFan145 L _
          rw [← hf1, Matrix.mulVec_mulVec, hFanSq, Matrix.one_mulVec]
        have ho0γ : encAssign145 L (βFOf γL) L.wOne = 0 := by
          dsimp only [encAssign145]; rw [Function.update_of_ne (oh145_ne_rest L _ 0).symm]
          exact rest14_zero_of_sValid hSFγ 0
        have hclr1 : Function.update (Function.update (encAssign145 L (βFOf γL)) L.wOne 1) L.wOne
            (Function.update (encAssign145 L (βFOf γL)) L.wOne 1 L.wOne + 1) =
            encAssign145 L (βFOf γL) := by
          rw [Function.update_self, Function.update_idem]
          exact Function.update_eq_self_iff.mpr ho0γ.symm
        have hxBack : (Circuit.X L.wOne).eval.1.mulVec
            (OneHotSimulates.ket (Function.update (encAssign145 L (βFOf γL)) L.wOne 1)) =
            XMeasCircuit.ket (encAssign145 L (βFOf γL)) := by
          simpa only [hclr1] using UnsignedGivens.evolve_X_ket L.wOne
            (Function.update (encAssign145 L (βFOf γL)) L.wOne 1)
        have hflBack : (flipAct145Circuit actFlipMask L).eval.1.mulVec
            (XMeasCircuit.ket (encAssign145 L (βFOf γL))) =
                XMeasCircuit.ket (encAssign145 L γL) := by
          rw [flipAct145Circuit_enc_ket actFlipMask L hSFγ]
          dsimp only [βFOf]; rw [flipAct145Assign_involutive]
        have hketEq : UnsignedGivens.ket (β₂Of γL) = OneHotSimulates.ket (β₂Of γL) := rfl
        have hketγ : UnsignedGivens.ket γL = XMeasCircuit.ket γL := rfl
        rw [(writeReg_fanout145_comm actFlipMask L β l).2, hketEq, hketγ, ketMapOp_mulVec_ket,
          ite_posE hSγ, StepEncK.eval_seq_mulVec, StepEncK.eval_seq_mulVec, hcFanU,
          hfanBack, hxBack, hflBack]
      · have hket0 : XMeasCircuit.ket β = UnsignedGivens.ket β := rfl
        rw [ite_negE hS, Matrix.mulVec_zero, Matrix.mulVec_zero, hket0,
          UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket, QRegister.embedUnitary_val,
          UnsignedGivens.embedMatrix_mulVec_ket, Matrix.mulVec_sum]
        symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hketL : UnsignedGivens.ket (UnsignedGivens.writeReg β rSC (basisBits (58 + 11) l)) =
            XMeasCircuit.ket (UnsignedGivens.writeReg β rSC (basisBits (58 + 11) l)) := rfl
        rw [Matrix.mulVec_smul, hketL, ketMapOp_mulVec_ket, ite_negE (mt (hsWr β l).mp hS),
          smul_zero]
    have hDecR := SubspaceStepU.congr rfl hCommTgt.symm
      (SubspaceStepU.mul_right uPhased.1 (dDec145Dyn_step () L))
    dsimp only [v2ExtCoreDyn]
    exact SubspaceStepU.seq (dEnc145Dyn_step () L)
      (SubspaceStepU.seq (SubspaceStepU.of_circuit (Var := Unit) _ hMid1)
        (SubspaceStepU.seq (SubspaceStepU.of_diagProjSimulates hSimPush hCascClean)
          (SubspaceStepU.seq (SubspaceStepU.of_circuit (Var := Unit) _ hMid3) hDecR)))
  · dsimp only [wPhased, phase2Bal145PhasedBranch, phase2Bal145RawPhasedBranch]
    let cF := flipActCtrl10_145 actFlipMask c10
    have hpg : phaseGradientLowFactor 11 3 = phaseGradientFineLow 11 3 := rfl
    by_cases hph : ctrl10RawPhase145 negMask cF = true
    · simp only [cF, hph, ↓reduceIte, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rw [hpg, hcatAff, v2OrbitalCascadeBranch_eq_bal145_ctrl10ToTail146Idx, negOneUnitary_val,
        Matrix.smul_mulVec, Matrix.one_mulVec, negOneUnitary_val, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext G; simp [prodState, CircuitModular.prodStateOf]
    · simp only [cF, hph, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [hpg, hcatAff, v2OrbitalCascadeBranch_eq_bal145_ctrl10ToTail146Idx]

attribute [irreducible] v2CascadeCanDyn v2ExtCoreDyn

/-- Relocated `(159 - d)`-inner-scratch Stage-2 core for an arbitrary `L : Core145Layout`. -/
def v2StepCoreUnitDyn (d : ℕ) (hd : d ≤ 10) (actFlipMask : Fin 145 → Bool)
    (orbitalOf : Fin 145 → Bool → Fin 319) (negMask : Fin 145 → Bool) {n : ℕ}
    (L : Core145Layout (159 - d) n) : DynamicCircuit Unit n :=
  (v2CanCoreUnitDyn d hd actFlipMask orbitalOf negMask).onRegister L.rFull

/-- Drop-in `Core145Bundle` with `compactCoreTCount d - 648` `T` gates (`0 ≤ d ≤ 10`,
`0 TOFF`, `0` extra qubits, exact `simCore`). -/
noncomputable def v2ParamCore145Bundle (d : ℕ) (hd : d ≤ 10)
    (actFlipMask : Fin 145 → Bool) (orbitalOf : Fin 145 → Bool → Fin 319)
    (negMask : Fin 145 → Bool) :
    Core145Bundle (159 - d) (compactCoreTCount d - 648) actFlipMask orbitalOf negMask where
  hk6 := by omega
  coreUnitDyn := v2StepCoreUnitDyn d hd actFlipMask orbitalOf negMask
  count_toff _ := by simp [v2StepCoreUnitDyn]
  count_t _ := by simp [v2StepCoreUnitDyn]
  simCore {n} L := by
    have : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
    have : NeZero (2 ^ (mCanCore d)) := ⟨(Nat.two_pow_pos _).ne'⟩
    have : NeZero (2 ^ (mCanCore d + d)) := ⟨(Nat.two_pow_pos _).ne'⟩
    let C := canCoreLayout d; let L_ext := extCanLayout d hd
    obtain ⟨wPhased, hSimExt, hBr⟩ :=
      diagProjSimulates_v2ExtCoreDyn d hd actFlipMask orbitalOf negMask
    rw [← onRegister_trimLeftReg_v2CanCoreUnitDyn] at hSimExt
    let rC_3 := C.rSpin.concat C.rCat11 (OneHotMux.disj_sys_cat_of C.hsc C.hac)
    let rActC := rC_3.concat C.rCtrl10 (OneHotMux.disj_sysCat_ctrl_of C.hsc C.hac)
    let uCan := rActC.embedUnitary (UnsignedGivens.muxCtrlUnitary wPhased)
    have huExtEq : (trimLeftReg (mCanCore d) d).embedUnitary uCan =
        ((L_ext.rSpin.concat L_ext.rCat11 (OneHotMux.disj_sys_cat_of L_ext.hsc L_ext.hac)).concat
          L_ext.rCtrl10 (OneHotMux.disj_sysCat_ctrl_of L_ext.hsc L_ext.hac)).embedUnitary
          (UnsignedGivens.muxCtrlUnitary wPhased) := by
      dsimp only [uCan]; rw [← QRegister.embedUnitary_compose]; congr 1
      refine CoherentAlias.qreg_ext fun idx ↦ Fin.addCases (fun sc ↦ ?_) (fun j ↦ ?_) idx
      · rw [QRegister.compose_apply]; dsimp only [rActC]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
        refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) sc
        · dsimp only [rC_3]; rw [QRegister.concat_apply_left, QRegister.concat_apply_left,
            L_ext.rSpin_eq, show L_ext.rFull _ = extWireMap d hd _ from rfl,
            extWireMap_val_of_lt d hd _ (by dsimp; omega)]
          simp [C, canCoreLayout, Core145Layout.rSpin]
        · dsimp only [rC_3]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
            L_ext.rCat11_eq, show L_ext.rFull _ = extWireMap d hd _ from rfl,
            extWireMap_val_of_lt d hd _ (by dsimp; omega)]
          simp [C, canCoreLayout, Core145Layout.rCat11]
      · rw [QRegister.compose_apply]; dsimp only [rActC]
        rw [QRegister.concat_apply_right, QRegister.concat_apply_right, L_ext.rCtrl10_eq,
          show L_ext.rFull _ = extWireMap d hd _ from rfl,
          extWireMap_val_of_lt d hd _ (by dsimp; omega)]
        simp [C, canCoreLayout, Core145Layout.rCtrl10]
    rw [← huExtEq] at hSimExt
    have hCommCan : uCan.1 * ketPredProj (sValidCore C) = ketPredProj (sValidCore C) * uCan.1 := by
      refine embed_muxCtrl_comm_ketPredProj rC_3 C.rCtrl10
        (OneHotMux.disj_sysCat_ctrl_of C.hsc C.hac) wPhased (sValidCore C) fun β l ↦ ?_
      have hnSC_C (u : Fin 10) : C.rCtrl10 u ∉ Set.range rC_3.wires :=
        fun ⟨sc, hsc⟩ ↦
          QRegister.disjoint_iff.mp (OneHotMux.disj_sysCat_ctrl_of C.hsc C.hac) sc u hsc
      have hnSC_I (idx : Fin (159 - d)) : C.rInner idx ∉ Set.range rC_3.wires := by
        rintro ⟨sc, hsc⟩; revert hsc; refine Fin.addCases (fun i hsc ↦ ?_) (fun k hsc ↦ ?_) sc
        · dsimp only [rC_3] at hsc; rw [QRegister.concat_apply_left] at hsc
          have hv := congrArg Fin.val hsc
          simp [C, canCoreLayout, mCanCore, Core145Layout.rSpin, Core145Layout.rInner] at hv; omega
        · dsimp only [rC_3] at hsc; rw [QRegister.concat_apply_right] at hsc
          have hv := congrArg Fin.val hsc
          simp [C, canCoreLayout, mCanCore, Core145Layout.rCat11, Core145Layout.rInner] at hv
          omega
      have hpLoc :
        UnsignedGivens.localIdx C.rSelPair8 (UnsignedGivens.writeReg β rC_3 (basisBits (58 +
        11) l)) =
          UnsignedGivens.localIdx C.rSelPair8 β :=
        localIdx_congr C.rSelPair8 fun i ↦ UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _
          (hnSC_C (Lac2Fused184Select.selPair10 i))
      have hi (idx : Fin (159 - d)) :
          UnsignedGivens.writeReg β rC_3 (basisBits (58 + 11) l) (C.rInner idx) =
            β (C.rInner idx) :=
        UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ (hnSC_I idx)
      dsimp only [sValidCore]; simp only [hpLoc, hi]
    have hSimCan : DiagProjSimulates (ketPredProj (sValidCore C)) uCan
        (v2CanCoreUnitDyn d hd actFlipMask orbitalOf negMask) := by
      refine diagProjSimulates_of_onRegister (trimLeftReg (mCanCore d) d) (sValidCore C)
        (sValid145 L_ext) uCan _ hSimExt hCommCan fun x ↦ ?_
      let g₀ := (trimLeftReg (mCanCore d) d).basisSplitEquiv.symm (x, 0)
      have hleft (w : Fin (mCanCore d)) :
          basisBits (mCanCore d + d) g₀ (trimLeftReg (mCanCore d) d w) =
            basisBits (mCanCore d) x w := by
        rw [← QRegister.basisBits_extractIndex, ← QRegister.basisSplitEquiv_apply_fst,
          Equiv.apply_symm_apply]
      have hright (w : Fin (mCanCore d + d)) (hw : mCanCore d ≤ w.val) :
          basisBits (mCanCore d + d) g₀ w = 0 := by
        have hnot : w ∉ Set.range (trimLeftReg (mCanCore d) d).wires := by
          rintro ⟨u, rfl⟩; exact Nat.not_le.mpr u.isLt hw
        have hsnd : ((trimLeftReg (mCanCore d) d).basisSplitEquiv g₀).2 = 0 := by simp [g₀]
        simpa only [QRegister.basisSplitEquiv_apply_snd, Pi.zero_apply] using
          congrFun hsnd ⟨w, hnot⟩
      have hpEq : UnsignedGivens.localIdx L_ext.rSelPair8 (basisBits (mCanCore d + d) g₀) =
          UnsignedGivens.localIdx C.rSelPair8 (basisBits (mCanCore d) x) :=
        congrArg (basisBits 8).symm (funext fun i ↦ by
          rw [L_ext.rSelPair8_eq]
          have hs : (Lac2Fused184Select.selPair10 i).val = 2 + i.val := by fin_cases i <;> rfl
          have hwEq : L_ext.rFull ⟨60 + i.val, by omega⟩ =
              trimLeftReg (mCanCore d) d (C.rSelPair8 i) := by
            ext; rw [show L_ext.rFull _ = extWireMap d hd _ from rfl,
              extWireMap_val_of_lt d hd _ (by dsimp; omega)]
            simp [C, canCoreLayout, Core145Layout.rSelPair8, Core145Layout.rCtrl10, hs]; omega
          rw [hwEq, hleft])
      dsimp only [sValid145, sValidCore]; rw [hpEq]; refine and_congr_right fun _ ↦ ⟨fun hI j ↦ ?_,
        fun hC idx ↦ ?_⟩
      · by_cases hj : j.val < 14 - d
        · have hwEq : L_ext.rInner159 ⟨j.val, by omega⟩ =
              trimLeftReg (mCanCore d) d (C.rInner j) := by
            rw [L_ext.rInner159_eq]; ext
            rw [show L_ext.rFull _ = extWireMap d hd _ from rfl,
              extWireMap_val_of_lt d hd _ (by dsimp; omega)]
            simp [C, canCoreLayout, Core145Layout.rInner]
          have h0 := hI ⟨j.val, by omega⟩; rwa [hwEq, hleft] at h0
        · have hwEq : L_ext.rInner159 ⟨j.val + d, by omega⟩ =
              trimLeftReg (mCanCore d) d (C.rInner j) := by
            rw [L_ext.rInner159_eq]; ext
            rw [show L_ext.rFull _ = extWireMap d hd _ from rfl,
              extWireMap_val_of_ge d hd _ (by dsimp; omega)]
            simp [C, canCoreLayout, Core145Layout.rInner]; omega
          have h0 := hI ⟨j.val + d, by omega⟩; rwa [hwEq, hleft] at h0
      · rw [L_ext.rInner159_eq]
        by_cases h1 : idx.val < 14 - d
        · have hwEq : L_ext.rFull ⟨79 + idx.val, by omega⟩ =
              trimLeftReg (mCanCore d) d (C.rInner ⟨idx.val, by omega⟩) := by
            ext; rw [show L_ext.rFull _ = extWireMap d hd _ from rfl,
              extWireMap_val_of_lt d hd _ (by dsimp; omega)]
            simp [C, canCoreLayout, Core145Layout.rInner]
          rw [hwEq, hleft]; exact hC _
        · by_cases h2 : idx.val < 14
          · apply hright
            rw [show L_ext.rFull _ = extWireMap d hd _ from rfl,
              extWireMap_val_of_mid d hd _ (by dsimp; omega) (by dsimp; omega)]; omega
          · have hwEq : L_ext.rFull ⟨79 + idx.val, by omega⟩ =
                trimLeftReg (mCanCore d) d (C.rInner ⟨idx.val - d, by omega⟩) := by
              ext; rw [show L_ext.rFull _ = extWireMap d hd _ from rfl,
                extWireMap_val_of_ge d hd _ (by dsimp; omega)]
              simp [C, canCoreLayout, Core145Layout.rInner]; omega
            rw [hwEq, hleft]; exact hC _
    have hPushL := diagProjSimulates_onRegister L.rFull (sValidCore C) uCan
      (v2CanCoreUnitDyn d hd actFlipMask orbitalOf negMask) hSimCan
    have hSEq : ketPredProj (fun β ↦ sValidCore C (fun i ↦ β (L.rFull i))) =
        ketPredProj (sValidCore L) := ketPredProj_congr fun β ↦ by
      have hp : UnsignedGivens.localIdx C.rSelPair8 (fun i ↦ β (L.rFull i)) =
          UnsignedGivens.localIdx L.rSelPair8 β := by
        dsimp [UnsignedGivens.localIdx, C, canCoreLayout, Core145Layout.rSelPair8,
          Core145Layout.rCtrl10]
      dsimp only [sValidCore]; rw [hp]; rfl
    have hUEq : L.rFull.embedUnitary uCan =
        (((L.rSpin.concat L.rCat11 (OneHotMux.disj_sys_cat_of L.hsc L.hac)).concat L.rCtrl10
          (OneHotMux.disj_sysCat_ctrl_of L.hsc L.hac)).embedUnitary
          (UnsignedGivens.muxCtrlUnitary wPhased)) := by
      dsimp only [uCan]; rw [← QRegister.embedUnitary_compose]; congr 1
      refine CoherentAlias.qreg_ext fun idx ↦ Fin.addCases (fun sc ↦ ?_) (fun j ↦ ?_) idx
      · rw [QRegister.compose_apply]; dsimp only [rActC]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
        refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) sc
        · dsimp only [rC_3]; rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
          simp [C, canCoreLayout, Core145Layout.rSpin]
        · dsimp only [rC_3]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
          simp [C, canCoreLayout, Core145Layout.rCat11]
      · rw [QRegister.compose_apply]; dsimp only [rActC]
        rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        simp [C, canCoreLayout, Core145Layout.rCtrl10]
    rw [hSEq, hUEq] at hPushL; exact ⟨wPhased, hPushL, hBr⟩

attribute [irreducible] v2StepCoreUnitDyn

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCore145
