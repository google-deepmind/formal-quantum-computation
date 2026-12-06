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
# Basis-Ket Semantics for the Quarter-Phase Kick (`QuarterPhase96TKet`)

Derives the clean basis-ket action of `compactQuarter96RawKickRef` from
`compactRawUnsignedPhaseKickRef_ket_of_zero` and proves exact phase equality with
`rawPhaseStepVal` whenever `bitMid = 0`.
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TKet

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

theorem omega8_ne_zero : UnsignedGivens.omega8 ≠ 0 := by
  dsimp [UnsignedGivens.omega8]; exact Complex.exp_ne_zero _

section Lo

variable {n B d : ℕ}

/-- Low-phase carry `c = (yc + a_lo) / 2^B`, matching `rawPhaseStepVal`. -/
def loCarry (B a_lo : ℕ) (wp : ZMod 2) (y : Fin (2 ^ B)) : ℕ :=
  ((if wp = 0 then y.val else 2 ^ B - 1 - y.val) + a_lo) / 2 ^ B

theorem kickLo_ket_of_zero (hdB : d < B)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p) {S_ctrl : Finset (Wire n)}
    (bs : CompactPhaseKickBitSteps hdB rCat rASh rC w_p S_ctrl) (β : BitAssignment n)
    (hA0 : ∀ i : Fin (B - d), β (rASh i) = 0) (hC0 : ∀ j : Fin B, β (rC j) = 0) :
    let a_lo := UnsignedGivens.bitSeqVal (bs.bitLo β)
    let y := UnsignedGivens.localIdx rCat β
    let y_out := UnsignedGivens.signedAddModPerm B a_lo (UnsignedGivens.bitSeqVal_lt _) (β w_p) y
    let fan := UnsignedGivens.cnotFanoutReg B w_p rCat (fun j ↦ (hd.ne_cat_wp j).symm)
    (fan ;;ᶜ streamedPrefixRef hdB rCat rASh rC w_p hd bs d le_rfl ;;ᶜ fan).eval.1.mulVec
      (UnsignedGivens.ket β) =
      UnsignedGivens.omega8 ^ ((((loCarry B a_lo (β w_p) y : ℕ) : ZMod 2) + β w_p).val) •
        UnsignedGivens.ket (UnsignedGivens.writeReg β rCat (basisBits B y_out)) := by
  intro a_lo y y_out fan
  have hfull := compactRawUnsignedPhaseKickRef_ket_of_zero hdB rCat rASh rC w_p hd bs β hA0 hC0
  dsimp only at hfull
  let a0 := rASh ⟨0, by omega⟩; have ha0 : β a0 = 0 := hA0 ⟨0, by omega⟩
  let b_mid := (bs.bitMid β).val
  let b_top := (bs.bitTop β).val
  -- diagonal top step
  let cTopIn := Circuit.S a0 ;;ᶜ UnsignedGivens.czCircuit w_p a0 (hd.ne_A_wp ⟨0, by omega⟩).symm
  have hp_top_in : UnsignedGivens.PhasedPerm cTopIn
      (fun γ ↦ Complex.I ^ (γ a0).val * (-1 : ℂ) ^ (γ w_p * γ a0).val) id := fun γ ↦ by
    dsimp only [UnsignedGivens.PhasedPerm, cTopIn, id_eq]
    rw [UnsignedGivens.eval_seq_mulVec, UnsignedGivens.evolve_S_ket, Matrix.mulVec_smul,
      UnsignedGivens.evolve_czCircuit_ket, smul_smul]
  have hwrap_top := UnsignedGivens.cleanBitStep_wrap_spec bs.cleanTop hp_top_in
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have htop_ket : (bs.stepTop.wrapCircuit cTopIn).eval.1.mulVec (UnsignedGivens.ket β) =
      (Complex.I ^ b_top * (-1 : ℂ) ^ ((β w_p).val * b_top)) • UnsignedGivens.ket β := by
    rw [hwrap_top.1 β]; dsimp only [id]; rw [update_update_self_eq]; congr 1
    rw [bs.ancTop, ha0, zero_add, Function.update_self,
      Function.update_of_ne (hd.ne_A_wp ⟨0, by omega⟩).symm]
    rcases UnsignedGivens.zmod2_eq_zero_or_one (β w_p) with hw | hw <;>
      rcases UnsignedGivens.zmod2_eq_zero_or_one (bs.bitTop β) with ht | ht <;> simp [b_top, hw, ht]
  -- diagonal mid step
  let cMidIn := UnsignedGivens.parityTCircuit a0 w_p (hd.ne_A_wp ⟨0, by omega⟩)
  have hp_mid_in : UnsignedGivens.PhasedPerm cMidIn (fun γ ↦
      UnsignedGivens.omega8 ^ (γ a0 + γ w_p).val) id :=
    fun γ ↦ UnsignedGivens.evolve_parityTCircuit_ket _ _ _ γ
  have hwrap_mid := UnsignedGivens.cleanBitStep_wrap_spec bs.cleanMid hp_mid_in
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hmid1_ket : (bs.stepMid.wrapCircuit cMidIn).eval.1.mulVec (UnsignedGivens.ket β) =
      (UnsignedGivens.omega8 ^ ((((b_mid : ℕ) : ZMod 2) + β w_p).val)) • UnsignedGivens.ket β := by
    rw [hwrap_mid.1 β]; dsimp only [id]; rw [update_update_self_eq]; congr 1
    rw [bs.ancMid, ha0, zero_add, Function.update_self,
      Function.update_of_ne (hd.ne_A_wp ⟨0, by omega⟩).symm,
      UnsignedGivens.zmod2_eq_natCast_mod_two (bs.bitMid β)]
  have hsdag := UnsignedGivens.evolve_sdagCircuit_ket w_p β
  set φt := Complex.I ^ b_top * (-1 : ℂ) ^ ((β w_p).val * b_top) with hφt
  set φm := UnsignedGivens.omega8 ^ ((((b_mid : ℕ) : ZMod 2) + β w_p).val) *
      (-Complex.I) ^ (β w_p).val with hφm
  have hmid_ket : (bs.stepMid.wrapCircuit cMidIn ;;ᶜ UnsignedGivens.sdagCircuit w_p).eval.1.mulVec
      (UnsignedGivens.ket β) = φm • UnsignedGivens.ket β := by
    rw [UnsignedGivens.eval_seq_mulVec, hmid1_ket, Matrix.mulVec_smul, hsdag, smul_smul]
  -- unpack hfull
  unfold compactRawUnsignedPhaseKickRef at hfull
  dsimp only at hfull
  rw [UnsignedGivens.eval_seq_mulVec, htop_ket, Matrix.mulVec_smul,
    UnsignedGivens.eval_seq_mulVec] at hfull
  erw [hmid_ket] at hfull
  rw [UnsignedGivens.eval_seq_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul] at hfull
  have hne : φt * φm ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ omega8_ne_zero)
        (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)))
  have hraw : UnsignedGivens.rawPhaseStepVal B a_lo b_mid b_top (β w_p) y =
      (φt * φm) *
        UnsignedGivens.omega8 ^ ((((loCarry B a_lo (β w_p) y : ℕ) : ZMod 2) + β w_p).val) := by
    dsimp only [UnsignedGivens.rawPhaseStepVal, loCarry, hφt, hφm]; ring
  rw [hraw, mul_smul] at hfull
  refine smul_right_injective _ hne ?_
  dsimp only
  rw [UnsignedGivens.eval_seq_mulVec]
  simp only [mul_smul] at hfull ⊢
  exact hfull

end Lo

theorem I_pow_eq_omega8' (k : ℕ) : Complex.I ^ k = UnsignedGivens.omega8 ^ (2 * k) := by
  rw [pow_mul, UnsignedGivens.omega8_sq]

/-- Action of `compactQuarter96RawKickRef` on a clean basis ket:
product of the `3 T` high phase and unchanged low phase with identical output state. -/
theorem compactQuarter96RawKickRef_ket_of_zero {n B d G' : ℕ} (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i)
    (β : BitAssignment n)
    (hA0 : ∀ i : Fin (B - d), β (rASh i) = 0) (hC0 : ∀ j : Fin B, β (rC j) = 0) :
    let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
      huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
    let c0 := rC ⟨0, by omega⟩
    let a_lo := UnsignedGivens.bitSeqVal (bs.bitLo β)
    let y := UnsignedGivens.localIdx rCat β
    let y_out := UnsignedGivens.signedAddModPerm B a_lo (UnsignedGivens.bitSeqVal_lt _) (β w_p) y
    (compactQuarter96RawKickRef hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
        rCat rASh rC w_p hd
        huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat
        hu_A hv_A hh_A hu_C hv_C hh_C).eval.1.mulVec
      (UnsignedGivens.ket β) =
      (quarter3TPhaseFactor u w_v w_p c0 rHot' mA mB β *
        quarterTailPhaseFactor u w_v w_p c0 rHot' mA mB mH0 mH1 β *
        UnsignedGivens.omega8 ^ ((((loCarry B a_lo (β w_p) y : ℕ) : ZMod 2) + β w_p).val)) •
        UnsignedGivens.ket (UnsignedGivens.writeReg β rCat (basisBits B y_out)) := by
  intro bs c0 a_lo y y_out
  have hp_high := phasedPerm_quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩)
    (hd.ne_C_wp ⟨0, by omega⟩).symm (fun g ↦ hh_C g ⟨0, by omega⟩)
  have hlo := kickLo_ket_of_zero hdB rCat rASh rC w_p hd bs β hA0 hC0
  unfold compactQuarter96RawKickRef
  dsimp only
  rw [UnsignedGivens.eval_seq_mulVec, hp_high β]
  dsimp only [id_eq]
  rw [Matrix.mulVec_smul]
  erw [hlo]
  rw [smul_smul]

/-- When `bitMid = 0`, the quarter-phase kick equals `rawPhaseStepVal` (with `b_mid = 0`,
`b_top = t`) times the half-turn factor `(-1)^h`. -/
theorem v2_phase_eq_rawPhaseStepVal (a b h0 h1 u v wb : Bool) (huv : (u && v) = false)
    (B a_lo : ℕ) (y : Fin (2 ^ B)) (wp : ZMod 2) (hw : wp = if wb then 1 else 0) :
    UnsignedGivens.omega8 ^ quarterPhaseSpec a b h0 h1 u v wb *
      UnsignedGivens.omega8 ^ ((((loCarry B a_lo wp y : ℕ) : ZMod 2) + wp).val) =
    UnsignedGivens.rawPhaseStepVal B a_lo 0 (bval (bitSel a b u v)) wp y *
      (-1 : ℂ) ^ bval (bitSel h0 h1 u v) := by
  dsimp only [UnsignedGivens.rawPhaseStepVal, loCarry]
  generalize (((((if wp = 0 then y.val else 2 ^ B - 1 - y.val) + a_lo) / 2 ^ B : ℕ)) : ZMod 2) = z
  simp only [Nat.cast_zero, zero_add, I_pow_eq_omega8', neg_one_pow_eq_omega8,
    neg_I_pow_eq_omega8, ← pow_add]
  apply omega8_pow_eq_of_mod_eq
  subst hw
  revert huv
  cases a <;> cases b <;> cases h0 <;> cases h1 <;> cases u <;> cases v <;> cases wb <;>
    fin_cases z <;> decide

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TKet
