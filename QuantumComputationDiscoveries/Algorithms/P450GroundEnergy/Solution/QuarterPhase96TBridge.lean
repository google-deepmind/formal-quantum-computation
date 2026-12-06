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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TKet

@[expose] public section

/-!
# `CtrlMuxCatalyticWith` Semantics for Quarter-Phase and Fallback Planes (`QuarterPhase96TBridge`)

Closes the catalytic semantics bridge for:
1. Factorized kicks (`ctrlMuxCatalytic_ofFactorizedKick`, `factorizedKickDiag_eq_genKick4`).
2. The `54` quarter-phase planes (`compactQuarter96PlanePosDyn` / `NegDyn`, `96 + 4 * d` `T`,
   `0 TOFF`), matching `genGivensPosUnitary` / `genGivensNegUnitary` on all one-hot control states
   with `bitMid = 0`.
3. The `2` fallback planes `p = 50, 56` (`compactLac2HalfTurnPlanePosDyn` / `NegDyn`,
   `102 + 4 * d` `T`, `0 TOFF`), adding a `0 T` Clifford half-turn for `14`-bit angles.
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TBridge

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
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TKet
open scoped Matrix BigOperators Circuit.Notation

/-! ## 1. Universal Catalytic Bridge for Factorized Kicks -/

/-- Diagonal 4-vector produced by a factorized kick on `phaseGradientFineLow B 3`. -/
noncomputable def factorizedKickDiag {k_ctrl : ℕ} (B : ℕ)
    (a_lo_fn : ZMod 2 → Fin (2 ^ k_ctrl) → ℕ)
    (ψ_high : ZMod 2 → ZMod 2 → Fin (2 ^ k_ctrl) → ℂ)
    (c : Fin (2 ^ k_ctrl)) (p2 : Fin (2 ^ 2)) : ℂ :=
  let b₀ := basisBits 2 p2 0
  let b₁ := basisBits 2 p2 1
  ψ_high b₀ b₁ c * UnsignedGivens.omega8 ^ b₀.val *
    Complex.exp ((if b₀ = 0 then (1 : ℂ) else -1) *
      (2 * Real.pi * Complex.I * (a_lo_fn b₁ c : ℂ)) / 2 ^ (B + 3))

private theorem norm_omega8_local : ‖UnsignedGivens.omega8‖ = 1 := by
  dsimp [UnsignedGivens.omega8]
  have harg : Complex.I * ↑Real.pi / 4 = ↑(Real.pi / 4) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_signed_lo (B m_val : ℕ) (b₀ : ZMod 2) :
    ‖Complex.exp ((if b₀ = 0 then (1 : ℂ) else -1) *
      (2 * Real.pi * Complex.I * (m_val : ℂ)) / 2 ^ (B + 3))‖ = 1 := by
  rcases UnsignedGivens.zmod2_eq_zero_or_one b₀ with rfl | rfl
  · have harg : (if (0 : ZMod 2) = 0 then (1 : ℂ) else -1) *
        (2 * Real.pi * Complex.I * (m_val : ℂ)) / 2 ^ (B + 3) =
        ((2 * Real.pi * (m_val : ℝ) / (2 : ℝ) ^ (B + 3) : ℝ) : ℂ) * Complex.I := by
      simp only [↓reduceIte]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have harg : (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) *
        (2 * Real.pi * Complex.I * (m_val : ℂ)) / 2 ^ (B + 3) =
        ((-(2 * Real.pi * (m_val : ℝ) / (2 : ℝ) ^ (B + 3)) : ℝ) : ℂ) * Complex.I := by
      simp only [h10, ↓reduceIte]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem factorizedKickDiag_unit {k_ctrl : ℕ} (B : ℕ)
    (a_lo_fn : ZMod 2 → Fin (2 ^ k_ctrl) → ℕ)
    (ψ_high : ZMod 2 → ZMod 2 → Fin (2 ^ k_ctrl) → ℂ)
    (hψ_norm : ∀ b₀ b₁ c, ‖ψ_high b₀ b₁ c‖ = 1)
    (c : Fin (2 ^ k_ctrl)) (p2 : Fin (2 ^ 2)) :
    star (factorizedKickDiag B a_lo_fn ψ_high c p2) *
      factorizedKickDiag B a_lo_fn ψ_high c p2 = 1 := by
  have hn : ‖factorizedKickDiag B a_lo_fn ψ_high c p2‖ = 1 := by
    dsimp only [factorizedKickDiag]
    rw [norm_mul, norm_mul, hψ_norm, norm_pow, norm_omega8_local, one_pow, mul_one,
      norm_exp_signed_lo, mul_one]
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
    Complex.ofReal_one]

private theorem omega8_mul_rawPhaseStepVal_zero (B a_lo : ℕ) (b₀ : ZMod 2) (y : Fin (2 ^ B)) :
    UnsignedGivens.omega8 ^ b₀.val * UnsignedGivens.rawPhaseStepVal B a_lo 0 0 b₀ y =
      UnsignedGivens.omega8 ^ ((((loCarry B a_lo b₀ y : ℕ) : ZMod 2) + b₀).val) := by
  dsimp only [UnsignedGivens.rawPhaseStepVal, loCarry]
  rcases UnsignedGivens.zmod2_eq_zero_or_one b₀ with rfl | rfl
  · simp
  · simp only [ZMod.val_one, Nat.cast_zero, zero_add, pow_zero, pow_one, mul_zero, one_mul]
    have hinv : UnsignedGivens.omega8 * (UnsignedGivens.omega8 * -Complex.I) = 1 := by
      have hsq : UnsignedGivens.omega8 * UnsignedGivens.omega8 = Complex.I := by
        simpa [sq] using UnsignedGivens.omega8_sq
      calc
        UnsignedGivens.omega8 * (UnsignedGivens.omega8 * -Complex.I)
            = (UnsignedGivens.omega8 * UnsignedGivens.omega8) * -Complex.I := by ring
        _ = Complex.I * -Complex.I := by rw [hsq]
        _ = -(Complex.I * Complex.I) := by ring
        _ = 1 := by simp [Complex.I_mul_I]
    calc
      UnsignedGivens.omega8 *
          (UnsignedGivens.omega8 * -Complex.I *
            UnsignedGivens.omega8 ^
              ((((if (1 : ZMod 2) = 0 then y.val else 2 ^ B - 1 - y.val) + a_lo) / 2 ^ B : ℕ) +
                (1 : ZMod 2)).val)
          = (UnsignedGivens.omega8 * (UnsignedGivens.omega8 * -Complex.I)) *
              UnsignedGivens.omega8 ^
                ((((if (1 : ZMod 2) = 0 then y.val else 2 ^ B - 1 - y.val) + a_lo) / 2 ^ B : ℕ) +
                  (1 : ZMod 2)).val := by ring
      _ = _ := by rw [hinv, one_mul]

/-- Universal `CtrlMuxCatalyticWith` bridge for any factorized kick (holds for all control
states `c`, including outside the one-hot subspace). -/
theorem ctrlMuxCatalytic_ofFactorizedKick
    {Var : Type} [Fintype Var] [DecidableEq Var] {n k_ctrl B m : ℕ} [NeZero (2 ^ n)]
    (rPair : QRegister 2 n) (rCat : QRegister B n) (hPairCat : rPair.DisjointWires rCat)
    (rCtrl : QRegister k_ctrl n) (hPcCtrl : (rPair.concat rCat hPairCat).DisjointWires rCtrl)
    (rWork : QRegister m n)
    (c_ref : Circuit n) (d : DynamicCircuit Var n)
    (hclean : UnsignedGivens.RealizesCleanRef rWork c_ref d)
    (a_lo_fn : ZMod 2 → Fin (2 ^ k_ctrl) → ℕ)
    (ha_lo : ∀ b₁ c, a_lo_fn b₁ c < 2 ^ B)
    (ψ_high : ZMod 2 → ZMod 2 → Fin (2 ^ k_ctrl) → ℂ)
    (hψ_norm : ∀ b₀ b₁ c, ‖ψ_high b₀ b₁ c‖ = 1)
    (hket : ∀ β : BitAssignment n, (∀ idx : Fin m, β (rWork idx) = 0) →
      let b₀ := β (rPair 0)
      let b₁ := β (rPair 1)
      let c := UnsignedGivens.localIdx rCtrl β
      let y := UnsignedGivens.localIdx rCat β
      c_ref.eval.1.mulVec (UnsignedGivens.ket β) =
        (ψ_high b₀ b₁ c *
          UnsignedGivens.omega8 ^ ((((loCarry B (a_lo_fn b₁ c) b₀ y : ℕ) : ZMod 2) + b₀).val)) •
          UnsignedGivens.ket (UnsignedGivens.writeReg β rCat
            (basisBits B (UnsignedGivens.signedAddModPerm B (a_lo_fn b₁ c) (ha_lo b₁ c) b₀ y)))) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow B 3) rPair rCat hPairCat
      rCtrl hPcCtrl rWork
      (fun c ↦ UnsignedGivens.phaseDiagUnitary
        (factorizedKickDiag B a_lo_fn ψ_high c)
        (factorizedKickDiag_unit B a_lo_fn ψ_high hψ_norm c)) d := by
  let rPC := rPair.concat rCat hPairCat
  let eSplit := blockSplitEquiv 2 B
  let b0_of : Fin (2 ^ 2) → ZMod 2 := fun p2 ↦ basisBits 2 p2 0
  let b1_of : Fin (2 ^ 2) → ZMod 2 := fun p2 ↦ basisBits 2 p2 1
  let π_c : Fin (2 ^ k_ctrl) → Fin (2 ^ 2) → Equiv.Perm (Fin (2 ^ B)) :=
    fun c p2 ↦ UnsignedGivens.signedAddModPerm B (a_lo_fn (b1_of p2) c) (ha_lo _ c) (b0_of p2)
  let π_prod : Fin (2 ^ k_ctrl) → Equiv.Perm (Fin (2 ^ 2) × Fin (2 ^ B)) := fun c ↦
    { toFun := fun p ↦ (p.1, π_c c p.1 p.2)
      invFun := fun p ↦ (p.1, (π_c c p.1).symm p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  let π_full : Fin (2 ^ k_ctrl) → Equiv.Perm (Fin (2 ^ (2 + B))) :=
    fun c ↦ eSplit.trans ((π_prod c).trans eSplit.symm)
  let φ_step : Fin (2 ^ 2) → Fin (2 ^ k_ctrl) → Fin (2 ^ B) → ℂ :=
    fun p2 c y ↦ ψ_high (b0_of p2) (b1_of p2) c *
      UnsignedGivens.omega8 ^
        ((((loCarry B (a_lo_fn (b1_of p2) c) (b0_of p2) y : ℕ) : ZMod 2) + b0_of p2).val)
  have hunit_step : ∀ p2 c y, star (φ_step p2 c y) * φ_step p2 c y = 1 := by
    intro p2 c y
    have hn : ‖φ_step p2 c y‖ = 1 := by
      dsimp only [φ_step]
      rw [norm_mul, hψ_norm, norm_pow, norm_omega8_local, one_pow, mul_one]
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
      Complex.ofReal_one]
  let d_full : Fin (2 ^ k_ctrl) → Fin (2 ^ (2 + B)) → ℂ :=
    fun c g ↦ φ_step (eSplit g).1 c (eSplit g).2
  have hd_unit : ∀ c g, star (d_full c g) * d_full c g = 1 := fun c g ↦ hunit_step _ c _
  let W_raw : Fin (2 ^ k_ctrl) → Unitary (2 ^ (2 + B)) := fun c ↦
    Operator.permutationUnitary (π_full c) * UnsignedGivens.phaseDiagUnitary (d_full c) (hd_unit c)
  have hwRaw_mulVec : ∀ c (ψ : Fin (2 ^ (2 + B)) → ℂ),
      (W_raw c).1.mulVec ψ =
        (Operator.permutationUnitary (π_full c)).1.mulVec
          ((UnsignedGivens.phaseDiagUnitary (d_full c) (hd_unit c)).1.mulVec ψ) := by
    intro c ψ; simp only [W_raw, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  have hwRaw_single : ∀ c p2 y,
      (W_raw c).1.mulVec (Pi.single (eSplit.symm (p2, y)) 1) =
        φ_step p2 c y • Pi.single (eSplit.symm (p2, π_c c p2 y)) 1 := by
    intro c p2 y
    let g := eSplit.symm (p2, y)
    rw [hwRaw_mulVec]
    have hdiag : (UnsignedGivens.phaseDiagUnitary (d_full c) (hd_unit c)).1.mulVec (Pi.single g 1) =
        d_full c g • Pi.single g 1 := by
      funext idx
      rw [UnsignedGivens.phaseDiagUnitary_mulVec]
      by_cases h : idx = g
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [hdiag, Matrix.mulVec_smul, Operator.permutationUnitary_mulVec_single]
    simp [g, d_full, π_full, π_prod]
  refine ⟨W_raw, ?_, ?_⟩
  · apply hclean.toEmbeddedUnitary
    apply UnsignedGivens.matrix_ext_ket
    intro β
    simp only [← Matrix.mulVec_mulVec, UnsignedGivens.register_basisOutcomeProjector_zero_ket]
    by_cases h0 : ∀ i : Fin m, β (rWork i) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), hket β h0,
        UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket]
      let p2 := UnsignedGivens.localIdx rPair β
      let y := UnsignedGivens.localIdx rCat β
      let c := UnsignedGivens.localIdx rCtrl β
      have hb0_eq : b0_of p2 = β (rPair 0) :=
        congrFun (UnsignedGivens.basisBits_symm_eq (fun i ↦ β (rPair i))) 0
      have hb1_eq : b1_of p2 = β (rPair 1) :=
        congrFun (UnsignedGivens.basisBits_symm_eq (fun i ↦ β (rPair i))) 1
      have hloc_PC : rPC.extractIndex ((basisBits n).symm β) = eSplit.symm (p2, y) := by
        apply eSplit.injective
        rw [eSplit.apply_symm_apply]
        ext1
        · apply (basisBits 2).injective; funext i
          change basisBits 2 ((locLeft 2 B).extractIndex (rPC.extractIndex _)) i =
            basisBits 2 p2 i
          rw [(locLeft 2 B).basisBits_extractIndex, rPC.basisBits_extractIndex,
            UnsignedGivens.basisBits_symm_eq, UnsignedGivens.basisBits_symm_eq]
          have hi : rPC (locLeft 2 B i) = rPair i := by
            have hcast : locLeft 2 B i = Fin.castAdd B i := by ext; simp [locLeft, locLeftOf]
            simp [rPC, hcast]
          rw [hi]
        · apply (basisBits B).injective; funext j
          change basisBits B ((locRight 2 B).extractIndex (rPC.extractIndex _)) j =
            basisBits B y j
          rw [(locRight 2 B).basisBits_extractIndex, rPC.basisBits_extractIndex,
            UnsignedGivens.basisBits_symm_eq, UnsignedGivens.basisBits_symm_eq]
          have hj : rPC (locRight 2 B j) = rCat j := by
            have hnat : locRight 2 B j = Fin.natAdd 2 j := by ext; simp [locRight, locRightOf]
            simp [rPC, hnat]
          rw [hj]
      rw [QRegister.embedUnitary_val, UnsignedGivens.ket, basisState,
        rPC.embedMatrix_mulVec_single_factors,
        hloc_PC, hwRaw_single c p2 y, QRegister.tensorState_smul_left,
        rPC.tensorState_single_replaceIndex]
      have hφ_eq : φ_step p2 c y =
          ψ_high (β (rPair 0)) (β (rPair 1)) c *
            UnsignedGivens.omega8 ^
              ((((loCarry B (a_lo_fn (β (rPair 1)) c) (β (rPair 0)) y : ℕ) : ZMod 2) +
                β (rPair 0)).val) := by
        dsimp only [φ_step]; rw [hb0_eq, hb1_eq]
      have hπ_eq : π_c c p2 y =
          UnsignedGivens.signedAddModPerm B (a_lo_fn (β (rPair 1)) c) (ha_lo (β (rPair 1)) c)
            (β (rPair 0)) y := by
        dsimp only [π_c]; rw [hb1_eq, hb0_eq]
      rw [hφ_eq, hπ_eq]
      congr 1; congr 1
      symm
      apply (basisBits n).injective; funext w
      by_cases hwPC : w ∈ Set.range rPC.wires
      · obtain ⟨idx, rfl⟩ := hwPC
        rw [rPC.basisBits_replaceIndex_apply]
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · have hi_pc : rPC (Fin.castAdd B i) = rPair i := QRegister.concat_apply_left _ _ _ i
          have hnot_cat : rPair i ∉ Set.range rCat.wires := by
            rintro ⟨j, hj⟩; exact QRegister.disjoint_iff.mp hPairCat i j hj.symm
          rw [hi_pc, UnsignedGivens.basisBits_symm_eq,
            UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hnot_cat]
          have hl : Fin.castAdd B i = locLeft 2 B i := by ext; simp [locLeft, locLeftOf]
          rw [hl, ← (locLeft 2 B).basisBits_extractIndex, extractIndex_locLeft_symm,
            UnsignedGivens.basisBits_symm_eq]
        · have hj_pc : rPC (Fin.natAdd 2 j) = rCat j := QRegister.concat_apply_right _ _ _ j
          rw [hj_pc, UnsignedGivens.basisBits_symm_eq, UnsignedGivens.writeReg_apply_reg]
          have hr : Fin.natAdd 2 j = locRight 2 B j := by ext; simp [locRight, locRightOf]
          rw [hr, ← (locRight 2 B).basisBits_extractIndex, extractIndex_locRight_symm]
      · have hnot_cat : w ∉ Set.range rCat.wires := by
          rintro ⟨j, rfl⟩; exact hwPC ⟨Fin.natAdd 2 j, QRegister.concat_apply_right _ _ _ j⟩
        rw [rPC.basisBits_replaceIndex_of_not_mem _ _ _ hwPC, UnsignedGivens.basisBits_symm_eq,
          UnsignedGivens.basisBits_symm_eq,
          UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hnot_cat]
    · simp [h0]
  · have heigen : ∀ c p2 y,
        φ_step p2 c y * phaseGradientFineLow B 3 y =
          factorizedKickDiag B a_lo_fn ψ_high c p2 *
            phaseGradientFineLow B 3 (π_c c p2 y) := by
      intro c p2 y
      dsimp only [φ_step, factorizedKickDiag, π_c, b0_of, b1_of]
      rw [← omega8_mul_rawPhaseStepVal_zero B (a_lo_fn (basisBits 2 p2 1) c) (basisBits 2 p2 0) y]
      rw [mul_assoc, mul_assoc,
        UnsignedGivens.rawPhaseStepVal_mul_phaseGradientFineLow B _ 0 0
          (ha_lo _ c) (by decide) (by decide) (basisBits 2 p2 0) y]
      simp only [mul_zero, add_zero]
      ring
    intro c ξ
    funext g_out
    obtain ⟨⟨p2, y_out⟩, rfl⟩ := eSplit.symm.surjective g_out
    let y_in := (π_c c p2).symm y_out
    have hperm_apply : ∀ f : Fin (2 ^ (2 + B)) → ℂ,
        (Operator.permutationUnitary (π_full c)).1.mulVec f (eSplit.symm (p2, y_out)) =
          f (eSplit.symm (p2, y_in)) := by
      intro f
      have hf_sum : f = ∑ z : Fin (2 ^ (2 + B)), f z • Pi.single z 1 := by
        funext w; simp [Pi.single_apply]
      conv_lhs => rw [hf_sum]
      rw [Matrix.mulVec_sum, Finset.sum_apply]
      simp only [Matrix.mulVec_smul, Operator.permutationUnitary_mulVec_single, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single (eSplit.symm (p2, y_in))]
      · have hpi : π_full c (eSplit.symm (p2, y_in)) = eSplit.symm (p2, y_out) := by
          simp [π_full, π_prod, y_in]
        rw [hpi, Pi.single_eq_same, mul_one]
      · intro z _ hz
        have hne : eSplit.symm (p2, y_out) ≠ π_full c z := by
          intro heq; apply hz
          have hpi : π_full c (eSplit.symm (p2, y_in)) = eSplit.symm (p2, y_out) := by
            simp [π_full, π_prod, y_in]
          exact (π_full c).injective (heq.symm.trans hpi.symm)
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    change (W_raw c).1.mulVec (prodState ξ (phaseGradientFineLow B 3)) (eSplit.symm (p2, y_out)) =
      prodState ((UnsignedGivens.phaseDiagUnitary (factorizedKickDiag B a_lo_fn ψ_high c)
        (factorizedKickDiag_unit B a_lo_fn ψ_high hψ_norm c)).1.mulVec ξ)
        (phaseGradientFineLow B 3) (eSplit.symm (p2, y_out))
    rw [hwRaw_mulVec, hperm_apply, UnsignedGivens.phaseDiagUnitary_mulVec, prodState_symm,
      prodState_symm, UnsignedGivens.phaseDiagUnitary_mulVec]
    have hd_eq : d_full c (eSplit.symm (p2, y_in)) = φ_step p2 c y_in := by simp [d_full]
    have hπ_in : π_c c p2 y_in = y_out := Equiv.apply_symm_apply (π_c c p2) y_out
    rw [hd_eq]
    calc
      φ_step p2 c y_in * (ξ p2 * phaseGradientFineLow B 3 y_in)
          = ξ p2 * (φ_step p2 c y_in * phaseGradientFineLow B 3 y_in) := by ring
      _ = ξ p2 * (factorizedKickDiag B a_lo_fn ψ_high c p2 *
            phaseGradientFineLow B 3 (π_c c p2 y_in)) := by rw [heigen c p2 y_in]
      _ = factorizedKickDiag B a_lo_fn ψ_high c p2 * ξ p2 *
            phaseGradientFineLow B 3 y_out := by rw [hπ_in]; ring

/-- Clifford framing for an arbitrary 2-qubit kick unitary `F` (positive plane). -/
theorem ctrlMuxCatalytic_framedPlanePos_any
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl b_cat m : ℕ} [NeZero (2 ^ n)]
    (φ_cat : Fin (2 ^ b_cat) → ℂ)
    (p : ℕ) (hp : p + 1 < N)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (rCat : QRegister b_cat n) (rWork : QRegister m n)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    {F : Fin (2 ^ k_ctrl) → Unitary (2 ^ 2)} {dKick : DynamicCircuit Var n}
    (hkick : OneHotMux.CtrlMuxCatalyticWith φ_cat
      (rSpin.compose (GivensOps.pairAdj N p hp)) rCat
      (OneHotMux.disj_sys_cat_of (UnsignedGivens.disj_sub_ctrl hsc (GivensOps.pairAdj N p hp))
        (UnsignedGivens.disj_sub_cat hsc hac (GivensOps.pairAdj N p hp)))
      rCtrl
      (OneHotMux.disj_sysCat_ctrl_of (UnsignedGivens.disj_sub_ctrl hsc (GivensOps.pairAdj N p hp))
        (UnsignedGivens.disj_sub_cat hsc hac (GivensOps.pairAdj N p hp)))
      rWork F dKick) :
    OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
      rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.cliffPostPos.eval * F c * UnsignedGivens.cliffPrePos.eval))
      (UnsignedGivens.framedPlanePosDyn p hp rSpin dKick) := by
  let sel := GivensOps.pairAdj N p hp
  have hpc := UnsignedGivens.disj_sub_ctrl hsc sel
  have hac_p := UnsignedGivens.disj_sub_cat hsc hac sel
  have hdw_p := UnsignedGivens.disj_sub_work hsc hac hdisj sel
  have hframed := OneHotMux.CtrlMuxCatalyticWith.wrapCliffordFrame φ_cat
    (rSpin.compose sel) rCat (OneHotMux.disj_sys_cat_of hpc hac_p)
    rCtrl (OneHotMux.disj_sysCat_ctrl_of hpc hac_p) hpc rWork
    (OneHotMux.disj_sysCatCtrl_work_of hpc hac_p hdw_p)
    UnsignedGivens.cliffPrePos UnsignedGivens.cliffPostPos hkick
  exact OneHotMux.CtrlMuxCatalyticWith.widenSys
    (OneHotMux.disj_sys_cat_of hsc hac) (OneHotMux.disj_sys_cat_of hpc hac_p)
    (OneHotMux.disj_sysCat_ctrl_of hsc hac) (OneHotMux.disj_sysCat_ctrl_of hpc hac_p) hframed

/-- Clifford framing for an arbitrary 2-qubit kick unitary `F` (negative plane). -/
theorem ctrlMuxCatalytic_framedPlaneNeg_any
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl b_cat m : ℕ} [NeZero (2 ^ n)]
    (φ_cat : Fin (2 ^ b_cat) → ℂ)
    (p : ℕ) (hp : p + 1 < N)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (rCat : QRegister b_cat n) (rWork : QRegister m n)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    {F : Fin (2 ^ k_ctrl) → Unitary (2 ^ 2)} {dKick : DynamicCircuit Var n}
    (hkick : OneHotMux.CtrlMuxCatalyticWith φ_cat
      (rSpin.compose (GivensOps.pairAdj N p hp)) rCat
      (OneHotMux.disj_sys_cat_of (UnsignedGivens.disj_sub_ctrl hsc (GivensOps.pairAdj N p hp))
        (UnsignedGivens.disj_sub_cat hsc hac (GivensOps.pairAdj N p hp)))
      rCtrl
      (OneHotMux.disj_sysCat_ctrl_of (UnsignedGivens.disj_sub_ctrl hsc (GivensOps.pairAdj N p hp))
        (UnsignedGivens.disj_sub_cat hsc hac (GivensOps.pairAdj N p hp)))
      rWork F dKick) :
    OneHotMux.CtrlMuxCatalyticWith φ_cat rSpin rCat (OneHotMux.disj_sys_cat_of hsc hac)
      rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.cliffPostNeg.eval * F c * UnsignedGivens.cliffPreNeg.eval))
      (UnsignedGivens.framedPlaneNegDyn p hp rSpin dKick) := by
  let sel := GivensOps.pairAdj N p hp
  have hpc := UnsignedGivens.disj_sub_ctrl hsc sel
  have hac_p := UnsignedGivens.disj_sub_cat hsc hac sel
  have hdw_p := UnsignedGivens.disj_sub_work hsc hac hdisj sel
  have hframed := OneHotMux.CtrlMuxCatalyticWith.wrapCliffordFrame φ_cat
    (rSpin.compose sel) rCat (OneHotMux.disj_sys_cat_of hpc hac_p)
    rCtrl (OneHotMux.disj_sysCat_ctrl_of hpc hac_p) hpc rWork
    (OneHotMux.disj_sysCatCtrl_work_of hpc hac_p hdw_p)
    UnsignedGivens.cliffPreNeg UnsignedGivens.cliffPostNeg hkick
  exact OneHotMux.CtrlMuxCatalyticWith.widenSys
    (OneHotMux.disj_sys_cat_of hsc hac) (OneHotMux.disj_sys_cat_of hpc hac_p)
    (OneHotMux.disj_sysCat_ctrl_of hsc hac) (OneHotMux.disj_sysCat_ctrl_of hpc hac_p) hframed

/-! ## 2. Algebraic Reduction of `factorizedKickDiag` to `genKick4` on 14-bit Angles -/

private theorem high_bits_exp_eq (B b_mid b_top h_half : ℕ) (hb_mid : b_mid < 2)
    (hb_top : b_top < 2) (hh : h_half < 2) (b₀ : ZMod 2) :
    ((-1 : ℂ) ^ h_half *
      (Complex.I ^ b_top * (-1 : ℂ) ^ (b₀.val * b_top)) *
      (UnsignedGivens.omega8 ^ ((((b_mid : ℕ) : ZMod 2) + b₀).val) * (-Complex.I) ^ b₀.val)) *
      UnsignedGivens.omega8 ^ b₀.val =
    Complex.exp ((if b₀ = 0 then (1 : ℂ) else -1) *
      (2 * Real.pi * Complex.I *
        ((2 ^ B * b_mid + 2 ^ (B + 1) * b_top + 2 ^ (B + 2) * h_half : ℕ) : ℂ)) /
      2 ^ (B + 3)) := by
  have hpowB : (2 : ℂ) ^ (B + 3) = (2 : ℂ) ^ B * 8 := by
    rw [pow_add]; norm_num
  have hB_ne : (2 : ℂ) ^ B ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpow1 : (2 : ℂ) ^ (B + 1) = (2 : ℂ) ^ B * 2 := by rw [pow_succ]
  have hpow2 : (2 : ℂ) ^ (B + 2) = (2 : ℂ) ^ B * 4 := by rw [pow_add]; norm_num
  have harg_simp : ∀ (s : ℂ),
      s * (2 * Real.pi * Complex.I *
        ((2 ^ B * b_mid + 2 ^ (B + 1) * b_top + 2 ^ (B + 2) * h_half : ℕ) : ℂ)) / 2 ^ (B + 3) =
      s * ((b_mid + 2 * b_top + 4 * h_half : ℕ) : ℂ) * (Complex.I * Real.pi / 4) := by
    intro s
    push_cast [hpowB, hpow1, hpow2]
    field_simp [hB_ne]
    ring
  rw [harg_simp]
  have hI_om : Complex.I = UnsignedGivens.omega8 ^ 2 := UnsignedGivens.omega8_sq.symm
  have hneg1_om : (-1 : ℂ) = UnsignedGivens.omega8 ^ 4 := by
    have h4 : UnsignedGivens.omega8 ^ 4 = Complex.I ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, UnsignedGivens.omega8_sq]
    rw [h4, Complex.I_sq]
  have hnegI_om : (-Complex.I) = UnsignedGivens.omega8 ^ 6 := by
    have h6 : UnsignedGivens.omega8 ^ 6 = Complex.I ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, UnsignedGivens.omega8_sq]
    rw [h6]; simp [pow_succ, Complex.I_mul_I]
  have hexp_pos : ∀ k : ℕ,
      Complex.exp ((1 : ℂ) * (k : ℂ) * (Complex.I * Real.pi / 4)) = UnsignedGivens.omega8 ^ k := by
    intro k
    rw [one_mul, Complex.exp_nat_mul]; rfl
  have hexp_neg : ∀ k : ℕ,
      Complex.exp ((-1 : ℂ) * (k : ℂ) * (Complex.I * Real.pi / 4)) =
        UnsignedGivens.omega8 ^ ((8 - k % 8) % 8) := by
    intro k
    have h8 : UnsignedGivens.omega8 ^ 8 = 1 := by
      have h : UnsignedGivens.omega8 ^ 8 = Complex.I ^ 4 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, UnsignedGivens.omega8_sq]
      rw [h]; norm_num
    have hprod : UnsignedGivens.omega8 ^ k * UnsignedGivens.omega8 ^ ((8 - k % 8) % 8) = 1 := by
      rw [← pow_add]
      have hd : (k + (8 - k % 8) % 8) % 8 = 0 := by omega
      have hq : k + (8 - k % 8) % 8 = 8 * ((k + (8 - k % 8) % 8) / 8) := by omega
      rw [hq, pow_mul, h8, one_pow]
    have hinv : Complex.exp ((1 : ℂ) * (k : ℂ) * (Complex.I * Real.pi / 4)) *
        Complex.exp ((-1 : ℂ) * (k : ℂ) * (Complex.I * Real.pi / 4)) = 1 := by
      rw [← Complex.exp_add]
      have hz : (1 : ℂ) * (k : ℂ) * (Complex.I * Real.pi / 4) +
          (-1 : ℂ) * (k : ℂ) * (Complex.I * Real.pi / 4) = 0 := by ring
      rw [hz, Complex.exp_zero]
    rw [hexp_pos] at hinv
    exact mul_left_cancel₀ (pow_ne_zero k omega8_ne_zero) (hinv.trans hprod.symm)
  have hm_cases : b_mid = 0 ∨ b_mid = 1 := by omega
  have ht_cases : b_top = 0 ∨ b_top = 1 := by omega
  have hh_cases : h_half = 0 ∨ h_half = 1 := by omega
  rcases UnsignedGivens.zmod2_eq_zero_or_one b₀ with rfl | rfl
  · simp only [↓reduceIte, hexp_pos]
    rw [hnegI_om, hI_om, hneg1_om]
    simp only [← pow_mul, ← pow_add]
    apply omega8_pow_eq_of_mod_eq
    rcases hm_cases with rfl | rfl <;> rcases ht_cases with rfl | rfl <;>
      rcases hh_cases with rfl | rfl <;> decide
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, hexp_neg]
    rw [hnegI_om, hI_om, hneg1_om]
    simp only [← pow_mul, ← pow_add]
    apply omega8_pow_eq_of_mod_eq
    rcases hm_cases with rfl | rfl <;> rcases ht_cases with rfl | rfl <;>
      rcases hh_cases with rfl | rfl <;> decide

/-- If on control state `c` the high phase `ψ_high` equals `(-1)^h · φ_top · φ_mid` for both
values of `b₁`, then `factorizedKickDiag` equals `genKick4 α₀ α₁` on `K₁₄`. -/
theorem factorizedKickDiag_eq_genKick4 {k_ctrl : ℕ} (B : ℕ)
    (a_lo_fn : ZMod 2 → Fin (2 ^ k_ctrl) → ℕ)
    (ψ_high : ZMod 2 → ZMod 2 → Fin (2 ^ k_ctrl) → ℂ)
    (c : Fin (2 ^ k_ctrl))
    (b_mid b_top h_half : ZMod 2 → ℕ)
    (hmid : ∀ b₁, b_mid b₁ < 2) (htop : ∀ b₁, b_top b₁ < 2) (hh : ∀ b₁, h_half b₁ < 2)
    (hψ : ∀ b₀ b₁ : ZMod 2,
      ψ_high b₀ b₁ c =
        (-1 : ℂ) ^ h_half b₁ *
          (Complex.I ^ b_top b₁ * (-1 : ℂ) ^ (b₀.val * b_top b₁)) *
          (UnsignedGivens.omega8 ^ ((((b_mid b₁ : ℕ) : ZMod 2) + b₀).val) *
            (-Complex.I) ^ b₀.val)) :
    let K (b₁ : ZMod 2) : ℕ :=
      a_lo_fn b₁ c + 2 ^ B * b_mid b₁ + 2 ^ (B + 1) * b_top b₁ + 2 ^ (B + 2) * h_half b₁
    let α (b₁ : ZMod 2) : ℝ := 2 * Real.pi * (K b₁ : ℝ) / (2 : ℝ) ^ (B + 3)
    factorizedKickDiag B a_lo_fn ψ_high c = UnsignedGivens.genKick4 (α 0) (α 1) := by
  intro K α
  funext p2
  have hstep : factorizedKickDiag B a_lo_fn ψ_high c p2 =
      Complex.exp ((if basisBits 2 p2 0 = 0 then (1 : ℂ) else -1) *
        (2 * Real.pi * Complex.I * (K (basisBits 2 p2 1) : ℂ)) / 2 ^ (B + 3)) := by
    dsimp only [factorizedKickDiag]
    rw [hψ, high_bits_exp_eq B _ _ _ (hmid _) (htop _) (hh _), ← Complex.exp_add]
    congr 1; dsimp only [K]; push_cast; ring
  rw [hstep]
  have hcast : ∀ (m_val : ℕ),
      (1 : ℂ) * (2 * ↑Real.pi * Complex.I * (m_val : ℂ)) / 2 ^ (B + 3) =
        ((2 * Real.pi * (m_val : ℝ) / (2 : ℝ) ^ (B + 3) : ℝ) : ℂ) * Complex.I ∧
      (-1 : ℂ) * (2 * ↑Real.pi * Complex.I * (m_val : ℂ)) / 2 ^ (B + 3) =
        -(((2 * Real.pi * (m_val : ℝ) / (2 : ℝ) ^ (B + 3) : ℝ) : ℂ) * Complex.I) := by
    intro m_val; constructor <;> push_cast <;> ring
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  dsimp only [α]
  fin_cases p2
  · have hb0 : basisBits 2 (0 : Fin (2 ^ 2)) 0 = 0 := by decide
    have hb1 : basisBits 2 (0 : Fin (2 ^ 2)) 1 = 0 := by decide
    change Complex.exp ((if basisBits 2 (0 : Fin (2 ^ 2)) 0 = 0 then (1 : ℂ) else -1) *
      (2 * ↑Real.pi * Complex.I * ↑(K (basisBits 2 (0 : Fin (2 ^ 2)) 1))) / 2 ^ (B + 3)) = _
    rw [hb0, hb1, ite_eq_left_of_eq_true _ _ (eq_true rfl), (hcast _).1]; rfl
  · have hb0 : basisBits 2 (1 : Fin (2 ^ 2)) 0 = 1 := by decide
    have hb1 : basisBits 2 (1 : Fin (2 ^ 2)) 1 = 0 := by decide
    change Complex.exp ((if basisBits 2 (1 : Fin (2 ^ 2)) 0 = 0 then (1 : ℂ) else -1) *
      (2 * ↑Real.pi * Complex.I * ↑(K (basisBits 2 (1 : Fin (2 ^ 2)) 1))) / 2 ^ (B + 3)) = _
    rw [hb0, hb1, ite_eq_right_of_eq_false _ _ (eq_false h10), (hcast _).2]; rfl
  · have hb0 : basisBits 2 (2 : Fin (2 ^ 2)) 0 = 0 := by decide
    have hb1 : basisBits 2 (2 : Fin (2 ^ 2)) 1 = 1 := by decide
    change Complex.exp ((if basisBits 2 (2 : Fin (2 ^ 2)) 0 = 0 then (1 : ℂ) else -1) *
      (2 * ↑Real.pi * Complex.I * ↑(K (basisBits 2 (2 : Fin (2 ^ 2)) 1))) / 2 ^ (B + 3)) = _
    rw [hb0, hb1, ite_eq_left_of_eq_true _ _ (eq_true rfl), (hcast _).1]; rfl
  · have hb0 : basisBits 2 (3 : Fin (2 ^ 2)) 0 = 1 := by decide
    have hb1 : basisBits 2 (3 : Fin (2 ^ 2)) 1 = 1 := by decide
    change Complex.exp ((if basisBits 2 (3 : Fin (2 ^ 2)) 0 = 0 then (1 : ℂ) else -1) *
      (2 * ↑Real.pi * Complex.I * ↑(K (basisBits 2 (3 : Fin (2 ^ 2)) 1))) / 2 ^ (B + 3)) = _
    rw [hb0, hb1, ite_eq_right_of_eq_false _ _ (eq_false h10), (hcast _).2]; rfl

/-- `14`-bit decomposition for `K < 16384`. -/
theorem nat_decomp_14bit {K : ℕ} (hlt : K < 16384) :
    K % 2048 + 2 ^ 11 * ((K / 2048) % 2) + 2 ^ 12 * ((K / 4096) % 2) + 2 ^ 13 * ((K / 8192) % 2) =
      K := by
  omega

/-- Evaluation of `affineMaskBit` on any one-hot state `IsOneHotBits g₀ (extendHot0 ...)`. -/
theorem affineMaskBit_of_isOneHot {n G' : ℕ} (rHot' : QRegister G' n)
    (msk : Fin (G' + 1) → Bool) (γ : BitAssignment n) {g₀ : Fin (G' + 1)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (fun g : Fin G' ↦ γ (rHot' g)))) :
    affineMaskBit rHot' msk γ = if msk g₀ then 1 else 0 := by
  rw [affineMaskBit_eq_maskBitSum_extendHot0]
  dsimp only [UnsignedGivens.maskBitSum]
  rw [Finset.sum_eq_single g₀]
  · cases msk g₀ <;> simp [hoh.1]
  · intro g _ hne; simp [hoh.2 g hne]
  · intro hmem; exact absurd (Finset.mem_univ g₀) hmem

/-! ## 3. `CtrlMuxCatalyticWith` Semantics for the `54` Quarter-Phase Planes -/

/-- High phase factor of the `3 T` quarter-phase block as a function of `(b₀, b₁, c)`. -/
noncomputable def quarter96HighPhase {k_ctrl G' : ℕ}
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (b₀ b₁ : ZMod 2) (c : Fin (2 ^ k_ctrl)) : ℂ :=
  let s := basisBits k_ctrl c subIdx
  let u := b₁ * (1 + s)
  let v := b₁ * s
  let hbits := extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)
  let bA := UnsignedGivens.maskBitSum hbits mA
  let bB := UnsignedGivens.maskBitSum hbits mB
  let bZ := UnsignedGivens.maskBitSum hbits (fun g ↦ mA g || mB g)
  let bH0 := UnsignedGivens.maskBitSum hbits mH0
  let bH1 := UnsignedGivens.maskBitSum hbits mH1
  let p1 := b₀ + u + bB
  let p2 := p1 + v + bA
  let p3 := p2 + bB + u
  (UnsignedGivens.omega8 ^ p1.val * UnsignedGivens.omega8 ^ p2.val *
    UnsignedGivens.omega8 ^ p3.val) *
    ((-Complex.I) ^ u.val * (-Complex.I) ^ v.val * (-1 : ℂ) ^ b₀.val *
     (-1 : ℂ) ^ (b₀ * u).val * (-1 : ℂ) ^ (b₀ * v).val *
     ((-Complex.I) ^ bZ.val * (-1 : ℂ) ^ (u * bZ).val *
      (-1 : ℂ) ^ (v * bZ).val * (-1 : ℂ) ^ (b₀ * bZ).val) *
     (-1 : ℂ) ^ (u * bH0).val * (-1 : ℂ) ^ (v * bH1).val)

theorem norm_quarter96HighPhase {k_ctrl G' : ℕ}
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (b₀ b₁ : ZMod 2) (c : Fin (2 ^ k_ctrl)) :
    ‖quarter96HighPhase mA mB mH0 mH1 selHot' subIdx b₀ b₁ c‖ = 1 := by
  dsimp only [quarter96HighPhase]
  simp only [norm_mul, norm_pow, norm_omega8_local, norm_neg, Complex.norm_I, norm_one,
    one_pow, mul_one]

/-- Ket action of `compactQuarter96Lac2KickRef` on clean work wires
(`w_v = 0`, `rASh = 0`, `rC = 0`). -/
theorem compactQuarter96Lac2KickRef_ket_of_zero {n B d G' : ℕ} (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p)
    (β : BitAssignment n) (hv0 : β w_v = 0)
    (hA0 : ∀ i : Fin (B - d), β (rASh i) = 0) (hC0 : ∀ j : Fin B, β (rC j) = 0) :
    let u_val := β w_ctrl * (1 + β sub)
    let v_val := β w_ctrl * β sub
    let hbits := extendHot0 (fun g : Fin G' ↦ β (rHot' g))
    let a_lo := UnsignedGivens.bilinearRowLo B row (β w_ctrl) (β sub) hbits
    let y := UnsignedGivens.localIdx rCat β
    let y_out := UnsignedGivens.signedAddModPerm B a_lo
      (UnsignedGivens.bilinearRowLo_lt B row (β w_ctrl) (β sub) hbits) (β w_p) y
    let bA := UnsignedGivens.maskBitSum hbits mA
    let bB := UnsignedGivens.maskBitSum hbits mB
    let bZ := UnsignedGivens.maskBitSum hbits (fun g ↦ mA g || mB g)
    let bH0 := UnsignedGivens.maskBitSum hbits mH0
    let bH1 := UnsignedGivens.maskBitSum hbits mH1
    let p1 := β w_p + u_val + bB
    let p2 := p1 + v_val + bA
    let p3 := p2 + bB + u_val
    let ψ_h : ℂ :=
      (UnsignedGivens.omega8 ^ p1.val * UnsignedGivens.omega8 ^ p2.val *
        UnsignedGivens.omega8 ^ p3.val) *
      ((-Complex.I) ^ u_val.val * (-Complex.I) ^ v_val.val * (-1 : ℂ) ^ (β w_p).val *
       (-1 : ℂ) ^ (β w_p * u_val).val * (-1 : ℂ) ^ (β w_p * v_val).val *
       ((-Complex.I) ^ bZ.val * (-1 : ℂ) ^ (u_val * bZ).val *
        (-1 : ℂ) ^ (v_val * bZ).val * (-1 : ℂ) ^ (β w_p * bZ).val) *
       (-1 : ℂ) ^ (u_val * bH0).val * (-1 : ℂ) ^ (v_val * bH1).val)
    (compactQuarter96Lac2KickRef hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl sub w_v rHot'
      rCat rASh rC w_p hd hdk).eval.1.mulVec (UnsignedGivens.ket β) =
      (ψ_h * UnsignedGivens.omega8 ^ ((((loCarry B a_lo (β w_p) y : ℕ) : ZMod 2) + β w_p).val)) •
        UnsignedGivens.ket (UnsignedGivens.writeReg β rCat (basisBits B y_out)) := by
  intro u_val v_val hbits a_lo y y_out bA bB bZ bH0 bH1 p1 p2 p3 ψ_h
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row w_ctrl w_v rHot' rCat rASh rC w_p
    hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp hdk.hctrl_cat hdk.hv_cat
    hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C
  let β₁ := Function.update (Function.update β w_v v_val) w_ctrl u_val
  have hβ₁_A0 (i : Fin (B - d)) : β₁ (rASh i) = 0 := by
    dsimp [β₁]; rw [Function.update_of_ne (hdk.hctrl_A i).symm,
      Function.update_of_ne (hdk.hv_A i).symm, hA0 i]
  have hβ₁_C0 (j : Fin B) : β₁ (rC j) = 0 := by
    dsimp [β₁]; rw [Function.update_of_ne (hdk.hctrl_C j).symm,
      Function.update_of_ne (hdk.hv_C j).symm, hC0 j]
  have hβ₁_wp : β₁ w_p = β w_p := by
    dsimp [β₁]; rw [Function.update_of_ne hdk.hctrl_wp.symm, Function.update_of_ne hdk.hv_wp.symm]
  have hβ₁_cat : UnsignedGivens.localIdx rCat β₁ = y := by
    apply (basisBits B).injective; funext i
    rw [UnsignedGivens.basisBits_symm_eq, UnsignedGivens.basisBits_symm_eq]; dsimp [β₁]
    rw [Function.update_of_ne (hdk.hctrl_cat i).symm, Function.update_of_ne (hdk.hv_cat i).symm]
  have hβ₁_u : β₁ w_ctrl = u_val := Function.update_self _ _ _
  have hβ₁_v : β₁ w_v = v_val := by
    dsimp [β₁]; rw [Function.update_of_ne hdk.hcv.symm, Function.update_self]
  have hβ₁_hot : extendHot0 (fun g : Fin G' ↦ β₁ (rHot' g)) = hbits :=
    congrArg extendHot0 (funext fun g ↦ by
      dsimp [β₁]; rw [Function.update_of_ne (hdk.hh_ctrl g), Function.update_of_ne (hdk.hh_v g)])
  have hk_in := compactQuarter96RawKickRef_ket_of_zero hdB idxTop idxMid row mA mB mH0 mH1
    w_ctrl w_v
    rHot' rCat rASh rC w_p hd hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp
    hdk.hctrl_cat hdk.hv_cat hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C
    β₁ hβ₁_A0 hβ₁_C0
  dsimp only at hk_in
  have hlo_eq : UnsignedGivens.bitSeqVal (bs.bitLo β₁) = a_lo := by
    dsimp [bs, compactAffineTableBitSteps, a_lo, UnsignedGivens.bilinearRowLo]; congr 1; funext j
    rw [hβ₁_u, hβ₁_v, hβ₁_hot]
  have hperm_eq :
      UnsignedGivens.signedAddModPerm B (UnsignedGivens.bitSeqVal (bs.bitLo β₁))
        (UnsignedGivens.bitSeqVal_lt _) (β₁ w_p) (UnsignedGivens.localIdx rCat β₁) = y_out := by
    dsimp only [y_out]; rw [signedAddModPerm_congr hlo_eq, hβ₁_wp, hβ₁_cat]
  have hmask_eq : ∀ msk, affineMaskBit rHot' msk β₁ = UnsignedGivens.maskBitSum hbits msk := by
    intro msk; rw [affineMaskBit_eq_maskBitSum_extendHot0, hβ₁_hot]
  have hψ_eq :
      quarter3TPhaseFactor w_ctrl w_v w_p (rC ⟨0, by omega⟩) rHot' mA mB β₁ *
        quarterTailPhaseFactor w_ctrl w_v w_p (rC ⟨0, by omega⟩) rHot' mA mB mH0 mH1 β₁ = ψ_h := by
    dsimp only [quarter3TPhaseFactor, quarterTailPhaseFactor, ψ_h, p1, p2, p3, bA, bB, bZ, bH0, bH1]
    rw [hβ₁_C0 ⟨0, by omega⟩, hβ₁_wp, hβ₁_u, hβ₁_v,
      hmask_eq mA, hmask_eq mB, hmask_eq (fun g ↦ mA g || mB g), hmask_eq mH0, hmask_eq mH1]
    simp only [zero_add]
  unfold compactQuarter96Lac2KickRef
  dsimp only [UnsignedGivens.inPlaceUVStep, UnsignedGivens.PhasedStep.wrapCircuit]
  simp only [UnsignedGivens.eval_seq_mulVec, UnsignedGivens.eval_identity_mulVec,
    UnsignedGivens.evolve_TOFF_ket, UnsignedGivens.evolve_CNOT_ket]
  have hupd_eq : Function.update (Function.update β w_v (β w_v + β w_ctrl * β sub)) w_ctrl
      (Function.update β w_v (β w_v + β w_ctrl * β sub) w_ctrl +
        Function.update β w_v (β w_v + β w_ctrl * β sub) w_v) = β₁ := by
    dsimp only [β₁, u_val, v_val]; rw [hv0, zero_add, Function.update_of_ne hdk.hcv,
      Function.update_self]; congr 1; ring
  rw [hupd_eq, hk_in, Matrix.mulVec_smul, UnsignedGivens.evolve_CNOT_ket, Matrix.mulVec_smul,
    UnsignedGivens.evolve_TOFF_ket, hperm_eq, hlo_eq, hβ₁_wp, hβ₁_cat, hψ_eq]
  congr 1; apply congrArg UnsignedGivens.ket
  have hc_nr : w_ctrl ∉ Set.range rCat.wires := fun ⟨i, hi⟩ ↦ hdk.hctrl_cat i hi.symm
  have hv_nr : w_v ∉ Set.range rCat.wires := fun ⟨i, hi⟩ ↦ hdk.hv_cat i hi.symm
  have hs_nr : sub ∉ Set.range rCat.wires := fun ⟨i, hi⟩ ↦ hdk.hsub_cat i hi.symm
  let β₂ := UnsignedGivens.writeReg β₁ rCat (basisBits B y_out)
  have hβ₂_u : β₂ w_ctrl = u_val := by
    dsimp [β₂]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hc_nr, hβ₁_u]
  have hβ₂_v : β₂ w_v = v_val := by
    dsimp [β₂]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hv_nr, hβ₁_v]
  have hβ₂_sub : β₂ sub = β sub := by
    dsimp [β₂, β₁]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hs_nr,
      Function.update_of_ne hdk.hcs.symm, Function.update_of_ne hdk.hsv]
  have hrest_u : u_val + v_val = β w_ctrl := by
    dsimp [u_val, v_val]
    have hr : β w_ctrl * (1 + β sub) + β w_ctrl * β sub =
        β w_ctrl + (β w_ctrl * β sub + β w_ctrl * β sub) := by ring
    rw [hr, UnsignedGivens.zmod2_add_self, add_zero]
  have hrest_v : v_val + β w_ctrl * β sub = β w_v := by
    dsimp [v_val]; rw [UnsignedGivens.zmod2_add_self, hv0]
  change Function.update (Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v)) w_v
      (Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v) w_v +
        Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v) w_ctrl *
          Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v) sub) = _
  rw [hβ₂_u, hβ₂_v, hrest_u, Function.update_of_ne hdk.hcv.symm, Function.update_self,
    Function.update_of_ne hdk.hcs.symm, hβ₂_v, hβ₂_sub, hrest_v]; funext w
  by_cases hwv : w = w_v
  · subst hwv; rw [Function.update_self, UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hv_nr]
  · rw [Function.update_of_ne hwv]; by_cases hwc : w = w_ctrl
    · subst hwc; rw [Function.update_self, UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hc_nr]
    · rw [Function.update_of_ne hwc]; by_cases hwr : w ∈ Set.range rCat.wires
      · obtain ⟨i, rfl⟩ := hwr; dsimp [β₂]
        rw [UnsignedGivens.writeReg_apply_reg, UnsignedGivens.writeReg_apply_reg]
      · dsimp [β₂, β₁]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hwr,
          UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hwr, Function.update_of_ne hwc,
          Function.update_of_ne hwv]

/-- Exact 2-qubit kick diagonal for a quarter-phase plane (valid for all `c`). -/
noncomputable def quarter96PlaneKickDiag {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (c : Fin (2 ^ k_ctrl)) : Fin (2 ^ 2) → ℂ :=
  factorizedKickDiag 11
    (fun b₁ c' ↦ UnsignedGivens.bilinearRowLo 11 row b₁ (basisBits k_ctrl c' subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c')))
    (quarter96HighPhase mA mB mH0 mH1 selHot' subIdx) c

theorem quarter96PlaneKickDiag_unit {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl))
    (p2 : Fin (2 ^ 2)) :
    star (quarter96PlaneKickDiag row mA mB mH0 mH1 selHot' subIdx c p2) *
      quarter96PlaneKickDiag row mA mB mH0 mH1 selHot' subIdx c p2 = 1 :=
  factorizedKickDiag_unit 11 _ _ (norm_quarter96HighPhase mA mB mH0 mH1 selHot' subIdx) c p2

/-- Positive and negative quarter-phase plane unitaries on an `N`-qubit spin register. -/
noncomputable def quarter96PlanePosUnitary {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl)) :
    Unitary (2 ^ N) :=
  (GivensOps.pairAdj N p hp).embedUnitary
    (UnsignedGivens.cliffPostPos.eval *
      UnsignedGivens.phaseDiagUnitary
        (quarter96PlaneKickDiag row mA mB mH0 mH1 selHot' subIdx c)
        (quarter96PlaneKickDiag_unit row mA mB mH0 mH1 selHot' subIdx c) *
      UnsignedGivens.cliffPrePos.eval)

noncomputable def quarter96PlaneNegUnitary {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl)) :
    Unitary (2 ^ N) :=
  (GivensOps.pairAdj N p hp).embedUnitary
    (UnsignedGivens.cliffPostNeg.eval *
      UnsignedGivens.phaseDiagUnitary
        (quarter96PlaneKickDiag row mA mB mH0 mH1 selHot' subIdx c)
        (quarter96PlaneKickDiag_unit row mA mB mH0 mH1 selHot' subIdx c) *
      UnsignedGivens.cliffPreNeg.eval)

theorem ctrlMuxCatalytic_compactQuarter96PlaneKickDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    let rPair := rSpin.compose (GivensOps.pairAdj N p hp)
    let hpc := UnsignedGivens.disj_sub_ctrl hsc (GivensOps.pairAdj N p hp)
    let hac_pair := UnsignedGivens.disj_sub_cat hsc hac (GivensOps.pairAdj N p hp)
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rPair rCat
      (OneHotMux.disj_sys_cat_of hpc hac_pair) rCtrl
      (OneHotMux.disj_sysCat_ctrl_of hpc hac_pair) rWork
      (fun c ↦ UnsignedGivens.phaseDiagUnitary
        (quarter96PlaneKickDiag row mA mB mH0 mH1 selHot' subIdx c)
        (quarter96PlaneKickDiag_unit row mA mB mH0 mH1 selHot' subIdx c))
      (compactQuarter96PlaneKickDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
        rCat rWork hm hac hdisj) := by
  intro rPair hpc hac_pair
  let hdPair := compactPlaneKickDisj hd p hp rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj
  have hclean := realizesCleanRef_compactQuarter96Lac2KickDyn_widen v (by omega : d < 11) 12 11
    row mA mB mH0 mH1 (rPair 1) (rCtrl subIdx) (rWork ⟨22 - d, by omega⟩) (rCtrl.compose selHot')
    rCat (rWork.slice 0 (11 - d) (by omega)) (rWork.slice (11 - d) 11 (by omega)) (rPair 0)
    hdPair.1 hdPair.2 rWork (QRegister.mem_image rWork _ |>.mpr ⟨⟨22 - d, by omega⟩, rfl⟩)
    (UnsignedGivens.slice_image_subset rWork (by omega))
    (UnsignedGivens.slice_image_subset rWork (by omega))
    (UnsignedGivens.ne_cat_work hsc hac hdisj)
  exact ctrlMuxCatalytic_ofFactorizedKick rPair rCat (OneHotMux.disj_sys_cat_of hpc hac_pair)
    rCtrl (OneHotMux.disj_sysCat_ctrl_of hpc hac_pair) rWork _ _ hclean
    (fun b₁ c ↦ UnsignedGivens.bilinearRowLo 11 row b₁ (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (fun _ _ ↦ UnsignedGivens.bilinearRowLo_lt _ _ _ _ _)
    (quarter96HighPhase mA mB mH0 mH1 selHot' subIdx)
    (norm_quarter96HighPhase mA mB mH0 mH1 selHot' subIdx)
    (fun β h0 ↦ by
      have hk := compactQuarter96Lac2KickRef_ket_of_zero (by omega : d < 11) 12 11 row
        mA mB mH0 mH1 (rPair 1) (rCtrl subIdx) (rWork ⟨22 - d, by omega⟩) (rCtrl.compose selHot')
        rCat (rWork.slice 0 (11 - d) (by omega)) (rWork.slice (11 - d) 11 (by omega)) (rPair 0)
        hdPair.1 hdPair.2 β (h0 ⟨22 - d, by omega⟩)
        (fun _ ↦ by rw [QRegister.slice_apply]; exact h0 _)
        (fun _ ↦ by rw [QRegister.slice_apply]; exact h0 _)
      dsimp only at hk ⊢
      have hsub : β (rCtrl subIdx) = basisBits k_ctrl (UnsignedGivens.localIdx rCtrl β) subIdx :=
        (congrFun (UnsignedGivens.basisBits_symm_eq (fun j ↦ β (rCtrl j))) subIdx).symm
      have hhot : extendHot0 (fun g : Fin G' ↦ β ((rCtrl.compose selHot') g)) =
          extendHot0 (UnsignedGivens.ctrlHotBits selHot' (UnsignedGivens.localIdx rCtrl β)) :=
        congrArg extendHot0 (UnsignedGivens.compose_hot_bits_eq rCtrl selHot' β)
      have hlo_eq : UnsignedGivens.bilinearRowLo 11 row (β (rPair 1)) (β (rCtrl subIdx))
          (extendHot0 (fun g : Fin G' ↦ β ((rCtrl.compose selHot') g))) =
          UnsignedGivens.bilinearRowLo 11 row (β (rPair 1))
            (basisBits k_ctrl (UnsignedGivens.localIdx rCtrl β) subIdx)
            (extendHot0 (UnsignedGivens.ctrlHotBits selHot'
              (UnsignedGivens.localIdx rCtrl β))) := by
        rw [hsub, hhot]
      rw [hk, signedAddModPerm_congr hlo_eq]
      · simp only [quarter96HighPhase, hsub, hhot]
      · exact UnsignedGivens.bilinearRowLo_lt _ _ _ _ _)

theorem ctrlMuxCatalytic_compactQuarter96PlanePosDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (quarter96PlanePosUnitary p hp row mA mB mH0 mH1 selHot' subIdx)
      (compactQuarter96PlanePosDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
        rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_framedPlanePos_any (phaseGradientFineLow 11 3) p hp rSpin rCtrl hsc rCat rWork
    hac hdisj (ctrlMuxCatalytic_compactQuarter96PlaneKickDyn v hd p hp row mA mB mH0 mH1 rSpin
      rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)

theorem ctrlMuxCatalytic_compactQuarter96PlaneNegDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (quarter96PlaneNegUnitary p hp row mA mB mH0 mH1 selHot' subIdx)
      (compactQuarter96PlaneNegDyn v hd p hp row mA mB mH0 mH1 rSpin rCtrl hsc selHot' subIdx
        rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_framedPlaneNeg_any (phaseGradientFineLow 11 3) p hp rSpin rCtrl hsc rCat rWork
    hac hdisj (ctrlMuxCatalytic_compactQuarter96PlaneKickDyn v hd p hp row mA mB mH0 mH1 rSpin
      rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)

/-- On any one-hot control state `c` with `bitMid = 0` and derived masks,
`quarter96PlaneKickDiag` equals `genKick4 0 (2π · row g₀ b_sel / 16384)`. -/
theorem quarter96PlaneKickDiag_eq_genKick4_of_isOneHot {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt : row g₀ (decide (basisBits k_ctrl c subIdx = 1)) < 16384)
    (hmid0 : (row g₀ (decide (basisBits k_ctrl c subIdx = 1)) / 2048) % 2 = 0)
    (hmA : mA g₀ = ((row g₀ false / 4096) % 2 == 1))
    (hmB : mB g₀ = ((row g₀ true / 4096) % 2 == 1))
    (hmH0 : mH0 g₀ = ((row g₀ false / 8192) % 2 == 1))
    (hmH1 : mH1 g₀ = ((row g₀ true / 8192) % 2 == 1)) :
    let K := row g₀ (decide (basisBits k_ctrl c subIdx = 1))
    quarter96PlaneKickDiag row mA mB mH0 mH1 selHot' subIdx c =
      UnsignedGivens.genKick4 0 (2 * Real.pi * (K : ℝ) / (2 : ℝ) ^ 14) := by
  intro K
  have hmask_eval : ∀ (msk : Fin (G' + 1) → Bool),
      UnsignedGivens.maskBitSum (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) msk =
        if msk g₀ then 1 else 0 := by
    intro msk
    dsimp only [UnsignedGivens.maskBitSum]
    rw [Finset.sum_eq_single g₀]
    · cases msk g₀ <;> simp [hoh.1]
    · intro g _ hne; simp [hoh.2 g hne]
    · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
  have h_al0 : UnsignedGivens.bilinearRowLo 11 row 0 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = 0 :=
    UnsignedGivens.bilinearRowLo_zero_of_atMostOneHot _ _ _ hoh.atMostOneHot
  have h_al1 : UnsignedGivens.bilinearRowLo 11 row 1 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = K % 2048 :=
    UnsignedGivens.bilinearRowLo_one_of_isOneHot _ _ _ hoh
  let b_mid : ZMod 2 → ℕ := fun _ ↦ 0
  let b_top : ZMod 2 → ℕ := fun b₁ ↦ if b₁ = 0 then 0 else (K / 4096) % 2
  let h_half : ZMod 2 → ℕ := fun b₁ ↦ if b₁ = 0 then 0 else (K / 8192) % 2
  have hdiag := factorizedKickDiag_eq_genKick4 11
    (fun b₁ c' ↦ UnsignedGivens.bilinearRowLo 11 row b₁ (basisBits k_ctrl c' subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c')))
    (quarter96HighPhase mA mB mH0 mH1 selHot' subIdx) c b_mid b_top h_half
    (fun _ ↦ by decide)
    (fun b₁ ↦ by dsimp [b_top]; split_ifs <;> omega)
    (fun b₁ ↦ by dsimp [h_half]; split_ifs <;> omega)
    (fun b₀ b₁ ↦ by
      dsimp only [quarter96HighPhase]
      rw [hmask_eval mA, hmask_eval mB, hmask_eval (fun g ↦ mA g || mB g),
        hmask_eval mH0, hmask_eval mH1]
      have h192 : ∀ (a b h0 h1 ub vb wb : Bool), (ub && vb) = false →
          (UnsignedGivens.omega8 ^
              ((if wb then (1 : ZMod 2) else 0) + (if ub then 1 else 0) +
                (if b then 1 else 0)).val *
            UnsignedGivens.omega8 ^
              (((if wb then (1 : ZMod 2) else 0) + (if ub then 1 else 0) +
                (if b then 1 else 0)) + (if vb then 1 else 0) + (if a then 1 else 0)).val *
            UnsignedGivens.omega8 ^
              ((((if wb then (1 : ZMod 2) else 0) + (if ub then 1 else 0) +
                (if b then 1 else 0)) + (if vb then 1 else 0) + (if a then 1 else 0)) +
                (if b then 1 else 0) + (if ub then 1 else 0)).val) *
          ((-Complex.I) ^ (if ub then (1 : ZMod 2) else 0).val *
            (-Complex.I) ^ (if vb then (1 : ZMod 2) else 0).val *
            (-1 : ℂ) ^ (if wb then (1 : ZMod 2) else 0).val *
            (-1 : ℂ) ^ ((if wb then (1 : ZMod 2) else 0) * (if ub then 1 else 0)).val *
            (-1 : ℂ) ^ ((if wb then (1 : ZMod 2) else 0) * (if vb then 1 else 0)).val *
            ((-Complex.I) ^ (if (a || b) then (1 : ZMod 2) else 0).val *
              (-1 : ℂ) ^ ((if ub then (1 : ZMod 2) else 0) * (if (a || b) then 1 else 0)).val *
              (-1 : ℂ) ^ ((if vb then (1 : ZMod 2) else 0) * (if (a || b) then 1 else 0)).val *
              (-1 : ℂ) ^ ((if wb then (1 : ZMod 2) else 0) * (if (a || b) then 1 else 0)).val) *
            (-1 : ℂ) ^ ((if ub then (1 : ZMod 2) else 0) * (if h0 then 1 else 0)).val *
            (-1 : ℂ) ^ ((if vb then (1 : ZMod 2) else 0) * (if h1 then 1 else 0)).val) =
          UnsignedGivens.omega8 ^ quarterPhaseSpec a b h0 h1 ub vb wb := by
        intro a b h0 h1 ub vb wb huv
        have hspec := quarter_high_phase_eq a b h0 h1 ub vb wb huv
        have hI : (-Complex.I) = UnsignedGivens.omega8 ^ 6 := by
          simpa using neg_I_pow_eq_omega8 1
        have hm1 : (-1 : ℂ) = UnsignedGivens.omega8 ^ 4 := by
          simpa using neg_one_pow_eq_omega8 1
        rw [hI, hm1]
        simp only [← pow_mul, ← pow_add]
        apply omega8_pow_eq_of_mod_eq
        revert huv
        cases a <;> cases b <;> cases h0 <;> cases h1 <;> cases ub <;> cases vb <;> cases wb <;>
          decide
      have hspec_to_raw : ∀ (a b h0 h1 ub vb wb : Bool), (ub && vb) = false →
          UnsignedGivens.omega8 ^ quarterPhaseSpec a b h0 h1 ub vb wb =
          (-1 : ℂ) ^ bval (bitSel h0 h1 ub vb) *
            (Complex.I ^ bval (bitSel a b ub vb) *
              (-1 : ℂ) ^ ((if wb then (1 : ZMod 2) else 0).val * bval (bitSel a b ub vb))) *
            (UnsignedGivens.omega8 ^ ((((0 : ℕ) : ZMod 2) + (if wb then (1 : ZMod 2) else 0)).val) *
              (-Complex.I) ^ (if wb then (1 : ZMod 2) else 0).val) := by
        intro a b h0 h1 ub vb wb huv
        simp only [Nat.cast_zero, zero_add, I_pow_eq_omega8', neg_one_pow_eq_omega8,
          neg_I_pow_eq_omega8, ← pow_add]
        apply omega8_pow_eq_of_mod_eq
        revert huv
        cases a <;> cases b <;> cases h0 <;> cases h1 <;> cases ub <;> cases vb <;> cases wb <;>
          decide
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hbval_mod : ∀ m : ℕ, bval (m % 2 == 1) = m % 2 := by
        intro m; dsimp [bval]; by_cases h : m % 2 = 1
        · simp [h]
        · simp [h]; omega
      rcases UnsignedGivens.zmod2_eq_zero_or_one b₀ with rfl | rfl <;>
      rcases UnsignedGivens.zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases UnsignedGivens.zmod2_eq_zero_or_one (basisBits k_ctrl c subIdx) with hs | hs
      · simpa [b_mid, b_top, h_half, hs, bitSel, bval] using
          (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false false rfl).trans
            (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false false rfl)
      · simpa [b_mid, b_top, h_half, hs, bitSel, bval] using
          (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false false rfl).trans
            (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false false rfl)
      · have hK : K = row g₀ false := by dsimp [K]; rw [hs]; simp [h01]
        have hbt : bval (bitSel (mA g₀) (mB g₀) true false) = b_top 1 := by
          simp only [b_top, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.or_false,
            hK, hmA, hbval_mod]
        have hbh : bval (bitSel (mH0 g₀) (mH1 g₀) true false) = h_half 1 := by
          simp only [h_half, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.or_false,
            hK, hmH0, hbval_mod]
        have hstep := (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) true false false rfl).trans
          (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) true false false rfl)
        rw [hbt, hbh] at hstep
        simpa [b_mid, hs] using hstep
      · have hK : K = row g₀ true := by dsimp [K]; rw [hs]; simp
        have hbt : bval (bitSel (mA g₀) (mB g₀) false true) = b_top 1 := by
          simp only [b_top, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_or,
            hK, hmB, hbval_mod]
        have hbh : bval (bitSel (mH0 g₀) (mH1 g₀) false true) = h_half 1 := by
          simp only [h_half, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_or,
            hK, hmH1, hbval_mod]
        have hstep := (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false true false rfl).trans
          (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false true false rfl)
        rw [hbt, hbh] at hstep
        simpa [b_mid, hs] using hstep
      · simpa [b_mid, b_top, h_half, hs, bitSel, bval] using
          (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false true rfl).trans
            (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false true rfl)
      · simpa [b_mid, b_top, h_half, hs, bitSel, bval] using
          (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false true rfl).trans
            (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false false true rfl)
      · have hK : K = row g₀ false := by dsimp [K]; rw [hs]; simp [h01]
        have hbt : bval (bitSel (mA g₀) (mB g₀) true false) = b_top 1 := by
          simp only [b_top, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.or_false,
            hK, hmA, hbval_mod]
        have hbh : bval (bitSel (mH0 g₀) (mH1 g₀) true false) = h_half 1 := by
          simp only [h_half, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.or_false,
            hK, hmH0, hbval_mod]
        have hstep := (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) true false true rfl).trans
          (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) true false true rfl)
        rw [hbt, hbh] at hstep
        simpa [b_mid, hs] using hstep
      · have hK : K = row g₀ true := by dsimp [K]; rw [hs]; simp
        have hbt : bval (bitSel (mA g₀) (mB g₀) false true) = b_top 1 := by
          simp only [b_top, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_or,
            hK, hmB, hbval_mod]
        have hbh : bval (bitSel (mH0 g₀) (mH1 g₀) false true) = h_half 1 := by
          simp only [h_half, bitSel, h10, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_or,
            hK, hmH1, hbval_mod]
        have hstep := (h192 (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false true true rfl).trans
          (hspec_to_raw (mA g₀) (mB g₀) (mH0 g₀) (mH1 g₀) false true true rfl)
        rw [hbt, hbh] at hstep
        simpa [b_mid, hs] using hstep)
  dsimp only [quarter96PlaneKickDiag]
  rw [hdiag]
  have hK0 : UnsignedGivens.bilinearRowLo 11 row 0 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) +
      2 ^ 11 * b_mid 0 + 2 ^ 12 * b_top 0 + 2 ^ 13 * h_half 0 = 0 := by
    rw [h_al0]; simp [b_mid, b_top, h_half]
  have hK1 : UnsignedGivens.bilinearRowLo 11 row 1 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) +
      2 ^ 11 * b_mid 1 + 2 ^ 12 * b_top 1 + 2 ^ 13 * h_half 1 = K := by
    rw [h_al1]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [b_mid, b_top, h_half, h10, ↓reduceIte]
    have hd14 := nat_decomp_14bit hlt
    rw [hmid0] at hd14
    exact hd14
  simp only [hK0, hK1, Nat.cast_zero, mul_zero, zero_div]

theorem quarter96PlanePosUnitary_eq_of_isOneHot {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt : row g₀ (decide (basisBits k_ctrl c subIdx = 1)) < 16384)
    (hmid0 : (row g₀ (decide (basisBits k_ctrl c subIdx = 1)) / 2048) % 2 = 0)
    (hmA : mA g₀ = ((row g₀ false / 4096) % 2 == 1))
    (hmB : mB g₀ = ((row g₀ true / 4096) % 2 == 1))
    (hmH0 : mH0 g₀ = ((row g₀ false / 8192) % 2 == 1))
    (hmH1 : mH1 g₀ = ((row g₀ true / 8192) % 2 == 1)) :
    let K := row g₀ (decide (basisBits k_ctrl c subIdx = 1))
    quarter96PlanePosUnitary (N := N) p hp row mA mB mH0 mH1 selHot' subIdx c =
      (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.genGivensPosUnitary 0 (2 * Real.pi * (K : ℝ) / (2 : ℝ) ^ 14)) := by
  intro K
  have hdiag := quarter96PlaneKickDiag_eq_genKick4_of_isOneHot row mA mB mH0 mH1 selHot' subIdx
    hoh hlt hmid0 hmA hmB hmH0 hmH1
  dsimp only [quarter96PlanePosUnitary, UnsignedGivens.genGivensPosUnitary]
  congr 1; apply Subtype.ext
  simp only [Submonoid.coe_mul]
  congr 2; congr 1
  apply Subtype.ext; funext i j; simp [UnsignedGivens.phaseDiagUnitary, hdiag]; rfl

theorem quarter96PlaneNegUnitary_eq_of_isOneHot {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt : row g₀ (decide (basisBits k_ctrl c subIdx = 1)) < 16384)
    (hmid0 : (row g₀ (decide (basisBits k_ctrl c subIdx = 1)) / 2048) % 2 = 0)
    (hmA : mA g₀ = ((row g₀ false / 4096) % 2 == 1))
    (hmB : mB g₀ = ((row g₀ true / 4096) % 2 == 1))
    (hmH0 : mH0 g₀ = ((row g₀ false / 8192) % 2 == 1))
    (hmH1 : mH1 g₀ = ((row g₀ true / 8192) % 2 == 1)) :
    let K := row g₀ (decide (basisBits k_ctrl c subIdx = 1))
    quarter96PlaneNegUnitary (N := N) p hp row mA mB mH0 mH1 selHot' subIdx c =
      (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.genGivensNegUnitary 0 (2 * Real.pi * (K : ℝ) / (2 : ℝ) ^ 14)) := by
  intro K
  have hdiag := quarter96PlaneKickDiag_eq_genKick4_of_isOneHot row mA mB mH0 mH1 selHot' subIdx
    hoh hlt hmid0 hmA hmB hmH0 hmH1
  dsimp only [quarter96PlaneNegUnitary, UnsignedGivens.genGivensNegUnitary]
  congr 1; apply Subtype.ext
  simp only [Submonoid.coe_mul]
  congr 2; congr 1
  apply Subtype.ext; funext i j; simp [UnsignedGivens.phaseDiagUnitary, hdiag]; rfl

/-! ## 4. `0 T` Half-Turn Upgrade for the `2` Fallback Planes (`p = 50, 56`) -/

/-- `0 T`, `0 TOFF` Clifford half-turn `(-1)^(u·mH0 + v·mH1)` using clean `c0 = rC 0`. -/
def halfTurnMaskCircuit {n G' : ℕ} (u w_v c0 : Wire n) (rHot' : QRegister G' n)
    (mH0 mH1 : Fin (G' + 1) → Bool)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) : Circuit n :=
  maskCzCircuit u c0 rHot' mH0 huc hhc ;;ᶜ maskCzCircuit w_v c0 rHot' mH1 hvc hhc

@[simp] theorem count_halfTurnMaskCircuit_t {n G' : ℕ} (u w_v c0 : Wire n) (rHot' : QRegister G' n)
    (mH0 mH1 : Fin (G' + 1) → Bool) (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (halfTurnMaskCircuit u w_v c0 rHot' mH0 mH1 huc hvc hhc).count .T = 0 := by
  simp [halfTurnMaskCircuit]

@[simp] theorem count_halfTurnMaskCircuit_toff {n G' : ℕ} (u w_v c0 : Wire n)
    (rHot' : QRegister G' n) (mH0 mH1 : Fin (G' + 1) → Bool)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (halfTurnMaskCircuit u w_v c0 rHot' mH0 mH1 huc hvc hhc).count .TOFF = 0 := by
  simp [halfTurnMaskCircuit]

theorem phasedPerm_halfTurnMaskCircuit {n G' : ℕ} (u w_v c0 : Wire n) (rHot' : QRegister G' n)
    (mH0 mH1 : Fin (G' + 1) → Bool) (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    UnsignedGivens.PhasedPerm (halfTurnMaskCircuit u w_v c0 rHot' mH0 mH1 huc hvc hhc)
      (fun γ ↦
        (-1 : ℂ) ^ (γ u * (γ c0 + affineMaskBit rHot' mH0 γ)).val *
        (-1 : ℂ) ^ (γ w_v * (γ c0 + affineMaskBit rHot' mH1 γ)).val) id := by
  have h1 := phasedPerm_maskCzCircuit u c0 rHot' mH0 huc hhc
  have h2 := phasedPerm_maskCzCircuit w_v c0 rHot' mH1 hvc hhc
  intro γ
  simpa only [halfTurnMaskCircuit, Function.comp_apply, id_eq] using (h1.seq h2) γ

/-- `14`-bit `Lac = 2` raw kick with `0 T` half-turn (`8 * B + 10 + 4 * d` `T`, `0 TOFF`). -/
def compactLac2HalfTurnRawKickDyn {Var : Type} {n B d G' : ℕ} (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    DynamicCircuit Var n :=
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let c0 := rC ⟨0, by omega⟩
  .seq (.circuit (halfTurnMaskCircuit u w_v c0 rHot' mH0 mH1
      (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩) (fun g ↦ hh_C g ⟨0, by omega⟩)))
    (compactRawUnsignedPhaseKickDyn v hdB rCat rASh rC w_p hd bs)

def compactLac2HalfTurnRawKickRef {n B d G' : ℕ} (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    Circuit n :=
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let c0 := rC ⟨0, by omega⟩
  halfTurnMaskCircuit u w_v c0 rHot' mH0 mH1
      (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩) (fun g ↦ hh_C g ⟨0, by omega⟩) ;;ᶜ
    compactRawUnsignedPhaseKickRef hdB rCat rASh rC w_p hd bs

/-- `14`-bit `Lac = 2` kick wrapped in `inPlaceUVStep` (`8 * B + 14 + 4 * d` `T`, `0 TOFF`). -/
def compactLac2HalfTurnKickDyn {Var : Type} {n B d G' : ℕ} (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    DynamicCircuit Var n :=
  (UnsignedGivens.inPlaceUVStep w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv).wrapDynamic v
    (compactLac2HalfTurnRawKickDyn v hdB idxTop idxMid row mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd
      hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp hdk.hctrl_cat hdk.hv_cat
      hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C)

def compactLac2HalfTurnKickRef {n B d G' : ℕ} (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    Circuit n :=
  (UnsignedGivens.inPlaceUVStep w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv).wrapCircuit
    (compactLac2HalfTurnRawKickRef hdB idxTop idxMid row mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd
      hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp hdk.hctrl_cat hdk.hv_cat
      hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C)

@[simp] theorem count_compactLac2HalfTurnKickDyn_toff {Var : Type} {n B d G' : ℕ} (v : Var)
    (hdB : d < B) (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mH0 mH1 : Fin (G' + 1) → Bool) (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    (compactLac2HalfTurnKickDyn v hdB idxTop idxMid row mH0 mH1 w_ctrl sub w_v rHot'
      rCat rASh rC w_p hd hdk).count .TOFF = 0 := by
  unfold compactLac2HalfTurnKickDyn compactLac2HalfTurnRawKickDyn
  rw [UnsignedGivens.PhasedStep.count_wrapDynamic_toff _ _ _
    (UnsignedGivens.isCliffordWrapper_inPlaceUVStep _ _ _ _ _ _)]
  simp [DynamicCircuit.count, count_compactRawUnsignedPhaseKickDyn_toff]

@[simp] theorem count_compactLac2HalfTurnKickDyn_t {Var : Type} {n B d G' : ℕ} (v : Var)
    (hdB : d < B) (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mH0 mH1 : Fin (G' + 1) → Bool) (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    (compactLac2HalfTurnKickDyn v hdB idxTop idxMid row mH0 mH1 w_ctrl sub w_v rHot'
      rCat rASh rC w_p hd hdk).count .T = 8 * B + 14 + 4 * d := by
  unfold compactLac2HalfTurnKickDyn compactLac2HalfTurnRawKickDyn
  rw [UnsignedGivens.PhasedStep.count_wrapDynamic_t _ _ _
    (UnsignedGivens.isCliffordWrapper_inPlaceUVStep _ _ _ _ _ _)]
  simp only [DynamicCircuit.count, count_halfTurnMaskCircuit_t,
    count_compactRawUnsignedPhaseKickDyn_t, zero_add]
  omega

theorem compactLac2HalfTurnRawKickRef_phasedPerm {n B d G' : ℕ} (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    ∃ (φ : BitAssignment n → ℂ) (f : BitAssignment n → BitAssignment n),
      UnsignedGivens.PhasedPerm
        (compactLac2HalfTurnRawKickRef hdB idxTop idxMid row mH0 mH1 u w_v rHot'
          rCat rASh rC w_p hd huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat
          hu_A hv_A hh_A hu_C hv_C hh_C)
        φ f ∧ ∀ β (w : Wire n), w ∉ rCat.image → f β w = β w := by
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  obtain ⟨_, f, hp_in, hfix_in⟩ :=
    compactRawUnsignedPhaseKickRef_phasedPerm hdB rCat rASh rC w_p hd bs
  have hpHT := phasedPerm_halfTurnMaskCircuit u w_v (rC ⟨0, by omega⟩) rHot' mH0 mH1
    (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩) (fun g ↦ hh_C g ⟨0, by omega⟩)
  exact ⟨_, f, hpHT.seq hp_in, hfix_in⟩

theorem realizesCleanRef_compactLac2HalfTurnRawKickDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n B d G' : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hdB : d < B) (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mH0 mH1 : Fin (G' + 1) → Bool) (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    UnsignedGivens.RealizesCleanRef (rASh.concat rC hd.disj_A_C)
      (compactLac2HalfTurnRawKickRef hdB idxTop idxMid row mH0 mH1 u w_v rHot'
        rCat rASh rC w_p hd huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat
        hu_A hv_A hh_A hu_C hv_C hh_C)
      (compactLac2HalfTurnRawKickDyn v hdB idxTop idxMid row mH0 mH1 u w_v rHot'
        rCat rASh rC w_p hd huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat
        hu_A hv_A hh_A hu_C hv_C hh_C) := by
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let cHT := halfTurnMaskCircuit u w_v (rC ⟨0, by omega⟩) rHot' mH0 mH1
    (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩) (fun g ↦ hh_C g ⟨0, by omega⟩)
  have hpHT := phasedPerm_halfTurnMaskCircuit u w_v (rC ⟨0, by omega⟩) rHot' mH0 mH1
    (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩) (fun g ↦ hh_C g ⟨0, by omega⟩)
  have hclHT := UnsignedGivens.cleanProjector_of_phasedPerm_fix (rASh.concat rC hd.disj_A_C) cHT
    hpHT fun _ _ h ↦ h
  exact (UnsignedGivens.RealizesCleanRef.of_circuit (Var := Var) _ cHT hclHT).seq
    (realizesCleanRef_compactRawUnsignedPhaseKickDyn v hdB rCat rASh rC w_p hd bs)

theorem compactLac2HalfTurnKickRef_phasedPerm {n B d G' : ℕ} (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    ∃ (φ : BitAssignment n → ℂ) (f : BitAssignment n → BitAssignment n),
      UnsignedGivens.PhasedPerm
        (compactLac2HalfTurnKickRef hdB idxTop idxMid row mH0 mH1 w_ctrl sub w_v rHot'
          rCat rASh rC w_p hd hdk)
        φ f ∧ ∀ β (w : Wire n), w ∉ rCat.image → f β w = β w := by
  obtain ⟨_, _, hp_in, hfix_in⟩ :=
    compactLac2HalfTurnRawKickRef_phasedPerm hdB idxTop idxMid row mH0 mH1 w_ctrl w_v rHot'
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

theorem realizesCleanRef_compactLac2HalfTurnKickDyn_widen
    {Var : Type} [Fintype Var] [DecidableEq Var] {n B d G' m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hdB : d < B) (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mH0 mH1 : Fin (G' + 1) → Bool) (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p)
    (rWork : QRegister m n) (hv_mem : w_v ∈ rWork.image) (hA_sub : rASh.image ⊆ rWork.image)
    (hC_sub : rC.image ⊆ rWork.image) (hcat_work : ∀ (i : Fin B) (j : Fin m), rCat i ≠ rWork j) :
    UnsignedGivens.RealizesCleanRef rWork
      (compactLac2HalfTurnKickRef hdB idxTop idxMid row mH0 mH1 w_ctrl sub w_v rHot'
        rCat rASh rC w_p hd hdk)
      (compactLac2HalfTurnKickDyn v hdB idxTop idxMid row mH0 mH1 w_ctrl sub w_v rHot'
        rCat rASh rC w_p hd hdk) := by
  let sUV := UnsignedGivens.inPlaceUVStep w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv
  let rRest := rASh.concat rC hd.disj_A_C
  obtain ⟨_, _, hp_in, hfix_in⟩ :=
    compactLac2HalfTurnRawKickRef_phasedPerm hdB idxTop idxMid row mH0 mH1 w_ctrl w_v rHot'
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
  obtain ⟨_, _, hp_all, hfix_all⟩ := compactLac2HalfTurnKickRef_phasedPerm hdB idxTop idxMid
    row mH0 mH1 w_ctrl sub w_v rHot' rCat rASh rC w_p hd hdk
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
    (realizesCleanRef_compactLac2HalfTurnRawKickDyn v hdB idxTop idxMid row mH0 mH1 w_ctrl w_v
      rHot' rCat rASh rC w_p hd hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp
      hdk.hctrl_cat hdk.hv_cat hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C
      hdk.hh_C)
    hcl_tot).widenImage hsub_tot hcl_wrk

/-- High phase factor of a fallback plane (`p = 50, 56`) with `0 T` half-turn. -/
noncomputable def lac2HalfTurnHighPhase {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (b₀ b₁ : ZMod 2) (c : Fin (2 ^ k_ctrl)) : ℂ :=
  let s := basisBits k_ctrl c subIdx
  let u := b₁ * (1 + s)
  let v := b₁ * s
  let hbits := extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)
  let b_mid := UnsignedGivens.bilinearRowBit 11 row b₁ s hbits
  let b_top := UnsignedGivens.bilinearRowBit 12 row b₁ s hbits
  let bH0 := UnsignedGivens.maskBitSum hbits mH0
  let bH1 := UnsignedGivens.maskBitSum hbits mH1
  (-1 : ℂ) ^ (u * bH0).val * (-1 : ℂ) ^ (v * bH1).val *
    ((Complex.I ^ b_top * (-1 : ℂ) ^ (b₀.val * b_top)) *
      (UnsignedGivens.omega8 ^ ((((b_mid : ℕ) : ZMod 2) + b₀).val) * (-Complex.I) ^ b₀.val))

theorem norm_lac2HalfTurnHighPhase {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    (b₀ b₁ : ZMod 2) (c : Fin (2 ^ k_ctrl)) :
    ‖lac2HalfTurnHighPhase row mH0 mH1 selHot' subIdx b₀ b₁ c‖ = 1 := by
  dsimp only [lac2HalfTurnHighPhase]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, norm_one, norm_omega8_local,
    one_pow, mul_one]

theorem compactLac2HalfTurnKickRef_ket_of_zero {n B d G' : ℕ} (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p)
    (β : BitAssignment n) (hv0 : β w_v = 0)
    (hA0 : ∀ i : Fin (B - d), β (rASh i) = 0) (hC0 : ∀ j : Fin B, β (rC j) = 0) :
    let u_val := β w_ctrl * (1 + β sub)
    let v_val := β w_ctrl * β sub
    let hbits := extendHot0 (fun g : Fin G' ↦ β (rHot' g))
    let a_lo := UnsignedGivens.bilinearRowLo B row (β w_ctrl) (β sub) hbits
    let b_mid := UnsignedGivens.bilinearRowBit idxMid row (β w_ctrl) (β sub) hbits
    let b_top := UnsignedGivens.bilinearRowBit idxTop row (β w_ctrl) (β sub) hbits
    let y := UnsignedGivens.localIdx rCat β
    let y_out := UnsignedGivens.signedAddModPerm B a_lo
      (UnsignedGivens.bilinearRowLo_lt B row (β w_ctrl) (β sub) hbits) (β w_p) y
    let bH0 := UnsignedGivens.maskBitSum hbits mH0
    let bH1 := UnsignedGivens.maskBitSum hbits mH1
    (compactLac2HalfTurnKickRef hdB idxTop idxMid row mH0 mH1 w_ctrl sub w_v rHot'
      rCat rASh rC w_p hd hdk).eval.1.mulVec (UnsignedGivens.ket β) =
      ((-1 : ℂ) ^ (u_val * bH0).val * (-1 : ℂ) ^ (v_val * bH1).val *
        ((Complex.I ^ b_top * (-1 : ℂ) ^ ((β w_p).val * b_top)) *
          (UnsignedGivens.omega8 ^ ((((b_mid : ℕ) : ZMod 2) + β w_p).val) *
            (-Complex.I) ^ (β w_p).val)) *
        UnsignedGivens.omega8 ^ ((((loCarry B a_lo (β w_p) y : ℕ) : ZMod 2) + β w_p).val)) •
        UnsignedGivens.ket (UnsignedGivens.writeReg β rCat (basisBits B y_out)) := by
  intro u_val v_val hbits a_lo b_mid b_top y y_out bH0 bH1
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row w_ctrl w_v rHot' rCat rASh rC w_p
    hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp hdk.hctrl_cat hdk.hv_cat
    hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C
  let β₁ := Function.update (Function.update β w_v v_val) w_ctrl u_val
  have hβ₁_A0 (i : Fin (B - d)) : β₁ (rASh i) = 0 := by
    dsimp [β₁]; rw [Function.update_of_ne (hdk.hctrl_A i).symm,
      Function.update_of_ne (hdk.hv_A i).symm, hA0 i]
  have hβ₁_C0 (j : Fin B) : β₁ (rC j) = 0 := by
    dsimp [β₁]; rw [Function.update_of_ne (hdk.hctrl_C j).symm,
      Function.update_of_ne (hdk.hv_C j).symm, hC0 j]
  have hβ₁_wp : β₁ w_p = β w_p := by
    dsimp [β₁]; rw [Function.update_of_ne hdk.hctrl_wp.symm, Function.update_of_ne hdk.hv_wp.symm]
  have hβ₁_cat : UnsignedGivens.localIdx rCat β₁ = y := by
    apply (basisBits B).injective; funext i
    rw [UnsignedGivens.basisBits_symm_eq, UnsignedGivens.basisBits_symm_eq]; dsimp [β₁]
    rw [Function.update_of_ne (hdk.hctrl_cat i).symm, Function.update_of_ne (hdk.hv_cat i).symm]
  have hβ₁_u : β₁ w_ctrl = u_val := Function.update_self _ _ _
  have hβ₁_v : β₁ w_v = v_val := by
    dsimp [β₁]; rw [Function.update_of_ne hdk.hcv.symm, Function.update_self]
  have hβ₁_hot : extendHot0 (fun g : Fin G' ↦ β₁ (rHot' g)) = hbits :=
    congrArg extendHot0 (funext fun g ↦ by
      dsimp [β₁]; rw [Function.update_of_ne (hdk.hh_ctrl g), Function.update_of_ne (hdk.hh_v g)])
  have hpHT := phasedPerm_halfTurnMaskCircuit w_ctrl w_v (rC ⟨0, by omega⟩) rHot' mH0 mH1
    (hdk.hctrl_C ⟨0, by omega⟩) (hdk.hv_C ⟨0, by omega⟩) (fun g ↦ hdk.hh_C g ⟨0, by omega⟩)
  have hk_raw := compactRawUnsignedPhaseKickRef_ket_of_zero hdB rCat rASh rC w_p hd bs β₁ hβ₁_A0
    hβ₁_C0
  dsimp only at hk_raw
  have hlo_eq : UnsignedGivens.bitSeqVal (bs.bitLo β₁) = a_lo := by
    dsimp [bs, compactAffineTableBitSteps, a_lo, UnsignedGivens.bilinearRowLo]; congr 1; funext j
    rw [hβ₁_u, hβ₁_v, hβ₁_hot]
  have hmid_eq : (bs.bitMid β₁).val = b_mid := by
    dsimp [bs, compactAffineTableBitSteps, b_mid, UnsignedGivens.bilinearRowBit]
    rw [hβ₁_u, hβ₁_v, hβ₁_hot]
  have htop_eq : (bs.bitTop β₁).val = b_top := by
    dsimp [bs, compactAffineTableBitSteps, b_top, UnsignedGivens.bilinearRowBit]
    rw [hβ₁_u, hβ₁_v, hβ₁_hot]
  have hperm_eq :
      UnsignedGivens.signedAddModPerm B (UnsignedGivens.bitSeqVal (bs.bitLo β₁))
        (UnsignedGivens.bitSeqVal_lt _) (β₁ w_p) (UnsignedGivens.localIdx rCat β₁) = y_out := by
    dsimp only [y_out]; rw [signedAddModPerm_congr hlo_eq, hβ₁_wp, hβ₁_cat]
  have hmask_eq : ∀ msk, affineMaskBit rHot' msk β₁ = UnsignedGivens.maskBitSum hbits msk := by
    intro msk; rw [affineMaskBit_eq_maskBitSum_extendHot0, hβ₁_hot]
  have hk_in : (compactLac2HalfTurnRawKickRef hdB idxTop idxMid row mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp
      hdk.hctrl_cat hdk.hv_cat hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C
      hdk.hh_C).eval.1.mulVec (UnsignedGivens.ket β₁) =
      ((-1 : ℂ) ^ (u_val * bH0).val * (-1 : ℂ) ^ (v_val * bH1).val *
        ((Complex.I ^ b_top * (-1 : ℂ) ^ ((β w_p).val * b_top)) *
          (UnsignedGivens.omega8 ^ ((((b_mid : ℕ) : ZMod 2) + β w_p).val) *
            (-Complex.I) ^ (β w_p).val)) *
        UnsignedGivens.omega8 ^ ((((loCarry B a_lo (β w_p) y : ℕ) : ZMod 2) + β w_p).val)) •
        UnsignedGivens.ket (UnsignedGivens.writeReg β₁ rCat (basisBits B y_out)) := by
    unfold compactLac2HalfTurnRawKickRef
    dsimp only
    rw [UnsignedGivens.eval_seq_mulVec, hpHT β₁]
    dsimp only [id_eq]
    rw [Matrix.mulVec_smul]
    erw [hk_raw]
    rw [smul_smul, hperm_eq, hlo_eq, hmid_eq, htop_eq, hβ₁_wp, hβ₁_cat,
      hβ₁_u, hβ₁_v, hβ₁_C0 ⟨0, by omega⟩, hmask_eq mH0, hmask_eq mH1]
    simp only [zero_add, UnsignedGivens.rawPhaseStepVal, loCarry]
    congr 1; ring
  unfold compactLac2HalfTurnKickRef
  dsimp only [UnsignedGivens.inPlaceUVStep, UnsignedGivens.PhasedStep.wrapCircuit]
  simp only [UnsignedGivens.eval_seq_mulVec, UnsignedGivens.eval_identity_mulVec,
    UnsignedGivens.evolve_TOFF_ket, UnsignedGivens.evolve_CNOT_ket]
  have hupd_eq : Function.update (Function.update β w_v (β w_v + β w_ctrl * β sub)) w_ctrl
      (Function.update β w_v (β w_v + β w_ctrl * β sub) w_ctrl +
        Function.update β w_v (β w_v + β w_ctrl * β sub) w_v) = β₁ := by
    dsimp only [β₁, u_val, v_val]; rw [hv0, zero_add, Function.update_of_ne hdk.hcv,
      Function.update_self]; congr 1; ring
  rw [hupd_eq, hk_in, Matrix.mulVec_smul, UnsignedGivens.evolve_CNOT_ket, Matrix.mulVec_smul,
    UnsignedGivens.evolve_TOFF_ket]
  congr 1; apply congrArg UnsignedGivens.ket
  have hc_nr : w_ctrl ∉ Set.range rCat.wires := fun ⟨i, hi⟩ ↦ hdk.hctrl_cat i hi.symm
  have hv_nr : w_v ∉ Set.range rCat.wires := fun ⟨i, hi⟩ ↦ hdk.hv_cat i hi.symm
  have hs_nr : sub ∉ Set.range rCat.wires := fun ⟨i, hi⟩ ↦ hdk.hsub_cat i hi.symm
  let β₂ := UnsignedGivens.writeReg β₁ rCat (basisBits B y_out)
  have hβ₂_u : β₂ w_ctrl = u_val := by
    dsimp [β₂]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hc_nr, hβ₁_u]
  have hβ₂_v : β₂ w_v = v_val := by
    dsimp [β₂]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hv_nr, hβ₁_v]
  have hβ₂_sub : β₂ sub = β sub := by
    dsimp [β₂, β₁]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hs_nr,
      Function.update_of_ne hdk.hcs.symm, Function.update_of_ne hdk.hsv]
  have hrest_u : u_val + v_val = β w_ctrl := by
    dsimp [u_val, v_val]
    have hr : β w_ctrl * (1 + β sub) + β w_ctrl * β sub =
        β w_ctrl + (β w_ctrl * β sub + β w_ctrl * β sub) := by ring
    rw [hr, UnsignedGivens.zmod2_add_self, add_zero]
  have hrest_v : v_val + β w_ctrl * β sub = β w_v := by
    dsimp [v_val]; rw [UnsignedGivens.zmod2_add_self, hv0]
  change Function.update (Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v)) w_v
      (Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v) w_v +
        Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v) w_ctrl *
          Function.update β₂ w_ctrl (β₂ w_ctrl + β₂ w_v) sub) = _
  rw [hβ₂_u, hβ₂_v, hrest_u, Function.update_of_ne hdk.hcv.symm, Function.update_self,
    Function.update_of_ne hdk.hcs.symm, hβ₂_v, hβ₂_sub, hrest_v]; funext w
  by_cases hwv : w = w_v
  · subst hwv; rw [Function.update_self, UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hv_nr]
  · rw [Function.update_of_ne hwv]; by_cases hwc : w = w_ctrl
    · subst hwc; rw [Function.update_self, UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hc_nr]
    · rw [Function.update_of_ne hwc]; by_cases hwr : w ∈ Set.range rCat.wires
      · obtain ⟨i, rfl⟩ := hwr; dsimp [β₂]
        rw [UnsignedGivens.writeReg_apply_reg, UnsignedGivens.writeReg_apply_reg]
      · dsimp [β₂, β₁]; rw [UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hwr,
          UnsignedGivens.writeReg_apply_of_not_mem _ _ _ _ hwr, Function.update_of_ne hwc,
          Function.update_of_ne hwv]

/-- Drop-in `14`-bit fallback Givens plane kick (`102 + 4 * d` `T`, `0 TOFF`). -/
def compactLac2HalfTurnPlaneKickDyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  let hdPair := compactPlaneKickDisj hd p hp rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj
  let rPair := rSpin.compose (GivensOps.pairAdj N p hp)
  compactLac2HalfTurnKickDyn v (by omega : d < 11) 12 11 row mH0 mH1
    (rPair 1) (rCtrl subIdx) (rWork ⟨22 - d, by omega⟩) (rCtrl.compose selHot') rCat
    (rWork.slice 0 (11 - d) (by omega)) (rWork.slice (11 - d) 11 (by omega)) (rPair 0)
    hdPair.1 hdPair.2

def compactLac2HalfTurnPlanePosDyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  UnsignedGivens.framedPlanePosDyn p hp rSpin
    (compactLac2HalfTurnPlaneKickDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat
      rWork hm hac hdisj)

def compactLac2HalfTurnPlaneNegDyn {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10)
    (p : ℕ) (hp : p + 1 < N) (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    DynamicCircuit Var n :=
  UnsignedGivens.framedPlaneNegDyn p hp rSpin
    (compactLac2HalfTurnPlaneKickDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat
      rWork hm hac hdisj)

@[simp] theorem count_compactLac2HalfTurnPlanePosDyn_toff {Var : Type} {n N k_ctrl G' d m : ℕ}
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactLac2HalfTurnPlanePosDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat
      rWork hm hac hdisj).count .TOFF = 0 := by
  rw [compactLac2HalfTurnPlanePosDyn, UnsignedGivens.count_framedPlanePosDyn_toff]
  simp [compactLac2HalfTurnPlaneKickDyn]

@[simp] theorem count_compactLac2HalfTurnPlaneNegDyn_toff {Var : Type} {n N k_ctrl G' d m : ℕ}
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactLac2HalfTurnPlaneNegDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat
      rWork hm hac hdisj).count .TOFF = 0 := by
  rw [compactLac2HalfTurnPlaneNegDyn, UnsignedGivens.count_framedPlaneNegDyn_toff]
  simp [compactLac2HalfTurnPlaneKickDyn]

@[simp] theorem count_compactLac2HalfTurnPlanePosDyn_t {Var : Type} {n N k_ctrl G' d m : ℕ}
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactLac2HalfTurnPlanePosDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat
      rWork hm hac hdisj).count .T = 102 + 4 * d := by
  rw [compactLac2HalfTurnPlanePosDyn, UnsignedGivens.count_framedPlanePosDyn_t]
  simp [compactLac2HalfTurnPlaneKickDyn]

@[simp] theorem count_compactLac2HalfTurnPlaneNegDyn_t {Var : Type} {n N k_ctrl G' d m : ℕ}
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (compactLac2HalfTurnPlaneNegDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx rCat
      rWork hm hac hdisj).count .T = 102 + 4 * d := by
  rw [compactLac2HalfTurnPlaneNegDyn, UnsignedGivens.count_framedPlaneNegDyn_t]
  simp [compactLac2HalfTurnPlaneKickDyn]

noncomputable def lac2HalfTurnPlaneKickDiag {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl)) :
    Fin (2 ^ 2) → ℂ :=
  factorizedKickDiag 11
    (fun b₁ c' ↦ UnsignedGivens.bilinearRowLo 11 row b₁ (basisBits k_ctrl c' subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c')))
    (lac2HalfTurnHighPhase row mH0 mH1 selHot' subIdx) c

theorem lac2HalfTurnPlaneKickDiag_unit {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl))
    (p2 : Fin (2 ^ 2)) :
    star (lac2HalfTurnPlaneKickDiag row mH0 mH1 selHot' subIdx c p2) *
      lac2HalfTurnPlaneKickDiag row mH0 mH1 selHot' subIdx c p2 = 1 :=
  factorizedKickDiag_unit 11 _ _ (norm_lac2HalfTurnHighPhase row mH0 mH1 selHot' subIdx) c p2

noncomputable def lac2HalfTurnPlanePosUnitary {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl)) :
    Unitary (2 ^ N) :=
  (GivensOps.pairAdj N p hp).embedUnitary
    (UnsignedGivens.cliffPostPos.eval *
      UnsignedGivens.phaseDiagUnitary
        (lac2HalfTurnPlaneKickDiag row mH0 mH1 selHot' subIdx c)
        (lac2HalfTurnPlaneKickDiag_unit row mH0 mH1 selHot' subIdx c) *
      UnsignedGivens.cliffPrePos.eval)

noncomputable def lac2HalfTurnPlaneNegUnitary {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl)) :
    Unitary (2 ^ N) :=
  (GivensOps.pairAdj N p hp).embedUnitary
    (UnsignedGivens.cliffPostNeg.eval *
      UnsignedGivens.phaseDiagUnitary
        (lac2HalfTurnPlaneKickDiag row mH0 mH1 selHot' subIdx c)
        (lac2HalfTurnPlaneKickDiag_unit row mH0 mH1 selHot' subIdx c) *
      UnsignedGivens.cliffPreNeg.eval)

theorem ctrlMuxCatalytic_compactLac2HalfTurnPlaneKickDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    let rPair := rSpin.compose (GivensOps.pairAdj N p hp)
    let hpc := UnsignedGivens.disj_sub_ctrl hsc (GivensOps.pairAdj N p hp)
    let hac_pair := UnsignedGivens.disj_sub_cat hsc hac (GivensOps.pairAdj N p hp)
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rPair rCat
      (OneHotMux.disj_sys_cat_of hpc hac_pair) rCtrl
      (OneHotMux.disj_sysCat_ctrl_of hpc hac_pair) rWork
      (fun c ↦ UnsignedGivens.phaseDiagUnitary
        (lac2HalfTurnPlaneKickDiag row mH0 mH1 selHot' subIdx c)
        (lac2HalfTurnPlaneKickDiag_unit row mH0 mH1 selHot' subIdx c))
      (compactLac2HalfTurnPlaneKickDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx
        rCat rWork hm hac hdisj) := by
  intro rPair hpc hac_pair
  let hdPair := compactPlaneKickDisj hd p hp rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj
  have hclean := realizesCleanRef_compactLac2HalfTurnKickDyn_widen v (by omega : d < 11) 12 11
    row mH0 mH1 (rPair 1) (rCtrl subIdx) (rWork ⟨22 - d, by omega⟩) (rCtrl.compose selHot')
    rCat (rWork.slice 0 (11 - d) (by omega)) (rWork.slice (11 - d) 11 (by omega)) (rPair 0)
    hdPair.1 hdPair.2 rWork (QRegister.mem_image rWork _ |>.mpr ⟨⟨22 - d, by omega⟩, rfl⟩)
    (UnsignedGivens.slice_image_subset rWork (by omega))
    (UnsignedGivens.slice_image_subset rWork (by omega))
    (UnsignedGivens.ne_cat_work hsc hac hdisj)
  exact ctrlMuxCatalytic_ofFactorizedKick rPair rCat (OneHotMux.disj_sys_cat_of hpc hac_pair)
    rCtrl (OneHotMux.disj_sysCat_ctrl_of hpc hac_pair) rWork _ _ hclean
    (fun b₁ c ↦ UnsignedGivens.bilinearRowLo 11 row b₁ (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (fun _ _ ↦ UnsignedGivens.bilinearRowLo_lt _ _ _ _ _)
    (lac2HalfTurnHighPhase row mH0 mH1 selHot' subIdx)
    (norm_lac2HalfTurnHighPhase row mH0 mH1 selHot' subIdx)
    (fun β h0 ↦ by
      have hk := compactLac2HalfTurnKickRef_ket_of_zero (by omega : d < 11) 12 11 row
        mH0 mH1 (rPair 1) (rCtrl subIdx) (rWork ⟨22 - d, by omega⟩) (rCtrl.compose selHot')
        rCat (rWork.slice 0 (11 - d) (by omega)) (rWork.slice (11 - d) 11 (by omega)) (rPair 0)
        hdPair.1 hdPair.2 β (h0 ⟨22 - d, by omega⟩)
        (fun _ ↦ by rw [QRegister.slice_apply]; exact h0 _)
        (fun _ ↦ by rw [QRegister.slice_apply]; exact h0 _)
      dsimp only at hk ⊢
      have hsub : β (rCtrl subIdx) = basisBits k_ctrl (UnsignedGivens.localIdx rCtrl β) subIdx :=
        (congrFun (UnsignedGivens.basisBits_symm_eq (fun j ↦ β (rCtrl j))) subIdx).symm
      have hhot : extendHot0 (fun g : Fin G' ↦ β ((rCtrl.compose selHot') g)) =
          extendHot0 (UnsignedGivens.ctrlHotBits selHot' (UnsignedGivens.localIdx rCtrl β)) :=
        congrArg extendHot0 (UnsignedGivens.compose_hot_bits_eq rCtrl selHot' β)
      have hlo_eq : UnsignedGivens.bilinearRowLo 11 row (β (rPair 1)) (β (rCtrl subIdx))
          (extendHot0 (fun g : Fin G' ↦ β ((rCtrl.compose selHot') g))) =
          UnsignedGivens.bilinearRowLo 11 row (β (rPair 1))
            (basisBits k_ctrl (UnsignedGivens.localIdx rCtrl β) subIdx)
            (extendHot0 (UnsignedGivens.ctrlHotBits selHot'
              (UnsignedGivens.localIdx rCtrl β))) := by
        rw [hsub, hhot]
      rw [hk, signedAddModPerm_congr hlo_eq]
      · simp only [lac2HalfTurnHighPhase, hsub, hhot]
      · exact UnsignedGivens.bilinearRowLo_lt _ _ _ _ _)

theorem ctrlMuxCatalytic_compactLac2HalfTurnPlanePosDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (lac2HalfTurnPlanePosUnitary p hp row mH0 mH1 selHot' subIdx)
      (compactLac2HalfTurnPlanePosDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx
        rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_framedPlanePos_any (phaseGradientFineLow 11 3) p hp rSpin rCtrl hsc rCat rWork
    hac hdisj (ctrlMuxCatalytic_compactLac2HalfTurnPlaneKickDyn v hd p hp row mH0 mH1 rSpin
      rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)

theorem ctrlMuxCatalytic_compactLac2HalfTurnPlaneNegDyn
    {Var : Type} [Fintype Var] [DecidableEq Var] {n N k_ctrl G' d m : ℕ} [NeZero (2 ^ n)]
    (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 - d ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (lac2HalfTurnPlaneNegUnitary p hp row mH0 mH1 selHot' subIdx)
      (compactLac2HalfTurnPlaneNegDyn v hd p hp row mH0 mH1 rSpin rCtrl hsc selHot' subIdx
        rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_framedPlaneNeg_any (phaseGradientFineLow 11 3) p hp rSpin rCtrl hsc rCat rWork
    hac hdisj (ctrlMuxCatalytic_compactLac2HalfTurnPlaneKickDyn v hd p hp row mH0 mH1 rSpin
      rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)

theorem lac2HalfTurnPlaneKickDiag_eq_genKick4_of_isOneHot {k_ctrl G' : ℕ}
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt : row g₀ (decide (basisBits k_ctrl c subIdx = 1)) < 16384)
    (hmH0 : mH0 g₀ = ((row g₀ false / 8192) % 2 == 1))
    (hmH1 : mH1 g₀ = ((row g₀ true / 8192) % 2 == 1)) :
    let K := row g₀ (decide (basisBits k_ctrl c subIdx = 1))
    lac2HalfTurnPlaneKickDiag row mH0 mH1 selHot' subIdx c =
      UnsignedGivens.genKick4 0 (2 * Real.pi * (K : ℝ) / (2 : ℝ) ^ 14) := by
  intro K
  have hmask_eval : ∀ (msk : Fin (G' + 1) → Bool),
      UnsignedGivens.maskBitSum (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) msk =
        if msk g₀ then 1 else 0 := by
    intro msk
    dsimp only [UnsignedGivens.maskBitSum]
    rw [Finset.sum_eq_single g₀]
    · cases msk g₀ <;> simp [hoh.1]
    · intro g _ hne; simp [hoh.2 g hne]
    · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
  have h_al0 : UnsignedGivens.bilinearRowLo 11 row 0 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = 0 :=
    UnsignedGivens.bilinearRowLo_zero_of_atMostOneHot _ _ _ hoh.atMostOneHot
  have h_al1 : UnsignedGivens.bilinearRowLo 11 row 1 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = K % 2048 :=
    UnsignedGivens.bilinearRowLo_one_of_isOneHot _ _ _ hoh
  have h_mid0 : UnsignedGivens.bilinearRowBit 11 row 0 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = 0 :=
    UnsignedGivens.bilinearRowBit_zero_of_atMostOneHot _ _ _ hoh.atMostOneHot
  have h_mid1 : UnsignedGivens.bilinearRowBit 11 row 1 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = (K / 2048) % 2 := by
    simpa [K] using
      UnsignedGivens.bilinearRowBit_one_of_isOneHot 11 row (basisBits k_ctrl c subIdx) hoh
  have h_top0 : UnsignedGivens.bilinearRowBit 12 row 0 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = 0 :=
    UnsignedGivens.bilinearRowBit_zero_of_atMostOneHot _ _ _ hoh.atMostOneHot
  have h_top1 : UnsignedGivens.bilinearRowBit 12 row 1 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) = (K / 4096) % 2 := by
    simpa [K] using
      UnsignedGivens.bilinearRowBit_one_of_isOneHot 12 row (basisBits k_ctrl c subIdx) hoh
  let b_mid : ZMod 2 → ℕ := fun b₁ ↦ if b₁ = 0 then 0 else (K / 2048) % 2
  let b_top : ZMod 2 → ℕ := fun b₁ ↦ if b₁ = 0 then 0 else (K / 4096) % 2
  let h_half : ZMod 2 → ℕ := fun b₁ ↦ if b₁ = 0 then 0 else (K / 8192) % 2
  have hdiag := factorizedKickDiag_eq_genKick4 11
    (fun b₁ c' ↦ UnsignedGivens.bilinearRowLo 11 row b₁ (basisBits k_ctrl c' subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c')))
    (lac2HalfTurnHighPhase row mH0 mH1 selHot' subIdx) c b_mid b_top h_half
    (fun b₁ ↦ by dsimp [b_mid]; split_ifs <;> omega)
    (fun b₁ ↦ by dsimp [b_top]; split_ifs <;> omega)
    (fun b₁ ↦ by dsimp [h_half]; split_ifs <;> omega)
    (fun b₀ b₁ ↦ by
      dsimp only [lac2HalfTurnHighPhase]
      rw [hmask_eval mH0, hmask_eval mH1]
      rcases UnsignedGivens.zmod2_eq_zero_or_one b₁ with rfl | rfl
      · rw [h_mid0, h_top0]; simp [b_mid, b_top, h_half]
      · rw [h_mid1, h_top1]
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have hht : (-1 : ℂ) ^ (((1 : ZMod 2) * (1 + basisBits k_ctrl c subIdx)) *
              (if mH0 g₀ then 1 else 0)).val *
            (-1 : ℂ) ^ (((1 : ZMod 2) * basisBits k_ctrl c subIdx) *
              (if mH1 g₀ then 1 else 0)).val =
            (-1 : ℂ) ^ ((K / 8192) % 2) := by
          rcases UnsignedGivens.zmod2_eq_zero_or_one (basisBits k_ctrl c subIdx) with hs | hs
          · have hK : K = row g₀ false := by dsimp [K]; rw [hs]; simp [h01]
            rw [hs, hK, hmH0]
            by_cases h : (row g₀ false / 8192) % 2 = 1 <;> simp [h]
            have h0 : (row g₀ false / 8192) % 2 = 0 := by omega
            simp [h0]
          · have hK : K = row g₀ true := by dsimp [K]; rw [hs]; simp
            rw [hs, hK, hmH1]
            by_cases h : (row g₀ true / 8192) % 2 = 1 <;> simp [h]
            have h0 : (row g₀ true / 8192) % 2 = 0 := by omega
            simp [h0]
        rw [hht]
        simp only [b_mid, b_top, h_half, h10, ↓reduceIte, mul_assoc])
  dsimp only [lac2HalfTurnPlaneKickDiag]
  rw [hdiag]
  have hK0 : UnsignedGivens.bilinearRowLo 11 row 0 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) +
      2 ^ 11 * b_mid 0 + 2 ^ 12 * b_top 0 + 2 ^ 13 * h_half 0 = 0 := by
    rw [h_al0]; simp [b_mid, b_top, h_half]
  have hK1 : UnsignedGivens.bilinearRowLo 11 row 1 (basisBits k_ctrl c subIdx)
      (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)) +
      2 ^ 11 * b_mid 1 + 2 ^ 12 * b_top 1 + 2 ^ 13 * h_half 1 = K := by
    rw [h_al1]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [b_mid, b_top, h_half, h10, ↓reduceIte]
    exact nat_decomp_14bit hlt
  simp only [hK0, hK1, Nat.cast_zero, mul_zero, zero_div]

theorem lac2HalfTurnPlanePosUnitary_eq_of_isOneHot {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt : row g₀ (decide (basisBits k_ctrl c subIdx = 1)) < 16384)
    (hmH0 : mH0 g₀ = ((row g₀ false / 8192) % 2 == 1))
    (hmH1 : mH1 g₀ = ((row g₀ true / 8192) % 2 == 1)) :
    let K := row g₀ (decide (basisBits k_ctrl c subIdx = 1))
    lac2HalfTurnPlanePosUnitary (N := N) p hp row mH0 mH1 selHot' subIdx c =
      (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.genGivensPosUnitary 0 (2 * Real.pi * (K : ℝ) / (2 : ℝ) ^ 14)) := by
  intro K
  have hdiag := lac2HalfTurnPlaneKickDiag_eq_genKick4_of_isOneHot row mH0 mH1 selHot' subIdx
    hoh hlt hmH0 hmH1
  dsimp only [lac2HalfTurnPlanePosUnitary, UnsignedGivens.genGivensPosUnitary]
  congr 1; apply Subtype.ext
  simp only [Submonoid.coe_mul]
  congr 2; congr 1
  apply Subtype.ext; funext i j; simp [UnsignedGivens.phaseDiagUnitary, hdiag]; rfl

theorem lac2HalfTurnPlaneNegUnitary_eq_of_isOneHot {N k_ctrl G' : ℕ} (p : ℕ) (hp : p + 1 < N)
    (row : Fin (G' + 1) → Bool → ℕ) (mH0 mH1 : Fin (G' + 1) → Bool)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
    {g₀ : Fin (G' + 1)} {c : Fin (2 ^ k_ctrl)}
    (hoh : UnsignedGivens.IsOneHotBits g₀ (extendHot0 (UnsignedGivens.ctrlHotBits selHot' c)))
    (hlt : row g₀ (decide (basisBits k_ctrl c subIdx = 1)) < 16384)
    (hmH0 : mH0 g₀ = ((row g₀ false / 8192) % 2 == 1))
    (hmH1 : mH1 g₀ = ((row g₀ true / 8192) % 2 == 1)) :
    let K := row g₀ (decide (basisBits k_ctrl c subIdx = 1))
    lac2HalfTurnPlaneNegUnitary (N := N) p hp row mH0 mH1 selHot' subIdx c =
      (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.genGivensNegUnitary 0 (2 * Real.pi * (K : ℝ) / (2 : ℝ) ^ 14)) := by
  intro K
  have hdiag := lac2HalfTurnPlaneKickDiag_eq_genKick4_of_isOneHot row mH0 mH1 selHot' subIdx
    hoh hlt hmH0 hmH1
  dsimp only [lac2HalfTurnPlaneNegUnitary, UnsignedGivens.genGivensNegUnitary]
  congr 1; apply Subtype.ext
  simp only [Submonoid.coe_mul]
  congr 2; congr 1
  apply Subtype.ext; funext i j; simp [UnsignedGivens.phaseDiagUnitary, hdiag]; rfl

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TBridge
