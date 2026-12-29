/-
Copyright 2026 Aryan (@shunyaekam)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PhaseGradient
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwapDone
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectGivens

/-!
# Catalytic Subroutine Bridge & Exact Catalytic `givensGateDyn`

1. `CleanSim.toRealizesCatalyticSubroutine`: 10-line bridge from `CleanSim` on
   `rTarget ⊕ rCat` (using `rScratch`) to `QuantumComputation.Specs.RealizesCatalyticSubroutine`
   via `CleanSim.dropAnc`!
2. `CleanSim.seq_qProg`: sequential composition on compiled `QProg`s so we can bracket
   `V ; P ; V⁻¹` directly with `RealizesCatalyticSubroutine`.
3. `modAddTop_mulVec_phaseGradientState`: adding `j` mod `2^w` into the top `w` bits of
   `phaseGradientState bCat` (`w ≤ bCat`) multiplies by `exp (2πi j / 2^w)` and leaves
   `phaseGradientState bCat` completely unchanged!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real

private theorem qAssign_coe' {Var : Type} {n : ℕ} (U : Unitary (2 ^ n))
    (θ : CQAssertion (Store Var) (2 ^ n)) (σ : Store Var) :
    ((θ.qAssign U) σ).1.1 = U.1ᴴ * (θ σ).1.1 * U.1 := by
  change (U.1ᴴ * (θ σ).1.1 * (U.1ᴴ)ᴴ) = _
  rw [Matrix.conjTranspose_conjTranspose]

private theorem restr_coe' {Var : Type} {n m : ℕ} (r : QRegister m n)
    (θ : CQAssertion (Store Var) (2 ^ n)) (σ : Store Var) :
    ((θ.restrictToZeroAncilla r) σ).1.1 =
      r.basisOutcomeProjector 0 * (θ σ).1.1 * r.basisOutcomeProjector 0 := by
  change r.basisOutcomeProjector 0 * (θ σ).1.1 * (r.basisOutcomeProjector 0)ᴴ = _
  rw [QRegister.basisOutcomeProjector_conjTranspose]

private theorem catalytic_alg {d : ℕ} (P_a U_eff W M : Operator d)
    (hPaH : P_aᴴ = P_a) (hPa_idem : P_a * P_a = P_a)
    (hPa_W : P_a * W = U_eff * P_a)
    (hPa_WH : Wᴴ * P_a = P_a * U_effᴴ)
    (hcomm : P_a * U_eff = U_eff * P_a)
    (hcommH : P_a * U_effᴴ = U_effᴴ * P_a) :
    P_a * U_effᴴ * (P_a * M * P_a) * (U_eff * P_a) =
    Wᴴ * (P_a * M * P_a) * W := by
  symm
  calc Wᴴ * (P_a * M * P_a) * W
      = (Wᴴ * P_a) * M * (P_a * W) := by simp only [Matrix.mul_assoc]
    _ = (P_a * U_effᴴ) * M * (U_eff * P_a) := by rw [hPa_WH, hPa_W]
    _ = P_a * U_effᴴ * (P_a * M * P_a) * (U_eff * P_a) := by
        have h1 : P_a * U_effᴴ * P_a = P_a * U_effᴴ := by
          rw [hcommH, Matrix.mul_assoc, hPa_idem]
        have h2 : P_a * (U_eff * P_a) = U_eff * P_a := by
          rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hPa_idem]
        calc (P_a * U_effᴴ) * M * (U_eff * P_a)
            = (P_a * U_effᴴ * P_a) * M * (P_a * (U_eff * P_a)) := by rw [h1, h2]
          _ = P_a * U_effᴴ * (P_a * M * P_a) * (U_eff * P_a) := by simp only [Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
/-- Exact `CleanSim` → `RealizesCatalyticSubroutine` bridge:
if `P` cleanly simulates `U_full` on `rTarget ⊕ rCat` with scratch `rScratch`, and
for any `V` preparing `phaseGradientState b` from `|0⟩`,
`P0(rCat) * (V⁻¹ * U_full * V) = U_eff * P0(rCat)`, then `P.compile` realizes `U_eff`
catalytically! -/
theorem CleanSim.toCatalytic {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n) (rCat : QRegister b n)
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rTarget.DisjointWires (rScratch.concat rCat hsc))
    (U_full : Unitary (2 ^ (k + b))) (U_eff : Unitary (2 ^ k))
    (P : DynamicCircuit Var n)
    (h_tc : rTarget.DisjointWires rCat)
    (hsim : CleanSim (rTarget.concat rCat h_tc) rScratch U_full P)
    (hcat : ∀ V : Unitary (2 ^ b), (∀ i, V.1 i 0 = phaseGradientState b i) →
      rCat.basisOutcomeProjector 0 *
        ((rCat.embedUnitary V⁻¹).1 *
          ((rTarget.concat rCat h_tc).embedUnitary U_full).1 *
          (rCat.embedUnitary V).1) =
        (rTarget.embedUnitary U_eff).1 * rCat.basisOutcomeProjector 0) :
    RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj U_eff P.compile := by
  intro V hV
  have h_ts : rTarget.DisjointWires rScratch := by
    rw [QRegister.disjoint_iff]; intro i j
    exact hdisj.ne i (Fin.castAdd b j) |> fun h ↦ by simpa [QRegister.concat_apply_left] using h
  have h_cs : (rTarget.concat rCat h_tc).DisjointWires rScratch :=
    disjoint_concat_left h_tc h_ts hsc.symm
  -- Lift `P` + `V`/`V⁻¹` directly on `QProg` via `wp` monotonicity!
  intro M
  let rScrAll := rScratch.concat rCat hsc
  let post : CQAssertion (Store Var) (2 ^ n) := .restrictToZeroAncilla (fun _ ↦ M) rScrAll
  let postCat : CQAssertion (Store Var) (2 ^ n) :=
    (post.qAssign (rCat.embedUnitary V⁻¹))
  have hpost_si : StoreIndep post := (storeIndep_const M).restrictToZeroAncilla rScrAll
  have hpostCat_si : StoreIndep postCat := hpost_si.qAssign _
  have hpostCat_s : postCat.restrictToZeroAncilla rScratch = postCat := by
    have hcomm : (rCat.embedUnitary V⁻¹).1 * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V⁻¹).1 :=
      QRegister.embedMatrix_comm_of_disjoint rCat rScratch hsc.symm (V⁻¹).1 (compProj 0)
    have hcommH : rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V⁻¹).1ᴴ =
        (rCat.embedUnitary V⁻¹).1ᴴ * rScratch.basisOutcomeProjector 0 := by
      have := congrArg Matrix.conjTranspose hcomm
      simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using this
    have hPs_Pa : rScratch.basisOutcomeProjector 0 * rScrAll.basisOutcomeProjector 0 =
        rScrAll.basisOutcomeProjector 0 := by
      apply matrix_ext_ket; intro β
      rw [← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero]
      by_cases h : ∀ idx, β (rScrAll idx) = 0
      · rw [if_pos h, ket_basisOutcomeProjector_zero, if_pos (fun j ↦ by
          simpa [rScrAll, QRegister.concat_apply_left] using h (Fin.castAdd b j))]
      · rw [if_neg h, Matrix.mulVec_zero]
    have hPa_Ps : rScrAll.basisOutcomeProjector 0 * rScratch.basisOutcomeProjector 0 =
        rScrAll.basisOutcomeProjector 0 := by
      have := congrArg Matrix.conjTranspose hPs_Pa
      simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using this
    funext σ; apply Subtype.ext; apply Subtype.ext
    have hPsH : (rScratch.basisOutcomeProjector 0)ᴴ = rScratch.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_conjTranspose rScratch 0
    have hPaH : (rScrAll.basisOutcomeProjector 0)ᴴ = rScrAll.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_conjTranspose rScrAll 0
    have hLHS_s : ((postCat.restrictToZeroAncilla rScratch) σ).1.1 =
        rScratch.basisOutcomeProjector 0 *
          ((rCat.embedUnitary V⁻¹).1ᴴ *
            (rScrAll.basisOutcomeProjector 0 * M.1.1 * rScrAll.basisOutcomeProjector 0) *
            (rCat.embedUnitary V⁻¹).1) *
          rScratch.basisOutcomeProjector 0 := by
      rw [restr_coe', qAssign_coe', restr_coe']
    have hRHS_s : (postCat σ).1.1 =
        (rCat.embedUnitary V⁻¹).1ᴴ *
          (rScrAll.basisOutcomeProjector 0 * M.1.1 * rScrAll.basisOutcomeProjector 0) *
          (rCat.embedUnitary V⁻¹).1 := by
      rw [qAssign_coe', restr_coe']
    rw [hLHS_s, hRHS_s]
    calc rScratch.basisOutcomeProjector 0 *
          ((rCat.embedUnitary V⁻¹).1ᴴ *
            (rScrAll.basisOutcomeProjector 0 * M.1.1 * rScrAll.basisOutcomeProjector 0) *
            (rCat.embedUnitary V⁻¹).1) *
          rScratch.basisOutcomeProjector 0
        = (rCat.embedUnitary V⁻¹).1ᴴ *
            ((rScratch.basisOutcomeProjector 0 * rScrAll.basisOutcomeProjector 0) * M.1.1 *
              (rScrAll.basisOutcomeProjector 0 * rScratch.basisOutcomeProjector 0)) *
            (rCat.embedUnitary V⁻¹).1 := by
          simp only [Matrix.mul_assoc, hcommH, ← hcomm]
          rw [← Matrix.mul_assoc (rScratch.basisOutcomeProjector 0) _ _]
          rw [hcommH, Matrix.mul_assoc]
      _ = (rCat.embedUnitary V⁻¹).1ᴴ *
            (rScrAll.basisOutcomeProjector 0 * M.1.1 * rScrAll.basisOutcomeProjector 0) *
            (rCat.embedUnitary V⁻¹).1 := by
          rw [hPs_Pa, hPa_Ps]
  have hstep := hsim postCat hpostCat_si
  rw [restrictToZeroAncilla_qAssign_embedUnitary (rTarget.concat rCat h_tc) rScratch h_cs] at hstep
  rw [hpostCat_s] at hstep
  apply Triple.of_le_wp
  have hmono : ((postCat.qAssign ((rTarget.concat rCat h_tc).embedUnitary U_full)).qAssign
      (rCat.embedUnitary V)) ≤
      (wp P.compile postCat).qAssign (rCat.embedUnitary V) :=
    CQAssertion.qAssign_mono (rCat.embedUnitary V) hstep
  refine le_trans ?_ hmono
  -- Collapse `V† * U_full† * (V⁻¹)† * (P_all * M * P_all) * V⁻¹ * U_full * V` using `hcat`!
  have hP0_c_H : (rCat.basisOutcomeProjector 0)ᴴ = rCat.basisOutcomeProjector 0 :=
    QRegister.basisOutcomeProjector_conjTranspose rCat 0
  have hP0_s_H : (rScratch.basisOutcomeProjector 0)ᴴ = rScratch.basisOutcomeProjector 0 :=
    QRegister.basisOutcomeProjector_conjTranspose rScratch 0
  have hP_all_H : (rScrAll.basisOutcomeProjector 0)ᴴ = rScrAll.basisOutcomeProjector 0 :=
    QRegister.basisOutcomeProjector_conjTranspose rScrAll 0
  have hP_all_eq : rScrAll.basisOutcomeProjector 0 =
      rScratch.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero, ket_basisOutcomeProjector_zero]
    by_cases hc : ∀ i : Fin b, β (rCat i) = 0
    · rw [if_pos hc, ket_basisOutcomeProjector_zero]
      by_cases hs : ∀ j : Fin m, β (rScratch j) = 0
      · rw [if_pos hs, if_pos (fun idx ↦ Fin.addCases
          (fun j ↦ by rw [QRegister.concat_apply_left]; exact hs j)
          (fun i ↦ by rw [QRegister.concat_apply_right]; exact hc i) idx)]
      · rw [if_neg hs, if_neg (fun h ↦ hs fun j ↦ by
          simpa [rScrAll, QRegister.concat_apply_left] using h (Fin.castAdd b j))]
    · rw [if_neg hc, Matrix.mulVec_zero, if_neg (fun h ↦ hc fun i ↦ by
        simpa [rScrAll, QRegister.concat_apply_right] using h (Fin.natAdd m i))]
  let W := (rCat.embedUnitary V⁻¹).1 * ((rTarget.concat rCat h_tc).embedUnitary U_full).1 *
    (rCat.embedUnitary V).1
  have hleft : rCat.basisOutcomeProjector 0 * W =
      (rTarget.embedUnitary U_eff).1 * rCat.basisOutcomeProjector 0 := hcat V hV
  have hcomm_u : (rTarget.embedUnitary U_eff).1 * rCat.basisOutcomeProjector 0 =
      rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc U_eff.1 (compProj 0)
  have hright : Wᴴ * rCat.basisOutcomeProjector 0 =
      rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ := by
    have h1 := congrArg Matrix.conjTranspose (hleft.trans hcomm_u)
    simp only [Matrix.conjTranspose_mul, hP0_c_H] at h1
    have h2 := congrArg Matrix.conjTranspose hcomm_u
    simp only [Matrix.conjTranspose_mul, hP0_c_H] at h2
    exact h1.trans h2.symm
  have hW_s : W * rScratch.basisOutcomeProjector 0 = rScratch.basisOutcomeProjector 0 * W := by
    have h1 : (rCat.embedUnitary V).1 * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V).1 :=
      QRegister.embedMatrix_comm_of_disjoint rCat rScratch hsc.symm V.1 (compProj 0)
    have h2 : ((rTarget.concat rCat h_tc).embedUnitary U_full).1 * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * ((rTarget.concat rCat h_tc).embedUnitary U_full).1 :=
      QRegister.embedMatrix_comm_of_disjoint (rTarget.concat rCat h_tc) rScratch h_cs U_full.1 (compProj 0)
    have h3 : (rCat.embedUnitary V⁻¹).1 * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V⁻¹).1 :=
      QRegister.embedMatrix_comm_of_disjoint rCat rScratch hsc.symm (V⁻¹).1 (compProj 0)
    calc (rCat.embedUnitary V⁻¹).1 * ((rTarget.concat rCat h_tc).embedUnitary U_full).1 *
            (rCat.embedUnitary V).1 * rScratch.basisOutcomeProjector 0
        = (rCat.embedUnitary V⁻¹).1 * ((rTarget.concat rCat h_tc).embedUnitary U_full).1 *
            (rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V).1) := by
          rw [Matrix.mul_assoc, h1]
      _ = (rCat.embedUnitary V⁻¹).1 *
            (((rTarget.concat rCat h_tc).embedUnitary U_full).1 * rScratch.basisOutcomeProjector 0) *
            (rCat.embedUnitary V).1 := by simp only [Matrix.mul_assoc]
      _ = (rCat.embedUnitary V⁻¹).1 * rScratch.basisOutcomeProjector 0 *
            ((rTarget.concat rCat h_tc).embedUnitary U_full).1 * (rCat.embedUnitary V).1 := by
          rw [h2]; simp only [Matrix.mul_assoc]
      _ = rScratch.basisOutcomeProjector 0 * W := by
          rw [h3]; simp only [W, Matrix.mul_assoc]
  have hW_sH : Wᴴ * rScratch.basisOutcomeProjector 0 = rScratch.basisOutcomeProjector 0 * Wᴴ := by
    have := congrArg Matrix.conjTranspose hW_s
    simpa [Matrix.conjTranspose_mul, hP0_s_H] using this.symm
  have hcomm_us : (rTarget.embedUnitary U_eff).1 * rScratch.basisOutcomeProjector 0 =
      rScratch.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTarget rScratch h_ts U_eff.1 (compProj 0)
  have hcomm_usH : rScratch.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ =
      (rTarget.embedUnitary U_eff).1ᴴ * rScratch.basisOutcomeProjector 0 := by
    have := congrArg Matrix.conjTranspose hcomm_us
    simpa [Matrix.conjTranspose_mul, hP0_s_H] using this
  have hcomm_uH : rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ =
      (rTarget.embedUnitary U_eff).1ᴴ * rCat.basisOutcomeProjector 0 := by
    have := congrArg Matrix.conjTranspose hcomm_u
    simpa [Matrix.conjTranspose_mul, hP0_c_H] using this
  have hP_all_comm : rScrAll.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1 =
      (rTarget.embedUnitary U_eff).1 * rScrAll.basisOutcomeProjector 0 := by
    rw [hP_all_eq, Matrix.mul_assoc, ← hcomm_u, ← Matrix.mul_assoc, ← hcomm_us, Matrix.mul_assoc]
  have hP_all_commH : rScrAll.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ =
      (rTarget.embedUnitary U_eff).1ᴴ * rScrAll.basisOutcomeProjector 0 := by
    rw [hP_all_eq, Matrix.mul_assoc, hcomm_uH, ← Matrix.mul_assoc, hcomm_usH, Matrix.mul_assoc]
  have hPa_W : rScrAll.basisOutcomeProjector 0 * W =
      (rTarget.embedUnitary U_eff).1 * rScrAll.basisOutcomeProjector 0 := by
    rw [hP_all_eq, Matrix.mul_assoc, hleft, ← Matrix.mul_assoc, ← hcomm_us, Matrix.mul_assoc]
  have hPa_WH : Wᴴ * rScrAll.basisOutcomeProjector 0 =
      rScrAll.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ := by
    rw [hP_all_eq, ← Matrix.mul_assoc, hW_sH, Matrix.mul_assoc, hright, ← Matrix.mul_assoc]
  apply le_of_eq
  funext σ; apply Subtype.ext; apply Subtype.ext
  have hW_adj : Wᴴ = (rCat.embedUnitary V).1ᴴ *
      ((rTarget.concat rCat h_tc).embedUnitary U_full).1ᴴ * (rCat.embedUnitary V⁻¹).1ᴴ := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hP_all_idem : rScrAll.basisOutcomeProjector 0 * rScrAll.basisOutcomeProjector 0 =
      rScrAll.basisOutcomeProjector 0 := QRegister.basisOutcomeProjector_mul_self rScrAll 0
  have hLHS : (((post.qAssign (rTarget.embedUnitary U_eff)).restrictToZeroAncilla rScrAll) σ).1.1 =
      rScrAll.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ *
        (rScrAll.basisOutcomeProjector 0 * M.1.1 * rScrAll.basisOutcomeProjector 0) *
        ((rTarget.embedUnitary U_eff).1 * rScrAll.basisOutcomeProjector 0) := by
    rw [restr_coe', qAssign_coe', restr_coe']; simp only [Matrix.mul_assoc]
  have hRHS : ((((postCat.qAssign ((rTarget.concat rCat h_tc).embedUnitary U_full)).qAssign
      (rCat.embedUnitary V))) σ).1.1 =
      Wᴴ * (rScrAll.basisOutcomeProjector 0 * M.1.1 * rScrAll.basisOutcomeProjector 0) * W := by
    rw [qAssign_coe', qAssign_coe', qAssign_coe', restr_coe', hW_adj]
    simp only [W, Matrix.mul_assoc]
  rw [hLHS, hRHS]
  exact catalytic_alg (rScrAll.basisOutcomeProjector 0) (rTarget.embedUnitary U_eff).1 W M.1.1
    hP_all_H hP_all_idem hPa_W hPa_WH hP_all_comm hP_all_commH

private theorem basisBits_apply_val {u : ℕ} (x : Fin (2 ^ u)) (i : Fin u) :
    (basisBits u x i).val = x.val / 2 ^ i.val % 2 := by
  have h := basisBits_val_eq_div_mod (basisBits u x) i
  rwa [bitsVal_basisBits] at h

/-- Exact eigenstate action of adding `j` mod `2^w` into the top `w` bits of a `bCat`-qubit
phase-gradient register (`w ≤ bCat`): multiplies by `exp (2πi j / 2^w)` and restores
`phaseGradientState bCat` identically! -/
theorem modAddTop_mulVec_phaseGradientState (bCat w j : ℕ) (hw : w ≤ bCat) :
    let shift := bCat - w
    let P_top := (QRegister.block shift w (by omega) : QRegister w bCat).embedUnitary
      (bitPermUnitary (Equiv.ofBijective (fun γ ↦ basisBits w (modAddPerm w j ⟨bitsVal γ, bitsVal_lt γ⟩)) (by
        have hbits_inj : ∀ {u : ℕ} {a b : Fin (2 ^ u)}, basisBits u a = basisBits u b → a = b :=
          fun h ↦ (basisBits _).injective h
        have hinj : Function.Injective (fun γ : BitAssignment w ↦ basisBits w (modAddPerm w j ⟨bitsVal γ, bitsVal_lt γ⟩)) := by
          intro a b h
          have hv : bitsVal a = bitsVal b := congrArg Fin.val ((modAddPerm w j).injective (hbits_inj h))
          funext i; apply ZMod.val_injective 2
          rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
        exact ⟨hinj, Finite.surjective_of_injective hinj⟩)))
    P_top.1 *ᵥ phaseGradientState bCat =
      Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ w : ℂ)) • phaseGradientState bCat := by
  intro shift P_top
  -- Rewrite `P_top` as `modAddMatrix bCat ((j % 2^w) * 2^shift)` and apply `modAddMatrix_mulVec_phaseGradientState`!
  have hshift_eq : (2 * π * Complex.I * (((j % 2 ^ w) * 2 ^ shift : ℕ) : ℂ)) / (2 ^ bCat : ℂ) =
      (2 * π * Complex.I * (j : ℂ)) / (2 ^ w : ℂ) -
        ((j / 2 ^ w : ℕ) : ℂ) * (2 * π * Complex.I) := by
    have hpow_split : (2 ^ bCat : ℂ) = (2 ^ shift : ℂ) * (2 ^ w : ℂ) := by
      rw [← pow_add]; congr 1; omega
    have hmod_nat : (j % 2 ^ w : ℕ) = j - (j / 2 ^ w) * 2 ^ w := by
      have := Nat.div_add_mod' j (2 ^ w); omega
    have hmod_c : ((j % 2 ^ w : ℕ) : ℂ) = (j : ℂ) - ((j / 2 ^ w : ℕ) : ℂ) * (2 ^ w : ℂ) := by
      have hle : j / 2 ^ w * 2 ^ w ≤ j := Nat.div_mul_le_self j (2 ^ w)
      rw [hmod_nat, Nat.cast_sub hle]; push_cast; rfl
    have hs : (2 ^ shift : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hwc : (2 ^ w : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; rw [hpow_split, hmod_c]; field_simp [hs, hwc]
  have hexp : Complex.exp ((2 * π * Complex.I * (((j % 2 ^ w) * 2 ^ shift : ℕ) : ℂ)) / (2 ^ bCat : ℂ)) =
      Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ w : ℂ)) := by
    rw [hshift_eq, sub_eq_add_neg, Complex.exp_add]
    have h1 : -(((j / 2 ^ w : ℕ) : ℂ) * (2 * π * Complex.I)) =
        ((-(j / 2 ^ w : ℕ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
      simp only [Int.cast_neg, Int.cast_natCast]; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hmat_eq : P_top.1 = modAddMatrix bCat ((j % 2 ^ w) * 2 ^ shift) := by
    apply matrix_ext_ket; intro γ
    rw [embedUnitary_bitPermUnitary_mulVec_ket]
    have hM : modAddMatrix bCat ((j % 2 ^ w) * 2 ^ shift) *ᵥ ket γ =
        ket (basisBits bCat (modAddPerm bCat ((j % 2 ^ w) * 2 ^ shift) ⟨bitsVal γ, bitsVal_lt γ⟩)) := by
      have hsymm : (basisBits bCat).symm γ = ⟨bitsVal γ, bitsVal_lt γ⟩ :=
        (basisBits bCat).injective (by
          funext i; apply ZMod.val_injective 2
          rw [(basisBits bCat).apply_symm_apply, basisBits_apply_val, basisBits_val_eq_div_mod])
      funext r
      simp only [Matrix.mulVec, dotProduct, modAddMatrix, Matrix.of_apply, ket, basisState,
        Pi.single_apply, hsymm, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single ⟨bitsVal γ, bitsVal_lt γ⟩]
      · simp [eq_comm]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hM]; congr 1
    -- Comparing bit-by-bit: low `shift` bits unchanged, high `w` bits add `j % 2^w` mod `2^w`!
    funext q
    let rTop : QRegister w bCat := QRegister.block shift w (by omega)
    let gVal := bitsVal γ
    have hg_lt : gVal < 2 ^ bCat := bitsVal_lt γ
    have hpow_split : 2 ^ bCat = 2 ^ shift * 2 ^ w := by rw [← pow_add]; congr 1; omega
    have hdiv_add : (gVal + (j % 2 ^ w) * 2 ^ shift) % 2 ^ bCat =
        gVal % 2 ^ shift + (((gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w) * 2 ^ shift) := by
      have hpos : 0 < 2 ^ shift := by positivity
      have hposw : 0 < 2 ^ w := by positivity
      have hdm := Nat.div_add_mod' gVal (2 ^ shift)
      set lo := gVal % 2 ^ shift
      set hi := gVal / 2 ^ shift
      have hlo : lo < 2 ^ shift := Nat.mod_lt _ hpos
      have hsum : gVal + (j % 2 ^ w) * 2 ^ shift = lo + (hi + j % 2 ^ w) * 2 ^ shift := by
        rw [← hdm]; ring
      rw [hsum]
      have hdm2 := Nat.div_add_mod' (hi + j % 2 ^ w) (2 ^ w)
      set q2 := (hi + j % 2 ^ w) / 2 ^ w
      set r2 := (hi + j % 2 ^ w) % 2 ^ w
      have hr2 : r2 < 2 ^ w := Nat.mod_lt _ hposw
      have hlt : lo + r2 * 2 ^ shift < 2 ^ bCat := by
        rw [hpow_split]
        calc lo + r2 * 2 ^ shift < 2 ^ shift + r2 * 2 ^ shift := Nat.add_lt_add_right hlo _
          _ = (r2 + 1) * 2 ^ shift := by ring
          _ ≤ 2 ^ w * 2 ^ shift := Nat.mul_le_mul_right _ hr2
          _ = 2 ^ shift * 2 ^ w := mul_comm _ _
      rw [show lo + (hi + j % 2 ^ w) * 2 ^ shift = (lo + r2 * 2 ^ shift) + q2 * 2 ^ bCat by
        rw [← hdm2, hpow_split]; ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hreg_val : regVal rTop γ = gVal / 2 ^ shift := by
      have hbits_eq : ∀ i : Fin w, γ (rTop i) = basisBits w ⟨gVal / 2 ^ shift, by
        rw [hpow_split] at hg_lt; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)).2 (by linarith)⟩ i := by
        intro i; apply ZMod.val_injective 2
        rw [basisBits_val_eq_div_mod γ (rTop i), basisBits_apply_val]
        change gVal / 2 ^ (shift + i.val) % 2 = gVal / 2 ^ shift / 2 ^ i.val % 2
        rw [pow_add, ← Nat.div_div_eq_div_mul]
      simpa [regVal] using (congrArg bitsVal (funext hbits_eq)).trans (bitsVal_basisBits _)
    by_cases hq : q.val < shift
    · have hnot : q ∉ Set.range rTop.wires := by
        rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi
        change shift + i.val = q.val at hv; omega
      rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
      show γ q = basisBits bCat ⟨(gVal + (j % 2 ^ w) * 2 ^ shift) % 2 ^ bCat, _⟩ q
      apply ZMod.val_injective 2
      rw [basisBits_val_eq_div_mod γ q, basisBits_apply_val]
      change gVal / 2 ^ q.val % 2 = (gVal + (j % 2 ^ w) * 2 ^ shift) % 2 ^ bCat / 2 ^ q.val % 2
      rw [hdiv_add]
      have hpowq : 2 ^ shift = 2 ^ q.val * 2 ^ (shift - q.val) := by rw [← pow_add]; congr 1; omega
      have h1 : gVal % 2 ^ shift / 2 ^ q.val % 2 = gVal / 2 ^ q.val % 2 := by
        have ht := Nat.testBit_mod_two_pow gVal shift q.val
        have hb : (gVal % 2 ^ shift).testBit q.val = gVal.testBit q.val := by rw [ht]; simp [hq]
        have hbit : ∀ x : ℕ, x.testBit q.val = ((x / 2 ^ q.val) % 2 != 0) := fun x ↦ by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        rw [hbit, hbit] at hb
        have ha := Nat.mod_two_eq_zero_or_one (gVal % 2 ^ shift / 2 ^ q.val)
        have hc := Nat.mod_two_eq_zero_or_one (gVal / 2 ^ q.val)
        rcases ha with ha | ha <;> rcases hc with hc | hc <;> simp_all
      symm; rw [← h1,
        show (gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w * 2 ^ shift =
          ((gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w * 2 ^ (shift - q.val)) * 2 ^ q.val by
          rw [hpowq]; ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos q.val)]
      rcases dvd_pow_self 2 (by omega : shift - q.val ≠ 0) with ⟨c, hc⟩
      rw [hc, show (gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w * (2 * c) =
          ((gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w * c) * 2 by ring,
        Nat.add_mul_mod_self_right]
    · let i : Fin w := ⟨q.val - shift, by have := q.isLt; omega⟩
      have hqi : q = rTop i := Fin.ext (by change q.val = shift + (q.val - shift); omega)
      rw [hqi, writeReg_apply_reg]
      simp only [Equiv.ofBijective_apply, modAddPerm, Equiv.coe_fn_mk]
      apply ZMod.val_injective 2
      rw [basisBits_apply_val, basisBits_apply_val]
      have hg_div_lt : gVal / 2 ^ shift < 2 ^ w := by
        rw [hpow_split] at hg_lt; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)).2 (by linarith)
      have henc : (bitsVal (fun a : Fin w ↦ γ (rTop a)) + j) % 2 ^ w =
          (gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w := by
        change (regVal rTop γ + j) % 2 ^ w = _
        rw [hreg_val, Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      change (bitsVal (fun a : Fin w ↦ γ (rTop a)) + j) % 2 ^ w / 2 ^ i.val % 2 =
        (gVal + j % 2 ^ w * 2 ^ shift) % 2 ^ bCat / 2 ^ (shift + i.val) % 2
      rw [henc, hdiv_add, pow_add, ← Nat.div_div_eq_div_mul]
      rw [show gVal % 2 ^ shift + (gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w * 2 ^ shift =
          2 ^ shift * ((gVal / 2 ^ shift + j % 2 ^ w) % 2 ^ w) + gVal % 2 ^ shift by ring]
      rw [Nat.mul_add_div (Nat.two_pow_pos shift),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos shift)), add_zero]
  rw [hmat_eq, modAddMatrix_mulVec_phaseGradientState, hexp]

end QuantumComputation.THC
