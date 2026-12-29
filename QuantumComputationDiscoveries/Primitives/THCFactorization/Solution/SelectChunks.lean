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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectProofs

/-!
# Exact `RealizesCatalyticSubroutine` for `streamedGivensChunkDyn` & `fallbackGivensChunkDyn`

1. `RealizesCatalyticSubroutine.ofSubScratch`: lift any catalytic subroutine from a sub-scratch
   register `rSmall` to any larger clean scratch pool `rPool`.
2. `RealizesCatalyticSubroutine.dropCleanReg`: drop any clean register `rTrash` from a catalytic
   subroutine target when `U_full` commutes with `|0⟩⟨0|_{rTrash}` and agrees with `U_eff` there.
3. `qromGivensPrep_cat`: exact catalytic proof for `QROM ;; givensGateList`.
4. `fallbackGivensChunkDyn_cat`: exact catalytic proof for `fallbackGivensChunkDyn`.
5. `streamedGivensChunkDyn_cat`: exact catalytic proof for `streamedGivensChunkDyn`
   (via `ofMeasureBatchClean` + `phaseOracleN_cleanSim` + `testBit_qroamPhaseTbl 0`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Generic Scratch-Pool Lifting & Clean-Register Drop -/

/-- Lift a `RealizesCatalyticSubroutine` proven on a minimal scratch register `rSmall` to any
larger shared clean scratch pool `rPool` containing all wires of `rSmall`. -/
theorem RealizesCatalyticSubroutine.ofSubScratch {Var : Type} [DecidableEq Var]
    {n k m₁ m₂ b : ℕ}
    {rTarget : QRegister k n} {rSmall : QRegister m₁ n} {rPool : QRegister m₂ n}
    {rCat : QRegister b n}
    (hsc₁ : rSmall.DisjointWires rCat) (hsc₂ : rPool.DisjointWires rCat)
    (hdisj₂ : rTarget.DisjointWires (rPool.concat rCat hsc₂))
    (hsub : ∀ i : Fin m₁, ∃ j : Fin m₂, rSmall i = rPool j)
    {U : Unitary (2 ^ k)} {P : QProg Var (2 ^ n)}
    (h : RealizesCatalyticSubroutine rTarget rSmall rCat hsc₁
      (disjoint_concat_right hsc₁
        (by rw [QRegister.disjoint_iff]; intro i j; rcases hsub j with ⟨j', hj'⟩; rw [hj']
            simpa [QRegister.concat_apply_left] using hdisj₂.ne i (Fin.castAdd b j'))
        (by rw [QRegister.disjoint_iff]; intro i j
            simpa [QRegister.concat_apply_right] using hdisj₂.ne i (Fin.natAdd m₂ j)))
      U P) :
    RealizesCatalyticSubroutine rTarget rPool rCat hsc₂ hdisj₂ U P := by
  dsimp only [RealizesCatalyticSubroutine, RealizesCleanSubroutine, Triple]
  intro V hV M Δ
  have hsub_all : ∀ i : Fin (m₁ + b), ∃ j : Fin (m₂ + b),
      (rSmall.concat rCat hsc₁) i = (rPool.concat rCat hsc₂) j := fun i ↦
    Fin.addCases (fun a ↦ by
      rcases hsub a with ⟨a', ha'⟩
      exact ⟨Fin.castAdd b a', by rw [QRegister.concat_apply_left, QRegister.concat_apply_left, ha']⟩)
      (fun c ↦ ⟨Fin.natAdd m₂ c, by rw [QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) i
  have hdisj₁ : rTarget.DisjointWires (rSmall.concat rCat hsc₁) :=
    disjoint_concat_right hsc₁
      (by rw [QRegister.disjoint_iff]; intro i j; rcases hsub j with ⟨j', hj'⟩; rw [hj']
          simpa [QRegister.concat_apply_left] using hdisj₂.ne i (Fin.castAdd b j'))
      (by rw [QRegister.disjoint_iff]; intro i j
          simpa [QRegister.concat_apply_right] using hdisj₂.ne i (Fin.natAdd m₂ j))
  let M' : Observable (Fin (2 ^ n)) :=
    (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) (rPool.concat rCat hsc₂)) default
  have hM'_eq : (fun _ : Store Var ↦ M') =
      CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) (rPool.concat rCat hsc₂) :=
    funext fun _ ↦ rfl
  have hstep := h V hV M' Δ
  have habs := restrictToZeroAncilla_absorb_sub (fun _ : Store Var ↦ M)
    (rSmall.concat rCat hsc₁) (rPool.concat rCat hsc₂) hsub_all
  rw [hM'_eq] at hstep
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget (rSmall.concat rCat hsc₁) hdisj₁] at hstep
  rw [habs] at hstep
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget (rPool.concat rCat hsc₂) hdisj₂]
  exact hstep

/-- Drop a clean `t`-qubit register `rTrash` from the target of a catalytic subroutine when
`U_full` commutes with `|0⟩⟨0|_{rTrash}` and equals `U_eff` on that subspace. -/
theorem RealizesCatalyticSubroutine.dropCleanReg {Var : Type} [DecidableEq Var]
    {n k t m b : ℕ}
    (rTarget : QRegister k n) (rTrash : QRegister t n) (rScr : QRegister m n) (rCat : QRegister b n)
    (h_kt : rTarget.DisjointWires rTrash)
    (h_sc : rScr.DisjointWires rCat)
    (h_k_sc : rTarget.DisjointWires (rScr.concat rCat h_sc))
    (h_t_sc : rTrash.DisjointWires (rScr.concat rCat h_sc))
    (U_full : Unitary (2 ^ (k + t))) (U_eff : Unitary (2 ^ k))
    (hcomm : rTrash.basisOutcomeProjector 0 *
        ((rTarget.concat rTrash h_kt).embedUnitary U_full).1 =
      ((rTarget.concat rTrash h_kt).embedUnitary U_full).1 *
        rTrash.basisOutcomeProjector 0)
    (hzero : rTrash.basisOutcomeProjector 0 *
        ((rTarget.concat rTrash h_kt).embedUnitary U_full).1 *
        rTrash.basisOutcomeProjector 0 =
      rTrash.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1 *
        rTrash.basisOutcomeProjector 0)
    {P : QProg Var (2 ^ n)}
    (h : RealizesCatalyticSubroutine (rTarget.concat rTrash h_kt) rScr rCat h_sc
      (disjoint_concat_left h_kt h_k_sc h_t_sc) U_full P) :
    let h_ts : rTrash.DisjointWires rScr := by
      rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)
    let h_tsc_c : (rTrash.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j)) h_sc
    let h_k_tsc : rTarget.DisjointWires (rTrash.concat rScr h_ts) :=
      disjoint_concat_right h_ts h_kt
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_k_sc.ne i (Fin.castAdd b j))
    RealizesCatalyticSubroutine rTarget (rTrash.concat rScr h_ts) rCat h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_k_sc.ne i (Fin.natAdd m j)))
      U_eff P := by
  intro h_ts h_tsc_c h_k_tsc
  dsimp only [RealizesCatalyticSubroutine, RealizesCleanSubroutine, Triple]
  intro V hV M Δ
  let rRest := rScr.concat rCat h_sc
  let rAll := (rTrash.concat rScr h_ts).concat rCat h_tsc_c
  set P0 := rTrash.basisOutcomeProjector 0
  set Pr := rRest.basisOutcomeProjector 0
  set Pa := rAll.basisOutcomeProjector 0
  set Uf := ((rTarget.concat rTrash h_kt).embedUnitary U_full).1
  set Ue := (rTarget.embedUnitary U_eff).1
  have h_pt_comm : P0 * Pr = Pr * P0 := by
    have hc1 : P0 * rScr.basisOutcomeProjector 0 = rScr.basisOutcomeProjector 0 * P0 :=
      QRegister.embedMatrix_comm_of_disjoint rTrash rScr h_ts (compProj 0) (compProj 0)
    have hc2 : P0 * rCat.basisOutcomeProjector 0 = rCat.basisOutcomeProjector 0 * P0 :=
      QRegister.embedMatrix_comm_of_disjoint rTrash rCat
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j))
        (compProj 0) (compProj 0)
    rw [show Pr = rScr.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 from
      basisOutcomeProjector_zero_concat rScr rCat h_sc, ← Matrix.mul_assoc, hc1,
      Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
  have hP_all : Pa = P0 * Pr := by
    change rAll.basisOutcomeProjector 0 = _
    rw [basisOutcomeProjector_zero_concat (rTrash.concat rScr h_ts) rCat h_tsc_c,
      basisOutcomeProjector_zero_concat rTrash rScr h_ts,
      show Pr = rScr.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 from
        basisOutcomeProjector_zero_concat rScr rCat h_sc, Matrix.mul_assoc]
  let M_a : Observable (Fin (2 ^ n)) :=
    (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) rTrash) default
  have hM_a_le : CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_a) rRest =
      CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) rAll := by
    funext σ; apply Subtype.ext; apply Subtype.ext
    change Pr * (P0 * M.1.1 * P0ᴴ) * Prᴴ = Pa * M.1.1 * Paᴴ
    rw [QRegister.basisOutcomeProjector_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose,
      QRegister.basisOutcomeProjector_conjTranspose]
    calc Pr * (P0 * M.1.1 * P0) * Pr = (Pr * P0) * M.1.1 * (P0 * Pr) := by simp only [Matrix.mul_assoc]
      _ = (P0 * Pr) * M.1.1 * (P0 * Pr) := by rw [h_pt_comm.symm]
      _ = Pa * M.1.1 * Pa := by rw [hP_all]
  have hmid := h V hV M_a Δ
  have hpre_eq :
      CQAssertion.restrictToZeroAncilla
        (CQAssertion.qAssign ((rTarget.concat rTrash h_kt).embedUnitary U_full)
          (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_a) rRest)) rRest =
      CQAssertion.restrictToZeroAncilla
        (CQAssertion.qAssign (rTarget.embedUnitary U_eff)
          (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) rAll)) rAll := by
    rw [hM_a_le]
    have hPr_idem : Pr * Pr = Pr := QRegister.basisOutcomeProjector_mul_self rRest 0
    have hPa_idem : Pa * Pa = Pa := QRegister.basisOutcomeProjector_mul_self rAll 0
    have hPr_all : Pr * Pa = Pa := by rw [hP_all, ← Matrix.mul_assoc, h_pt_comm.symm, Matrix.mul_assoc, hPr_idem]
    have hall_Pr : Pa * Pr = Pa := by rw [hP_all, Matrix.mul_assoc, hPr_idem]
    have hzeroH : P0 * Ufᴴ * P0 = P0 * Ueᴴ * P0 := by
      have h1 := congrArg Matrix.conjTranspose hzero
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show P0ᴴ = P0 from QRegister.basisOutcomeProjector_conjTranspose rTrash 0] at h1
      simpa only [Matrix.mul_assoc] using h1
    have hP0_UfH : P0 * Ufᴴ = Ufᴴ * P0 := by
      have h1 := congrArg Matrix.conjTranspose hcomm
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show P0ᴴ = P0 from QRegister.basisOutcomeProjector_conjTranspose rTrash 0] at h1; exact h1.symm
    have hPr_Uf : Pr * Uf = Uf * Pr :=
      QRegister.embedMatrix_comm_of_disjoint rRest (rTarget.concat rTrash h_kt)
        (disjoint_concat_left h_kt h_k_sc h_t_sc).symm (compProj 0) U_full.1
    have hPr_UfH : Pr * Ufᴴ = Ufᴴ * Pr := by
      have h1 := congrArg Matrix.conjTranspose hPr_Uf
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show Prᴴ = Pr from QRegister.basisOutcomeProjector_conjTranspose rRest 0] at h1; exact h1.symm
    have hPa_sub : Pa * Uf * Pa = Pa * Ue * Pa := by
      calc Pa * Uf * Pa = (Pr * P0) * Uf * (P0 * Pr) := by rw [hP_all, h_pt_comm.symm]
        _ = Pr * (P0 * Uf * P0) * Pr := by simp only [Matrix.mul_assoc]
        _ = Pr * (P0 * Ue * P0) * Pr := by rw [hzero]
        _ = (Pr * P0) * Ue * (P0 * Pr) := by simp only [Matrix.mul_assoc]
        _ = Pa * Ue * Pa := by rw [hP_all, h_pt_comm.symm]
    have hPa_subH : Pa * Ufᴴ * Pa = Pa * Ueᴴ * Pa := by
      calc Pa * Ufᴴ * Pa = (Pr * P0) * Ufᴴ * (P0 * Pr) := by rw [hP_all, h_pt_comm.symm]
        _ = Pr * (P0 * Ufᴴ * P0) * Pr := by simp only [Matrix.mul_assoc]
        _ = Pr * (P0 * Ueᴴ * P0) * Pr := by rw [hzeroH]
        _ = (Pr * P0) * Ueᴴ * (P0 * Pr) := by simp only [Matrix.mul_assoc]
        _ = Pa * Ueᴴ * Pa := by rw [hP_all, h_pt_comm.symm]
    have hPa_Uf : Pa * Uf = Uf * Pa := by
      rw [hP_all, Matrix.mul_assoc, hPr_Uf, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    have hPa_UfH : Pa * Ufᴴ = Ufᴴ * Pa := by
      rw [hP_all, Matrix.mul_assoc, hPr_UfH, ← Matrix.mul_assoc, hP0_UfH, Matrix.mul_assoc]
    have h1 : Pr * Ufᴴ * Pa = Pa * Ufᴴ * Pa := by
      calc Pr * Ufᴴ * Pa = Pr * (Ufᴴ * Pa) := by rw [Matrix.mul_assoc]
        _ = Pr * (Pa * Ufᴴ) := by rw [← hPa_UfH]
        _ = (Pr * Pa) * Ufᴴ := by rw [← Matrix.mul_assoc]
        _ = Pa * Ufᴴ := by rw [hPr_all]
        _ = (Pa * Pa) * Ufᴴ := by rw [hPa_idem]
        _ = Pa * (Ufᴴ * Pa) := by rw [Matrix.mul_assoc, hPa_UfH]
        _ = Pa * Ufᴴ * Pa := by rw [← Matrix.mul_assoc]
    have h2 : Pa * Uf * Pr = Pa * Uf * Pa := by
      calc Pa * Uf * Pr = (Uf * Pa) * Pr := by rw [hPa_Uf]
        _ = Uf * (Pa * Pr) := by rw [Matrix.mul_assoc]
        _ = Uf * Pa := by rw [hall_Pr]
        _ = Uf * (Pa * Pa) := by rw [hPa_idem]
        _ = (Pa * Uf) * Pa := by rw [← Matrix.mul_assoc, hPa_Uf]
    funext σ; apply Subtype.ext; apply Subtype.ext
    change Pr * (Ufᴴ * (Pa * M.1.1 * Paᴴ) * Ufᴴᴴ) * Prᴴ = Pa * (Ueᴴ * (Pa * M.1.1 * Paᴴ) * Ueᴴᴴ) * Paᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      QRegister.basisOutcomeProjector_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose]
    calc Pr * (Ufᴴ * (Pa * M.1.1 * Pa) * Uf) * Pr
        = (Pr * Ufᴴ * Pa) * M.1.1 * (Pa * Uf * Pr) := by simp only [Matrix.mul_assoc]
      _ = (Pa * Ufᴴ * Pa) * M.1.1 * (Pa * Uf * Pa) := by rw [h1, h2]
      _ = (Pa * Ueᴴ * Pa) * M.1.1 * (Pa * Ue * Pa) := by rw [hPa_subH, hPa_sub]
      _ = Pa * (Ueᴴ * (Pa * M.1.1 * Pa) * Ue) * Pa := by simp only [Matrix.mul_assoc]
  rw [hM_a_le] at hmid hpre_eq
  rw [hpre_eq] at hmid
  exact hmid

/-! ## Section 2: `QROM ;; givensGateList ;; QROM` Exact Action -/

theorem chunkFallback_comm_proj0 {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr K : ℕ) (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    let bufW := len * w
    let U_q := (qromInChunkEmb N bAddr bufW).embedUnitary (qromEffUnitary bAddr bufW 0 K tbl)
    let U_g := (givInChunkEmb N bAddr bufW).embedUnitary
      (givensGateListUnitary (N := N) w start len hbound fwd is)
    let U_all := U_q * (U_g * U_q)
    let P0 := (QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl :
      QRegister bufW ((2 * N + (1 + bAddr)) + bufW)).basisOutcomeProjector 0
    P0 * U_all.1 = U_all.1 * P0 := by
  intro bufW U_q U_g U_all P0
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero]
  let γ : BitAssignment (2 * N + (1 + bAddr)) := fun j ↦ β (Fin.castAdd bufW j)
  let δ : BitAssignment bufW := fun j ↦ β (Fin.natAdd (2 * N + (1 + bAddr)) j)
  have hβ : β = Fin.addCases γ δ := funext fun q ↦
    Fin.addCases (fun qk ↦ by simp [γ]) (fun qt ↦ by simp [δ]) q
  have hact : U_all.1 *ᵥ ket β =
      ∑ κs : BitAssignment (2 * N),
        ((givensListOnSys (N := N) w start len hbound fwd is
            (bitsVal (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl γ j))).1
          ((basisBits (2 * N)).symm κs)
          ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j))) •
        ket (Fin.addCases (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) δ) := by
    rw [hβ, show U_all.1 *ᵥ ket (Fin.addCases γ δ) =
        U_q.1 *ᵥ ((U_g * U_q).1 *ᵥ ket (Fin.addCases γ δ)) by
      rw [show U_all.1 = U_q.1 * (U_g * U_q).1 from rfl, ← Matrix.mulVec_mulVec]]
    rw [chunkPrepUnitary_mulVec_ket (N := N) w start len hbound bAddr K tbl fwd is γ δ,
      Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun κs _ ↦ ?_
    rw [Matrix.mulVec_smul, ket_qromInChunkEmb]
    congr 2; funext q
    refine Fin.addCases (fun qk ↦ by rw [Fin.addCases_left, Fin.addCases_left])
      (fun qt ↦ by rw [Fin.addCases_right, Fin.addCases_right]; dsimp only [bufW]; simp [add_assoc, CharTwo.add_self_eq_zero]) q
  rw [hact, Matrix.mulVec_sum]
  by_cases hb0 : ∀ j : Fin bufW, β ((QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl).wires j) = 0
  · rw [ite_eq_left hb0, hact]
    refine Finset.sum_congr rfl fun κs _ ↦ ?_
    rw [Matrix.mulVec_smul, ket_basisOutcomeProjector_zero,
      ite_eq_left (fun j ↦ by
        rw [show (QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl).wires j =
            Fin.natAdd (2 * N + (1 + bAddr)) j from Fin.ext (by simp [QRegister.block, Fin.val_natAdd]),
          Fin.addCases_right]
        have := hb0 j
        rwa [show (QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl).wires j =
            Fin.natAdd (2 * N + (1 + bAddr)) j from Fin.ext (by simp [QRegister.block, Fin.val_natAdd])] at this)]
  · rw [ite_eq_right hb0, Matrix.mulVec_zero]
    symm
    have hzero_term : ∀ κs : BitAssignment (2 * N),
        P0 *ᵥ ((givensListOnSys (N := N) w start len hbound fwd is
            (bitsVal (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl γ j))).1
          ((basisBits (2 * N)).symm κs)
          ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j)) •
        ket (Fin.addCases (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) δ)) = 0 := fun κs ↦ by
      rw [Matrix.mulVec_smul, ket_basisOutcomeProjector_zero,
        ite_eq_right (fun h ↦ hb0 fun j ↦ by
          have hj := h j
          rw [show (QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl).wires j =
              Fin.natAdd (2 * N + (1 + bAddr)) j from Fin.ext (by simp [QRegister.block, Fin.val_natAdd]),
            Fin.addCases_right] at hj
          exact (show β ((QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl).wires j) = δ j from by
            dsimp only [δ]; congr 1).trans hj),
        smul_zero]
    exact (Finset.sum_eq_zero fun κs _ ↦ hzero_term κs).symm

private theorem decodeAngVal_mod (w len : ℕ) (i : Fin len) (val : ℕ) :
    decodeAngVal w i.val (val % 2 ^ (len * w)) = decodeAngVal w i.val val := by
  unfold decodeAngVal
  refine congrArg bitsVal (funext fun b ↦ ?_)
  unfold decodeAngBit
  have hlt : i.val * w + b.val < len * w := by
    have hi := i.isLt; have hb := b.isLt
    calc i.val * w + b.val < i.val * w + w := by omega
      _ = (i.val + 1) * w := by ring
      _ ≤ len * w := Nat.mul_le_mul_right w hi
  rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]

private theorem givensGateOneOnSys_mod {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (i : Fin len) (val : ℕ) :
    givensGateOneOnSys (N := N) w start len hbound fwd i (val % 2 ^ (len * w)) =
      givensGateOneOnSys (N := N) w start len hbound fwd i val := by
  have hd : decodeAngVal w i.val (val % 2 ^ (len * w)) = decodeAngVal w i.val val :=
    decodeAngVal_mod w len i val
  simp only [givensGateOneOnSys, hd]

private theorem givensListOnSys_mod {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (is : List (Fin len)) (val : ℕ) :
    givensListOnSys (N := N) w start len hbound fwd is (val % 2 ^ (len * w)) =
      givensListOnSys (N := N) w start len hbound fwd is val := by
  unfold givensListOnSys
  exact congrArg (fun f : Fin len → Unitary (2 ^ (2 * N)) → Unitary (2 ^ (2 * N)) ↦
    is.foldr f 1) (funext fun i ↦ funext fun acc ↦
      congrArg (acc * ·) (givensGateOneOnSys_mod w start len hbound fwd i val))

theorem chunkFallback_proj0_eq {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr K : ℕ) (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    let bufW := len * w
    let U_q := (qromInChunkEmb N bAddr bufW).embedUnitary (qromEffUnitary bAddr bufW 0 K tbl)
    let U_g := (givInChunkEmb N bAddr bufW).embedUnitary
      (givensGateListUnitary (N := N) w start len hbound fwd is)
    let U_all := U_q * (U_g * U_q)
    let rBuf : QRegister bufW ((2 * N + (1 + bAddr)) + bufW) :=
      QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl
    let rKeep : QRegister (2 * N + (1 + bAddr)) ((2 * N + (1 + bAddr)) + bufW) :=
      QRegister.block 0 (2 * N + (1 + bAddr)) (by omega)
    let P0 := rBuf.basisOutcomeProjector 0
    P0 * U_all.1 * P0 =
      P0 * (rKeep.embedUnitary (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is)).1 * P0 := by
  intro bufW U_q U_g U_all rBuf rKeep P0
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero]
  by_cases hb0 : ∀ j : Fin bufW, β (rBuf j) = 0
  · rw [ite_eq_left hb0]
    let γ : BitAssignment (2 * N + (1 + bAddr)) := fun j ↦ β (Fin.castAdd bufW j)
    have hβ : β = Fin.addCases γ 0 := funext fun q ↦
      Fin.addCases (fun qk ↦ by simp [γ]) (fun qt ↦ by
        simp only [Fin.addCases_right, Pi.zero_apply]; exact hb0 qt) q
    rw [hβ]
    rw [show P0 *ᵥ (U_all.1 *ᵥ ket (Fin.addCases γ 0)) =
        P0 *ᵥ (U_q.1 *ᵥ ((U_g * U_q).1 *ᵥ ket (Fin.addCases γ 0))) by
      rw [show U_all.1 = U_q.1 * (U_g * U_q).1 from rfl, ← Matrix.mulVec_mulVec]]
    rw [chunkPrepUnitary_mulVec_ket (N := N) w start len hbound bAddr K tbl fwd is γ 0,
      Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hadd0 : ∀ (x : BitAssignment bufW), (fun j ↦ (0 : BitAssignment bufW) j + x j) = x :=
      fun x ↦ funext fun j ↦ zero_add (x j)
    have hLHS : ∑ κs : BitAssignment (2 * N),
        P0 *ᵥ (U_q.1 *ᵥ
          (((givensListOnSys (N := N) w start len hbound fwd is
              (bitsVal (fun j ↦ (0 : BitAssignment bufW) j +
                chunkTrashFn (N := N) bAddr bufW K tbl γ j))).1
            ((basisBits (2 * N)).symm κs)
            ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j))) •
          ket (Fin.addCases (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j))
            (fun j ↦ (0 : BitAssignment bufW) j +
              chunkTrashFn (N := N) bAddr bufW K tbl (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) j)))) =
      ∑ κs : BitAssignment (2 * N),
        (((givensListOnSys (N := N) w start len hbound fwd is
            (bitsVal (chunkTrashFn (N := N) bAddr bufW K tbl γ))).1
          ((basisBits (2 * N)).symm κs)
          ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j))) •
        ket (Fin.addCases (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) 0)) := by
      refine Finset.sum_congr rfl fun κs _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ket_qromInChunkEmb, ket_basisOutcomeProjector_zero]
      have hzero : (fun j : Fin bufW ↦
          ((0 : BitAssignment bufW) j +
            chunkTrashFn (N := N) bAddr bufW K tbl (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) j) +
            chunkTrashFn (N := N) bAddr bufW K tbl (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) j) = 0 :=
        funext fun j ↦ by simp [add_assoc, CharTwo.add_self_eq_zero]
      rw [hzero, ite_eq_left (fun j ↦ by
        rw [show rBuf.wires j = Fin.natAdd (2 * N + (1 + bAddr)) j from
            Fin.ext (by simp [rBuf, QRegister.block, Fin.val_natAdd]),
          Fin.addCases_right]; rfl), hadd0]
    rw [hLHS, embedUnitary_mulVec_ket rKeep]
    have hloc : localIdx rKeep (Fin.addCases γ 0) = (basisBits (2 * N + (1 + bAddr))).symm γ := by
      unfold localIdx; congr 1; funext j
      rw [show rKeep.wires j = Fin.castAdd bufW j from
          Fin.ext (by simp [rKeep, QRegister.block, Fin.val_castAdd])]
      exact Fin.addCases_left j
    rw [hloc]
    have hRHS_eq : ∀ (x : BitAssignment (2 * N + (1 + bAddr))),
        (streamedGivensChunkUnitary (N := N) w start len hbound bAddr K tbl fwd is).1
          ((basisBits (2 * N + (1 + bAddr))).symm x) ((basisBits (2 * N + (1 + bAddr))).symm γ) =
        if (fun j : Fin (1 + bAddr) ↦ x (Fin.natAdd (2 * N) j)) =
            (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) then
          (givensListOnSys (N := N) w start len hbound fwd is
              (bitsVal (chunkTrashFn (N := N) bAddr bufW K tbl γ))).1
            ((basisBits (2 * N)).symm fun j ↦ x (Fin.castAdd (1 + bAddr) j))
            ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j))
        else 0 := fun x ↦ by
      unfold streamedGivensChunkUnitary blockDiagUnitary blockDiagMat
      dsimp only; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      by_cases hca : (fun j : Fin (1 + bAddr) ↦ x (Fin.natAdd (2 * N) j)) =
          (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j))
      · rw [ite_eq_left hca, ite_eq_left hca]
        by_cases hc : γ (Fin.natAdd (2 * N) 0) = 1
        · have hc' : γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) = 1 := hc
          rw [ite_eq_left hc]; unfold chunkTrashFn; rw [ite_eq_left hc']
          have htbl : tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW =
              bitsVal (basisBits bufW ⟨tbl (unaryIterEffIdx bAddr 0 K fun j ↦
                γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW,
                Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩) := by
            unfold bitsVal; rw [Equiv.symm_apply_apply]
          rw [← htbl, givensListOnSys_mod]
        · have hc' : γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) ≠ 1 := hc
          rw [ite_eq_right hc]; unfold chunkTrashFn; rw [ite_eq_right hc']
          have h0 : bitsVal (0 : BitAssignment bufW) = 0 := by
            have hb0 : (0 : BitAssignment bufW) = basisBits bufW 0 := by
              funext b; simp [basisBits_eq_div_mod]
            rw [hb0]; unfold bitsVal; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits bufW) 0)
          rw [h0, givensListOnSys_zero]
      · rw [ite_eq_right hca, ite_eq_right hca]
    have hterm_eq : ∀ (κs : BitAssignment (2 * N)) (κca : BitAssignment (1 + bAddr)),
        P0 *ᵥ ((streamedGivensChunkUnitary (N := N) w start len hbound bAddr K tbl fwd is).1
            ((basisBits (2 * N + (1 + bAddr))).symm (Fin.addCases κs κca))
            ((basisBits (2 * N + (1 + bAddr))).symm γ) •
          ket (writeReg (Fin.addCases γ 0) rKeep (Fin.addCases κs κca))) =
        if κca = fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j) then
          (givensListOnSys (N := N) w start len hbound fwd is
              (bitsVal (chunkTrashFn (N := N) bAddr bufW K tbl γ))).1
            ((basisBits (2 * N)).symm κs)
            ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j)) •
          ket (Fin.addCases (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) 0)
        else 0 := fun κs κca ↦ by
      rw [Matrix.mulVec_smul, hRHS_eq]
      by_cases hκ : κca = fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)
      · subst hκ
        have hR : (fun j : Fin (1 + bAddr) ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j ↦ γ (Fin.natAdd (2 * N) j))
              (Fin.natAdd (2 * N) j)) =
            (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) :=
          funext fun j ↦ Fin.addCases_right j
        have hL : (fun j : Fin (2 * N) ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j ↦ γ (Fin.natAdd (2 * N) j))
              (Fin.castAdd (1 + bAddr) j)) = κs :=
          funext fun j ↦ Fin.addCases_left j
        have hwr : writeReg (Fin.addCases γ 0) rKeep (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) =
            Fin.addCases (Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j)) 0 := by
          funext q; refine Fin.addCases (fun qk ↦ ?_) (fun qt ↦ ?_) q
          · rw [show Fin.castAdd bufW qk = rKeep.wires qk from
                Fin.ext (by simp [rKeep, QRegister.block, Fin.val_castAdd]),
              writeReg_apply_reg,
              show rKeep.wires qk = Fin.castAdd bufW qk from
                Fin.ext (by simp [rKeep, QRegister.block, Fin.val_castAdd]),
              Fin.addCases_left]
          · rw [writeReg_apply_of_not_mem _ _ _ _ (by
              rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj
              simp [rKeep, QRegister.block, Fin.val_natAdd] at hv; omega),
              Fin.addCases_right, Fin.addCases_right]
        rw [ite_eq_left rfl, ite_eq_left hR, hL, hwr, ket_basisOutcomeProjector_zero,
          ite_eq_left (fun j ↦ by
            rw [show rBuf.wires j = Fin.natAdd (2 * N + (1 + bAddr)) j from
                Fin.ext (by simp [rBuf, QRegister.block, Fin.val_natAdd]),
              Fin.addCases_right]; rfl)]
      · have hR : (fun j : Fin (1 + bAddr) ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) κs κca (Fin.natAdd (2 * N) j)) ≠
            (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) := by
          intro h; apply hκ; funext j; simpa [Fin.addCases_right] using congrFun h j
        rw [ite_eq_right hκ, ite_eq_right hR, zero_smul]
    rw [Matrix.mulVec_sum]
    rw [← Equiv.sum_comp (basisBits (2 * N + (1 + bAddr))).symm]
    let e : BitAssignment (2 * N) × BitAssignment (1 + bAddr) ≃ BitAssignment (2 * N + (1 + bAddr)) :=
      { toFun := fun p ↦ Fin.addCases p.1 p.2
        invFun := fun x ↦ (fun j ↦ x (Fin.castAdd _ j), fun j ↦ x (Fin.natAdd (2 * N) j))
        left_inv := fun ⟨p1, p2⟩ ↦ by ext j <;> simp
        right_inv := fun x ↦ funext fun idx ↦ Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) idx }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun κs _ ↦ ?_
    symm
    rw [Finset.sum_congr rfl fun κca _ ↦ by
      simp only [e, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact hterm_eq κs κca]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right hb0, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-! ## Section 3: Catalytic Proofs for `QROM ;; givensGateList`, Fallback, and Streamed Chunks -/

private theorem qrom_leaf_eq_classical {Var : Type} {bufW n : ℕ} (v : Var)
    (bAddr : ℕ) (ctrl : Wire n) (rAddr rAncQ : QRegister bAddr n) (rAngBuf : QRegister bufW n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ bAddr)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) :
    let _ := Classical.propDecidable
    unaryIterCtrl (Var := Var) v
      (fun c val ↦
        if h : ∀ j : Fin bufW, c ≠ rAngBuf j then
          cnotFanout c rAngBuf
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
        else .identity)
      bAddr ctrl rAddr rAncQ lo len hlen hbound h_ca h_caq h_aaq tbl =
    unaryIterCtrl (Var := Var) v
      (fun c val ↦
        if h : (QRegister.singleton c).DisjointWires rAngBuf then cnotFanout c rAngBuf h val
        else .identity)
      bAddr ctrl rAddr rAncQ lo len hlen hbound h_ca h_caq h_aaq tbl := by
  intro _
  congr 1; funext c val
  have hiff : (∀ j : Fin bufW, c ≠ rAngBuf j) ↔ (QRegister.singleton c).DisjointWires rAngBuf := by
    rw [QRegister.disjoint_iff]; exact ⟨fun h i j ↦ by simpa [QRegister.singleton_apply] using h j,
      fun h j ↦ by simpa [QRegister.singleton_apply] using h 0 j⟩
  by_cases h : ∀ j : Fin bufW, c ≠ rAngBuf j
  · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
  · rw [dite_eq_right h, dite_eq_right (mt hiff.mpr h)]

/-- Shared catalytic proof for the `QROM` step lifted to `rKT = rKeep ⊕ rAngBuf`. -/
theorem qromInChunk_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (len : ℕ) (bAddr K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ bAddr)
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister bAddr n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister bAddr n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) :
    let bufW := len * w
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let rKT := rKeep.concat rAngBuf (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
    let rScr := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let hsc : rScr.DisjointWires rCat :=
      disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm)
    let hdisj : rKT.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_right hsc
        (disjoint_concat_left _
          (disjoint_concat_left _ (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
            (disjoint_concat_left h_ca
              (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
              (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
          (disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)))
        (disjoint_concat_left _ (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)) h_bcat)
    RealizesCatalyticSubroutine rKT rScr rCat hsc hdisj
      ((qromInChunkEmb N bAddr bufW).embedUnitary (qromEffUnitary bAddr bufW 0 K tbl))
      (unaryIterCtrl (Var := Var) v
        (fun c val ↦
          if h : ∀ j : Fin bufW, c ≠ rAngBuf j then
            cnotFanout c rAngBuf
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
          else .identity)
        bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl).compile := by
  intro bufW rCA rKeep rKT rScr hsc hdisj
  have hq_raw := unaryIterQROM_cleanSim (Var := Var) v rAngBuf bAddr ctrl rAddr rAncQ 0 K hlenK hboundK
    h_ca h_caq h_aaq h_cb h_ab h_baq.symm tbl
  have hcomp_q : ∀ idx,
      ((QRegister.singleton ctrl).concat (rAddr.concat rAngBuf h_ab)
        (disjoint_concat_right h_ab h_ca h_cb)) idx =
      rKT (qromInChunkEmb N bAddr bufW idx) := fun idx ↦ by
    by_cases h0 : idx.val = 0
    · have hi : idx = Fin.castAdd (bAddr + bufW) 0 := Fin.ext h0
      rw [hi, QRegister.concat_apply_left]
      have he : (qromInChunkEmb N bAddr bufW).wires (Fin.castAdd (bAddr + bufW) 0) =
          Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) := by
        rw [qromInChunkEmb_apply, qromInChunkEmbFn, dite_eq_left (by simp [Fin.val_castAdd])]
      rw [he, QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]
    · by_cases h1 : idx.val < 1 + bAddr
      · have hi : idx = Fin.natAdd 1 (Fin.castAdd bufW ⟨idx.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_left]
        have he : (qromInChunkEmb N bAddr bufW).wires (Fin.natAdd 1 (Fin.castAdd bufW ⟨idx.val - 1, by omega⟩)) =
            Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩)) := by
          rw [qromInChunkEmb_apply, qromInChunkEmbFn,
            dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
          exact congrArg (fun x ↦ Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.natAdd 1 x))) (Fin.ext (by simp [Fin.val_natAdd]))
        rw [he, QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_right]
      · have hi : idx = Fin.natAdd 1 (Fin.natAdd bAddr ⟨idx.val - (1 + bAddr), by have := idx.isLt; omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_right]
        have he : (qromInChunkEmb N bAddr bufW).wires (Fin.natAdd 1 (Fin.natAdd bAddr ⟨idx.val - (1 + bAddr), by have := idx.isLt; omega⟩)) =
            Fin.natAdd (2 * N + (1 + bAddr)) ⟨idx.val - (1 + bAddr), by have := idx.isLt; omega⟩ := by
          rw [qromInChunkEmb_apply, qromInChunkEmbFn,
            dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd])]
          exact congrArg (Fin.natAdd _) (Fin.ext (by simp [Fin.val_natAdd]; omega))
        rw [he, QRegister.concat_apply_right]
  have hq_sub := CleanSim.ofSubTarget (qromInChunkEmb N bAddr bufW) hcomp_q hq_raw
  have hq_pool := CleanSim.ofSubScratch (rPool := rScr)
    (disjoint_concat_left _
      (disjoint_concat_left _ (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
        (disjoint_concat_left h_ca
          (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
          (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
      (disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)))
    (fun i ↦ ⟨Fin.natAdd w (Fin.natAdd (w - 1) i), by
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right]⟩)
    hq_sub
  dsimp only [bufW]
  have hq_eq : unaryIterCtrl (Var := Var) v
      (fun c val ↦
        if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
          cnotFanout c rAngBuf
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
        else .identity)
      bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl =
    unaryIterCtrl (Var := Var) v
      (fun c val ↦
        let _ := Classical.propDecidable
        if h : (QRegister.singleton c).DisjointWires rAngBuf then cnotFanout c rAngBuf h val
        else .identity)
      bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl := by
    congr 1; funext c val
    have hiff : (∀ j : Fin (len * w), c ≠ rAngBuf j) ↔
        (QRegister.singleton c).DisjointWires rAngBuf := by
      rw [QRegister.disjoint_iff]; exact ⟨fun h i j ↦ by simpa [QRegister.singleton_apply] using h j,
        fun h j ↦ by simpa [QRegister.singleton_apply] using h 0 j⟩
    let _ := Classical.propDecidable
    by_cases h : ∀ j : Fin (len * w), c ≠ rAngBuf j
    · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
    · rw [dite_eq_right h, dite_eq_right (mt hiff.mpr h)]
  have hq_fin := RealizesCatalyticSubroutine.ofCleanSim rKT rScr rCat hsc hdisj _ _ hq_pool
  convert hq_fin using 2

/-- Shared catalytic proof for `QROM ;; givensGateList` on `rKT = rKeep ⊕ rAngBuf`. -/
theorem qromGivensPrep_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ bAddr)
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister bAddr n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister bAddr n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    let bufW := len * w
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let rKT := rKeep.concat rAngBuf (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
    let rScr := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let hsc : rScr.DisjointWires rCat :=
      disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm)
    let hdisj : rKT.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_right hsc
        (disjoint_concat_left _
          (disjoint_concat_left _ (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
            (disjoint_concat_left h_ca
              (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
              (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
          (disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)))
        (disjoint_concat_left _ (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)) h_bcat)
    let U_q := (qromInChunkEmb N bAddr bufW).embedUnitary (qromEffUnitary bAddr bufW 0 K tbl)
    let U_g := (givInChunkEmb N bAddr bufW).embedUnitary
      (givensGateListUnitary (N := N) w start len hbound fwd is)
    let qrom := unaryIterCtrl (Var := Var) v
      (fun c val ↦
        if h : ∀ j : Fin bufW, c ≠ rAngBuf j then
          cnotFanout c rAngBuf
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
        else .identity)
      bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
    let giv := givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAncG
      h_sb h_sm h_scat h_sag h_bm h_bcat h_bag h_mcat h_mag h_catag fwd is
    RealizesCatalyticSubroutine rKT rScr rCat hsc hdisj (U_g * U_q) (qrom.seq giv).compile := by
  intro bufW rCA rKeep rKT rScr hsc hdisj U_q U_g qrom giv
  have hq_cat := qromInChunk_cat (Var := Var) v w len bAddr K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq tbl
  have hg_raw := givensGateListDyn_cat (Var := Var) v w hw start len hbound
    rSys rAngBuf rMask rCat rAncG h_sb h_sm h_scat h_sag h_bm h_bcat h_bag h_mcat h_mag h_catag fwd is
  have hcomp_g : ∀ idx, (rSys.concat rAngBuf h_sb) idx = rKT (givInChunkEmb N bAddr bufW idx) := fun idx ↦ by
    by_cases h0 : idx.val < 2 * N
    · have hi : idx = Fin.castAdd bufW ⟨idx.val, h0⟩ := Fin.ext rfl
      rw [hi, QRegister.concat_apply_left]
      have he : (givInChunkEmb N bAddr bufW).wires (Fin.castAdd bufW ⟨idx.val, h0⟩) =
          Fin.castAdd bufW (Fin.castAdd (1 + bAddr) ⟨idx.val, h0⟩) := by
        rw [givInChunkEmb_apply, givInChunkEmbFn, dite_eq_left (by simp [Fin.val_castAdd, h0])]
        rfl
      rw [he, QRegister.concat_apply_left, QRegister.concat_apply_left]
    · have hi : idx = Fin.natAdd (2 * N) ⟨idx.val - 2 * N, by have := idx.isLt; omega⟩ :=
        Fin.ext (by simp [Fin.val_natAdd]; omega)
      rw [hi, QRegister.concat_apply_right]
      have he : (givInChunkEmb N bAddr bufW).wires (Fin.natAdd (2 * N) ⟨idx.val - 2 * N, by have := idx.isLt; omega⟩) =
          Fin.natAdd (2 * N + (1 + bAddr)) ⟨idx.val - 2 * N, by have := idx.isLt; omega⟩ := by
        rw [givInChunkEmb_apply, givInChunkEmbFn, dite_eq_right (by simp [Fin.val_natAdd])]
        exact congrArg (Fin.natAdd _) (Fin.ext (by simp [Fin.val_natAdd]))
      rw [he, QRegister.concat_apply_right]
  have hg_sub := RealizesCatalyticSubroutine.ofSubTarget (givInChunkEmb N bAddr bufW) hcomp_g
    (hdisjT := disjoint_concat_right (disjoint_concat_left h_mag h_mcat h_catag.symm)
      (disjoint_concat_left _
        (disjoint_concat_left _ (disjoint_concat_right h_mag h_sm h_sag)
          (disjoint_concat_left h_ca (disjoint_concat_right h_mag h_cm h_cag)
            (disjoint_concat_right h_mag h_am h_aag)))
        (disjoint_concat_right h_mag h_bm h_bag))
      (disjoint_concat_left _ (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)) h_bcat))
    hg_raw
  have hg_pool := RealizesCatalyticSubroutine.ofSubScratch
    (disjoint_concat_left h_mag h_mcat h_catag.symm) hsc hdisj
    (fun i ↦ Fin.addCases
      (fun a ↦ ⟨Fin.castAdd _ a, by rw [QRegister.concat_apply_left, QRegister.concat_apply_left]⟩)
      (fun c ↦ ⟨Fin.natAdd w (Fin.castAdd bAddr c), by
        rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]⟩) i)
    hg_sub
  exact RealizesCatalyticSubroutine.seq hq_cat hg_pool

/-- Exact `RealizesCatalyticSubroutine` for `fallbackGivensChunkDyn`. -/
theorem fallbackGivensChunkDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ bAddr)
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister bAddr n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister bAddr n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let rScr := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let h_ts : rAngBuf.DisjointWires rScr :=
      disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)
    let h_tsc_c : (rAngBuf.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts h_bcat
        (disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm))
    let h_k_tsc : rKeep.DisjointWires (rAngBuf.concat rScr h_ts) :=
      disjoint_concat_right h_ts
        (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
        (disjoint_concat_left _
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
          (disjoint_concat_left h_ca
            (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
            (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
    RealizesCatalyticSubroutine rKeep (rAngBuf.concat rScr h_ts) rCat h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)))
      (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is)
      (fallbackGivensChunkDyn (Var := Var) v w hw start len hbound bAddr K hlenK hboundK
        rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
        h_sc h_sa h_sb h_sm h_scat h_sag h_saq
        h_ca h_cb h_cm h_ccat h_cag h_caq
        h_ab h_am h_acat h_aag h_aaq
        h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
        tbl fwd is).compile := by
  intro rCA rKeep rScr h_ts h_tsc_c h_k_tsc
  let bufW := len * w
  let h_kt : rKeep.DisjointWires rAngBuf :=
    disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab)
  let rKT := rKeep.concat rAngBuf h_kt
  have hprep := qromGivensPrep_cat (Var := Var) v w hw start len hbound bAddr K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq tbl fwd is
  have hq := qromInChunk_cat (Var := Var) v w len bAddr K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq tbl
  have hfull := RealizesCatalyticSubroutine.seq hprep hq
  -- Drop `rAngBuf` using `dropCleanReg` + `chunkFallback_comm_proj0` + `chunkFallback_proj0_eq`!
  have hP0_eq : rAngBuf.basisOutcomeProjector 0 = rKT.embedMatrix
      ((QRegister.block (2 * N + (1 + bAddr)) bufW le_rfl :
        QRegister bufW ((2 * N + (1 + bAddr)) + bufW)).basisOutcomeProjector 0) := by
    rw [QRegister.basisOutcomeProjector, QRegister.basisOutcomeProjector, ← embedMatrix_comp]
    intro j; exact (QRegister.concat_apply_right rKeep rAngBuf h_kt j).symm
  have hrk_eq : regComp rKT (QRegister.block 0 (2 * N + (1 + bAddr)) (by omega)) = rKeep :=
    congrArg QRegister.mk (Function.Embedding.ext fun j ↦ by
      have hj : (QRegister.block 0 (2 * N + (1 + bAddr)) (by omega)).wires j = Fin.castAdd bufW j :=
        Fin.ext (by simp [QRegister.block, Fin.val_castAdd])
      change rKT.wires ((QRegister.block 0 (2 * N + (1 + bAddr)) (by omega)).wires j) = rKeep.wires j
      rw [hj]; exact QRegister.concat_apply_left rKeep rAngBuf h_kt j)
  have hsc_in : rScr.DisjointWires rCat :=
    disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm)
  have h_k_sc : rKeep.DisjointWires (rScr.concat rCat hsc_in) :=
    disjoint_concat_right hsc_in
      (disjoint_concat_left _
        (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
        (disjoint_concat_left h_ca
          (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
          (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
      (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat))
  have h_t_sc : rAngBuf.DisjointWires (rScr.concat rCat hsc_in) :=
    disjoint_concat_right hsc_in h_ts h_bcat
  have hdrop := RealizesCatalyticSubroutine.dropCleanReg rKeep rAngBuf rScr rCat
    h_kt hsc_in h_k_sc h_t_sc _ _
    (by
      rw [hP0_eq, QRegister.embedUnitary_val, ← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_mul]
      exact congrArg rKT.embedMatrix (chunkFallback_comm_proj0 w start len hbound bAddr K tbl fwd is))
    (by
      rw [hP0_eq, show rKeep.embedUnitary (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is) =
          rKT.embedUnitary ((QRegister.block 0 (2 * N + (1 + bAddr)) (by omega) :
            QRegister (2 * N + (1 + bAddr)) ((2 * N + (1 + bAddr)) + bufW)).embedUnitary
              (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is)) from by
        rw [← embedUnitary_regComp, hrk_eq]]
      rw [QRegister.embedUnitary_val, QRegister.embedUnitary_val,
        ← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_mul,
        ← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_mul]
      exact congrArg rKT.embedMatrix (chunkFallback_proj0_eq w start len hbound bAddr K tbl fwd is))
    hfull
  exact hdrop

end QuantumComputation.THC
