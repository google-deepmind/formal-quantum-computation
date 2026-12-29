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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Select

/-!
# Complete Streamed, Strictly Hermitian Involutory `SELECT` for THC

Builds on `Select.lean` (`ofMeasureBatchClean`, `givensGateListDyn_cat`, `cswapRegDyn_cleanSim`,
`spinSwapCondDyn_cleanSim`) and `FermionDeinterleave.lean` to construct and verify:
1. `blockDiagUnitary`: exact block-diagonal unitary over an address register.
2. `givensChunkOnSys`: exact product of adjacent Givens rotations decoded from a packed word,
   matching `givensGateListUnitary` and `givensSweepUnitary`.
3. `streamedGivensChunkDyn`: single Angle-QROM streamed catalytic Givens chunk
   (`4*(K-1) + len*(8*w-4) + 4*(2^ru - 2 + (lenPh-1))` `T`, `0` `TOFF`, clean scratch, catalyst restored).
4. `streamedGivensSweepDyn`: full forward/inverse Givens sweep across chunks.
5. `orbitalReflectDeintDyn`: deinterleaved spin-controlled orbital reflection
   `S_1^{rSigma} · V · CZ(ctrl, q0) · V† · S_1^{rSigma}` matching `orbitalReflection`.
6. `thcSelectDyn`: exact strictly Hermitian, involutory THC `SELECT`
   `(-1)^{ctrl1 * rSign} · S^{ctrl2} · Z̃_1^{ctrl1} · Z̃_2^{ctrl2}` (`0` `TOFF`, `0` error).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Generic Catalytic Helpers & `blockDiagUnitary` -/

/-- Drop a clean single-qubit ancilla `anc` from the target register of a catalytic subroutine
when `U_full` commutes with `|0⟩⟨0|_anc` and acts as `U_eff` on that subspace. -/
theorem RealizesCatalyticSubroutine.dropCleanWire {Var : Type} [DecidableEq Var]
    {n k m b : ℕ}
    (rTarget : QRegister k n) (anc : Wire n) (rScr : QRegister m n) (rCat : QRegister b n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_sc : rScr.DisjointWires rCat)
    (h_t_sc : rTarget.DisjointWires (rScr.concat rCat h_sc))
    (h_a_sc : (QRegister.singleton anc).DisjointWires (rScr.concat rCat h_sc))
    (U_full : Unitary (2 ^ (k + 1))) (U_eff : Unitary (2 ^ k))
    (hcomm : ((QRegister.singleton anc).basisOutcomeProjector 0) *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_full).1 =
      ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_full).1 *
        ((QRegister.singleton anc).basisOutcomeProjector 0))
    (hzero : ((QRegister.singleton anc).basisOutcomeProjector 0) *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_full).1 *
        ((QRegister.singleton anc).basisOutcomeProjector 0) =
      ((QRegister.singleton anc).basisOutcomeProjector 0) *
        (rTarget.embedUnitary U_eff).1 *
        ((QRegister.singleton anc).basisOutcomeProjector 0))
    {P : QProg Var (2 ^ n)}
    (h : RealizesCatalyticSubroutine (rTarget.concat (QRegister.singleton anc) h_ta) rScr rCat h_sc
      (disjoint_concat_left h_ta h_t_sc h_a_sc) U_full P) :
    let h_as : (QRegister.singleton anc).DisjointWires rScr := by
      rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_a_sc.ne i (Fin.castAdd b j)
    let h_asc_c : ((QRegister.singleton anc).concat rScr h_as).DisjointWires rCat :=
      disjoint_concat_left h_as
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_a_sc.ne i (Fin.natAdd m j)) h_sc
    let h_t_asc : rTarget.DisjointWires ((QRegister.singleton anc).concat rScr h_as) :=
      disjoint_concat_right h_as h_ta
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j))
    RealizesCatalyticSubroutine rTarget ((QRegister.singleton anc).concat rScr h_as) rCat h_asc_c
      (disjoint_concat_right h_asc_c h_t_asc
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j)))
      U_eff P := by
  intro h_as h_asc_c h_t_asc
  dsimp only [RealizesCatalyticSubroutine, RealizesCleanSubroutine, Triple]
  intro V hV M Δ
  let rA := QRegister.singleton anc
  let rRest := rScr.concat rCat h_sc
  let rAll := (rA.concat rScr h_as).concat rCat h_asc_c
  let h_pa_comm : rA.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * rA.basisOutcomeProjector 0 := by
    have hc1 : rA.basisOutcomeProjector 0 * rScr.basisOutcomeProjector 0 =
        rScr.basisOutcomeProjector 0 * rA.basisOutcomeProjector 0 :=
      QRegister.embedMatrix_comm_of_disjoint rA rScr h_as (compProj 0) (compProj 0)
    have hc2 : rA.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 =
        rCat.basisOutcomeProjector 0 * rA.basisOutcomeProjector 0 :=
      QRegister.embedMatrix_comm_of_disjoint rA rCat
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [rA, QRegister.concat_apply_right] using h_a_sc.ne i (Fin.natAdd m j))
        (compProj 0) (compProj 0)
    rw [basisOutcomeProjector_zero_concat rScr rCat h_sc, ← Matrix.mul_assoc, hc1,
      Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
  have hP_all : rAll.basisOutcomeProjector 0 =
      rA.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 := by
    rw [basisOutcomeProjector_zero_concat (rA.concat rScr h_as) rCat h_asc_c,
      basisOutcomeProjector_zero_concat rA rScr h_as,
      basisOutcomeProjector_zero_concat rScr rCat h_sc, Matrix.mul_assoc]
  let M_a_fn : CQAssertion (Store Var) (2 ^ n) :=
    CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) rA
  let M_a : Observable (Fin (2 ^ n)) := M_a_fn default
  have hM_a_fn : (fun _ : Store Var ↦ M_a) = M_a_fn := by
    funext σ; rfl
  have hM_a_le : CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_a) rRest =
      CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) rAll := by
    funext σ; apply Subtype.ext; apply Subtype.ext
    change rRest.basisOutcomeProjector 0 * (rA.basisOutcomeProjector 0 * M.1.1 *
        (rA.basisOutcomeProjector 0)ᴴ) * (rRest.basisOutcomeProjector 0)ᴴ =
      rAll.basisOutcomeProjector 0 * M.1.1 * (rAll.basisOutcomeProjector 0)ᴴ
    have hL : rRest.basisOutcomeProjector 0 * (rA.basisOutcomeProjector 0 * M.1.1 *
        rA.basisOutcomeProjector 0) * rRest.basisOutcomeProjector 0 =
        rAll.basisOutcomeProjector 0 * M.1.1 * rAll.basisOutcomeProjector 0 := by
      simp only [Matrix.mul_assoc]
      rw [hP_all]
      rw [← Matrix.mul_assoc (rRest.basisOutcomeProjector 0) (rA.basisOutcomeProjector 0),
        h_pa_comm.symm]
    rw [QRegister.basisOutcomeProjector_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose,
      QRegister.basisOutcomeProjector_conjTranspose]
    exact hL
  have hmid := h V hV M_a Δ
  have hpre_eq :
      CQAssertion.restrictToZeroAncilla
        (CQAssertion.qAssign ((rTarget.concat rA h_ta).embedUnitary U_full)
          (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_a) rRest)) rRest =
      CQAssertion.restrictToZeroAncilla
        (CQAssertion.qAssign (rTarget.embedUnitary U_eff)
          (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M) rAll)) rAll := by
    rw [hM_a_le]
    have hPa_idem : rA.basisOutcomeProjector 0 * rA.basisOutcomeProjector 0 = rA.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_mul_self rA 0
    have hPr_idem : rRest.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 = rRest.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_mul_self rRest 0
    have hPa_all : rA.basisOutcomeProjector 0 * rAll.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
      rw [hP_all, ← Matrix.mul_assoc, hPa_idem]
    have hall_Pa : rAll.basisOutcomeProjector 0 * rA.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
      rw [hP_all, Matrix.mul_assoc, h_pa_comm.symm, ← Matrix.mul_assoc, hPa_idem]
    have hPr_all : rRest.basisOutcomeProjector 0 * rAll.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
      rw [hP_all, ← Matrix.mul_assoc, h_pa_comm.symm, Matrix.mul_assoc, hPr_idem]
    have hall_Pr : rAll.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
      rw [hP_all, Matrix.mul_assoc, hPr_idem]
    have hzeroH : rA.basisOutcomeProjector 0 * ((rTarget.concat rA h_ta).embedUnitary U_full).1ᴴ *
          rA.basisOutcomeProjector 0 =
        rA.basisOutcomeProjector 0 * (rTarget.embedUnitary U_eff).1ᴴ * rA.basisOutcomeProjector 0 := by
      have := congrArg Matrix.conjTranspose hzero
      simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose, Matrix.mul_assoc] using this
    funext σ; apply Subtype.ext; apply Subtype.ext
    change rRest.basisOutcomeProjector 0 * (((rTarget.concat rA h_ta).embedUnitary U_full).1ᴴ *
        (rAll.basisOutcomeProjector 0 * M.1.1 * (rAll.basisOutcomeProjector 0)ᴴ) *
        (((rTarget.concat rA h_ta).embedUnitary U_full).1ᴴ)ᴴ) * (rRest.basisOutcomeProjector 0)ᴴ =
      rAll.basisOutcomeProjector 0 * ((rTarget.embedUnitary U_eff).1ᴴ *
        (rAll.basisOutcomeProjector 0 * M.1.1 * (rAll.basisOutcomeProjector 0)ᴴ) *
        ((rTarget.embedUnitary U_eff).1ᴴ)ᴴ) * (rAll.basisOutcomeProjector 0)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      QRegister.basisOutcomeProjector_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose]
    set P0 := rA.basisOutcomeProjector 0
    set Pr := rRest.basisOutcomeProjector 0
    set Pa := rAll.basisOutcomeProjector 0
    set Uf := ((rTarget.concat rA h_ta).embedUnitary U_full).1
    set Ue := (rTarget.embedUnitary U_eff).1
    have hPa_eq : Pr * (P0 * M.1.1 * P0) * Pr = Pa * M.1.1 * Pa := by
      calc Pr * (P0 * M.1.1 * P0) * Pr = (Pr * P0) * M.1.1 * (P0 * Pr) := by simp only [Matrix.mul_assoc]
        _ = (P0 * Pr) * M.1.1 * (P0 * Pr) := by rw [h_pa_comm.symm]
        _ = Pa * M.1.1 * Pa := by rw [hP_all]
    have hP0_Ue : P0 * Ue = Ue * P0 :=
      QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton anc) rTarget h_ta.symm (compProj 0) U_eff.1
    have hP0_UeH : P0 * Ueᴴ = Ueᴴ * P0 := by
      have h1 := congrArg Matrix.conjTranspose hP0_Ue
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show P0ᴴ = P0 from QRegister.basisOutcomeProjector_conjTranspose (QRegister.singleton anc) 0] at h1
      exact h1.symm
    have hP0_Uf : P0 * Uf = Uf * P0 := hcomm
    have hP0_UfH : P0 * Ufᴴ = Ufᴴ * P0 := by
      have h1 := congrArg Matrix.conjTranspose hP0_Uf
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show P0ᴴ = P0 from QRegister.basisOutcomeProjector_conjTranspose (QRegister.singleton anc) 0] at h1
      exact h1.symm
    have hPr_Uf : Pr * Uf = Uf * Pr :=
      QRegister.embedMatrix_comm_of_disjoint rRest (rTarget.concat rA h_ta)
        (disjoint_concat_left h_ta h_t_sc h_a_sc).symm (compProj 0) U_full.1
    have hPr_UfH : Pr * Ufᴴ = Ufᴴ * Pr := by
      have h1 := congrArg Matrix.conjTranspose hPr_Uf
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show Prᴴ = Pr from QRegister.basisOutcomeProjector_conjTranspose rRest 0] at h1
      exact h1.symm
    have hPr_Ue : Pr * Ue = Ue * Pr := by
      have h_tr : rRest.DisjointWires rTarget := by
        rw [QRegister.disjoint_iff]; intro i j; exact (h_t_sc.ne j i).symm
      exact QRegister.embedMatrix_comm_of_disjoint rRest rTarget h_tr (compProj 0) U_eff.1
    have hPr_UeH : Pr * Ueᴴ = Ueᴴ * Pr := by
      have h1 := congrArg Matrix.conjTranspose hPr_Ue
      simp only [Matrix.conjTranspose_mul] at h1
      rw [show Prᴴ = Pr from QRegister.basisOutcomeProjector_conjTranspose rRest 0] at h1
      exact h1.symm
    have hPa_sub : Pa * Uf * Pa = Pa * Ue * Pa := by
      calc Pa * Uf * Pa = (Pr * P0) * Uf * (P0 * Pr) := by rw [hP_all, h_pa_comm.symm]
        _ = Pr * (P0 * Uf * P0) * Pr := by simp only [Matrix.mul_assoc]
        _ = Pr * (P0 * Ue * P0) * Pr := by rw [hzero]
        _ = (Pr * P0) * Ue * (P0 * Pr) := by simp only [Matrix.mul_assoc]
        _ = Pa * Ue * Pa := by rw [hP_all, h_pa_comm.symm]
    have hPa_subH : Pa * Ufᴴ * Pa = Pa * Ueᴴ * Pa := by
      calc Pa * Ufᴴ * Pa = (Pr * P0) * Ufᴴ * (P0 * Pr) := by rw [hP_all, h_pa_comm.symm]
        _ = Pr * (P0 * Ufᴴ * P0) * Pr := by simp only [Matrix.mul_assoc]
        _ = Pr * (P0 * Ueᴴ * P0) * Pr := by rw [hzeroH]
        _ = (Pr * P0) * Ueᴴ * (P0 * Pr) := by simp only [Matrix.mul_assoc]
        _ = Pa * Ueᴴ * Pa := by rw [hP_all, h_pa_comm.symm]
    have hPa_Uf : Pa * Uf = Uf * Pa := by
      rw [hP_all, Matrix.mul_assoc, hPr_Uf, ← Matrix.mul_assoc, hP0_Uf, Matrix.mul_assoc]
    have hPa_UfH : Pa * Ufᴴ = Ufᴴ * Pa := by
      rw [hP_all, Matrix.mul_assoc, hPr_UfH, ← Matrix.mul_assoc, hP0_UfH, Matrix.mul_assoc]
    have hPa_Ue : Pa * Ue = Ue * Pa := by
      rw [hP_all, Matrix.mul_assoc, hPr_Ue, ← Matrix.mul_assoc, hP0_Ue, Matrix.mul_assoc]
    have hPa_UeH : Pa * Ueᴴ = Ueᴴ * Pa := by
      rw [hP_all, Matrix.mul_assoc, hPr_UeH, ← Matrix.mul_assoc, hP0_UeH, Matrix.mul_assoc]
    have hPa_idem : Pa * Pa = Pa := QRegister.basisOutcomeProjector_mul_self rAll 0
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
    calc Pr * (Ufᴴ * (Pa * M.1.1 * Pa) * Uf) * Pr
        = (Pr * Ufᴴ * Pa) * M.1.1 * (Pa * Uf * Pr) := by simp only [Matrix.mul_assoc]
      _ = (Pa * Ufᴴ * Pa) * M.1.1 * (Pa * Uf * Pa) := by rw [h1, h2]
      _ = (Pa * Ueᴴ * Pa) * M.1.1 * (Pa * Ue * Pa) := by rw [hPa_subH, hPa_sub]
      _ = Pa * (Ueᴴ * (Pa * M.1.1 * Pa) * Ue) * Pa := by simp only [Matrix.mul_assoc]
  rw [hM_a_le] at hmid
  rw [hM_a_le] at hpre_eq
  rw [hpre_eq] at hmid
  exact hmid

/-- Block-diagonal matrix `∑_a (f a) ⊗ |a⟩⟨a|` on `rSys ⊕ rAddr`. -/
noncomputable def blockDiagMat {k m : ℕ} (f : BitAssignment m → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (k + m))) (Fin (2 ^ (k + m))) ℂ :=
  fun row col ↦
    let r := basisBits (k + m) row
    let c := basisBits (k + m) col
    if (fun j : Fin m ↦ r (Fin.natAdd k j)) = (fun j : Fin m ↦ c (Fin.natAdd k j)) then
      f (fun j : Fin m ↦ c (Fin.natAdd k j))
        ((basisBits k).symm (fun i : Fin k ↦ r (Fin.castAdd m i)))
        ((basisBits k).symm (fun i : Fin k ↦ c (Fin.castAdd m i)))
    else 0

theorem blockDiagMat_mul {k m : ℕ}
    (g f : BitAssignment m → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    blockDiagMat g * blockDiagMat f = blockDiagMat (fun a ↦ g a * f a) := by
  ext row col
  simp only [Matrix.mul_apply, blockDiagMat]
  by_cases hrc : (fun j : Fin m ↦ basisBits (k + m) row (Fin.natAdd k j)) =
      (fun j : Fin m ↦ basisBits (k + m) col (Fin.natAdd k j))
  · rw [ite_eq_left hrc]
    set a : BitAssignment m := fun j ↦ basisBits (k + m) col (Fin.natAdd k j)
    have hterm : ∀ mid : Fin (2 ^ (k + m)),
        (if (fun j : Fin m ↦ basisBits (k + m) row (Fin.natAdd k j)) =
            (fun j : Fin m ↦ basisBits (k + m) mid (Fin.natAdd k j)) then
          g (fun j : Fin m ↦ basisBits (k + m) mid (Fin.natAdd k j))
            ((basisBits k).symm fun i ↦ basisBits (k + m) row (Fin.castAdd m i))
            ((basisBits k).symm fun i ↦ basisBits (k + m) mid (Fin.castAdd m i))
        else 0) *
        (if (fun j : Fin m ↦ basisBits (k + m) mid (Fin.natAdd k j)) = a then
          f a
            ((basisBits k).symm fun i ↦ basisBits (k + m) mid (Fin.castAdd m i))
            ((basisBits k).symm fun i ↦ basisBits (k + m) col (Fin.castAdd m i))
        else 0) =
        if (fun j : Fin m ↦ basisBits (k + m) mid (Fin.natAdd k j)) = a then
          g a ((basisBits k).symm fun i ↦ basisBits (k + m) row (Fin.castAdd m i))
            ((basisBits k).symm fun i ↦ basisBits (k + m) mid (Fin.castAdd m i)) *
          f a ((basisBits k).symm fun i ↦ basisBits (k + m) mid (Fin.castAdd m i))
            ((basisBits k).symm fun i ↦ basisBits (k + m) col (Fin.castAdd m i))
        else 0 := fun mid ↦ by
      by_cases hm : (fun j : Fin m ↦ basisBits (k + m) mid (Fin.natAdd k j)) = a
      · rw [ite_eq_left hm, ite_eq_left (hrc.trans hm.symm), ite_eq_left hm, hm]
      · rw [ite_eq_right hm, mul_zero, ite_eq_right hm]
    rw [Finset.sum_congr rfl fun mid _ ↦ hterm mid, ← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun mid _ ↦ (basisBits k).symm fun i ↦ basisBits (k + m) mid (Fin.castAdd m i))
      (fun x _ ↦ (basisBits (k + m)).symm (Fin.addCases (basisBits k x) a))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        funext j; simp [Equiv.apply_symm_apply])
      (fun mid hmid ↦ by
        have hm := (Finset.mem_filter.mp hmid).2
        apply (basisBits (k + m)).injective; rw [Equiv.apply_symm_apply]
        funext idx; exact Fin.addCases
          (fun i ↦ by rw [Fin.addCases_left, Equiv.apply_symm_apply])
          (fun j ↦ by rw [Fin.addCases_right]; exact (congrFun hm j).symm) idx)
      (fun x _ ↦ by
        apply (basisBits k).injective; rw [Equiv.apply_symm_apply]
        funext i; rw [Equiv.apply_symm_apply, Fin.addCases_left])
      (fun _ _ ↦ rfl)
  · rw [ite_eq_right hrc]
    refine Finset.sum_eq_zero fun mid _ ↦ ?_
    by_cases hm : (fun j : Fin m ↦ basisBits (k + m) mid (Fin.natAdd k j)) =
        (fun j : Fin m ↦ basisBits (k + m) col (Fin.natAdd k j))
    · rw [ite_eq_right (fun h ↦ hrc (h.trans hm)), zero_mul]
    · rw [ite_eq_right hm, mul_zero]

theorem blockDiagMat_conjTranspose {k m : ℕ}
    (f : BitAssignment m → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (blockDiagMat f)ᴴ = blockDiagMat (fun a ↦ (f a)ᴴ) := by
  ext row col; simp only [Matrix.conjTranspose_apply, blockDiagMat]
  by_cases hrc : (fun j : Fin m ↦ basisBits (k + m) row (Fin.natAdd k j)) =
      (fun j : Fin m ↦ basisBits (k + m) col (Fin.natAdd k j))
  · rw [ite_eq_left hrc, ite_eq_left hrc.symm, hrc]
  · rw [ite_eq_right hrc, ite_eq_right (Ne.symm hrc), star_zero]

theorem blockDiagMat_one {k m : ℕ} :
    blockDiagMat (fun _ : BitAssignment m ↦ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) = 1 := by
  ext row col; simp only [blockDiagMat, Matrix.one_apply]
  by_cases hrc : (fun j : Fin m ↦ basisBits (k + m) row (Fin.natAdd k j)) =
      (fun j : Fin m ↦ basisBits (k + m) col (Fin.natAdd k j))
  · rw [ite_eq_left hrc]
    by_cases heq : row = col
    · subst heq; simp
    · rw [ite_eq_right heq, ite_eq_right]; intro h
      have hk := (basisBits k).symm.injective h
      exact heq ((basisBits (k + m)).injective (funext fun idx ↦
        Fin.addCases (fun i ↦ congrFun hk i) (fun j ↦ congrFun hrc j) idx))
  · rw [ite_eq_right hrc, ite_eq_right]; intro heq; subst heq; exact hrc rfl

/-- Exact block-diagonal unitary `∑_a (f a) ⊗ |a⟩⟨a|` on `rSys ⊕ rAddr`. -/
noncomputable def blockDiagUnitary {k m : ℕ} (f : BitAssignment m → Unitary (2 ^ k)) :
    Unitary (2 ^ (k + m)) :=
  ⟨blockDiagMat (fun a ↦ (f a).1), by
    have hL : (blockDiagMat (fun a ↦ (f a).1))ᴴ * blockDiagMat (fun a ↦ (f a).1) = 1 := by
      rw [blockDiagMat_conjTranspose, blockDiagMat_mul,
        show (fun a ↦ (f a).1ᴴ * (f a).1) = fun _ ↦ 1 from
          funext fun a ↦ by simpa [Matrix.star_eq_conjTranspose] using (f a).2.1,
        blockDiagMat_one]
    have hR : blockDiagMat (fun a ↦ (f a).1) * (blockDiagMat (fun a ↦ (f a).1))ᴴ = 1 := by
      rw [blockDiagMat_conjTranspose, blockDiagMat_mul,
        show (fun a ↦ (f a).1 * (f a).1ᴴ) = fun _ ↦ 1 from
          funext fun a ↦ by simpa [Matrix.star_eq_conjTranspose] using (f a).2.2,
        blockDiagMat_one]
    exact ⟨hL, hR⟩⟩

theorem blockDiagUnitary_mul {k m : ℕ} (g f : BitAssignment m → Unitary (2 ^ k)) :
    blockDiagUnitary g * blockDiagUnitary f = blockDiagUnitary (fun a ↦ g a * f a) :=
  Subtype.ext (blockDiagMat_mul (fun a ↦ (g a).1) (fun a ↦ (f a).1))

theorem blockDiagUnitary_conjTranspose {k m : ℕ} (f : BitAssignment m → Unitary (2 ^ k)) :
    (blockDiagUnitary f).1ᴴ = (blockDiagUnitary (fun a ↦ star (f a))).1 :=
  blockDiagMat_conjTranspose _

/-! ## Section 2: `givensChunkOnSys` & Exact Bridge to `givensSweepUnitary` -/

/-- Decoded `w`-bit unsigned angle `i` stored at bit offset `[i * w, (i + 1) * w)` in `val`. -/
def decodeAngBit (w i : ℕ) (val : ℕ) : BitAssignment w :=
  fun b ↦ if val.testBit (i * w + b.val) then 1 else 0

/-- Exact `2^w`-scaled integer angle extracted from `val` at slot `i`. -/
noncomputable def decodeAngVal (w i : ℕ) (val : ℕ) : ℕ :=
  bitsVal (decodeAngBit w i val)

theorem decodeAngBit_packAngChunk (w start len : ℕ) (k : ℕ → ℤ) (i : Fin len) :
    decodeAngBit w i.val (packAngChunk w start len k) =
      basisBits w ⟨encAng w (k (start + i.val)), encAng_lt w _⟩ := by
  funext b
  rw [decodeAngBit, testBit_packAngChunk w start len k i b]
  apply ZMod.val_injective 2
  rw [basisBits_eq_div_mod]
  have ht := (Nat.testBit_eq_decide_div_mod_eq (x := encAng w (k (start + i.val))) (i := b.val)).symm
  cases hb : (encAng w (k (start + i.val))).testBit b.val
  · rw [hb] at ht; have h0 := of_decide_eq_false ht; simp; omega
  · rw [hb] at ht; have h1 := of_decide_eq_true ht; simp [h1]

theorem decodeAngVal_packAngChunk (w start len : ℕ) (k : ℕ → ℤ) (i : Fin len) :
    decodeAngVal w i.val (packAngChunk w start len k) = encAng w (k (start + i.val)) := by
  unfold decodeAngVal
  rw [decodeAngBit_packAngChunk]
  exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits w) _)

/-- Single adjacent Givens unitary on `rSys` (wires `start + i, start + i + 1`) at angle
determined by `tbl (bitsVal addr)` (or identity when `ctrl = 0`). -/
noncomputable def givensGateOneOnSys {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (i : Fin len) (val : ℕ) : Unitary (2 ^ (2 * N)) :=
  let a : Fin (2 * N) := ⟨start + i.val, by omega⟩
  let b : Fin (2 * N) := ⟨start + i.val + 1, by omega⟩
  let hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let θ := 2 * π * (decodeAngVal w i.val val : ℝ) / (2 ^ w : ℝ)
  (QRegister.pair a b hab).embedUnitary (givens2Unitary (if fwd then θ else -θ))

theorem givensGateOneOnSys_zero {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (i : Fin len) :
    givensGateOneOnSys (N := N) w start len hbound fwd i 0 = 1 := by
  unfold givensGateOneOnSys
  have hd : decodeAngVal w i.val 0 = 0 := by
    unfold decodeAngVal decodeAngBit
    have hb0 : (fun b : Fin w ↦ if (0 : ℕ).testBit (i.val * w + b.val) then (1 : ZMod 2) else 0) =
        basisBits w (0 : Fin (2 ^ w)) := by
      funext b; simp [basisBits_eq_div_mod]
    rw [hb0]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits w) 0)
  rw [hd]; simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, ite_self]
  have h1 : givens2Unitary 0 = 1 := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [givens2Unitary]
  rw [h1]; exact Subtype.ext (QRegister.embedMatrix_one _)

/-- Product of a list of Givens gates on `rSys` for a packed angle word `val`. -/
noncomputable def givensListOnSys {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (is : List (Fin len)) (val : ℕ) : Unitary (2 ^ (2 * N)) :=
  is.foldr (fun i acc ↦ acc * givensGateOneOnSys w start len hbound fwd i val) 1

theorem givensListOnSys_zero {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (is : List (Fin len)) :
    givensListOnSys (N := N) w start len hbound fwd is 0 = 1 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [givensListOnSys, ih, givensGateOneOnSys_zero]

/-- Key structural theorem: `givensGateOneUnitary` acting on `|γ_sys⟩ ⊗ |γ_buf⟩` leaves `γ_buf`
intact and multiplies `|γ_sys⟩` by `givensGateOneOnSys` at `val = bitsVal γ_buf`! -/
theorem givensGateOneUnitary_mulVec_ket {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (i : Fin len) (γs : BitAssignment (2 * N)) (γb : BitAssignment (len * w)) :
    let val := bitsVal γb
    (givensGateOneUnitary (N := N) w start len hbound fwd i).1 *ᵥ ket (Fin.addCases γs γb) =
      ∑ κs : BitAssignment (2 * N),
        ((givensGateOneOnSys (N := N) w start len hbound fwd i val).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs)) •
        ket (Fin.addCases κs γb) := by
  intro val
  have hdec : decodeAngVal w i.val val =
      bitsVal (fun b : Fin w ↦ γb ⟨i.val * w + b.val, by
        have hi := i.isLt; have hb := b.isLt
        calc i.val * w + b.val < i.val * w + w := by omega
          _ = (i.val + 1) * w := by ring
          _ ≤ len * w := Nat.mul_le_mul_right w hi⟩) := by
    unfold decodeAngVal decodeAngBit; congr 1; funext b
    apply ZMod.val_injective 2
    have hlt : i.val * w + b.val < len * w := by
      have hi := i.isLt; have hb := b.isLt
      calc i.val * w + b.val < i.val * w + w := by omega
        _ = (i.val + 1) * w := by ring
        _ ≤ len * w := Nat.mul_le_mul_right w hi
    have hb_eq : val.testBit (i.val * w + b.val) = (γb ⟨i.val * w + b.val, hlt⟩ == 1) := by
      dsimp only [val]
      have := congrFun (Equiv.apply_symm_apply (basisBits (len * w)) γb) ⟨i.val * w + b.val, hlt⟩
      rw [basisBits_eq_div_mod] at this
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : ∀ k : ℕ, ((k % 2 : ℕ) : ZMod 2).val = k % 2 := fun k ↦ by
        rw [ZMod.val_natCast, Nat.mod_mod]
      rcases bit_cases (γb ⟨i.val * w + b.val, hlt⟩) with h | h
      · have h0 : (bitsVal γb) / 2 ^ (i.val * w + b.val) % 2 = 0 := by
          have hv := congrArg ZMod.val this; rw [h, hmod2] at hv; exact hv
        simp [h, h0]
      · have h1 : (bitsVal γb) / 2 ^ (i.val * w + b.val) % 2 = 1 := by
          have hv := congrArg ZMod.val this; rw [h, hmod2] at hv; exact hv
        simp [h, h1]
    rw [hb_eq]
    rcases bit_cases (γb ⟨i.val * w + b.val, hlt⟩) with h | h <;> simp [h]
  set rE := givensGateEmb N w start len hbound i
  set a : Fin (2 * N) := ⟨start + i.val, by omega⟩
  set b : Fin (2 * N) := ⟨start + i.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  set ang : BitAssignment w := fun j ↦ γb ⟨i.val * w + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * w + j.val < i.val * w + w := by omega
      _ = (i.val + 1) * w := by ring
      _ ≤ len * w := Nat.mul_le_mul_right w hi⟩
  set θ := 2 * π * (bitsVal ang : ℝ) / (2 ^ w : ℝ)
  set φ := if fwd then θ else -θ
  have hθ : 2 * π * (decodeAngVal w i.val val : ℝ) / (2 ^ w : ℝ) = θ := by
    simp only [θ, hdec, ang]
  have hG_inv : (givensCtrlUnitary w)⁻¹.1 = (givensCtrlUnitary w).1ᴴ := by
    have h1 : (givensCtrlUnitary w)⁻¹.1 * (givensCtrlUnitary w).1 = 1 := by
      change ((givensCtrlUnitary w)⁻¹ * givensCtrlUnitary w).1 = 1; rw [inv_mul_cancel]; rfl
    have h2 : (givensCtrlUnitary w).1 * (givensCtrlUnitary w).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (givensCtrlUnitary w).2.2
    calc (givensCtrlUnitary w)⁻¹.1
        = (givensCtrlUnitary w)⁻¹.1 * ((givensCtrlUnitary w).1 * (givensCtrlUnitary w).1ᴴ) := by
            rw [h2, Matrix.mul_one]
      _ = ((givensCtrlUnitary w)⁻¹.1 * (givensCtrlUnitary w).1) * (givensCtrlUnitary w).1ᴴ := by
            rw [Matrix.mul_assoc]
      _ = (givensCtrlUnitary w).1ᴴ := by rw [h1, Matrix.one_mul]
  have h2_inv : ∀ α : ℝ, (givens2Unitary α).1ᴴ = (givens2Unitary (-α)).1 := fun α ↦ by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [givens2Unitary, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
        -Complex.ofReal_sin, Complex.conj_ofReal, Real.cos_neg, Real.sin_neg,
        show (starRingEnd ℂ) (Real.cos α : ℂ) = (Real.cos α : ℂ) from Complex.conj_ofReal _]
  have hloc_entry : ∀ l : Fin (2 ^ ((1 + 1) + w)),
      (if fwd then givensCtrlUnitary w else (givensCtrlUnitary w)⁻¹).1 l
        (localIdx rE (Fin.addCases γs γb)) =
      if (fun j : Fin w ↦ basisBits ((1 + 1) + w) l (Fin.natAdd 2 j)) = ang then
        (givens2Unitary φ).1
          ((basisBits 2).symm (fun j : Fin 2 ↦ basisBits ((1 + 1) + w) l (Fin.castAdd w j)))
          ((basisBits 2).symm (fun j : Fin 2 ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) γs γb (rE (Fin.castAdd w j))))
      else 0 := fun l ↦ by
    have hloc_ang : ∀ a : Fin w, basisBits (2 + w)
        (localIdx rE (Fin.addCases γs γb)) (Fin.natAdd 2 a) = ang a := fun a ↦ by
      change (basisBits (2 + w) ((basisBits (2 + w)).symm (fun x ↦ Fin.addCases γs γb (rE x))))
        (Fin.natAdd 2 a) = ang a
      rw [Equiv.apply_symm_apply]
      have he : rE (Fin.natAdd 2 a) = Fin.natAdd (2 * N) ⟨i.val * w + a.val, by
        have hi := i.isLt; have ha := a.isLt
        calc i.val * w + a.val < i.val * w + w := by omega
          _ = (i.val + 1) * w := by ring
          _ ≤ len * w := Nat.mul_le_mul_right w hi⟩ := by
        change givensGateEmbFn N w start len hbound i (Fin.natAdd 2 a) = _
        unfold givensGateEmbFn
        rw [dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd]; omega)]
        exact congrArg (Fin.natAdd (2 * N)) (Fin.ext (by simp [Fin.val_natAdd]))
      rw [he, Fin.addCases_right]
    have hloc_2 : ∀ a : Fin 2, basisBits (2 + w)
        (localIdx rE (Fin.addCases γs γb)) (Fin.castAdd w a) =
        Fin.addCases (motive := fun _ ↦ ZMod 2) γs γb (rE (Fin.castAdd w a)) := fun a ↦ by
      change (basisBits (2 + w) ((basisBits (2 + w)).symm (fun x ↦ Fin.addCases γs γb (rE x))))
        (Fin.castAdd w a) = _
      rw [Equiv.apply_symm_apply]
    cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte, hG_inv, Matrix.conjTranspose_apply, φ]
      change star ((givensCtrlUnitary w).1 _ l) = _
      dsimp only [givensCtrlUnitary]
      simp_rw [hloc_ang, hloc_2]
      by_cases hA : (fun j : Fin w ↦ basisBits (2 + w) l (Fin.natAdd 2 j)) = ang
      · rw [if_pos (fun j ↦ (congrFun hA j).symm), if_pos hA]
        have hk : bitsVal (fun j : Fin w ↦ basisBits (2 + w) l (Fin.natAdd 2 j)) =
            bitsVal ang := congrArg bitsVal hA
        have := congrFun (congrFun (h2_inv θ)
          ((basisBits 2).symm (fun j ↦ basisBits (2 + w) l (Fin.castAdd w j))))
          ((basisBits 2).symm (fun j ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) γs γb (rE (Fin.castAdd w j))))
        simpa [Matrix.conjTranspose_apply, θ, hk] using this
      · rw [if_neg (fun hf ↦ hA (funext fun j ↦ (hf j).symm)), if_neg hA, star_zero]
    · simp only [↓reduceIte, φ]
      dsimp only [givensCtrlUnitary]
      simp_rw [hloc_ang, hloc_2]
      by_cases hA : (fun j : Fin w ↦ basisBits (2 + w) l (Fin.natAdd 2 j)) = ang
      · rw [if_pos (fun j ↦ congrFun hA j), if_pos hA]
      · rw [if_neg (fun hf ↦ hA (funext hf)), ite_eq_right hA]
  have hre0 : rE (Fin.castAdd w 0) = Fin.castAdd (len * w) a := by
    change givensGateEmbFn N w start len hbound i (Fin.castAdd w 0) = _
    unfold givensGateEmbFn; rw [dite_eq_left (by simp [Fin.val_castAdd])]
  have hre1 : rE (Fin.castAdd w 1) = Fin.castAdd (len * w) b := by
    change givensGateEmbFn N w start len hbound i (Fin.castAdd w 1) = _
    unfold givensGateEmbFn
    have h0 : ¬((Fin.castAdd w (1 : Fin 2)).val = 0) := by simp [Fin.val_castAdd]
    have h1 : (Fin.castAdd w (1 : Fin 2)).val = 1 := by simp [Fin.val_castAdd]
    rw [dite_eq_right h0, dite_eq_left h1]
  rw [givensGateOneUnitary, embedUnitary_mulVec_ket rE]
  have hpair_rhs : (givensGateOneOnSys (N := N) w start len hbound fwd i val).1 *ᵥ ket γs =
      ∑ b2 : BitAssignment 2,
        ((givens2Unitary φ).1 ((basisBits 2).symm b2)
          ((basisBits 2).symm (fun j : Fin 2 ↦ γs (QRegister.pair a b hab j)))) •
        ket (writeReg γs (QRegister.pair a b hab) b2) := by
    rw [givensGateOneOnSys, embedUnitary_mulVec_ket (QRegister.pair a b hab), hθ]
    refine (Equiv.sum_comp (basisBits 2).symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun b2 _ ↦ ?_
    simp only [Equiv.apply_symm_apply, localIdx, φ]
  have hrhs_eq : ∑ κs : BitAssignment (2 * N),
        ((givensGateOneOnSys (N := N) w start len hbound fwd i val).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs)) •
        ket (Fin.addCases κs γb) =
      ∑ b2 : BitAssignment 2,
        ((givens2Unitary φ).1 ((basisBits 2).symm b2)
          ((basisBits 2).symm (fun j : Fin 2 ↦ γs (QRegister.pair a b hab j)))) •
        ket (Fin.addCases (writeReg γs (QRegister.pair a b hab) b2) γb) := by
    have hM_mul : ∀ (κs : BitAssignment (2 * N)),
        (givensGateOneOnSys (N := N) w start len hbound fwd i val).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs) =
        ((givensGateOneOnSys (N := N) w start len hbound fwd i val).1 *ᵥ ket γs)
          ((basisBits (2 * N)).symm κs) := fun κs ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((basisBits (2 * N)).symm γs)]
      · simp [ket]
      · intro x _ hx; simp [ket, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun κs _ ↦ by rw [hM_mul κs, hpair_rhs]]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    by_cases hhi : (fun j : Fin (len * w) ↦ basisBits (2 * N + len * w) idx (Fin.natAdd (2 * N) j)) = γb
    · set ks0 : BitAssignment (2 * N) :=
        fun j ↦ basisBits (2 * N + len * w) idx (Fin.castAdd (len * w) j)
      have hidx : idx = (basisBits (2 * N + len * w)).symm (Fin.addCases ks0 γb) := by
        apply (basisBits (2 * N + len * w)).injective; rw [Equiv.apply_symm_apply]
        funext x; exact Fin.addCases (fun j ↦ by simp [ks0]) (fun j ↦ by simp [← hhi]) x
      rw [hidx, Finset.sum_eq_single ks0]
      · simp only [ket, Equiv.apply_symm_apply, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, mul_ite, mul_one, mul_zero]
        by_cases heq : ks0 = writeReg γs (QRegister.pair a b hab) b2
        · rw [heq]; simp
        · have hne : (basisBits (2 * N + len * w)).symm (Fin.addCases ks0 γb) ≠
              (basisBits (2 * N + len * w)).symm
                (Fin.addCases (writeReg γs (QRegister.pair a b hab) b2) γb) := by
            intro h; have := (basisBits (2 * N + len * w)).symm.injective h
            exact heq (funext fun j ↦ by simpa using congrFun this (Fin.castAdd (len * w) j))
          have hne2 : (basisBits (2 * N)).symm ks0 ≠
              (basisBits (2 * N)).symm (writeReg γs (QRegister.pair a b hab) b2) :=
            (basisBits (2 * N)).symm.injective.ne heq
          simp [hne, hne2]
      · intro κs _ hne
        have h1 : (basisBits (2 * N + len * w)).symm (Fin.addCases ks0 γb) ≠
            (basisBits (2 * N + len * w)).symm (Fin.addCases κs γb) := by
          intro h; have := (basisBits (2 * N + len * w)).symm.injective h
          exact hne (funext fun j ↦ by simpa using (congrFun this (Fin.castAdd (len * w) j)).symm)
        simp [ket, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_zero fun κs _ ↦ ?_).trans ?_
      · have h1 : idx ≠ (basisBits (2 * N + len * w)).symm (Fin.addCases κs γb) := by
          intro h; apply hhi; rw [h, Equiv.apply_symm_apply]; funext j; simp
        simp [ket, h1]
      · have h1 : idx ≠ (basisBits (2 * N + len * w)).symm
            (Fin.addCases (writeReg γs (QRegister.pair a b hab) b2) γb) := by
          intro h; apply hhi; rw [h, Equiv.apply_symm_apply]; funext j; simp
        simp [ket, h1]
  rw [hrhs_eq]
  have hlhs_eq : ∑ l : Fin (2 ^ ((1 + 1) + w)),
        ((if fwd then givensCtrlUnitary w else (givensCtrlUnitary w)⁻¹).1 l
          (localIdx rE (Fin.addCases γs γb))) •
        ket (writeReg (Fin.addCases γs γb) rE (basisBits ((1 + 1) + w) l)) =
      ∑ b2 : BitAssignment 2,
        ((givens2Unitary φ).1 ((basisBits 2).symm b2)
          ((basisBits 2).symm (fun j : Fin 2 ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) γs γb (rE (Fin.castAdd w j))))) •
        ket (writeReg (Fin.addCases γs γb) rE (Fin.addCases b2 ang)) := by
    let e2 : BitAssignment 2 × BitAssignment w ≃ Fin (2 ^ ((1 + 1) + w)) :=
      { toFun := fun p ↦ (basisBits ((1 + 1) + w)).symm (Fin.addCases p.1 p.2)
        invFun := fun l ↦ (fun j ↦ basisBits ((1 + 1) + w) l (Fin.castAdd w j),
                           fun j ↦ basisBits ((1 + 1) + w) l (Fin.natAdd 2 j))
        left_inv := fun ⟨p1, p2⟩ ↦ by simp [Equiv.symm_apply_apply]
        right_inv := fun l ↦ by
          apply (basisBits ((1 + 1) + w)).injective; rw [Equiv.apply_symm_apply]
          funext x; exact Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) x }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b2 _ ↦ ?_
    rw [Finset.sum_eq_single ang]
    · simp only [e2, Equiv.coe_fn_mk, hloc_entry, Equiv.apply_symm_apply,
        Fin.addCases_right, Fin.addCases_left, ↓reduceIte]
    · intro a2 _ hne
      simp only [e2, Equiv.coe_fn_mk, hloc_entry, Equiv.apply_symm_apply,
        Fin.addCases_right, hne, ↓reduceIte, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs_eq]
  refine Finset.sum_congr rfl fun b2 _ ↦ ?_
  have h2_eq : (fun j : Fin 2 ↦
        Fin.addCases (motive := fun _ ↦ ZMod 2) γs γb (rE (Fin.castAdd w j))) =
      (fun j : Fin 2 ↦ γs (QRegister.pair a b hab j)) := funext fun j ↦ by
    fin_cases j
    · change Fin.addCases γs γb (rE (Fin.castAdd w 0)) = γs a; rw [hre0, Fin.addCases_left]
    · change Fin.addCases γs γb (rE (Fin.castAdd w 1)) = γs b; rw [hre1, Fin.addCases_left]
  have hwr_eq : writeReg (Fin.addCases γs γb) rE (Fin.addCases b2 ang) =
      Fin.addCases (writeReg γs (QRegister.pair a b hab) b2) γb := by
    funext q; refine Fin.addCases (fun qs ↦ ?_) (fun qb ↦ ?_) q
    · rw [Fin.addCases_left]
      by_cases hqa : qs = a
      · subst hqa; rw [← hre0, writeReg_apply_reg, Fin.addCases_left]
        exact (writeReg_apply_reg γs (QRegister.pair a b hab) b2 0).symm
      · by_cases hqb : qs = b
        · subst hqb; rw [← hre1, writeReg_apply_reg, Fin.addCases_left]
          exact (writeReg_apply_reg γs (QRegister.pair a b hab) b2 1).symm
        · rw [writeReg_apply_of_not_mem _ _ _ _ (by
            rintro ⟨x, hx⟩
            refine Fin.addCases (fun x2 h ↦ ?_) (fun xw h ↦ ?_) x hx
            · fin_cases x2
              · change rE (Fin.castAdd w 0) = _ at h; rw [hre0] at h
                exact hqa (Fin.castAdd_injective _ _ h).symm
              · change rE (Fin.castAdd w 1) = _ at h; rw [hre1] at h
                exact hqb (Fin.castAdd_injective _ _ h).symm
            · change givensGateEmbFn N w start len hbound i (Fin.natAdd 2 xw) = _ at h
              unfold givensGateEmbFn at h
              rw [dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd]; omega)] at h
              have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega),
            Fin.addCases_left, writeReg_apply_of_not_mem _ _ _ _ (by
              rintro ⟨x2, hx2⟩; fin_cases x2
              · exact hqa hx2.symm
              · exact hqb hx2.symm)]
    · rw [Fin.addCases_right]
      by_cases hhit : ∃ xw : Fin w, i.val * w + xw.val = qb.val
      · rcases hhit with ⟨xw, hxw⟩
        have hrew : rE (Fin.natAdd 2 xw) = Fin.natAdd (2 * N) qb := by
          change givensGateEmbFn N w start len hbound i (Fin.natAdd 2 xw) = _
          unfold givensGateEmbFn
          rw [dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd]; omega)]
          exact congrArg (Fin.natAdd (2 * N)) (Fin.ext (by simp [Fin.val_natAdd, hxw]))
        rw [← hrew, writeReg_apply_reg, Fin.addCases_right]
        exact congrArg γb (Fin.ext hxw)
      · rw [writeReg_apply_of_not_mem _ _ _ _ (by
          rintro ⟨x, hx⟩
          refine Fin.addCases (fun x2 h ↦ ?_) (fun xw h ↦ ?_) x hx
          · fin_cases x2
            · change rE (Fin.castAdd w 0) = _ at h; rw [hre0] at h
              have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega
            · change rE (Fin.castAdd w 1) = _ at h; rw [hre1] at h
              have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega
          · change givensGateEmbFn N w start len hbound i (Fin.natAdd 2 xw) = _ at h
            unfold givensGateEmbFn at h
            rw [dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd]; omega)] at h
            have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; exact hhit ⟨xw, this⟩),
          Fin.addCases_right]
  rw [h2_eq, hwr_eq]

/-- Product generalization: `givensGateListUnitary` leaves `γ_buf` intact and applies
`givensListOnSys` at `val = bitsVal γ_buf` on `rSys`! -/
theorem givensGateListUnitary_mulVec_ket {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (is : List (Fin len)) (γs : BitAssignment (2 * N)) (γb : BitAssignment (len * w)) :
    (givensGateListUnitary (N := N) w start len hbound fwd is).1 *ᵥ ket (Fin.addCases γs γb) =
      ∑ κs : BitAssignment (2 * N),
        ((givensListOnSys (N := N) w start len hbound fwd is (bitsVal γb)).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs)) •
        ket (Fin.addCases κs γb) := by
  induction is generalizing γs with
  | nil =>
    simp only [givensGateListUnitary, givensListOnSys, List.foldr_nil, Submonoid.coe_one,
      Matrix.one_mulVec, Matrix.one_apply]
    rw [Finset.sum_eq_single γs]
    · simp
    · intro κs _ hne; have : (basisBits (2 * N)).symm κs ≠ (basisBits (2 * N)).symm γs :=
        (basisBits (2 * N)).symm.injective.ne hne
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  | cons i rest ih =>
    simp only [givensGateListUnitary, givensListOnSys, List.foldr_cons, Submonoid.coe_mul]
    rw [← Matrix.mulVec_mulVec, givensGateOneUnitary_mulVec_ket w start len hbound fwd i γs γb,
      Matrix.mulVec_sum]
    have hstep : ∑ x : BitAssignment (2 * N),
        (givensGateListUnitary (N := N) w start len hbound fwd rest).1 *ᵥ
          (((givensGateOneOnSys (N := N) w start len hbound fwd i (bitsVal γb)).1
            ((basisBits (2 * N)).symm x) ((basisBits (2 * N)).symm γs)) •
          ket (Fin.addCases x γb)) =
      ∑ x : BitAssignment (2 * N), ∑ κs : BitAssignment (2 * N),
        (((givensGateOneOnSys (N := N) w start len hbound fwd i (bitsVal γb)).1
          ((basisBits (2 * N)).symm x) ((basisBits (2 * N)).symm γs)) *
         ((givensListOnSys (N := N) w start len hbound fwd rest (bitsVal γb)).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm x))) •
        ket (Fin.addCases κs γb) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.mulVec_smul, ih x, Finset.smul_sum]
        exact Finset.sum_congr rfl fun κs _ ↦ smul_smul ..
    dsimp only [givensGateListUnitary, givensListOnSys] at hstep
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κs _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Matrix.mul_apply, ← Equiv.sum_comp (basisBits (2 * N)).symm]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-! ## Section 3: Streamed Angle-QROM Catalytic Givens Chunk (`0` `TOFF`, Clean Scratch) -/

/-- Exact unitary realized by one streamed Angle-QROM Givens chunk on
`rSys ⊕ ({ctrl} ⊕ rAddr)`: applies `givensListOnSys` at `tbl (unaryIterEffIdx ...)` iff `ctrl = 1`. -/
noncomputable def streamedGivensChunkUnitary {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr K : ℕ) (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    Unitary (2 ^ (2 * N + (1 + bAddr))) :=
  blockDiagUnitary fun ca ↦
    if ca 0 = 1 then
      let idx := unaryIterEffIdx bAddr 0 K (fun j ↦ ca (Fin.natAdd 1 j))
      givensListOnSys w start len hbound fwd is (tbl idx)
    else 1

/-- Fallback Angle-QROM Givens chunk using a second `unaryIterCtrl` to uncompute `rAngBuf`
(used only for tiny edge cases where `ru = 0 ∨ len * w < 2 ^ ru`). -/
noncomputable def fallbackGivensChunkDyn {Var : Type} {N n bCat : ℕ} (v : Var)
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
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) : DynamicCircuit Var n :=
  let qrom := unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  let giv := givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAncG
    h_sb h_sm h_scat h_sag h_bm h_bcat h_bag h_mcat h_mag h_catag fwd is
  .seq qrom (.seq giv qrom)

theorem count_T_fallbackGivensChunkDyn {Var : Type} {N n bCat : ℕ} (v : Var)
    w hw start len hbound bAddr K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    tbl fwd is :
    (fallbackGivensChunkDyn (Var := Var) (N := N) (n := n) (bCat := bCat) v
      w hw start len hbound bAddr K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is).count PrimitiveGate.T ≤ 8 * (K - 1) + is.length * (8 * w - 4) := by
  unfold fallbackGivensChunkDyn
  simp only [DynamicCircuit.count, count_T_givensGateListDyn]
  have hq := count_T_unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    (fun c val ↦ by
      split_ifs with h
      · exact count_cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j)
          val PrimitiveGate.T (fun _ _ _ ↦ by simp)
      · simp [DynamicCircuit.identity])
    bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  omega

theorem count_TOFF_fallbackGivensChunkDyn {Var : Type} {N n bCat : ℕ} (v : Var)
    w hw start len hbound bAddr K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    tbl fwd is :
    (fallbackGivensChunkDyn (Var := Var) (N := N) (n := n) (bCat := bCat) v
      w hw start len hbound bAddr K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is).count PrimitiveGate.TOFF = 0 := by
  unfold fallbackGivensChunkDyn
  simp only [DynamicCircuit.count, count_TOFF_givensGateListDyn]
  have hq := count_TOFF_unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    (fun c val ↦ by
      split_ifs with h
      · exact count_cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j)
          val PrimitiveGate.TOFF (fun _ _ _ ↦ by simp)
      · simp [DynamicCircuit.identity])
    bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  omega

/-- Streamed Angle-QROM Givens chunk using `measureBatch` + reused-trash `phaseOracleN`
(`4 * (K - 1) + is.length * (8 * w - 4) + 4 * (2^ru - 2 + (lenPh - 1))` `T`, `0` `TOFF`). -/
noncomputable def streamedGivensChunkDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (ru bPh K : ℕ) (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ len * w)
    (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_sb : rSys.DisjointWires rAngBuf) (h_sm : rSys.DisjointWires rMask)
    (h_scat : rSys.DisjointWires rCat) (h_sag : rSys.DisjointWires rAncG)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_catag : rCat.DisjointWires rAncG)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) : DynamicCircuit Var n :=
  let lenPh := (K + 2 ^ ru - 1) / 2 ^ ru
  have hboundPh : lenPh ≤ 2 ^ bPh := by
    have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
    have h1 : K + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
      rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
    have := Nat.div_lt_of_lt_mul h1; omega
  have hlenPh : 0 < lenPh := Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru)
  let rPhLo : QRegister ru n := qSliceReg rAddr 0 ru (by omega)
  let rPhHi : QRegister bPh n := qSliceReg rAddr ru bPh (by omega)
  let rOH : QRegister (2 ^ ru) n := prefixReg rAngBuf (2 ^ ru) hfit
  let rAncPh : QRegister bPh n := suffixReg rAncQ ru bPh (by omega)
  have hpl_oh : rPhLo.DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne ⟨0 + i.val, by omega⟩ ⟨j.val, by omega⟩
  have hc_ph : (QRegister.singleton ctrl).DisjointWires rPhHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_ca.ne i ⟨ru + j.val, by omega⟩
  have hc_ap : (QRegister.singleton ctrl).DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_caq.ne i ⟨ru + j.val, by omega⟩
  have hph_ap : rPhHi.DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_aaq.ne ⟨ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩
  let qrom := unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    (ru + bPh) ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  let giv := givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAncG
    h_sb h_sm h_scat h_sag h_bm h_bcat h_bag h_mcat h_mag h_catag fwd is
  let mb := measureBatch (Var := Var) v (List.ofFn rAngBuf.wires) [] fun m ↦
    phaseOracleN v hru ctrl rPhLo rOH rPhHi rAncPh 0 lenPh hlenPh hboundPh
      hpl_oh hc_ph hc_ap hph_ap (qroamPhaseTbl 0 (len * w) ru K tbl m)
  .seq qrom (.seq giv mb)

theorem count_T_streamedGivensChunkDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    w hw start len hbound ru bPh K hru hfit hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
    tbl fwd is :
    let lenPh := (K + 2 ^ ru - 1) / 2 ^ ru
    (streamedGivensChunkDyn (Var := Var) (N := N) (n := n) (bCat := bCat) v
      w hw start len hbound ru bPh K hru hfit hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
      tbl fwd is).count PrimitiveGate.T ≤
      4 * (K - 1) + is.length * (8 * w - 4) + 4 * (2 ^ ru - 2 + (lenPh - 1)) := by
  intro lenPh
  unfold streamedGivensChunkDyn
  simp only [DynamicCircuit.count, count_T_givensGateListDyn]
  have hq := count_T_unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    (fun c val ↦ by
      split_ifs with h
      · exact count_cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j)
          val PrimitiveGate.T (fun _ _ _ ↦ by simp)
      · simp [DynamicCircuit.identity])
    (ru + bPh) ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  have hmb := count_measureBatch_T_le v (List.ofFn rAngBuf.wires) []
    (fun m ↦ phaseOracleN v hru ctrl (qSliceReg rAddr 0 ru (by omega))
      (prefixReg rAngBuf (2 ^ ru) hfit) (qSliceReg rAddr ru bPh (by omega))
      (suffixReg rAncQ ru bPh (by omega)) 0 lenPh
      (Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru))
      (by have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
          have h1 : K + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
            rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
          have := Nat.div_lt_of_lt_mul h1; omega)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne ⟨0 + i.val, by omega⟩ ⟨j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ca.ne i ⟨ru + j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_caq.ne i ⟨ru + j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_aaq.ne ⟨ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩)
      (qroamPhaseTbl 0 (len * w) ru K tbl m))
    (4 * (2 ^ ru - 2 + (lenPh - 1))) (fun m ↦ by
      rw [count_T_phaseOracleN]; omega)
  exact le_trans (Nat.add_le_add hq.le (Nat.add_le_add_left hmb _))
    (le_of_eq (by rw [← add_assoc]))

theorem count_TOFF_streamedGivensChunkDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    w hw start len hbound ru bPh K hru hfit hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
    tbl fwd is :
    (streamedGivensChunkDyn (Var := Var) (N := N) (n := n) (bCat := bCat) v
      w hw start len hbound ru bPh K hru hfit hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
      tbl fwd is).count PrimitiveGate.TOFF = 0 := by
  unfold streamedGivensChunkDyn
  simp only [DynamicCircuit.count, count_TOFF_givensGateListDyn]
  have hq := count_TOFF_unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin (len * w), c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    (fun c val ↦ by
      split_ifs with h
      · exact count_cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j)
          val PrimitiveGate.TOFF (fun _ _ _ ↦ by simp)
      · simp [DynamicCircuit.identity])
    (ru + bPh) ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  let lenPh := (K + 2 ^ ru - 1) / 2 ^ ru
  have hmb := count_measureBatch_TOFF_eq_zero v (List.ofFn rAngBuf.wires) []
    (fun m ↦ phaseOracleN v hru ctrl (qSliceReg rAddr 0 ru (by omega))
      (prefixReg rAngBuf (2 ^ ru) hfit) (qSliceReg rAddr ru bPh (by omega))
      (suffixReg rAncQ ru bPh (by omega)) 0 lenPh
      (Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru))
      (by have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
          have h1 : K + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
            rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
          have := Nat.div_lt_of_lt_mul h1; omega)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne ⟨0 + i.val, by omega⟩ ⟨j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ca.ne i ⟨ru + j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_caq.ne i ⟨ru + j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_aaq.ne ⟨ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩)
      (qroamPhaseTbl 0 (len * w) ru K tbl m))
    (fun m ↦ count_TOFF_phaseOracleN ..)
  rw [hq, zero_add, zero_add]; exact hmb

end QuantumComputation.THC
