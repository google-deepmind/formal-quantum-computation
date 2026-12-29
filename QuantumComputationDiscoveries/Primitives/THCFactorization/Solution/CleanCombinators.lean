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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.AncillaUtils
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PhaseGradient

/-!
# Compositional Register Lifting & Catalytic Bridge for `CleanSim`

Provides:
- `CleanSim.dseq`: sequential list fold for `CleanSim`.
- `CleanSim.ofSubScratch`: run a subroutine proven on a small scratch register inside any larger
  shared clean-ancilla pool with zero register re-association boilerplate.
- `CleanSim.ofSubTarget`: lift a subroutine proven on a logical subregister into a larger active
  register via wire embedding.
- `CleanSim.toRealizesCatalyticSubroutine`: bridge from `CleanSim` on `rActive ⊕ rCat` preserving
  `phaseGradientState b` to `QuantumComputation.Specs.RealizesCatalyticSubroutine`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg HermitianMat DynamicCircuit QuantumComputation.Specs
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open CQAssertion (restrictToZeroAncilla restrictToZeroAncilla_coe)

/-! ## Section 1: List Composition & Sub-Scratch Pool Lifting -/

/-- Fold a list of `(U, P)` pairs into a single `CleanSim` proof on `dseq`. -/
theorem CleanSim.dseq {Var : Type} [DecidableEq Var] {n k m : ℕ}
    {rTarget : QRegister k n} {rScratch : QRegister m n}
    (hdisj : rTarget.DisjointWires rScratch) :
    ∀ (steps : List (Unitary (2 ^ k) × DynamicCircuit Var n)),
      (∀ x ∈ steps, CleanSim rTarget rScratch x.1 x.2) →
      CleanSim rTarget rScratch
        (steps.foldr (fun x acc ↦ acc * x.1) 1)
        (QuantumComputation.THC.dseq (steps.map Prod.snd))
  | [], _ => CleanSim.identity rTarget rScratch hdisj
  | (U, P) :: rest, hall => by
    have hhead : CleanSim rTarget rScratch U P := hall (U, P) (List.mem_cons_self ..)
    have htail := CleanSim.dseq hdisj rest (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
    exact CleanSim.seq hdisj hhead htail

theorem basisOutcomeProjector_zero_mul_sub {n m₁ m₂ : ℕ}
    (rSmall : QRegister m₁ n) (rPool : QRegister m₂ n)
    (hsub : ∀ i : Fin m₁, ∃ j : Fin m₂, rSmall i = rPool j) :
    rPool.basisOutcomeProjector 0 * rSmall.basisOutcomeProjector 0 =
      rPool.basisOutcomeProjector 0 := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext g
  by_cases h : rPool.extractIndex g = 0
  · have hsmall : rSmall.extractIndex g = 0 := by
      rw [extractIndex_eq_zero_iff]
      intro i
      rcases hsub i with ⟨j, hij⟩
      rw [hij]
      exact (extractIndex_eq_zero_iff rPool g).mp h j
    simp [h, hsmall]
  · simp [h]

theorem sub_mul_basisOutcomeProjector_zero {n m₁ m₂ : ℕ}
    (rSmall : QRegister m₁ n) (rPool : QRegister m₂ n)
    (hsub : ∀ i : Fin m₁, ∃ j : Fin m₂, rSmall i = rPool j) :
    rSmall.basisOutcomeProjector 0 * rPool.basisOutcomeProjector 0 =
      rPool.basisOutcomeProjector 0 := by
  have h := congrArg Matrix.conjTranspose (basisOutcomeProjector_zero_mul_sub rSmall rPool hsub)
  simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using h

theorem restrictToZeroAncilla_absorb_sub {Var : Type} {n m₁ m₂ : ℕ}
    (Θ : CQAssertion (Store Var) (2 ^ n))
    (rSmall : QRegister m₁ n) (rPool : QRegister m₂ n)
    (hsub : ∀ i : Fin m₁, ∃ j : Fin m₂, rSmall i = rPool j) :
    (Θ.restrictToZeroAncilla rPool).restrictToZeroAncilla rSmall =
      Θ.restrictToZeroAncilla rPool := by
  funext σ
  apply Subtype.ext
  simp only [restrictToZeroAncilla_coe, HermitianMat.conj_conj,
    sub_mul_basisOutcomeProjector_zero rSmall rPool hsub]

/-- Lift a `CleanSim` subroutine proven on a minimal scratch register `rSmall` to any larger
shared clean scratch pool `rPool` containing all wires of `rSmall`. -/
theorem CleanSim.ofSubScratch {Var : Type} [DecidableEq Var] {n k m₁ m₂ : ℕ}
    {rTarget : QRegister k n} {rSmall : QRegister m₁ n} {rPool : QRegister m₂ n}
    (hdisj : rTarget.DisjointWires rPool)
    (hsub : ∀ i : Fin m₁, ∃ j : Fin m₂, rSmall i = rPool j)
    {U : Unitary (2 ^ k)} {P : DynamicCircuit Var n}
    (h : CleanSim rTarget rSmall U P) :
    CleanSim rTarget rPool U P := by
  intro Θ hΘ
  have hdisj_small : rTarget.DisjointWires rSmall := by
    rw [QRegister.disjoint_iff]
    intro i j
    rcases hsub j with ⟨j', hj'⟩
    rw [hj']
    exact hdisj.ne i j'
  have hstep := h (Θ.restrictToZeroAncilla rPool) (hΘ.restrictToZeroAncilla rPool)
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rSmall hdisj_small] at hstep
  rw [restrictToZeroAncilla_absorb_sub Θ rSmall rPool hsub] at hstep
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rPool hdisj]
  exact hstep

/-! ## Section 2: Sub-Target Embedding Lifting -/

theorem embedMatrix_comp {n k₁ k₂ : ℕ}
    (rSub : QRegister k₁ n) (rBig : QRegister k₂ n) (rEmb : QRegister k₁ k₂)
    (hcomp : ∀ i : Fin k₁, rSub i = rBig (rEmb i))
    (A : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ) :
    rSub.embedMatrix A = rBig.embedMatrix (rEmb.embedMatrix A) := by
  apply matrix_ext_ket
  intro β
  rw [embedMatrix_mulVec_ket, embedMatrix_mulVec_ket]
  have hloc : localIdx rEmb (basisBits k₂ (localIdx rBig β)) = localIdx rSub β := by
    apply (basisBits k₁).injective
    funext i
    simp [localIdx, hcomp i]
  have hrow : ∀ l : Fin (2 ^ k₂),
      (rEmb.embedMatrix A) l (localIdx rBig β) =
        ((rEmb.embedMatrix A) *ᵥ ket (basisBits k₂ (localIdx rBig β))) l := by
    intro l
    simp [ket, basisState, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hrow, embedMatrix_mulVec_ket, hloc]
  have hexpand :
      ∑ l : Fin (2 ^ k₂),
        (∑ j : Fin (2 ^ k₁),
          A j (localIdx rSub β) •
            ket (writeReg (basisBits k₂ (localIdx rBig β)) rEmb (basisBits k₁ j))) l •
          ket (writeReg β rBig (basisBits k₂ l)) =
      ∑ j : Fin (2 ^ k₁),
        A j (localIdx rSub β) •
          ket (writeReg β rBig
            (writeReg (basisBits k₂ (localIdx rBig β)) rEmb (basisBits k₁ j))) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single ((basisBits k₂).symm
        (writeReg (basisBits k₂ (localIdx rBig β)) rEmb (basisBits k₁ j)))]
    · simp [ket, basisState]
    · intro l _ hl
      have hl' : l ≠ (basisBits k₂).symm
          (writeReg (fun i ↦ β (rBig.wires i)) rEmb (basisBits k₁ j)) := by
        simpa [localIdx] using hl
      have h0 : ket (writeReg (fun i ↦ β (rBig.wires i)) rEmb (basisBits k₁ j)) l = 0 := by
        simp [ket, basisState, hl']
      simp [localIdx, h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexpand]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  funext w
  by_cases hw_sub : w ∈ Set.range rSub.wires
  · rcases hw_sub with ⟨i, rfl⟩
    rw [writeReg_apply_reg, hcomp i, writeReg_apply_reg, writeReg_apply_reg]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hw_sub]
    by_cases hw_big : w ∈ Set.range rBig.wires
    · rcases hw_big with ⟨i₂, rfl⟩
      rw [writeReg_apply_reg]
      have hnot_emb : i₂ ∉ Set.range rEmb.wires := by
        rintro ⟨i₁, rfl⟩
        exact hw_sub ⟨i₁, hcomp i₁⟩
      rw [writeReg_apply_of_not_mem _ _ _ _ hnot_emb]
      simp [localIdx]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hw_big]

theorem embedUnitary_comp {n k₁ k₂ : ℕ}
    (rSub : QRegister k₁ n) (rBig : QRegister k₂ n) (rEmb : QRegister k₁ k₂)
    (hcomp : ∀ i : Fin k₁, rSub i = rBig (rEmb i))
    (U : Unitary (2 ^ k₁)) :
    rSub.embedUnitary U = rBig.embedUnitary (rEmb.embedUnitary U) := by
  apply Subtype.ext
  exact embedMatrix_comp rSub rBig rEmb hcomp U.1

/-- Lift a `CleanSim` subroutine proven on a subregister `rSub` of `rBig` into `rBig`. -/
theorem CleanSim.ofSubTarget {Var : Type} [DecidableEq Var] {n k₁ k₂ m : ℕ}
    {rSub : QRegister k₁ n} {rBig : QRegister k₂ n} {rScratch : QRegister m n}
    (rEmb : QRegister k₁ k₂)
    (hcomp : ∀ i : Fin k₁, rSub i = rBig (rEmb i))
    {U : Unitary (2 ^ k₁)} {P : DynamicCircuit Var n}
    (h : CleanSim rSub rScratch U P) :
    CleanSim rBig rScratch (rEmb.embedUnitary U) P := by
  intro Θ hΘ
  have heq := embedUnitary_comp rSub rBig rEmb hcomp U
  rw [← heq]
  exact h Θ hΘ

/-! ## Section 3: Catalytic Bridge to `RealizesCatalyticSubroutine` -/

/-- Lift a `CleanSim` subroutine on `rActive ⊕ rCat` that acts as `U` on `rActive` whenever `rCat`
is in `phaseGradientState b` into the specification predicate `RealizesCatalyticSubroutine`. -/
theorem CleanSim.toRealizesCatalyticSubroutine {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    {rActive : QRegister k n} {rScratch : QRegister m n} {rCat : QRegister b n}
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc))
    (h_ac : rActive.DisjointWires rCat)
    {U : Unitary (2 ^ k)} {U_full : Unitary (2 ^ (k + b))} {P : DynamicCircuit Var n}
    (hsim : CleanSim (rActive.concat rCat h_ac) rScratch U_full P)
    (hcat : ∀ V : Unitary (2 ^ b), (∀ i, V.1 i 0 = phaseGradientState b i) →
      ((rActive.concat rCat h_ac).embedUnitary U_full).1 *
        (rCat.embedUnitary V).1 * rCat.basisOutcomeProjector 0 =
      (rCat.embedUnitary V).1 * (rActive.embedUnitary U).1 * rCat.basisOutcomeProjector 0) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U P.compile := by
  intro V hV M
  apply Triple.of_le_wp
  let rAll := rScratch.concat rCat hsc
  let rExt := rActive.concat rCat h_ac
  let Θ : CQAssertion (Store Var) (2 ^ n) := fun _ ↦ M
  let Θ_all := Θ.restrictToZeroAncilla rAll
  have hΘ : StoreIndep Θ := storeIndep_const M
  have hdisj_act_scr : rActive.DisjointWires rScratch := by
    rw [QRegister.disjoint_iff]
    intro i j
    have := hdisj.ne i (Fin.castAdd b j)
    simpa [QRegister.concat_apply_left] using this
  have hdisj_ext_scr : rExt.DisjointWires rScratch := by
    rw [QRegister.disjoint_iff]
    intro i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [rExt, QRegister.concat_apply_left] using hdisj_act_scr.ne i₁ j
    · simpa [rExt, QRegister.concat_apply_right] using (hsc.ne j i₂).symm
  have h_cat_scr : rCat.DisjointWires rScratch := hsc.symm
  have hcomm_cat_scr :
      rCat.basisOutcomeProjector 0 * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 := by
    simpa [QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint rCat rScratch h_cat_scr (compProj 0) (compProj 0)
  have hΘ_split :
      Θ_all = (Θ.restrictToZeroAncilla rCat).restrictToZeroAncilla rScratch := by
    funext σ
    apply Subtype.ext
    simp only [Θ_all, rAll, restrictToZeroAncilla_coe, HermitianMat.conj_conj,
      basisOutcomeProjector_zero_concat rScratch rCat hsc]
  let Θ_post := (Θ.restrictToZeroAncilla rCat).qAssign (rCat.embedUnitary V⁻¹)
  have hΘ_post_indep : StoreIndep Θ_post := (hΘ.restrictToZeroAncilla rCat).qAssign _
  have hVinv_adj : (rCat.embedUnitary V⁻¹).1ᴴ = (rCat.embedUnitary V).1 := by
    change (rCat.embedMatrix (V.1ᴴ))ᴴ = rCat.embedMatrix V.1
    rw [QRegister.embedMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hcomm_Vinv_scr :
      (rCat.embedUnitary V⁻¹).1ᴴ * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V⁻¹).1ᴴ := by
    rw [hVinv_adj]
    simpa [QRegister.embedUnitary, QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint rCat rScratch h_cat_scr V.1 (compProj 0)
  have hpost_eq :
      Θ_all.qAssign (rCat.embedUnitary V⁻¹) = Θ_post.restrictToZeroAncilla rScratch := by
    funext σ
    apply Subtype.ext
    rw [hΘ_split]
    simp only [Θ_post, restrictToZeroAncilla_coe, CQAssertion.qAssign_apply, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
    rw [← Matrix.mul_assoc (rCat.embedUnitary V⁻¹).1ᴴ, hcomm_Vinv_scr, Matrix.mul_assoc]
  have hP := hsim Θ_post hΘ_post_indep
  rw [restrictToZeroAncilla_qAssign_embedUnitary rExt rScratch hdisj_ext_scr] at hP
  have hwp_seq : ∀ (A B : QProg Var (2 ^ n)) (Ψ : CQAssertion (Store Var) (2 ^ n)),
      wp (.qSeq A B) Ψ = wp A (wp B Ψ) := fun _ _ _ ↦ rfl
  have hwp_assign : ∀ (W : Unitary (2 ^ n)) (Ψ : CQAssertion (Store Var) (2 ^ n)),
      wp (.qAssign W) Ψ = Ψ.qAssign W := fun _ _ ↦ rfl
  have hwp :
      ((Θ_post.restrictToZeroAncilla rScratch).qAssign (rExt.embedUnitary U_full)).qAssign
          (rCat.embedUnitary V) ≤
        wp (.qSeq (.qAssign (rCat.embedUnitary V))
          (.qSeq P.compile (.qAssign (rCat.embedUnitary V⁻¹)))) Θ_all := by
    have hmono := CQAssertion.qAssign_mono (rCat.embedUnitary V) hP
    rw [hwp_seq, hwp_seq, hwp_assign, hwp_assign, hpost_eq]
    exact hmono
  have hcomm_adj : ∀ {k₁ k₂ : ℕ} (r₁ : QRegister k₁ n) (r₂ : QRegister k₂ n),
      r₁.DisjointWires r₂ → ∀ (W : Unitary (2 ^ k₁)),
      (r₁.embedUnitary W).1ᴴ * r₂.basisOutcomeProjector 0 =
        r₂.basisOutcomeProjector 0 * (r₁.embedUnitary W).1ᴴ := by
    intro k₁ k₂ r₁ r₂ h W
    have hc : (r₁.embedUnitary W).1 * r₂.basisOutcomeProjector 0 =
        r₂.basisOutcomeProjector 0 * (r₁.embedUnitary W).1 := by
      simpa [QRegister.embedUnitary, QRegister.basisOutcomeProjector] using
        QRegister.embedMatrix_comm_of_disjoint r₁ r₂ h W.1 (compProj 0)
    have hct := congrArg Matrix.conjTranspose hc
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      QRegister.basisOutcomeProjector_conjTranspose] at hct
    exact hct.symm
  -- Derive adjoint catalytic equation: V† * U_full† * (V⁻¹)† * P_cat = U† * P_cat
  have hcat_inv :
      (rCat.embedUnitary V).1ᴴ * (rExt.embedUnitary U_full).1ᴴ *
        (rCat.embedUnitary V⁻¹).1ᴴ * rCat.basisOutcomeProjector 0 =
      (rActive.embedUnitary U).1ᴴ * rCat.basisOutcomeProjector 0 := by
    have hVU : (rExt.embedUnitary U_full).1 * (rCat.embedUnitary V).1 *
        rCat.basisOutcomeProjector 0 =
        (rCat.embedUnitary V).1 * (rActive.embedUnitary U).1 * rCat.basisOutcomeProjector 0 :=
      hcat V hV
    have hUfull_unit :
        (rExt.embedUnitary U_full).1ᴴ * (rExt.embedUnitary U_full).1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self (rExt.embedUnitary U_full)
    have hV_unit : (rCat.embedUnitary V).1ᴴ * (rCat.embedUnitary V).1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (rCat.embedUnitary V)
    have hU_unit : (rActive.embedUnitary U).1 * (rActive.embedUnitary U).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (rActive.embedUnitary U)
    have hU_comm_cat :
        rCat.basisOutcomeProjector 0 * (rActive.embedUnitary U).1ᴴ =
          (rActive.embedUnitary U).1ᴴ * rCat.basisOutcomeProjector 0 :=
      (hcomm_adj rActive rCat h_ac U).symm
    rw [hVinv_adj]
    calc
      (rCat.embedUnitary V).1ᴴ * (rExt.embedUnitary U_full).1ᴴ *
          (rCat.embedUnitary V).1 * rCat.basisOutcomeProjector 0
        = (rCat.embedUnitary V).1ᴴ * (rExt.embedUnitary U_full).1ᴴ *
            ((rCat.embedUnitary V).1 * (rActive.embedUnitary U).1 * rCat.basisOutcomeProjector 0) *
            (rActive.embedUnitary U).1ᴴ := by
            simp only [Matrix.mul_assoc, hU_comm_cat]
            rw [← Matrix.mul_assoc (rActive.embedUnitary U).1, hU_unit, Matrix.one_mul]
      _ = (rCat.embedUnitary V).1ᴴ * (rExt.embedUnitary U_full).1ᴴ *
            ((rExt.embedUnitary U_full).1 * (rCat.embedUnitary V).1 *
              rCat.basisOutcomeProjector 0) *
            (rActive.embedUnitary U).1ᴴ := by
            rw [← hVU]
      _ = (rCat.embedUnitary V).1ᴴ *
            ((rExt.embedUnitary U_full).1ᴴ * (rExt.embedUnitary U_full).1) *
            (rCat.embedUnitary V).1 * rCat.basisOutcomeProjector 0 *
            (rActive.embedUnitary U).1ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = ((rCat.embedUnitary V).1ᴴ * (rCat.embedUnitary V).1) *
            rCat.basisOutcomeProjector 0 * (rActive.embedUnitary U).1ᴴ := by
            rw [hUfull_unit, Matrix.mul_one, Matrix.mul_assoc]
      _ = (rActive.embedUnitary U).1ᴴ * rCat.basisOutcomeProjector 0 := by
            rw [hV_unit, Matrix.one_mul, hU_comm_cat]
  have hcomm_U_scr :
      (rActive.embedUnitary U).1ᴴ * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rActive.embedUnitary U).1ᴴ :=
    hcomm_adj rActive rScratch hdisj_act_scr U
  have hcomm_V_scr :
      (rCat.embedUnitary V).1ᴴ * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rCat.embedUnitary V).1ᴴ :=
    hcomm_adj rCat rScratch h_cat_scr V
  have hcomm_Ext_scr :
      (rExt.embedUnitary U_full).1ᴴ * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rExt.embedUnitary U_full).1ᴴ :=
    hcomm_adj rExt rScratch hdisj_ext_scr U_full
  have hlhs :
      (Θ_all.qAssign (rActive.embedUnitary U)).restrictToZeroAncilla rAll =
        ((Θ_post.restrictToZeroAncilla rScratch).qAssign (rExt.embedUnitary U_full)).qAssign
          (rCat.embedUnitary V) := by
    rw [restrictToZeroAncilla_qAssign_embedUnitary rActive rAll hdisj]
    funext σ
    apply Subtype.ext
    change ((Θ_all.qAssign (rActive.embedUnitary U)) σ).1 = _
    rw [hΘ_split]
    simp only [Θ_post, restrictToZeroAncilla_coe, CQAssertion.qAssign_apply, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
    have hmat :
        (rActive.embedUnitary U).1ᴴ *
          (rScratch.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0) =
        (rCat.embedUnitary V).1ᴴ *
          ((rExt.embedUnitary U_full).1ᴴ *
            (rScratch.basisOutcomeProjector 0 *
              ((rCat.embedUnitary V⁻¹).1ᴴ * rCat.basisOutcomeProjector 0))) := by
      calc
        (rActive.embedUnitary U).1ᴴ *
            (rScratch.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0)
          = rScratch.basisOutcomeProjector 0 *
              ((rActive.embedUnitary U).1ᴴ * rCat.basisOutcomeProjector 0) := by
              rw [← Matrix.mul_assoc, hcomm_U_scr, Matrix.mul_assoc]
        _ = rScratch.basisOutcomeProjector 0 *
              ((rCat.embedUnitary V).1ᴴ * (rExt.embedUnitary U_full).1ᴴ *
                (rCat.embedUnitary V⁻¹).1ᴴ * rCat.basisOutcomeProjector 0) := by
              rw [← hcat_inv]
        _ = (rCat.embedUnitary V).1ᴴ *
              ((rExt.embedUnitary U_full).1ᴴ *
                (rScratch.basisOutcomeProjector 0 *
                  ((rCat.embedUnitary V⁻¹).1ᴴ * rCat.basisOutcomeProjector 0))) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (rScratch.basisOutcomeProjector 0), ← hcomm_V_scr,
                Matrix.mul_assoc (rCat.embedUnitary V).1ᴴ,
                ← Matrix.mul_assoc (rScratch.basisOutcomeProjector 0), ← hcomm_Ext_scr,
                Matrix.mul_assoc]
    rw [hmat]
  rw [hlhs]
  exact hwp

end QuantumComputation.THC
