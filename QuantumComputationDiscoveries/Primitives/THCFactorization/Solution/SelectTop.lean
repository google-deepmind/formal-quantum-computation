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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectComplete

/-!
# Complete `orbitalReflectDeintDyn` & Strictly Hermitian Involutory `thcSelectDyn`

1. `RealizesCatalyticSubroutine.andBracket`: exact catalytic lift of `andBracket` (adds `4` `T`,
   `0` `TOFF`, `1` clean ancilla `anc`).
2. `orbitalReflectDeintUnitary` & `orbitalReflectDeintDyn`:
   `S^{rSigma} · V(rMu) · CZ(ctrl, rSys 0) · V(rMu)ᴴ · S^{rSigma}`
   with exact `T` count `≤ 2 * (4 * N + tSweep)` and `0` `TOFF`.
3. `cswapPairUnitary` & `cswapPairDyn`:
   `SWAP(rMu ↔ rNu) · SWAP(rSigma ↔ rTau) · X(rSw)` controlled by `ctrl2`
   (`4 * (bAddr + 1)` `T`, `0` `TOFF`).
4. `thcSelectUnitary` & `thcSelectDyn`:
   `U = (-1)^{ctrl1 * rSign} · Z̃_1^{ctrl2} · S_pair^{ctrl2} · Z̃_1^{ctrl1}`
   with `thcSelectUnitary_hermitian`, `thcSelectUnitary_involutory`,
   `thcSelectDyn_cat`, `count_T_thcSelectDyn`, and `count_TOFF_thcSelectDyn`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation
open CQAssertion (restrictToZeroAncilla restrictToZeroAncilla_coe)

/-! ## Section 1: Catalytic `andBracket` Combinator -/

private theorem comm_andCompute_embed {n b : ℕ}
    (c₁ c₂ anc : Wire n) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (rCat : QRegister b n)
    (hc₁ : c₁ ∉ Set.range rCat.wires) (hc₂ : c₂ ∉ Set.range rCat.wires)
    (ha : anc ∉ Set.range rCat.wires)
    (V : Unitary (2 ^ b)) :
    (Circuit.andCompute c₁ c₂ anc h₁a h₂a).eval.1 * (rCat.embedUnitary V).1 =
      (rCat.embedUnitary V).1 * (Circuit.andCompute c₁ c₂ anc h₁a h₂a).eval.1 := by
  have h1 : ∀ (q : Wire n) (hq : q ∉ Set.range rCat.wires) (g : PrimitiveGate 1),
      (Circuit.gate g (QRegister.singleton q)).eval.1 * (rCat.embedUnitary V).1 =
        (rCat.embedUnitary V).1 * (Circuit.gate g (QRegister.singleton q)).eval.1 := fun q hq g ↦ by
    have hd : (QRegister.singleton q).DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro i j heq; exact hq ⟨j, heq.symm⟩
    rw [Circuit.eval_gate g]
    exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton q) rCat hd g.eval.1 V.1
  have h2 : ∀ (q₁ q₂ : Wire n) (h₁₂ : q₁ ≠ q₂)
      (hq₁ : q₁ ∉ Set.range rCat.wires) (hq₂ : q₂ ∉ Set.range rCat.wires),
      (Circuit.CNOT q₁ q₂ h₁₂).eval.1 * (rCat.embedUnitary V).1 =
        (rCat.embedUnitary V).1 * (Circuit.CNOT q₁ q₂ h₁₂).eval.1 := fun q₁ q₂ h₁₂ hq₁ hq₂ ↦ by
    have hd : (QRegister.pair q₁ q₂ h₁₂).DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro i j; fin_cases i
      · intro heq; exact hq₁ ⟨j, heq.symm⟩
      · intro heq; exact hq₂ ⟨j, heq.symm⟩
    rw [Circuit.eval_gate PrimitiveGate.CNOT]
    exact QRegister.embedMatrix_comm_of_disjoint (QRegister.pair q₁ q₂ h₁₂) rCat hd _ V.1
  have hseq : ∀ (A B : Circuit n),
      A.eval.1 * (rCat.embedUnitary V).1 = (rCat.embedUnitary V).1 * A.eval.1 →
      B.eval.1 * (rCat.embedUnitary V).1 = (rCat.embedUnitary V).1 * B.eval.1 →
      (A ;;ᶜ B).eval.1 * (rCat.embedUnitary V).1 =
        (rCat.embedUnitary V).1 * (A ;;ᶜ B).eval.1 := fun A B hA hB ↦ by
    have hev : (A ;;ᶜ B).eval = B.eval * A.eval := by
      have h := Circuit.eval_sequence [A, B]
      simp [Circuit.sequence] at h ⊢
    rw [hev, show (B.eval * A.eval).1 = B.eval.1 * A.eval.1 from rfl,
      Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have hinv : ∀ (q : Wire n) (hq : q ∉ Set.range rCat.wires) (g : PrimitiveGate 1),
      (Circuit.gate g (QRegister.singleton q)).inverse.eval.1 * (rCat.embedUnitary V).1 =
        (rCat.embedUnitary V).1 * (Circuit.gate g (QRegister.singleton q)).inverse.eval.1 :=
    fun q hq g ↦ by
      have hd : (QRegister.singleton q).DisjointWires rCat := by
        rw [QRegister.disjoint_iff]; intro i j heq; exact hq ⟨j, heq.symm⟩
      have hg := Circuit.eval_inverse (Circuit.gate g (QRegister.singleton q))
      rw [hg, show (Circuit.gate g (QRegister.singleton q)).eval⁻¹.1 =
          (Circuit.gate g (QRegister.singleton q)).eval.1ᴴ from rfl,
        Circuit.eval_gate g, QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose]
      exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton q) rCat hd g.eval.1ᴴ V.1
  unfold Circuit.andCompute
  exact hseq _ _ (h1 anc ha PrimitiveGate.H)
    (hseq _ _ (h1 anc ha PrimitiveGate.T)
      (hseq _ _ (h2 c₂ anc h₂a hc₂ ha)
        (hseq _ _ (hinv anc ha PrimitiveGate.T)
          (hseq _ _ (h2 c₁ anc h₁a hc₁ ha)
            (hseq _ _ (h1 anc ha PrimitiveGate.T)
              (hseq _ _ (h2 c₂ anc h₂a hc₂ ha)
                (hseq _ _ (hinv anc ha PrimitiveGate.T)
                  (hseq _ _ (h2 c₁ anc h₁a hc₁ ha)
                    (hseq _ _ (h1 anc ha PrimitiveGate.H)
                      (h1 anc ha PrimitiveGate.S))))))))))

private theorem wp_andUncompute_comm_embed {Var : Type} [DecidableEq Var] {n b : ℕ}
    (v : Var) (c₁ c₂ anc : Wire n) (h₁₂ : c₁ ≠ c₂) (_h₁a : c₁ ≠ anc) (_h₂a : c₂ ≠ anc)
    (rCat : QRegister b n)
    (hc₁ : c₁ ∉ Set.range rCat.wires) (hc₂ : c₂ ∉ Set.range rCat.wires)
    (ha : anc ∉ Set.range rCat.wires)
    (U : Unitary (2 ^ b)) (Ψ : CQAssertion (Store Var) (2 ^ n)) :
    wp (DynamicCircuit.andUncompute v c₁ c₂ anc h₁₂).compile (Ψ.qAssign (rCat.embedUnitary U)) =
      (wp (DynamicCircuit.andUncompute v c₁ c₂ anc h₁₂).compile Ψ).qAssign (rCat.embedUnitary U) := by
  let Ue := rCat.embedUnitary U
  have hd_pair : (QRegister.pair c₁ c₂ h₁₂).DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; fin_cases i
    · intro h; exact hc₁ ⟨j, h.symm⟩
    · intro h; exact hc₂ ⟨j, h.symm⟩
  have hd_anc : (QRegister.singleton anc).DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j h; exact ha ⟨j, h.symm⟩
  have hcomm_H : (Circuit.gate PrimitiveGate.H (QRegister.singleton anc)).eval.1 * Ue.1 =
      Ue.1 * (Circuit.gate PrimitiveGate.H (QRegister.singleton anc)).eval.1 := by
    rw [Circuit.eval_gate]
    exact QRegister.embedMatrix_comm_of_disjoint _ rCat hd_anc _ U.1
  have hcomm_fix : (Circuit.andUncomputeFixup c₁ c₂ anc h₁₂).eval.1 * Ue.1 =
      Ue.1 * (Circuit.andUncomputeFixup c₁ c₂ anc h₁₂).eval.1 := by
    have h1 : ∀ (q : Wire n) (hq : q ∉ Set.range rCat.wires) (g : PrimitiveGate 1),
        (Circuit.gate g (QRegister.singleton q)).eval.1 * Ue.1 =
          Ue.1 * (Circuit.gate g (QRegister.singleton q)).eval.1 := fun q hq g ↦ by
      have hd : (QRegister.singleton q).DisjointWires rCat := by
        rw [QRegister.disjoint_iff]; intro i j h; exact hq ⟨j, h.symm⟩
      rw [Circuit.eval_gate g]
      exact QRegister.embedMatrix_comm_of_disjoint _ rCat hd g.eval.1 U.1
    have h2 : (Circuit.CNOT c₁ c₂ h₁₂).eval.1 * Ue.1 = Ue.1 * (Circuit.CNOT c₁ c₂ h₁₂).eval.1 := by
      rw [Circuit.eval_gate PrimitiveGate.CNOT]
      exact QRegister.embedMatrix_comm_of_disjoint _ rCat hd_pair _ U.1
    have hseq : ∀ (A B : Circuit n),
        A.eval.1 * Ue.1 = Ue.1 * A.eval.1 → B.eval.1 * Ue.1 = Ue.1 * B.eval.1 →
        (A ;;ᶜ B).eval.1 * Ue.1 = Ue.1 * (A ;;ᶜ B).eval.1 := fun A B hA hB ↦ by
      have hev : (A ;;ᶜ B).eval = B.eval * A.eval := by
        have h := Circuit.eval_sequence [A, B]; simp [Circuit.sequence] at h ⊢
      rw [hev, show (B.eval * A.eval).1 = B.eval.1 * A.eval.1 from rfl,
        Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
    unfold Circuit.andUncomputeFixup
    exact hseq _ _ (h1 anc ha PrimitiveGate.X)
      (hseq _ _ (h1 c₂ hc₂ PrimitiveGate.H) (hseq _ _ h2 (h1 c₂ hc₂ PrimitiveGate.H)))
  have hcomm_proj : ∀ (o : Fin 2),
      (QRegister.singleton anc).basisOutcomeProjector o * Ue.1ᴴ =
      Ue.1ᴴ * (QRegister.singleton anc).basisOutcomeProjector o := fun o ↦ by
    rw [show Ue.1ᴴ = rCat.embedMatrix U.1ᴴ by
      rw [show Ue.1 = rCat.embedMatrix U.1 from rfl, ← QRegister.embedMatrix_conjTranspose]]
    exact QRegister.embedMatrix_comm_of_disjoint _ rCat hd_anc (compProj o) U.1ᴴ
  have hcomm_unit : ∀ (W : Unitary (2 ^ n)), W.1 * Ue.1 = Ue.1 * W.1 →
      ∀ Θ : CQAssertion (Store Var) (2 ^ n),
      (Θ.qAssign Ue).qAssign W = (Θ.qAssign W).qAssign Ue := fun W hW Θ ↦ by
    rw [CQAssertion.qAssign_qAssign, CQAssertion.qAssign_qAssign]
    exact congrArg Θ.qAssign (Subtype.ext hW.symm)
  have hcomm_meas : ∀ Θ : CQAssertion (Store Var) (2 ^ n),
      wp (QProg.measureRegister v (QRegister.singleton anc)) (Θ.qAssign Ue) =
      (wp (QProg.measureRegister v (QRegister.singleton anc)) Θ).qAssign Ue := fun Θ ↦ by
    funext σ; apply Subtype.ext
    simp only [wp, QProg.measureRegister, CQAssertion.qMeasure_coe, CQAssertion.qAssign_apply,
      Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose]
    change ∑ o : Fin 2, _ = HermitianMat.conj Ue.1ᴴ (∑ o : Fin 2, _)
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hterm : ∀ o : Fin (2 ^ 1),
        HermitianMat.conj ((QRegister.singleton anc).basisOutcomeProjector o)ᴴ
          (HermitianMat.conj Ue.1ᴴ (Θ (σ.subst v o.val)).1) =
        HermitianMat.conj Ue.1ᴴ
          (HermitianMat.conj ((QRegister.singleton anc).basisOutcomeProjector o)ᴴ
            (Θ (σ.subst v o.val)).1) := fun o ↦ by
      simp only [HermitianMat.conj_conj]
      exact congrArg (fun X ↦ HermitianMat.conj X (Θ (σ.subst v o.val)).1) (by
        have hpo := hcomm_proj o
        have hpoH : ((QRegister.singleton anc).basisOutcomeProjector o)ᴴ =
            (QRegister.singleton anc).basisOutcomeProjector o :=
          QRegister.basisOutcomeProjector_conjTranspose (QRegister.singleton anc) o
        rw [hpoH]
        exact hpo)
    simp only [QRegister.computationalBasisMeasurement, QRegister.embedCompleteMeasurement,
      compCompleteMeasurement]
    change HermitianMat.conj ((QRegister.singleton anc).embedMatrix (compProj 0))ᴴ
          (HermitianMat.conj Ue.1ᴴ (Θ (σ.subst v (0 : Fin (2 ^ 1)).val)).1) +
        HermitianMat.conj ((QRegister.singleton anc).embedMatrix (compProj 1))ᴴ
          (HermitianMat.conj Ue.1ᴴ (Θ (σ.subst v (1 : Fin (2 ^ 1)).val)).1) =
      HermitianMat.conj Ue.1ᴴ
        (HermitianMat.conj ((QRegister.singleton anc).embedMatrix (compProj 0))ᴴ
            (Θ (σ.subst v (0 : Fin (2 ^ 1)).val)).1 +
          HermitianMat.conj ((QRegister.singleton anc).embedMatrix (compProj 1))ᴴ
            (Θ (σ.subst v (1 : Fin (2 ^ 1)).val)).1)
    have h0 := hterm 0
    have h1 := hterm 1
    simp only [QRegister.basisOutcomeProjector] at h0 h1
    rw [h0, h1]
    exact (map_add (HermitianMat.conj Ue.1ᴴ) _ _).symm
  unfold DynamicCircuit.andUncompute
  simp only [DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit,
    DynamicCircuit.compile_measure, DynamicCircuit.compile_qIf,
    show ∀ (P Q : QProg Var (2 ^ n)) Θ, wp (QProg.qSeq P Q) Θ = wp P (wp Q Θ) from fun _ _ _ ↦ rfl,
    wp_circuit_compile]
  have hif : wp (QProg.qIf (fun τ ↦ τ v = 1) (Circuit.andUncomputeFixup c₁ c₂ anc h₁₂).compile
        Circuit.identity.compile) (Ψ.qAssign Ue) =
      (wp (QProg.qIf (fun τ ↦ τ v = 1) (Circuit.andUncomputeFixup c₁ c₂ anc h₁₂).compile
        Circuit.identity.compile) Ψ).qAssign Ue := by
    funext σ; by_cases hσ : σ v = 1
    · have h := congrFun (hcomm_unit _ hcomm_fix Ψ) σ
      simpa only [wp, ite_eq_left hσ, wp_circuit_compile, CQAssertion.qAssign_apply] using h
    · apply Subtype.ext
      have hid : (Circuit.identity (n := n)).eval = 1 := Circuit.eval_identity
      simp only [wp, wp_circuit_compile, CQAssertion.qAssign_apply, ite_eq_right hσ, hid,
        Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        HermitianMat.conj_conj]
      exact congrArg (fun X ↦ HermitianMat.conj X (Ψ σ).1) (by
        change (1 : Operator (2 ^ n))ᴴ * Ue.1ᴴ = Ue.1ᴴ * (1 : Operator (2 ^ n))ᴴ
        rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  rw [hif, hcomm_meas, hcomm_unit _ hcomm_H]

private theorem expect_congr_le {Var : Type} [DecidableEq Var] {n : ℕ}
    {Δ : CQState (Store Var) (2 ^ n)} {A A' B B' : CQAssertion (Store Var) (2 ^ n)}
    (h : expect Δ A ≤ expect Δ B) (hA : A = A') (hB : B = B') :
    expect Δ A' ≤ expect Δ B' := hA ▸ hB ▸ h

private theorem andBracket_calc {Var : Type} [DecidableEq Var] {n k : ℕ}
    (V_emb V_inv C_and T_anc U_body U_eff : Unitary (2 ^ n))
    (body : QProg Var (2 ^ n)) (andUncomp : QProg Var (2 ^ n))
    (andBr : QProg Var (2 ^ n))
    (post : CQAssertion (Store Var) (2 ^ n))
    (rAll : QRegister k n) (Δ : CQState (Store Var) (2 ^ n))
    (hcol : ((post.qAssign T_anc).qAssign U_body).qAssign C_and =
      restrictToZeroAncilla (post.qAssign U_eff) rAll)
    (h_uncomp : post.qAssign T_anc ≤ wp andUncomp post)
    (hb : ∀ Δ', expect Δ' ((post.qAssign T_anc).qAssign U_body) ≤
      expect Δ' (wp (.qSeq (.qAssign V_emb) (.qSeq body (.qAssign V_inv))) (post.qAssign T_anc)))
    (hCV : ∀ Θ : CQAssertion (Store Var) (2 ^ n), wp (.qAssign C_and) (wp (.qAssign V_emb) Θ) =
      wp (.qAssign V_emb) (wp (.qAssign C_and) Θ))
    (hAU : wp (.qAssign V_inv) (wp andUncomp post) = wp andUncomp (wp (.qAssign V_inv) post))
    (hBr : ∀ Θ : CQAssertion (Store Var) (2 ^ n),
      wp andBr Θ = wp (.qAssign C_and) (wp body (wp andUncomp Θ))) :
    expect Δ (restrictToZeroAncilla (post.qAssign U_eff) rAll) ≤
      expect Δ (wp (.qSeq (.qAssign V_emb) (.qSeq andBr (.qAssign V_inv))) post) := by
  let Q_pre : QProg Var (2 ^ n) := QProg.qAssign C_and
  let Q_mid : QProg Var (2 ^ n) :=
    QProg.qSeq (.qAssign V_emb) (.qSeq body (.qAssign V_inv))
  let Δ_mid := (interp Q_pre).toStateFun Δ
  have h1 : expect Δ (restrictToZeroAncilla (post.qAssign U_eff) rAll) =
      expect Δ_mid ((post.qAssign T_anc).qAssign U_body) := by
    rw [← hcol, ← expect_wp Q_pre]
    rfl
  have h2 : expect Δ_mid ((post.qAssign T_anc).qAssign U_body) ≤
      expect Δ_mid (wp Q_mid (post.qAssign T_anc)) := hb Δ_mid
  have h3 : expect Δ_mid (wp Q_mid (post.qAssign T_anc)) ≤
      expect Δ_mid (wp Q_mid (wp andUncomp post)) :=
    expect_mono le_rfl (wp_mono Q_mid h_uncomp)
  have h4 : expect Δ_mid (wp Q_mid (wp andUncomp post)) =
      expect Δ (wp Q_pre (wp Q_mid (wp andUncomp post))) := (expect_wp Q_pre _ _).symm
  have h5 : wp Q_pre (wp Q_mid (wp andUncomp post)) =
      wp (.qSeq (.qAssign V_emb) (.qSeq andBr (.qAssign V_inv))) post := by
    rw [show wp Q_pre (wp Q_mid (wp andUncomp post)) =
          wp (.qAssign C_and) (wp (.qAssign V_emb) (wp body
            (wp (.qAssign V_inv) (wp andUncomp post)))) from by simp only [Q_pre, Q_mid, wp_qSeq],
        hAU, hCV,
        show wp (.qSeq (.qAssign V_emb) (.qSeq andBr (.qAssign V_inv))) post =
          wp (.qAssign V_emb) (wp andBr (wp (.qAssign V_inv) post)) from by simp only [wp_qSeq],
        hBr]
  exact h1.trans_le (h2.trans (h3.trans_eq (h4.trans (by rw [h5]))))

/-- Lift `andBracket v c₁ c₂ anc body` directly to `RealizesCatalyticSubroutine`, preserving
the phase-gradient catalyst `rCat` and restoring `anc` to `|0⟩` (`+4` `T`, `0` `TOFF`). -/
theorem RealizesCatalyticSubroutine.andBracket {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    (v : Var) (rTarget : QRegister k n) (anc : Wire n)
    (rRest : QRegister m n) (rCat : QRegister b n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_rc : rRest.DisjointWires rCat)
    (h_ar : (QRegister.singleton anc).DisjointWires rRest)
    (h_ac : (QRegister.singleton anc).DisjointWires rCat)
    (h_tr : rTarget.DisjointWires rRest)
    (h_tc : rTarget.DisjointWires rCat)
    (i₁ i₂ : Wire k) (h₁₂ : i₁ ≠ i₂)
    {U_body : Unitary (2 ^ (k + 1))} {U_eff : Unitary (2 ^ k)}
    {body : DynamicCircuit Var n}
    (hbody : RealizesCatalyticSubroutine (rTarget.concat (QRegister.singleton anc) h_ta)
      rRest rCat h_rc
      (disjoint_concat_left h_ta (disjoint_concat_right h_rc h_tr h_tc)
        (disjoint_concat_right h_rc h_ar h_ac))
      U_body body.compile)
    (hconj :
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
          (rTarget.wires.injective.ne h₁₂)
          (h_ta.ne i₁ 0) (h_ta.ne i₂ 0)).eval.1 *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 =
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff).1 *
        (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
          (rTarget.wires.injective.ne h₁₂)
          (h_ta.ne i₁ 0) (h_ta.ne i₂ 0)).eval.1) :
    let h_scr_c : ((QRegister.singleton anc).concat rRest h_ar).DisjointWires rCat :=
      disjoint_concat_left h_ar h_ac h_rc
    RealizesCatalyticSubroutine rTarget ((QRegister.singleton anc).concat rRest h_ar) rCat h_scr_c
      (disjoint_concat_right h_scr_c (disjoint_concat_right h_ar h_ta h_tr) h_tc)
      U_eff
      (QuantumComputation.THC.andBracket v (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂) (h_ta.ne i₁ 0) (h_ta.ne i₂ 0) body).compile := by
  intro h_scr_c
  dsimp only [RealizesCatalyticSubroutine, RealizesCleanSubroutine, Triple]
  intro V hV M Δ
  let rScr := (QRegister.singleton anc).concat rRest h_ar
  let rRC := rRest.concat rCat h_rc
  let rAll := rScr.concat rCat h_scr_c
  let rTA := rTarget.concat (QRegister.singleton anc) h_ta
  let c₁ := rTarget i₁
  let c₂ := rTarget i₂
  have hc₁₂ : c₁ ≠ c₂ := rTarget.wires.injective.ne h₁₂
  have hc₁a : c₁ ≠ anc := h_ta.ne i₁ 0
  have hc₂a : c₂ ≠ anc := h_ta.ne i₂ 0
  let T_anc := (Circuit.TOFF c₁ c₂ anc hc₁₂ hc₁a hc₂a).eval
  let C_and := (Circuit.andCompute c₁ c₂ anc hc₁a hc₂a).eval
  let P_a := (QRegister.singleton anc).basisOutcomeProjector 0
  let P_r := rRest.basisOutcomeProjector 0
  let P_c := rCat.basisOutcomeProjector 0
  let P_rc := rRC.basisOutcomeProjector 0
  let P_all := rAll.basisOutcomeProjector 0
  let V_emb := rCat.embedUnitary V
  let M_cq : CQAssertion (Store Var) (2 ^ n) := fun _ ↦ M
  let post := restrictToZeroAncilla M_cq rAll
  let M_v := post.qAssign V_emb⁻¹
  have hT_eq : T_anc = (QRegister.triple c₁ c₂ anc hc₁₂ hc₁a hc₂a).embedUnitary
      PrimitiveGate.TOFF.eval := Circuit.eval_gate PrimitiveGate.TOFF _
  have hdisj_t_r : (QRegister.triple c₁ c₂ anc hc₁₂ hc₁a hc₂a).DisjointWires rRest := by
    rw [QRegister.disjoint_iff]; intro i j; fin_cases i
    · exact h_tr.ne i₁ j
    · exact h_tr.ne i₂ j
    · exact h_ar.ne 0 j
  have hdisj_t_c : (QRegister.triple c₁ c₂ anc hc₁₂ hc₁a hc₂a).DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; fin_cases i
    · exact h_tc.ne i₁ j
    · exact h_tc.ne i₂ j
    · exact h_ac.ne 0 j
  have hP_rc_eq : P_rc = P_r * P_c := basisOutcomeProjector_zero_concat rRest rCat h_rc
  have hP_all_eq : P_all = P_a * P_r * P_c := by
    change rAll.basisOutcomeProjector 0 = _
    rw [basisOutcomeProjector_zero_concat rScr rCat h_scr_c,
      basisOutcomeProjector_zero_concat (QRegister.singleton anc) rRest h_ar]
  have hPaH : P_aᴴ = P_a := QRegister.basisOutcomeProjector_conjTranspose _ 0
  have hPrH : P_rᴴ = P_r := QRegister.basisOutcomeProjector_conjTranspose _ 0
  have hPcH : P_cᴴ = P_c := QRegister.basisOutcomeProjector_conjTranspose _ 0
  have hPa_Pr : P_a * P_r = P_r * P_a :=
    QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton anc) rRest h_ar (compProj 0) (compProj 0)
  have hPa_Pc : P_a * P_c = P_c * P_a :=
    QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton anc) rCat h_ac (compProj 0) (compProj 0)
  have hPr_Pc : P_r * P_c = P_c * P_r :=
    QRegister.embedMatrix_comm_of_disjoint rRest rCat h_rc (compProj 0) (compProj 0)
  have hPa_V : P_a * V_emb.1 = V_emb.1 * P_a :=
    QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton anc) rCat h_ac (compProj 0) V.1
  have hPa_VH : P_a * V_emb.1ᴴ = V_emb.1ᴴ * P_a := by
    rw [show V_emb.1ᴴ = rCat.embedMatrix V.1ᴴ by
      rw [show V_emb.1 = rCat.embedMatrix V.1 from rfl, ← QRegister.embedMatrix_conjTranspose]]
    exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton anc) rCat h_ac (compProj 0) V.1ᴴ
  have hT_V : T_anc.1 * V_emb.1 = V_emb.1 * T_anc.1 := by
    rw [hT_eq]; exact QRegister.embedMatrix_comm_of_disjoint _ rCat hdisj_t_c _ V.1
  have hT_VH : T_anc.1ᴴ * V_emb.1ᴴ = V_emb.1ᴴ * T_anc.1ᴴ := by
    have := congrArg Matrix.conjTranspose hT_V
    simp only [Matrix.conjTranspose_mul] at this; exact this.symm
  have hT_Pr : T_anc.1 * P_r = P_r * T_anc.1 := by
    rw [hT_eq]; exact QRegister.embedMatrix_comm_of_disjoint _ rRest hdisj_t_r _ (compProj 0)
  have hT_Pc : T_anc.1 * P_c = P_c * T_anc.1 := by
    rw [hT_eq]; exact QRegister.embedMatrix_comm_of_disjoint _ rCat hdisj_t_c _ (compProj 0)
  have hTH_Pr : T_anc.1ᴴ * P_r = P_r * T_anc.1ᴴ := by
    have := congrArg Matrix.conjTranspose hT_Pr
    simp only [Matrix.conjTranspose_mul, hPrH] at this; exact this.symm
  have hTH_Pc : T_anc.1ᴴ * P_c = P_c * T_anc.1ᴴ := by
    have := congrArg Matrix.conjTranspose hT_Pc
    simp only [Matrix.conjTranspose_mul, hPcH] at this; exact this.symm
  have hUb_Pr : (rTA.embedUnitary U_body).1 * P_r = P_r * (rTA.embedUnitary U_body).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTA rRest (disjoint_concat_left h_ta h_tr h_ar)
      U_body.1 (compProj 0)
  have hUb_Pc : (rTA.embedUnitary U_body).1 * P_c = P_c * (rTA.embedUnitary U_body).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTA rCat (disjoint_concat_left h_ta h_tc h_ac)
      U_body.1 (compProj 0)
  have hC_V : C_and.1 * V_emb.1 = V_emb.1 * C_and.1 :=
    comm_andCompute_embed c₁ c₂ anc hc₁a hc₂a rCat
      (by rintro ⟨j, hj⟩; exact h_tc.ne i₁ j hj.symm)
      (by rintro ⟨j, hj⟩; exact h_tc.ne i₂ j hj.symm)
      (by rintro ⟨j, hj⟩; exact h_ac.ne 0 j hj.symm) V
  have hPa_idem : P_a * P_a = P_a := QRegister.basisOutcomeProjector_mul_self _ 0
  have hPr_idem : P_r * P_r = P_r := QRegister.basisOutcomeProjector_mul_self _ 0
  have hPc_idem : P_c * P_c = P_c := QRegister.basisOutcomeProjector_mul_self _ 0
  have hP_rc_a_1 : P_r * P_c * P_a = P_a * P_r * P_c := by
    rw [Matrix.mul_assoc, hPa_Pc.symm, ← Matrix.mul_assoc, hPa_Pr.symm, Matrix.mul_assoc]
  have hP_rc_a_2 : P_a * P_c * P_r = P_c * (P_r * P_a) := by
    rw [hPa_Pc, Matrix.mul_assoc, hPa_Pr]
  have hPrc_all : P_r * P_c * P_all = P_all := by
    rw [hP_all_eq]
    calc P_r * P_c * (P_a * P_r * P_c)
        = (P_r * P_c * P_a) * P_r * P_c := by simp only [Matrix.mul_assoc]
      _ = P_a * (P_r * (P_c * P_r) * P_c) := by rw [hP_rc_a_1]; simp only [Matrix.mul_assoc]
      _ = P_a * ((P_r * P_r) * (P_c * P_c)) := by rw [← hPr_Pc]; simp only [Matrix.mul_assoc]
      _ = P_a * P_r * P_c := by rw [hPr_idem, hPc_idem, ← Matrix.mul_assoc]
  have hPa_all : P_a * P_all = P_all := by
    rw [hP_all_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPa_idem]
  have hPrc_comm_T : P_r * P_c * T_anc.1ᴴ = T_anc.1ᴴ * (P_r * P_c) := by
    rw [Matrix.mul_assoc, ← hTH_Pc, ← Matrix.mul_assoc, ← hTH_Pr, Matrix.mul_assoc]
  have hPrc_comm_Ub : P_r * P_c * (rTA.embedUnitary U_body).1ᴴ =
      (rTA.embedUnitary U_body).1ᴴ * (P_r * P_c) := by
    have hUbH_Pr : P_r * (rTA.embedUnitary U_body).1ᴴ = (rTA.embedUnitary U_body).1ᴴ * P_r := by
      have := congrArg Matrix.conjTranspose hUb_Pr
      simp only [Matrix.conjTranspose_mul, hPrH] at this; exact this
    have hUbH_Pc : P_c * (rTA.embedUnitary U_body).1ᴴ = (rTA.embedUnitary U_body).1ᴴ * P_c := by
      have := congrArg Matrix.conjTranspose hUb_Pc
      simp only [Matrix.conjTranspose_mul, hPcH] at this; exact this
    rw [Matrix.mul_assoc, hUbH_Pc, ← Matrix.mul_assoc, hUbH_Pr, Matrix.mul_assoc]
  let M_b : Observable (Fin (2 ^ n)) :=
    ((restrictToZeroAncilla M_cq (QRegister.singleton anc)).qAssign T_anc) default
  have hMb_rc : restrictToZeroAncilla (fun _ : Store Var ↦ M_b) rRC = post.qAssign T_anc := by
    funext σ; apply Subtype.ext
    simp only [M_b, post, M_cq, restrictToZeroAncilla_coe, CQAssertion.qAssign_apply,
      Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      HermitianMat.conj_conj]
    exact congrArg (fun X ↦ HermitianMat.conj X M.1) (by
      change P_rc * (T_anc.1ᴴ * P_a) = T_anc.1ᴴ * P_all
      rw [hP_rc_eq, hP_all_eq, ← Matrix.mul_assoc, hPrc_comm_T, Matrix.mul_assoc, hP_rc_a_1])
  have hbody_pre :
      restrictToZeroAncilla ((post.qAssign T_anc).qAssign (rTA.embedUnitary U_body)) rRC =
        (post.qAssign T_anc).qAssign (rTA.embedUnitary U_body) := by
    funext σ; apply Subtype.ext
    simp only [post, M_cq, restrictToZeroAncilla_coe, CQAssertion.qAssign_apply,
      Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      HermitianMat.conj_conj]
    exact congrArg (fun X ↦ HermitianMat.conj X M.1) (by
      change P_rc * ((rTA.embedUnitary U_body).1ᴴ * (T_anc.1ᴴ * P_all)) =
        (rTA.embedUnitary U_body).1ᴴ * (T_anc.1ᴴ * P_all)
      rw [hP_rc_eq, ← Matrix.mul_assoc, hPrc_comm_Ub, Matrix.mul_assoc,
        ← Matrix.mul_assoc (P_r * P_c), hPrc_comm_T, Matrix.mul_assoc, hPrc_all])
  have hwire : rAll (Fin.castAdd b (Fin.castAdd m 0)) = anc := by
    change (rScr.concat rCat h_scr_c) (Fin.castAdd b (Fin.castAdd m 0)) = anc
    rw [QRegister.concat_apply_left]; change ((QRegister.singleton anc).concat rRest h_ar) _ = anc
    rw [QRegister.concat_apply_left]; rfl
  have hpost_a : restrictToZeroAncilla post (QRegister.singleton anc) = post := by
    rw [← hwire]; exact restrictToZeroAncilla_absorb_singleton M_cq rAll _
  have hcol :
      (((post.qAssign T_anc).qAssign (rTA.embedUnitary U_body)).qAssign C_and) =
        restrictToZeroAncilla (post.qAssign (rTarget.embedUnitary U_eff)) rAll := by
    have hdisj_all : rTarget.DisjointWires rAll :=
      disjoint_concat_right h_scr_c (disjoint_concat_right h_ar h_ta h_tr) h_tc
    have hswap : (post.qAssign T_anc).qAssign (rTA.embedUnitary U_body) =
        (post.qAssign (rTarget.embedUnitary U_eff)).qAssign T_anc := by
      have hadj : (rTA.embedUnitary U_body).1ᴴ * (T_anc.1ᴴ * P_a) =
          T_anc.1ᴴ * ((rTarget.embedUnitary U_eff).1ᴴ * P_a) := by
        have h := congrArg Matrix.conjTranspose hconj
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPaH, Matrix.mul_assoc,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPaH, Matrix.mul_assoc] at h
        exact h
      funext σ; apply Subtype.ext
      rw [← hpost_a]
      simp only [CQAssertion.qAssign_apply, restrictToZeroAncilla_coe, Observable.conj_coe,
        Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
      exact congrArg (fun X ↦ HermitianMat.conj X (post σ).1) hadj
    have hUeff_a : restrictToZeroAncilla (post.qAssign (rTarget.embedUnitary U_eff))
        (QRegister.singleton anc) = post.qAssign (rTarget.embedUnitary U_eff) := by
      have hPa_Ue : P_a * (rTarget.embedUnitary U_eff).1ᴴ = (rTarget.embedUnitary U_eff).1ᴴ * P_a := by
        rw [QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose]
        exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton anc) rTarget
          (by rw [QRegister.disjoint_iff]; intro i j; exact (h_ta.ne j i).symm)
          (compProj 0) U_eff.1ᴴ
      funext σ; apply Subtype.ext
      simp only [post, M_cq, restrictToZeroAncilla_coe, CQAssertion.qAssign_apply,
        Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        HermitianMat.conj_conj]
      exact congrArg (fun X ↦ HermitianMat.conj X M.1) (by
        change P_a * ((rTarget.embedUnitary U_eff).1ᴴ * P_all) =
          (rTarget.embedUnitary U_eff).1ᴴ * P_all
        rw [← Matrix.mul_assoc, hPa_Ue, Matrix.mul_assoc, hPa_all])
    have hTC_adj : C_and.1ᴴ * (T_anc.1ᴴ * P_a) = P_a := by
      have h := congrArg Matrix.conjTranspose
        (projector_zero_mul_toffoli_mul_andCompute c₁ c₂ anc hc₁₂ hc₁a hc₂a)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPaH] at h
      exact h
    have hres_eq : restrictToZeroAncilla (post.qAssign (rTarget.embedUnitary U_eff)) rAll =
        post.qAssign (rTarget.embedUnitary U_eff) := by
      have hPa_Ue : P_all * (rTarget.embedUnitary U_eff).1ᴴ = (rTarget.embedUnitary U_eff).1ᴴ * P_all := by
        rw [QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose]
        exact QRegister.embedMatrix_comm_of_disjoint rAll rTarget hdisj_all.symm (compProj 0) U_eff.1ᴴ
      funext σ; apply Subtype.ext
      simp only [post, M_cq, restrictToZeroAncilla_coe, CQAssertion.qAssign_apply,
        Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        HermitianMat.conj_conj]
      exact congrArg (fun X ↦ HermitianMat.conj X M.1) (by
        change P_all * ((rTarget.embedUnitary U_eff).1ᴴ * P_all) =
          (rTarget.embedUnitary U_eff).1ᴴ * P_all
        rw [← Matrix.mul_assoc, hPa_Ue, Matrix.mul_assoc, QRegister.basisOutcomeProjector_mul_self rAll 0])
    have hcol_aux : ∀ Q : CQAssertion (Store Var) (2 ^ n),
        restrictToZeroAncilla Q (QRegister.singleton anc) = Q →
        ((Q.qAssign T_anc).qAssign C_and) = Q := by
      intro Q hQa
      funext σ; apply Subtype.ext
      have h1 : (((Q.qAssign T_anc).qAssign C_and) σ).1 =
          ((((restrictToZeroAncilla Q (QRegister.singleton anc)).qAssign T_anc).qAssign C_and) σ).1 :=
        congrArg (fun R : CQAssertion (Store Var) (2 ^ n) ↦ (((R.qAssign T_anc).qAssign C_and) σ).1) hQa.symm
      rw [h1]
      simp only [CQAssertion.qAssign_apply, restrictToZeroAncilla_coe, Observable.conj_coe,
        Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
      rw [hTC_adj]
      have h2 : (restrictToZeroAncilla Q (QRegister.singleton anc) σ).1 = (Q σ).1 :=
        congrArg (fun R : CQAssertion (Store Var) (2 ^ n) ↦ (R σ).1) hQa
      simpa only [restrictToZeroAncilla_coe, Observable.conj_coe] using h2
    rw [hswap, hres_eq]
    exact hcol_aux _ hUeff_a
  rw [← expect_wp]
  refine andBracket_calc V_emb (rCat.embedUnitary V⁻¹) C_and T_anc
    (rTA.embedUnitary U_body) (rTarget.embedUnitary U_eff) body.compile
    (DynamicCircuit.andUncompute v c₁ c₂ anc hc₁₂).compile
    _ post _ Δ hcol
    (by
      have h := DynamicCircuit.qAssign_toffoli_clean_post_le_wp_andUncompute_of_update_eq
        v c₁ c₂ anc hc₁₂ hc₁a hc₂a post (fun _ _ ↦ rfl)
      rw [hpost_a] at h
      exact h)
    (fun Δ' ↦ by
      let post_b : CQAssertion (Store Var) (2 ^ n) :=
        restrictToZeroAncilla (fun _ : Store Var ↦ M_b) rRC
      have hL_b : restrictToZeroAncilla (post_b.qAssign (rTA.embedUnitary U_body)) rRC =
          (post.qAssign T_anc).qAssign (rTA.embedUnitary U_body) := by
        rw [show post_b = post.qAssign T_anc from hMb_rc]
        exact hbody_pre
      have hb := hbody V hV M_b Δ'
      have hwb : expect Δ'
          (restrictToZeroAncilla (post_b.qAssign (rTA.embedUnitary U_body)) rRC) ≤
          expect Δ' (wp (.qSeq (.qAssign V_emb) (.qSeq body.compile (.qAssign (rCat.embedUnitary V⁻¹))))
            post_b) := by
        rw [expect_wp]
        exact hb
      exact expect_congr_le hwb hL_b (congrArg _ hMb_rc))
    (fun Θ ↦ by
      simp only [wp, CQAssertion.qAssign_qAssign]
      exact congrArg Θ.qAssign (Subtype.ext hC_V.symm))
    ((wp_andUncompute_comm_embed v c₁ c₂ anc hc₁₂ hc₁a hc₂a rCat
      (by rintro ⟨j, hj⟩; exact h_tc.ne i₁ j hj.symm)
      (by rintro ⟨j, hj⟩; exact h_tc.ne i₂ j hj.symm)
      (by rintro ⟨j, hj⟩; exact h_ac.ne 0 j hj.symm) V⁻¹ post).symm)
    (fun Θ ↦ by
      simp only [QuantumComputation.THC.andBracket, DynamicCircuit.compile_seq,
        DynamicCircuit.andCompute, DynamicCircuit.compile_circuit, wp_qSeq, wp_circuit_compile]
      rfl)

/-! ## Section 2: `orbitalReflectDeintUnitary` Hermiticity & Involutivity -/

/-- Exact controlled deinterleaved orbital reflection unitary on
`rSys ⊕ ({ctrl} ⊕ rAddr) ⊕ {rSigma}`:
- `ctrl = 0`: `1`
- `ctrl = 1`: `S^{rSigma} * V(idx) * Z_0 * V(idx)ᴴ * S^{rSigma}`! -/
noncomputable def orbitalReflectDeintUnitary {N : ℕ} (hN : 0 < N)
    (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    Unitary (2 ^ ((2 * N + (1 + bAddr)) + 1)) :=
  blockDiagUnitary fun s : BitAssignment 1 ↦
    let S : Unitary (2 ^ (2 * N)) :=
      if s 0 = 1 then (spinSwapCirc N N le_rfl).eval else 1
    let S_full : Unitary (2 ^ (2 * N + (1 + bAddr))) :=
      (QRegister.block 0 (2 * N) (by omega) :
        QRegister (2 * N) (2 * N + (1 + bAddr))).embedUnitary S
    let V := ctrlGivensSweepUnitary hN w bAddr K angFn
    let Z0 : Unitary (2 ^ (2 * N + (1 + bAddr))) :=
      (QRegister.pair (Fin.castAdd (1 + bAddr) ⟨0, by omega⟩)
        (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0))
        (by intro h; have := congrArg Fin.val h
            simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)).embedUnitary
        (czCirc (0 : Wire 2) 1 (by decide)).eval
    S_full * (V * (Z0 * (star V * S_full)))

private theorem unitary_herm_of_sq_eq_one {d : ℕ} (U : Unitary d)
    (hsq : U.1 * U.1 = 1) : U.1ᴴ = U.1 := by
  have hunit : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
  calc U.1ᴴ = U.1ᴴ * (U.1 * U.1) := by rw [hsq, Matrix.mul_one]
    _ = (U.1ᴴ * U.1) * U.1 := (Matrix.mul_assoc _ _ _).symm
    _ = U.1 := by rw [hunit, Matrix.one_mul]

theorem spinSwapCirc_sq_eq_one (N : ℕ) :
    (spinSwapCirc N N le_rfl).eval.1 * (spinSwapCirc N N le_rfl).eval.1 = 1 := by
  apply matrix_ext_ket; intro γ
  rw [← Matrix.mulVec_mulVec, ket_spinSwapCirc, ket_spinSwapCirc, Matrix.one_mulVec]
  congr 1; funext q
  have hq_lt : q.val < 2 * N := q.isLt
  by_cases hq : q.val < N
  · have h1 : ¬((⟨N + q.val, by omega⟩ : Fin (2 * N)).val < N) := by simp
    have h2 : N ≤ (⟨N + q.val, by omega⟩ : Fin (2 * N)).val ∧
        (⟨N + q.val, by omega⟩ : Fin (2 * N)).val < N + N := by simp; omega
    rw [dite_eq_left hq, dite_eq_right h1, dite_eq_left h2]
    exact congrArg γ (Fin.ext (by simp))
  · have h1 : (⟨q.val - N, by omega⟩ : Fin (2 * N)).val < N := by simp; omega
    have h2 : N ≤ q.val ∧ q.val < N + N := by omega
    rw [dite_eq_right hq, dite_eq_left h2, dite_eq_left h1]
    exact congrArg γ (Fin.ext (by simp; omega))

theorem orbitalReflectDeintUnitary_hermitian {N : ℕ} (hN : 0 < N)
    (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    (orbitalReflectDeintUnitary hN w bAddr K angFn).1ᴴ =
      (orbitalReflectDeintUnitary hN w bAddr K angFn).1 := by
  unfold orbitalReflectDeintUnitary
  rw [blockDiagUnitary_conjTranspose]
  refine congrArg (Subtype.val ∘ blockDiagUnitary) (funext fun s ↦ ?_)
  dsimp only
  let rBlk : QRegister (2 * N) (2 * N + (1 + bAddr)) := QRegister.block 0 (2 * N) (by omega)
  let S : Unitary (2 ^ (2 * N)) := if s 0 = 1 then (spinSwapCirc N N le_rfl).eval else 1
  have hS_herm : S.1ᴴ = S.1 := by
    dsimp only [S]; split_ifs
    · exact unitary_herm_of_sq_eq_one _ (spinSwapCirc_sq_eq_one N)
    · simp
  have hSf_star : star (rBlk.embedUnitary S) = rBlk.embedUnitary S := by
    apply Subtype.ext
    rw [show (star (rBlk.embedUnitary S)).1 = (rBlk.embedUnitary S).1ᴴ from rfl,
      QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose, hS_herm]
  let rZ : QRegister 2 (2 * N + (1 + bAddr)) :=
    QRegister.pair (Fin.castAdd (1 + bAddr) ⟨0, by omega⟩)
      (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0))
      (by intro h; have := congrArg Fin.val h
          simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)
  have hZ0_herm : (czCirc (0 : Wire 2) 1 (by decide)).eval.1ᴴ =
      (czCirc (0 : Wire 2) 1 (by decide)).eval.1 :=
    unitary_herm_of_sq_eq_one _ (by
      apply matrix_ext_ket; intro γ
      rw [← Matrix.mulVec_mulVec, ket_czCirc, Matrix.mulVec_smul, ket_czCirc,
        Matrix.one_mulVec, smul_smul]
      split_ifs <;> simp)
  have hZ0_star : star (rZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval) =
      rZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval := by
    apply Subtype.ext
    rw [show (star (rZ.embedUnitary _)).1 = (rZ.embedUnitary _).1ᴴ from rfl,
      QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose, hZ0_herm]
  change star (rBlk.embedUnitary S * (ctrlGivensSweepUnitary hN w bAddr K angFn *
      (rZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval *
        (star (ctrlGivensSweepUnitary hN w bAddr K angFn) * rBlk.embedUnitary S)))) =
    rBlk.embedUnitary S * (ctrlGivensSweepUnitary hN w bAddr K angFn *
      (rZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval *
        (star (ctrlGivensSweepUnitary hN w bAddr K angFn) * rBlk.embedUnitary S)))
  simp only [star_mul, star_star, hSf_star, hZ0_star, mul_assoc]

theorem orbitalReflectDeintUnitary_involutory {N : ℕ} (hN : 0 < N)
    (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    orbitalReflectDeintUnitary hN w bAddr K angFn *
      orbitalReflectDeintUnitary hN w bAddr K angFn = 1 := by
  apply Subtype.ext
  have hh := orbitalReflectDeintUnitary_hermitian hN w bAddr K angFn
  change (orbitalReflectDeintUnitary hN w bAddr K angFn).1 *
    (orbitalReflectDeintUnitary hN w bAddr K angFn).1 = 1
  conv_lhs => arg 1; rw [← hh]
  simpa [Matrix.star_eq_conjTranspose] using (orbitalReflectDeintUnitary hN w bAddr K angFn).2.1

end QuantumComputation.THC
