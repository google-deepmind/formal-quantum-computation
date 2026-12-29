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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Prepare
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareAlias
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectDone
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriDecodeComplete
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriDecodeExact

/-!
# Complete `PREPARE` Building Blocks (`mcAndApply_phaseKick_cat`, `aaPrepUnitary`, `prepAADyn_cat`)

1. `mcPhaseKickUnitary` + `mcAndApply_phaseKick_cat`: exact recursive catalytic lift of
   `mcAndApply` applying `exp(2πi k / 2^bCat)` iff ALL `w` bits of `rIn` are `1`
   (`4 * (w - 1) + 4 * (bCat - 1)` `T`, `0` `TOFF`, `0` error).
2. `aaPrepUnitary` + `prepAADyn_cat` + `aaPrepUnitary_apply_zero`: exact 1-step phase-gradient AA.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Multi-Controlled Phase Kickback (`mcAndApply_phaseKick_cat`) -/

/-- Unitary applying phase `exp(2πi k / 2^bCat)` iff ALL `w` bits of `rIn` are `1`. -/
noncomputable def mcPhaseKickUnitary (bCat k w : ℕ) : Unitary (2 ^ w) :=
  let φ : ℂ := Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))
  let d : Fin (2 ^ w) → ℂ := fun i ↦ if ∀ j : Fin w, basisBits w i j = 1 then φ else 1
  have hnorm : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [show (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) =
      ((2 * π * (k : ℝ) / (2 ^ bCat : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul : ∀ i : Fin (2 ^ w), star (d i) * d i = 1 := fun i ↦ by
    dsimp only [d]; split_ifs
    · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hnorm]; norm_num
    · simp
  have hmul' : ∀ i : Fin (2 ^ w), d i * star (d i) = 1 := fun i ↦ by
    rw [mul_comm]; exact hmul i
  ⟨Matrix.diagonal d, by
    constructor
    · ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simpa [Matrix.diagonal_apply] using hmul i
      · simp [Matrix.diagonal_apply, hij]
    · ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simpa [Matrix.diagonal_apply] using hmul' i
      · simp [Matrix.diagonal_apply, hij]⟩

theorem mcPhaseKickUnitary_mulVec_ket (bCat k w : ℕ) (γ : BitAssignment w) :
    (mcPhaseKickUnitary bCat k w).1 *ᵥ ket γ =
      (if ∀ j : Fin w, γ j = 1 then
        Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))
       else 1) • ket γ := by
  ext row
  simp only [mcPhaseKickUnitary, Matrix.mulVec_diagonal, ket, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases hr : row = (basisBits w).symm γ
  · subst hr; simp [Equiv.apply_symm_apply]
  · simp [hr]

theorem phaseKick1Unitary_eq_mcPhaseKick1 (bCat k : ℕ) :
    phaseKick1Unitary bCat k = mcPhaseKickUnitary bCat k 1 := by
  apply Subtype.ext; ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hb0 : ∀ q : Fin 1, basisBits 1 0 q = 0 := fun q ↦ by
    fin_cases q; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
  have hb1 : ∀ q : Fin 1, basisBits 1 1 q = 1 := fun q ↦ by
    fin_cases q; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [phaseKick1Unitary, mcPhaseKickUnitary, Matrix.diagonal_apply, hb0, hb1,
      show (0 : ZMod 2) ≠ 1 by decide]
  congr 1; ring

/-- Generic `hconj` for lifting a phase-kickback unitary across `TOFF(rTarget i₁, rTarget i₂, anc)`. -/
private theorem toff_conj_mcPhaseKick {n k : ℕ} (rTarget : QRegister k n) (anc : Wire n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (i₁ i₂ : Wire k) (h₁₂ : i₁ ≠ i₂)
    (P : BitAssignment (k + 1) → Prop) [DecidablePred P]
    (Q : BitAssignment k → Prop) [DecidablePred Q]
    (hPQ : ∀ β : BitAssignment n, β anc = 0 →
      (P (fun i ↦ Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂))
        ((rTarget.concat (QRegister.singleton anc) h_ta) i)) ↔
      Q (fun i ↦ β (rTarget i))))
    (φ : ℂ) (U_body : Unitary (2 ^ (k + 1))) (U_eff : Unitary (2 ^ k))
    (hUb : ∀ γ, U_body.1 *ᵥ ket γ = (if P γ then φ else 1) • ket γ)
    (hUe : ∀ γ, U_eff.1 *ᵥ ket γ = (if Q γ then φ else 1) • ket γ) :
    (QRegister.singleton anc).basisOutcomeProjector 0 *
      (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂)
        (by simpa [QRegister.singleton_apply] using h_ta.ne i₁ 0)
        (by simpa [QRegister.singleton_apply] using h_ta.ne i₂ 0)).eval.1 *
      ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 =
    (QRegister.singleton anc).basisOutcomeProjector 0 *
      (rTarget.embedUnitary U_eff).1 *
      (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂)
        (by simpa [QRegister.singleton_apply] using h_ta.ne i₁ 0)
        (by simpa [QRegister.singleton_apply] using h_ta.ne i₂ 0)).eval.1 := by
  let rTA := rTarget.concat (QRegister.singleton anc) h_ta
  let T := (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
    (rTarget.wires.injective.ne h₁₂)
    (by simpa [QRegister.singleton_apply] using h_ta.ne i₁ 0)
    (by simpa [QRegister.singleton_apply] using h_ta.ne i₂ 0)).eval.1
  let Pa := (QRegister.singleton anc).basisOutcomeProjector 0
  have hdiag_e : ∀ {m : ℕ} (r : QRegister m n) (U : Unitary (2 ^ m))
      (R : BitAssignment m → Prop) [DecidablePred R]
      (_hU : ∀ γ, U.1 *ᵥ ket γ = (if R γ then φ else 1) • ket γ) (β : BitAssignment n),
      (r.embedUnitary U).1 *ᵥ ket β = (if R (fun i ↦ β (r i)) then φ else 1) • ket β := by
    intro m r U R _ hU β
    change r.embedMatrix U.1 *ᵥ ket β = _
    rw [embedMatrix_mulVec_ket]
    have hentry : ∀ l : Fin (2 ^ m),
        U.1 l (localIdx r β) = (if R (fun i ↦ β (r i)) then φ else 1) *
          if l = localIdx r β then 1 else 0 := fun l ↦ by
      have h1 := congrFun (hU (basisBits m (localIdx r β))) l
      have hloc_eq : basisBits m (localIdx r β) = fun i ↦ β (r i) :=
        Equiv.apply_symm_apply (basisBits m) _
      rw [hloc_eq] at h1
      have hL : (U.1 *ᵥ ket (fun i ↦ β (r i))) l = U.1 l (localIdx r β) := by
        change (∑ c, U.1 l c * ket (fun i ↦ β (r i)) c) = _
        have hke : ∀ c, ket (fun i ↦ β (r i)) c = if c = localIdx r β then 1 else 0 := fun c ↦ by
          simp [ket, Pi.single_apply, eq_comm]
        simp_rw [hke, mul_ite, mul_one, mul_zero]; simp
      rw [← hL, h1]
      simp [ket, Pi.single_apply]
    simp_rw [hentry, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hw : writeReg β r (basisBits m (localIdx r β)) = β := by
      funext idx
      by_cases hm : idx ∈ Set.range r.wires
      · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
        exact congrFun (Equiv.apply_symm_apply (basisBits m) _) j
      · exact writeReg_apply_of_not_mem _ _ _ _ hm
    rw [hw]
  have hPa_ket : ∀ β : BitAssignment n,
      Pa *ᵥ ket β = (if β anc = 0 then (1 : ℂ) else 0) • ket β := fun β ↦ by
    change (QRegister.singleton anc).embedMatrix (compProj 0) *ᵥ ket β = _
    rw [embedMatrix_mulVec_ket]
    have h0 : ∀ l : Fin 2, compProj 0 l (localIdx (QRegister.singleton anc) β) =
        if l = 0 ∧ β anc = 0 then 1 else 0 := fun l ↦ by
      have hloc : localIdx (QRegister.singleton anc) β = if β anc = 0 then 0 else 1 := by
        apply (basisBits 1).injective; funext i; fin_cases i
        have h1 : basisBits 1 (localIdx (QRegister.singleton anc) β) 0 = β anc :=
          congrFun (Equiv.apply_symm_apply (basisBits 1) _) 0
        change basisBits 1 (localIdx (QRegister.singleton anc) β) 0 = _
        rw [h1]
        rcases bit_cases (β anc) with h | h <;>
          (apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, h]; rfl)
      rw [hloc]
      fin_cases l <;> rcases bit_cases (β anc) with h | h <;> simp [compProj, h]
    simp_rw [h0, ite_smul, one_smul, zero_smul]
    by_cases hβ : β anc = 0
    · simp only [hβ, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_smul]
      congr 1; funext idx
      by_cases hm : idx = anc
      · rw [hm]
        exact (writeReg_apply_reg β (QRegister.singleton anc) (basisBits 1 0) 0).trans (by
          apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, hβ]; rfl)
      · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨j, hj⟩; fin_cases j; exact hm hj.symm)
    · simp [hβ]
  apply matrix_ext_ket; intro β
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdiag_e rTA U_body P hUb β, Matrix.mulVec_smul, ket_TOFF, Matrix.mulVec_smul, hPa_ket]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ket_TOFF, hdiag_e rTarget U_eff Q hUe, Matrix.mulVec_smul, hPa_ket]
  -- Wait: on `rTarget`, `TOFF` doesn't change `rTarget`, and on `anc = 0`, `Pa` kills `β (rTarget i₁) * β (rTarget i₂) ≠ 0`!
  -- Wait: `Pa * T * U_body` applies `U_body` BEFORE `T`, so `U_body` sees `anc` BEFORE `T`!
  -- In `SelectTop.RealizesCatalyticSubroutine.andBracket`:
  -- `Pa * T * U_body = Pa * U_eff * T`.
  -- So `Pa` enforces `anc = β i₁ * β i₂` BEFORE `T` (i.e. `U_body` sees `anc = β i₁ * β i₂`, which is `T (β|_{anc=0})`)!
  let β' := Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂))
  have hβ'_anc : β' anc = 0 ↔ β anc = β (rTarget i₁) * β (rTarget i₂) := by
    dsimp only [β']; rw [Function.update_self]
    constructor
    · intro h
      have := congrArg (· + β (rTarget i₁) * β (rTarget i₂)) h
      simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
      exact this
    · intro h; rw [h, CharTwo.add_self_eq_zero]
  have hTβ'_eq : ∀ i : Fin k, β' (rTarget i) = β (rTarget i) := fun i ↦
    Function.update_of_ne (by simpa [QRegister.singleton_apply] using h_ta.ne i 0) _ _
  have hβ_eq_upd : β = Function.update β' anc (β' anc + β' (rTarget i₁) * β' (rTarget i₂)) := by
    funext idx
    by_cases h : idx = anc
    · rw [h]
      simp only [β', Function.update_self,
        Function.update_of_ne (by simpa [QRegister.singleton_apply] using h_ta.ne i₁ 0),
        Function.update_of_ne (by simpa [QRegister.singleton_apply] using h_ta.ne i₂ 0),
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [β', Function.update_of_ne h]
  rw [smul_smul, smul_smul]
  by_cases ha : β' anc = 0
  · have hite : (if Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂)) anc = 0
        then (1 : ℂ) else 0) = 1 := if_pos ha
    rw [hite, mul_one, mul_one]
    have hiff := hPQ β' ha
    have hrew := hβ_eq_upd
    rw [show (fun i ↦ Function.update β' anc (β' anc + β' (rTarget i₁) * β' (rTarget i₂)) (rTA i)) =
          fun i ↦ β (rTA i) by funext i; exact congrFun hrew.symm (rTA i)] at hiff
    have hiff' : P (fun i ↦ β (rTA i)) ↔ Q (fun i ↦ β' (rTarget i)) := hiff
    have hqeq : (fun i ↦ β' (rTarget i)) = fun i ↦ β (rTarget i) := funext hTβ'_eq
    exact congrArg (fun c : ℂ ↦ c • ket β') (if_congr hiff' rfl rfl)
  · have hite : (if Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂)) anc = 0
        then (1 : ℂ) else 0) = 0 := if_neg ha
    rw [hite, mul_zero, mul_zero]

/-- Exact recursive catalytic lift of `mcAndApply` when `body` realizes `phaseKick1Unitary bCat k`. -/
theorem mcAndApply_phaseKick_cat {Var : Type} [DecidableEq Var] {n bCat : ℕ} (v : Var) (k : ℕ)
    (rCat rMask : QRegister bCat n) (rCatAnc : QRegister (bCat - 1) n)
    (h_mc : rMask.DisjointWires rCat) (h_mp : rMask.DisjointWires rCatAnc)
    (h_cp : rCat.DisjointWires rCatAnc) :
    let pkBody : Wire n → DynamicCircuit Var n := fun q ↦
      if h : (∀ j : Fin bCat, q ≠ rCat j) ∧
             (∀ j : Fin bCat, q ≠ rMask j) ∧
             (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
        phaseKickConstDyn v k q rCat rMask rCatAnc
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
          h_mc h_mp h_cp
      else .identity
    ∀ (w : ℕ) (rIn : QRegister w n) (rAnc : QRegister (w - 1) n) (fb : Wire n)
      (h_ia : rIn.DisjointWires rAnc)
      (h_ic : rIn.DisjointWires rCat) (h_im : rIn.DisjointWires rMask)
      (h_ip : rIn.DisjointWires rCatAnc)
      (h_ac : rAnc.DisjointWires rCat) (h_am : rAnc.DisjointWires rMask)
      (h_ap : rAnc.DisjointWires rCatAnc)
      (h_fc : (QRegister.singleton fb).DisjointWires rCat)
      (h_fm : (QRegister.singleton fb).DisjointWires rMask)
      (h_fp : (QRegister.singleton fb).DisjointWires rCatAnc),
      let rPool := rMask.concat rCatAnc h_mp
      let rScr := rAnc.concat rPool (disjoint_concat_right h_mp h_am h_ap)
      let hsc : rScr.DisjointWires rCat :=
        disjoint_concat_left _ h_ac (disjoint_concat_left h_mp h_mc h_cp.symm)
      let hdisj : rIn.DisjointWires (rScr.concat rCat hsc) :=
        disjoint_concat_right hsc
          (disjoint_concat_right _ h_ia (disjoint_concat_right h_mp h_im h_ip))
          h_ic
      1 ≤ w →
      RealizesCatalyticSubroutine rIn rScr rCat hsc hdisj
        (mcPhaseKickUnitary bCat k w)
        (mcAndApply v pkBody w rIn rAnc h_ia fb).compile := by
  intro pkBody w
  induction w with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro rIn rAnc fb h_ia h_ic h_im h_ip h_ac h_am h_ap h_fc h_fm h_fp
        rPool rScr hsc hdisj _
      have hcond : (∀ j : Fin bCat, rIn 0 ≠ rCat j) ∧
                   (∀ j : Fin bCat, rIn 0 ≠ rMask j) ∧
                   (∀ j : Fin (bCat - 1), rIn 0 ≠ rCatAnc j) :=
        ⟨fun j ↦ h_ic.ne 0 j, fun j ↦ h_im.ne 0 j, fun j ↦ h_ip.ne 0 j⟩
      have hpk_eq : pkBody (rIn 0) =
          phaseKickConstDyn v k (rIn 0) rCat rMask rCatAnc
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.1 j)
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.1 j)
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.2 j)
            h_mc h_mp h_cp := dif_pos hcond
      change RealizesCatalyticSubroutine rIn rScr rCat hsc hdisj
        (mcPhaseKickUnitary bCat k 1) (pkBody (rIn 0)).compile
      rw [hpk_eq]
      have hraw := phaseKickConstDyn_cat (Var := Var) v k (rIn 0) rCat rMask rCatAnc
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.1 j)
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.1 j)
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.2 j)
        h_mc h_mp h_cp
      have hsub := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left h_mp h_mc h_cp.symm) hsc
        (disjoint_concat_right hsc
          (disjoint_concat_right _
            (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_ia.ne 0 j)
            (disjoint_concat_right h_mp
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_im.ne 0 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_ip.ne 0 j)))
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_ic.ne 0 j))
        (fun i ↦ ⟨Fin.natAdd (0 + 1 - 1) i, by rw [QRegister.concat_apply_right]⟩)
        hraw
      have htar := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := hdisj)
        (QRegister.singleton (0 : Wire 1)) (fun i ↦ by fin_cases i; rfl) hsub
      have hwhole : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by
        ext i; fin_cases i; rfl
      rw [hwhole, QRegister.whole_embedUnitary, phaseKick1Unitary_eq_mcPhaseKick1] at htar
      exact htar
    | succ m' =>
      cases m' with
      | zero =>
        intro rIn rAnc fb h_ia h_ic h_im h_ip h_ac h_am h_ap h_fc h_fm h_fp
          rPool rScr hsc hdisj _
        let a0 : Wire n := rAnc 0
        have hcond : (∀ j : Fin bCat, a0 ≠ rCat j) ∧
                     (∀ j : Fin bCat, a0 ≠ rMask j) ∧
                     (∀ j : Fin (bCat - 1), a0 ≠ rCatAnc j) :=
          ⟨fun j ↦ h_ac.ne 0 j, fun j ↦ h_am.ne 0 j, fun j ↦ h_ap.ne 0 j⟩
        have hpk_eq : pkBody a0 =
            phaseKickConstDyn v k a0 rCat rMask rCatAnc
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.1 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.1 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.2 j)
              h_mc h_mp h_cp := dif_pos hcond
        have hraw := phaseKickConstDyn_cat (Var := Var) v k a0 rCat rMask rCatAnc
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hcond.2.2 j)
          h_mc h_mp h_cp
        have h_ia0 : rIn.DisjointWires (QRegister.singleton a0) := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_ia.ne i 0
        have h_a0_pool : (QRegister.singleton a0).DisjointWires rPool :=
          disjoint_concat_right h_mp
            (by rw [QRegister.disjoint_iff]; intro i j; exact h_am.ne 0 j)
            (by rw [QRegister.disjoint_iff]; intro i j; exact h_ap.ne 0 j)
        have h_a0_cat : (QRegister.singleton a0).DisjointWires rCat := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_ac.ne 0 j
        have h_p_c : rPool.DisjointWires rCat :=
          disjoint_concat_left h_mp h_mc h_cp.symm
        have h_in_p : rIn.DisjointWires rPool :=
          disjoint_concat_right h_mp h_im h_ip
        have h_ta_all : (rIn.concat (QRegister.singleton a0) h_ia0).DisjointWires (rPool.concat rCat h_p_c) :=
          disjoint_concat_left h_ia0 (disjoint_concat_right h_p_c h_in_p h_ic)
            (disjoint_concat_right h_p_c h_a0_pool h_a0_cat)
        let rE : QRegister 1 (2 + 1) := QRegister.singleton (Fin.natAdd 2 0)
        have hbody := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_ta_all) rE
          (fun i ↦ by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            change a0 = (rIn.concat (QRegister.singleton a0) h_ia0) (Fin.natAdd 2 0)
            rw [QRegister.concat_apply_right]; rfl) hraw
        have hconj2 := toff_conj_mcPhaseKick rIn a0 h_ia0 (0 : Wire 2) 1 (by decide)
          (fun γ ↦ γ (Fin.natAdd 2 0) = 1)
          (fun γ ↦ ∀ j : Fin 2, γ j = 1)
          (fun β hβ0 ↦ by
            have hanc_val : (rIn.concat (QRegister.singleton a0) h_ia0) (Fin.natAdd 2 0) = a0 := by
              rw [QRegister.concat_apply_right]; rfl
            change Function.update β a0 (β a0 + β (rIn 0) * β (rIn 1))
                ((rIn.concat (QRegister.singleton a0) h_ia0) (Fin.natAdd 2 0)) = 1 ↔
              ∀ j : Fin 2, β (rIn j) = 1
            rw [hanc_val, Function.update_self, hβ0, zero_add]
            have hbit : ∀ x y : ZMod 2, x * y = 1 ↔ x = 1 ∧ y = 1 := fun x y ↦ by
              rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide
            rw [hbit]
            exact ⟨fun h j ↦ by fin_cases j; exact h.1; exact h.2, fun h ↦ ⟨h 0, h 1⟩⟩)
          (Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)))
          (rE.embedUnitary (phaseKick1Unitary bCat k))
          (mcPhaseKickUnitary bCat k 2)
          (fun γ ↦ by
            rw [show rE = QRegister.singleton (Fin.natAdd 2 0) from rfl]
            change (QRegister.singleton (Fin.natAdd 2 0)).embedMatrix (phaseKick1Unitary bCat k).1 *ᵥ ket γ = _
            rw [embedMatrix_mulVec_ket]
            have hloc : localIdx (QRegister.singleton (Fin.natAdd 2 0)) γ =
                if γ (Fin.natAdd 2 0) = 0 then 0 else 1 := by
              apply (basisBits 1).injective; funext i; fin_cases i
              have h1 : basisBits 1 (localIdx (QRegister.singleton (Fin.natAdd 2 0)) γ) 0 = γ (Fin.natAdd 2 0) :=
                congrFun (Equiv.apply_symm_apply (basisBits 1) _) 0
              change basisBits 1 (localIdx (QRegister.singleton (Fin.natAdd 2 0)) γ) 0 = _
              rw [h1]
              rcases bit_cases (γ (Fin.natAdd 2 0)) with h | h
              · simp only [h, ite_true]; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
              · simp only [h, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
                apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
            have hval_diag : (phaseKick1Unitary bCat k).1 =
                Matrix.diagonal fun i : Fin 2 ↦
                  if i = 0 then 1 else Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) := by
              ext a b; fin_cases a <;> fin_cases b <;>
                simp [phaseKick1Unitary, Matrix.diagonal_apply]
              exact congrArg Complex.exp (by ring)
            have hval : ∀ l : Fin 2,
                (phaseKick1Unitary bCat k).1 l (localIdx (QRegister.singleton (Fin.natAdd 2 0)) γ) =
                (if γ (Fin.natAdd 2 0) = 1 then
                  Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) else 1) *
                if l = localIdx (QRegister.singleton (Fin.natAdd 2 0)) γ then 1 else 0 := fun l ↦ by
              rw [hval_diag, hloc, Matrix.diagonal_apply]
              rcases bit_cases (γ (Fin.natAdd 2 0)) with h | h <;> rw [h] <;> fin_cases l <;>
                simp [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
            simp_rw [hval, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            have hw : writeReg γ (QRegister.singleton (Fin.natAdd 2 0))
                (basisBits 1 (localIdx (QRegister.singleton (Fin.natAdd 2 0)) γ)) = γ := funext fun idx ↦ by
              by_cases hm : idx = (Fin.natAdd 2 (0 : Fin 1) : Wire 3)
              · rw [hm]
                refine (writeReg_apply_reg γ (QRegister.singleton (Fin.natAdd 2 (0 : Fin 1))) _ 0).trans ?_
                rw [hloc]
                rcases bit_cases (γ (Fin.natAdd 2 0)) with h | h
                · simp only [h, ite_true]; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
                · simp only [h, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
                  apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
              · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨j, hj⟩; fin_cases j; exact hm hj.symm)
            rw [hw])
          (mcPhaseKickUnitary_mulVec_ket bCat k 2)
        have hbr := RealizesCatalyticSubroutine.andBracket v rIn a0 rPool rCat
          h_ia0 h_p_c h_a0_pool h_a0_cat h_in_p h_ic (0 : Wire 2) 1 (by decide) hbody hconj2
        have hscr_sub := RealizesCatalyticSubroutine.ofSubScratch
          (disjoint_concat_left h_a0_pool h_a0_cat h_p_c) hsc hdisj
          (fun i ↦ Fin.addCases
            (fun i0 ↦ ⟨Fin.castAdd _ 0, by
              cases Subsingleton.elim i0 0
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl⟩)
            (fun j ↦ ⟨Fin.natAdd 1 j, by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) i)
          hbr
        change RealizesCatalyticSubroutine rIn rScr rCat hsc hdisj
          (mcPhaseKickUnitary bCat k 2)
          (andBracket v (rIn 0) (rIn 1) a0 _ _ _ (pkBody a0)).compile
        rw [hpk_eq]
        exact hscr_sub
      | succ m'' =>
        intro rIn rAnc fb h_ia h_ic h_im h_ip h_ac h_am h_ap h_fc h_fm h_fp
          rPool rScr hsc hdisj _
        let a0 : Fin (m'' + 3 - 1) := ⟨0, by omega⟩
        let rIn' : QRegister (m'' + 2) n :=
          { wires := ⟨fun i ↦ if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩,
              fun x y hxy ↦ by
                by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
                · exact Fin.ext (hx.trans hy.symm)
                · simp only [if_pos hx, if_neg hy] at hxy; exact absurd hxy.symm (h_ia.ne _ a0)
                · simp only [if_neg hx, if_pos hy] at hxy; exact absurd hxy (h_ia.ne _ a0)
                · simp only [if_neg hx, if_neg hy] at hxy
                  have hv := congrArg Fin.val (rIn.wires.injective hxy); dsimp at hv
                  exact Fin.ext (by omega)⟩ }
        let rAnc' : QRegister (m'' + 1) n :=
          { wires := ⟨fun i ↦ rAnc ⟨i.val + 1, by omega⟩,
              fun x y hxy ↦ Fin.ext (by
                have := congrArg Fin.val (rAnc.wires.injective hxy); dsimp at this; omega)⟩ }
        have hia' : rIn'.DisjointWires rAnc' := by
          rw [QRegister.disjoint_iff]; intro i j
          change (if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩) ≠ rAnc ⟨j.val + 1, by omega⟩
          by_cases hi : i.val = 0
          · rw [if_pos hi]
            exact rAnc.wires.injective.ne (by intro h; have := congrArg Fin.val h; dsimp [a0] at this; omega)
          · rw [if_neg hi]; exact h_ia.ne _ _
        have h_in'_c : rIn'.DisjointWires rCat := by
          rw [QRegister.disjoint_iff]; intro i j
          change (if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩) ≠ rCat j
          split_ifs
          · exact h_ac.ne a0 j
          · exact h_ic.ne _ j
        have h_in'_m : rIn'.DisjointWires rMask := by
          rw [QRegister.disjoint_iff]; intro i j
          change (if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩) ≠ rMask j
          split_ifs
          · exact h_am.ne a0 j
          · exact h_im.ne _ j
        have h_in'_p : rIn'.DisjointWires rCatAnc := by
          rw [QRegister.disjoint_iff]; intro i j
          change (if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩) ≠ rCatAnc j
          split_ifs
          · exact h_ap.ne a0 j
          · exact h_ip.ne _ j
        have h_a'_c : rAnc'.DisjointWires rCat := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_ac.ne _ j
        have h_a'_m : rAnc'.DisjointWires rMask := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_am.ne _ j
        have h_a'_p : rAnc'.DisjointWires rCatAnc := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_ap.ne _ j
        have hih := ih rIn' rAnc' fb hia' h_in'_c h_in'_m h_in'_p h_a'_c h_a'_m h_a'_p
          h_fc h_fm h_fp (by omega)
        have h_ia0 : rIn.DisjointWires (QRegister.singleton (rAnc a0)) := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_ia.ne i a0
        let rRest := rAnc'.concat rPool (disjoint_concat_right h_mp h_a'_m h_a'_p)
        have h_r_c : rRest.DisjointWires rCat :=
          disjoint_concat_left _ h_a'_c (disjoint_concat_left h_mp h_mc h_cp.symm)
        have h_a0_r : (QRegister.singleton (rAnc a0)).DisjointWires rRest :=
          disjoint_concat_right _
            (by rw [QRegister.disjoint_iff]; intro i j
                exact rAnc.wires.injective.ne (by intro h; have := congrArg Fin.val h; dsimp [a0] at this; omega))
            (disjoint_concat_right h_mp
              (by rw [QRegister.disjoint_iff]; intro i j; exact h_am.ne a0 j)
              (by rw [QRegister.disjoint_iff]; intro i j; exact h_ap.ne a0 j))
        have h_a0_c : (QRegister.singleton (rAnc a0)).DisjointWires rCat := by
          rw [QRegister.disjoint_iff]; intro i j; exact h_ac.ne a0 j
        have h_in_r : rIn.DisjointWires rRest :=
          disjoint_concat_right _
            (by rw [QRegister.disjoint_iff]; intro i j; exact h_ia.ne i _)
            (disjoint_concat_right h_mp h_im h_ip)
        have h_ta_all : (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0).DisjointWires
            (rRest.concat rCat h_r_c) :=
          disjoint_concat_left h_ia0 (disjoint_concat_right h_r_c h_in_r h_ic)
            (disjoint_concat_right h_r_c h_a0_r h_a0_c)
        let rE : QRegister (m'' + 2) (m'' + 3 + 1) :=
          { wires := ⟨fun i ↦ if i.val = 0 then Fin.natAdd (m'' + 3) 0
              else Fin.castAdd 1 ⟨i.val + 1, by omega⟩,
            fun x y hxy ↦ by
              by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
              · exact Fin.ext (hx.trans hy.symm)
              · simp only [if_pos hx, if_neg hy] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
              · simp only [if_neg hx, if_pos hy] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
              · simp only [if_neg hx, if_neg hy] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv
                exact Fin.ext (by omega)⟩ }
        have hE_comp : ∀ i, rIn' i = (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0) (rE i) :=
          fun i ↦ by
            by_cases hi : i.val = 0
            · change (if i.val = 0 then rAnc a0 else _) =
                (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0)
                  (if i.val = 0 then Fin.natAdd (m'' + 3) 0 else _)
              simp only [if_pos hi, QRegister.concat_apply_right]; rfl
            · change (if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩) =
                (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0)
                  (if i.val = 0 then Fin.natAdd (m'' + 3) 0 else Fin.castAdd 1 ⟨i.val + 1, by omega⟩)
              simp only [if_neg hi, QRegister.concat_apply_left]
        have hbody := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_ta_all) rE hE_comp hih
        let φ : ℂ := Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))
        have hUb_ket : ∀ γ : BitAssignment (m'' + 3 + 1),
            (rE.embedUnitary (mcPhaseKickUnitary bCat k (m'' + 2))).1 *ᵥ ket γ =
              (if ∀ j : Fin (m'' + 2), γ (rE j) = 1 then φ else 1) • ket γ := fun γ ↦ by
          change rE.embedMatrix (mcPhaseKickUnitary bCat k (m'' + 2)).1 *ᵥ ket γ = _
          rw [embedMatrix_mulVec_ket]
          have hentry : ∀ l : Fin (2 ^ (m'' + 2)),
              (mcPhaseKickUnitary bCat k (m'' + 2)).1 l (localIdx rE γ) =
              (if ∀ j : Fin (m'' + 2), γ (rE j) = 1 then φ else 1) *
              if l = localIdx rE γ then 1 else 0 := fun l ↦ by
            have h1 := congrFun (mcPhaseKickUnitary_mulVec_ket bCat k (m'' + 2) (fun j ↦ γ (rE j))) l
            have hL : ((mcPhaseKickUnitary bCat k (m'' + 2)).1 *ᵥ ket (fun j ↦ γ (rE j))) l =
                (mcPhaseKickUnitary bCat k (m'' + 2)).1 l (localIdx rE γ) := by
              change (∑ c, _ * ket _ c) = _
              have hke : ∀ c, ket (fun j ↦ γ (rE j)) c = if c = localIdx rE γ then 1 else 0 :=
                fun c ↦ by simp [ket, Pi.single_apply, eq_comm]
              simp_rw [hke, mul_ite, mul_one, mul_zero]; simp
            rw [← hL, h1]
            simp only [Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply]
            rfl
          simp_rw [hentry, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have hw : writeReg γ rE (basisBits (m'' + 2) (localIdx rE γ)) = γ := funext fun idx ↦ by
            by_cases hm : idx ∈ Set.range rE.wires
            · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
              exact congrFun (Equiv.apply_symm_apply (basisBits (m'' + 2)) _) j
            · exact writeReg_apply_of_not_mem _ _ _ _ hm
          rw [hw]
        have h01 : (0 : Fin (m'' + 3)) ≠ 1 := by
          intro h; have := congrArg Fin.val h
          change 0 = 1 % (m'' + 3) at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        have hconj := toff_conj_mcPhaseKick rIn (rAnc a0) h_ia0 0 1 h01
          (fun γ ↦ ∀ j : Fin (m'' + 2), γ (rE j) = 1)
          (fun γ ↦ ∀ j : Fin (m'' + 3), γ j = 1)
          (fun β hβ0 ↦ by
            have hbit : ∀ x y : ZMod 2, x * y = 1 ↔ x = 1 ∧ y = 1 := fun x y ↦ by
              rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide
            constructor
            · intro h j
              by_cases hj0 : j.val = 0
              · have h0 := h ⟨0, by omega⟩
                have he0 : rE ⟨0, by omega⟩ = Fin.natAdd (m'' + 3) 0 := rfl
                have hwa : (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0) (rE ⟨0, by omega⟩) = rAnc a0 := by
                  rw [he0, QRegister.concat_apply_right]; rfl
                dsimp only at h0
                rw [hwa, Function.update_self, hβ0, zero_add, hbit] at h0
                rw [show j = 0 from Fin.ext hj0]; exact h0.1
              · by_cases hj1 : j.val = 1
                · have h0 := h ⟨0, by omega⟩
                  have he0 : rE ⟨0, by omega⟩ = Fin.natAdd (m'' + 3) 0 := rfl
                  have hwa : (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0) (rE ⟨0, by omega⟩) = rAnc a0 := by
                    rw [he0, QRegister.concat_apply_right]; rfl
                  dsimp only at h0
                  rw [hwa, Function.update_self, hβ0, zero_add, hbit] at h0
                  have hj_eq : j = 1 := Fin.ext (by
                    change j.val = 1 % (m'' + 3); rw [Nat.mod_eq_of_lt (by omega)]; exact hj1)
                  rw [hj_eq]; exact h0.2
                · have hj2 : 2 ≤ j.val := by omega
                  have hjj := h ⟨j.val - 1, by omega⟩
                  have hej : rE ⟨j.val - 1, by omega⟩ = Fin.castAdd 1 j := by
                    change (if j.val - 1 = 0 then _ else Fin.castAdd 1 ⟨j.val - 1 + 1, _⟩) = _
                    rw [ite_eq_right (by omega)]; congr 1; apply Fin.ext; dsimp; omega
                  have hwa : (rIn.concat (QRegister.singleton (rAnc a0)) h_ia0) (rE ⟨j.val - 1, by omega⟩) = rIn j := by
                    rw [hej, QRegister.concat_apply_left]
                  dsimp only at hjj
                  rw [hwa, Function.update_of_ne (by simpa [QRegister.singleton_apply] using h_ia0.ne j 0)] at hjj
                  exact hjj
            · intro h j
              by_cases hj0 : j.val = 0
              · have he0 : rE j = Fin.natAdd (m'' + 3) 0 := by
                  change (if j.val = 0 then _ else _) = _; rw [if_pos hj0]
                dsimp only
                rw [he0, QRegister.concat_apply_right]
                change Function.update β (rAnc a0) _ (rAnc a0) = 1
                rw [Function.update_self, hβ0, zero_add, hbit]
                exact ⟨h 0, h 1⟩
              · have hej : rE j = Fin.castAdd 1 ⟨j.val + 1, by omega⟩ := by
                  change (if j.val = 0 then _ else _) = _; rw [if_neg hj0]
                dsimp only
                rw [hej, QRegister.concat_apply_left,
                  Function.update_of_ne (by simpa [QRegister.singleton_apply] using h_ia0.ne _ 0)]
                exact h ⟨j.val + 1, by omega⟩)
          φ (rE.embedUnitary (mcPhaseKickUnitary bCat k (m'' + 2)))
          (mcPhaseKickUnitary bCat k (m'' + 3))
          hUb_ket (mcPhaseKickUnitary_mulVec_ket bCat k (m'' + 3))
        have hbr := RealizesCatalyticSubroutine.andBracket v rIn (rAnc a0) rRest rCat
          h_ia0 h_r_c h_a0_r h_a0_c h_in_r h_ic 0 1 h01 hbody hconj
        have hscr_sub := RealizesCatalyticSubroutine.ofSubScratch
          (disjoint_concat_left h_a0_r h_a0_c h_r_c) hsc hdisj
          (fun i ↦ by
            by_cases hi0 : i.val = 0
            · refine ⟨Fin.castAdd _ ⟨0, by omega⟩, ?_⟩
              have : i = Fin.castAdd _ 0 := Fin.ext hi0
              conv_lhs => rw [this]
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
            · by_cases hi1 : i.val < m'' + 2
              · refine ⟨Fin.castAdd (bCat + (bCat - 1)) ⟨i.val, by omega⟩, ?_⟩
                have : i = Fin.natAdd 1 (Fin.castAdd (bCat + (bCat - 1)) ⟨i.val - 1, by omega⟩) :=
                  Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
                conv_lhs => rw [this]
                rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
                  QRegister.concat_apply_left]
                exact congrArg rAnc.wires (Fin.ext (by dsimp; omega))
              · refine ⟨Fin.natAdd (m'' + 2) ⟨i.val - (m'' + 2), by omega⟩, ?_⟩
                have : i = Fin.natAdd 1 (Fin.natAdd (m'' + 1) ⟨i.val - (m'' + 2), by omega⟩) :=
                  Fin.ext (by simp [Fin.val_natAdd]; omega)
                conv_lhs => rw [this]
                rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
                exact (QRegister.concat_apply_right rAnc rPool _ ⟨i.val - (m'' + 2), by omega⟩).symm)
          hbr
        exact hscr_sub

end QuantumComputation.THC
