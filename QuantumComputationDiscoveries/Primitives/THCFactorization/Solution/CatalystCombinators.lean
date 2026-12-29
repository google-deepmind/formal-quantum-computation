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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.CatalystGivens

/-!
# Catalytic Subroutine Combinators & Exact `phaseKickConstDyn`

Provides:
1. `RealizesCatalyticSubroutine` combinators: `ofCleanSim`, `seq`, `ofSubTarget`, `ofEq`.
2. `phaseKickConstDyn`: exact `4 * (bCat - 1)` `T`, `0` `TOFF`, `0`-error controlled phase kick
   `diag(1, e^{2πi k / 2^bCat})` on a single wire `ctrl` using the `bCat`-qubit phase-gradient
   catalyst (reusing `ctrl` as carry-in when `k % 2^bCat ≠ 0`!).
3. `givensGateInvDyn` / `givensGateInvDyn_cat`: exact inverse catalytic Givens gate (`8*w - 4` `T`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: `RealizesCatalyticSubroutine` Combinators -/

/-- Any `CleanSim` circuit realizes its unitary catalytically (catalyst untouched). -/
theorem RealizesCatalyticSubroutine.ofCleanSim {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n) (rCat : QRegister b n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rTarget.DisjointWires (rScratch.concat rCat hsc))
    (U : Unitary (2 ^ k)) (P : DynamicCircuit Var n)
    (hsim : CleanSim rTarget rScratch U P) :
    RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj U P.compile := by
  have h_tc : rTarget.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j
    have := hdisj.ne i (Fin.natAdd m j)
    simpa [QRegister.concat_apply_right] using this
  have h_ts : rTarget.DisjointWires rScratch := by
    rw [QRegister.disjoint_iff]; intro i j
    have := hdisj.ne i (Fin.castAdd b j)
    simpa [QRegister.concat_apply_left] using this
  let U_full : Unitary (2 ^ (k + b)) :=
    (prefixRegK k b (Nat.le_add_right k b) : QRegister k (k + b)).embedUnitary U
  have hU_emb : (rTarget.concat rCat h_tc).embedUnitary U_full = rTarget.embedUnitary U := by
    change (rTarget.concat rCat h_tc).embedUnitary
      ((prefixRegK k b (Nat.le_add_right k b)).embedUnitary U) = rTarget.embedUnitary U
    rw [← embedUnitary_regComp]
    congr 1; ext i; apply congrArg Fin.val
    have hi : (prefixRegK k b (Nat.le_add_right k b) : QRegister k (k + b)) i = Fin.castAdd b i :=
      Fin.ext (by change 0 + i.val = i.val; omega)
    change (rTarget.concat rCat h_tc).wires ((prefixRegK k b (Nat.le_add_right k b)) i) = rTarget.wires i
    rw [hi, QRegister.concat_apply_left]
  have hsim_full : CleanSim (rTarget.concat rCat h_tc) rScratch U_full P := by
    intro Θ hΘ
    rw [hU_emb]
    exact hsim Θ hΘ
  refine CleanSim.toCatalytic rTarget rScratch rCat hsc hdisj U_full U P h_tc hsim_full ?_
  intro V _
  rw [hU_emb]
  have hcomm : (rTarget.embedUnitary U).1 * (rCat.embedUnitary V⁻¹).1 =
      (rCat.embedUnitary V⁻¹).1 * (rTarget.embedUnitary U).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc U.1 (V⁻¹).1
  have hcommP : (rTarget.embedUnitary U).1 * rCat.basisOutcomeProjector 0 =
      rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc U.1 (compProj 0)
  have hVV : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
    change rCat.embedMatrix V.1ᴴ * rCat.embedMatrix V.1 = 1
    rw [← QRegister.embedMatrix_mul,
      show V.1ᴴ * V.1 = 1 by simpa [Matrix.star_eq_conjTranspose] using V.2.1,
      QRegister.embedMatrix_one]
  calc rCat.basisOutcomeProjector 0 *
        ((rCat.embedUnitary V⁻¹).1 * (rTarget.embedUnitary U).1 * (rCat.embedUnitary V).1)
      = rCat.basisOutcomeProjector 0 *
        ((rTarget.embedUnitary U).1 * ((rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1)) := by
          rw [← hcomm, Matrix.mul_assoc]
    _ = rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1 := by rw [hVV, Matrix.mul_one]
    _ = (rTarget.embedUnitary U).1 * rCat.basisOutcomeProjector 0 := hcommP.symm

/-- Rewrite the unitary inside `RealizesCatalyticSubroutine`. -/
theorem RealizesCatalyticSubroutine.ofEq {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    {rTarget : QRegister k n} {rScratch : QRegister m n} {rCat : QRegister b n}
    {hsc : rScratch.DisjointWires rCat} {hdisj : rTarget.DisjointWires (rScratch.concat rCat hsc)}
    {U₁ U₂ : Unitary (2 ^ k)} {P : QProg Var (2 ^ n)}
    (heq : U₁ = U₂)
    (h : RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj U₁ P) :
    RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj U₂ P := by
  rwa [← heq]

private theorem comm_restrictToZeroAncilla_qAssign {Var : Type} {n k m : ℕ}
    (rTarget : QRegister k n) (rAll : QRegister m n) (hdisj : rTarget.DisjointWires rAll)
    (U : Unitary (2 ^ k)) (Θ : CQAssertion (Store Var) (2 ^ n)) :
    (Θ.qAssign (rTarget.embedUnitary U)).restrictToZeroAncilla rAll =
    (Θ.restrictToZeroAncilla rAll).qAssign (rTarget.embedUnitary U) := by
  have hcm : (rTarget.embedUnitary U).1 * rAll.basisOutcomeProjector 0 =
      rAll.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1 :=
    QRegister.embedMatrix_comm_of_disjoint rTarget rAll hdisj U.1 (compProj 0)
  have hcmH : rAll.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1ᴴ =
      (rTarget.embedUnitary U).1ᴴ * rAll.basisOutcomeProjector 0 := by
    have := congrArg Matrix.conjTranspose hcm
    simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using this
  funext σ; apply Subtype.ext; apply Subtype.ext
  change rAll.basisOutcomeProjector 0 * ((rTarget.embedUnitary U).1ᴴ * (Θ σ).1.1 * ((rTarget.embedUnitary U).1ᴴ)ᴴ) *
      (rAll.basisOutcomeProjector 0)ᴴ =
    (rTarget.embedUnitary U).1ᴴ * (rAll.basisOutcomeProjector 0 * (Θ σ).1.1 * (rAll.basisOutcomeProjector 0)ᴴ) *
      ((rTarget.embedUnitary U).1ᴴ)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose]
  simp only [Matrix.mul_assoc, hcmH, ← hcm]
  rw [← Matrix.mul_assoc (rAll.basisOutcomeProjector 0), hcmH, Matrix.mul_assoc]

private theorem restrictToZeroAncilla_idem' {Var : Type} {n m : ℕ}
    (rAll : QRegister m n) (Θ : CQAssertion (Store Var) (2 ^ n)) :
    (Θ.restrictToZeroAncilla rAll).restrictToZeroAncilla rAll = Θ.restrictToZeroAncilla rAll := by
  have hsq : rAll.basisOutcomeProjector 0 * rAll.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero]
    by_cases h : ∀ i, β (rAll i) = 0
    · rw [if_pos h, ket_basisOutcomeProjector_zero, if_pos h]
    · rw [if_neg h, Matrix.mulVec_zero]
  funext σ; apply Subtype.ext; apply Subtype.ext
  change rAll.basisOutcomeProjector 0 * (rAll.basisOutcomeProjector 0 * (Θ σ).1.1 * (rAll.basisOutcomeProjector 0)ᴴ) *
      (rAll.basisOutcomeProjector 0)ᴴ =
    rAll.basisOutcomeProjector 0 * (Θ σ).1.1 * (rAll.basisOutcomeProjector 0)ᴴ
  rw [QRegister.basisOutcomeProjector_conjTranspose]
  simp only [← Matrix.mul_assoc, hsq]
  simp only [Matrix.mul_assoc, hsq]

private theorem wp_bracket_seq {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (U_c : Unitary d) (P₁ P₂ : QProg Var d) (post : CQAssertion (Store Var) d) :
    wp (.qSeq (.qAssign U_c) (.qSeq (.qSeq P₁ P₂) (.qAssign U_c⁻¹))) post =
    wp (.qSeq (.qAssign U_c) (.qSeq P₁ (.qAssign U_c⁻¹)))
      (wp (.qSeq (.qAssign U_c) (.qSeq P₂ (.qAssign U_c⁻¹))) post) := by
  have hcancel : ∀ Θ : CQAssertion (Store Var) d,
      (Θ.qAssign U_c).qAssign U_c⁻¹ = Θ := fun Θ ↦ by
    rw [CQAssertion.qAssign_qAssign, mul_inv_cancel]
    funext σ; simp [CQAssertion.qAssign_apply]
  simp only [wp_qSeq, wp_qAssign, hcancel]

/-- Sequential composition of two `RealizesCatalyticSubroutine` programs:
`(.qSeq P₁ P₂)` realizes `U₂ * U₁`! -/
theorem RealizesCatalyticSubroutine.seq {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    {rTarget : QRegister k n} {rScratch : QRegister m n} {rCat : QRegister b n}
    {hsc : rScratch.DisjointWires rCat} {hdisj : rTarget.DisjointWires (rScratch.concat rCat hsc)}
    {U₁ U₂ : Unitary (2 ^ k)} {P₁ P₂ : QProg Var (2 ^ n)}
    (h₁ : RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj U₁ P₁)
    (h₂ : RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj U₂ P₂) :
    RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisj (U₂ * U₁) (.qSeq P₁ P₂) := by
  dsimp only [RealizesCatalyticSubroutine, RealizesCleanSubroutine, Triple]
  intro V hV M Δ
  let rAll := rScratch.concat rCat hsc
  let Q₁ := QProg.qSeq (.qAssign (rCat.embedUnitary V))
    (.qSeq P₁ (.qAssign (rCat.embedUnitary V⁻¹)))
  let Q₂ := QProg.qSeq (.qAssign (rCat.embedUnitary V))
    (.qSeq P₂ (.qAssign (rCat.embedUnitary V⁻¹)))
  let M_cq : CQAssertion (Store Var) (2 ^ n) := fun _ ↦ M
  let post := M_cq.restrictToZeroAncilla rAll
  have hinv_e : (rCat.embedUnitary V)⁻¹ = rCat.embedUnitary V⁻¹ := by
    apply Subtype.ext
    have hmul : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
      change (rCat.embedUnitary V⁻¹ * rCat.embedUnitary V).1 = 1
      rw [← QRegister.embedUnitary_mul, inv_mul_cancel,
        show rCat.embedUnitary 1 = 1 from Subtype.ext (QRegister.embedMatrix_one _)]
      rfl
    have hmul' : ((rCat.embedUnitary V)⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
      change ((rCat.embedUnitary V)⁻¹ * rCat.embedUnitary V).1 = 1
      rw [inv_mul_cancel]; rfl
    calc ((rCat.embedUnitary V)⁻¹).1
        = ((rCat.embedUnitary V)⁻¹).1 * ((rCat.embedUnitary V).1 * (rCat.embedUnitary V⁻¹).1) := by
          have h2 : (rCat.embedUnitary V).1 * (rCat.embedUnitary V⁻¹).1 = 1 := by
            change (rCat.embedUnitary V * rCat.embedUnitary V⁻¹).1 = 1
            rw [← QRegister.embedUnitary_mul, mul_inv_cancel,
              show rCat.embedUnitary 1 = 1 from Subtype.ext (QRegister.embedMatrix_one _)]
            rfl
          rw [h2, Matrix.mul_one]
      _ = (((rCat.embedUnitary V)⁻¹).1 * (rCat.embedUnitary V).1) * (rCat.embedUnitary V⁻¹).1 := by
          rw [Matrix.mul_assoc]
      _ = (rCat.embedUnitary V⁻¹).1 := by rw [hmul', Matrix.one_mul]
  have hprog_eq :
      wp (.qSeq (.qAssign (rCat.embedUnitary V))
        (.qSeq (.qSeq P₁ P₂) (.qAssign (rCat.embedUnitary V⁻¹)))) post =
      wp Q₁ (wp Q₂ post) := by
    simpa only [Q₁, Q₂, hinv_e] using wp_bracket_seq (rCat.embedUnitary V) P₁ P₂ post
  let M2_obs : Observable (Fin (2 ^ n)) := Observable.conjUnitary (star (rTarget.embedUnitary U₂)) M
  let M2_cq : CQAssertion (Store Var) (2 ^ n) := fun _ ↦ M2_obs
  have hM2_def : M2_cq = M_cq.qAssign (rTarget.embedUnitary U₂) := by
    funext σ; exact (CQAssertion.qAssign_apply (rTarget.embedUnitary U₂) M_cq σ).symm
  have hM2_eq : M2_cq.restrictToZeroAncilla rAll =
      (post.qAssign (rTarget.embedUnitary U₂)).restrictToZeroAncilla rAll := by
    rw [hM2_def, comm_restrictToZeroAncilla_qAssign rTarget rAll hdisj U₂ M_cq,
      comm_restrictToZeroAncilla_qAssign rTarget rAll hdisj U₂ post,
      restrictToZeroAncilla_idem' rAll]
  have hpre_eq :
      ((M2_cq.restrictToZeroAncilla rAll).qAssign (rTarget.embedUnitary U₁)).restrictToZeroAncilla rAll =
      (post.qAssign (rTarget.embedUnitary (U₂ * U₁))).restrictToZeroAncilla rAll := by
    rw [hM2_eq,
      ← comm_restrictToZeroAncilla_qAssign rTarget rAll hdisj U₁ (post.qAssign (rTarget.embedUnitary U₂)),
      CQAssertion.qAssign_qAssign, QRegister.embedUnitary_mul, restrictToZeroAncilla_idem' rAll]
  have h1_d := h₁ V hV M2_obs Δ
  have h2_d := h₂ V hV M ((interp Q₁).toStateFun Δ)
  have h1_eq : expect Δ ((post.qAssign (rTarget.embedUnitary (U₂ * U₁))).restrictToZeroAncilla rAll) ≤
      expect ((interp Q₁).toStateFun Δ) ((post.qAssign (rTarget.embedUnitary U₂)).restrictToZeroAncilla rAll) := by
    rw [← hpre_eq, ← hM2_eq]; exact h1_d
  have hfin := le_trans h1_eq h2_d
  rw [← expect_wp Q₂, ← expect_wp Q₁, ← hprog_eq, expect_wp] at hfin
  exact hfin

/-- Lift a `RealizesCatalyticSubroutine` from a sub-register `rSub` to `rTarget` via `rEmb`. -/
theorem RealizesCatalyticSubroutine.ofSubTarget {Var : Type} [DecidableEq Var] {n k k' m b : ℕ}
    {rSub : QRegister k' n} {rTarget : QRegister k n}
    {rScratch : QRegister m n} {rCat : QRegister b n}
    {hsc : rScratch.DisjointWires rCat}
    {hdisjS : rSub.DisjointWires (rScratch.concat rCat hsc)}
    {hdisjT : rTarget.DisjointWires (rScratch.concat rCat hsc)}
    (rEmb : QRegister k' k) (hcomp : ∀ i, rSub i = rTarget (rEmb i))
    {U : Unitary (2 ^ k')} {P : QProg Var (2 ^ n)}
    (h : RealizesCatalyticSubroutine rSub rScratch rCat hsc hdisjS U P) :
    RealizesCatalyticSubroutine rTarget rScratch rCat hsc hdisjT (rEmb.embedUnitary U) P := by
  intro V hV
  have hrc := h V hV
  intro M
  have hM := hrc M
  have heq : rTarget.embedUnitary (rEmb.embedUnitary U) = rSub.embedUnitary U := by
    rw [← embedUnitary_regComp]; congr 1; ext i; exact congrArg Fin.val (hcomp i).symm
  rw [heq]; exact hM

/-! ## Section 2: Exact `phaseKickConstDyn` (`4 * (bCat - 1)` `T`, `0` `TOFF`, `0` Error) -/

/-- Exact diagonal unitary `diag(1, e^{2πi k / 2^b})` on a single qubit. -/
noncomputable def phaseKick1Unitary (b k : ℕ) : Unitary (2 ^ 1) :=
  let φ : ℝ := 2 * π * (k : ℝ) / (2 ^ b : ℝ)
  ⟨Matrix.diagonal fun i ↦ if i = 0 then 1 else Complex.exp (Complex.I * φ), by
    have hu : star (Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
      rw [show star (Complex.exp (Complex.I * φ)) = Complex.exp (-(Complex.I * φ)) by
        simp [Complex.star_def, ← Complex.exp_conj], ← Complex.exp_add]; simp
    constructor <;> (
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
        by_cases h0 : i = 0
        · simp [h0]
        · rw [if_neg h0]
          try exact hu
          try (rw [mul_comm]; exact hu)
      · simp [hij])⟩

/-- Controlled constant-phase kick `|b⟩ |φ_{bCat}⟩ ↦ e^{2πi k b / 2^{bCat}} |b⟩ |φ_{bCat}⟩`
using `4 * (bCat - 1)` `T`, `0` `TOFF`, `0` error!
Reuses `ctrl` as carry-in and loads `k - 1` onto `rMask` via pure-Clifford `cnotFanout`. -/
def phaseKickConstDyn {Var : Type} {n bCat : ℕ} (v : Var) (k : ℕ)
    (ctrl : Wire n) (rCat rMask : QRegister bCat n) (rAnc : QRegister (bCat - 1) n)
    (hcc : (QRegister.singleton ctrl).DisjointWires rCat)
    (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
    (hcan : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hcm_c : rMask.DisjointWires rCat)
    (hmp : rMask.DisjointWires rAnc)
    (hcp : rCat.DisjointWires rAnc) : DynamicCircuit Var n :=
  if k % 2 ^ bCat = 0 then .identity
  else match bCat with
  | 0 => .identity
  | b + 1 =>
    let val := k % 2 ^ (b + 1) - 1
    let fan := cnotFanout ctrl rMask hcm val
    .seq (.circuit fan)
      (.seq (gidneyAddWithCarry v b ctrl rMask rCat rAnc hcm hcc hcan hcm_c hmp hcp)
        (.circuit fan))

theorem count_T_phaseKickConstDyn {Var : Type} {n bCat : ℕ} (v : Var) (k : ℕ)
    (ctrl : Wire n) (rCat rMask : QRegister bCat n) (rAnc : QRegister (bCat - 1) n)
    hcc hcm hcan hcm_c hmp hcp :
    (phaseKickConstDyn (Var := Var) v k ctrl rCat rMask rAnc
      hcc hcm hcan hcm_c hmp hcp).count PrimitiveGate.T ≤ 4 * (bCat - 1) := by
  unfold phaseKickConstDyn
  split_ifs
  · simp [DynamicCircuit.identity]
  · cases bCat with
    | zero => simp [DynamicCircuit.identity]
    | succ b =>
      simp only [DynamicCircuit.count,
        count_cnotFanout ctrl rMask hcm _ PrimitiveGate.T (fun _ _ _ ↦ by simp),
        count_T_gidneyAddWithCarry]
      omega

theorem count_TOFF_phaseKickConstDyn {Var : Type} {n bCat : ℕ} (v : Var) (k : ℕ)
    (ctrl : Wire n) (rCat rMask : QRegister bCat n) (rAnc : QRegister (bCat - 1) n)
    hcc hcm hcan hcm_c hmp hcp :
    (phaseKickConstDyn (Var := Var) v k ctrl rCat rMask rAnc
      hcc hcm hcan hcm_c hmp hcp).count PrimitiveGate.TOFF = 0 := by
  unfold phaseKickConstDyn
  split_ifs
  · simp [DynamicCircuit.identity]
  · cases bCat with
    | zero => simp [DynamicCircuit.identity]
    | succ b =>
      simp only [DynamicCircuit.count,
        count_cnotFanout ctrl rMask hcm _ PrimitiveGate.TOFF (fun _ _ _ ↦ by simp),
        count_TOFF_gidneyAddWithCarry]

private theorem phaseKick1Unitary_eq_one_of_dvd (bCat k : ℕ) (hd : k % 2 ^ bCat = 0) :
    phaseKick1Unitary bCat k = 1 := by
  apply Subtype.ext; ext i j
  simp only [phaseKick1Unitary, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [if_pos rfl, show (1 : Unitary (2 ^ 1)).1 = 1 from rfl, Matrix.one_apply_eq]
    by_cases h0 : i = 0
    · simp [h0]
    · rw [if_neg h0]
      have hdvd : 2 ^ bCat ∣ k := Nat.dvd_of_mod_eq_zero hd
      rcases hdvd with ⟨q, hq⟩
      have harg : Complex.I * ((2 * π * (k : ℝ) / (2 ^ bCat : ℝ) : ℝ) : ℂ) =
          (q : ℂ) * (2 * π * Complex.I) := by
        have hpos : (2 ^ bCat : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [hq]; push_cast; field_simp [hpos]
      rw [if_pos trivial, harg, Complex.exp_nat_mul_two_pi_mul_I]
  · simp [hij]

private theorem addWithCarry_val_action (b : ℕ) (γ : BitAssignment (1 + ((b + 1) + (b + 1)))) :
    let cin := γ 0
    let a := bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.natAdd 1 (Fin.castAdd (b + 1) i)))
    let t := bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.natAdd 1 (Fin.natAdd (b + 1) i)))
    (addWithCarryEquiv (b + 1) γ) 0 = cin ∧
    (∀ i : Fin (b + 1), (addWithCarryEquiv (b + 1) γ) (Fin.natAdd 1 (Fin.castAdd (b + 1) i)) =
      γ (Fin.natAdd 1 (Fin.castAdd (b + 1) i))) ∧
    (fun i : Fin (b + 1) ↦ (addWithCarryEquiv (b + 1) γ) (Fin.natAdd 1 (Fin.natAdd (b + 1) i))) =
      basisBits (b + 1) (modAddPerm (b + 1) (a + cin.val) ⟨t, bitsVal_lt _⟩) := by
  refine ⟨addWithCarryFun_0 (b + 1) γ, fun i ↦ addWithCarryFun_a (b + 1) γ i, ?_⟩
  funext i; rw [show (addWithCarryEquiv (b + 1) γ) _ = _ from addWithCarryFun_t (b + 1) γ i]
  congr 1; apply Fin.ext; dsimp only [modAddPerm, Equiv.coe_fn_mk]; rw [add_assoc]

private def pkFun (b : ℕ) (perm : Equiv.Perm (Fin (2 ^ (b + 1))))
    (γ : BitAssignment (1 + (b + 1))) : BitAssignment (1 + (b + 1)) :=
  if γ 0 = 1 then
    Fin.addCases (motive := fun _ ↦ ZMod 2)
      (fun i ↦ γ (Fin.castAdd (b + 1) i))
      (fun j ↦ basisBits (b + 1) (perm ⟨bitsVal (fun a ↦ γ (Fin.natAdd 1 a)), bitsVal_lt _⟩) j)
  else γ

private theorem pkFun_inv (b : ℕ) (perm : Equiv.Perm (Fin (2 ^ (b + 1))))
    (γ : BitAssignment (1 + (b + 1))) :
    pkFun b perm.symm (pkFun b perm γ) = γ := by
  funext idx; unfold pkFun
  by_cases hc : γ 0 = 1
  · rw [if_pos hc]
    have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2)
        (fun i : Fin 1 ↦ γ (Fin.castAdd (b + 1) i))
        (fun j : Fin (b + 1) ↦ basisBits (b + 1)
          (perm ⟨bitsVal (fun a ↦ γ (Fin.natAdd 1 a)), bitsVal_lt _⟩) j)
        (0 : Fin (1 + (b + 1))) = 1 := by
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd (b + 1) 0) = 1
      rw [Fin.addCases_left]; exact hc
    rw [if_pos h0]
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) idx
    simp only [Fin.addCases_right]
    let x0 : Fin (2 ^ (b + 1)) := ⟨bitsVal (fun a ↦ γ (Fin.natAdd 1 a)), bitsVal_lt _⟩
    have hbv : (⟨bitsVal (basisBits (b + 1) (perm x0)), bitsVal_lt _⟩ : Fin (2 ^ (b + 1))) =
        perm x0 :=
      Fin.ext (congrArg Fin.val (Equiv.symm_apply_apply (basisBits (b + 1)) (perm x0)))
    rw [hbv, Equiv.symm_apply_apply]
    exact congrFun (Equiv.apply_symm_apply (basisBits (b + 1)) (fun a ↦ γ (Fin.natAdd 1 a))) j
  · rw [if_neg hc, if_neg hc]

private def pkPerm (b k : ℕ) : Equiv.Perm (BitAssignment (1 + (b + 1))) where
  toFun := pkFun b (modAddPerm (b + 1) (k % 2 ^ (b + 1)))
  invFun := pkFun b (modAddPerm (b + 1) (k % 2 ^ (b + 1))).symm
  left_inv := pkFun_inv b (modAddPerm (b + 1) (k % 2 ^ (b + 1)))
  right_inv := pkFun_inv b (modAddPerm (b + 1) (k % 2 ^ (b + 1))).symm

private theorem pkPerm_apply_0 (b k : ℕ) (γ : BitAssignment (1 + (b + 1))) :
    pkPerm b k γ (Fin.castAdd (b + 1) 0) = γ (Fin.castAdd (b + 1) 0) := by
  change pkFun b _ γ _ = _; unfold pkFun
  split_ifs <;> simp

private theorem pkPerm_apply_nat (b k : ℕ) (γ : BitAssignment (1 + (b + 1))) (j : Fin (b + 1)) :
    pkPerm b k γ (Fin.natAdd 1 j) =
      if γ 0 = 1 then
        basisBits (b + 1) (modAddPerm (b + 1) (k % 2 ^ (b + 1))
          ⟨bitsVal (fun a ↦ γ (Fin.natAdd 1 a)), bitsVal_lt _⟩) j
      else γ (Fin.natAdd 1 j) := by
  change pkFun b _ γ _ = _; unfold pkFun
  split_ifs <;> simp

private theorem pkPerm_symm_apply_0 (b k : ℕ) (γ : BitAssignment (1 + (b + 1))) :
    (pkPerm b k).symm γ (Fin.castAdd (b + 1) 0) = γ (Fin.castAdd (b + 1) 0) := by
  change pkFun b _ γ _ = _; unfold pkFun
  split_ifs <;> simp

private theorem pkPerm_symm_apply_nat (b k : ℕ) (γ : BitAssignment (1 + (b + 1))) (j : Fin (b + 1)) :
    (pkPerm b k).symm γ (Fin.natAdd 1 j) =
      if γ 0 = 1 then
        basisBits (b + 1) ((modAddPerm (b + 1) (k % 2 ^ (b + 1))).symm
          ⟨bitsVal (fun a ↦ γ (Fin.natAdd 1 a)), bitsVal_lt _⟩) j
      else γ (Fin.natAdd 1 j) := by
  change pkFun b _ γ _ = _; unfold pkFun
  split_ifs <;> simp

set_option maxHeartbeats 800000 in
/-- Exact catalytic realization of `phaseKick1Unitary bCat k` on `ctrl` using clean scratch
`rMask ⊕ rAnc` and catalyst `rCat` (`4 * (bCat - 1)` `T`, `0` `TOFF`, `0` error!). -/
theorem phaseKickConstDyn_cat {Var : Type} [DecidableEq Var] {n bCat : ℕ} (v : Var) (k : ℕ)
    (ctrl : Wire n) (rCat rMask : QRegister bCat n) (rAnc : QRegister (bCat - 1) n)
    (hcc : (QRegister.singleton ctrl).DisjointWires rCat)
    (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
    (hcan : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hcm_c : rMask.DisjointWires rCat)
    (hmp : rMask.DisjointWires rAnc)
    (hcp : rCat.DisjointWires rAnc) :
    let hsc : (rMask.concat rAnc hmp).DisjointWires rCat :=
      disjoint_concat_left hmp hcm_c hcp.symm
    let hdisj : (QRegister.singleton ctrl).DisjointWires ((rMask.concat rAnc hmp).concat rCat hsc) :=
      disjoint_concat_right hsc (disjoint_concat_right hmp hcm hcan) hcc
    RealizesCatalyticSubroutine (QRegister.singleton ctrl) (rMask.concat rAnc hmp) rCat hsc hdisj
      (phaseKick1Unitary bCat k)
      (phaseKickConstDyn (Var := Var) v k ctrl rCat rMask rAnc
        hcc hcm hcan hcm_c hmp hcp).compile := by
  intro hsc hdisj
  by_cases hmod : k % 2 ^ bCat = 0
  · have h1 := phaseKick1Unitary_eq_one_of_dvd bCat k hmod
    rw [h1]
    have hsim : CleanSim (Var := Var) (QRegister.singleton ctrl) (rMask.concat rAnc hmp) 1
        (phaseKickConstDyn (Var := Var) v k ctrl rCat rMask rAnc
          hcc hcm hcan hcm_c hmp hcp) := by
      unfold phaseKickConstDyn; rw [if_pos hmod]
      exact CleanSim.ofCircuit_eq (Var := Var) (QRegister.singleton ctrl) (rMask.concat rAnc hmp)
        (disjoint_concat_right hmp hcm hcan) Circuit.identity 1 (by simp)
    exact RealizesCatalyticSubroutine.ofCleanSim _ _ _ hsc hdisj 1 _ hsim
  · cases bCat with
    | zero =>
      exact absurd (Nat.mod_one k) hmod
    | succ b =>
      set val := k % 2 ^ (b + 1) - 1
      have hkpos : 1 ≤ k % 2 ^ (b + 1) := Nat.pos_of_ne_zero hmod
      have hklt : k % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt k (Nat.two_pow_pos (b + 1))
      have hval_lt : val < 2 ^ (b + 1) := by omega
      let rScr := rMask.concat rAnc hmp
      let rTarg := QRegister.singleton ctrl
      let rExt := rTarg.concat rCat hcc
      let rExtM := rExt.concat rMask (disjoint_concat_left hcc hcm hcm_c.symm)
      have h_em_a : rExtM.DisjointWires rAnc :=
        disjoint_concat_left (disjoint_concat_left hcc hcm hcm_c.symm)
          (disjoint_concat_left hcc hcan hcp) hmp
      -- Fanout permutation on `rExtM`
      let fnFan (γ : BitAssignment ((1 + (b + 1)) + (b + 1))) :
          BitAssignment ((1 + (b + 1)) + (b + 1)) :=
        fun idx ↦
          if h : 1 + (b + 1) ≤ idx.val then
            if γ 0 = 1 then γ idx + ((val.testBit (idx.val - (1 + (b + 1)))).toNat : ZMod 2)
            else γ idx
          else γ idx
      have hfan_inv : ∀ γ, fnFan (fnFan γ) = γ := fun γ ↦ by
        funext idx
        have hcond : (if h : 1 + (b + 1) ≤ (0 : Fin ((1 + (b + 1)) + (b + 1))).val then
            if γ 0 = 1 then γ 0 + ((val.testBit ((0 : Fin ((1 + (b + 1)) + (b + 1))).val - (1 + (b + 1)))).toNat : ZMod 2)
            else γ 0 else γ 0) = γ 0 := dif_neg (by simp)
        dsimp only [fnFan]
        by_cases h : 1 + (b + 1) ≤ idx.val
        · rw [dif_pos h, dif_pos h]; simp only [hcond]
          by_cases hc : γ 0 = 1 <;> simp [hc, add_assoc, CharTwo.add_self_eq_zero]
        · rw [dif_neg h, dif_neg h]
      let πFan : Equiv.Perm (BitAssignment ((1 + (b + 1)) + (b + 1))) :=
        ⟨fnFan, fnFan, hfan_inv, hfan_inv⟩
      have hfan_cs : CleanSim rExtM rAnc (bitPermUnitary πFan)
          (.circuit (Var := Var) (cnotFanout ctrl rMask hcm val)) := by
        refine CleanSim.ofCircuit_eq rExtM rAnc h_em_a _ _ (matrix_ext_ket fun β ↦ ?_)
        rw [ket_cnotFanout, embedUnitary_bitPermUnitary_mulVec_ket]
        congr 1; funext q
        have h0_eq : rExtM 0 = ctrl := by
          change ((rTarg.concat rCat hcc).concat rMask _) (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)) = ctrl
          rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
        by_cases hqm : q ∈ Set.range rMask.wires
        · rcases hqm with ⟨i, rfl⟩
          have hi_eq : rMask i = rExtM (Fin.natAdd (1 + (b + 1)) i) :=
            (QRegister.concat_apply_right ..).symm
          rw [hi_eq, writeReg_apply_reg]
          dsimp only [πFan, Equiv.coe_fn_mk, fnFan]
          rw [dif_pos (by simp [Fin.val_natAdd])]; simp only [h0_eq]
          by_cases hc : β ctrl = 1
          · rw [if_pos hc, if_pos hc]; unfold xorMaskBit
            have hex : ∃ j : Fin (b + 1), rMask j = rExtM (Fin.natAdd (1 + (b + 1)) i) := ⟨i, hi_eq⟩
            rw [dif_pos hex]
            have hch : Classical.choose hex = i := rMask.wires.injective ((Classical.choose_spec hex).trans hi_eq.symm)
            rw [hch]; simp [Fin.val_natAdd]
          · rw [if_neg hc, if_neg hc]
        · have hxr : (if β ctrl = 1 then xorMaskBit rMask val β else β) q = β q := by
            by_cases hc : β ctrl = 1
            · rw [if_pos hc]; unfold xorMaskBit; exact dif_neg hqm
            · rw [if_neg hc]
          rw [hxr]
          by_cases hqe : q ∈ Set.range rExtM.wires
          · rcases hqe with ⟨idx, rfl⟩; rw [writeReg_apply_reg]
            dsimp only [πFan, Equiv.coe_fn_mk, fnFan]
            by_cases h : 1 + (b + 1) ≤ idx.val
            · exfalso; refine hqm ⟨⟨idx.val - (1 + (b + 1)), by have := idx.isLt; omega⟩, ?_⟩
              exact (QRegister.concat_apply_right (rTarg.concat rCat hcc) rMask _ ⟨idx.val - (1 + (b + 1)), by have := idx.isLt; omega⟩).symm.trans
                (congrArg rExtM.wires (Fin.ext (by simp [Fin.val_natAdd]; omega)))
            · rw [dif_neg h]
          · exact (writeReg_apply_of_not_mem _ _ _ _ hqe).symm
      -- Embed `gidneyAddWithCarry` onto `rExtM` with scratch `rAnc`
      let rEmbAddFn : Fin (1 + ((b + 1) + (b + 1))) → Fin ((1 + (b + 1)) + (b + 1)) := fun idx ↦
        if h0 : idx.val = 0 then Fin.castAdd (b + 1) 0
        else if h1 : idx.val < 1 + (b + 1) then Fin.natAdd (1 + (b + 1)) ⟨idx.val - 1, by omega⟩
        else Fin.castAdd (b + 1) (Fin.natAdd 1 ⟨idx.val - (1 + (b + 1)), by have := idx.isLt; omega⟩)
      let rEmbAdd : QRegister (1 + ((b + 1) + (b + 1))) ((1 + (b + 1)) + (b + 1)) :=
        { wires := ⟨rEmbAddFn,
            fun x y hxy ↦ by
              have hx := x.isLt; have hy := y.isLt
              by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
              · exact Fin.ext (hx0.trans hy0.symm)
              · dsimp only [rEmbAddFn] at hxy; rw [dif_pos hx0, dif_neg hy0] at hxy
                by_cases hy1 : y.val < 1 + (b + 1)
                · rw [dif_pos hy1] at hxy; have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
                · rw [dif_neg hy1] at hxy; have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · dsimp only [rEmbAddFn] at hxy; rw [dif_neg hx0, dif_pos hy0] at hxy
                by_cases hx1 : x.val < 1 + (b + 1)
                · rw [dif_pos hx1] at hxy; have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv
                · rw [dif_neg hx1] at hxy; have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv
              · by_cases hx1 : x.val < 1 + (b + 1) <;> by_cases hy1 : y.val < 1 + (b + 1)
                · dsimp only [rEmbAddFn] at hxy; rw [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
                  have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
                · dsimp only [rEmbAddFn] at hxy; rw [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
                  have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
                · dsimp only [rEmbAddFn] at hxy; rw [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
                  have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
                · dsimp only [rEmbAddFn] at hxy; rw [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
                  have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
      have hcompAdd : ∀ idx,
          (rTarg.concat (rMask.concat rCat hcm_c) (disjoint_concat_right hcm_c hcm hcc)) idx =
          rExtM (rEmbAdd idx) := fun idx ↦ by
        by_cases h0 : idx.val = 0
        · have hi : idx = Fin.castAdd ((b + 1) + (b + 1)) 0 := Fin.ext (by simp [h0])
          have hr : rEmbAdd idx = Fin.castAdd (b + 1) 0 := by
            change rEmbAddFn idx = _; simp only [rEmbAddFn, h0, ↓reduceDIte]
          rw [hr, hi, QRegister.concat_apply_left, QRegister.concat_apply_left]
          rfl
        · by_cases h1 : idx.val < 1 + (b + 1)
          · have hi : idx = Fin.natAdd 1 (Fin.castAdd (b + 1) ⟨idx.val - 1, by omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            have hr : rEmbAdd idx = Fin.natAdd (1 + (b + 1)) ⟨idx.val - 1, by omega⟩ := by
              change rEmbAddFn idx = _; simp only [rEmbAddFn, h0, h1, ↓reduceDIte]
            rw [hr]; conv_lhs => rw [hi]
            exact (QRegister.concat_apply_right ..).trans
              ((QRegister.concat_apply_left ..).trans (QRegister.concat_apply_right ..).symm)
          · have hi : idx = Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨idx.val - (1 + (b + 1)), by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            have hr : rEmbAdd idx = Fin.castAdd (b + 1) (Fin.natAdd 1 ⟨idx.val - (1 + (b + 1)), by have := idx.isLt; omega⟩) := by
              change rEmbAddFn idx = _; simp only [rEmbAddFn, h0, h1, ↓reduceDIte]
            rw [hr]; conv_lhs => rw [hi]
            exact (QRegister.concat_apply_right ..).trans
              ((QRegister.concat_apply_right ..).trans
                ((QRegister.concat_apply_right ..).symm.trans (QRegister.concat_apply_left ..).symm))
      have hadd_cs := CleanSim.ofSubTarget rEmbAdd hcompAdd
        (gidneyAddWithCarry_cleanSim (Var := Var) v b ctrl rMask rCat rAnc hcm hcc hcan hcm_c hmp hcp)
      have hseq := CleanSim.seq h_em_a hfan_cs (CleanSim.seq h_em_a hadd_cs hfan_cs)
      -- Drop `rMask` cleanly (always restored to `0`!)
      let πFull : Equiv.Perm (BitAssignment (1 + (b + 1))) := pkPerm b k
      have hdrop : CleanSim rExt (rMask.concat rAnc hmp) (bitPermUnitary πFull)
          (phaseKickConstDyn (Var := Var) v k ctrl rCat rMask rAnc
            hcc hcm hcan hcm_c hmp hcp) := by
        refine CleanSim.dropAnc rExt rMask rAnc
          (disjoint_concat_left hcc hcm hcm_c.symm)
          (disjoint_concat_left hcc hcan hcp) hmp
          ((bitPermUnitary πFan * rEmbAdd.embedUnitary (addWithCarryUnitary (b + 1))) * bitPermUnitary πFan)
          (bitPermUnitary πFull) _ ?_ ?_
        · simpa only [phaseKickConstDyn, if_neg hmod] using hseq
        · have hU_add : rExtM.embedUnitary (rEmbAdd.embedUnitary (addWithCarryUnitary (b + 1))) =
              (regComp rExtM rEmbAdd).embedUnitary (addWithCarryUnitary (b + 1)) :=
            (embedUnitary_regComp ..).symm
          have hcomp_add_eq : regComp rExtM rEmbAdd =
              rTarg.concat (rMask.concat rCat hcm_c) (disjoint_concat_right hcm_c hcm hcc) := by
            ext i; apply congrArg Fin.val; exact (hcompAdd i).symm
          apply matrix_ext_ket; intro β
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
            Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [hU_add, hcomp_add_eq]
          rw [embedUnitary_bitPermUnitary_mulVec_ket rExtM πFan β]
          rw [addWithCarryUnitary, embedUnitary_bitPermUnitary_mulVec_ket
            (rTarg.concat (rMask.concat rCat hcm_c) (disjoint_concat_right hcm_c hcm hcc)) _ _]
          rw [embedUnitary_bitPermUnitary_mulVec_ket rExtM πFan _]
          set β1 := writeReg β rExtM (πFan fun a ↦ β (rExtM a))
          set rAT := rTarg.concat (rMask.concat rCat hcm_c) (disjoint_concat_right hcm_c hcm hcc)
          set β2 := writeReg β1 rAT (addWithCarryEquiv (b + 1) fun a ↦ β1 (rAT a))
          set β3 := writeReg β2 rExtM (πFan fun a ↦ β2 (rExtM a))
          have hctrl1 : β1 ctrl = β ctrl := by
            have h0 : rExtM 0 = ctrl := by
              change ((rTarg.concat rCat hcc).concat rMask _) (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)) = ctrl
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
            rw [← h0]; dsimp only [β1]; rw [writeReg_apply_reg]
            dsimp only [πFan, Equiv.coe_fn_mk, fnFan]; rw [dif_neg (by simp)]
          have hctrl2 : β2 ctrl = β ctrl := by
            have h0 : rAT 0 = ctrl := by
              change (rTarg.concat _ _) (Fin.castAdd ((b + 1) + (b + 1)) 0) = ctrl
              rw [QRegister.concat_apply_left]; rfl
            rw [← h0]; dsimp only [β2]; rw [writeReg_apply_reg]
            change addWithCarryFun (b + 1) (fun a ↦ β1 (rAT.wires a)) 0 = β (rAT.wires 0)
            rw [addWithCarryFun_0, h0, hctrl1]
          have hmask1 : ∀ i : Fin (b + 1), β1 (rMask i) =
              if β ctrl = 1 then β (rMask i) + ((val.testBit i.val).toNat : ZMod 2) else β (rMask i) := fun i ↦ by
            have hi : rMask i = rExtM (Fin.natAdd (1 + (b + 1)) i) := (QRegister.concat_apply_right ..).symm
            have h0 : rExtM 0 = ctrl := by
              change ((rTarg.concat rCat hcc).concat rMask _) (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)) = ctrl
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
            rw [hi]; dsimp only [β1]; rw [writeReg_apply_reg]
            have hf : πFan (fun a ↦ β (rExtM a)) (Fin.natAdd (1 + (b + 1)) i) =
                if β (rExtM 0) = 1 then
                  β (rExtM (Fin.natAdd (1 + (b + 1)) i)) + ((val.testBit i.val).toNat : ZMod 2)
                else β (rExtM (Fin.natAdd (1 + (b + 1)) i)) := by
              dsimp only [πFan, Equiv.coe_fn_mk, fnFan]; rw [dif_pos (by simp [Fin.val_natAdd])]
              simp [Fin.val_natAdd]
            rw [hf, h0]
          have hmask2 : ∀ i : Fin (b + 1), β2 (rMask i) = β1 (rMask i) := fun i ↦ by
            have hi : rMask i = rAT (Fin.natAdd 1 (Fin.castAdd (b + 1) i)) := by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
            rw [hi]; dsimp only [β2]; rw [writeReg_apply_reg]
            exact addWithCarryFun_a (b + 1) (fun a ↦ β1 (rAT.wires a)) i
          have hmask3 : ∀ i : Fin (b + 1), β3 (rMask i) = β (rMask i) := fun i ↦ by
            have hi : rMask i = rExtM (Fin.natAdd (1 + (b + 1)) i) := (QRegister.concat_apply_right ..).symm
            have h0 : rExtM 0 = ctrl := by
              change ((rTarg.concat rCat hcc).concat rMask _) (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)) = ctrl
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
            rw [hi]; dsimp only [β3]; rw [writeReg_apply_reg]
            have hf : πFan (fun a ↦ β2 (rExtM a)) (Fin.natAdd (1 + (b + 1)) i) =
                if β2 (rExtM 0) = 1 then
                  β2 (rExtM (Fin.natAdd (1 + (b + 1)) i)) + ((val.testBit i.val).toNat : ZMod 2)
                else β2 (rExtM (Fin.natAdd (1 + (b + 1)) i)) := by
              dsimp only [πFan, Equiv.coe_fn_mk, fnFan]; rw [dif_pos (by simp [Fin.val_natAdd])]
              simp [Fin.val_natAdd]
            rw [hf, h0, hctrl2, ← hi, hmask2 i, hmask1 i]
            by_cases hc : β ctrl = 1 <;> simp [hc, add_assoc, CharTwo.add_self_eq_zero]
          have hcat1 : ∀ i : Fin (b + 1), β1 (rCat i) = β (rCat i) := fun i ↦ by
            have hi : rCat i = rExtM (Fin.castAdd (b + 1) (Fin.natAdd 1 i)) := by
              rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
            rw [hi]; dsimp only [β1]; rw [writeReg_apply_reg]
            dsimp only [πFan, Equiv.coe_fn_mk, fnFan]
            rw [dif_neg (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)]
          have hcat3 : ∀ i : Fin (b + 1), β3 (rCat i) = β2 (rCat i) := fun i ↦ by
            have hi : rCat i = rExtM (Fin.castAdd (b + 1) (Fin.natAdd 1 i)) := by
              rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
            rw [hi]; dsimp only [β3]; rw [writeReg_apply_reg]
            dsimp only [πFan, Equiv.coe_fn_mk, fnFan]
            rw [dif_neg (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)]
          have hctrl3 : β3 ctrl = β ctrl := by
            have h0 : rExtM 0 = ctrl := by
              change ((rTarg.concat rCat hcc).concat rMask _) (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)) = ctrl
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
            rw [← h0]; dsimp only [β3]; rw [writeReg_apply_reg]
            dsimp only [πFan, Equiv.coe_fn_mk, fnFan]; rw [dif_neg (by simp), h0, hctrl2]
          rw [ket_basisOutcomeProjector_zero, ket_basisOutcomeProjector_zero]
          by_cases hm0 : ∀ i : Fin (b + 1), β (rMask i) = 0
          · rw [if_pos (fun i ↦ by rw [hmask3 i, hm0 i]), if_pos hm0]
            rw [embedUnitary_bitPermUnitary_mulVec_ket rExt πFull β]
            congr 1; funext q
            by_cases hqc : q = ctrl
            · subst hqc; rw [hctrl3]
              have h0 : q = rExt 0 := by
                rw [show (0 : Fin (1 + (b + 1))) = Fin.castAdd (b + 1) 0 from rfl, QRegister.concat_apply_left]; rfl
              rw [h0, writeReg_apply_reg]
              have hp0 := pkPerm_apply_0 b k (fun i ↦ β (rExt.wires i))
              exact hp0.symm
            · by_cases hqt : q ∈ Set.range rCat.wires
              · rcases hqt with ⟨i, rfl⟩
                rw [hcat3 i]
                have hiA : rCat i = rAT (Fin.natAdd 1 (Fin.natAdd (b + 1) i)) := by
                  rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
                have hiE : rCat i = rExt (Fin.natAdd 1 i) := (QRegister.concat_apply_right ..).symm
                rw [hiA]; dsimp only [β2]; rw [writeReg_apply_reg]
                change addWithCarryFun (b + 1) (fun a ↦ β1 (rAT.wires a)) (Fin.natAdd 1 (Fin.natAdd (b + 1) i)) = _
                rw [addWithCarryFun_t]
                rw [← hiA, hiE, writeReg_apply_reg]
                rw [pkPerm_apply_nat]
                have h0E : rExt 0 = ctrl := by rw [show (0 : Fin (1 + (b + 1))) = Fin.castAdd (b + 1) 0 from rfl, QRegister.concat_apply_left]; rfl
                have h0A : rAT 0 = ctrl := by rw [show (0 : Fin (1 + ((b + 1) + (b + 1)))) = Fin.castAdd _ 0 from rfl, QRegister.concat_apply_left]; rfl
                have hc_cat : (fun a : Fin (b + 1) ↦ β1 (rAT (Fin.natAdd 1 (Fin.natAdd (b + 1) a)))) =
                    fun a : Fin (b + 1) ↦ β (rExt (Fin.natAdd 1 a)) := funext fun a ↦ by
                  rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
                    QRegister.concat_apply_right, hcat1 a]
                rw [h0E, h0A, hctrl1, hc_cat]
                by_cases hc : β ctrl = 1
                · rw [if_pos hc]
                  have ha_val : bitsVal (fun a : Fin (b + 1) ↦ β1 (rAT (Fin.natAdd 1 (Fin.castAdd (b + 1) a)))) = val := by
                    have hbits : (fun a : Fin (b + 1) ↦ β1 (rAT (Fin.natAdd 1 (Fin.castAdd (b + 1) a)))) =
                        basisBits (b + 1) ⟨val, hval_lt⟩ := funext fun a ↦ by
                      rw [QRegister.concat_apply_right, QRegister.concat_apply_left, hmask1 a, hm0 a, if_pos hc, zero_add]
                      apply ZMod.val_injective 2
                      rw [basisBits_eq_div_mod]
                      have htb : val.testBit a.val = decide (val / 2 ^ a.val % 2 = 1) :=
                        Nat.testBit_eq_decide_div_mod_eq
                      rw [htb]
                      have hlt2 : val / 2 ^ a.val % 2 < 2 := Nat.mod_lt _ (by decide)
                      interval_cases (val / 2 ^ a.val % 2) <;> simp
                    rw [hbits]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits (b + 1)) _)
                  rw [ha_val, show (β ctrl).val = 1 by rw [hc]; rfl, add_assoc,
                    show val + 1 = k % 2 ^ (b + 1) by omega]
                  rfl
                · rw [if_neg hc]
                  have hc0 : β ctrl = 0 := by rcases bit_cases (β ctrl) with h | h <;> simp_all
                  have ha_val : bitsVal (fun a : Fin (b + 1) ↦ β1 (rAT (Fin.natAdd 1 (Fin.castAdd (b + 1) a)))) = 0 := by
                    have hbits : (fun a : Fin (b + 1) ↦ β1 (rAT (Fin.natAdd 1 (Fin.castAdd (b + 1) a)))) =
                        basisBits (b + 1) ⟨0, Nat.two_pow_pos (b + 1)⟩ := funext fun a ↦ by
                      rw [QRegister.concat_apply_right, QRegister.concat_apply_left, hmask1 a, hm0 a, if_neg hc]
                      apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
                    rw [hbits]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits (b + 1)) _)
                  rw [ha_val, hc0, show (0 : ZMod 2).val = 0 from rfl, add_zero, add_zero]
                  have heq_f : (⟨bitsVal (fun a : Fin (b + 1) ↦ β (rExt (Fin.natAdd 1 a))) % 2 ^ (b + 1),
                      Nat.mod_lt _ (Nat.two_pow_pos (b + 1))⟩ : Fin (2 ^ (b + 1))) =
                      (basisBits (b + 1)).symm (fun a ↦ β (rExt (Fin.natAdd 1 a))) :=
                    Fin.ext (Nat.mod_eq_of_lt (bitsVal_lt _))
                  rw [heq_f, Equiv.apply_symm_apply]
              · by_cases hqm : q ∈ Set.range rMask.wires
                · rcases hqm with ⟨i, rfl⟩
                  rw [hmask3 i, hm0 i]
                  exact ((writeReg_apply_of_not_mem _ _ _ _ (by
                    rintro ⟨x, hx⟩; revert hx; refine Fin.addCases (fun a h ↦ by
                      have ha0 : a = 0 := Subsingleton.elim a 0
                      rw [ha0, QRegister.concat_apply_left] at h
                      exact hcm.ne 0 i h)
                      (fun a h ↦ by
                        rw [QRegister.concat_apply_right] at h
                        exact hcm_c.ne i a h.symm) x)).trans (hm0 i)).symm
                · have hnotE : q ∉ Set.range rExt.wires := by
                    rintro ⟨x, hx⟩; revert hx; refine Fin.addCases (fun a h ↦ by
                      cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left] at h; exact hqc h.symm)
                      (fun a h ↦ by rw [QRegister.concat_apply_right] at h; exact hqt ⟨a, h⟩) x
                  have hnotEM : q ∉ Set.range rExtM.wires := by
                    rintro ⟨x, hx⟩; revert hx; refine Fin.addCases (fun a h ↦ by
                      rw [QRegister.concat_apply_left] at h; exact hnotE ⟨a, h⟩)
                      (fun a h ↦ by rw [QRegister.concat_apply_right] at h; exact hqm ⟨a, h⟩) x
                  have hnotAT : q ∉ Set.range rAT.wires := by
                    rintro ⟨x, hx⟩; revert hx; refine Fin.addCases (fun a h ↦ by
                      cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left] at h; exact hqc h.symm)
                      (fun a h ↦ by
                        rw [QRegister.concat_apply_right] at h
                        revert h; refine Fin.addCases
                          (fun i hi ↦ by rw [QRegister.concat_apply_left] at hi; exact hqm ⟨i, hi⟩)
                          (fun i hi ↦ by rw [QRegister.concat_apply_right] at hi; exact hqt ⟨i, hi⟩) a) x
                  rw [writeReg_apply_of_not_mem _ _ _ _ hnotE]
                  dsimp only [β3]; rw [writeReg_apply_of_not_mem _ _ _ _ hnotEM]
                  dsimp only [β2]; rw [writeReg_apply_of_not_mem _ _ _ _ hnotAT]
                  dsimp only [β1]; rw [writeReg_apply_of_not_mem _ _ _ _ hnotEM]
          · rw [if_neg (fun hall ↦ hm0 fun i ↦ by rw [← hmask3 i]; exact hall i), if_neg hm0,
              Matrix.mulVec_zero]
      -- Apply `CleanSim.toCatalytic` + `modAddTop_mulVec_phaseGradientState`!
      refine CleanSim.toCatalytic rTarg rScr rCat hsc hdisj
        (bitPermUnitary πFull) (phaseKick1Unitary (b + 1) k) _ hcc hdrop ?_
      intro V hV
      apply matrix_ext_ket; intro β
      by_cases h0 : ∀ i : Fin (b + 1), β (rCat i) = 0
      · have hcat_eq : (rCat.embedUnitary V).1 *ᵥ ket β =
            ∑ x : Fin (2 ^ (b + 1)), phaseGradientState (b + 1) x •
              ket (writeReg β rCat (basisBits (b + 1) x)) := by
          rw [embedUnitary_mulVec_ket]
          have hloc : localIdx rCat β = 0 := by
            apply (basisBits (b + 1)).injective; funext i
            simp only [localIdx, Equiv.apply_symm_apply, h0 i]
            apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
          rw [hloc]; simp_rw [hV]
        have hLHS_mul : (rCat.basisOutcomeProjector 0 *
            ((rCat.embedUnitary V⁻¹).1 * (rExt.embedUnitary (bitPermUnitary πFull)).1 * (rCat.embedUnitary V).1)) *ᵥ ket β =
            (if β ctrl = 1 then Complex.exp (Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) else 1) •
              (rCat.basisOutcomeProjector 0 *ᵥ ket β) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcat_eq,
            Matrix.mulVec_sum]
          have hterm : ∀ x : Fin (2 ^ (b + 1)),
              (rExt.embedUnitary (bitPermUnitary πFull)).1 *ᵥ
                (phaseGradientState (b + 1) x • ket (writeReg β rCat (basisBits (b + 1) x))) =
              phaseGradientState (b + 1) x •
                ket (writeReg β rCat (basisBits (b + 1)
                  (if β ctrl = 1 then modAddPerm (b + 1) (k % 2 ^ (b + 1)) x else x))) := fun x ↦ by
            rw [Matrix.mulVec_smul, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1; congr 1
            have h0E : rExt 0 = ctrl := by rw [show (0 : Fin (1 + (b + 1))) = Fin.castAdd (b + 1) 0 from rfl, QRegister.concat_apply_left]; rfl
            have hc_eq : writeReg β rCat (basisBits (b + 1) x) ctrl = β ctrl :=
              writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact hcc.ne 0 i hi.symm)
            have h0_ext : writeReg β rCat (basisBits (b + 1) x) (rExt 0) = β ctrl := by
              rw [h0E, hc_eq]
            have hπ_nat : ∀ i : Fin (b + 1),
                πFull (fun a ↦ writeReg β rCat (basisBits (b + 1) x) (rExt a)) (Fin.natAdd 1 i) =
                basisBits (b + 1) (if β ctrl = 1 then modAddPerm (b + 1) (k % 2 ^ (b + 1)) x else x) i := fun i ↦ by
              rw [show πFull = pkPerm b k from rfl, pkPerm_apply_nat]
              rw [h0_ext]
              by_cases hc : β ctrl = 1
              · rw [if_pos hc, if_pos hc]
                have hbv : (⟨bitsVal (fun a : Fin (b + 1) ↦ writeReg β rCat (basisBits (b + 1) x) (rExt (Fin.natAdd 1 a))),
                    bitsVal_lt _⟩ : Fin (2 ^ (b + 1))) = x := by
                  apply (basisBits (b + 1)).injective; funext a
                  have hba : (fun a' : Fin (b + 1) ↦ writeReg β rCat (basisBits (b + 1) x) (rExt (Fin.natAdd 1 a'))) =
                      basisBits (b + 1) x := funext fun a' ↦ by
                    rw [QRegister.concat_apply_right, writeReg_apply_reg]
                  rw [hba]
                  exact congrFun (Equiv.apply_symm_apply (basisBits (b + 1)) (basisBits (b + 1) x)) a
                rw [hbv]
              · rw [if_neg hc, if_neg hc, QRegister.concat_apply_right, writeReg_apply_reg]
            funext q
            by_cases hqc : q ∈ Set.range rCat.wires
            · rcases hqc with ⟨i, rfl⟩
              have hiE : rCat i = rExt (Fin.natAdd 1 i) := (QRegister.concat_apply_right ..).symm
              rw [hiE, writeReg_apply_reg, ← hiE, writeReg_apply_reg]
              exact hπ_nat i
            · rw [writeReg_apply_of_not_mem _ _ _ _ hqc]
              by_cases hqe : q ∈ Set.range rExt.wires
              · rcases hqe with ⟨idx, rfl⟩; rw [writeReg_apply_reg]
                have hqctrl : rExt idx = ctrl := by
                  revert hqc; refine Fin.addCases (fun a _ ↦ by
                    cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left]; rfl)
                    (fun a hqc' ↦ by
                      exfalso; exact hqc' ⟨a, (QRegister.concat_apply_right rTarg rCat hcc a).symm⟩) idx
                have hidx0 : idx = Fin.castAdd (b + 1) 0 := rExt.wires.injective (hqctrl.trans h0E.symm)
                rw [hidx0, show πFull = pkPerm b k from rfl]
                exact (pkPerm_apply_0 b k (fun a ↦ writeReg β rCat (basisBits (b + 1) x) (rExt.wires a))).trans
                  (by rw [show rExt.wires (Fin.castAdd (b + 1) 0) = ctrl from h0E, hc_eq])
              · rw [writeReg_apply_of_not_mem _ _ _ _ hqe, writeReg_apply_of_not_mem _ _ _ _ hqc]
          simp_rw [hterm]
          have hVV_inv : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
            change (rCat.embedUnitary V⁻¹ * rCat.embedUnitary V).1 = 1
            rw [← QRegister.embedUnitary_mul, inv_mul_cancel,
              show rCat.embedUnitary 1 = 1 from Subtype.ext (QRegister.embedMatrix_one _),
              Submonoid.coe_one]
          by_cases hc : β ctrl = 1
          · simp only [if_pos hc]
            have hphase_eq : ∑ x : Fin (2 ^ (b + 1)),
                phaseGradientState (b + 1) x • ket (writeReg β rCat (basisBits (b + 1) (modAddPerm (b + 1) (k % 2 ^ (b + 1)) x))) =
                Complex.exp (Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) •
                  ((rCat.embedUnitary V).1 *ᵥ ket β) := by
              rw [hcat_eq, Finset.smul_sum]
              have hre := Equiv.sum_comp (modAddPerm (b + 1) (k % 2 ^ (b + 1)))
                (fun y : Fin (2 ^ (b + 1)) ↦
                  (Complex.exp (Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) * phaseGradientState (b + 1) y) •
                    ket (writeReg β rCat (basisBits (b + 1) y)))
              simp_rw [← smul_assoc, smul_eq_mul]
              rw [← hre]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              congr 1
              simp only [phaseGradientState, modAddPerm, Equiv.coe_fn_mk]
              have hmod_val : ((x.val + k % 2 ^ (b + 1)) % 2 ^ (b + 1) : ℕ) = (x.val + k) % 2 ^ (b + 1) := by
                rw [Nat.add_mod_mod]
              have hpow_ne : (2 ^ (b + 1) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
              have hexp_eq : Complex.exp (-(2 * π * Complex.I * (((x.val + k % 2 ^ (b + 1)) % 2 ^ (b + 1) : ℕ) : ℂ)) / 2 ^ (b + 1)) *
                  Complex.exp (Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) =
                  Complex.exp (-(2 * π * Complex.I * (x.val : ℂ)) / 2 ^ (b + 1)) := by
                rw [← Complex.exp_add, hmod_val]
                have hsub : (((x.val + k) % 2 ^ (b + 1) : ℕ) : ℂ) =
                    (x.val : ℂ) + (k : ℂ) - (((x.val + k) / 2 ^ (b + 1) : ℕ) : ℂ) * (2 ^ (b + 1) : ℂ) := by
                  have hdiv := Nat.div_add_mod' (x.val + k) (2 ^ (b + 1))
                  have hle : (x.val + k) / 2 ^ (b + 1) * 2 ^ (b + 1) ≤ x.val + k := Nat.div_mul_le_self _ _
                  have : (x.val + k) % 2 ^ (b + 1) = x.val + k - (x.val + k) / 2 ^ (b + 1) * 2 ^ (b + 1) := by omega
                  rw [this, Nat.cast_sub hle]; push_cast; rfl
                have harg : -(2 * π * Complex.I * (((x.val + k) % 2 ^ (b + 1) : ℕ) : ℂ)) / (2 ^ (b + 1) : ℂ) +
                    Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ)) =
                    -(2 * π * Complex.I * (x.val : ℂ)) / (2 ^ (b + 1) : ℂ) +
                    (((x.val + k) / 2 ^ (b + 1) : ℕ) : ℂ) * (2 * π * Complex.I) := by
                  rw [hsub]; push_cast; field_simp [hpow_ne]; ring
                rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
              rw [← hexp_eq]; ring
            rw [hphase_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVV_inv, Matrix.one_mulVec, Matrix.mulVec_smul]
          · simp only [if_neg hc]
            rw [← hcat_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hVV_inv,
              Matrix.mul_one, one_smul]
        rw [hLHS_mul, ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero, if_pos h0]
        rw [embedUnitary_mulVec_ket]
        have hloc1 : localIdx rTarg β = if β ctrl = 0 then 0 else 1 := by
          apply (basisBits 1).injective; funext i; cases Subsingleton.elim i 0
          simp only [localIdx, Equiv.apply_symm_apply, rTarg, QRegister.singleton_apply]
          rcases bit_cases (β ctrl) with h | h
          · simp only [h, ↓reduceIte]; apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
          · simp only [h, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
            apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
        rw [hloc1]
        have hsum : ∑ l : Fin 2, (phaseKick1Unitary (b + 1) k).1 l (if β ctrl = 0 then 0 else 1) •
            ket (writeReg β rTarg (basisBits 1 l)) =
            (if β ctrl = 1 then Complex.exp (Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) else 1) • ket β := by
          rw [Finset.sum_eq_single (if β ctrl = 0 then (0 : Fin 2) else 1)]
          · rcases bit_cases (β ctrl) with hc0 | hc1
            · simp only [hc0, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
                phaseKick1Unitary, Matrix.diagonal_apply_eq]
              have hwr : writeReg β rTarg (basisBits 1 0) = β := by
                funext q; by_cases hq : q = ctrl
                · rw [hq, show ctrl = rTarg 0 from rfl, writeReg_apply_reg, ← show ctrl = rTarg 0 from rfl, hc0]
                  apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
                · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; cases Subsingleton.elim i 0; exact hq hi.symm)
              rw [hwr]
            · simp only [hc1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
              have hwr : writeReg β rTarg (basisBits 1 1) = β := by
                funext q; by_cases hq : q = ctrl
                · rw [hq, show ctrl = rTarg 0 from rfl, writeReg_apply_reg, ← show ctrl = rTarg 0 from rfl, hc1]
                  apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
                · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; cases Subsingleton.elim i 0; exact hq hi.symm)
              rw [hwr]; simp [phaseKick1Unitary]
          · intro j _ hj; simp [phaseKick1Unitary, Matrix.diagonal_apply_ne _ hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hsum.symm
      · have hR0 : ((rTarg.embedUnitary (phaseKick1Unitary (b + 1) k)).1 * rCat.basisOutcomeProjector 0) *ᵥ ket β = 0 := by
          rw [← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero, if_neg h0, Matrix.mulVec_zero]
        rw [hR0]
        -- By unitarity + exact restoration of `|0⟩` under `V⁻¹ * Uᴴ * V`, `P₀ (V⁻¹ U V) |β⟩ = 0`!
        set W := (rCat.embedUnitary V⁻¹).1 * (rExt.embedUnitary (bitPermUnitary πFull)).1 * (rCat.embedUnitary V).1
        have hW_star : ∀ (γ : BitAssignment n), (∀ i : Fin (b + 1), γ (rCat i) = 0) →
            Wᴴ *ᵥ ket γ =
              (if γ ctrl = 1 then Complex.exp (-(Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ)))) else 1) • ket γ := by
          intro γ hγ0
          have hcat_γ : (rCat.embedUnitary V).1 *ᵥ ket γ =
              ∑ x : Fin (2 ^ (b + 1)), phaseGradientState (b + 1) x •
                ket (writeReg γ rCat (basisBits (b + 1) x)) := by
            rw [embedUnitary_mulVec_ket]
            have hloc : localIdx rCat γ = 0 := by
              apply (basisBits (b + 1)).injective; funext i
              simp only [localIdx, Equiv.apply_symm_apply, hγ0 i]
              apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
            rw [hloc]; simp_rw [hV]
          have hWh : Wᴴ = (rCat.embedUnitary V⁻¹).1 * (rExt.embedUnitary (bitPermUnitary πFull.symm)).1 * (rCat.embedUnitary V).1 := by
            have hconj_e : ∀ {k' m' : ℕ} (r : QRegister k' m') (U : Unitary (2 ^ k')),
                (r.embedUnitary U).1ᴴ = (r.embedUnitary U⁻¹).1 := fun r U ↦ by
              have hmul' : (r.embedUnitary U).1ᴴ * (r.embedUnitary U).1 = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using (r.embedUnitary U).2.1
              have hmulR : (r.embedUnitary U).1 * (r.embedUnitary U⁻¹).1 = 1 := by
                change r.embedMatrix U.1 * r.embedMatrix U.1ᴴ = 1
                rw [← QRegister.embedMatrix_mul,
                  show U.1 * U.1ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using U.2.2,
                  QRegister.embedMatrix_one]
              calc (r.embedUnitary U).1ᴴ
                  = (r.embedUnitary U).1ᴴ * ((r.embedUnitary U).1 * (r.embedUnitary U⁻¹).1) := by rw [hmulR, Matrix.mul_one]
                _ = ((r.embedUnitary U).1ᴴ * (r.embedUnitary U).1) * (r.embedUnitary U⁻¹).1 := by rw [Matrix.mul_assoc]
                _ = (r.embedUnitary U⁻¹).1 := by rw [hmul', Matrix.one_mul]
            have hbp_inv : (bitPermUnitary πFull)⁻¹ = bitPermUnitary πFull.symm := by
              refine inv_eq_of_mul_eq_one_right ?_
              apply Subtype.ext; apply matrix_ext_ket; intro δ
              rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, Submonoid.coe_one, Matrix.one_mulVec]
              have h1 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (1 + (b + 1))) πFull.symm δ
              have h2 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (1 + (b + 1))) πFull (πFull.symm δ)
              rw [QRegister.whole_embedUnitary] at h1 h2
              rw [h1, show writeReg δ (QRegister.whole (1 + (b + 1))) (πFull.symm fun i ↦ δ ((QRegister.whole (1 + (b + 1))).wires i)) = πFull.symm δ from
                    funext fun i ↦ writeReg_apply_reg δ _ _ i,
                  h2, show writeReg (πFull.symm δ) (QRegister.whole (1 + (b + 1))) (πFull fun i ↦ (πFull.symm δ) ((QRegister.whole (1 + (b + 1))).wires i)) = πFull (πFull.symm δ) from
                    funext fun i ↦ writeReg_apply_reg _ _ _ i,
                  Equiv.apply_symm_apply]
            have h1 : (rCat.embedUnitary V).1ᴴ = (rCat.embedUnitary V⁻¹).1 := hconj_e rCat V
            have h2 : (rCat.embedUnitary V⁻¹).1ᴴ = (rCat.embedUnitary V).1 := by rw [hconj_e rCat V⁻¹, inv_inv]
            have h3 : (rExt.embedUnitary (bitPermUnitary πFull)).1ᴴ = (rExt.embedUnitary (bitPermUnitary πFull.symm)).1 := by
              rw [hconj_e rExt _, hbp_inv]
            dsimp only [W]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [h1, h2, h3]
          rw [hWh, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcat_γ, Matrix.mulVec_sum]
          have hterm : ∀ x : Fin (2 ^ (b + 1)),
              (rExt.embedUnitary (bitPermUnitary πFull.symm)).1 *ᵥ
                (phaseGradientState (b + 1) x • ket (writeReg γ rCat (basisBits (b + 1) x))) =
              phaseGradientState (b + 1) x •
                ket (writeReg γ rCat (basisBits (b + 1)
                  (if γ ctrl = 1 then (modAddPerm (b + 1) (k % 2 ^ (b + 1))).symm x else x))) := fun x ↦ by
            rw [Matrix.mulVec_smul, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1; congr 1
            have h0E : rExt 0 = ctrl := by rw [show (0 : Fin (1 + (b + 1))) = Fin.castAdd (b + 1) 0 from rfl, QRegister.concat_apply_left]; rfl
            have hc_eq : writeReg γ rCat (basisBits (b + 1) x) ctrl = γ ctrl :=
              writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact hcc.ne 0 i hi.symm)
            funext q
            by_cases hqc : q ∈ Set.range rCat.wires
            · rcases hqc with ⟨i, rfl⟩
              have hiE : rCat i = rExt (Fin.natAdd 1 i) := (QRegister.concat_apply_right ..).symm
              rw [hiE, writeReg_apply_reg, ← hiE, writeReg_apply_reg]
              have h0_ext : writeReg γ rCat (basisBits (b + 1) x) (rExt 0) = γ ctrl := by
                rw [h0E, hc_eq]
              rw [show πFull = pkPerm b k from rfl, pkPerm_symm_apply_nat, h0_ext]
              by_cases hc : γ ctrl = 1
              · rw [if_pos hc, if_pos hc]
                have hbv : (⟨bitsVal (fun a : Fin (b + 1) ↦ writeReg γ rCat (basisBits (b + 1) x) (rExt (Fin.natAdd 1 a))),
                    bitsVal_lt _⟩ : Fin (2 ^ (b + 1))) = x := by
                  apply (basisBits (b + 1)).injective; funext a
                  have hba : (fun a' : Fin (b + 1) ↦ writeReg γ rCat (basisBits (b + 1) x) (rExt (Fin.natAdd 1 a'))) =
                      basisBits (b + 1) x := funext fun a' ↦ by
                    rw [QRegister.concat_apply_right, writeReg_apply_reg]
                  rw [hba]
                  exact congrFun (Equiv.apply_symm_apply (basisBits (b + 1)) (basisBits (b + 1) x)) a
                rw [hbv]
              · rw [if_neg hc, if_neg hc, QRegister.concat_apply_right, writeReg_apply_reg]
            · rw [writeReg_apply_of_not_mem _ _ _ _ hqc]
              by_cases hqe : q ∈ Set.range rExt.wires
              · rcases hqe with ⟨idx, rfl⟩; rw [writeReg_apply_reg]
                have hqctrl : rExt idx = ctrl := by
                  revert hqc; refine Fin.addCases (fun a _ ↦ by
                    cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left]; rfl)
                    (fun a hqc' ↦ by
                      exfalso; exact hqc' ⟨a, (QRegister.concat_apply_right rTarg rCat hcc a).symm⟩) idx
                have hidx0 : idx = Fin.castAdd (b + 1) 0 := rExt.wires.injective (hqctrl.trans h0E.symm)
                rw [hidx0, show πFull = pkPerm b k from rfl]
                exact (pkPerm_symm_apply_0 b k (fun a ↦ writeReg γ rCat (basisBits (b + 1) x) (rExt.wires a))).trans
                  (by rw [show rExt.wires (Fin.castAdd (b + 1) 0) = ctrl from h0E, hc_eq])
              · rw [writeReg_apply_of_not_mem _ _ _ _ hqe, writeReg_apply_of_not_mem _ _ _ _ hqc]
          simp_rw [hterm]
          have hVV_inv : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
            change (rCat.embedUnitary V⁻¹ * rCat.embedUnitary V).1 = 1
            rw [← QRegister.embedUnitary_mul, inv_mul_cancel,
              show rCat.embedUnitary 1 = 1 from Subtype.ext (QRegister.embedMatrix_one _),
              Submonoid.coe_one]
          by_cases hc : γ ctrl = 1
          · simp only [if_pos hc]
            have hphase_eq : ∑ x : Fin (2 ^ (b + 1)),
                phaseGradientState (b + 1) x • ket (writeReg γ rCat (basisBits (b + 1) ((modAddPerm (b + 1) (k % 2 ^ (b + 1))).symm x))) =
                Complex.exp (-(Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ)))) •
                  ((rCat.embedUnitary V).1 *ᵥ ket γ) := by
              rw [hcat_γ, Finset.smul_sum]
              have hre := Equiv.sum_comp (modAddPerm (b + 1) (k % 2 ^ (b + 1)))
                (fun x : Fin (2 ^ (b + 1)) ↦
                  phaseGradientState (b + 1) x • ket (writeReg γ rCat (basisBits (b + 1) ((modAddPerm (b + 1) (k % 2 ^ (b + 1))).symm x))))
              rw [← hre]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Equiv.symm_apply_apply, smul_smul]; congr 1
              simp only [phaseGradientState, modAddPerm, Equiv.coe_fn_mk]
              have hmod_val : ((y.val + k % 2 ^ (b + 1)) % 2 ^ (b + 1) : ℕ) = (y.val + k) % 2 ^ (b + 1) :=
                Nat.add_mod_mod y.val k (2 ^ (b + 1))
              have hpow_ne : (2 ^ (b + 1) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
              have hsub : (((y.val + k) % 2 ^ (b + 1) : ℕ) : ℂ) =
                  (y.val : ℂ) + (k : ℂ) - (((y.val + k) / 2 ^ (b + 1) : ℕ) : ℂ) * (2 ^ (b + 1) : ℂ) := by
                have hdiv := Nat.div_add_mod' (y.val + k) (2 ^ (b + 1))
                have hle : (y.val + k) / 2 ^ (b + 1) * 2 ^ (b + 1) ≤ y.val + k := Nat.div_mul_le_self _ _
                have : (y.val + k) % 2 ^ (b + 1) = y.val + k - (y.val + k) / 2 ^ (b + 1) * 2 ^ (b + 1) := by omega
                rw [this, Nat.cast_sub hle]; push_cast; rfl
              have harg : -(2 * π * Complex.I * (((y.val + k % 2 ^ (b + 1)) % 2 ^ (b + 1) : ℕ) : ℂ)) / (2 ^ (b + 1) : ℂ) =
                  -(2 * π * Complex.I * (y.val : ℂ)) / (2 ^ (b + 1) : ℂ) +
                  -(Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) +
                  (((y.val + k) / 2 ^ (b + 1) : ℕ) : ℂ) * (2 * π * Complex.I) := by
                rw [hmod_val, hsub]; push_cast; field_simp [hpow_ne]; ring
              rw [show -(2 * π * Complex.I * (((y.val + k % 2 ^ (b + 1)) % 2 ^ (b + 1) : ℕ) : ℂ)) / 2 ^ (b + 1) =
                -(2 * π * Complex.I * (y.val : ℂ)) / 2 ^ (b + 1) +
                -(Complex.I * (2 * π * (k : ℝ) / (2 ^ (b + 1) : ℝ))) +
                (((y.val + k) / 2 ^ (b + 1) : ℕ) : ℂ) * (2 * π * Complex.I) from harg,
                Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_add]
              ring
            rw [hphase_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVV_inv, Matrix.one_mulVec]
          · simp only [if_neg hc]
            rw [← hcat_γ, Matrix.mulVec_mulVec, hVV_inv, Matrix.one_mulVec, one_smul]
        -- Now prove entrywise `((P₀ * W) *ᵥ ket β) i = 0`!
        funext i
        have hP0_entry : ∀ (vec : Fin (2 ^ n) → ℂ),
            (rCat.basisOutcomeProjector 0 *ᵥ vec) i =
              if ∀ j : Fin (b + 1), basisBits n i (rCat j) = 0 then vec i else 0 := fun vec ↦ by
          have hP_diag : ∀ a b_idx : Fin (2 ^ n), rCat.basisOutcomeProjector 0 a b_idx =
              if a = b_idx then (if ∀ j : Fin (b + 1), basisBits n a (rCat j) = 0 then 1 else 0) else 0 := fun a b_idx ↦ by
            have hk := congrFun (ket_basisOutcomeProjector_zero rCat (basisBits n b_idx)) a
            simp only [Matrix.mulVec, dotProduct, ket, basisState, Equiv.symm_apply_apply,
              Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
            split_ifs at hk ⊢ <;> simp_all
          simp only [Matrix.mulVec, dotProduct, hP_diag, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, one_mul]
        rw [← Matrix.mulVec_mulVec, hP0_entry]
        by_cases hi0 : ∀ j : Fin (b + 1), basisBits n i (rCat j) = 0
        · rw [if_pos hi0]
          have he : (W *ᵥ ket β) i = star ((Wᴴ *ᵥ ket (basisBits n i)) ((basisBits n).symm β)) := by
            simp only [Matrix.mulVec, dotProduct, ket, basisState, Equiv.symm_apply_apply,
              Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Matrix.conjTranspose_apply, star_star]
          rw [he, hW_star (basisBits n i) hi0]
          simp only [Pi.smul_apply, smul_eq_mul, ket, basisState, Equiv.symm_apply_apply, Pi.single_apply]
          have hne : (basisBits n).symm β ≠ i := fun h ↦ h0 (by
            have := congrArg (basisBits n) h; rw [Equiv.apply_symm_apply] at this
            intro j; rw [this]; exact hi0 j)
          rw [if_neg hne, mul_zero, star_zero]; rfl
        · rw [if_neg hi0]; rfl

/-! ## Section 3: Exact Inverse Catalytic Givens Gate (`8 * w - 4` `T`, `0` `TOFF`, `0` Error) -/

/-- Pure-Clifford `Z` gate implemented as `S ;; S` (`0` `T`, `0` `TOFF`). -/
def zCirc {n : ℕ} (q : Wire n) : Circuit n :=
  Circuit.S q ;;ᶜ Circuit.S q

private theorem zCirc_mul_givens2_mul_zCirc (α : ℝ) :
    ((zCirc (0 : Wire 2)).eval.1) * (givens2Unitary α).1 * ((zCirc (0 : Wire 2)).eval.1) =
    (givens2Unitary α).1ᴴ := by
  have hZ : (zCirc (0 : Wire 2)).eval.1 =
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val % 2 = 0 then (1 : ℂ) else -1) := by
    apply matrix_ext_ket; intro γ
    rw [zCirc, eval_seq_mulVec, ket_S, Matrix.mulVec_smul, ket_S, smul_smul]
    funext i; rw [Matrix.mulVec_diagonal]
    have hmod : ((basisBits 2).symm γ).val % 2 = (γ 0).val := by
      have h := basisBits_val_eq_div_mod γ 0
      rw [show ((basisBits 2).symm γ).val = bitsVal γ from rfl]
      simpa using h.symm
    rcases bit_cases (γ 0) with h0 | h1
    · by_cases hi : i = (basisBits 2).symm γ
      · subst hi; simp [h0, hmod, ket, basisState]
      · simp [ket, basisState, Pi.single_eq_of_ne hi]
    · by_cases hi : i = (basisBits 2).symm γ
      · subst hi; simp [h1, hmod, ket, basisState, Complex.I_mul_I]
      · simp [ket, basisState, Pi.single_eq_of_ne hi]
  ext i j
  rw [hZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [givens2Unitary, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]

/-- Exact inverse catalytic Givens gate (`Z q0 ;; givensGateDyn ;; Z q0`):
uses **exact same `8 * w - 4` `T` gates**, `0` `TOFF` gates, and `0` approximation error! -/
def givensGateInvDyn {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    (hq01 : q0 ≠ q1)
    (h0a : (QRegister.singleton q0).DisjointWires rAng)
    (h0m : (QRegister.singleton q0).DisjointWires rMask)
    (h0c : (QRegister.singleton q0).DisjointWires rCatTop)
    (h0an : (QRegister.singleton q0).DisjointWires rAnc)
    (h1a : (QRegister.singleton q1).DisjointWires rAng)
    (h1m : (QRegister.singleton q1).DisjointWires rMask)
    (h1c : (QRegister.singleton q1).DisjointWires rCatTop)
    (h1an : (QRegister.singleton q1).DisjointWires rAnc)
    (ham : rAng.DisjointWires rMask)
    (hac : rAng.DisjointWires rCatTop)
    (haan : rAng.DisjointWires rAnc)
    (hmc : rMask.DisjointWires rCatTop)
    (hman : rMask.DisjointWires rAnc)
    (hcan : rCatTop.DisjointWires rAnc) : DynamicCircuit Var n :=
  .seq (.circuit (zCirc q0))
    (.seq (givensGateDyn v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan)
      (.circuit (zCirc q0)))

theorem count_T_givensGateInvDyn {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan :
    (givensGateInvDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
      hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan).count PrimitiveGate.T =
      8 * w - 4 := by
  simp [givensGateInvDyn, zCirc, DynamicCircuit.count, count_T_givensGateDyn]

theorem count_TOFF_givensGateInvDyn {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan :
    (givensGateInvDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
      hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan).count PrimitiveGate.TOFF =
      0 := by
  simp [givensGateInvDyn, zCirc, DynamicCircuit.count, count_TOFF_givensGateDyn]

private theorem zCirc0_eval_diag :
    (zCirc (0 : Wire 2)).eval.1 =
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val % 2 = 0 then (1 : ℂ) else -1) := by
  apply matrix_ext_ket; intro γ
  rw [zCirc, eval_seq_mulVec, ket_S, Matrix.mulVec_smul, ket_S, smul_smul]
  funext i; rw [Matrix.mulVec_diagonal]
  have hmod : ((basisBits 2).symm γ).val % 2 = (γ 0).val := by
    rw [show ((basisBits 2).symm γ).val = bitsVal γ from rfl]
    simpa using (basisBits_val_eq_div_mod γ 0).symm
  rcases bit_cases (γ 0) with h | h
  · by_cases hi : i = (basisBits 2).symm γ
    · subst hi; simp [h, hmod, ket, basisState]
    · simp [ket, basisState, Pi.single_eq_of_ne hi]
  · by_cases hi : i = (basisBits 2).symm γ
    · subst hi; simp [h, hmod, ket, basisState, Complex.I_mul_I]
    · simp [ket, basisState, Pi.single_eq_of_ne hi]

private theorem z_mul_givensCtrl_mul_z (w : ℕ) :
    ((prefixRegK (1 + 1) w (by omega) : QRegister 2 (2 + w)).embedUnitary (zCirc (0 : Wire 2)).eval) *
      (givensCtrlUnitary w *
        ((prefixRegK (1 + 1) w (by omega) : QRegister 2 (2 + w)).embedUnitary (zCirc (0 : Wire 2)).eval)) =
    (givensCtrlUnitary w)⁻¹ := by
  let U_Z : Unitary (2 ^ ((1 + 1) + w)) :=
    (prefixRegK (1 + 1) w (by omega) : QRegister 2 (2 + w)).embedUnitary (zCirc (0 : Wire 2)).eval
  show U_Z * (givensCtrlUnitary w * U_Z) = (givensCtrlUnitary w)⁻¹
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  let rP : QRegister 2 (2 + w) := prefixRegK 2 w (by omega)
  have hZ_ket : ∀ δ : BitAssignment (2 + w),
      U_Z.1 *ᵥ ket δ = (if δ 0 = 0 then (1 : ℂ) else -1) • ket δ := fun δ ↦ by
    change (rP.embedUnitary (zCirc (0 : Wire 2)).eval).1 *ᵥ ket δ = _
    rw [embedUnitary_mulVec_ket, Finset.sum_eq_single (localIdx rP δ)]
    · have hwr : writeReg δ rP (basisBits 2 (localIdx rP δ)) = δ := by
        funext q; by_cases hq : q ∈ Set.range rP.wires
        · rcases hq with ⟨i, rfl⟩; rw [writeReg_apply_reg]; simp [localIdx]
        · exact writeReg_apply_of_not_mem _ _ _ _ hq
      have hmod : (localIdx rP δ).val % 2 = (δ 0).val := by
        have h := basisBits_val_eq_div_mod (fun i : Fin 2 ↦ δ (rP i)) 0
        have hr0 : rP 0 = (0 : Wire (2 + w)) := Fin.ext (by change 0 + 0 = 0; omega)
        change bitsVal (fun i : Fin 2 ↦ δ (rP i)) % 2 = (δ 0).val
        simpa [hr0] using h.symm
      rw [hwr, zCirc0_eval_diag, Matrix.diagonal_apply_eq]
      rcases bit_cases (δ 0) with h | h <;> simp [h, hmod]
    · intro l _ hl; rw [zCirc0_eval_diag, Matrix.diagonal_apply_ne _ hl, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ_mat : U_Z.1 = Matrix.diagonal (fun i : Fin (2 ^ (2 + w)) ↦
      if basisBits (2 + w) i 0 = 0 then (1 : ℂ) else -1) := by
    apply matrix_ext_ket; intro δ; rw [hZ_ket]
    ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ket, basisState, Pi.single_apply]
    by_cases hi : i = (basisBits (2 + w)).symm δ
    · subst hi; simp only [if_pos rfl, Equiv.apply_symm_apply, mul_one]
    · rw [if_neg hi, mul_zero, mul_zero]
  have hG_inv : ((givensCtrlUnitary w)⁻¹).1 = (givensCtrlUnitary w).1ᴴ := by
    have h1 : ((givensCtrlUnitary w)⁻¹).1 * (givensCtrlUnitary w).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (givensCtrlUnitary w))
    have h2 : (givensCtrlUnitary w).1 * (givensCtrlUnitary w).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (givensCtrlUnitary w).2.2
    calc ((givensCtrlUnitary w)⁻¹).1
        = ((givensCtrlUnitary w)⁻¹).1 * ((givensCtrlUnitary w).1 * (givensCtrlUnitary w).1ᴴ) := by
          rw [h2, Matrix.mul_one]
      _ = (((givensCtrlUnitary w)⁻¹).1 * (givensCtrlUnitary w).1) * (givensCtrlUnitary w).1ᴴ := by
          rw [Matrix.mul_assoc]
      _ = (givensCtrlUnitary w).1ᴴ := by rw [h1, Matrix.one_mul]
  have hZ2 : ∀ (α : ℝ) (a2 b2 : Fin 4),
      (if basisBits 2 a2 0 = 0 then (1 : ℂ) else -1) *
        ((givens2Unitary α).1 a2 b2 * (if basisBits 2 b2 0 = 0 then (1 : ℂ) else -1)) =
      star ((givens2Unitary α).1 b2 a2) := fun α a2 b2 ↦ by
    have hconj := congrFun (congrFun (zCirc_mul_givens2_mul_zCirc α) a2) b2
    have hZdiag : (zCirc (0 : Wire 2)).eval.1 =
        Matrix.diagonal (fun x : Fin 4 ↦ if basisBits 2 x 0 = 0 then (1 : ℂ) else -1) := by
      apply matrix_ext_ket; intro δ
      rw [zCirc, eval_seq_mulVec, ket_S, Matrix.mulVec_smul, ket_S, smul_smul]
      funext x; rw [Matrix.mulVec_diagonal]
      rcases bit_cases (δ 0) with h | h
      · by_cases hx : x = (basisBits 2).symm δ
        · subst hx; simp [h, ket, basisState]
        · simp [ket, basisState, Pi.single_eq_of_ne hx]
      · by_cases hx : x = (basisBits 2).symm δ
        · subst hx; simp [h, ket, basisState, Complex.I_mul_I]
        · simp [ket, basisState, Pi.single_eq_of_ne hx]
    rw [hZdiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply] at hconj
    simpa only [mul_assoc] using hconj
  rw [hG_inv, Submonoid.coe_mul, Submonoid.coe_mul, hZ_mat]
  ext i
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mulVec, dotProduct,
    ket, basisState, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single ((basisBits (2 + w)).symm γ)]
  · rw [Finset.sum_eq_single ((basisBits (2 + w)).symm γ)]
    · simp only [Pi.single_eq_same, mul_one]
      dsimp only [givensCtrlUnitary]
      rw [Equiv.apply_symm_apply]
      by_cases ha : ∀ a : Fin w, basisBits (2 + w) i (Fin.natAdd 2 a) = γ (Fin.natAdd 2 a)
      · have ha' : ∀ a : Fin w, γ (Fin.natAdd 2 a) = basisBits (2 + w) i (Fin.natAdd 2 a) :=
          fun a ↦ (ha a).symm
        rw [if_pos ha, if_pos ha']
        have hval : bitsVal (fun a : Fin w ↦ γ (Fin.natAdd 2 a)) =
            bitsVal (fun a : Fin w ↦ basisBits (2 + w) i (Fin.natAdd 2 a)) :=
          congrArg bitsVal (funext ha')
        rw [hval]
        set i2 := (basisBits 2).symm (fun a : Fin 2 ↦ basisBits (2 + w) i (Fin.castAdd w a))
        set j2 := (basisBits 2).symm (fun a : Fin 2 ↦ γ (Fin.castAdd w a))
        have hi0 : basisBits (2 + w) i 0 = basisBits 2 i2 0 := by
          rw [Equiv.apply_symm_apply]; rfl
        have hj0 : γ 0 = basisBits 2 j2 0 := by
          rw [Equiv.apply_symm_apply]; rfl
        rw [hi0, hj0]; exact hZ2 _ i2 j2
      · have ha' : ¬ ∀ a : Fin w, γ (Fin.natAdd 2 a) = basisBits (2 + w) i (Fin.natAdd 2 a) :=
          fun h ↦ ha fun a ↦ (h a).symm
        simp [ha, ha']
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem givensGateInvDyn_compile {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) (w : ℕ)
    (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan :
    (givensGateInvDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
      hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan).compile =
    .qSeq (DynamicCircuit.circuit (Var := Var) (zCirc q0)).compile
      (.qSeq (givensGateDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan).compile
        (DynamicCircuit.circuit (Var := Var) (zCirc q0)).compile) := rfl

private theorem zCirc_cleanSim_givens {Var : Type} [DecidableEq Var] {n : ℕ}
    (w : ℕ) (q0 q1 : Wire n) (rAng rMask : QRegister w n) (rAnc : QRegister (w - 1) n)
    (hq01 : q0 ≠ q1)
    (h0a : (QRegister.singleton q0).DisjointWires rAng)
    (h0m : (QRegister.singleton q0).DisjointWires rMask)
    (h0an : (QRegister.singleton q0).DisjointWires rAnc)
    (h1a : (QRegister.singleton q1).DisjointWires rAng)
    (h1m : (QRegister.singleton q1).DisjointWires rMask)
    (h1an : (QRegister.singleton q1).DisjointWires rAnc)
    (ham : rAng.DisjointWires rMask)
    (haan : rAng.DisjointWires rAnc)
    (hman : rMask.DisjointWires rAnc) :
    let h01 : (QRegister.singleton q0).DisjointWires (QRegister.singleton q1) := by
      rw [QRegister.disjoint_iff]; intro i j; simpa using hq01
    let rQ := (QRegister.singleton q0).concat (QRegister.singleton q1) h01
    let hqa : rQ.DisjointWires rAng := disjoint_concat_left h01 h0a h1a
    let rTarget := rQ.concat rAng hqa
    let rScr := rMask.concat rAnc hman
    let U_Z : Unitary (2 ^ ((1 + 1) + w)) :=
      (prefixRegK (1 + 1) w (by omega) : QRegister 2 (2 + w)).embedUnitary (zCirc (0 : Wire 2)).eval
    CleanSim rTarget rScr U_Z (.circuit (Var := Var) (zCirc q0)) := by
  intro h01 rQ hqa rTarget rScr U_Z
  refine CleanSim.ofCircuit_eq rTarget rScr (disjoint_concat_left hqa
    (disjoint_concat_left h01 (disjoint_concat_right hman h0m h0an) (disjoint_concat_right hman h1m h1an))
    (disjoint_concat_right hman ham haan)) (zCirc q0) U_Z ?_
  have hcomp : regComp rTarget (prefixRegK (1 + 1) w (by omega)) = rQ := by
    ext i
    have hi : (prefixRegK (1 + 1) w (by omega) : QRegister (1 + 1) ((1 + 1) + w)) i = Fin.castAdd w i :=
      Fin.ext (by change 0 + i.val = i.val; omega)
    apply congrArg Fin.val
    change rTarget.wires ((prefixRegK (1 + 1) w (by omega)) i) = rQ.wires i
    rw [hi]; exact QRegister.concat_apply_left rQ rAng _ i
  change (zCirc q0).eval.1 = (rTarget.embedUnitary ((prefixRegK (1 + 1) w (by omega)).embedUnitary _)).1
  rw [← embedUnitary_regComp, hcomp]
  apply matrix_ext_ket; intro β
  rw [zCirc, eval_seq_mulVec, ket_S, Matrix.mulVec_smul, ket_S, smul_smul]
  rw [embedUnitary_mulVec_ket, Finset.sum_eq_single (localIdx rQ β)]
  · have hwr : writeReg β rQ (basisBits 2 (localIdx rQ β)) = β := by
      funext q; by_cases hq : q ∈ Set.range rQ.wires
      · rcases hq with ⟨i, rfl⟩; rw [writeReg_apply_reg]; simp [localIdx]
      · exact writeReg_apply_of_not_mem _ _ _ _ hq
    have hmod : (localIdx rQ β).val % 2 = (β q0).val := by
      have h := basisBits_val_eq_div_mod (fun i : Fin 2 ↦ β (rQ i)) 0
      have hr0 : rQ 0 = q0 := by
        rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl, QRegister.concat_apply_left]; rfl
      change bitsVal (fun i : Fin 2 ↦ β (rQ i)) % 2 = (β q0).val
      simpa [hr0] using h.symm
    rw [hwr, zCirc0_eval_diag, Matrix.diagonal_apply_eq]
    rcases bit_cases (β q0) with h | h <;> simp [h, hmod, Complex.I_mul_I]
  · intro l _ hl; rw [zCirc0_eval_diag, Matrix.diagonal_apply_ne _ hl, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact catalytic realization of `(givensCtrlUnitary w)⁻¹` (`8 * w - 4` `T`, `0` `TOFF`,
`0` error!). -/
theorem givensGateInvDyn_cat {Var : Type} [DecidableEq Var] {n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat)
    (q0 q1 : Wire n) (rAng rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAnc : QRegister (w - 1) n)
    (hq01 : q0 ≠ q1)
    (h0a : (QRegister.singleton q0).DisjointWires rAng)
    (h0m : (QRegister.singleton q0).DisjointWires rMask)
    (h0c : (QRegister.singleton q0).DisjointWires rCat)
    (h0an : (QRegister.singleton q0).DisjointWires rAnc)
    (h1a : (QRegister.singleton q1).DisjointWires rAng)
    (h1m : (QRegister.singleton q1).DisjointWires rMask)
    (h1c : (QRegister.singleton q1).DisjointWires rCat)
    (h1an : (QRegister.singleton q1).DisjointWires rAnc)
    (ham : rAng.DisjointWires rMask)
    (hac : rAng.DisjointWires rCat)
    (haan : rAng.DisjointWires rAnc)
    (hmc : rMask.DisjointWires rCat)
    (hman : rMask.DisjointWires rAnc)
    (hcan : rCat.DisjointWires rAnc) :
    let h01 : (QRegister.singleton q0).DisjointWires (QRegister.singleton q1) := by
      rw [QRegister.disjoint_iff]; intro i j; simpa using hq01
    let rQ := (QRegister.singleton q0).concat (QRegister.singleton q1) h01
    let hqa : rQ.DisjointWires rAng := disjoint_concat_left h01 h0a h1a
    let rTarget := rQ.concat rAng hqa
    let rCatTop : QRegister w n := regComp rCat (QRegister.block (bCat - w) w (by omega))
    let rScr := rMask.concat rAnc hman
    let hsc : rScr.DisjointWires rCat := disjoint_concat_left hman hmc hcan.symm
    let hdisj : rTarget.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_left hqa
        (disjoint_concat_left h01
          (disjoint_concat_right hsc (disjoint_concat_right hman h0m h0an) h0c)
          (disjoint_concat_right hsc (disjoint_concat_right hman h1m h1an) h1c))
        (disjoint_concat_right hsc (disjoint_concat_right hman ham haan) hac)
    RealizesCatalyticSubroutine rTarget rScr rCat hsc hdisj (givensCtrlUnitary w)⁻¹
      (givensGateInvDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m
        (by rw [QRegister.disjoint_iff]; intro i j; exact h0c.ne i ⟨bCat - w + j.val, by omega⟩)
        h0an h1a h1m
        (by rw [QRegister.disjoint_iff]; intro i j; exact h1c.ne i ⟨bCat - w + j.val, by omega⟩)
        h1an ham
        (by rw [QRegister.disjoint_iff]; intro i j; exact hac.ne i ⟨bCat - w + j.val, by omega⟩)
        haan
        (by rw [QRegister.disjoint_iff]; intro i j; exact hmc.ne i ⟨bCat - w + j.val, by omega⟩)
        hman
        (by rw [QRegister.disjoint_iff]; intro i j; exact hcan.ne ⟨bCat - w + i.val, by omega⟩ j)).compile := by
  intro h01 rQ hqa rTarget rCatTop rScr hsc hdisj
  have hmid := givensGateDyn_cat (Var := Var) v w hw q0 q1 rAng rMask rCat rAnc
    hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan
  have hZ_cs := zCirc_cleanSim_givens (Var := Var) w q0 q1 rAng rMask rAnc
    hq01 h0a h0m h0an h1a h1m h1an ham haan hman
  have hZ_cat := RealizesCatalyticSubroutine.ofCleanSim rTarget rScr rCat hsc hdisj
    ((prefixRegK (1 + 1) w (by omega) : QRegister 2 (2 + w)).embedUnitary (zCirc (0 : Wire 2)).eval)
    (DynamicCircuit.circuit (Var := Var) (zCirc q0)) hZ_cs
  have h1 := RealizesCatalyticSubroutine.seq hmid hZ_cat
  have h2 := RealizesCatalyticSubroutine.seq hZ_cat h1
  rw [givensGateInvDyn_compile]
  have hU_eq := z_mul_givensCtrl_mul_z w
  rw [← mul_assoc] at hU_eq
  exact RealizesCatalyticSubroutine.ofEq hU_eq h2

end QuantumComputation.THC
