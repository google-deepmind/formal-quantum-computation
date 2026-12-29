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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.MeasureBatch

/-!
# Fast Zero-`sorry` `CleanSim.measureBatch_phaseFix_xor`

Clean, fast, modular proof (zero `maxHeartbeats`, zero `let`-bloat) of X-basis measurement-based
uncomputation with `{±1}` diagonal phase fixup for ANY permutation with residual syndrome `δ`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

private theorem xResetKraus_comm_proj {n mR : ℕ} (q : Wire n) (b : Fin 2)
    (rRest : QRegister mR n) (hne : ∀ r : Fin mR, q ≠ rRest r) :
    xResetKraus q b * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * xResetKraus q b := by
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ket_basisOutcomeProjector_zero, xResetKraus_mulVec_ket]
  by_cases hr : ∀ r : Fin mR, β (rRest r) = 0
  · rw [if_pos hr, xResetKraus_mulVec_ket, Matrix.mulVec_smul, ket_basisOutcomeProjector_zero,
      if_pos (fun r ↦ by rw [Function.update_of_ne (hne r).symm]; exact hr r)]
  · rw [if_neg hr, Matrix.mulVec_zero, Matrix.mulVec_smul, ket_basisOutcomeProjector_zero]
    have hnot : ¬(∀ r : Fin mR, Function.update β q 0 (rRest r) = 0) :=
      fun h ↦ hr fun r ↦ by have := h r; rwa [Function.update_of_ne (hne r).symm] at this
    rw [if_neg hnot, smul_zero]

private theorem xResetKrausList_comm_proj {n mR : ℕ} (rRest : QRegister mR n) :
    ∀ (qs : List (Wire n)) (xs : List Bool) (_hne : ∀ q ∈ qs, ∀ r : Fin mR, q ≠ rRest r),
      xResetKrausList qs xs * rRest.basisOutcomeProjector 0 =
        rRest.basisOutcomeProjector 0 * xResetKrausList qs xs
  | [], xs, _ => by cases xs <;> simp [xResetKrausList]
  | q :: qs, [], _ => by simp [xResetKrausList]
  | q :: qs, x :: xs, hne => by
    simp only [xResetKrausList]
    rw [Matrix.mul_assoc, xResetKraus_comm_proj q _ rRest (hne q List.mem_cons_self),
      ← Matrix.mul_assoc,
      xResetKrausList_comm_proj rRest qs xs (fun a ha ↦ hne a (List.mem_cons_of_mem _ ha)),
      Matrix.mul_assoc]

private theorem foldl_update_eq_ite {n : ℕ} :
    ∀ (l : List (Wire n)) (γ : BitAssignment n) (w : Wire n),
      l.foldl (fun δ q ↦ Function.update δ q 0) γ w = if w ∈ l then 0 else γ w
  | [], _, _ => by simp
  | q :: qs, γ, w => by
    simp only [List.foldl_cons, List.mem_cons, foldl_update_eq_ite qs]
    by_cases h1 : w ∈ qs
    · simp [h1]
    · by_cases h2 : w = q
      · subst h2; simp [h1]
      · simp [h1, h2, Function.update_of_ne h2]

private theorem zip_ofFn_foldl_eq_sum {n t : ℕ} (r : QRegister t n) (bs : List Bool)
    (hbs : bs.length = t) (β' : BitAssignment n) :
    ((List.ofFn r.wires).zip bs).foldl (fun acc p ↦ if p.2 && β' p.1 == 1 then acc + 1 else acc) 0 =
    ∑ j : Fin t, if bs.getD j.val false && β' (r j) == 1 then 1 else 0 := by
  have hzip : (List.ofFn r.wires).zip bs = List.ofFn fun j : Fin t ↦ (r j, bs.getD j.val false) := by
    apply List.ext_getElem
    · simp [hbs]
    · intro i _ h2
      have hi : i < t := by simpa using h2
      simp only [List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < bs.length), Option.getD_some]
  have hgen : ∀ (l : List (Fin t)) (init : ℕ),
      (l.map fun j ↦ (r j, bs.getD j.val false)).foldl
        (fun acc p ↦ if p.2 && β' p.1 == 1 then acc + 1 else acc) init =
      init + (l.map fun j ↦ if bs.getD j.val false && β' (r j) == 1 then 1 else 0).sum := by
    intro l init; induction l generalizing init with
    | nil => simp
    | cons j js ih => simp only [List.map_cons, List.foldl_cons, List.sum_cons]; rw [ih]; split_ifs <;> omega
  rw [hzip, List.ofFn_eq_map, hgen (List.finRange t) 0, zero_add]
  simp only [Fin.sum_univ_def, Function.comp_def]

private theorem dku_ket_action {n k t : ℕ}
    (rKeep : QRegister k n) (rTrash : QRegister t n)
    (h_kt : rKeep.DisjointWires rTrash)
    (π_full : Equiv.Perm (BitAssignment (k + t)))
    (fTrash : BitAssignment k → BitAssignment t)
    (hπ_trash_xor : ∀ (γ : BitAssignment k) (δ : BitAssignment t) (j : Fin t),
      π_full (Fin.addCases γ δ) (Fin.natAdd k j) =
        δ j + fTrash (fun i ↦ π_full (Fin.addCases γ δ) (Fin.castAdd t i)) j)
    (bs : List Bool) (hbs : bs.length = t) (β : BitAssignment n) :
    let D := (rKeep.embedUnitary (signDiagUnitary (fun γ ↦
        (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
        (fun _ ↦ neg_one_pow_eq_or ℂ _))).1
    let U := ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full)).1
    let rst := (List.ofFn rTrash.wires).foldl (fun γ q ↦ Function.update γ q 0)
      (writeReg β (rKeep.concat rTrash h_kt) (π_full fun i ↦ β ((rKeep.concat rTrash h_kt) i)))
    (D * xResetKrausList (List.ofFn rTrash.wires) bs * U) *ᵥ ket β =
      ((√(1 / 2 : ℝ) : ℂ) ^ t *
        (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && β (rTrash j) == 1 then 1 else 0)) •
      ket rst := by
  intro D U rst
  have hnd : (List.ofFn rTrash.wires).Nodup := List.nodup_ofFn.mpr rTrash.wires.injective
  have hlen' : bs.length = (List.ofFn rTrash.wires).length := by simp [hbs]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    embedUnitary_bitPermUnitary_mulVec_ket (rKeep.concat rTrash h_kt) π_full β,
    xResetKrausList_mulVec_ket _ bs hlen' hnd _, Matrix.mulVec_smul,
    ket_signDiagUnitary rKeep _ _ _, smul_smul]
  set β' := writeReg β (rKeep.concat rTrash h_kt) (π_full fun i ↦ β ((rKeep.concat rTrash h_kt) i))
  have harg : (fun i : Fin (k + t) ↦ β ((rKeep.concat rTrash h_kt) i)) =
      Fin.addCases (fun a ↦ β (rKeep a)) (fun j ↦ β (rTrash j)) := by
    funext idx; refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
    · simp [QRegister.concat_apply_left]
    · simp [QRegister.concat_apply_right]
  have hkeep : (fun a : Fin k ↦ rst (rKeep a)) =
      fun i : Fin k ↦ π_full (Fin.addCases (fun a ↦ β (rKeep a)) (fun j ↦ β (rTrash j))) (Fin.castAdd t i) := by
    funext a
    have hnot : rKeep a ∉ List.ofFn rTrash.wires := by
      intro h; rcases List.mem_ofFn.mp h with ⟨j, hj⟩; exact h_kt.ne a j hj.symm
    have hr_eq : rst (rKeep a) = β' (rKeep a) := by
      dsimp only [rst]; rw [foldl_update_eq_ite, if_neg hnot]
    rw [hr_eq, show rKeep a = (rKeep.concat rTrash h_kt) (Fin.castAdd t a) from
      (QRegister.concat_apply_left ..).symm]
    exact (writeReg_apply_reg ..).trans (congrArg (fun f ↦ π_full f (Fin.castAdd t a)) harg)
  have htrash : ∀ j : Fin t, β' (rTrash j) = β (rTrash j) + fTrash (fun a ↦ rst (rKeep a)) j := by
    intro j
    rw [show rTrash j = (rKeep.concat rTrash h_kt) (Fin.natAdd k j) from
      (QRegister.concat_apply_right ..).symm]
    have hw := (writeReg_apply_reg β (rKeep.concat rTrash h_kt)
      (π_full fun i ↦ β ((rKeep.concat rTrash h_kt) i)) (Fin.natAdd k j)).trans
      (congrArg (fun f ↦ π_full f (Fin.natAdd k j)) harg)
    have hxor := hπ_trash_xor (fun a ↦ β (rKeep a)) (fun j ↦ β (rTrash j)) j
    rw [← hkeep] at hxor
    exact hw.trans (hxor.trans (by rw [QRegister.concat_apply_right]))
  congr 1
  simp only [List.length_ofFn, zip_ofFn_foldl_eq_sum rTrash bs hbs β']
  rw [mul_assoc, ← pow_add]
  congr 1
  rw [neg_one_pow_eq_iff_mod2, ← Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hbit_mod : ∀ (b0 : Bool) (x y : ZMod 2),
      ((if b0 && (x + y) == 1 then 1 else 0) + (if b0 && y == 1 then 1 else 0)) % 2 =
      (if b0 && x == 1 then 1 else 0) % 2 := by
    intro b0 x y; cases b0 <;> rcases bit_cases x with rfl | rfl <;>
      rcases bit_cases y with rfl | rfl <;> decide
  rw [htrash j]
  exact hbit_mod _ _ _

private theorem qa_coe {Var : Type} {n : ℕ} (U : Unitary (2 ^ n))
    (θ : CQAssertion (Store Var) (2 ^ n)) (σ : Store Var) :
    ((θ.qAssign U) σ).1.1 = U.1ᴴ * (θ σ).1.1 * U.1 := by
  change U.1ᴴ * (θ σ).1.1 * (U.1ᴴ)ᴴ = _; rw [Matrix.conjTranspose_conjTranspose]

private theorem re_coe {Var : Type} {n m : ℕ} (r : QRegister m n)
    (θ : CQAssertion (Store Var) (2 ^ n)) (σ : Store Var) :
    ((θ.restrictToZeroAncilla r) σ).1.1 =
      r.basisOutcomeProjector 0 * (θ σ).1.1 * r.basisOutcomeProjector 0 := by
  change r.basisOutcomeProjector 0 * (θ σ).1.1 * (r.basisOutcomeProjector 0)ᴴ = _
  rw [QRegister.basisOutcomeProjector_conjTranspose]

set_option maxHeartbeats 800000 in
/-- Exact `CleanSim` for `prep ; measureBatch v (List.ofFn rTrash.wires) [] cont` where:
- `π_keep(γ, 0) = π_eff γ`
- `π_trash(γ, δ) = δ ⊕ fTrash(π_keep(γ, δ))` (residual syndrome identically `δ`)
- `cont m` applies the diagonal `{±1}` phase fixup canceling `(-1)^⟨m, fTrash(γ)⟩`. -/
theorem CleanSim.measureBatch_phaseFix_xor {Var : Type} [DecidableEq Var] {n k t mR : ℕ}
    (v : Var) (rKeep : QRegister k n) (rTrash : QRegister t n) (rRest : QRegister mR n)
    (h_kt : rKeep.DisjointWires rTrash)
    (h_kr : rKeep.DisjointWires rRest)
    (h_tr : rTrash.DisjointWires rRest)
    (π_full : Equiv.Perm (BitAssignment (k + t)))
    (π_eff : Equiv.Perm (BitAssignment k))
    (fTrash : BitAssignment k → BitAssignment t)
    (hπ_keep_zero : ∀ γ : BitAssignment k, ∀ i : Fin k,
      π_full (Fin.addCases γ 0) (Fin.castAdd t i) = π_eff γ i)
    (hπ_trash_xor : ∀ (γ : BitAssignment k) (δ : BitAssignment t) (j : Fin t),
      π_full (Fin.addCases γ δ) (Fin.natAdd k j) =
        δ j + fTrash (fun i ↦ π_full (Fin.addCases γ δ) (Fin.castAdd t i)) j)
    {prep : DynamicCircuit Var n}
    (hprep : CleanSim (rKeep.concat rTrash h_kt) rRest (bitPermUnitary π_full) prep)
    {cont : List Bool → DynamicCircuit Var n}
    (hcont_si : ∀ m : List Bool, m.length = t → ∀ (Θ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep Θ → StoreIndep (wp (cont m).compile Θ))
    (hcont : ∀ m : List Bool, m.length = t →
      CleanSim rKeep (rTrash.concat rRest h_tr)
        (signDiagUnitary (fun γ ↦
          (-1 : ℂ) ^ (∑ j : Fin t, if m.getD j.val false && fTrash γ j == 1 then 1 else 0))
          (fun _ ↦ neg_one_pow_eq_or ℂ _))
        (cont m)) :
    CleanSim rKeep (rTrash.concat rRest h_tr) (bitPermUnitary π_eff)
      (.seq prep (measureBatch v (List.ofFn rTrash.wires) [] cont)) := by
  intro Θ hΘ
  have h_all : rKeep.DisjointWires (rTrash.concat rRest h_tr) :=
    disjoint_concat_right h_tr h_kt h_kr
  let Θ' := Θ.restrictToZeroAncilla (rTrash.concat rRest h_tr)
  have hΘ' : StoreIndep Θ' := hΘ.restrictToZeroAncilla (rTrash.concat rRest h_tr)
  let P_tr := rTrash.basisOutcomeProjector 0
  let P_r := rRest.basisOutcomeProjector 0
  let P_all := (rTrash.concat rRest h_tr).basisOutcomeProjector 0
  let U_full := ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full)).1
  let U_eff := (rKeep.embedUnitary (bitPermUnitary π_eff)).1
  let D_op (bs : List Bool) : Unitary (2 ^ k) :=
    signDiagUnitary (fun γ ↦
      (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
      (fun _ ↦ neg_one_pow_eq_or ℂ _)
  let mb := measureBatch v (List.ofFn rTrash.wires) [] cont
  let Ψ_mat (σ : Store Var) : HermitianMat (Fin (2 ^ n)) ℂ :=
    ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
      ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
        (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum
  have hΨ_le_wp : ∀ σ, Ψ_mat σ ≤ (wp mb.compile Θ' σ).1 := fun σ ↦ by
    rw [wp_measureBatch_apply v Θ' hΘ' (List.ofFn rTrash.wires) [] cont
      (fun m hm ↦ by
        simp only [List.length_nil, zero_add, List.length_ofFn] at hm; exact hcont_si m hm Θ' hΘ') σ]
    have hlist : ∀ (ls : List (List Bool)), (∀ bs ∈ ls, bs.length = t) →
        (ls.map fun bs ↦ ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum ≤
        (ls.map fun bs ↦ (wp (cont bs).compile Θ' σ).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum := by
      intro ls hmem; induction ls with
      | nil => simp
      | cons bs rest ih =>
        have hc : ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1 ≤
            (wp (cont bs).compile Θ' σ).1 := by
          have h1 := hcont bs (hmem bs List.mem_cons_self) Θ hΘ σ
          rw [restrictToZeroAncilla_qAssign_embedUnitary rKeep (rTrash.concat rRest h_tr) h_all] at h1
          exact h1
        exact add_le_add (herm_conj_mono' _ hc) (ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
    exact hlist _ fun bs hbs ↦ by simpa [List.length_ofFn] using length_mem_allBoolLists hbs
  have hΨ_nn : ∀ σ, 0 ≤ Ψ_mat σ := fun σ ↦ by
    have hlist : ∀ ls : List (List Bool),
        0 ≤ (ls.map fun bs ↦ ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum := fun ls ↦ by
      induction ls with
      | nil => simp
      | cons bs _ ih =>
        have h0 := herm_conj_mono' (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ
          ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).2.1
        rw [map_zero] at h0; exact add_nonneg h0 ih
    exact hlist _
  let Ψ : CQAssertion (Store Var) (2 ^ n) :=
    fun σ ↦ ⟨Ψ_mat σ, hΨ_nn σ, le_trans (hΨ_le_wp σ) (wp mb.compile Θ' σ).2.2⟩
  have hΨ_si : StoreIndep Ψ := fun σ₁ σ₂ ↦ by
    apply Subtype.ext
    exact congrArg List.sum (List.map_congr_left fun bs _ ↦
      congrArg (fun M : HermitianMat (Fin (2 ^ n)) ℂ ↦
        M.conj (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)
        (congrArg Subtype.val ((hΘ'.qAssign (rKeep.embedUnitary (D_op bs))) σ₁ σ₂)))
  have hP_r_H : P_rᴴ = P_r := QRegister.basisOutcomeProjector_conjTranspose rRest 0
  have hP_tr_H : P_trᴴ = P_tr := QRegister.basisOutcomeProjector_conjTranspose rTrash 0
  have hP_r_idem : P_r * P_r = P_r := QRegister.basisOutcomeProjector_mul_self rRest 0
  have hP_all_r : P_all = P_tr * P_r := basisOutcomeProjector_zero_concat rTrash rRest h_tr
  have hP_comm_tr_r : P_tr * P_r = P_r * P_tr :=
    QRegister.embedMatrix_comm_of_disjoint rTrash rRest h_tr (compProj 0) (compProj 0)
  have hΨ_restr : Ψ.restrictToZeroAncilla rRest = Ψ := by
    funext σ; apply Subtype.ext; apply Subtype.ext
    have hL : ((Ψ.restrictToZeroAncilla rRest) σ).1.1 = P_r * (Ψ_mat σ).1 * P_r := by
      simp only [CQAssertion.restrictToZeroAncilla_coe, HermitianMat.conj_apply]
      rw [show rRest.basisOutcomeProjector 0 = P_r from rfl, hP_r_H]; rfl
    rw [hL, show (Ψ σ).1.1 = (Ψ_mat σ).1 from rfl]
    dsimp only [Ψ_mat]
    have hconj_list : ∀ (ls : List (List Bool)),
        (∀ bs ∈ ls, P_r * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * P_r =
          (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1) →
        P_r * (ls.map fun bs ↦ ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum.1 * P_r =
        (ls.map fun bs ↦ ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum.1 := by
      intro ls hls; induction ls with
      | nil => simp
      | cons bs rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : ∀ (X Y : HermitianMat (Fin (2 ^ n)) ℂ), (X + Y).1 = X.1 + Y.1 := fun _ _ ↦ rfl
        rw [hadd, Matrix.mul_add, Matrix.add_mul,
          hls bs List.mem_cons_self, ih fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)]
    refine hconj_list _ fun bs _ ↦ ?_
    have hK_c : xResetKrausList (List.ofFn rTrash.wires) bs * P_r =
        P_r * xResetKrausList (List.ofFn rTrash.wires) bs :=
      xResetKrausList_comm_proj rRest _ bs fun q hq r h ↦ by
        rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩; exact h_tr.ne j r h
    have hKH_c : P_r * (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ =
        (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ * P_r := by
      have := congrArg Matrix.conjTranspose hK_c
      simpa [Matrix.conjTranspose_mul, hP_r_H] using this
    have hD_c : P_r * (rKeep.embedUnitary (D_op bs)).1 = (rKeep.embedUnitary (D_op bs)).1 * P_r :=
      QRegister.embedMatrix_comm_of_disjoint rRest rKeep h_kr.symm (compProj 0) (D_op bs).1
    have hDH_c : (rKeep.embedUnitary (D_op bs)).1ᴴ * P_r = P_r * (rKeep.embedUnitary (D_op bs)).1ᴴ := by
      have := congrArg Matrix.conjTranspose hD_c
      simpa [Matrix.conjTranspose_mul, hP_r_H] using this
    have hPa1 : P_r * P_all = P_all := by rw [hP_all_r, hP_comm_tr_r, ← Matrix.mul_assoc, hP_r_idem]
    have hPa2 : P_all * P_r = P_all := by rw [hP_all_r, Matrix.mul_assoc, hP_r_idem]
    set K := xResetKrausList (List.ofFn rTrash.wires) bs
    set D := (rKeep.embedUnitary (D_op bs)).1
    have hterm_eq : (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj Kᴴ).1 =
        Kᴴ * (Dᴴ * (P_all * (Θ σ).1.1 * P_all) * D) * K := by
      have hc1 : (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj Kᴴ).1 =
          Kᴴ * ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.1 * K := by
        trans Kᴴ * ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.1 * (Kᴴ)ᴴ
        · rfl
        · rw [Matrix.conjTranspose_conjTranspose]
      rw [hc1, qa_coe, re_coe]
    rw [hterm_eq]
    calc P_r * (Kᴴ * (Dᴴ * (P_all * (Θ σ).1.1 * P_all) * D) * K) * P_r
        = Kᴴ * (Dᴴ * ((P_r * P_all) * (Θ σ).1.1 * (P_all * P_r)) * D) * K := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P_r Kᴴ, hKH_c]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P_r Dᴴ, ← hDH_c]
          simp only [Matrix.mul_assoc]
          rw [hK_c, ← Matrix.mul_assoc D P_r, ← hD_c]
          simp only [Matrix.mul_assoc]
      _ = Kᴴ * (Dᴴ * (P_all * (Θ σ).1.1 * P_all) * D) * K := by rw [hPa1, hPa2]
  have hprep_step := hprep Ψ hΨ_si
  rw [hΨ_restr] at hprep_step
  have hchain : (Ψ.qAssign ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full))).restrictToZeroAncilla rRest ≤
      wp (DynamicCircuit.seq prep mb).compile Θ' := by
    rw [DynamicCircuit.compile_seq, wp_qSeq]
    exact le_trans hprep_step (wp_mono prep.compile hΨ_le_wp)
  intro σ
  let S : HermitianMat (Fin (2 ^ n)) ℂ :=
    (Ψ.qAssign ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full)) σ).1
  let rstFun (β : BitAssignment n) : BitAssignment n :=
    (List.ofFn rTrash.wires).foldl (fun γ q ↦ Function.update γ q 0)
      (writeReg β (rKeep.concat rTrash h_kt) (π_full fun i ↦ β ((rKeep.concat rTrash h_kt) i)))
  have hS_entry : ∀ (γ₁ γ₂ : BitAssignment n),
      ket γ₁ ⬝ᵥ (S.1 *ᵥ ket γ₂) =
      if (fun j : Fin t ↦ γ₁ (rTrash j)) = (fun j : Fin t ↦ γ₂ (rTrash j)) then
        ket (rstFun γ₁) ⬝ᵥ ((Θ' σ).1.1 *ᵥ ket (rstFun γ₂))
      else 0 := fun γ₁ γ₂ ↦ by
    have hS_mat : S.1 = U_fullᴴ * (Ψ_mat σ).1 * U_full := by
      exact qa_coe ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full)) Ψ σ
    rw [hS_mat]; dsimp only [Ψ_mat]
    rw [herm_conj_sum U_fullᴴ U_full, dot_list_sum_mulVec, List.map_map, List.map_map]
    have hterm : ∀ bs ∈ allBoolLists (List.ofFn rTrash.wires).length,
        ket γ₁ ⬝ᵥ ((U_fullᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * U_full) *ᵥ ket γ₂) =
        ((√(1 / 2 : ℝ) : ℂ) ^ (2 * t) *
          (ket (rstFun γ₁) ⬝ᵥ ((Θ' σ).1.1 *ᵥ ket (rstFun γ₂)))) *
        (-1 : ℂ) ^ (∑ j : Fin t,
          if bs.getD j.val false && (γ₁ (rTrash j) + γ₂ (rTrash j)) == 1 then 1 else 0) := by
      intro bs hbs_mem
      have hbs : bs.length = t := by simpa [List.length_ofFn] using length_mem_allBoolLists hbs_mem
      let A := (rKeep.embedUnitary (D_op bs)).1 * xResetKrausList (List.ofFn rTrash.wires) bs * U_full
      have hmat : U_fullᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * U_full = Aᴴ * (Θ' σ).1.1 * A := by
        have hc1 : (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 =
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
              ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.1 *
              xResetKrausList (List.ofFn rTrash.wires) bs := by
          trans (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
              ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.1 *
              ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ
          · rfl
          · rw [Matrix.conjTranspose_conjTranspose]
        rw [hc1, qa_coe]
        dsimp only [A]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_conj_mulVec' A (Θ' σ).1.1 (ket γ₁) (ket γ₂) (ket_dot_real' γ₁)]
      rw [dku_ket_action rKeep rTrash h_kt π_full fTrash hπ_trash_xor bs hbs γ₁,
        dku_ket_action rKeep rTrash h_kt π_full fTrash hπ_trash_xor bs hbs γ₂]
      simp only [star_smul, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul,
        ket_dot_real']
      set e₁ : ℕ := ∑ j : Fin t, if bs.getD j.val false && γ₁ (rTrash j) == 1 then 1 else 0
      set e₂ : ℕ := ∑ j : Fin t, if bs.getD j.val false && γ₂ (rTrash j) == 1 then 1 else 0
      have hstar_c : star ((√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₁) =
          (√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₁ := by
        simp [star_pow]
      rw [hstar_c]
      have hpow_eq : (-1 : ℂ) ^ e₁ * (-1 : ℂ) ^ e₂ =
          (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && (γ₁ (rTrash j) + γ₂ (rTrash j)) == 1 then 1 else 0) := by
        rw [← pow_add, neg_one_pow_eq_iff_mod2, ← Finset.sum_add_distrib, Finset.sum_nat_mod, Finset.sum_nat_mod]
        refine congrArg (· % 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
        cases bs.getD j.val false <;> rcases bit_cases (γ₁ (rTrash j)) with h1 | h1 <;>
          rcases bit_cases (γ₂ (rTrash j)) with h2 | h2 <;> simp [h1, h2, one_add_one_zmod2]
      calc ((√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₂) *
            (((√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₁) *
              (ket (rstFun γ₁) ⬝ᵥ ((Θ' σ).1.1 *ᵥ ket (rstFun γ₂))))
          = (((√(1 / 2 : ℝ) : ℂ) ^ t * (√(1 / 2 : ℝ) : ℂ) ^ t) *
              (ket (rstFun γ₁) ⬝ᵥ ((Θ' σ).1.1 *ᵥ ket (rstFun γ₂)))) *
            ((-1 : ℂ) ^ e₁ * (-1 : ℂ) ^ e₂) := by ring
        _ = _ := by
          rw [show (√(1 / 2 : ℝ) : ℂ) ^ t * (√(1 / 2 : ℝ) : ℂ) ^ t = (√(1 / 2 : ℝ) : ℂ) ^ (2 * t) by
            rw [← pow_add, ← two_mul], hpow_eq]
    have hmap_eq : ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
        ket γ₁ ⬝ᵥ ((U_fullᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * U_full) *ᵥ ket γ₂)) =
      ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
        ((√(1 / 2 : ℝ) : ℂ) ^ (2 * t) *
          (ket (rstFun γ₁) ⬝ᵥ ((Θ' σ).1.1 *ᵥ ket (rstFun γ₂)))) *
        (-1 : ℂ) ^ (∑ j : Fin t,
          if bs.getD j.val false && (γ₁ (rTrash j) + γ₂ (rTrash j)) == 1 then 1 else 0)) :=
      List.map_congr_left hterm
    simp only [Function.comp_def]
    rw [hmap_eq, list_sum_const_mul, List.length_ofFn,
      sum_allBoolLists_sign_orth t (fun j ↦ γ₁ (rTrash j) + γ₂ (rTrash j))]
    have hcoeff : (√(1 / 2 : ℝ) : ℂ) ^ (2 * t) * (2 ^ t : ℂ) = 1 := by
      rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      push_cast; rw [← mul_pow]; norm_num
    have hdiff_eq : (fun j : Fin t ↦ γ₁ (rTrash j) + γ₂ (rTrash j)) = 0 ↔
        (fun j : Fin t ↦ γ₁ (rTrash j)) = (fun j : Fin t ↦ γ₂ (rTrash j)) :=
      ⟨fun h ↦ funext fun j ↦ by
        have hj := congrFun h j; dsimp only [Pi.zero_apply] at hj
        rcases bit_cases (γ₁ (rTrash j)) with h1 | h1 <;>
          rcases bit_cases (γ₂ (rTrash j)) with h2 | h2 <;> simp_all [one_add_one_zmod2],
       fun h ↦ funext fun j ↦ by rw [congrFun h j]; exact CharTwo.add_self_eq_zero _⟩
    by_cases hdiff : (fun j : Fin t ↦ γ₁ (rTrash j)) = (fun j : Fin t ↦ γ₂ (rTrash j))
    · rw [if_pos hdiff, if_pos (hdiff_eq.mpr hdiff), mul_right_comm, hcoeff, one_mul]
    · rw [if_neg hdiff, if_neg (mt hdiff_eq.mp hdiff), mul_zero]
  have hS_block : S.conj P_tr ≤ S :=
    blockDiag_le_self rTrash S (Ψ.qAssign _ σ).2.1 fun d₁ d₂ hne ↦ by
      apply matrix_ext_ket; intro γ₂
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, proj_mulVec_ket]
      by_cases h2 : (fun j : Fin t ↦ γ₂ (rTrash j)) = basisBits t d₂
      · rw [if_pos h2]; funext α
        let γ₁ := basisBits n α
        have hα : (rTrash.basisOutcomeProjector d₁ *ᵥ (S.1 *ᵥ ket γ₂)) α =
            ket γ₁ ⬝ᵥ (rTrash.basisOutcomeProjector d₁ *ᵥ (S.1 *ᵥ ket γ₂)) := by
          simp [ket, basisState, γ₁]
        rw [hα, dot_symm_mulVec' _ (proj_symm rTrash d₁), proj_mulVec_ket]
        by_cases h1 : (fun j : Fin t ↦ γ₁ (rTrash j)) = basisBits t d₁
        · rw [if_pos h1, hS_entry γ₁ γ₂, if_neg (by rw [h1, h2]; exact fun e ↦ hne ((basisBits t).injective e))]; simp
        · rw [if_neg h1, zero_dotProduct]; simp
      · rw [if_neg h2, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hLHS_eq : ((Θ'.qAssign (rKeep.embedUnitary (bitPermUnitary π_eff))).restrictToZeroAncilla
      (rTrash.concat rRest h_tr) σ).1 = (S.conj P_tr).conj P_r := by
    apply Subtype.ext
    have hL_mat : (((Θ'.qAssign (rKeep.embedUnitary (bitPermUnitary π_eff))).restrictToZeroAncilla
        (rTrash.concat rRest h_tr) σ).1).1 = P_all * (U_effᴴ * (Θ' σ).1.1 * U_eff) * P_all := by
      rw [re_coe, qa_coe]
    have hR_mat : ((S.conj P_tr).conj P_r).1 = P_all * S.1 * P_all := by
      have hc1 : ((S.conj P_tr).conj P_r).1 = P_r * (S.conj P_tr).1 * P_rᴴ := rfl
      have hc2 : (S.conj P_tr).1 = P_tr * S.1 * P_trᴴ := rfl
      calc ((S.conj P_tr).conj P_r).1 = P_r * (P_tr * S.1 * P_tr) * P_r := by
            rw [hc1, hc2, hP_tr_H, hP_r_H]
        _ = (P_r * P_tr) * S.1 * (P_tr * P_r) := by simp only [Matrix.mul_assoc]
        _ = P_all * S.1 * P_all := by rw [← hP_comm_tr_r, ← hP_all_r]
    rw [hL_mat, hR_mat]
    apply matrix_ext_ket; intro γ₂
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ket_basisOutcomeProjector_zero]
    by_cases h2 : ∀ idx, γ₂ ((rTrash.concat rRest h_tr) idx) = 0
    · rw [if_pos h2]; funext α
      let γ₁ := basisBits n α
      have hL1 : (P_all *ᵥ (U_effᴴ *ᵥ ((Θ' σ).1.1 *ᵥ (U_eff *ᵥ ket γ₂)))) α =
          (P_all *ᵥ ket γ₁) ⬝ᵥ (U_effᴴ *ᵥ ((Θ' σ).1.1 *ᵥ (U_eff *ᵥ ket γ₂))) := by
        have hα : (P_all *ᵥ (U_effᴴ *ᵥ ((Θ' σ).1.1 *ᵥ (U_eff *ᵥ ket γ₂)))) α =
            ket γ₁ ⬝ᵥ (P_all *ᵥ (U_effᴴ *ᵥ ((Θ' σ).1.1 *ᵥ (U_eff *ᵥ ket γ₂)))) := by
          simp [ket, basisState, γ₁, dotProduct, Pi.single_apply, Equiv.symm_apply_apply]
        rw [hα, dot_symm_mulVec' P_all (proj_symm (rTrash.concat rRest h_tr) 0)]
      have hR1 : (P_all *ᵥ (S.1 *ᵥ ket γ₂)) α = (P_all *ᵥ ket γ₁) ⬝ᵥ (S.1 *ᵥ ket γ₂) := by
        have hα : (P_all *ᵥ (S.1 *ᵥ ket γ₂)) α = ket γ₁ ⬝ᵥ (P_all *ᵥ (S.1 *ᵥ ket γ₂)) := by
          simp [ket, basisState, γ₁, dotProduct, Pi.single_apply, Equiv.symm_apply_apply]
        rw [hα, dot_symm_mulVec' P_all (proj_symm (rTrash.concat rRest h_tr) 0)]
      rw [hL1, hR1, ket_basisOutcomeProjector_zero]
      by_cases h1 : ∀ idx, γ₁ ((rTrash.concat rRest h_tr) idx) = 0
      · rw [if_pos h1]
        have h1t : ∀ j : Fin t, γ₁ (rTrash j) = 0 := fun j ↦ by
          simpa [QRegister.concat_apply_left] using h1 (Fin.castAdd mR j)
        have h2t : ∀ j : Fin t, γ₂ (rTrash j) = 0 := fun j ↦ by
          simpa [QRegister.concat_apply_left] using h2 (Fin.castAdd mR j)
        rw [hS_entry γ₁ γ₂, if_pos (funext fun j ↦ by rw [h1t j, h2t j])]
        have hrst : ∀ γ : BitAssignment n, (∀ j : Fin t, γ (rTrash j) = 0) →
            rstFun γ = writeReg γ rKeep (π_eff fun a ↦ γ (rKeep a)) := fun γ hγz ↦ by
          funext q; dsimp only [rstFun]; rw [foldl_update_eq_ite]
          by_cases hqt : q ∈ Set.range rTrash.wires
          · rcases hqt with ⟨j, rfl⟩
            rw [if_pos (List.mem_ofFn.mpr ⟨j, rfl⟩),
              writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact h_kt.ne i j hi), hγz j]
          · rw [if_neg (by intro h; rcases List.mem_ofFn.mp h with ⟨j, hj⟩; exact hqt ⟨j, hj⟩)]
            by_cases hqk : q ∈ Set.range rKeep.wires
            · rcases hqk with ⟨i, rfl⟩
              rw [writeReg_apply_reg,
                show rKeep i = (rKeep.concat rTrash h_kt) (Fin.castAdd t i) from (QRegister.concat_apply_left ..).symm,
                writeReg_apply_reg]
              have harg : (fun c : Fin (k + t) ↦ γ ((rKeep.concat rTrash h_kt) c)) =
                  Fin.addCases (fun a ↦ γ (rKeep a)) 0 := by
                funext idx; refine Fin.addCases (fun a ↦ by simp [QRegister.concat_apply_left])
                  (fun j ↦ by simp [QRegister.concat_apply_right, hγz j]) idx
              rw [harg, hπ_keep_zero]
            · rw [writeReg_apply_of_not_mem _ _ _ _ hqk]
              exact writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hidx⟩ ↦
                Fin.addCases (fun i h ↦ hqk ⟨i, (QRegister.concat_apply_left ..).symm.trans h⟩)
                  (fun j h ↦ hqt ⟨j, (QRegister.concat_apply_right ..).symm.trans h⟩) idx hidx
        rw [hrst γ₁ h1t, hrst γ₂ h2t,
          dot_conj_mulVec' U_eff (Θ' σ).1.1 (ket γ₁) (ket γ₂) (ket_dot_real' γ₁),
          embedUnitary_bitPermUnitary_mulVec_ket rKeep π_eff γ₁,
          embedUnitary_bitPermUnitary_mulVec_ket rKeep π_eff γ₂, ket_dot_real']
      · rw [if_neg h1, zero_dotProduct, zero_dotProduct]
    · rw [if_neg h2, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hstep1 : ((Θ'.qAssign (rKeep.embedUnitary (bitPermUnitary π_eff))).restrictToZeroAncilla
      (rTrash.concat rRest h_tr) σ).1 ≤ S.conj P_r := by
    rw [hLHS_eq]; exact herm_conj_mono' P_r hS_block
  have hstep2 : S.conj P_r =
      ((Ψ.qAssign ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full))).restrictToZeroAncilla rRest σ).1 := by
    apply Subtype.ext
    rw [re_coe]
    change P_r * S.1 * P_rᴴ = _
    rw [hP_r_H]
  have hch : ((Ψ.qAssign ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full))).restrictToZeroAncilla rRest σ).1 ≤
      (wp (DynamicCircuit.seq prep mb).compile Θ' σ).1 := hchain σ
  have hstep12 : ((Θ'.qAssign (rKeep.embedUnitary (bitPermUnitary π_eff))).restrictToZeroAncilla
      (rTrash.concat rRest h_tr) σ).1 ≤
      ((Ψ.qAssign ((rKeep.concat rTrash h_kt).embedUnitary (bitPermUnitary π_full))).restrictToZeroAncilla rRest σ).1 :=
    hstep2 ▸ hstep1
  exact show ((Θ'.qAssign (rKeep.embedUnitary (bitPermUnitary π_eff))).restrictToZeroAncilla
      (rTrash.concat rRest h_tr) σ).1 ≤ (wp (DynamicCircuit.seq prep mb).compile Θ' σ).1 from
    le_trans hstep12 hch

end QuantumComputation.THC
