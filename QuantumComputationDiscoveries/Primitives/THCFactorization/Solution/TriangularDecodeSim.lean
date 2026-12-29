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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeProofs

/-!
# Full `CleanSim` Proofs for Bit-Sliced Triangular Decoding & Inverse

Clean, `0`-`sorry`, `0`-`TOFF` proofs for:
- `andMaskSub`: `Nat`-recursive nested `andBracket` computing `rMask[i] = ctrl ∧ rIn[i]`
  (`4 * w` `T`, `0` `TOFF`, `0`-`T` uncompute), with `andMaskSub_cleanSim` (zero `List` casts!).
- `loadTriStepC_cleanSim`: pure-Clifford XOR loader for `triDeltaHi`.
- `triStepDynB` / `triStepInvDynB`: exact `12 * (nS - triLowZero j) - 4`-`T` restoring step &
  inverse with `triStepDynB_cleanSim` and `triStepInvDynB_cleanSim`.
- `triDecodeDynB` / `triDecodeInvDynB`: exact full triangular decoder & inverse mapping
  `|s, 0⟩ ↦ |s - tri(ν), ν⟩` (so `|tri(ν) + μ, 0⟩ ↦ |μ, ν⟩` for all `μ ≤ ν < 2^b`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-! ## Section 1: Small Helpers for `QRegister` & `bitPermUnitary` -/

/-- Exact `CleanSim` helper for `andBracket` when `body` realizes a `bitPermUnitary π` on
`rTarget ⊕ {anc}` fixing `i₁, i₂, anc`. -/
theorem CleanSim.andBracket_perm {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (v : Var) (rTarget : QRegister k n) (anc : Wire n) (rRest : QRegister m n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_tr : rTarget.DisjointWires rRest)
    (h_ar : (QRegister.singleton anc).DisjointWires rRest)
    (i₁ i₂ : Wire k) (h₁₂ : i₁ ≠ i₂)
    (π : Equiv.Perm (BitAssignment (k + 1)))
    (hπ₁ : ∀ γ, π γ (Fin.castAdd 1 i₁) = γ (Fin.castAdd 1 i₁))
    (hπ₂ : ∀ γ, π γ (Fin.castAdd 1 i₂) = γ (Fin.castAdd 1 i₂))
    (hπa : ∀ γ, π γ (Fin.natAdd k 0) = γ (Fin.natAdd k 0))
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rTarget.concat (QRegister.singleton anc) h_ta) rRest
      (bitPermUnitary π) body) :
    let lift (γ : BitAssignment k) : BitAssignment (k + 1) := Fin.snoc γ (γ i₁ * γ i₂)
    let πEff : Equiv.Perm (BitAssignment k) :=
      { toFun := fun γ q ↦ π (lift γ) (Fin.castAdd 1 q)
        invFun := fun γ q ↦ π.symm (lift γ) (Fin.castAdd 1 q)
        left_inv := fun γ ↦ by
          funext q
          have hl : lift (fun r ↦ π (lift γ) (Fin.castAdd 1 r)) = π (lift γ) := by
            funext idx; refine Fin.lastCases ?_ (fun r ↦ ?_) idx
            · dsimp only [lift]
              rw [Fin.snoc_last]
              change π (lift γ) (Fin.castAdd 1 i₁) * π (lift γ) (Fin.castAdd 1 i₂) =
                π (lift γ) (Fin.natAdd k 0)
              rw [hπ₁, hπ₂, hπa]; dsimp only [lift]
              rw [show Fin.natAdd k (0 : Fin 1) = Fin.last k from rfl, Fin.snoc_last,
                show Fin.castAdd 1 i₁ = i₁.castSucc from rfl, Fin.snoc_castSucc,
                show Fin.castAdd 1 i₂ = i₂.castSucc from rfl, Fin.snoc_castSucc]
            · dsimp only [lift]; rw [Fin.snoc_castSucc]
              rfl
          have he := congrArg (fun δ ↦ π.symm δ (Fin.castAdd 1 q)) hl
          rw [Equiv.symm_apply_apply] at he
          exact he.trans (Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) _ γ q)
        right_inv := fun γ ↦ by
          have hs₁ : ∀ δ, π.symm δ (Fin.castAdd 1 i₁) = δ (Fin.castAdd 1 i₁) := fun δ ↦ by
            have := hπ₁ (π.symm δ); rw [Equiv.apply_symm_apply] at this; exact this.symm
          have hs₂ : ∀ δ, π.symm δ (Fin.castAdd 1 i₂) = δ (Fin.castAdd 1 i₂) := fun δ ↦ by
            have := hπ₂ (π.symm δ); rw [Equiv.apply_symm_apply] at this; exact this.symm
          have hsa : ∀ δ, π.symm δ (Fin.natAdd k 0) = δ (Fin.natAdd k 0) := fun δ ↦ by
            have := hπa (π.symm δ); rw [Equiv.apply_symm_apply] at this; exact this.symm
          funext q
          have hl : lift (fun r ↦ π.symm (lift γ) (Fin.castAdd 1 r)) = π.symm (lift γ) := by
            funext idx; refine Fin.lastCases ?_ (fun r ↦ ?_) idx
            · dsimp only [lift]; rw [Fin.snoc_last]
              rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl, hs₁, hs₂, hsa]
              rw [show Fin.natAdd k (0 : Fin 1) = Fin.last k from rfl, Fin.snoc_last,
                show Fin.castAdd 1 i₁ = i₁.castSucc from rfl, Fin.snoc_castSucc,
                show Fin.castAdd 1 i₂ = i₂.castSucc from rfl, Fin.snoc_castSucc]
            · dsimp only [lift]; rw [Fin.snoc_castSucc]; rfl
          have he := congrArg (fun δ ↦ π δ (Fin.castAdd 1 q)) hl
          rw [Equiv.apply_symm_apply] at he
          exact he.trans (Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) _ γ q) }
    CleanSim rTarget ((QRegister.singleton anc).concat rRest h_ar)
      (bitPermUnitary πEff)
      (QuantumComputation.THC.andBracket v (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂) (h_ta.ne i₁ 0) (h_ta.ne i₂ 0) body) := by
  intro lift πEff
  apply CleanSim.andBracket v rTarget anc rRest h_ta h_tr h_ar i₁ i₂ h₁₂ hbody
  apply matrix_ext_ket; intro β
  have hP0 : ∀ γ : BitAssignment n,
      (QRegister.singleton anc).basisOutcomeProjector 0 *ᵥ ket γ =
        if γ anc = 0 then ket γ else 0 := by
    intro γ
    have heq : (QRegister.singleton anc).extractIndex ((basisBits n).symm γ) = 0 ↔
        γ anc = 0 := by
      rw [extractIndex_eq_zero_iff]
      constructor
      · intro h; simpa [QRegister.singleton_apply] using h 0
      · intro h i; cases Subsingleton.elim i 0; simpa [QRegister.singleton_apply] using h
    rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
    by_cases h : γ anc = 0 <;> simp [h, heq]
  have h12 : rTarget i₁ ≠ rTarget i₂ := rTarget.wires.injective.ne h₁₂
  have h1a : rTarget i₁ ≠ anc := h_ta.ne i₁ 0
  have h2a : rTarget i₂ ≠ anc := h_ta.ne i₂ 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [embedUnitary_bitPermUnitary_mulVec_ket (rTarget.concat (QRegister.singleton anc) h_ta) π β,
    ket_TOFF (rTarget i₁) (rTarget i₂) anc h12 h1a h2a, hP0,
    ket_TOFF (rTarget i₁) (rTarget i₂) anc h12 h1a h2a β,
    embedUnitary_bitPermUnitary_mulVec_ket rTarget πEff _, hP0]
  set rExt := rTarget.concat (QRegister.singleton anc) h_ta
  set γβ : BitAssignment (k + 1) := fun i ↦ β (rExt i)
  have hLHS_anc : writeReg β rExt (π γβ) anc = β anc := by
    have ha_eq : anc = rExt (Fin.natAdd k 0) := by
      dsimp only [rExt]; rw [QRegister.concat_apply_right, QRegister.singleton_apply]
    conv_lhs => rw [ha_eq]
    rw [writeReg_apply_reg, hπa]; exact congrArg β ha_eq.symm
  have hLHS_1 : writeReg β rExt (π γβ) (rTarget i₁) = β (rTarget i₁) := by
    have h1_eq : rTarget i₁ = rExt (Fin.castAdd 1 i₁) := by
      dsimp only [rExt]; rw [QRegister.concat_apply_left]
    conv_lhs => rw [h1_eq]
    rw [writeReg_apply_reg, hπ₁]; exact congrArg β h1_eq.symm
  have hLHS_2 : writeReg β rExt (π γβ) (rTarget i₂) = β (rTarget i₂) := by
    have h2_eq : rTarget i₂ = rExt (Fin.castAdd 1 i₂) := by
      dsimp only [rExt]; rw [QRegister.concat_apply_left]
    conv_lhs => rw [h2_eq]
    rw [writeReg_apply_reg, hπ₂]; exact congrArg β h2_eq.symm
  rw [hLHS_anc, hLHS_1, hLHS_2]
  have hRHS_anc : writeReg (Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂)))
      rTarget (πEff fun i ↦ Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂))
        (rTarget i)) anc = β anc + β (rTarget i₁) * β (rTarget i₂) := by
    rw [writeReg_apply_of_not_mem _ _ _ _ (by
      rintro ⟨i, hi⟩; exact h_ta.ne i 0 hi), Function.update_self]
  rw [hRHS_anc, Function.update_self]
  by_cases hcond : β anc + β (rTarget i₁) * β (rTarget i₂) = 0
  · have hanc_eq : β anc = β (rTarget i₁) * β (rTarget i₂) := by
      rcases bit_cases (β anc) with ha | ha <;>
        rcases bit_cases (β (rTarget i₁)) with h1 | h1 <;>
        rcases bit_cases (β (rTarget i₂)) with h2 | h2 <;> simp_all
    rw [if_pos hcond, if_pos hcond]
    congr 1; funext q
    by_cases hq_a : q = anc
    · subst hq_a
      simp only [Function.update_self, hcond, hanc_eq, CharTwo.add_self_eq_zero]
      rw [writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact h_ta.ne i 0 hi),
        Function.update_self]
    · rw [Function.update_of_ne hq_a]
      by_cases hq_t : q ∈ Set.range rTarget.wires
      · rcases hq_t with ⟨r, rfl⟩
        have hr_eq : rTarget r = rExt (Fin.castAdd 1 r) := by
          dsimp only [rExt]; rw [QRegister.concat_apply_left]
        rw [writeReg_apply_reg]
        conv_lhs => rw [hr_eq]
        rw [writeReg_apply_reg]
        have hγ_eq : lift (fun i ↦ Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂))
            (rTarget i)) = γβ := by
          funext idx; refine Fin.lastCases ?_ (fun i ↦ ?_) idx
          · dsimp only [lift, γβ, rExt]
            rw [Fin.snoc_last, Function.update_of_ne h1a, Function.update_of_ne h2a]
            change β (rTarget i₁) * β (rTarget i₂) =
              β ((rTarget.concat (QRegister.singleton anc) h_ta) (Fin.natAdd k 0))
            rw [QRegister.concat_apply_right, QRegister.singleton_apply, hanc_eq]
          · dsimp only [lift, γβ, rExt]
            have hne1 : rTarget i ≠ anc := h_ta.ne i 0
            rw [Fin.snoc_castSucc, Function.update_of_ne hne1]
            change β (rTarget i) =
              β ((rTarget.concat (QRegister.singleton anc) h_ta) (Fin.castAdd 1 i))
            rw [QRegister.concat_apply_left]
        exact congrArg (fun δ ↦ π δ (Fin.castAdd 1 r)) hγ_eq.symm
      · have hnot_ext : q ∉ Set.range rExt.wires := by
          rintro ⟨idx, hidx⟩
          refine Fin.lastCases (fun h ↦ hq_a ?_) (fun r h ↦ hq_t ⟨r, ?_⟩) idx hidx
          · rw [← h]; dsimp only [rExt]
            rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl,
              QRegister.concat_apply_right, QRegister.singleton_apply]
          · rw [← h]; dsimp only [rExt]
            rw [show r.castSucc = Fin.castAdd 1 r from rfl,
              QRegister.concat_apply_left]
        rw [writeReg_apply_of_not_mem _ _ _ _ hnot_ext,
          writeReg_apply_of_not_mem _ _ _ _ hq_t, Function.update_of_ne hq_a]
  · rw [if_neg hcond, if_neg hcond]

/-- `Nat`-recursive nested `andBracket` computing `rMask[i] = ctrl ∧ rIn[i]` for all `i < w`
(`4 * w` `T`, `0` `TOFF`, `0`-`T` uncompute). -/
def andMaskSub {Var : Type} {n : ℕ} (v : Var) (ctrl : Wire n) :
    ∀ (w : ℕ) (rIn rMask : QRegister w n),
      (QRegister.singleton ctrl).DisjointWires rIn →
      (QRegister.singleton ctrl).DisjointWires rMask →
      rIn.DisjointWires rMask →
      DynamicCircuit Var n → DynamicCircuit Var n
  | 0, _, _, _, _, _, body => body
  | w + 1, rIn, rMask, hci, hcm, him, body =>
    let rInLo : QRegister w n :=
      { wires := ⟨fun i ↦ rIn ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rIn.wires.injective h); exact this)⟩ }
    let rMaskLo : QRegister w n :=
      { wires := ⟨fun i ↦ rMask ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rMask.wires.injective h); exact this)⟩ }
    have hci' : (QRegister.singleton ctrl).DisjointWires rInLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact hci.ne a ⟨b.val, by omega⟩
    have hcm' : (QRegister.singleton ctrl).DisjointWires rMaskLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact hcm.ne a ⟨b.val, by omega⟩
    have him' : rInLo.DisjointWires rMaskLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact him.ne ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    andBracket v ctrl (rIn ⟨w, by omega⟩) (rMask ⟨w, by omega⟩)
      (by simpa [QRegister.singleton_apply] using hci.ne 0 ⟨w, by omega⟩)
      (by simpa [QRegister.singleton_apply] using hcm.ne 0 ⟨w, by omega⟩)
      (him.ne ⟨w, by omega⟩ ⟨w, by omega⟩)
      (andMaskSub v ctrl w rInLo rMaskLo hci' hcm' him' body)

theorem count_T_andMaskSub {Var : Type} {n : ℕ} (v : Var) (ctrl : Wire n) :
    ∀ (w : ℕ) (rIn rMask : QRegister w n) hci hcm him (body : DynamicCircuit Var n),
      (andMaskSub (Var := Var) v ctrl w rIn rMask hci hcm him body).count PrimitiveGate.T =
        4 * w + body.count PrimitiveGate.T
  | 0, _, _, _, _, _, body => by simp [andMaskSub]
  | w + 1, rIn, rMask, hci, hcm, him, body => by
    simp only [andMaskSub, count_T_andBracket]
    have h := count_T_andMaskSub v ctrl w
      { wires := ⟨fun i ↦ rIn ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rIn.wires.injective h); exact this)⟩ }
      { wires := ⟨fun i ↦ rMask ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rMask.wires.injective h); exact this)⟩ }
      (by rw [QRegister.disjoint_iff]; intro a b; exact hci.ne a ⟨b.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro a b; exact hcm.ne a ⟨b.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro a b; exact him.ne ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
      body
    exact (congrArg (4 + ·) h).trans (by omega)

theorem count_TOFF_andMaskSub {Var : Type} {n : ℕ} (v : Var) (ctrl : Wire n) :
    ∀ (w : ℕ) (rIn rMask : QRegister w n) hci hcm him (body : DynamicCircuit Var n),
      body.count PrimitiveGate.TOFF = 0 →
      (andMaskSub (Var := Var) v ctrl w rIn rMask hci hcm him body).count PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _, body, hb => hb
  | w + 1, rIn, rMask, hci, hcm, him, body, hb => by
    simp only [andMaskSub]
    rw [count_TOFF_andBracket]
    exact count_TOFF_andMaskSub v ctrl w _ _ _ _ _ body hb

/-- Exact `CleanSim` for `andMaskSub`: given `rBase` containing `ctrl` and `rIn`, and clean
`rMask` (`w` wires) and `rWork` (`m` wires), if `body` realizes `bitPermUnitary π` on
`rBase ⊕ rMask` fixing `ctrl`, `rIn`, and `rMask`, then `andMaskSub` realizes the masked
permutation on `rBase` with clean scratch `rMask ⊕ rWork` (`4 * w` `T`, `0` `TOFF`)! -/
theorem andMaskSub_perm_cleanSim {Var : Type} [DecidableEq Var] {n k m : ℕ} (v : Var)
    (ctrl : Wire n) (rBase : QRegister k n) (iCtrl : Fin k)
    (hctrl : rBase iCtrl = ctrl) :
    ∀ (w : ℕ) (rIn rMask : QRegister w n) (rWork : QRegister m n)
      (iIn : Fin w → Fin k)
      (hin : ∀ i : Fin w, rBase (iIn i) = rIn i)
      (hci : (QRegister.singleton ctrl).DisjointWires rIn)
      (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
      (him : rIn.DisjointWires rMask)
      (h_bm : rBase.DisjointWires rMask)
      (h_bw : rBase.DisjointWires rWork)
      (h_mw : rMask.DisjointWires rWork)
      (π : Equiv.Perm (BitAssignment (k + w)))
      (hπ_ctrl : ∀ γ, π γ (Fin.castAdd w iCtrl) = γ (Fin.castAdd w iCtrl))
      (hπ_in : ∀ γ (i : Fin w), π γ (Fin.castAdd w (iIn i)) = γ (Fin.castAdd w (iIn i)))
      (hπ_mask : ∀ γ (i : Fin w), π γ (Fin.natAdd k i) = γ (Fin.natAdd k i))
      {body : DynamicCircuit Var n}
      (hbody : CleanSim (rBase.concat rMask h_bm) rWork (bitPermUnitary π) body),
      let πEff : Equiv.Perm (BitAssignment k) :=
        { toFun := fun γ q ↦
            π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w q)
          invFun := fun γ q ↦
            π.symm (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w q)
          left_inv := fun γ ↦ by
            funext q
            have hl : Fin.addCases
                (fun r ↦ π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w r))
                (fun i ↦ π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w iCtrl) *
                         π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w (iIn i))) =
                π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) := by
              funext idx; refine Fin.addCases (fun r ↦ ?_) (fun i ↦ ?_) idx
              · simp [Fin.addCases_left]
              · simp only [Fin.addCases_right, hπ_ctrl, hπ_in, hπ_mask, Fin.addCases_left]
            change π.symm _ (Fin.castAdd w q) = γ q
            rw [hl, Equiv.symm_apply_apply, Fin.addCases_left]
          right_inv := fun γ ↦ by
            have hs_c : ∀ δ, π.symm δ (Fin.castAdd w iCtrl) = δ (Fin.castAdd w iCtrl) := fun δ ↦ by
              have := hπ_ctrl (π.symm δ); rw [Equiv.apply_symm_apply] at this; exact this.symm
            have hs_i : ∀ δ i, π.symm δ (Fin.castAdd w (iIn i)) = δ (Fin.castAdd w (iIn i)) :=
              fun δ i ↦ by
                have := hπ_in (π.symm δ) i; rw [Equiv.apply_symm_apply] at this; exact this.symm
            have hs_m : ∀ δ i, π.symm δ (Fin.natAdd k i) = δ (Fin.natAdd k i) := fun δ i ↦ by
              have := hπ_mask (π.symm δ) i; rw [Equiv.apply_symm_apply] at this; exact this.symm
            funext q
            have hl : Fin.addCases
                (fun r ↦ π.symm (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w r))
                (fun i ↦ π.symm (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w iCtrl) *
                         π.symm (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w (iIn i))) =
                π.symm (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) := by
              funext idx; refine Fin.addCases (fun r ↦ ?_) (fun i ↦ ?_) idx
              · simp [Fin.addCases_left]
              · simp only [Fin.addCases_right, hs_c, hs_i, hs_m, Fin.addCases_left]
            change π _ (Fin.castAdd w q) = γ q
            rw [hl, Equiv.apply_symm_apply, Fin.addCases_left] }
      CleanSim rBase (rMask.concat rWork h_mw) (bitPermUnitary πEff)
        (andMaskSub (Var := Var) v ctrl w rIn rMask hci hcm him body)
  | 0, rIn, rMask, rWork, iIn, hin, hci, hcm, him, h_bm, h_bw, h_mw,
    π, hπ_ctrl, hπ_in, hπ_mask, body, hbody => by
    dsimp only [andMaskSub]
    -- `w = 0`: `rBase.concat rMask h_bm` has the same wires as `rBase`!
    let rEmb : QRegister (k + 0) k :=
      { wires := ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩ }
    have hcomp : ∀ i : Fin (k + 0), (rBase.concat rMask h_bm) i = rBase (rEmb i) := by
      intro i
      have hi : i = Fin.castAdd 0 (⟨i.val, by have := i.isLt; omega⟩ : Fin k) :=
        Fin.ext (by simp [Fin.val_castAdd])
      rw [hi, QRegister.concat_apply_left]; rfl
    have hsub := CleanSim.ofSubTarget rEmb hcomp hbody
    have hscr := CleanSim.ofSubScratch (rPool := rMask.concat rWork h_mw)
      (disjoint_concat_right h_mw h_bm h_bw)
      (fun j ↦ ⟨Fin.natAdd 0 j, (QRegister.concat_apply_right rMask rWork h_mw j).symm⟩) hsub
    have hU : rEmb.embedUnitary (bitPermUnitary π) =
        bitPermUnitary
          { toFun := fun γ q ↦
              π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 q)
            invFun := fun γ q ↦
              π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 q)
            left_inv := fun γ ↦ by
              funext q
              have h0 : Fin.addCases
                  (fun r ↦ π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 r))
                  (fun i : Fin 0 ↦ π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 iCtrl) *
                    π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 (iIn i))) =
                  π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) := by
                funext idx
                have hi : idx = Fin.castAdd 0 ⟨idx.val, by omega⟩ := Fin.ext rfl
                rw [hi, Fin.addCases_left]
              dsimp only
              change π.symm (Fin.addCases _ _) (Fin.castAdd 0 q) = γ q
              have h1 : Fin.addCases
                  (fun r ↦ π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 r))
                  (fun i : Fin 0 ↦
                    π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 iCtrl) *
                    π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 (iIn i))) =
                  π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) := h0
              have heq_arg := congrArg (fun δ ↦ π.symm δ (Fin.castAdd 0 q)) h1
              rw [Equiv.symm_apply_apply, Fin.addCases_left] at heq_arg
              exact (by
                refine congrArg (fun δ ↦ π.symm δ (Fin.castAdd 0 q)) ?_
                funext idx; have hi : idx = Fin.castAdd 0 ⟨idx.val, by omega⟩ := Fin.ext rfl
                rw [hi, Fin.addCases_left] : _ = π.symm _ _).trans heq_arg
            right_inv := fun γ ↦ by
              funext q
              have h0 : Fin.addCases
                  (fun r ↦ π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 r))
                  (fun i : Fin 0 ↦ π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 iCtrl) *
                    π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 (iIn i))) =
                  π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) := by
                funext idx
                have hi : idx = Fin.castAdd 0 ⟨idx.val, by omega⟩ := Fin.ext rfl
                rw [hi, Fin.addCases_left]
              dsimp only
              rw [h0, Equiv.apply_symm_apply, Fin.addCases_left] } := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [embedUnitary_bitPermUnitary_mulVec_ket rEmb π γ]
      let πEff0 : Equiv.Perm (BitAssignment k) :=
        { toFun := fun γ q ↦
            π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 q)
          invFun := fun γ q ↦
            π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 q)
          left_inv := fun γ ↦ by
            funext q
            have h0 : Fin.addCases
                (fun r ↦ π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 r))
                (fun i : Fin 0 ↦
                  π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 iCtrl) *
                  π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 (iIn i))) =
                π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) := by
              funext idx
              have hi : idx = Fin.castAdd 0 ⟨idx.val, by omega⟩ := Fin.ext rfl
              rw [hi, Fin.addCases_left]
            dsimp only; rw [h0, Equiv.symm_apply_apply, Fin.addCases_left]
          right_inv := fun γ ↦ by
            funext q
            have h0 : Fin.addCases
                (fun r ↦ π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 r))
                (fun i : Fin 0 ↦
                  π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 iCtrl) *
                  π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 (iIn i))) =
                π.symm (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) := by
              funext idx
              have hi : idx = Fin.castAdd 0 ⟨idx.val, by omega⟩ := Fin.ext rfl
              rw [hi, Fin.addCases_left]
            dsimp only; rw [h0, Equiv.apply_symm_apply, Fin.addCases_left] }
      have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) πEff0 γ
      rw [QRegister.whole_embedUnitary] at hR
      rw [hR]
      congr 1; funext q
      have he : writeReg γ (QRegister.whole k) (πEff0 fun i ↦ γ ((QRegister.whole k) i)) q =
          πEff0 γ q := writeReg_apply_reg γ (QRegister.whole k) _ q
      rw [he]
      change writeReg γ rEmb (π fun i ↦ γ (rEmb i)) q =
        π (Fin.addCases γ (fun i : Fin 0 ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd 0 q)
      have hq : rEmb (Fin.castAdd 0 q) = q := Fin.ext rfl
      rw [← hq, writeReg_apply_reg]
      change π (fun i ↦ γ (rEmb.wires i)) (Fin.castAdd 0 q) =
        π (fun i ↦ Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i)) i) (Fin.castAdd 0 q)
      refine congrArg (fun δ ↦ π δ (Fin.castAdd 0 q)) (funext fun idx ↦ ?_)
      have hi : idx = Fin.castAdd 0 ⟨idx.val, by have := idx.isLt; omega⟩ := Fin.ext rfl
      rw [hi, Fin.addCases_left]; rfl
    rwa [hU] at hscr
  | w + 1, rIn, rMask, rWork, iIn, hin, hci, hcm, him, h_bm, h_bw, h_mw,
    π, hπ_ctrl, hπ_in, hπ_mask, body, hbody => by
    let rInLo : QRegister w n :=
      { wires := ⟨fun i ↦ rIn ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rIn.wires.injective h); exact this)⟩ }
    let rMaskLo : QRegister w n :=
      { wires := ⟨fun i ↦ rMask ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rMask.wires.injective h); exact this)⟩ }
    let mw : Wire n := rMask ⟨w, by omega⟩
    have h_bm_lo : rBase.DisjointWires rMaskLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact h_bm.ne a ⟨b.val, by omega⟩
    have h_b_mw : rBase.DisjointWires (QRegister.singleton mw) := by
      rw [QRegister.disjoint_iff]; intro a b; rw [QRegister.singleton_apply]
      exact h_bm.ne a ⟨w, by omega⟩
    have h_mlo_mw : rMaskLo.DisjointWires (QRegister.singleton mw) := by
      rw [QRegister.disjoint_iff]; intro a b; rw [QRegister.singleton_apply]
      exact rMask.wires.injective.ne (by
        intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt a.isLt this)
    have h_mw_w : (QRegister.singleton mw).DisjointWires rWork := by
      rw [QRegister.disjoint_iff]; intro a b; rw [QRegister.singleton_apply]
      exact h_mw.ne ⟨w, by omega⟩ b
    have h_mlo_w : rMaskLo.DisjointWires rWork := by
      rw [QRegister.disjoint_iff]; intro a b; exact h_mw.ne ⟨a.val, by omega⟩ b
    let rBase' : QRegister (k + 1) n := rBase.concat (QRegister.singleton mw) h_b_mw
    have h_bm' : rBase'.DisjointWires rMaskLo :=
      disjoint_concat_left h_b_mw h_bm_lo h_mlo_mw.symm
    have h_bw' : rBase'.DisjointWires rWork :=
      disjoint_concat_left h_b_mw h_bw h_mw_w
    -- Wire bijection between `rBase' ⊕ rMaskLo` (width `(k+1)+w`) and `rBase ⊕ rMask` (width `k+(w+1)`)!
    let rEmbFn (idx : Fin (k + (w + 1))) : Fin ((k + 1) + w) :=
      if h1 : idx.val < k then Fin.castAdd w (Fin.castAdd 1 ⟨idx.val, h1⟩)
      else if h2 : idx.val = k + w then Fin.castAdd w (Fin.natAdd k 0)
      else Fin.natAdd (k + 1) ⟨idx.val - k, by have := idx.isLt; omega⟩
    let rEmb : QRegister (k + (w + 1)) ((k + 1) + w) :=
      { wires := ⟨rEmbFn,
          fun x y hxy ↦ by
            dsimp only [rEmbFn] at hxy
            by_cases hx1 : x.val < k <;> by_cases hy1 : y.val < k
            · simp only [dif_pos hx1, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy
              simp [Fin.val_castAdd] at hv; exact Fin.ext hv
            · by_cases hy2 : y.val = k + w
              · simp only [dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · simp only [dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · by_cases hx2 : x.val = k + w
              · simp only [dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · simp only [dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · by_cases hx2 : x.val = k + w <;> by_cases hy2 : y.val = k + w
              · exact Fin.ext (hx2.trans hy2.symm)
              · simp only [dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · simp only [dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · simp only [dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
                have hv := congrArg Fin.val hxy
                simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    let castEquiv : BitAssignment ((k + 1) + w) ≃ BitAssignment (k + (w + 1)) :=
      { toFun := fun γ i ↦ γ (rEmbFn i)
        invFun := fun γ j ↦
          if h1 : j.val < k then γ (Fin.castAdd (w + 1) ⟨j.val, h1⟩)
          else if h2 : j.val = k then γ (Fin.natAdd k ⟨w, by omega⟩)
          else γ (Fin.natAdd k ⟨j.val - (k + 1), by have := j.isLt; omega⟩)
        left_inv := fun γ ↦ by
          funext j; dsimp only [rEmbFn]
          by_cases h1 : j.val < k
          · rw [dif_pos h1, dif_pos (by simp [Fin.val_castAdd]; exact h1)]
            exact congrArg γ (Fin.ext rfl)
          · by_cases h2 : j.val = k
            · rw [dif_neg h1, dif_pos h2,
                dif_neg (by simp [Fin.val_natAdd]),
                dif_pos (by simp [Fin.val_natAdd])]
              congr 1; exact Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, h2])
            · rw [dif_neg h1, dif_neg h2,
                dif_neg (by simp [Fin.val_natAdd]),
                dif_neg (by simp [Fin.val_natAdd]; have := j.isLt; omega)]
              congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
        right_inv := fun γ ↦ by
          funext i; dsimp only [rEmbFn]
          by_cases h1 : i.val < k
          · rw [dif_pos h1, dif_pos (by simp [Fin.val_castAdd]; exact h1)]
            exact congrArg γ (Fin.ext rfl)
          · by_cases h2 : i.val = k + w
            · rw [dif_neg h1, dif_pos h2,
                dif_neg (by simp [Fin.val_castAdd, Fin.val_natAdd]),
                dif_pos (by simp [Fin.val_castAdd, Fin.val_natAdd])]
              congr 1; exact Fin.ext (by simp [Fin.val_natAdd, h2])
            · rw [dif_neg h1, dif_neg h2,
                dif_neg (by simp [Fin.val_natAdd]; omega),
                dif_neg (by simp [Fin.val_natAdd]; omega)]
              congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega) }
    let π' : Equiv.Perm (BitAssignment ((k + 1) + w)) := castEquiv.trans (π.trans castEquiv.symm)
    have hcomp : ∀ i : Fin (k + (w + 1)),
        (rBase.concat rMask h_bm) i = (rBase'.concat rMaskLo h_bm') (rEmb i) := by
      intro i
      change _ = (rBase'.concat rMaskLo h_bm') (rEmbFn i)
      dsimp only [rEmbFn]
      by_cases h1 : i.val < k
      · rw [dif_pos h1]
        have hi : i = Fin.castAdd (w + 1) ⟨i.val, h1⟩ := Fin.ext rfl
        calc (rBase.concat rMask h_bm) i
            = (rBase.concat rMask h_bm) (Fin.castAdd (w + 1) ⟨i.val, h1⟩) := congrArg _ hi
          _ = rBase ⟨i.val, h1⟩ := QRegister.concat_apply_left ..
          _ = rBase' (Fin.castAdd 1 ⟨i.val, h1⟩) := (QRegister.concat_apply_left ..).symm
          _ = (rBase'.concat rMaskLo h_bm') (Fin.castAdd w (Fin.castAdd 1 ⟨i.val, h1⟩)) :=
                (QRegister.concat_apply_left ..).symm
      · by_cases h2 : i.val = k + w
        · rw [dif_neg h1, dif_pos h2]
          have hi : i = Fin.natAdd k ⟨w, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd, h2])
          calc (rBase.concat rMask h_bm) i
              = (rBase.concat rMask h_bm) (Fin.natAdd k ⟨w, by omega⟩) := congrArg _ hi
            _ = rMask ⟨w, by omega⟩ := QRegister.concat_apply_right ..
            _ = (QRegister.singleton mw) 0 := rfl
            _ = rBase' (Fin.natAdd k 0) := (QRegister.concat_apply_right ..).symm
            _ = (rBase'.concat rMaskLo h_bm') (Fin.castAdd w (Fin.natAdd k 0)) :=
                  (QRegister.concat_apply_left ..).symm
        · rw [dif_neg h1, dif_neg h2]
          have hi : i = Fin.natAdd k ⟨i.val - k, by have := i.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          calc (rBase.concat rMask h_bm) i
              = (rBase.concat rMask h_bm) (Fin.natAdd k ⟨i.val - k, by have := i.isLt; omega⟩) :=
                  congrArg _ hi
            _ = rMask ⟨i.val - k, by have := i.isLt; omega⟩ := QRegister.concat_apply_right ..
            _ = rMaskLo ⟨i.val - k, by have := i.isLt; omega⟩ := rfl
            _ = (rBase'.concat rMaskLo h_bm')
                  (Fin.natAdd (k + 1) ⟨i.val - k, by have := i.isLt; omega⟩) :=
                  (QRegister.concat_apply_right ..).symm
    have hbody' : CleanSim (rBase'.concat rMaskLo h_bm') rWork (bitPermUnitary π') body := by
      have hs := CleanSim.ofSubTarget rEmb hcomp hbody
      have hU : rEmb.embedUnitary (bitPermUnitary π) = bitPermUnitary π' := by
        apply Subtype.ext; apply matrix_ext_ket; intro γ
        rw [embedUnitary_bitPermUnitary_mulVec_ket rEmb π γ]
        have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole ((k + 1) + w)) π' γ
        rw [QRegister.whole_embedUnitary] at hR; rw [hR]
        congr 1; funext j
        have hRj : writeReg γ (QRegister.whole ((k + 1) + w))
            (π' fun i ↦ γ ((QRegister.whole ((k + 1) + w)) i)) j =
            π' γ j := writeReg_apply_reg γ (QRegister.whole ((k + 1) + w)) _ j
        rw [hRj]
        by_cases hj : j ∈ Set.range rEmb.wires
        · rcases hj with ⟨i, rfl⟩
          rw [writeReg_apply_reg]
          change π (castEquiv γ) i = castEquiv.symm (π (castEquiv γ)) (rEmb i)
          exact (congrFun (castEquiv.right_inv (π (castEquiv γ))) i).symm
        · exfalso; apply hj
          by_cases hj1 : j.val < k
          · refine ⟨Fin.castAdd (w + 1) ⟨j.val, hj1⟩, ?_⟩
            change rEmbFn (Fin.castAdd (w + 1) ⟨j.val, hj1⟩) = j
            dsimp only [rEmbFn]; rw [dif_pos (by simp [Fin.val_castAdd]; exact hj1)]
            exact Fin.ext (by simp [Fin.val_castAdd])
          · by_cases hj2 : j.val = k
            · refine ⟨Fin.natAdd k ⟨w, by omega⟩, ?_⟩
              change rEmbFn (Fin.natAdd k ⟨w, by omega⟩) = j
              dsimp only [rEmbFn]
              rw [dif_neg (by simp [Fin.val_natAdd]), dif_pos (by simp [Fin.val_natAdd])]
              exact Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, hj2])
            · refine ⟨Fin.natAdd k ⟨j.val - (k + 1), by have := j.isLt; omega⟩, ?_⟩
              change rEmbFn (Fin.natAdd k ⟨j.val - (k + 1), by have := j.isLt; omega⟩) = j
              dsimp only [rEmbFn]
              rw [dif_neg (by simp [Fin.val_natAdd]),
                dif_neg (by simp [Fin.val_natAdd]; have := j.isLt; omega)]
              exact Fin.ext (by simp [Fin.val_natAdd]; omega)
      rwa [hU] at hs
    have hπ'_ctrl : ∀ γ, π' γ (Fin.castAdd w (Fin.castAdd 1 iCtrl)) =
        γ (Fin.castAdd w (Fin.castAdd 1 iCtrl)) := by
      intro γ; dsimp only [π', Equiv.trans_apply]
      have hcast : (⟨(Fin.castAdd w (Fin.castAdd 1 iCtrl)).val, iCtrl.isLt⟩ : Fin k) = iCtrl :=
        Fin.ext rfl
      change (if h1 : iCtrl.val < k then
        π (castEquiv γ) (Fin.castAdd (w + 1) ⟨iCtrl.val, h1⟩) else _) = _
      rw [dif_pos iCtrl.isLt, show (⟨iCtrl.val, iCtrl.isLt⟩ : Fin k) = iCtrl from rfl, hπ_ctrl]
      change γ (rEmbFn (Fin.castAdd (w + 1) iCtrl)) = _
      dsimp only [rEmbFn]; rw [dif_pos (by simp [Fin.val_castAdd])]
      exact congrArg γ (Fin.ext rfl)
    have hπ'_in : ∀ γ (i : Fin w), π' γ (Fin.castAdd w (Fin.castAdd 1 (iIn ⟨i.val, by omega⟩))) =
        γ (Fin.castAdd w (Fin.castAdd 1 (iIn ⟨i.val, by omega⟩))) := by
      intro γ i; dsimp only [π', Equiv.trans_apply]
      set ii := iIn ⟨i.val, by omega⟩
      have hlt : ii.val < k := ii.isLt
      change (if h1 : ii.val < k then
        π (castEquiv γ) (Fin.castAdd (w + 1) ⟨ii.val, h1⟩) else _) = _
      rw [dif_pos hlt, show (⟨ii.val, hlt⟩ : Fin k) = ii from rfl, hπ_in]
      change γ (rEmbFn (Fin.castAdd (w + 1) ii)) = _
      dsimp only [rEmbFn]; rw [dif_pos (by simp [Fin.val_castAdd])]
      exact congrArg γ (Fin.ext rfl)
    have hπ'_mlo : ∀ γ (i : Fin w), π' γ (Fin.natAdd (k + 1) i) = γ (Fin.natAdd (k + 1) i) := by
      intro γ i; dsimp only [π', Equiv.trans_apply]
      have hne1 : ¬(k + 1 + i.val < k) := by omega
      have hne2 : k + 1 + i.val ≠ k := by omega
      change (if h1 : k + 1 + i.val < k then _ else if h2 : k + 1 + i.val = k then _
        else π (castEquiv γ) (Fin.natAdd k ⟨(k + 1 + i.val) - (k + 1), by have := i.isLt; omega⟩)) = _
      rw [dif_neg hne1, dif_neg hne2]
      have hidx : (⟨(k + 1 + i.val) - (k + 1), by have := i.isLt; omega⟩ : Fin (w + 1)) =
          ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext (by show k + 1 + i.val - (k + 1) = i.val; omega)
      rw [hidx, hπ_mask]
      change γ (rEmb (Fin.natAdd k ⟨i.val, by have := i.isLt; omega⟩)) = _
      have hr : rEmb (Fin.natAdd k ⟨i.val, by have := i.isLt; omega⟩) = Fin.natAdd (k + 1) i := by
        change (if h1 : k + i.val < k then _ else if h2 : k + i.val = k + w then _
          else Fin.natAdd (k + 1) ⟨k + i.val - k, _⟩) = _
        rw [dif_neg (by omega), dif_neg (by have := i.isLt; omega)]
        exact Fin.ext (by simp [Fin.val_natAdd])
      rw [hr]
    have hπ'_mw : ∀ γ, π' γ (Fin.castAdd w (Fin.natAdd k 0)) = γ (Fin.castAdd w (Fin.natAdd k 0)) := by
      intro γ; dsimp only [π', Equiv.trans_apply]
      change (if h1 : k < k then _ else if h2 : k = k then
        π (castEquiv γ) (Fin.natAdd k ⟨w, by omega⟩) else _) = _
      rw [dif_neg (lt_irrefl k), dif_pos rfl, hπ_mask]
      change γ (rEmb (Fin.natAdd k ⟨w, by omega⟩)) = _
      have hr : rEmb (Fin.natAdd k ⟨w, by omega⟩) = Fin.castAdd w (Fin.natAdd k 0) := by
        change (if h1 : k + w < k then _ else if h2 : k + w = k + w then
          Fin.castAdd w (Fin.natAdd k 0) else _) = _
        rw [dif_neg (by omega), dif_pos rfl]
      rw [hr]
    have hci' : (QRegister.singleton ctrl).DisjointWires rInLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact hci.ne a ⟨b.val, by omega⟩
    have hcm' : (QRegister.singleton ctrl).DisjointWires rMaskLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact hcm.ne a ⟨b.val, by omega⟩
    have him' : rInLo.DisjointWires rMaskLo := by
      rw [QRegister.disjoint_iff]; intro a b; exact him.ne ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    have hih := andMaskSub_perm_cleanSim v ctrl rBase' (Fin.castAdd 1 iCtrl)
      (by dsimp only [rBase']; rw [QRegister.concat_apply_left, hctrl])
      w rInLo rMaskLo rWork (fun i ↦ Fin.castAdd 1 (iIn ⟨i.val, by omega⟩))
      (fun i ↦ by dsimp only [rBase']; rw [QRegister.concat_apply_left, hin ⟨i.val, by omega⟩]; rfl)
      hci' hcm' him' h_bm' h_bw' h_mlo_w π' hπ'_ctrl hπ'_in hπ'_mlo hbody'
    have hne_last : iCtrl ≠ iIn ⟨w, by omega⟩ := fun h ↦ by
      have : rBase iCtrl = rBase (iIn ⟨w, by omega⟩) := congrArg rBase.wires h
      rw [hctrl, hin] at this; exact hci.ne 0 ⟨w, by omega⟩ this
    have hbr := CleanSim.andBracket_perm v rBase mw (rMaskLo.concat rWork h_mlo_w)
      h_b_mw (disjoint_concat_right h_mlo_w h_bm_lo h_bw)
      (disjoint_concat_right h_mlo_w h_mlo_mw.symm h_mw_w)
      iCtrl (iIn ⟨w, by omega⟩) hne_last _
      (fun γ ↦ by
        change π' (Fin.addCases γ _) (Fin.castAdd w (Fin.castAdd 1 iCtrl)) = _
        rw [hπ'_ctrl, Fin.addCases_left])
      (fun γ ↦ by
        let g : BitAssignment (k + 1 + w) :=
          Fin.addCases γ (fun i : Fin w ↦
            γ (Fin.castAdd 1 iCtrl) * γ (Fin.castAdd 1 (iIn ⟨i.val, by omega⟩)))
        have hlt : (iIn ⟨w, by omega⟩).val < k := (iIn ⟨w, by omega⟩).isLt
        show π' g (Fin.castAdd w (Fin.castAdd 1 (iIn ⟨w, by omega⟩))) =
          γ (Fin.castAdd 1 (iIn ⟨w, by omega⟩))
        dsimp only [π', Equiv.trans_apply]
        change (if h1 : (iIn ⟨w, by omega⟩).val < k then
          π (castEquiv g) (Fin.castAdd (w + 1) ⟨(iIn ⟨w, by omega⟩).val, h1⟩) else _) = _
        rw [dif_pos hlt]
        have heq_i : (⟨(iIn ⟨w, by omega⟩).val, hlt⟩ : Fin k) = iIn ⟨w, by omega⟩ := Fin.ext rfl
        rw [heq_i, hπ_in (castEquiv g) ⟨w, by omega⟩]
        change g (rEmbFn (Fin.castAdd (w + 1) (iIn ⟨w, by omega⟩))) = _
        have hr : rEmbFn (Fin.castAdd (w + 1) (iIn ⟨w, by omega⟩)) =
            Fin.castAdd w (Fin.castAdd 1 (iIn ⟨w, by omega⟩)) := by
          dsimp only [rEmbFn]
          rw [dif_pos (by simp only [Fin.val_castAdd]; exact hlt)]
          exact Fin.ext (by simp only [Fin.val_castAdd])
        rw [hr]; simp only [g, Fin.addCases_left])
      (fun γ ↦ by
        change π' (Fin.addCases γ _) (Fin.castAdd w (Fin.natAdd k 0)) = _
        rw [hπ'_mw, Fin.addCases_left])
      hih
    have hcast_wire : ∀ {c₁ c₂ a₁ a₂ t₁ t₂ : Wire n}
        (hc : c₁ = c₂) (ha : a₁ = a₂) (ht : t₁ = t₂)
        {h1 h2 h3 h1' h2' h3'} (p : DynamicCircuit Var n),
        andBracket v c₁ a₁ t₁ h1 h2 h3 p = andBracket v c₂ a₂ t₂ h1' h2' h3' p := by
      intro _ _ _ _ _ _ hc ha ht _ _ _ _ _ _ _; subst hc; subst ha; subst ht; rfl
    have hscr := CleanSim.ofSubScratch (rPool := rMask.concat rWork h_mw)
      (disjoint_concat_right h_mw h_bm h_bw)
      (fun idx ↦ by
        by_cases h0 : idx.val = 0
        · refine ⟨Fin.castAdd m ⟨w, by omega⟩, ?_⟩
          have hi : idx = Fin.castAdd (w + m) (0 : Fin 1) := Fin.ext (by simp [Fin.val_castAdd, h0])
          rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
        · by_cases h1 : idx.val - 1 < w
          · refine ⟨Fin.castAdd m ⟨idx.val - 1, by omega⟩, ?_⟩
            have hi : idx = Fin.natAdd 1 (Fin.castAdd m ⟨idx.val - 1, h1⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            symm
            calc (rMask.concat rWork h_mw) (Fin.castAdd m ⟨idx.val - 1, by omega⟩)
                = rMask ⟨idx.val - 1, by omega⟩ := QRegister.concat_apply_left ..
              _ = rMaskLo ⟨idx.val - 1, h1⟩ := rfl
              _ = (rMaskLo.concat rWork h_mlo_w) (Fin.castAdd m ⟨idx.val - 1, h1⟩) :=
                    (QRegister.concat_apply_left ..).symm
              _ = ((QRegister.singleton mw).concat (rMaskLo.concat rWork h_mlo_w) _)
                    (Fin.natAdd 1 (Fin.castAdd m ⟨idx.val - 1, h1⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton mw).concat (rMaskLo.concat rWork h_mlo_w) _) idx :=
                    congrArg _ hi.symm
          · refine ⟨Fin.natAdd (w + 1) ⟨idx.val - 1 - w, by have := idx.isLt; omega⟩, ?_⟩
            have hi : idx = Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - 1 - w, by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            symm
            calc (rMask.concat rWork h_mw) (Fin.natAdd (w + 1) ⟨idx.val - 1 - w, by have := idx.isLt; omega⟩)
                = rWork ⟨idx.val - 1 - w, by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
              _ = (rMaskLo.concat rWork h_mlo_w) (Fin.natAdd w ⟨idx.val - 1 - w, by have := idx.isLt; omega⟩) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton mw).concat (rMaskLo.concat rWork h_mlo_w) _)
                    (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - 1 - w, by have := idx.isLt; omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton mw).concat (rMaskLo.concat rWork h_mlo_w) _) idx :=
                    congrArg _ hi.symm) hbr
    unfold andMaskSub
    dsimp only
    have hbr_eq := hcast_wire hctrl (hin ⟨w, by omega⟩) rfl
      (h1 := rBase.wires.injective.ne hne_last) (h2 := h_b_mw.ne iCtrl 0) (h3 := h_b_mw.ne (iIn ⟨w, by omega⟩) 0)
      (h1' := by simpa [QRegister.singleton_apply] using hci.ne 0 ⟨w, by omega⟩)
      (h2' := by simpa [QRegister.singleton_apply] using hcm.ne 0 ⟨w, by omega⟩)
      (h3' := him.ne ⟨w, by omega⟩ ⟨w, by omega⟩)
      (andMaskSub v ctrl w rInLo rMaskLo hci' hcm' him' body)
    -- Match the resulting permutation with `πEff`!
    intro Θ hΘ
    have hscr' := hscr Θ hΘ
    have hscr'' := (congrArg (fun p : DynamicCircuit Var n ↦ wp p.compile) hbr_eq) ▸ hscr'
    convert hscr'' using 2
    · congr 1; congr 1
      apply congrArg bitPermUnitary
      apply Equiv.ext; intro γ; funext q
      dsimp only [Equiv.coe_fn_mk, π', Equiv.trans_apply]
      change π _ (Fin.castAdd (w + 1) q) =
        (if h1 : q.val < k then π _ (Fin.castAdd (w + 1) ⟨q.val, h1⟩) else _)
      rw [dif_pos q.isLt]
      refine congrArg (fun δ ↦ π δ (Fin.castAdd (w + 1) q)) (funext fun idx ↦ ?_)
      dsimp only [castEquiv, Equiv.coe_fn_mk, rEmbFn]
      by_cases hi1 : idx.val < k
      · rw [dif_pos hi1, Fin.addCases_left]
        rw [show Fin.castAdd 1 ⟨idx.val, hi1⟩ = Fin.castSucc ⟨idx.val, hi1⟩ from rfl, Fin.snoc_castSucc]
        have heq : idx = Fin.castAdd (w + 1) ⟨idx.val, hi1⟩ := Fin.ext rfl
        conv_lhs => rw [heq]
        exact Fin.addCases_left ..
      · by_cases hi2 : idx.val = k + w
        · rw [dif_neg hi1, dif_pos hi2, Fin.addCases_left]
          rw [show Fin.natAdd k (0 : Fin 1) = Fin.last k from rfl, Fin.snoc_last]
          have heq : idx = Fin.natAdd k ⟨w, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd, hi2])
          conv_lhs => rw [heq]
          exact Fin.addCases_right ..
        · rw [dif_neg hi1, dif_neg hi2, Fin.addCases_right]
          rw [show Fin.castAdd 1 iCtrl = iCtrl.castSucc from rfl, Fin.snoc_castSucc,
            show Fin.castAdd 1 (iIn ⟨idx.val - k, by have := idx.isLt; omega⟩) =
              (iIn ⟨idx.val - k, by have := idx.isLt; omega⟩).castSucc from rfl, Fin.snoc_castSucc]
          have heq : idx = Fin.natAdd k ⟨idx.val - k, by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          conv_lhs => rw [heq]
          exact Fin.addCases_right ..
    · congr 1

end QuantumComputation.THC
