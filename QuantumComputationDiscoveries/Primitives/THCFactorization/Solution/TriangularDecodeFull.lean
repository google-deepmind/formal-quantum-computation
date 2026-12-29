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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeSim
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwapDone

/-!
# Zero-`sorry` `CleanSim` for `triStepDyn`, `triStepInvDyn`, `triDecodeDyn`, & `triDecodeInvDyn`

Completes the full exact `CleanSim` proofs for our bit-sliced restoring triangular decoder:
1. `wp_andMaskCompute_seq_uncompute`: exact WP equivalence between
   `andMaskCompute ; body ; andMaskUncompute` and `TriangularDecodeSim.andMaskSub ... body`.
2. `loadTriStepC_cleanSim`: pure-Clifford XOR loader for `triDeltaHi`.
3. `triStepDyn_cleanSim` & `triStepInvDyn_cleanSim`: exact `CleanSim` for
   `TriangularDecodeProofs.triStepUnitary` and its inverse.
4. `triDecodePerm`, `triDecodeDyn_cleanSim`, `triDecodeInvDyn_cleanSim`:
   full exact `CleanSim` for `triDecodeDyn` and `triDecodeInvDyn`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Exact `CleanSim.andMask_perm` (Direct Induction on `w`) -/

private theorem wp_dseq_append_singleton' {Var : Type} [DecidableEq Var] {n : ℕ}
    (ls : List (DynamicCircuit Var n)) (x : DynamicCircuit Var n)
    (Ψ : CQAssertion (Store Var) (2 ^ n)) :
    wp (dseq (ls ++ [x])).compile Ψ = wp (dseq ls).compile (wp x.compile Ψ) := by
  induction ls with
  | nil =>
    simp [dseq, DynamicCircuit.identity, DynamicCircuit.compile_seq, wp_qSeq, wp_circuit_compile,
      Circuit.compile_identity]
  | cons a as ih =>
    simp only [List.cons_append, dseq, DynamicCircuit.compile_seq, wp_qSeq, ih]

def andMaskPerm {k w : ℕ} (iCtrl : Fin k) (iIn : Fin w → Fin k)
    (π : Equiv.Perm (BitAssignment (k + w)))
    (hπ_ctrl : ∀ γ, π γ (Fin.castAdd w iCtrl) = γ (Fin.castAdd w iCtrl))
    (hπ_in : ∀ γ (i : Fin w), π γ (Fin.castAdd w (iIn i)) = γ (Fin.castAdd w (iIn i)))
    (hπ_mask : ∀ γ (i : Fin w), π γ (Fin.natAdd k i) = γ (Fin.natAdd k i)) :
    Equiv.Perm (BitAssignment k) where
  toFun γ q := π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w q)
  invFun γ q := π.symm (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w q)
  left_inv γ := by
    funext q
    have hl : Fin.addCases
        (fun r ↦ π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w r))
        (fun i ↦ π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w iCtrl) *
                 π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w (iIn i))) =
        π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) := by
      funext idx; refine Fin.addCases (fun r ↦ by simp) (fun i ↦ by
        simp [hπ_ctrl, hπ_in, hπ_mask]) idx
    change π.symm _ (Fin.castAdd w q) = γ q
    rw [hl, Equiv.symm_apply_apply, Fin.addCases_left]
  right_inv γ := by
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
      funext idx; refine Fin.addCases (fun r ↦ by simp) (fun i ↦ by
        simp [hs_c, hs_i, hs_m]) idx
    change π _ (Fin.castAdd w q) = γ q
    rw [hl, Equiv.apply_symm_apply, Fin.addCases_left]

private theorem restrictToZeroAncilla_of_P0 {Var : Type} [DecidableEq Var] {n m₁ m₂ : ℕ}
    (r₁ : QRegister m₁ n) (r₂ : QRegister m₂ n)
    (hP0 : r₁.basisOutcomeProjector 0 = r₂.basisOutcomeProjector 0)
    (Φ : CQAssertion (Store Var) (2 ^ n)) :
    Φ.restrictToZeroAncilla r₁ = Φ.restrictToZeroAncilla r₂ := by
  funext τ; simp only [CQAssertion.restrictToZeroAncilla, hP0]

private theorem basisOutcomeProjector_concat_zero_left {n m : ℕ}
    (r0 : QRegister 0 n) (rW : QRegister m n) (h : r0.DisjointWires rW) :
    (r0.concat rW h).basisOutcomeProjector 0 = rW.basisOutcomeProjector 0 := by
  apply matrix_ext_ket; intro β
  rw [ket_basisOutcomeProjector_zero, ket_basisOutcomeProjector_zero]
  by_cases hw : ∀ j : Fin m, β (rW j) = 0
  · rw [if_pos hw, if_pos (fun idx ↦ by
      have : idx = Fin.natAdd 0 ⟨idx.val, by have := idx.isLt; omega⟩ := Fin.ext (by simp [Fin.val_natAdd])
      rw [this, QRegister.concat_apply_right]; exact hw _)]
  · rw [if_neg hw, if_neg (fun hall ↦ hw fun j ↦ by
      have := hall (Fin.natAdd 0 j)
      change β ((r0.concat rW h) (Fin.natAdd 0 j)) = 0 at this
      rwa [QRegister.concat_apply_right] at this)]

private theorem basisOutcomeProjector_concat_cons_eq {n w m : ℕ}
    (rMask : QRegister (w + 1) n) (rWork : QRegister m n) (h_mw : rMask.DisjointWires rWork)
    (rMaskT : QRegister w n) (h_mTw : rMaskT.DisjointWires rWork)
    (hmT : ∀ i : Fin w, rMaskT i = rMask i.succ)
    (h_m0_mtw : (QRegister.singleton (rMask 0)).DisjointWires (rMaskT.concat rWork h_mTw)) :
    ((QRegister.singleton (rMask 0)).concat (rMaskT.concat rWork h_mTw) h_m0_mtw).basisOutcomeProjector 0 =
    (rMask.concat rWork h_mw).basisOutcomeProjector 0 := by
  apply matrix_ext_ket; intro β
  rw [ket_basisOutcomeProjector_zero, ket_basisOutcomeProjector_zero]
  have hiff :
      (∀ idx : Fin (1 + (w + m)),
        β (((QRegister.singleton (rMask 0)).concat (rMaskT.concat rWork h_mTw) h_m0_mtw) idx) = 0) ↔
      (∀ idx : Fin ((w + 1) + m), β ((rMask.concat rWork h_mw) idx) = 0) := by
    constructor
    · intro h idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [QRegister.concat_apply_left]
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simpa [QRegister.concat_apply_left] using h (Fin.castAdd (w + m) 0)
        · have h1 := h (Fin.natAdd 1 (Fin.castAdd m i'))
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left, hmT] at h1
          exact h1
      · rw [QRegister.concat_apply_right]
        simpa [QRegister.concat_apply_right] using h (Fin.natAdd 1 (Fin.natAdd w j))
    · intro h idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · cases Subsingleton.elim i 0
        rw [QRegister.concat_apply_left, QRegister.singleton_apply]
        simpa [QRegister.concat_apply_left] using h (Fin.castAdd m 0)
      · rw [QRegister.concat_apply_right]
        refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) j
        · rw [QRegister.concat_apply_left, hmT]
          have h1 := h (Fin.castAdd m i'.succ)
          rw [QRegister.concat_apply_left] at h1
          exact h1
        · rw [QRegister.concat_apply_right]
          simpa [QRegister.concat_apply_right] using h (Fin.natAdd (w + 1) j')
  by_cases h1 : ∀ idx : Fin (1 + (w + m)),
      β (((QRegister.singleton (rMask 0)).concat (rMaskT.concat rWork h_mTw) h_m0_mtw) idx) = 0
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (mt hiff.mpr h1)]

private theorem CleanSim.congr_perm_P0 {Var : Type} [DecidableEq Var] {n k m₁ m₂ : ℕ}
    {rTarget : QRegister k n} {rScr₁ : QRegister m₁ n} {rScr₂ : QRegister m₂ n}
    {π₁ π₂ : Equiv.Perm (BitAssignment k)} {P₁ P₂ : DynamicCircuit Var n}
    (hP0 : rScr₁.basisOutcomeProjector 0 = rScr₂.basisOutcomeProjector 0)
    (hπ : ∀ γ, π₁ γ = π₂ γ)
    (hwp : ∀ Ψ, wp P₁.compile Ψ = wp P₂.compile Ψ)
    (h : CleanSim rTarget rScr₂ (bitPermUnitary π₂) P₂) :
    CleanSim rTarget rScr₁ (bitPermUnitary π₁) P₁ := by
  intro Θ hΘ
  rw [hwp, Equiv.ext hπ]
  have hr1 := restrictToZeroAncilla_of_P0 rScr₁ rScr₂ hP0 Θ
  rw [hr1]
  have hσ := h Θ hΘ
  rwa [restrictToZeroAncilla_of_P0 rScr₁ rScr₂ hP0]

private theorem CleanSim.andMask_perm_aux {Var : Type} [DecidableEq Var] {n m : ℕ} (v : Var)
    (ctrl : Wire n) :
    ∀ (w k : ℕ) (rBase : QRegister k n) (iCtrl : Fin k) (hctrl : rBase iCtrl = ctrl)
      (rIn rMask : QRegister w n) (rWork : QRegister m n)
      (iIn : Fin w → Fin k) (hin : ∀ i : Fin w, rBase (iIn i) = rIn i)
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
      CleanSim rBase (rMask.concat rWork h_mw)
        (bitPermUnitary (andMaskPerm iCtrl iIn π hπ_ctrl hπ_in hπ_mask))
        (.seq (andMaskCompute v ctrl rIn rMask hci hcm him)
          (.seq body (andMaskUncompute v ctrl rIn rMask hci hcm him)))
  | 0, k, rBase, iCtrl, hctrl, rIn, rMask, rWork, iIn, hin, hci, hcm, him,
    h_bm, h_bw, h_mw, π, hπ_ctrl, hπ_in, hπ_mask, body, hbody => by
    have hU_eq : (rBase.concat rMask h_bm).embedUnitary (bitPermUnitary π) =
        rBase.embedUnitary (bitPermUnitary (andMaskPerm iCtrl iIn π hπ_ctrl hπ_in hπ_mask)) := by
      apply Subtype.ext; apply matrix_ext_ket; intro β
      rw [embedUnitary_bitPermUnitary_mulVec_ket, embedUnitary_bitPermUnitary_mulVec_ket]
      congr 1; funext q
      by_cases hq : q ∈ Set.range rBase.wires
      · rcases hq with ⟨r, rfl⟩
        have hr : rBase r = (rBase.concat rMask h_bm) (Fin.castAdd 0 r) :=
          (QRegister.concat_apply_left ..).symm
        conv_lhs => rw [hr, writeReg_apply_reg]
        rw [writeReg_apply_reg]
        change π (fun idx ↦ β ((rBase.concat rMask h_bm) idx)) (Fin.castAdd 0 r) =
          π (Fin.addCases (fun a ↦ β (rBase a)) (fun i ↦ β (rBase iCtrl) * β (rBase (iIn i)))) (Fin.castAdd 0 r)
        exact congrArg (fun δ ↦ π δ (Fin.castAdd 0 r)) (funext fun idx ↦ by
          have hidx : idx = Fin.castAdd 0 ⟨idx.val, by have := idx.isLt; omega⟩ := Fin.ext rfl
          rw [hidx, QRegister.concat_apply_left, Fin.addCases_left])
      · have hnot : q ∉ Set.range (rBase.concat rMask h_bm).wires := by
          rintro ⟨idx, hidx⟩
          have : idx = Fin.castAdd 0 ⟨idx.val, by have := idx.isLt; omega⟩ := Fin.ext rfl
          rw [this, QRegister.concat_apply_left] at hidx
          exact hq ⟨_, hidx⟩
        rw [writeReg_apply_of_not_mem _ _ _ _ hnot, writeReg_apply_of_not_mem _ _ _ _ hq]
    have hbody' : CleanSim rBase rWork (bitPermUnitary (andMaskPerm iCtrl iIn π hπ_ctrl hπ_in hπ_mask)) body := by
      intro Θ hΘ; have h := hbody Θ hΘ; rwa [hU_eq] at h
    exact CleanSim.congr_perm_P0
      (basisOutcomeProjector_concat_zero_left rMask rWork h_mw)
      (fun _ ↦ rfl)
      (fun Ψ ↦ by
        simp only [andMaskCompute, andMaskUncompute, QuantumComputation.THC.dseq, DynamicCircuit.compile_seq,
          DynamicCircuit.identity, wp_qSeq, Circuit.compile_identity,
          List.ofFn_zero, List.reverse_nil, Function.comp_def]
        have hid : ∀ Φ : CQAssertion (Store Var) (2 ^ n),
            wp (QProg.qAssign (Circuit.identity (n := n)).eval) Φ = Φ := fun Φ ↦ by
          funext σ; simp [wp, CQAssertion.qAssign_apply, Circuit.eval_identity, Observable.conjUnitary_one]
        change wp (DynamicCircuit.circuit Circuit.identity).compile
          (wp body.compile (wp (DynamicCircuit.circuit Circuit.identity).compile Ψ)) = wp body.compile Ψ
        have hc : ∀ Φ : CQAssertion (Store Var) (2 ^ n),
            wp (DynamicCircuit.circuit Circuit.identity).compile Φ = Φ := fun Φ ↦ by
          rw [DynamicCircuit.compile_circuit, wp_circuit_compile]
          funext σ; simp [CQAssertion.qAssign_apply, Circuit.eval_identity, Observable.conjUnitary_one]
        rw [hc, hc])
      hbody'
  | w + 1, k, rBase, iCtrl, hctrl, rIn, rMask, rWork, iIn, hin, hci, hcm, him,
    h_bm, h_bw, h_mw, π, hπ_ctrl, hπ_in, hπ_mask, body, hbody => by
    let m0 := rMask 0
    let rInT : QRegister w n :=
      { wires := ⟨fun i ↦ rIn i.succ, fun x y h ↦ Fin.succ_injective _ (rIn.wires.injective h)⟩ }
    let rMaskT : QRegister w n :=
      { wires := ⟨fun i ↦ rMask i.succ, fun x y h ↦ Fin.succ_injective _ (rMask.wires.injective h)⟩ }
    have h_bm0 : rBase.DisjointWires (QRegister.singleton m0) := by
      rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply, m0] using h_bm.ne i 0
    let rBase' : QRegister (k + 1) n := rBase.concat (QRegister.singleton m0) h_bm0
    have h_b'mT : rBase'.DisjointWires rMaskT :=
      disjoint_concat_left h_bm0
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_bm.ne i j.succ)
        (by rw [QRegister.disjoint_iff]; intro i j
            exact rMask.wires.injective.ne (Fin.succ_ne_zero j).symm)
    have h_b'w : rBase'.DisjointWires rWork :=
      disjoint_concat_left h_bm0 h_bw
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply, m0] using h_mw.ne 0 j)
    have h_mTw : rMaskT.DisjointWires rWork := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_mw.ne i.succ j
    have hciT : (QRegister.singleton ctrl).DisjointWires rInT := by
      rw [QRegister.disjoint_iff]; intro i j; exact hci.ne i j.succ
    have hcmT : (QRegister.singleton ctrl).DisjointWires rMaskT := by
      rw [QRegister.disjoint_iff]; intro i j; exact hcm.ne i j.succ
    have himT : rInT.DisjointWires rMaskT := by
      rw [QRegister.disjoint_iff]; intro i j; exact him.ne i.succ j.succ
    let eAssoc : Fin ((k + 1) + w) ≃ Fin (k + (w + 1)) :=
      { toFun := fun x ↦ ⟨x.val, by omega⟩
        invFun := fun x ↦ ⟨x.val, by omega⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Fin.ext rfl }
    let π' : Equiv.Perm (BitAssignment ((k + 1) + w)) :=
      { toFun := fun γ x ↦ π (fun y ↦ γ (eAssoc.symm y)) (eAssoc x)
        invFun := fun γ x ↦ π.symm (fun y ↦ γ (eAssoc.symm y)) (eAssoc x)
        left_inv := fun γ ↦ funext fun x ↦ by simp
        right_inv := fun γ ↦ funext fun x ↦ by simp }
    have hπ'_eq : (rBase'.concat rMaskT h_b'mT).embedUnitary (bitPermUnitary π') =
        (rBase.concat rMask h_bm).embedUnitary (bitPermUnitary π) := by
      have hwire : ∀ x : Fin ((k + 1) + w),
          (rBase'.concat rMaskT h_b'mT) x = (rBase.concat rMask h_bm) (eAssoc x) := fun x ↦ by
        by_cases hx0 : x.val < k
        · have hx : x = Fin.castAdd w (Fin.castAdd 1 ⟨x.val, hx0⟩) := Fin.ext rfl
          have he : eAssoc x = Fin.castAdd (w + 1) ⟨x.val, hx0⟩ := Fin.ext rfl
          calc (rBase'.concat rMaskT h_b'mT) x
              = (rBase'.concat rMaskT h_b'mT) (Fin.castAdd w (Fin.castAdd 1 ⟨x.val, hx0⟩)) := congrArg _ hx
            _ = rBase ⟨x.val, hx0⟩ := by rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
            _ = (rBase.concat rMask h_bm) (Fin.castAdd (w + 1) ⟨x.val, hx0⟩) := (QRegister.concat_apply_left ..).symm
            _ = (rBase.concat rMask h_bm) (eAssoc x) := congrArg _ he.symm
        · by_cases hx1 : x.val = k
          · have hx : x = Fin.castAdd w (Fin.natAdd k (0 : Fin 1)) := Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, hx1])
            have he : eAssoc x = Fin.natAdd k (0 : Fin (w + 1)) := Fin.ext (by simp [eAssoc, Fin.val_natAdd, hx1])
            calc (rBase'.concat rMaskT h_b'mT) x
                = (rBase'.concat rMaskT h_b'mT) (Fin.castAdd w (Fin.natAdd k (0 : Fin 1))) := congrArg _ hx
              _ = rMask 0 := by rw [QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
              _ = (rBase.concat rMask h_bm) (Fin.natAdd k (0 : Fin (w + 1))) := (QRegister.concat_apply_right ..).symm
              _ = (rBase.concat rMask h_bm) (eAssoc x) := congrArg _ he.symm
          · have hx : x = Fin.natAdd (k + 1) ⟨x.val - (k + 1), by have := x.isLt; omega⟩ :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            have he : eAssoc x = Fin.natAdd k (⟨x.val - (k + 1), by have := x.isLt; omega⟩ : Fin w).succ :=
              Fin.ext (by simp [eAssoc, Fin.val_natAdd, Fin.val_succ]; omega)
            calc (rBase'.concat rMaskT h_b'mT) x
                = (rBase'.concat rMaskT h_b'mT) (Fin.natAdd (k + 1) ⟨x.val - (k + 1), by have := x.isLt; omega⟩) := congrArg _ hx
              _ = rMask (⟨x.val - (k + 1), by have := x.isLt; omega⟩ : Fin w).succ := QRegister.concat_apply_right ..
              _ = (rBase.concat rMask h_bm) (Fin.natAdd k (⟨x.val - (k + 1), by have := x.isLt; omega⟩ : Fin w).succ) := (QRegister.concat_apply_right ..).symm
              _ = (rBase.concat rMask h_bm) (eAssoc x) := congrArg _ he.symm
      apply Subtype.ext; apply matrix_ext_ket; intro β
      rw [embedUnitary_bitPermUnitary_mulVec_ket, embedUnitary_bitPermUnitary_mulVec_ket]
      congr 1; funext q
      by_cases hq : q ∈ Set.range (rBase.concat rMask h_bm).wires
      · rcases hq with ⟨y, rfl⟩
        have hy : (rBase.concat rMask h_bm) y = (rBase'.concat rMaskT h_b'mT) (eAssoc.symm y) := by
          rw [hwire, Equiv.apply_symm_apply]
        conv_lhs => rw [hy, writeReg_apply_reg]
        rw [writeReg_apply_reg]
        change π (fun z ↦ β ((rBase'.concat rMaskT h_b'mT) (eAssoc.symm z))) (eAssoc (eAssoc.symm y)) = _
        rw [Equiv.apply_symm_apply]
        exact congrArg (fun δ ↦ π δ y) (funext fun z ↦
          congrArg β (by rw [hwire, Equiv.apply_symm_apply]))
      · have hnot : q ∉ Set.range (rBase'.concat rMaskT h_b'mT).wires := by
          rintro ⟨x, hx⟩; exact hq ⟨eAssoc x, (hwire x).symm.trans hx⟩
        rw [writeReg_apply_of_not_mem _ _ _ _ hnot, writeReg_apply_of_not_mem _ _ _ _ hq]
    have hbody' : CleanSim (rBase'.concat rMaskT h_b'mT) rWork (bitPermUnitary π') body := by
      intro Θ hΘ; have h := hbody Θ hΘ; rwa [← hπ'_eq] at h
    have hπ'_c : ∀ γ, π' γ (Fin.castAdd w (Fin.castAdd 1 iCtrl)) = γ (Fin.castAdd w (Fin.castAdd 1 iCtrl)) := fun γ ↦ by
      change π _ (eAssoc (Fin.castAdd w (Fin.castAdd 1 iCtrl))) = _
      rw [show eAssoc (Fin.castAdd w (Fin.castAdd 1 iCtrl)) = Fin.castAdd (w + 1) iCtrl from Fin.ext rfl, hπ_ctrl]; rfl
    have hπ'_i : ∀ γ (i : Fin w), π' γ (Fin.castAdd w (Fin.castAdd 1 (iIn i.succ))) = γ (Fin.castAdd w (Fin.castAdd 1 (iIn i.succ))) := fun γ i ↦ by
      change π _ (eAssoc (Fin.castAdd w (Fin.castAdd 1 (iIn i.succ)))) = _
      rw [show eAssoc (Fin.castAdd w (Fin.castAdd 1 (iIn i.succ))) = Fin.castAdd (w + 1) (iIn i.succ) from Fin.ext rfl, hπ_in]; rfl
    have hπ'_m : ∀ γ (i : Fin w), π' γ (Fin.natAdd (k + 1) i) = γ (Fin.natAdd (k + 1) i) := fun γ i ↦ by
      change π _ (eAssoc (Fin.natAdd (k + 1) i)) = _
      rw [show eAssoc (Fin.natAdd (k + 1) i) = Fin.natAdd k i.succ from Fin.ext (by simp [eAssoc, Fin.val_natAdd, Fin.val_succ]; omega), hπ_mask]
      exact congrArg γ (Fin.ext (by simp [eAssoc, Fin.val_natAdd, Fin.val_succ]; omega))
    have hih := CleanSim.andMask_perm_aux v ctrl w (k + 1) rBase' (Fin.castAdd 1 iCtrl)
      (by simp [rBase', QRegister.concat_apply_left, hctrl]) rInT rMaskT rWork
      (fun i ↦ Fin.castAdd 1 (iIn i.succ))
      (fun i ↦ by
        change rBase' (Fin.castAdd 1 (iIn i.succ)) = rInT i
        rw [QRegister.concat_apply_left, hin i.succ]; rfl)
      hciT hcmT himT h_b'mT h_b'w h_mTw π' hπ'_c hπ'_i hπ'_m hbody'
    have h_m0_mtw : (QRegister.singleton m0).DisjointWires (rMaskT.concat rWork h_mTw) :=
      disjoint_concat_right h_mTw
        (by rw [QRegister.disjoint_iff]; intro i j
            exact rMask.wires.injective.ne (Fin.succ_ne_zero j).symm)
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply, m0] using h_mw.ne 0 j)
    have h_b_mtw : rBase.DisjointWires (rMaskT.concat rWork h_mTw) :=
      disjoint_concat_right h_mTw
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_bm.ne i j.succ) h_bw
    have hi_ne : iCtrl ≠ iIn 0 := fun h ↦
      hci.ne 0 0 (by rw [QRegister.singleton_apply, ← hctrl, ← hin 0, h])
    have houter := CleanSim.andBracket_perm v rBase m0 (rMaskT.concat rWork h_mTw)
      h_bm0 h_b_mtw h_m0_mtw iCtrl (iIn 0) hi_ne
      (andMaskPerm (Fin.castAdd 1 iCtrl) (fun i ↦ Fin.castAdd 1 (iIn i.succ)) π' hπ'_c hπ'_i hπ'_m)
      (fun γ ↦ by
        dsimp only [andMaskPerm, Equiv.coe_fn_mk]
        change π _ (eAssoc (Fin.castAdd w (Fin.castAdd 1 iCtrl))) = _
        rw [show eAssoc (Fin.castAdd w (Fin.castAdd 1 iCtrl)) = Fin.castAdd (w + 1) iCtrl from Fin.ext rfl, hπ_ctrl]
        dsimp only
        rw [show eAssoc.symm (Fin.castAdd (w + 1) iCtrl) = Fin.castAdd w (Fin.castAdd 1 iCtrl) from Fin.ext rfl, Fin.addCases_left])
      (fun γ ↦ by
        dsimp only [andMaskPerm, Equiv.coe_fn_mk]
        change π _ (eAssoc (Fin.castAdd w (Fin.castAdd 1 (iIn 0)))) = _
        rw [show eAssoc (Fin.castAdd w (Fin.castAdd 1 (iIn 0))) = Fin.castAdd (w + 1) (iIn 0) from Fin.ext rfl, hπ_in]
        dsimp only
        rw [show eAssoc.symm (Fin.castAdd (w + 1) (iIn 0)) = Fin.castAdd w (Fin.castAdd 1 (iIn 0)) from Fin.ext rfl, Fin.addCases_left])
      (fun γ ↦ by
        dsimp only [andMaskPerm, Equiv.coe_fn_mk]
        change π _ (eAssoc (Fin.castAdd w (Fin.natAdd k 0))) = _
        rw [show eAssoc (Fin.castAdd w (Fin.natAdd k 0)) = Fin.natAdd k 0 from Fin.ext (by simp [eAssoc, Fin.val_natAdd]), hπ_mask]
        dsimp only
        rw [show eAssoc.symm (Fin.natAdd k 0) = Fin.castAdd w (Fin.natAdd k 0) from Fin.ext (by simp [eAssoc, Fin.val_natAdd]), Fin.addCases_left])
      hih
    have hwp_eq : ∀ Ψ,
        wp (DynamicCircuit.seq (andMaskCompute v ctrl rIn rMask hci hcm him)
          (.seq body (andMaskUncompute v ctrl rIn rMask hci hcm him))).compile Ψ =
        wp (QuantumComputation.THC.andBracket v (rBase iCtrl) (rBase (iIn 0)) m0
          (rBase.wires.injective.ne hi_ne) (h_bm0.ne iCtrl 0) (h_bm0.ne (iIn 0) 0)
          (.seq (andMaskCompute v ctrl rInT rMaskT hciT hcmT himT)
            (.seq body (andMaskUncompute v ctrl rInT rMaskT hciT hcmT himT)))).compile Ψ := by
      intro Ψ
      unfold andMaskCompute andMaskUncompute QuantumComputation.THC.andBracket
      have hC0 : DynamicCircuit.andCompute (Var := Var) ctrl (rIn 0) m0 (hcm.ne 0 0) (him.ne 0 0) =
          DynamicCircuit.andCompute (Var := Var) (rBase iCtrl) (rBase (iIn 0)) m0
            (h_bm0.ne iCtrl 0) (h_bm0.ne (iIn 0) 0) := by
        congr 1; exact hctrl.symm; exact (hin 0).symm
      have hU0 : DynamicCircuit.andUncompute v ctrl (rIn 0) m0 (hci.ne 0 0) =
          DynamicCircuit.andUncompute v (rBase iCtrl) (rBase (iIn 0)) m0
            (rBase.wires.injective.ne hi_ne) := by
        congr 1; exact hctrl.symm; exact (hin 0).symm
      let fC (i : Fin (w + 1)) := DynamicCircuit.andCompute (Var := Var) ctrl (rIn i) (rMask i)
        (hcm.ne 0 i) (him.ne i i)
      let fU (i : Fin (w + 1)) := DynamicCircuit.andUncompute v ctrl (rIn i) (rMask i) (hci.ne 0 i)
      have hc : List.ofFn fC = fC 0 :: List.ofFn (fun i : Fin w ↦ fC i.succ) := List.ofFn_succ (f := fC)
      have hu : (List.ofFn fU).reverse = (List.ofFn (fun i : Fin w ↦ fU i.succ)).reverse ++ [fU 0] := by
        rw [List.ofFn_succ (f := fU), List.reverse_cons]
      rw [hc, hu]
      simp only [DynamicCircuit.compile_seq, wp_qSeq]
      rw [wp_dseq_append_singleton']
      simp only [DynamicCircuit.compile_seq, wp_qSeq, fC, fU]
      have hlistC : List.ofFn (fun i : Fin w ↦ DynamicCircuit.andCompute (Var := Var) ctrl (rIn i.succ) (rMask i.succ)
            (hcm.ne 0 i.succ) (him.ne i.succ i.succ)) =
          List.ofFn (fun i : Fin w ↦ DynamicCircuit.andCompute (Var := Var) ctrl (rInT i) (rMaskT i)
            (hcmT.ne 0 i) (himT.ne i i)) := rfl
      have hlistU : (List.ofFn (fun i : Fin w ↦ DynamicCircuit.andUncompute v ctrl (rIn i.succ) (rMask i.succ)
            (hci.ne 0 i.succ))).reverse =
          (List.ofFn (fun i : Fin w ↦ DynamicCircuit.andUncompute v ctrl (rInT i) (rMaskT i)
            (hciT.ne 0 i))).reverse := rfl
      rw [hlistC, hlistU]
      have hc0' : (DynamicCircuit.andCompute (Var := Var) ctrl (rIn 0) (rMask 0) (hcm.ne 0 0) (him.ne 0 0)).compile =
          (DynamicCircuit.andCompute (Var := Var) (rBase iCtrl) (rBase (iIn 0)) m0 (h_bm0.ne iCtrl 0) (h_bm0.ne (iIn 0) 0)).compile :=
        congrArg DynamicCircuit.compile hC0
      have hu0' : (DynamicCircuit.andUncompute v ctrl (rIn 0) (rMask 0) (hci.ne 0 0)).compile =
          (DynamicCircuit.andUncompute v (rBase iCtrl) (rBase (iIn 0)) m0 (rBase.wires.injective.ne hi_ne)).compile :=
        congrArg DynamicCircuit.compile hU0
      simp only [QuantumComputation.THC.dseq, List.foldr_cons, DynamicCircuit.compile_seq, wp_qSeq, hc0', hu0']
    exact CleanSim.congr_perm_P0
      (basisOutcomeProjector_concat_cons_eq rMask rWork h_mw rMaskT h_mTw (fun _ ↦ rfl) h_m0_mtw).symm
      (fun γ ↦ by
        funext q
        dsimp only [andMaskPerm, Equiv.coe_fn_mk]
        change π (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd (w + 1) q) =
          π (fun y ↦ Fin.addCases _ _ (eAssoc.symm y)) (Fin.castAdd (w + 1) q)
        refine congrArg (fun δ ↦ π δ (Fin.castAdd (w + 1) q)) (funext fun y ↦ ?_)
        refine Fin.addCases (fun r ↦ ?_) (fun i ↦ ?_) y
        · simp only [Fin.addCases_left]
          change γ r = Fin.addCases (Fin.snoc γ _) _ (Fin.castAdd w (Fin.castAdd 1 r))
          rw [Fin.addCases_left, show Fin.castAdd 1 r = r.castSucc from rfl, Fin.snoc_castSucc]
        · simp only [Fin.addCases_right]
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · rw [show eAssoc.symm (Fin.natAdd k (0 : Fin (w + 1))) = Fin.castAdd w (Fin.natAdd k 0) from
              Fin.ext (by simp [eAssoc, Fin.val_natAdd]), Fin.addCases_left,
              show Fin.natAdd k (0 : Fin 1) = Fin.last k from rfl, Fin.snoc_last]
          · rw [show eAssoc.symm (Fin.natAdd k i'.succ) = Fin.natAdd (k + 1) i' from
              Fin.ext (by simp [eAssoc, Fin.val_natAdd, Fin.val_succ]; omega), Fin.addCases_right]
            simp only [show Fin.castAdd 1 iCtrl = iCtrl.castSucc from rfl,
              show Fin.castAdd 1 (iIn i'.succ) = (iIn i'.succ).castSucc from rfl,
              Fin.snoc_castSucc])
      hwp_eq houter

theorem CleanSim.andMask_perm {Var : Type} [DecidableEq Var] {n k m : ℕ} (v : Var)
    (ctrl : Wire n) (rBase : QRegister k n) (iCtrl : Fin k) (hctrl : rBase iCtrl = ctrl)
    (w : ℕ) (rIn rMask : QRegister w n) (rWork : QRegister m n)
    (iIn : Fin w → Fin k) (hin : ∀ i : Fin w, rBase (iIn i) = rIn i)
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
    (hbody : CleanSim (rBase.concat rMask h_bm) rWork (bitPermUnitary π) body) :
    CleanSim rBase (rMask.concat rWork h_mw)
      (bitPermUnitary (andMaskPerm iCtrl iIn π hπ_ctrl hπ_in hπ_mask))
      (.seq (andMaskCompute v ctrl rIn rMask hci hcm him)
        (.seq body (andMaskUncompute v ctrl rIn rMask hci hcm him))) :=
  CleanSim.andMask_perm_aux v ctrl w k rBase iCtrl hctrl rIn rMask rWork iIn hin
    hci hcm him h_bm h_bw h_mw π hπ_ctrl hπ_in hπ_mask hbody

/-! ## Section 2: Exact Action of `loadTriStepC` -/

theorem ket_loadTriStepC_aux {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister (nS - triLowZero j) n)
    (h_nd : rNu.DisjointWires rDelta) :
    ∀ (l : List (Fin b)) (_hl : l.Nodup) (β : BitAssignment n),
      ((l.foldr
        (fun k acc ↦
          if h : j < k.val ∧ k.val + j - triLowZero j < nS - triLowZero j then
            Circuit.CNOT (rNu k) (rDelta ⟨k.val + j - triLowZero j, h.2⟩)
              (h_nd.ne k ⟨k.val + j - triLowZero j, h.2⟩) ;;ᶜ acc
          else acc)
        .identity).eval.1) *ᵥ ket β =
      ket (writeReg β rDelta fun i : Fin (nS - triLowZero j) ↦
        β (rDelta i) +
          if h : ∃ k ∈ l, j < k.val ∧ k.val + j - triLowZero j = i.val then
            β (rNu ⟨i.val + triLowZero j - j, by
              rcases h with ⟨k, _, hkj, hkeq⟩; have := k.isLt; unfold triLowZero at hkeq ⊢; omega⟩)
          else 0) := by
  intro l hnd β; induction l generalizing β with
  | nil =>
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.not_mem_nil, false_and, exists_false, ↓reduceDIte, add_zero]
    congr 1; funext q
    by_cases hq : q ∈ Set.range rDelta.wires
    · rcases hq with ⟨i, rfl⟩; exact (writeReg_apply_reg β rDelta (fun i ↦ β (rDelta i)) i).symm
    · exact (writeReg_apply_of_not_mem β rDelta (fun i ↦ β (rDelta i)) q hq).symm
  | cons k ks ih =>
    have hk_not : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd_ks : ks.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.foldr_cons]
    split_ifs with hk
    · have hrec := ih hnd_ks (Function.update β (rDelta ⟨k.val + j - triLowZero j, hk.2⟩)
        (β (rDelta ⟨k.val + j - triLowZero j, hk.2⟩) + β (rNu k)))
      rw [eval_seq_mulVec, ket_CNOT]
      refine hrec.trans (congrArg ket ?_)
      have hnu_pres : ∀ (β' : BitAssignment n) (f : Fin (nS - triLowZero j) → ZMod 2),
          writeReg β' rDelta f (rNu k) = β' (rNu k) := fun β' f ↦
        writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact h_nd.ne k i hi.symm)
      funext q
      by_cases hq : q = rDelta ⟨k.val + j - triLowZero j, hk.2⟩
      · subst hq
        rw [writeReg_apply_reg, writeReg_apply_reg, Function.update_self]
        have hno_ks : ¬(∃ m ∈ ks, j < m.val ∧ m.val + j - triLowZero j = k.val + j - triLowZero j) := by
          rintro ⟨m, hm, hmj, hmeq⟩
          have : m = k := Fin.ext (by unfold triLowZero at hmeq; omega)
          exact hk_not (this ▸ hm)
        rw [dif_neg hno_ks, add_zero, dif_pos ⟨k, List.mem_cons_self, hk.1, rfl⟩]
        have hk_idx : k.val + j - triLowZero j + triLowZero j - j = k.val := by
          have := hk.1; unfold triLowZero; omega
        congr 1; exact congrArg (fun x ↦ β (rNu x)) (Fin.ext hk_idx.symm)
      · by_cases hqd : q ∈ Set.range rDelta.wires
        · rcases hqd with ⟨i, rfl⟩
          rw [writeReg_apply_reg, writeReg_apply_reg, Function.update_of_ne hq]
          have hine : i.val ≠ k.val + j - triLowZero j := fun h ↦
            hq (congrArg rDelta.wires (Fin.ext h))
          have hiff : (∃ m ∈ k :: ks, j < m.val ∧ m.val + j - triLowZero j = i.val) ↔
              (∃ m ∈ ks, j < m.val ∧ m.val + j - triLowZero j = i.val) := by
            constructor
            · rintro ⟨m, hm, h1, h2⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact absurd h2.symm hine
              · exact ⟨m, hm', h1, h2⟩
            · rintro ⟨m, hm, h1, h2⟩; exact ⟨m, List.mem_cons_of_mem _ hm, h1, h2⟩
          by_cases hks : ∃ m ∈ ks, j < m.val ∧ m.val + j - triLowZero j = i.val
          · rw [dif_pos hks, dif_pos (hiff.mpr hks)]
            rcases hks with ⟨m, _, hmj, hmeq⟩
            have hne_nu : rNu ⟨i.val + triLowZero j - j, by have := m.isLt; unfold triLowZero at hmeq ⊢; omega⟩ ≠
                rDelta ⟨k.val + j - triLowZero j, hk.2⟩ := h_nd.ne _ _
            rw [Function.update_of_ne hne_nu]
          · rw [dif_neg hks, dif_neg (mt hiff.mp hks)]
        · rw [writeReg_apply_of_not_mem _ _ _ _ hqd, writeReg_apply_of_not_mem _ _ _ _ hqd,
            Function.update_of_ne hq]
    · rw [ih hnd_ks]; congr 1; congr 1; funext i; congr 1
      have hiff : (∃ m ∈ k :: ks, j < m.val ∧ m.val + j - triLowZero j = i.val) ↔
          (∃ m ∈ ks, j < m.val ∧ m.val + j - triLowZero j = i.val) := by
        constructor
        · rintro ⟨m, hm, h1, h2⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd ⟨h1, by have := i.isLt; omega⟩ hk
          · exact ⟨m, hm', h1, h2⟩
        · rintro ⟨m, hm, h1, h2⟩; exact ⟨m, List.mem_cons_of_mem _ hm, h1, h2⟩
      simp only [hiff]

/-- Exact permutation for `loadTriStepC`: XORs the bit-pattern of `triDeltaHi nS b j ν` onto `rDelta`. -/
noncomputable def loadTriStepPerm (nS b j : ℕ) :
    Equiv.Perm (BitAssignment (b + (nS - triLowZero j))) :=
  let lo := triLowZero j
  let nEff := nS - lo
  let mask (νBits : Fin b → ZMod 2) (i : Fin nEff) : ZMod 2 :=
    (((triConst j / 2 ^ lo).testBit i.val).toNat : ZMod 2) +
      if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = i.val then νBits (Classical.choose h) else 0
  let fn (γ : BitAssignment (b + nEff)) : BitAssignment (b + nEff) :=
    Fin.addCases (fun k ↦ γ (Fin.castAdd nEff k))
      (fun i ↦ γ (Fin.natAdd b i) + mask (fun k ↦ γ (Fin.castAdd nEff k)) i)
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    funext idx; refine Fin.addCases (fun k ↦ by simp [fn]) (fun i ↦ by
      simp only [fn, Fin.addCases_right, Fin.addCases_left]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]) idx
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv }

theorem bitsVal_mask_eq_triDeltaHi (nS b j : ℕ) (νBits : Fin b → ZMod 2) :
    bitsVal (fun i : Fin (nS - triLowZero j) ↦
      (((triConst j / 2 ^ triLowZero j).testBit i.val).toNat : ZMod 2) +
      if h : ∃ k : Fin b, j < k.val ∧ k.val + j - triLowZero j = i.val then
        νBits (Classical.choose h) else 0) =
    triDeltaHi nS b j νBits := rfl

theorem ket_loadTriStepC {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister (nS - triLowZero j) n)
    (h_nd : rNu.DisjointWires rDelta) (β : BitAssignment n) :
    (loadTriStepC j rNu rDelta h_nd).eval.1 *ᵥ ket β =
      ((rNu.concat rDelta h_nd).embedUnitary (bitPermUnitary (loadTriStepPerm nS b j))).1 *ᵥ ket β := by
  rw [embedUnitary_bitPermUnitary_mulVec_ket (rNu.concat rDelta h_nd) (loadTriStepPerm nS b j) β]
  unfold loadTriStepC
  rw [eval_seq_mulVec]
  unfold xorConstCirc
  rw [ket_xorConstCirc_aux rDelta (triConst j / 2 ^ triLowZero j) (List.finRange _) β (List.nodup_finRange _)]
  rw [ket_loadTriStepC_aux j rNu rDelta h_nd (List.finRange b) (List.nodup_finRange b)]
  congr 1; funext q
  by_cases hqd : q ∈ Set.range rDelta.wires
  · rcases hqd with ⟨i, rfl⟩
    have hidx : rDelta i = (rNu.concat rDelta h_nd) (Fin.natAdd b i) := (QRegister.concat_apply_right ..).symm
    rw [hidx, writeReg_apply_reg]
    simp only [loadTriStepPerm, Equiv.coe_fn_mk, Fin.addCases_right]
    have hnu_pres : ∀ k : Fin b,
        (if ∃ a ∈ List.finRange (nS - triLowZero j), rDelta a = rNu k ∧
            (triConst j / 2 ^ triLowZero j).testBit a.val = true
          then β (rNu k) + 1 else β (rNu k)) = β (rNu k) := fun k ↦
      if_neg fun ⟨a, _, ha, _⟩ ↦ h_nd.ne k a ha.symm
    have harg : (fun k : Fin b ↦ (if ∃ a ∈ List.finRange (nS - triLowZero j), rDelta a = rNu k ∧
            (triConst j / 2 ^ triLowZero j).testBit a.val = true
          then β (rNu k) + 1 else β (rNu k))) = fun k ↦ β (rNu k) := funext hnu_pres
    have harg2 : (fun k : Fin b ↦ β ((rNu.concat rDelta h_nd) (Fin.castAdd (nS - triLowZero j) k))) =
        fun k ↦ β (rNu k) := funext fun k ↦ by simp [QRegister.concat_apply_left]
    simp only [QRegister.concat_apply_left, hnu_pres]
    have h_ex_eq : (∃ a ∈ List.finRange (nS - triLowZero j),
        rDelta a = rDelta i ∧ (triConst j / 2 ^ triLowZero j).testBit a.val = true) ↔
        (triConst j / 2 ^ triLowZero j).testBit i.val = true := by
      constructor
      · rintro ⟨a, _, ha, ht⟩; rw [rDelta.wires.injective ha] at ht; exact ht
      · intro ht; exact ⟨i, List.mem_finRange i, rfl, ht⟩
    have h_k_eq : (∃ k ∈ List.finRange b, j < k.val ∧ k.val + j - triLowZero j = i.val) ↔
        (∃ k : Fin b, j < k.val ∧ k.val + j - triLowZero j = i.val) := by
      simp [List.mem_finRange]
    rw [← hidx, writeReg_apply_reg]
    have hnu_bit :
        (if h : ∃ k ∈ List.finRange b, j < k.val ∧ k.val + j - triLowZero j = i.val then
          β (rNu ⟨i.val + triLowZero j - j, by
            rcases h with ⟨k, _, hkj, hkeq⟩; have := k.isLt; unfold triLowZero at hkeq ⊢; omega⟩)
        else 0) =
        (if h : ∃ k : Fin b, j < k.val ∧ k.val + j - triLowZero j = i.val then
          β (rNu (Classical.choose h)) else 0) := by
      by_cases h : ∃ k : Fin b, j < k.val ∧ k.val + j - triLowZero j = i.val
      · rw [dif_pos h, dif_pos (h_k_eq.mpr h)]
        congr 2; apply Fin.ext
        have hs := Classical.choose_spec h
        dsimp only; unfold triLowZero at hs ⊢; omega
      · rw [dif_neg h, dif_neg (mt h_k_eq.mp h)]
    have hconst_bit : ∀ b0 : Bool, (if b0 = true then (1 : ZMod 2) else 0) = (b0.toNat : ZMod 2) := by
      intro b0; cases b0 <;> simp
    rw [hnu_bit]
    by_cases ht : (triConst j / 2 ^ triLowZero j).testBit i.val = true
    · rw [if_pos (h_ex_eq.mpr ht), ht]; simp [Bool.toNat_true]; ring
    · rw [if_neg (mt h_ex_eq.mp ht), show (triConst j / 2 ^ triLowZero j).testBit i.val = false from by
        cases h : (triConst j / 2 ^ triLowZero j).testBit i.val <;> simp_all]
      simp [Bool.toNat_false]
  · have hno : ¬∃ a ∈ List.finRange (nS - triLowZero j),
        rDelta a = q ∧ (triConst j / 2 ^ triLowZero j).testBit a.val = true := by
      rintro ⟨a, _, ha, _⟩; exact hqd ⟨a, ha⟩
    rw [writeReg_apply_of_not_mem _ _ _ _ hqd, if_neg hno]
    by_cases hqn : q ∈ Set.range rNu.wires
    · rcases hqn with ⟨k, rfl⟩
      have hk : rNu k = (rNu.concat rDelta h_nd) (Fin.castAdd (nS - triLowZero j) k) :=
        (QRegister.concat_apply_left ..).symm
      rw [hk, writeReg_apply_reg]; simp [loadTriStepPerm, QRegister.concat_apply_left]
    · exact (writeReg_apply_of_not_mem _ _ _ _ (by
        rintro ⟨idx, hidx⟩
        exact Fin.addCases (fun k h ↦ hqn ⟨k, (QRegister.concat_apply_left ..).symm.trans h⟩)
          (fun i h ↦ hqd ⟨i, (QRegister.concat_apply_right ..).symm.trans h⟩) idx hidx)).symm

theorem loadTriStepC_cleanSim {Var : Type} [DecidableEq Var] {b nS n mR : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister (nS - triLowZero j) n) (rRest : QRegister mR n)
    (h_nd : rNu.DisjointWires rDelta)
    (h_nr : rNu.DisjointWires rRest)
    (h_dr : rDelta.DisjointWires rRest) :
    CleanSim (rNu.concat rDelta h_nd) rRest (bitPermUnitary (loadTriStepPerm nS b j))
      (.circuit (Var := Var) (loadTriStepC j rNu rDelta h_nd)) :=
  CleanSim.ofCircuit_eq (Var := Var) (rNu.concat rDelta h_nd) rRest (disjoint_concat_left h_nd h_nr h_dr)
    (loadTriStepC j rNu rDelta h_nd) (bitPermUnitary (loadTriStepPerm nS b j))
    (matrix_ext_ket (ket_loadTriStepC j rNu rDelta h_nd))

/-! ## Section 3: Exact `CleanSim` for `triStepDyn` & `triStepInvDyn` -/

private theorem bitPermUnitary_one {k : ℕ} :
    bitPermUnitary (1 : Equiv.Perm (BitAssignment k)) = 1 := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) 1 γ
  rw [QRegister.whole_embedUnitary] at h; rw [h, Submonoid.coe_one, Matrix.one_mulVec]
  exact congrArg ket (funext fun q ↦ writeReg_apply_reg γ (QRegister.whole k) γ q)

private theorem bitPermUnitary_mul {k : ℕ} (p q : Equiv.Perm (BitAssignment k)) :
    bitPermUnitary p * bitPermUnitary q = bitPermUnitary (p * q) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  have hγw : (fun i ↦ γ ((QRegister.whole k).wires i)) = γ := rfl
  have hq := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) q γ
  have hp := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) p (writeReg γ (QRegister.whole k) (q γ))
  have hpq := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) (p * q) γ
  rw [QRegister.whole_embedUnitary] at hq hp hpq
  rw [hγw] at hq hpq
  rw [hq, hp, hpq]
  have hw_reg : ∀ (β δ : BitAssignment k) (i : Fin k), writeReg β (QRegister.whole k) δ i = δ i :=
    fun β δ i ↦ writeReg_apply_reg β (QRegister.whole k) δ i
  exact congrArg ket (funext fun idx ↦ by
    rw [hw_reg, hw_reg]
    change p (fun j ↦ writeReg γ (QRegister.whole k) (q γ) j) idx = p (q γ) idx
    exact congrFun (congrArg p (funext fun j ↦ hw_reg γ (q γ) j)) idx)

private theorem dropAnc_bitPerm {Var : Type} [DecidableEq Var] {n k mA mR : ℕ}
    (rKeep : QRegister k n) (rAnc : QRegister mA n) (rRest : QRegister mR n)
    (h_ka : rKeep.DisjointWires rAnc)
    (h_kr : rKeep.DisjointWires rRest)
    (h_ar : rAnc.DisjointWires rRest)
    (πFull : Equiv.Perm (BitAssignment (k + mA)))
    (πEff : Equiv.Perm (BitAssignment k))
    (P : DynamicCircuit Var n)
    (hsim : CleanSim (rKeep.concat rAnc h_ka) rRest (bitPermUnitary πFull) P)
    (hanc_iff : ∀ γ : BitAssignment (k + mA),
      (∀ i : Fin mA, πFull γ (Fin.natAdd k i) = 0) ↔ (∀ i : Fin mA, γ (Fin.natAdd k i) = 0))
    (hkeep_eq : ∀ γ : BitAssignment (k + mA),
      (∀ i : Fin mA, γ (Fin.natAdd k i) = 0) →
      ∀ j : Fin k, πFull γ (Fin.castAdd mA j) = πEff (fun x ↦ γ (Fin.castAdd mA x)) j) :
    CleanSim rKeep (rAnc.concat rRest h_ar) (bitPermUnitary πEff) P := by
  refine CleanSim.dropAnc rKeep rAnc rRest h_ka h_kr h_ar (bitPermUnitary πFull) (bitPermUnitary πEff) P hsim ?_
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [embedUnitary_bitPermUnitary_mulVec_ket (rKeep.concat rAnc h_ka) πFull β]
  rw [ket_basisOutcomeProjector_zero, ket_basisOutcomeProjector_zero]
  set γ : BitAssignment (k + mA) := fun x ↦ β ((rKeep.concat rAnc h_ka) x)
  have hβ_iff : (∀ i : Fin mA, writeReg β (rKeep.concat rAnc h_ka) (πFull γ) (rAnc i) = 0) ↔
      (∀ i : Fin mA, β (rAnc i) = 0) := by
    have hl : ∀ i : Fin mA, writeReg β (rKeep.concat rAnc h_ka) (πFull γ) (rAnc i) =
        πFull γ (Fin.natAdd k i) := fun i ↦ by
      rw [show rAnc i = (rKeep.concat rAnc h_ka) (Fin.natAdd k i) from (QRegister.concat_apply_right ..).symm,
        writeReg_apply_reg]
    have hr : ∀ i : Fin mA, β (rAnc i) = γ (Fin.natAdd k i) := fun i ↦ by
      dsimp only [γ]; rw [QRegister.concat_apply_right]
    simp_rw [hl, hr]; exact hanc_iff γ
  by_cases h0 : ∀ i : Fin mA, β (rAnc i) = 0
  · rw [if_pos (hβ_iff.mpr h0), if_pos h0, embedUnitary_bitPermUnitary_mulVec_ket rKeep πEff β]
    congr 1; funext q
    by_cases hqk : q ∈ Set.range rKeep.wires
    · rcases hqk with ⟨j, rfl⟩
      conv_lhs =>
        rw [show rKeep j = (rKeep.concat rAnc h_ka) (Fin.castAdd mA j) from (QRegister.concat_apply_left ..).symm]
        rw [writeReg_apply_reg]
      conv_rhs => rw [writeReg_apply_reg]
      rw [hkeep_eq γ (fun i ↦ by dsimp only [γ]; rw [QRegister.concat_apply_right]; exact h0 i) j]
      exact congrArg (fun δ ↦ πEff δ j) (funext fun x ↦ by dsimp only [γ]; rw [QRegister.concat_apply_left])
    · by_cases hqa : q ∈ Set.range rAnc.wires
      · rcases hqa with ⟨i, rfl⟩
        rw [writeReg_apply_of_not_mem _ _ _ _ hqk, h0 i]
        rw [show rAnc i = (rKeep.concat rAnc h_ka) (Fin.natAdd k i) from (QRegister.concat_apply_right ..).symm,
          writeReg_apply_reg]
        exact (hanc_iff γ).mpr (fun i' ↦ by dsimp only [γ]; rw [QRegister.concat_apply_right]; exact h0 i') i
      · have hnot : q ∉ Set.range (rKeep.concat rAnc h_ka).wires := by
          rintro ⟨x, hx⟩
          exact Fin.addCases (fun j h ↦ hqk ⟨j, (QRegister.concat_apply_left ..).symm.trans h⟩)
            (fun i h ↦ hqa ⟨i, (QRegister.concat_apply_right ..).symm.trans h⟩) x hx
        rw [writeReg_apply_of_not_mem _ _ _ _ hnot, writeReg_apply_of_not_mem _ _ _ _ hqk]
  · rw [if_neg (mt hβ_iff.mp h0), if_neg h0, Matrix.mulVec_zero]

private noncomputable def triStepLoadPerm (nS b lo : ℕ) (j : ℕ) :
    Equiv.Perm (BitAssignment ((nS + b) + (nS - lo))) :=
  let nEff := nS - lo
  let fn (γ : BitAssignment ((nS + b) + nEff)) : BitAssignment ((nS + b) + nEff) :=
    Fin.addCases (fun i ↦ γ (Fin.castAdd nEff i))
      (fun i ↦ γ (Fin.natAdd (nS + b) i) +
        ((((triConst j / 2 ^ lo).testBit i.val).toNat : ZMod 2) +
          if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = i.val then
            γ (Fin.castAdd nEff (Fin.natAdd nS (Classical.choose h))) else 0))
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    funext idx; refine Fin.addCases (fun i ↦ by simp [fn]) (fun i ↦ by
      simp only [fn, Fin.addCases_right, Fin.addCases_left]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]) idx
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv }

private def triStepXPerm (nS b lo j : ℕ) (hj : j < b) :
    Equiv.Perm (BitAssignment ((nS + b) + (nS - lo))) :=
  let iFlag : Fin ((nS + b) + (nS - lo)) := Fin.castAdd (nS - lo) (Fin.natAdd nS ⟨j, hj⟩)
  { toFun := fun γ ↦ Function.update γ iFlag (γ iFlag + 1)
    invFun := fun γ ↦ Function.update γ iFlag (γ iFlag + 1)
    left_inv := fun γ ↦ by
      funext q; by_cases h : q = iFlag
      · subst h; simp [add_assoc, CharTwo.add_self_eq_zero]
      · simp [Function.update_of_ne h]
    right_inv := fun γ ↦ by
      funext q; by_cases h : q = iFlag
      · subst h; simp [add_assoc, CharTwo.add_self_eq_zero]
      · simp [Function.update_of_ne h] }

private noncomputable def triStepCmpPerm (nS b lo j : ℕ) (hj : j < b) (hle_nS : lo < nS) :
    Equiv.Perm (BitAssignment ((nS + b) + (nS - lo))) :=
  let nEff := nS - lo
  let iFlag : Fin ((nS + b) + nEff) := Fin.castAdd nEff (Fin.natAdd nS ⟨j, hj⟩)
  let fn (γ : BitAssignment ((nS + b) + nEff)) : BitAssignment ((nS + b) + nEff) :=
    let aVal := bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))
    let bVal := bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd (nS + b) i))
    Function.update γ iFlag (γ iFlag + if aVal < bVal then 1 else 0)
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    dsimp only [fn]
    have ha : ∀ i : Fin nEff, Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩) ≠ iFlag := by
      intro i h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    have hb : ∀ i : Fin nEff, Fin.natAdd (nS + b) i ≠ iFlag := by
      intro i h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp_rw [Function.update_of_ne (ha _), Function.update_of_ne (hb _),
      Function.update_self, Function.update_idem, add_assoc, CharTwo.add_self_eq_zero,
      add_zero, Function.update_eq_self]
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv }

private noncomputable def triStepAddSubFn (nS b lo : ℕ) (hle_nS : lo < nS) (dir : Bool)
    (γ : BitAssignment (((nS + b) + (nS - lo)) + (nS - lo))) :
    BitAssignment (((nS + b) + (nS - lo)) + (nS - lo)) :=
  let nEff := nS - lo
  let maskVal := bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i))
  let remHiVal := bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))))
  let newVal := if dir then (remHiVal + maskVal) % 2 ^ nEff
                else (remHiVal + (2 ^ nEff - maskVal)) % 2 ^ nEff
  have hlt : newVal < 2 ^ nEff := by
    dsimp only [newVal]; split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos nEff)
  fun idx ↦
    if h : lo ≤ idx.val ∧ idx.val < nS then
      basisBits nEff ⟨newVal, hlt⟩ ⟨idx.val - lo, by omega⟩
    else γ idx

private theorem triStepAddSubFn_inv (nS b lo : ℕ) (hle_nS : lo < nS)
    (d1 d2 : Bool) (hne : d1 ≠ d2)
    (γ : BitAssignment (((nS + b) + (nS - lo)) + (nS - lo))) :
    triStepAddSubFn nS b lo hle_nS d2 (triStepAddSubFn nS b lo hle_nS d1 γ) = γ := by
  let nEff := nS - lo
  have hmask : ∀ i : Fin nEff,
      triStepAddSubFn nS b lo hle_nS d1 γ (Fin.natAdd ((nS + b) + nEff) i) =
      γ (Fin.natAdd ((nS + b) + nEff) i) := fun i ↦ by
    unfold triStepAddSubFn; rw [dif_neg (by simp [Fin.val_natAdd]; omega)]
  have hrem_bits :
      (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ
        (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) =
      basisBits nEff ⟨if d1 then
          (bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
           bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i))) % 2 ^ nEff
        else
          (bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
           (2 ^ nEff - bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i)))) % 2 ^ nEff,
        by split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos nEff)⟩ := by
    funext i; unfold triStepAddSubFn
    rw [dif_pos (by simp [Fin.val_castAdd]; have := i.isLt; omega)]
    have hlt_lo : lo + i.val < nS := by have : i.val < nS - lo := i.isLt; omega
    have hidx : (⟨(Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, hlt_lo⟩))).val - lo, by
        simp only [Fin.val_castAdd]; omega⟩ : Fin nEff) = i :=
      Fin.ext (by simp only [Fin.val_castAdd]; omega)
    rw [hidx]
  have hrem : bitsVal (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ
      (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) =
      (if d1 then
          (bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
           bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i))) % 2 ^ nEff
        else
          (bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
           (2 ^ nEff - bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i)))) % 2 ^ nEff) := by
    rw [hrem_bits]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits nEff) _)
  funext idx; unfold triStepAddSubFn
  by_cases h : lo ≤ idx.val ∧ idx.val < nS
  · rw [dif_pos h]
    set mv := bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i))
    set rv := bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))))
    have hm_lt : mv < 2 ^ nEff := bitsVal_lt _
    have hr_lt : rv < 2 ^ nEff := bitsVal_lt _
    have hval : (if d2 then
        ((if d1 then (rv + mv) % 2 ^ nEff else (rv + (2 ^ nEff - mv)) % 2 ^ nEff) + mv) % 2 ^ nEff
      else ((if d1 then (rv + mv) % 2 ^ nEff else (rv + (2 ^ nEff - mv)) % 2 ^ nEff) + (2 ^ nEff - mv)) % 2 ^ nEff) = rv := by
      cases d1 <;> cases d2
      · exact absurd rfl hne
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]
        rw [show rv + (2 ^ nEff - mv) + mv = rv + 1 * 2 ^ nEff by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]
        rw [show rv + mv + (2 ^ nEff - mv) = rv + 1 * 2 ^ nEff by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      · exact absurd rfl hne
    have hfin : (⟨if d2 then ((if d1 then (rv + mv) % 2 ^ nEff else (rv + (2 ^ nEff - mv)) % 2 ^ nEff) + mv) % 2 ^ nEff
          else ((if d1 then (rv + mv) % 2 ^ nEff else (rv + (2 ^ nEff - mv)) % 2 ^ nEff) + (2 ^ nEff - mv)) % 2 ^ nEff,
          by split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos nEff)⟩ : Fin (2 ^ nEff)) =
        (basisBits nEff).symm (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) :=
      Fin.ext hval
    have harg : (⟨if d2 then (bitsVal (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ
            (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
          bitsVal (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ (Fin.natAdd ((nS + b) + nEff) i))) % 2 ^ nEff
        else (bitsVal (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ
            (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
          (2 ^ nEff - bitsVal (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ (Fin.natAdd ((nS + b) + nEff) i)))) % 2 ^ nEff,
        by split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos nEff)⟩ : Fin (2 ^ nEff)) =
        (basisBits nEff).symm (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) := by
      apply Fin.ext; change (if d2 then _ else _) = rv
      rw [show bitsVal (fun i : Fin nEff ↦ triStepAddSubFn nS b lo hle_nS d1 γ
          (Fin.natAdd ((nS + b) + nEff) i)) = mv from congrArg bitsVal (funext hmask)]
      rw [hrem]; exact hval
    exact (congrArg (fun k : Fin (2 ^ nEff) ↦ basisBits nEff k ⟨idx.val - lo, by omega⟩) harg).trans
      ((congrFun (Equiv.apply_symm_apply (basisBits nEff) _) _).trans
        (congrArg γ (Fin.ext (by simp [Fin.val_castAdd]; omega))))
  · rw [dif_neg h]; conv_lhs => unfold triStepAddSubFn
    rw [dif_neg h]

private theorem div_pow_lt_pow_sub' (rem nS lo : ℕ) (hrem : rem < 2 ^ nS) :
    rem / 2 ^ lo < 2 ^ (nS - lo) := by
  by_cases hle : lo ≤ nS
  · have hpow : 2 ^ nS = 2 ^ lo * 2 ^ (nS - lo) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hrem; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lo)).mpr (by linarith)
  · have : rem / 2 ^ lo = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this]; exact Nat.two_pow_pos _

private noncomputable def triStepAddSubPerm (nS b lo : ℕ) (hle_nS : lo < nS) (dir : Bool) :
    Equiv.Perm (BitAssignment (((nS + b) + (nS - lo)) + (nS - lo))) where
  toFun := triStepAddSubFn nS b lo hle_nS dir
  invFun := triStepAddSubFn nS b lo hle_nS (!dir)
  left_inv := triStepAddSubFn_inv nS b lo hle_nS dir (!dir) (by cases dir <;> decide)
  right_inv := triStepAddSubFn_inv nS b lo hle_nS (!dir) dir (by cases dir <;> decide)

private theorem bitsVal_div_pow_eq_slice {nS lo : ℕ} (hle : lo ≤ nS) (f : Fin nS → ZMod 2) :
    bitsVal f / 2 ^ lo = bitsVal (fun i : Fin (nS - lo) ↦ f ⟨lo + i.val, by omega⟩) := by
  have hlt : bitsVal f / 2 ^ lo < 2 ^ (nS - lo) := div_pow_lt_pow_sub' _ nS lo (bitsVal_lt f)
  have heq : (⟨bitsVal f / 2 ^ lo, hlt⟩ : Fin (2 ^ (nS - lo))) =
      (basisBits (nS - lo)).symm (fun i : Fin (nS - lo) ↦ f ⟨lo + i.val, by omega⟩) := by
    apply (basisBits (nS - lo)).injective; rw [Equiv.apply_symm_apply]
    funext i; apply ZMod.val_injective 2
    rw [basisBits_eq_div_mod, basisBits_val_eq_div_mod f ⟨lo + i.val, by omega⟩,
      Nat.div_div_eq_div_mul, ← pow_add]
    simp [ZMod.val_natCast]
  exact congrArg Fin.val heq

private theorem triStep_addSub_U_eq {nS b lo m : ℕ} (hle_nS : lo < nS)
    (hn : nS - lo = m + 1) (dir : Bool)
    (rEmbSub : QRegister ((m + 1) + (m + 1)) (((nS + b) + (nS - lo)) + (nS - lo)))
    (hEmb_lt : ∀ i : Fin (m + 1),
      rEmbSub (Fin.castAdd (m + 1) i) =
      Fin.natAdd ((nS + b) + (nS - lo)) ⟨i.val, by omega⟩)
    (hEmb_ge : ∀ i : Fin (m + 1),
      rEmbSub (Fin.natAdd (m + 1) i) =
      Fin.castAdd (nS - lo) (Fin.castAdd (nS - lo) (Fin.castAdd b ⟨lo + i.val, by omega⟩))) :
    rEmbSub.embedUnitary (if dir then addUnitary (m + 1) else subUnitary (m + 1)) =
      bitPermUnitary (triStepAddSubPerm nS b lo hle_nS dir) := by
  let nEff := nS - lo
  let πSub := triStepAddSubPerm nS b lo hle_nS dir
  let eSub : Equiv.Perm (BitAssignment ((m + 1) + (m + 1))) :=
    if dir then addEquiv (m + 1) else (addEquiv (m + 1)).symm
  have hU_eq : (if dir then addUnitary (m + 1) else subUnitary (m + 1)) = bitPermUnitary eSub := by
    cases dir <;> rfl
  rw [hU_eq]
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (((nS + b) + nEff) + nEff)) πSub γ
  rw [QRegister.whole_embedUnitary] at hR; rw [hR]
  rw [embedUnitary_bitPermUnitary_mulVec_ket rEmbSub eSub γ]
  congr 1; funext idx
  rw [show writeReg γ (QRegister.whole (((nS + b) + nEff) + nEff)) _ idx = _ from writeReg_apply_reg γ _ _ idx]
  by_cases hrem : lo ≤ idx.val ∧ idx.val < nS
  · have hpos_m : idx.val - lo < m + 1 := by omega
    have hx : idx = rEmbSub (Fin.natAdd (m + 1) ⟨idx.val - lo, hpos_m⟩) := by
      rw [hEmb_ge]; exact Fin.ext (by simp [Fin.val_castAdd]; omega)
    rw [hx, writeReg_apply_reg]
    change eSub (fun i ↦ γ (rEmbSub i)) (Fin.natAdd (m + 1) ⟨idx.val - lo, hpos_m⟩) =
      πSub (fun i ↦ γ ((QRegister.whole (((nS + b) + nEff) + nEff)).wires i))
        (rEmbSub.wires (Fin.natAdd (m + 1) ⟨idx.val - lo, hpos_m⟩))
    rw [← hx]
    change eSub (fun i ↦ γ (rEmbSub i)) (Fin.natAdd (m + 1) ⟨idx.val - lo, hpos_m⟩) =
      triStepAddSubFn nS b lo hle_nS dir γ idx
    unfold triStepAddSubFn
    rw [dif_pos hrem]
    have hbits_eq : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (f : Fin a₁ → ZMod 2) (g : Fin a₂ → ZMod 2),
        (∀ i : Fin a₁, f i = g ⟨i.val, h ▸ i.isLt⟩) → bitsVal f = bitsVal g := by
      rintro a₁ _ rfl f g hfg; exact congrArg bitsVal (funext hfg)
    have hmask_eq : bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.castAdd (m + 1) i))) =
        bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i)) :=
      hbits_eq hn.symm _ _ fun i ↦ congrArg γ (hEmb_lt i)
    have hrem_eq : bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.natAdd (m + 1) i))) =
        bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) :=
      hbits_eq hn.symm _ _ fun i ↦ congrArg γ (hEmb_ge i)
    have hpow_eq : 2 ^ (m + 1) = 2 ^ nEff := congrArg (2 ^ ·) hn.symm
    have hidx_eq : (⟨idx.val - lo, hpos_m⟩ : Fin (m + 1)).val =
        (⟨idx.val - lo, by omega⟩ : Fin nEff).val := rfl
    have hbit_eq : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) {v₁ v₂ : ℕ} (hv : v₁ = v₂)
        (h1 : v₁ < 2 ^ a₁) (h2 : v₂ < 2 ^ a₂) (j1 : Fin a₁) (j2 : Fin a₂) (hj : j1.val = j2.val),
        basisBits a₁ ⟨v₁, h1⟩ j1 = basisBits a₂ ⟨v₂, h2⟩ j2 := by
      rintro a₁ _ rfl v₁ _ rfl _ _ j1 j2 hj
      exact congrArg (basisBits a₁ ⟨v₁, _⟩) (Fin.ext hj)
    have hsub_val_eq : (bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.natAdd (m + 1) i))) +
        (2 ^ (m + 1) - bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.castAdd (m + 1) i))))) % 2 ^ (m + 1) =
        (bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
        (2 ^ nEff - bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i)))) % 2 ^ nEff := by
      rw [hmask_eq, hrem_eq, hpow_eq]
    have hadd_val_eq : (bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.natAdd (m + 1) i))) +
        bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.castAdd (m + 1) i)))) % 2 ^ (m + 1) =
        (bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) +
        bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd ((nS + b) + nEff) i))) % 2 ^ nEff := by
      rw [hmask_eq, hrem_eq, hpow_eq]
    have heSub_add : dir = true →
        eSub (fun i ↦ γ (rEmbSub i)) (Fin.natAdd (m + 1) ⟨idx.val - lo, hpos_m⟩) =
        basisBits (m + 1) ⟨(bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.natAdd (m + 1) i))) +
          bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.castAdd (m + 1) i)))) % 2 ^ (m + 1),
          Nat.mod_lt _ (Nat.two_pow_pos (m + 1))⟩ ⟨idx.val - lo, hpos_m⟩ := by
      rintro rfl
      exact addFun_t (m + 1) (fun i ↦ γ (rEmbSub i)) ⟨idx.val - lo, hpos_m⟩
    have heSub_sub : dir = false →
        eSub (fun i ↦ γ (rEmbSub i)) (Fin.natAdd (m + 1) ⟨idx.val - lo, hpos_m⟩) =
        basisBits (m + 1) ⟨(bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.natAdd (m + 1) i))) +
          (2 ^ (m + 1) - bitsVal (fun i : Fin (m + 1) ↦ γ (rEmbSub (Fin.castAdd (m + 1) i))))) % 2 ^ (m + 1),
          Nat.mod_lt _ (Nat.two_pow_pos (m + 1))⟩ ⟨idx.val - lo, hpos_m⟩ := by
      rintro rfl
      exact subFun_t (m + 1) (fun i ↦ γ (rEmbSub i)) ⟨idx.val - lo, hpos_m⟩
    cases hd : dir
    · rw [heSub_sub hd]
      exact hbit_eq hn.symm hsub_val_eq
        (Nat.mod_lt _ (Nat.two_pow_pos (m + 1))) (Nat.mod_lt _ (Nat.two_pow_pos nEff))
        ⟨idx.val - lo, hpos_m⟩ ⟨idx.val - lo, by omega⟩ hidx_eq
    · rw [heSub_add hd]
      exact hbit_eq hn.symm hadd_val_eq
        (Nat.mod_lt _ (Nat.two_pow_pos (m + 1))) (Nat.mod_lt _ (Nat.two_pow_pos nEff))
        ⟨idx.val - lo, hpos_m⟩ ⟨idx.val - lo, by omega⟩ hidx_eq
  · change _ = triStepAddSubFn nS b lo hle_nS dir γ idx
    unfold triStepAddSubFn; rw [dif_neg hrem]
    by_cases hmem : idx ∈ Set.range rEmbSub.wires
    · rcases hmem with ⟨x, hx⟩
      rw [← hx, writeReg_apply_reg]
      by_cases hxl : x.val < m + 1
      · have hx' : x = Fin.castAdd (m + 1) ⟨x.val, hxl⟩ := Fin.ext rfl
        rw [hx']
        have h_add_a : dir = true → eSub (fun i ↦ γ (rEmbSub i)) (Fin.castAdd (m + 1) ⟨x.val, hxl⟩) =
            γ (rEmbSub (Fin.castAdd (m + 1) ⟨x.val, hxl⟩)) := by
          rintro rfl; exact addFun_a (m + 1) (fun i ↦ γ (rEmbSub i)) ⟨x.val, hxl⟩
        have h_sub_a : dir = false → eSub (fun i ↦ γ (rEmbSub i)) (Fin.castAdd (m + 1) ⟨x.val, hxl⟩) =
            γ (rEmbSub (Fin.castAdd (m + 1) ⟨x.val, hxl⟩)) := by
          rintro rfl; exact subFun_a (m + 1) (fun i ↦ γ (rEmbSub i)) ⟨x.val, hxl⟩
        cases hd : dir
        · exact h_sub_a hd
        · exact h_add_a hd
      · exfalso
        have hxe : x = Fin.natAdd (m + 1) ⟨x.val - (m + 1), by have := x.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [hxe, hEmb_ge] at hx
        have hv := congrArg Fin.val hx; simp [Fin.val_castAdd] at hv; omega
    · exact writeReg_apply_of_not_mem _ _ _ _ hmem

/-- Exact `CleanSim` for `triStepDyn` and `triStepInvDyn`: parameterized by `fwd : Bool`
so the entire register embedding & stage-lifting proof is written once. -/
private theorem triStep_cleanSim_common {Var : Type} [DecidableEq Var] {b nS n : ℕ} (v : Var)
    (j : ℕ) (hj : j < b) (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc)
    (fwd : Bool) :
    CleanSim (rRem.concat rNu h_rn)
      (rDelta.concat (rMask.concat rAnc h_ma) (disjoint_concat_right h_ma h_dm h_da))
      (bitPermUnitary (if fwd then triStepPerm nS b j hj hle_nS
        else (triStepPerm nS b j hj hle_nS).symm))
      (if fwd then
        triStepDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
          h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma
       else
        triStepInvDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
          h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) := by
  let lo := triLowZero j
  let nEff := nS - lo
  let flag := rNu ⟨j, hj⟩
  let rRemHi := sliceReg rRem lo nEff (by omega)
  let rBase := rRem.concat rNu h_rn
  let rBaseD := rBase.concat rDelta (disjoint_concat_left h_rn h_rd h_nd)
  let rScrMA := rMask.concat rAnc h_ma
  let rScr := rDelta.concat rScrMA (disjoint_concat_right h_ma h_dm h_da)
  have h_bd : rBase.DisjointWires rDelta := disjoint_concat_left h_rn h_rd h_nd
  have h_bm : rBase.DisjointWires rMask := disjoint_concat_left h_rn h_rm h_nm
  have h_ba : rBase.DisjointWires rAnc := disjoint_concat_left h_rn h_ra h_na
  have h_bd_ma : rBaseD.DisjointWires rScrMA :=
    disjoint_concat_left h_bd (disjoint_concat_right h_ma h_bm h_ba)
      (disjoint_concat_right h_ma h_dm h_da)
  have h_b_scr : rBase.DisjointWires rScr :=
    disjoint_concat_right _ h_bd (disjoint_concat_right h_ma h_bm h_ba)
  -- 1. `loadTriStepC`
  let rEmbLoad : QRegister (b + nEff) ((nS + b) + nEff) :=
    { wires := ⟨fun idx ↦
        if h : idx.val < b then Fin.castAdd nEff (Fin.natAdd nS ⟨idx.val, h⟩)
        else Fin.natAdd (nS + b) ⟨idx.val - b, by have := idx.isLt; omega⟩,
        fun x y hxy ↦ by
          by_cases hx : x.val < b <;> by_cases hy : y.val < b
          · simp only [dif_pos hx, dif_pos hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact Fin.ext (by omega)
          · simp only [dif_pos hx, dif_neg hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx, dif_pos hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx, dif_neg hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
  have hEmbLoad_lt : ∀ (x : Fin (b + nEff)) (hx : x.val < b),
      rEmbLoad x = Fin.castAdd nEff (Fin.natAdd nS ⟨x.val, hx⟩) := fun x hx ↦ by
    change (if h : x.val < b then _ else _) = _; rw [dif_pos hx]
  have hEmbLoad_ge : ∀ (x : Fin (b + nEff)) (hx : ¬x.val < b),
      rEmbLoad x = Fin.natAdd (nS + b) ⟨x.val - b, by have := x.isLt; omega⟩ := fun x hx ↦ by
    change (if h : x.val < b then _ else _) = _; rw [dif_neg hx]
  have hcompLoad : ∀ idx, (rNu.concat rDelta h_nd) idx = rBaseD (rEmbLoad idx) := by
    intro idx; by_cases h : idx.val < b
    · have hi : idx = Fin.castAdd nEff ⟨idx.val, h⟩ := Fin.ext rfl
      conv_rhs => rw [hEmbLoad_lt idx h]
      conv_lhs => rw [hi]
      rw [QRegister.concat_apply_left, QRegister.concat_apply_left, QRegister.concat_apply_right]
    · have hi : idx = Fin.natAdd b ⟨idx.val - b, by have := idx.isLt; omega⟩ :=
        Fin.ext (by simp [Fin.val_natAdd]; omega)
      conv_rhs => rw [hEmbLoad_ge idx h]
      conv_lhs => rw [hi]
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
  let πLoad := triStepLoadPerm nS b lo j
  have hload_U : rEmbLoad.embedUnitary (bitPermUnitary (loadTriStepPerm nS b j)) =
      bitPermUnitary πLoad := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [embedUnitary_bitPermUnitary_mulVec_ket rEmbLoad (loadTriStepPerm nS b j) γ]
    have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole ((nS + b) + nEff)) πLoad γ
    rw [QRegister.whole_embedUnitary] at hR; rw [hR]
    congr 1; funext idx
    rw [show writeReg γ (QRegister.whole ((nS + b) + nEff)) _ idx = _ from writeReg_apply_reg γ _ _ idx]
    by_cases h1 : idx.val < nS + b
    · by_cases h0 : idx.val < nS
      · have hnot : idx ∉ Set.range rEmbLoad.wires := by
          rintro ⟨x, hx⟩
          by_cases hxb : x.val < b
          · rw [hEmbLoad_lt x hxb] at hx
            have hv := congrArg Fin.val hx; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · rw [hEmbLoad_ge x hxb] at hx
            have hv := congrArg Fin.val hx; simp [Fin.val_natAdd] at hv; omega
        rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
        have hi : idx = Fin.castAdd nEff ⟨idx.val, h1⟩ := Fin.ext rfl
        rw [hi]; dsimp only [πLoad, triStepLoadPerm, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
        exact congrArg γ hi.symm
      · let k : Fin b := ⟨idx.val - nS, by omega⟩
        have hx : idx = rEmbLoad (Fin.castAdd nEff k) := by
          rw [hEmbLoad_lt (Fin.castAdd nEff k) k.isLt]
          exact Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, k]; omega)
        conv_lhs => rw [hx]
        rw [writeReg_apply_reg]
        have hi : idx = Fin.castAdd nEff (Fin.natAdd nS k) :=
          Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, k]; omega)
        conv_rhs => rw [hi]
        dsimp only [loadTriStepPerm, πLoad, triStepLoadPerm, Equiv.coe_fn_mk]
        rw [Fin.addCases_left, Fin.addCases_left]
        exact congrArg γ (hEmbLoad_lt (Fin.castAdd nEff k) k.isLt)
    · let i : Fin nEff := ⟨idx.val - (nS + b), by have := idx.isLt; omega⟩
      have hx : idx = rEmbLoad (Fin.natAdd b i) := by
        rw [hEmbLoad_ge (Fin.natAdd b i) (by simp [Fin.val_natAdd])]
        exact Fin.ext (by simp [Fin.val_natAdd, i]; omega)
      conv_lhs => rw [hx]
      rw [writeReg_apply_reg]
      have hi : idx = Fin.natAdd (nS + b) i := Fin.ext (by simp [Fin.val_natAdd, i]; omega)
      conv_rhs => rw [hi]
      dsimp only [loadTriStepPerm, πLoad, triStepLoadPerm, Equiv.coe_fn_mk]
      rw [Fin.addCases_right, Fin.addCases_right]
      have he_r : ∀ k : Fin b, rEmbLoad.wires (Fin.castAdd (nS - triLowZero j) k) =
          Fin.castAdd nEff (Fin.natAdd nS k) :=
        fun k ↦ hEmbLoad_lt (Fin.castAdd (nS - triLowZero j) k) k.isLt
      have he_d : rEmbLoad.wires (Fin.natAdd b i) = Fin.natAdd (nS + b) i :=
        (hEmbLoad_ge (Fin.natAdd b i) (by simp [Fin.val_natAdd])).trans
          (congrArg (Fin.natAdd (nS + b)) (Fin.ext (by simp [Fin.val_natAdd])))
      have hwhole : ∀ x : Fin ((nS + b) + nEff), (QRegister.whole ((nS + b) + nEff)).wires x = x :=
        fun _ ↦ rfl
      simp only [he_r, he_d, hwhole]
      dsimp only [lo]
  have hload_cs : CleanSim rBaseD rScrMA (bitPermUnitary πLoad)
      (.circuit (Var := Var) (loadTriStepC j rNu rDelta h_nd)) := by
    have hload := CleanSim.ofSubTarget rEmbLoad hcompLoad
      (loadTriStepC_cleanSim (Var := Var) j rNu rDelta rScrMA h_nd
        (disjoint_concat_right h_ma h_nm h_na) (disjoint_concat_right h_ma h_dm h_da))
    intro Θ hΘ; have h := hload Θ hΘ; rwa [hload_U] at h
  -- Disjointness lemmas for `cmpLt`, `X`, and `gidneyAdd`/`gidneySub`
  have h_d_rhi : rDelta.DisjointWires rRemHi := by
    rw [QRegister.disjoint_iff]; intro i a; exact (h_rd.ne ⟨lo + a.val, by omega⟩ i).symm
  have h_rhi_anc : rRemHi.DisjointWires rAnc := by
    rw [QRegister.disjoint_iff]; intro a i; exact h_ra.ne ⟨lo + a.val, by omega⟩ i
  have h_rhi_f : rRemHi.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro a i; rw [QRegister.singleton_apply]
    exact h_rn.ne ⟨lo + a.val, by omega⟩ ⟨j, hj⟩
  have h_d_f : rDelta.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro i a; rw [QRegister.singleton_apply]
    exact (h_nd.ne ⟨j, hj⟩ i).symm
  have h_anc_f : rAnc.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro i a; rw [QRegister.singleton_apply]
    exact (h_na.ne ⟨j, hj⟩ i).symm
  have h_f_d : (QRegister.singleton flag).DisjointWires rDelta := h_d_f.symm
  have h_f_m : (QRegister.singleton flag).DisjointWires rMask := by
    rw [QRegister.disjoint_iff]; intro i a; rw [QRegister.singleton_apply]
    exact h_nm.ne ⟨j, hj⟩ a
  have h_m_rhi : rMask.DisjointWires rRemHi := by
    rw [QRegister.disjoint_iff]; intro i a; exact (h_rm.ne ⟨lo + a.val, by omega⟩ i).symm
  -- 2. `cmpLt`
  let iFlag : Fin ((nS + b) + nEff) := Fin.castAdd nEff (Fin.natAdd nS ⟨j, hj⟩)
  let rCmp := rRemHi.concat (rDelta.concat (QRegister.singleton flag) h_d_f)
    (disjoint_concat_right h_d_f h_d_rhi.symm h_rhi_f)
  let rEmbCmp : QRegister (nEff + (nEff + 1)) ((nS + b) + nEff) :=
    { wires := ⟨fun idx ↦
        if h0 : idx.val < nEff then Fin.castAdd nEff (Fin.castAdd b ⟨lo + idx.val, by omega⟩)
        else if h1' : idx.val < nEff + nEff then Fin.natAdd (nS + b) ⟨idx.val - nEff, by omega⟩
        else iFlag,
        fun x y hxy ↦ by
          by_cases hx0 : x.val < nEff <;> by_cases hy0 : y.val < nEff
          · simp only [dif_pos hx0, dif_pos hy0] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext (by omega)
          · by_cases hy1 : y.val < nEff + nEff
            · simp only [dif_pos hx0, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_pos hx0, dif_neg hy0, dif_neg hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · by_cases hx1 : x.val < nEff + nEff
            · simp only [dif_neg hx0, dif_pos hx1, dif_pos hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hx1, dif_pos hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · by_cases hx1 : x.val < nEff + nEff <;> by_cases hy1 : y.val < nEff + nEff
            · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
            · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · have := x.isLt; have := y.isLt; exact Fin.ext (by omega)⟩ }
  have hcompCmp : ∀ idx, rCmp idx = rBaseD (rEmbCmp idx) := by
    intro idx
    by_cases h0 : idx.val < nEff
    · change _ = rBaseD (if h : idx.val < nEff then _ else _); rw [dif_pos h0]
      have hi : idx = Fin.castAdd (nEff + 1) ⟨idx.val, h0⟩ := Fin.ext rfl
      calc rCmp idx = rCmp (Fin.castAdd (nEff + 1) ⟨idx.val, h0⟩) := congrArg rCmp.wires hi
        _ = rRemHi ⟨idx.val, h0⟩ := QRegister.concat_apply_left ..
        _ = rRem ⟨lo + idx.val, by omega⟩ := rfl
        _ = rBaseD (Fin.castAdd nEff (Fin.castAdd b ⟨lo + idx.val, by omega⟩)) := by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
    · by_cases h1' : idx.val < nEff + nEff
      · change _ = rBaseD (if h : idx.val < nEff then _ else if h' : idx.val < nEff + nEff then _ else _)
        rw [dif_neg h0, dif_pos h1']
        have hi : idx = Fin.natAdd nEff (Fin.castAdd 1 ⟨idx.val - nEff, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
        calc rCmp idx = rCmp (Fin.natAdd nEff (Fin.castAdd 1 ⟨idx.val - nEff, by omega⟩)) := congrArg rCmp.wires hi
          _ = rDelta ⟨idx.val - nEff, by omega⟩ := by rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
          _ = rBaseD (Fin.natAdd (nS + b) ⟨idx.val - nEff, by omega⟩) := (QRegister.concat_apply_right ..).symm
      · change _ = rBaseD (if h : idx.val < nEff then _ else if h' : idx.val < nEff + nEff then _ else _)
        rw [dif_neg h0, dif_neg h1']
        have hi : idx = Fin.natAdd nEff (Fin.natAdd nEff ⟨0, by omega⟩) :=
          Fin.ext (by have := idx.isLt; simp [Fin.val_natAdd]; omega)
        calc rCmp idx = rCmp (Fin.natAdd nEff (Fin.natAdd nEff ⟨0, by omega⟩)) := congrArg rCmp.wires hi
          _ = flag := by rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
          _ = rBaseD iFlag := by rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
  let πCmp := triStepCmpPerm nS b lo j hj hle_nS
  have hcmp_U : rEmbCmp.embedUnitary (cmpLtUnitary nEff) = bitPermUnitary πCmp := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [cmpLtUnitary, embedUnitary_bitPermUnitary_mulVec_ket rEmbCmp]
    have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole ((nS + b) + nEff)) πCmp γ
    rw [QRegister.whole_embedUnitary] at hR; rw [hR]
    congr 1; funext idx
    rw [show writeReg γ (QRegister.whole ((nS + b) + nEff)) _ idx = _ from writeReg_apply_reg γ _ _ idx]
    have hf_emb : rEmbCmp (Fin.natAdd nEff (Fin.natAdd nEff 0)) = iFlag := by
      show (if h0 : (Fin.natAdd nEff (Fin.natAdd nEff (0 : Fin 1))).val < nEff then _
        else if h1' : (Fin.natAdd nEff (Fin.natAdd nEff (0 : Fin 1))).val < nEff + nEff then _
        else iFlag) = iFlag
      rw [dif_neg (by simp [Fin.val_natAdd]), dif_neg (by simp [Fin.val_natAdd])]
    have ha_emb : ∀ i : Fin nEff, rEmbCmp (Fin.castAdd (nEff + 1) i) =
        Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩) := fun i ↦ by
      show (if h0 : (Fin.castAdd (nEff + 1) i).val < nEff then _ else _) = _
      rw [dif_pos (by simp [Fin.val_castAdd])]; rfl
    have hb_emb : ∀ i : Fin nEff, rEmbCmp (Fin.natAdd nEff (Fin.castAdd 1 i)) =
        Fin.natAdd (nS + b) i := fun i ↦ by
      show (if h0 : (Fin.natAdd nEff (Fin.castAdd 1 i)).val < nEff then _
        else if h1' : (Fin.natAdd nEff (Fin.castAdd 1 i)).val < nEff + nEff then _
        else iFlag) = _
      rw [dif_neg (by simp [Fin.val_natAdd]), dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd])]
      exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
    by_cases hfl : idx = iFlag
    · subst hfl; rw [← hf_emb, writeReg_apply_reg]
      simp only [cmpLtFun, Equiv.coe_fn_mk, πCmp, triStepCmpPerm, Function.update_self,
        ha_emb, hb_emb, hf_emb]
      have hbits_r : bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) =
          bitsVal (fun i : Fin nEff ↦ γ ⟨lo + i.val, by omega⟩) :=
        congrArg bitsVal (funext fun i ↦ congrArg γ (Fin.ext (by simp [Fin.val_castAdd])))
      rw [hbits_r]
      have hfi : Fin.castAdd (nS - lo) (Fin.natAdd nS ⟨j, hj⟩) = iFlag := rfl
      simp only [QRegister.whole_apply, hfi, Function.update_self, hbits_r]
      congr 1
    · dsimp only [πCmp, triStepCmpPerm, Equiv.coe_fn_mk]; rw [Function.update_of_ne hfl]
      by_cases hmem : idx ∈ Set.range rEmbCmp.wires
      · rcases hmem with ⟨x, hx⟩; rw [← hx, writeReg_apply_reg]
        have hne_last : x ≠ Fin.natAdd nEff (Fin.natAdd nEff 0) := fun h ↦ hfl (hx.symm.trans (by rw [h, hf_emb]))
        change (if h : x = Fin.natAdd nEff (Fin.natAdd nEff 0) then _ else _) = _
        rw [dif_neg hne_last]; rfl
      · exact writeReg_apply_of_not_mem _ _ _ _ hmem
  have hcmp_cs : CleanSim rBaseD rScrMA (bitPermUnitary πCmp)
      (cmpLt v nEff rRemHi rDelta rAnc flag h_d_rhi.symm h_rhi_anc h_rhi_f h_da h_d_f h_anc_f) := by
    have hcmp_raw := cmpLt_cleanSim (Var := Var) v nEff rRemHi rDelta rAnc flag
      h_d_rhi.symm h_rhi_anc h_rhi_f h_da h_d_f h_anc_f
    have hcmp_lift_sub : CleanSim rCmp rScrMA (cmpLtUnitary nEff)
        (cmpLt v nEff rRemHi rDelta rAnc flag h_d_rhi.symm h_rhi_anc h_rhi_f h_da h_d_f h_anc_f) :=
      CleanSim.ofSubScratch (rTarget := rCmp) (rSmall := rAnc) (rPool := rScrMA)
        (disjoint_concat_left (disjoint_concat_right h_d_f h_d_rhi.symm h_rhi_f)
          (disjoint_concat_right h_ma h_m_rhi.symm h_rhi_anc)
          (disjoint_concat_left h_d_f
            (disjoint_concat_right h_ma h_dm h_da)
            (disjoint_concat_right h_ma h_f_m h_anc_f.symm)))
        (fun i ↦ ⟨Fin.natAdd nEff i, (QRegister.concat_apply_right rMask rAnc h_ma i).symm⟩) hcmp_raw
    have hcmp_lift := CleanSim.ofSubTarget rEmbCmp hcompCmp hcmp_lift_sub
    intro Θ hΘ; have h := hcmp_lift Θ hΘ; rwa [hcmp_U] at h
  -- 3. `Circuit.X flag`
  let πX := triStepXPerm nS b lo j hj
  have hX_cs : CleanSim rBaseD rScrMA (bitPermUnitary πX) (.circuit (Var := Var) (Circuit.X flag)) := by
    have hf_eq : rBaseD iFlag = flag := by
      dsimp only [rBaseD, rBase, iFlag, flag]
      rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
    refine CleanSim.ofCircuit_eq rBaseD rScrMA h_bd_ma (Circuit.X flag) (bitPermUnitary πX) ?_
    apply matrix_ext_ket; intro β
    rw [ket_X, embedUnitary_bitPermUnitary_mulVec_ket]
    congr 1; funext q
    by_cases hq : q = rBaseD iFlag
    · subst hq; rw [writeReg_apply_reg]
      have hupd : πX (fun i ↦ β (rBaseD i)) iFlag = β (rBaseD iFlag) + 1 := by
        dsimp only [πX, triStepXPerm, Equiv.coe_fn_mk]
        exact Function.update_self ..
      rw [hupd, hf_eq, Function.update_self]
    · have hqf : q ≠ flag := by rwa [← hf_eq]
      rw [Function.update_of_ne hqf]
      by_cases hqb : q ∈ Set.range rBaseD.wires
      · rcases hqb with ⟨idx, rfl⟩
        rw [writeReg_apply_reg]
        have hne : idx ≠ iFlag := fun h ↦ hq (congrArg rBaseD.wires h)
        have hupd : πX (fun i ↦ β (rBaseD i)) idx = β (rBaseD idx) := by
          dsimp only [πX, triStepXPerm, Equiv.coe_fn_mk]
          exact Function.update_of_ne hne ..
        exact hupd.symm
      · exact (writeReg_apply_of_not_mem _ _ _ _ hqb).symm
  -- 4. Split on `nEff = m + 1` and assemble via `andMask_perm` + `dropAnc_bitPerm`!
  match hn : nEff with
  | 0 => exact absurd hle_nS (by omega)
  | m + 1 =>
    let rMask' : QRegister (m + 1) n :=
      { wires := ⟨fun i ↦ rMask ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rMask.wires.injective h); exact this)⟩ }
    let rRemHi' : QRegister (m + 1) n :=
      { wires := ⟨fun i ↦ rRemHi ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rRemHi.wires.injective h); exact this)⟩ }
    let rSubAnc' : QRegister m n :=
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective h); exact this)⟩ }
    have h1 : rMask'.DisjointWires rRemHi' := by
      rw [QRegister.disjoint_iff]; intro i a; exact h_m_rhi.ne ⟨i.val, by omega⟩ ⟨a.val, by omega⟩
    have h2 : rMask'.DisjointWires rSubAnc' := by
      rw [QRegister.disjoint_iff]; intro i a; exact h_ma.ne ⟨i.val, by omega⟩ ⟨a.val, by omega⟩
    have h3 : rRemHi'.DisjointWires rSubAnc' := by
      rw [QRegister.disjoint_iff]; intro i a; exact h_rhi_anc.ne ⟨i.val, by omega⟩ ⟨a.val, by omega⟩
    let iIn : Fin nEff → Fin ((nS + b) + nEff) := fun i ↦ Fin.natAdd (nS + b) i
    have hin : ∀ i : Fin nEff, rBaseD (iIn i) = rDelta i := fun i ↦ by
      simp [rBaseD, iIn, QRegister.concat_apply_right]
    have hctrl_d : rBaseD iFlag = flag := by
      dsimp only [rBaseD, rBase, iFlag, flag]
      rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
    have h_bd_m : rBaseD.DisjointWires rMask := disjoint_concat_left h_bd h_bm h_dm
    have h_bd_a : rBaseD.DisjointWires rAnc := disjoint_concat_left h_bd h_ba h_da
    let rEmbSub : QRegister ((m + 1) + (m + 1)) (((nS + b) + nEff) + nEff) :=
      { wires := ⟨fun idx ↦
          if h : idx.val < m + 1 then Fin.natAdd ((nS + b) + nEff) ⟨idx.val, by omega⟩
          else Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + (idx.val - (m + 1)), by
            have := idx.isLt; omega⟩)),
          fun x y hxy ↦ by
            have hx := x.isLt; have hy := y.isLt
            by_cases hx0 : x.val < m + 1 <;> by_cases hy0 : y.val < m + 1
            · simp only [dif_pos hx0, dif_pos hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
            · simp only [dif_pos hx0, dif_neg hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_pos hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hcompSub : ∀ idx, (rMask'.concat rRemHi' h1) idx = (rBaseD.concat rMask h_bd_m) (rEmbSub idx) := by
      intro idx; by_cases h : idx.val < m + 1
      · change _ = (rBaseD.concat rMask h_bd_m) (if h' : idx.val < m + 1 then _ else _); rw [dif_pos h]
        have hi : idx = Fin.castAdd (m + 1) ⟨idx.val, h⟩ := Fin.ext rfl
        calc (rMask'.concat rRemHi' h1) idx
            = (rMask'.concat rRemHi' h1) (Fin.castAdd (m + 1) ⟨idx.val, h⟩) := congrArg _ hi
          _ = rMask ⟨idx.val, by omega⟩ := QRegister.concat_apply_left ..
          _ = (rBaseD.concat rMask h_bd_m) (Fin.natAdd ((nS + b) + nEff) ⟨idx.val, by omega⟩) :=
              (QRegister.concat_apply_right ..).symm
      · change _ = (rBaseD.concat rMask h_bd_m) (if h' : idx.val < m + 1 then _ else _); rw [dif_neg h]
        have hi : idx = Fin.natAdd (m + 1) ⟨idx.val - (m + 1), by have := idx.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        calc (rMask'.concat rRemHi' h1) idx
            = (rMask'.concat rRemHi' h1) (Fin.natAdd (m + 1) ⟨idx.val - (m + 1), by have := idx.isLt; omega⟩) := congrArg _ hi
          _ = rRem ⟨lo + (idx.val - (m + 1)), by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
          _ = (rBaseD.concat rMask h_bd_m) (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + (idx.val - (m + 1)), by have := idx.isLt; omega⟩))) := by
              rw [QRegister.concat_apply_left, QRegister.concat_apply_left, QRegister.concat_apply_left]
    let addSubDir := !fwd
    let πSubRaw := triStepAddSubPerm nS b lo hle_nS addSubDir
    have hsub_U := triStep_addSub_U_eq (nS := nS) (b := b) (lo := lo) (m := m) hle_nS hn addSubDir rEmbSub
      (fun i ↦ by
        show (if h : (Fin.castAdd (m + 1) i).val < m + 1 then _ else _) = _
        have hlt : (Fin.castAdd (m + 1) i).val < m + 1 := i.isLt
        rw [dif_pos hlt]
        exact congrArg (Fin.natAdd ((nS + b) + (nS - lo))) (Fin.ext (by dsimp only [Fin.val_castAdd])))
      (fun i ↦ by
        show (if h : (Fin.natAdd (m + 1) i).val < m + 1 then _ else _) = _
        have hge : ¬((Fin.natAdd (m + 1) i).val < m + 1) := by dsimp only [Fin.val_natAdd]; omega
        rw [dif_neg hge]
        exact congrArg (Fin.castAdd (nS - lo)) (congrArg (Fin.castAdd (nS - lo))
          (congrArg (Fin.castAdd b) (Fin.ext (by dsimp only [Fin.val_natAdd]; omega)))))
    let body := if addSubDir then gidneyAdd v m rMask' rRemHi' rSubAnc' h1 h2 h3
                else gidneySub v m rMask' rRemHi' rSubAnc' h1 h2 h3
    have hbody_raw : CleanSim (rMask'.concat rRemHi' h1) rSubAnc'
        (if addSubDir then addUnitary (m + 1) else subUnitary (m + 1)) body := by
      cases fwd
      · simpa [addSubDir, body] using gidneyAdd_cleanSim (Var := Var) v m rMask' rRemHi' rSubAnc' h1 h2 h3
      · simpa [addSubDir, body] using gidneySub_cleanSim (Var := Var) v m rMask' rRemHi' rSubAnc' h1 h2 h3
    have hbody_lift := CleanSim.ofSubTarget rEmbSub hcompSub
      (CleanSim.ofSubScratch (rTarget := rMask'.concat rRemHi' h1) (rSmall := rSubAnc') (rPool := rAnc)
        (disjoint_concat_left h1
          (by rw [QRegister.disjoint_iff]; intro a i; exact h_ma.ne ⟨a.val, by omega⟩ i)
          (by rw [QRegister.disjoint_iff]; intro a i; exact h_ra.ne ⟨lo + a.val, by omega⟩ i))
        (fun i ↦ ⟨⟨i.val, by omega⟩, rfl⟩) hbody_raw)
    have hbody_cs : CleanSim (rBaseD.concat rMask h_bd_m) rAnc (bitPermUnitary πSubRaw) body := by
      intro Θ hΘ; have h := hbody_lift Θ hΘ; rwa [hsub_U] at h
    have hπ_ctrl : ∀ γ, πSubRaw γ (Fin.castAdd nEff iFlag) = γ (Fin.castAdd nEff iFlag) := by
      intro γ; change triStepAddSubFn nS b lo hle_nS addSubDir γ _ = _
      unfold triStepAddSubFn; rw [dif_neg (by simp [iFlag, Fin.val_castAdd, Fin.val_natAdd])]
    have hπ_in : ∀ γ (i : Fin nEff), πSubRaw γ (Fin.castAdd nEff (iIn i)) = γ (Fin.castAdd nEff (iIn i)) := by
      intro γ i; change triStepAddSubFn nS b lo hle_nS addSubDir γ _ = _
      unfold triStepAddSubFn; rw [dif_neg (by simp [iIn, Fin.val_castAdd, Fin.val_natAdd]; omega)]
    have hπ_mask : ∀ γ (i : Fin nEff), πSubRaw γ (Fin.natAdd (nS + b + nEff) i) = γ (Fin.natAdd (nS + b + nEff) i) := by
      intro γ i; change triStepAddSubFn nS b lo hle_nS addSubDir γ _ = _
      unfold triStepAddSubFn; rw [dif_neg (by simp [Fin.val_natAdd]; omega)]
    let πMaskEff := andMaskPerm iFlag iIn πSubRaw hπ_ctrl hπ_in hπ_mask
    have hmask_cs := CleanSim.andMask_perm v flag rBaseD iFlag hctrl_d nEff rDelta rMask rAnc
      iIn hin h_f_d h_f_m h_dm h_bd_m h_bd_a h_ma πSubRaw hπ_ctrl hπ_in hπ_mask hbody_cs
    -- Characterize `πMaskEff`
    have hmask_eff_eq : ∀ (γ : BitAssignment ((nS + b) + nEff)) (idx : Fin ((nS + b) + nEff)),
        πMaskEff γ idx =
        let fl := γ iFlag
        let remHi := bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))
        let dVal := bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd (nS + b) i))
        let newVal := if fl = 1 then
            (if addSubDir then (remHi + dVal) % 2 ^ nEff else (remHi + (2 ^ nEff - dVal)) % 2 ^ nEff)
          else remHi
        if h : lo ≤ idx.val ∧ idx.val < nS then
          basisBits nEff ⟨newVal, by
            dsimp only [newVal]; split_ifs
            · exact Nat.mod_lt _ (Nat.two_pow_pos nEff)
            · exact Nat.mod_lt _ (Nat.two_pow_pos nEff)
            · exact bitsVal_lt _⟩ ⟨idx.val - lo, by omega⟩
        else γ idx := by
      intro γ idx
      change triStepAddSubFn nS b lo hle_nS addSubDir (Fin.addCases γ (fun i ↦ γ iFlag * γ (iIn i))) (Fin.castAdd nEff idx) = _
      unfold triStepAddSubFn
      by_cases h : lo ≤ idx.val ∧ idx.val < nS
      · rw [dif_pos (show lo ≤ (Fin.castAdd nEff idx).val ∧ (Fin.castAdd nEff idx).val < nS from h),
          dif_pos h]
        have hrem_in : bitsVal (fun i : Fin nEff ↦
            Fin.addCases γ (fun i ↦ γ iFlag * γ (iIn i))
              (Fin.castAdd nEff (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)))) =
            bitsVal (fun i : Fin nEff ↦ γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) :=
          congrArg bitsVal (funext fun i ↦ Fin.addCases_left ..)
        have hmk_in : bitsVal (fun i : Fin nEff ↦
            Fin.addCases γ (fun i ↦ γ iFlag * γ (iIn i)) (Fin.natAdd ((nS + b) + nEff) i)) =
            if γ iFlag = 1 then bitsVal (fun i : Fin nEff ↦ γ (Fin.natAdd (nS + b) i)) else 0 := by
          by_cases hf : γ iFlag = 1
          · rw [if_pos hf]; exact congrArg bitsVal (funext fun i ↦ by rw [Fin.addCases_right, hf, one_mul])
          · rw [if_neg hf]
            have hf0 : γ iFlag = 0 := (bit_cases (γ iFlag)).resolve_right hf
            have hz : (fun i : Fin nEff ↦ Fin.addCases γ (fun i ↦ γ iFlag * γ (iIn i)) (Fin.natAdd ((nS + b) + nEff) i)) =
                basisBits nEff ⟨0, Nat.two_pow_pos nEff⟩ := funext fun i ↦ by
              rw [Fin.addCases_right, hf0, zero_mul]
              apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
            rw [hz]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits nEff) _)
        congr 1; apply Fin.ext; dsimp only [Fin.val_castAdd]
        dsimp only [nEff] at hrem_in hmk_in ⊢
        simp only [hrem_in, hmk_in]
        by_cases hf : γ iFlag = 1
        · simp [hf]
        · have hr_lt : bitsVal (fun i : Fin (nS - lo) ↦ γ (Fin.castAdd (nS - lo) (Fin.castAdd b ⟨lo + i.val, by omega⟩))) < 2 ^ (nS - lo) := bitsVal_lt _
          cases addSubDir <;>
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
              Nat.mod_eq_of_lt hr_lt, Nat.add_mod_right]
      · rw [dif_neg (show ¬(lo ≤ (Fin.castAdd nEff idx).val ∧ (Fin.castAdd nEff idx).val < nS) from h),
          dif_neg h]
        exact Fin.addCases_left ..
    -- Helper: `πLoad` restores `rDelta` and sets `rDelta = d` after first load
    have hload_base : ∀ γ (i : Fin (nS + b)), πLoad γ (Fin.castAdd nEff i) = γ (Fin.castAdd nEff i) := fun γ i ↦ by
      dsimp only [πLoad, triStepLoadPerm, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
    have hload_d : ∀ γ,
        bitsVal (fun i : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) i)) =
        if ∀ i : Fin nEff, γ (Fin.natAdd (nS + b) i) = 0 then
          triDeltaHi nS b j (fun k ↦ γ (Fin.castAdd nEff (Fin.natAdd nS k)))
        else bitsVal (fun i : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) i)) := by
      intro γ; split_ifs with hz
      · exact congrArg bitsVal (funext fun i ↦ by
          dsimp only [πLoad, triStepLoadPerm, Equiv.coe_fn_mk]; rw [Fin.addCases_right, hz i, zero_add])
      · rfl
    have hload_cancel : ∀ (γ₁ γ₂ : BitAssignment ((nS + b) + nEff)),
        (∀ k : Fin b, γ₂ (Fin.castAdd nEff (Fin.natAdd nS k)) = γ₁ (Fin.castAdd nEff (Fin.natAdd nS k)) ∨ k.val = j) →
        ∀ i : Fin nEff,
          πLoad γ₂ (Fin.natAdd (nS + b) i) =
          γ₂ (Fin.natAdd (nS + b) i) + (πLoad γ₁ (Fin.natAdd (nS + b) i) + γ₁ (Fin.natAdd (nS + b) i)) := by
      intro γ₁ γ₂ hnu i
      dsimp only [πLoad, triStepLoadPerm, Equiv.coe_fn_mk]
      rw [Fin.addCases_right, Fin.addCases_right]
      have hmask_eq :
          (if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = i.val then
            γ₂ (Fin.castAdd nEff (Fin.natAdd nS (Classical.choose h))) else 0) =
          (if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = i.val then
            γ₁ (Fin.castAdd nEff (Fin.natAdd nS (Classical.choose h))) else 0) := by
        split_ifs with h
        · have hgt := (Classical.choose_spec h).1
          rcases hnu (Classical.choose h) with heq | hjeq
          · exact heq
          · omega
        · rfl
      rw [hmask_eq]
      have hz2 : ∀ x y z : ZMod 2, x + z = x + (y + z + y) := by decide
      exact hz2 _ _ _
    -- Apply `dropAnc_bitPerm` on forward (`fwd = true`) or inverse (`fwd = false`) branch!
    have hanc_preserve : ∀ (πMid : Equiv.Perm (BitAssignment ((nS + b) + nEff))),
        (∀ δ (i : Fin nEff), πMid δ (Fin.natAdd (nS + b) i) = δ (Fin.natAdd (nS + b) i)) →
        (∀ δ (k : Fin b), k.val ≠ j → πMid δ (Fin.castAdd nEff (Fin.natAdd nS k)) = δ (Fin.castAdd nEff (Fin.natAdd nS k))) →
        ∀ γ (i : Fin nEff),
          (πLoad * (πMid * πLoad)) γ (Fin.natAdd (nS + b) i) = γ (Fin.natAdd (nS + b) i) := by
      intro πMid hmid_d hmid_nu γ i
      change πLoad (πMid (πLoad γ)) (Fin.natAdd (nS + b) i) = γ (Fin.natAdd (nS + b) i)
      rw [hload_cancel (πLoad γ) (πMid (πLoad γ)) (fun k ↦
        if hk : k.val = j then Or.inr hk else Or.inl (hmid_nu _ k hk)) i]
      rw [hmid_d, show πLoad (πLoad γ) (Fin.natAdd (nS + b) i) = γ (Fin.natAdd (nS + b) i) from
        congrFun (Equiv.symm_apply_apply πLoad γ) _]
      dsimp only [πLoad, triStepLoadPerm, Equiv.coe_fn_mk]
      rw [Fin.addCases_right]
      have hz2 : ∀ x y : ZMod 2, (x + y) + (x + (x + y)) = x := by decide
      exact hz2 _ _
    have hπMid_spec : ∀ γ (i : Fin nEff),
        (if fwd then πMaskEff * (πX * πCmp) else πCmp * (πX * πMaskEff)) γ (Fin.natAdd (nS + b) i) =
        γ (Fin.natAdd (nS + b) i) := by
      intro γ i; cases fwd
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply]
        dsimp only [πCmp, triStepCmpPerm, πX, triStepXPerm, Equiv.coe_fn_mk]
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega),
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega),
          hmask_eff_eq]
        dsimp only; rw [dif_neg (by simp [Fin.val_natAdd]; omega)]
      · simp only [↓reduceIte, Equiv.Perm.mul_apply]
        rw [hmask_eff_eq]; dsimp only; rw [dif_neg (by simp [Fin.val_natAdd]; omega)]
        dsimp only [πX, triStepXPerm, πCmp, triStepCmpPerm, Equiv.coe_fn_mk]
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega),
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega)]
    have hπMid_nu : ∀ γ (k : Fin b), k.val ≠ j →
        (if fwd then πMaskEff * (πX * πCmp) else πCmp * (πX * πMaskEff)) γ (Fin.castAdd nEff (Fin.natAdd nS k)) =
        γ (Fin.castAdd nEff (Fin.natAdd nS k)) := by
      intro γ k hk
      have hne_f : Fin.castAdd nEff (Fin.natAdd nS k) ≠ iFlag := by
        intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      cases fwd
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply]
        dsimp only [πCmp, triStepCmpPerm, πX, triStepXPerm, Equiv.coe_fn_mk]
        rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f, hmask_eff_eq]
        dsimp only; rw [dif_neg (by simp [Fin.val_castAdd, Fin.val_natAdd])]
      · simp only [↓reduceIte, Equiv.Perm.mul_apply]
        rw [hmask_eff_eq]; dsimp only; rw [dif_neg (by simp [Fin.val_castAdd, Fin.val_natAdd])]
        dsimp only [πX, triStepXPerm, πCmp, triStepCmpPerm, Equiv.coe_fn_mk]
        rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f]
    have hcmp_flag : ∀ δ, πCmp δ iFlag = δ iFlag +
        if bitsVal (fun i : Fin nEff ↦ δ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) <
           bitsVal (fun i : Fin nEff ↦ δ (Fin.natAdd (nS + b) i)) then 1 else 0 := fun δ ↦ by
      dsimp only [πCmp, triStepCmpPerm, Equiv.coe_fn_mk]; exact Function.update_self ..
    have hX_flag : ∀ δ, πX δ iFlag = δ iFlag + 1 := fun δ ↦ by
      dsimp only [πX, triStepXPerm, Equiv.coe_fn_mk]; exact Function.update_self ..
    have hcmp_rem : ∀ δ (i : Fin nEff),
        πCmp δ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)) =
        δ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)) := fun δ i ↦ by
      dsimp only [πCmp, triStepCmpPerm, Equiv.coe_fn_mk]
      exact Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega) ..
    have hX_rem : ∀ δ (i : Fin nEff),
        πX δ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)) =
        δ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩)) := fun δ i ↦ by
      dsimp only [πX, triStepXPerm, Equiv.coe_fn_mk]
      exact Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega) ..
    have hflip_one : ∀ (fl : ZMod 2) (c : Prop) [Decidable c],
        fl + (if c then (1 : ZMod 2) else 0) + 1 = fl + (if c then 0 else 1) := by
      intro fl c _; by_cases h : c <;> simp [h, add_assoc, CharTwo.add_self_eq_zero]
    have hflip_inv : ∀ (fl : ZMod 2) (c : Prop) [Decidable c],
        fl + 1 + (if c then (1 : ZMod 2) else 0) = fl + (if c then 0 else 1) := by
      intro fl c _; by_cases h : c <;> simp [h, add_assoc, CharTwo.add_self_eq_zero]
    cases fwd
    · -- Inverse: `triStepInvDyn`
      have hseq := CleanSim.seq h_bd_ma hload_cs
        (CleanSim.seq h_bd_ma hmask_cs
          (CleanSim.seq h_bd_ma hX_cs
            (CleanSim.seq h_bd_ma hcmp_cs hload_cs)))
      have hseq_eq : CleanSim rBaseD rScrMA
          (bitPermUnitary (πLoad * ((πCmp * (πX * πMaskEff)) * πLoad)))
          (triStepInvDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
            h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) := by
        intro Θ hΘ
        have h := hseq Θ hΘ
        have hU' : (bitPermUnitary πLoad * bitPermUnitary πCmp * bitPermUnitary πX *
            bitPermUnitary πMaskEff * bitPermUnitary πLoad) =
            bitPermUnitary (πLoad * ((πCmp * (πX * πMaskEff)) * πLoad)) := by
          simp only [bitPermUnitary_mul, mul_assoc]
        rw [hU'] at h
        have hwp : ∀ Ψ,
            wp (triStepInvDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
              h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).compile Ψ =
            wp (DynamicCircuit.seq (.circuit (loadTriStepC j rNu rDelta h_nd))
              (.seq (.seq (andMaskCompute v flag rDelta rMask h_f_d h_f_m h_dm)
                (.seq body (andMaskUncompute v flag rDelta rMask h_f_d h_f_m h_dm)))
                (.seq (.circuit (Circuit.X flag))
                  (.seq (cmpLt v nEff rRemHi rDelta rAnc flag h_d_rhi.symm h_rhi_anc h_rhi_f h_da h_d_f h_anc_f)
                    (.circuit (loadTriStepC j rNu rDelta h_nd)))))).compile Ψ := fun Ψ ↦ by
          unfold triStepInvDyn; dsimp only; split
          · omega
          · rename_i m' hn'; have : m' = m := by omega
            subst this; simp only [addSubDir, Bool.not_false, ↓reduceIte, body,
              DynamicCircuit.compile_seq, wp_qSeq]
            rfl
        rw [hwp]; exact h
      refine dropAnc_bitPerm rBase rDelta rScrMA h_bd (disjoint_concat_right h_ma h_bm h_ba)
        (disjoint_concat_right h_ma h_dm h_da) _ _ _ hseq_eq ?_ ?_
      · intro γ; simp_rw [show ∀ i : Fin nEff, (πLoad * ((πCmp * (πX * πMaskEff)) * πLoad)) γ (Fin.natAdd (nS + b) i) =
            γ (Fin.natAdd (nS + b) i) from fun i ↦
          hanc_preserve (πCmp * (πX * πMaskEff)) (fun δ ↦ hπMid_spec δ) (fun δ k hk ↦ hπMid_nu δ k hk) γ i]
      · intro γ hδ0 idx
        change πLoad (πCmp (πX (πMaskEff (πLoad γ)))) (Fin.castAdd nEff idx) =
          (triStepPerm nS b j hj hle_nS).symm (fun x ↦ γ (Fin.castAdd nEff x)) idx
        rw [hload_base]
        set γ0 : BitAssignment (nS + b) := fun x ↦ γ (Fin.castAdd nEff x)
        set remHi := bitsVal (fun i : Fin nS ↦ γ0 (Fin.castAdd b i)) / 2 ^ lo
        set d := triDeltaHi nS b j (fun i : Fin b ↦ γ0 (Fin.natAdd nS i))
        set fl := γ0 (Fin.natAdd nS ⟨j, hj⟩)
        set oldRemHi := if fl = 1 then (remHi + d) % 2 ^ nEff else remHi
        set oldFlag := fl + if oldRemHi < d then 0 else 1
        have hrem_eq : bitsVal (fun i : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) = remHi := by
          rw [show remHi = _ from bitsVal_div_pow_eq_slice (by omega) _]
          exact congrArg bitsVal (funext fun i ↦ hload_base γ _)
        have hd_eq : bitsVal (fun i : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) i)) = d := by
          rw [hload_d, if_pos hδ0]
        have hfl_eq : πLoad γ iFlag = fl := hload_base γ _
        have hrem_after : bitsVal (fun i : Fin nEff ↦
            πMaskEff (πLoad γ) (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) = oldRemHi := by
          have hb : (fun i : Fin nEff ↦
              πMaskEff (πLoad γ) (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) =
              basisBits nEff ⟨oldRemHi, by dsimp only [oldRemHi]; split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact div_pow_lt_pow_sub' _ nS lo (bitsVal_lt _)]⟩ := by
            funext i; rw [hmask_eff_eq]; dsimp only [addSubDir, Bool.not_false, ↓reduceIte]
            rw [dif_pos (by simp [Fin.val_castAdd]; have := i.isLt; omega)]
            have harg_i : (⟨if πLoad γ iFlag = 1 then
                  (if addSubDir = true then
                    (bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + j.val, by omega⟩))) +
                     bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) j))) % 2 ^ nEff
                  else (bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + j.val, by omega⟩))) +
                    (2 ^ nEff - bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) j)))) % 2 ^ nEff)
                else bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + j.val, by omega⟩))), by
                  split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact bitsVal_lt _]⟩ : Fin (2 ^ nEff)) =
                ⟨oldRemHi, by dsimp only [oldRemHi]; split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact div_pow_lt_pow_sub' _ nS lo (bitsVal_lt _)]⟩ :=
              Fin.ext (by simp only [hfl_eq, hrem_eq, hd_eq, oldRemHi, addSubDir, Bool.not_false, ↓reduceIte])
            exact congrArg₂ (basisBits nEff) harg_i (Fin.ext (by dsimp only [Fin.val_castAdd, lo]; omega))
          rw [hb]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits nEff) _)
        have hfl_after : πMaskEff (πLoad γ) iFlag = fl := by
          rw [hmask_eff_eq]; dsimp only; rw [dif_neg (by simp [iFlag, Fin.val_castAdd, Fin.val_natAdd])]; exact hfl_eq
        have hd_after : bitsVal (fun i : Fin nEff ↦ πMaskEff (πLoad γ) (Fin.natAdd (nS + b) i)) = d := by
          rw [← hd_eq]; exact congrArg bitsVal (funext fun i ↦ by
            rw [hmask_eff_eq]; dsimp only; rw [dif_neg (by simp [Fin.val_natAdd]; omega)])
        dsimp only [triStepPerm, Equiv.coe_fn_symm_mk, triPatch]
        by_cases h1 : idx.val < lo
        · rw [if_pos h1]
          have hne_f : Fin.castAdd nEff idx ≠ iFlag := by
            intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          dsimp only [πCmp, triStepCmpPerm, πX, triStepXPerm, Equiv.coe_fn_mk]
          rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f, hmask_eff_eq]
          dsimp only; rw [dif_neg (by simp [Fin.val_castAdd]; omega), hload_base]
        · by_cases h2 : idx.val < nS
          · rw [if_neg h1, dif_pos h2]
            have hne_f : Fin.castAdd nEff idx ≠ iFlag := by
              intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            dsimp only [πCmp, triStepCmpPerm, πX, triStepXPerm, Equiv.coe_fn_mk]
            rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f, hmask_eff_eq]
            dsimp only [addSubDir, Bool.not_false, ↓reduceIte]
            rw [dif_pos (by simp [Fin.val_castAdd]; omega)]
            have harg_i : (⟨if πLoad γ iFlag = 1 then
                  (if addSubDir = true then
                    (bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + j.val, by omega⟩))) +
                     bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) j))) % 2 ^ nEff
                  else (bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + j.val, by omega⟩))) +
                    (2 ^ nEff - bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) j)))) % 2 ^ nEff)
                else bitsVal (fun j : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + j.val, by omega⟩))), by
                  split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact bitsVal_lt _]⟩ : Fin (2 ^ nEff)) =
                ⟨oldRemHi, by dsimp only [oldRemHi]; split_ifs <;> [exact Nat.mod_lt _ (Nat.two_pow_pos nEff); exact div_pow_lt_pow_sub' _ nS lo (bitsVal_lt _)]⟩ :=
              Fin.ext (by simp only [hfl_eq, hrem_eq, hd_eq, oldRemHi, addSubDir, Bool.not_false, ↓reduceIte])
            exact congrArg₂ (basisBits nEff) harg_i (Fin.ext (by dsimp only [Fin.val_castAdd, lo]))
          · by_cases h3 : idx.val = nS + j
            · rw [if_neg h1, dif_neg h2, if_pos h3]
              have hidx_f : Fin.castAdd nEff idx = iFlag := Fin.ext (by simp [iFlag, Fin.val_castAdd, Fin.val_natAdd, h3])
              rw [hidx_f, hcmp_flag, hX_flag, hfl_after]
              have hremX : bitsVal (fun i : Fin nEff ↦
                  πX (πMaskEff (πLoad γ)) (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) = oldRemHi := by
                rw [← hrem_after]; exact congrArg bitsVal (funext fun i ↦ hX_rem ..)
              have hdX : bitsVal (fun i : Fin nEff ↦
                  πX (πMaskEff (πLoad γ)) (Fin.natAdd (nS + b) i)) = d := by
                rw [← hd_after]; exact congrArg bitsVal (funext fun i ↦ by
                  dsimp only [πX, triStepXPerm, Equiv.coe_fn_mk]
                  exact Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega) ..)
              rw [hremX, hdX]; exact hflip_inv fl (oldRemHi < d)
            · rw [if_neg h1, dif_neg h2, if_neg h3]
              have hne_f : Fin.castAdd nEff idx ≠ iFlag := by
                intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              dsimp only [πCmp, triStepCmpPerm, πX, triStepXPerm, Equiv.coe_fn_mk]
              rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f, hmask_eff_eq]
              dsimp only; rw [dif_neg (by simp [Fin.val_castAdd]; omega), hload_base]
    · -- Forward: `triStepDyn`
      have hseq := CleanSim.seq h_bd_ma hload_cs
        (CleanSim.seq h_bd_ma hcmp_cs
          (CleanSim.seq h_bd_ma hX_cs
            (CleanSim.seq h_bd_ma hmask_cs hload_cs)))
      have hseq_eq : CleanSim rBaseD rScrMA
          (bitPermUnitary (πLoad * ((πMaskEff * (πX * πCmp)) * πLoad)))
          (triStepDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
            h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) := by
        intro Θ hΘ
        have h := hseq Θ hΘ
        have hU : bitPermUnitary πLoad * bitPermUnitary πMaskEff * bitPermUnitary πX *
            bitPermUnitary πCmp * bitPermUnitary πLoad =
            bitPermUnitary (πLoad * ((πMaskEff * (πX * πCmp)) * πLoad)) := by
          simp only [bitPermUnitary_mul, mul_assoc]
        rw [hU] at h
        have hwp : ∀ Ψ,
            wp (triStepDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
              h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).compile Ψ =
            wp (DynamicCircuit.seq (.circuit (loadTriStepC j rNu rDelta h_nd))
              (.seq (cmpLt v nEff rRemHi rDelta rAnc flag h_d_rhi.symm h_rhi_anc h_rhi_f h_da h_d_f h_anc_f)
                (.seq (.circuit (Circuit.X flag))
                  (.seq (.seq (andMaskCompute v flag rDelta rMask h_f_d h_f_m h_dm)
                    (.seq body (andMaskUncompute v flag rDelta rMask h_f_d h_f_m h_dm)))
                    (.circuit (loadTriStepC j rNu rDelta h_nd)))))).compile Ψ := fun Ψ ↦ by
          unfold triStepDyn; dsimp only; split
          · omega
          · rename_i m' hn'; have : m' = m := by omega
            subst this; simp only [addSubDir, Bool.not_true, Bool.false_eq_true, ↓reduceIte, body,
              DynamicCircuit.compile_seq, wp_qSeq]
            rfl
        rw [hwp]; exact h
      refine dropAnc_bitPerm rBase rDelta rScrMA h_bd (disjoint_concat_right h_ma h_bm h_ba)
        (disjoint_concat_right h_ma h_dm h_da) _ _ _ hseq_eq ?_ ?_
      · intro γ; simp_rw [show ∀ i : Fin nEff, (πLoad * ((πMaskEff * (πX * πCmp)) * πLoad)) γ (Fin.natAdd (nS + b) i) =
            γ (Fin.natAdd (nS + b) i) from fun i ↦
          hanc_preserve (πMaskEff * (πX * πCmp)) (fun δ ↦ hπMid_spec δ) (fun δ k hk ↦ hπMid_nu δ k hk) γ i]
      · intro γ hδ0 idx
        change πLoad (πMaskEff (πX (πCmp (πLoad γ)))) (Fin.castAdd nEff idx) =
          triStepPerm nS b j hj hle_nS (fun x ↦ γ (Fin.castAdd nEff x)) idx
        rw [hload_base]
        set γ0 : BitAssignment (nS + b) := fun x ↦ γ (Fin.castAdd nEff x)
        set remHi := bitsVal (fun i : Fin nS ↦ γ0 (Fin.castAdd b i)) / 2 ^ lo
        set d := triDeltaHi nS b j (fun i : Fin b ↦ γ0 (Fin.natAdd nS i))
        set fl := γ0 (Fin.natAdd nS ⟨j, hj⟩)
        set newFlag := fl + if remHi < d then 0 else 1
        set newRemHi := if newFlag = 1 then (remHi + (2 ^ nEff - d)) % 2 ^ nEff else remHi
        have hrem_eq : bitsVal (fun i : Fin nEff ↦ πLoad γ (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) = remHi := by
          rw [show remHi = _ from bitsVal_div_pow_eq_slice (by omega) _]
          exact congrArg bitsVal (funext fun i ↦ hload_base γ _)
        have hd_eq : bitsVal (fun i : Fin nEff ↦ πLoad γ (Fin.natAdd (nS + b) i)) = d := by
          rw [hload_d, if_pos hδ0]
        have hfl_eq : πLoad γ iFlag = fl := hload_base γ _
        have hfl_after : πX (πCmp (πLoad γ)) iFlag = newFlag := by
          rw [hX_flag, hcmp_flag, hfl_eq, hrem_eq, hd_eq]
          exact hflip_one fl (remHi < d)
        have hrem_after : bitsVal (fun i : Fin nEff ↦
            πX (πCmp (πLoad γ)) (Fin.castAdd nEff (Fin.castAdd b ⟨lo + i.val, by omega⟩))) = remHi := by
          rw [← hrem_eq]; exact congrArg bitsVal (funext fun i ↦ by rw [hX_rem, hcmp_rem])
        have hd_after : bitsVal (fun i : Fin nEff ↦ πX (πCmp (πLoad γ)) (Fin.natAdd (nS + b) i)) = d := by
          rw [← hd_eq]; exact congrArg bitsVal (funext fun i ↦ by
            dsimp only [πX, triStepXPerm, πCmp, triStepCmpPerm, Equiv.coe_fn_mk]
            rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega),
              Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at this; omega)])
        dsimp only [triStepPerm, Equiv.coe_fn_mk, triPatch]
        by_cases h1 : idx.val < lo
        · rw [if_pos h1, hmask_eff_eq]; dsimp only
          rw [dif_neg (by simp [Fin.val_castAdd]; omega)]
          have hne_f : Fin.castAdd nEff idx ≠ iFlag := by
            intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          dsimp only [πX, triStepXPerm, πCmp, triStepCmpPerm, Equiv.coe_fn_mk]
          rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f, hload_base]
        · by_cases h2 : idx.val < nS
          · rw [if_neg h1, dif_pos h2, hmask_eff_eq]
            dsimp only [addSubDir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [dif_pos (by simp [Fin.val_castAdd]; omega)]
            exact congrArg (fun k : Fin (2 ^ nEff) ↦ basisBits nEff k ⟨(Fin.castAdd nEff idx).val - lo, by simp [Fin.val_castAdd]; omega⟩)
              (Fin.ext (by simp only [newRemHi, hfl_after, hrem_after, hd_after, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl))
          · by_cases h3 : idx.val = nS + j
            · rw [if_neg h1, dif_neg h2, if_pos h3, hmask_eff_eq]
              dsimp only
              have hidx_f : Fin.castAdd nEff idx = iFlag := Fin.ext (by simp [iFlag, Fin.val_castAdd, Fin.val_natAdd, h3])
              rw [dif_neg (by simp [Fin.val_castAdd]; omega), hidx_f, hfl_after]
            · rw [if_neg h1, dif_neg h2, if_neg h3, hmask_eff_eq]; dsimp only
              rw [dif_neg (by simp [Fin.val_castAdd]; omega)]
              have hne_f : Fin.castAdd nEff idx ≠ iFlag := by
                intro h; have hv := congrArg Fin.val h; simp [iFlag, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              dsimp only [πX, triStepXPerm, πCmp, triStepCmpPerm, Equiv.coe_fn_mk]
              rw [Function.update_of_ne hne_f, Function.update_of_ne hne_f, hload_base]

/-- Exact `CleanSim` for `triStepDyn`: realizes `triStepUnitary nS b j hj hle_nS` on
`rRem ⊕ rNu` using clean scratch `rDelta ⊕ rMask ⊕ rAnc` (`12 * (nS - triLowZero j) - 4` `T`,
`0` `TOFF`). -/
theorem triStepDyn_cleanSim {Var : Type} [DecidableEq Var] {b nS n : ℕ} (v : Var)
    (j : ℕ) (hj : j < b) (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc) :
    CleanSim (rRem.concat rNu h_rn)
      (rDelta.concat (rMask.concat rAnc h_ma) (disjoint_concat_right h_ma h_dm h_da))
      (triStepUnitary nS b j hj hle_nS)
      (triStepDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
        h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) :=
  triStep_cleanSim_common v j hj hle_nS rRem rNu rDelta rMask rAnc
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma true

/-- Exact `CleanSim` for `triStepInvDyn`: realizes `(triStepUnitary nS b j hj hle_nS)⁻¹` on
`rRem ⊕ rNu` using clean scratch `rDelta ⊕ rMask ⊕ rAnc` (`12 * (nS - triLowZero j) - 4` `T`,
`0` `TOFF`). -/
theorem triStepInvDyn_cleanSim {Var : Type} [DecidableEq Var] {b nS n : ℕ} (v : Var)
    (j : ℕ) (hj : j < b) (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc) :
    CleanSim (rRem.concat rNu h_rn)
      (rDelta.concat (rMask.concat rAnc h_ma) (disjoint_concat_right h_ma h_dm h_da))
      (bitPermUnitary (triStepPerm nS b j hj hle_nS).symm)
      (triStepInvDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
        h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) :=
  triStep_cleanSim_common v j hj hle_nS rRem rNu rDelta rMask rAnc
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma false

/-! ## Section 4: Full `triDecodePerm`, `triDecodeDyn_cleanSim`, & `triDecodeInvDyn_cleanSim` -/

/-- Exact invertible permutation on `BitAssignment (nS + b)` realized by `triDecodeDyn`
(composition of `triStepPerm` from MSB `b - 1` down to LSB `0`). -/
noncomputable def triDecodePerm (nS b : ℕ) (hle : ∀ j, j < b → triLowZero j < nS) :
    Equiv.Perm (BitAssignment (nS + b)) :=
  ((List.finRange b).reverse.map fun j ↦ triStepPerm nS b j.val j.isLt (hle j.val j.isLt)).foldr
    (fun p acc ↦ acc * p) 1

private theorem triDecodeList_cleanSim {Var : Type} [DecidableEq Var] {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc)
    (fwd : Bool) (js : List (Fin b)) :
    let rTarget := rRem.concat rNu h_rn
    let rScr := rDelta.concat (rMask.concat rAnc h_ma) (disjoint_concat_right h_ma h_dm h_da)
    CleanSim rTarget rScr
      (bitPermUnitary <| js.foldr
        (fun j acc ↦ acc * (if fwd then triStepPerm nS b j.val j.isLt (hle j.val j.isLt)
                            else (triStepPerm nS b j.val j.isLt (hle j.val j.isLt)).symm)) 1)
      (dseq <| js.map fun j ↦
        let nEff := nS - triLowZero j.val
        let rD : QRegister nEff n := sliceReg rDelta 0 nEff (by omega)
        let rM : QRegister nEff n := sliceReg rMask 0 nEff (by omega)
        let rA : QRegister nEff n := sliceReg rAnc 0 nEff (by omega)
        let h_rd' : rRem.DisjointWires rD := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩
        let h_rm' : rRem.DisjointWires rM := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩
        let h_ra' : rRem.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩
        let h_nd' : rNu.DisjointWires rD := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩
        let h_nm' : rNu.DisjointWires rM := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩
        let h_na' : rNu.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩
        let h_dm' : rD.DisjointWires rM := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩
        let h_da' : rD.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩
        let h_ma' : rM.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩
        if fwd then
          triStepDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
            h_rn h_rd' h_rm' h_ra' h_nd' h_nm' h_na' h_dm' h_da' h_ma'
        else
          triStepInvDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
            h_rn h_rd' h_rm' h_ra' h_nd' h_nm' h_na' h_dm' h_da' h_ma') := by
  intro rTarget rScr
  have hdisj : rTarget.DisjointWires rScr :=
    disjoint_concat_left h_rn
      (disjoint_concat_right _ h_rd (disjoint_concat_right h_ma h_rm h_ra))
      (disjoint_concat_right _ h_nd (disjoint_concat_right h_ma h_nm h_na))
  induction js with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, dseq]
    intro Θ hΘ
    rw [show rTarget.embedUnitary (bitPermUnitary (1 : Equiv.Perm (BitAssignment (nS + b)))) = 1 from by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [embedUnitary_bitPermUnitary_mulVec_ket, Submonoid.coe_one, Matrix.one_mulVec]
      exact congrArg ket (funext fun q ↦ by
        by_cases hq : q ∈ Set.range rTarget.wires
        · rcases hq with ⟨i, rfl⟩; exact writeReg_apply_reg γ rTarget _ i
        · exact writeReg_apply_of_not_mem γ rTarget _ q hq)]
    intro σ
    rw [DynamicCircuit.identity, DynamicCircuit.compile_circuit, wp_circuit_compile]
    apply le_of_eq; apply Subtype.ext; apply Subtype.ext
    have hPH := QRegister.basisOutcomeProjector_conjTranspose rScr 0
    have hPP := QRegister.basisOutcomeProjector_mul_self rScr 0
    have hconj1 : ∀ o, (Observable.conjUnitary (1 : Unitary (2 ^ n)) o).1.1 = o.1.1 := fun o ↦ by
      change (1 : Matrix _ _ ℂ) * o.1.1 * (1 : Matrix _ _ ℂ)ᴴ = o.1.1; simp
    have hre : ∀ (ψ : CQAssertion (Store Var) (2 ^ n)),
        ((ψ.restrictToZeroAncilla rScr) σ).1.1 =
        rScr.basisOutcomeProjector 0 * (ψ σ).1.1 * rScr.basisOutcomeProjector 0 := fun ψ ↦ by
      change rScr.basisOutcomeProjector 0 * (ψ σ).1.1 * (rScr.basisOutcomeProjector 0)ᴴ = _
      rw [hPH]
    have h1 : (((Θ.restrictToZeroAncilla rScr).qAssign 1).restrictToZeroAncilla rScr σ).1.1 =
        rScr.basisOutcomeProjector 0 * (Θ σ).1.1 * rScr.basisOutcomeProjector 0 := by
      rw [hre]; simp only [CQAssertion.qAssign_apply, star_one]; rw [hconj1, hre]
      simp only [Matrix.mul_assoc, hPP]
      rw [← Matrix.mul_assoc, hPP]
    have h2 : ((Θ.restrictToZeroAncilla rScr).qAssign (Circuit.identity (n := n)).eval σ).1.1 =
        rScr.basisOutcomeProjector 0 * (Θ σ).1.1 * rScr.basisOutcomeProjector 0 := by
      simp only [CQAssertion.qAssign_apply, Circuit.eval_identity, star_one]
      rw [hconj1]; exact hre Θ
    exact h1.trans h2.symm
  | cons j js ih =>
    simp only [List.foldr_cons, List.map_cons, dseq]
    let nEff := nS - triLowZero j.val
    let rD : QRegister nEff n := sliceReg rDelta 0 nEff (by omega)
    let rM : QRegister nEff n := sliceReg rMask 0 nEff (by omega)
    let rA : QRegister nEff n := sliceReg rAnc 0 nEff (by omega)
    have hstep := triStep_cleanSim_common v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
      h_rn
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      fwd
    have hstep_lift := CleanSim.ofSubScratch (rPool := rScr) hdisj
      (fun idx ↦ by
        let f_sub : Fin ((nS - triLowZero j.val) + ((nS - triLowZero j.val) + (nS - triLowZero j.val))) →
            Fin (nS + (nS + nS)) := fun k ↦
          if h0 : k.val < nS - triLowZero j.val then Fin.castAdd (nS + nS) ⟨k.val, by omega⟩
          else if h1 : k.val < (nS - triLowZero j.val) + (nS - triLowZero j.val) then
            Fin.natAdd nS (Fin.castAdd nS ⟨k.val - (nS - triLowZero j.val), by omega⟩)
          else Fin.natAdd nS (Fin.natAdd nS ⟨k.val - ((nS - triLowZero j.val) + (nS - triLowZero j.val)), by have := k.isLt; omega⟩)
        refine ⟨f_sub idx, ?_⟩
        refine Fin.addCases (fun a ↦ ?_) (Fin.addCases (fun b1 ↦ ?_) (fun c ↦ ?_)) idx
        · dsimp only [f_sub]; rw [dif_pos (show (Fin.castAdd _ a).val < nS - triLowZero j.val from a.isLt)]
          rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
          exact congrArg rDelta.wires (Fin.ext (by simp [Fin.val_castAdd]))
        · dsimp only [f_sub]
          rw [dif_neg (by simp [Fin.val_natAdd]), dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd])]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
            QRegister.concat_apply_right, QRegister.concat_apply_left]
          exact congrArg rMask.wires (Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]))
        · dsimp only [f_sub]
          rw [dif_neg (by simp [Fin.val_natAdd]), dif_neg (by simp [Fin.val_natAdd])]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
            QRegister.concat_apply_right, QRegister.concat_apply_right]
          exact congrArg rAnc.wires (Fin.ext (by dsimp only [Fin.val_natAdd]; omega)))
      hstep
    have hseq := CleanSim.seq hdisj hstep_lift ih
    rw [bitPermUnitary_mul] at hseq
    exact hseq

/-- Exact `CleanSim` for `triDecodeDyn` (`s ↦ (μ, ν)`). -/
theorem triDecodeDyn_cleanSim {Var : Type} [DecidableEq Var] {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc) :
    CleanSim (rRem.concat rNu h_rn)
      (rDelta.concat (rMask.concat rAnc h_ma) (disjoint_concat_right h_ma h_dm h_da))
      (bitPermUnitary (triDecodePerm nS b hle))
      (triDecodeDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
        h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) := by
  have h := triDecodeList_cleanSim v hle rRem rNu rDelta rMask rAnc
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma true (List.finRange b).reverse
  have hperm : ((List.finRange b).reverse.foldr
      (fun j acc ↦ acc * (if true then triStepPerm nS b j.val j.isLt (hle j.val j.isLt)
                          else (triStepPerm nS b j.val j.isLt (hle j.val j.isLt)).symm)) 1) =
      triDecodePerm nS b hle := by
    unfold triDecodePerm; rw [List.foldr_map]; rfl
  have hprog : (dseq <| (List.finRange b).reverse.map fun j ↦
        let nEff := nS - triLowZero j.val
        let rD : QRegister nEff n := sliceReg rDelta 0 nEff (by omega)
        let rM : QRegister nEff n := sliceReg rMask 0 nEff (by omega)
        let rA : QRegister nEff n := sliceReg rAnc 0 nEff (by omega)
        let h_rd' : rRem.DisjointWires rD := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩
        let h_rm' : rRem.DisjointWires rM := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩
        let h_ra' : rRem.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩
        let h_nd' : rNu.DisjointWires rD := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩
        let h_nm' : rNu.DisjointWires rM := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩
        let h_na' : rNu.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩
        let h_dm' : rD.DisjointWires rM := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩
        let h_da' : rD.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩
        let h_ma' : rM.DisjointWires rA := by
          rw [QRegister.disjoint_iff]; intro x y; exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩
        if true then
          triStepDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
            h_rn h_rd' h_rm' h_ra' h_nd' h_nm' h_na' h_dm' h_da' h_ma'
        else
          triStepInvDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
            h_rn h_rd' h_rm' h_ra' h_nd' h_nm' h_na' h_dm' h_da' h_ma') =
      triDecodeDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
        h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma := rfl
  rwa [hperm, hprog] at h

private theorem foldr_inv_eq_symm {α : Type} {G : Type} [Group G] (f : α → G) (l : List α) :
    l.reverse.foldr (fun a acc ↦ acc * (f a)⁻¹) 1 = (l.foldr (fun a acc ↦ acc * f a) 1)⁻¹ := by
  have hmul : ∀ (g : α → G) (xs : List α) (init : G),
      xs.foldr (fun x acc ↦ acc * g x) init = init * xs.foldr (fun x acc ↦ acc * g x) 1 := by
    intro g xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldr_cons]; rw [ih init, mul_assoc]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, one_mul,
      _root_.mul_inv_rev]
    rw [hmul (fun x ↦ (f x)⁻¹) as.reverse (f a)⁻¹, ih]

/-- Exact `CleanSim` for `triDecodeInvDyn` (`(μ, ν) ↦ s`, exact inverse of `triDecodeDyn`). -/
theorem triDecodeInvDyn_cleanSim {Var : Type} [DecidableEq Var] {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc) :
    CleanSim (rRem.concat rNu h_rn)
      (rDelta.concat (rMask.concat rAnc h_ma) (disjoint_concat_right h_ma h_dm h_da))
      (bitPermUnitary (triDecodePerm nS b hle).symm)
      (triDecodeInvDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
        h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma) := by
  have h := triDecodeList_cleanSim v hle rRem rNu rDelta rMask rAnc
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma false (List.finRange b)
  have hinv : (List.finRange b).foldr
      (fun j acc ↦ acc * (triStepPerm nS b j.val j.isLt (hle j.val j.isLt)).symm) 1 =
      (triDecodePerm nS b hle).symm := by
    unfold triDecodePerm
    have hfr := foldr_inv_eq_symm (fun j : Fin b ↦ triStepPerm nS b j.val j.isLt (hle j.val j.isLt))
      (List.finRange b).reverse
    rw [List.reverse_reverse] at hfr
    have hmap : ((List.finRange b).reverse.map
        fun j ↦ triStepPerm nS b j.val j.isLt (hle j.val j.isLt)).foldr (fun p acc ↦ acc * p) 1 =
        (List.finRange b).reverse.foldr
          (fun j acc ↦ acc * triStepPerm nS b j.val j.isLt (hle j.val j.isLt)) 1 :=
      List.foldr_map ..
    rw [hmap]; exact hfr
  simpa [triDecodeInvDyn, hinv] using h

end QuantumComputation.THC
