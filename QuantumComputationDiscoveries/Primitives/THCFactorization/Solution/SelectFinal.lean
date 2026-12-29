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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Params
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectTop

/-!
# Complete Strictly Hermitian Involutory `SELECT` (`thcSelectDyn`)

1. `orbitalReflectDeintDyn` + `count_T` / `count_TOFF` + `orbitalReflectDeintDyn_cat`
   (`≤ 2 * (4 * N + tSweep)` `T`, `0` `TOFF`, using `rMask 0` as the `spinSwapCondDyn` ancilla).
2. `cswapPairUnitary` + `cswapPairDyn` + `count_T` / `count_TOFF` + `cswapPairDyn_cleanSim`
   (`4 * (bSel + 1)` `T`, `0` `TOFF`).
3. `thcSelectUnitary` + `thcSelectUnitary_hermitian` + `thcSelectUnitary_involutory`
   + `thcSelectDyn` + `count_T_thcSelectDyn` + `count_TOFF_thcSelectDyn` + `thcSelectDyn_cat`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Helpers for `blockDiagUnitary`, `bitPermUnitary`, & `thcSelSweepTCost` -/

private theorem bitPermUnitary_ket {k : ℕ} (e : Equiv.Perm (BitAssignment k))
    (γ : BitAssignment k) :
    (bitPermUnitary e).1 *ᵥ ket γ = ket (e γ) := by
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) e γ
  rw [QRegister.whole_embedUnitary] at h
  have hw : writeReg γ (QRegister.whole k) (e fun i ↦ γ ((QRegister.whole k) i)) = e γ := by
    funext i
    have := writeReg_apply_reg γ (QRegister.whole k) (e fun j ↦ γ ((QRegister.whole k) j)) i
    simpa [QRegister.whole] using this
  rw [hw] at h
  exact h

private theorem bitPermUnitary_herm_of_invol {k : ℕ} (e : Equiv.Perm (BitAssignment k))
    (hinv : ∀ γ, e (e γ) = γ) : (bitPermUnitary e).1ᴴ = (bitPermUnitary e).1 := by
  have hsq : (bitPermUnitary e).1 * (bitPermUnitary e).1 = 1 := by
    apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, bitPermUnitary_ket, bitPermUnitary_ket, hinv, Matrix.one_mulVec]
  have hunit : (bitPermUnitary e).1ᴴ * (bitPermUnitary e).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary e).2.1
  calc (bitPermUnitary e).1ᴴ =
          (bitPermUnitary e).1ᴴ * ((bitPermUnitary e).1 * (bitPermUnitary e).1) := by
          rw [hsq, Matrix.mul_one]
    _ = ((bitPermUnitary e).1ᴴ * (bitPermUnitary e).1) * (bitPermUnitary e).1 :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (bitPermUnitary e).1 := by rw [hunit, Matrix.one_mul]

private theorem sum_givensChunkTCost_make {N maxLen : ℕ} (hmax : 0 < maxLen)
    (w ru K : ℕ) :
    ∀ (rem start : ℕ) (hb : start + rem ≤ N - 1),
      ((makeGivensChunks N maxLen hmax start rem hb).map
        fun c ↦ givensChunkTCost w c.len ru K c.len).sum =
      thcSelSweepTCost w maxLen ru K hmax rem
  | 0, _, _ => by simp [makeGivensChunks, thcSelSweepTCost]
  | rem + 1, start, hb => by
    unfold makeGivensChunks thcSelSweepTCost
    simp only [List.map_cons, List.sum_cons]
    have hrem_lt : rem + 1 - min (rem + 1) maxLen < rem + 1 := by
      have : 0 < min (rem + 1) maxLen := Nat.lt_min.mpr ⟨by omega, hmax⟩; omega
    rw [sum_givensChunkTCost_make hmax w ru K (rem + 1 - min (rem + 1) maxLen)
      (start + min (rem + 1) maxLen) _]
    congr 1
termination_by rem _ _ => rem

private theorem sum_givensChunkTCost_rev {N maxLen : ℕ} (w ru K : ℕ)
    (chunks : List (GivensChunkSpec N maxLen)) :
    (chunks.reverse.map fun c ↦ givensChunkTCost w c.len ru K c.len).sum =
      (chunks.map fun c ↦ givensChunkTCost w c.len ru K c.len).sum := by
  rw [List.map_reverse, List.sum_reverse]

private theorem star_blockDiagUnitary {k m : ℕ} (f : BitAssignment m → Unitary (2 ^ k)) :
    star (blockDiagUnitary f) = blockDiagUnitary (fun a ↦ star (f a)) :=
  Subtype.ext (blockDiagUnitary_conjTranspose f)

/-! ## Section 2: Controlled Pair Swap (`cswapPairUnitary` & `cswapPairDyn`) -/

/-- Exact permutation on `{ctrl} ⊕ rMu ⊕ rNu ⊕ {rSigma, rTau} ⊕ {rSw}` swapping
`rMu ↔ rNu`, `rSigma ↔ rTau`, and flipping `rSw` iff `ctrl = 1`. -/
def cswapPairFun (bSel : ℕ) (γ : BitAssignment (1 + (bSel + bSel) + 2 + 1)) :
    BitAssignment (1 + (bSel + bSel) + 2 + 1) :=
  if γ 0 = 1 then
    fun idx ↦
      if idx.val = 0 then γ idx
      else if h1 : idx.val < 1 + bSel then
        γ ⟨idx.val + bSel, by omega⟩
      else if h2 : idx.val < 1 + 2 * bSel then
        γ ⟨idx.val - bSel, by omega⟩
      else if idx.val = 1 + 2 * bSel then
        γ ⟨1 + 2 * bSel + 1, by omega⟩
      else if idx.val = 1 + 2 * bSel + 1 then
        γ ⟨1 + 2 * bSel, by omega⟩
      else γ idx + 1
  else γ

theorem cswapPairFun_invol (bSel : ℕ) (γ : BitAssignment (1 + (bSel + bSel) + 2 + 1)) :
    cswapPairFun bSel (cswapPairFun bSel γ) = γ := by
  unfold cswapPairFun
  by_cases hc : γ 0 = 1
  · simp only [ite_eq_left hc, Fin.val_zero, ↓reduceIte]
    funext idx; have hi := idx.isLt
    by_cases h0i : idx.val = 0
    · simp [h0i]
    · by_cases h1 : idx.val < 1 + bSel
      · simp [h0i, h1, show ¬(idx.val + bSel < 1 + bSel) by omega,
          show idx.val + bSel < 1 + 2 * bSel by omega]
      · by_cases h2 : idx.val < 1 + 2 * bSel
        · simp [h0i, h1, h2, show ¬(idx.val - bSel = 0) by omega,
            show idx.val - bSel < 1 + bSel by omega,
            show idx.val - bSel + bSel = idx.val by omega]
        · by_cases h3 : idx.val = 1 + 2 * bSel
          · rw [ite_eq_right h0i, dite_eq_right h1, dite_eq_right h2, ite_eq_left h3,
              ite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), ite_eq_right (by omega)]
            congr 1; apply Fin.ext; dsimp; omega
          · by_cases h4 : idx.val = 1 + 2 * bSel + 1
            · rw [ite_eq_right h0i, dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
                ite_eq_left h4,
                ite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega)]
              congr 1; apply Fin.ext; dsimp; omega
            · have h5 : idx.val = 1 + 2 * bSel + 2 := by omega
              rw [ite_eq_right h0i, dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
                ite_eq_right h4, ite_eq_right h0i, dite_eq_right h1, dite_eq_right h2,
                ite_eq_right h3, ite_eq_right h4,
                add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
  · simp only [ite_eq_right hc]

noncomputable def cswapPairUnitary (bSel : ℕ) : Unitary (2 ^ (1 + (bSel + bSel) + 2 + 1)) :=
  bitPermUnitary ⟨cswapPairFun bSel, cswapPairFun bSel, cswapPairFun_invol bSel, cswapPairFun_invol bSel⟩

theorem cswapPairUnitary_hermitian (bSel : ℕ) :
    (cswapPairUnitary bSel).1ᴴ = (cswapPairUnitary bSel).1 :=
  bitPermUnitary_herm_of_invol _ (cswapPairFun_invol bSel)

theorem cswapPairUnitary_involutory (bSel : ℕ) :
    cswapPairUnitary bSel * cswapPairUnitary bSel = 1 := by
  apply Subtype.ext
  have hh := cswapPairUnitary_hermitian bSel
  change (cswapPairUnitary bSel).1 * (cswapPairUnitary bSel).1 = 1
  conv_lhs => arg 1; rw [← hh]
  simpa [Matrix.star_eq_conjTranspose] using (cswapPairUnitary bSel).2.1

/-- Controlled pair swap circuit: `cswapRegDyn(rMu, rNu) ;; jonesCSWAP(rSigma, rTau) ;; CNOT(ctrl, rSw)`
(`4 * (bSel + 1)` `T`, `0` `TOFF`, `1` clean ancilla `anc0`). -/
def cswapPairDyn {Var : Type} {bSel n : ℕ} (v : Var)
    (ctrl anc0 : Wire n) (rMu rNu : QRegister bSel n) (rSigma rTau rSw : Wire n)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMu)
    (h_cn : (QRegister.singleton ctrl).DisjointWires rNu)
    (h_mn : rMu.DisjointWires rNu)
    (h_ca : ctrl ≠ anc0)
    (h_ma : rMu.DisjointWires (QRegister.singleton anc0))
    (h_na : rNu.DisjointWires (QRegister.singleton anc0))
    (h_cs : ctrl ≠ rSigma) (h_ct : ctrl ≠ rTau) (h_st : rSigma ≠ rTau)
    (h_sa : rSigma ≠ anc0) (h_ta : rTau ≠ anc0)
    (h_csw : ctrl ≠ rSw) : DynamicCircuit Var n :=
  .seq (cswapRegDyn v ctrl anc0 rMu rNu h_cm h_cn h_mn h_ca h_ma h_na)
    (.seq (jonesCSWAP v ctrl rSigma rTau anc0 h_cs h_ct h_st h_ca h_sa h_ta)
      (.circuit (Circuit.CNOT ctrl rSw h_csw)))

theorem count_T_cswapPairDyn {Var : Type} {bSel n : ℕ} (v : Var)
    (ctrl anc0 : Wire n) (rMu rNu : QRegister bSel n) (rSigma rTau rSw : Wire n)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMu)
    (h_cn : (QRegister.singleton ctrl).DisjointWires rNu)
    (h_mn : rMu.DisjointWires rNu)
    (h_ca : ctrl ≠ anc0)
    (h_ma : rMu.DisjointWires (QRegister.singleton anc0))
    (h_na : rNu.DisjointWires (QRegister.singleton anc0))
    (h_cs : ctrl ≠ rSigma) (h_ct : ctrl ≠ rTau) (h_st : rSigma ≠ rTau)
    (h_sa : rSigma ≠ anc0) (h_ta : rTau ≠ anc0)
    (h_csw : ctrl ≠ rSw) :
    (cswapPairDyn (Var := Var) v ctrl anc0 rMu rNu rSigma rTau rSw
      h_cm h_cn h_mn h_ca h_ma h_na h_cs h_ct h_st h_sa h_ta h_csw).count PrimitiveGate.T =
    4 * (bSel + 1) := by
  unfold cswapPairDyn
  simp only [DynamicCircuit.count, count_T_cswapRegDyn, count_T_jonesCSWAP,
    Circuit.CNOT, Circuit.count_gate]
  have hne : (⟨2, PrimitiveGate.CNOT⟩ : Σ k, PrimitiveGate k) ≠ ⟨1, PrimitiveGate.T⟩ := by decide
  rw [if_neg hne]
  omega

theorem count_TOFF_cswapPairDyn {Var : Type} {bSel n : ℕ} (v : Var)
    (ctrl anc0 : Wire n) (rMu rNu : QRegister bSel n) (rSigma rTau rSw : Wire n)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMu)
    (h_cn : (QRegister.singleton ctrl).DisjointWires rNu)
    (h_mn : rMu.DisjointWires rNu)
    (h_ca : ctrl ≠ anc0)
    (h_ma : rMu.DisjointWires (QRegister.singleton anc0))
    (h_na : rNu.DisjointWires (QRegister.singleton anc0))
    (h_cs : ctrl ≠ rSigma) (h_ct : ctrl ≠ rTau) (h_st : rSigma ≠ rTau)
    (h_sa : rSigma ≠ anc0) (h_ta : rTau ≠ anc0)
    (h_csw : ctrl ≠ rSw) :
    (cswapPairDyn (Var := Var) v ctrl anc0 rMu rNu rSigma rTau rSw
      h_cm h_cn h_mn h_ca h_ma h_na h_cs h_ct h_st h_sa h_ta h_csw).count PrimitiveGate.TOFF =
    0 := by
  unfold cswapPairDyn
  simp only [DynamicCircuit.count, count_TOFF_cswapRegDyn, count_TOFF_jonesCSWAP,
    Circuit.CNOT, Circuit.count_gate, add_zero]
  decide

/-! ## Section 3: Strictly Hermitian Involutory `thcSelectUnitary` -/

/-- Exact pair-swap permutation on `rSys (2*N) ⊕ rMu (bSel) ⊕ rNu (bSel) ⊕ {iSig, iTau, iSw}`. -/
def thcPairSwapFun (N bSel : ℕ) (γ : BitAssignment (2 * N + (bSel + bSel) + 2 + 1)) :
    BitAssignment (2 * N + (bSel + bSel) + 2 + 1) :=
  fun idx ↦
    if _ : idx.val < 2 * N then γ idx
    else if _ : idx.val < 2 * N + bSel then γ ⟨idx.val + bSel, by omega⟩
    else if _ : idx.val < 2 * N + 2 * bSel then γ ⟨idx.val - bSel, by omega⟩
    else if idx.val = 2 * N + 2 * bSel then γ ⟨2 * N + 2 * bSel + 1, by omega⟩
    else if idx.val = 2 * N + 2 * bSel + 1 then γ ⟨2 * N + 2 * bSel, by omega⟩
    else γ idx + 1

theorem thcPairSwapFun_invol (N bSel : ℕ) (γ : BitAssignment (2 * N + (bSel + bSel) + 2 + 1)) :
    thcPairSwapFun N bSel (thcPairSwapFun N bSel γ) = γ := by
  unfold thcPairSwapFun; funext idx; have hi := idx.isLt
  by_cases h1 : idx.val < 2 * N
  · simp [h1]
  · by_cases h2 : idx.val < 2 * N + bSel
    · simp [h1, h2, show ¬(idx.val + bSel < 2 * N) by omega,
        show ¬(idx.val + bSel < 2 * N + bSel) by omega,
        show idx.val + bSel < 2 * N + 2 * bSel by omega]
    · by_cases h3 : idx.val < 2 * N + 2 * bSel
      · simp [h1, h2, h3, show ¬(idx.val - bSel < 2 * N) by omega,
          show idx.val - bSel < 2 * N + bSel by omega,
          show idx.val - bSel + bSel = idx.val by omega]
      · by_cases h4 : idx.val = 2 * N + 2 * bSel
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_left h4]
          dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          congr 1; apply Fin.ext; dsimp; omega
        · by_cases h5 : idx.val = 2 * N + 2 * bSel + 1
          · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_right h4,
              ite_eq_left h5]
            dsimp only
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), ite_eq_left rfl]
            congr 1; apply Fin.ext; dsimp; omega
          · have h6 : idx.val = 2 * N + 2 * bSel + 2 := by omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_right h4,
              ite_eq_right h5, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
              ite_eq_right h4, ite_eq_right h5,
              add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

noncomputable def thcSelectBodySwap (N bSel : ℕ) :
    Unitary (2 ^ (2 * N + (bSel + bSel) + 2 + 1)) :=
  bitPermUnitary ⟨thcPairSwapFun N bSel, thcPairSwapFun N bSel,
    thcPairSwapFun_invol N bSel, thcPairSwapFun_invol N bSel⟩

theorem thcSelectBodySwap_hermitian (N bSel : ℕ) :
    (thcSelectBodySwap N bSel).1ᴴ = (thcSelectBodySwap N bSel).1 :=
  bitPermUnitary_herm_of_invol _ (thcPairSwapFun_invol N bSel)

/-- Single-orbital reflection `S^{iSig} · V(rMu) · Z_0 · V(rMu)ᴴ · S^{iSig}` embedded on
`rSys (2*N) ⊕ rMu (bSel) ⊕ rNu (bSel) ⊕ {iSig, iTau, iSw}` (uncontrolled). -/
noncomputable def orbitalReflectOnBody {N : ℕ} (hN : 0 < N)
    (w bSel K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    Unitary (2 ^ (2 * N + (bSel + bSel) + 2 + 1)) :=
  let m := 2 * N + (bSel + bSel) + 2 + 1
  let rOrb : QRegister (2 * N + (1 + bSel)) m :=
    { wires := ⟨fun idx ↦
        if idx.val < 2 * N then ⟨idx.val, by omega⟩
        else if idx.val = 2 * N then ⟨2 * N + (bSel + bSel), by omega⟩
        else ⟨idx.val - 1, by omega⟩,
        by
          intro a b hab
          have hv := congrArg Fin.val hab; dsimp at hv
          have ha := a.isLt; have hb := b.isLt
          split_ifs at hv <;> apply Fin.ext <;> simp only [Fin.val_mk] at hv <;> omega⟩ }
  let rS : QRegister (1 + 2 * N) m :=
    { wires := ⟨fun idx ↦
        if idx.val = 0 then ⟨2 * N + (bSel + bSel), by omega⟩
        else ⟨idx.val - 1, by omega⟩,
        by
          intro a b hab
          have hv := congrArg Fin.val hab; dsimp at hv
          have ha := a.isLt; have hb := b.isLt
          split_ifs at hv <;> apply Fin.ext <;> simp only [Fin.val_mk] at hv <;> omega⟩ }
  let rZ : QRegister 1 m := QRegister.singleton ⟨0, by omega⟩
  let S := rS.embedUnitary (spinSwapCondUnitary N)
  let V_inner : Unitary (2 ^ (2 * N + (1 + bSel))) :=
    blockDiagUnitary fun sa : BitAssignment (1 + bSel) ↦
      let idx := unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)
      givensSweepUnitary (k := 2 * N) (fun q ↦ 2 * π * (angFn idx q : ℝ) / (2 ^ w : ℝ))
        (N - 1) (by omega)
  let V := rOrb.embedUnitary V_inner
  let Z0 := rZ.embedUnitary (Circuit.Z (0 : Wire 1)).eval
  S * (V * (Z0 * (star V * S)))

theorem orbitalReflectOnBody_hermitian {N : ℕ} (hN : 0 < N)
    (w bSel K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    (orbitalReflectOnBody hN w bSel K angFn).1ᴴ = (orbitalReflectOnBody hN w bSel K angFn).1 := by
  unfold orbitalReflectOnBody
  dsimp only
  have hS_herm : ∀ (rS : QRegister (1 + 2 * N) (2 * N + (bSel + bSel) + 2 + 1)),
      star (rS.embedUnitary (spinSwapCondUnitary N)) = rS.embedUnitary (spinSwapCondUnitary N) :=
    fun rS ↦ Subtype.ext <| by
      rw [show (star (rS.embedUnitary _)).1 = (rS.embedUnitary _).1ᴴ from rfl,
        QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose]
      unfold spinSwapCondUnitary
      rw [bitPermUnitary_herm_of_invol _ (spinSwapCondFun_inv N)]
  have hZ_herm : ∀ (rZ : QRegister 1 (2 * N + (bSel + bSel) + 2 + 1)),
      star (rZ.embedUnitary (Circuit.Z (0 : Wire 1)).eval) =
        rZ.embedUnitary (Circuit.Z (0 : Wire 1)).eval :=
    fun rZ ↦ Subtype.ext <| by
      rw [show (star (rZ.embedUnitary _)).1 = (rZ.embedUnitary _).1ᴴ from rfl,
        QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose]
      congr 1
      have hsq : (Circuit.Z (0 : Wire 1)).eval.1 * (Circuit.Z (0 : Wire 1)).eval.1 = 1 := by
        rw [Circuit.Z, Circuit.eval_gate, QRegister.embedUnitary_val]
        have hwhole : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by
          ext i; fin_cases i; rfl
        rw [hwhole, QRegister.whole_embedMatrix]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [PrimitiveGate.eval, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
      have hunit : (Circuit.Z (0 : Wire 1)).eval.1ᴴ * (Circuit.Z (0 : Wire 1)).eval.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Circuit.Z (0 : Wire 1)).eval.2.1
      calc (Circuit.Z (0 : Wire 1)).eval.1ᴴ
          = (Circuit.Z (0 : Wire 1)).eval.1ᴴ *
              ((Circuit.Z (0 : Wire 1)).eval.1 * (Circuit.Z (0 : Wire 1)).eval.1) := by
              rw [hsq, Matrix.mul_one]
        _ = ((Circuit.Z (0 : Wire 1)).eval.1ᴴ * (Circuit.Z (0 : Wire 1)).eval.1) *
              (Circuit.Z (0 : Wire 1)).eval.1 := (Matrix.mul_assoc _ _ _).symm
        _ = (Circuit.Z (0 : Wire 1)).eval.1 := by rw [hunit, Matrix.one_mul]
  change (star ((_ : Unitary _) * ((_ : Unitary _) * ((_ : Unitary _) * (star (_ : Unitary _) * (_ : Unitary _)))))).1 = _
  congr 1
  simp only [star_mul, star_star, hS_herm, hZ_herm, mul_assoc]

/-- Complete strictly Hermitian involutory `SELECT` unitary on
`rBody (2*N + 2*bSel + 3) ⊕ {iGood, iSign, iIs2}`:
- `iGood = 1` (bad branch): `1`
- `iGood = 0, iIs2 = 0`: `(-1)^{iSign} · Z̃_1`
- `iGood = 0, iIs2 = 1`: `(-1)^{iSign} · Z̃_1 · S_pair · Z̃_1`! -/
noncomputable def thcSelectUnitary {N : ℕ} (hN : 0 < N)
    (w bSel K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    Unitary (2 ^ ((2 * N + (bSel + bSel) + 2 + 1) + 3)) :=
  let Z1 := orbitalReflectOnBody hN w bSel K angFn
  let Sp := thcSelectBodySwap N bSel
  let neg1 : Unitary (2 ^ (2 * N + (bSel + bSel) + 2 + 1)) :=
    ⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩
  blockDiagUnitary fun s : BitAssignment 3 ↦
    if s 0 = 1 then 1
    else
      let ph := if s 1 = 1 then neg1 else 1
      let op := if s 2 = 1 then Z1 * (Sp * Z1) else Z1
      ph * op

theorem thcSelectUnitary_hermitian {N : ℕ} (hN : 0 < N)
    (w bSel K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    (thcSelectUnitary hN w bSel K angFn).1ᴴ = (thcSelectUnitary hN w bSel K angFn).1 := by
  unfold thcSelectUnitary
  rw [blockDiagUnitary_conjTranspose]
  refine congrArg (Subtype.val ∘ blockDiagUnitary) (funext fun s ↦ ?_)
  dsimp only
  have hZ_s : star (orbitalReflectOnBody hN w bSel K angFn) =
      orbitalReflectOnBody hN w bSel K angFn :=
    Subtype.ext (orbitalReflectOnBody_hermitian hN w bSel K angFn)
  have hS_s : star (thcSelectBodySwap N bSel) = thcSelectBodySwap N bSel :=
    Subtype.ext (thcSelectBodySwap_hermitian N bSel)
  have hneg_s : ∀ (U : Unitary (2 ^ (2 * N + (bSel + bSel) + 2 + 1))),
      star U = U →
      star ((⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) * U) =
        (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) * U := by
    intro U hU; apply Subtype.ext
    have hU' : U.1ᴴ = U.1 := congrArg Subtype.val hU
    change ((-(1 : Operator _) * U.1))ᴴ = -(1 : Operator _) * U.1
    rw [Matrix.conjTranspose_mul, hU', Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
  split_ifs
  · simp
  · exact hneg_s _ (by simp only [star_mul, hZ_s, hS_s, mul_assoc])
  · exact hneg_s _ hZ_s
  · simp only [one_mul, star_mul, hZ_s, hS_s, mul_assoc]
  · simp only [one_mul, hZ_s]

theorem thcSelectUnitary_involutory {N : ℕ} (hN : 0 < N)
    (w bSel K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    thcSelectUnitary hN w bSel K angFn * thcSelectUnitary hN w bSel K angFn = 1 := by
  apply Subtype.ext
  have hh := thcSelectUnitary_hermitian hN w bSel K angFn
  change (thcSelectUnitary hN w bSel K angFn).1 * (thcSelectUnitary hN w bSel K angFn).1 = 1
  conv_lhs => arg 1; rw [← hh]
  simpa [Matrix.star_eq_conjTranspose] using (thcSelectUnitary hN w bSel K angFn).2.1

end QuantumComputation.THC
