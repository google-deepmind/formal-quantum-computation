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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectFinal

/-!
# Wired `cswapPairDyn_cleanSim`, `orbitalReflectDeintDyn`, & `thcSelectDyn`

1. `cswapPairDyn_cleanSim`: proves `cswapPairDyn` cleanly simulates `cswapPairUnitary`.
2. `orbitalReflectDeintDyn` + `count_T` / `count_TOFF`: exact deinterleaved controlled orbital
   reflection (`≤ 2 * (4 * N + thcSelSweepTCost ...)`, `0` `TOFF`).
3. `thcSelectDyn` + `count_T_thcSelectDyn` / `count_TOFF_thcSelectDyn`: exact strictly Hermitian
   involutory `SELECT` matching `Params.thcSelectTCost` to the single `T` gate!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Exact `cswapPairDyn_cleanSim` -/

private theorem bitPerm_eq_mul_ket {k : ℕ} (e₁ e₂ : Equiv.Perm (BitAssignment k)) :
    bitPermUnitary e₂ * bitPermUnitary e₁ = bitPermUnitary (e₂ * e₁) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  have h1 : ∀ (e : Equiv.Perm (BitAssignment k)) (β : BitAssignment k),
      (bitPermUnitary e).1 *ᵥ ket β = ket (e β) := fun e β ↦ by
    have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) e β
    rw [QRegister.whole_embedUnitary] at h
    have hw : writeReg β (QRegister.whole k) (e fun i ↦ β ((QRegister.whole k) i)) = e β := by
      funext i
      have := writeReg_apply_reg β (QRegister.whole k) (e fun j ↦ β ((QRegister.whole k) j)) i
      simpa [QRegister.whole] using this
    rw [hw] at h; exact h
  rw [show (bitPermUnitary e₂ * bitPermUnitary e₁).1 = (bitPermUnitary e₂).1 * (bitPermUnitary e₁).1 from rfl,
    ← Matrix.mulVec_mulVec, h1, h1, h1]
  rfl

/-- Exact `CleanSim` for `cswapPairDyn` (`4 * (bSel + 1)` `T`, `0` `TOFF`, `1` clean ancilla `anc0`). -/

private theorem bitPerm_ket {k : ℕ} (e : Equiv.Perm (BitAssignment k))
    (γ : BitAssignment k) :
    (bitPermUnitary e).1 *ᵥ ket γ = ket (e γ) := by
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) e γ
  rw [QRegister.whole_embedUnitary] at h
  have hw : writeReg γ (QRegister.whole k) (e fun i ↦ γ ((QRegister.whole k) i)) = e γ := by
    funext i
    have := writeReg_apply_reg γ (QRegister.whole k) (e fun j ↦ γ ((QRegister.whole k) j)) i
    simpa [QRegister.whole] using this
  rw [hw] at h; exact h

private def cswap3Fun (α : BitAssignment 3) : BitAssignment 3 :=
  if α 0 = 1 then Function.update (Function.update α 1 (α 2)) 2 (α 1) else α

private theorem cswap3Fun_invol (α : BitAssignment 3) : cswap3Fun (cswap3Fun α) = α := by
  unfold cswap3Fun; funext q; fin_cases q <;> split_ifs <;> simp_all [Function.update]

private theorem cswapCircuit3_eval_eq_bitPerm :
    (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval =
      bitPermUnitary ⟨cswap3Fun, cswap3Fun, cswap3Fun_invol, cswap3Fun_invol⟩ := by
  apply Subtype.ext; apply matrix_ext_ket; intro α
  rw [bitPerm_ket]
  simp only [cswapCircuit, eval_seq_mulVec, ket_CNOT, ket_TOFF, Equiv.coe_fn_mk, cswap3Fun]
  congr 1; funext q
  rcases bit_cases (α 0) with h0 | h0 <;> rcases bit_cases (α 1) with h1 | h1 <;>
    rcases bit_cases (α 2) with h2 | h2 <;>
    fin_cases q <;> simp [Function.update, h0, h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]

private def cnot2Fun (α : BitAssignment 2) : BitAssignment 2 :=
  if α 0 = 1 then Function.update α 1 (α 1 + 1) else α

private theorem cnot2Fun_invol (α : BitAssignment 2) : cnot2Fun (cnot2Fun α) = α := by
  unfold cnot2Fun; funext q; fin_cases q <;> split_ifs <;>
    simp_all [Function.update, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem cnot2_eval_eq_bitPerm :
    (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval =
      bitPermUnitary ⟨cnot2Fun, cnot2Fun, cnot2Fun_invol, cnot2Fun_invol⟩ := by
  apply Subtype.ext; apply matrix_ext_ket; intro α
  rw [bitPerm_ket, ket_CNOT]
  congr 1; funext q
  rcases bit_cases (α 0) with h0 | h0 <;> fin_cases q <;> simp [cnot2Fun, Function.update, h0]

private theorem cswapPair_embed_mul_eq (bSel : ℕ)
    (rE1 : QRegister (1 + (bSel + bSel)) (1 + (bSel + bSel) + 2 + 1))
    (rE2 : QRegister 3 (1 + (bSel + bSel) + 2 + 1))
    (rE3 : QRegister 2 (1 + (bSel + bSel) + 2 + 1))
    (hrE1 : ∀ i, rE1 i = ⟨i.val, by omega⟩)
    (hrE2_0 : rE2 0 = ⟨0, by omega⟩)
    (hrE2_1 : rE2 1 = ⟨1 + (bSel + bSel), by omega⟩)
    (hrE2_2 : rE2 2 = ⟨1 + (bSel + bSel) + 1, by omega⟩)
    (hrE3_0 : rE3 0 = ⟨0, by omega⟩)
    (hrE3_1 : rE3 1 = ⟨1 + (bSel + bSel) + 2, by omega⟩) :
    (rE3.embedUnitary (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval *
      rE2.embedUnitary (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval) *
    rE1.embedUnitary (bitPermUnitary (cswapRegPerm bSel)) =
    cswapPairUnitary bSel := by
  rw [cswapCircuit3_eval_eq_bitPerm, cnot2_eval_eq_bitPerm]
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [show ((rE3.embedUnitary _ * rE2.embedUnitary _) * rE1.embedUnitary _).1 =
        (rE3.embedUnitary _).1 * (rE2.embedUnitary _).1 * (rE1.embedUnitary _).1 from rfl,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    embedUnitary_bitPermUnitary_mulVec_ket rE1,
    embedUnitary_bitPermUnitary_mulVec_ket rE2,
    embedUnitary_bitPermUnitary_mulVec_ket rE3]
  change ket _ = (bitPermUnitary _).1 *ᵥ ket γ
  rw [bitPerm_ket]; congr 1
  let δ1 := writeReg γ rE1 (cswapRegPerm bSel fun i ↦ γ (rE1 i))
  let δ2 := writeReg δ1 rE2 (cswap3Fun fun i ↦ δ1 (rE2 i))
  let δ3 := writeReg δ2 rE3 (cnot2Fun fun i ↦ δ2 (rE3 i))
  change δ3 = cswapPairFun bSel γ
  have hδ1_0 : δ1 ⟨0, by omega⟩ = γ 0 := by
    dsimp only [δ1]
    rw [show (⟨0, by omega⟩ : Fin _) = rE1 0 from (hrE1 0).symm, writeReg_apply_reg]
    change cswapRegPerm bSel (fun i ↦ γ (rE1 i)) 0 = γ 0
    simp only [cswapRegPerm, Equiv.coe_fn_mk, hrE1 0]
    split_ifs
    · change Fin.addCases (motive := fun _ ↦ ZMod 2)
        (fun i ↦ γ (rE1 (Fin.castAdd (bSel + bSel) i))) _ (Fin.castAdd (bSel + bSel) 0) = γ 0
      rw [Fin.addCases_left, hrE1]; rfl
    · dsimp only; rw [hrE1 0]; rfl
  have hδ1_m : ∀ (a : Fin bSel),
      δ1 ⟨1 + a.val, by omega⟩ = if γ 0 = 1 then γ ⟨1 + bSel + a.val, by omega⟩ else γ ⟨1 + a.val, by omega⟩ := fun a ↦ by
    dsimp only [δ1]
    rw [show (⟨1 + a.val, by omega⟩ : Fin _) = rE1 (Fin.natAdd 1 (Fin.castAdd bSel a)) from
      by rw [hrE1]; exact Fin.ext rfl, writeReg_apply_reg]
    change cswapRegPerm bSel (fun i ↦ γ (rE1 i)) (Fin.natAdd 1 (Fin.castAdd bSel a)) = _
    unfold cswapRegPerm; dsimp only [Equiv.coe_fn_mk]
    have h0e : γ (rE1 0) = γ 0 := by rw [hrE1 0]; rfl
    by_cases hc : γ 0 = 1
    · rw [ite_eq_left (h0e.trans hc), ite_eq_left hc]
      rw [Fin.addCases_right, Fin.addCases_left, hrE1]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [ite_eq_right (by rw [h0e]; exact hc), ite_eq_right hc]
  have hδ1_n : ∀ (b : Fin bSel),
      δ1 ⟨1 + bSel + b.val, by omega⟩ = if γ 0 = 1 then γ ⟨1 + b.val, by omega⟩ else γ ⟨1 + bSel + b.val, by omega⟩ := fun b ↦ by
    dsimp only [δ1]
    rw [show (⟨1 + bSel + b.val, by omega⟩ : Fin _) = rE1 (Fin.natAdd 1 (Fin.natAdd bSel b)) from
      by rw [hrE1]; apply Fin.ext; dsimp; omega, writeReg_apply_reg]
    change cswapRegPerm bSel (fun i ↦ γ (rE1 i)) (Fin.natAdd 1 (Fin.natAdd bSel b)) = _
    unfold cswapRegPerm; dsimp only [Equiv.coe_fn_mk]
    have h0e : γ (rE1 0) = γ 0 := by rw [hrE1 0]; rfl
    by_cases hc : γ 0 = 1
    · rw [ite_eq_left (h0e.trans hc), ite_eq_left hc]
      rw [Fin.addCases_right, Fin.addCases_right, hrE1]
      congr 1
    · rw [ite_eq_right (by rw [h0e]; exact hc), ite_eq_right hc]
  have hδ1_hi : ∀ idx : Fin (1 + (bSel + bSel) + 2 + 1),
      1 + (bSel + bSel) ≤ idx.val → δ1 idx = γ idx := fun idx hge ↦ by
    apply writeReg_apply_of_not_mem
    rintro ⟨j, hj⟩; rw [hrE1] at hj
    have hv := congrArg Fin.val hj; dsimp at hv; have := j.isLt; omega
  have hδ2_eq : ∀ idx, δ2 idx =
      if idx.val = 1 + (bSel + bSel) then (if γ 0 = 1 then γ ⟨1 + (bSel + bSel) + 1, by omega⟩ else γ idx)
      else if idx.val = 1 + (bSel + bSel) + 1 then (if γ 0 = 1 then γ ⟨1 + (bSel + bSel), by omega⟩ else γ idx)
      else δ1 idx := fun idx ↦ by
    dsimp only [δ2]
    have h0v : δ1 (rE2 0) = γ 0 := by rw [hrE2_0]; exact hδ1_0
    have h1v : δ1 (rE2 1) = γ ⟨1 + (bSel + bSel), by omega⟩ := by
      rw [hrE2_1]; exact hδ1_hi _ le_rfl
    have h2v : δ1 (rE2 2) = γ ⟨1 + (bSel + bSel) + 1, by omega⟩ := by
      rw [hrE2_2]; exact hδ1_hi _ (by dsimp; omega)
    by_cases h0 : idx = rE2 0
    · subst h0; rw [writeReg_apply_reg, hrE2_0]
      rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), hδ1_0]
      unfold cswap3Fun; dsimp only; by_cases hc : γ 0 = 1 <;> simp [hc, h0v, Function.update]
    · by_cases h1 : idx = rE2 1
      · subst h1; rw [writeReg_apply_reg, hrE2_1, ite_eq_left rfl]
        unfold cswap3Fun; dsimp only; by_cases hc : γ 0 = 1 <;> simp [hc, h0v, h1v, h2v, Function.update]
      · by_cases h2 : idx = rE2 2
        · subst h2; rw [writeReg_apply_reg, hrE2_2, ite_eq_right (by dsimp; omega), ite_eq_left rfl]
          unfold cswap3Fun; dsimp only; by_cases hc : γ 0 = 1 <;> simp [hc, h0v, h1v, h2v, Function.update]
        · have hnm : idx ∉ Set.range rE2.wires := by
            rintro ⟨j, hj⟩; fin_cases j
            · exact h0 hj.symm
            · exact h1 hj.symm
            · exact h2 hj.symm
          rw [writeReg_apply_of_not_mem _ _ _ _ hnm]
          rw [hrE2_1] at h1; rw [hrE2_2] at h2
          rw [ite_eq_right (fun heq ↦ h1 (Fin.ext heq)), ite_eq_right (fun heq ↦ h2 (Fin.ext heq))]
  have hδ2_0 : δ2 ⟨0, by omega⟩ = γ 0 := by
    rw [hδ2_eq, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), hδ1_0]
  have hδ3_eq : ∀ idx, δ3 idx =
      if idx.val = 1 + (bSel + bSel) + 2 then (if γ 0 = 1 then γ idx + 1 else γ idx)
      else δ2 idx := fun idx ↦ by
    dsimp only [δ3]
    have h0v : δ2 (rE3 0) = γ 0 := by rw [hrE3_0]; exact hδ2_0
    have h1v : δ2 (rE3 1) = γ ⟨1 + (bSel + bSel) + 2, by omega⟩ := by
      rw [hrE3_1, hδ2_eq, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
      exact hδ1_hi _ (by dsimp; omega)
    by_cases h0 : idx = rE3 0
    · subst h0; rw [writeReg_apply_reg, hrE3_0, ite_eq_right (by dsimp; omega)]
      unfold cnot2Fun; dsimp only
      by_cases hc : γ 0 = 1
      · simp [hc, h0v, Function.update]; exact (hδ2_0.trans hc).symm
      · simp [hc, h0v, Function.update]; exact hδ2_0.symm
    · by_cases h1 : idx = rE3 1
      · subst h1; rw [writeReg_apply_reg, hrE3_1, ite_eq_left rfl]
        unfold cnot2Fun; dsimp only
        by_cases hc : γ 0 = 1
        · simp [hc, h0v, hrE3_1, Function.update]; exact hrE3_1 ▸ h1v
        · simp [hc, h0v, hrE3_1, Function.update]; exact hrE3_1 ▸ h1v
      · have hnm : idx ∉ Set.range rE3.wires := by
          rintro ⟨j, hj⟩; fin_cases j
          · exact h0 hj.symm
          · exact h1 hj.symm
        rw [writeReg_apply_of_not_mem _ _ _ _ hnm]
        rw [hrE3_1] at h1
        rw [if_neg (fun heq ↦ h1 (Fin.ext heq))]
  funext idx; rw [hδ3_eq]
  have hi := idx.isLt
  by_cases h5 : idx.val = 1 + (bSel + bSel) + 2
  · rw [if_pos h5]; unfold cswapPairFun
    by_cases hc : γ 0 = 1
    · rw [if_pos hc, if_pos hc, if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hc, if_neg hc]
  · rw [if_neg h5, hδ2_eq]
    by_cases h3 : idx.val = 1 + (bSel + bSel)
    · rw [if_pos h3]; unfold cswapPairFun
      by_cases hc : γ 0 = 1
      · rw [if_pos hc, if_pos hc, if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          if_pos (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [if_neg hc, if_neg hc]
    · rw [if_neg h3]
      by_cases h4 : idx.val = 1 + (bSel + bSel) + 1
      · rw [if_pos h4]; unfold cswapPairFun
        by_cases hc : γ 0 = 1
        · rw [if_pos hc, if_pos hc, if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        · rw [if_neg hc, if_neg hc]
      · rw [if_neg h4]
        by_cases h0i : idx.val = 0
        · rw [show idx = ⟨0, by omega⟩ from Fin.ext h0i, hδ1_0]
          unfold cswapPairFun; split_ifs <;> simp
        · by_cases h1 : idx.val < 1 + bSel
          · have heq : idx = ⟨1 + (idx.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, hδ1_m ⟨idx.val - 1, by omega⟩]
            unfold cswapPairFun
            by_cases hc : γ 0 = 1
            · rw [if_pos hc, if_pos hc, if_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
              congr 1; apply Fin.ext; dsimp; omega
            · rw [if_neg hc, if_neg hc]
          · have heq : idx = ⟨1 + bSel + (idx.val - 1 - bSel), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, hδ1_n ⟨idx.val - 1 - bSel, by omega⟩]
            unfold cswapPairFun
            by_cases hc : γ 0 = 1
            · rw [if_pos hc, if_pos hc, if_neg (by dsimp; omega), dif_neg (by dsimp; omega),
                dif_pos (by dsimp; omega)]
              congr 1; apply Fin.ext; dsimp; omega
            · rw [if_neg hc, if_neg hc]

theorem cswapPairDyn_cleanSim {Var : Type} [DecidableEq Var] {bSel n : ℕ} (v : Var)
    (ctrl anc0 : Wire n) (rMu rNu : QRegister bSel n) (rSigma rTau rSw : Wire n)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMu)
    (h_cn : (QRegister.singleton ctrl).DisjointWires rNu)
    (h_mn : rMu.DisjointWires rNu)
    (h_ca : ctrl ≠ anc0)
    (h_ma : rMu.DisjointWires (QRegister.singleton anc0))
    (h_na : rNu.DisjointWires (QRegister.singleton anc0))
    (h_cs : ctrl ≠ rSigma) (h_ct : ctrl ≠ rTau) (h_st : rSigma ≠ rTau)
    (h_sa : rSigma ≠ anc0) (h_ta : rTau ≠ anc0)
    (h_csw : ctrl ≠ rSw)
    (h_ms : rMu.DisjointWires (QRegister.singleton rSigma))
    (h_mt : rMu.DisjointWires (QRegister.singleton rTau))
    (h_msw : rMu.DisjointWires (QRegister.singleton rSw))
    (h_ns : rNu.DisjointWires (QRegister.singleton rSigma))
    (h_nt : rNu.DisjointWires (QRegister.singleton rTau))
    (h_nsw : rNu.DisjointWires (QRegister.singleton rSw))
    (h_ssw : rSigma ≠ rSw) (h_tsw : rTau ≠ rSw) (h_swa : rSw ≠ anc0) :
    let rMN := rMu.concat rNu h_mn
    let rST := QRegister.pair rSigma rTau h_st
    let rCMN := (QRegister.singleton ctrl).concat rMN (disjoint_concat_right h_mn h_cm h_cn)
    let rCMNST := rCMN.concat rST (disjoint_concat_left _
      (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j; exact h_cs; exact h_ct)
      (disjoint_concat_left h_mn
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j; exact h_ms.ne i 0; exact h_mt.ne i 0)
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j; exact h_ns.ne i 0; exact h_nt.ne i 0)))
    let rTarget := rCMNST.concat (QRegister.singleton rSw) (disjoint_concat_left _
      (disjoint_concat_left _
        (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_csw)
        (disjoint_concat_left h_mn h_msw h_nsw))
      (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
          · exact h_ssw
          · exact h_tsw))
    CleanSim rTarget (QRegister.singleton anc0) (cswapPairUnitary bSel)
      (cswapPairDyn (Var := Var) v ctrl anc0 rMu rNu rSigma rTau rSw
        h_cm h_cn h_mn h_ca h_ma h_na h_cs h_ct h_st h_sa h_ta h_csw) := by
  intro rMN rST rCMN rCMNST rTarget
  have h1_raw := cswapRegDyn_cleanSim (Var := Var) v ctrl anc0 rMu rNu h_cm h_cn h_mn h_ca h_ma h_na
  let rE1 : QRegister (1 + (bSel + bSel)) (1 + (bSel + bSel) + 2 + 1) :=
    { wires := ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ }
  have h1_c : ∀ i, rCMN i = rTarget (rE1 i) := fun i ↦ by
    change rCMN i = (rCMNST.concat (QRegister.singleton rSw) _) (rE1 i)
    have hlt : (rE1 i).val < 1 + (bSel + bSel) + 2 := by change i.val < _; omega
    rw [show rE1 i = Fin.castAdd 1 ⟨i.val, hlt⟩ from Fin.ext rfl, QRegister.concat_apply_left]
    have hlt2 : i.val < 1 + (bSel + bSel) := i.isLt
    rw [show (⟨i.val, hlt⟩ : Fin (1 + (bSel + bSel) + 2)) = Fin.castAdd 2 i from Fin.ext rfl,
      QRegister.concat_apply_left]
  have h1 := CleanSim.ofSubTarget rE1 h1_c h1_raw
  let rCST : QRegister 3 n := QRegister.triple ctrl rSigma rTau h_cs h_ct h_st
  have h2_raw := CleanSim.ofJonesCSWAP (Var := Var) v rCST (QRegister.singleton anc0)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
        · exact h_ca
        · exact h_sa
        · exact h_ta)
    (0 : Wire 3) 1 2 0 (by decide) (by decide) (by decide)
  let rE2 : QRegister 3 (1 + (bSel + bSel) + 2 + 1) :=
    QRegister.triple ⟨0, by omega⟩ ⟨1 + (bSel + bSel), by omega⟩ ⟨1 + (bSel + bSel) + 1, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have h2_c : ∀ i, rCST i = rTarget (rE2 i) := fun i ↦ by
    fin_cases i
    · change ctrl = rTarget ⟨0, _⟩
      rw [show (⟨0, _⟩ : Fin _) = Fin.castAdd 1 (Fin.castAdd 2 (Fin.castAdd (bSel + bSel) 0)) from Fin.ext rfl]
      simp [rTarget, rCMNST, rCMN, QRegister.concat_apply_left]
    · change rSigma = rTarget ⟨1 + (bSel + bSel), _⟩
      rw [show (⟨1 + (bSel + bSel), _⟩ : Fin _) = Fin.castAdd 1 (Fin.natAdd (1 + (bSel + bSel)) 0) from Fin.ext rfl]
      simp [rTarget, rCMNST, rST, QRegister.concat_apply_left, QRegister.concat_apply_right]
    · change rTau = rTarget ⟨1 + (bSel + bSel) + 1, _⟩
      rw [show (⟨1 + (bSel + bSel) + 1, _⟩ : Fin _) = Fin.castAdd 1 (Fin.natAdd (1 + (bSel + bSel)) 1) from Fin.ext rfl]
      simp [rTarget, rCMNST, rST, QRegister.concat_apply_left, QRegister.concat_apply_right]
  have h2 := CleanSim.ofSubTarget rE2 h2_c h2_raw
  let rCSW : QRegister 2 n := QRegister.pair ctrl rSw h_csw
  have h3_raw : @CleanSim Var _ n 2 1 rCSW (QRegister.singleton anc0)
      (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval
      (.circuit (Circuit.CNOT ctrl rSw h_csw)) := by
    have hdisj_csw : rCSW.DisjointWires (QRegister.singleton anc0) := by
      rw [QRegister.disjoint_iff]; intro i j; fin_cases i
      · exact h_ca
      · exact h_swa
    have hcirc := CleanSim.ofCircuit (Var := Var) rCSW (QRegister.singleton anc0)
      hdisj_csw (Circuit.CNOT (0 : Wire 2) 1 (by decide))
    simpa [Circuit.onRegister_relocates_gate, Circuit.CNOT, rCSW] using hcirc
  let rE3 : QRegister 2 (1 + (bSel + bSel) + 2 + 1) :=
    QRegister.pair ⟨0, by omega⟩ ⟨1 + (bSel + bSel) + 2, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have h3_c : ∀ i, rCSW i = rTarget (rE3 i) := fun i ↦ by
    fin_cases i
    · change ctrl = rTarget ⟨0, _⟩
      rw [show (⟨0, _⟩ : Fin _) = Fin.castAdd 1 (Fin.castAdd 2 (Fin.castAdd (bSel + bSel) 0)) from Fin.ext rfl]
      simp [rTarget, rCMNST, rCMN, QRegister.concat_apply_left]
    · change rSw = rTarget ⟨1 + (bSel + bSel) + 2, _⟩
      rw [show (⟨1 + (bSel + bSel) + 2, _⟩ : Fin _) = Fin.natAdd (1 + (bSel + bSel) + 2) 0 from Fin.ext rfl]
      simp [rTarget, QRegister.concat_apply_right]
  have h3 := CleanSim.ofSubTarget rE3 h3_c h3_raw
  have h_ta0 : rTarget.DisjointWires (QRegister.singleton anc0) :=
    disjoint_concat_left _
      (disjoint_concat_left _
        (disjoint_concat_left _
          (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_ca)
          (disjoint_concat_left h_mn h_ma h_na))
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
            · exact h_sa
            · exact h_ta))
      (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_swa)
  have hseq := CleanSim.seq h_ta0 h1 (CleanSim.seq h_ta0 h2 h3)
  have hU_eq := cswapPair_embed_mul_eq bSel rE1 rE2 rE3
    (fun i ↦ rfl) rfl rfl rfl rfl rfl
  rwa [hU_eq] at hseq

/-! ## Section 2: `orbitalReflectDeintDyn`, Exact Counts, & Catalytic Realization -/

private theorem sum_givensChunkTCost_make' {N maxLen : ℕ} (hmax : 0 < maxLen)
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
    rw [sum_givensChunkTCost_make' hmax w ru K (rem + 1 - min (rem + 1) maxLen)
      (start + min (rem + 1) maxLen) _]
    rfl
termination_by rem _ _ => rem

/-- Controlled deinterleaved orbital reflection:
`S^{rSig} · V(rAddr)^{ctrl} · CZ(ctrl, rSys 0) · (V(rAddr)^{ctrl})ᴴ · S^{rSig}`.
Wait: note that when `ctrl = 0`, `V = 1`, `CZ = 1`, and `S^{rSig} · S^{rSig} = 1`!
Exact `T` count: `≤ 2 * (4 * N + thcSelSweepTCost w maxLen ru K hmax (N - 1))`, `0` `TOFF`. -/
noncomputable def orbitalReflectDeintDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl rSig ancS : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_ssig : (QRegister.singleton rSig).DisjointWires rSys)
    (h_csig : ctrl ≠ rSig)
    (h_sig_anc : rSig ≠ ancS)
    (h_sys_anc : rSys.DisjointWires (QRegister.singleton ancS))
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
    (angFn : ℕ → ℕ → ℤ) : DynamicCircuit Var n :=
  let chunks := makeGivensChunks N maxLen hmax 0 (N - 1) (by omega)
  let spinSw := spinSwapCondDyn (Var := Var) v rSig ancS rSys h_ssig h_sig_anc h_sys_anc
  let fwd := givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    angFn true chunks
  let cz : DynamicCircuit Var n :=
    .circuit (czCirc ctrl (rSys ⟨0, by omega⟩) (by simpa [QRegister.singleton_apply] using h_sc.ne 0 ⟨0, by omega⟩))
  let rev := givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    angFn false chunks.reverse
  .seq spinSw (.seq rev (.seq cz (.seq fwd spinSw)))

theorem count_T_orbitalReflectDeintDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl rSig ancS : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    h_sc h_ssig h_csig h_sig_anc h_sys_anc
    h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    (angFn : ℕ → ℕ → ℤ) :
    (orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
      rSys ctrl rSig ancS rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_ssig h_csig h_sig_anc h_sys_anc
      h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      angFn).count PrimitiveGate.T ≤
    2 * (4 * N + thcSelSweepTCost w maxLen ru K hmax (N - 1)) := by
  have hS_t := count_T_spinSwapCondDyn (Var := Var) v rSig ancS rSys h_ssig h_sig_anc h_sys_anc
  unfold orbitalReflectDeintDyn
  dsimp only
  simp only [DynamicCircuit.count, hS_t, count_T_czCirc, zero_add]
  have hf := count_T_givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    angFn true (makeGivensChunks N maxLen hmax 0 (N - 1) (by omega))
  have hr := count_T_givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    angFn false (makeGivensChunks N maxLen hmax 0 (N - 1) (by omega)).reverse
  rw [List.map_reverse, List.sum_reverse] at hr
  rw [sum_givensChunkTCost_make' hmax w ru K (N - 1) 0 (by omega)] at hf hr
  have hsum : ∀ a b S : ℕ, a ≤ S → b ≤ S →
      4 * N + (a + (b + 4 * N)) ≤ 2 * (4 * N + S) := fun _ _ _ ha hb ↦ by omega
  exact hsum _ _ _ hr hf

theorem count_TOFF_orbitalReflectDeintDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl rSig ancS : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    h_sc h_ssig h_csig h_sig_anc h_sys_anc
    h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    (angFn : ℕ → ℕ → ℤ) :
    (orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
      rSys ctrl rSig ancS rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_ssig h_csig h_sig_anc h_sys_anc
      h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      angFn).count PrimitiveGate.TOFF = 0 := by
  have hS_o := count_TOFF_spinSwapCondDyn (Var := Var) v rSig ancS rSys h_ssig h_sig_anc h_sys_anc
  have hcz_o : (czCirc ctrl (rSys ⟨0, by omega⟩)
      (by simpa [QRegister.singleton_apply] using h_sc.ne 0 ⟨0, by omega⟩)).count PrimitiveGate.TOFF = 0 :=
    count_TOFF_czCirc ..
  unfold orbitalReflectDeintDyn
  dsimp only
  simp only [DynamicCircuit.count, hS_o, hcz_o, count_TOFF_givensSweepChunksDyn, add_zero]

/-! ## Section 3: Exact `orbitalReflectDeintDyn_cat` -/

private theorem blockDiagUnitary_mulVec_ket {k m : ℕ}
    (f : BitAssignment m → Unitary (2 ^ k)) (γ : BitAssignment (k + m)) :
    (blockDiagUnitary f).1 *ᵥ ket γ =
      (QRegister.block 0 k (by omega) : QRegister k (k + m)).embedMatrix
        (f (fun j : Fin m ↦ γ (Fin.natAdd k j))).1 *ᵥ ket γ := by
  let rBlk : QRegister k (k + m) := QRegister.block 0 k (by omega)
  let sγ : BitAssignment m := fun j ↦ γ (Fin.natAdd k j)
  let α : BitAssignment k := fun i ↦ γ (Fin.castAdd m i)
  have hket_eq : ∀ col : Fin (2 ^ (k + m)), ket γ col =
      if col = (basisBits (k + m)).symm γ then 1 else 0 := fun col ↦ by
    simp [ket, Pi.single_apply, eq_comm]
  have hcol : ∀ row : Fin (2 ^ (k + m)),
      ((blockDiagUnitary f).1 *ᵥ ket γ) row =
      (rBlk.embedMatrix (f sγ).1 *ᵥ ket γ) row := fun row ↦ by
    change (∑ col : Fin (2 ^ (k + m)), (blockDiagUnitary f).1 row col * ket γ col) =
      (∑ col : Fin (2 ^ (k + m)), rBlk.embedMatrix (f sγ).1 row col * ket γ col)
    have hL_sum : ∑ col : Fin (2 ^ (k + m)), (blockDiagUnitary f).1 row col * ket γ col =
        (blockDiagUnitary f).1 row ((basisBits (k + m)).symm γ) := by
      simp_rw [hket_eq, mul_ite, mul_one, mul_zero]; simp
    have hR_sum : (∑ col : Fin (2 ^ (k + m)), rBlk.embedMatrix (f sγ).1 row col * ket γ col) =
        rBlk.embedMatrix (f sγ).1 row ((basisBits (k + m)).symm γ) := by
      simp_rw [hket_eq, mul_ite, mul_one, mul_zero]; simp
    rw [hL_sum, hR_sum]
    change blockDiagMat (fun a ↦ (f a).1) row ((basisBits (k + m)).symm γ) =
      rBlk.embedMatrix (f sγ).1 row ((basisBits (k + m)).symm γ)
    unfold blockDiagMat
    dsimp only
    rw [Equiv.apply_symm_apply]
    let r := basisBits (k + m) row
    by_cases hhi : (fun j : Fin m ↦ r (Fin.natAdd k j)) = sγ
    · rw [if_pos hhi]
      have hR := congrFun (embedMatrix_mulVec_ket rBlk (f sγ).1 γ) row
      have hR' : rBlk.embedMatrix (f sγ).1 row ((basisBits (k + m)).symm γ) =
          (rBlk.embedMatrix (f sγ).1 *ᵥ ket γ) row := by
        rw [← hR_sum]; rfl
      rw [hR', hR, Finset.sum_apply]
      have hmatch : ∀ l : Fin (2 ^ k),
          ket (writeReg γ rBlk (basisBits k l)) row =
          if l = (basisBits k).symm (fun i : Fin k ↦ r (Fin.castAdd m i)) then 1 else 0 := fun l ↦ by
        simp only [ket, Pi.single_apply]
        by_cases hl : l = (basisBits k).symm (fun i : Fin k ↦ r (Fin.castAdd m i))
        · rw [if_pos hl, if_pos]
          apply (basisBits (k + m)).injective
          rw [Equiv.apply_symm_apply]; funext idx
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · have hidx : Fin.castAdd m i = rBlk i := Fin.ext (by simp [rBlk])
            rw [hidx, writeReg_apply_reg, hl, Equiv.apply_symm_apply, ← hidx]
          · have hnm : Fin.natAdd k j ∉ Set.range rBlk.wires := by
              rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [rBlk, Fin.val_natAdd] at this; omega
            rw [writeReg_apply_of_not_mem _ _ _ _ hnm]
            exact congrFun hhi j
        · rw [if_neg hl, if_neg]
          intro heq; apply hl
          apply (basisBits k).injective; rw [Equiv.apply_symm_apply]
          have hr_eq := congrArg (basisBits (k + m)) heq
          rw [Equiv.apply_symm_apply] at hr_eq
          funext i
          have h1 := congrFun hr_eq (Fin.castAdd m i)
          have hidx : Fin.castAdd m i = rBlk i := Fin.ext (by simp [rBlk])
          rw [hidx, writeReg_apply_reg] at h1
          exact (hidx ▸ h1).symm
      simp only [Pi.smul_apply, smul_eq_mul, hmatch, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hloc : localIdx rBlk γ = (basisBits k).symm α := by
        apply (basisBits k).injective; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; funext i
        change γ (rBlk i) = γ (Fin.castAdd m i)
        congr 1; exact Fin.ext (by simp [rBlk])
      rw [hloc]
    · rw [if_neg hhi]
      have hR := congrFun (embedMatrix_mulVec_ket rBlk (f sγ).1 γ) row
      have hR' : rBlk.embedMatrix (f sγ).1 row ((basisBits (k + m)).symm γ) =
          (rBlk.embedMatrix (f sγ).1 *ᵥ ket γ) row := by
        rw [← hR_sum]; rfl
      rw [hR', hR, Finset.sum_apply]; symm
      apply Finset.sum_eq_zero; intro l _
      simp only [Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply]
      rw [if_neg]; · simp
      intro heq; apply hhi; funext j
      have hr_eq := congrArg (basisBits (k + m)) heq
      rw [Equiv.apply_symm_apply] at hr_eq
      have h1 := congrFun hr_eq (Fin.natAdd k j)
      have hnm : Fin.natAdd k j ∉ Set.range rBlk.wires := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [rBlk, Fin.val_natAdd] at this; omega
      rw [writeReg_apply_of_not_mem _ _ _ _ hnm] at h1
      exact h1
  exact funext hcol

private def spinSwapFun (N : ℕ) (β : BitAssignment (2 * N)) : BitAssignment (2 * N) := fun q ↦
  if hq : q.val < N then β ⟨N + q.val, by omega⟩
  else if hq2 : N ≤ q.val ∧ q.val < N + N then β ⟨q.val - N, by omega⟩
  else β q

private theorem spinSwapFun_invol (N : ℕ) (β : BitAssignment (2 * N)) :
    spinSwapFun N (spinSwapFun N β) = β := by
  funext q; dsimp only [spinSwapFun]
  by_cases hq : q.val < N
  · rw [dif_pos hq, dif_neg (show ¬(N + q.val < N) by omega),
      dif_pos (show N ≤ N + q.val ∧ N + q.val < N + N by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  · by_cases hq2 : N ≤ q.val ∧ q.val < N + N
    · rw [dif_neg hq, dif_pos hq2, dif_pos (show q.val - N < N by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [dif_neg hq, dif_neg hq2, dif_neg hq, dif_neg hq2]

private theorem spinSwapCirc_eq_bitPerm (N : ℕ) :
    (spinSwapCirc N N le_rfl).eval =
      bitPermUnitary ⟨spinSwapFun N, spinSwapFun N, spinSwapFun_invol N, spinSwapFun_invol N⟩ := by
  apply Subtype.ext; apply matrix_ext_ket; intro β
  rw [bitPerm_ket, ket_spinSwapCirc]
  rfl

private theorem spinSwapCond_embed_ket {N bAddr : ℕ}
    (rES : QRegister (1 + 2 * N) ((2 * N + (1 + bAddr)) + 1))
    (rEV : QRegister (2 * N + (1 + bAddr)) ((2 * N + (1 + bAddr)) + 1))
    (hrES_0 : rES 0 = Fin.natAdd (2 * N + (1 + bAddr)) 0)
    (hrES_s : ∀ q : Fin (2 * N), rES (Fin.natAdd 1 q) = Fin.castAdd 1 (Fin.castAdd (1 + bAddr) q))
    (hrEV : ∀ i, rEV i = Fin.castAdd 1 i)
    (δ : BitAssignment ((2 * N + (1 + bAddr)) + 1)) :
    let sδ : BitAssignment 1 := fun j ↦ δ (Fin.natAdd (2 * N + (1 + bAddr)) j)
    let Sδ : Unitary (2 ^ (2 * N)) := if sδ 0 = 1 then (spinSwapCirc N N le_rfl).eval else 1
    let rBlk : QRegister (2 * N) (2 * N + (1 + bAddr)) := QRegister.block 0 (2 * N) (by omega)
    (rES.embedUnitary (spinSwapCondUnitary N)).1 *ᵥ ket δ =
      rEV.embedMatrix (rBlk.embedUnitary Sδ).1 *ᵥ ket δ := by
  intro sδ Sδ rBlk
  rw [show spinSwapCondUnitary N = bitPermUnitary
    ⟨spinSwapCondFun N, spinSwapCondFun N, spinSwapCondFun_inv N, spinSwapCondFun_inv N⟩ from rfl,
    embedUnitary_bitPermUnitary_mulVec_ket rES]
  by_cases hs : sδ 0 = 1
  · have hsc : δ (rES 0) = 1 := by rw [hrES_0]; exact hs
    rw [show (rEV.embedMatrix (rBlk.embedUnitary Sδ).1) =
        (rEV.embedUnitary (rBlk.embedUnitary (spinSwapCirc N N le_rfl).eval)).1 by
      simp [Sδ, hs]]
    have hrBlk : ∀ q : Fin (2 * N), rEV (rBlk q) = Fin.castAdd 1 (Fin.castAdd (1 + bAddr) q) :=
      fun q ↦ by rw [hrEV]; congr 1; exact Fin.ext (by simp [rBlk])
    rw [spinSwapCirc_eq_bitPerm N, ← embedUnitary_regComp, embedUnitary_bitPermUnitary_mulVec_ket]
    congr 1; funext idx
    by_cases hlt : idx.val < 2 * N
    · let q : Fin (2 * N) := ⟨idx.val, hlt⟩
      have hidx1 : idx = rES (Fin.natAdd 1 q) := by
        rw [hrES_s q]; apply Fin.ext; dsimp [q]
      have hidx2 : idx = regComp rEV rBlk q := by
        change idx = rEV (rBlk q); rw [hrBlk q]
        exact Fin.ext (by simp [q])
      conv_lhs => rw [hidx1, writeReg_apply_reg]
      conv_rhs => rw [hidx2, writeReg_apply_reg]
      dsimp only [Equiv.coe_fn_mk, spinSwapCondFun, spinSwapFun]
      have hsc' : (fun i ↦ δ (rES i)) 0 = 1 := hsc
      rw [ite_eq_left hsc', dif_neg (by dsimp; omega)]
      by_cases hqN : q.val < N
      · rw [dif_pos (by dsimp; omega), dif_pos hqN]
        have h1 : (⟨1 + N + ((Fin.natAdd 1 q).val - 1), by simp [Fin.val_natAdd]; omega⟩ : Fin (1 + 2 * N)) =
            Fin.natAdd 1 ⟨N + q.val, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd, add_assoc])
        rw [h1, hrES_s ⟨N + q.val, by omega⟩]
        exact congrArg δ (hrBlk ⟨N + q.val, by omega⟩).symm
      · rw [dif_neg (by dsimp; omega), dif_neg hqN,
          dif_pos (show N ≤ q.val ∧ q.val < N + N by omega)]
        have h1 : (⟨1 + ((Fin.natAdd 1 q).val - 1 - N), by omega⟩ : Fin (1 + 2 * N)) =
            Fin.natAdd 1 ⟨q.val - N, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd])
        rw [h1, hrES_s ⟨q.val - N, by omega⟩]
        exact congrArg δ (hrBlk ⟨q.val - N, by omega⟩).symm
    · by_cases hlast : idx = rES 0
      · rw [hlast, writeReg_apply_reg]
        have hnm2 : rES 0 ∉ Set.range (regComp rEV rBlk).wires := by
          rintro ⟨q, hq⟩; change rEV (rBlk q) = rES 0 at hq
          rw [hrBlk q, hrES_0] at hq
          have := congrArg Fin.val hq; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega
        rw [writeReg_apply_of_not_mem _ _ _ _ hnm2]
        dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
        have hsc' : (fun i ↦ δ (rES i)) 0 = 1 := hsc
        rw [ite_eq_left hsc']
        simp only [Fin.val_zero, ↓reduceDIte]
      · have hnm1 : idx ∉ Set.range rES.wires := by
          rintro ⟨j, hj⟩
          refine Fin.addCases (fun i0 h ↦ by
            cases Subsingleton.elim i0 0; exact hlast h.symm)
            (fun q h ↦ by
              rw [hrES_s q] at h; have := congrArg Fin.val h
              simp [Fin.val_castAdd] at this; omega) j hj
        have hnm2 : idx ∉ Set.range (regComp rEV rBlk).wires := by
          rintro ⟨q, hq⟩; change rEV (rBlk q) = idx at hq
          rw [hrBlk q] at hq; have := congrArg Fin.val hq
          simp [Fin.val_castAdd] at this; omega
        rw [writeReg_apply_of_not_mem _ _ _ _ hnm1, writeReg_apply_of_not_mem _ _ _ _ hnm2]
  · have hsc : δ (rES 0) ≠ 1 := by rw [hrES_0]; exact hs
    rw [show (rEV.embedMatrix (rBlk.embedUnitary Sδ).1) = 1 by
      simp [Sδ, hs, QRegister.embedMatrix_one]]
    rw [Matrix.one_mulVec]; congr 1; funext idx
    by_cases hm : idx ∈ Set.range rES.wires
    · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
      dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
      have hsc' : (fun i ↦ δ (rES i)) 0 ≠ 1 := hsc
      rw [ite_eq_right hsc']
    · exact writeReg_apply_of_not_mem _ _ _ _ hm

private theorem orbitalReflect_mul_eq {N : ℕ} (hN : 0 < N) (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ)
    (rES : QRegister (1 + 2 * N) ((2 * N + (1 + bAddr)) + 1))
    (rEV : QRegister (2 * N + (1 + bAddr)) ((2 * N + (1 + bAddr)) + 1))
    (rEZ : QRegister 2 ((2 * N + (1 + bAddr)) + 1))
    (hrES_0 : rES 0 = Fin.natAdd (2 * N + (1 + bAddr)) 0)
    (hrES_s : ∀ q : Fin (2 * N), rES (Fin.natAdd 1 q) = Fin.castAdd 1 (Fin.castAdd (1 + bAddr) q))
    (hrEV : ∀ i, rEV i = Fin.castAdd 1 i)
    (hrEZ_0 : rEZ 0 = Fin.castAdd 1 (Fin.castAdd (1 + bAddr) ⟨0, by omega⟩))
    (hrEZ_1 : rEZ 1 = Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0))) :
    let S := rES.embedUnitary (spinSwapCondUnitary N)
    let V := rEV.embedUnitary (ctrlGivensSweepUnitary hN w bAddr K angFn)
    let Z := rEZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval
    S * (V * (Z * (star V * S))) = orbitalReflectDeintUnitary hN w bAddr K angFn := by
  intro S V Z
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  let sγ : BitAssignment 1 := fun j ↦ γ (Fin.natAdd (2 * N + (1 + bAddr)) j)
  let Sγ : Unitary (2 ^ (2 * N)) := if sγ 0 = 1 then (spinSwapCirc N N le_rfl).eval else 1
  let rBlk : QRegister (2 * N) (2 * N + (1 + bAddr)) := QRegister.block 0 (2 * N) (by omega)
  let rZ : QRegister 2 (2 * N + (1 + bAddr)) :=
    QRegister.pair (Fin.castAdd (1 + bAddr) ⟨0, by omega⟩)
      (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0))
      (by intro h; have := congrArg Fin.val h
          simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)
  let Z0 := rZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval
  let V0 := ctrlGivensSweepUnitary hN w bAddr K angFn
  have hS_ket := fun δ ↦ spinSwapCond_embed_ket rES rEV hrES_0 hrES_s hrEV δ
  have hZ_eq : Z = rEV.embedUnitary Z0 := by
    have hrc : regComp rEV rZ = rEZ := by
      ext i; fin_cases i
      · exact congrArg Fin.val (by change rEV (rZ 0) = rEZ 0; rw [hrEV, hrEZ_0]; rfl)
      · exact congrArg Fin.val (by change rEV (rZ 1) = rEZ 1; rw [hrEV, hrEZ_1]; rfl)
    rw [show Z = rEZ.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval from rfl,
      ← hrc, embedUnitary_regComp]
  have hcomm_S : ∀ (W : Unitary (2 ^ (2 * N + (1 + bAddr)))),
      S.1 *ᵥ (rEV.embedMatrix W.1 *ᵥ ket γ) =
      rEV.embedMatrix (rBlk.embedUnitary Sγ * W).1 *ᵥ ket γ := fun W ↦ by
    have hfix : ∀ (β : BitAssignment (2 * N + (1 + bAddr))),
        (fun j ↦ writeReg γ rEV β (Fin.natAdd (2 * N + (1 + bAddr)) j)) = sγ := fun β ↦ by
      funext j; apply writeReg_apply_of_not_mem; rintro ⟨i, hi⟩
      rw [hrEV] at hi; have := congrArg Fin.val hi
      simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    rw [embedMatrix_mulVec_ket, Matrix.mulVec_sum]
    have hRHS : rEV.embedMatrix (rBlk.embedUnitary Sγ * W).1 *ᵥ ket γ =
        ∑ l, W.1 l (localIdx rEV γ) •
          (rEV.embedMatrix (rBlk.embedUnitary Sγ).1 *ᵥ ket (writeReg γ rEV (basisBits _ l))) := by
      rw [show (rEV.embedMatrix (rBlk.embedUnitary Sγ * W).1) =
            rEV.embedMatrix (rBlk.embedUnitary Sγ).1 * rEV.embedMatrix W.1 by
        rw [← QRegister.embedMatrix_mul]; rfl]
      rw [← Matrix.mulVec_mulVec, embedMatrix_mulVec_ket, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Matrix.mulVec_smul ..
    rw [hRHS]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, hS_ket]
    congr 1
    have hsg0 : writeReg γ rEV (basisBits (2 * N + (1 + bAddr)) l)
        (Fin.natAdd (2 * N + (1 + bAddr)) 0) = sγ 0 := congrFun (hfix (basisBits _ l)) 0
    have hif_eq : (if (fun j : Fin 1 ↦ writeReg γ rEV (basisBits (2 * N + (1 + bAddr)) l)
          (Fin.natAdd (2 * N + (1 + bAddr)) j)) 0 = 1
        then (spinSwapCirc N N le_rfl).eval else 1) = Sγ := by
      dsimp only [Sγ]
      by_cases h1 : sγ 0 = 1
      · rw [ite_eq_left (hsg0.trans h1), ite_eq_left h1]
      · rw [ite_eq_right (by rw [hsg0]; exact h1), ite_eq_right h1]
    exact congrArg (fun U ↦ rEV.embedMatrix (rBlk.embedUnitary U).1 *ᵥ
      ket (writeReg γ rEV (basisBits (2 * N + (1 + bAddr)) l))) hif_eq
  have hL : (S * (V * (Z * (star V * S)))).1 *ᵥ ket γ =
      rEV.embedMatrix (rBlk.embedUnitary Sγ * (V0 * (Z0 * (star V0 * rBlk.embedUnitary Sγ)))).1 *ᵥ ket γ := by
    have h1 : (S * (V * (Z * (star V * S)))).1 *ᵥ ket γ =
        S.1 *ᵥ (V.1 *ᵥ (Z.1 *ᵥ ((star V).1 *ᵥ (S.1 *ᵥ ket γ)))) := by
      have hm : ∀ (A B : Unitary (2 ^ (2 * N + (1 + bAddr) + 1))), (A * B).1 = A.1 * B.1 :=
        fun _ _ ↦ rfl
      rw [hm, hm, hm, hm]
      simp only [← Matrix.mulVec_mulVec]
    rw [h1, hS_ket γ]
    have hstarV : (star V).1 = rEV.embedMatrix (star V0).1 := by
      change (rEV.embedUnitary V0).1ᴴ = rEV.embedMatrix V0.1ᴴ
      rw [QRegister.embedUnitary_val, QRegister.embedMatrix_conjTranspose]
    have hmul_e : ∀ (A B : Unitary (2 ^ (2 * N + (1 + bAddr)))) (v : Fin _ → ℂ),
        rEV.embedMatrix A.1 *ᵥ (rEV.embedMatrix B.1 *ᵥ v) = rEV.embedMatrix (A * B).1 *ᵥ v :=
      fun A B v ↦ by rw [Matrix.mulVec_mulVec, ← QRegister.embedMatrix_mul]; rfl
    rw [hstarV, hmul_e (star V0) (rBlk.embedUnitary Sγ),
      hZ_eq, show (rEV.embedUnitary Z0).1 = rEV.embedMatrix Z0.1 from rfl, hmul_e Z0,
      show V.1 = rEV.embedMatrix V0.1 from rfl, hmul_e V0]
    exact hcomm_S (V0 * (Z0 * (star V0 * rBlk.embedUnitary Sγ)))
  have hrEV_eq : rEV = QRegister.block 0 (2 * N + (1 + bAddr)) (by omega) := by
    ext i; rw [hrEV]; simp [QRegister.block]
  have hbd := blockDiagUnitary_mulVec_ket (fun s : BitAssignment 1 ↦
    let S_s : Unitary (2 ^ (2 * N)) :=
      if s 0 = 1 then (spinSwapCirc N N le_rfl).eval else 1
    let S_full : Unitary (2 ^ (2 * N + (1 + bAddr))) := rBlk.embedUnitary S_s
    S_full * (V0 * (Z0 * (star V0 * S_full)))) γ
  rw [← hrEV_eq] at hbd
  exact hL.trans hbd.symm

private theorem cz_cleanSim_symm {Var : Type} [DecidableEq Var] {n m : ℕ}
    (a b : Wire n) (hab : a ≠ b) (rScr : QRegister m n)
    (hdisj : (QRegister.pair a b hab).DisjointWires rScr) :
    CleanSim (Var := Var) (QRegister.pair b a hab.symm) rScr
      (czCirc (0 : Wire 2) 1 (by decide)).eval
      (.circuit (czCirc a b hab)) := by
  have hdisj' : (QRegister.pair b a hab.symm).DisjointWires rScr := by
    rw [QRegister.disjoint_iff]; intro i j; fin_cases i
    · exact hdisj.ne 1 j
    · exact hdisj.ne 0 j
  have hsw : ∀ (p q : Wire n) (hpq : p ≠ q),
      (czCirc (0 : Wire 2) 1 (by decide)).onRegister (QRegister.pair p q hpq) = czCirc p q hpq := by
    intro p q hpq
    simp only [czCirc, Circuit.H, Circuit.CNOT, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    have hp0 : (QRegister.pair p q hpq).compose (QRegister.singleton 1) = QRegister.singleton q := by
      ext j; fin_cases j; rfl
    have hp1 : (QRegister.pair p q hpq).compose (QRegister.pair (0 : Wire 2) 1 (by decide)) =
        QRegister.pair p q hpq := by
      ext j; fin_cases j <;> rfl
    rw [hp0, hp1]
  refine CleanSim.ofCircuit_eq (Var := Var) (QRegister.pair b a hab.symm) rScr hdisj'
    (czCirc a b hab) (czCirc (0 : Wire 2) 1 (by decide)).eval (matrix_ext_ket fun β ↦ ?_)
  have h1 : (czCirc a b hab).eval.1 *ᵥ ket β =
      (if β a = 1 ∧ β b = 1 then (-1 : ℂ) else 1) • ket β := ket_czCirc a b hab β
  have h2 : (czCirc b a hab.symm).eval.1 *ᵥ ket β =
      (if β b = 1 ∧ β a = 1 then (-1 : ℂ) else 1) • ket β := ket_czCirc b a hab.symm β
  have h3 : ((QRegister.pair b a hab.symm).embedUnitary
      (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ ket β =
      (czCirc b a hab.symm).eval.1 *ᵥ ket β := by
    have hev := congrArg (fun c : Circuit n ↦ c.eval.1 *ᵥ ket β) (hsw b a hab.symm)
    rw [Circuit.eval_onRegister] at hev
    exact hev
  rw [h1, h3, h2]; simp only [and_comm]

/-- Exact catalytic realization of `orbitalReflectDeintUnitary` using clean scratch
`rAngBuf ⊕ rMask ⊕ rAncG ⊕ rAncQ` and catalyst `rCat`, with `ancS = rMask ⟨0, hw_pos⟩`! -/
theorem orbitalReflectDeintDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw_pos : 0 < w) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl rSig : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_ssig : (QRegister.singleton rSig).DisjointWires rSys)
    (h_csig : ctrl ≠ rSig)
    (h_asig : rAddr.DisjointWires (QRegister.singleton rSig))
    (h_bsig : rAngBuf.DisjointWires (QRegister.singleton rSig))
    (h_msig : rMask.DisjointWires (QRegister.singleton rSig))
    (h_catsig : rCat.DisjointWires (QRegister.singleton rSig))
    (h_agsig : rAncG.DisjointWires (QRegister.singleton rSig))
    (h_aqsig : rAncQ.DisjointWires (QRegister.singleton rSig))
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
    (angFn : ℕ → ℕ → ℤ) :
    let ancS := rMask ⟨0, hw_pos⟩
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let h_ks : rKeep.DisjointWires (QRegister.singleton rSig) :=
      disjoint_concat_left _ h_ssig.symm
        (disjoint_concat_left h_ca
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_csig)
          h_asig)
    let rTarget := rKeep.concat (QRegister.singleton rSig) h_ks
    let rScrInner := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let h_bs : rAngBuf.DisjointWires rScrInner :=
      disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)
    let rScr := rAngBuf.concat rScrInner h_bs
    let h_sc_cat : rScr.DisjointWires rCat :=
      disjoint_concat_left h_bs h_bcat
        (disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm))
    let h_k_sc : rKeep.DisjointWires rScr :=
      disjoint_concat_right h_bs
        (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
        (disjoint_concat_left _
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
          (disjoint_concat_left h_ca
            (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
            (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
    let h_t_all : rTarget.DisjointWires (rScr.concat rCat h_sc_cat) :=
      disjoint_concat_right h_sc_cat
        (disjoint_concat_left h_ks h_k_sc
          (disjoint_concat_right h_bs h_bsig.symm
            (disjoint_concat_right _ h_msig.symm
              (disjoint_concat_right h_agaq h_agsig.symm h_aqsig.symm))))
        (disjoint_concat_left h_ks
          (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat))
          h_catsig.symm)
    RealizesCatalyticSubroutine rTarget rScr rCat h_sc_cat h_t_all
      (orbitalReflectDeintUnitary hN w (ru + bPh) K angFn)
      (orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
        rSys ctrl rSig ancS rAddr rAngBuf rMask rCat rAncG rAncQ
        h_sc h_ssig h_csig
        (h_msig.ne ⟨0, hw_pos⟩ 0).symm
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_sm.ne i ⟨0, hw_pos⟩)
        h_sa h_sb h_sm h_scat h_sag h_saq
        h_ca h_cb h_cm h_ccat h_cag h_caq
        h_ab h_am h_acat h_aag h_aaq
        h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
        angFn).compile := by
  intro ancS rCA rKeep h_ks rTarget rScrInner h_bs rScr h_sc_cat h_k_sc h_t_all
  have h_sa_s : rSys.DisjointWires (QRegister.singleton ancS) := by
    rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_sm.ne i ⟨0, hw_pos⟩
  have h_sig_a : rSig ≠ ancS := (h_msig.ne ⟨0, hw_pos⟩ 0).symm
  let rES : QRegister (1 + 2 * N) ((2 * N + (1 + (ru + bPh))) + 1) :=
    { wires := ⟨Fin.addCases
        (fun _ ↦ Fin.natAdd (2 * N + (1 + (ru + bPh))) 0)
        (fun q ↦ Fin.castAdd 1 (Fin.castAdd (1 + (ru + bPh)) q)),
      by
        intro a b hab
        refine Fin.addCases (fun a0 ↦ Fin.addCases (fun b0 h ↦ ?_) (fun b1 h ↦ ?_) b)
          (fun a1 ↦ Fin.addCases (fun b0 h ↦ ?_) (fun b1 h ↦ ?_) b) a hab
        · cases Subsingleton.elim a0 0; cases Subsingleton.elim b0 0; rfl
        · dsimp only at h; rw [Fin.addCases_left, Fin.addCases_right] at h
          have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        · dsimp only at h; rw [Fin.addCases_right, Fin.addCases_left] at h
          have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        · dsimp only at h; rw [Fin.addCases_right, Fin.addCases_right] at h
          have := congrArg Fin.val h; simp [Fin.val_castAdd] at this
          exact congrArg (Fin.natAdd 1) (Fin.ext this)⟩ }
  have hES_comp : ∀ i, ((QRegister.singleton rSig).concat rSys h_ssig) i = rTarget (rES i) := fun i ↦
    Fin.addCases
      (fun i0 ↦ by
        cases Subsingleton.elim i0 0
        rw [QRegister.concat_apply_left]
        change rSig = rTarget (Fin.addCases _ _ (Fin.castAdd (2 * N) 0))
        rw [Fin.addCases_left, QRegister.concat_apply_right]; rfl)
      (fun q ↦ by
        rw [QRegister.concat_apply_right]
        change rSys q = rTarget (Fin.addCases _ _ (Fin.natAdd 1 q))
        rw [Fin.addCases_right, QRegister.concat_apply_left, QRegister.concat_apply_left]) i
  have hsw_raw := spinSwapCondDyn_cleanSim (Var := Var) v rSig ancS rSys h_ssig h_sig_a h_sa_s
  have hsw_sub : ((QRegister.singleton rSig).concat rSys h_ssig).DisjointWires rScr :=
    disjoint_concat_right h_bs
      (disjoint_concat_left h_ssig h_bsig.symm h_sb)
      (disjoint_concat_left h_ssig
        (disjoint_concat_right _ h_msig.symm (disjoint_concat_right h_agaq h_agsig.symm h_aqsig.symm))
        (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq)))
  have hsw_scr := CleanSim.ofSubScratch hsw_sub
    (fun i : Fin 1 ↦ by
      refine ⟨Fin.natAdd (maxLen * w) (Fin.castAdd ((w - 1) + (ru + bPh)) ⟨0, hw_pos⟩), ?_⟩
      change ancS = rScr _
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left])
    hsw_raw
  have hsw_all : ((QRegister.singleton rSig).concat rSys h_ssig).DisjointWires
      (rScr.concat rCat h_sc_cat) :=
    disjoint_concat_right h_sc_cat hsw_sub
      (disjoint_concat_left h_ssig h_catsig.symm h_scat)
  have hsw_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all) rES hES_comp
    (RealizesCatalyticSubroutine.ofCleanSim _ rScr rCat h_sc_cat hsw_all _ _ hsw_scr)
  let rEV : QRegister (2 * N + (1 + (ru + bPh))) ((2 * N + (1 + (ru + bPh))) + 1) :=
    QRegister.block 0 (2 * N + (1 + (ru + bPh))) (by omega)
  have hEV_comp : ∀ i, rKeep i = rTarget (rEV i) := fun i ↦ by
    change rKeep i = (rKeep.concat (QRegister.singleton rSig) h_ks) (QRegister.block 0 _ _ i)
    have : (QRegister.block 0 (2 * N + (1 + (ru + bPh))) (by omega) i) = Fin.castAdd 1 i :=
      Fin.ext (by simp [QRegister.block])
    rw [this, QRegister.concat_apply_left]
  let chunks := makeGivensChunks N maxLen hmax 0 (N - 1) (by omega)
  have hfwd_raw := givensSweepChunksDyn_cat (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    angFn true chunks
  rw [givensChunksUnitary_make_eq_sweep hN hmax w (ru + bPh) K angFn] at hfwd_raw
  have hfwd := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all) rEV hEV_comp hfwd_raw
  have hrev_raw := givensSweepChunksDyn_cat (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
    angFn false chunks.reverse
  rw [givensChunksUnitary_rev_inv, givensChunksUnitary_make_eq_sweep hN hmax w (ru + bPh) K angFn] at hrev_raw
  have hrev := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all) rEV hEV_comp hrev_raw
  have hcs_0 : ctrl ≠ rSys ⟨0, by omega⟩ := by
    simpa [QRegister.singleton_apply] using h_sc.ne 0 ⟨0, by omega⟩
  let rEZ : QRegister 2 ((2 * N + (1 + (ru + bPh))) + 1) :=
    QRegister.pair (Fin.castAdd 1 (Fin.castAdd (1 + (ru + bPh)) ⟨0, by omega⟩))
      (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd (ru + bPh) 0)))
      (by intro h; have := congrArg Fin.val h
          simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)
  have hEZ_comp : ∀ i, (QRegister.pair (rSys ⟨0, by omega⟩) ctrl hcs_0.symm) i = rTarget (rEZ i) :=
    fun i ↦ by
      fin_cases i
      · change rSys ⟨0, by omega⟩ = rTarget (Fin.castAdd 1 (Fin.castAdd (1 + (ru + bPh)) ⟨0, by omega⟩))
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
      · change ctrl = rTarget (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd (ru + bPh) 0)))
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl
  have hcz_raw' := cz_cleanSim_symm (Var := Var) ctrl (rSys ⟨0, by omega⟩) hcs_0 rScr
    (by
      rw [QRegister.disjoint_iff]; intro i j; fin_cases i
      · change ctrl ≠ rScr j
        exact (disjoint_concat_right h_bs h_cb
          (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))).ne 0 j
      · change rSys ⟨0, by omega⟩ ≠ rScr j
        exact (disjoint_concat_right h_bs h_sb
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))).ne ⟨0, by omega⟩ j)
  have hcz_all : (QRegister.pair (rSys ⟨0, by omega⟩) ctrl hcs_0.symm).DisjointWires
      (rScr.concat rCat h_sc_cat) := by
    rw [QRegister.disjoint_iff]; intro i j; fin_cases i
    · change rSys ⟨0, by omega⟩ ≠ (rScr.concat rCat h_sc_cat) j
      exact (disjoint_concat_right h_sc_cat
        (disjoint_concat_right h_bs h_sb
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq)))
        h_scat).ne ⟨0, by omega⟩ j
    · change ctrl ≠ (rScr.concat rCat h_sc_cat) j
      exact (disjoint_concat_right h_sc_cat
        (disjoint_concat_right h_bs h_cb
          (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq)))
        h_ccat).ne 0 j
  have hcz_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all) rEZ hEZ_comp
    (RealizesCatalyticSubroutine.ofCleanSim _ rScr rCat h_sc_cat hcz_all _ _ hcz_raw')
  have h4 := RealizesCatalyticSubroutine.seq hfwd hsw_cat
  have h3 := RealizesCatalyticSubroutine.seq hcz_cat h4
  have h2 := RealizesCatalyticSubroutine.seq hrev h3
  have h1 := RealizesCatalyticSubroutine.seq hsw_cat h2
  have hES_0 : rES 0 = Fin.natAdd (2 * N + (1 + (ru + bPh))) 0 :=
    rTarget.wires.injective ((hES_comp 0).symm.trans (by
      change rSig = rTarget (Fin.natAdd (2 * N + (1 + (ru + bPh))) 0)
      rw [QRegister.concat_apply_right]; rfl))
  have hES_s : ∀ q : Fin (2 * N), rES (Fin.natAdd 1 q) = Fin.castAdd 1 (Fin.castAdd (1 + (ru + bPh)) q) :=
    fun q ↦ rTarget.wires.injective ((hES_comp (Fin.natAdd 1 q)).symm.trans (by
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left, QRegister.concat_apply_left]))
  have hstar_e : rEV.embedUnitary (star (ctrlGivensSweepUnitary hN w (ru + bPh) K angFn)) =
      star (rEV.embedUnitary (ctrlGivensSweepUnitary hN w (ru + bPh) K angFn)) :=
    Subtype.ext (QRegister.embedMatrix_conjTranspose rEV _)
  have hU_eq := orbitalReflect_mul_eq hN w (ru + bPh) K angFn rES rEV rEZ
    hES_0 hES_s
    (fun i ↦ Fin.ext (by simp [rEV, QRegister.block]))
    rfl rfl
  simp only [mul_assoc, hstar_e] at h1
  rwa [hU_eq] at h1

end QuantumComputation.THC
