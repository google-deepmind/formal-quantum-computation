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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectDone

/-!
# Exact Catalytic Correctness of `thcSelectDyn` (`thcSelectDyn_cat`)

Wires `SelectDone.thcSelectDyn` directly to `SelectFinal.thcSelectUnitary` using
`SelectTop.RealizesCatalyticSubroutine.andBracket`, `SelectWire.orbitalReflectDeintDyn_cat`,
and `SelectWire.cswapPairDyn_cleanSim`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Generic Helpers -/

private theorem embedUnitary_mul_ket {n k : ℕ} (r : QRegister k n)
    (A B : Unitary (2 ^ k)) (v : Fin (2 ^ n) → ℂ) :
    (r.embedUnitary A).1 *ᵥ ((r.embedUnitary B).1 *ᵥ v) =
      (r.embedUnitary (A * B)).1 *ᵥ v := by
  rw [Matrix.mulVec_mulVec, QRegister.embedUnitary_val, QRegister.embedUnitary_val,
    QRegister.embedUnitary_val, ← QRegister.embedMatrix_mul]
  rfl

private theorem embed_blockDiag_ket {n k m : ℕ} (r : QRegister (k + m) n)
    (f : BitAssignment m → Unitary (2 ^ k)) (γ : BitAssignment n) :
    let rLo : QRegister k n := regComp r (QRegister.block 0 k (by omega))
    let s : BitAssignment m := fun j ↦ γ (r (Fin.natAdd k j))
    (r.embedUnitary (blockDiagUnitary f)).1 *ᵥ ket γ =
      (rLo.embedUnitary (f s)).1 *ᵥ ket γ := by
  intro rLo s
  rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
  rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
  have hcol : ∀ l : Fin (2 ^ (k + m)),
      (blockDiagUnitary f).1 l (localIdx r γ) =
        if (fun j : Fin m ↦ basisBits (k + m) l (Fin.natAdd k j)) = s then
          (f s).1 (basisBits k |>.symm (fun i ↦ basisBits (k + m) l (Fin.castAdd m i)))
            (localIdx rLo γ)
        else 0 := fun l ↦ by
    change blockDiagMat (fun a ↦ (f a).1) l (localIdx r γ) = _
    unfold blockDiagMat; dsimp only
    rw [show basisBits (k + m) (localIdx r γ) = fun i ↦ γ (r i) from
      Equiv.apply_symm_apply (basisBits (k + m)) _]
    have hlo_eq : (basisBits k).symm (fun i ↦ γ (r (Fin.castAdd m i))) = localIdx rLo γ := by
      congr 1; funext i; change γ (r (Fin.castAdd m i)) = γ (r (QRegister.block 0 k _ i))
      congr 2; exact Fin.ext (by simp [QRegister.block])
    rw [hlo_eq]
  have hsum : ∑ l : Fin (2 ^ (k + m)),
      (blockDiagUnitary f).1 l (localIdx r γ) • ket (writeReg γ r (basisBits (k + m) l)) =
    ∑ l' : Fin (2 ^ k),
      (f s).1 l' (localIdx rLo γ) • ket (writeReg γ rLo (basisBits k l')) := by
    let e : Fin (2 ^ k) × Fin (2 ^ m) ≃ Fin (2 ^ (k + m)) :=
      ((Equiv.prodCongr (basisBits k) (basisBits m)).trans
        { toFun := fun p ↦ Fin.addCases p.1 p.2
          invFun := fun g ↦ (fun i ↦ g (Fin.castAdd m i), fun j ↦ g (Fin.natAdd k j))
          left_inv := fun ⟨a, b⟩ ↦ Prod.ext
            (funext fun i ↦ by dsimp only; exact Fin.addCases_left ..)
            (funext fun j ↦ by dsimp only; exact Fin.addCases_right ..)
          right_inv := fun g ↦ funext fun x ↦
            Fin.addCases (fun i ↦ Fin.addCases_left ..) (fun j ↦ Fin.addCases_right ..) x }).trans
        (basisBits (k + m)).symm
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_eq_single ((basisBits m).symm s)]
    · have hhi : (fun j : Fin m ↦ basisBits (k + m) (e (l', (basisBits m).symm s)) (Fin.natAdd k j)) = s := by
        dsimp only [e, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; funext j
        change Fin.addCases _ _ (Fin.natAdd k j) = s j
        rw [Fin.addCases_right]
        exact congrFun (Equiv.apply_symm_apply (basisBits m) s) j
      have hlo : (fun i : Fin k ↦ basisBits (k + m) (e (l', (basisBits m).symm s)) (Fin.castAdd m i)) =
          basisBits k l' := by
        dsimp only [e, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; funext i
        change Fin.addCases _ _ (Fin.castAdd m i) = basisBits k l' i
        rw [Fin.addCases_left]; rfl
      rw [hcol, ite_eq_left hhi, hlo, Equiv.symm_apply_apply]
      congr 2; funext idx
      by_cases hm : idx ∈ Set.range rLo.wires
      · obtain ⟨i, rfl⟩ := hm
        have hidx : rLo i = r (Fin.castAdd m i) := by
          change r (QRegister.block 0 k _ i) = r (Fin.castAdd m i)
          congr 1; exact Fin.ext (by simp [QRegister.block])
        rw [writeReg_apply_reg, hidx, writeReg_apply_reg]
        exact congrFun hlo i
      · rw [writeReg_apply_of_not_mem _ _ _ _ hm]
        by_cases hmr : idx ∈ Set.range r.wires
        · obtain ⟨x, rfl⟩ := hmr; rw [writeReg_apply_reg]
          exact Fin.addCases (fun i hx ↦ absurd ⟨i, by
            change r (QRegister.block 0 k _ i) = r (Fin.castAdd m i)
            congr 1; exact Fin.ext (by simp [QRegister.block])⟩ hx) (fun j _ ↦ by
            exact congrFun hhi j) x hm
        · exact writeReg_apply_of_not_mem _ _ _ _ hmr
    · intro b _ hb
      have hne : (fun j : Fin m ↦ basisBits (k + m) (e (l', b)) (Fin.natAdd k j)) ≠ s := by
        intro heq; apply hb; apply (basisBits m).injective
        rw [Equiv.apply_symm_apply]
        funext j; have := congrFun heq j
        dsimp only [e, Equiv.trans_apply] at this; rw [Equiv.apply_symm_apply] at this
        simpa [Fin.addCases_right] using this
      rw [hcol, ite_eq_right hne, zero_smul]
    · simp
  exact hsum

private theorem embed_Z_ket {n k : ℕ} (r : QRegister k n) (i : Fin k) (γ : BitAssignment n) :
    ((regComp r (QRegister.singleton i)).embedUnitary (Circuit.Z (0 : Wire 1)).eval).1 *ᵥ ket γ =
      (if γ (r i) = 1 then (-1 : ℂ) else 1) • ket γ := by
  have hwhole : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by
    ext j; fin_cases j; rfl
  have hZ : (Circuit.Z (0 : Wire 1)).eval.1 = Matrix.diagonal (fun x : Fin 2 ↦ if x = 1 then -1 else 1) := by
    rw [Circuit.Z, Circuit.eval_gate, QRegister.embedUnitary_val, hwhole, QRegister.whole_embedMatrix]
    ext a b; fin_cases a <;> fin_cases b <;> simp [PrimitiveGate.eval, Qubit.Z, Matrix.diagonal_apply]
  rw [QRegister.embedUnitary_val, hZ, embedMatrix_mulVec_ket]
  have hloc : localIdx (regComp r (QRegister.singleton i)) γ = if γ (r i) = 1 then 1 else 0 := by
    apply (basisBits 1).injective; funext j; fin_cases j
    rcases bit_cases (γ (r i)) with h | h <;>
      (apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, h]; rfl)
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hloc]
  by_cases h : γ (r i) = 1
  · simp only [h, ite_true]
    congr 1; congr 1; funext idx
    by_cases hm : idx = r i
    · rw [hm, show r i = regComp r (QRegister.singleton i) 0 from rfl, writeReg_apply_reg]
      apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, h]; rfl
    · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨j, hj⟩; fin_cases j; exact hm hj.symm)
  · simp only [h, ite_false, show (0 : Fin 2) ≠ 1 by decide]
    congr 1; congr 1; funext idx
    by_cases hm : idx = r i
    · rw [hm, show r i = regComp r (QRegister.singleton i) 0 from rfl, writeReg_apply_reg]
      rcases bit_cases (γ (r i)) with h0 | h1
      · apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, h0]; rfl
      · exact absurd h1 h
    · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨j, hj⟩; fin_cases j; exact hm hj.symm)

private theorem embed_cz_ket {n : ℕ} (a b : Wire n) (hab : a ≠ b) (γ : BitAssignment n) :
    ((QRegister.pair a b hab).embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ ket γ =
      (if γ a = 1 ∧ γ b = 1 then (-1 : ℂ) else 1) • ket γ := by
  have hsw : (czCirc (0 : Wire 2) 1 (by decide)).onRegister (QRegister.pair a b hab) = czCirc a b hab := by
    simp only [czCirc, Circuit.H, Circuit.CNOT, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    have hp0 : (QRegister.pair a b hab).compose (QRegister.singleton 1) = QRegister.singleton b := by
      ext j; fin_cases j; rfl
    have hp1 : (QRegister.pair a b hab).compose (QRegister.pair (0 : Wire 2) 1 (by decide)) =
        QRegister.pair a b hab := by ext j; fin_cases j <;> rfl
    rw [hp0, hp1]
  have hev := congrArg (fun c : Circuit n ↦ c.eval.1 *ᵥ ket γ) hsw
  rw [Circuit.eval_onRegister] at hev
  exact hev.trans (ket_czCirc a b hab γ)

/-! ## Section 2: `orbitalReflectDeintUnitary` Matches `orbitalReflectOnBody` When `ctrl = 1` -/

private theorem embed_spinSwapCond_eq {N bSel n : ℕ}
    (rBody : QRegister (2 * N + (bSel + bSel) + 2 + 1) n)
    (rSysN : QRegister (2 * N) n)
    (hrSysN : ∀ q : Fin (2 * N), rSysN q = rBody ⟨q.val, by omega⟩)
    (rS : QRegister (1 + 2 * N) (2 * N + (bSel + bSel) + 2 + 1))
    (hrS0 : rS 0 = ⟨2 * N + (bSel + bSel), by omega⟩)
    (hrS_s : ∀ q : Fin (2 * N), rS (Fin.natAdd 1 q) = ⟨q.val, by omega⟩)
    (β : BitAssignment n) :
    (rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1 *ᵥ ket β =
      (rSysN.embedUnitary (if β (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = 1
        then (spinSwapCirc N N le_rfl).eval else 1)).1 *ᵥ ket β := by
  rw [← embedUnitary_regComp,
    show spinSwapCondUnitary N = bitPermUnitary
      ⟨spinSwapCondFun N, spinSwapCondFun N, spinSwapCondFun_inv N, spinSwapCondFun_inv N⟩ from rfl,
    embedUnitary_bitPermUnitary_mulVec_ket]
  have hreg_s : ∀ q : Fin (2 * N), regComp rBody rS (Fin.natAdd 1 q) = rSysN q := fun q ↦ by
    rw [hrSysN q]; exact congrArg rBody.wires (hrS_s q)
  have hreg_0 : regComp rBody rS 0 = rBody ⟨2 * N + (bSel + bSel), by omega⟩ :=
    congrArg rBody.wires hrS0
  by_cases hs : β (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = 1
  · rw [ite_eq_left hs]
    let πSwap : Equiv.Perm (BitAssignment (2 * N)) :=
      ⟨fun α q ↦ if hq : q.val < N then α ⟨N + q.val, by omega⟩
        else if hq2 : N ≤ q.val ∧ q.val < N + N then α ⟨q.val - N, by omega⟩ else α q,
       fun α q ↦ if hq : q.val < N then α ⟨N + q.val, by omega⟩
        else if hq2 : N ≤ q.val ∧ q.val < N + N then α ⟨q.val - N, by omega⟩ else α q,
       fun α ↦ by funext q; dsimp only; by_cases hq : q.val < N
                  · rw [dite_eq_left hq, dite_eq_right (by change ¬(N + q.val < N); omega), dite_eq_left (by change N ≤ N + q.val ∧ N + q.val < N + N; omega)]
                    exact congrArg α (Fin.ext (by change N + q.val - N = q.val; omega))
                  · by_cases hq2 : N ≤ q.val ∧ q.val < N + N
                    · rw [dite_eq_right hq, dite_eq_left hq2, dite_eq_left (by change q.val - N < N; omega)]
                      exact congrArg α (Fin.ext (by change N + (q.val - N) = q.val; omega))
                    · rw [dite_eq_right hq, dite_eq_right hq2, dite_eq_right hq, dite_eq_right hq2],
       fun α ↦ by funext q; dsimp only; by_cases hq : q.val < N
                  · rw [dite_eq_left hq, dite_eq_right (by change ¬(N + q.val < N); omega), dite_eq_left (by change N ≤ N + q.val ∧ N + q.val < N + N; omega)]
                    exact congrArg α (Fin.ext (by change N + q.val - N = q.val; omega))
                  · by_cases hq2 : N ≤ q.val ∧ q.val < N + N
                    · rw [dite_eq_right hq, dite_eq_left hq2, dite_eq_left (by change q.val - N < N; omega)]
                      exact congrArg α (Fin.ext (by change N + (q.val - N) = q.val; omega))
                    · rw [dite_eq_right hq, dite_eq_right hq2, dite_eq_right hq, dite_eq_right hq2]⟩
    have hperm : (spinSwapCirc N N le_rfl).eval = bitPermUnitary πSwap := by
      apply Subtype.ext; apply matrix_ext_ket; intro α
      rw [ket_spinSwapCirc]
      have := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (2 * N)) πSwap α
      rw [QRegister.whole_embedUnitary] at this; rw [this]; congr 1; funext q
      rw [show q = QRegister.whole (2 * N) q from rfl, writeReg_apply_reg]; rfl
    rw [hperm, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1; funext idx
    by_cases hms : idx ∈ Set.range rSysN.wires
    · obtain ⟨q, rfl⟩ := hms
      rw [writeReg_apply_reg, ← hreg_s q, writeReg_apply_reg]
      dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
      rw [ite_eq_left (by change β (regComp rBody rS 0) = 1; rw [hreg_0]; exact hs),
        dif_neg (by simp [Fin.val_natAdd])]
      by_cases hqN : q.val < N
      · dsimp only [πSwap, Equiv.coe_fn_mk]
        rw [dite_eq_left (by simp [Fin.val_natAdd]; omega), dite_eq_left hqN]
        have h1 : (⟨1 + N + ((Fin.natAdd 1 q).val - 1), by simp [Fin.val_natAdd]; omega⟩ : Fin (1 + 2 * N)) =
            Fin.natAdd 1 ⟨N + q.val, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd, add_assoc])
        rw [h1, hreg_s]
      · dsimp only [πSwap, Equiv.coe_fn_mk]
        rw [dite_eq_right (by simp [Fin.val_natAdd]; omega), dite_eq_right hqN,
          dite_eq_left (show N ≤ q.val ∧ q.val < N + N by have := q.isLt; omega)]
        have h1 : (⟨1 + ((Fin.natAdd 1 q).val - 1 - N), by omega⟩ : Fin (1 + 2 * N)) =
            Fin.natAdd 1 ⟨q.val - N, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd])
        rw [h1, hreg_s]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hms]
      by_cases hm0 : idx = regComp rBody rS 0
      · rw [hm0, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
        rw [ite_eq_left (by change β (regComp rBody rS 0) = 1; rw [hreg_0]; exact hs)]
        simp only [Fin.val_zero, ↓reduceDIte]
      · apply writeReg_apply_of_not_mem; rintro ⟨j, hj⟩
        refine Fin.addCases (fun i0 h ↦ by cases Subsingleton.elim i0 0; exact hm0 h.symm)
          (fun q h ↦ hms ⟨q, (hreg_s q).symm.trans h⟩) j hj
  · rw [ite_eq_right hs, QRegister.embedUnitary_one, OneMemClass.coe_one, Matrix.one_mulVec]; congr 1; funext idx
    by_cases hm : idx ∈ Set.range (regComp rBody rS).wires
    · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
      dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
      rw [ite_eq_right (by change β (regComp rBody rS 0) ≠ 1; rw [hreg_0]; exact hs)]
    · exact writeReg_apply_of_not_mem _ _ _ _ hm

private theorem pull_smul4 {n : ℕ} (A B C D : Operator (2 ^ n)) (c : ℂ) (v : Fin (2 ^ n) → ℂ) :
    A *ᵥ (B *ᵥ (C *ᵥ (D *ᵥ (c • v)))) = c • (A *ᵥ (B *ᵥ (C *ᵥ (D *ᵥ v)))) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]

set_option maxHeartbeats 400000 in
private theorem embed_orbitalReflectDeint_eq_onBody {N n : ℕ} (hN : 0 < N)
    (w bSel K : ℕ) (angFn : ℕ → ℕ → ℤ)
    (rBody : QRegister (2 * N + (bSel + bSel) + 2 + 1) n)
    (ctrl : Wire n)
    (h_bc : rBody.DisjointWires (QRegister.singleton ctrl))
    (rDeint : QRegister ((2 * N + (1 + bSel)) + 1) n)
    (hD_sys : ∀ q : Fin (2 * N), rDeint (Fin.castAdd 1 (Fin.castAdd (1 + bSel) q)) =
      rBody ⟨q.val, by omega⟩)
    (hD_ctrl : rDeint (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bSel 0))) = ctrl)
    (hD_mu : ∀ j : Fin bSel, rDeint (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) =
      rBody ⟨2 * N + j.val, by omega⟩)
    (hD_sig : rDeint (Fin.natAdd (2 * N + (1 + bSel)) 0) =
      rBody ⟨2 * N + (bSel + bSel), by omega⟩)
    (γ : BitAssignment n) :
    (rDeint.embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn)).1 *ᵥ ket γ =
      if γ ctrl = 1 then
        (rBody.embedUnitary (orbitalReflectOnBody hN w bSel K angFn)).1 *ᵥ ket γ
      else ket γ := by
  let m := 2 * N + (bSel + bSel) + 2 + 1
  let d := 2 * N + (1 + bSel)
  let S_blk : QRegister (2 * N) d := QRegister.block 0 (2 * N) (by omega)
  let rSysN : QRegister (2 * N) n := regComp rDeint (regComp (QRegister.block 0 d (by omega)) S_blk)
  have hrSysN : ∀ q : Fin (2 * N), rSysN q = rBody ⟨q.val, by omega⟩ := fun q ↦ by
    change rDeint ((QRegister.block 0 d (by omega) (S_blk q))) = _
    have hidx : (QRegister.block 0 d (by omega) (S_blk q)) = Fin.castAdd 1 (Fin.castAdd (1 + bSel) q) :=
      Fin.ext (by simp [QRegister.block, S_blk])
    rw [hidx]; exact hD_sys q
  have hsys0_ctrl : rSysN ⟨0, by omega⟩ ≠ ctrl := by
    rw [hrSysN ⟨0, by omega⟩]; simpa [QRegister.singleton_apply] using h_bc.ne ⟨0, by omega⟩ 0
  -- Expand LHS using `embed_blockDiag_ket`
  unfold orbitalReflectDeintUnitary
  rw [embed_blockDiag_ket rDeint _ γ]
  let rLoD : QRegister d n := regComp rDeint (QRegister.block 0 d (by omega))
  let sD : ZMod 2 := γ (rDeint (Fin.natAdd d 0))
  have hsD_eq : sD = γ (rBody ⟨2 * N + (bSel + bSel), by omega⟩) := by
    dsimp only [sD]; rw [hD_sig]
  let S_unit : Unitary (2 ^ (2 * N)) :=
    if sD = 1 then (spinSwapCirc N N le_rfl).eval else 1
  let rZ_d : QRegister 2 d :=
    QRegister.pair (Fin.castAdd (1 + bSel) ⟨0, by omega⟩)
      (Fin.natAdd (2 * N) (Fin.castAdd bSel 0))
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)
  let V_d := ctrlGivensSweepUnitary hN w bSel K angFn
  let Z_d := rZ_d.embedUnitary (czCirc (0 : Wire 2) 1 (by decide)).eval
  have hS_pres : ∀ (U : Unitary (2 ^ (2 * N))) (β : BitAssignment n),
      (rSysN.embedUnitary U).1 *ᵥ ket β =
        ∑ l, U.1 l (localIdx rSysN β) • ket (writeReg β rSysN (basisBits _ l)) :=
    fun U β ↦ embedMatrix_mulVec_ket rSysN U.1 β
  have hS_fix_ctrl : ∀ (β : BitAssignment n) (x : BitAssignment (2 * N)),
      writeReg β rSysN x ctrl = β ctrl := fun β x ↦
    writeReg_apply_of_not_mem _ _ _ _ (by
      rintro ⟨q, hq⟩; rw [hrSysN q] at hq; exact h_bc.ne ⟨q.val, by omega⟩ 0 hq)
  have hS_fix_mu : ∀ (β : BitAssignment n) (x : BitAssignment (2 * N)) (j : Fin bSel),
      writeReg β rSysN x (rBody ⟨2 * N + j.val, by omega⟩) = β (rBody ⟨2 * N + j.val, by omega⟩) :=
    fun β x j ↦ writeReg_apply_of_not_mem _ _ _ _ (by
      rintro ⟨q, hq⟩; rw [hrSysN q] at hq
      have := congrArg Fin.val (rBody.wires.injective hq); dsimp at this; omega)
  have hS_fix_sig : ∀ (β : BitAssignment n) (x : BitAssignment (2 * N)),
      writeReg β rSysN x (rBody ⟨2 * N + (bSel + bSel), by omega⟩) =
        β (rBody ⟨2 * N + (bSel + bSel), by omega⟩) :=
    fun β x ↦ writeReg_apply_of_not_mem _ _ _ _ (by
      rintro ⟨q, hq⟩; rw [hrSysN q] at hq
      have := congrArg Fin.val (rBody.wires.injective hq); dsimp at this; omega)
  -- Action of `rLoD.embedUnitary V_d` on `ket β`
  have hV_ket : ∀ β : BitAssignment n,
      (rLoD.embedUnitary V_d).1 *ᵥ ket β =
        (rSysN.embedUnitary
          (if β ctrl = 1 then
            givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ β (rBody ⟨2 * N + j.val, by omega⟩)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega)
           else 1)).1 *ᵥ ket β := fun β ↦ by
    dsimp only [V_d, ctrlGivensSweepUnitary]
    rw [embed_blockDiag_ket rLoD _ β]
    have hc : β (rLoD (Fin.natAdd (2 * N) 0)) = β ctrl := by
      congr 1; change rDeint (QRegister.block 0 d _ (Fin.natAdd (2 * N) 0)) = ctrl
      have hidx : QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) 0) =
          Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bSel (0 : Fin 1))) := by
        apply Fin.ext
        change 0 + (2 * N + (0 : Fin (1 + bSel)).val) = 2 * N + (0 : Fin 1).val
        rw [show (0 : Fin (1 + bSel)).val = 0 from by
          change 0 % (1 + bSel) = 0; exact Nat.zero_mod _]
        exact Nat.zero_add _
      rw [hidx, hD_ctrl]
    have hm : (fun j : Fin bSel ↦ β (rLoD (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) =
        fun j : Fin bSel ↦ β (rBody ⟨2 * N + j.val, by omega⟩) := funext fun j ↦ by
      congr 1; change rDeint (QRegister.block 0 d _ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) = _
      have : QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) (Fin.natAdd 1 j)) =
          Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j)) :=
        Fin.ext (by simp [QRegister.block, Fin.val_natAdd, Fin.val_castAdd])
      rw [this, hD_mu j]
    have hreg : regComp rLoD (QRegister.block 0 (2 * N) (by omega)) = rSysN := rfl
    dsimp only; rw [hreg]
    have hcongr : ∀ (a b : ZMod 2) (f g : Fin bSel → ZMod 2), a = b → f = g →
        (if a = 1 then
          givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K f) q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
         else 1) =
        (if b = 1 then
          givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K g) q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
         else 1) := by rintro _ _ _ _ rfl rfl; rfl
    exact congrArg (fun U ↦ (rSysN.embedUnitary U).1 *ᵥ ket β) (hcongr _ _ _ _ hc hm)
  have hVstar_ket : ∀ β : BitAssignment n,
      (rLoD.embedUnitary (star V_d)).1 *ᵥ ket β =
        (rSysN.embedUnitary
          (star (if β ctrl = 1 then
            givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ β (rBody ⟨2 * N + j.val, by omega⟩)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega)
           else 1))).1 *ᵥ ket β := fun β ↦ by
    have hst : star V_d = blockDiagUnitary (fun ca ↦
        star (if ca 0 = 1 then
          let idx := unaryIterEffIdx bSel 0 K fun j ↦ ca (Fin.natAdd 1 j)
          givensSweepUnitary (k := 2 * N) (fun q ↦ 2 * π * (angFn idx q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
        else 1)) :=
      Subtype.ext (blockDiagUnitary_conjTranspose _)
    rw [hst, embed_blockDiag_ket rLoD _ β]
    have hc : β (rLoD (Fin.natAdd (2 * N) 0)) = β ctrl := by
      congr 1; change rDeint (QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) 0)) = ctrl
      have hidx : QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) 0) =
          Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bSel (0 : Fin 1))) := by
        apply Fin.ext
        change 0 + (2 * N + (0 : Fin (1 + bSel)).val) = 2 * N + (0 : Fin 1).val
        rw [show (0 : Fin (1 + bSel)).val = 0 from by
          change 0 % (1 + bSel) = 0; exact Nat.zero_mod _]
        exact Nat.zero_add _
      rw [hidx, hD_ctrl]
    have hm : (fun j : Fin bSel ↦ β (rLoD (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) =
        fun j : Fin bSel ↦ β (rBody ⟨2 * N + j.val, by omega⟩) := funext fun j ↦ by
      congr 1; change rDeint (QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) = _
      have : QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) (Fin.natAdd 1 j)) =
          Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j)) :=
        Fin.ext (by simp [QRegister.block, Fin.val_natAdd, Fin.val_castAdd])
      rw [this, hD_mu j]
    have hreg : regComp rLoD (QRegister.block 0 (2 * N) (by omega)) = rSysN := rfl
    dsimp only; rw [hreg]
    have hcongr : ∀ (a b : ZMod 2) (f g : Fin bSel → ZMod 2), a = b → f = g →
        star (if a = 1 then
          givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K f) q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
         else 1) =
        star (if b = 1 then
          givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K g) q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
         else 1) := by rintro _ _ _ _ rfl rfl; rfl
    exact congrArg (fun U ↦ (rSysN.embedUnitary U).1 *ᵥ ket β) (hcongr _ _ _ _ hc hm)
  have hS_d_eq : rLoD.embedUnitary (S_blk.embedUnitary S_unit) = rSysN.embedUnitary S_unit :=
    (embedUnitary_regComp rLoD S_blk S_unit).symm
  have hZ_d_eq : rLoD.embedUnitary Z_d =
      (QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
        (czCirc (0 : Wire 2) 1 (by decide)).eval := by
    rw [show Z_d = rZ_d.embedUnitary _ from rfl, ← embedUnitary_regComp]
    congr 1; ext i; fin_cases i
    · change (rLoD (rZ_d 0)).val = (rSysN ⟨0, by omega⟩).val; rfl
    · change (rLoD (rZ_d 1)).val = ctrl.val
      refine congrArg Fin.val ?_
      change rDeint (QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) (Fin.castAdd bSel 0))) = ctrl
      have hidx : QRegister.block 0 d (by omega) (Fin.natAdd (2 * N) (Fin.castAdd bSel (0 : Fin 1))) =
          Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bSel (0 : Fin 1))) := by
        apply Fin.ext
        change 0 + (2 * N + (0 : Fin 1).val) = 2 * N + (0 : Fin 1).val
        exact Nat.zero_add _
      exact (congrArg rDeint.wires hidx).trans hD_ctrl
  -- Simplify LHS product on `ket γ`
  rw [← embedUnitary_mul_ket, ← embedUnitary_mul_ket, ← embedUnitary_mul_ket,
    ← embedUnitary_mul_ket, hS_d_eq, hZ_d_eq]
  -- Expand `S_unit` on `ket γ`
  rw [hS_pres S_unit γ, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
  by_cases hc : γ ctrl = 1
  · rw [ite_eq_left hc]
    -- On `ctrl = 1`, compare term-by-term with `orbitalReflectOnBody`!
    let rOrb : QRegister (2 * N + (1 + bSel)) m :=
      { wires := ⟨fun idx ↦
          if idx.val < 2 * N then ⟨idx.val, by omega⟩
          else if idx.val = 2 * N then ⟨2 * N + (bSel + bSel), by omega⟩
          else ⟨idx.val - 1, by omega⟩,
          by intro a b hab; have hv := congrArg Fin.val hab; dsimp at hv
             have ha := a.isLt; have hb := b.isLt
             split_ifs at hv <;> apply Fin.ext <;> simp only [Fin.val_mk] at hv <;> omega⟩ }
    let rS : QRegister (1 + 2 * N) m :=
      { wires := ⟨fun idx ↦
          if idx.val = 0 then ⟨2 * N + (bSel + bSel), by omega⟩
          else ⟨idx.val - 1, by omega⟩,
          by intro a b hab; have hv := congrArg Fin.val hab; dsimp at hv
             have ha := a.isLt; have hb := b.isLt
             split_ifs at hv <;> apply Fin.ext <;> simp only [Fin.val_mk] at hv <;> omega⟩ }
    let rZ : QRegister 1 m := QRegister.singleton ⟨0, by omega⟩
    let idx0 := unaryIterEffIdx bSel 0 K fun j ↦ γ (rBody ⟨2 * N + j.val, by omega⟩)
    let G0 : Unitary (2 ^ (2 * N)) :=
      givensSweepUnitary (k := 2 * N) (fun q ↦ 2 * π * (angFn idx0 q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
    let Z1 : Unitary (2 ^ (2 * N)) :=
      (QRegister.singleton (⟨0, by omega⟩ : Wire (2 * N))).embedUnitary (Circuit.Z (0 : Wire 1)).eval
    have hL_term : ∀ l : Fin (2 ^ (2 * N)),
        let β := writeReg γ rSysN (basisBits _ l)
        (rSysN.embedUnitary S_unit).1 *ᵥ
          ((rLoD.embedUnitary V_d).1 *ᵥ
            (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl (by
              rw [hrSysN ⟨0, by omega⟩]; simpa [QRegister.singleton_apply] using h_bc.ne ⟨0, by omega⟩ 0)).embedUnitary
              (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
              ((rLoD.embedUnitary (star V_d)).1 *ᵥ ket β))) =
        (rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1 *ᵥ ket β := fun l ↦ by
      intro β
      have hβc : β ctrl = 1 := (hS_fix_ctrl γ (basisBits _ l)).trans hc
      have hβm : (fun j : Fin bSel ↦ β (rBody ⟨2 * N + j.val, by omega⟩)) =
          fun j : Fin bSel ↦ γ (rBody ⟨2 * N + j.val, by omega⟩) :=
        funext fun j ↦ hS_fix_mu γ (basisBits _ l) j
      rw [hVstar_ket β, ite_eq_left hβc, hβm]
      change (rSysN.embedUnitary S_unit).1 *ᵥ
        ((rLoD.embedUnitary V_d).1 *ᵥ
          (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
            (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
            ((rSysN.embedUnitary (star G0)).1 *ᵥ ket β))) = _
      rw [show (rSysN.embedUnitary (star G0)).1 = rSysN.embedMatrix (star G0).1 from rfl,
        embedMatrix_mulVec_ket rSysN (star G0).1 β,
        Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      have hR_exp : (rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1 *ᵥ ket β =
          ∑ l', (star G0).1 l' (localIdx rSysN β) •
            ((rSysN.embedUnitary (S_unit * (G0 * Z1))).1 *ᵥ ket (writeReg β rSysN (basisBits _ l'))) := by
        have h1 : S_unit * (G0 * (Z1 * star G0)) = (S_unit * (G0 * Z1)) * star G0 := by
          simp only [mul_assoc]
        rw [h1, ← embedUnitary_mul_ket,
          show (rSysN.embedUnitary (star G0)).1 = rSysN.embedMatrix (star G0).1 from rfl,
          embedMatrix_mulVec_ket rSysN (star G0).1 β, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mulVec_smul ..
      rw [hR_exp]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1
      let β1 := writeReg β rSysN (basisBits _ l')
      have hβ1c : β1 ctrl = 1 := (hS_fix_ctrl β (basisBits _ l')).trans hβc
      have hβ1m : (fun j : Fin bSel ↦ β1 (rBody ⟨2 * N + j.val, by omega⟩)) =
          fun j : Fin bSel ↦ γ (rBody ⟨2 * N + j.val, by omega⟩) :=
        funext fun j ↦ (hS_fix_mu β (basisBits _ l') j).trans (congrFun hβm j)
      have hcz_eq : ((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
          (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ ket β1 =
          (rSysN.embedUnitary Z1).1 *ᵥ ket β1 := by
        rw [embed_cz_ket, show Z1 = _ from rfl, ← embedUnitary_regComp, embed_Z_ket]
        simp [hβ1c]
      rw [hcz_eq,
        show (rSysN.embedUnitary Z1).1 = rSysN.embedMatrix Z1.1 from rfl,
        embedMatrix_mulVec_ket rSysN Z1.1 β1,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      have hR2 : (rSysN.embedUnitary (S_unit * (G0 * Z1))).1 *ᵥ ket β1 =
          ∑ l'', Z1.1 l'' (localIdx rSysN β1) •
            ((rSysN.embedUnitary (S_unit * G0)).1 *ᵥ ket (writeReg β1 rSysN (basisBits _ l''))) := by
        rw [show S_unit * (G0 * Z1) = (S_unit * G0) * Z1 by simp only [mul_assoc],
          ← embedUnitary_mul_ket,
          show (rSysN.embedUnitary Z1).1 = rSysN.embedMatrix Z1.1 from rfl,
          embedMatrix_mulVec_ket rSysN Z1.1 β1, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mulVec_smul ..
      rw [hR2]
      refine Finset.sum_congr rfl fun l'' _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1
      let β2 := writeReg β1 rSysN (basisBits _ l'')
      have hβ2c : β2 ctrl = 1 := (hS_fix_ctrl β1 (basisBits _ l'')).trans hβ1c
      have hβ2m : (fun j : Fin bSel ↦ β2 (rBody ⟨2 * N + j.val, by omega⟩)) =
          fun j : Fin bSel ↦ γ (rBody ⟨2 * N + j.val, by omega⟩) :=
        funext fun j ↦ (hS_fix_mu β1 (basisBits _ l'') j).trans (congrFun hβ1m j)
      rw [hV_ket β2, ite_eq_left hβ2c, hβ2m, embedUnitary_mul_ket]
    have hL_eq : (∑ l, S_unit.1 l (localIdx rSysN γ) •
        ((rSysN.embedUnitary S_unit).1 *ᵥ
          ((rLoD.embedUnitary V_d).1 *ᵥ
            (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
              (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
              ((rLoD.embedUnitary (star V_d)).1 *ᵥ ket (writeReg γ rSysN (basisBits _ l))))))) =
        (rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)) * S_unit)).1 *ᵥ ket γ := by
      have h1 : (∑ l : Fin (2 ^ (2 * N)), S_unit.1 l (localIdx rSysN γ) •
          ((rSysN.embedUnitary S_unit).1 *ᵥ
            ((rLoD.embedUnitary V_d).1 *ᵥ
              (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
                (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
                ((rLoD.embedUnitary (star V_d)).1 *ᵥ ket (writeReg γ rSysN (basisBits _ l))))))) =
          ∑ l : Fin (2 ^ (2 * N)), S_unit.1 l (localIdx rSysN γ) •
            ((rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1 *ᵥ
              ket (writeReg γ rSysN (basisBits _ l))) :=
        Finset.sum_congr rfl fun l _ ↦ congrArg (S_unit.1 l (localIdx rSysN γ) • ·) (hL_term l)
      rw [h1, ← embedUnitary_mul_ket,
        show (rSysN.embedUnitary S_unit).1 = rSysN.embedMatrix S_unit.1 from rfl,
        embedMatrix_mulVec_ket rSysN S_unit.1 γ, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Matrix.mulVec_smul ..).symm
    have hL_pull : (∑ x, (rSysN.embedUnitary S_unit).1 *ᵥ
          ((rLoD.embedUnitary V_d).1 *ᵥ
            (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
              (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
              ((rLoD.embedUnitary (star V_d)).1 *ᵥ (S_unit.1 x (localIdx rSysN γ) •
                ket (writeReg γ rSysN (basisBits _ x))))))) =
        (∑ x, S_unit.1 x (localIdx rSysN γ) •
          ((rSysN.embedUnitary S_unit).1 *ᵥ
            ((rLoD.embedUnitary V_d).1 *ᵥ
              (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
                (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
                ((rLoD.embedUnitary (star V_d)).1 *ᵥ ket (writeReg γ rSysN (basisBits _ x))))))) :=
      Finset.sum_congr rfl fun _ _ ↦ pull_smul4 _ _ _ _ _ _
    rw [hL_pull, hL_eq]
    -- Now show RHS `rBody.embedUnitary orbitalReflectOnBody *ᵥ ket γ` equals the exact same expression!
    have hRHS_S : ∀ β : BitAssignment n,
        (rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1 *ᵥ ket β =
        (rSysN.embedUnitary (if β (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = 1
          then (spinSwapCirc N N le_rfl).eval else 1)).1 *ᵥ ket β := fun β ↦
      embed_spinSwapCond_eq rBody rSysN hrSysN rS rfl
        (fun q ↦ Fin.ext (by
          dsimp only [rS]
          have hne : (Fin.natAdd 1 q).val ≠ 0 := by simp [Fin.val_natAdd]
          change (if (Fin.natAdd 1 q).val = 0 then (⟨2 * N + (bSel + bSel), by omega⟩ : Fin m)
            else ⟨(Fin.natAdd 1 q).val - 1, by omega⟩).val = q.val
          rw [if_neg hne]; simp [Fin.val_natAdd])) β
    have hRHS_V : ∀ (β : BitAssignment n) (adj : Bool),
        let V_in : Unitary (2 ^ (2 * N + (1 + bSel))) :=
          blockDiagUnitary fun sa : BitAssignment (1 + bSel) ↦
            givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega)
        let Gβ : Unitary (2 ^ (2 * N)) :=
          givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ β (rBody ⟨2 * N + j.val, by omega⟩)) q : ℝ) / (2 ^ w : ℝ))
            (N - 1) (by omega)
        (rBody.embedUnitary (rOrb.embedUnitary (if adj then star V_in else V_in))).1 *ᵥ ket β =
          (rSysN.embedUnitary (if adj then star Gβ else Gβ)).1 *ᵥ ket β := fun β adj ↦ by
      dsimp only
      rw [← embedUnitary_regComp]
      have hV_eq : (if adj then star (blockDiagUnitary fun sa : BitAssignment (1 + bSel) ↦
            givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega))
          else blockDiagUnitary fun sa : BitAssignment (1 + bSel) ↦
            givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega)) =
          blockDiagUnitary fun sa : BitAssignment (1 + bSel) ↦
            if adj then star (givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega))
            else givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)) q : ℝ) / (2 ^ w : ℝ))
              (N - 1) (by omega) := by
        cases adj
        · rfl
        · exact Subtype.ext (blockDiagUnitary_conjTranspose _)
      rw [hV_eq, embed_blockDiag_ket]
      have hreg : regComp (regComp rBody rOrb) (QRegister.block 0 (2 * N) (by omega)) = rSysN := by
        ext q; rw [hrSysN q]; congr 1
        change rBody (rOrb (QRegister.block 0 (2 * N) _ q)) = rBody ⟨q.val, by omega⟩
        congr 1; apply Fin.ext
        have hqval : (QRegister.block 0 (2 * N) (by omega) q : Fin (2 * N + (1 + bSel))).val = q.val := by
          simp [QRegister.block]
        let idxQ : Fin (2 * N + (1 + bSel)) := QRegister.block 0 (2 * N) (by omega) q
        have hidxQ : idxQ.val = q.val := hqval
        have hltQ : idxQ.val < 2 * N := hidxQ ▸ q.isLt
        have hif : (if idxQ.val < 2 * N
            then (⟨idxQ.val, by omega⟩ : Fin m)
            else if idxQ.val = 2 * N
              then ⟨2 * N + (bSel + bSel), by omega⟩
              else ⟨idxQ.val - 1, by omega⟩) = ⟨q.val, by omega⟩ := by
          rw [if_pos hltQ]; exact Fin.ext hidxQ
        exact congrArg Fin.val hif
      have hm : (fun j : Fin bSel ↦ β (regComp rBody rOrb (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) =
          fun j : Fin bSel ↦ β (rBody ⟨2 * N + j.val, by omega⟩) := funext fun j ↦ by
        congr 1; change rBody (rOrb (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) = _
        congr 1; apply Fin.ext
        let idxJ : Fin (2 * N + (1 + bSel)) := Fin.natAdd (2 * N) (Fin.natAdd 1 j)
        have hval : idxJ.val = 2 * N + 1 + j.val := by
          change 2 * N + (1 + j.val) = 2 * N + 1 + j.val; omega
        have hnot1 : ¬(idxJ.val < 2 * N) := by omega
        have hnot2 : idxJ.val ≠ 2 * N := by omega
        have hif : (if idxJ.val < 2 * N
            then (⟨idxJ.val, by omega⟩ : Fin m)
            else if idxJ.val = 2 * N
              then ⟨2 * N + (bSel + bSel), by omega⟩
              else ⟨idxJ.val - 1, by omega⟩) = ⟨2 * N + j.val, by omega⟩ := by
          rw [if_neg hnot1, if_neg hnot2]
          exact Fin.ext (show idxJ.val - 1 = 2 * N + j.val by omega)
        exact congrArg Fin.val hif
      rw [hreg, hm]
    have hRHS_Z : ∀ (h0 : 0 < m),
        rBody.embedUnitary ((QRegister.singleton (⟨0, h0⟩ : Fin m)).embedUnitary (Circuit.Z (0 : Wire 1)).eval) =
        rSysN.embedUnitary Z1 := fun h0 ↦ by
      rw [show Z1 = _ from rfl, ← embedUnitary_regComp, ← embedUnitary_regComp]
      congr 1; ext j; fin_cases j
      change (rBody ⟨0, h0⟩).val = (rSysN ⟨0, by omega⟩).val
      rw [hrSysN ⟨0, by omega⟩]
    -- Collapse RHS step-by-step just like LHS!
    let V_in_b : Unitary (2 ^ (2 * N + (1 + bSel))) :=
      blockDiagUnitary fun sa : BitAssignment (1 + bSel) ↦
        givensSweepUnitary (k := 2 * N)
          (fun q ↦ 2 * π * (angFn (unaryIterEffIdx bSel 0 K fun j ↦ sa (Fin.natAdd 1 j)) q : ℝ) / (2 ^ w : ℝ))
          (N - 1) (by omega)
    have hBody_unfold :
        (rBody.embedUnitary (orbitalReflectOnBody hN w bSel K angFn)).1 *ᵥ ket γ =
        (rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1 *ᵥ
          ((rBody.embedUnitary (rOrb.embedUnitary V_in_b)).1 *ᵥ
            ((rSysN.embedUnitary Z1).1 *ᵥ
              ((rBody.embedUnitary (rOrb.embedUnitary (star V_in_b))).1 *ᵥ
                ((rSysN.embedUnitary S_unit).1 *ᵥ ket γ)))) := by
      unfold orbitalReflectOnBody; dsimp only
      rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
        QRegister.embedUnitary_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hRHS_Z (by omega), hRHS_S γ]
      rw [show (if γ (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = 1
          then (spinSwapCirc N N le_rfl).eval else 1) = S_unit by rw [← hsD_eq]]
      have h_eq1 : ∀ (r1 r2 : QRegister (1 + 2 * N) m), (∀ i, r1 i = r2 i) →
          (rBody.embedUnitary (r1.embedUnitary (spinSwapCondUnitary N))).1 =
          (rBody.embedUnitary (r2.embedUnitary (spinSwapCondUnitary N))).1 := by
        rintro r1 r2 hr; congr 3; ext i; exact congrArg Fin.val (hr i)
      have h_eq2 : ∀ (r1 r2 : QRegister (2 * N + (1 + bSel)) m) (U : Unitary _), (∀ i, r1 i = r2 i) →
          (rBody.embedUnitary (r1.embedUnitary U)).1 =
          (rBody.embedUnitary (r2.embedUnitary U)).1 := by
        rintro r1 r2 U hr; congr 3; ext i; exact congrArg Fin.val (hr i)
      have h_st : ∀ (r : QRegister (2 * N + (1 + bSel)) m) (U : Unitary _),
          star (r.embedUnitary U) = r.embedUnitary (star U) :=
        fun r U ↦ Subtype.ext (QRegister.embedMatrix_conjTranspose r U.1).symm
      rw [h_st, h_eq1 _ rS (fun i ↦ Fin.ext rfl), h_eq2 _ rOrb V_in_b (fun i ↦ Fin.ext rfl),
        h_eq2 _ rOrb (star V_in_b) (fun i ↦ Fin.ext rfl)]
    symm
    rw [hBody_unfold,
      show (rSysN.embedUnitary S_unit).1 = rSysN.embedMatrix S_unit.1 from rfl,
      embedMatrix_mulVec_ket rSysN S_unit.1 γ,
      Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    conv_rhs =>
      rw [← embedUnitary_mul_ket,
        show (rSysN.embedUnitary S_unit).1 = rSysN.embedMatrix S_unit.1 from rfl,
        embedMatrix_mulVec_ket rSysN S_unit.1 γ, Matrix.mulVec_sum]
    have hstep : ∀ l : Fin (2 ^ (2 * N)),
        let β := writeReg γ rSysN (basisBits _ l)
        (rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1 *ᵥ
          ((rBody.embedUnitary (rOrb.embedUnitary V_in_b)).1 *ᵥ
            ((rSysN.embedUnitary Z1).1 *ᵥ
              ((rBody.embedUnitary (rOrb.embedUnitary (star V_in_b))).1 *ᵥ ket β))) =
        (rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1 *ᵥ ket β := fun l ↦ by
      intro β
      have hβm : (fun j : Fin bSel ↦ β (rBody ⟨2 * N + j.val, by omega⟩)) =
          fun j : Fin bSel ↦ γ (rBody ⟨2 * N + j.val, by omega⟩) :=
        funext fun j ↦ hS_fix_mu γ (basisBits _ l) j
      have hβs : β (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = γ (rBody ⟨2 * N + (bSel + bSel), by omega⟩) :=
        hS_fix_sig γ (basisBits _ l)
      have hv1 := hRHS_V β true; simp only [ite_true] at hv1
      rw [hv1, hβm]
      rw [show (rSysN.embedUnitary (star G0)).1 = rSysN.embedMatrix (star G0).1 from rfl,
        embedMatrix_mulVec_ket rSysN (star G0).1 β,
        Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [show S_unit * (G0 * (Z1 * star G0)) = (S_unit * (G0 * Z1)) * star G0 by simp only [mul_assoc],
        ← embedUnitary_mul_ket,
        show (rSysN.embedUnitary (star G0)).1 = rSysN.embedMatrix (star G0).1 from rfl,
        embedMatrix_mulVec_ket rSysN (star G0).1 β, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      simp only [Matrix.mulVec_smul]; congr 1
      let β1 := writeReg β rSysN (basisBits _ l')
      have hβ1m : (fun j : Fin bSel ↦ β1 (rBody ⟨2 * N + j.val, by omega⟩)) =
          fun j : Fin bSel ↦ γ (rBody ⟨2 * N + j.val, by omega⟩) :=
        funext fun j ↦ (hS_fix_mu β (basisBits _ l') j).trans (congrFun hβm j)
      have hβ1s : β1 (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = γ (rBody ⟨2 * N + (bSel + bSel), by omega⟩) :=
        (hS_fix_sig β (basisBits _ l')).trans hβs
      rw [show (rSysN.embedUnitary Z1).1 = rSysN.embedMatrix Z1.1 from rfl,
        embedMatrix_mulVec_ket rSysN Z1.1 β1,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [show S_unit * (G0 * Z1) = (S_unit * G0) * Z1 by simp only [mul_assoc],
        ← embedUnitary_mul_ket,
        show (rSysN.embedUnitary Z1).1 = rSysN.embedMatrix Z1.1 from rfl,
        embedMatrix_mulVec_ket rSysN Z1.1 β1, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l'' _ ↦ ?_
      simp only [Matrix.mulVec_smul]; congr 1
      let β2 := writeReg β1 rSysN (basisBits _ l'')
      have hβ2m : (fun j : Fin bSel ↦ β2 (rBody ⟨2 * N + j.val, by omega⟩)) =
          fun j : Fin bSel ↦ γ (rBody ⟨2 * N + j.val, by omega⟩) :=
        funext fun j ↦ (hS_fix_mu β1 (basisBits _ l'') j).trans (congrFun hβ1m j)
      have hβ2s : β2 (rBody ⟨2 * N + (bSel + bSel), by omega⟩) = γ (rBody ⟨2 * N + (bSel + bSel), by omega⟩) :=
        (hS_fix_sig β1 (basisBits _ l'')).trans hβ1s
      have hv2 := hRHS_V β2 false; simp only [Bool.false_eq_true, ite_false] at hv2
      rw [hv2, hβ2m]
      rw [show (rSysN.embedUnitary G0).1 = rSysN.embedMatrix G0.1 from rfl,
        embedMatrix_mulVec_ket rSysN G0.1 β2, Matrix.mulVec_sum]
      rw [← embedUnitary_mul_ket,
        show (rSysN.embedUnitary G0).1 = rSysN.embedMatrix G0.1 from rfl,
        embedMatrix_mulVec_ket rSysN G0.1 β2, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l''' _ ↦ ?_
      simp only [Matrix.mulVec_smul]; congr 1
      have hβ3s : (writeReg β2 rSysN (basisBits _ l''')) (rBody ⟨2 * N + (bSel + bSel), by omega⟩) =
          γ (rBody ⟨2 * N + (bSel + bSel), by omega⟩) :=
        (hS_fix_sig β2 (basisBits _ l''')).trans hβ2s
      rw [hRHS_S, hβ3s, ← hsD_eq]
    have hRHS_all :
        (∑ l : Fin (2 ^ (2 * N)), S_unit.1 l (localIdx rSysN γ) •
          ((rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1 *ᵥ
            ((rBody.embedUnitary (rOrb.embedUnitary V_in_b)).1 *ᵥ
              ((rSysN.embedUnitary Z1).1 *ᵥ
                ((rBody.embedUnitary (rOrb.embedUnitary (star V_in_b))).1 *ᵥ
                  ket (writeReg γ rSysN (basisBits _ l))))))) =
        ∑ l : Fin (2 ^ (2 * N)), S_unit.1 l (localIdx rSysN γ) •
          ((rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1 *ᵥ
            ket (writeReg γ rSysN (basisBits _ l))) :=
      Finset.sum_congr rfl fun l _ ↦ congrArg (S_unit.1 l (localIdx rSysN γ) • ·) (hstep l)
    have hRHS_final :
        (∑ l : Fin (2 ^ (2 * N)), S_unit.1 l (localIdx rSysN γ) •
          ((rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1 *ᵥ
            ((rBody.embedUnitary (rOrb.embedUnitary V_in_b)).1 *ᵥ
              ((rSysN.embedUnitary Z1).1 *ᵥ
                ((rBody.embedUnitary (rOrb.embedUnitary (star V_in_b))).1 *ᵥ
                  ket (writeReg γ rSysN (basisBits _ l))))))) =
        ∑ l : Fin (2 ^ (2 * N)),
          (rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1 *ᵥ
            (S_unit.1 l (localIdx rSysN γ) • ket (writeReg γ rSysN (basisBits _ l))) :=
      hRHS_all.trans (Finset.sum_congr rfl fun l _ ↦
        (Matrix.mulVec_smul (rSysN.embedUnitary (S_unit * (G0 * (Z1 * star G0)))).1
          (S_unit.1 l (localIdx rSysN γ))
          (ket (writeReg γ rSysN (basisBits _ l)))).symm)
    exact (Finset.sum_congr rfl fun l _ ↦
      pull_smul4
        (rBody.embedUnitary (rS.embedUnitary (spinSwapCondUnitary N))).1
        (rBody.embedUnitary (rOrb.embedUnitary V_in_b)).1
        (rSysN.embedUnitary Z1).1
        (rBody.embedUnitary (rOrb.embedUnitary (star V_in_b))).1
        (S_unit.1 l (localIdx rSysN γ))
        (ket (writeReg γ rSysN (basisBits _ l)))).trans hRHS_final
  · rw [ite_eq_right hc]
    -- On `ctrl = 0`: `V_d = 1`, `Z_d = 1`, `S_unit * S_unit = 1`!
    have hstep : ∀ l : Fin (2 ^ (2 * N)),
        let β := writeReg γ rSysN (basisBits _ l)
        (rSysN.embedUnitary S_unit).1 *ᵥ
          ((rLoD.embedUnitary V_d).1 *ᵥ
            (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
              (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
              ((rLoD.embedUnitary (star V_d)).1 *ᵥ ket β))) =
        (rSysN.embedUnitary S_unit).1 *ᵥ ket β := fun l ↦ by
      intro β
      have hβc : β ctrl ≠ 1 := by dsimp only [β]; rw [hS_fix_ctrl]; exact hc
      rw [hVstar_ket β, ite_eq_right hβc, show star (1 : Unitary (2 ^ (2 * N))) = 1 from star_one _,
        QRegister.embedUnitary_one, show (1 : Unitary (2 ^ n)).1 = 1 from rfl, Matrix.one_mulVec,
        embed_cz_ket, ite_eq_right (fun h ↦ hβc h.2), one_smul,
        hV_ket β, ite_eq_right hβc, QRegister.embedUnitary_one,
        show (1 : Unitary (2 ^ n)).1 = 1 from rfl, Matrix.one_mulVec]
    have h1 : (∑ x, (rSysN.embedUnitary S_unit).1 *ᵥ
        ((rLoD.embedUnitary V_d).1 *ᵥ
          (((QRegister.pair (rSysN ⟨0, by omega⟩) ctrl hsys0_ctrl).embedUnitary
              (czCirc (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ
            ((rLoD.embedUnitary (star V_d)).1 *ᵥ (S_unit.1 x (localIdx rSysN γ) •
              ket (writeReg γ rSysN (basisBits _ x))))))) =
      (rSysN.embedUnitary (S_unit * S_unit)).1 *ᵥ ket γ := by
      calc _ = ∑ x, S_unit.1 x (localIdx rSysN γ) •
            ((rSysN.embedUnitary S_unit).1 *ᵥ ket (writeReg γ rSysN (basisBits _ x))) :=
            Finset.sum_congr rfl fun l _ ↦ by
              simp only [Matrix.mulVec_smul]; rw [hstep l]
        _ = (rSysN.embedUnitary S_unit).1 *ᵥ ((rSysN.embedUnitary S_unit).1 *ᵥ ket γ) := by
            rw [show (rSysN.embedUnitary S_unit).1 = rSysN.embedMatrix S_unit.1 from rfl,
              embedMatrix_mulVec_ket rSysN S_unit.1 γ, Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun l _ ↦ (Matrix.mulVec_smul ..).symm
        _ = (rSysN.embedUnitary (S_unit * S_unit)).1 *ᵥ ket γ := embedUnitary_mul_ket ..
    rw [h1]
    have hsq : S_unit * S_unit = 1 := by
      apply Subtype.ext; dsimp only [S_unit]; split_ifs
      · exact spinSwapCirc_sq_eq_one N
      · simp
    rw [hsq, QRegister.embedUnitary_one, show (1 : Unitary (2 ^ n)).1 = 1 from rfl, Matrix.one_mulVec]

/-! ## Section 3: Exact `embed_cswapPair_eq_bodySwap` -/

private theorem embed_cswapPair_eq_bodySwap {N bSel n : ℕ}
    (rBody : QRegister (2 * N + (bSel + bSel) + 2 + 1) n)
    (ctrl : Wire n) (h_bc : rBody.DisjointWires (QRegister.singleton ctrl))
    (rCP : QRegister (1 + (bSel + bSel) + 2 + 1) n)
    (h_0 : rCP 0 = ctrl)
    (h_mu : ∀ a : Fin bSel, rCP ⟨1 + a.val, by omega⟩ = rBody ⟨2 * N + a.val, by omega⟩)
    (h_nu : ∀ b : Fin bSel, rCP ⟨1 + bSel + b.val, by omega⟩ = rBody ⟨2 * N + bSel + b.val, by omega⟩)
    (h_sig : rCP ⟨1 + (bSel + bSel), by omega⟩ = rBody ⟨2 * N + (bSel + bSel), by omega⟩)
    (h_tau : rCP ⟨1 + (bSel + bSel) + 1, by omega⟩ = rBody ⟨2 * N + (bSel + bSel) + 1, by omega⟩)
    (h_sw : rCP ⟨1 + (bSel + bSel) + 2, by omega⟩ = rBody ⟨2 * N + (bSel + bSel) + 2, by omega⟩)
    (γ : BitAssignment n) :
    (rCP.embedUnitary (cswapPairUnitary bSel)).1 *ᵥ ket γ =
      if γ ctrl = 1 then
        (rBody.embedUnitary (thcSelectBodySwap N bSel)).1 *ᵥ ket γ
      else ket γ := by
  unfold cswapPairUnitary thcSelectBodySwap
  rw [embedUnitary_bitPermUnitary_mulVec_ket rCP]
  have h0_eq : (fun i ↦ γ (rCP i)) 0 = γ ctrl := congrArg γ h_0
  by_cases hc : γ ctrl = 1
  · rw [ite_eq_left hc, embedUnitary_bitPermUnitary_mulVec_ket rBody]
    congr 1; funext idx
    by_cases hmb : idx ∈ Set.range rBody.wires
    · obtain ⟨j, rfl⟩ := hmb; rw [writeReg_apply_reg]
      have hj := j.isLt
      by_cases h1 : j.val < 2 * N
      · have hnot : rBody j ∉ Set.range rCP.wires := by
          rintro ⟨x, hx⟩; have hxlt := x.isLt
          by_cases x0 : x.val = 0
          · rw [show x = 0 from Fin.ext x0, h_0] at hx; exact h_bc.ne j 0 hx.symm
          · by_cases x1 : x.val < 1 + bSel
            · have : x = ⟨1 + (x.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, h_mu ⟨x.val - 1, by omega⟩] at hx
              have := congrArg Fin.val (rBody.wires.injective hx); dsimp at this; omega
            · by_cases x2 : x.val < 1 + 2 * bSel
              · have : x = ⟨1 + bSel + (x.val - 1 - bSel), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, h_nu ⟨x.val - 1 - bSel, by omega⟩] at hx
                have := congrArg Fin.val (rBody.wires.injective hx); dsimp at this; omega
              · by_cases x3 : x.val = 1 + (bSel + bSel)
                · rw [show x = ⟨1 + (bSel + bSel), by omega⟩ from Fin.ext x3, h_sig] at hx
                  have := congrArg Fin.val (rBody.wires.injective hx); dsimp at this; omega
                · by_cases x4 : x.val = 1 + (bSel + bSel) + 1
                  · rw [show x = ⟨1 + (bSel + bSel) + 1, by omega⟩ from Fin.ext x4, h_tau] at hx
                    have := congrArg Fin.val (rBody.wires.injective hx); dsimp at this; omega
                  · rw [show x = ⟨1 + (bSel + bSel) + 2, by omega⟩ from Fin.ext (by dsimp; omega), h_sw] at hx
                    have := congrArg Fin.val (rBody.wires.injective hx); dsimp at this; omega
        rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
        dsimp only [Equiv.coe_fn_mk, thcPairSwapFun]; rw [dif_pos h1]
      · by_cases h2 : j.val < 2 * N + bSel
        · have hj_eq : rBody j = rCP ⟨1 + (j.val - 2 * N), by omega⟩ := by
            rw [h_mu ⟨j.val - 2 * N, by omega⟩]; congr 1; apply Fin.ext; dsimp; omega
          rw [hj_eq, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cswapPairFun, thcPairSwapFun]
          rw [ite_eq_left (h0_eq.trans hc), if_neg (by dsimp; omega), dif_pos (by dsimp; omega),
            dif_neg h1, dif_pos h2]
          have : (⟨1 + (j.val - 2 * N) + bSel, by omega⟩ : Fin (1 + (bSel + bSel) + 2 + 1)) =
              ⟨1 + bSel + (j.val - 2 * N), by omega⟩ := Fin.ext (by dsimp; omega)
          exact congrArg γ (by rw [this, h_nu ⟨j.val - 2 * N, by omega⟩]; congr 1; apply Fin.ext; dsimp; omega)
        · by_cases h3 : j.val < 2 * N + 2 * bSel
          · have hj_eq : rBody j = rCP ⟨1 + bSel + (j.val - 2 * N - bSel), by omega⟩ := by
              rw [h_nu ⟨j.val - 2 * N - bSel, by omega⟩]; congr 1; apply Fin.ext; dsimp; omega
            rw [hj_eq, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cswapPairFun, thcPairSwapFun]
            rw [ite_eq_left (h0_eq.trans hc), if_neg (by dsimp; omega), dif_neg (by dsimp; omega),
              dif_pos (by dsimp; omega), dif_neg h1, dif_neg h2, dif_pos h3]
            have : (⟨1 + bSel + (j.val - 2 * N - bSel) - bSel, by omega⟩ : Fin (1 + (bSel + bSel) + 2 + 1)) =
                ⟨1 + (j.val - 2 * N - bSel), by omega⟩ := Fin.ext (by dsimp; omega)
            exact congrArg γ (by rw [this, h_mu ⟨j.val - 2 * N - bSel, by omega⟩]; congr 1; apply Fin.ext; dsimp; omega)
          · by_cases h4 : j.val = 2 * N + 2 * bSel
            · have hj_eq : rBody j = rCP ⟨1 + (bSel + bSel), by omega⟩ := by
                rw [h_sig]; congr 1; apply Fin.ext; dsimp; omega
              rw [hj_eq, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cswapPairFun, thcPairSwapFun]
              rw [ite_eq_left (h0_eq.trans hc), if_neg (by dsimp; omega), dif_neg (by dsimp; omega),
                dif_neg (by dsimp; omega), if_pos (by dsimp; omega),
                dif_neg h1, dif_neg h2, dif_neg h3, if_pos h4]
              exact congrArg γ (by
                have hs1 : (⟨1 + 2 * bSel + 1, by omega⟩ : Fin (1 + (bSel + bSel) + 2 + 1)) =
                    ⟨1 + (bSel + bSel) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hs1, h_tau]; congr 1; apply Fin.ext; dsimp; omega)
            · by_cases h5 : j.val = 2 * N + 2 * bSel + 1
              · have hj_eq : rBody j = rCP ⟨1 + (bSel + bSel) + 1, by omega⟩ := by
                  rw [h_tau]; congr 1; apply Fin.ext; dsimp; omega
                rw [hj_eq, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cswapPairFun, thcPairSwapFun]
                rw [ite_eq_left (h0_eq.trans hc), if_neg (by dsimp; omega), dif_neg (by dsimp; omega),
                  dif_neg (by dsimp; omega), if_neg (by dsimp; omega), if_pos (by dsimp; omega),
                  dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_pos h5]
                exact congrArg γ (by
                  have hs0 : (⟨1 + 2 * bSel, by omega⟩ : Fin (1 + (bSel + bSel) + 2 + 1)) =
                      ⟨1 + (bSel + bSel), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hs0, h_sig]; congr 1; apply Fin.ext; dsimp; omega)
              · have h6 : j.val = 2 * N + 2 * bSel + 2 := by omega
                have hj_eq : rBody j = rCP ⟨1 + (bSel + bSel) + 2, by omega⟩ := by
                  rw [h_sw]; congr 1; apply Fin.ext; dsimp; omega
                rw [hj_eq, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cswapPairFun, thcPairSwapFun]
                rw [ite_eq_left (h0_eq.trans hc), if_neg (by dsimp; omega), dif_neg (by dsimp; omega),
                  dif_neg (by dsimp; omega), if_neg (by dsimp; omega), if_neg (by dsimp; omega),
                  dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4, if_neg h5, h_sw]
                exact congrArg (· + 1) (congrArg γ (congrArg rBody.wires (Fin.ext (by dsimp; omega))))
    · rw [writeReg_apply_of_not_mem _ _ _ _ hmb]
      by_cases h0 : idx = rCP 0
      · rw [h0, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cswapPairFun]
        rw [ite_eq_left (h0_eq.trans hc)]; simp
      · have hnot : idx ∉ Set.range rCP.wires := by
          rintro ⟨x, hx⟩; have hxlt := x.isLt
          by_cases x0 : x.val = 0
          · exact h0 (hx.symm.trans (congrArg rCP.wires (Fin.ext x0)))
          · by_cases x1 : x.val < 1 + bSel
            · have : x = ⟨1 + (x.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, h_mu ⟨x.val - 1, by omega⟩] at hx; exact hmb ⟨_, hx⟩
            · by_cases x2 : x.val < 1 + 2 * bSel
              · have : x = ⟨1 + bSel + (x.val - 1 - bSel), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, h_nu ⟨x.val - 1 - bSel, by omega⟩] at hx; exact hmb ⟨_, hx⟩
              · by_cases x3 : x.val = 1 + (bSel + bSel)
                · rw [show x = ⟨1 + (bSel + bSel), by omega⟩ from Fin.ext x3, h_sig] at hx
                  exact hmb ⟨_, hx⟩
                · by_cases x4 : x.val = 1 + (bSel + bSel) + 1
                  · rw [show x = ⟨1 + (bSel + bSel) + 1, by omega⟩ from Fin.ext x4, h_tau] at hx
                    exact hmb ⟨_, hx⟩
                  · rw [show x = ⟨1 + (bSel + bSel) + 2, by omega⟩ from Fin.ext (by dsimp; omega), h_sw] at hx
                    exact hmb ⟨_, hx⟩
        exact writeReg_apply_of_not_mem _ _ _ _ hnot
  · rw [ite_eq_right hc]; congr 1; funext idx
    by_cases hm : idx ∈ Set.range rCP.wires
    · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
      dsimp only [Equiv.coe_fn_mk, cswapPairFun]
      rw [ite_eq_right (by rw [h_0]; exact hc)]
    · exact writeReg_apply_of_not_mem _ _ _ _ hm

/-! ## Section 4: `thcSelectDyn_cat` -/

/-- Generic `andBracket` conjugation lemma with completely opaque body/control registers
and unitaries — prevents `whnf` from unfolding `rBody` or `orbitalReflectOnBody`! -/
private theorem toff_conj_body_pair {n mBody : ℕ}
    (rBody : QRegister mBody n) (rCtrl3 : QRegister 3 n)
    (h_b_c3 : rBody.DisjointWires rCtrl3)
    (ancAnd : Wire n)
    (h_b_a : rBody.DisjointWires (QRegister.singleton ancAnd))
    (h_c3_a : rCtrl3.DisjointWires (QRegister.singleton ancAnd))
    (U_pair : Unitary (2 ^ mBody))
    (U_body : Unitary (2 ^ ((mBody + 3) + 1)))
    (h_step : ∀ δ : BitAssignment n,
      (((rBody.concat rCtrl3 h_b_c3).concat (QRegister.singleton ancAnd)
        (disjoint_concat_left h_b_c3 h_b_a h_c3_a)).embedUnitary U_body).1 *ᵥ ket δ =
      if δ ancAnd = 1 then (rBody.embedUnitary U_pair).1 *ᵥ ket δ else ket δ) :
    let rTarget := rBody.concat rCtrl3 h_b_c3
    let h_t_a := disjoint_concat_left h_b_c3 h_b_a h_c3_a
    let rTA := rTarget.concat (QRegister.singleton ancAnd) h_t_a
    let i1 : Wire (mBody + 3) := Fin.natAdd mBody 0
    let i2 : Wire (mBody + 3) := Fin.natAdd mBody 2
    let hi12 : i1 ≠ i2 := by
      intro h; have := congrArg Fin.val h; simp [i1, i2, Fin.val_natAdd] at this
    let U_eff_br : Unitary (2 ^ (mBody + 3)) :=
      blockDiagUnitary fun s : BitAssignment 3 ↦ if s 0 = 1 ∧ s 2 = 1 then U_pair else 1
    (QRegister.singleton ancAnd).basisOutcomeProjector 0 *
      (Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
        (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 *
      (rTA.embedUnitary U_body).1 =
    (QRegister.singleton ancAnd).basisOutcomeProjector 0 *
      (rTarget.embedUnitary U_eff_br).1 *
      (Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
        (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 := by
  intro rTarget h_t_a rTA i1 i2 hi12 U_eff_br
  let rPa := (QRegister.singleton ancAnd).basisOutcomeProjector 0
  have hPa_ket : ∀ β : BitAssignment n,
      rPa *ᵥ ket β = (if β ancAnd = 0 then (1 : ℂ) else 0) • ket β := fun β ↦ by
    rw [show rPa = (QRegister.singleton ancAnd).basisOutcomeProjector 0 from rfl,
      ket_basisOutcomeProjector_zero]
    by_cases h : β ancAnd = 0
    · rw [ite_eq_left (fun i ↦ by fin_cases i; exact h), ite_eq_left h, one_smul]
    · rw [ite_eq_right (fun hall ↦ h (hall 0)), ite_eq_right h, zero_smul]
  apply matrix_ext_ket; intro δ
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_step δ]
  let δ' := Function.update δ ancAnd (δ ancAnd + δ (rTarget i1) * δ (rTarget i2))
  have hT_ket : ∀ β : BitAssignment n,
      (Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
        (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 *ᵥ ket β =
      ket (Function.update β ancAnd (β ancAnd + β (rTarget i1) * β (rTarget i2))) :=
    fun β ↦ ket_TOFF _ _ _ _ _ _ β
  have hbit : ∀ x y : ZMod 2, x * y = 1 ↔ x = 1 ∧ y = 1 := fun x y ↦ by
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide
  have hδ'_anc : δ' ancAnd = 0 ↔ δ ancAnd = δ (rTarget i1) * δ (rTarget i2) := by
    dsimp only [δ']; rw [Function.update_self]
    constructor
    · intro h; have := congrArg (· + δ (rTarget i1) * δ (rTarget i2)) h
      simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this; exact this
    · intro h; rw [h, CharTwo.add_self_eq_zero]
  have hRHS_eq : (rTarget.embedUnitary U_eff_br).1 *ᵥ ket δ' =
      if δ' (rTarget i1) = 1 ∧ δ' (rTarget i2) = 1 then
        (rBody.embedUnitary U_pair).1 *ᵥ ket δ'
      else ket δ' := by
    dsimp only [U_eff_br]; rw [embed_blockDiag_ket rTarget _ δ']
    have hreg : regComp rTarget (QRegister.block 0 mBody (by omega)) = rBody := by
      ext q; congr 1
      change rTarget (QRegister.block 0 mBody _ q) = rBody q
      have : QRegister.block 0 mBody (by omega) q = Fin.castAdd 3 q := Fin.ext (by simp [QRegister.block])
      rw [this, QRegister.concat_apply_left]
    have hs0 : δ' (rTarget (Fin.natAdd mBody 0)) = δ' (rTarget i1) := rfl
    have hs2 : δ' (rTarget (Fin.natAdd mBody 2)) = δ' (rTarget i2) := rfl
    rw [hreg, hs0, hs2]
    by_cases h12' : δ' (rTarget i1) = 1 ∧ δ' (rTarget i2) = 1
    · rw [ite_eq_left h12', ite_eq_left h12']
    · rw [ite_eq_right h12', ite_eq_right h12', QRegister.embedUnitary_one,
        OneMemClass.coe_one, Matrix.one_mulVec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT_ket δ, hRHS_eq]
  have h_i1_eq : δ' (rTarget i1) = δ (rTarget i1) := Function.update_of_ne (h_t_a.ne i1 0) _ _
  have h_i2_eq : δ' (rTarget i2) = δ (rTarget i2) := Function.update_of_ne (h_t_a.ne i2 0) _ _
  rw [h_i1_eq, h_i2_eq]
  have ha_not_b : ancAnd ∉ Set.range rBody.wires := by
    rintro ⟨j, hj⟩; exact h_b_a.ne j 0 (by simpa [QRegister.singleton_apply] using hj)
  have hi1_not_b : rTarget i1 ∉ Set.range rBody.wires := by
    rintro ⟨j, hj⟩
    exact h_b_c3.ne j 0 (hj.trans (QRegister.concat_apply_right rBody rCtrl3 _ 0))
  have hi2_not_b : rTarget i2 ∉ Set.range rBody.wires := by
    rintro ⟨j, hj⟩
    exact h_b_c3.ne j 2 (hj.trans (QRegister.concat_apply_right rBody rCtrl3 _ 2))
  by_cases ha : δ' ancAnd = 0
  · have hiff : δ ancAnd = 1 ↔ δ (rTarget i1) = 1 ∧ δ (rTarget i2) = 1 := by
      rw [hδ'_anc.mp ha, hbit]
    by_cases h12 : δ (rTarget i1) = 1 ∧ δ (rTarget i2) = 1
    · rw [ite_eq_left (hiff.mpr h12), ite_eq_left h12,
        QRegister.embedUnitary_val, embedMatrix_mulVec_ket rBody U_pair.1 δ,
        embedMatrix_mulVec_ket rBody U_pair.1 δ',
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      have hloc_eq : localIdx rBody δ' = localIdx rBody δ := by
        apply (basisBits _).injective
        simp only [localIdx, Equiv.apply_symm_apply]
        funext j
        exact Function.update_of_ne (by
          have hne := h_b_a.ne j 0; simpa [QRegister.singleton_apply] using hne) _ _
      rw [hloc_eq, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul]; congr 1
      have hT_comm : (Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
          (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 *ᵥ
          ket (writeReg δ rBody (basisBits _ l)) =
          ket (writeReg δ' rBody (basisBits _ l)) := by
        rw [hT_ket]; congr 1; funext idx
        by_cases hm : idx = ancAnd
        · rw [hm, Function.update_self,
            writeReg_apply_of_not_mem δ rBody _ ancAnd ha_not_b,
            writeReg_apply_of_not_mem δ rBody _ (rTarget i1) hi1_not_b,
            writeReg_apply_of_not_mem δ rBody _ (rTarget i2) hi2_not_b,
            writeReg_apply_of_not_mem δ' rBody _ ancAnd ha_not_b]
          exact (Function.update_self ancAnd _ δ).symm
        · rw [Function.update_of_ne hm]
          by_cases hmb : idx ∈ Set.range rBody.wires
          · obtain ⟨j, rfl⟩ := hmb; rw [writeReg_apply_reg, writeReg_apply_reg]
          · rw [writeReg_apply_of_not_mem _ _ _ _ hmb, writeReg_apply_of_not_mem _ _ _ _ hmb]
            exact (Function.update_of_ne hm _ _).symm
      rw [hT_comm, Matrix.mulVec_smul,
        show (QRegister.singleton ancAnd).basisOutcomeProjector 0 = rPa from rfl, hPa_ket]
    · rw [ite_eq_right (mt hiff.mp h12), ite_eq_right h12, hT_ket δ,
        show (QRegister.singleton ancAnd).basisOutcomeProjector 0 = rPa from rfl]
  · have hkill : ∀ (β : BitAssignment n), β ancAnd = δ' ancAnd →
        rPa *ᵥ ((rBody.embedUnitary U_pair).1 *ᵥ ket β) = 0 := fun β hβ ↦ by
      rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket rBody U_pair.1 β, Matrix.mulVec_sum]
      apply Finset.sum_eq_zero; intro l _
      rw [Matrix.mulVec_smul, hPa_ket,
        ite_eq_right (by rw [writeReg_apply_of_not_mem _ _ _ _ ha_not_b, hβ]; exact ha),
        zero_smul, smul_zero]
    have hkill_T : ∀ (β : BitAssignment n), β ancAnd = δ ancAnd →
        β (rTarget i1) = δ (rTarget i1) → β (rTarget i2) = δ (rTarget i2) →
        rPa *ᵥ ((Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
          (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 *ᵥ
          ((rBody.embedUnitary U_pair).1 *ᵥ ket β)) = 0 := fun β hβ hβ1 hβ2 ↦ by
      rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket rBody U_pair.1 β,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      apply Finset.sum_eq_zero; intro l _
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hT_ket, hPa_ket]
      have h1 := (writeReg_apply_of_not_mem β rBody (basisBits _ l) ancAnd ha_not_b).trans hβ
      have h2 := (writeReg_apply_of_not_mem β rBody (basisBits _ l) (rTarget i1) hi1_not_b).trans hβ1
      have h3 := (writeReg_apply_of_not_mem β rBody (basisBits _ l) (rTarget i2) hi2_not_b).trans hβ2
      have hupd : Function.update (writeReg β rBody (basisBits _ l)) ancAnd
          (writeReg β rBody (basisBits _ l) ancAnd +
            writeReg β rBody (basisBits _ l) (rTarget i1) *
              writeReg β rBody (basisBits _ l) (rTarget i2)) ancAnd = δ' ancAnd := by
        rw [Function.update_self, h1, h2, h3]
        exact (Function.update_self ancAnd _ δ).symm
      rw [ite_eq_right (by rw [hupd]; exact ha), zero_smul, smul_zero]
    split_ifs
    · rw [hkill_T δ rfl rfl rfl, hkill δ' rfl]
    · rw [hkill_T δ rfl rfl rfl, hPa_ket, ite_eq_right ha, zero_smul]
    · rw [hT_ket δ, hPa_ket, ite_eq_right ha, zero_smul, hkill δ' rfl]
    · rw [hT_ket δ, hPa_ket, ite_eq_right ha, zero_smul]

/-- Generic algebraic recombination of `X · U_br · Z1 · CZ · X` into `blockDiagUnitary`
with completely opaque `Z1_op, Sp_op` — avoids `whnf`! -/
private theorem thcSelect_alg_eq {mBody : ℕ}
    (Z1_op Sp_op : Unitary (2 ^ mBody))
    (U_Z1 : Unitary (2 ^ (mBody + 3)))
    (hZ1_k : ∀ δ : BitAssignment (mBody + 3),
      U_Z1.1 *ᵥ ket δ =
      if δ (Fin.natAdd mBody 0) = 1 then
        ((QRegister.block 0 mBody (by omega) : QRegister mBody (mBody + 3)).embedUnitary Z1_op).1 *ᵥ ket δ
      else ket δ) :
    let i1 : Wire (mBody + 3) := Fin.natAdd mBody 0
    let i2 : Wire (mBody + 3) := Fin.natAdd mBody 2
    let UX_op : Unitary (2 ^ (mBody + 3)) :=
      (QRegister.singleton i1).embedUnitary (Circuit.X (0 : Wire 1)).eval
    let UCZ_op : Unitary (2 ^ (mBody + 3)) :=
      (QRegister.pair i1 (Fin.natAdd mBody 1)
        (by intro h; have := congrArg Fin.val h; simp [i1, Fin.val_natAdd] at this)).embedUnitary
        (czCirc (0 : Wire 2) 1 (by decide)).eval
    let U_eff_br : Unitary (2 ^ (mBody + 3)) :=
      blockDiagUnitary fun s : BitAssignment 3 ↦ if s 0 = 1 ∧ s 2 = 1 then Z1_op * Sp_op else 1
    UX_op * (U_eff_br * (U_Z1 * (UCZ_op * UX_op))) =
      blockDiagUnitary fun s : BitAssignment 3 ↦
        if s 0 = 1 then 1
        else (if s 1 = 1 then (⟨-(1 : Operator _), by simp⟩ : Unitary _) else 1) *
             (if s 2 = 1 then Z1_op * (Sp_op * Z1_op) else Z1_op) := by
  intro i1 i2 UX_op UCZ_op U_eff_br
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  let s : BitAssignment 3 := fun j ↦ γ (Fin.natAdd mBody j)
  let rB_w : QRegister mBody (mBody + 3) := QRegister.block 0 mBody (by omega)
  have hX_k : ∀ δ : BitAssignment (mBody + 3),
      UX_op.1 *ᵥ ket δ = ket (Function.update δ i1 (δ i1 + 1)) := fun δ ↦ by
    dsimp only [UX_op]; rw [Circuit.X, Circuit.eval_gate, QRegister.embedUnitary_val]
    have h1 := ket_X i1 δ
    change ((QRegister.singleton i1).embedUnitary
      (QRegister.singleton (0 : Wire 1) |>.embedUnitary PrimitiveGate.X.eval)).1 *ᵥ ket δ = _
    rw [← embedUnitary_regComp,
      show regComp (QRegister.singleton i1) (QRegister.singleton (0 : Wire 1)) =
        QRegister.singleton i1 by ext j; fin_cases j; rfl]
    exact h1
  have hCZ_k : ∀ δ : BitAssignment (mBody + 3),
      UCZ_op.1 *ᵥ ket δ = (if δ i1 = 1 ∧ δ (Fin.natAdd mBody 1) = 1 then (-1 : ℂ) else 1) • ket δ :=
    fun δ ↦ embed_cz_ket i1 (Fin.natAdd mBody 1) _ δ
  have hBr_k : ∀ δ : BitAssignment (mBody + 3),
      U_eff_br.1 *ᵥ ket δ =
      if δ i1 = 1 ∧ δ i2 = 1 then (rB_w.embedUnitary (Z1_op * Sp_op)).1 *ᵥ ket δ else ket δ := fun δ ↦ by
    have h1 := embed_blockDiag_ket (QRegister.whole (mBody + 3))
      (fun s' : BitAssignment 3 ↦ if s' 0 = 1 ∧ s' 2 = 1 then Z1_op * Sp_op else 1) δ
    rw [QRegister.whole_embedUnitary] at h1
    rw [show U_eff_br = blockDiagUnitary _ from rfl, h1]
    have hreg : regComp (QRegister.whole (mBody + 3)) (QRegister.block 0 mBody (by omega)) = rB_w := by
      ext q; simp [QRegister.whole, rB_w, QRegister.block]
    rw [hreg]
    have h0 : δ ((QRegister.whole (mBody + 3)).wires (Fin.natAdd mBody 0)) = δ i1 := rfl
    have h2 : δ ((QRegister.whole (mBody + 3)).wires (Fin.natAdd mBody 2)) = δ i2 := rfl
    simp only [h0, h2]
    by_cases h12 : δ i1 = 1 ∧ δ i2 = 1
    · rw [ite_eq_left h12, ite_eq_left h12]
    · rw [ite_eq_right h12, ite_eq_right h12, QRegister.embedUnitary_one,
        OneMemClass.coe_one, Matrix.one_mulVec]
  have hRHS_k :
      (blockDiagUnitary fun s' : BitAssignment 3 ↦
        if s' 0 = 1 then 1
        else (if s' 1 = 1 then (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) else 1) *
             (if s' 2 = 1 then Z1_op * (Sp_op * Z1_op) else Z1_op)).1 *ᵥ ket γ =
      (rB_w.embedUnitary (if s 0 = 1 then 1
        else (if s 1 = 1 then (⟨-(1 : Operator _), by simp⟩ : Unitary _) else 1) *
             (if s 2 = 1 then Z1_op * (Sp_op * Z1_op) else Z1_op))).1 *ᵥ ket γ := by
    have h1 := embed_blockDiag_ket (QRegister.whole (mBody + 3))
      (fun s' : BitAssignment 3 ↦ if s' 0 = 1 then 1
        else (if s' 1 = 1 then (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) else 1) *
             (if s' 2 = 1 then Z1_op * (Sp_op * Z1_op) else Z1_op)) γ
    rw [QRegister.whole_embedUnitary] at h1; exact h1
  have hi1_not : i1 ∉ Set.range rB_w.wires := by
    rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp [rB_w, QRegister.block, i1, Fin.val_natAdd] at this; omega
  have hi2_not : i2 ∉ Set.range rB_w.wires := by
    rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp [rB_w, QRegister.block, i2, Fin.val_natAdd] at this; omega
  have hX_comm_B : ∀ (U : Unitary (2 ^ mBody)) (δ : BitAssignment (mBody + 3)),
      UX_op.1 *ᵥ ((rB_w.embedUnitary U).1 *ᵥ ket δ) =
      (rB_w.embedUnitary U).1 *ᵥ ket (Function.update δ i1 (δ i1 + 1)) := fun U δ ↦ by
    rw [show (rB_w.embedUnitary U).1 = rB_w.embedMatrix U.1 from rfl,
      embedMatrix_mulVec_ket rB_w U.1 δ, embedMatrix_mulVec_ket rB_w U.1 _, Matrix.mulVec_sum]
    have hloc : localIdx rB_w (Function.update δ i1 (δ i1 + 1)) = localIdx rB_w δ := by
      apply (basisBits mBody).injective
      simp only [localIdx, Equiv.apply_symm_apply]
      funext j
      exact Function.update_of_ne (by
        intro h; have hv : (rB_w j).val = i1.val := congrArg Fin.val h
        have h1 : (rB_w j).val = j.val := Nat.zero_add j.val
        have h2 : i1.val = mBody := by simp [i1, Fin.val_natAdd]
        exact absurd (h1.symm.trans (hv.trans h2)) (Nat.ne_of_lt j.isLt)) _ _
    rw [hloc]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, hX_k]; congr 2; funext idx
    by_cases hm : idx = i1
    · rw [hm, Function.update_self,
        writeReg_apply_of_not_mem _ _ _ _ hi1_not,
        writeReg_apply_of_not_mem _ _ _ _ hi1_not,
        Function.update_self]
    · rw [Function.update_of_ne hm]
      by_cases hmb : idx ∈ Set.range rB_w.wires
      · obtain ⟨j, rfl⟩ := hmb; rw [writeReg_apply_reg, writeReg_apply_reg]
      · rw [writeReg_apply_of_not_mem _ _ _ _ hmb, writeReg_apply_of_not_mem _ _ _ _ hmb,
          Function.update_of_ne hm]
  have hZ_inv : ∀ (U : Unitary (2 ^ mBody)) (δ : BitAssignment (mBody + 3)),
      δ i1 = 1 → U_eff_br.1 *ᵥ ((rB_w.embedUnitary U).1 *ᵥ ket δ) =
      (if δ i2 = 1 then (rB_w.embedUnitary ((Z1_op * Sp_op) * U)).1 *ᵥ ket δ
       else (rB_w.embedUnitary U).1 *ᵥ ket δ) := fun U δ hi1 ↦ by
    have hW_i1 : ∀ l, writeReg δ rB_w (basisBits _ l) i1 = δ i1 :=
      fun l ↦ writeReg_apply_of_not_mem _ _ _ _ hi1_not
    have hW_i2 : ∀ l, writeReg δ rB_w (basisBits _ l) i2 = δ i2 :=
      fun l ↦ writeReg_apply_of_not_mem _ _ _ _ hi2_not
    rw [show (rB_w.embedUnitary U).1 = rB_w.embedMatrix U.1 from rfl,
      embedMatrix_mulVec_ket rB_w U.1 δ, Matrix.mulVec_sum]
    by_cases hi2 : δ i2 = 1
    · rw [ite_eq_left hi2, ← embedUnitary_mul_ket,
        show (rB_w.embedUnitary U).1 = rB_w.embedMatrix U.1 from rfl,
        embedMatrix_mulVec_ket rB_w U.1 δ, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 := hBr_k (writeReg δ rB_w (basisBits _ l))
      rw [ite_eq_left ⟨(hW_i1 l).trans hi1, (hW_i2 l).trans hi2⟩] at h1
      exact (Matrix.mulVec_smul _ _ _).trans ((congrArg (U.1 l (localIdx rB_w δ) • ·) h1).trans (Matrix.mulVec_smul _ _ _).symm)
    · rw [ite_eq_right hi2]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 := hBr_k (writeReg δ rB_w (basisBits _ l))
      rw [ite_eq_right (fun h ↦ hi2 ((hW_i2 l).symm.trans h.2))] at h1
      exact (Matrix.mulVec_smul _ _ _).trans (congrArg (U.1 l (localIdx rB_w δ) • ·) h1)
  rw [hRHS_k]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [hX_k γ]
  set γ1 := Function.update γ i1 (γ i1 + 1)
  have hγ1_rev : Function.update γ1 i1 (γ1 i1 + 1) = γ := by
    funext idx; by_cases h : idx = i1
    · subst h; simp [γ1, add_assoc, CharTwo.add_self_eq_zero]
    · simp [γ1, h]
  have hγ1_s1 : γ1 (Fin.natAdd mBody 1) = s 1 :=
    Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [i1, Fin.val_natAdd] at this) _ _
  have hγ1_s2 : γ1 i2 = s 2 :=
    Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [i1, i2, Fin.val_natAdd] at this) _ _
  let neg1 : Unitary (2 ^ mBody) := ⟨-(1 : Operator _), by simp⟩
  have hs0_ne1 : s 0 = 0 → s 0 ≠ 1 := fun h ↦ by rw [h]; decide
  have hs1_ne1 : s 1 = 0 → s 1 ≠ 1 := fun h ↦ by rw [h]; decide
  rcases bit_cases (s 0) with hs0 | hs0
  · have h1 : γ1 i1 = 1 := by simp [γ1, i1, s, hs0]
    rw [hCZ_k, hγ1_s1,
      show (if γ1 i1 = 1 ∧ s 1 = 1 then (-1 : ℂ) else 1) = (if s 1 = 1 then -1 else 1) by simp [h1]]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hZ1_k, ite_eq_left h1,
      hZ_inv Z1_op γ1 h1, hγ1_s2]
    rcases bit_cases (s 1) with hs1 | hs1
    · rw [ite_eq_right (hs1_ne1 hs1), one_smul, ite_eq_right (hs0_ne1 hs0),
        ite_eq_right (hs1_ne1 hs1), one_mul]
      by_cases hs2 : s 2 = 1
      · rw [ite_eq_left hs2, ite_eq_left hs2, hX_comm_B _ γ1, hγ1_rev, mul_assoc]
      · rw [ite_eq_right hs2, ite_eq_right hs2, hX_comm_B _ γ1, hγ1_rev]
    · rw [ite_eq_left hs1, ite_eq_right (hs0_ne1 hs0), ite_eq_left hs1]
      have hneg_act : ∀ (U : Unitary (2 ^ mBody)),
          (rB_w.embedUnitary (neg1 * U)).1 *ᵥ ket γ =
            (-1 : ℂ) • ((rB_w.embedUnitary U).1 *ᵥ ket γ) := fun U ↦ by
        rw [QRegister.embedUnitary_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [show (rB_w.embedUnitary neg1).1 = rB_w.embedMatrix (-(1 : Operator _)) from rfl]
        have hemb_neg : rB_w.embedMatrix (-(1 : Operator _)) = -(1 : Operator (2 ^ (mBody + 3))) := by
          apply matrix_ext_ket; intro β
          rw [embedMatrix_mulVec_ket, Matrix.neg_mulVec, Matrix.one_mulVec]
          have h1 : ∀ l : Fin (2 ^ mBody),
              (-(1 : Operator (2 ^ mBody))) l (localIdx rB_w β) =
                if l = localIdx rB_w β then (-1 : ℂ) else 0 := fun l ↦ by
            by_cases hl : l = localIdx rB_w β <;> simp [Matrix.one_apply, hl]
          simp_rw [h1, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have hw_id : writeReg β rB_w (basisBits mBody (localIdx rB_w β)) = β := by
            funext idx; by_cases hm : idx ∈ Set.range rB_w.wires
            · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
              exact congrFun (Equiv.apply_symm_apply (basisBits mBody) _) j
            · exact writeReg_apply_of_not_mem _ _ _ _ hm
          rw [hw_id, neg_one_smul]
        rw [hemb_neg, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]
      by_cases hs2 : s 2 = 1
      · rw [ite_eq_left hs2, ite_eq_left hs2, hX_comm_B _ γ1, hγ1_rev, mul_assoc]
        exact (hneg_act (Z1_op * (Sp_op * Z1_op))).symm
      · rw [ite_eq_right hs2, ite_eq_right hs2, hX_comm_B _ γ1, hγ1_rev]
        exact (hneg_act Z1_op).symm
  · have h0 : γ1 i1 = 0 := by
      have hg : γ i1 = 1 := hs0
      dsimp only [γ1]; rw [Function.update_self, hg]; decide
    rw [hCZ_k, ite_eq_right (fun h ↦ by have := h.1; rw [h0] at this; exact absurd this (by decide)),
      one_smul, hZ1_k, ite_eq_right (fun h ↦ by rw [h0] at h; exact absurd h (by decide)),
      hBr_k, ite_eq_right (fun h ↦ by have := h.1; rw [h0] at this; exact absurd this (by decide)),
      hX_k, hγ1_rev, ite_eq_left hs0,
      QRegister.embedUnitary_one, OneMemClass.coe_one, Matrix.one_mulVec]

/-- Opaque linearity helper: avoids `whnf` unfolding `rBody` or `orbitalReflectDeintUnitary`. -/
private theorem mulVec_embed_cond {n m1 m2 : ℕ}
    (rD : QRegister m1 n) (rB : QRegister m2 n) (anc : Wire n)
    (h_ba : rB.DisjointWires (QRegister.singleton anc))
    (U_big : Unitary (2 ^ m1)) (U1 U2 : Unitary (2 ^ m2))
    (hU1 : ∀ β : BitAssignment n,
      (rD.embedUnitary U_big).1 *ᵥ ket β =
      if β anc = 1 then (rB.embedUnitary U1).1 *ᵥ ket β else ket β)
    (δ : BitAssignment n) (ha : δ anc = 1) :
    (rD.embedUnitary U_big).1 *ᵥ ((rB.embedUnitary U2).1 *ᵥ ket δ) =
    (rB.embedUnitary U1).1 *ᵥ ((rB.embedUnitary U2).1 *ᵥ ket δ) := by
  have ha_not : anc ∉ Set.range rB.wires := by
    rintro ⟨j, hj⟩; exact h_ba.ne j 0 (by simpa [QRegister.singleton_apply] using hj)
  rw [show (rB.embedUnitary U2).1 = rB.embedMatrix U2.1 from rfl,
    embedMatrix_mulVec_ket rB U2.1 δ, Matrix.mulVec_sum, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    have ha' : writeReg δ rB (basisBits _ l) anc = 1 :=
      (writeReg_apply_of_not_mem δ rB _ anc ha_not).trans ha
    have h1 := hU1 (writeReg δ rB (basisBits _ l))
    rw [ite_eq_left ha'] at h1
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h1]

/-- Generic coordinate-matching helper for `rED1`/`rED2`, completely independent of
concrete registers and proofs so Lean never unfolds `rSys.concat ...` in `Fin.addCases`. -/
private theorem concat_deint_coord {n N bSel mT : ℕ}
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rMu : QRegister bSel n) (rSig : Wire n)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMu)
    (h_cs : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sm : rSys.DisjointWires rMu)
    (h_sg_s : (QRegister.singleton rSig).DisjointWires rSys)
    (h_sg_c : (QRegister.singleton rSig).DisjointWires (QRegister.singleton ctrl))
    (h_sg_m : rMu.DisjointWires (QRegister.singleton rSig))
    (rT : QRegister mT n) (rE : QRegister ((2 * N + (1 + bSel)) + 1) mT)
    (h0 : ∀ q : Fin (2 * N), rSys q = rT (rE (Fin.castAdd 1 (Fin.castAdd (1 + bSel) q))))
    (h1 : ctrl = rT (rE (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bSel 0)))))
    (h2 : ∀ j : Fin bSel, rMu j = rT (rE (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))))
    (h3 : rSig = rT (rE (Fin.natAdd (2 * N + (1 + bSel)) 0))) :
    ∀ i,
      ((rSys.concat ((QRegister.singleton ctrl).concat rMu h_cm)
        (disjoint_concat_right h_cm h_cs.symm h_sm)).concat (QRegister.singleton rSig)
        (disjoint_concat_left _ h_sg_s.symm
          (disjoint_concat_left h_cm h_sg_c.symm h_sg_m))) i = rT (rE i) := by
  intro i
  refine Fin.addCases (fun a ↦ ?_) (fun s0 ↦ ?_) i
  · rw [QRegister.concat_apply_left]
    refine Fin.addCases (fun q ↦ ?_) (fun ca ↦ ?_) a
    · rw [QRegister.concat_apply_left]; exact h0 q
    · rw [QRegister.concat_apply_right]
      refine Fin.addCases (fun c0 ↦ ?_) (fun j ↦ ?_) ca
      · cases Subsingleton.elim c0 0; rw [QRegister.concat_apply_left]; exact h1
      · rw [QRegister.concat_apply_right]; exact h2 j
  · cases Subsingleton.elim s0 0; rw [QRegister.concat_apply_right]; exact h3

set_option maxHeartbeats 800000 in
/-- Exact catalytic realization of `SelectFinal.thcSelectUnitary` by `SelectDone.thcSelectDyn`! -/
theorem thcSelectDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw_pos : 0 < w) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n)
    (rMu rNu : QRegister (ru + bPh) n)
    (rSigma rTau rSw isGoodBar rSign rIs2 ancAnd : Wire n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    -- Target register disjointness
    (h_sys_mu : rSys.DisjointWires rMu) (h_sys_nu : rSys.DisjointWires rNu)
    (h_mu_nu : rMu.DisjointWires rNu)
    (h_sig_sys : (QRegister.singleton rSigma).DisjointWires rSys)
    (h_tau_sys : (QRegister.singleton rTau).DisjointWires rSys)
    (h_sw_sys : (QRegister.singleton rSw).DisjointWires rSys)
    (h_mu_sig : rMu.DisjointWires (QRegister.singleton rSigma))
    (h_mu_tau : rMu.DisjointWires (QRegister.singleton rTau))
    (h_mu_sw : rMu.DisjointWires (QRegister.singleton rSw))
    (h_nu_sig : rNu.DisjointWires (QRegister.singleton rSigma))
    (h_nu_tau : rNu.DisjointWires (QRegister.singleton rTau))
    (h_nu_sw : rNu.DisjointWires (QRegister.singleton rSw))
    (h_sig_tau : rSigma ≠ rTau) (h_sig_sw : rSigma ≠ rSw) (h_tau_sw : rTau ≠ rSw)
    (h_g_sys : (QRegister.singleton isGoodBar).DisjointWires rSys)
    (h_sgn_sys : (QRegister.singleton rSign).DisjointWires rSys)
    (h_is2_sys : (QRegister.singleton rIs2).DisjointWires rSys)
    (h_g_mu : (QRegister.singleton isGoodBar).DisjointWires rMu)
    (h_sgn_mu : (QRegister.singleton rSign).DisjointWires rMu)
    (h_is2_mu : (QRegister.singleton rIs2).DisjointWires rMu)
    (h_g_nu : (QRegister.singleton isGoodBar).DisjointWires rNu)
    (h_sgn_nu : (QRegister.singleton rSign).DisjointWires rNu)
    (h_is2_nu : (QRegister.singleton rIs2).DisjointWires rNu)
    (h_g_sig : isGoodBar ≠ rSigma) (h_g_tau : isGoodBar ≠ rTau) (h_g_sw : isGoodBar ≠ rSw)
    (h_sgn_sig : rSign ≠ rSigma) (h_sgn_tau : rSign ≠ rTau) (h_sgn_sw : rSign ≠ rSw)
    (h_is2_sig : rIs2 ≠ rSigma) (h_is2_tau : rIs2 ≠ rTau) (h_is2_sw : rIs2 ≠ rSw)
    (h_g_sgn : isGoodBar ≠ rSign) (h_g_is2 : isGoodBar ≠ rIs2) (h_sgn_is2 : rSign ≠ rIs2)
    -- Scratch & catalyst disjointness
    (h_a_sys : (QRegister.singleton ancAnd).DisjointWires rSys)
    (h_a_mu : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_nu : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_a_sig : ancAnd ≠ rSigma) (h_a_tau : ancAnd ≠ rTau) (h_a_sw : ancAnd ≠ rSw)
    (h_g_a : isGoodBar ≠ ancAnd) (h_sgn_a : rSign ≠ ancAnd) (h_is2_a : rIs2 ≠ ancAnd)
    (h_sys_buf : rSys.DisjointWires rAngBuf) (h_sys_m : rSys.DisjointWires rMask)
    (h_sys_cat : rSys.DisjointWires rCat) (h_sys_ag : rSys.DisjointWires rAncG)
    (h_sys_aq : rSys.DisjointWires rAncQ)
    (h_mu_buf : rMu.DisjointWires rAngBuf) (h_mu_m : rMu.DisjointWires rMask)
    (h_mu_cat : rMu.DisjointWires rCat) (h_mu_ag : rMu.DisjointWires rAncG)
    (h_mu_aq : rMu.DisjointWires rAncQ)
    (h_nu_buf : rNu.DisjointWires rAngBuf) (h_nu_m : rNu.DisjointWires rMask)
    (h_nu_cat : rNu.DisjointWires rCat) (h_nu_ag : rNu.DisjointWires rAncG)
    (h_nu_aq : rNu.DisjointWires rAncQ)
    (h_sig_buf : rAngBuf.DisjointWires (QRegister.singleton rSigma))
    (h_sig_m_all : rMask.DisjointWires (QRegister.singleton rSigma))
    (h_sig_cat : rCat.DisjointWires (QRegister.singleton rSigma))
    (h_sig_ag : rAncG.DisjointWires (QRegister.singleton rSigma))
    (h_sig_aq : rAncQ.DisjointWires (QRegister.singleton rSigma))
    (h_tau_buf : rAngBuf.DisjointWires (QRegister.singleton rTau))
    (h_tau_m_all : rMask.DisjointWires (QRegister.singleton rTau))
    (h_tau_cat : rCat.DisjointWires (QRegister.singleton rTau))
    (h_tau_ag : rAncG.DisjointWires (QRegister.singleton rTau))
    (h_tau_aq : rAncQ.DisjointWires (QRegister.singleton rTau))
    (h_sw_buf : rAngBuf.DisjointWires (QRegister.singleton rSw))
    (h_sw_m_all : rMask.DisjointWires (QRegister.singleton rSw))
    (h_sw_cat : rCat.DisjointWires (QRegister.singleton rSw))
    (h_sw_ag : rAncG.DisjointWires (QRegister.singleton rSw))
    (h_sw_aq : rAncQ.DisjointWires (QRegister.singleton rSw))
    (h_g_buf : (QRegister.singleton isGoodBar).DisjointWires rAngBuf)
    (h_g_m : (QRegister.singleton isGoodBar).DisjointWires rMask)
    (h_g_cat : (QRegister.singleton isGoodBar).DisjointWires rCat)
    (h_g_ag : (QRegister.singleton isGoodBar).DisjointWires rAncG)
    (h_g_aq : (QRegister.singleton isGoodBar).DisjointWires rAncQ)
    (h_sgn_buf : (QRegister.singleton rSign).DisjointWires rAngBuf)
    (h_sgn_m : (QRegister.singleton rSign).DisjointWires rMask)
    (h_sgn_cat : (QRegister.singleton rSign).DisjointWires rCat)
    (h_sgn_ag : (QRegister.singleton rSign).DisjointWires rAncG)
    (h_sgn_aq : (QRegister.singleton rSign).DisjointWires rAncQ)
    (h_is2_buf : (QRegister.singleton rIs2).DisjointWires rAngBuf)
    (h_is2_m : (QRegister.singleton rIs2).DisjointWires rMask)
    (h_is2_cat : (QRegister.singleton rIs2).DisjointWires rCat)
    (h_is2_ag : (QRegister.singleton rIs2).DisjointWires rAncG)
    (h_is2_aq : (QRegister.singleton rIs2).DisjointWires rAncQ)
    (h_a_buf : (QRegister.singleton ancAnd).DisjointWires rAngBuf)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMask)
    (h_a_cat : (QRegister.singleton ancAnd).DisjointWires rCat)
    (h_a_ag : (QRegister.singleton ancAnd).DisjointWires rAncG)
    (h_a_aq : (QRegister.singleton ancAnd).DisjointWires rAncQ)
    (h_buf_m : rAngBuf.DisjointWires rMask) (h_buf_cat : rAngBuf.DisjointWires rCat)
    (h_buf_ag : rAngBuf.DisjointWires rAncG) (h_buf_aq : rAngBuf.DisjointWires rAncQ)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_ag : rMask.DisjointWires rAncG)
    (h_m_aq : rMask.DisjointWires rAncQ) (h_cat_ag : rCat.DisjointWires rAncG)
    (h_cat_aq : rCat.DisjointWires rAncQ) (h_ag_aq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) :
    let bSel := ru + bPh
    let rMN := rMu.concat rNu h_mu_nu
    let rST := QRegister.pair rSigma rTau h_sig_tau
    let h_mn_st : rMN.DisjointWires rST :=
      disjoint_concat_left h_mu_nu
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j; exact h_mu_sig.ne i 0; exact h_mu_tau.ne i 0)
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j; exact h_nu_sig.ne i 0; exact h_nu_tau.ne i 0)
    let rSMN := rSys.concat rMN (disjoint_concat_right h_mu_nu h_sys_mu h_sys_nu)
    let rSMNST := rSMN.concat rST (disjoint_concat_left _
      (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j; exact (h_sig_sys.ne 0 i).symm; exact (h_tau_sys.ne 0 i).symm)
      h_mn_st)
    let rBody := rSMNST.concat (QRegister.singleton rSw)
      (disjoint_concat_left _
        (disjoint_concat_left _ h_sw_sys.symm (disjoint_concat_left h_mu_nu h_mu_sw h_nu_sw))
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact h_sig_sw; exact h_tau_sw))
    let rCtrl3 := QRegister.triple isGoodBar rSign rIs2 h_g_sgn h_g_is2 h_sgn_is2
    let h_b_c3 : rBody.DisjointWires rCtrl3 :=
      disjoint_concat_left _
        (disjoint_concat_left _
          (disjoint_concat_left _
            (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j
                · exact (h_g_sys.ne 0 i).symm
                · exact (h_sgn_sys.ne 0 i).symm
                · exact (h_is2_sys.ne 0 i).symm)
            (disjoint_concat_left h_mu_nu
              (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j
                  · exact (h_g_mu.ne 0 i).symm
                  · exact (h_sgn_mu.ne 0 i).symm
                  · exact (h_is2_mu.ne 0 i).symm)
              (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j
                  · exact (h_g_nu.ne 0 i).symm
                  · exact (h_sgn_nu.ne 0 i).symm
                  · exact (h_is2_nu.ne 0 i).symm)))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;> fin_cases j
              · exact h_g_sig.symm
              · exact h_sgn_sig.symm
              · exact h_is2_sig.symm
              · exact h_g_tau.symm
              · exact h_sgn_tau.symm
              · exact h_is2_tau.symm))
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases j
            · exact h_g_sw.symm
            · exact h_sgn_sw.symm
            · exact h_is2_sw.symm)
    let rTarget := rBody.concat rCtrl3 h_b_c3
    let rRest := rAngBuf.concat (rMask.concat (rAncG.concat rAncQ h_ag_aq)
      (disjoint_concat_right h_ag_aq h_m_ag h_m_aq))
      (disjoint_concat_right _ h_buf_m (disjoint_concat_right h_ag_aq h_buf_ag h_buf_aq))
    let h_a_r : (QRegister.singleton ancAnd).DisjointWires rRest :=
      disjoint_concat_right _ h_a_buf
        (disjoint_concat_right _ h_a_m (disjoint_concat_right h_ag_aq h_a_ag h_a_aq))
    let rScr := (QRegister.singleton ancAnd).concat rRest h_a_r
    let h_r_c : rRest.DisjointWires rCat :=
      disjoint_concat_left _ h_buf_cat
        (disjoint_concat_left _ h_m_cat (disjoint_concat_left h_ag_aq h_cat_ag.symm h_cat_aq.symm))
    let h_sc_c : rScr.DisjointWires rCat := disjoint_concat_left h_a_r h_a_cat h_r_c
    let h_t_all : rTarget.DisjointWires (rScr.concat rCat h_sc_c) := by
      have h_b_r : rBody.DisjointWires rRest :=
        disjoint_concat_left _
          (disjoint_concat_left _
            (disjoint_concat_left _
              (disjoint_concat_right _ h_sys_buf (disjoint_concat_right _ h_sys_m (disjoint_concat_right h_ag_aq h_sys_ag h_sys_aq)))
              (disjoint_concat_left h_mu_nu
                (disjoint_concat_right _ h_mu_buf (disjoint_concat_right _ h_mu_m (disjoint_concat_right h_ag_aq h_mu_ag h_mu_aq)))
                (disjoint_concat_right _ h_nu_buf (disjoint_concat_right _ h_nu_m (disjoint_concat_right h_ag_aq h_nu_ag h_nu_aq)))))
            (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
                · exact (disjoint_concat_right _ h_sig_buf.symm (disjoint_concat_right _ h_sig_m_all.symm (disjoint_concat_right h_ag_aq h_sig_ag.symm h_sig_aq.symm))).ne 0 j
                · exact (disjoint_concat_right _ h_tau_buf.symm (disjoint_concat_right _ h_tau_m_all.symm (disjoint_concat_right h_ag_aq h_tau_ag.symm h_tau_aq.symm))).ne 0 j))
          (disjoint_concat_right _ h_sw_buf.symm (disjoint_concat_right _ h_sw_m_all.symm (disjoint_concat_right h_ag_aq h_sw_ag.symm h_sw_aq.symm)))
      have h_c3_r : rCtrl3.DisjointWires rRest := by
        rw [QRegister.disjoint_iff]; intro i j; fin_cases i
        · exact (disjoint_concat_right _ h_g_buf (disjoint_concat_right _ h_g_m (disjoint_concat_right h_ag_aq h_g_ag h_g_aq))).ne 0 j
        · exact (disjoint_concat_right _ h_sgn_buf (disjoint_concat_right _ h_sgn_m (disjoint_concat_right h_ag_aq h_sgn_ag h_sgn_aq))).ne 0 j
        · exact (disjoint_concat_right _ h_is2_buf (disjoint_concat_right _ h_is2_m (disjoint_concat_right h_ag_aq h_is2_ag h_is2_aq))).ne 0 j
      have h_b_a : rBody.DisjointWires (QRegister.singleton ancAnd) :=
        disjoint_concat_left _
          (disjoint_concat_left _
            (disjoint_concat_left _ h_a_sys.symm (disjoint_concat_left h_mu_nu h_a_mu.symm h_a_nu.symm))
            (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact h_a_sig.symm; exact h_a_tau.symm))
          (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_a_sw.symm)
      have h_c3_a : rCtrl3.DisjointWires (QRegister.singleton ancAnd) := by
        rw [QRegister.disjoint_iff]; intro i j; fin_cases i
        · exact h_g_a
        · exact h_sgn_a
        · exact h_is2_a
      have h_b_cat : rBody.DisjointWires rCat :=
        disjoint_concat_left _
          (disjoint_concat_left _
            (disjoint_concat_left _ h_sys_cat (disjoint_concat_left h_mu_nu h_mu_cat h_nu_cat))
            (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact (h_sig_cat.ne j 0).symm; exact (h_tau_cat.ne j 0).symm))
          h_sw_cat.symm
      have h_c3_cat : rCtrl3.DisjointWires rCat := by
        rw [QRegister.disjoint_iff]; intro i j; fin_cases i
        · exact h_g_cat.ne 0 j
        · exact h_sgn_cat.ne 0 j
        · exact h_is2_cat.ne 0 j
      exact disjoint_concat_right h_sc_c
        (disjoint_concat_right h_a_r (disjoint_concat_left h_b_c3 h_b_a h_c3_a)
          (disjoint_concat_left h_b_c3 h_b_r h_c3_r))
        (disjoint_concat_left h_b_c3 h_b_cat h_c3_cat)
    RealizesCatalyticSubroutine rTarget rScr rCat h_sc_c h_t_all
      (thcSelectUnitary hN w bSel K angFn)
      (thcSelectDyn (Var := Var) v hN w maxLen hw_pos hw hmax ru bPh K hlenK hboundK
        rSys rMu rNu rSigma rTau rSw isGoodBar rSign rIs2 ancAnd rAngBuf rMask rCat rAncG rAncQ
        h_g_sys h_a_sys h_sig_sys h_g_sig h_a_sig h_g_sgn h_g_is2 h_g_a h_is2_a
        h_g_mu h_a_mu h_a_nu h_mu_nu h_a_tau h_sig_tau h_a_sw
        h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
        h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
        h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
        h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq h_nu_m
        (h_sig_m_all.ne ⟨0, hw_pos⟩ 0).symm (h_tau_m_all.ne ⟨0, hw_pos⟩ 0).symm
        h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
        angFn).compile := by
  intro bSel rMN rST h_mn_st rSMN rSMNST rBody rCtrl3 h_b_c3 rTarget rRest h_a_r rScr h_r_c h_sc_c h_t_all
  have hsig_m0 : rSigma ≠ rMask ⟨0, hw_pos⟩ := (h_sig_m_all.ne ⟨0, hw_pos⟩ 0).symm
  have htau_m0 : rTau ≠ rMask ⟨0, hw_pos⟩ := (h_tau_m_all.ne ⟨0, hw_pos⟩ 0).symm
  let anc0 := rMask ⟨0, hw_pos⟩
  let mBody := 2 * N + (bSel + bSel) + 2 + 1
  -- Disjointness helpers for `rBody`
  have h_b_a : rBody.DisjointWires (QRegister.singleton ancAnd) :=
    disjoint_concat_left _
      (disjoint_concat_left _
        (disjoint_concat_left _ h_a_sys.symm (disjoint_concat_left h_mu_nu h_a_mu.symm h_a_nu.symm))
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact h_a_sig.symm; exact h_a_tau.symm))
      (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_a_sw.symm)
  have h_t_a : rTarget.DisjointWires (QRegister.singleton ancAnd) :=
    disjoint_concat_left h_b_c3 h_b_a (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact h_g_a; exact h_sgn_a; exact h_is2_a)
  have h_b_g : rBody.DisjointWires (QRegister.singleton isGoodBar) :=
    disjoint_concat_left _
      (disjoint_concat_left _
        (disjoint_concat_left _ h_g_sys.symm (disjoint_concat_left h_mu_nu h_g_mu.symm h_g_nu.symm))
        (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact h_g_sig.symm; exact h_g_tau.symm))
      (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_g_sw.symm)
  have h_t_r : rTarget.DisjointWires rRest :=
    disjoint_concat_left h_b_c3
      (disjoint_concat_left _
        (disjoint_concat_left _
          (disjoint_concat_left _
            (disjoint_concat_right _ h_sys_buf (disjoint_concat_right _ h_sys_m (disjoint_concat_right h_ag_aq h_sys_ag h_sys_aq)))
            (disjoint_concat_left h_mu_nu
              (disjoint_concat_right _ h_mu_buf (disjoint_concat_right _ h_mu_m (disjoint_concat_right h_ag_aq h_mu_ag h_mu_aq)))
              (disjoint_concat_right _ h_nu_buf (disjoint_concat_right _ h_nu_m (disjoint_concat_right h_ag_aq h_nu_ag h_nu_aq)))))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
              · exact (disjoint_concat_right _ h_sig_buf.symm (disjoint_concat_right _ h_sig_m_all.symm (disjoint_concat_right h_ag_aq h_sig_ag.symm h_sig_aq.symm))).ne 0 j
              · exact (disjoint_concat_right _ h_tau_buf.symm (disjoint_concat_right _ h_tau_m_all.symm (disjoint_concat_right h_ag_aq h_tau_ag.symm h_tau_aq.symm))).ne 0 j))
        (disjoint_concat_right _ h_sw_buf.symm (disjoint_concat_right _ h_sw_m_all.symm (disjoint_concat_right h_ag_aq h_sw_ag.symm h_sw_aq.symm))))
      (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
          · exact (disjoint_concat_right _ h_g_buf (disjoint_concat_right _ h_g_m (disjoint_concat_right h_ag_aq h_g_ag h_g_aq))).ne 0 j
          · exact (disjoint_concat_right _ h_sgn_buf (disjoint_concat_right _ h_sgn_m (disjoint_concat_right h_ag_aq h_sgn_ag h_sgn_aq))).ne 0 j
          · exact (disjoint_concat_right _ h_is2_buf (disjoint_concat_right _ h_is2_m (disjoint_concat_right h_ag_aq h_is2_ag h_is2_aq))).ne 0 j)
  have h_t_cat : rTarget.DisjointWires rCat :=
    disjoint_concat_left h_b_c3
      (disjoint_concat_left _
        (disjoint_concat_left _
          (disjoint_concat_left _ h_sys_cat (disjoint_concat_left h_mu_nu h_mu_cat h_nu_cat))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact (h_sig_cat.ne j 0).symm; exact (h_tau_cat.ne j 0).symm))
        h_sw_cat.symm)
      (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
          · exact h_g_cat.ne 0 j
          · exact h_sgn_cat.ne 0 j
          · exact h_is2_cat.ne 0 j)
  -- Coordinate helpers for `rBody`
  have hrB_sys : ∀ q : Fin (2 * N), rBody ⟨q.val, by omega⟩ = rSys q := fun q ↦ by
    change ((rSMNST.concat (QRegister.singleton rSw) _) ⟨q.val, by omega⟩) = _
    rw [show (⟨q.val, by omega⟩ : Fin mBody) = Fin.castAdd 1 (Fin.castAdd 2 (Fin.castAdd (bSel + bSel) q)) from Fin.ext rfl]
    rw [QRegister.concat_apply_left, QRegister.concat_apply_left, QRegister.concat_apply_left]
  have hrB_mu : ∀ j : Fin bSel, rBody ⟨2 * N + j.val, by omega⟩ = rMu j := fun j ↦ by
    change ((rSMNST.concat (QRegister.singleton rSw) _) ⟨2 * N + j.val, by omega⟩) = _
    rw [show (⟨2 * N + j.val, by omega⟩ : Fin mBody) = Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd (2 * N) (Fin.castAdd bSel j))) from Fin.ext rfl]
    rw [QRegister.concat_apply_left, QRegister.concat_apply_left, QRegister.concat_apply_right,
      QRegister.concat_apply_left]
  have hrB_nu : ∀ j : Fin bSel, rBody ⟨2 * N + bSel + j.val, by omega⟩ = rNu j := fun j ↦ by
    change ((rSMNST.concat (QRegister.singleton rSw) _) ⟨2 * N + bSel + j.val, by omega⟩) = _
    rw [show (⟨2 * N + bSel + j.val, by omega⟩ : Fin mBody) = Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd (2 * N) (Fin.natAdd bSel j))) from Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)]
    rw [QRegister.concat_apply_left, QRegister.concat_apply_left, QRegister.concat_apply_right,
      QRegister.concat_apply_right]
  have hrB_sig : rBody ⟨2 * N + (bSel + bSel), by omega⟩ = rSigma := by
    change ((rSMNST.concat (QRegister.singleton rSw) _) ⟨2 * N + (bSel + bSel), by omega⟩) = _
    rw [show (⟨2 * N + (bSel + bSel), by omega⟩ : Fin mBody) = Fin.castAdd 1 (Fin.natAdd (2 * N + (bSel + bSel)) 0) from Fin.ext rfl]
    rw [QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
  have hrB_tau : rBody ⟨2 * N + (bSel + bSel) + 1, by omega⟩ = rTau := by
    change ((rSMNST.concat (QRegister.singleton rSw) _) ⟨2 * N + (bSel + bSel) + 1, by omega⟩) = _
    rw [show (⟨2 * N + (bSel + bSel) + 1, by omega⟩ : Fin mBody) = Fin.castAdd 1 (Fin.natAdd (2 * N + (bSel + bSel)) 1) from Fin.ext rfl]
    rw [QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
  have hrB_sw : rBody ⟨2 * N + (bSel + bSel) + 2, by omega⟩ = rSw := by
    change ((rSMNST.concat (QRegister.singleton rSw) _) ⟨2 * N + (bSel + bSel) + 2, by omega⟩) = _
    rw [show (⟨2 * N + (bSel + bSel) + 2, by omega⟩ : Fin mBody) = Fin.natAdd (2 * N + (bSel + bSel) + 2) 0 from Fin.ext rfl]
    rw [QRegister.concat_apply_right]; rfl
  -- 1. `z1` (`orbitalReflectDeintDyn` controlled on `isGoodBar`)
  have hz1_raw := orbitalReflectDeintDyn_cat (Var := Var) v hN w maxLen hw_pos hw hmax ru bPh K hlenK hboundK
    rSys isGoodBar rSigma rMu rAngBuf rMask rCat rAncG rAncQ
    h_g_sys h_sig_sys h_g_sig
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_mu_sig.ne i j)
    h_sig_buf h_sig_m_all h_sig_cat h_sig_ag h_sig_aq
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_g_mu h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  let rED1 : QRegister ((2 * N + (1 + bSel)) + 1) (mBody + 3) :=
    { wires := ⟨fun idx ↦
        if h0 : idx.val < 2 * N then Fin.castAdd 3 ⟨idx.val, by omega⟩
        else if idx.val = 2 * N then Fin.natAdd mBody 0
        else if h1 : idx.val < 2 * N + (1 + bSel) then Fin.castAdd 3 ⟨idx.val - 1, by omega⟩
        else Fin.castAdd 3 ⟨2 * N + (bSel + bSel), by omega⟩,
      by intro a b hab; dsimp only at hab; have ha := a.isLt; have hb := b.isLt
         split_ifs at hab <;> (have hv := congrArg Fin.val hab; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)) ⟩ }
  have hED1_c := concat_deint_coord rSys isGoodBar rMu rSigma h_g_mu h_g_sys h_sys_mu
    h_sig_sys (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_g_sig.symm)
    h_mu_sig rTarget rED1
    (fun q ↦ by
      change rSys q = rTarget (if h0 : _ then _ else _)
      rw [dite_eq_left (by simp [Fin.val_castAdd, q.isLt]), QRegister.concat_apply_left, ← hrB_sys q]
      exact congrArg rBody.wires (Fin.ext (by simp [Fin.val_castAdd])))
    (by
      change isGoodBar = rTarget (if h0 : _ then _ else if _ = _ then _ else _)
      rw [dite_eq_right (by change ¬(2 * N < 2 * N); omega),
        ite_eq_left (by change 2 * N = 2 * N; rfl), QRegister.concat_apply_right]; rfl)
    (fun j ↦ by
      change rMu j = rTarget (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _)
      have hval : (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j))).val = 2 * N + 1 + j.val := by
        simp [Fin.val_castAdd, Fin.val_natAdd]; omega
      rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega),
        QRegister.concat_apply_left]
      exact (hrB_mu j).symm.trans (congrArg rBody.wires (Fin.ext (by dsimp; omega))))
    (by
      change rSigma = rTarget (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _)
      have hval : (Fin.natAdd (2 * N + (1 + bSel)) (0 : Fin 1)).val = 2 * N + (1 + bSel) := by simp [Fin.val_natAdd]
      rw [dite_eq_right (by change ¬(2 * N + (1 + bSel) < 2 * N); omega),
        ite_eq_right (by change 2 * N + (1 + bSel) ≠ 2 * N; omega),
        dite_eq_right (by change ¬(2 * N + (1 + bSel) < 2 * N + (1 + bSel)); omega),
        QRegister.concat_apply_left, hrB_sig])
  have hz1_scr := RealizesCatalyticSubroutine.ofSubScratch h_r_c h_sc_c
    (disjoint_concat_right h_sc_c
      (disjoint_concat_right h_a_r
        (disjoint_concat_left _
          (disjoint_concat_left _ h_a_sys.symm
            (disjoint_concat_left _ (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_g_a) h_a_mu.symm))
          (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_a_sig.symm))
        (disjoint_concat_left _
          (disjoint_concat_left _
            (disjoint_concat_right _ h_sys_buf (disjoint_concat_right _ h_sys_m (disjoint_concat_right h_ag_aq h_sys_ag h_sys_aq)))
            (disjoint_concat_left _
              (disjoint_concat_right _ h_g_buf (disjoint_concat_right _ h_g_m (disjoint_concat_right h_ag_aq h_g_ag h_g_aq)))
              (disjoint_concat_right _ h_mu_buf (disjoint_concat_right _ h_mu_m (disjoint_concat_right h_ag_aq h_mu_ag h_mu_aq)))))
          (disjoint_concat_right _ h_sig_buf.symm (disjoint_concat_right _ h_sig_m_all.symm (disjoint_concat_right h_ag_aq h_sig_ag.symm h_sig_aq.symm)))))
      (disjoint_concat_left _
        (disjoint_concat_left _ h_sys_cat (disjoint_concat_left _ h_g_cat h_mu_cat))
        h_sig_cat.symm))
    (fun i ↦ ⟨Fin.natAdd 1 i, by rw [QRegister.concat_apply_right]⟩)
    hz1_raw
  have hz1_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all) rED1 hED1_c hz1_scr
  -- 2. `sp ;; z2` controlled on `ancAnd` (inside `andBracket`)
  have h_ta_all : (rTarget.concat (QRegister.singleton ancAnd) h_t_a).DisjointWires (rRest.concat rCat h_r_c) :=
    disjoint_concat_left h_t_a
      (disjoint_concat_right h_r_c h_t_r h_t_cat)
      (disjoint_concat_right h_r_c h_a_r h_a_cat)
  let rTA := rTarget.concat (QRegister.singleton ancAnd) h_t_a
  have hsp_raw := cswapPairDyn_cleanSim (Var := Var) v ancAnd anc0 rMu rNu rSigma rTau rSw
    h_a_mu h_a_nu h_mu_nu (h_a_m.ne 0 ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_mu_m.ne i ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_nu_m.ne i ⟨0, hw_pos⟩)
    h_a_sig h_a_tau h_sig_tau hsig_m0 htau_m0 h_a_sw
    h_mu_sig h_mu_tau h_mu_sw h_nu_sig h_nu_tau h_nu_sw h_sig_sw h_tau_sw
    (h_sw_m_all.ne ⟨0, hw_pos⟩ 0).symm
  have hsp_cat0 := RealizesCatalyticSubroutine.ofCleanSim _ rRest rCat h_r_c
    (disjoint_concat_right h_r_c
      (disjoint_concat_left _
        (disjoint_concat_left _
          (disjoint_concat_left _ h_a_r
            (disjoint_concat_left h_mu_nu
              (disjoint_concat_right _ h_mu_buf (disjoint_concat_right _ h_mu_m (disjoint_concat_right h_ag_aq h_mu_ag h_mu_aq)))
              (disjoint_concat_right _ h_nu_buf (disjoint_concat_right _ h_nu_m (disjoint_concat_right h_ag_aq h_nu_ag h_nu_aq)))))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
              · exact (disjoint_concat_right _ h_sig_buf.symm (disjoint_concat_right _ h_sig_m_all.symm (disjoint_concat_right h_ag_aq h_sig_ag.symm h_sig_aq.symm))).ne 0 j
              · exact (disjoint_concat_right _ h_tau_buf.symm (disjoint_concat_right _ h_tau_m_all.symm (disjoint_concat_right h_ag_aq h_tau_ag.symm h_tau_aq.symm))).ne 0 j))
        (disjoint_concat_right _ h_sw_buf.symm (disjoint_concat_right _ h_sw_m_all.symm (disjoint_concat_right h_ag_aq h_sw_ag.symm h_sw_aq.symm))))
      (disjoint_concat_left _
        (disjoint_concat_left _
          (disjoint_concat_left _ h_a_cat (disjoint_concat_left h_mu_nu h_mu_cat h_nu_cat))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact (h_sig_cat.ne j 0).symm; exact (h_tau_cat.ne j 0).symm))
        h_sw_cat.symm))
    _ _ (CleanSim.ofSubScratch (by
      exact disjoint_concat_left _
        (disjoint_concat_left _
          (disjoint_concat_left _ h_a_r
            (disjoint_concat_left h_mu_nu
              (disjoint_concat_right _ h_mu_buf (disjoint_concat_right _ h_mu_m (disjoint_concat_right h_ag_aq h_mu_ag h_mu_aq)))
              (disjoint_concat_right _ h_nu_buf (disjoint_concat_right _ h_nu_m (disjoint_concat_right h_ag_aq h_nu_ag h_nu_aq)))))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
              · exact (disjoint_concat_right _ h_sig_buf.symm (disjoint_concat_right _ h_sig_m_all.symm (disjoint_concat_right h_ag_aq h_sig_ag.symm h_sig_aq.symm))).ne 0 j
              · exact (disjoint_concat_right _ h_tau_buf.symm (disjoint_concat_right _ h_tau_m_all.symm (disjoint_concat_right h_ag_aq h_tau_ag.symm h_tau_aq.symm))).ne 0 j))
        (disjoint_concat_right _ h_sw_buf.symm (disjoint_concat_right _ h_sw_m_all.symm (disjoint_concat_right h_ag_aq h_sw_ag.symm h_sw_aq.symm))))
      (fun i : Fin 1 ↦ ⟨Fin.natAdd (maxLen * w) (Fin.castAdd ((w - 1) + bSel) ⟨0, hw_pos⟩), by
        change anc0 = rRest _
        rw [QRegister.concat_apply_right, QRegister.concat_apply_left]⟩)
      hsp_raw)
  let rECP : QRegister (1 + (bSel + bSel) + 2 + 1) ((mBody + 3) + 1) :=
    { wires := ⟨fun idx ↦
        if idx.val = 0 then Fin.natAdd (mBody + 3) 0
        else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (idx.val - 1), by omega⟩),
      by intro a b hab; dsimp only at hab; have ha := a.isLt; have hb := b.isLt
         split_ifs at hab <;> (have hv := congrArg Fin.val hab; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)) ⟩ }
  have hECP_c : ∀ i,
      ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu)
          (disjoint_concat_right h_mu_nu h_a_mu h_a_nu)).concat (QRegister.pair rSigma rTau h_sig_tau)
          (disjoint_concat_left _
            (by rw [QRegister.disjoint_iff]; intro i j; cases j using Fin.cases with | zero => simpa [QRegister.singleton_apply, QRegister.pair] using h_a_sig | succ j' => cases Subsingleton.elim j' 0; simpa [QRegister.singleton_apply, QRegister.pair] using h_a_tau)
            (disjoint_concat_left h_mu_nu
              (by rw [QRegister.disjoint_iff]; intro i j; cases j using Fin.cases with | zero => simpa [QRegister.pair] using h_mu_sig.ne i 0 | succ j' => cases Subsingleton.elim j' 0; simpa [QRegister.pair] using h_mu_tau.ne i 0)
              (by rw [QRegister.disjoint_iff]; intro i j; cases j using Fin.cases with | zero => simpa [QRegister.pair] using h_nu_sig.ne i 0 | succ j' => cases Subsingleton.elim j' 0; simpa [QRegister.pair] using h_nu_tau.ne i 0)))).concat
        (QRegister.singleton rSw)
        (disjoint_concat_left _
          (disjoint_concat_left _
            (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_a_sw)
            (disjoint_concat_left h_mu_nu h_mu_sw h_nu_sw))
          (by rw [QRegister.disjoint_iff]; intro i j; cases i using Fin.cases with | zero => simpa [QRegister.singleton_apply, QRegister.pair] using h_sig_sw | succ i' => cases Subsingleton.elim i' 0; simpa [QRegister.singleton_apply, QRegister.pair] using h_tau_sw))) i =
      rTA (rECP i) := fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0
      rw [hi0]
      change ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
          (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _)
          (Fin.castAdd 1 (Fin.castAdd 2 (Fin.castAdd (bSel + bSel) (0 : Fin 1)))) =
        rTA (if (0 : Fin (1 + (bSel + bSel) + 2 + 1)).val = 0 then Fin.natAdd (mBody + 3) 0 else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + ((0 : Fin (1 + (bSel + bSel) + 2 + 1)).val - 1), by omega⟩))
      simp only [Fin.val_zero, ite_true, QRegister.concat_apply_left]
      exact (QRegister.concat_apply_right rTarget (QRegister.singleton ancAnd) h_t_a 0).symm
    · change _ = rTA (if i.val = 0 then Fin.natAdd (mBody + 3) 0 else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (i.val - 1), by omega⟩))
      rw [if_neg h0, QRegister.concat_apply_left, QRegister.concat_apply_left]
      by_cases h1 : i.val < 1 + bSel
      · have hle : i.val - 1 < bSel := by omega
        have hi_eq : i = Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd 1 (Fin.castAdd bSel ⟨i.val - 1, hle⟩))) :=
          Fin.ext (by simp; omega)
        rw [show ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
              (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _) i =
            ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
              (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _)
              (Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd 1 (Fin.castAdd bSel ⟨i.val - 1, hle⟩)))) from
          congrArg _ hi_eq]
        simp only [QRegister.concat_apply_left, QRegister.concat_apply_right]
        rw [QRegister.concat_apply_left]
        exact (hrB_mu ⟨i.val - 1, hle⟩).symm
      · by_cases h2 : i.val < 1 + 2 * bSel
        · have hle : i.val - 1 - bSel < bSel := by omega
          have hi_eq : i = Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd 1 (Fin.natAdd bSel ⟨i.val - 1 - bSel, hle⟩))) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [show ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _) i =
              ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _)
                (Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd 1 (Fin.natAdd bSel ⟨i.val - 1 - bSel, hle⟩)))) from
            congrArg _ hi_eq]
          simp only [QRegister.concat_apply_left, QRegister.concat_apply_right]
          rw [QRegister.concat_apply_right]
          exact (hrB_nu ⟨i.val - 1 - bSel, hle⟩).symm.trans (congrArg rBody.wires (Fin.ext (by change 2 * N + bSel + (i.val - 1 - bSel) = 2 * N + (i.val - 1); omega)))
        · by_cases h3 : i.val = 1 + (bSel + bSel)
          · have hi_eq : i = Fin.castAdd 1 (Fin.natAdd (1 + (bSel + bSel)) 0) :=
              Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
            rw [show ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                  (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _) i =
                ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                  (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _)
                  (Fin.castAdd 1 (Fin.natAdd (1 + (bSel + bSel)) 0)) from
              congrArg _ hi_eq]
            simp only [QRegister.concat_apply_left, QRegister.concat_apply_right]
            rw [QRegister.concat_apply_right]
            exact hrB_sig.symm.trans (congrArg rBody.wires (Fin.ext (by change 2 * N + (bSel + bSel) = 2 * N + (i.val - 1); omega)))
          · by_cases h4 : i.val = 1 + (bSel + bSel) + 1
            · have hi_eq : i = Fin.castAdd 1 (Fin.natAdd (1 + (bSel + bSel)) 1) :=
                Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
              rw [show ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                    (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _) i =
                  ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                    (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _)
                    (Fin.castAdd 1 (Fin.natAdd (1 + (bSel + bSel)) 1)) from
                congrArg _ hi_eq]
              simp only [QRegister.concat_apply_left, QRegister.concat_apply_right]
              rw [QRegister.concat_apply_right]
              exact hrB_tau.symm.trans (congrArg rBody.wires (Fin.ext (by change 2 * N + (bSel + bSel) + 1 = 2 * N + (i.val - 1); omega)))
            · have hi_eq : i = Fin.natAdd (1 + (bSel + bSel) + 2) 0 :=
                Fin.ext (by simp [Fin.val_natAdd]; omega)
              rw [show ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                    (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _) i =
                  ((((QRegister.singleton ancAnd).concat (rMu.concat rNu h_mu_nu) _).concat
                    (QRegister.pair rSigma rTau h_sig_tau) _).concat (QRegister.singleton rSw) _)
                    (Fin.natAdd (1 + (bSel + bSel) + 2) 0) from
                congrArg _ hi_eq]
              rw [QRegister.concat_apply_right]
              exact hrB_sw.symm.trans (by congr 1; apply Fin.ext; change 2 * N + (bSel + bSel) + 2 = 2 * N + (i.val - 1); omega)
  have hsp_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_ta_all) rECP hECP_c hsp_cat0
  have hz2_raw := orbitalReflectDeintDyn_cat (Var := Var) v hN w maxLen hw_pos hw hmax ru bPh K hlenK hboundK
    rSys ancAnd rSigma rMu rAngBuf rMask rCat rAncG rAncQ
    h_a_sys h_sig_sys h_a_sig
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_mu_sig.ne i j)
    h_sig_buf h_sig_m_all h_sig_cat h_sig_ag h_sig_aq
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_a_mu h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  let rED2 : QRegister ((2 * N + (1 + bSel)) + 1) ((mBody + 3) + 1) :=
    { wires := ⟨fun idx ↦
        if h0 : idx.val < 2 * N then Fin.castAdd 1 (Fin.castAdd 3 ⟨idx.val, by omega⟩)
        else if idx.val = 2 * N then Fin.natAdd (mBody + 3) 0
        else if h1 : idx.val < 2 * N + (1 + bSel) then Fin.castAdd 1 (Fin.castAdd 3 ⟨idx.val - 1, by omega⟩)
        else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (bSel + bSel), by omega⟩),
      by intro a b hab; dsimp only at hab; have ha := a.isLt; have hb := b.isLt
         split_ifs at hab <;> (have hv := congrArg Fin.val hab; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)) ⟩ }
  have hED2_c := concat_deint_coord rSys ancAnd rMu rSigma h_a_mu h_a_sys h_sys_mu
    h_sig_sys (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_a_sig.symm)
    h_mu_sig rTA rED2
    (fun q ↦ by
      change rSys q = rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _)
      rw [dite_eq_left (by simp [Fin.val_castAdd, q.isLt]), QRegister.concat_apply_left, QRegister.concat_apply_left]
      exact (hrB_sys q).symm.trans (congrArg rBody.wires (Fin.ext (by simp [Fin.val_castAdd]))))
    (by
      change ancAnd = rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _)
      rw [dite_eq_right (by change ¬(2 * N < 2 * N); omega),
        ite_eq_left (by change 2 * N = 2 * N; rfl), QRegister.concat_apply_right]; rfl)
    (fun j ↦ by
      change rMu j = rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _)
      have hval : (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j))).val = 2 * N + 1 + j.val := by
        simp [Fin.val_castAdd, Fin.val_natAdd]; omega
      rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega),
        QRegister.concat_apply_left, QRegister.concat_apply_left]
      exact (hrB_mu j).symm.trans (congrArg rBody.wires (Fin.ext (by dsimp; omega))))
    (by
      change rSigma = rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _)
      have hval : (Fin.natAdd (2 * N + (1 + bSel)) (0 : Fin 1)).val = 2 * N + (1 + bSel) := by simp [Fin.val_natAdd]
      rw [dite_eq_right (by change ¬(2 * N + (1 + bSel) < 2 * N); omega),
        ite_eq_right (by change 2 * N + (1 + bSel) ≠ 2 * N; omega),
        dite_eq_right (by change ¬(2 * N + (1 + bSel) < 2 * N + (1 + bSel)); omega),
        QRegister.concat_apply_left, QRegister.concat_apply_left, hrB_sig])
  have hz2_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_ta_all) rED2 hED2_c hz2_raw
  have hbody_cat := RealizesCatalyticSubroutine.seq hsp_cat hz2_cat
  -- Define `U_eff_br` on `rTarget`: when `isGoodBar = 1 ∧ rIs2 = 1`, apply `Z1 * Sp` on `rBody`
  let Z1_op := orbitalReflectOnBody hN w bSel K angFn
  let Sp_op := thcSelectBodySwap N bSel
  let U_eff_br : Unitary (2 ^ (mBody + 3)) :=
    blockDiagUnitary fun s : BitAssignment 3 ↦
      if s 0 = 1 ∧ s 2 = 1 then Z1_op * Sp_op else 1
  -- Apply `SelectTop.RealizesCatalyticSubroutine.andBracket`!
  let i1 : Wire (mBody + 3) := Fin.natAdd mBody 0
  let i2 : Wire (mBody + 3) := Fin.natAdd mBody 2
  have hi12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2, Fin.val_natAdd] at this
  have h_c3_a : rCtrl3.DisjointWires (QRegister.singleton ancAnd) := by
    rw [QRegister.disjoint_iff]; intro i j; fin_cases i
    · exact h_g_a
    · exact h_sgn_a
    · exact h_is2_a
  have hbr_conj :
      (QRegister.singleton ancAnd).basisOutcomeProjector 0 *
        (Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
          (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 *
        (rTA.embedUnitary
          (rED2.embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn) *
            rECP.embedUnitary (cswapPairUnitary bSel))).1 =
      (QRegister.singleton ancAnd).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff_br).1 *
        (Circuit.TOFF (rTarget i1) (rTarget i2) ancAnd
          (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)).eval.1 := by
    have h_step : ∀ (δ : BitAssignment n),
        (rTA.embedUnitary (rED2.embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn) *
            rECP.embedUnitary (cswapPairUnitary bSel))).1 *ᵥ ket δ =
        if δ ancAnd = 1 then
          (rBody.embedUnitary (Z1_op * Sp_op)).1 *ᵥ ket δ
        else ket δ := fun δ ↦ by
      rw [QRegister.embedUnitary_mul, ← embedUnitary_mul_ket,
        ← embedUnitary_regComp, ← embedUnitary_regComp]
      have hcp := embed_cswapPair_eq_bodySwap rBody ancAnd h_b_a (regComp rTA rECP)
        (by change rTA (if (0 : Fin _).val = 0 then Fin.natAdd (mBody + 3) 0 else _) = ancAnd
            simp only [Fin.val_zero, ite_true]
            exact QRegister.concat_apply_right rTarget (QRegister.singleton ancAnd) h_t_a 0)
        (fun a ↦ by change rTA (if (⟨1 + a.val, _⟩ : Fin _).val = 0 then _ else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (1 + a.val - 1), _⟩)) = _
                    rw [if_neg (by dsimp; omega), QRegister.concat_apply_left, QRegister.concat_apply_left]
                    congr 1; exact Fin.ext (by dsimp; omega))
        (fun b ↦ by change rTA (if (⟨1 + bSel + b.val, _⟩ : Fin _).val = 0 then _ else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (1 + bSel + b.val - 1), _⟩)) = _
                    rw [if_neg (by dsimp; omega), QRegister.concat_apply_left, QRegister.concat_apply_left]
                    congr 1; exact Fin.ext (by dsimp; omega))
        (by change rTA (if (⟨1 + (bSel + bSel), _⟩ : Fin _).val = 0 then _ else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (1 + (bSel + bSel) - 1), _⟩)) = _
            rw [if_neg (by dsimp; omega), QRegister.concat_apply_left, QRegister.concat_apply_left]
            exact congrArg rBody.wires (Fin.ext (by dsimp; omega)))
        (by change rTA (if (⟨1 + (bSel + bSel) + 1, by omega⟩ : Fin (1 + (bSel + bSel) + 2 + 1)).val = 0 then Fin.natAdd (mBody + 3) 0 else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (1 + (bSel + bSel) + 1 - 1), by omega⟩)) = rBody ⟨2 * N + (bSel + bSel) + 1, by omega⟩
            rw [if_neg (by dsimp; omega), QRegister.concat_apply_left, QRegister.concat_apply_left]
            exact congrArg rBody.wires (Fin.ext (by dsimp only [bSel]; omega)))
        (by change rTA (if (⟨1 + (bSel + bSel) + 2, by omega⟩ : Fin (1 + (bSel + bSel) + 2 + 1)).val = 0 then Fin.natAdd (mBody + 3) 0 else Fin.castAdd 1 (Fin.castAdd 3 ⟨2 * N + (1 + (bSel + bSel) + 2 - 1), by omega⟩)) = rBody ⟨2 * N + (bSel + bSel) + 2, by omega⟩
            rw [if_neg (by dsimp; omega), QRegister.concat_apply_left, QRegister.concat_apply_left]
            exact congrArg rBody.wires (Fin.ext (by dsimp only [bSel]; omega))) δ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      change ((regComp rTA rED2).embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn)).1 *ᵥ
        (((regComp rTA rECP).embedUnitary (cswapPairUnitary bSel)).1 *ᵥ ket δ) = _
      rw [hcp]
      have hD2_sys : ∀ (q : Fin (2 * N)), (regComp rTA rED2) (Fin.castAdd 1 (Fin.castAdd (1 + bSel) q)) = rBody ⟨q.val, by omega⟩ := fun q ↦ by
        change rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _) = _
        rw [dite_eq_left (by simp [Fin.val_castAdd, q.isLt]), QRegister.concat_apply_left, QRegister.concat_apply_left]
        exact congrArg rBody.wires (Fin.ext (by simp [Fin.val_castAdd]))
      have hD2_ctrl : (regComp rTA rED2) (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.castAdd bSel 0))) = ancAnd := by
        change rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _) = _
        rw [dite_eq_right (by simp [Fin.val_castAdd, Fin.val_natAdd]),
          if_pos (by simp [Fin.val_castAdd, Fin.val_natAdd])]
        exact QRegister.concat_apply_right rTarget (QRegister.singleton ancAnd) h_t_a 0
      have hD2_mu : ∀ (j : Fin bSel), (regComp rTA rED2) (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) = rBody ⟨2 * N + j.val, by omega⟩ := fun j ↦ by
        change rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _) = _
        have hv : (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j))).val = 2 * N + 1 + j.val := by
          simp [Fin.val_castAdd, Fin.val_natAdd]; omega
        rw [dite_eq_right (by omega), if_neg (by omega), dite_eq_left (by omega),
          QRegister.concat_apply_left, QRegister.concat_apply_left]
        exact congrArg rBody.wires (Fin.ext (by dsimp only [bSel]; omega))
      have hD2_sig : (regComp rTA rED2) (Fin.natAdd (2 * N + (1 + bSel)) (0 : Fin 1)) = rBody ⟨2 * N + (bSel + bSel), by omega⟩ := by
        change rTA (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _) = _
        have hv : (Fin.natAdd (2 * N + (1 + bSel)) (0 : Fin 1)).val = 2 * N + (1 + bSel) := by simp [Fin.val_natAdd]
        rw [dite_eq_right (by change ¬(2 * N + (1 + bSel) < 2 * N); omega),
          if_neg (by change 2 * N + (1 + bSel) ≠ 2 * N; omega),
          dite_eq_right (by change ¬(2 * N + (1 + bSel) < 2 * N + (1 + bSel)); omega),
          QRegister.concat_apply_left, QRegister.concat_apply_left]
      by_cases ha : δ ancAnd = 1
      · rw [ite_eq_left ha, ite_eq_left ha]
        exact mulVec_embed_cond (regComp rTA rED2) rBody ancAnd h_b_a
          (orbitalReflectDeintUnitary hN w bSel K angFn) Z1_op Sp_op
          (fun β ↦ embed_orbitalReflectDeint_eq_onBody hN w bSel K angFn rBody ancAnd h_b_a
            (regComp rTA rED2) hD2_sys hD2_ctrl hD2_mu hD2_sig β) δ ha
      · rw [ite_eq_right ha, ite_eq_right ha,
          embed_orbitalReflectDeint_eq_onBody hN w bSel K angFn rBody ancAnd h_b_a (regComp rTA rED2)
          hD2_sys hD2_ctrl hD2_mu hD2_sig δ, ite_eq_right ha]
    exact toff_conj_body_pair rBody rCtrl3 h_b_c3 ancAnd h_b_a h_c3_a (Z1_op * Sp_op) _ h_step
  let sp_br := cswapPairDyn (Var := Var) v ancAnd anc0 rMu rNu rSigma rTau rSw
    h_a_mu h_a_nu h_mu_nu (h_a_m.ne 0 ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_mu_m.ne i ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_nu_m.ne i ⟨0, hw_pos⟩)
    h_a_sig h_a_tau h_sig_tau hsig_m0 htau_m0 h_a_sw
  let z2_br := orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
    rSys ancAnd rSigma anc0 rMu rAngBuf rMask rCat rAncG rAncQ
    h_a_sys h_sig_sys h_a_sig hsig_m0
    (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_sys_m.ne i ⟨0, hw_pos⟩)
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_a_mu h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  have hbr_cat := @RealizesCatalyticSubroutine.andBracket Var _ n (mBody + 3) _ bCat v
    rTarget ancAnd rRest rCat h_t_a h_r_c h_a_r h_a_cat h_t_r h_t_cat i1 i2 hi12
    (rED2.embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn) *
      rECP.embedUnitary (cswapPairUnitary bSel))
    U_eff_br
    (.seq sp_br z2_br)
    hbody_cat hbr_conj
  -- Build `X`, `CZ` on `rTarget`
  let UX_op : Unitary (2 ^ (mBody + 3)) :=
    (QRegister.singleton i1).embedUnitary (Circuit.X (0 : Wire 1)).eval
  let UCZ_op : Unitary (2 ^ (mBody + 3)) :=
    (QRegister.pair i1 (Fin.natAdd mBody 1) (by intro h; have := congrArg Fin.val h; simp [i1, Fin.val_natAdd] at this)).embedUnitary
      (czCirc (0 : Wire 2) 1 (by decide)).eval
  have hX_cat : RealizesCatalyticSubroutine rTarget rScr rCat h_sc_c h_t_all UX_op
      (DynamicCircuit.circuit (Var := Var) (Circuit.X isGoodBar)).compile := by
    have hX0 := CleanSim.ofCircuit (Var := Var) (QRegister.singleton isGoodBar) rScr
      (disjoint_concat_right h_a_r (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_g_a)
        (disjoint_concat_right _ h_g_buf (disjoint_concat_right _ h_g_m (disjoint_concat_right h_ag_aq h_g_ag h_g_aq))))
      (Circuit.X (0 : Wire 1))
    have hX1 : CleanSim (QRegister.singleton isGoodBar) rScr (Circuit.X (0 : Wire 1)).eval
        (.circuit (Var := Var) (Circuit.X isGoodBar)) := by
      simpa [Circuit.onRegister_relocates_gate, Circuit.X] using hX0
    exact RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all) (QRegister.singleton i1)
      (fun j ↦ by fin_cases j; change isGoodBar = rTarget i1; rw [QRegister.concat_apply_right]; rfl)
      (RealizesCatalyticSubroutine.ofCleanSim _ rScr rCat h_sc_c
        (disjoint_concat_right h_sc_c
          (disjoint_concat_right h_a_r (by rw [QRegister.disjoint_iff]; intro i j; simpa using h_g_a)
            (disjoint_concat_right _ h_g_buf (disjoint_concat_right _ h_g_m (disjoint_concat_right h_ag_aq h_g_ag h_g_aq))))
          h_g_cat)
        _ _ hX1)
  have hCZ_cat : RealizesCatalyticSubroutine rTarget rScr rCat h_sc_c h_t_all UCZ_op
      (DynamicCircuit.circuit (Var := Var) (czCirc isGoodBar rSign h_g_sgn)).compile := by
    have hsw : (czCirc (0 : Wire 2) 1 (by decide)).onRegister (QRegister.pair isGoodBar rSign h_g_sgn) =
        czCirc isGoodBar rSign h_g_sgn := by
      simp only [czCirc, Circuit.H, Circuit.CNOT, Circuit.onRegister_seq,
        Circuit.onRegister_relocates_gate]
      have hp0 : (QRegister.pair isGoodBar rSign h_g_sgn).compose (QRegister.singleton 1) = QRegister.singleton rSign := by
        ext j; fin_cases j; rfl
      have hp1 : (QRegister.pair isGoodBar rSign h_g_sgn).compose (QRegister.pair (0 : Wire 2) 1 (by decide)) =
          QRegister.pair isGoodBar rSign h_g_sgn := by ext j; fin_cases j <;> rfl
      rw [hp0, hp1]
    have hcz_s : (QRegister.pair isGoodBar rSign h_g_sgn).DisjointWires rScr := by
      rw [QRegister.disjoint_iff]; intro i j; fin_cases i
      · exact (disjoint_concat_right h_a_r (by rw [QRegister.disjoint_iff]; intro a b; simpa using h_g_a)
          (disjoint_concat_right _ h_g_buf (disjoint_concat_right _ h_g_m (disjoint_concat_right h_ag_aq h_g_ag h_g_aq)))).ne 0 j
      · exact (disjoint_concat_right h_a_r (by rw [QRegister.disjoint_iff]; intro a b; simpa using h_sgn_a)
          (disjoint_concat_right _ h_sgn_buf (disjoint_concat_right _ h_sgn_m (disjoint_concat_right h_ag_aq h_sgn_ag h_sgn_aq)))).ne 0 j
    have hcz0 := CleanSim.ofCircuit (Var := Var) (QRegister.pair isGoodBar rSign h_g_sgn) rScr hcz_s
      (czCirc (0 : Wire 2) 1 (by decide))
    rw [hsw] at hcz0
    exact RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_t_all)
      (QRegister.pair i1 (Fin.natAdd mBody 1) (by intro h; have := congrArg Fin.val h; simp [i1, Fin.val_natAdd] at this))
      (fun j ↦ by
        fin_cases j
        · exact (QRegister.concat_apply_right rBody rCtrl3 h_b_c3 0).symm
        · exact (QRegister.concat_apply_right rBody rCtrl3 h_b_c3 1).symm)
      (RealizesCatalyticSubroutine.ofCleanSim _ rScr rCat h_sc_c
        (disjoint_concat_right h_sc_c hcz_s (by
          rw [QRegister.disjoint_iff]; intro i j; fin_cases i
          · exact h_g_cat.ne 0 j
          · exact h_sgn_cat.ne 0 j))
        _ _ hcz0)
  have hseq := RealizesCatalyticSubroutine.seq hX_cat
    (RealizesCatalyticSubroutine.seq hCZ_cat
      (RealizesCatalyticSubroutine.seq hz1_cat
        (RealizesCatalyticSubroutine.seq hbr_cat hX_cat)))
  -- Prove the exact unitary product equals `thcSelectUnitary` on every ket `γ`!
  have hU_eq : UX_op * (U_eff_br * (rED1.embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn) * (UCZ_op * UX_op))) =
      thcSelectUnitary hN w bSel K angFn :=
    thcSelect_alg_eq Z1_op Sp_op (rED1.embedUnitary (orbitalReflectDeintUnitary hN w bSel K angFn))
      (fun δ ↦ embed_orbitalReflectDeint_eq_onBody hN w bSel K angFn
        (QRegister.block 0 mBody (by omega)) i1
        (by rw [QRegister.disjoint_iff]; intro i j; intro h; have := congrArg Fin.val h
            simp [QRegister.block, i1, Fin.val_natAdd] at this; omega)
        rED1
        (fun q ↦ by
          change (if h0 : _ then _ else _) = _
          rw [dite_eq_left (by simp [Fin.val_castAdd, q.isLt])]; exact Fin.ext (by simp [QRegister.block, Fin.val_castAdd]))
        (by
          change (if h0 : _ then _ else if _ = _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_castAdd, Fin.val_natAdd]),
            ite_eq_left (by simp [Fin.val_castAdd, Fin.val_natAdd])])
        (fun j ↦ by
          change (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _) = _
          have hv : (Fin.castAdd 1 (Fin.natAdd (2 * N) (Fin.natAdd 1 j))).val = 2 * N + 1 + j.val := by
            simp [Fin.val_castAdd, Fin.val_natAdd]; omega
          rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
          exact Fin.ext (by simp [QRegister.block, Fin.val_castAdd]; omega))
        (by
          change (if h0 : _ then _ else if _ = _ then _ else if h1 : _ then _ else _) = _
          have hv : (Fin.natAdd (2 * N + (1 + bSel)) (0 : Fin 1)).val = 2 * N + (1 + bSel) := by simp [Fin.val_natAdd]
          rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]
          exact Fin.ext (by simp [QRegister.block, Fin.val_castAdd])) δ)
  have h_i1_eq : rTarget i1 = isGoodBar :=
    QRegister.concat_apply_right rBody rCtrl3 h_b_c3 0
  have h_i2_eq : rTarget i2 = rIs2 :=
    QRegister.concat_apply_right rBody rCtrl3 h_b_c3 2
  have hbr_eq : andBracket v (rTarget i1) (rTarget i2) ancAnd
        (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)
        (.seq sp_br z2_br) =
      andBracket v isGoodBar rIs2 ancAnd h_g_is2 h_g_a h_is2_a (.seq sp_br z2_br) := by
    have : ∀ (c1 c2 : Wire n) (h12 : c1 ≠ c2) (h1a : c1 ≠ ancAnd) (h2a : c2 ≠ ancAnd)
        (e1 : c1 = isGoodBar) (e2 : c2 = rIs2),
        andBracket v c1 c2 ancAnd h12 h1a h2a (.seq sp_br z2_br) =
        andBracket v isGoodBar rIs2 ancAnd h_g_is2 h_g_a h_is2_a (.seq sp_br z2_br) := by
      intro c1 c2 h12 h1a h2a e1 e2; subst e1; subst e2; rfl
    exact this _ _ _ _ _ h_i1_eq h_i2_eq
  have hP_eq :
      (DynamicCircuit.circuit (Var := Var) (Circuit.X isGoodBar)).compile.qSeq
        ((DynamicCircuit.circuit (Var := Var) (czCirc isGoodBar rSign h_g_sgn)).compile.qSeq
          ((orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
              rSys isGoodBar rSigma anc0 rMu rAngBuf rMask rCat rAncG rAncQ
              h_g_sys h_sig_sys h_g_sig hsig_m0
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h_sys_m.ne i ⟨0, hw_pos⟩)
              h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
              h_g_mu h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
              h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
              h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
              angFn).compile.qSeq
            ((andBracket v (rTarget i1) (rTarget i2) ancAnd
                (rTarget.wires.injective.ne hi12) (h_t_a.ne i1 0) (h_t_a.ne i2 0)
                (.seq sp_br z2_br)).compile.qSeq
              (DynamicCircuit.circuit (Var := Var) (Circuit.X isGoodBar)).compile))) =
      (thcSelectDyn (Var := Var) v hN w maxLen hw_pos hw hmax ru bPh K hlenK hboundK
        rSys rMu rNu rSigma rTau rSw isGoodBar rSign rIs2 ancAnd rAngBuf rMask rCat rAncG rAncQ
        h_g_sys h_a_sys h_sig_sys h_g_sig h_a_sig h_g_sgn h_g_is2 h_g_a h_is2_a
        h_g_mu h_a_mu h_a_nu h_mu_nu h_a_tau h_sig_tau h_a_sw
        h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
        h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
        h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
        h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq h_nu_m hsig_m0 htau_m0
        h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
        angFn).compile := by
    rw [hbr_eq]; rfl
  simp only [mul_assoc] at hU_eq hseq
  exact RealizesCatalyticSubroutine.ofEq hU_eq (hP_eq ▸ hseq)

end QuantumComputation.THC
