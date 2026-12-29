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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareAlias
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareFlatAction
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareTriState
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectCat

/-!
# Complete `PREPARE` / `PREPARE†` on Exact `Params.lean` Qubit & `T` Budgets

1. `aaPrepExactOnFlagUnitary` + `prepAADynExact_cat_on_flag` + `prepAAInvDynExact_cat_on_flag`:
   lifts `prepAADynExact` / `prepAAInvDynExact` to `rIdx ⊕ isGoodBar` using **strictly**
   `rScr = rConst ⊕ rAnc ⊕ rMask ⊕ rCatAnc` (`2 * nF + 2 * bCat - 1` qubits = `Params.qAA`!).
2. `thcPrepareUnitary` + `thcPrepareDyn` + `thcPrepareInvDyn`:
   exact 5-step composition `prepAADynExact ;; markGood ;; flatAliasDyn ;; triSymmCore ;; X isGoodBar`
   (and exact reverse for `thcPrepareInvDyn`).
3. `count_T_thcPrepareDyn`, `count_T_thcPrepareInvDyn` (`≤ thcPrepareTCost N M aleph beth`),
   `count_TOFF_thcPrepareDyn = 0`, `count_TOFF_thcPrepareInvDyn = 0`.
4. `thcPrepareDyn_cat`, `thcPrepareInvDyn_cat`: exact `RealizesCatalyticSubroutine` on
   `rBlock` (`thcBlockAncillasDef N M aleph`) with clean scratch `rScratch` (`thcScratchAncillasDef`)
   and phase-gradient catalyst `rCat` (`thcBCat beth`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Exact `prepAADynExact` on `rIdx ⊕ flag` (Zero Extra Scratch Qubits!) -/

/-- Exact unitary of `prepAADynExact` acting on `rIdx (w) ⊕ {flag} (1)` without dropping `flag`. -/
noncomputable def aaPrepExactOnFlagUnitary (w bCat d kAA : ℕ) : Unitary (2 ^ (w + 1)) :=
  let rI : QRegister w (w + 1) := QRegister.block 0 w (by omega)
  let rF : QRegister 1 (w + 1) := QRegister.singleton (Fin.natAdd w 0)
  if d ≤ 1 then 1
  else if d = 2 ^ w then rI.embedUnitary (hadAll (QRegister.whole w)).eval
  else
    let Hw := rI.embedUnitary (hadAll (QRegister.whole w)).eval
    let Xw := rI.embedUnitary (xAll (QRegister.whole w)).eval
    let Uc := cmpLtConstUnitary w d
    let Up := rF.embedUnitary (phaseKick1Unitary bCat kAA)
    let Uo := Uc * (Up * Uc)
    let Umc := rI.embedUnitary (mcPhaseKickUnitary bCat kAA w)
    Hw * (Xw * (Umc * (Xw * (Hw * (Uo * Hw)))))

@[simp] private theorem sliceReg_apply_top {a n : ℕ} (r : QRegister a n) (off len : ℕ)
    (h : off + len ≤ a) (i : Fin len) :
    sliceReg r off len h i = r ⟨off + i.val, by omega⟩ := rfl

private theorem embedUnitary_star_top {k n : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k)) :
    star (r.embedUnitary U) = r.embedUnitary (star U) := by
  apply Subtype.ext
  change (r.embedMatrix U.1)ᴴ = r.embedMatrix U.1ᴴ
  exact (QRegister.embedMatrix_conjTranspose r U.1).symm

private theorem star_cmpLtConstUnitary_top (w d : ℕ) :
    star (cmpLtConstUnitary w d) = cmpLtConstUnitary w d := by
  apply Subtype.ext
  unfold cmpLtConstUnitary
  change (bitPermUnitary _).1ᴴ = (bitPermUnitary _).1
  let fn (γ : BitAssignment (w + 1)) : BitAssignment (w + 1) :=
    Function.update γ (Fin.natAdd w 0)
      (γ (Fin.natAdd w 0) +
        if bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) < d % 2 ^ w then 1 else 0)
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    dsimp only [fn]
    have hne : ∀ i : Fin w, Fin.castAdd 1 i ≠ Fin.natAdd w 0 := fun i h ↦ by
      have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp_rw [Function.update_of_ne (hne _), Function.update_self, Function.update_idem,
      add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
  let e : Equiv.Perm (BitAssignment (w + 1)) := ⟨fn, fn, hinv, hinv⟩
  change (bitPermUnitary e).1ᴴ = (bitPermUnitary e).1
  have hsq : (bitPermUnitary e).1 * (bitPermUnitary e).1 = 1 := by
    apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec]
    have hket : ∀ (p : Equiv.Perm (BitAssignment (w + 1))) (β : BitAssignment (w + 1)),
        (bitPermUnitary p).1 *ᵥ ket β = ket (p β) := fun p β ↦ by
      have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (w + 1)) p β
      rw [QRegister.whole_embedUnitary] at h
      have hw : writeReg β (QRegister.whole (w + 1)) (p fun i ↦ β (QRegister.whole (w + 1) i)) = p β :=
        funext fun i ↦ writeReg_apply_reg β (QRegister.whole (w + 1)) _ i
      rwa [hw] at h
    rw [hket, hket, show e (e γ) = γ from hinv γ, Matrix.one_mulVec]
  have hunit : (bitPermUnitary e).1ᴴ * (bitPermUnitary e).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary e).2.1
  calc (bitPermUnitary e).1ᴴ
      = (bitPermUnitary e).1ᴴ * ((bitPermUnitary e).1 * (bitPermUnitary e).1) := by
          rw [hsq, Matrix.mul_one]
    _ = ((bitPermUnitary e).1ᴴ * (bitPermUnitary e).1) * (bitPermUnitary e).1 :=
          (Matrix.mul_assoc ..).symm
    _ = (bitPermUnitary e).1 := by rw [hunit, Matrix.one_mul]

private theorem star_phaseKick1Unitary_top (bCat k : ℕ) :
    star (phaseKick1Unitary bCat k) = phaseKick1Unitary bCat (invPhaseIdx bCat k) := by
  apply Subtype.ext
  change (phaseKick1Unitary bCat k).1ᴴ = (phaseKick1Unitary bCat (invPhaseIdx bCat k)).1
  have hexp := exp_invPhaseIdx bCat k
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [phaseKick1Unitary, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, star_one, star_zero,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Complex.exp_zero,
      mul_one]
  rw [show Complex.I * ↑(2 * π * ↑k / 2 ^ bCat) =
        2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ) by push_cast; ring,
      show Complex.I * ↑(2 * π * ↑(invPhaseIdx bCat k) / 2 ^ bCat) =
        2 * π * Complex.I * (invPhaseIdx bCat k : ℂ) / (2 ^ bCat : ℂ) by push_cast; ring]
  exact hexp.symm

theorem star_aaPrepExactOnFlagUnitary (w bCat d kAA : ℕ) :
    star (aaPrepExactOnFlagUnitary w bCat d kAA) =
      let rI : QRegister w (w + 1) := QRegister.block 0 w (by omega)
      let rF : QRegister 1 (w + 1) := QRegister.singleton (Fin.natAdd w 0)
      if d ≤ 1 then 1
      else if d = 2 ^ w then rI.embedUnitary (hadAll (QRegister.whole w)).eval
      else
        let kInv := invPhaseIdx bCat kAA
        let Hw := rI.embedUnitary (hadAll (QRegister.whole w)).eval
        let Xw := rI.embedUnitary (xAll (QRegister.whole w)).eval
        let Uc := cmpLtConstUnitary w d
        let Up := rF.embedUnitary (phaseKick1Unitary bCat kInv)
        let Uo := Uc * (Up * Uc)
        let Umc := rI.embedUnitary (mcPhaseKickUnitary bCat kInv w)
        Hw * (Uo * (Hw * (Xw * (Umc * (Xw * Hw))))) := by
  unfold aaPrepExactOnFlagUnitary
  dsimp only
  split_ifs
  · exact star_one _
  · rw [embedUnitary_star_top]; exact congrArg _ hadAll_eval_herm
  · have hH : ∀ (rI : QRegister w (w + 1)),
        star (rI.embedUnitary (hadAll (QRegister.whole w)).eval) =
          rI.embedUnitary (hadAll (QRegister.whole w)).eval := fun rI ↦ by
      rw [embedUnitary_star_top]; exact congrArg _ hadAll_eval_herm
    have hX : ∀ (rI : QRegister w (w + 1)),
        star (rI.embedUnitary (xAll (QRegister.whole w)).eval) =
          rI.embedUnitary (xAll (QRegister.whole w)).eval := fun rI ↦ by
      rw [embedUnitary_star_top]; exact congrArg _ xAll_eval_herm
    simp only [star_mul, hH, hX, star_cmpLtConstUnitary_top, embedUnitary_star_top,
      star_phaseKick1Unitary_top, star_mcPhaseKickUnitary, mul_assoc]

private theorem xAll_onRegister_top {w n : ℕ} (rIdx : QRegister w n) :
    (xAll (QRegister.whole w)).onRegister rIdx = xAll rIdx := by
  unfold xAll
  have h : ∀ l : List (Fin w),
      (l.foldr (fun i acc ↦ Circuit.X (QRegister.whole w i) ;;ᶜ acc) .identity).onRegister rIdx =
      l.foldr (fun i acc ↦ Circuit.X (rIdx i) ;;ᶜ acc) .identity := fun l ↦ by
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons, Circuit.onRegister_seq, ih, Circuit.X,
        Circuit.onRegister_relocates_gate]; congr 2
  have hseq1 : ∀ l : List (Fin w),
      (l.map (fun i ↦ Circuit.X (QRegister.whole w i))).foldr (· ;;ᶜ ·) .identity =
      l.foldr (fun i acc ↦ Circuit.X (QRegister.whole w i) ;;ᶜ acc) .identity :=
    fun l ↦ List.foldr_map ..
  have hseq2 : ∀ l : List (Fin w),
      (l.map (fun i ↦ Circuit.X (rIdx i))).foldr (· ;;ᶜ ·) .identity =
      l.foldr (fun i acc ↦ Circuit.X (rIdx i) ;;ᶜ acc) .identity :=
    fun l ↦ List.foldr_map ..
  rw [List.ofFn_eq_map, List.ofFn_eq_map, hseq1, hseq2]
  exact h (List.finRange w)

set_option maxHeartbeats 400000 in
/-- Exact catalytic lift of `prepAADynExact` onto `rIdx ⊕ flag` using **only** `rScr`
(`2 * w + 2 * bCat - 1` qubits — zero extra scratch!). -/
theorem prepAADynExact_cat_on_flag {Var : Type} [DecidableEq Var] {w bCat n : ℕ} (v : Var)
    (d kAA : ℕ) (hd_le : d ≤ 2 ^ w)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    (hic : rIdx.DisjointWires rConst) (hia : rIdx.DisjointWires rAnc)
    (hif : rIdx.DisjointWires (QRegister.singleton flag))
    (hca : rConst.DisjointWires rAnc)
    (hcf : rConst.DisjointWires (QRegister.singleton flag))
    (haf : rAnc.DisjointWires (QRegister.singleton flag))
    (hfc : (QRegister.singleton flag).DisjointWires rCat)
    (hfm : (QRegister.singleton flag).DisjointWires rMask)
    (hfp : (QRegister.singleton flag).DisjointWires rCatAnc)
    (h_ic_cat : rIdx.DisjointWires rCat) (h_ic_m : rIdx.DisjointWires rMask)
    (h_ic_p : rIdx.DisjointWires rCatAnc)
    (h_c_cat : rConst.DisjointWires rCat) (h_c_m : rConst.DisjointWires rMask)
    (h_c_p : rConst.DisjointWires rCatAnc)
    (h_a_cat : rAnc.DisjointWires rCat) (h_a_m : rAnc.DisjointWires rMask)
    (h_a_p : rAnc.DisjointWires rCatAnc)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_p : rMask.DisjointWires rCatAnc)
    (h_cat_p : rCat.DisjointWires rCatAnc) :
    let rIF := rIdx.concat (QRegister.singleton flag) hif
    let rScr := rConst.concat (rAnc.concat (rMask.concat rCatAnc h_m_p)
      (disjoint_concat_right h_m_p h_a_m h_a_p))
      (disjoint_concat_right _ hca (disjoint_concat_right h_m_p h_c_m h_c_p))
    let hsc : rScr.DisjointWires rCat :=
      disjoint_concat_left _ h_c_cat
        (disjoint_concat_left _ h_a_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
    let h_if_s : rIF.DisjointWires rScr :=
      disjoint_concat_left hif
        (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
        (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
    let h_if_all : rIF.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_right hsc h_if_s (disjoint_concat_left hif h_ic_cat hfc)
    RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
      (aaPrepExactOnFlagUnitary w bCat d kAA)
      (prepAADynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
        hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
        h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).compile := by
  intro rIF rScr hsc h_if_s h_if_all
  unfold prepAADynExact aaPrepExactOnFlagUnitary
  dsimp only
  let rI_emb : QRegister w (w + 1) := QRegister.block 0 w (by omega)
  have h_rI_eq : ∀ j : Fin w, rI_emb j = Fin.castAdd 1 j := fun j ↦ Fin.ext (Nat.zero_add j.val)
  have h_rI_map : ∀ j : Fin w, rIdx j = rIF (rI_emb j) := fun j ↦ by
    rw [h_rI_eq j, QRegister.concat_apply_left]
  by_cases hd1 : d ≤ 1
  · simp only [ite_eq_left hd1]
    exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all 1 _
      (CleanSim.ofCircuit_eq rIF rScr h_if_s Circuit.identity 1 (by simp))
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · simp only [ite_eq_left hfull]
      have hH := CleanSim.ofCircuit (Var := Var) rIdx rScr
        (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
        (hadAll (QRegister.whole w))
      rw [hadAll_onRegister] at hH
      exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all _ _
        (CleanSim.ofSubTarget rI_emb h_rI_map hH)
    · simp only [ite_eq_right hfull]
      have hd_lt : d < 2 ^ w := lt_of_le_of_ne hd_le hfull
      have hw_pos : 0 < w := by
        by_contra h0; push Not at h0; have hw0 : w = 0 := by omega
        subst hw0; simp at hd_lt; omega
      have hw0 : w ≠ 0 := by omega
      have h_i_s : rIdx.DisjointWires rScr :=
        disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))
      have hH_cat : RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
          (rI_emb.embedUnitary (hadAll (QRegister.whole w)).eval)
          (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile := by
        have hH := CleanSim.ofCircuit (Var := Var) rIdx rScr h_i_s (hadAll (QRegister.whole w))
        rw [hadAll_onRegister] at hH
        exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all _ _
          (CleanSim.ofSubTarget rI_emb h_rI_map hH)
      have hX_cat : RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
          (rI_emb.embedUnitary (xAll (QRegister.whole w)).eval)
          (DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile := by
        have hX := CleanSim.ofCircuit (Var := Var) rIdx rScr h_i_s (xAll (QRegister.whole w))
        rw [xAll_onRegister_top] at hX
        exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all _ _
          (CleanSim.ofSubTarget rI_emb h_rI_map hX)
      have hcmp_cat : RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
          (cmpLtConstUnitary w d)
          (cmpLtConstDyn (Var := Var) v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile := by
        have hcs := CleanSim.ofSubScratch h_if_s
          (fun i ↦ Fin.addCases
            (fun a ↦ ⟨Fin.castAdd _ a, by rw [QRegister.concat_apply_left, QRegister.concat_apply_left]⟩)
            (fun b ↦ ⟨Fin.natAdd w (Fin.castAdd _ b), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]⟩) i)
          (cmpLtConstDyn_cleanSim (Var := Var) v d rIdx rConst rAnc flag hic hia hif hca hcf haf)
        exact RealizesCatalyticSubroutine.ofCleanSim _ rScr rCat hsc h_if_all _ _ hcs
      have hpk_raw := phaseKickConstDyn_cat (Var := Var) v kAA flag rCat rMask rCatAnc
        hfc hfm hfp h_m_cat h_m_p h_cat_p
      have hpk_scr := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm) hsc
        (disjoint_concat_right hsc
          (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
          hfc)
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.castAdd (bCat - 1) a)), by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_left]⟩)
          (fun b ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.natAdd bCat b)), by
            rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) i)
        hpk_raw
      have hpk_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_if_all)
        (QRegister.singleton (Fin.natAdd w 0))
        (fun j ↦ by fin_cases j; exact (QRegister.concat_apply_right rIdx (QRegister.singleton flag) hif 0).symm)
        hpk_scr
      have hor_cat := RealizesCatalyticSubroutine.ofEq (mul_assoc _ _ _)
        (RealizesCatalyticSubroutine.seq hcmp_cat (RealizesCatalyticSubroutine.seq hpk_cat hcmp_cat))
      let rAncW : QRegister (w - 1) n :=
        { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
            fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
      have h_i_aw : rIdx.DisjointWires rAncW := by
        rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩
      have h_aw_cat : rAncW.DisjointWires rCat := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_a_cat.ne ⟨i.val, by omega⟩ j
      have h_aw_m : rAncW.DisjointWires rMask := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_a_m.ne ⟨i.val, by omega⟩ j
      have h_aw_p : rAncW.DisjointWires rCatAnc := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_a_p.ne ⟨i.val, by omega⟩ j
      have hmc_raw := mcAndApply_phaseKick_cat (Var := Var) v kAA rCat rMask rCatAnc
        h_m_cat h_m_p h_cat_p w rIdx rAncW flag h_i_aw h_ic_cat h_ic_m h_ic_p
        h_aw_cat h_aw_m h_aw_p hfc hfm hfp hw_pos
      have hmc_scr := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left _ h_aw_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
        hsc (disjoint_concat_right hsc h_i_s h_ic_cat)
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.natAdd w (Fin.castAdd (bCat + (bCat - 1)) ⟨a.val, by omega⟩), by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
              QRegister.concat_apply_left]; rfl⟩)
          (fun p ↦ Fin.addCases
            (fun m0 ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.castAdd (bCat - 1) m0)), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_left]⟩)
            (fun p0 ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.natAdd bCat p0)), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right]⟩) p) i)
        hmc_raw
      have hmc_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_if_all) rI_emb h_rI_map hmc_scr
      have hdiff := RealizesCatalyticSubroutine.seq hH_cat
        (RealizesCatalyticSubroutine.seq hX_cat
          (RealizesCatalyticSubroutine.seq hmc_cat
            (RealizesCatalyticSubroutine.seq hX_cat hH_cat)))
      have hseq := RealizesCatalyticSubroutine.seq hH_cat
        (RealizesCatalyticSubroutine.seq hor_cat hdiff)
      have hP_eq :
          (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile.qSeq
            (((cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile.qSeq
              ((phaseKickConstDyn v kAA flag rCat rMask rCatAnc hfc hfm hfp h_m_cat h_m_p h_cat_p).compile.qSeq
                (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile)).qSeq
              ((DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile.qSeq
                ((DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile.qSeq
                  ((mcAndApply v
                    (fun q ↦ if h : (∀ j : Fin bCat, q ≠ rCat j) ∧ (∀ j : Fin bCat, q ≠ rMask j) ∧
                        (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
                      phaseKickConstDyn v kAA q rCat rMask rCatAnc
                        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
                        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
                        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
                        h_m_cat h_m_p h_cat_p
                    else .identity)
                    w rIdx rAncW h_i_aw flag).compile.qSeq
                    ((DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile.qSeq
                      (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile))))) =
          (prepAADyn (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
            hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
            h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).compile := by
        simp only [← DynamicCircuit.compile_seq]
        refine congrArg DynamicCircuit.compile ?_
        unfold prepAADyn; simp only [ite_eq_right hw0]; rfl
      rw [hP_eq] at hseq
      exact RealizesCatalyticSubroutine.ofEq (by dsimp only [rI_emb]; simp only [mul_assoc]) hseq

set_option maxHeartbeats 800000 in
/-- Exact catalytic lift of `prepAAInvDynExact` onto `rIdx ⊕ flag` using **only** `rScr`. -/
theorem prepAAInvDynExact_cat_on_flag {Var : Type} [DecidableEq Var] {w bCat n : ℕ} (v : Var)
    (d kAA : ℕ) (hd_le : d ≤ 2 ^ w)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    (hic : rIdx.DisjointWires rConst) (hia : rIdx.DisjointWires rAnc)
    (hif : rIdx.DisjointWires (QRegister.singleton flag))
    (hca : rConst.DisjointWires rAnc)
    (hcf : rConst.DisjointWires (QRegister.singleton flag))
    (haf : rAnc.DisjointWires (QRegister.singleton flag))
    (hfc : (QRegister.singleton flag).DisjointWires rCat)
    (hfm : (QRegister.singleton flag).DisjointWires rMask)
    (hfp : (QRegister.singleton flag).DisjointWires rCatAnc)
    (h_ic_cat : rIdx.DisjointWires rCat) (h_ic_m : rIdx.DisjointWires rMask)
    (h_ic_p : rIdx.DisjointWires rCatAnc)
    (h_c_cat : rConst.DisjointWires rCat) (h_c_m : rConst.DisjointWires rMask)
    (h_c_p : rConst.DisjointWires rCatAnc)
    (h_a_cat : rAnc.DisjointWires rCat) (h_a_m : rAnc.DisjointWires rMask)
    (h_a_p : rAnc.DisjointWires rCatAnc)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_p : rMask.DisjointWires rCatAnc)
    (h_cat_p : rCat.DisjointWires rCatAnc) :
    let rIF := rIdx.concat (QRegister.singleton flag) hif
    let rScr := rConst.concat (rAnc.concat (rMask.concat rCatAnc h_m_p)
      (disjoint_concat_right h_m_p h_a_m h_a_p))
      (disjoint_concat_right _ hca (disjoint_concat_right h_m_p h_c_m h_c_p))
    let hsc : rScr.DisjointWires rCat :=
      disjoint_concat_left _ h_c_cat
        (disjoint_concat_left _ h_a_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
    let h_if_s : rIF.DisjointWires rScr :=
      disjoint_concat_left hif
        (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
        (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
    let h_if_all : rIF.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_right hsc h_if_s (disjoint_concat_left hif h_ic_cat hfc)
    RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
      (star (aaPrepExactOnFlagUnitary w bCat d kAA))
      (prepAAInvDynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
        hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
        h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).compile := by
  intro rIF rScr hsc h_if_s h_if_all
  rw [star_aaPrepExactOnFlagUnitary]
  dsimp only
  unfold prepAAInvDynExact
  dsimp only
  let rI_emb : QRegister w (w + 1) := QRegister.block 0 w (by omega)
  have h_rI_eq : ∀ j : Fin w, rI_emb j = Fin.castAdd 1 j := fun j ↦ Fin.ext (Nat.zero_add j.val)
  have h_rI_map : ∀ j : Fin w, rIdx j = rIF (rI_emb j) := fun j ↦ by
    rw [h_rI_eq j, QRegister.concat_apply_left]
  by_cases hd1 : d ≤ 1
  · simp only [ite_eq_left hd1]
    exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all 1 _
      (CleanSim.ofCircuit_eq rIF rScr h_if_s Circuit.identity 1 (by simp))
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · simp only [ite_eq_left hfull]
      have hH := CleanSim.ofCircuit (Var := Var) rIdx rScr
        (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
        (hadAll (QRegister.whole w))
      rw [hadAll_onRegister] at hH
      exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all _ _
        (CleanSim.ofSubTarget rI_emb h_rI_map hH)
    · simp only [ite_eq_right hfull]
      have hd_lt : d < 2 ^ w := lt_of_le_of_ne hd_le hfull
      have hw_pos : 0 < w := by
        by_contra h0; push Not at h0; have hw0 : w = 0 := by omega
        subst hw0; simp at hd_lt; omega
      have hw0 : w ≠ 0 := by omega
      let kInv := invPhaseIdx bCat kAA
      have h_i_s : rIdx.DisjointWires rScr :=
        disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))
      have hH_cat : RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
          (rI_emb.embedUnitary (hadAll (QRegister.whole w)).eval)
          (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile := by
        have hH := CleanSim.ofCircuit (Var := Var) rIdx rScr h_i_s (hadAll (QRegister.whole w))
        rw [hadAll_onRegister] at hH
        exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all _ _
          (CleanSim.ofSubTarget rI_emb h_rI_map hH)
      have hX_cat : RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
          (rI_emb.embedUnitary (xAll (QRegister.whole w)).eval)
          (DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile := by
        have hX := CleanSim.ofCircuit (Var := Var) rIdx rScr h_i_s (xAll (QRegister.whole w))
        rw [xAll_onRegister_top] at hX
        exact RealizesCatalyticSubroutine.ofCleanSim rIF rScr rCat hsc h_if_all _ _
          (CleanSim.ofSubTarget rI_emb h_rI_map hX)
      have hcmp_cat : RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
          (cmpLtConstUnitary w d)
          (cmpLtConstDyn (Var := Var) v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile := by
        have hcs := CleanSim.ofSubScratch h_if_s
          (fun i ↦ Fin.addCases
            (fun a ↦ ⟨Fin.castAdd _ a, by rw [QRegister.concat_apply_left, QRegister.concat_apply_left]⟩)
            (fun b ↦ ⟨Fin.natAdd w (Fin.castAdd _ b), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]⟩) i)
          (cmpLtConstDyn_cleanSim (Var := Var) v d rIdx rConst rAnc flag hic hia hif hca hcf haf)
        exact RealizesCatalyticSubroutine.ofCleanSim _ rScr rCat hsc h_if_all _ _ hcs
      have hpk_raw := phaseKickConstDyn_cat (Var := Var) v kInv flag rCat rMask rCatAnc
        hfc hfm hfp h_m_cat h_m_p h_cat_p
      have hpk_scr := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm) hsc
        (disjoint_concat_right hsc
          (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
          hfc)
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.castAdd (bCat - 1) a)), by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_left]⟩)
          (fun b ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.natAdd bCat b)), by
            rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) i)
        hpk_raw
      have hpk_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_if_all)
        (QRegister.singleton (Fin.natAdd w 0))
        (fun j ↦ by fin_cases j; exact (QRegister.concat_apply_right rIdx (QRegister.singleton flag) hif 0).symm)
        hpk_scr
      have hor_cat := RealizesCatalyticSubroutine.ofEq (mul_assoc _ _ _)
        (RealizesCatalyticSubroutine.seq hcmp_cat (RealizesCatalyticSubroutine.seq hpk_cat hcmp_cat))
      let rAncW : QRegister (w - 1) n :=
        { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
            fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
      have h_i_aw : rIdx.DisjointWires rAncW := by
        rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩
      have h_aw_cat : rAncW.DisjointWires rCat := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_a_cat.ne ⟨i.val, by omega⟩ j
      have h_aw_m : rAncW.DisjointWires rMask := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_a_m.ne ⟨i.val, by omega⟩ j
      have h_aw_p : rAncW.DisjointWires rCatAnc := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_a_p.ne ⟨i.val, by omega⟩ j
      have hmc_raw := mcAndApply_phaseKick_cat (Var := Var) v kInv rCat rMask rCatAnc
        h_m_cat h_m_p h_cat_p w rIdx rAncW flag h_i_aw h_ic_cat h_ic_m h_ic_p
        h_aw_cat h_aw_m h_aw_p hfc hfm hfp hw_pos
      have hmc_scr := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left _ h_aw_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
        hsc (disjoint_concat_right hsc h_i_s h_ic_cat)
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.natAdd w (Fin.castAdd (bCat + (bCat - 1)) ⟨a.val, by omega⟩), by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
              QRegister.concat_apply_left]; rfl⟩)
          (fun p ↦ Fin.addCases
            (fun m0 ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.castAdd (bCat - 1) m0)), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_left]⟩)
            (fun p0 ↦ ⟨Fin.natAdd w (Fin.natAdd w (Fin.natAdd bCat p0)), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right]⟩) p) i)
        hmc_raw
      have hmc_cat := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := h_if_all) rI_emb h_rI_map hmc_scr
      have hdiff :=
        RealizesCatalyticSubroutine.seq hH_cat
          (RealizesCatalyticSubroutine.seq hX_cat
            (RealizesCatalyticSubroutine.seq hmc_cat
              (RealizesCatalyticSubroutine.seq hX_cat hH_cat)))
      have hseq :=
        RealizesCatalyticSubroutine.seq hdiff
          (RealizesCatalyticSubroutine.seq hor_cat hH_cat)
      have hP_eq :
          ((DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile.qSeq
            ((DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile.qSeq
              ((mcAndApply v
                (fun q ↦ if h : (∀ j : Fin bCat, q ≠ rCat j) ∧ (∀ j : Fin bCat, q ≠ rMask j) ∧
                    (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
                  phaseKickConstDyn v kInv q rCat rMask rCatAnc
                    (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
                    (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
                    (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
                    h_m_cat h_m_p h_cat_p
                else .identity)
                w rIdx rAncW h_i_aw flag).compile.qSeq
                ((DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile.qSeq
                  (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile)))).qSeq
            (((cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile.qSeq
              ((phaseKickConstDyn v kInv flag rCat rMask rCatAnc hfc hfm hfp h_m_cat h_m_p h_cat_p).compile.qSeq
                (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile)).qSeq
              (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile) =
          (prepAAInvDynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
            hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
            h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).compile := by
        simp only [← DynamicCircuit.compile_seq]
        refine congrArg DynamicCircuit.compile ?_
        unfold prepAAInvDynExact; simp only [ite_eq_right hd1, ite_eq_right hfull, dite_eq_right hw0]
        rfl
      have h_u_step :
          RealizesCatalyticSubroutine rIF rScr rCat hsc h_if_all
            (rI_emb.embedUnitary (hadAll (QRegister.whole w)).eval *
              ((cmpLtConstUnitary w d * ((QRegister.singleton (Fin.natAdd w 0)).embedUnitary (phaseKick1Unitary bCat kInv) * cmpLtConstUnitary w d)) *
                (rI_emb.embedUnitary (hadAll (QRegister.whole w)).eval *
                  (rI_emb.embedUnitary (xAll (QRegister.whole w)).eval *
                    (rI_emb.embedUnitary (mcPhaseKickUnitary bCat kInv w) *
                      (rI_emb.embedUnitary (xAll (QRegister.whole w)).eval *
                        rI_emb.embedUnitary (hadAll (QRegister.whole w)).eval))))))
            (((DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile.qSeq
              ((DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile.qSeq
                ((mcAndApply v
                  (fun q ↦ if h : (∀ j : Fin bCat, q ≠ rCat j) ∧ (∀ j : Fin bCat, q ≠ rMask j) ∧
                      (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
                    phaseKickConstDyn v kInv q rCat rMask rCatAnc
                      (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
                      (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
                      (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
                      h_m_cat h_m_p h_cat_p
                  else .identity)
                  w rIdx rAncW h_i_aw flag).compile.qSeq
                  ((DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile.qSeq
                    (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile)))).qSeq
              (((cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile.qSeq
                ((phaseKickConstDyn v kInv flag rCat rMask rCatAnc hfc hfm hfp h_m_cat h_m_p h_cat_p).compile.qSeq
                  (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf).compile)).qSeq
                (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile)) := by
        have hd1 := RealizesCatalyticSubroutine.seq hX_cat hH_cat
        have hd2 := RealizesCatalyticSubroutine.seq hmc_cat hd1
        have hd3 := RealizesCatalyticSubroutine.seq hX_cat hd2
        have hdiff' := RealizesCatalyticSubroutine.seq hH_cat hd3
        have h4 := RealizesCatalyticSubroutine.seq hor_cat hH_cat
        refine RealizesCatalyticSubroutine.ofEq ?_ (RealizesCatalyticSubroutine.seq hdiff' h4)
        simp only [mul_assoc]
      simp only [dite_eq_right hw0]
      refine RealizesCatalyticSubroutine.ofEq ?_ h_u_step
      dsimp only [kInv, rI_emb]

private theorem aa_lift_zero (w : ℕ) (U : Unitary (2 ^ w)) :
    let rI : QRegister w (w + 1) := QRegister.block 0 w (by omega)
    (rI.embedUnitary U).1 *ᵥ ket (fun _ : Fin (w + 1) ↦ (0 : ZMod 2)) =
      ∑ i : Fin (2 ^ w), (U.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) i •
        ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0) := by
  intro rI
  change rI.embedMatrix U.1 *ᵥ ket (fun _ : Fin (w + 1) ↦ (0 : ZMod 2)) = _
  rw [embedMatrix_mulVec_ket]
  have hloc : localIdx rI (fun _ : Fin (w + 1) ↦ (0 : ZMod 2)) =
      (basisBits w).symm (fun _ ↦ 0) := by
    apply (basisBits w).injective
    simp only [localIdx, Equiv.apply_symm_apply]
  rw [hloc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hamp : U.1 i ((basisBits w).symm fun _ ↦ 0) =
      (U.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) i := by
    simp [Matrix.mulVec, dotProduct, ket, Pi.single_apply]
  rw [hamp]; congr 1; congr 1; funext q
  by_cases hq : q.val < w
  · rw [dite_eq_left hq]
    have hmem : q = rI ⟨q.val, hq⟩ := Fin.ext (Nat.zero_add q.val).symm
    calc writeReg (fun _ ↦ 0) rI (basisBits w i) q
        = writeReg (fun _ ↦ 0) rI (basisBits w i) (rI ⟨q.val, hq⟩) := congrArg _ hmem
      _ = basisBits w i ⟨q.val, hq⟩ := writeReg_apply_reg ..
  · rw [dite_eq_right hq]
    exact writeReg_apply_of_not_mem _ _ _ _ fun ⟨j, hj⟩ ↦ by
      have hv : j.val = q.val := by simpa [rI, QRegister.block] using congrArg Fin.val hj
      omega

private theorem aa_lift_vec (w : ℕ) (U : Unitary (2 ^ w)) (v : Fin (2 ^ w) → ℂ) :
    let rI : QRegister w (w + 1) := QRegister.block 0 w (by omega)
    (rI.embedUnitary U).1 *ᵥ (∑ i : Fin (2 ^ w), v i •
      ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0)) =
    ∑ i : Fin (2 ^ w), (U.1 *ᵥ v) i •
      ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0) := by
  intro rI
  rw [Matrix.mulVec_sum]
  have hterm : ∀ j : Fin (2 ^ w),
      (rI.embedUnitary U).1 *ᵥ
        ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w j ⟨q.val, h⟩ else 0) =
      ∑ i : Fin (2 ^ w), U.1 i j •
        ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0) := fun j ↦ by
    change rI.embedMatrix U.1 *ᵥ _ = _
    rw [embedMatrix_mulVec_ket]
    have hloc : localIdx rI (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w j ⟨q.val, h⟩ else 0) = j := by
      apply (basisBits w).injective
      funext a
      dsimp only [localIdx]
      rw [Equiv.apply_symm_apply]
      have hlt : (rI a).val < w := by simpa [rI, QRegister.block] using a.isLt
      rw [dite_eq_left hlt]; exact congrArg (basisBits w j) (Fin.ext (Nat.zero_add a.val))
    rw [hloc]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; congr 1; funext q
    by_cases hq : q.val < w
    · rw [dite_eq_left hq]
      have hmem : q = rI ⟨q.val, hq⟩ := Fin.ext (Nat.zero_add q.val).symm
      calc writeReg _ rI (basisBits w i) q
          = writeReg _ rI (basisBits w i) (rI ⟨q.val, hq⟩) := congrArg _ hmem
        _ = basisBits w i ⟨q.val, hq⟩ := writeReg_apply_reg ..
    · rw [dite_eq_right hq]
      rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨a, ha⟩ ↦ by
        have hv : a.val = q.val := by simpa [rI, QRegister.block] using congrArg Fin.val ha
        omega, dite_eq_right hq]
  simp_rw [Matrix.mulVec_smul, hterm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]

set_option maxHeartbeats 400000 in
/-- Exact action of `aaPrepExactOnFlagUnitary` on `|0^w, 0⟩`: matches `aaPrepExactUnitary`
and leaves `flag = 0`! -/
theorem aaPrepExactOnFlagUnitary_apply_zero (w bCat d kAA : ℕ) (hd_le : d ≤ 2 ^ w) :
    (aaPrepExactOnFlagUnitary w bCat d kAA).1 *ᵥ ket (fun _ : Fin (w + 1) ↦ (0 : ZMod 2)) =
      ∑ i : Fin (2 ^ w),
        ((aaPrepExactUnitary w bCat d kAA).1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) i •
          ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0) := by
  have hlift_zero := aa_lift_zero w
  have hlift_vec := aa_lift_vec w
  unfold aaPrepExactOnFlagUnitary aaPrepExactUnitary
  dsimp only
  by_cases hd1 : d ≤ 1
  · simp only [ite_eq_left hd1, Submonoid.coe_one, Matrix.one_mulVec]
    rw [Finset.sum_eq_single ((basisBits w).symm fun _ ↦ 0)]
    · simp only [ket, Pi.single_eq_same, one_smul]
      apply congrArg ket; funext q
      by_cases hq : q.val < w <;> simp [hq, Equiv.apply_symm_apply]
    · intro i _ hi
      have : ket (fun _ : Fin w ↦ (0 : ZMod 2)) i = 0 := by
        simp [ket, hi]
      rw [this, zero_smul]
    · simp
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · simp only [ite_eq_left hfull]; exact hlift_zero _
    · simp only [ite_eq_right hfull]
      have hd_lt : d < 2 ^ w := lt_of_le_of_ne hd_le hfull
      have hw0 : w ≠ 0 := by intro h0; subst h0; simp at hd_lt; omega
      unfold aaPrepUnitary; simp only [ite_eq_right hw0]
      let rF : QRegister 1 (w + 1) := QRegister.singleton (Fin.natAdd w 0)
      let Uc := cmpLtConstUnitary w d
      let Up := rF.embedUnitary (phaseKick1Unitary bCat kAA)
      have hor_vec : ∀ v : Fin (2 ^ w) → ℂ,
          Uc.1 *ᵥ (Up.1 *ᵥ (Uc.1 *ᵥ (∑ i : Fin (2 ^ w), v i •
            ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0)))) =
          ∑ i : Fin (2 ^ w), ((aaOracleUnitary w bCat d kAA).1 *ᵥ v) i •
            ket (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w i ⟨q.val, h⟩ else 0) := by
        intro v
        simp only [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec_smul]
        let γj : BitAssignment (w + 1) := fun q ↦ if h : q.val < w then basisBits w j ⟨q.val, h⟩ else 0
        have hUc_ket : ∀ β : BitAssignment (w + 1),
            Uc.1 *ᵥ ket β = ket (Function.update β (Fin.natAdd w 0)
              (β (Fin.natAdd w 0) + if bitsVal (fun i : Fin w ↦ β (Fin.castAdd 1 i)) < d then 1 else 0)) := fun β ↦ by
          let fn (γ : BitAssignment (w + 1)) : BitAssignment (w + 1) :=
            Function.update γ (Fin.natAdd w 0)
              (γ (Fin.natAdd w 0) + if bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) < d % 2 ^ w then 1 else 0)
          have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
            dsimp only [fn]
            have hne : ∀ i : Fin w, Fin.castAdd 1 i ≠ Fin.natAdd w 0 := fun i h ↦ by
              have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            simp_rw [Function.update_of_ne (hne _), Function.update_self, Function.update_idem,
              add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
          have hUc_eq : Uc = bitPermUnitary ⟨fn, fn, hinv, hinv⟩ := rfl
          rw [hUc_eq]
          have h1 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (w + 1)) ⟨fn, fn, hinv, hinv⟩ β
          rw [QRegister.whole_embedUnitary] at h1
          have hw : writeReg β (QRegister.whole (w + 1)) (fn fun j ↦ β (QRegister.whole (w + 1) j)) = fn β :=
            funext fun i ↦ writeReg_apply_reg β (QRegister.whole (w + 1)) _ i
          rw [h1]
          change ket (writeReg β (QRegister.whole (w + 1)) (fn fun j ↦ β (QRegister.whole (w + 1) j))) = _
          rw [hw]; dsimp only [fn]; rw [Nat.mod_eq_of_lt hd_lt]
        have hUp_ket : ∀ β : BitAssignment (w + 1),
            Up.1 *ᵥ ket β = (if β (Fin.natAdd w 0) = 1 then
              Complex.exp (2 * π * Complex.I * (kAA : ℂ) / (2 ^ bCat : ℂ)) else 1) • ket β := fun β ↦ by
          change rF.embedMatrix (phaseKick1Unitary bCat kAA).1 *ᵥ ket β = _
          rw [embedMatrix_mulVec_ket]
          change (∑ l : Fin 2, _ • ket _) = _
          rw [Fin.sum_univ_two]
          have hloc : localIdx rF β = if β (Fin.natAdd w 0) = 0 then 0 else 1 := by
            apply (basisBits 1).injective; funext q; fin_cases q
            have h1 := congrFun (Equiv.apply_symm_apply (basisBits 1) (fun i ↦ β (rF i))) 0
            change basisBits 1 (localIdx rF β) 0 = _
            rcases bit_cases (β (Fin.natAdd w 0)) with hb | hb <;>
              (apply ZMod.val_injective 2; simp [rF, hb]; rfl)
          have hw_self : ∀ l : Fin 2, basisBits 1 l 0 = β (Fin.natAdd w 0) →
              writeReg β rF (basisBits 1 l) = β := fun l hl ↦ funext fun q ↦ by
            by_cases hm : q = Fin.natAdd w 0
            · rw [hm]; exact (writeReg_apply_reg β rF _ 0).trans hl
            · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨a, ha⟩; fin_cases a; exact hm ha.symm)
          rw [hloc]
          rcases bit_cases (β (Fin.natAdd w 0)) with hb | hb
          · simp [hb, phaseKick1Unitary,
              hw_self 0 (by apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, hb]; rfl)]
          · simp [hb, phaseKick1Unitary, Matrix.diagonal_apply,
              hw_self 1 (by apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, hb]; rfl)]
            congr 1; ring
        have hbv : bitsVal (fun i : Fin w ↦ γj (Fin.castAdd 1 i)) = j.val := by
          have hfn : (fun i : Fin w ↦ γj (Fin.castAdd 1 i)) = basisBits w j :=
            funext fun i ↦ by dsimp only [γj]; simp [Fin.val_castAdd, i.isLt]
          rw [hfn, bitsVal_basisBits]
        have hf0 : γj (Fin.natAdd w 0) = 0 := by dsimp only [γj]; rw [dite_eq_right (by simp [Fin.val_natAdd])]
        have hne : ∀ i : Fin w, Fin.castAdd 1 i ≠ Fin.natAdd w 0 := fun i h ↦ by
          have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        have hsame : (fun i : Fin w ↦ Function.update γj (Fin.natAdd w 0)
            (γj (Fin.natAdd w 0) + if bitsVal (fun i : Fin w ↦ γj (Fin.castAdd 1 i)) < d then 1 else 0)
            (Fin.castAdd 1 i)) = fun i : Fin w ↦ γj (Fin.castAdd 1 i) :=
          funext fun i ↦ Function.update_of_ne (hne i) _ _
        simp only [hUc_ket, hUp_ket, Matrix.mulVec_smul, hsame, Function.update_self, Function.update_idem,
          add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self, hbv, hf0, zero_add]
        have hdiag : ((aaOracleUnitary w bCat d kAA).1 *ᵥ v) j =
            (if j.val < d then Complex.exp (2 * π * Complex.I * (kAA : ℂ) / (2 ^ bCat : ℂ)) else 1) * v j := by
          simp [Matrix.mulVec, dotProduct, aaOracleUnitary, Matrix.diagonal_apply]
        rw [hdiag, smul_smul]
        congr 1
        · by_cases hj : j.val < d
          · simp [hj, mul_comm]
          · simp [hj]
        · have hbv' : (bitsVal fun i : Fin w ↦ if h : (Fin.castAdd 1 i).val < w then basisBits w j ⟨(Fin.castAdd 1 i).val, h⟩ else 0) = j.val := by
            have hfn : (fun i : Fin w ↦ if h : (Fin.castAdd 1 i).val < w then basisBits w j ⟨(Fin.castAdd 1 i).val, h⟩ else 0) = basisBits w j :=
              funext fun i ↦ by simp [Fin.val_castAdd, i.isLt]
            rw [hfn, bitsVal_basisBits]
          have hf0' : (if h : (Fin.natAdd w (0 : Fin 1)).val < w then basisBits w j ⟨(Fin.natAdd w (0 : Fin 1)).val, h⟩ else 0) = 0 :=
            dif_neg (by simp [Fin.val_natAdd])
          have hinner : (bitsVal fun i : Fin w ↦
              Function.update (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w j ⟨q.val, h⟩ else 0)
                (Fin.natAdd w (0 : Fin 1))
                ((if h : (Fin.natAdd w (0 : Fin 1)).val < w then basisBits w j ⟨(Fin.natAdd w (0 : Fin 1)).val, h⟩ else 0) +
                  if j.val < d then 1 else 0) (Fin.castAdd 1 i)) = j.val := by
            have hfn : (fun i : Fin w ↦
                Function.update (fun q : Fin (w + 1) ↦ if h : q.val < w then basisBits w j ⟨q.val, h⟩ else 0)
                  (Fin.natAdd w (0 : Fin 1))
                  ((if h : (Fin.natAdd w (0 : Fin 1)).val < w then basisBits w j ⟨(Fin.natAdd w (0 : Fin 1)).val, h⟩ else 0) +
                    if j.val < d then 1 else 0) (Fin.castAdd 1 i)) = basisBits w j := funext fun i ↦ by
              rw [Function.update_of_ne (hne i)]; simp [Fin.val_castAdd, i.isLt]
            rw [hfn, bitsVal_basisBits]
          rw [hbv', hinner, hf0', zero_add]
          apply congrArg ket; funext q
          by_cases hq : q = Fin.natAdd w (0 : Fin 1)
          · subst hq; rw [Function.update_self, hf0']
            by_cases hj : j.val < d
            · simp [hj, show (1 : ZMod 2) + 1 = 0 by decide]
            · simp [hj]
          · rw [Function.update_of_ne hq]
      simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rw [hlift_zero, hor_vec, hlift_vec, hlift_vec, hlift_vec, hlift_vec, hlift_vec]

/-! ## Section 2: `thcPrepareUnitary`, `thcPrepareDyn`, & `thcPrepareInvDyn` -/

/-- Index layout of all `thcBlockAncillasDef N M aleph` ancillas inside `rBlock`:
`[isGoodBar(1), rIdx(nF), rCoin(aleph), rKeep(aleph), rAlt(nF), rS0(1), rS1(1), rSwapFlag(1),
  rSign(1), rIs2(1), rMu(bS), rNu(bS), rRem(nS), rSigma(1), rTau(1), rSw(1)]`. -/
def thcOffGood : ℕ := 0
def thcOffIdx : ℕ := 1
def thcOffCoin (N M : ℕ) : ℕ := 1 + thcNFlat N M
def thcOffKeep (N M aleph : ℕ) : ℕ := 1 + thcNFlat N M + aleph
def thcOffAlt (N M aleph : ℕ) : ℕ := 1 + thcNFlat N M + aleph + aleph
def thcOffS0 (N M aleph : ℕ) : ℕ := 1 + thcNFlat N M + aleph + aleph + thcNFlat N M
def thcOffS1 (N M aleph : ℕ) : ℕ := thcOffS0 N M aleph + 1
def thcOffSwap (N M aleph : ℕ) : ℕ := thcOffS0 N M aleph + 2
def thcOffSign (N M aleph : ℕ) : ℕ := thcOffS0 N M aleph + 3
def thcOffIs2 (N M aleph : ℕ) : ℕ := thcOffS0 N M aleph + 4
def thcOffMu (N M aleph : ℕ) : ℕ := thcOffS0 N M aleph + 5
def thcOffNu (N M aleph : ℕ) : ℕ := thcOffMu N M aleph + thcBSel N M
def thcOffRem (N M aleph : ℕ) : ℕ := thcOffNu N M aleph + thcBSel N M
def thcOffSig (N M aleph : ℕ) : ℕ := thcOffRem N M aleph + thcNS M
def thcOffTau (N M aleph : ℕ) : ℕ := thcOffSig N M aleph + 1
def thcOffSw (N M aleph : ℕ) : ℕ := thcOffSig N M aleph + 2

/-- Sub-register embedding of `rIdx (nF) ⊕ {isGoodBar} (1)` into `rBlock`. -/
def thcEmbAA (N M aleph : ℕ) :
    QRegister (thcNFlat N M + 1) (thcBlockAncillasDef N M aleph) :=
  let m := thcBlockAncillasDef N M aleph
  let rI : QRegister (thcNFlat N M) m :=
    sliceReg (QRegister.whole m) thcOffIdx (thcNFlat N M) (by
      unfold m thcOffIdx thcBlockAncillasDef thcWQ; omega)
  let rG : QRegister 1 m :=
    QRegister.singleton ⟨0, by unfold m thcBlockAncillasDef thcWQ; omega⟩
  rI.concat rG (by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val heq
    simp only [rI, rG, sliceReg_apply_top, QRegister.whole_apply, QRegister.singleton_apply,
      thcOffIdx] at hv; omega)

/-- Sub-register embedding of `flatAliasWidth rF ruF bPh aleph` into `rBlock`. -/
def thcEmbAlias (N M aleph : ℕ) :
    QRegister (flatAliasWidth (thcRFlat N M) (thcRuFlat N M aleph)
      (thcNFlat N M - thcRFlat N M - thcRuFlat N M aleph) aleph)
      (thcBlockAncillasDef N M aleph) :=
  let nF := thcNFlat N M
  let rF := thcRFlat N M
  let ruF := thcRuFlat N M aleph
  let bPh := nF - rF - ruF
  have hnF_eq : rF + (ruF + bPh) = nF := by
    have h1 : rF ≤ nF := Nat.min_le_left _ _
    have h2 : ruF ≤ nF - rF := by
      unfold ruF thcRuFlat; dsimp only; split_ifs <;> omega
    omega
  regCast (sliceReg (QRegister.whole (thcBlockAncillasDef N M aleph)) 0
      (1 + nF + aleph + aleph + nF + 4) (by
        unfold thcBlockAncillasDef thcWQ; omega))
    (by unfold flatAliasWidth; omega)

/-- Sub-register embedding of `triTargetWidth nF bS nS` into `rBlock`. -/
def thcEmbTri (N M aleph : ℕ) :
    QRegister (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M))
      (thcBlockAncillasDef N M aleph) :=
  let nF := thcNFlat N M
  let bS := thcBSel N M
  let nS := thcNS M
  let m := thcBlockAncillasDef N M aleph
  let rIdx : QRegister nF m := sliceReg (QRegister.whole m) thcOffIdx nF (by
    unfold m thcOffIdx thcBlockAncillasDef thcWQ; omega)
  let rTail : QRegister (1 + bS + bS + nS + 3) m :=
    sliceReg (QRegister.whole m) (thcOffIs2 N M aleph) (1 + bS + bS + nS + 3) (by
      unfold m thcOffIs2 thcOffS0 thcBlockAncillasDef thcWQ; omega)
  regCast (rIdx.concat rTail (by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val heq
    simp only [rIdx, rTail, sliceReg_apply_top, QRegister.whole_apply, thcOffIdx,
      thcOffIs2, thcOffS0] at hv
    have hi := i.isLt; omega))
    (by unfold triTargetWidth; omega)

/-- Sub-register embedding of `rBody (2*N + 2*bS + 3) ⊕ {isGoodBar, rSign, rIs2}` into `rActive`. -/
def thcEmbSel (N M aleph : ℕ) :
    QRegister ((2 * N + (thcBSel N M + thcBSel N M) + 2 + 1) + 3)
      (2 * N + thcBlockAncillasDef N M aleph) :=
  let m := 2 * N + thcBlockAncillasDef N M aleph
  let bS := thcBSel N M
  let fn (i : Fin ((2 * N + (bS + bS) + 2 + 1) + 3)) : Wire m :=
    if h1 : i.val < 2 * N then ⟨i.val, by unfold m; omega⟩
    else if h2 : i.val < 2 * N + bS then
      ⟨2 * N + thcOffMu N M aleph + (i.val - 2 * N), by
        unfold m thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
    else if h3 : i.val < 2 * N + (bS + bS) then
      ⟨2 * N + thcOffNu N M aleph + (i.val - (2 * N + bS)), by
        unfold m thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
    else if i.val = 2 * N + (bS + bS) then
      ⟨2 * N + thcOffSig N M aleph, by
        unfold m thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
    else if i.val = 2 * N + (bS + bS) + 1 then
      ⟨2 * N + thcOffTau N M aleph, by
        unfold m thcOffTau thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
    else if i.val = 2 * N + (bS + bS) + 2 then
      ⟨2 * N + thcOffSw N M aleph, by
        unfold m thcOffSw thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
    else if i.val = 2 * N + (bS + bS) + 3 then
      ⟨2 * N + thcOffGood, by unfold m thcOffGood thcBlockAncillasDef thcWQ; omega⟩
    else if i.val = 2 * N + (bS + bS) + 4 then
      ⟨2 * N + thcOffSign N M aleph, by
        unfold m thcOffSign thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
    else
      ⟨2 * N + thcOffIs2 N M aleph, by
        unfold m thcOffIs2 thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  { wires := ⟨fn, fun a b hab ↦ by
      have hv := congrArg Fin.val hab
      have ha := a.isLt; have hb := b.isLt
      -- Map each input index to its unique active offset (strictly monotone on every block!)
      have hblk : ∀ x : Fin ((2 * N + (bS + bS) + 2 + 1) + 3),
          (x.val < 2 * N ∧ (fn x).val = x.val) ∨
          (2 * N ≤ x.val ∧ x.val < 2 * N + bS ∧ (fn x).val = 2 * N + thcOffMu N M aleph + (x.val - 2 * N)) ∨
          (2 * N + bS ≤ x.val ∧ x.val < 2 * N + (bS + bS) ∧ (fn x).val = 2 * N + thcOffNu N M aleph + (x.val - (2 * N + bS))) ∨
          (x.val = 2 * N + (bS + bS) ∧ (fn x).val = 2 * N + thcOffSig N M aleph) ∨
          (x.val = 2 * N + (bS + bS) + 1 ∧ (fn x).val = 2 * N + thcOffTau N M aleph) ∨
          (x.val = 2 * N + (bS + bS) + 2 ∧ (fn x).val = 2 * N + thcOffSw N M aleph) ∨
          (x.val = 2 * N + (bS + bS) + 3 ∧ (fn x).val = 2 * N + thcOffGood) ∨
          (x.val = 2 * N + (bS + bS) + 4 ∧ (fn x).val = 2 * N + thcOffSign N M aleph) ∨
          (x.val = 2 * N + (bS + bS) + 5 ∧ (fn x).val = 2 * N + thcOffIs2 N M aleph) := by
        intro x; have hx := x.isLt; dsimp only [fn]
        split_ifs
        · exact Or.inl ⟨by assumption, rfl⟩
        · exact Or.inr (Or.inl ⟨by omega, by assumption, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by assumption, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))))))
      have hpa := hblk a; have hpb := hblk b
      simp only [thcOffGood, thcOffSign, thcOffIs2, thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffS0] at hpa hpb
      apply Fin.ext
      rcases hpa with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
        rcases hpb with ⟨g1, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, f1⟩ | ⟨g1, f1⟩ | ⟨g1, f1⟩ | ⟨g1, f1⟩ | ⟨g1, f1⟩ | ⟨g1, f1⟩ <;>
        omega⟩ }

/-- Exact unitary of `thcPrepareDyn` on `rBlock (thcBlockAncillasDef N M aleph)`
(valid whenever `2 ≤ thcNumTerms N M`). -/
noncomputable def thcPrepareUnitary (N M aleph beth : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ thcBlockAncillasDef N M aleph) :=
  let nF := thcNFlat N M
  let d := thcNumTerms N M
  let bC := thcBCat beth
  let rF := thcRFlat N M
  let ruF := thcRuFlat N M aleph
  let bPh := nF - rF - ruF
  let p := (d : ℝ) / (2 ^ nF : ℝ)
  let kAA := quantizeAngle bC (aaExactAngle p)
  let eAA := thcEmbAA N M aleph
  let eAl := thcEmbAlias N M aleph
  let eTr := thcEmbTri N M aleph
  let eG : QRegister 1 (thcBlockAncillasDef N M aleph) :=
    QRegister.singleton ⟨0, by unfold thcBlockAncillasDef thcWQ; omega⟩
  let uAA := eAA.embedUnitary (aaPrepExactOnFlagUnitary nF bC d kAA)
  let uMark := if d < 2 ^ nF then eAA.embedUnitary (cmpLtConstUnitary nF d)
               else eG.embedUnitary (Circuit.X (0 : Wire 1)).eval
  let uAlias := eAl.embedUnitary (flatAliasUnitary rF ruF bPh aleph d tbl)
  let uTri := eTr.embedUnitary (triSymmUnitary N M)
  let uFlip := eG.embedUnitary (Circuit.X (0 : Wire 1)).eval
  uFlip * (uTri * (uAlias * (uMark * uAA)))

theorem star_thcPrepareUnitary (N M aleph beth : ℕ) (tbl : ℕ → ℕ) :
    star (thcPrepareUnitary N M aleph beth tbl) =
      let nF := thcNFlat N M
      let d := thcNumTerms N M
      let bC := thcBCat beth
      let rF := thcRFlat N M
      let ruF := thcRuFlat N M aleph
      let bPh := nF - rF - ruF
      let p := (d : ℝ) / (2 ^ nF : ℝ)
      let kAA := quantizeAngle bC (aaExactAngle p)
      let eAA := thcEmbAA N M aleph
      let eAl := thcEmbAlias N M aleph
      let eTr := thcEmbTri N M aleph
      let eG : QRegister 1 (thcBlockAncillasDef N M aleph) :=
        QRegister.singleton ⟨0, by unfold thcBlockAncillasDef thcWQ; omega⟩
      let uAA_i := eAA.embedUnitary (star (aaPrepExactOnFlagUnitary nF bC d kAA))
      let uMark := if d < 2 ^ nF then eAA.embedUnitary (cmpLtConstUnitary nF d)
                   else eG.embedUnitary (Circuit.X (0 : Wire 1)).eval
      let uAlias_i := eAl.embedUnitary (star (flatAliasUnitary rF ruF bPh aleph d tbl))
      let uTri_i := eTr.embedUnitary (star (triSymmUnitary N M))
      let uFlip := eG.embedUnitary (Circuit.X (0 : Wire 1)).eval
      uAA_i * (uMark * (uAlias_i * (uTri_i * uFlip))) := by
  have hX_s : star (Circuit.X (0 : Wire 1)).eval = (Circuit.X (0 : Wire 1)).eval := by
    apply Subtype.ext
    change (Circuit.X (0 : Wire 1)).eval.1ᴴ = (Circuit.X (0 : Wire 1)).eval.1
    rw [Circuit.X, Circuit.eval_gate, QRegister.embedUnitary_val,
      ← QRegister.embedMatrix_conjTranspose]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [PrimitiveGate.eval, Qubit.X]
  unfold thcPrepareUnitary; dsimp only
  split_ifs <;> simp only [star_mul, embedUnitary_star_top, hX_s, star_cmpLtConstUnitary_top, mul_assoc]

theorem thcRFlat_add_ru_add_bPh (N M aleph : ℕ) :
    thcRFlat N M + (thcRuFlat N M aleph + (thcNFlat N M - thcRFlat N M - thcRuFlat N M aleph)) =
      thcNFlat N M := by
  have h1 : thcRFlat N M ≤ thcNFlat N M := Nat.min_le_left _ _
  have h2 : thcRuFlat N M aleph ≤ thcNFlat N M - thcRFlat N M := by
    unfold thcRuFlat; dsimp only; split_ifs <;> omega
  omega

theorem flatQroamTCost_eq_thcQROAMTCost (N M aleph : ℕ) :
    flatQroamTCost (thcRFlat N M) (thcRuFlat N M aleph) (thcWQ N M aleph) (thcNumTerms N M) =
      thcQROAMTCost N M aleph := by
  unfold flatQroamTCost thcQROAMTCost
  dsimp only
  have hfit : 1 ≤ thcRuFlat N M aleph →
      2 ^ thcRuFlat N M aleph ≤ 2 ^ thcRFlat N M * thcWQ N M aleph := by
    intro h1; unfold thcRuFlat at h1 ⊢; dsimp only at h1 ⊢
    split_ifs at h1 ⊢ <;> first | exact ‹_ ∧ _›.2 | omega
  by_cases h1 : 1 ≤ thcRuFlat N M aleph
  · rw [ite_eq_left ⟨h1, hfit h1⟩, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]

theorem thcBSel_pos_of_numTerms_ge_two {N M : ℕ} (hd2 : 2 ≤ thcNumTerms N M) :
    0 < thcBSel N M := by
  unfold thcBSel thcKSel
  apply Nat.clog_pos (by decide)
  by_contra hlt; push Not at hlt
  have : N + M ≤ 1 := by omega
  unfold thcNumTerms at hd2
  by_cases hM : M = 0
  · subst hM; simp at hd2; omega
  · have hM1 : M = 1 := by omega
    have hN0 : N = 0 := by omega
    subst hM1; subst hN0; simp at hd2

/-- Complete `PREPARE` (or `PREPARE†` when `inv = true`) dynamic circuit on `rBlock` with clean
scratch `rScratch` (`thcScratchAncillasDef`) and catalyst `rCat` (`thcBCat beth`). -/
noncomputable def thcPrepareCore {Var : Type} {n : ℕ} (v : Var)
    (N M aleph beth : ℕ) (inv : Bool) (hd2 : 2 ≤ thcNumTerms N M)
    (rBlock : QRegister (thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchAncillasDef N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (h_b_s : rBlock.DisjointWires rScratch)
    (h_b_c : rBlock.DisjointWires rCat)
    (h_s_c : rScratch.DisjointWires rCat)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n :=
  let nF := thcNFlat N M
  let d := thcNumTerms N M
  let bC := thcBCat beth
  let bS := thcBSel N M
  let nS := thcNS M
  let rF := thcRFlat N M
  let ruF := thcRuFlat N M aleph
  let bPh := nF - rF - ruF
  have hnF_eq : rF + (ruF + bPh) = nF := thcRFlat_add_ru_add_bPh N M aleph
  have hbS : 0 < bS := thcBSel_pos_of_numTerms_ge_two hd2
  let p := (d : ℝ) / (2 ^ nF : ℝ)
  let kAA := quantizeAngle bC (aaExactAngle p)
  -- Block register slices
  let isGoodBar : Wire n := rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩
  let rIdx : QRegister nF n := sliceReg rBlock thcOffIdx nF (by
    unfold thcOffIdx thcBlockAncillasDef thcWQ; omega)
  let rIdxF : QRegister (rF + (ruF + bPh)) n := regCast rIdx hnF_eq.symm
  let rCoin : QRegister aleph n := sliceReg rBlock (thcOffCoin N M) aleph (by
    unfold thcOffCoin thcBlockAncillasDef thcWQ; omega)
  let rKeep : QRegister aleph n := sliceReg rBlock (thcOffKeep N M aleph) aleph (by
    unfold thcOffKeep thcBlockAncillasDef thcWQ; omega)
  let rAlt : QRegister (rF + (ruF + bPh)) n :=
    regCast (sliceReg rBlock (thcOffAlt N M aleph) nF (by
      unfold thcOffAlt thcBlockAncillasDef thcWQ; omega)) hnF_eq.symm
  let rS0 : Wire n := rBlock ⟨thcOffS0 N M aleph, by unfold thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rS1 : Wire n := rBlock ⟨thcOffS1 N M aleph, by unfold thcOffS1 thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rSwapFlag : Wire n := rBlock ⟨thcOffSwap N M aleph, by unfold thcOffSwap thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rSign : Wire n := rBlock ⟨thcOffSign N M aleph, by unfold thcOffSign thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  -- Scratch slices for AA
  have hbC : 1 ≤ bC := by unfold bC thcBCat; omega
  have hqAA : 2 * nF + 2 * bC - 1 ≤ thcScratchAncillasDef N M aleph beth := by
    unfold thcScratchAncillasDef; dsimp only
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  let rConstAA : QRegister nF n := sliceReg rScratch 0 nF (by omega)
  let rAncAA : QRegister nF n := sliceReg rScratch nF nF (by omega)
  let rMaskAA : QRegister bC n := sliceReg rScratch (2 * nF) bC (by omega)
  let rCatAncAA : QRegister (bC - 1) n := sliceReg rScratch (2 * nF + bC) (bC - 1) (by omega)
  -- Scratch slices for flatAlias
  have hqQroam : 2 ^ rF * thcWQ N M aleph + (nF - rF) ≤ thcScratchAncillasDef N M aleph beth := by
    unfold thcScratchAncillasDef; dsimp only
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  let rBank : QRegister (2 ^ rF * (aleph + (rF + (ruF + bPh)) + 1 + 1)) n :=
    regCast (sliceReg rScratch 0 (2 ^ rF * thcWQ N M aleph) (by omega))
      (by
        have hwq : thcWQ N M aleph = aleph + (rF + (ruF + bPh)) + 1 + 1 := by
          unfold thcWQ; rw [hnF_eq]; omega
        rw [hwq])
  let rAncHi : QRegister (ruF + bPh) n :=
    regCast (sliceReg rScratch (2 ^ rF * thcWQ N M aleph) (nF - rF) (by omega))
      (by have h1 : rF ≤ nF := Nat.min_le_left _ _; omega)
  -- Scratch slice for triSymm
  have hqTri : triScratchWidth nF bS nS ≤ thcScratchAncillasDef N M aleph beth := by
    unfold triScratchWidth thcScratchAncillasDef; dsimp only; omega
  let rTriScr : QRegister (triScratchWidth nF bS nS) n := sliceReg rScratch 0 _ (by omega)
  let rTriTgt : QRegister (triTargetWidth nF bS nS) n := compReg rBlock (thcEmbTri N M aleph)
  -- Disjointness helpers
  have hbw : ∀ i j : Fin (thcBlockAncillasDef N M aleph), i.val ≠ j.val → rBlock i ≠ rBlock j :=
    fun i j hij heq ↦ hij (congrArg Fin.val (rBlock.wires.injective heq))
  have hsw : ∀ i j : Fin (thcScratchAncillasDef N M aleph beth), i.val ≠ j.val → rScratch i ≠ rScratch j :=
    fun i j hij heq ↦ hij (congrArg Fin.val (rScratch.wires.injective heq))
  have h_bs_s : ∀ i j, rBlock i ≠ rScratch j := fun i j ↦ h_b_s.ne i j
  have h_bc_s : ∀ i j, rBlock i ≠ rCat j := fun i j ↦ h_b_c.ne i j
  have h_sc_s : ∀ i j, rScratch i ≠ rCat j := fun i j ↦ h_s_c.ne i j
  have h_sl_sl_b : ∀ o₁ l₁ o₂ l₂ h₁ h₂, (o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) →
      (sliceReg rBlock o₁ l₁ h₁).DisjointWires (sliceReg rBlock o₂ l₂ h₂) :=
    fun o₁ l₁ o₂ l₂ h₁ h₂ hd ↦ disjoint_slice_reg rBlock o₁ l₁ o₂ l₂ h₁ h₂ hd
  have h_sl_sl_s : ∀ o₁ l₁ o₂ l₂ h₁ h₂, (o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) →
      (sliceReg rScratch o₁ l₁ h₁).DisjointWires (sliceReg rScratch o₂ l₂ h₂) :=
    fun o₁ l₁ o₂ l₂ h₁ h₂ hd ↦ disjoint_slice_reg rScratch o₁ l₁ o₂ l₂ h₁ h₂ hd
  have h_sl_b_s : ∀ o₁ l₁ o₂ l₂ h₁ h₂,
      (sliceReg rBlock o₁ l₁ h₁).DisjointWires (sliceReg rScratch o₂ l₂ h₂) := by
    intro o₁ l₁ o₂ l₂ h₁ h₂; rw [QRegister.disjoint_iff]; intro i j; exact h_bs_s _ _
  have h_sl_b_c : ∀ o₁ l₁ h₁, (sliceReg rBlock o₁ l₁ h₁).DisjointWires rCat := by
    intro o₁ l₁ h₁; rw [QRegister.disjoint_iff]; intro i j; exact h_bc_s _ _
  have h_sl_s_c : ∀ o₁ l₁ h₁, (sliceReg rScratch o₁ l₁ h₁).DisjointWires rCat := by
    intro o₁ l₁ h₁; rw [QRegister.disjoint_iff]; intro i j; exact h_sc_s _ _
  have h_reg_b_c : ∀ {a} (r : QRegister a n), (∀ i, ∃ j, r i = rBlock j) → r.DisjointWires rCat := by
    intro a r hr; rw [QRegister.disjoint_iff]; intro i j; rcases hr i with ⟨k, hk⟩; rw [hk]; exact h_bc_s k j
  have h_reg_s_c : ∀ {a} (r : QRegister a n), (∀ i, ∃ j, r i = rScratch j) → r.DisjointWires rCat := by
    intro a r hr; rw [QRegister.disjoint_iff]; intro i j; rcases hr i with ⟨k, hk⟩; rw [hk]; exact h_sc_s k j
  have h_if : rIdx.DisjointWires (QRegister.singleton isGoodBar) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffGood]
  have h_cf : rConstAA.DisjointWires (QRegister.singleton isGoodBar) := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_bs_s _ _).symm
  have h_af : rAncAA.DisjointWires (QRegister.singleton isGoodBar) := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_bs_s _ _).symm
  have h_fc : (QRegister.singleton isGoodBar).DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_bc_s _ _
  have h_fm : (QRegister.singleton isGoodBar).DisjointWires rMaskAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_bs_s _ _
  have h_fp : (QRegister.singleton isGoodBar).DisjointWires rCatAncAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_bs_s _ _
  have h_aa_step :=
    if inv then
      prepAAInvDynExact (Var := Var) v d kAA rIdx rConstAA rAncAA rCat rMaskAA rCatAncAA isGoodBar
        (h_sl_b_s _ _ _ _ _ _) (h_sl_b_s _ _ _ _ _ _) h_if
        (h_sl_sl_s 0 nF nF nF _ _ (Or.inl (by omega))) h_cf h_af h_fc h_fm h_fp
        (h_sl_b_c _ _ _) (h_sl_b_s _ _ _ _ _ _) (h_sl_b_s _ _ _ _ _ _)
        (h_sl_s_c _ _ _)
        (h_sl_sl_s nF nF (2 * nF) bC _ _ (Or.inl (by omega)))
        (h_sl_sl_s nF nF (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega)))
        (h_sl_s_c _ _ _)
        (h_sl_sl_s (2 * nF) bC (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega)))
        (h_sl_s_c _ _ _).symm
    else
      prepAADynExact (Var := Var) v d kAA rIdx rConstAA rAncAA rCat rMaskAA rCatAncAA isGoodBar
        (h_sl_b_s _ _ _ _ _ _) (h_sl_b_s _ _ _ _ _ _) h_if
        (h_sl_sl_s 0 nF nF nF _ _ (Or.inl (by omega))) h_cf h_af h_fc h_fm h_fp
        (h_sl_b_c _ _ _) (h_sl_b_s _ _ _ _ _ _) (h_sl_b_s _ _ _ _ _ _)
        (h_sl_s_c _ _ _)
        (h_sl_sl_s nF nF (2 * nF) bC _ _ (Or.inl (by omega)))
        (h_sl_sl_s nF nF (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega)))
        (h_sl_s_c _ _ _)
        (h_sl_sl_s (2 * nF) bC (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega)))
        (h_sl_s_c _ _ _).symm
  have h_mark_step : DynamicCircuit Var n :=
    if d < 2 ^ nF then
      cmpLtConstDyn (Var := Var) v d rIdx rConstAA rAncAA isGoodBar
        (h_sl_b_s _ _ _ _ _ _) (h_sl_b_s _ _ _ _ _ _) h_if
        (h_sl_sl_s 0 nF nF nF _ _ (Or.inl (by omega))) h_cf h_af
    else .circuit (Circuit.X isGoodBar)
  have h_g_i : (QRegister.singleton isGoodBar).DisjointWires rIdxF := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffIdx]; omega
  have h_g_c : (QRegister.singleton isGoodBar).DisjointWires rCoin := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffCoin]; omega
  have h_g_k : (QRegister.singleton isGoodBar).DisjointWires rKeep := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffKeep]; omega
  have h_g_a : (QRegister.singleton isGoodBar).DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffAlt]; omega
  have h_i_c : rIdxF.DisjointWires rCoin := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffCoin]; have := i.isLt; omega
  have h_i_k : rIdxF.DisjointWires rKeep := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffKeep]; have := i.isLt; omega
  have h_i_a : rIdxF.DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffAlt]; have := i.isLt; omega
  have h_i_s0 : rIdxF.DisjointWires (QRegister.singleton rS0) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffS0]; have := i.isLt; omega
  have h_i_s1 : rIdxF.DisjointWires (QRegister.singleton rS1) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffS1, thcOffS0]; have := i.isLt; omega
  have h_c_k : rCoin.DisjointWires rKeep := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffCoin, thcOffKeep]; have := i.isLt; omega
  have h_c_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffCoin, thcOffSwap, thcOffS0]; have := i.isLt; omega
  have h_k_a : rKeep.DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffAlt]; have := i.isLt; omega
  have h_k_s0 : rKeep.DisjointWires (QRegister.singleton rS0) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffS0]; have := i.isLt; omega
  have h_k_s1 : rKeep.DisjointWires (QRegister.singleton rS1) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffS1, thcOffS0]; have := i.isLt; omega
  have h_k_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffSwap, thcOffS0]; have := i.isLt; omega
  have h_a_s0 : rAlt.DisjointWires (QRegister.singleton rS0) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffAlt, thcOffS0]; have := i.isLt; omega
  have h_a_s1 : rAlt.DisjointWires (QRegister.singleton rS1) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffAlt, thcOffS1, thcOffS0]; have := i.isLt; omega
  have h_a_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffAlt, thcOffSwap, thcOffS0]; have := j.isLt; omega
  have h_i_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdxF := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffSwap, thcOffS0]; have := j.isLt; omega
  have h_b_ah : rBank.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; apply hsw; intro heq
    have hi := i.isLt
    simp only [rBank, rAncHi, regCast_apply, sliceReg_apply_top] at heq
    have hwq : thcWQ N M aleph = aleph + (rF + (ruF + bPh)) + 1 + 1 := by
      unfold thcWQ; rw [hnF_eq]; omega
    rw [hwq] at heq; omega
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ 2 ^ (rF + (ruF + bPh)) := by rw [hnF_eq]; exact Nat.le_pow_clog (by decide) d
  have hBank_sub : ∀ i, ∃ j, rBank i = rScratch j := fun i ↦
    ⟨⟨i.val, by
      have hi := i.isLt
      have hwq : thcWQ N M aleph = aleph + (rF + (ruF + bPh)) + 1 + 1 := by
        unfold thcWQ; rw [hnF_eq]; omega
      rw [hwq] at hqQroam; omega⟩, by simp [rBank, regCast_apply, sliceReg_apply_top]⟩
  have hAncHi_sub : ∀ i, ∃ j, rAncHi i = rScratch j := fun i ↦
    ⟨⟨2 ^ rF * thcWQ N M aleph + i.val, by have hi := i.isLt; omega⟩,
      by simp [rAncHi, regCast_apply, sliceReg_apply_top]⟩
  have hd_bl_sc : ∀ {a b : ℕ} (r1 : QRegister a n) (r2 : QRegister b n),
      (∀ i, ∃ j, r1 i = rBlock j) → (∀ i, ∃ j, r2 i = rScratch j) → r1.DisjointWires r2 := by
    intro a b r1 r2 h1 h2; rw [QRegister.disjoint_iff]; intro i j
    rcases h1 i with ⟨i', hi'⟩; rcases h2 j with ⟨j', hj'⟩; rw [hi', hj']; exact h_bs_s i' j'
  have h_g_sub : ∀ i, ∃ j, QRegister.singleton isGoodBar i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_i_sub : ∀ i, ∃ j, rIdxF i = rBlock j := fun i ↦ ⟨⟨thcOffIdx + i.val, by unfold thcOffIdx thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩, rfl⟩
  have h_c_sub : ∀ i, ∃ j, rCoin i = rBlock j := fun i ↦ ⟨⟨thcOffCoin N M + i.val, by unfold thcOffCoin thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩, rfl⟩
  have h_k_sub : ∀ i, ∃ j, rKeep i = rBlock j := fun i ↦ ⟨⟨thcOffKeep N M aleph + i.val, by unfold thcOffKeep thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩, rfl⟩
  have h_a_sub : ∀ i, ∃ j, rAlt i = rBlock j := fun i ↦ ⟨⟨thcOffAlt N M aleph + i.val, by unfold thcOffAlt thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩, rfl⟩
  have h_s0_sub : ∀ i, ∃ j, QRegister.singleton rS0 i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_s1_sub : ∀ i, ∃ j, QRegister.singleton rS1 i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_sw_sub : ∀ i, ∃ j, QRegister.singleton rSwapFlag i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_alias_step : DynamicCircuit Var n :=
    if inv then
      flatAliasInvDyn (Var := Var) v isGoodBar rS0 rS1 rSwapFlag rSign rIdxF rAlt rCoin rKeep
        rBank rAncHi d hd_pos hd_le
        h_g_i h_g_c h_g_k h_g_a
        (hbw _ _ (by simp [thcOffGood, thcOffS0]; omega)) (hbw _ _ (by simp [thcOffGood, thcOffS1, thcOffS0]))
        h_i_c h_i_k h_i_a h_i_s0 h_i_s1 h_c_k h_c_sw h_k_a h_k_s0 h_k_s1 h_k_sw
        h_a_s0 h_a_s1 h_a_sw h_i_sw
        (hbw _ _ (by simp [thcOffS0, thcOffS1])) (hbw _ _ (by simp [thcOffSwap, thcOffS0]))
        (hbw _ _ (by simp [thcOffSwap, thcOffS1, thcOffS0])) (hbw _ _ (by simp [thcOffS0, thcOffSign]))
        (hd_bl_sc _ _ h_g_sub hBank_sub) (hd_bl_sc _ _ h_g_sub hAncHi_sub)
        (hd_bl_sc _ _ h_i_sub hBank_sub) (hd_bl_sc _ _ h_i_sub hAncHi_sub)
        (hd_bl_sc _ _ h_c_sub hBank_sub)
        (hd_bl_sc _ _ h_k_sub hBank_sub) (hd_bl_sc _ _ h_k_sub hAncHi_sub)
        (hd_bl_sc _ _ h_a_sub hBank_sub) (hd_bl_sc _ _ h_a_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s0_sub hBank_sub) (hd_bl_sc _ _ h_s0_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s1_sub hBank_sub) (hd_bl_sc _ _ h_s1_sub hAncHi_sub)
        (hd_bl_sc _ _ h_sw_sub hBank_sub)
        h_b_ah tbl
    else
      flatAliasDyn (Var := Var) v isGoodBar rS0 rS1 rSwapFlag rSign rIdxF rAlt rCoin rKeep
        rBank rAncHi d hd_pos hd_le
        h_g_i h_g_c h_g_k h_g_a
        (hbw _ _ (by simp [thcOffGood, thcOffS0]; omega)) (hbw _ _ (by simp [thcOffGood, thcOffS1, thcOffS0]))
        h_i_c h_i_k h_i_a h_i_s0 h_i_s1 h_c_k h_c_sw h_k_a h_k_s0 h_k_s1 h_k_sw
        h_a_s0 h_a_s1 h_a_sw h_i_sw
        (hbw _ _ (by simp [thcOffS0, thcOffS1])) (hbw _ _ (by simp [thcOffSwap, thcOffS0]))
        (hbw _ _ (by simp [thcOffSwap, thcOffS1, thcOffS0])) (hbw _ _ (by simp [thcOffS0, thcOffSign]))
        (hd_bl_sc _ _ h_g_sub hBank_sub) (hd_bl_sc _ _ h_g_sub hAncHi_sub)
        (hd_bl_sc _ _ h_i_sub hBank_sub) (hd_bl_sc _ _ h_i_sub hAncHi_sub)
        (hd_bl_sc _ _ h_c_sub hBank_sub)
        (hd_bl_sc _ _ h_k_sub hBank_sub) (hd_bl_sc _ _ h_k_sub hAncHi_sub)
        (hd_bl_sc _ _ h_a_sub hBank_sub) (hd_bl_sc _ _ h_a_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s0_sub hBank_sub) (hd_bl_sc _ _ h_s0_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s1_sub hBank_sub) (hd_bl_sc _ _ h_s1_sub hAncHi_sub)
        (hd_bl_sc _ _ h_sw_sub hBank_sub)
        h_b_ah tbl
  have h_tri_disj : rTriTgt.DisjointWires rTriScr := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_bs_s _ _
  have h_tri_step : DynamicCircuit Var n := triSymmCore (Var := Var) v N M inv hbS rTriTgt rTriScr h_tri_disj
  have h_flip : DynamicCircuit Var n := .circuit (Circuit.X isGoodBar)
  if inv then
    .seq h_flip (.seq h_tri_step (.seq h_alias_step (.seq h_mark_step h_aa_step)))
  else
    .seq h_aa_step (.seq h_mark_step (.seq h_alias_step (.seq h_tri_step h_flip)))

theorem count_T_thcPrepareCore {Var : Type} {n : ℕ} (v : Var)
    (N M aleph beth : ℕ) (inv : Bool) (hd2 : 2 ≤ thcNumTerms N M)
    (rBlock : QRegister (thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchAncillasDef N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (h_b_s : rBlock.DisjointWires rScratch)
    (h_b_c : rBlock.DisjointWires rCat)
    (h_s_c : rScratch.DisjointWires rCat)
    (tbl : ℕ → ℕ) :
    (thcPrepareCore (Var := Var) v N M aleph beth inv hd2 rBlock rScratch rCat
      h_b_s h_b_c h_s_c tbl).count PrimitiveGate.T ≤ thcPrepareTCost N M aleph beth := by
  have h_mark_bound : ∀ (w d : ℕ) (rI rC rA : QRegister w n) (f : Wire n)
      (h1 : rI.DisjointWires rC) (h2 : rI.DisjointWires rA)
      (h3 : rI.DisjointWires (QRegister.singleton f))
      (h4 : rC.DisjointWires rA) (h5 : rC.DisjointWires (QRegister.singleton f))
      (h6 : rA.DisjointWires (QRegister.singleton f)),
      (if d < 2 ^ w then cmpLtConstDyn (Var := Var) v d rI rC rA f h1 h2 h3 h4 h5 h6
       else .circuit (Circuit.X f)).count PrimitiveGate.T ≤ 4 * w := by
    intro w d rI rC rA f h1 h2 h3 h4 h5 h6
    split_ifs
    · exact le_of_eq (count_T_cmpLtConstDyn v d rI rC rA f h1 h2 h3 h4 h5 h6)
    · simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  have h_flip_t : ∀ (f : Wire n),
      (DynamicCircuit.circuit (Var := Var) (Circuit.X f)).count PrimitiveGate.T = 0 := by
    intro f; simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  have hq := flatQroamTCost_eq_thcQROAMTCost N M aleph
  have hnF := thcRFlat_add_ru_add_bPh N M aleph
  unfold thcPrepareCore
  dsimp only
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count, thcPrepareTCost]
    have h1 := count_T_prepAADynExact (Var := Var) v (thcNumTerms N M)
      (quantizeAngle (thcBCat beth) (aaExactAngle ((thcNumTerms N M : ℝ) / (2 ^ thcNFlat N M : ℝ))))
      (sliceReg rBlock thcOffIdx (thcNFlat N M) (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
      (sliceReg rScratch 0 (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (thcNFlat N M) (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      rCat
      (sliceReg rScratch (2 * thcNFlat N M) (thcBCat beth) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (2 * thcNFlat N M + thcBCat beth) (thcBCat beth - 1) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; apply rBlock.wires.injective.ne; intro h; have := congrArg Fin.val h; simp [sliceReg_apply_top, thcOffIdx, thcOffGood] at this)
      (disjoint_slice_reg rScratch 0 _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_s_c.ne _ _).symm)
    have h2 : (if thcNumTerms N M < 2 ^ thcNFlat N M then
        cmpLtConstDyn (Var := Var) v (thcNumTerms N M)
          (sliceReg rBlock thcOffIdx (thcNFlat N M) (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
          (sliceReg rScratch 0 (thcNFlat N M) (by
            unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
            exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
          (sliceReg rScratch (thcNFlat N M) (thcNFlat N M) (by
            unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
            exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
          (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
          (by rw [QRegister.disjoint_iff]; intro i j; apply rBlock.wires.injective.ne; intro h; have := congrArg Fin.val h; simp [sliceReg_apply_top, thcOffIdx, thcOffGood] at this)
          (disjoint_slice_reg rScratch 0 _ _ _ _ _ (Or.inl (by omega)))
          (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
          (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
        else .circuit (Circuit.X (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩))).count
        PrimitiveGate.T ≤ 4 * thcNFlat N M := by
      split_ifs
      · exact le_of_eq (count_T_cmpLtConstDyn ..)
      · simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
    have h4 := count_T_triSymmCore (Var := Var) v N M false (thcBSel_pos_of_numTerms_ge_two hd2)
      (compReg rBlock (thcEmbTri N M aleph))
      (sliceReg rScratch 0 (triScratchWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) (by
        unfold triScratchWidth thcScratchAncillasDef; dsimp only; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
    have hf := h_flip_t (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
    have hwq_t : aleph + thcNFlat N M + 1 + 1 = thcWQ N M aleph := by unfold thcWQ; omega
    refine le_trans (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add
      (show _ ≤ thcQROAMTCost N M aleph + (4 * aleph + 4 * thcNFlat N M + 4) from
        le_trans (count_T_flatAliasDyn ..) (by rw [hnF, hwq_t, hq]; omega))
      (Nat.add_le_add h4 (le_of_eq hf))))) (by omega)
  · simp only [↓reduceIte, DynamicCircuit.count, thcPrepareTCost]
    have h1 := count_T_prepAAInvDynExact (Var := Var) v (thcNumTerms N M)
      (quantizeAngle (thcBCat beth) (aaExactAngle ((thcNumTerms N M : ℝ) / (2 ^ thcNFlat N M : ℝ))))
      (sliceReg rBlock thcOffIdx (thcNFlat N M) (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
      (sliceReg rScratch 0 (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (thcNFlat N M) (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      rCat
      (sliceReg rScratch (2 * thcNFlat N M) (thcBCat beth) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (2 * thcNFlat N M + thcBCat beth) (thcBCat beth - 1) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; apply rBlock.wires.injective.ne; intro h; have := congrArg Fin.val h; simp [sliceReg_apply_top, thcOffIdx, thcOffGood] at this)
      (disjoint_slice_reg rScratch 0 _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_s_c.ne _ _).symm)
    have h2 : (if thcNumTerms N M < 2 ^ thcNFlat N M then
        cmpLtConstDyn (Var := Var) v (thcNumTerms N M)
          (sliceReg rBlock thcOffIdx (thcNFlat N M) (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
          (sliceReg rScratch 0 (thcNFlat N M) (by
            unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
            exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
          (sliceReg rScratch (thcNFlat N M) (thcNFlat N M) (by
            unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
            exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
          (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
          (by rw [QRegister.disjoint_iff]; intro i j; apply rBlock.wires.injective.ne; intro h; have := congrArg Fin.val h; simp [sliceReg_apply_top, thcOffIdx, thcOffGood] at this)
          (disjoint_slice_reg rScratch 0 _ _ _ _ _ (Or.inl (by omega)))
          (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
          (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
        else .circuit (Circuit.X (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩))).count
        PrimitiveGate.T ≤ 4 * thcNFlat N M := by
      split_ifs
      · exact le_of_eq (count_T_cmpLtConstDyn ..)
      · simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
    have h4 := count_T_triSymmCore (Var := Var) v N M true (thcBSel_pos_of_numTerms_ge_two hd2)
      (compReg rBlock (thcEmbTri N M aleph))
      (sliceReg rScratch 0 (triScratchWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) (by
        unfold triScratchWidth thcScratchAncillasDef; dsimp only; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
    have hf := h_flip_t (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
    have hwq_t : aleph + thcNFlat N M + 1 + 1 = thcWQ N M aleph := by unfold thcWQ; omega
    refine le_trans (Nat.add_le_add (le_of_eq hf) (Nat.add_le_add h4 (Nat.add_le_add
      (show _ ≤ thcQROAMTCost N M aleph + (4 * aleph + 4 * thcNFlat N M + 4) from
        le_trans (count_T_flatAliasInvDyn ..) (by rw [hnF, hwq_t, hq]; omega))
      (Nat.add_le_add h2 h1)))) (by omega)

theorem count_TOFF_thcPrepareCore {Var : Type} {n : ℕ} (v : Var)
    (N M aleph beth : ℕ) (inv : Bool) (hd2 : 2 ≤ thcNumTerms N M)
    (rBlock : QRegister (thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchAncillasDef N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (h_b_s : rBlock.DisjointWires rScratch)
    (h_b_c : rBlock.DisjointWires rCat)
    (h_s_c : rScratch.DisjointWires rCat)
    (tbl : ℕ → ℕ) :
    (thcPrepareCore (Var := Var) v N M aleph beth inv hd2 rBlock rScratch rCat
      h_b_s h_b_c h_s_c tbl).count PrimitiveGate.TOFF = 0 := by
  have h_mark_0 : ∀ (w d : ℕ) (rI rC rA : QRegister w n) (f : Wire n)
      (h1 : rI.DisjointWires rC) (h2 : rI.DisjointWires rA)
      (h3 : rI.DisjointWires (QRegister.singleton f))
      (h4 : rC.DisjointWires rA) (h5 : rC.DisjointWires (QRegister.singleton f))
      (h6 : rA.DisjointWires (QRegister.singleton f)),
      (if d < 2 ^ w then cmpLtConstDyn (Var := Var) v d rI rC rA f h1 h2 h3 h4 h5 h6
       else .circuit (Circuit.X f)).count PrimitiveGate.TOFF = 0 := by
    intro w d rI rC rA f h1 h2 h3 h4 h5 h6
    split_ifs
    · exact count_TOFF_cmpLtConstDyn v d rI rC rA f h1 h2 h3 h4 h5 h6
    · simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  have h_flip_0 : ∀ (f : Wire n),
      (DynamicCircuit.circuit (Var := Var) (Circuit.X f)).count PrimitiveGate.TOFF = 0 := by
    intro f; simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  unfold thcPrepareCore
  dsimp only
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count, h_flip_0,
    count_TOFF_flatAliasDyn, count_TOFF_flatAliasInvDyn, count_TOFF_triSymmCore, add_zero, zero_add]
  · have h0 := count_TOFF_prepAADynExact (Var := Var) v (thcNumTerms N M)
      (quantizeAngle (thcBCat beth) (aaExactAngle ((thcNumTerms N M : ℝ) / (2 ^ thcNFlat N M : ℝ))))
      (sliceReg rBlock thcOffIdx (thcNFlat N M) (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
      (sliceReg rScratch 0 (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (thcNFlat N M) (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      rCat
      (sliceReg rScratch (2 * thcNFlat N M) (thcBCat beth) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (2 * thcNFlat N M + thcBCat beth) (thcBCat beth - 1) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; apply rBlock.wires.injective.ne; intro h; have := congrArg Fin.val h; simp [thcOffIdx, thcOffGood] at this)
      (disjoint_slice_reg rScratch 0 _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_s_c.ne _ _).symm)
    rw [h0, zero_add]
    have hxf : (Circuit.X (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)).count
        PrimitiveGate.TOFF = 0 := by simp [Circuit.X, Circuit.count_gate]
    rw [hxf, add_zero]
    split_ifs
    · exact count_TOFF_cmpLtConstDyn ..
    · simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  · have h0 := count_TOFF_prepAAInvDynExact (Var := Var) v (thcNumTerms N M)
      (quantizeAngle (thcBCat beth) (aaExactAngle ((thcNumTerms N M : ℝ) / (2 ^ thcNFlat N M : ℝ))))
      (sliceReg rBlock thcOffIdx (thcNFlat N M) (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
      (sliceReg rScratch 0 (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (thcNFlat N M) (thcNFlat N M) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      rCat
      (sliceReg rScratch (2 * thcNFlat N M) (thcBCat beth) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (sliceReg rScratch (2 * thcNFlat N M + thcBCat beth) (thcBCat beth - 1) (by
        unfold thcScratchAncillasDef; dsimp only; have : 1 ≤ thcBCat beth := by unfold thcBCat; omega
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; apply rBlock.wires.injective.ne; intro h; have := congrArg Fin.val h; simp [thcOffIdx, thcOffGood] at this)
      (disjoint_slice_reg rScratch 0 _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _)
      (disjoint_slice_reg rScratch _ _ _ _ _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_s_c.ne _ _).symm)
    have hxf : (Circuit.X (rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)).count
        PrimitiveGate.TOFF = 0 := by simp [Circuit.X, Circuit.count_gate]
    rw [hxf, zero_add, h0, add_zero]
    split_ifs
    · exact count_TOFF_cmpLtConstDyn ..
    · simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]

set_option maxHeartbeats 800000 in
/-- Exact catalytic correctness of `thcPrepareCore` realizing `thcPrepareUnitary` (forward)
or `star (thcPrepareUnitary)` (inverse) on `rBlock` with clean scratch `rScratch` and catalyst `rCat`! -/
theorem thcPrepareCore_cat {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (N M aleph beth : ℕ) (inv : Bool) (hd2 : 2 ≤ thcNumTerms N M)
    (rBlock : QRegister (thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchAncillasDef N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (h_b_s : rBlock.DisjointWires rScratch)
    (h_b_c : rBlock.DisjointWires rCat)
    (h_s_c : rScratch.DisjointWires rCat)
    (tbl : ℕ → ℕ) :
    RealizesCatalyticSubroutine rBlock rScratch rCat h_s_c
      (disjoint_concat_right h_s_c h_b_s h_b_c)
      (if inv then star (thcPrepareUnitary N M aleph beth tbl)
       else thcPrepareUnitary N M aleph beth tbl)
      (thcPrepareCore (Var := Var) v N M aleph beth inv hd2 rBlock rScratch rCat
        h_b_s h_b_c h_s_c tbl).compile := by
  let hdisj := disjoint_concat_right h_s_c h_b_s h_b_c
  let nF := thcNFlat N M
  let d := thcNumTerms N M
  let bC := thcBCat beth
  let bS := thcBSel N M
  let nS := thcNS M
  let rF := thcRFlat N M
  let ruF := thcRuFlat N M aleph
  let bPh := nF - rF - ruF
  have hnF_eq : rF + (ruF + bPh) = nF := thcRFlat_add_ru_add_bPh N M aleph
  have hbS : 0 < bS := thcBSel_pos_of_numTerms_ge_two hd2
  let p := (d : ℝ) / (2 ^ nF : ℝ)
  let kAA := quantizeAngle bC (aaExactAngle p)
  have hd_le : d ≤ 2 ^ nF := Nat.le_pow_clog (by decide) d
  have hd_pos : 0 < d := by omega
  let eAA := thcEmbAA N M aleph
  let eAl := thcEmbAlias N M aleph
  let eTr := thcEmbTri N M aleph
  let eG : QRegister 1 (thcBlockAncillasDef N M aleph) :=
    QRegister.singleton ⟨0, by unfold thcBlockAncillasDef thcWQ; omega⟩
  -- Helper: lift `CleanSim` on a sub-target and sub-scratch of `rBlock`, `rScratch`
  have liftCS : ∀ {kt ms : ℕ} {rT0 : QRegister kt n} {rS0 : QRegister ms n}
      {U : Unitary (2 ^ kt)} {P : DynamicCircuit Var n}
      (eT : QRegister kt (thcBlockAncillasDef N M aleph))
      (_heT : ∀ i, rT0 i = rBlock (eT i))
      (_heS : ∀ j, ∃ k, rS0 j = rScratch k),
      CleanSim rT0 rS0 U P →
      RealizesCatalyticSubroutine rBlock rScratch rCat h_s_c hdisj
        (eT.embedUnitary U) P.compile :=
    fun eT heT heS h ↦
      RealizesCatalyticSubroutine.ofCleanSim rBlock rScratch rCat h_s_c hdisj _ _
        (CleanSim.ofSubTarget eT heT (CleanSim.ofSubScratch (by
          rw [QRegister.disjoint_iff]; intro i j; rw [heT i]; exact h_b_s.ne (eT i) j) heS h))
  -- Exact sub-register definitions matching `thcPrepareCore`
  let isGoodBar : Wire n := rBlock ⟨thcOffGood, by unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩
  let rIdx : QRegister nF n := sliceReg rBlock thcOffIdx nF (by
    unfold thcOffIdx thcBlockAncillasDef thcWQ; omega)
  let rIdxF : QRegister (rF + (ruF + bPh)) n := regCast rIdx hnF_eq.symm
  let rCoin : QRegister aleph n := sliceReg rBlock (thcOffCoin N M) aleph (by
    unfold thcOffCoin thcBlockAncillasDef thcWQ; omega)
  let rKeep : QRegister aleph n := sliceReg rBlock (thcOffKeep N M aleph) aleph (by
    unfold thcOffKeep thcBlockAncillasDef thcWQ; omega)
  let rAlt : QRegister (rF + (ruF + bPh)) n :=
    regCast (sliceReg rBlock (thcOffAlt N M aleph) nF (by
      unfold thcOffAlt thcBlockAncillasDef thcWQ; omega)) hnF_eq.symm
  let rS0 : Wire n := rBlock ⟨thcOffS0 N M aleph, by unfold thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rS1 : Wire n := rBlock ⟨thcOffS1 N M aleph, by unfold thcOffS1 thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rSwapFlag : Wire n := rBlock ⟨thcOffSwap N M aleph, by unfold thcOffSwap thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rSign : Wire n := rBlock ⟨thcOffSign N M aleph, by unfold thcOffSign thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  have hbC : 1 ≤ bC := by unfold bC thcBCat; omega
  have hqAA : 2 * nF + 2 * bC - 1 ≤ thcScratchAncillasDef N M aleph beth := by
    unfold thcScratchAncillasDef; dsimp only
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  let rConstAA : QRegister nF n := sliceReg rScratch 0 nF (by omega)
  let rAncAA : QRegister nF n := sliceReg rScratch nF nF (by omega)
  let rMaskAA : QRegister bC n := sliceReg rScratch (2 * nF) bC (by omega)
  let rCatAncAA : QRegister (bC - 1) n := sliceReg rScratch (2 * nF + bC) (bC - 1) (by omega)
  have hqQroam : 2 ^ rF * thcWQ N M aleph + (nF - rF) ≤ thcScratchAncillasDef N M aleph beth := by
    unfold thcScratchAncillasDef; dsimp only
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  let rBank : QRegister (2 ^ rF * (aleph + (rF + (ruF + bPh)) + 1 + 1)) n :=
    regCast (sliceReg rScratch 0 (2 ^ rF * thcWQ N M aleph) (by omega))
      (by
        have hwq : thcWQ N M aleph = aleph + (rF + (ruF + bPh)) + 1 + 1 := by
          unfold thcWQ; rw [hnF_eq]; omega
        rw [hwq])
  let rAncHi : QRegister (ruF + bPh) n :=
    regCast (sliceReg rScratch (2 ^ rF * thcWQ N M aleph) (nF - rF) (by omega))
      (by have h1 : rF ≤ nF := Nat.min_le_left _ _; omega)
  have hqTri : triScratchWidth nF bS nS ≤ thcScratchAncillasDef N M aleph beth := by
    unfold triScratchWidth thcScratchAncillasDef; dsimp only; omega
  let rTriScr : QRegister (triScratchWidth nF bS nS) n := sliceReg rScratch 0 _ (by omega)
  let rTriTgt : QRegister (triTargetWidth nF bS nS) n := compReg rBlock eTr
  have heAA_eq : ∀ i : Fin (nF + 1),
      (rIdx.concat (QRegister.singleton isGoodBar) (by
        rw [QRegister.disjoint_iff]; intro a b heq
        have hv := congrArg Fin.val (rBlock.wires.injective heq)
        simp only [sliceReg_apply_top, QRegister.singleton_apply, isGoodBar, thcOffIdx, thcOffGood] at hv
        omega)) i = rBlock (eAA i) := fun i ↦ by
    refine Fin.addCases
      (fun a ↦ by
        rw [QRegister.concat_apply_left]; dsimp only [eAA, thcEmbAA]
        rw [QRegister.concat_apply_left, sliceReg_apply_top, sliceReg_apply_top]; rfl)
      (fun b ↦ by
        cases Subsingleton.elim b 0
        rw [QRegister.concat_apply_right]; dsimp only [eAA, thcEmbAA]
        rw [QRegister.concat_apply_right]; rfl) i
  have h_mp_aa : rMaskAA.DisjointWires rCatAncAA :=
    disjoint_slice_reg rScratch (2 * nF) bC (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega))
  have h_am_aa : rAncAA.DisjointWires rMaskAA :=
    disjoint_slice_reg rScratch nF nF (2 * nF) bC _ _ (Or.inl (by omega))
  have h_ap_aa : rAncAA.DisjointWires rCatAncAA :=
    disjoint_slice_reg rScratch nF nF (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega))
  have h_ca_aa : rConstAA.DisjointWires rAncAA :=
    disjoint_slice_reg rScratch 0 nF nF nF _ _ (Or.inl (by omega))
  have h_cm_aa : rConstAA.DisjointWires rMaskAA :=
    disjoint_slice_reg rScratch 0 nF (2 * nF) bC _ _ (Or.inl (by omega))
  have h_cp_aa : rConstAA.DisjointWires rCatAncAA :=
    disjoint_slice_reg rScratch 0 nF (2 * nF + bC) (bC - 1) _ _ (Or.inl (by omega))
  have heScrAA : ∀ j, ∃ k,
      (rConstAA.concat (rAncAA.concat (rMaskAA.concat rCatAncAA h_mp_aa)
        (disjoint_concat_right h_mp_aa h_am_aa h_ap_aa))
        (disjoint_concat_right _ h_ca_aa (disjoint_concat_right h_mp_aa h_cm_aa h_cp_aa))) j =
      rScratch k := by
    intro j
    refine Fin.addCases
      (fun a ↦ ⟨⟨0 + a.val, by omega⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
      (Fin.addCases
        (fun b ↦ ⟨⟨nF + b.val, by omega⟩, by rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl⟩)
        (Fin.addCases
          (fun c ↦ ⟨⟨2 * nF + c.val, by omega⟩,
            by rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl⟩)
          (fun e ↦ ⟨⟨2 * nF + bC + e.val, by omega⟩,
            by rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl⟩))) j
  have h_ic_aa : rIdx.DisjointWires rConstAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _
  have h_ia_aa : rIdx.DisjointWires rAncAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _
  have h_if_aa : rIdx.DisjointWires (QRegister.singleton isGoodBar) := by
    rw [QRegister.disjoint_iff]; intro i j
    exact rBlock.wires.injective.ne (by intro h; have := congrArg Fin.val h; simp [thcOffIdx, thcOffGood] at this)
  have h_cf_aa : rConstAA.DisjointWires (QRegister.singleton isGoodBar) := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm
  have h_af_aa : rAncAA.DisjointWires (QRegister.singleton isGoodBar) := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_b_s.ne _ _).symm
  have h_fc_aa : (QRegister.singleton isGoodBar).DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _
  have h_fm_aa : (QRegister.singleton isGoodBar).DisjointWires rMaskAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _
  have h_fp_aa : (QRegister.singleton isGoodBar).DisjointWires rCatAncAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _
  have h_icat_aa : rIdx.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_c.ne _ _
  have h_im_aa : rIdx.DisjointWires rMaskAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _
  have h_ip_aa : rIdx.DisjointWires rCatAncAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _
  have h_ccat_aa : rConstAA.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _
  have h_acat_aa : rAncAA.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _
  have h_mcat_aa : rMaskAA.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_s_c.ne _ _
  have h_catp_aa : rCat.DisjointWires rCatAncAA := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_s_c.ne _ _).symm
  have hflip_cat : RealizesCatalyticSubroutine rBlock rScratch rCat h_s_c hdisj
      (eG.embedUnitary (Circuit.X (0 : Wire 1)).eval)
      (DynamicCircuit.circuit (Var := Var) (Circuit.X isGoodBar)).compile := by
    have hX := CleanSim.ofCircuit (Var := Var) (QRegister.singleton isGoodBar) rScratch
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ j) (Circuit.X (0 : Wire 1))
    rw [Circuit.X, Circuit.onRegister_relocates_gate] at hX
    exact RealizesCatalyticSubroutine.ofCleanSim rBlock rScratch rCat h_s_c hdisj _ _
      (CleanSim.ofSubTarget eG (fun i ↦ by fin_cases i; rfl) hX)
  have hmark_cat : RealizesCatalyticSubroutine rBlock rScratch rCat h_s_c hdisj
      (if d < 2 ^ nF then eAA.embedUnitary (cmpLtConstUnitary nF d)
       else eG.embedUnitary (Circuit.X (0 : Wire 1)).eval)
      ((if d < 2 ^ nF then
          cmpLtConstDyn (Var := Var) v d rIdx rConstAA rAncAA isGoodBar
            h_ic_aa h_ia_aa h_if_aa h_ca_aa h_cf_aa h_af_aa
        else .circuit (Circuit.X isGoodBar)).compile) := by
    by_cases hlt : d < 2 ^ nF
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      refine liftCS eAA heAA_eq ?_
        (cmpLtConstDyn_cleanSim v d rIdx rConstAA rAncAA isGoodBar
          h_ic_aa h_ia_aa h_if_aa h_ca_aa h_cf_aa h_af_aa)
      intro j
      exact Fin.addCases
        (fun a ↦ ⟨⟨0 + a.val, by omega⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
        (fun b ↦ ⟨⟨nF + b.val, by omega⟩, by rw [QRegister.concat_apply_right]; rfl⟩) j
    · rw [ite_eq_right hlt, ite_eq_right hlt]; exact hflip_cat
  have htri_cat : RealizesCatalyticSubroutine rBlock rScratch rCat h_s_c hdisj
      (eTr.embedUnitary (if inv then star (triSymmUnitary N M) else triSymmUnitary N M))
      (triSymmCore (Var := Var) v N M inv hbS rTriTgt rTriScr
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ _)).compile :=
    liftCS eTr (fun _ ↦ rfl)
      (fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hqTri⟩, by simp [rTriScr, sliceReg_apply_top]⟩)
      (triSymmCore_cleanSim v N M inv hbS rTriTgt rTriScr _)
  -- Alias sub-register lifting
  have hbw : ∀ i j : Fin (thcBlockAncillasDef N M aleph), i.val ≠ j.val → rBlock i ≠ rBlock j :=
    fun i j hij heq ↦ hij (congrArg Fin.val (rBlock.wires.injective heq))
  let rAlias : QRegister (flatAliasWidth rF ruF bPh aleph) n := compReg rBlock eAl
  have hwq_eq : thcWQ N M aleph = aleph + (rF + (ruF + bPh)) + 1 + 1 := by
    unfold thcWQ; rw [hnF_eq]; omega
  have h_b_ah : rBank.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; apply rScratch.wires.injective.ne
    intro h; have hv := congrArg Fin.val h; have hi := i.isLt
    simp only [rBank, rAncHi, regCast_apply, sliceReg_apply_top] at hv
    rw [hwq_eq] at hv; omega
  have h_al_scr : rAlias.DisjointWires (rBank.concat rAncHi h_b_ah) := by
    rw [QRegister.disjoint_iff]; intro i j
    refine Fin.addCases ?_ ?_ j
    · intro a; rw [QRegister.concat_apply_left]
      simp only [rBank, regCast_apply, sliceReg_apply_top]
      exact h_b_s.ne (eAl i) ⟨0 + a.val, by have := a.isLt; rw [hwq_eq] at hqQroam; omega⟩
    · intro b; rw [QRegister.concat_apply_right]
      simp only [rAncHi, regCast_apply, sliceReg_apply_top]
      exact h_b_s.ne (eAl i) ⟨2 ^ rF * thcWQ N M aleph + b.val, by have := b.isLt; omega⟩
  have hal_g : rAlias (faIdxGood rF ruF bPh aleph) = isGoodBar := rfl
  have hal_i : ∀ i, rAlias (faRegIdx rF ruF bPh aleph i) = rIdxF i := fun i ↦
    congrArg rBlock (Fin.ext (by
      simp only [faRegIdx, thcOffIdx, eAl, thcEmbAlias, rIdxF, rIdx, regCast_apply,
        sliceReg_apply_top, compReg_apply, QRegister.whole_apply, Fin.val_cast]
      change 0 + (1 + i.val) = 1 + i.val
      exact Nat.zero_add _))
  have hal_c : ∀ i, rAlias (faRegCoin rF ruF bPh aleph i) = rCoin i := fun i ↦
    congrArg rBlock (Fin.ext (by simp [faRegCoin, thcOffCoin, eAl, thcEmbAlias, rCoin, regCast_apply, sliceReg_apply_top, compReg_apply, hnF_eq]; omega))
  have hal_k : ∀ i, rAlias (faRegKeep rF ruF bPh aleph i) = rKeep i := fun i ↦
    congrArg rBlock (Fin.ext (by simp [faRegKeep, thcOffKeep, eAl, thcEmbAlias, rKeep, regCast_apply, sliceReg_apply_top, compReg_apply, hnF_eq]; omega))
  have hal_a : ∀ i, rAlias (faRegAlt rF ruF bPh aleph i) = rAlt i := fun i ↦
    congrArg rBlock (Fin.ext (by simp [faRegAlt, thcOffAlt, eAl, thcEmbAlias, rAlt, regCast_apply, sliceReg_apply_top, compReg_apply, hnF_eq]; omega))
  have hal_s0 : rAlias (faIdxS0 rF ruF bPh aleph) = rS0 :=
    congrArg rBlock (Fin.ext (by simp [faIdxS0, thcOffS0, eAl, thcEmbAlias, regCast_apply, sliceReg_apply_top, hnF_eq]; omega))
  have hal_s1 : rAlias (faIdxS1 rF ruF bPh aleph) = rS1 :=
    congrArg rBlock (Fin.ext (by simp [faIdxS1, thcOffS1, thcOffS0, eAl, thcEmbAlias, regCast_apply, sliceReg_apply_top, hnF_eq]; omega))
  have hal_sw : rAlias (faIdxSw rF ruF bPh aleph) = rSwapFlag :=
    congrArg rBlock (Fin.ext (by simp [faIdxSw, thcOffSwap, thcOffS0, eAl, thcEmbAlias, regCast_apply, sliceReg_apply_top, hnF_eq]; omega))
  have hal_sgn : rAlias (faIdxSgn rF ruF bPh aleph) = rSign :=
    congrArg rBlock (Fin.ext (by simp [faIdxSgn, thcOffSign, thcOffS0, eAl, thcEmbAlias, regCast_apply, sliceReg_apply_top, hnF_eq]; omega))
  have hal_scr_sub : ∀ j, ∃ k, (rBank.concat rAncHi h_b_ah) j = rScratch k := fun j ↦
    Fin.addCases
      (fun a ↦ ⟨⟨0 + a.val, by have := a.isLt; rw [hwq_eq] at hqQroam; omega⟩,
        by rw [QRegister.concat_apply_left]; simp [rBank, regCast_apply, sliceReg_apply_top]⟩)
      (fun b ↦ ⟨⟨2 ^ rF * thcWQ N M aleph + b.val, by have := b.isLt; omega⟩,
        by rw [QRegister.concat_apply_right]; simp [rAncHi, regCast_apply, sliceReg_apply_top]⟩) j
  -- Disjointness bundle for `flatAliasDyn_cleanSim` / `flatAliasInvDyn_cleanSim`
  have h_g_i : (QRegister.singleton isGoodBar).DisjointWires rIdxF := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffIdx]; omega
  have h_g_c : (QRegister.singleton isGoodBar).DisjointWires rCoin := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffCoin]; omega
  have h_g_k : (QRegister.singleton isGoodBar).DisjointWires rKeep := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffKeep]; omega
  have h_g_a : (QRegister.singleton isGoodBar).DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffGood, thcOffAlt]; omega
  have h_i_c : rIdxF.DisjointWires rCoin := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffCoin]; have := i.isLt; omega
  have h_i_k : rIdxF.DisjointWires rKeep := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffKeep]; have := i.isLt; omega
  have h_i_a : rIdxF.DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffAlt]; have := i.isLt; omega
  have h_i_s0 : rIdxF.DisjointWires (QRegister.singleton rS0) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffS0]; have := i.isLt; omega
  have h_i_s1 : rIdxF.DisjointWires (QRegister.singleton rS1) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffS1, thcOffS0]; have := i.isLt; omega
  have h_c_k : rCoin.DisjointWires rKeep := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffCoin, thcOffKeep]; have := i.isLt; omega
  have h_c_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffCoin, thcOffSwap, thcOffS0]; have := i.isLt; omega
  have h_k_a : rKeep.DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffAlt]; have := i.isLt; omega
  have h_k_s0 : rKeep.DisjointWires (QRegister.singleton rS0) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffS0]; have := i.isLt; omega
  have h_k_s1 : rKeep.DisjointWires (QRegister.singleton rS1) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffS1, thcOffS0]; have := i.isLt; omega
  have h_k_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffKeep, thcOffSwap, thcOffS0]; have := i.isLt; omega
  have h_a_s0 : rAlt.DisjointWires (QRegister.singleton rS0) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffAlt, thcOffS0]; have := i.isLt; omega
  have h_a_s1 : rAlt.DisjointWires (QRegister.singleton rS1) := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffAlt, thcOffS1, thcOffS0]; have := i.isLt; omega
  have h_a_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffAlt, thcOffSwap, thcOffS0]; have := j.isLt; omega
  have h_i_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdxF := by
    rw [QRegister.disjoint_iff]; intro i j; apply hbw; simp [thcOffIdx, thcOffSwap, thcOffS0]; have := j.isLt; omega
  have h_aa_scr_cat : (rConstAA.concat (rAncAA.concat (rMaskAA.concat rCatAncAA h_mp_aa)
      (disjoint_concat_right h_mp_aa h_am_aa h_ap_aa))
      (disjoint_concat_right _ h_ca_aa (disjoint_concat_right h_mp_aa h_cm_aa h_cp_aa))).DisjointWires rCat :=
    disjoint_concat_left _ h_ccat_aa
      (disjoint_concat_left _ h_acat_aa (disjoint_concat_left h_mp_aa h_mcat_aa h_catp_aa.symm))
  have h_if_b_sc : (rIdx.concat (QRegister.singleton isGoodBar) h_if_aa).DisjointWires
      (rScratch.concat rCat h_s_c) :=
    disjoint_concat_right h_s_c
      (disjoint_concat_left h_if_aa
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ j)
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_b_s.ne _ j))
      (disjoint_concat_left h_if_aa h_icat_aa h_fc_aa)
  -- AA sub-register catalytic lift
  have h_aa_cat : RealizesCatalyticSubroutine rBlock rScratch rCat h_s_c hdisj
      (eAA.embedUnitary (if inv then star (aaPrepExactOnFlagUnitary nF bC d kAA)
        else aaPrepExactOnFlagUnitary nF bC d kAA))
      ((if inv then
          prepAAInvDynExact (Var := Var) v d kAA rIdx rConstAA rAncAA rCat rMaskAA rCatAncAA isGoodBar
            h_ic_aa h_ia_aa h_if_aa h_ca_aa h_cf_aa h_af_aa h_fc_aa h_fm_aa h_fp_aa
            h_icat_aa h_im_aa h_ip_aa h_acat_aa h_am_aa h_ap_aa h_mcat_aa h_mp_aa h_catp_aa
        else
          prepAADynExact (Var := Var) v d kAA rIdx rConstAA rAncAA rCat rMaskAA rCatAncAA isGoodBar
            h_ic_aa h_ia_aa h_if_aa h_ca_aa h_cf_aa h_af_aa h_fc_aa h_fm_aa h_fp_aa
            h_icat_aa h_im_aa h_ip_aa h_acat_aa h_am_aa h_ap_aa h_mcat_aa h_mp_aa h_catp_aa).compile) := by
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h_raw := prepAADynExact_cat_on_flag (Var := Var) v d kAA hd_le
        rIdx rConstAA rAncAA rCat rMaskAA rCatAncAA isGoodBar
        h_ic_aa h_ia_aa h_if_aa h_ca_aa h_cf_aa h_af_aa h_fc_aa h_fm_aa h_fp_aa
        h_icat_aa h_im_aa h_ip_aa h_ccat_aa h_cm_aa h_cp_aa
        h_acat_aa h_am_aa h_ap_aa h_mcat_aa h_mp_aa h_catp_aa
      exact RealizesCatalyticSubroutine.ofSubTarget eAA heAA_eq
        (RealizesCatalyticSubroutine.ofSubScratch h_aa_scr_cat h_s_c h_if_b_sc heScrAA h_raw)
    · simp only [↓reduceIte]
      have h_raw := prepAAInvDynExact_cat_on_flag (Var := Var) v d kAA hd_le
        rIdx rConstAA rAncAA rCat rMaskAA rCatAncAA isGoodBar
        h_ic_aa h_ia_aa h_if_aa h_ca_aa h_cf_aa h_af_aa h_fc_aa h_fm_aa h_fp_aa
        h_icat_aa h_im_aa h_ip_aa h_ccat_aa h_cm_aa h_cp_aa
        h_acat_aa h_am_aa h_ap_aa h_mcat_aa h_mp_aa h_catp_aa
      exact RealizesCatalyticSubroutine.ofSubTarget eAA heAA_eq
        (RealizesCatalyticSubroutine.ofSubScratch h_aa_scr_cat h_s_c h_if_b_sc heScrAA h_raw)
  have hBank_sub : ∀ i, ∃ j, rBank i = rScratch j := fun i ↦
    ⟨⟨i.val, by have hi := i.isLt; rw [hwq_eq] at hqQroam; omega⟩,
      by simp [rBank, regCast_apply, sliceReg_apply_top]⟩
  have hAncHi_sub : ∀ i, ∃ j, rAncHi i = rScratch j := fun i ↦
    ⟨⟨2 ^ rF * thcWQ N M aleph + i.val, by have hi := i.isLt; omega⟩,
      by simp [rAncHi, regCast_apply, sliceReg_apply_top]⟩
  have hd_bl_sc : ∀ {a b : ℕ} (r1 : QRegister a n) (r2 : QRegister b n),
      (∀ i, ∃ j, r1 i = rBlock j) → (∀ i, ∃ j, r2 i = rScratch j) → r1.DisjointWires r2 := by
    intro a b r1 r2 h1 h2; rw [QRegister.disjoint_iff]; intro i j
    rcases h1 i with ⟨i', hi'⟩; rcases h2 j with ⟨j', hj'⟩; rw [hi', hj']; exact h_b_s.ne i' j'
  have h_g_sub : ∀ i, ∃ j, QRegister.singleton isGoodBar i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_i_sub : ∀ i, ∃ j, rIdxF i = rBlock j := fun i ↦
    ⟨⟨thcOffIdx + i.val, by unfold thcOffIdx thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩,
      by simp [rIdxF, rIdx, regCast_apply, sliceReg_apply_top]⟩
  have h_c_sub : ∀ i, ∃ j, rCoin i = rBlock j := fun i ↦
    ⟨⟨thcOffCoin N M + i.val, by unfold thcOffCoin thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩,
      by simp [rCoin, sliceReg_apply_top]⟩
  have h_k_sub : ∀ i, ∃ j, rKeep i = rBlock j := fun i ↦
    ⟨⟨thcOffKeep N M aleph + i.val, by unfold thcOffKeep thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩,
      by simp [rKeep, sliceReg_apply_top]⟩
  have h_a_sub : ∀ i, ∃ j, rAlt i = rBlock j := fun i ↦
    ⟨⟨thcOffAlt N M aleph + i.val, by unfold thcOffAlt thcBlockAncillasDef thcWQ; have := i.isLt; omega⟩,
      by simp [rAlt, regCast_apply, sliceReg_apply_top]⟩
  have h_s0_sub : ∀ i, ∃ j, QRegister.singleton rS0 i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_s1_sub : ∀ i, ∃ j, QRegister.singleton rS1 i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  have h_sw_sub : ∀ i, ∃ j, QRegister.singleton rSwapFlag i = rBlock j := fun i ↦ by fin_cases i; exact ⟨_, rfl⟩
  unfold thcPrepareCore
  cases inv
  · unfold thcPrepareUnitary
    simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.compile_seq] at h_aa_cat htri_cat ⊢
    have hal_cat := liftCS eAl (fun _ ↦ rfl) hal_scr_sub
      (flatAliasDyn_cleanSim v isGoodBar rS0 rS1 rSwapFlag rSign rIdxF rAlt rCoin rKeep
        rBank rAncHi d hd_pos (by rw [hnF_eq]; exact hd_le) rAlias
        hal_g hal_i hal_c hal_k hal_a hal_s0 hal_s1 hal_sw hal_sgn
        h_g_i h_g_c h_g_k h_g_a
        (hbw _ _ (by simp [thcOffGood, thcOffS0]; omega)) (hbw _ _ (by simp [thcOffGood, thcOffS1, thcOffS0]))
        h_i_c h_i_k h_i_a h_i_s0 h_i_s1 h_c_k h_c_sw h_k_a h_k_s0 h_k_s1 h_k_sw
        h_a_s0 h_a_s1 h_a_sw h_i_sw
        (hbw _ _ (by simp [thcOffS0, thcOffS1])) (hbw _ _ (by simp [thcOffSwap, thcOffS0]))
        (hbw _ _ (by simp [thcOffSwap, thcOffS1, thcOffS0])) (hbw _ _ (by simp [thcOffS0, thcOffSign]))
        (hd_bl_sc _ _ h_g_sub hBank_sub) (hd_bl_sc _ _ h_g_sub hAncHi_sub)
        (hd_bl_sc _ _ h_i_sub hBank_sub) (hd_bl_sc _ _ h_i_sub hAncHi_sub)
        (hd_bl_sc _ _ h_c_sub hBank_sub)
        (hd_bl_sc _ _ h_k_sub hBank_sub) (hd_bl_sc _ _ h_k_sub hAncHi_sub)
        (hd_bl_sc _ _ h_a_sub hBank_sub) (hd_bl_sc _ _ h_a_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s0_sub hBank_sub) (hd_bl_sc _ _ h_s0_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s1_sub hBank_sub) (hd_bl_sc _ _ h_s1_sub hAncHi_sub)
        (hd_bl_sc _ _ h_sw_sub hBank_sub)
        h_b_ah h_al_scr tbl)
    refine RealizesCatalyticSubroutine.ofEq ?_
      (RealizesCatalyticSubroutine.seq h_aa_cat
        (RealizesCatalyticSubroutine.seq hmark_cat
          (RealizesCatalyticSubroutine.seq hal_cat
            (RealizesCatalyticSubroutine.seq htri_cat hflip_cat))))
    simp only [mul_assoc]
    dsimp only [eG, eTr, eAl, eAA, nF, bC, d, kAA, p, rF, ruF, bPh]
  · simp only [↓reduceIte, DynamicCircuit.compile_seq] at h_aa_cat htri_cat ⊢
    rw [star_thcPrepareUnitary]
    have hal_cat := liftCS eAl (fun _ ↦ rfl) hal_scr_sub
      (flatAliasInvDyn_cleanSim v isGoodBar rS0 rS1 rSwapFlag rSign rIdxF rAlt rCoin rKeep
        rBank rAncHi d hd_pos (by rw [hnF_eq]; exact hd_le) rAlias
        hal_g hal_i hal_c hal_k hal_a hal_s0 hal_s1 hal_sw hal_sgn
        h_g_i h_g_c h_g_k h_g_a
        (hbw _ _ (by simp [thcOffGood, thcOffS0]; omega)) (hbw _ _ (by simp [thcOffGood, thcOffS1, thcOffS0]))
        h_i_c h_i_k h_i_a h_i_s0 h_i_s1 h_c_k h_c_sw h_k_a h_k_s0 h_k_s1 h_k_sw
        h_a_s0 h_a_s1 h_a_sw h_i_sw
        (hbw _ _ (by simp [thcOffS0, thcOffS1])) (hbw _ _ (by simp [thcOffSwap, thcOffS0]))
        (hbw _ _ (by simp [thcOffSwap, thcOffS1, thcOffS0])) (hbw _ _ (by simp [thcOffS0, thcOffSign]))
        (hd_bl_sc _ _ h_g_sub hBank_sub) (hd_bl_sc _ _ h_g_sub hAncHi_sub)
        (hd_bl_sc _ _ h_i_sub hBank_sub) (hd_bl_sc _ _ h_i_sub hAncHi_sub)
        (hd_bl_sc _ _ h_c_sub hBank_sub)
        (hd_bl_sc _ _ h_k_sub hBank_sub) (hd_bl_sc _ _ h_k_sub hAncHi_sub)
        (hd_bl_sc _ _ h_a_sub hBank_sub) (hd_bl_sc _ _ h_a_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s0_sub hBank_sub) (hd_bl_sc _ _ h_s0_sub hAncHi_sub)
        (hd_bl_sc _ _ h_s1_sub hBank_sub) (hd_bl_sc _ _ h_s1_sub hAncHi_sub)
        (hd_bl_sc _ _ h_sw_sub hBank_sub)
        h_b_ah h_al_scr tbl)
    refine RealizesCatalyticSubroutine.ofEq ?_
      (RealizesCatalyticSubroutine.seq hflip_cat
        (RealizesCatalyticSubroutine.seq htri_cat
          (RealizesCatalyticSubroutine.seq hal_cat
            (RealizesCatalyticSubroutine.seq hmark_cat h_aa_cat))))
    simp only [mul_assoc]
    dsimp only [eG, eTr, eAl, eAA, nF, bC, d, kAA, p, rF, ruF, bPh]

end QuantumComputation.THC
