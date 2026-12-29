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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.ArithmeticProofs

/-!
# `CleanSim` Proofs for `gidneyAdd`, `gidneySub`, `gidneyCarryOut`, `cmpLt`, & `phaseGradAdd`

Completes the verified `0`-`TOFF` arithmetic library built on `gidneyAddWithCarry_cleanSim`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Carry-Free `gidneyAdd` and `gidneySub` -/

/-- Exact `CleanSim` proof for `gidneyAdd` (`4 * b` `T`, `0` `TOFF`, `b` clean ancillas). -/
theorem gidneyAdd_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n)
      (hat : rA.DisjointWires rT)
      (haan : rA.DisjointWires rAnc)
      (htan : rT.DisjointWires rAnc),
      CleanSim (rA.concat rT hat) rAnc (addUnitary (b + 1))
        (gidneyAdd v b rA rT rAnc hat haan htan)
  | 0, rA, rT, rAnc, hat, haan, htan => by
    let rAT := rA.concat rT hat
    have hdisj : rAT.DisjointWires rAnc := disjoint_concat_left hat haan htan
    have h1 := CleanSim.ofCNOT (Var := Var) rAT rAnc hdisj
      (0 : Wire 2) (1 : Wire 2) (by decide)
    have hU : (Circuit.CNOT (0 : Wire 2) (1 : Wire 2) (by decide)).eval = addUnitary 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [ket_CNOT]
      have hket := ket_addUnitary (n := 2)
        (QRegister.singleton (0 : Wire 2)) (QRegister.singleton (1 : Wire 2))
        (QRegister.singleton_disjoint (by decide)) γ
      have hreg : (QRegister.singleton (0 : Wire 2)).concat (QRegister.singleton (1 : Wire 2))
          (QRegister.singleton_disjoint (by decide)) = QRegister.whole 2 := by
        ext i; fin_cases i <;> rfl
      rw [hreg, QRegister.whole_embedUnitary] at hket
      rw [hket]; congr 1
      apply writeNat_eq_of_regVal_eq _ _ (QRegister.singleton (1 : Wire 2))
      · rw [regVal_writeNat]
        have h1b : ∀ x : ZMod 2, bitsVal (fun _ : Fin 1 ↦ x) = x.val := by decide
        have hv1 : regVal (QRegister.singleton (1 : Wire 2)) (Function.update γ 1 (γ 1 + γ 0)) =
            (γ 1 + γ 0).val := by simpa [regVal, QRegister.singleton_apply] using h1b (γ 1 + γ 0)
        have hv0 : regVal (QRegister.singleton (0 : Wire 2)) γ = (γ 0).val := by
          simpa [regVal, QRegister.singleton_apply] using h1b (γ 0)
        have hv10 : regVal (QRegister.singleton (1 : Wire 2)) γ = (γ 1).val := by
          simpa [regVal, QRegister.singleton_apply] using h1b (γ 1)
        rw [hv1, hv0, hv10, pow_one, halfAdder_sum]
      · intro q hq
        have hq1 : q ≠ 1 := fun h ↦ hq ⟨0, by simpa [QRegister.singleton_apply] using h.symm⟩
        rw [writeNat_apply_of_not_mem _ _ _ _ hq, Function.update_of_ne hq1]
    have hw0 : rAT (0 : Wire 2) = rA 0 := by
      change (rA.concat rT hat) (Fin.castAdd 1 0) = rA 0; rw [QRegister.concat_apply_left]
    have hw1 : rAT (1 : Wire 2) = rT 0 := by
      change (rA.concat rT hat) (Fin.natAdd 1 0) = rT 0; rw [QRegister.concat_apply_right]
    rw [hU] at h1
    simpa only [gidneyAdd, hw0, hw1] using h1
  | k + 1, rA, rT, rAnc, hat, haan, htan => by
    let rAT := rA.concat rT hat
    let a0 := rA 0
    let t0 := rT 0
    let c0 := rAnc 0
    have hdisj : rAT.DisjointWires rAnc := disjoint_concat_left hat haan htan
    have hta : rAT.DisjointWires (QRegister.singleton c0) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply]; exact hdisj.ne i 0
    have htr : rAT.DisjointWires (tailReg rAnc) := tailReg_disjoint_right hdisj
    have har : (QRegister.singleton c0).DisjointWires (tailReg rAnc) :=
      QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]; exact (haan.ne j.succ 0).symm
    have hc0_tt : (QRegister.singleton c0).DisjointWires (tailReg rT) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]; exact (htan.ne j.succ 0).symm
    have hta_tt := tailReg_disjoint_right (tailReg_disjoint_left hat)
    have hta_tanc := tailReg_disjoint_right (tailReg_disjoint_left haan)
    have htt_tanc := tailReg_disjoint_right (tailReg_disjoint_left htan)
    have hIH := gidneyAddWithCarry_cleanSim v k c0 (tailReg rA) (tailReg rT) (tailReg rAnc)
      hc0_ta hc0_tt har hta_tt hta_tanc htt_tanc
    let rExt := rAT.concat (QRegister.singleton c0) hta
    have hdisj_ext : rExt.DisjointWires (tailReg rAnc) := disjoint_concat_left hta htr har
    let rEmbInner : QRegister (1 + (k + 1 + (k + 1))) ((k + 2 + (k + 2)) + 1) :=
      { wires :=
          { toFun := fun i ↦
              if h0 : i.val = 0 then
                Fin.natAdd (k + 2 + (k + 2)) 0
              else if ha : i.val < 1 + (k + 1) then
                Fin.castAdd 1 ⟨i.val, by omega⟩
              else
                Fin.castAdd 1 ⟨(k + 2) + (i.val - (k + 1)), by omega⟩
            inj' := by
              intro x y hxy
              have hv := congrArg Fin.val hxy
              by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
              · ext; omega
              · by_cases hya : y.val < 1 + (k + 1)
                · simp [hx0, hy0, hya] at hv; omega
                · simp [hx0, hy0, hya] at hv; omega
              · by_cases hxa : x.val < 1 + (k + 1)
                · simp [hx0, hy0, hxa] at hv; omega
                · simp [hx0, hy0, hxa] at hv; omega
              · by_cases hxa : x.val < 1 + (k + 1) <;> by_cases hya : y.val < 1 + (k + 1)
                · simp [hx0, hy0, hxa, hya] at hv; ext; omega
                · simp [hx0, hy0, hxa, hya] at hv; omega
                · simp [hx0, hy0, hxa, hya] at hv; omega
                · simp [hx0, hy0, hxa, hya] at hv; ext; omega } }
    have hcompInner : ∀ i,
        ((QRegister.singleton c0).concat ((tailReg rA).concat (tailReg rT) hta_tt)
          (disjoint_concat_right hta_tt hc0_ta hc0_tt)) i = rExt (rEmbInner i) := by
      intro idx
      refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_)) idx
      · cases Subsingleton.elim i0 0
        have h : rEmbInner (Fin.castAdd (k + 1 + (k + 1)) 0) =
            Fin.natAdd (k + 2 + (k + 2)) 0 := by
          apply Fin.ext
          change (Fin.natAdd (k + 2 + (k + 2)) 0 : Fin ((k + 2 + (k + 2)) + 1)).val = _
          rfl
        rw [h, QRegister.concat_apply_left, QRegister.singleton_apply]
        dsimp only [rExt]; rw [QRegister.concat_apply_right, QRegister.singleton_apply]
      · have h : rEmbInner (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)) =
            Fin.castAdd 1 (Fin.castAdd (k + 2) ia.succ) := by
          apply Fin.ext
          change (if h0 : (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val = 0 then
              (Fin.natAdd (k + 2 + (k + 2)) 0 : Fin ((k + 2 + (k + 2)) + 1))
            else if ha : (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val < 1 + (k + 1) then
              Fin.castAdd 1 ⟨(Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val, by omega⟩
            else
              Fin.castAdd 1 ⟨(k + 2) + ((Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val - (k + 1)),
                by omega⟩).val = _
          rw [dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
          simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_left, tailReg_apply]
        dsimp only [rExt, rAT]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
      · have h : rEmbInner (Fin.natAdd 1 (Fin.natAdd (k + 1) it)) =
            Fin.castAdd 1 (Fin.natAdd (k + 2) it.succ) := by
          apply Fin.ext
          change (if h0 : (Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val = 0 then
              (Fin.natAdd (k + 2 + (k + 2)) 0 : Fin ((k + 2 + (k + 2)) + 1))
            else if ha : (Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val < 1 + (k + 1) then
              Fin.castAdd 1 ⟨(Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val, by omega⟩
            else
              Fin.castAdd 1 ⟨(k + 2) + ((Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val - (k + 1)),
                by omega⟩).val = _
          rw [dite_eq_right (by simp [Fin.val_natAdd]),
            dite_eq_right (by simp [Fin.val_natAdd]; omega)]
          simp [Fin.val_natAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right, tailReg_apply]
        dsimp only [rExt, rAT]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
    have hInnerExt := CleanSim.ofSubTarget rEmbInner hcompInner hIH
    let idxA0 : Wire (k + 2 + (k + 2)) := Fin.castAdd (k + 2) 0
    let idxT0 : Wire (k + 2 + (k + 2)) := Fin.natAdd (k + 2) 0
    have hAT0 : idxA0 ≠ idxT0 := by simp [idxA0, idxT0, Fin.ext_iff]
    let C_at := (Circuit.CNOT idxA0 idxT0 hAT0).eval
    let U_mid := C_at * addUnitary (k + 2)
    have hw_a0 : rAT idxA0 = a0 := by
      dsimp only [rAT, idxA0, a0]; rw [QRegister.concat_apply_left]
    have hw_t0 : rAT idxT0 = t0 := by
      dsimp only [rAT, idxT0, t0]; rw [QRegister.concat_apply_right]
    have hBody_ket : ∀ β : BitAssignment n,
        (rExt.embedUnitary (rEmbInner.embedUnitary (addWithCarryUnitary (k + 1)))).1 *ᵥ ket β =
          ket (writeNat β (tailReg rT)
            (regVal (tailReg rT) β + regVal (tailReg rA) β + (β c0).val)) := by
      intro β
      have hEmb_eq : rExt.embedUnitary (rEmbInner.embedUnitary (addWithCarryUnitary (k + 1))) =
          ((QRegister.singleton c0).concat ((tailReg rA).concat (tailReg rT) hta_tt)
            (disjoint_concat_right hta_tt hc0_ta hc0_tt)).embedUnitary
              (addWithCarryUnitary (k + 1)) :=
        (embedUnitary_comp _ rExt rEmbInner hcompInner _).symm
      rw [hEmb_eq]
      exact ket_addWithCarryUnitary c0 (tailReg rA) (tailReg rT) hta_tt hc0_ta hc0_tt
        (disjoint_concat_right hta_tt hc0_ta hc0_tt) β
    have hEff_ket : ∀ β : BitAssignment n,
        (rAT.embedUnitary U_mid).1 *ᵥ ket β =
          ket (writeNat β (tailReg rT)
            (regVal (tailReg rT) β + regVal (tailReg rA) β + (β a0 * β t0).val)) := by
      intro β
      have hat0 : a0 ≠ t0 := hat.ne 0 0
      have hat_on : (Circuit.CNOT idxA0 idxT0 hAT0).onRegister rAT = Circuit.CNOT a0 t0 hat0 := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]
        ext j; fin_cases j
        · exact congrArg Fin.val hw_a0
        · exact congrArg Fin.val hw_t0
      have hat_ev : rAT.embedUnitary C_at = (Circuit.CNOT a0 t0 hat0).eval := by
        rw [← hat_on, Circuit.eval_onRegister]
      simp only [U_mid, QRegister.embedUnitary_mul, hat_ev, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec]
      rw [ket_addUnitary rA rT hat, ket_CNOT a0 t0 hat0]
      congr 1
      have hsplit : (regVal rT β + regVal rA β) % 2 ^ (k + 2) =
          (β t0 + β a0).val +
            2 * ((regVal (tailReg rT) β + regVal (tailReg rA) β + (β a0 * β t0).val) %
              2 ^ (k + 1)) := by
        have h := mod_pow_succ_add_split (k + 1) (β t0).val (β a0).val 0
          (regVal (tailReg rT) β) (regVal (tailReg rA) β)
        rw [regVal_succ rT β, regVal_succ rA β]
        have hlsb : ((β t0).val + (β a0).val + 0) % 2 = (β t0 + β a0).val := by
          rw [add_zero]; exact halfAdder_sum (β a0) (β t0)
        have hcar : ((β t0).val + (β a0).val + 0) / 2 = (β a0 * β t0).val := by
          rw [add_zero]; exact halfAdder_carry (β a0) (β t0)
        rw [add_zero] at h
        rw [hlsb, hcar] at h
        exact h
      set β1 := writeNat β rT (regVal rT β + regVal rA β)
      have hβ1_rT : regVal rT β1 = (β t0 + β a0).val +
          2 * ((regVal (tailReg rT) β + regVal (tailReg rA) β + (β a0 * β t0).val) %
            2 ^ (k + 1)) := by
        rw [regVal_writeNat, hsplit]
      have hβ1_t0 : β1 t0 = β t0 + β a0 := by
        apply ZMod.val_injective 2
        have h := congrArg (· % 2) ((regVal_succ rT β1).symm.trans hβ1_rT)
        have hlt : (β t0 + β a0).val < 2 := ZMod.val_lt _
        have hlt2 : (β1 t0).val < 2 := ZMod.val_lt _
        simpa [t0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2] using h
      have hβ1_tT : regVal (tailReg rT) β1 =
          (regVal (tailReg rT) β + regVal (tailReg rA) β + (β a0 * β t0).val) % 2 ^ (k + 1) := by
        have h := (regVal_succ rT β1).symm.trans hβ1_rT
        have hlt : (β t0 + β a0).val < 2 := ZMod.val_lt _
        have hlt2 : (β1 t0).val < 2 := ZMod.val_lt _
        dsimp only [t0] at hlt2; omega
      have hβ1_a0 : β1 a0 = β a0 := by
        dsimp only [β1, a0]; exact writeNat_apply_of_disjoint β rT rA hat.symm _ 0
      apply writeNat_eq_of_regVal_eq _ _ (tailReg rT)
      · rw [regVal_writeNat, regVal_update_disjoint _ _ (tailReg_disjoint_head rT), hβ1_tT]
      · intro q hq
        rw [writeNat_apply_of_not_mem _ _ _ _ hq]
        by_cases hqt : q = t0
        · subst hqt
          rw [Function.update_self, hβ1_t0, hβ1_a0, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [Function.update_of_ne hqt]
          have hqnotT : q ∉ Set.range rT.wires := by
            rintro ⟨j, rfl⟩
            cases j using Fin.cases with
            | zero => exact hqt rfl
            | succ j' => exact hq ⟨j', tailReg_apply rT j'⟩
          dsimp only [β1]; exact writeNat_apply_of_not_mem _ _ _ _ hqnotT
    have hconj := hconj_of_ket_perm rAT c0 hta idxA0 idxT0 hAT0 _ U_mid _ _
      hBody_ket hEff_ket
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)))
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        rw [hw_a0]; rintro ⟨j, hj⟩
        exact (hat.ne 0 j.succ) (by simpa [tailReg_apply] using hj.symm)))
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        rw [hw_t0]; rintro ⟨j, hj⟩
        exact rT.wires.injective.ne (Fin.succ_ne_zero j) (by simp [tailReg_apply, t0] at hj)))
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)))
      (fun β hanc ↦ by
        rw [hw_a0, hw_t0] at hanc
        rw [hanc,
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_tt),
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_ta),
          Function.update_of_ne (haan.ne 0 0), Function.update_of_ne (htan.ne 0 0)]
        funext w
        by_cases hwc : w = c0
        · subst hwc
          have hc0_not : c0 ∉ Set.range (tailReg rT).wires := by
            rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)
          rw [Function.update_self, writeNat_apply_of_not_mem _ _ _ _ hc0_not, Function.update_self]
        · rw [Function.update_of_ne hwc]
          by_cases hwt : w ∈ Set.range (tailReg rT).wires
          · rcases hwt with ⟨j, rfl⟩; simp only [writeNat, writeReg_apply_reg, a0, t0]
          · rw [writeNat_apply_of_not_mem _ _ _ _ hwt, writeNat_apply_of_not_mem _ _ _ _ hwt,
              Function.update_of_ne hwc])
    have hBr := CleanSim.andBracket v rAT c0 (tailReg rAnc) hta htr har idxA0 idxT0 hAT0
      hInnerExt hconj
    have hsub : ∀ i : Fin (1 + k), ∃ j : Fin (k + 1),
        ((QRegister.singleton c0).concat (tailReg rAnc) har) i = rAnc j := by
      intro i
      refine Fin.addCases
        (fun i0 ↦ ⟨0, by cases Subsingleton.elim i0 0
                         simp [c0, QRegister.concat_apply_left, QRegister.singleton_apply]⟩)
        (fun i1 ↦ ⟨i1.succ, by simp [QRegister.concat_apply_right, tailReg_apply]⟩) i
    have hBrAnc := CleanSim.ofSubScratch hdisj hsub hBr
    have hAT := CleanSim.ofCNOT (Var := Var) rAT rAnc hdisj idxA0 idxT0 hAT0
    have hFull := CleanSim.seq hdisj hBrAnc hAT
    have hC_inv : C_at * C_at = 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT, ket_CNOT]
      simp only [Function.update_self, Function.update_of_ne hAT0, Function.update_idem,
        add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
      change ket γ = (1 : Matrix _ _ ℂ) *ᵥ ket γ; rw [Matrix.one_mulVec]
    have hU_eq : C_at * U_mid = addUnitary (k + 2) := by
      dsimp only [U_mid]; rw [← mul_assoc, hC_inv, one_mul]
    rw [hU_eq] at hFull
    have hP_eq :
        ((andBracket v (rAT idxA0) (rAT idxT0) c0
            (rAT.wires.injective.ne hAT0) (hta.ne idxA0 0) (hta.ne idxT0 0)
            (gidneyAddWithCarry v k c0 (tailReg rA) (tailReg rT) (tailReg rAnc)
              hc0_ta hc0_tt har hta_tt hta_tanc htt_tanc)).seq
          (DynamicCircuit.circuit (Var := Var)
            (Circuit.CNOT (rAT idxA0) (rAT idxT0) (rAT.wires.injective.ne hAT0)))) =
        gidneyAdd v (k + 1) rA rT rAnc hat haan htan := by
      simp only [gidneyAdd, andBracket, hw_a0, hw_t0, a0, t0, c0]
    rwa [hP_eq] at hFull

/-- Helper: `xAll r` maps `regVal r β` to `2 ^ w - 1 - regVal r β` while leaving all other
wires untouched. -/
theorem ket_xAll_writeNat {w n : ℕ} (r : QRegister w n) (β : BitAssignment n) :
    (xAll r).eval.1 *ᵥ ket β = ket (writeNat β r (2 ^ w - 1 - regVal r β)) := by
  rw [ket_xAll]; congr 1
  apply writeNat_eq_of_regVal_eq _ _ r
  · rw [regVal_writeNat]
    have hflip := bitsVal_flip (fun i : Fin w ↦ β (r i))
    have hval : regVal r (writeReg β r (fun i ↦ β (r i) + 1)) =
        bitsVal (fun i : Fin w ↦ β (r i) + 1) := by
      unfold regVal; congr 1; funext i; exact writeReg_apply_reg ..
    rw [hval]
    have hlt : 2 ^ w - 1 - regVal r β < 2 ^ w := by
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega
    rw [Nat.mod_eq_of_lt hlt]
    dsimp only [regVal] at *; omega
  · intro q hq
    rw [writeReg_apply_of_not_mem _ _ _ _ hq, writeNat_apply_of_not_mem _ _ _ _ hq]

/-- Exact `CleanSim` proof for `gidneySub` (`4 * b` `T`, `0` `TOFF`, `b` clean ancillas). -/
theorem gidneySub_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (b : ℕ) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n)
    (hat : rA.DisjointWires rT) (haan : rA.DisjointWires rAnc) (htan : rT.DisjointWires rAnc) :
    CleanSim (rA.concat rT hat) rAnc (subUnitary (b + 1))
      (gidneySub v b rA rT rAnc hat haan htan) := by
  let rAT := rA.concat rT hat
  have hdisj : rAT.DisjointWires rAnc := disjoint_concat_left hat haan htan
  let rT_emb : QRegister (b + 1) ((b + 1) + (b + 1)) :=
    { wires := ⟨fun i ↦ Fin.natAdd (b + 1) i, fun i j h ↦ by
        ext; have := congrArg Fin.val h; simp at this; exact this⟩ }
  have hxT_eq : (xAll rT).eval = rAT.embedUnitary (xAll rT_emb).eval := by
    have hcomp : (xAll rT_emb).onRegister rAT = xAll rT := by
      have hlist : ∀ (l : List (Fin (b + 1))),
          ((l.map fun i ↦ Circuit.X (rT_emb i)).foldr (· ;;ᶜ ·) .identity).onRegister rAT =
            (l.map fun i ↦ Circuit.X (rT i)).foldr (· ;;ᶜ ·) .identity := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.foldr_cons, Circuit.onRegister_seq, ih]
          congr 1
          simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
            heq_eq_eq, true_and]
          ext j; fin_cases j
          exact congrArg Fin.val (by
            change rAT (Fin.natAdd (b + 1) a) = rT a
            dsimp only [rAT]; rw [QRegister.concat_apply_right])
      have h := hlist (List.finRange (b + 1))
      have heq_l : List.ofFn (fun i : Fin (b + 1) ↦ Circuit.X (rT_emb i)) =
          (List.finRange (b + 1)).map (fun i ↦ Circuit.X (rT_emb i)) := by
        rw [List.ofFn_eq_map]
      have heq_r : List.ofFn (fun i : Fin (b + 1) ↦ Circuit.X (rT i)) =
          (List.finRange (b + 1)).map (fun i ↦ Circuit.X (rT i)) := by
        rw [List.ofFn_eq_map]
      unfold xAll; rw [heq_l, heq_r]; exact h
    rw [← hcomp, Circuit.eval_onRegister]
  have hx : CleanSim rAT rAnc (xAll rT_emb).eval (DynamicCircuit.circuit (Var := Var) (xAll rT)) :=
    CleanSim.ofCircuit_eq rAT rAnc hdisj (xAll rT) _ (congrArg Subtype.val hxT_eq)
  have hadd := gidneyAdd_cleanSim v b rA rT rAnc hat haan htan
  have hseq := CleanSim.seq hdisj hx (CleanSim.seq hdisj hadd hx)
  have hU : ((xAll rT_emb).eval * addUnitary (b + 1)) * (xAll rT_emb).eval =
      subUnitary (b + 1) := by
    exact Subtype.ext <| by
      -- Direct ket extensionality on `2 ^ ((b + 1) + (b + 1))`
      let rA0 : QRegister (b + 1) ((b + 1) + (b + 1)) :=
        QRegister.block 0 (b + 1) (by omega)
      let rT0 : QRegister (b + 1) ((b + 1) + (b + 1)) :=
        QRegister.block (b + 1) (b + 1) le_rfl
      have hdisj0 : rA0.DisjointWires rT0 := by
        rw [QRegister.disjoint_iff]; intro i j h
        have := congrArg Fin.val h
        change 0 + i.val = (b + 1) + j.val at this; omega
      have hrw : rA0.concat rT0 hdisj0 = QRegister.whole ((b + 1) + (b + 1)) := by
        ext i; refine Fin.addCases (fun i1 ↦ ?_) (fun i2 ↦ ?_) i
        · exact congrArg Fin.val (by
            rw [QRegister.concat_apply_left]; ext; change 0 + i1.val = i1.val; omega)
        · exact congrArg Fin.val (by
            rw [QRegister.concat_apply_right]; ext; change (b + 1) + i2.val = (b + 1) + i2.val; rfl)
      have hx0 : (xAll rT0).eval = (xAll rT_emb).eval := by
        have hlist : ∀ (l : List (Fin (b + 1))),
            (l.map fun i ↦ Circuit.X (rT0 i)).foldr (· ;;ᶜ ·) .identity =
              (l.map fun i ↦ Circuit.X (rT_emb i)).foldr (· ;;ᶜ ·) .identity := by
          intro l; induction l with
          | nil => rfl
          | cons a l ih =>
            simp only [List.map_cons, List.foldr_cons, ih]
            have : rT0 a = rT_emb a := by
              ext; change (b + 1) + a.val = (b + 1) + a.val; rfl
            rw [this]
        have h := hlist (List.finRange (b + 1))
        exact congrArg Circuit.eval (by unfold xAll; rw [List.ofFn_eq_map, List.ofFn_eq_map]; exact h)
      apply matrix_ext_ket; intro γ
      rw [← hx0, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have ha0 := ket_addUnitary rA0 rT0 hdisj0
      have hs0 := ket_subUnitary rA0 rT0 hdisj0
      rw [hrw, QRegister.whole_embedUnitary] at ha0 hs0
      rw [ket_xAll_writeNat, ha0, ket_xAll_writeNat, hs0]
      congr 1
      have hvalA : regVal rA0 (writeNat γ rT0 (2 ^ (b + 1) - 1 - regVal rT0 γ)) = regVal rA0 γ :=
        regVal_writeNat_of_disjoint γ rT0 rA0 hdisj0.symm _
      have hvalT1 : regVal rT0 (writeNat γ rT0 (2 ^ (b + 1) - 1 - regVal rT0 γ)) =
          2 ^ (b + 1) - 1 - regVal rT0 γ := by
        rw [regVal_writeNat, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := b + 1); omega)]
      have hvalT2 : regVal rT0 (writeNat (writeNat γ rT0 (2 ^ (b + 1) - 1 - regVal rT0 γ)) rT0
          (2 ^ (b + 1) - 1 - regVal rT0 γ + regVal rA0 γ)) =
          (2 ^ (b + 1) - 1 - regVal rT0 γ + regVal rA0 γ) % 2 ^ (b + 1) := regVal_writeNat ..
      rw [hvalA, hvalT1, hvalT2]
      apply writeNat_eq_of_regVal_eq _ _ rT0
      · rw [regVal_writeNat, regVal_writeNat]
        set t := regVal rT0 γ; set a := regVal rA0 γ; set M := 2 ^ (b + 1)
        have ht : t < M := regVal_lt rT0 γ
        have ha : a < M := regVal_lt rA0 γ
        by_cases hle : a ≤ t
        · have h1 : (M - 1 - t + a) % M = M - 1 - (t - a) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : (t + (M - a)) % M = t - a := by
            calc (t + (M - a)) % M = ((t - a) + 1 * M) % M := by congr 1; omega
              _ = (t - a) % M := Nat.add_mul_mod_self_right ..
              _ = t - a := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2, Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : (M - 1 - t + a) % M = a - t - 1 := by
            calc (M - 1 - t + a) % M = ((a - t - 1) + 1 * M) % M := by congr 1; omega
              _ = (a - t - 1) % M := Nat.add_mul_mod_self_right ..
              _ = a - t - 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (t + (M - a)) % M = M - (a - t) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, h2, Nat.mod_eq_of_lt (by omega)]; omega
      · intro q hq
        simp only [writeNat_apply_of_not_mem _ _ _ _ hq]
  have hseq' : CleanSim rAT rAnc ((xAll rT_emb).eval * addUnitary (b + 1) * (xAll rT_emb).eval)
      (gidneySub v b rA rT rAnc hat haan htan) := by
    simpa [gidneySub, mul_assoc] using hseq
  rwa [hU] at hseq'

/-! ## Section 2: Catalytic Phase-Gradient Kickback (`4 * b` `T`, `0` `TOFF`) -/

/-- Exact diagonal phase unitary multiplying `|β⟩` by `exp (2πi * regVal rAng β / 2^w)`. -/
noncomputable def phaseKickUnitary {w : ℕ} : Unitary (2 ^ w) :=
  ⟨Matrix.diagonal (fun k : Fin (2 ^ w) ↦
      Complex.exp ((2 * π * Complex.I * (k.val : ℂ)) / (2 ^ w : ℂ))), by
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · have hconj :
            star (Complex.exp ((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ))) =
              Complex.exp (-((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp [map_div₀, map_mul, map_ofNat]; ring
        change star (Complex.exp ((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ))) *
          Complex.exp ((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ)) = 1
        rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      · rfl
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · have hconj :
            star (Complex.exp ((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ))) =
              Complex.exp (-((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp [map_div₀, map_mul, map_ofNat]; ring
        change Complex.exp ((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ)) *
          star (Complex.exp ((2 * π * Complex.I * (i.val : ℂ)) / (2 ^ w : ℂ))) = 1
        rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      · rfl⟩

/-- Exact catalytic action of `gidneyAdd` on `(rAng, rCat)`:
`|a⟩ |0⟩ |φ_{b+1}⟩ ↦ e^{2πi a / 2^{b+1}} |a⟩ |0⟩ |φ_{b+1}⟩` using `4 * b` `T`, `0` `TOFF`,
and `b` clean scratch ancillas! -/
theorem phaseGradAdd_cat {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (b : ℕ) (rAng rCat : QRegister (b + 1) n) (rAnc : QRegister b n)
    (hsc : rAnc.DisjointWires rCat)
    (hdisj : rAng.DisjointWires (rAnc.concat rCat hsc)) :
    RealizesCatalyticSubroutine rAng rAnc rCat hsc hdisj (phaseKickUnitary (w := b + 1))
      (gidneyAdd v b rAng rCat rAnc
        (by rw [QRegister.disjoint_iff]; intro i j
            simpa [QRegister.concat_apply_right] using hdisj.ne i (Fin.natAdd b j))
        (by rw [QRegister.disjoint_iff]; intro i j
            simpa [QRegister.concat_apply_left] using hdisj.ne i (Fin.castAdd (b + 1) j))
        hsc.symm).compile := by
  have hac : rAng.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.concat_apply_right] using hdisj.ne i (Fin.natAdd b j)
  have haan : rAng.DisjointWires rAnc := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.concat_apply_left] using hdisj.ne i (Fin.castAdd (b + 1) j)
  apply CleanSim.toRealizesCatalyticSubroutine hsc hdisj hac
    (gidneyAdd_cleanSim v b rAng rCat rAnc hac haan hsc.symm)
  intro V hV
  -- Prove exact matrix equality column-by-column on every computational basis ket `|β⟩`!
  apply matrix_ext_ket
  intro β
  have hP0 : rCat.basisOutcomeProjector 0 *ᵥ ket β =
      if regVal rCat β = 0 then ket β else 0 := by
    have hext : rCat.extractIndex ((basisBits n).symm β) = 0 ↔ regVal rCat β = 0 := by
      rw [extractIndex_eq_zero_iff]
      constructor
      · intro h
        have : (fun i ↦ β (rCat i)) = basisBits (b + 1) 0 := by
          funext i; simpa [basisBits_zero] using h i
        rw [regVal, this, bitsVal_basisBits]; rfl
      · intro h i
        have hval := basisBits_val_eq_div_mod (fun j ↦ β (rCat j)) i
        dsimp only [regVal] at h; rw [h] at hval
        exact ZMod.val_injective 2 (by simpa using hval)
    rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
    by_cases h : regVal rCat β = 0
    · simp [h, hext.mpr h]
    · simp [h, mt hext.mp h]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0]
  by_cases h0 : regVal rCat β = 0
  · simp only [h0, ↓reduceIte]
    have hV_ket : (rCat.embedUnitary V).1 *ᵥ ket β =
        ∑ k : Fin (2 ^ (b + 1)), phaseGradientState (b + 1) k •
          ket (writeNat β rCat k.val) := by
      rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
      have hloc : localIdx rCat β = 0 := by
        ext; exact h0
      rw [hloc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hV k]; congr 1; simp [writeNat, Nat.mod_eq_of_lt k.isLt]
    -- LHS: apply `addUnitary` to each `|writeNat β rCat k⟩`, reindex by `modAddPerm`!
    rw [hV_ket, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, ket_addUnitary]
    have hLHS :
        ∑ k : Fin (2 ^ (b + 1)),
          phaseGradientState (b + 1) k •
            ket (writeNat (writeNat β rCat k.val) rCat
              (regVal rCat (writeNat β rCat k.val) +
                regVal rAng (writeNat β rCat k.val))) =
        Complex.exp ((2 * π * Complex.I * (regVal rAng β : ℂ)) / (2 ^ (b + 1) : ℂ)) •
          ∑ k : Fin (2 ^ (b + 1)), phaseGradientState (b + 1) k •
            ket (writeNat β rCat k.val) := by
      have hterm : ∀ k : Fin (2 ^ (b + 1)),
          writeNat (writeNat β rCat k.val) rCat
            (regVal rCat (writeNat β rCat k.val) + regVal rAng (writeNat β rCat k.val)) =
          writeNat β rCat ((modAddPerm (b + 1) (regVal rAng β) k).val) := by
        intro k
        rw [regVal_writeNat, Nat.mod_eq_of_lt k.isLt,
          regVal_writeNat_of_disjoint β rCat rAng hac.symm]
        funext q
        by_cases hq : q ∈ Set.range rCat.wires
        · rcases hq with ⟨i, rfl⟩
          simp [writeNat, writeReg_apply_reg, modAddPerm]
        · simp [writeNat_apply_of_not_mem _ _ _ _ hq]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (modAddPerm (b + 1) (regVal rAng β)).symm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Equiv.apply_symm_apply, phaseGradientState_modSub, smul_smul]
    rw [hLHS]
    -- RHS: `rAng.embedUnitary phaseKickUnitary` multiplies `|β⟩` by `exp (2πi * regVal rAng β / 2^(b+1))`!
    have hR : (rAng.embedUnitary (phaseKickUnitary (w := b + 1))).1 *ᵥ ket β =
        Complex.exp ((2 * π * Complex.I * (regVal rAng β : ℂ)) / (2 ^ (b + 1) : ℂ)) • ket β := by
      rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
      rw [Finset.sum_eq_single (localIdx rAng β)]
      · simp only [phaseKickUnitary, Matrix.diagonal_apply_eq]
        congr 2
        funext q
        by_cases hq : q ∈ Set.range rAng.wires
        · rcases hq with ⟨i, rfl⟩
          rw [writeReg_apply_reg]; simp [localIdx]
        · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
      · intro j _ hj
        simp [phaseKickUnitary, Matrix.diagonal_apply_ne _ hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hR, Matrix.mulVec_smul, hV_ket]
  · simp [h0]

end QuantumComputation.THC
