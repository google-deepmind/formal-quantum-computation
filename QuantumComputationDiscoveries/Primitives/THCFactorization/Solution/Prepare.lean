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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.CatalystCombinators
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareData
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwapFinal
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Select
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeFull

/-!
# Exact Zero-`sorry` `PREPARE` & `PREPARE†` for THC

Implements:
1. `cmpLtConstDyn` (`4 * w` `T`, `0` `TOFF`): flips `flag` iff `bitsVal rA < c`.
2. `mcAndCompute` / `mcAndUncompute` (`4 * (w - 1)` `T`, `0` `TOFF`): exact AND-ladder
   computing `∏_i x_i` into `rAnc[w - 1]`.
3. `prepAADyn` & `prepAAInvDyn`: exact 1-step phase-gradient amplitude amplification
   preparing the non-dyadic uniform superposition over `0 ≤ i < d` with success probability
   `p_ok ≥ 1 - (2π / 2^bCat)²` (`PrepareAA`).
4. `aliasWord`: compressed `(nF + aleph + 2)`-bit flat Vose alias ROM entry
   `(keep, alt, sign, altSign)`.
5. `thcPrepareDyn` & `thcPrepareInvDyn`: full state preparation and exact inverse.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Constant Comparator `cmpLtConstDyn` (`4 * w` `T`, `0` `TOFF`) -/

/-- Exact dynamic circuit flipping `flag` iff `bitsVal rA < c` (`4 * w` `T`, `0` `TOFF`,
clean scratch `rConst ⊕ rAnc`, both width `w`). -/
def cmpLtConstDyn {Var : Type} {w n : ℕ} (v : Var) (c : ℕ)
    (rA rConst rAnc : QRegister w n) (flag : Wire n)
    (hac : rA.DisjointWires rConst) (haa : rA.DisjointWires rAnc)
    (haf : rA.DisjointWires (QRegister.singleton flag))
    (hca : rConst.DisjointWires rAnc)
    (hcf : rConst.DisjointWires (QRegister.singleton flag))
    (hanf : rAnc.DisjointWires (QRegister.singleton flag)) : DynamicCircuit Var n :=
  let loadC := xorConstCirc rConst c
  .seq (.circuit loadC)
    (.seq (cmpLt v w rA rConst rAnc flag hac haa haf hca hcf hanf)
      (.circuit loadC))

theorem count_T_cmpLtConstDyn {Var : Type} {w n : ℕ} (v : Var) (c : ℕ)
    (rA rConst rAnc : QRegister w n) (flag : Wire n) hac haa haf hca hcf hanf :
    (cmpLtConstDyn (Var := Var) v c rA rConst rAnc flag hac haa haf hca hcf hanf).count
      PrimitiveGate.T = 4 * w := by
  simp only [cmpLtConstDyn, DynamicCircuit.count,
    count_xorConstCirc rConst c PrimitiveGate.T (fun _ ↦ by simp),
    count_T_cmpLt]
  omega

theorem count_TOFF_cmpLtConstDyn {Var : Type} {w n : ℕ} (v : Var) (c : ℕ)
    (rA rConst rAnc : QRegister w n) (flag : Wire n) hac haa haf hca hcf hanf :
    (cmpLtConstDyn (Var := Var) v c rA rConst rAnc flag hac haa haf hca hcf hanf).count
      PrimitiveGate.TOFF = 0 := by
  simp [cmpLtConstDyn, count_xorConstCirc rConst c PrimitiveGate.TOFF (fun _ ↦ by simp),
    count_TOFF_cmpLt]

/-- Exact unitary flipping `flag` iff `bitsVal rA < c % 2^w`. -/
noncomputable def cmpLtConstUnitary (w c : ℕ) : Unitary (2 ^ (w + 1)) :=
  let fn (γ : BitAssignment (w + 1)) : BitAssignment (w + 1) :=
    let aVal := bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i))
    Function.update γ (Fin.natAdd w 0) (γ (Fin.natAdd w 0) + if aVal < c % 2 ^ w then 1 else 0)
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    dsimp only [fn]
    have hne : ∀ i : Fin w, Fin.castAdd 1 i ≠ Fin.natAdd w 0 := by
      intro i h; have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp_rw [Function.update_of_ne (hne _), Function.update_self, Function.update_idem,
      add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
  bitPermUnitary ⟨fn, fn, hinv, hinv⟩

/-- Exact `CleanSim` for `cmpLtConstDyn` (`4 * w` `T`, `0` `TOFF`, `0` error). -/
theorem cmpLtConstDyn_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var) (c : ℕ)
    (rA rConst rAnc : QRegister w n) (flag : Wire n)
    (hac : rA.DisjointWires rConst) (haa : rA.DisjointWires rAnc)
    (haf : rA.DisjointWires (QRegister.singleton flag))
    (hca : rConst.DisjointWires rAnc)
    (hcf : rConst.DisjointWires (QRegister.singleton flag))
    (hanf : rAnc.DisjointWires (QRegister.singleton flag)) :
    CleanSim (rA.concat (QRegister.singleton flag) haf) (rConst.concat rAnc hca)
      (cmpLtConstUnitary w c)
      (cmpLtConstDyn (Var := Var) v c rA rConst rAnc flag hac haa haf hca hcf hanf) := by
  let rAF := rA.concat (QRegister.singleton flag) haf
  let rBase := rAF.concat rConst (disjoint_concat_left haf hac hcf.symm)
  have h_af_c : rAF.DisjointWires rConst := disjoint_concat_left haf hac hcf.symm
  have h_af_a : rAF.DisjointWires rAnc := disjoint_concat_left haf haa hanf.symm
  have h_b_a : rBase.DisjointWires rAnc := disjoint_concat_left h_af_c h_af_a hca
  -- `xorConstCirc` permutation on `rBase`
  let fnX (γ : BitAssignment ((w + 1) + w)) : BitAssignment ((w + 1) + w) :=
    fun idx ↦
      if h : w + 1 ≤ idx.val then
        γ idx + ((c.testBit (idx.val - (w + 1))).toNat : ZMod 2)
      else γ idx
  have hX_inv : ∀ γ, fnX (fnX γ) = γ := fun γ ↦ by
    funext idx; dsimp only [fnX]
    by_cases h : w + 1 ≤ idx.val
    · rw [dif_pos h, dif_pos h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [dif_neg h, dif_neg h]
  let πX : Equiv.Perm (BitAssignment ((w + 1) + w)) := ⟨fnX, fnX, hX_inv, hX_inv⟩
  have hX_cs : CleanSim rBase rAnc (bitPermUnitary πX) (.circuit (Var := Var) (xorConstCirc rConst c)) := by
    refine CleanSim.ofCircuit_eq rBase rAnc h_b_a _ _ (matrix_ext_ket fun β ↦ ?_)
    unfold xorConstCirc
    rw [ket_xorConstCirc_aux rConst c (List.finRange w) β (List.nodup_finRange w),
      embedUnitary_bitPermUnitary_mulVec_ket]
    congr 1; funext q
    by_cases hqc : q ∈ Set.range rConst.wires
    · rcases hqc with ⟨i, rfl⟩
      have hi : rConst i = rBase (Fin.natAdd (w + 1) i) := (QRegister.concat_apply_right ..).symm
      rw [hi, writeReg_apply_reg]; dsimp only [πX, Equiv.coe_fn_mk, fnX]
      rw [dif_pos (by simp [Fin.val_natAdd])]
      have hsub : (Fin.natAdd (w + 1) i).val - (w + 1) = i.val := by simp [Fin.val_natAdd]
      rw [hsub]
      by_cases ht : c.testBit i.val = true
      · rw [ite_eq_left ⟨i, List.mem_finRange i, hi, ht⟩, ht]; simp [Bool.toNat_true]
      · have hno : ¬∃ j ∈ List.finRange w, rConst j = rBase (Fin.natAdd (w + 1) i) ∧ c.testBit j.val = true := by
          rintro ⟨j, _, hj, hjt⟩
          have heq : j = i := rConst.wires.injective (hj.trans hi.symm)
          exact ht (heq ▸ hjt)
        rw [ite_eq_right hno, show c.testBit i.val = false by cases h : c.testBit i.val <;> simp_all]
        simp [Bool.toNat_false]
    · have hno : ¬∃ j ∈ List.finRange w, rConst j = q ∧ c.testBit j.val = true := by
        rintro ⟨j, _, hj, _⟩; exact hqc ⟨j, hj⟩
      rw [ite_eq_right hno]
      by_cases hqb : q ∈ Set.range rBase.wires
      · rcases hqb with ⟨idx, rfl⟩; rw [writeReg_apply_reg]
        dsimp only [πX, Equiv.coe_fn_mk, fnX]
        by_cases h : w + 1 ≤ idx.val
        · exfalso; refine hqc ⟨⟨idx.val - (w + 1), by have := idx.isLt; omega⟩, ?_⟩
          have hi : idx = Fin.natAdd (w + 1) ⟨idx.val - (w + 1), by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          exact (QRegister.concat_apply_right rAF rConst _ ⟨idx.val - (w + 1), by have := idx.isLt; omega⟩).symm.trans
            (congrArg rBase.wires hi.symm)
        · rw [dif_neg h]
      · exact (writeReg_apply_of_not_mem _ _ _ _ hqb).symm
  -- Lift `cmpLt` onto `rBase` with scratch `rAnc`
  let rEmbCmp : QRegister (w + (w + 1)) ((w + 1) + w) :=
    { wires := ⟨fun idx ↦
        if h0 : idx.val < w then Fin.castAdd w (Fin.castAdd 1 ⟨idx.val, h0⟩)
        else if h1 : idx.val < w + w then Fin.natAdd (w + 1) ⟨idx.val - w, by omega⟩
        else Fin.castAdd w (Fin.natAdd w 0),
        fun x y hxy ↦ by
          by_cases hx0 : x.val < w <;> by_cases hy0 : y.val < w
          · simp only [dif_pos hx0, dif_pos hy0] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext hv
          · simp only [dif_pos hx0, dif_neg hy0] at hxy; split_ifs at hxy <;>
              (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
          · simp only [dif_neg hx0, dif_pos hy0] at hxy; split_ifs at hxy <;>
              (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
          · by_cases hx1 : x.val < w + w <;> by_cases hy1 : y.val < w + w
            · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
            · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · have := x.isLt; have := y.isLt; exact Fin.ext (by omega)⟩ }
  have hcompCmp : ∀ idx,
      (rA.concat (rConst.concat (QRegister.singleton flag) hcf)
        (disjoint_concat_right hcf hac haf)) idx = rBase (rEmbCmp idx) := fun idx ↦ by
    by_cases h0 : idx.val < w
    · have hi : idx = Fin.castAdd (w + 1) ⟨idx.val, h0⟩ := Fin.ext (by simp [Fin.val_castAdd])
      rw [hi, QRegister.concat_apply_left]
      change rA ⟨idx.val, h0⟩ = rBase (if h : _ < w then _ else _)
      rw [dite_eq_left (by simp [Fin.val_castAdd]; exact h0),
        QRegister.concat_apply_left, QRegister.concat_apply_left]
      exact congrArg rA.wires (Fin.ext (by simp [Fin.val_castAdd]))
    · by_cases h1 : idx.val < w + w
      · have hi : idx = Fin.natAdd w (Fin.castAdd 1 ⟨idx.val - w, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_left]
        change rConst ⟨idx.val - w, by omega⟩ = rBase (if h : _ < w then _ else if h' : _ < w + w then _ else _)
        rw [dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]),
          dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega),
          QRegister.concat_apply_right]
        exact congrArg rConst.wires (Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]))
      · have hi : idx = Fin.natAdd w (Fin.natAdd w 0) :=
          Fin.ext (by have := idx.isLt; simp [Fin.val_natAdd]; omega)
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_right]
        change flag = rBase (if h : _ < w then _ else if h' : _ < w + w then _ else _)
        rw [dif_neg (by simp [Fin.val_natAdd]), dif_neg (by simp [Fin.val_natAdd]),
          QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
  have hcmp_cs := CleanSim.ofSubTarget rEmbCmp hcompCmp
    (cmpLt_cleanSim (Var := Var) v w rA rConst rAnc flag hac haa haf hca hcf hanf)
  have hseq := CleanSim.seq h_b_a hX_cs (CleanSim.seq h_b_a hcmp_cs hX_cs)
  -- Drop `rConst` cleanly using `CleanSim.dropAnc`!
  refine CleanSim.dropAnc rAF rConst rAnc h_af_c h_af_a hca
    _ (cmpLtConstUnitary w c) _ hseq ?_
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
    Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [embedUnitary_bitPermUnitary_mulVec_ket rBase πX β]
  have hU_c : rBase.embedUnitary (rEmbCmp.embedUnitary (cmpLtUnitary w)) =
      (regComp rBase rEmbCmp).embedUnitary (cmpLtUnitary w) :=
    (embedUnitary_regComp rBase rEmbCmp (cmpLtUnitary w)).symm
  rw [hU_c, cmpLtUnitary, embedUnitary_bitPermUnitary_mulVec_ket (regComp rBase rEmbCmp) _ _]
  rw [embedUnitary_bitPermUnitary_mulVec_ket rBase πX _]
  set rC := regComp rBase rEmbCmp
  set β1 := writeReg β rBase (πX fun a ↦ β (rBase a))
  set β2 := writeReg β1 rC (cmpLtFun w fun a ↦ β1 (rC a))
  set β3 := writeReg β2 rBase (πX fun a ↦ β2 (rBase a))
  have hc_pres : ∀ i : Fin w, β3 (rConst i) = β (rConst i) := fun i ↦ by
    have hi : rConst i = rBase (Fin.natAdd (w + 1) i) := (QRegister.concat_apply_right ..).symm
    have hiC : rConst i = rC (Fin.natAdd w (Fin.castAdd 1 i)) := by
      have h := (hcompCmp (Fin.natAdd w (Fin.castAdd 1 i))).symm
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left] at h
      exact h.symm
    have h2 : β2 (rConst i) = β1 (rConst i) := by
      rw [hiC]; dsimp only [β2]; rw [writeReg_apply_reg]
      change (if h : _ = Fin.natAdd w (Fin.natAdd w 0) then _ else _) = _
      rw [dite_eq_right (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega)]
    rw [hi]; dsimp only [β3]; rw [writeReg_apply_reg]
    dsimp only [πX, Equiv.coe_fn_mk, fnX]; rw [dite_eq_left (by simp [Fin.val_natAdd]), ← hi, h2, hi]
    dsimp only [β1]; rw [writeReg_apply_reg]
    dsimp only [πX, Equiv.coe_fn_mk, fnX]; rw [dite_eq_left (by simp [Fin.val_natAdd])]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [ket_basisOutcomeProjector_zero, ket_basisOutcomeProjector_zero]
  by_cases hc0 : ∀ i : Fin w, β (rConst i) = 0
  · rw [ite_eq_left (fun i ↦ by have hp := hc_pres i; rw [hc0 i] at hp; exact hp), ite_eq_left hc0]
    rw [cmpLtConstUnitary, embedUnitary_bitPermUnitary_mulVec_ket rAF _ β]
    congr 1; funext q
    have ha_val : bitsVal (fun i : Fin w ↦ β1 (rC (Fin.castAdd (w + 1) i))) =
        bitsVal (fun i : Fin w ↦ β (rA i)) := by
      congr 1; funext i
      have hri : rC (Fin.castAdd (w + 1) i) = rBase (Fin.castAdd w (Fin.castAdd 1 i)) := by
        dsimp only [rC]; change rBase (rEmbCmp (Fin.castAdd (w + 1) i)) = _
        have hidx : rEmbCmp (Fin.castAdd (w + 1) i) = Fin.castAdd w (Fin.castAdd 1 i) := by
          change (if h0 : (Fin.castAdd (w + 1) i).val < w then _ else _) = _
          rw [dite_eq_left (by simp [Fin.val_castAdd, i.isLt])]; rfl
        exact congrArg rBase.wires hidx
      rw [hri]; dsimp only [β1]; rw [writeReg_apply_reg]
      dsimp only [πX, Equiv.coe_fn_mk, fnX]
      rw [dite_eq_right (by simp [Fin.val_castAdd]), QRegister.concat_apply_left, QRegister.concat_apply_left]
    have hb_val : bitsVal (fun i : Fin w ↦ β1 (rC (Fin.natAdd w (Fin.castAdd 1 i)))) = c % 2 ^ w := by
      have hbits : (fun i : Fin w ↦ β1 (rC (Fin.natAdd w (Fin.castAdd 1 i)))) =
          basisBits w ⟨c % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ := funext fun i ↦ by
        have hri : rC (Fin.natAdd w (Fin.castAdd 1 i)) = rBase (Fin.natAdd (w + 1) i) := by
          dsimp only [rC]; change rBase (rEmbCmp (Fin.natAdd w (Fin.castAdd 1 i))) = _
          have hidx : rEmbCmp (Fin.natAdd w (Fin.castAdd 1 i)) = Fin.natAdd (w + 1) i := by
            change (if h0 : (Fin.natAdd w (Fin.castAdd 1 i)).val < w then _
                    else if h1 : (Fin.natAdd w (Fin.castAdd 1 i)).val < w + w then _ else _) = _
            have h0' : ¬((Fin.natAdd w (Fin.castAdd 1 i)).val < w) := by simp [Fin.val_natAdd]
            have h1' : (Fin.natAdd w (Fin.castAdd 1 i)).val < w + w := by
              simp [Fin.val_natAdd, Fin.val_castAdd, i.isLt]
            rw [dite_eq_right h0', dite_eq_left h1']
            exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
          exact congrArg rBase.wires hidx
        rw [hri]; dsimp only [β1]; rw [writeReg_apply_reg]
        dsimp only [πX, Equiv.coe_fn_mk, fnX]
        rw [dite_eq_left (by simp [Fin.val_natAdd]), QRegister.concat_apply_right, hc0 i, zero_add]
        have hsub : (Fin.natAdd (w + 1) i).val - (w + 1) = i.val := by simp [Fin.val_natAdd]
        rw [hsub]; apply ZMod.val_injective 2
        rw [basisBits_eq_div_mod]
        have ht := (Nat.testBit_eq_decide_div_mod_eq (x := c % 2 ^ w) (i := i.val)).symm
        simp only [Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and] at ht
        cases hb : c.testBit i.val
        · rw [hb] at ht; have h0 : (c % 2 ^ w) / 2 ^ i.val % 2 = 0 := by
            have := of_decide_eq_false ht; omega
          simp [h0]
        · rw [hb] at ht; have h1 : (c % 2 ^ w) / 2 ^ i.val % 2 = 1 := of_decide_eq_true ht
          simp [h1]
      rw [hbits]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits w) _)
    by_cases hqf : q = flag
    · subst hqf
      have hfB : q = rBase (Fin.castAdd w (Fin.natAdd w 0)) := by
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
      have hfC : q = rC (Fin.natAdd w (Fin.natAdd w 0)) := by
        change q = rBase (rEmbCmp (Fin.natAdd w (Fin.natAdd w 0)))
        rw [hfB]; congr 1
        change _ = (if h0 : _ then _ else if h1 : _ then _ else _)
        rw [dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd])]
      have hfAF : q = rAF (Fin.natAdd w 0) :=
        (QRegister.concat_apply_right rA (QRegister.singleton q) haf 0).symm
      rw [hfB]; dsimp only [β3]; rw [writeReg_apply_reg]
      dsimp only [πX, Equiv.coe_fn_mk, fnX]
      rw [dite_eq_right (by simp [Fin.val_castAdd, Fin.val_natAdd]), ← hfB, hfC]
      rw [writeReg_apply_reg]
      simp only [cmpLtFun, Function.update_self, ha_val, hb_val]
      have hf1 : β1 q = β q := by
        rw [hfB]; dsimp only [β1]; rw [writeReg_apply_reg]
        dsimp only [πX, Equiv.coe_fn_mk, fnX]
        rw [dite_eq_right (by simp [Fin.val_castAdd, Fin.val_natAdd]), ← hfB]
      rw [← hfC, hf1, hfAF, writeReg_apply_reg]
      simp only [Equiv.coe_fn_mk, Function.update_self]
      have hbv : (bitsVal fun i ↦ β (rA.wires i)) = (bitsVal fun i ↦ β (rAF.wires (Fin.castAdd 1 i))) :=
        congrArg bitsVal (funext fun i ↦ by rw [QRegister.concat_apply_left])
      rw [hbv]
    · by_cases hqa : q ∈ Set.range rA.wires
      · rcases hqa with ⟨i, rfl⟩
        have hiB : rA i = rBase (Fin.castAdd w (Fin.castAdd 1 i)) := by
          rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
        have hiC : rA i = rC (Fin.castAdd (w + 1) i) := by
          dsimp only [rC]; change rA i = rBase (rEmbCmp (Fin.castAdd (w + 1) i))
          have hidx : rEmbCmp (Fin.castAdd (w + 1) i) = Fin.castAdd w (Fin.castAdd 1 i) := by
            change (if h0 : (Fin.castAdd (w + 1) i).val < w then _ else _) = _
            rw [dite_eq_left (by simp [Fin.val_castAdd, i.isLt])]; rfl
          rw [hidx]; exact hiB
        have hiAF : rA i = rAF (Fin.castAdd 1 i) := (QRegister.concat_apply_left ..).symm
        rw [hiB]; dsimp only [β3]; rw [writeReg_apply_reg]
        dsimp only [πX, Equiv.coe_fn_mk, fnX]
        rw [dite_eq_right (by simp [Fin.val_castAdd]), ← hiB, hiC]
        rw [writeReg_apply_reg]
        change (if h : Fin.castAdd (w + 1) i = Fin.natAdd w (Fin.natAdd w 0) then _ else _) = _
        rw [dite_eq_right (by intro h; have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)]
        dsimp only; rw [← hiC, hiB]
        dsimp only [β1]; rw [writeReg_apply_reg]
        dsimp only [πX, Equiv.coe_fn_mk, fnX]
        rw [dite_eq_right (by simp [Fin.val_castAdd]), ← hiB, hiAF, writeReg_apply_reg]
        simp only [Equiv.coe_fn_mk, Function.update_of_ne (show Fin.castAdd 1 i ≠ Fin.natAdd w 0 from
          fun h ↦ by have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega)]
      · by_cases hqc : q ∈ Set.range rConst.wires
        · rcases hqc with ⟨i, rfl⟩
          change β3 (rConst i) = writeReg β rAF _ (rConst i)
          rw [hc_pres i, hc0 i]
          have hnot : rConst i ∉ Set.range rAF.wires := by
            rintro ⟨x, hx⟩
            refine Fin.addCases (motive := fun x ↦ rAF.wires x = rConst.wires i → False) (fun a h ↦ by
              rw [QRegister.concat_apply_left] at h; exact hac.ne a i h)
              (fun a h ↦ by
                have ha0 : a = 0 := Subsingleton.elim a 0
                subst ha0; rw [QRegister.concat_apply_right] at h
                exact hcf.ne i 0 h.symm) x hx
          exact (hc0 i).symm.trans (writeReg_apply_of_not_mem β rAF _ (rConst i) hnot).symm
        · have hnotAF : q ∉ Set.range rAF.wires := by
            rintro ⟨x, hx⟩
            refine Fin.addCases (motive := fun x ↦ rAF.wires x = q → False) (fun a h ↦ by
              rw [QRegister.concat_apply_left] at h; exact hqa ⟨a, h⟩)
              (fun a h ↦ by
                have ha0 : a = 0 := Subsingleton.elim a 0
                subst ha0; rw [QRegister.concat_apply_right] at h
                exact hqf h.symm) x hx
          have hnotB : q ∉ Set.range rBase.wires := by
            rintro ⟨x, hx⟩
            refine Fin.addCases (motive := fun x ↦ rBase.wires x = q → False) (fun a h ↦ by
              rw [QRegister.concat_apply_left] at h; exact hnotAF ⟨a, h⟩)
              (fun a h ↦ by rw [QRegister.concat_apply_right] at h; exact hqc ⟨a, h⟩) x hx
          have hnotC : q ∉ Set.range rC.wires := by
            rintro ⟨x, hx⟩; exact hnotB ⟨rEmbCmp x, hx⟩
          rw [writeReg_apply_of_not_mem _ _ _ _ hnotAF]
          change β3 q = β q
          dsimp only [β3]; rw [writeReg_apply_of_not_mem _ _ _ _ hnotB]
          dsimp only [β2]; rw [writeReg_apply_of_not_mem _ _ _ _ hnotC]
          dsimp only [β1]; rw [writeReg_apply_of_not_mem _ _ _ _ hnotB]
  · rw [ite_eq_right (fun hall ↦ hc0 fun i ↦ by rw [← hc_pres i]; exact hall i), ite_eq_right hc0,
      Matrix.mulVec_zero]

/-! ## Section 2: Multi-Controlled Phase Kick & 1-Step Phase-Gradient AA (`prepAADyn`) -/

/-- Exact recursive multi-controlled `andBracket` ladder: executes `body (topWire)` controlled on
`∀ i, rIn i = 1`, using `w - 1` clean ancillas and `4 * (w - 1)` `T` gates (`0` `TOFF`). -/
def mcAndApply {Var : Type} {n : ℕ} (v : Var) (body : Wire n → DynamicCircuit Var n) :
    (w : ℕ) → (rIn : QRegister w n) → (rAnc : QRegister (w - 1) n) →
    rIn.DisjointWires rAnc → Wire n → DynamicCircuit Var n
  | 0, _, _, _, fallback => body fallback
  | 1, rIn, _, _, _ => body (rIn 0)
  | 2, rIn, rAnc, hia, _ =>
    andBracket v (rIn 0) (rIn 1) (rAnc 0)
      (rIn.wires.injective.ne (by decide)) (hia.ne 0 0) (hia.ne 1 0)
      (body (rAnc 0))
  | w + 3, rIn, rAnc, hia, fallback =>
    let a0 : Fin (w + 3 - 1) := ⟨0, by omega⟩
    let rIn' : QRegister (w + 2) n :=
      { wires := ⟨fun i ↦ if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩,
          fun x y hxy ↦ by
            by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
            · exact Fin.ext (hx.trans hy.symm)
            · simp only [if_pos hx, if_neg hy] at hxy; exact absurd hxy.symm (hia.ne _ a0)
            · simp only [if_neg hx, if_pos hy] at hxy; exact absurd hxy (hia.ne _ a0)
            · simp only [if_neg hx, if_neg hy] at hxy
              have hv := congrArg Fin.val (rIn.wires.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩ }
    let rAnc' : QRegister (w + 1) n :=
      { wires := ⟨fun i ↦ rAnc ⟨i.val + 1, by omega⟩,
          fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); dsimp at this; omega)⟩ }
    have hia' : rIn'.DisjointWires rAnc' := by
      rw [QRegister.disjoint_iff]; intro i j
      change (if i.val = 0 then rAnc a0 else rIn ⟨i.val + 1, by omega⟩) ≠ rAnc ⟨j.val + 1, by omega⟩
      by_cases hi : i.val = 0
      · rw [if_pos hi]
        exact rAnc.wires.injective.ne (by intro h; have := congrArg Fin.val h; dsimp [a0] at this; omega)
      · rw [if_neg hi]; exact hia.ne _ _
    andBracket v (rIn 0) (rIn 1) (rAnc a0)
      (rIn.wires.injective.ne (show (0 : Fin (w + 3)) ≠ 1 from by
        intro h; have := congrArg Fin.val h
        change 0 = 1 % (w + 3) at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega))
      (hia.ne 0 a0) (hia.ne 1 a0)
      (mcAndApply v body (w + 2) rIn' rAnc' hia' fallback)

theorem count_T_mcAndApply {Var : Type} {n : ℕ} (v : Var) (body : Wire n → DynamicCircuit Var n)
    (c : ℕ) (hc : ∀ q, (body q).count PrimitiveGate.T ≤ c) :
    ∀ (w : ℕ) (rIn : QRegister w n) (rAnc : QRegister (w - 1) n)
      (hia : rIn.DisjointWires rAnc) (fb : Wire n),
      (mcAndApply v body w rIn rAnc hia fb).count PrimitiveGate.T ≤ 4 * (w - 1) + c
  | 0, _, _, _, fb => by simp [mcAndApply]; exact hc fb
  | 1, rIn, _, _, _ => by simp [mcAndApply]; exact hc (rIn 0)
  | 2, rIn, rAnc, hia, _ => by
    simp only [mcAndApply, count_T_andBracket]
    have := hc (rAnc 0); omega
  | w + 3, rIn, rAnc, hia, fb => by
    simp only [mcAndApply, count_T_andBracket]
    refine Nat.le_trans (Nat.add_le_add_left (count_T_mcAndApply v body c hc (w + 2) _ _ _ fb) 4) (by omega)

theorem count_TOFF_mcAndApply {Var : Type} {n : ℕ} (v : Var) (body : Wire n → DynamicCircuit Var n)
    (h0 : ∀ q, (body q).count PrimitiveGate.TOFF = 0) :
    ∀ (w : ℕ) (rIn : QRegister w n) (rAnc : QRegister (w - 1) n)
      (hia : rIn.DisjointWires rAnc) (fb : Wire n),
      (mcAndApply v body w rIn rAnc hia fb).count PrimitiveGate.TOFF = 0
  | 0, _, _, _, fb => by simp [mcAndApply, h0 fb]
  | 1, rIn, _, _, _ => by simp [mcAndApply, h0 (rIn 0)]
  | 2, rIn, rAnc, hia, _ => by
    simp [mcAndApply, count_TOFF_andBracket, h0 (rAnc 0)]
  | w + 3, rIn, rAnc, hia, fb => by
    simp [mcAndApply, count_TOFF_andBracket,
      count_TOFF_mcAndApply v body h0 (w + 2) _ _ _ fb]

/-- Exact 1-step phase-gradient amplitude amplification circuit on `rIdx` (`w = nFlat` bits),
amplifying the uniform superposition over `0 ≤ i < d` with quantized angle `kAA / 2^bCat`.
Total `T` count: `≤ 4 * w + 4 * (w - 1) + 2 * (4 * (bCat - 1))`, `0` `TOFF`, `0` synthesis error! -/
def prepAADyn {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n)
    (flag : Wire n)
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
    (h_a_cat : rAnc.DisjointWires rCat) (h_a_m : rAnc.DisjointWires rMask)
    (h_a_p : rAnc.DisjointWires rCatAnc)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_p : rMask.DisjointWires rCatAnc)
    (h_cat_p : rCat.DisjointWires rCatAnc) : DynamicCircuit Var n :=
  if w = 0 then .identity
  else
    let hadAll : Circuit n := (List.finRange w).foldr (fun i acc ↦ Circuit.H (rIdx i) ;;ᶜ acc) .identity
    let oracle : DynamicCircuit Var n :=
      .seq (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf)
        (.seq (phaseKickConstDyn v kAA flag rCat rMask rCatAnc hfc hfm hfp h_m_cat h_m_p h_cat_p)
          (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf))
    let rAncW : QRegister (w - 1) n :=
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
    have h_i_aw : rIdx.DisjointWires rAncW := by
      rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩
    let pkBody : Wire n → DynamicCircuit Var n := fun q ↦
      if h : (∀ j : Fin bCat, q ≠ rCat j) ∧
             (∀ j : Fin bCat, q ≠ rMask j) ∧
             (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
        phaseKickConstDyn v kAA q rCat rMask rCatAnc
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
          h_m_cat h_m_p h_cat_p
      else .identity
    let diff : DynamicCircuit Var n :=
      .seq (.circuit hadAll)
        (.seq (.circuit (xAll rIdx))
          (.seq (mcAndApply v pkBody w rIdx rAncW h_i_aw flag)
            (.seq (.circuit (xAll rIdx))
              (.circuit hadAll))))
    .seq (.circuit hadAll) (.seq oracle diff)

/-- Exact compressed flat Vose alias ROM word (`wQ = nF + aleph + 2` bits):
- bits `[0, aleph)`: `keep` (`< 2^aleph`)
- bits `[aleph, aleph + nF)`: `alt` (`< d ≤ 2^nF`)
- bit `aleph + nF`: `sign` (`0` = `+1`, `1` = `-1`)
- bit `aleph + nF + 1`: `altSign` (`0` = `+1`, `1` = `-1`). -/
def packAliasWord (nF aleph keep alt : ℕ) (sign altSign : Bool) : ℕ :=
  (keep % 2 ^ aleph)
  + ((alt % 2 ^ nF) <<< aleph)
  + (sign.toNat <<< (aleph + nF))
  + (altSign.toNat <<< (aleph + nF + 1))

theorem testBit_packAliasWord_keep (nF aleph keep alt : ℕ) (sign altSign : Bool)
    {j : ℕ} (hj : j < aleph) :
    (packAliasWord nF aleph keep alt sign altSign).testBit j = keep.testBit j := by
  have hk : keep % 2 ^ aleph < 2 ^ aleph := Nat.mod_lt _ (Nat.two_pow_pos aleph)
  have h1 : (keep % 2 ^ aleph) + (((alt % 2 ^ nF) <<< aleph) +
      (sign.toNat <<< (aleph + nF) + altSign.toNat <<< (aleph + nF + 1))) =
      keep % 2 ^ aleph + 2 ^ aleph * (alt % 2 ^ nF + 2 ^ nF * (sign.toNat + 2 * altSign.toNat)) := by
    simp only [Nat.shiftLeft_eq, pow_add, pow_one]; ring
  unfold packAliasWord
  rw [add_assoc, add_assoc, h1, Nat.testBit_eq_decide_div_mod_eq,
    show 2 ^ aleph = 2 ^ j * 2 ^ (aleph - j) by rw [← pow_add]; congr 1; omega]
  have hdiv : (keep % (2 ^ j * 2 ^ (aleph - j)) + 2 ^ j * 2 ^ (aleph - j) *
      (alt % 2 ^ nF + 2 ^ nF * (sign.toNat + 2 * altSign.toNat))) / 2 ^ j =
      (keep % (2 ^ j * 2 ^ (aleph - j))) / 2 ^ j + 2 ^ (aleph - j) *
      (alt % 2 ^ nF + 2 ^ nF * (sign.toNat + 2 * altSign.toNat)) := by
    rw [mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  rw [hdiv]
  have h2 : 2 ∣ 2 ^ (aleph - j) := dvd_pow_self 2 (by omega)
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h2 _), add_zero, Nat.mod_mod,
    ← Nat.testBit_eq_decide_div_mod_eq,
    show 2 ^ j * 2 ^ (aleph - j) = 2 ^ aleph by rw [← pow_add]; congr 1; omega,
    Nat.testBit_mod_two_pow]; simp [hj]

theorem testBit_packAliasWord_alt (nF aleph keep alt : ℕ) (sign altSign : Bool)
    {j : ℕ} (hj : j < nF) :
    (packAliasWord nF aleph keep alt sign altSign).testBit (aleph + j) = alt.testBit j := by
  have hk : keep % 2 ^ aleph < 2 ^ aleph := Nat.mod_lt _ (Nat.two_pow_pos aleph)
  have h1 : (keep % 2 ^ aleph) + (((alt % 2 ^ nF) <<< aleph) +
      (sign.toNat <<< (aleph + nF) + altSign.toNat <<< (aleph + nF + 1))) =
      keep % 2 ^ aleph + 2 ^ aleph * (alt % 2 ^ nF + 2 ^ nF * (sign.toNat + 2 * altSign.toNat)) := by
    simp only [Nat.shiftLeft_eq, pow_add, pow_one]; ring
  unfold packAliasWord
  rw [add_assoc, add_assoc, h1, Nat.testBit_eq_decide_div_mod_eq, pow_add,
    ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos aleph), Nat.div_eq_of_lt hk, zero_add,
    show 2 ^ nF = 2 ^ j * 2 ^ (nF - j) by rw [← pow_add]; congr 1; omega,
    mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  have h2 : 2 ∣ 2 ^ (nF - j) := dvd_pow_self 2 (by omega)
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h2 _), add_zero, Nat.mod_mod,
    ← Nat.testBit_eq_decide_div_mod_eq,
    show 2 ^ j * 2 ^ (nF - j) = 2 ^ nF by rw [← pow_add]; congr 1; omega,
    Nat.testBit_mod_two_pow]; simp [hj]

theorem testBit_packAliasWord_sign (nF aleph keep alt : ℕ) (sign altSign : Bool) :
    (packAliasWord nF aleph keep alt sign altSign).testBit (aleph + nF) = sign := by
  have hk : keep % 2 ^ aleph < 2 ^ aleph := Nat.mod_lt _ (Nat.two_pow_pos aleph)
  have ha : alt % 2 ^ nF < 2 ^ nF := Nat.mod_lt _ (Nat.two_pow_pos nF)
  have h1 : (keep % 2 ^ aleph) + (((alt % 2 ^ nF) <<< aleph) +
      (sign.toNat <<< (aleph + nF) + altSign.toNat <<< (aleph + nF + 1))) =
      keep % 2 ^ aleph + 2 ^ aleph * (alt % 2 ^ nF + 2 ^ nF * (sign.toNat + 2 * altSign.toNat)) := by
    simp only [Nat.shiftLeft_eq, pow_add, pow_one]; ring
  unfold packAliasWord
  rw [add_assoc, add_assoc, h1, Nat.testBit_eq_decide_div_mod_eq, pow_add,
    ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos aleph), Nat.div_eq_of_lt hk, zero_add,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos nF), Nat.div_eq_of_lt ha, zero_add]
  cases sign <;> cases altSign <;> simp

theorem testBit_packAliasWord_altSign (nF aleph keep alt : ℕ) (sign altSign : Bool) :
    (packAliasWord nF aleph keep alt sign altSign).testBit (aleph + nF + 1) = altSign := by
  have hk : keep % 2 ^ aleph < 2 ^ aleph := Nat.mod_lt _ (Nat.two_pow_pos aleph)
  have ha : alt % 2 ^ nF < 2 ^ nF := Nat.mod_lt _ (Nat.two_pow_pos nF)
  have h1 : (keep % 2 ^ aleph) + (((alt % 2 ^ nF) <<< aleph) +
      (sign.toNat <<< (aleph + nF) + altSign.toNat <<< (aleph + nF + 1))) =
      keep % 2 ^ aleph + 2 ^ aleph * (alt % 2 ^ nF + 2 ^ nF * (sign.toNat + 2 * altSign.toNat)) := by
    simp only [Nat.shiftLeft_eq, pow_add, pow_one]; ring
  unfold packAliasWord
  rw [add_assoc, add_assoc, h1, Nat.testBit_eq_decide_div_mod_eq, pow_succ, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos aleph), Nat.div_eq_of_lt hk, zero_add,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos nF), Nat.div_eq_of_lt ha, zero_add]
  cases sign <;> cases altSign <;> simp

theorem count_T_prepAADyn {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
    h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p :
    (prepAADyn (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).count PrimitiveGate.T ≤
      2 * (4 * w) + 4 * (w - 1) + 2 * (4 * (bCat - 1)) := by
  have hhad : ((List.finRange w).foldr (fun i acc ↦ Circuit.H (rIdx i) ;;ᶜ acc)
      Circuit.identity).count PrimitiveGate.T = 0 := by
    induction (List.finRange w) with
    | nil => simp
    | cons i is ih => simp [ih]
  have hx : (xAll rIdx).count PrimitiveGate.T = 0 :=
    count_xAll rIdx PrimitiveGate.T (fun _ ↦ by simp)
  unfold prepAADyn
  split_ifs
  · simp [DynamicCircuit.identity]
  · simp only [DynamicCircuit.count, hhad, hx, count_T_cmpLtConstDyn]
    have hpk := count_T_phaseKickConstDyn (Var := Var) v kAA flag rCat rMask rCatAnc
      hfc hfm hfp h_m_cat h_m_p h_cat_p
    have hmc := count_T_mcAndApply (Var := Var) v
      (fun q ↦ if h : (∀ j : Fin bCat, q ≠ rCat j) ∧
             (∀ j : Fin bCat, q ≠ rMask j) ∧
             (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
        phaseKickConstDyn v kAA q rCat rMask rCatAnc
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
          h_m_cat h_m_p h_cat_p
      else .identity)
      (4 * (bCat - 1))
      (fun q ↦ by
        split_ifs with h
        · exact count_T_phaseKickConstDyn (Var := Var) v kAA q rCat rMask rCatAnc
            _ _ _ h_m_cat h_m_p h_cat_p
        · simp [DynamicCircuit.identity])
      w rIdx
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
      (by rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩)
      flag
    omega

theorem count_TOFF_prepAADyn {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
    h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p :
    (prepAADyn (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).count PrimitiveGate.TOFF = 0 := by
  have hhad : ((List.finRange w).foldr (fun i acc ↦ Circuit.H (rIdx i) ;;ᶜ acc)
      Circuit.identity).count PrimitiveGate.TOFF = 0 := by
    induction (List.finRange w) with
    | nil => simp
    | cons i is ih => simp [ih]
  have hx : (xAll rIdx).count PrimitiveGate.TOFF = 0 :=
    count_xAll rIdx PrimitiveGate.TOFF (fun _ ↦ by simp)
  unfold prepAADyn
  split_ifs
  · simp [DynamicCircuit.identity]
  · simp only [DynamicCircuit.count, hhad, hx, count_TOFF_cmpLtConstDyn,
      count_TOFF_phaseKickConstDyn]
    have hmc := count_TOFF_mcAndApply (Var := Var) v
      (fun q ↦ if h : (∀ j : Fin bCat, q ≠ rCat j) ∧
             (∀ j : Fin bCat, q ≠ rMask j) ∧
             (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
        phaseKickConstDyn v kAA q rCat rMask rCatAnc
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h.2.2 j)
          h_m_cat h_m_p h_cat_p
      else .identity)
      (fun q ↦ by
        split_ifs with h
        · exact count_TOFF_phaseKickConstDyn (Var := Var) v kAA q rCat rMask rCatAnc
            _ _ _ h_m_cat h_m_p h_cat_p
        · simp [DynamicCircuit.identity])
      w rIdx
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
      (by rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩)
      flag
    simp [hmc]

end QuantumComputation.THC
