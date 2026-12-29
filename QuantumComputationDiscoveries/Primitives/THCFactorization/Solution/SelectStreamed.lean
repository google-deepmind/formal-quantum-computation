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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectChunks

/-!
# Streamed Angle-QROM Catalytic Theorem (`streamedGivensChunkDyn_cat`) & Sweep Bridge

1. `phaseInChunkEmb_eq_signDiag`: exact match between `phaseOracleN` loaded with
   `qroamPhaseTbl 0 (len * w) ru K tbl m` and the `ofMeasureBatchClean` parity sign oracle
   (zero `sorry`, using `unaryIterEffIdx_split_low`).
2. `streamedGivensChunkDyn_cat`: exact `RealizesCatalyticSubroutine` for `streamedGivensChunkDyn`
   (reusing `rAngBuf` for `rOH` and `rAncQ` for `rAncPh`, `0` `TOFF`, clean scratch, catalyst restored).
3. `givensListOnSys_eq_sweep`: exact equality between `givensListOnSys` (with `packAngChunk`) and
   `FermionSweep.givensSweepUnitary` (both forward and inverse).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Exact `phaseOracleN` ↔ `ofMeasureBatchClean` Parity Bridge -/

/-- Exact embedding of `({ctrl} ⊕ rPhHi) ⊕ rPhLo` inside `rSys ⊕ ({ctrl} ⊕ (rPhLo ⊕ rPhHi))`. -/
def phaseInChunkEmbFn (N ru bPh : ℕ)
    (idx : Fin ((1 + bPh) + ru)) : Fin (2 * N + (1 + (ru + bPh))) :=
  if h0 : idx.val = 0 then Fin.natAdd (2 * N) (Fin.castAdd (ru + bPh) 0)
  else if h1 : idx.val < 1 + bPh then
    Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.natAdd ru ⟨idx.val - 1, by omega⟩))
  else
    Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.castAdd bPh ⟨idx.val - (1 + bPh), by have := idx.isLt; omega⟩))

def phaseInChunkEmb (N ru bPh : ℕ) :
    QRegister ((1 + bPh) + ru) (2 * N + (1 + (ru + bPh))) where
  wires := ⟨phaseInChunkEmbFn N ru bPh, fun x y hxy ↦ by
    unfold phaseInChunkEmbFn at hxy
    have hx := x.isLt; have hy := y.isLt
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (hx0.trans hy0.symm)
    · simp only [dite_eq_left hx0, dite_eq_right hy0] at hxy
      split_ifs at hxy <;>
        (have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; try omega)
    · simp only [dite_eq_right hx0, dite_eq_left hy0] at hxy
      split_ifs at hxy <;>
        (have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; try omega)
    · by_cases hx1 : x.val < 1 + bPh <;> by_cases hy1 : y.val < 1 + bPh
      · simp only [dite_eq_right hx0, dite_eq_left hx1, dite_eq_right hy0, dite_eq_left hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
      · simp only [dite_eq_right hx0, dite_eq_left hx1, dite_eq_right hy0, dite_eq_right hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
      · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right hy0, dite_eq_left hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
      · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right hy0, dite_eq_right hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv
        exact Fin.ext (by omega)⟩

theorem phaseInChunkEmb_apply (N ru bPh : ℕ) (idx : Fin ((1 + bPh) + ru)) :
    (phaseInChunkEmb N ru bPh).wires idx = phaseInChunkEmbFn N ru bPh idx := rfl

private theorem packBankTbl_zero (w : ℕ) (tbl : ℕ → ℕ) (effIdx : ℕ) :
    packBankTbl 0 w tbl effIdx = tbl effIdx % 2 ^ w := by
  unfold packBankTbl
  simp [List.finRange_succ, List.finRange_zero]

private theorem foldl_parity_eq_sum (bufW : ℕ) (bs : List Bool) (f : Fin bufW → ZMod 2) :
    ((List.finRange bufW).foldl
      (fun p b ↦ if bs.getD b.val false && (f b == 1) then p + 1 else p) 0) =
    ∑ j : Fin bufW, if bs.getD j.val false && (f j == 1) then 1 else 0 := by
  have hgen : ∀ (l : List (Fin bufW)) (init : ℕ),
      l.foldl (fun p b ↦ if bs.getD b.val false && (f b == 1) then p + 1 else p) init =
      init + (l.map fun j ↦ if bs.getD j.val false && (f j == 1) then 1 else 0).sum := by
    intro l init; induction l generalizing init with
    | nil => simp
    | cons j js ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; split_ifs <;> omega
  rw [hgen (List.finRange bufW) 0, zero_add, Fin.sum_univ_def]

private theorem neg_one_pow_decide_mod2 (k : ℕ) :
    (if decide (k % 2 = 1) = true then (-1 : ℂ) else 1) = (-1 : ℂ) ^ k := by
  have h := Nat.div_add_mod k 2
  rw [← h, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem testBit_eq_bit_eq_one (bufW x : ℕ) (j : Fin bufW) :
    x.testBit j.val = (basisBits bufW ⟨x % 2 ^ bufW, Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩ j == 1) := by
  have hb := basisBits_eq_div_mod bufW ⟨x % 2 ^ bufW, Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩ j
  have ht := (Nat.testBit_eq_decide_div_mod_eq (x := x % 2 ^ bufW) (i := j.val)).symm
  rw [Nat.testBit_mod_two_pow] at ht
  simp only [j.isLt, decide_true, Bool.true_and] at ht
  rw [hb]
  cases h : x.testBit j.val
  · rw [h] at ht; have h0 := of_decide_eq_false ht
    have hz : (((x % 2 ^ bufW) / 2 ^ j.val % 2 : ℕ) : ZMod 2) = 0 := by
      have : (x % 2 ^ bufW) / 2 ^ j.val % 2 = 0 := by omega
      simp [this]
    rw [hz]; decide
  · rw [h] at ht; have h1 := of_decide_eq_true ht
    simp [h1]

open Classical in
/-- Exact unitary identity: embedding `phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl 0 bufW ru K tbl bs)`
via `phaseInChunkEmb` equals the `ofMeasureBatchClean` parity `signDiagUnitary` for `chunkTrashFn`! -/
theorem phaseInChunkEmb_eq_signDiag {N : ℕ} (ru bPh bufW K : ℕ) (tbl : ℕ → ℕ) (bs : List Bool)
    (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh)) :
    let lenPh := (K + 2 ^ ru - 1) / 2 ^ ru
    (phaseInChunkEmb N ru bPh).embedUnitary
      (phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl 0 bufW ru K tbl bs)) =
    signDiagUnitary (fun γ : BitAssignment (2 * N + (1 + (ru + bPh))) ↦
      (-1 : ℂ) ^ (∑ j : Fin bufW,
        if bs.getD j.val false && chunkTrashFn (N := N) (ru + bPh) bufW K tbl γ j == 1
        then 1 else 0))
      (fun _ ↦ neg_one_pow_eq_or ℂ _) := by
  intro lenPh
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  have hL := embedUnitary_mulVec_ket (phaseInChunkEmb N ru bPh)
    (phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl 0 bufW ru K tbl bs)) γ
  have hR := ket_signDiagUnitary (QRegister.whole (2 * N + (1 + (ru + bPh))))
    (fun γ ↦ (-1 : ℂ) ^ (∑ j : Fin bufW,
      if bs.getD j.val false && chunkTrashFn (N := N) (ru + bPh) bufW K tbl γ j == 1
      then 1 else 0))
    (fun _ ↦ neg_one_pow_eq_or ℂ _) γ
  rw [QRegister.whole_embedUnitary] at hR
  rw [hL, hR]
  let rE := phaseInChunkEmb N ru bPh
  let φ : BitAssignment ((1 + bPh) + ru) → ℂ := fun δ ↦
    if δ (Fin.castAdd ru (Fin.castAdd bPh 0)) = 1 ∧
        (qroamPhaseTbl 0 bufW ru K tbl bs
          (unaryIterEffIdx bPh 0 lenPh (fun i ↦ δ (Fin.castAdd ru (Fin.natAdd 1 i))))).testBit
          (bitsVal (fun i ↦ δ (Fin.natAdd (1 + bPh) i)))
    then -1 else 1
  have hpo : ∀ l, (phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl 0 bufW ru K tbl bs)).1 l
        (localIdx rE γ) =
      if l = localIdx rE γ then φ (fun i ↦ γ (rE i)) else 0 := fun l ↦ by
    have hk := ket_signDiagUnitary (QRegister.whole ((1 + bPh) + ru)) φ
      (fun _ ↦ by dsimp only [φ]; split_ifs <;> simp) (fun i ↦ γ (rE i))
    rw [QRegister.whole_embedUnitary] at hk
    have hme : (phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl 0 bufW ru K tbl bs)).1 l
          (localIdx rE γ) =
        ((signDiagUnitary φ (fun _ ↦ by dsimp only [φ]; split_ifs <;> simp)).1 *ᵥ
          ket (fun i ↦ γ (rE i))) l := by
      have hpos_eq : phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl 0 bufW ru K tbl bs) =
          signDiagUnitary φ (fun _ ↦ by dsimp only [φ]; split_ifs <;> simp) := by
        apply Subtype.ext; ext r c; dsimp only [phaseOracleUnitary, signDiagUnitary, φ]
      have _ := hpos_eq
      rw [hpos_eq, Matrix.mulVec, dotProduct, Finset.sum_eq_single (localIdx rE γ)]
      · simp [ket, localIdx]
      · intro x _ hx; simp [ket, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hme, hk]; simp only [ket, localIdx]; split_ifs with hl
    · simp [basisState, hl]
    · simp [basisState, hl]
  rw [Finset.sum_eq_single (localIdx rE γ)]
  · rw [hpo, ite_eq_left rfl]
    have hwr : writeReg γ rE (basisBits ((1 + bPh) + ru) (localIdx rE γ)) = γ := by
      funext q
      by_cases hmem : q ∈ Set.range rE.wires
      · rcases hmem with ⟨i, rfl⟩
        rw [writeReg_apply_reg]; change (basisBits _ ((basisBits _).symm fun j ↦ γ (rE j))) i = _
        rw [Equiv.apply_symm_apply]
      · exact writeReg_apply_of_not_mem _ _ _ _ hmem
    rw [hwr]
    congr 1
    have hwhole_id : (fun i ↦ γ ((QRegister.whole (2 * N + (1 + (ru + bPh)))).wires i)) = γ := rfl
    rw [hwhole_id]
    have hc_eq : γ (rE (Fin.castAdd ru (Fin.castAdd bPh 0))) =
        γ (Fin.natAdd (2 * N) (Fin.castAdd (ru + bPh) 0)) := rfl
    have hhi_eq : (fun i : Fin bPh ↦ γ (rE (Fin.castAdd ru (Fin.natAdd 1 i)))) =
        (fun i : Fin bPh ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.natAdd ru i)))) := funext fun i ↦ by
      congr 1; rw [phaseInChunkEmb_apply, phaseInChunkEmbFn,
        dite_eq_right (by simp [Fin.val_castAdd, Fin.val_natAdd]),
        dite_eq_left (by simp [Fin.val_castAdd, Fin.val_natAdd, i.isLt])]
      exact Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd])
    have hlo_eq : (fun i : Fin ru ↦ γ (rE (Fin.natAdd (1 + bPh) i))) =
        (fun i : Fin ru ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.castAdd bPh i)))) := funext fun i ↦ by
      congr 1; rw [phaseInChunkEmb_apply, phaseInChunkEmbFn,
        dite_eq_right (by simp [Fin.val_natAdd]),
        dite_eq_right (by simp [Fin.val_natAdd])]
      exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
    dsimp only [φ]
    simp only [hc_eq, hhi_eq, hlo_eq]
    by_cases hc : γ (Fin.natAdd (2 * N) (Fin.castAdd (ru + bPh) 0)) = 1
    · rw [show chunkTrashFn (N := N) (ru + bPh) bufW K tbl γ =
          basisBits bufW ⟨tbl (unaryIterEffIdx (ru + bPh) 0 K
            fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW,
            Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩ from by
          unfold chunkTrashFn; exact ite_eq_left hc]
      set q := unaryIterEffIdx bPh 0 lenPh fun i ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.natAdd ru i)))
      set j := bitsVal fun i : Fin ru ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.castAdd bPh i)))
      have hj : j < 2 ^ ru := bitsVal_lt _
      have htb := testBit_qroamPhaseTbl 0 bufW ru K tbl bs q j hj
      simp only [Nat.pow_zero, packBankTbl_zero] at htb
      simp only [hc, true_and]
      rw [htb]
      have hsplit := unaryIterEffIdx_split_low ru bPh 0 K hlenK hboundK
        (fun i ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 i))) (Nat.zero_mod _)
      dsimp only at hsplit
      rw [show (0 : ℕ) / 2 ^ ru = 0 from Nat.zero_div _, zero_add] at hsplit
      have hq_lo_eq : basisBits ru ⟨j, hj⟩ =
          fun i : Fin ru ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.castAdd bPh i))) :=
        Equiv.apply_symm_apply (basisBits ru) _
      have heff_eq :
          q * 2 ^ ru + (if q + 1 = lenPh then
            unaryIterEffIdx ru 0 (K - (lenPh - 1) * 2 ^ ru) (basisBits ru ⟨j, hj⟩) else j) =
          unaryIterEffIdx (ru + bPh) 0 K fun i ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 i)) := by
        rw [hq_lo_eq]
        convert hsplit.symm using 2 <;>
          (first | rfl | exact congrArg (fun x ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 x))) (Fin.ext rfl))
      rw [heff_eq, neg_one_pow_decide_mod2]
      refine congrArg (fun s ↦ (-1 : ℂ) ^ s) ?_
      have htb_mod : ∀ (idx : ℕ) (b : ℕ), b < bufW →
          (tbl idx % 2 ^ bufW).testBit b = (tbl idx).testBit b := fun idx b hb ↦ by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
      have hfold_eq : ∀ (m : ℕ) (hm : m = bufW) (f : ℕ → Bool),
          ((List.finRange m).foldl
            (fun p b ↦ if bs.getD b.val false && f b.val then p + 1 else p) 0) =
          ((List.finRange bufW).foldl
            (fun p b ↦ if bs.getD b.val false && f b.val then p + 1 else p) 0) := by
        intro m hm f; subst hm; rfl
      have hstep1 := hfold_eq (1 * bufW) (one_mul bufW)
        (fun b ↦ (tbl (unaryIterEffIdx (ru + bPh) 0 K fun i ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 i))) %
          2 ^ bufW).testBit b)
      have hstep2 :
          ((List.finRange bufW).foldl
            (fun p b ↦ if bs.getD b.val false &&
              (tbl (unaryIterEffIdx (ru + bPh) 0 K fun i ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 i))) %
                2 ^ bufW).testBit b.val then p + 1 else p) 0) =
          ((List.finRange bufW).foldl
            (fun p b ↦ if bs.getD b.val false &&
              (basisBits bufW ⟨tbl (unaryIterEffIdx (ru + bPh) 0 K
                fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW,
                Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩ b == 1) then p + 1 else p) 0) := by
        have hf : ∀ b : Fin bufW,
            (tbl (unaryIterEffIdx (ru + bPh) 0 K fun i ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 i))) %
              2 ^ bufW).testBit b.val =
            (basisBits bufW ⟨tbl (unaryIterEffIdx (ru + bPh) 0 K
              fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW,
              Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩ b == 1) := fun b ↦ by
          rw [htb_mod _ b.val b.isLt, testBit_eq_bit_eq_one bufW _ b]
        simp only [hf]
      exact (hstep1.trans hstep2).trans (foldl_parity_eq_sum bufW bs _)
    · have h0 : chunkTrashFn (N := N) (ru + bPh) bufW K tbl γ = 0 := by
        unfold chunkTrashFn; exact ite_eq_right hc
      rw [h0]
      have hz : (∑ j' : Fin bufW,
          if bs.getD j'.val false && (0 : BitAssignment bufW) j' == 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by simp
      rw [hz]; simp [hc]
  · intro l _ hl; rw [hpo, ite_eq_right hl, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: `streamedGivensChunkDyn_cat` -/

/-- Exact `RealizesCatalyticSubroutine` for `streamedGivensChunkDyn` (reusing `rAngBuf[0..2^ru-1]`
for `rOH` and `rAncQ[ru..ru+bPh-1]` for `rAncPh`, `0` `TOFF`, clean scratch, catalyst restored). -/
theorem streamedGivensChunkDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (ru bPh K : ℕ) (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ len * w)
    (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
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
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let rScr := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let h_ts : rAngBuf.DisjointWires rScr :=
      disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)
    let h_tsc_c : (rAngBuf.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts h_bcat
        (disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm))
    let h_k_tsc : rKeep.DisjointWires (rAngBuf.concat rScr h_ts) :=
      disjoint_concat_right h_ts
        (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
        (disjoint_concat_left _
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
          (disjoint_concat_left h_ca
            (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
            (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
    RealizesCatalyticSubroutine rKeep (rAngBuf.concat rScr h_ts) rCat h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)))
      (streamedGivensChunkUnitary w start len hbound (ru + bPh) K tbl fwd is)
      (streamedGivensChunkDyn (Var := Var) v w hw start len hbound ru bPh K hru hfit hlenK hboundK
        rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
        h_ca h_cb h_cm h_ccat h_cag h_caq
        h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
        tbl fwd is).compile := by
  intro rCA rKeep rScr h_ts h_tsc_c h_k_tsc
  let bufW := len * w
  let bAddr := ru + bPh
  let lenPh := (K + 2 ^ ru - 1) / 2 ^ ru
  have hboundPh : lenPh ≤ 2 ^ bPh := by
    have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
    have h1 : K + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
      rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
    have := Nat.div_lt_of_lt_mul h1; omega
  have hlenPh : 0 < lenPh := Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru)
  let h_kt : rKeep.DisjointWires rAngBuf :=
    disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab)
  have hsc_in : rScr.DisjointWires rCat :=
    disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm)
  have h_k_sc : rKeep.DisjointWires (rScr.concat rCat hsc_in) :=
    disjoint_concat_right hsc_in
      (disjoint_concat_left _
        (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
        (disjoint_concat_left h_ca
          (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
          (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
      (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat))
  have h_t_sc : rAngBuf.DisjointWires (rScr.concat rCat hsc_in) :=
    disjoint_concat_right hsc_in h_ts h_bcat
  let rPhLo : QRegister ru n := qSliceReg rAddr 0 ru (by omega)
  let rPhHi : QRegister bPh n := qSliceReg rAddr ru bPh (by omega)
  let rOH : QRegister (2 ^ ru) n := prefixReg rAngBuf (2 ^ ru) hfit
  let rAncPh : QRegister bPh n := suffixReg rAncQ ru bPh (by omega)
  have hpl_oh : rPhLo.DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne ⟨0 + i.val, by omega⟩ ⟨j.val, by omega⟩
  have hc_ph : (QRegister.singleton ctrl).DisjointWires rPhHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_ca.ne i ⟨ru + j.val, by omega⟩
  have hc_ap : (QRegister.singleton ctrl).DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_caq.ne i ⟨ru + j.val, by omega⟩
  have hph_ap : rPhHi.DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_aaq.ne ⟨ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩
  have hc_pl : (QRegister.singleton ctrl).DisjointWires rPhLo := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_ca.ne i ⟨0 + j.val, by omega⟩
  have hc_oh : (QRegister.singleton ctrl).DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_cb.ne i ⟨j.val, by omega⟩
  have hph_pl : rPhHi.DisjointWires rPhLo := by
    rw [QRegister.disjoint_iff]; intro i j
    exact rAddr.wires.injective.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hph_oh : rPhHi.DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne ⟨ru + i.val, by omega⟩ ⟨j.val, by omega⟩
  have hap_pl : rAncPh.DisjointWires rPhLo := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_aaq.ne ⟨0 + j.val, by omega⟩ ⟨ru + i.val, by omega⟩).symm
  have hap_oh : rAncPh.DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact (h_baq.ne ⟨j.val, by omega⟩ ⟨ru + i.val, by omega⟩).symm
  let qrom := unaryIterCtrl (Var := Var) v
    (fun c val ↦
      if h : ∀ j : Fin bufW, c ≠ rAngBuf j then
        cnotFanout c rAngBuf
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using h j) val
      else .identity)
    bAddr ctrl rAddr rAncQ 0 K hlenK hboundK h_ca h_caq h_aaq tbl
  let giv := givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAncG
    h_sb h_sm h_scat h_sag h_bm h_bcat h_bag h_mcat h_mag h_catag fwd is
  let cont : List Bool → DynamicCircuit Var n := fun m ↦
    phaseOracleN v hru ctrl rPhLo rOH rPhHi rAncPh 0 lenPh hlenPh hboundPh
      hpl_oh hc_ph hc_ap hph_ap (qroamPhaseTbl 0 bufW ru K tbl m)
  have hprep := qromGivensPrep_cat (Var := Var) v w hw start len hbound bAddr K hlenK hboundK
    rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
    h_sc h_sa h_sb h_sm h_scat h_sag h_saq
    h_ca h_cb h_cm h_ccat h_cag h_caq
    h_ab h_am h_acat h_aag h_aaq
    h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq tbl fwd is
  have hgoal := RealizesCatalyticSubroutine.ofMeasureBatchClean v
    rKeep rAngBuf rScr rCat h_kt hsc_in h_k_sc h_t_sc
    ((givInChunkEmb N bAddr bufW).embedUnitary (givensGateListUnitary (N := N) w start len hbound fwd is) *
     (qromInChunkEmb N bAddr bufW).embedUnitary (qromEffUnitary bAddr bufW 0 K tbl))
    (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is)
    (chunkTrashFn (N := N) bAddr bufW K tbl)
    (fun γ δ ↦ by
      refine ⟨fun κ ↦
        (givensListOnSys (N := N) w start len hbound fwd is
          (bitsVal (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl κ j))).1
          ((basisBits (2 * N)).symm fun j ↦ κ (Fin.castAdd (1 + bAddr) j))
          ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j)) *
        if (fun j : Fin (1 + bAddr) ↦ κ (Fin.natAdd (2 * N) j)) =
           (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) then 1 else 0, ?_⟩
      rw [chunkPrepUnitary_mulVec_ket (N := N) w start len hbound bAddr K tbl fwd is γ δ]
      have hflt :
          (∑ κ : BitAssignment (2 * N + (1 + bAddr)),
            ((givensListOnSys (N := N) w start len hbound fwd is
              (bitsVal (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl κ j))).1
              ((basisBits (2 * N)).symm fun j ↦ κ (Fin.castAdd (1 + bAddr) j))
              ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j)) *
            if (fun j : Fin (1 + bAddr) ↦ κ (Fin.natAdd (2 * N) j)) =
               (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) then 1 else 0) •
            ket (Fin.addCases κ (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl κ j))) =
          ∑ κ ∈ Finset.univ.filter (fun κ : BitAssignment (2 * N + (1 + bAddr)) ↦
            (fun j : Fin (1 + bAddr) ↦ κ (Fin.natAdd (2 * N) j)) =
            (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j))),
            ((givensListOnSys (N := N) w start len hbound fwd is
              (bitsVal (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl κ j))).1
              ((basisBits (2 * N)).symm fun j ↦ κ (Fin.castAdd (1 + bAddr) j))
              ((basisBits (2 * N)).symm fun j ↦ γ (Fin.castAdd (1 + bAddr) j)) * 1) •
            ket (Fin.addCases κ (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl κ j)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        split_ifs <;> simp
      rw [hflt]
      refine Finset.sum_bij
        (fun κs _ ↦ Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j))
        (fun κs _ ↦ by simp)
        (fun a _ b _ h ↦ funext fun j ↦ by
          have := congrFun h (Fin.castAdd (1 + bAddr) j); simpa using this)
        (fun κ hκ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
          refine ⟨fun j ↦ κ (Fin.castAdd (1 + bAddr) j), Finset.mem_univ _, funext fun q ↦ ?_⟩
          exact Fin.addCases (fun qk ↦ by simp) (fun qa ↦ by simpa using (congrFun hκ qa).symm) q)
        (fun κs _ ↦ by
          have hκr : (fun j : Fin (1 + bAddr) ↦
              Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j')) (Fin.natAdd (2 * N) j)) =
              (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) := by
            funext j; exact Fin.addCases_right j
          have hκl : (fun j : Fin (2 * N) ↦
              Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j')) (Fin.castAdd (1 + bAddr) j)) =
              κs := by funext j; exact Fin.addCases_left j
          have ht : chunkTrashFn (N := N) bAddr bufW K tbl
              (Fin.addCases (motive := fun _ ↦ ZMod 2) κs fun j' ↦ γ (Fin.natAdd (2 * N) j')) =
              chunkTrashFn (N := N) bAddr bufW K tbl γ := by
            unfold chunkTrashFn
            simp only [Fin.addCases_right]
          have ht' : chunkTrashFn (N := N) bAddr (len * w) K tbl
              (fun i ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j')) i) =
              chunkTrashFn (N := N) bAddr (len * w) K tbl γ := ht
          simp only [hκr, hκl, ht, mul_one]
          refine congrArg₂ (· • ket ·) ?_ (funext fun q ↦
            Fin.addCases (fun qk ↦ by rw [Fin.addCases_left, Fin.addCases_left])
              (fun qt ↦ by rw [Fin.addCases_right, Fin.addCases_right, ht']) q)
          dsimp only [bufW]
          rw [show (fun j : Fin (2 * N) ↦
            Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j'))
              (Fin.castAdd (1 + bAddr) j)) = κs from hκl]))
    (fun γ ↦ by
      rw [chunkPrepUnitary_mulVec_ket (N := N) w start len hbound bAddr K tbl fwd is γ 0]
      symm
      have hzero_rest : ∀ κ : BitAssignment (2 * N + (1 + bAddr)),
          ¬((fun j : Fin (1 + bAddr) ↦ κ (Fin.natAdd (2 * N) j)) =
            (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j))) →
          (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is).1
            ((basisBits (2 * N + (1 + bAddr))).symm κ)
            ((basisBits (2 * N + (1 + bAddr))).symm γ) = 0 := fun κ hne ↦ by
        unfold streamedGivensChunkUnitary
        dsimp only [blockDiagUnitary, blockDiagMat]
        have hne' : (fun j : Fin (1 + bAddr) ↦
            basisBits (2 * N + (1 + bAddr)) ((basisBits (2 * N + (1 + bAddr))).symm κ) (Fin.natAdd (2 * N) j)) ≠
            (fun j : Fin (1 + bAddr) ↦
            basisBits (2 * N + (1 + bAddr)) ((basisBits (2 * N + (1 + bAddr))).symm γ) (Fin.natAdd (2 * N) j)) := by
          simpa [Equiv.apply_symm_apply] using hne
        exact ite_eq_right hne'
      rw [show (∑ κ : BitAssignment (2 * N + (1 + bAddr)),
            (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is).1
              ((basisBits (2 * N + (1 + bAddr))).symm κ)
              ((basisBits (2 * N + (1 + bAddr))).symm γ) •
            ket (Fin.addCases κ (chunkTrashFn (N := N) bAddr bufW K tbl κ))) =
          ∑ κ ∈ Finset.univ.filter (fun κ : BitAssignment (2 * N + (1 + bAddr)) ↦
            (fun j : Fin (1 + bAddr) ↦ κ (Fin.natAdd (2 * N) j)) =
            (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j))),
            (streamedGivensChunkUnitary w start len hbound bAddr K tbl fwd is).1
              ((basisBits (2 * N + (1 + bAddr))).symm κ)
              ((basisBits (2 * N + (1 + bAddr))).symm γ) •
            ket (Fin.addCases κ (chunkTrashFn (N := N) bAddr bufW K tbl κ)) from
        (Finset.sum_filter_of_ne (fun κ _ h ↦ by
          by_contra hne; exact h (by rw [hzero_rest κ hne, zero_smul]))).symm]
      symm
      refine Finset.sum_bij
        (fun κs _ ↦ Fin.addCases κs fun j ↦ γ (Fin.natAdd (2 * N) j))
        (fun κs _ ↦ by simp)
        (fun a _ b _ h ↦ funext fun j ↦ by
          have := congrFun h (Fin.castAdd (1 + bAddr) j); simpa using this)
        (fun κ hκ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
          refine ⟨fun j ↦ κ (Fin.castAdd (1 + bAddr) j), Finset.mem_univ _, funext fun q ↦ ?_⟩
          exact Fin.addCases (fun qk ↦ by simp) (fun qa ↦ by simpa using (congrFun hκ qa).symm) q)
        (fun κs _ ↦ by
          have hκr : (fun j : Fin (1 + bAddr) ↦
              Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j')) (Fin.natAdd (2 * N) j)) =
              (fun j : Fin (1 + bAddr) ↦ γ (Fin.natAdd (2 * N) j)) := by
            funext j; exact Fin.addCases_right j
          have ht : chunkTrashFn (N := N) bAddr bufW K tbl
              (Fin.addCases (motive := fun _ ↦ ZMod 2) κs fun j' ↦ γ (Fin.natAdd (2 * N) j')) =
              chunkTrashFn (N := N) bAddr bufW K tbl γ := by
            unfold chunkTrashFn
            simp only [Fin.addCases_right]
          have ht' : chunkTrashFn (N := N) bAddr (len * w) K tbl
              (fun i ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j')) i) =
              chunkTrashFn (N := N) bAddr (len * w) K tbl γ := ht
          simp only [Pi.zero_apply, zero_add, ht']
          congr 1
          unfold streamedGivensChunkUnitary
          dsimp only [blockDiagUnitary, blockDiagMat]
          have heq_r : (fun j : Fin (1 + bAddr) ↦
              basisBits (2 * N + (1 + bAddr)) ((basisBits (2 * N + (1 + bAddr))).symm
                (Fin.addCases (motive := fun _ ↦ ZMod 2) κs fun j' ↦ γ (Fin.natAdd (2 * N) j')))
                (Fin.natAdd (2 * N) j)) =
              (fun j : Fin (1 + bAddr) ↦
              basisBits (2 * N + (1 + bAddr)) ((basisBits (2 * N + (1 + bAddr))).symm γ)
                (Fin.natAdd (2 * N) j)) := by
            simpa [Equiv.apply_symm_apply] using hκr
          rw [ite_eq_left heq_r]
          simp only [Equiv.apply_symm_apply]
          have hleft : (fun j : Fin (2 * N) ↦
              Fin.addCases (motive := fun _ ↦ ZMod 2) κs (fun j' ↦ γ (Fin.natAdd (2 * N) j'))
                (Fin.castAdd (1 + bAddr) j)) = κs := funext fun j ↦ Fin.addCases_left j
          rw [hleft]
          unfold chunkTrashFn
          by_cases hc : γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) = 1
          · have hc' : γ (Fin.natAdd (2 * N) 0) = 1 := by
              have : (Fin.castAdd bAddr (0 : Fin 1) : Fin (1 + bAddr)) = 0 := Fin.ext (by simp)
              rwa [this] at hc
            rw [ite_eq_left hc, ite_eq_left hc']
            have hbv : bitsVal (basisBits bufW
                ⟨tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW,
                 Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩) =
                tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW :=
              congrArg Fin.val (Equiv.symm_apply_apply (basisBits bufW) _)
            have hmod : givensListOnSys (N := N) w start len hbound fwd is
                (tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ (len * w)) =
                givensListOnSys (N := N) w start len hbound fwd is
                (tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) := by
              unfold givensListOnSys
              refine congrArg (is.foldr · 1) (funext fun i ↦ funext fun acc ↦ ?_)
              congr 1; unfold givensGateOneOnSys
              have hd : decodeAngVal w i.val
                  (tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ (len * w)) =
                  decodeAngVal w i.val
                  (tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) := by
                unfold decodeAngVal
                refine congrArg bitsVal (funext fun b ↦ ?_)
                unfold decodeAngBit
                have hlt : i.val * w + b.val < len * w := by
                  have hi := i.isLt; have hb := b.isLt
                  calc i.val * w + b.val < i.val * w + w := by omega
                    _ = (i.val + 1) * w := by ring
                    _ ≤ len * w := Nat.mul_le_mul_right w hi
                rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
              simp only [hd]
            change (givensListOnSys (N := N) w start len hbound fwd is (bitsVal (basisBits bufW _))).1 _ _ = _
            rw [hbv]; dsimp only [bufW]; rw [hmod]
          · have hc' : γ (Fin.natAdd (2 * N) 0) ≠ 1 := by
              have : (Fin.castAdd bAddr (0 : Fin 1) : Fin (1 + bAddr)) = 0 := Fin.ext (by simp)
              rwa [this] at hc
            rw [ite_eq_right hc, ite_eq_right hc']
            have hbv0 : bitsVal (0 : BitAssignment (len * w)) = 0 := by
              have h0b : (0 : BitAssignment (len * w)) = basisBits (len * w) (0 : Fin (2 ^ (len * w))) := by
                funext i; simp [basisBits_eq_div_mod]
              rw [h0b]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits (len * w)) 0)
            rw [hbv0, givensListOnSys_zero]))
    hprep
    (fun bs _ Θ hΘ ↦ phaseOracleN_storeIndep v hru ctrl rPhLo rOH rPhHi rAncPh 0 lenPh hlenPh hboundPh
      hpl_oh hc_ph hc_ap hph_ap _ Θ hΘ)
    (fun bs _ ↦ by
      have hpo := phaseOracleN_cleanSim (Var := Var) v hru ctrl rPhLo rOH rPhHi rAncPh
        0 lenPh hlenPh hboundPh hpl_oh hc_ph hc_ap hph_ap hc_pl hc_oh hph_pl hph_oh hap_pl hap_oh
        (qroamPhaseTbl 0 bufW ru K tbl bs)
      have hsub_t : ∀ i, (((QRegister.singleton ctrl).concat rPhHi hc_ph).concat rPhLo
          (disjoint_concat_left hc_ph hc_pl hph_pl)) i = rKeep (phaseInChunkEmb N ru bPh i) := fun i ↦ by
        by_cases h0 : i.val = 0
        · have hi : i = Fin.castAdd ru (Fin.castAdd bPh 0) := Fin.ext h0
          rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_left,
            phaseInChunkEmb_apply, phaseInChunkEmbFn, dite_eq_left (by simp [Fin.val_castAdd])]
          simp [rKeep, rCA, QRegister.concat_apply_right, QRegister.concat_apply_left, QRegister.singleton_apply]
        · by_cases h1 : i.val < 1 + bPh
          · let j : Fin bPh := ⟨i.val - 1, by omega⟩
            have hi : i = Fin.castAdd ru (Fin.natAdd 1 j) :=
              Fin.ext (by simp [j, Fin.val_castAdd, Fin.val_natAdd]; omega)
            rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_right,
              phaseInChunkEmb_apply, phaseInChunkEmbFn,
              dite_eq_right (by simp [j, Fin.val_castAdd, Fin.val_natAdd]),
              dite_eq_left (by simp [j, Fin.val_castAdd, Fin.val_natAdd]; omega)]
            have hrw : rKeep.wires (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.natAdd ru
                ⟨(Fin.castAdd ru (Fin.natAdd 1 j)).val - 1, by simp [Fin.val_castAdd, Fin.val_natAdd]⟩))) =
                rAddr.wires ⟨ru + j.val, by omega⟩ := by
              dsimp only [rKeep, rCA]
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
              exact congrArg rAddr.wires (Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]))
            exact hrw.symm
          · let j : Fin ru := ⟨i.val - (1 + bPh), by have := i.isLt; omega⟩
            have hi : i = Fin.natAdd (1 + bPh) j :=
              Fin.ext (by simp [j, Fin.val_natAdd]; omega)
            rw [hi, QRegister.concat_apply_right, phaseInChunkEmb_apply, phaseInChunkEmbFn,
              dite_eq_right (by simp [j, Fin.val_natAdd]),
              dite_eq_right (by simp [j, Fin.val_natAdd])]
            have hrw : rKeep.wires (Fin.natAdd (2 * N) (Fin.natAdd 1 (Fin.castAdd bPh
                ⟨(Fin.natAdd (1 + bPh) j).val - (1 + bPh), by simp [Fin.val_natAdd]⟩))) =
                rAddr.wires ⟨0 + j.val, by omega⟩ := by
              dsimp only [rKeep, rCA]
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
              exact congrArg rAddr.wires (Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]))
            exact hrw.symm
      have hpo_sub := CleanSim.ofSubTarget (phaseInChunkEmb N ru bPh) hsub_t hpo
      have h_or : rOH.DisjointWires rAncPh := by
        rw [QRegister.disjoint_iff]; intro i j; exact (hap_oh.ne j i).symm
      have hpool := CleanSim.ofSubScratch (rPool := rAngBuf.concat rScr h_ts) h_k_tsc
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.castAdd _ ⟨a.val, by omega⟩, by
            change (rOH.concat rAncPh h_or).wires (Fin.castAdd bPh a) =
              (rAngBuf.concat rScr h_ts).wires (Fin.castAdd _ ⟨a.val, by omega⟩)
            rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl⟩)
          (fun c ↦ ⟨Fin.natAdd bufW (Fin.natAdd w (Fin.natAdd (w - 1) ⟨ru + c.val, by omega⟩)), by
            change (rOH.concat rAncPh h_or).wires (Fin.natAdd (2 ^ ru) c) =
              (rAngBuf.concat rScr h_ts).wires
                (Fin.natAdd bufW (Fin.natAdd w (Fin.natAdd (w - 1) ⟨ru + c.val, by omega⟩)))
            rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl⟩) i)
        hpo_sub
      rwa [phaseInChunkEmb_eq_signDiag (N := N) ru bPh bufW K tbl bs hlenK hboundK] at hpool)
  exact hgoal

/-! ## Section 3: Exact Bridge `givensListOnSys` ↔ `givensSweepUnitary` -/

/-- Exact equality between `givensListOnSys` loaded with `packAngChunk w 0 len (fun q ↦ 2 * k q)`
and `FermionSweep.givensSweepUnitary`! -/
theorem givensListOnSys_eq_sweep {N : ℕ} (hN : 0 < N) (w : ℕ) :
    ∀ (len : ℕ) (hbound : len ≤ N - 1) (k : ℕ → ℤ),
    let α : ℕ → ℝ := fun q ↦ 2 * (2 * π * (k q : ℝ) / (2 ^ w : ℝ))
    givensListOnSys (N := N) w 0 len (by omega) true (List.finRange len)
      (packAngChunk w 0 len (fun q ↦ 2 * k q)) =
    givensSweepUnitary (k := 2 * N) α len (by omega)
  | 0, _, _ => by simp [givensListOnSys, givensSweepUnitary]
  | m + 1, hbound, k => by
    dsimp only
    let α : ℕ → ℝ := fun q ↦ 2 * (2 * π * (k q : ℝ) / (2 ^ w : ℝ))
    have hstep : ∀ (is : List (Fin (m + 1))) (val : ℕ),
        givensListOnSys (N := N) w 0 (m + 1) (by omega) true is val =
          is.foldr (fun i acc ↦ acc * givensGateOneOnSys w 0 (m + 1) (by omega) true i val) 1 :=
      fun _ _ ↦ rfl
    rw [hstep, List.finRange_succ_last, List.foldr_append, List.foldr_cons, List.foldr_nil, one_mul]
    have hlast : givensGateOneOnSys (N := N) w 0 (m + 1) (by omega) true (Fin.last m)
        (packAngChunk w 0 (m + 1) (fun q ↦ 2 * k q)) =
        (QRegister.pair (⟨m, by omega⟩ : Fin (2 * N)) ⟨m + 1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).embedUnitary (givens2Unitary (α m)) := by
      unfold givensGateOneOnSys
      rw [decodeAngVal_packAngChunk w 0 (m + 1) (fun q ↦ 2 * k q) (Fin.last m)]
      simp only [Fin.val_last, zero_add, ite_true]
      congr 1
      have := givens2Unitary_encAng w (2 * k m)
      simpa [α, mul_div_assoc, mul_left_comm, mul_comm] using this
    have hpref : (List.map Fin.castSucc (List.finRange m)).foldr
          (fun i acc ↦ acc * givensGateOneOnSys (N := N) w 0 (m + 1) (by omega) true i
            (packAngChunk w 0 (m + 1) (fun q ↦ 2 * k q))) 1 =
        givensListOnSys (N := N) w 0 m (by omega) true (List.finRange m)
          (packAngChunk w 0 m (fun q ↦ 2 * k q)) := by
      rw [List.foldr_map]
      unfold givensListOnSys
      refine congrArg (List.foldr · 1 (List.finRange m)) (funext fun i ↦ funext fun acc ↦ ?_)
      congr 1
      unfold givensGateOneOnSys
      rw [decodeAngVal_packAngChunk w 0 (m + 1) (fun q ↦ 2 * k q) i.castSucc,
        decodeAngVal_packAngChunk w 0 m (fun q ↦ 2 * k q) i]
      rfl
    have hfold_last : ∀ (xs : List (Fin (m + 1))) (f : Fin (m + 1) → Unitary (2 ^ (2 * N))) (init : Unitary (2 ^ (2 * N))),
        xs.foldr (fun i acc ↦ acc * f i) init = init * xs.foldr (fun i acc ↦ acc * f i) 1 := by
      intro xs f init; induction xs generalizing init with
      | nil => simp
      | cons x xs ihx => simp only [List.foldr_cons]; rw [ihx init, mul_assoc]
    have hrew := hfold_last (List.map Fin.castSucc (List.finRange m))
      (fun i ↦ givensGateOneOnSys (N := N) w 0 (m + 1) (by omega) true i
        (packAngChunk w 0 (m + 1) (fun q ↦ 2 * k q)))
      (givensGateOneOnSys (N := N) w 0 (m + 1) (by omega) true (Fin.last m)
        (packAngChunk w 0 (m + 1) (fun q ↦ 2 * k q)))
    change (List.map Fin.castSucc (List.finRange m)).foldr _ _ = _
    rw [hrew, hlast, hpref, givensListOnSys_eq_sweep hN w m (by omega) k]
    rfl

end QuantumComputation.THC
