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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMProofs

/-!
# Full `CleanSim` Correctness Theorems for QROM, Phase Oracle, One-Hot, and SelectSwap

Proves (with `0` `sorry`, `0` `TOFF`):
- `unaryIterEffIdx`, `qromEffUnitary`, `phaseEffUnitary`: exact unitaries realized by
  `unaryIterCtrl` on all basis states, agreeing with `tbl (lo + regVal rAddr)` whenever
  `regVal rAddr < len`.
- `unaryIterQROM_cleanSim`: `CleanSim` for `unaryIterCtrl` with `cnotFanout` leaves
  (`4 * (len - 1)` `T`, `0` `TOFF`, `b` clean ancillas).
- `unaryIterCZ_cleanSim`: `CleanSim` for `unaryIterCtrl` with `czFanout` leaves
  (`4 * (len - 1)` `T`, `0` `TOFF`, `b` clean ancillas).
- `CleanSim.andBracket_diag` & `oneHotBracket_cleanSim`: exact `CleanSim` proof for
  `oneHotBracket` (`4 * (2^b - 2)` `T`, `0` `TOFF`, `0` extra ancillas, `0` `T` uncompute).
- `phaseOracle` & `phaseOracle_cleanSim`: `oneHotBracket` + `unaryIterCZ`
  (`4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`).
- `cswapSelectTree_cleanSim`: `CleanSim` for `cswapSelectTree` (`4 * (2^r - 1) * w` `T`,
  `0` `TOFF`, `1` clean ancilla), plus `selectSwapPerm` / `selectSwapPerm_slot0`.
- `wp_measureBatch_phaseFix` & `qroamSelectSwap_cleanSim`: exact `SelectSwap` QROAM with
  early X-basis measurement reset and `phaseOracle` fixup (zero `Stage 2†`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Exact Recursive Action of `unaryIterCtrl` -/

/-- Effective table index selected by `unaryIterCtrl` on address bits `addr`. -/
noncomputable def unaryIterEffIdx : ∀ (b : ℕ), ℕ → ℕ → (Fin b → ZMod 2) → ℕ
  | 0, lo, _, _ => lo
  | b + 1, lo, len, addr =>
    let loBits : Fin b → ZMod 2 := fun i ↦ addr ⟨i.val, by omega⟩
    let msb := addr ⟨b, by omega⟩
    if len ≤ 2 ^ b then unaryIterEffIdx b lo len loBits
    else if msb = 0 then unaryIterEffIdx b lo (2 ^ b) loBits
    else unaryIterEffIdx b (lo + 2 ^ b) (len - 2 ^ b) loBits

theorem unaryIterEffIdx_eq_of_lt :
    ∀ (b lo len : ℕ) (addr : Fin b → ZMod 2),
      bitsVal addr < len →
      unaryIterEffIdx b lo len addr = lo + bitsVal addr
  | 0, lo, _, addr, _ => by
    have : bitsVal addr = 0 := by simp [bitsVal]
    simp [unaryIterEffIdx, this]
  | b + 1, lo, len, addr, hlt => by
    unfold unaryIterEffIdx; dsimp only
    let loBits : Fin b → ZMod 2 := fun i ↦ addr ⟨i.val, by omega⟩
    let msb := addr ⟨b, by omega⟩
    have hsplit : bitsVal addr = bitsVal loBits + msb.val * 2 ^ b := by
      have hdiv : bitsVal addr / 2 ^ b = msb.val := by
        have h1 := basisBits_val_eq_div_mod addr ⟨b, Nat.lt_succ_self b⟩
        have hlt : bitsVal addr / 2 ^ b < 2 := by
          have := bitsVal_lt addr; rw [pow_succ] at this
          exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ b)).mpr (by linarith)
        rw [Nat.mod_eq_of_lt hlt] at h1
        exact h1.symm
      have hmod : bitsVal addr % 2 ^ b = bitsVal loBits := by
        have hlt : bitsVal addr % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
        have heq : (⟨bitsVal addr % 2 ^ b, hlt⟩ : Fin (2 ^ b)) =
            (basisBits b).symm loBits := by
          apply (basisBits b).injective; rw [Equiv.apply_symm_apply]; funext i
          rw [basisBits_eq_div_mod]
          apply ZMod.val_injective 2
          rw [basisBits_val_eq_div_mod addr ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self b)⟩]
          have htb : (bitsVal addr % 2 ^ b / 2 ^ i.val) % 2 = (bitsVal addr / 2 ^ i.val) % 2 := by
            have := Nat.testBit_mod_two_pow (bitsVal addr) b i.val
            simp only [i.isLt, decide_true, Bool.true_and,
              Nat.testBit_eq_decide_div_mod_eq] at this
            have h1 : bitsVal addr % 2 ^ b / 2 ^ i.val % 2 < 2 := Nat.mod_lt _ (by decide)
            have h2 : bitsVal addr / 2 ^ i.val % 2 < 2 := Nat.mod_lt _ (by decide)
            by_cases hA : bitsVal addr % 2 ^ b / 2 ^ i.val % 2 = 1 <;>
              by_cases hB : bitsVal addr / 2 ^ i.val % 2 = 1 <;> simp_all
          simpa [ZMod.val_natCast] using htb
        exact (congrArg Fin.val heq)
      have hdm := Nat.div_add_mod (bitsVal addr) (2 ^ b)
      rw [hdiv, hmod] at hdm
      linarith
    have hlo_lt : bitsVal loBits < 2 ^ b := bitsVal_lt loBits
    split_ifs with hle hm
    · have hmsb0 : msb = 0 := by
        rcases bit_cases msb with h | h
        · exact h
        · exfalso; rw [h, ZMod.val_one, one_mul] at hsplit; omega
      have heq : bitsVal addr = bitsVal loBits := by
        rw [hsplit, hmsb0, ZMod.val_zero, zero_mul, add_zero]
      rw [heq] at hlt ⊢
      exact unaryIterEffIdx_eq_of_lt b lo len loBits hlt
    · have heq : bitsVal addr = bitsVal loBits := by
        dsimp only [msb] at hsplit; rw [hsplit, hm, ZMod.val_zero, zero_mul, add_zero]
      rw [heq] at hlt ⊢
      exact unaryIterEffIdx_eq_of_lt b lo (2 ^ b) loBits hlo_lt
    · have hm1 : msb = 1 := by
        rcases bit_cases msb with h | h
        · exact absurd h hm
        · exact h
      have heq : bitsVal addr = bitsVal loBits + 2 ^ b := by
        rw [hsplit, hm1, ZMod.val_one, one_mul]
      rw [heq] at hlt ⊢
      have ih := unaryIterEffIdx_eq_of_lt b (lo + 2 ^ b) (len - 2 ^ b) loBits (by omega)
      rw [ih]; omega

theorem unaryIterEffIdx_lt :
    ∀ (b lo len : ℕ) (addr : Fin b → ZMod 2),
      0 < len → lo ≤ unaryIterEffIdx b lo len addr ∧ unaryIterEffIdx b lo len addr < lo + len
  | 0, lo, len, _, hlen => by unfold unaryIterEffIdx; omega
  | b + 1, lo, len, addr, hlen => by
    unfold unaryIterEffIdx; dsimp only
    split_ifs with hle hm
    · exact unaryIterEffIdx_lt b lo len _ hlen
    · have h1 := unaryIterEffIdx_lt b lo (2 ^ b) (fun i ↦ addr ⟨i.val, by omega⟩) (by positivity)
      omega
    · have h1 := unaryIterEffIdx_lt b (lo + 2 ^ b) (len - 2 ^ b)
        (fun i ↦ addr ⟨i.val, by omega⟩) (by omega)
      have hgt : 2 ^ b < len := Nat.lt_of_not_ge hle
      exact ⟨le_trans (Nat.le_add_right lo (2 ^ b)) h1.1,
        lt_of_lt_of_le h1.2 (by rw [add_assoc, Nat.add_sub_cancel' (le_of_lt hgt)])⟩

/-- Exact bit-action of `unaryIterCtrl` with `cnotFanout` leaves on `|ctrl, rAddr, rOut⟩`. -/
noncomputable def qromEffFun (b w lo len : ℕ) (tbl : ℕ → ℕ)
    (γ : BitAssignment (1 + (b + w))) : BitAssignment (1 + (b + w)) :=
  let idx := unaryIterEffIdx b lo len (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i)))
  if γ 0 = 1 then
    fun q ↦
      if hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = q then
        γ q + (((tbl idx).testBit (Classical.choose hq).val).toNat : ZMod 2)
      else γ q
  else γ

theorem qromEffFun_invol (b w lo len : ℕ) (tbl : ℕ → ℕ) (γ) :
    qromEffFun b w lo len tbl (qromEffFun b w lo len tbl γ) = γ := by
  have h0 : ∀ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) ≠ (0 : Fin (1 + (b + w))) := by
    intro i h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this
  have ha : ∀ (j : Fin b) (i : Fin w),
      Fin.natAdd 1 (Fin.natAdd b i) ≠ Fin.natAdd 1 (Fin.castAdd w j) := by
    intro j i h; have := congrArg Fin.val h
    simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  unfold qromEffFun; dsimp only
  by_cases hc : γ 0 = 1
  · rw [if_pos hc]
    have h0' : (if hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = 0 then
        γ 0 + (((tbl (unaryIterEffIdx b lo len
          (fun i ↦ γ (Fin.natAdd 1 (Fin.castAdd w i))))).testBit
            (Classical.choose hq).val).toNat : ZMod 2)
        else γ 0) = γ 0 := by
      have : ¬∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = 0 := by rintro ⟨i, hi⟩; exact h0 i hi
      rw [dif_neg this]
    have ha' : (fun j : Fin b ↦
        if hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = Fin.natAdd 1 (Fin.castAdd w j) then
          γ (Fin.natAdd 1 (Fin.castAdd w j)) +
            (((tbl (unaryIterEffIdx b lo len
              (fun i ↦ γ (Fin.natAdd 1 (Fin.castAdd w i))))).testBit
                (Classical.choose hq).val).toNat : ZMod 2)
        else γ (Fin.natAdd 1 (Fin.castAdd w j))) =
        (fun j : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w j))) := by
      funext j
      have : ¬∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = Fin.natAdd 1 (Fin.castAdd w j) := by
        rintro ⟨i, hi⟩; exact ha j i hi
      rw [dif_neg this]
    rw [h0', ha', if_pos hc]
    funext q
    by_cases hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = q
    · simp only [hq, ↓reduceDIte, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [hq, ↓reduceDIte]
  · simp [hc]

/-- Exact unitary realized by `unaryIterCtrl` with `cnotFanout` leaves on all basis states. -/
noncomputable def qromEffUnitary (b w lo len : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ (1 + (b + w))) :=
  bitPermUnitary ⟨qromEffFun b w lo len tbl, qromEffFun b w lo len tbl,
    qromEffFun_invol b w lo len tbl, qromEffFun_invol b w lo len tbl⟩

/-- Exact diagonal unitary realized by `unaryIterCtrl` with `czFanout` leaves on all basis states. -/
noncomputable def phaseEffUnitary (b w lo len : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ (1 + (b + w))) :=
  let f : Fin (2 ^ (1 + (b + w))) → ℂ := fun k ↦
    let γ := basisBits (1 + (b + w)) k
    let idx := unaryIterEffIdx b lo len (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i)))
    if γ 0 = 1 then
      (-1 : ℂ) ^ (∑ i : Fin w,
        if (tbl idx).testBit i.val then (γ (Fin.natAdd 1 (Fin.natAdd b i))).val else 0)
    else 1
  ⟨Matrix.diagonal f, by
    have hpm : ∀ k, f k = 1 ∨ f k = -1 := fun k ↦ by
      dsimp only [f]; split_ifs
      · exact neg_one_pow_eq_or ℂ _
      · exact Or.inl rfl
    have hsq : ∀ z : ℂ, (z = 1 ∨ z = -1) → star z * z = 1 ∧ z * star z = 1 := by
      rintro z (rfl | rfl) <;> simp
    constructor <;> (
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]
        first | exact (hsq _ (hpm i)).1 | exact (hsq _ (hpm i)).2
      · rw [if_neg h, if_neg h])⟩

theorem ket_qromEffUnitary {b w n : ℕ} (ctrl : Wire n) (rAddr : QRegister b n)
    (rOut : QRegister w n)
    (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hao : rAddr.DisjointWires rOut)
    (lo len : ℕ) (tbl : ℕ → ℕ) (β : BitAssignment n) :
    let h_c_ao : (QRegister.singleton ctrl).DisjointWires (rAddr.concat rOut hao) :=
      disjoint_concat_right hao hca hco
    (((QRegister.singleton ctrl).concat (rAddr.concat rOut hao) h_c_ao).embedUnitary
      (qromEffUnitary b w lo len tbl)).1 *ᵥ ket β =
    ket (if β ctrl = 1 then
      xorMaskBit rOut (tbl (unaryIterEffIdx b lo len (fun i ↦ β (rAddr i)))) β
    else β) := by
  intro h_c_ao
  let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao) h_c_ao
  rw [qromEffUnitary, embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1
  have hctrl : rR 0 = ctrl := by
    change ((QRegister.singleton ctrl).concat _ _) (Fin.castAdd _ 0) = ctrl
    rw [QRegister.concat_apply_left]; rfl
  have hrA : ∀ i : Fin b, rR (Fin.natAdd 1 (Fin.castAdd w i)) = rAddr i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hrO : ∀ i : Fin w, rR (Fin.natAdd 1 (Fin.natAdd b i)) = rOut i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
  have hctrl' : β (rR 0) = β ctrl := congrArg β hctrl
  have haddr : (fun i : Fin b ↦ β (rR (Fin.natAdd 1 (Fin.castAdd w i)))) =
      (fun i : Fin b ↦ β (rAddr i)) := funext fun i ↦ congrArg β (hrA i)
  funext q
  by_cases hq : q ∈ Set.range rR.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    change qromEffFun b w lo len tbl (fun i ↦ β (rR i)) idx = _
    unfold qromEffFun; dsimp only
    simp only [hctrl', haddr]
    by_cases hc : β ctrl = 1
    · rw [if_pos hc, if_pos hc]; unfold xorMaskBit
      by_cases hi : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = idx
      · rcases hi with ⟨i, rfl⟩
        have h1 : ∃ i' : Fin w, Fin.natAdd 1 (Fin.natAdd b i') = Fin.natAdd 1 (Fin.natAdd b i) :=
          ⟨i, rfl⟩
        have h2 : ∃ i' : Fin w, rOut i' = rR (Fin.natAdd 1 (Fin.natAdd b i)) :=
          ⟨i, (hrO i).symm⟩
        rw [dif_pos h1, dif_pos h2]
        have hc1 : Classical.choose h1 = i := by
          have := congrArg Fin.val (Classical.choose_spec h1)
          simp only [Fin.val_natAdd] at this
          exact Fin.ext (by omega)
        have hc2 : Classical.choose h2 = i := by
          have hs : rOut (Classical.choose h2) = rR (Fin.natAdd 1 (Fin.natAdd b i)) :=
            Classical.choose_spec h2
          have heq : rOut (Classical.choose h2) = rOut i := hs.trans (hrO i)
          exact rOut.wires.injective heq
        rw [hc1, hc2]
      · have h2 : ¬∃ i' : Fin w, rOut i' = rR idx := by
          rintro ⟨i', hi'⟩; apply hi; exact ⟨i', rR.wires.injective ((hrO i').trans hi')⟩
        rw [dif_neg hi, dif_neg h2]
    · rw [if_neg hc, if_neg hc]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
    by_cases hc : β ctrl = 1
    · rw [if_pos hc]; unfold xorMaskBit
      have h2 : ¬∃ i' : Fin w, rOut i' = q := by
        rintro ⟨i', rfl⟩; exact hq ⟨Fin.natAdd 1 (Fin.natAdd b i'), hrO i'⟩
      rw [dif_neg h2]
    · rw [if_neg hc]

theorem ket_phaseEffUnitary {b w n : ℕ} (ctrl : Wire n) (rAddr : QRegister b n)
    (rOut : QRegister w n)
    (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hao : rAddr.DisjointWires rOut)
    (lo len : ℕ) (tbl : ℕ → ℕ) (β : BitAssignment n) :
    let h_c_ao : (QRegister.singleton ctrl).DisjointWires (rAddr.concat rOut hao) :=
      disjoint_concat_right hao hca hco
    (((QRegister.singleton ctrl).concat (rAddr.concat rOut hao) h_c_ao).embedUnitary
      (phaseEffUnitary b w lo len tbl)).1 *ᵥ ket β =
    ((if β ctrl = 1 then
      (-1 : ℂ) ^ maskParity rOut (tbl (unaryIterEffIdx b lo len (fun i ↦ β (rAddr i)))) β
    else 1) • ket β) := by
  intro h_c_ao
  let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao) h_c_ao
  have hctrl : rR 0 = ctrl := by
    change ((QRegister.singleton ctrl).concat _ _) (Fin.castAdd _ 0) = ctrl
    rw [QRegister.concat_apply_left]; rfl
  have hrA : ∀ i : Fin b, rR (Fin.natAdd 1 (Fin.castAdd w i)) = rAddr i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hrO : ∀ i : Fin w, rR (Fin.natAdd 1 (Fin.natAdd b i)) = rOut i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
  rw [phaseEffUnitary, QRegister.embedUnitary_val, QRegister.embedMatrix_diagonal]
  funext i
  rw [Matrix.mulVec_diagonal]
  simp only [ket, basisState, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = (basisBits n).symm β
  · subst hi; rw [Pi.single_eq_same, mul_one]
    have hbb : ∀ idx : Fin (1 + (b + w)),
        basisBits (1 + (b + w)) (rR.extractIndex ((basisBits n).symm β)) idx = β (rR idx) := by
      intro idx; rw [QRegister.basisBits_extractIndex]
      exact congrFun (Equiv.apply_symm_apply (basisBits n) β) (rR idx)
    have hctrl' : β (rR 0) = β ctrl := congrArg β hctrl
    have haddr : (fun i : Fin b ↦ β (rR (Fin.natAdd 1 (Fin.castAdd w i)))) =
        (fun i : Fin b ↦ β (rAddr i)) := funext fun j ↦ congrArg β (hrA j)
    have hbb' : ∀ idx : Fin (1 + (b + w)),
        basisBits (1 + (b + w))
          (((QRegister.singleton ctrl).concat (rAddr.concat rOut hao) h_c_ao).extractIndex
            ((basisBits n).symm β)) idx = β (rR idx) := hbb
    rw [mul_one]
    change (if basisBits (1 + (b + w))
        (((QRegister.singleton ctrl).concat (rAddr.concat rOut hao) h_c_ao).extractIndex
          ((basisBits n).symm β)) 0 = 1 then _ else _) = _
    simp only [hbb', hctrl', haddr, hrO]
    split_ifs <;> rfl
  · simp [Pi.single_eq_of_ne hi]

/-! ## Section 2: General `CleanSim` for `unaryIterCtrl` (Both `cnotFanout` & `czFanout`) -/

private def mkEmbLo (b w : ℕ) : QRegister (1 + (b + w)) (1 + ((b + 1) + w)) :=
  { wires :=
      { toFun := fun i ↦
          if h0 : i.val = 0 then 0
          else if ha : i.val < 1 + b then
            Fin.natAdd 1 (Fin.castAdd w ⟨i.val - 1, by omega⟩)
          else
            Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨i.val - (1 + b), by omega⟩)
        inj' := by
          intro x y hxy; have hv := congrArg Fin.val hxy
          have hval : ∀ p : Fin (1 + (b + w)),
              (if h0 : p.val = 0 then (0 : Fin (1 + ((b + 1) + w)))
               else if ha : p.val < 1 + b then
                 Fin.natAdd 1 (Fin.castAdd w ⟨p.val - 1, by omega⟩)
               else
                 Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨p.val - (1 + b), by omega⟩)).val =
              (if p.val = 0 then 0
               else if p.val < 1 + b then p.val
               else 1 + (b + 1) + (p.val - (1 + b))) := by
            intro p; by_cases h1 : p.val = 0
            · simp [h1]
            · by_cases h2 : p.val < 1 + b
              · simp [h1, h2, Fin.val_natAdd, Fin.val_castAdd]; omega
              · simp [h1, h2, Fin.val_natAdd]; omega
          have heq : (if x.val = 0 then 0
               else if x.val < 1 + b then x.val
               else 1 + (b + 1) + (x.val - (1 + b))) =
              (if y.val = 0 then 0
               else if y.val < 1 + b then y.val
               else 1 + (b + 1) + (y.val - (1 + b))) := by
            rw [← hval x, ← hval y]; exact hv
          apply Fin.ext; split_ifs at heq <;> have := x.isLt <;> have := y.isLt <;> omega } }

private def mkEmbSub (b w : ℕ) : QRegister (1 + (b + w)) ((1 + ((b + 1) + w)) + 1) :=
  { wires :=
      { toFun := fun i ↦
          if h0 : i.val = 0 then Fin.natAdd (1 + ((b + 1) + w)) 0
          else if ha : i.val < 1 + b then
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd w ⟨i.val - 1, by omega⟩))
          else
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨i.val - (1 + b), by omega⟩))
        inj' := by
          intro x y hxy; have hv := congrArg Fin.val hxy
          have hval : ∀ p : Fin (1 + (b + w)),
              (if h0 : p.val = 0 then Fin.natAdd (1 + ((b + 1) + w)) (0 : Fin 1)
               else if ha : p.val < 1 + b then
                 Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd w ⟨p.val - 1, by omega⟩))
               else
                 Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨p.val - (1 + b), by omega⟩))).val =
              (if p.val = 0 then 1 + ((b + 1) + w)
               else if p.val < 1 + b then p.val
               else 1 + (b + 1) + (p.val - (1 + b))) := by
            intro p; by_cases h1 : p.val = 0
            · simp [h1, Fin.val_natAdd]
            · by_cases h2 : p.val < 1 + b
              · simp [h1, h2, Fin.val_natAdd, Fin.val_castAdd]; omega
              · simp [h1, h2, Fin.val_natAdd, Fin.val_castAdd]; omega
          have heq : (if x.val = 0 then 1 + ((b + 1) + w)
               else if x.val < 1 + b then x.val
               else 1 + (b + 1) + (x.val - (1 + b))) =
              (if y.val = 0 then 1 + ((b + 1) + w)
               else if y.val < 1 + b then y.val
               else 1 + (b + 1) + (y.val - (1 + b))) := by
            rw [← hval x, ← hval y]; exact hv
          apply Fin.ext; split_ifs at heq <;> have := x.isLt <;> have := y.isLt <;> omega } }

private def mkLoReg {b n : ℕ} (rAddr : QRegister (b + 1) n) : QRegister b n :=
  { wires := ⟨fun i ↦ rAddr ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self b)⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (rAddr.wires.injective h))⟩ }

private theorem mkEmbLo_comp {b w n : ℕ} (ctrl : Wire n) (rAddr : QRegister (b + 1) n)
    (rOut : QRegister w n)
    (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hao : rAddr.DisjointWires rOut) :
    let rLo := mkLoReg rAddr
    let hcaLo : (QRegister.singleton ctrl).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact hca.ne i ⟨j.val, by omega⟩
    let haoLo : rLo.DisjointWires rOut := by
      rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    ∀ i, ((QRegister.singleton ctrl).concat (rLo.concat rOut haoLo)
      (disjoint_concat_right haoLo hcaLo hco)) i = rR (mkEmbLo b w i) := by
  intro rLo hcaLo haoLo rR idx
  refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun io ↦ ?_)) idx
  · cases Subsingleton.elim i0 0
    have h : mkEmbLo b w (Fin.castAdd _ 0) = Fin.castAdd _ 0 := by apply Fin.ext; rfl
    rw [h, QRegister.concat_apply_left, QRegister.singleton_apply]
    dsimp only [rR]; rw [QRegister.concat_apply_left, QRegister.singleton_apply]
  · have h : mkEmbLo b w (Fin.natAdd 1 (Fin.castAdd w ia)) =
        Fin.natAdd 1 (Fin.castAdd w ⟨ia.val, by omega⟩) := by
      apply Fin.ext; dsimp only [mkEmbLo]
      change Fin.val (if h0 : _ then _ else _) = _
      rw [dite_eq_right (by simp [Fin.val_natAdd]),
        dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd])]
      simp [Fin.val_natAdd, Fin.val_castAdd]
    rw [h, QRegister.concat_apply_right, QRegister.concat_apply_left]
    dsimp only [rR, rLo, mkLoReg]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    rfl
  · have h : mkEmbLo b w (Fin.natAdd 1 (Fin.natAdd b io)) =
        Fin.natAdd 1 (Fin.natAdd (b + 1) io) := by
      apply Fin.ext; dsimp only [mkEmbLo]
      change Fin.val (if h0 : _ then _ else _) = _
      rw [dite_eq_right (by simp [Fin.val_natAdd]),
        dite_eq_right (by simp [Fin.val_natAdd])]
      simp [Fin.val_natAdd]; omega
    rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right]
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]

private theorem mkEmbSub_comp {b w n : ℕ} (ctrl anc0 : Wire n) (rAddr : QRegister (b + 1) n)
    (rOut : QRegister w n)
    (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hao : rAddr.DisjointWires rOut)
    (h_ra : ((QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)).DisjointWires (QRegister.singleton anc0))
    (ha0_lo : (QRegister.singleton anc0).DisjointWires (mkLoReg rAddr))
    (ha0_o : (QRegister.singleton anc0).DisjointWires rOut) :
    let rLo := mkLoReg rAddr
    let haoLo : rLo.DisjointWires rOut := by
      rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    ∀ i, ((QRegister.singleton anc0).concat (rLo.concat rOut haoLo)
      (disjoint_concat_right haoLo ha0_lo ha0_o)) i =
      (rR.concat (QRegister.singleton anc0) h_ra) (mkEmbSub b w i) := by
  intro rLo haoLo rR idx
  refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun io ↦ ?_)) idx
  · cases Subsingleton.elim i0 0
    have h : mkEmbSub b w (Fin.castAdd (b + w) (0 : Fin 1)) =
        Fin.natAdd (1 + ((b + 1) + w)) (0 : Fin 1) := by
      apply Fin.ext
      change Fin.val (mkEmbSub b w (Fin.castAdd (b + w) (0 : Fin 1))) = _
      unfold mkEmbSub
      change Fin.val (if h0 : (Fin.castAdd (b + w) (0 : Fin 1)).val = 0 then
          Fin.natAdd (1 + ((b + 1) + w)) (0 : Fin 1)
        else if ha : (Fin.castAdd (b + w) (0 : Fin 1)).val < 1 + b then
          Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd w ⟨(Fin.castAdd (b + w) (0 : Fin 1)).val - 1, by omega⟩))
        else Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨(Fin.castAdd (b + w) (0 : Fin 1)).val - (1 + b), by omega⟩))) = _
      simp [Fin.val_castAdd]
    rw [h, QRegister.concat_apply_left, QRegister.singleton_apply, QRegister.concat_apply_right,
      QRegister.singleton_apply]
  · have h : mkEmbSub b w (Fin.natAdd 1 (Fin.castAdd w ia)) =
        Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd w ⟨ia.val, by omega⟩)) := by
      apply Fin.ext; dsimp only [mkEmbSub]
      change Fin.val (if h0 : _ then _ else _) = _
      rw [dite_eq_right (by simp [Fin.val_natAdd]),
        dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd])]
      simp [Fin.val_natAdd, Fin.val_castAdd]
    rw [h, QRegister.concat_apply_right, QRegister.concat_apply_left, QRegister.concat_apply_left]
    dsimp only [rR, rLo, mkLoReg]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    rfl
  · have h : mkEmbSub b w (Fin.natAdd 1 (Fin.natAdd b io)) =
        Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (b + 1) io)) := by
      apply Fin.ext; dsimp only [mkEmbSub]
      change Fin.val (if h0 : _ then _ else _) = _
      rw [dite_eq_right (by simp [Fin.val_natAdd]),
        dite_eq_right (by simp [Fin.val_natAdd])]
      simp [Fin.val_natAdd]; omega
    rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]

set_option maxHeartbeats 800000 in
/-- Reusable dual-branch step for `unaryIterCtrl` (`X msb; andBracket v ctrl msb anc0
(lo; CNOT ctrl anc0; hi; CNOT ctrl anc0); X msb`). -/
private theorem unaryIter_dual_step {Var : Type} [DecidableEq Var] {b w n : ℕ}
    (v : Var) (ctrl : Wire n) (rAddr : QRegister (b + 1) n) (rOut : QRegister w n)
    (rAnc : QRegister (b + 1) n)
    (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (hcan : (QRegister.singleton ctrl).DisjointWires rAnc)
    (haa : rAddr.DisjointWires rAnc)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hao : rAddr.DisjointWires rOut)
    (hano : rAnc.DisjointWires rOut)
    (U_lo U_hi : Unitary (2 ^ (1 + (b + w))))
    (U_full : Unitary (2 ^ (1 + ((b + 1) + w))))
    (P_lo P_hi : DynamicCircuit Var n)
    (hLo' : CleanSim
      ((QRegister.singleton (rAnc 0)).concat ((mkLoReg rAddr).concat rOut
        (by rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j))
        (disjoint_concat_right _
          (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
              exact (haa.ne ⟨j.val, by omega⟩ 0).symm)
          (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
              exact hano.ne 0 j)))
      (tailReg rAnc) U_lo P_lo)
    (hHi' : CleanSim
      ((QRegister.singleton (rAnc 0)).concat ((mkLoReg rAddr).concat rOut
        (by rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j))
        (disjoint_concat_right _
          (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
              exact (haa.ne ⟨j.val, by omega⟩ 0).symm)
          (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
              exact hano.ne 0 j)))
      (tailReg rAnc) U_hi P_hi)
    (hsplit : ∀ β : BitAssignment n,
      let rLo := mkLoReg rAddr
      let haoLo : rLo.DisjointWires rOut := by
        rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
      let ha0_lo : (QRegister.singleton (rAnc 0)).DisjointWires rLo := by
        rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
        exact (haa.ne ⟨j.val, by omega⟩ 0).symm
      let ha0_o : (QRegister.singleton (rAnc 0)).DisjointWires rOut := by
        rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
        exact hano.ne 0 j
      let rSub := (QRegister.singleton (rAnc 0)).concat (rLo.concat rOut haoLo)
        (disjoint_concat_right haoLo ha0_lo ha0_o)
      let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
        (disjoint_concat_right hao hca hco)
      let msb := rAddr ⟨b, Nat.lt_succ_self b⟩
      let anc0 := rAnc 0
      let Xm := (Circuit.X msb).eval.1
      let Cca := (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)).eval.1
      let Tanc := (Circuit.TOFF ctrl msb anc0
        (hca.ne 0 ⟨b, by omega⟩) (hcan.ne 0 0) (haa.ne ⟨b, by omega⟩ 0)).eval.1
      let P0 := (QRegister.singleton anc0).basisOutcomeProjector 0
      (P0 * Tanc * (Cca * (rSub.embedUnitary U_hi).1 * Cca * (rSub.embedUnitary U_lo).1)) *ᵥ ket β =
        (P0 * (Xm * (rR.embedUnitary U_full).1 * Xm) * Tanc) *ᵥ ket β) :
    let msb := rAddr ⟨b, Nat.lt_succ_self b⟩
    let anc0 := rAnc 0
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    CleanSim rR rAnc U_full
      (.seq (.circuit (Circuit.X msb))
        (.seq (DynamicCircuit.andCompute (Var := Var) ctrl msb anc0
            (hcan.ne 0 0) (haa.ne ⟨b, by omega⟩ 0))
          (.seq P_lo
            (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
              (.seq P_hi
                (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
                  (.seq (DynamicCircuit.andUncompute v ctrl msb anc0 (hca.ne 0 ⟨b, by omega⟩))
                    (.circuit (Circuit.X msb))))))))) := by
  intro msb anc0 rR
  let rALo := tailReg rAnc
  let rLo := mkLoReg rAddr
  have h_ra : rR.DisjointWires (QRegister.singleton anc0) :=
    disjoint_concat_left _ (by rw [QRegister.disjoint_iff]; intro i j; exact hcan.ne i 0)
      (disjoint_concat_left hao (by rw [QRegister.disjoint_iff]; intro i j; exact haa.ne i 0)
        (by rw [QRegister.disjoint_iff]; intro i j; exact (hano.ne 0 i).symm))
  have h_ral : rR.DisjointWires rALo :=
    disjoint_concat_left _ (tailReg_disjoint_right hcan)
      (disjoint_concat_left hao (tailReg_disjoint_right haa) (tailReg_disjoint_right hano.symm))
  have h_a_al : (QRegister.singleton anc0).DisjointWires rALo :=
    QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
  have hdisj : rR.DisjointWires rAnc := by
    rw [QRegister.disjoint_iff]; intro i j
    refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun io ↦ ?_)) i
    · cases Subsingleton.elim i0 0; simpa [rR, QRegister.concat_apply_left] using hcan.ne 0 j
    · simpa [rR, QRegister.concat_apply_right, QRegister.concat_apply_left] using haa.ne ia j
    · simpa [rR, QRegister.concat_apply_right, QRegister.concat_apply_right] using (hano.ne j io).symm
  let rExt := rR.concat (QRegister.singleton anc0) h_ra
  have h_ext_al : rExt.DisjointWires rALo := disjoint_concat_left h_ra h_ral h_a_al
  have ha0_lo : (QRegister.singleton anc0).DisjointWires rLo := by
    rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
    exact (haa.ne ⟨j.val, by omega⟩ 0).symm
  have ha0_o : (QRegister.singleton anc0).DisjointWires rOut := by
    rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]; exact hano.ne 0 j
  have haoLo : rLo.DisjointWires rOut := by
    rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
  let rSub := (QRegister.singleton anc0).concat (rLo.concat rOut haoLo)
    (disjoint_concat_right haoLo ha0_lo ha0_o)
  have hcompSub := mkEmbSub_comp ctrl anc0 rAddr rOut hca hco hao h_ra ha0_lo ha0_o
  have hLoExt := CleanSim.ofSubTarget (mkEmbSub b w) hcompSub hLo'
  have hHiExt := CleanSim.ofSubTarget (mkEmbSub b w) hcompSub hHi'
  let ic : Wire (1 + ((b + 1) + w)) := 0
  let im : Wire (1 + ((b + 1) + w)) := Fin.natAdd 1 (Fin.castAdd w ⟨b, by omega⟩)
  have hric : rR ic = ctrl := by
    dsimp only [rR, ic]; rw [show (0 : Fin (1 + ((b + 1) + w))) = Fin.castAdd _ 0 from rfl,
      QRegister.concat_apply_left]; rfl
  have hrim : rR im = msb := by
    dsimp only [rR, im, msb]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have him_ic : ic ≠ im := by
    intro h; have hv := congrArg Fin.val h; simp [ic, im, Fin.val_natAdd] at hv; omega
  have hXm_on : (Circuit.X im).onRegister rR = Circuit.X msb := by
    simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
      heq_eq_eq, true_and]
    ext j; fin_cases j; exact congrArg Fin.val hrim
  have hCca_ne : Fin.castAdd 1 ic ≠ Fin.natAdd (1 + ((b + 1) + w)) 0 := by
    intro h; have := congrArg Fin.val h; simp [ic, Fin.val_natAdd, Fin.val_castAdd] at this; omega
  have hCca_on :
      (Circuit.CNOT (Fin.castAdd 1 ic) (Fin.natAdd (1 + ((b + 1) + w)) 0) hCca_ne).onRegister rExt =
      Circuit.CNOT ctrl anc0 (hcan.ne 0 0) := by
    have h1 : rExt (Fin.castAdd 1 ic) = ctrl := by
      dsimp only [rExt]; rw [QRegister.concat_apply_left, hric]
    have h2 : rExt (Fin.natAdd (1 + ((b + 1) + w)) 0) = anc0 := by
      dsimp only [rExt]; rw [QRegister.concat_apply_right]; rfl
    simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
      heq_eq_eq, true_and]
    ext j; fin_cases j
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  have hXm := CleanSim.ofCircuit (Var := Var) rR rAnc hdisj (Circuit.X im)
  rw [hXm_on] at hXm
  have hCca := CleanSim.ofCircuit (Var := Var) rExt rALo h_ext_al
    (Circuit.CNOT (Fin.castAdd 1 ic) (Fin.natAdd (1 + ((b + 1) + w)) 0) hCca_ne)
  rw [hCca_on] at hCca
  have hBody := CleanSim.seq h_ext_al hLoExt
    (CleanSim.seq h_ext_al hCca (CleanSim.seq h_ext_al hHiExt hCca))
  have hBr := CleanSim.andBracket (U_eff := (Circuit.X im).eval * (U_full * (Circuit.X im).eval))
    v rR anc0 rALo h_ra h_ral h_a_al ic im him_ic hBody (by
    apply matrix_ext_ket; intro β
    have hC_ext : (rExt.embedUnitary (Circuit.CNOT (Fin.castAdd 1 ic)
        (Fin.natAdd (1 + ((b + 1) + w)) 0) hCca_ne).eval).1 =
        (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)).eval.1 := by
      rw [← Circuit.eval_onRegister, hCca_on]
    have hU_lo_eq : (rExt.embedUnitary ((mkEmbSub b w).embedUnitary U_lo)).1 =
        (rSub.embedUnitary U_lo).1 := by
      rw [← embedUnitary_comp rSub rExt (mkEmbSub b w) hcompSub]
    have hU_hi_eq : (rExt.embedUnitary ((mkEmbSub b w).embedUnitary U_hi)).1 =
        (rSub.embedUnitary U_hi).1 := by
      rw [← embedUnitary_comp rSub rExt (mkEmbSub b w) hcompSub]
    have hT_eq :
        (Circuit.TOFF (rR ic) (rR im) anc0 (rR.wires.injective.ne him_ic)
          (h_ra.ne ic 0) (h_ra.ne im 0)).eval.1 =
        (Circuit.TOFF ctrl msb anc0 (hca.ne 0 ⟨b, by omega⟩) (hcan.ne 0 0)
          (haa.ne ⟨b, by omega⟩ 0)).eval.1 := by
      congr 2; simp only [Circuit.TOFF, Circuit.gate.injEq, heq_eq_eq, true_and]
      ext j; fin_cases j
      · exact congrArg Fin.val hric
      · exact congrArg Fin.val hrim
      · rfl
    have hX_eq : (rR.embedUnitary ((Circuit.X im).eval * (U_full * (Circuit.X im).eval))).1 =
        (Circuit.X msb).eval.1 * (rR.embedUnitary U_full).1 * (Circuit.X msb).eval.1 := by
      simp only [QRegister.embedUnitary_mul, Submonoid.coe_mul, ← Circuit.eval_onRegister, hXm_on,
        Matrix.mul_assoc]
    have hmul : (rExt.embedUnitary
        ((Circuit.CNOT (Fin.castAdd 1 ic) (Fin.natAdd (1 + ((b + 1) + w)) 0) hCca_ne).eval *
          (mkEmbSub b w).embedUnitary U_hi *
          (Circuit.CNOT (Fin.castAdd 1 ic) (Fin.natAdd (1 + ((b + 1) + w)) 0) hCca_ne).eval *
          (mkEmbSub b w).embedUnitary U_lo)).1 =
        (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)).eval.1 * (rSub.embedUnitary U_hi).1 *
          (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)).eval.1 * (rSub.embedUnitary U_lo).1 := by
      simp only [QRegister.embedUnitary_mul, Submonoid.coe_mul, hC_ext, hU_lo_eq, hU_hi_eq,
        Matrix.mul_assoc]
    rw [hmul, hT_eq, hX_eq]
    exact hsplit β)
  have hsub : ∀ i : Fin (1 + b), ∃ j : Fin (b + 1),
      ((QRegister.singleton anc0).concat rALo h_a_al) i = rAnc j := by
    intro i; refine Fin.addCases (fun i0 ↦ ?_) (fun ir ↦ ?_) i
    · cases Subsingleton.elim i0 0; exact ⟨0, by rw [QRegister.concat_apply_left]; rfl⟩
    · exact ⟨ir.succ, by rw [QRegister.concat_apply_right, tailReg_apply]⟩
  have hBr' := CleanSim.ofSubScratch hdisj hsub hBr
  have hSeq := CleanSim.seq hdisj hXm (CleanSim.seq hdisj hBr' hXm)
  have hX2 : (Circuit.X im).eval * (Circuit.X im).eval = 1 := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_X, Function.update_self,
      Function.update_idem, add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self,
      Submonoid.coe_one, Matrix.one_mulVec]
  have hsimpU : ((Circuit.X im).eval *
      ((Circuit.X im).eval * (U_full * (Circuit.X im).eval))) * (Circuit.X im).eval = U_full := by
    calc ((Circuit.X im).eval *
          ((Circuit.X im).eval * (U_full * (Circuit.X im).eval))) * (Circuit.X im).eval
        = ((Circuit.X im).eval * (Circuit.X im).eval) *
            (U_full * ((Circuit.X im).eval * (Circuit.X im).eval)) := by simp only [mul_assoc]
      _ = U_full := by rw [hX2, one_mul, mul_one]
  rw [hsimpU] at hSeq
  have hAB : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Wire n} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
      {h1 h2 h3 h1' h2' h3'} (body : DynamicCircuit Var n),
      andBracket v a₁ b₁ c₁ h1 h2 h3 body = andBracket v a₂ b₂ c₂ h1' h2' h3' body := by
    intro _ _ _ _ _ _ ha hb hc _ _ _ _ _ _ _; subst ha; subst hb; subst hc; rfl
  have hStep1 : CleanSim rR rAnc U_full
      (.seq (.circuit (Circuit.X msb))
        (.seq (andBracket v ctrl msb anc0 (hca.ne 0 ⟨b, by omega⟩) (hcan.ne 0 0) (haa.ne ⟨b, by omega⟩ 0)
            (P_lo.seq (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
              (P_hi.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))))))
          (.circuit (Circuit.X msb)))) := by
    convert hSeq using 3
    exact (hAB hric hrim rfl _).symm
  intro Θ hΘ
  have hΘ' := hStep1 Θ hΘ
  simpa only [andBracket, DynamicCircuit.compile_seq, wp_qSeq] using hΘ'

open Classical in
/-- Exact `CleanSim` proof for `unaryIterCtrl` with `cnotFanout` leaves (`4 * (len - 1)` `T`,
`0` `TOFF`, `b` clean ancillas). -/
theorem unaryIterQROM_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (rOut : QRegister w n) :
    ∀ (b : ℕ) (ctrl : Wire n) (rAddr rAnc : QRegister b n)
      (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
      (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
      (hcan : (QRegister.singleton ctrl).DisjointWires rAnc)
      (haa : rAddr.DisjointWires rAnc)
      (hco : (QRegister.singleton ctrl).DisjointWires rOut)
      (hao : rAddr.DisjointWires rOut)
      (hano : rAnc.DisjointWires rOut)
      (tbl : ℕ → ℕ),
      CleanSim
        ((QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
          (disjoint_concat_right hao hca hco))
        rAnc (qromEffUnitary b w lo len tbl)
        (unaryIterCtrl (Var := Var) v (fun c val ↦
          if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
          else .identity) b ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl)
  | 0, ctrl, rAddr, rAnc, lo, len, _, _, hca, hcan, haa, hco, hao, hano, tbl => by
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    have hdisj : rR.DisjointWires rAnc :=
      disjoint_concat_left _ hcan (disjoint_concat_left hao haa hano.symm)
    have hU : (cnotFanout ctrl rOut hco (tbl lo)).eval =
        rR.embedUnitary (qromEffUnitary 0 w lo len tbl) := by
      apply Subtype.ext; apply matrix_ext_ket; intro β
      rw [ket_cnotFanout, ket_qromEffUnitary ctrl rAddr rOut hca hco hao lo len tbl β]
      simp [unaryIterEffIdx]
    have hc := CleanSim.ofCircuit_eq (Var := Var) rR rAnc hdisj
      (cnotFanout ctrl rOut hco (tbl lo)) (qromEffUnitary 0 w lo len tbl) (congrArg Subtype.val hU)
    simpa [unaryIterCtrl, dif_pos hco] using hc
  | b + 1, ctrl, rAddr, rAnc, lo, len, hlen, hbound, hca, hcan, haa, hco, hao, hano, tbl => by
    let msb := rAddr ⟨b, Nat.lt_succ_self b⟩
    let anc0 := rAnc 0
    let rLo := mkLoReg rAddr
    let rALo := tailReg rAnc
    have hcaLo : (QRegister.singleton ctrl).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact hca.ne i ⟨j.val, by omega⟩
    have hcanLo : (QRegister.singleton ctrl).DisjointWires rALo := tailReg_disjoint_right hcan
    have haaLo : rLo.DisjointWires rALo := by
      rw [QRegister.disjoint_iff]; intro i j; rw [tailReg_apply]
      exact haa.ne ⟨i.val, by omega⟩ j.succ
    have haoLo : rLo.DisjointWires rOut := by
      rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
    have hanoLo : rALo.DisjointWires rOut := tailReg_disjoint_left hano
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    have hdisj : rR.DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro i j
      refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun io ↦ ?_)) i
      · cases Subsingleton.elim i0 0; simpa [rR, QRegister.concat_apply_left] using hcan.ne 0 j
      · simpa [rR, QRegister.concat_apply_right, QRegister.concat_apply_left] using haa.ne ia j
      · dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        exact (hano.ne j io).symm
    by_cases hle : len ≤ 2 ^ b
    · have hcompLo := mkEmbLo_comp ctrl rAddr rOut hca hco hao
      have hIH := unaryIterQROM_cleanSim v rOut b ctrl rLo rALo lo len hlen hle
        hcaLo hcanLo haaLo hco haoLo hanoLo tbl
      have hExt := CleanSim.ofSubTarget (mkEmbLo b w) hcompLo hIH
      have hsub : ∀ i : Fin b, ∃ j : Fin (b + 1), rALo i = rAnc j :=
        fun i ↦ ⟨i.succ, tailReg_apply rAnc i⟩
      have hAnc := CleanSim.ofSubScratch hdisj hsub hExt
      have hU : rR.embedUnitary ((mkEmbLo b w).embedUnitary (qromEffUnitary b w lo len tbl)) =
          rR.embedUnitary (qromEffUnitary (b + 1) w lo len tbl) := by
        rw [← embedUnitary_comp _ rR (mkEmbLo b w) hcompLo]
        apply Subtype.ext; apply matrix_ext_ket; intro β
        rw [ket_qromEffUnitary ctrl rLo rOut hcaLo hco haoLo lo len tbl β,
          ket_qromEffUnitary ctrl rAddr rOut hca hco hao lo len tbl β]
        have hidx : unaryIterEffIdx (b + 1) lo len (fun i ↦ β (rAddr i)) =
            unaryIterEffIdx b lo len (fun i ↦ β (rLo i)) := by
          conv_lhs => unfold unaryIterEffIdx
          dsimp only; rw [if_pos hle]; rfl
        rw [hidx]
      have hSimEq : CleanSim rR rAnc (qromEffUnitary (b + 1) w lo len tbl)
          (unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
            else .identity) b ctrl rLo rALo lo len hlen hle hcaLo hcanLo haaLo tbl) := by
        intro Θ hΘ; have h := hAnc Θ hΘ; rw [hU] at h; exact h
      have heqP : unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
            else .identity) (b + 1) ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl =
          unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
            else .identity) b ctrl rLo rALo lo len hlen hle hcaLo hcanLo haaLo tbl := by
        conv_lhs => unfold unaryIterCtrl
        dsimp only; rw [dif_pos hle]
        rfl
      rw [heqP]; exact hSimEq
    · have hlenLo : 0 < 2 ^ b := by positivity
      have hlenHi : 0 < len - 2 ^ b := by omega
      have hhiBound : len - 2 ^ b ≤ 2 ^ b := by rw [pow_succ] at hbound; omega
      have ha0_lo : (QRegister.singleton anc0).DisjointWires rLo := by
        rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
        exact (haa.ne ⟨j.val, by omega⟩ 0).symm
      have ha0_al : (QRegister.singleton anc0).DisjointWires rALo :=
        QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
      have ha0_o : (QRegister.singleton anc0).DisjointWires rOut := by
        rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]; exact hano.ne 0 j
      have hLo' := unaryIterQROM_cleanSim v rOut b anc0 rLo rALo lo (2 ^ b) hlenLo le_rfl
        ha0_lo ha0_al haaLo ha0_o haoLo hanoLo tbl
      have hHi' := unaryIterQROM_cleanSim v rOut b anc0 rLo rALo (lo + 2 ^ b) (len - 2 ^ b)
        hlenHi hhiBound ha0_lo ha0_al haaLo ha0_o haoLo hanoLo tbl
      have hstep := unaryIter_dual_step v ctrl rAddr rOut rAnc hca hcan haa hco hao hano
        (qromEffUnitary b w lo (2 ^ b) tbl) (qromEffUnitary b w (lo + 2 ^ b) (len - 2 ^ b) tbl)
        (qromEffUnitary (b + 1) w lo len tbl) _ _ hLo' hHi' (fun β ↦ by
          dsimp only
          have hP0 : ∀ γ : BitAssignment n,
              (QRegister.singleton anc0).basisOutcomeProjector 0 *ᵥ ket γ =
                if γ anc0 = 0 then ket γ else 0 := by
            intro γ
            have heq : (QRegister.singleton anc0).extractIndex ((basisBits n).symm γ) = 0 ↔
                γ anc0 = 0 := by
              rw [extractIndex_eq_zero_iff]
              constructor
              · intro h; simpa [QRegister.singleton_apply] using h 0
              · intro h i; cases Subsingleton.elim i 0; simpa [QRegister.singleton_apply] using h
            rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
            by_cases h : γ anc0 = 0 <;> simp [h, heq]
          have h_xor_pres : ∀ (val : ℕ) (γ : BitAssignment n) (q : Wire n),
              q ∉ Set.range rOut.wires → xorMaskBit rOut val γ q = γ q := by
            intro val γ q hq; unfold xorMaskBit
            have : ¬∃ i : Fin w, rOut i = q := fun ⟨i, hi⟩ ↦ hq ⟨i, hi⟩
            rw [dif_neg this]
          have hc_out : ctrl ∉ Set.range rOut.wires := fun ⟨i, hi⟩ ↦ hco.ne 0 i hi.symm
          have hm_out : msb ∉ Set.range rOut.wires := fun ⟨i, hi⟩ ↦ hao.ne ⟨b, by omega⟩ i hi.symm
          have ha_out : anc0 ∉ Set.range rOut.wires := fun ⟨i, hi⟩ ↦ hano.ne 0 i hi.symm
          have hrLo_out : ∀ j : Fin b, rLo j ∉ Set.range rOut.wires :=
            fun j ⟨i, hi⟩ ↦ hao.ne ⟨j.val, by omega⟩ i hi.symm
          have hcm : ctrl ≠ msb := hca.ne 0 ⟨b, by omega⟩
          have hca0 : ctrl ≠ anc0 := hcan.ne 0 0
          have hma0 : msb ≠ anc0 := haa.ne ⟨b, by omega⟩ 0
          simp only [Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [ket_qromEffUnitary anc0 rLo rOut ha0_lo ha0_o haoLo lo (2 ^ b) tbl β]
          have hpres_lo : ∀ γ : BitAssignment n,
              (γ = if β anc0 = 1 then
                xorMaskBit rOut (tbl (unaryIterEffIdx b lo (2 ^ b) (fun i ↦ β (rLo i)))) β else β) →
              γ ctrl = β ctrl ∧ γ msb = β msb ∧ γ anc0 = β anc0 ∧
              (fun i ↦ γ (rLo i)) = (fun i ↦ β (rLo i)) := by
            rintro γ rfl; split_ifs
            · exact ⟨h_xor_pres _ _ _ hc_out, h_xor_pres _ _ _ hm_out, h_xor_pres _ _ _ ha_out,
                funext fun j ↦ h_xor_pres _ _ _ (hrLo_out j)⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
          set β₁ := if β anc0 = 1 then
            xorMaskBit rOut (tbl (unaryIterEffIdx b lo (2 ^ b) (fun i ↦ β (rLo i)))) β else β
          obtain ⟨h1c, h1m, h1a, h1l⟩ := hpres_lo β₁ rfl
          rw [ket_CNOT ctrl anc0 hca0 β₁]
          set β₂ := Function.update β₁ anc0 (β₁ anc0 + β₁ ctrl)
          have h2c : β₂ ctrl = β ctrl := by dsimp only [β₂]; rw [Function.update_of_ne hca0, h1c]
          have h2m : β₂ msb = β msb := by dsimp only [β₂]; rw [Function.update_of_ne hma0, h1m]
          have h2a : β₂ anc0 = β anc0 + β ctrl := by dsimp only [β₂]; rw [Function.update_self, h1a, h1c]
          have h2l : (fun i ↦ β₂ (rLo i)) = (fun i ↦ β (rLo i)) := funext fun j ↦ by
            have hne : rLo j ≠ anc0 := by
              simpa [QRegister.singleton_apply] using (ha0_lo.ne 0 j).symm
            dsimp only [β₂]; rw [Function.update_of_ne hne]; exact congrFun h1l j
          rw [ket_qromEffUnitary anc0 rLo rOut ha0_lo ha0_o haoLo (lo + 2 ^ b) (len - 2 ^ b) tbl β₂,
            h2l, h2a]
          set β₃ := if β anc0 + β ctrl = 1 then
            xorMaskBit rOut (tbl (unaryIterEffIdx b (lo + 2 ^ b) (len - 2 ^ b)
              (fun i ↦ β (rLo i)))) β₂ else β₂
          have h3c : β₃ ctrl = β ctrl := by
            dsimp only [β₃]; split_ifs <;> simp [h_xor_pres _ _ _ hc_out, h2c]
          have h3m : β₃ msb = β msb := by
            dsimp only [β₃]; split_ifs <;> simp [h_xor_pres _ _ _ hm_out, h2m]
          have h3a : β₃ anc0 = β anc0 + β ctrl := by
            dsimp only [β₃]; split_ifs <;> simp [h_xor_pres _ _ _ ha_out, h2a]
          rw [ket_CNOT ctrl anc0 hca0 β₃, h3a, h3c, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          set β₄ := Function.update β₃ anc0 (β anc0)
          have h4c : β₄ ctrl = β ctrl := by dsimp only [β₄]; rw [Function.update_of_ne hca0, h3c]
          have h4m : β₄ msb = β msb := by dsimp only [β₄]; rw [Function.update_of_ne hma0, h3m]
          have h4a : β₄ anc0 = β anc0 := Function.update_self ..
          rw [ket_TOFF ctrl msb anc0 hcm hca0 hma0 β₄, h4c, h4m, h4a, hP0]
          -- RHS:
          rw [ket_TOFF ctrl msb anc0 hcm hca0 hma0 β]
          have htc : Function.update β anc0 (β anc0 + β ctrl * β msb) ctrl = β ctrl :=
            Function.update_of_ne hca0 ..
          have htm : Function.update β anc0 (β anc0 + β ctrl * β msb) msb = β msb :=
            Function.update_of_ne hma0 ..
          have hta : Function.update β anc0 (β anc0 + β ctrl * β msb) anc0 =
              β anc0 + β ctrl * β msb := Function.update_self ..
          have htl : (fun i ↦ Function.update β anc0 (β anc0 + β ctrl * β msb) (rLo i)) =
              (fun i ↦ β (rLo i)) := funext fun j ↦ Function.update_of_ne (ha0_lo.ne 0 j).symm ..
          rw [ket_X msb, htm,
            ket_qromEffUnitary ctrl rAddr rOut hca hco hao lo len tbl _]
          have hr_c : Function.update (Function.update β anc0 (β anc0 + β ctrl * β msb))
              msb (β msb + 1) ctrl = β ctrl := by rw [Function.update_of_ne hcm, htc]
          have hr_m : Function.update (Function.update β anc0 (β anc0 + β ctrl * β msb))
              msb (β msb + 1) msb = β msb + 1 := Function.update_self ..
          have hr_a : Function.update (Function.update β anc0 (β anc0 + β ctrl * β msb))
              msb (β msb + 1) anc0 = β anc0 + β ctrl * β msb := by
            rw [Function.update_of_ne hma0.symm, hta]
          have hr_l : (fun i : Fin b ↦ Function.update (Function.update β anc0
              (β anc0 + β ctrl * β msb)) msb (β msb + 1) (rAddr ⟨i.val, by omega⟩)) =
              (fun i ↦ β (rLo i)) := funext fun j ↦ by
            rw [Function.update_of_ne (rAddr.wires.injective.ne (by
              intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt j.isLt this))]
            exact congrFun htl j
          rw [hr_c]
          have hidx_eq : unaryIterEffIdx (b + 1) lo len
              (fun i ↦ Function.update (Function.update β anc0 (β anc0 + β ctrl * β msb))
                msb (β msb + 1) (rAddr i)) =
              if β msb = 1 then unaryIterEffIdx b lo (2 ^ b) (fun i ↦ β (rLo i))
              else unaryIterEffIdx b (lo + 2 ^ b) (len - 2 ^ b) (fun i ↦ β (rLo i)) := by
            conv_lhs => unfold unaryIterEffIdx
            dsimp only
            rw [if_neg hle, hr_m, hr_l]
            rcases bit_cases (β msb) with hm | hm
            · simp only [hm, zero_add, one_ne_zero, zero_ne_one, ↓reduceIte]
            · simp only [hm, one_add_one_zmod2, zero_ne_one, ↓reduceIte]
          rw [hidx_eq]
          set γR := if β ctrl = 1 then
            xorMaskBit rOut (tbl (if β msb = 1 then unaryIterEffIdx b lo (2 ^ b) (fun i ↦ β (rLo i))
              else unaryIterEffIdx b (lo + 2 ^ b) (len - 2 ^ b) (fun i ↦ β (rLo i))))
              (Function.update (Function.update β anc0 (β anc0 + β ctrl * β msb))
                msb (β msb + 1))
            else Function.update (Function.update β anc0 (β anc0 + β ctrl * β msb))
              msb (β msb + 1)
          rw [ket_X msb]
          have hγR_m : γR msb = β msb + 1 := by
            dsimp only [γR]; split_ifs <;> simp [h_xor_pres _ _ _ hm_out, hr_m]
          have hγR_a : γR anc0 = β anc0 + β ctrl * β msb := by
            dsimp only [γR]; split_ifs <;> simp [h_xor_pres _ _ _ ha_out, hr_a]
          rw [hP0, Function.update_of_ne hma0.symm, hγR_a, Function.update_self]
          by_cases hcond : β anc0 + β ctrl * β msb = 0
          · rw [if_pos hcond, if_pos hcond]
            congr 1; funext q
            rcases bit_cases (β ctrl) with hc | hc <;>
              rcases bit_cases (β msb) with hm | hm <;>
              rcases bit_cases (β anc0) with ha | ha <;>
              simp_all only [mul_zero, mul_one, zero_mul, add_zero, zero_add,
                one_add_one_zmod2, one_ne_zero, zero_ne_one, ↓reduceIte,
                β₄, β₃, β₂, β₁, γR]
            all_goals
              by_cases hq_o : q ∈ Set.range rOut.wires
              · have hqa : q ≠ anc0 := fun h ↦ ha_out (h ▸ hq_o)
                have hqm : q ≠ msb := fun h ↦ hm_out (h ▸ hq_o)
                simp [Function.update_of_ne hqa, Function.update_of_ne hqm, xorMaskBit]
              · have hxor : ∀ val (g : BitAssignment n), xorMaskBit rOut val g q = g q :=
                  fun val g ↦ h_xor_pres val g q hq_o
                by_cases hqa : q = anc0
                · subst hqa; simp [Function.update_self, Function.update_of_ne hma0.symm,
                    Function.update_of_ne hca0, hxor]
                · by_cases hqm : q = msb
                  · subst hqm; simp [Function.update_self, Function.update_of_ne hqa,
                      Function.update_of_ne hma0, Function.update_of_ne hcm.symm, hxor,
                      add_assoc, CharTwo.add_self_eq_zero, hm]
                  · simp [Function.update_of_ne hqa, Function.update_of_ne hqm, hxor]
          · rw [if_neg hcond, if_neg hcond])
      have heqP : unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
            else .identity) (b + 1) ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl =
          .seq (.circuit (Circuit.X msb))
            (.seq (DynamicCircuit.andCompute (Var := Var) ctrl msb anc0
                (hcan.ne 0 0) (haa.ne ⟨b, by omega⟩ 0))
              (.seq (unaryIterCtrl (Var := Var) v (fun c val ↦
                  if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
                  else .identity) b anc0 rLo rALo lo (2 ^ b) hlenLo le_rfl ha0_lo ha0_al haaLo tbl)
                (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
                  (.seq (unaryIterCtrl (Var := Var) v (fun c val ↦
                      if h : (QRegister.singleton c).DisjointWires rOut then cnotFanout c rOut h val
                      else .identity) b anc0 rLo rALo (lo + 2 ^ b) (len - 2 ^ b) hlenHi hhiBound ha0_lo ha0_al haaLo tbl)
                    (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
                      (.seq (DynamicCircuit.andUncompute v ctrl msb anc0 (hca.ne 0 ⟨b, by omega⟩))
                        (.circuit (Circuit.X msb)))))))) := by
        conv_lhs => unfold unaryIterCtrl
        dsimp only; rw [dif_neg hle]; rfl
      rw [heqP]; exact hstep

open Classical in
/-- Exact `CleanSim` proof for `unaryIterCtrl` with `czFanout` leaves (`4 * (len - 1)` `T`,
`0` `TOFF`, `b` clean ancillas). -/
theorem unaryIterCZ_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (rOut : QRegister w n) :
    ∀ (b : ℕ) (ctrl : Wire n) (rAddr rAnc : QRegister b n)
      (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
      (hca : (QRegister.singleton ctrl).DisjointWires rAddr)
      (hcan : (QRegister.singleton ctrl).DisjointWires rAnc)
      (haa : rAddr.DisjointWires rAnc)
      (hco : (QRegister.singleton ctrl).DisjointWires rOut)
      (hao : rAddr.DisjointWires rOut)
      (hano : rAnc.DisjointWires rOut)
      (tbl : ℕ → ℕ),
      CleanSim
        ((QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
          (disjoint_concat_right hao hca hco))
        rAnc (phaseEffUnitary b w lo len tbl)
        (unaryIterCtrl (Var := Var) v (fun c val ↦
          if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
          else .identity) b ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl)
  | 0, ctrl, rAddr, rAnc, lo, len, _, _, hca, hcan, haa, hco, hao, hano, tbl => by
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    have hdisj : rR.DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro i j
      refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun io ↦ ?_)) i
      · cases Subsingleton.elim i0 0; simpa [rR, QRegister.concat_apply_left] using hcan.ne 0 j
      · simpa [rR, QRegister.concat_apply_right, QRegister.concat_apply_left] using haa.ne ia j
      · dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        exact (hano.ne j io).symm
    have hU : (czFanout ctrl rOut hco (tbl lo)).eval =
        rR.embedUnitary (phaseEffUnitary 0 w lo len tbl) := by
      apply Subtype.ext; apply matrix_ext_ket; intro β
      rw [ket_czFanout, ket_phaseEffUnitary ctrl rAddr rOut hca hco hao lo len tbl β]
      rcases bit_cases (β ctrl) with hc | hc <;> simp [hc, unaryIterEffIdx]
    have hc := CleanSim.ofCircuit_eq (Var := Var) rR rAnc hdisj
      (czFanout ctrl rOut hco (tbl lo)) (phaseEffUnitary 0 w lo len tbl) (congrArg Subtype.val hU)
    simpa [unaryIterCtrl, dif_pos hco] using hc
  | b + 1, ctrl, rAddr, rAnc, lo, len, hlen, hbound, hca, hcan, haa, hco, hao, hano, tbl => by
    let msb := rAddr ⟨b, Nat.lt_succ_self b⟩
    let anc0 := rAnc 0
    let rLo := mkLoReg rAddr
    let rALo := tailReg rAnc
    have hcaLo : (QRegister.singleton ctrl).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact hca.ne i ⟨j.val, by omega⟩
    have hcanLo : (QRegister.singleton ctrl).DisjointWires rALo := tailReg_disjoint_right hcan
    have haaLo : rLo.DisjointWires rALo := by
      rw [QRegister.disjoint_iff]; intro i j; rw [tailReg_apply]
      exact haa.ne ⟨i.val, by omega⟩ j.succ
    have haoLo : rLo.DisjointWires rOut := by
      rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
    have hanoLo : rALo.DisjointWires rOut := tailReg_disjoint_left hano
    let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
      (disjoint_concat_right hao hca hco)
    have hdisj : rR.DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro i j
      refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun io ↦ ?_)) i
      · cases Subsingleton.elim i0 0; simpa [rR, QRegister.concat_apply_left] using hcan.ne 0 j
      · simpa [rR, QRegister.concat_apply_right, QRegister.concat_apply_left] using haa.ne ia j
      · dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        exact (hano.ne j io).symm
    by_cases hle : len ≤ 2 ^ b
    · have hcompLo := mkEmbLo_comp ctrl rAddr rOut hca hco hao
      have hIH := unaryIterCZ_cleanSim v rOut b ctrl rLo rALo lo len hlen hle
        hcaLo hcanLo haaLo hco haoLo hanoLo tbl
      have hExt := CleanSim.ofSubTarget (mkEmbLo b w) hcompLo hIH
      have hsub : ∀ i : Fin b, ∃ j : Fin (b + 1), rALo i = rAnc j :=
        fun i ↦ ⟨i.succ, tailReg_apply rAnc i⟩
      have hAnc := CleanSim.ofSubScratch hdisj hsub hExt
      have hU : rR.embedUnitary ((mkEmbLo b w).embedUnitary (phaseEffUnitary b w lo len tbl)) =
          rR.embedUnitary (phaseEffUnitary (b + 1) w lo len tbl) := by
        rw [← embedUnitary_comp _ rR (mkEmbLo b w) hcompLo]
        apply Subtype.ext; apply matrix_ext_ket; intro β
        rw [ket_phaseEffUnitary ctrl rLo rOut hcaLo hco haoLo lo len tbl β,
          ket_phaseEffUnitary ctrl rAddr rOut hca hco hao lo len tbl β]
        have hidx : unaryIterEffIdx (b + 1) lo len (fun i ↦ β (rAddr i)) =
            unaryIterEffIdx b lo len (fun i ↦ β (rLo i)) := by
          conv_lhs => unfold unaryIterEffIdx
          dsimp only; rw [if_pos hle]; rfl
        rw [hidx]
      have hSimEq : CleanSim rR rAnc (phaseEffUnitary (b + 1) w lo len tbl)
          (unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
            else .identity) b ctrl rLo rALo lo len hlen hle hcaLo hcanLo haaLo tbl) := by
        intro Θ hΘ; have h := hAnc Θ hΘ; rw [hU] at h; exact h
      have heqP : unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
            else .identity) (b + 1) ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl =
          unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
            else .identity) b ctrl rLo rALo lo len hlen hle hcaLo hcanLo haaLo tbl := by
        conv_lhs => unfold unaryIterCtrl
        dsimp only; rw [dif_pos hle]
        rfl
      rw [heqP]; exact hSimEq
    · have hlenLo : 0 < 2 ^ b := by positivity
      have hlenHi : 0 < len - 2 ^ b := by omega
      have hhiBound : len - 2 ^ b ≤ 2 ^ b := by rw [pow_succ] at hbound; omega
      have ha0_lo : (QRegister.singleton anc0).DisjointWires rLo := by
        rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
        exact (haa.ne ⟨j.val, by omega⟩ 0).symm
      have ha0_al : (QRegister.singleton anc0).DisjointWires rALo :=
        QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
      have ha0_o : (QRegister.singleton anc0).DisjointWires rOut := by
        rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]; exact hano.ne 0 j
      have hLo' := unaryIterCZ_cleanSim v rOut b anc0 rLo rALo lo (2 ^ b) hlenLo le_rfl
        ha0_lo ha0_al haaLo ha0_o haoLo hanoLo tbl
      have hHi' := unaryIterCZ_cleanSim v rOut b anc0 rLo rALo (lo + 2 ^ b) (len - 2 ^ b)
        hlenHi hhiBound ha0_lo ha0_al haaLo ha0_o haoLo hanoLo tbl
      let P_lo := unaryIterCtrl (Var := Var) v (fun c val ↦
          if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
          else .identity) b anc0 rLo rALo lo (2 ^ b) hlenLo le_rfl ha0_lo ha0_al haaLo tbl
      let P_hi := unaryIterCtrl (Var := Var) v (fun c val ↦
          if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
          else .identity) b anc0 rLo rALo (lo + 2 ^ b) (len - 2 ^ b) hlenHi hhiBound
          ha0_lo ha0_al haaLo tbl
      have hsplit : ∀ β : BitAssignment n,
          let msb := rAddr ⟨b, Nat.lt_succ_self b⟩
          let anc0 := rAnc 0
          let rLo := mkLoReg rAddr
          let haoLo : rLo.DisjointWires rOut := by
            rw [QRegister.disjoint_iff]; intro i j; exact hao.ne ⟨i.val, by omega⟩ j
          let ha0_lo : (QRegister.singleton anc0).DisjointWires rLo := by
            rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact (haa.ne ⟨j.val, by omega⟩ 0).symm
          let ha0_o : (QRegister.singleton anc0).DisjointWires rOut := by
            rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact hano.ne 0 j
          let rSub := (QRegister.singleton anc0).concat (rLo.concat rOut haoLo)
            (disjoint_concat_right haoLo ha0_lo ha0_o)
          let rR := (QRegister.singleton ctrl).concat (rAddr.concat rOut hao)
            (disjoint_concat_right hao hca hco)
          let Xm := (Circuit.X msb).eval.1
          let Cca := (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)).eval.1
          let Tanc := (Circuit.TOFF ctrl msb anc0
            (hca.ne 0 ⟨b, by omega⟩) (hcan.ne 0 0) (haa.ne ⟨b, by omega⟩ 0)).eval.1
          let P0 := (QRegister.singleton anc0).basisOutcomeProjector 0
          (P0 * Tanc * (Cca * (rSub.embedUnitary (phaseEffUnitary b w (lo + 2 ^ b) (len - 2 ^ b) tbl)).1 *
              Cca * (rSub.embedUnitary (phaseEffUnitary b w lo (2 ^ b) tbl)).1)) *ᵥ ket β =
            (P0 * (Xm * (rR.embedUnitary (phaseEffUnitary (b + 1) w lo len tbl)).1 * Xm) * Tanc) *ᵥ ket β := by
        intro β msb' anc0' rLo' haoLo' ha0_lo' ha0_o' rSub' rR' Xm Cca Tanc P0
        have hP0 : ∀ γ : BitAssignment n, P0 *ᵥ ket γ = if γ anc0' = 0 then ket γ else 0 := by
          intro γ
          have heq : (QRegister.singleton anc0').extractIndex ((basisBits n).symm γ) = 0 ↔
              γ anc0' = 0 := by
            rw [extractIndex_eq_zero_iff]
            constructor
            · intro h; simpa [QRegister.singleton_apply] using h 0
            · intro h i; cases Subsingleton.elim i 0; simpa [QRegister.singleton_apply] using h
          rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
          by_cases h : γ anc0' = 0 <;> simp [h, heq]
        have hcm : ctrl ≠ msb' := hca.ne 0 ⟨b, by omega⟩
        have hca0 : ctrl ≠ anc0' := hcan.ne 0 0
        have hma0 : msb' ≠ anc0' := haa.ne ⟨b, by omega⟩ 0
        have hpar_upd : ∀ (q : Wire n) (val : ℕ) (γ : BitAssignment n) (x : ZMod 2),
            q ∉ Set.range rOut.wires →
            maskParity rOut val (Function.update γ q x) = maskParity rOut val γ := by
          intro q val γ x hq; unfold maskParity; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Function.update_of_ne (fun h : rOut.wires i = q ↦ hq ⟨i, h⟩)]
        have ha_out : anc0' ∉ Set.range rOut.wires := fun ⟨i, hi⟩ ↦ hano.ne 0 i hi.symm
        have hm_out : msb' ∉ Set.range rOut.wires := fun ⟨i, hi⟩ ↦ hao.ne ⟨b, by omega⟩ i hi.symm
        let φ := fun (g : BitAssignment n) (c : Wire n) (lo' len' : ℕ)
            (addr : BitAssignment b) ↦
          if g c = 1 then (-1 : ℂ) ^ maskParity rOut (tbl (unaryIterEffIdx b lo' len' addr)) g else 1
        have hLHS_eval : (P0 * Tanc * (Cca * (rSub'.embedUnitary
              (phaseEffUnitary b w (lo + 2 ^ b) (len - 2 ^ b) tbl)).1 * Cca *
              (rSub'.embedUnitary (phaseEffUnitary b w lo (2 ^ b) tbl)).1)) *ᵥ ket β =
            (φ β anc0' lo (2 ^ b) (fun i ↦ β (rLo' i)) *
              φ (Function.update β anc0' (β anc0' + β ctrl)) anc0'
                (lo + 2 ^ b) (len - 2 ^ b) (fun i ↦ β (rLo' i))) •
              (if β anc0' + β ctrl * β msb' = 0 then
                ket (Function.update β anc0' (β anc0' + β ctrl * β msb')) else 0) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [ket_phaseEffUnitary anc0' rLo' rOut ha0_lo' ha0_o' haoLo' lo (2 ^ b) tbl β,
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.mulVec_smul]
          rw [ket_CNOT ctrl anc0' hca0 β]
          rw [ket_phaseEffUnitary anc0' rLo' rOut ha0_lo' ha0_o' haoLo'
              (lo + 2 ^ b) (len - 2 ^ b) tbl (Function.update β anc0' (β anc0' + β ctrl)),
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
          have hul : (fun i ↦ Function.update β anc0' (β anc0' + β ctrl) (rLo' i)) =
              (fun i ↦ β (rLo' i)) := funext fun j ↦ Function.update_of_ne (ha0_lo'.ne 0 j).symm ..
          rw [hul, ket_CNOT ctrl anc0' hca0 _, Function.update_self, Function.update_of_ne hca0,
            Function.update_idem, add_assoc, CharTwo.add_self_eq_zero, add_zero,
            Function.update_eq_self, ket_TOFF ctrl msb' anc0' hcm hca0 hma0 β, hP0,
            Function.update_self, smul_smul]
          simp only [φ, Function.update_self]
        have hRHS_eval : (P0 * (Xm * (rR'.embedUnitary
              (phaseEffUnitary (b + 1) w lo len tbl)).1 * Xm) * Tanc) *ᵥ ket β =
            (if β ctrl = 1 then
              (-1 : ℂ) ^ maskParity rOut (tbl (if β msb' = 1
                then unaryIterEffIdx b lo (2 ^ b) (fun i ↦ β (rLo' i))
                else unaryIterEffIdx b (lo + 2 ^ b) (len - 2 ^ b) (fun i ↦ β (rLo' i)))) β
            else 1) •
              (if β anc0' + β ctrl * β msb' = 0 then
                ket (Function.update β anc0' (β anc0' + β ctrl * β msb')) else 0) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
          rw [ket_TOFF ctrl msb' anc0' hcm hca0 hma0 β, ket_X msb',
            ket_phaseEffUnitary ctrl rAddr rOut hca hco hao lo len tbl _,
            Matrix.mulVec_smul, Matrix.mulVec_smul, ket_X msb']
          rw [Function.update_self, Function.update_idem, add_assoc, CharTwo.add_self_eq_zero,
            add_zero, Function.update_eq_self, Function.update_of_ne hcm,
            Function.update_of_ne hca0, Function.update_of_ne hma0,
            hP0, Function.update_self, hpar_upd msb' _ _ _ hm_out,
            hpar_upd anc0' _ β _ ha_out]
          have hrl : (fun i : Fin b ↦ Function.update (Function.update β anc0'
              (β anc0' + β ctrl * β msb')) msb' (β msb' + 1) (rAddr ⟨i.val, by omega⟩)) =
              (fun i ↦ β (rLo' i)) := funext fun j ↦ by
            have hne1 : rAddr ⟨j.val, by omega⟩ ≠ msb' := rAddr.wires.injective.ne (by
              intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt j.isLt this)
            have hne2 : rAddr ⟨j.val, by omega⟩ ≠ anc0' := (ha0_lo'.ne 0 j).symm
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            rfl
          have hidx_eq : unaryIterEffIdx (b + 1) lo len
              (fun i ↦ Function.update (Function.update β anc0' (β anc0' + β ctrl * β msb'))
                msb' (β msb' + 1) (rAddr i)) =
              if β msb' = 1 then unaryIterEffIdx b lo (2 ^ b) (fun i ↦ β (rLo' i))
              else unaryIterEffIdx b (lo + 2 ^ b) (len - 2 ^ b) (fun i ↦ β (rLo' i)) := by
            conv_lhs => unfold unaryIterEffIdx
            dsimp only; rw [if_neg hle, Function.update_self, hrl]
            rcases bit_cases (β msb') with hm | hm
            · simp only [hm, zero_add, one_ne_zero, zero_ne_one, ↓reduceIte]
            · simp only [hm, one_add_one_zmod2, zero_ne_one, ↓reduceIte]
          rw [hidx_eq]
        rw [hLHS_eval, hRHS_eval]
        by_cases hcond : β anc0' + β ctrl * β msb' = 0
        · rw [if_pos hcond]
          congr 1
          dsimp only [φ]
          rw [Function.update_self, hpar_upd anc0' _ β _ ha_out]
          rcases bit_cases (β ctrl) with hc | hc <;>
            rcases bit_cases (β msb') with hm | hm <;>
            rcases bit_cases (β anc0') with ha | ha <;>
            simp_all [one_add_one_zmod2]
        · rw [if_neg hcond, smul_zero, smul_zero]
      have hstep := unaryIter_dual_step v ctrl rAddr rOut rAnc hca hcan haa hco hao hano
        (phaseEffUnitary b w lo (2 ^ b) tbl) (phaseEffUnitary b w (lo + 2 ^ b) (len - 2 ^ b) tbl)
        (phaseEffUnitary (b + 1) w lo len tbl) P_lo P_hi hLo' hHi' hsplit
      have heqP : unaryIterCtrl (Var := Var) v (fun c val ↦
            if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
            else .identity) (b + 1) ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl =
          .seq (.circuit (Circuit.X msb))
            (.seq (DynamicCircuit.andCompute (Var := Var) ctrl msb anc0
                (hcan.ne 0 0) (haa.ne ⟨b, by omega⟩ 0))
              (.seq (unaryIterCtrl (Var := Var) v (fun c val ↦
                  if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
                  else .identity) b anc0 rLo rALo lo (2 ^ b) hlenLo le_rfl ha0_lo ha0_al haaLo tbl)
                (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
                  (.seq (unaryIterCtrl (Var := Var) v (fun c val ↦
                      if h : (QRegister.singleton c).DisjointWires rOut then czFanout c rOut h val
                      else .identity) b anc0 rLo rALo (lo + 2 ^ b) (len - 2 ^ b) hlenHi hhiBound ha0_lo ha0_al haaLo tbl)
                    (.seq (.circuit (Circuit.CNOT ctrl anc0 (hcan.ne 0 0)))
                      (.seq (DynamicCircuit.andUncompute v ctrl msb anc0 (hca.ne 0 ⟨b, by omega⟩))
                        (.circuit (Circuit.X msb)))))))) := by
        conv_lhs => unfold unaryIterCtrl
        dsimp only; rw [dif_neg hle]; rfl
      rw [heqP]; exact hstep

/-! ## Section 3: Diagonal `andBracket`, `oneHotBracket_cleanSim`, and `phaseOracle` -/

/-- Construct a unitary diagonal matrix from a `{±1}`-valued phase function on bit assignments. -/
noncomputable def signDiagUnitary {k : ℕ} (φ : BitAssignment k → ℂ)
    (hpm : ∀ γ, φ γ = 1 ∨ φ γ = -1) : Unitary (2 ^ k) :=
  ⟨Matrix.diagonal fun x ↦ φ (basisBits k x), by
    have hsq : ∀ z : ℂ, (z = 1 ∨ z = -1) → star z * z = 1 ∧ z * star z = 1 := by
      rintro z (rfl | rfl) <;> simp
    constructor <;> (
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]
        first | exact (hsq _ (hpm _)).1 | exact (hsq _ (hpm _)).2
      · rw [if_neg h, if_neg h])⟩

theorem ket_signDiagUnitary {k n : ℕ} (r : QRegister k n)
    (φ : BitAssignment k → ℂ) (hpm : ∀ γ, φ γ = 1 ∨ φ γ = -1) (β : BitAssignment n) :
    (r.embedUnitary (signDiagUnitary φ hpm)).1 *ᵥ ket β =
      φ (fun i ↦ β (r i)) • ket β := by
  rw [signDiagUnitary, QRegister.embedUnitary_val, QRegister.embedMatrix_diagonal]
  funext i; rw [Matrix.mulVec_diagonal]
  simp only [ket, basisState, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = (basisBits n).symm β
  · subst hi; rw [Pi.single_eq_same, mul_one, mul_one]
    congr 1; funext j; rw [QRegister.basisBits_extractIndex]
    exact congrFun (Equiv.apply_symm_apply (basisBits n) β) (r j)
  · simp [Pi.single_eq_of_ne hi]

/-- Diagonal specialization of `CleanSim.andBracket`: if `body` realizes a diagonal `{±1}` phase
`φ(γ, a)` on `rTarget ⊕ {anc}`, then `andBracket v c₁ c₂ anc body` realizes `φ(γ, γ c₁ * γ c₂)`
on `rTarget`, using only `4` `T`, `0` `TOFF`, and clean scratch `{anc} ⊕ rRest`. -/
theorem CleanSim.andBracket_diag {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (v : Var) (rTarget : QRegister k n) (anc : Wire n) (rRest : QRegister m n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_tr : rTarget.DisjointWires rRest)
    (h_ar : (QRegister.singleton anc).DisjointWires rRest)
    (i₁ i₂ : Wire k) (h₁₂ : i₁ ≠ i₂)
    (φ : BitAssignment (k + 1) → ℂ) (hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1)
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rTarget.concat (QRegister.singleton anc) h_ta) rRest
      (signDiagUnitary φ hφ) body) :
    let ψ : BitAssignment k → ℂ := fun γ ↦
      φ (Fin.snoc γ (γ i₁ * γ i₂))
    CleanSim rTarget ((QRegister.singleton anc).concat rRest h_ar)
      (signDiagUnitary ψ (fun γ ↦ hφ _))
      (QuantumComputation.THC.andBracket v (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂) (h_ta.ne i₁ 0) (h_ta.ne i₂ 0) body) := by
  intro ψ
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
  have h1a : rTarget i₁ ≠ anc := h_ta.ne i₁ 0
  have h2a : rTarget i₂ ≠ anc := h_ta.ne i₂ 0
  simp only [Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ket_signDiagUnitary (rTarget.concat (QRegister.singleton anc) h_ta) φ hφ β,
    Matrix.mulVec_smul,
    ket_TOFF (rTarget i₁) (rTarget i₂) anc (rTarget.wires.injective.ne h₁₂) h1a h2a β,
    ket_signDiagUnitary rTarget ψ _ _, hP0, Function.update_self]
  by_cases hcond : β anc + β (rTarget i₁) * β (rTarget i₂) = 0
  · have hanc_eq : β anc = β (rTarget i₁) * β (rTarget i₂) := by
      rcases bit_cases (β anc) with ha | ha <;>
        rcases bit_cases (β (rTarget i₁)) with h1 | h1 <;>
        rcases bit_cases (β (rTarget i₂)) with h2 | h2 <;> simp_all
    have harg : (fun i ↦ β ((rTarget.concat (QRegister.singleton anc) h_ta) i)) =
        Fin.snoc (fun i ↦ Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂))
          (rTarget i))
          (Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂)) (rTarget i₁) *
            Function.update β anc (β anc + β (rTarget i₁) * β (rTarget i₂)) (rTarget i₂)) := by
      funext idx
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · rw [Fin.snoc_last, Function.update_of_ne h1a, Function.update_of_ne h2a]
        change β ((rTarget.concat (QRegister.singleton anc) h_ta) (Fin.natAdd k 0)) = _
        rw [QRegister.concat_apply_right, QRegister.singleton_apply, hanc_eq]
      · have hne : rTarget i ≠ anc := h_ta.ne i 0
        rw [Fin.snoc_castSucc, Function.update_of_ne hne]
        change β ((rTarget.concat (QRegister.singleton anc) h_ta) (Fin.castAdd 1 i)) = _
        rw [QRegister.concat_apply_left]
    simp only [ψ, harg, mul_one]
  · simp [hcond]

/-- `phaseOracle`: computes one-hot encoding of `rSel` into `rOH` via `oneHotBracket`
(`4 * (2^ru - 2)` `T`, `0` `TOFF`, `0` extra ancillas, `0` `T` uncompute), then runs
`unaryIterCtrl` with `czFanout` over `rIdx` (`4 * (len - 1)` `T`, `0` `TOFF`).
Total: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`. -/
noncomputable def phaseOracle {Var : Type} {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n := by
  classical
  exact oneHotBracket v ru hru rSel rOH hs_oh
    (unaryIterCtrl (Var := Var) v (fun c val ↦
      if h : (QRegister.singleton c).DisjointWires rOH then czFanout c rOH h val
      else .identity) b ctrl rIdx rAnc lo len hlen hbound hc_idx hc_anc hi_anc tbl)

theorem count_T_phaseOracle {Var : Type} {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ) :
    (phaseOracle (Var := Var) v hru ctrl rSel rOH rIdx rAnc lo len hlen hbound
      hs_oh hc_idx hc_anc hi_anc tbl).count PrimitiveGate.T =
      4 * (2 ^ ru - 2) + 4 * (len - 1) := by
  unfold phaseOracle
  rw [count_T_oneHotBracket, count_T_unaryIterCtrl v _ (fun c val ↦ by
    split_ifs with h
    · exact count_czFanout c rOH h val PrimitiveGate.T (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    · simp)]

theorem count_TOFF_phaseOracle {Var : Type} {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ) :
    (phaseOracle (Var := Var) v hru ctrl rSel rOH rIdx rAnc lo len hlen hbound
      hs_oh hc_idx hc_anc hi_anc tbl).count PrimitiveGate.TOFF = 0 := by
  unfold phaseOracle
  apply count_TOFF_oneHotBracket
  exact count_TOFF_unaryIterCtrl v _ (fun c val ↦ by
    split_ifs with h
    · exact count_czFanout c rOH h val PrimitiveGate.TOFF (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    · simp) ..

/-! ## Section 4: `cswapSelectTree_cleanSim` & `selectSwapPerm` -/

/-- Pure classical slot-routing permutation computed by `cswapSelectTree` on `rBank`:
maps `(sel, slot)` to the initial slot index currently occupying position `slot`. -/
def selectSwapPerm : ∀ (r : ℕ), ℕ → ℕ → ℕ
  | 0, _, slot => slot
  | r + 1, sel, slot =>
    let half := 2 ^ r
    let lo := sel % half
    let msb := sel / half % 2
    let afterRec := if slot < half then selectSwapPerm r lo slot else slot
    if msb = 1 then (if afterRec < half then afterRec + half else afterRec - half) else afterRec

theorem selectSwapPerm_lt : ∀ (r sel slot : ℕ), slot < 2 ^ r → selectSwapPerm r sel slot < 2 ^ r
  | 0, _, slot, h => by simpa [selectSwapPerm] using h
  | r + 1, sel, slot, h => by
    unfold selectSwapPerm; dsimp only
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    have ha : (if slot < 2 ^ r then selectSwapPerm r (sel % 2 ^ r) slot else slot) < 2 ^ (r + 1) := by
      split_ifs with hs
      · have := selectSwapPerm_lt r (sel % 2 ^ r) slot hs; omega
      · exact h
    by_cases hm : sel / 2 ^ r % 2 = 1
    · rw [if_pos hm]
      by_cases hlt : (if slot < 2 ^ r then selectSwapPerm r (sel % 2 ^ r) slot else slot) < 2 ^ r
      · rw [if_pos hlt]; omega
      · rw [if_neg hlt]; omega
    · rw [if_neg hm]; exact ha

theorem selectSwapPerm_slot0 : ∀ (r sel : ℕ), sel < 2 ^ r → selectSwapPerm r sel 0 = sel
  | 0, sel, h => by simp [selectSwapPerm]; omega
  | r + 1, sel, h => by
    unfold selectSwapPerm; dsimp only
    have hp : 0 < 2 ^ r := by positivity
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    have hlo_lt : sel % 2 ^ r < 2 ^ r := Nat.mod_lt _ hp
    have hrec : selectSwapPerm r (sel % 2 ^ r) 0 = sel % 2 ^ r :=
      selectSwapPerm_slot0 r (sel % 2 ^ r) hlo_lt
    simp only [hp, ↓reduceIte, hrec, hlo_lt]
    by_cases hlt : sel < 2 ^ r
    · have hmsb : sel / 2 ^ r % 2 = 0 := by rw [Nat.div_eq_of_lt hlt]
      simp [hmsb, Nat.mod_eq_of_lt hlt]
    · have hd1 : sel / 2 ^ r = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmsb : sel / 2 ^ r % 2 = 1 := by rw [hd1]
      have hmod : sel % 2 ^ r = sel - 2 ^ r := by
        have h1 := Nat.div_add_mod sel (2 ^ r)
        rw [hd1, mul_one] at h1; omega
      simp only [hmsb, ↓reduceIte, hmod]; omega

/-- Clean `CleanSim` theorem for `regCSWAP` (`4 * w` `T`, `0` `TOFF`, `1` clean ancilla). -/
theorem regCSWAP_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rA rB : QRegister w n) (anc : Wire n)
    (hca : (QRegister.singleton ctrl).DisjointWires rA)
    (hcb : (QRegister.singleton ctrl).DisjointWires rB)
    (hab : rA.DisjointWires rB)
    (hcan : ctrl ≠ anc)
    (haan : (QRegister.singleton anc).DisjointWires rA)
    (hban : (QRegister.singleton anc).DisjointWires rB) :
    let h_ab : rA.DisjointWires rB := hab
    let h_c_ab : (QRegister.singleton ctrl).DisjointWires (rA.concat rB h_ab) :=
      disjoint_concat_right h_ab hca hcb
    let rT := (QRegister.singleton ctrl).concat (rA.concat rB h_ab) h_c_ab
    let cswapPerm : Equiv.Perm (BitAssignment (1 + (w + w))) :=
      { toFun := fun γ idx ↦
          if γ 0 = 1 then
            if h1 : 1 ≤ idx.val ∧ idx.val < 1 + w then
              γ (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - 1, by omega⟩))
            else if h2 : 1 + w ≤ idx.val then
              γ (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - (1 + w), by omega⟩))
            else γ idx
          else γ idx
        invFun := fun γ idx ↦
          if γ 0 = 1 then
            if h1 : 1 ≤ idx.val ∧ idx.val < 1 + w then
              γ (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - 1, by omega⟩))
            else if h2 : 1 + w ≤ idx.val then
              γ (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - (1 + w), by omega⟩))
            else γ idx
          else γ idx
        left_inv := fun γ ↦ by
          funext idx; by_cases hc : γ 0 = 1
          · simp only [hc, ↓reduceIte]
            rw [if_pos (by simp [hc])]
            by_cases h1 : 1 ≤ idx.val ∧ idx.val < 1 + w
            · rw [dif_pos h1, dif_neg (by simp [Fin.val_natAdd]),
                dif_pos (by simp [Fin.val_natAdd])]
              congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
            · by_cases h2 : 1 + w ≤ idx.val
              · rw [dif_neg h1, dif_pos h2,
                  dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
                congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
              · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          · simp [hc]
        right_inv := fun γ ↦ by
          funext idx; by_cases hc : γ 0 = 1
          · simp only [hc, ↓reduceIte]
            rw [if_pos (by simp [hc])]
            by_cases h1 : 1 ≤ idx.val ∧ idx.val < 1 + w
            · rw [dif_pos h1, dif_neg (by simp [Fin.val_natAdd]),
                dif_pos (by simp [Fin.val_natAdd])]
              congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
            · by_cases h2 : 1 + w ≤ idx.val
              · rw [dif_neg h1, dif_pos h2,
                  dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
                congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
              · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          · simp [hc] }
    CleanSim rT (QRegister.singleton anc) (bitPermUnitary cswapPerm)
      (regCSWAP (Var := Var) v ctrl rA rB anc hca hcb hab hcan haan hban) := by
  intro h_ab h_c_ab rT cswapPerm
  have hdisj : rT.DisjointWires (QRegister.singleton anc) :=
    disjoint_concat_left _ (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; fin_cases j; exact hcan)
      (disjoint_concat_left h_ab haan.symm hban.symm)
  let step : Fin w → Unitary (2 ^ (1 + (w + w))) := fun i ↦
    (cswapCircuit (0 : Wire (1 + (w + w)))
      (Fin.natAdd 1 (Fin.castAdd w i))
      (Fin.natAdd 1 (Fin.natAdd w i))
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this
          have := i.isLt; omega)).eval
  have hstep : ∀ i : Fin w,
      CleanSim rT (QRegister.singleton anc) (step i)
        (jonesCSWAP v ctrl (rA i) (rB i) anc
          (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
          hcan (haan.ne 0 i).symm (hban.ne 0 i).symm) := by
    intro i
    have h0 : rT 0 = ctrl := by
      dsimp only [rT]; rw [show (0 : Fin (1 + (w + w))) = Fin.castAdd _ 0 from rfl,
        QRegister.concat_apply_left]; rfl
    have ha : rT (Fin.natAdd 1 (Fin.castAdd w i)) = rA i := by
      dsimp only [rT]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hb : rT (Fin.natAdd 1 (Fin.natAdd w i)) = rB i := by
      dsimp only [rT]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hc := CleanSim.ofJonesCSWAP (Var := Var) v rT (QRegister.singleton anc) hdisj
      0 (Fin.natAdd 1 (Fin.castAdd w i)) (Fin.natAdd 1 (Fin.natAdd w i)) 0
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this
          have := i.isLt; omega)
    have hJC : ∀ {c₁ c₂ a₁ a₂ b₁ b₂ anc₁ anc₂ : Wire n}
        (hc : c₁ = c₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (han : anc₁ = anc₂)
        {h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'},
        jonesCSWAP (Var := Var) v c₁ a₁ b₁ anc₁ h1 h2 h3 h4 h5 h6 =
        jonesCSWAP (Var := Var) v c₂ a₂ b₂ anc₂ h1' h2' h3' h4' h5' h6' := by
      intro _ _ _ _ _ _ _ _ hc ha hb han _ _ _ _ _ _ _ _ _ _ _ _
      subst hc; subst ha; subst hb; subst han; rfl
    rwa [hJC h0 ha hb rfl] at hc
  let pairs := List.ofFn fun i : Fin w ↦
    (step i, jonesCSWAP (Var := Var) v ctrl (rA i) (rB i) anc
      (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
      hcan (haan.ne 0 i).symm (hban.ne 0 i).symm)
  have hfold := CleanSim.dseq hdisj pairs (by
    intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hstep i)
  have hmap : pairs.map Prod.snd = List.ofFn fun i : Fin w ↦
      jonesCSWAP (Var := Var) v ctrl (rA i) (rB i) anc
        (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
        hcan (haan.ne 0 i).symm (hban.ne 0 i).symm := by
    simp [pairs, List.map_ofFn, Function.comp_def]
  have hU_eq : pairs.foldr (fun x acc ↦ acc * x.1) 1 = bitPermUnitary cswapPerm := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    -- Each `cswapCircuit 0 (1+i) (1+w+i)` independently swaps bit `1+i` and bit `1+w+i` iff `γ 0 = 1`.
    have hket_cswap : ∀ (i : Fin w) (δ : BitAssignment (1 + (w + w))),
        (step i).1 *ᵥ ket δ =
          ket (if δ 0 = 1 then
            Function.update
              (Function.update δ (Fin.natAdd 1 (Fin.castAdd w i))
                (δ (Fin.natAdd 1 (Fin.natAdd w i))))
              (Fin.natAdd 1 (Fin.natAdd w i))
              (δ (Fin.natAdd 1 (Fin.castAdd w i)))
          else δ) := by
      intro i δ
      dsimp only [step, cswapCircuit]
      simp only [eval_seq_mulVec, ket_CNOT, ket_TOFF]
      congr 1; funext q
      have h0a : (0 : Wire (1 + (w + w))) ≠ Fin.natAdd 1 (Fin.castAdd w i) := by
        intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega
      have h0b : (0 : Wire (1 + (w + w))) ≠ Fin.natAdd 1 (Fin.natAdd w i) := by
        intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega
      have hab' : Fin.natAdd 1 (Fin.castAdd w i) ≠ Fin.natAdd 1 (Fin.natAdd w i) := by
        intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this
        have := i.isLt; omega
      by_cases hq1 : q = Fin.natAdd 1 (Fin.castAdd w i)
      · subst hq1
        rcases bit_cases (δ 0) with h0 | h0 <;>
          rcases bit_cases (δ (Fin.natAdd 1 (Fin.castAdd w i))) with h1 | h1 <;>
          rcases bit_cases (δ (Fin.natAdd 1 (Fin.natAdd w i))) with h2 | h2 <;>
          simp only [Function.update_self, Function.update_of_ne h0a, Function.update_of_ne h0a.symm,
            Function.update_of_ne h0b, Function.update_of_ne h0b.symm, Function.update_of_ne hab',
            Function.update_of_ne hab'.symm, h0, h1, h2, mul_zero, mul_one, zero_mul,
            add_zero, zero_add, one_add_one_zmod2, CharTwo.add_self_eq_zero,
            one_ne_zero, zero_ne_one, ↓reduceIte]
      · by_cases hq2 : q = Fin.natAdd 1 (Fin.natAdd w i)
        · subst hq2
          rcases bit_cases (δ 0) with h0 | h0 <;>
            rcases bit_cases (δ (Fin.natAdd 1 (Fin.castAdd w i))) with h1 | h1 <;>
            rcases bit_cases (δ (Fin.natAdd 1 (Fin.natAdd w i))) with h2 | h2 <;>
            simp only [Function.update_self, Function.update_of_ne h0a, Function.update_of_ne h0a.symm,
              Function.update_of_ne h0b, Function.update_of_ne h0b.symm, Function.update_of_ne hab',
              Function.update_of_ne hab'.symm, h0, h1, h2, mul_zero, mul_one, zero_mul,
              add_zero, zero_add, one_add_one_zmod2, CharTwo.add_self_eq_zero,
              one_ne_zero, zero_ne_one, ↓reduceIte]
        · rw [Function.update_of_ne hq1, Function.update_of_ne hq2, Function.update_of_ne hq1]
          split_ifs
          · rw [Function.update_of_ne hq2, Function.update_of_ne hq1]
          · rfl
    have haux : ∀ (is : List (Fin w)) (δ : BitAssignment (1 + (w + w))), is.Nodup →
        ((is.map step).foldr (fun u acc ↦ acc * u.1) 1) *ᵥ ket δ =
          ket (if δ 0 = 1 then
            fun idx ↦
              if h1 : ∃ i ∈ is, Fin.natAdd 1 (Fin.castAdd w i) = idx then
                δ (Fin.natAdd 1 (Fin.natAdd w (Classical.choose h1)))
              else if h2 : ∃ i ∈ is, Fin.natAdd 1 (Fin.natAdd w i) = idx then
                δ (Fin.natAdd 1 (Fin.castAdd w (Classical.choose h2)))
              else δ idx
          else δ) := by
      intro is; induction is with
      | nil => intro δ _; simp only [List.map_nil, List.foldr_nil, Matrix.one_mulVec,
          List.not_mem_nil, false_and, exists_false, ↓reduceDIte, ite_self]
      | cons i is ih =>
        intro δ hnd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.foldr_cons, ← Matrix.mulVec_mulVec]
        rw [hket_cswap i δ, ih _ hnd.2]
        congr 1; funext idx
        rcases bit_cases (δ 0) with h0 | h0
        · simp [h0]
        · have h0a : (0 : Wire (1 + (w + w))) ≠ Fin.natAdd 1 (Fin.castAdd w i) := by
            intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega
          have h0b : (0 : Wire (1 + (w + w))) ≠ Fin.natAdd 1 (Fin.natAdd w i) := by
            intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; omega
          have hab' : Fin.natAdd 1 (Fin.castAdd w i) ≠ Fin.natAdd 1 (Fin.natAdd w i) := by
            intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this
            have := i.isLt; omega
          simp only [h0, ↓reduceIte, Function.update_of_ne h0b, Function.update_of_ne h0a]
          by_cases h1 : ∃ j ∈ is, Fin.natAdd 1 (Fin.castAdd w j) = idx
          · have h1' : ∃ j ∈ i :: is, Fin.natAdd 1 (Fin.castAdd w j) = idx :=
              let ⟨j, hm, he⟩ := h1; ⟨j, List.mem_cons_of_mem _ hm, he⟩
            rw [dif_pos h1, dif_pos h1']
            have hch : Classical.choose h1' = Classical.choose h1 := by
              have e1 := (Classical.choose_spec h1).2
              have e2 := (Classical.choose_spec h1').2
              have hv := congrArg Fin.val (e2.trans e1.symm)
              rw [Fin.val_natAdd, Fin.val_natAdd, Fin.val_castAdd, Fin.val_castAdd] at hv
              exact Fin.ext (by omega)
            have hne : Classical.choose h1 ≠ i := fun he ↦ hnd.1 (he ▸ (Classical.choose_spec h1).1)
            have hn1 : Fin.natAdd 1 (Fin.natAdd w (Classical.choose h1)) ≠
                Fin.natAdd 1 (Fin.natAdd w i) := by
              intro h; have hv := congrArg Fin.val h; simp [Fin.val_natAdd] at hv; exact hne (Fin.ext hv)
            have hn2 : Fin.natAdd 1 (Fin.natAdd w (Classical.choose h1)) ≠
                Fin.natAdd 1 (Fin.castAdd w i) := by
              intro h; have hv := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
            rw [hch, Function.update_of_ne hn1, Function.update_of_ne hn2]
          · by_cases h2 : ∃ j ∈ is, Fin.natAdd 1 (Fin.natAdd w j) = idx
            · have hn1' : ¬∃ j ∈ i :: is, Fin.natAdd 1 (Fin.castAdd w j) = idx := by
                rintro ⟨j, hm, he⟩; rcases List.mem_cons.mp hm with rfl | hm'
                · rcases h2 with ⟨j', _, he'⟩
                  have hv := congrArg Fin.val (he.trans he'.symm)
                  simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
                · exact h1 ⟨j, hm', he⟩
              have h2' : ∃ j ∈ i :: is, Fin.natAdd 1 (Fin.natAdd w j) = idx :=
                let ⟨j, hm, he⟩ := h2; ⟨j, List.mem_cons_of_mem _ hm, he⟩
              rw [dif_neg h1, dif_pos h2, dif_neg hn1', dif_pos h2']
              have hch : Classical.choose h2' = Classical.choose h2 := by
                have e1 := (Classical.choose_spec h2).2
                have e2 := (Classical.choose_spec h2').2
                have hv := congrArg Fin.val (e2.trans e1.symm)
                rw [Fin.val_natAdd, Fin.val_natAdd, Fin.val_natAdd, Fin.val_natAdd] at hv
                exact Fin.ext (by omega)
              have hne : Classical.choose h2 ≠ i := fun he ↦ hnd.1 (he ▸ (Classical.choose_spec h2).1)
              have hn1 : Fin.natAdd 1 (Fin.castAdd w (Classical.choose h2)) ≠
                  Fin.natAdd 1 (Fin.natAdd w i) := by
                intro h; have hv := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
              have hn2 : Fin.natAdd 1 (Fin.castAdd w (Classical.choose h2)) ≠
                  Fin.natAdd 1 (Fin.castAdd w i) := by
                intro h; have hv := congrArg Fin.val h
                rw [Fin.val_natAdd, Fin.val_natAdd, Fin.val_castAdd, Fin.val_castAdd] at hv
                exact hne (Fin.ext (by omega))
              rw [hch, Function.update_of_ne hn1, Function.update_of_ne hn2]
            · rw [dif_neg h1, dif_neg h2]
              by_cases hqa : idx = Fin.natAdd 1 (Fin.castAdd w i)
              · subst hqa
                have h1' : ∃ j ∈ i :: is, Fin.natAdd 1 (Fin.castAdd w j) =
                    Fin.natAdd 1 (Fin.castAdd w i) := ⟨i, List.mem_cons_self .., rfl⟩
                rw [dif_pos h1', Function.update_of_ne hab', Function.update_self]
                have hch : Classical.choose h1' = i := by
                  have hv := congrArg Fin.val (Classical.choose_spec h1').2
                  rw [Fin.val_natAdd, Fin.val_natAdd, Fin.val_castAdd, Fin.val_castAdd] at hv
                  exact Fin.ext (by omega)
                rw [hch]
              · by_cases hqb : idx = Fin.natAdd 1 (Fin.natAdd w i)
                · subst hqb
                  have hn1' : ¬∃ j ∈ i :: is, Fin.natAdd 1 (Fin.castAdd w j) =
                      Fin.natAdd 1 (Fin.natAdd w i) := by
                    rintro ⟨j, hm, he⟩; have hv := congrArg Fin.val he
                    simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
                  have h2' : ∃ j ∈ i :: is, Fin.natAdd 1 (Fin.natAdd w j) =
                      Fin.natAdd 1 (Fin.natAdd w i) := ⟨i, List.mem_cons_self .., rfl⟩
                  rw [dif_neg hn1', dif_pos h2', Function.update_self]
                  have hch : Classical.choose h2' = i := by
                    have hv := congrArg Fin.val (Classical.choose_spec h2').2
                    rw [Fin.val_natAdd, Fin.val_natAdd, Fin.val_natAdd, Fin.val_natAdd] at hv
                    exact Fin.ext (by omega)
                  rw [hch]
                · have hn1' : ¬∃ j ∈ i :: is, Fin.natAdd 1 (Fin.castAdd w j) = idx := by
                    rintro ⟨j, hm, he⟩; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact hqa he.symm
                    · exact h1 ⟨j, hm', he⟩
                  have hn2' : ¬∃ j ∈ i :: is, Fin.natAdd 1 (Fin.natAdd w j) = idx := by
                    rintro ⟨j, hm, he⟩; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact hqb he.symm
                    · exact h2 ⟨j, hm', he⟩
                  rw [dif_neg hn1', dif_neg hn2', Function.update_of_ne hqb,
                    Function.update_of_ne hqa]
    have hLHS : (pairs.foldr (fun (x : Unitary (2 ^ (1 + (w + w))) × DynamicCircuit Var n) acc ↦
          acc * x.1) 1).1 =
        ((List.finRange w).map step).foldr (fun u acc ↦ acc * u.1) 1 := by
      have : ∀ l : List (Fin w),
          ((l.map fun i ↦ (step i, jonesCSWAP (Var := Var) v ctrl (rA i) (rB i) anc
            (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
            hcan (haan.ne 0 i).symm (hban.ne 0 i).symm)).foldr
              (fun (x : Unitary (2 ^ (1 + (w + w))) × DynamicCircuit Var n) acc ↦ acc * x.1) 1).1 =
          (l.map step).foldr (fun u acc ↦ acc * u.1) 1 := by
        intro l; induction l with
        | nil => simp
        | cons i is ih => simp [ih]
      dsimp only [pairs]; rw [List.ofFn_eq_map]; exact this (List.finRange w)
    have hRHS_ket : (bitPermUnitary cswapPerm).1 *ᵥ ket γ = ket (cswapPerm γ) := by
      have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (1 + (w + w))) cswapPerm γ
      rw [QRegister.whole_embedUnitary] at h
      exact h.trans (congrArg ket (funext fun q ↦
        writeReg_apply_reg γ (QRegister.whole (1 + (w + w))) _ q))
    rw [hLHS, haux (List.finRange w) γ (List.nodup_finRange w), hRHS_ket]
    congr 1; funext idx
    change _ = cswapPerm.toFun γ idx
    dsimp only [cswapPerm]
    rcases bit_cases (γ 0) with h0 | h0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : 1 ≤ idx.val ∧ idx.val < 1 + w
      · have hex : ∃ i ∈ List.finRange w, Fin.natAdd 1 (Fin.castAdd w i) = idx :=
          ⟨⟨idx.val - 1, by omega⟩, List.mem_finRange _, Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)⟩
        rw [dif_pos hex, dif_pos h1]
        have hch : Classical.choose hex = ⟨idx.val - 1, by omega⟩ := by
          have hv := congrArg Fin.val (Classical.choose_spec hex).2
          rw [Fin.val_natAdd, Fin.val_castAdd] at hv
          exact Fin.ext (by dsimp only; omega)
        rw [hch]
      · by_cases h2 : 1 + w ≤ idx.val
        · have hn1 : ¬∃ i ∈ List.finRange w, Fin.natAdd 1 (Fin.castAdd w i) = idx := by
            rintro ⟨i, _, he⟩; have hv := congrArg Fin.val he
            simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          have hex : ∃ i ∈ List.finRange w, Fin.natAdd 1 (Fin.natAdd w i) = idx :=
            ⟨⟨idx.val - (1 + w), by omega⟩, List.mem_finRange _,
              Fin.ext (by simp [Fin.val_natAdd]; omega)⟩
          rw [dif_neg hn1, dif_pos hex, dif_neg h1, dif_pos h2]
          have hch : Classical.choose hex = ⟨idx.val - (1 + w), by omega⟩ := by
            have hv := congrArg Fin.val (Classical.choose_spec hex).2
            rw [Fin.val_natAdd, Fin.val_natAdd] at hv
            exact Fin.ext (by dsimp only; omega)
          rw [hch]
        · have hn1 : ¬∃ i ∈ List.finRange w, Fin.natAdd 1 (Fin.castAdd w i) = idx := by
            rintro ⟨i, _, he⟩; have hv := congrArg Fin.val he
            simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          have hn2 : ¬∃ i ∈ List.finRange w, Fin.natAdd 1 (Fin.natAdd w i) = idx := by
            rintro ⟨i, _, he⟩; have hv := congrArg Fin.val he
            simp [Fin.val_natAdd] at hv; omega
          rw [dif_neg hn1, dif_neg hn2, dif_neg h1, dif_neg h2]
  rw [hmap, hU_eq] at hfold
  exact hfold

end QuantumComputation.THC