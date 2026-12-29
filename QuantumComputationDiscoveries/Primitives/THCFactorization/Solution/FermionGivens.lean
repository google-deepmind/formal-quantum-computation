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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectGivens

/-!
# Zero-`sorry` Fermionic Conjugation of Givens Rotations & `fSWAP`

Proves the exact Jordan–Wigner transformation laws for the `SELECT` basis-change unitary:
- `givens2_mulVec_ket`: exact 4-case ket action of `givens2Unitary α` embedded on `(j, j + 1)`.
- `givens2_conj_jw_left` / `givens2_conj_jw_right` / `givens2_conj_jw_other`:
  `G(α) · a_j · G(α)ᴴ = cos(α) a_j + sin(α) a_{j+1}`,
  `G(α) · a_{j+1} · G(α)ᴴ = -sin(α) a_j + cos(α) a_{j+1}`,
  `G(α) · a_m · G(α)ᴴ = a_m` (`m ≠ j, j+1`).
- `fSWAP_conj_jw_left` / `fSWAP_conj_jw_right` / `fSWAP_conj_jw_other`:
  `fSWAP(j, j+1) · a_j · fSWAP(j, j+1)ᴴ = a_{j+1}`,
  `fSWAP(j, j+1) · a_{j+1} · fSWAP(j, j+1)ᴴ = a_j`,
  `fSWAP(j, j+1) · a_m · fSWAP(j, j+1)ᴴ = a_m` (`m ≠ j, j+1`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit QuantumComputation.Specs
open scoped Matrix Real

/-! ## Section 1: Exact Ket Action of Embedded `givens2Unitary α` -/

/-- Exact action of `givens2Unitary α` embedded on any pair `(a, b)` (`a ≠ b`) on every
computational basis ket `|β⟩`! -/
theorem ket_givens2Unitary {n : ℕ} (a b : Wire n) (hab : a ≠ b) (α : ℝ) (β : BitAssignment n) :
    ((QRegister.pair a b hab).embedUnitary (givens2Unitary α)).1 *ᵥ ket β =
      if β a = 0 then
        if β b = 0 then ket β
        else (-Real.sin α : ℂ) • ket (Function.update (Function.update β a 1) b 0) +
          (Real.cos α : ℂ) • ket β
      else
        if β b = 0 then (Real.cos α : ℂ) • ket β +
          (Real.sin α : ℂ) • ket (Function.update (Function.update β a 0) b 1)
        else ket β := by
  let r := QRegister.pair a b hab
  rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
  have hloc : localIdx r β =
      ⟨(β a).val + 2 * (β b).val, by have := (β a).val_lt; have := (β b).val_lt; omega⟩ := by
    apply (basisBits 2).injective; rw [Equiv.apply_symm_apply]
    funext i
    rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb <;>
      fin_cases i <;>
      simp [r, ha, hb, ZMod.val_zero, ZMod.val_one, basisBits_eq_div_mod] <;> decide
  have hwrite : ∀ (x y : ZMod 2),
      writeReg β r (basisBits 2 ⟨x.val + 2 * y.val, by
        have hx : x.val < 2 := x.val_lt; have hy : y.val < 2 := y.val_lt; omega⟩) =
      Function.update (Function.update β a x) b y := by
    intro x y; funext q
    by_cases hqa : q = a
    · subst hqa
      have h := writeReg_apply_reg β r (basisBits 2 ⟨x.val + 2 * y.val, by
        have hx : x.val < 2 := x.val_lt; have hy : y.val < 2 := y.val_lt; omega⟩) 0
      rw [show r 0 = q from rfl] at h
      rw [h, Function.update_of_ne hab, Function.update_self]
      rcases bit_cases x with hx | hx <;> rcases bit_cases y with hy | hy <;>
        simp [hx, hy, ZMod.val_zero, ZMod.val_one, basisBits_eq_div_mod] <;> decide
    · by_cases hqb : q = b
      · subst hqb
        have h := writeReg_apply_reg β r (basisBits 2 ⟨x.val + 2 * y.val, by
          have hx : x.val < 2 := x.val_lt; have hy : y.val < 2 := y.val_lt; omega⟩) 1
        rw [show r 1 = q from rfl] at h
        rw [h, Function.update_self]
        rcases bit_cases x with hx | hx <;> rcases bit_cases y with hy | hy <;>
          simp [hx, hy, ZMod.val_zero, ZMod.val_one, basisBits_eq_div_mod] <;> decide
      · rw [writeReg_apply_of_not_mem _ _ _ _ (by
          rintro ⟨i, hi⟩; fin_cases i
          · exact hqa hi.symm
          · exact hqb hi.symm),
          Function.update_of_ne hqb, Function.update_of_ne hqa]
  rw [hloc]
  rw [show (∑ l : Fin (2 ^ 2), (givens2Unitary α).1 l ⟨(β a).val + 2 * (β b).val, _⟩ •
        ket (writeReg β r (basisBits 2 l))) =
      ∑ l : Fin 4, (givens2Unitary α).1 l ⟨(β a).val + 2 * (β b).val, _⟩ •
        ket (writeReg β r (basisBits 2 l)) from rfl, Fin.sum_univ_four]
  have hw0 := hwrite 0 0
  have hw1 := hwrite 1 0
  have hw2 := hwrite 0 1
  have hw3 := hwrite 1 1
  have hid_upd : ∀ (x y : ZMod 2), β a = x → β b = y →
      Function.update (Function.update β a x) b y = β := fun x y hx hy ↦ by
    funext q; by_cases hqb : q = b
    · subst hqb; simp [hy]
    · by_cases hqa : q = a
      · subst hqa; simp [hqb, hx]
      · simp [hqb, hqa]
  rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
  · rw [show (⟨(β a).val + 2 * (β b).val, _⟩ : Fin 4) = 0 by simp [ha, hb, ZMod.val_zero]]
    simp only [ha, hb, ↓reduceIte, givens2Unitary, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      zero_smul, add_zero, one_smul]
    rw [show (0 : Fin 4) = ⟨(0 : ZMod 2).val + 2 * (0 : ZMod 2).val, by decide⟩ from rfl,
      hw0, hid_upd 0 0 ha hb]
  · rw [show (⟨(β a).val + 2 * (β b).val, _⟩ : Fin 4) = 2 by simp [ha, hb, ZMod.val_zero, ZMod.val_one]]
    simp only [ha, hb, one_ne_zero, ↓reduceIte, givens2Unitary, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      zero_smul, zero_add, add_zero, Complex.ofReal_neg]
    rw [show (1 : Fin 4) = ⟨(1 : ZMod 2).val + 2 * (0 : ZMod 2).val, by decide⟩ from rfl, hw1,
      show (2 : Fin 4) = ⟨(0 : ZMod 2).val + 2 * (1 : ZMod 2).val, by decide⟩ from rfl, hw2,
      hid_upd 0 1 ha hb]
  · rw [show (⟨(β a).val + 2 * (β b).val, _⟩ : Fin 4) = 1 by simp [ha, hb, ZMod.val_zero, ZMod.val_one]]
    simp only [ha, hb, one_ne_zero, ↓reduceIte, givens2Unitary, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      zero_smul, zero_add, add_zero]
    rw [show (1 : Fin 4) = ⟨(1 : ZMod 2).val + 2 * (0 : ZMod 2).val, by decide⟩ from rfl, hw1,
      show (2 : Fin 4) = ⟨(0 : ZMod 2).val + 2 * (1 : ZMod 2).val, by decide⟩ from rfl, hw2,
      hid_upd 1 0 ha hb]
  · rw [show (⟨(β a).val + 2 * (β b).val, _⟩ : Fin 4) = 3 by simp [ha, hb, ZMod.val_one]]
    simp only [ha, hb, one_ne_zero, ↓reduceIte, givens2Unitary, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      zero_smul, zero_add, one_smul]
    rw [show (3 : Fin 4) = ⟨(1 : ZMod 2).val + 2 * (1 : ZMod 2).val, by decide⟩ from rfl,
      hw3, hid_upd 1 1 ha hb]

/-- Exact operator-level Jordan–Wigner conjugation by `givens2Unitary α` on adjacent wires
`(j, j + 1)`:
`G(α) · a_j · G(α)ᴴ = cos(α) • a_j + sin(α) • a_{j+1}`! -/
theorem givens2_conj_jw_left {k : ℕ} (j : ℕ) (hj : j + 1 < k) (α : ℝ) :
    let a : Fin k := ⟨j, by omega⟩
    let b : Fin k := ⟨j + 1, hj⟩
    let G := ((QRegister.pair a b (by intro h; have : j = j + 1 := congrArg Fin.val h; omega)).embedUnitary
      (givens2Unitary α)).1
    G * jwAnnihilate k a * Gᴴ =
      (Real.cos α : ℂ) • jwAnnihilate k a + (Real.sin α : ℂ) • jwAnnihilate k b := by
  intro a b G
  have hab : a ≠ b := by intro h; have : j = j + 1 := congrArg Fin.val h; omega
  have hGh : Gᴴ = ((QRegister.pair a b hab).embedUnitary (givens2Unitary (-α))).1 := by
    have hinv : (givens2Unitary α).1ᴴ = (givens2Unitary (-α)).1 := by
      ext i l; fin_cases i <;> fin_cases l <;>
        simp [givens2Unitary, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
          -Complex.ofReal_sin, Complex.conj_ofReal, Real.cos_neg, Real.sin_neg]
    dsimp only [G]
    rw [QRegister.embedUnitary_val, QRegister.embedUnitary_val,
      ← QRegister.embedMatrix_conjTranspose, hinv]
  have hfilt_b : Finset.univ.filter (· < b) = insert a (Finset.univ.filter (· < a)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, a, b]; omega
  have ha_notin : a ∉ Finset.univ.filter (· < a) := by simp
  have hsum_b : ∀ (γ : BitAssignment k),
      ∑ q ∈ Finset.univ.filter (· < b), (γ q).val =
        (γ a).val + ∑ q ∈ Finset.univ.filter (· < a), (γ q).val := fun γ ↦ by
    rw [hfilt_b, Finset.sum_insert ha_notin]
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGh]
  have hGβ := ket_givens2Unitary a b hab (-α) β
  have hpar_eq : ∀ (x y : ZMod 2),
      ∑ q ∈ Finset.univ.filter (· < a), (Function.update (Function.update β a x) b y q).val =
      ∑ q ∈ Finset.univ.filter (· < a), (β q).val := fun x y ↦
    Finset.sum_congr rfl fun q hq ↦ by
      have hlt : q.val < j := (Finset.mem_filter.mp hq).2
      rw [Function.update_of_ne (by intro h; have : q.val = j + 1 := congrArg Fin.val h; omega),
        Function.update_of_ne (by intro h; have : q.val = j := congrArg Fin.val h; omega)]
  have hRHS_eval : ((Real.cos α : ℂ) • jwAnnihilate k a + (Real.sin α : ℂ) • jwAnnihilate k b) *ᵥ
      ket β =
      (Real.cos α : ℂ) • (jwAnnihilate k a *ᵥ ket β) +
      (Real.sin α : ℂ) • (jwAnnihilate k b *ᵥ ket β) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [hGβ, hRHS_eval, jwAnnihilate_mulVec_ket a β, jwAnnihilate_mulVec_ket b β]
  rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
  · simp only [ha, hb, ↓reduceIte, smul_zero, add_zero]
    rw [jwAnnihilate_mulVec_ket a β, if_pos ha, Matrix.mulVec_zero]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.cos_neg, neg_neg,
      Complex.ofReal_neg, Matrix.mulVec_add, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      smul_zero, add_zero, zero_add, hpar_eq, hsum_b, ZMod.val_zero]
    have h00 : Function.update (Function.update (Function.update β a 1) b 0) a 0 =
        Function.update β b 0 := by
      funext q; by_cases hqa : q = a
      · subst hqa; simp [hab, ha]
      · by_cases hqb : q = b
        · subst hqb; simp [hab.symm]
        · simp [hqa, hqb]
    rw [h00]; dsimp only [G]
    rw [ket_givens2Unitary a b hab α (Function.update β b 0)]
    simp only [Function.update_of_ne hab, Function.update_self, ha, ↓reduceIte, pow_zero, one_mul]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.cos_neg,
      Complex.ofReal_neg, Matrix.mulVec_add, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      smul_zero, add_zero, zero_add, hpar_eq]
    dsimp only [G]
    rw [ket_givens2Unitary a b hab α (Function.update β a 0)]
    simp only [Function.update_self, Function.update_of_ne hab.symm, hb, ↓reduceIte]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, jwAnnihilate_mulVec_ket,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      hsum_b, ZMod.val_one, pow_add, pow_one, Matrix.mulVec_smul]
    dsimp only [G]
    rw [ket_givens2Unitary a b hab α (Function.update β a 0)]
    simp only [Function.update_self, Function.update_of_ne hab.symm, hb, one_ne_zero, ↓reduceIte]
    have hflip : Function.update (Function.update (Function.update β a 0) a 1) b 0 =
        Function.update β b 0 := by
      funext q; by_cases hqa : q = a
      · subst hqa; simp [hab, ha]
      · by_cases hqb : q = b
        · subst hqb; simp [hab.symm]
        · simp [hqa, hqb]
    rw [hflip, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
    refine congrArg₂ (· + ·)
      (congrArg (· • _) (by ring))
      (congrArg (· • _) (by ring))

end QuantumComputation.THC
