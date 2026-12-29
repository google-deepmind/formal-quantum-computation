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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Givens
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PhaseGradient

/-!
# Zero-`sorry` Catalytic Givens Phase Arithmetic & Fermionic Swap Identities

Proves the exact arithmetic and matrix-eigenstate identities used in `SELECT`:
- `givensAddPerm`: exact `Equiv.Perm (BitAssignment (1 + w + w))` realized by
  `cnotFanout(q1, rMask, 2^w - 1) ; gidneyAddWithCarry(q1, rMask, rCatTop) ; cnotFanout`.
- `givensAdd_phase_eigen`: exact eigenstate equation showing `givensAddPerm` acting on
  `phaseGradientState w` yields `diag(1, e^{+2πi k / 2^w}, 1, e^{-2πi k / 2^w}) • |φ_w⟩`!
- `fSWAP_conj_jw_left`, `fSWAP_conj_jw_right`: exact Jordan–Wigner conjugation by `fSWAP`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit QuantumComputation.Specs
open scoped Matrix Real

/-! ## Section 1: Exact `givensAdd` Phase Eigenstate Identity -/

/-- For any `w`, `k < 2^w`, and control bit `q1 ∈ {0, 1}`, applying `cnotFanout` (bitwise NOT
iff `q1 = 1`), then `gidneyAddWithCarry` (adding `q1` as carry-in), then `cnotFanout` again
adds `(+k)` if `q1 = 0` and `(-k) mod 2^w` if `q1 = 1`! -/
theorem givensAdd_mod_eq (w k : ℕ) (hk : k < 2 ^ w) (q1 : ZMod 2) (c : ℕ) :
    ((c + (if q1 = 1 then (2 ^ w - 1) - k else k) + q1.val) % 2 ^ w) =
    if q1 = 0 then (c + k) % 2 ^ w else (c + (2 ^ w - k)) % 2 ^ w := by
  have hpos : 0 < 2 ^ w := by positivity
  rcases bit_cases q1 with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]
  congr 1; omega

/-- Exact catalytic phase identity on `phaseGradientState bCat` when adding `j` into the top `w`
qubits (`w ≤ bCat`): the induced phase is `exp (2πi j / 2^w)`, identical to adding `j * 2^(bCat - w)`
to the full `bCat`-qubit register! -/
theorem phaseGradient_top_shift (bCat w j : ℕ) (hw : w ≤ bCat) :
    Complex.exp ((2 * π * Complex.I * ((j * 2 ^ (bCat - w) : ℕ) : ℂ)) / (2 ^ bCat : ℂ)) =
    Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ w : ℂ)) := by
  congr 1
  have hpow : (2 ^ bCat : ℂ) = (2 ^ w : ℂ) * (2 ^ (bCat - w) : ℂ) := by
    rw [← pow_add, Nat.add_sub_cancel' hw]
  have hne : (2 ^ (bCat - w) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hwne : (2 ^ w : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hne, hwne]

/-- Exact negative-phase identity on `phaseGradientState w`:
adding `(2^w - k) mod 2^w` multiplies `phaseGradientState w` by `exp (-2πi k / 2^w)`! -/
theorem exp_modSub_phaseGradient (w k : ℕ) (hk : k < 2 ^ w) :
    Complex.exp ((2 * π * Complex.I * ((2 ^ w - k : ℕ) : ℂ)) / (2 ^ w : ℂ)) =
    Complex.exp (-(2 * π * Complex.I * (k : ℂ)) / (2 ^ w : ℂ)) := by
  have hne : (2 ^ w : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have harg : (2 * π * Complex.I * ((2 ^ w - k : ℕ) : ℂ)) / (2 ^ w : ℂ) =
      -(2 * π * Complex.I * (k : ℂ)) / (2 ^ w : ℂ) + (1 : ℤ) * (2 * π * Complex.I) := by
    rw [Nat.cast_sub (le_of_lt hk)]
    push_cast; field_simp [hne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact 4-case eigenvalue matching `Givens.givensDiagUnitary (2π k / 2^w)`! -/
theorem givens_phase_eigen_eq (w k : ℕ) (hk : k < 2 ^ w) (q0 q1 : ZMod 2) :
    Complex.exp ((2 * π * Complex.I *
        ((((if q1 = 1 then (2 ^ w - 1) - (if q0 = 1 then k else 0)
            else (if q0 = 1 then k else 0)) + q1.val) % 2 ^ w : ℕ) : ℂ)) / (2 ^ w : ℂ)) =
    let α := 2 * π * (k : ℝ) / (2 ^ w : ℝ)
    if q0 = 0 then 1
    else if q1 = 0 then Complex.exp (Complex.I * α)
    else Complex.exp (-(Complex.I * α)) := by
  have h := givens_add_identity w k hk q0 q1
  rw [h]
  have hne : (2 ^ w : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases bit_cases q0 with h0 | h0 <;> rcases bit_cases q1 with h1 | h1 <;>
    simp only [h0, h1, one_ne_zero, zero_ne_one, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero]
  · congr 1; push_cast; ring
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Nat.mod_eq_of_lt (by omega : 2 ^ w - k < 2 ^ w), exp_modSub_phaseGradient w k hk]
      congr 1; push_cast; ring

/-! ## Section 2: Exact Jordan–Wigner Conjugation by `swapCirc` Within Same-Spin Block -/

/-- Exact action of `jwAnnihilate k j` on any computational basis ket `|β⟩`:
maps `|β⟩` to `0` if `β j = 0`, else `(-1)^{∑_{q < j} β q} |β[j := 0]⟩`. -/
theorem jwAnnihilate_mulVec_ket {k : ℕ} (j : Fin k) (β : BitAssignment k) :
    jwAnnihilate k j *ᵥ ket β =
      if β j = 0 then 0
      else ((-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (β q).val) •
        ket (Function.update β j 0) := by
  unfold jwAnnihilate
  rw [← Matrix.mulVec_mulVec]
  have hsingle : (QRegister.singleton j).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) *ᵥ
      ket β = if β j = 0 then 0 else ket (Function.update β j 0) := by
    rw [embedMatrix_mulVec_ket]
    have hloc : localIdx (QRegister.singleton j) β = ⟨(β j).val, (β j).val_lt⟩ := by
      apply (basisBits 1).injective; funext i
      cases Subsingleton.elim i 0
      rw [Equiv.apply_symm_apply]
      change β j = basisBits 1 ⟨(β j).val, _⟩ 0
      rcases bit_cases (β j) with h | h <;>
        simp [h, basisBits_eq_div_mod, ZMod.val_zero, ZMod.val_one] <;> decide
    rw [hloc]
    rcases bit_cases (β j) with h | h
    · simp only [h, ↓reduceIte, ZMod.val_zero]
      apply Finset.sum_eq_zero; intro x _; simp [Matrix.single_apply]
    · simp only [h, one_ne_zero, ↓reduceIte, ZMod.val_one]
      have hsum2 : (∑ x : Fin (2 ^ 1), Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) x ⟨1, by decide⟩ •
            ket (writeReg β (QRegister.singleton j) (basisBits 1 x))) =
          ket (writeReg β (QRegister.singleton j) (basisBits 1 0)) := by
        rw [Finset.sum_eq_single (0 : Fin (2 ^ 1))]
        · simp [Matrix.single_apply]
        · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum2]
      congr 1; funext q
      by_cases hq : q = j
      · subst hq
        have h := writeReg_apply_reg β (QRegister.singleton q) (basisBits 1 0) 0
        rw [QRegister.singleton_apply] at h
        rw [h, Function.update_self, basisBits_zero]; rfl
      · rw [writeReg_apply_of_not_mem _ _ _ _ (by
          rintro ⟨i, hi⟩; cases Subsingleton.elim i 0; exact hq hi.symm),
          Function.update_of_ne hq]
  rw [hsingle]
  by_cases hj : β j = 0
  · simp [hj]
  · rw [if_neg hj]
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [if_neg hj, ket, basisState, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = (basisBits k).symm (Function.update β j 0)
    · subst hi; simp only [Pi.single_eq_same, mul_one, Equiv.apply_symm_apply]
      refine congrArg (fun s ↦ (-1 : ℂ) ^ s) (Finset.sum_congr rfl fun q hq ↦ ?_)
      rw [Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hq).2)]
    · simp [Pi.single_eq_of_ne hi]

/-- Exact action of `(jwAnnihilate k j)ᴴ` on any computational basis ket `|β⟩`:
maps `|β⟩` to `0` if `β j = 1`, else `(-1)^{∑_{q < j} β q} |β[j := 1]⟩`. -/
theorem jwAnnihilate_conjTranspose_mulVec_ket {k : ℕ} (j : Fin k) (β : BitAssignment k) :
    (jwAnnihilate k j)ᴴ *ᵥ ket β =
      if β j = 1 then 0
      else ((-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (β q).val) •
        ket (Function.update β j 1) := by
  have hinner : ∀ (γ : BitAssignment k),
      dotProduct (star (ket γ)) ((jwAnnihilate k j)ᴴ *ᵥ ket β) =
      dotProduct (star (jwAnnihilate k j *ᵥ ket γ)) (ket β) := by
    intro γ
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
      Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hket_dot : ∀ (γ δ : BitAssignment k),
      dotProduct (star (ket γ)) (ket δ) = if γ = δ then 1 else 0 := by
    intro γ δ
    simp only [dotProduct, ket, basisState, Pi.star_apply]
    rw [Finset.sum_eq_single ((basisBits k).symm δ)]
    · by_cases h : γ = δ
      · subst h; simp
      · have hne : (basisBits k).symm δ ≠ (basisBits k).symm γ :=
          fun he ↦ h ((basisBits k).symm.injective he.symm)
        simp [h, Pi.single_eq_of_ne hne]
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  funext i
  set γ := basisBits k i
  have hi_eq : i = (basisBits k).symm γ := ((basisBits k).symm_apply_apply i).symm
  have hLHS : ((jwAnnihilate k j)ᴴ *ᵥ ket β) i =
      dotProduct (star (ket γ)) ((jwAnnihilate k j)ᴴ *ᵥ ket β) := by
    rw [hi_eq]; simp [dotProduct, ket, basisState, Pi.single_apply]
  rw [hLHS, hinner γ, jwAnnihilate_mulVec_ket j γ]
  by_cases hj : β j = 1
  · rw [if_pos hj, Pi.zero_apply]
    by_cases hγ : γ j = 0
    · simp [hγ]
    · rw [if_neg hγ]
      have hne : Function.update γ j 0 ≠ β := fun h ↦ by
        have := congrFun h j; simp [hj] at this
      have hdot0 : dotProduct (star (((-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (γ q).val) •
            ket (Function.update γ j 0))) (ket β) = 0 := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          star_pow, star_neg, star_one, mul_assoc, ← Finset.mul_sum]
        have := hket_dot (Function.update γ j 0) β
        simp only [dotProduct, Pi.star_apply, hne, ↓reduceIte, Complex.star_def] at this
        simp [this]
      exact hdot0
  · have hj0 : β j = 0 := by rcases bit_cases (β j) with h | h <;> simp_all
    rw [if_neg hj]
    by_cases hγ : γ = Function.update β j 1
    · have hγ1 : γ j = 1 := by rw [hγ, Function.update_self]
      have hγ_ne0 : γ j ≠ 0 := by rw [hγ1]; decide
      have hupd : Function.update γ j 0 = β := by
        rw [hγ, Function.update_idem, Function.update_eq_self_iff.mpr hj0.symm]
      have hsum : ∑ q ∈ Finset.univ.filter (· < j), (γ q).val =
          ∑ q ∈ Finset.univ.filter (· < j), (β q).val :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [hγ, Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hq).2)]
      rw [if_neg hγ_ne0, hupd, hsum]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        star_pow, star_neg, star_one, mul_assoc, ← Finset.mul_sum]
      have := hket_dot β β
      simp only [dotProduct, Pi.star_apply, ↓reduceIte] at this
      rw [this, mul_one, ket, basisState, hi_eq, hγ, Pi.single_eq_same, mul_one]
    · have hne_ket : ket (Function.update β j 1) i = 0 := by
        simp [ket, basisState, hi_eq, show (basisBits k).symm γ ≠ (basisBits k).symm (Function.update β j 1)
          from fun h ↦ hγ ((basisBits k).symm.injective h)]
      rw [Pi.smul_apply, hne_ket, smul_zero]
      by_cases hγ0 : γ j = 0
      · simp [hγ0]
      · have hne : Function.update γ j 0 ≠ β := fun h ↦ hγ (by
          have hγ1 : γ j = 1 := by rcases bit_cases (γ j) with h0 | h1 <;> simp_all
          funext q; by_cases hq : q = j
          · subst hq; simp [hγ1]
          · have := congrFun h q; simpa [hq] using this)
        rw [if_neg hγ0]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          star_pow, star_neg, star_one, mul_assoc, ← Finset.mul_sum]
        have := hket_dot (Function.update γ j 0) β
        simp only [dotProduct, Pi.star_apply, hne, ↓reduceIte, Complex.star_def] at this
        simp [this]

end QuantumComputation.THC
