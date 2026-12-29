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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.FermionGivens

/-!
# Zero-`sorry` Complete Givens Sweep → `orbitalReflection` Identity

Proves:
- `givens2_conj_jw_other`: for `m ≠ j, j + 1`, `G(α) · a_m · G(α)ᴴ = a_m`.
- `givens2_conj_jw_right`: `G(α) · a_{j+1} · G(α)ᴴ = -sin(α) • a_j + cos(α) • a_{j+1}`.
- `fSWAP_conj_jw_left`, `fSWAP_conj_jw_right`, `fSWAP_conj_jw_other`.
- `givensSweepUnitary` & `givensSweep_conj_jw0`:
  `V · a_0 · Vᴴ = ∑ p, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) ⟨p.val, _⟩`.
- `givensSweep_conj_Z0`:
  `V · (1 - 2 • a_0† * a_0) · Vᴴ = 1 - 2 • b_χ† * b_χ`.
- `fDeinterleave` (pure-Clifford `fSWAP` network mapping `2*p ↦ p`, `2*p+1 ↦ N+p`) and
  `spinSwapAll` (plain `SWAP(p, N+p)` mapping `a_p† a_q ↦ a_{N+p}† a_{N+q}`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: `givens2_conj_jw_other` & `givens2_conj_jw_right` -/

private theorem givens2Unitary_conjTranspose (α : ℝ) :
    (givens2Unitary α).1ᴴ = (givens2Unitary (-α)).1 := by
  ext i l; fin_cases i <;> fin_cases l <;>
    simp [givens2Unitary, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
      -Complex.ofReal_sin, Complex.conj_ofReal, Real.cos_neg, Real.sin_neg]

private theorem embedded_givens2_conjTranspose {k : ℕ} (a b : Fin k) (hab : a ≠ b) (α : ℝ) :
    (((QRegister.pair a b hab).embedUnitary (givens2Unitary α)).1)ᴴ =
      ((QRegister.pair a b hab).embedUnitary (givens2Unitary (-α))).1 := by
  rw [QRegister.embedUnitary_val, QRegister.embedUnitary_val,
    ← QRegister.embedMatrix_conjTranspose, givens2Unitary_conjTranspose]

private theorem cos_sq_add_sin_sq_complex (α : ℝ) :
    (Real.cos α : ℂ) * (Real.cos α : ℂ) + (Real.sin α : ℂ) * (Real.sin α : ℂ) = 1 := by
  exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq α] :
    Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1)

/-- Exact commutation: `G(α)` commutes with `jwAnnihilate k m` for every `m ∉ {j, j + 1}`! -/
theorem givens2_conj_jw_other {k : ℕ} (j : ℕ) (hj : j + 1 < k) (α : ℝ)
    (m : Fin k) (hm1 : m.val ≠ j) (hm2 : m.val ≠ j + 1) :
    let a : Fin k := ⟨j, by omega⟩
    let b : Fin k := ⟨j + 1, hj⟩
    let G := ((QRegister.pair a b (by intro h; have : j = j + 1 := congrArg Fin.val h; omega)).embedUnitary
      (givens2Unitary α)).1
    G * jwAnnihilate k m * Gᴴ = jwAnnihilate k m := by
  intro a b G
  have hab : a ≠ b := by intro h; have : j = j + 1 := congrArg Fin.val h; omega
  have hma : m ≠ a := by intro h; exact hm1 (congrArg Fin.val h)
  have hmb : m ≠ b := by intro h; exact hm2 (congrArg Fin.val h)
  have hGh : Gᴴ = ((QRegister.pair a b hab).embedUnitary (givens2Unitary (-α))).1 :=
    embedded_givens2_conjTranspose a b hab α
  have hpar : ∀ (β : BitAssignment k) (x y : ZMod 2), x.val + y.val = (β a).val + (β b).val →
      ((-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < m),
        (Function.update (Function.update β a x) b y q).val) =
      (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < m), (β q).val := by
    intro β x y hxy
    by_cases hlt : m.val < j
    · refine congrArg (fun s ↦ (-1 : ℂ) ^ s) (Finset.sum_congr rfl fun q hq ↦ ?_)
      have hqm : q.val < m.val := (Finset.mem_filter.mp hq).2
      rw [Function.update_of_ne (by intro h; have : q.val = j + 1 := congrArg Fin.val h; omega),
        Function.update_of_ne (by intro h; have : q.val = j := congrArg Fin.val h; omega)]
    · have hgt : j + 1 < m.val := by omega
      have ham : a ∈ Finset.univ.filter (· < m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a.val < m.val from by dsimp [a]; omega⟩
      have hbm : b ∈ Finset.univ.filter (· < m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show b.val < m.val from by dsimp [b]; omega⟩
      let S := ((Finset.univ.filter (· < m)).erase b).erase a
      have hdecomp : ∀ (γ : BitAssignment k),
          ∑ q ∈ Finset.univ.filter (· < m), (γ q).val =
            (γ b).val + ((γ a).val + ∑ q ∈ S, (γ q).val) := fun γ ↦ by
        rw [← Finset.add_sum_erase _ _ hbm,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, ham⟩)]
      have hS_eq : ∑ q ∈ S, (Function.update (Function.update β a x) b y q).val =
          ∑ q ∈ S, (β q).val :=
        Finset.sum_congr rfl fun q hq ↦ by
          have hqa : q ≠ a := (Finset.mem_erase.mp hq).1
          have hqb : q ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          rw [Function.update_of_ne hqb, Function.update_of_ne hqa]
      refine congrArg (fun s ↦ (-1 : ℂ) ^ s) ?_
      rw [hdecomp, hdecomp, Function.update_self, Function.update_of_ne hab,
        Function.update_self, hS_eq]
      omega
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket m β]
  have hcomm_upd : ∀ (x y : ZMod 2),
      Function.update (Function.update (Function.update β a x) b y) m 0 =
      Function.update (Function.update (Function.update β m 0) a x) b y := fun x y ↦ by
    funext q; by_cases hqm : q = m
    · subst hqm; simp [hma, hmb]
    · by_cases hqb : q = b
      · subst hqb; simp [hqm]
      · by_cases hqa : q = a
        · subst hqa; simp [hqm, hqb]
        · simp [hqm, hqb, hqa]
  rw [hGh, ket_givens2Unitary a b hab (-α) β]
  rcases bit_cases (β m) with hm | hm
  · simp only [hm, ↓reduceIte]
    rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
    · simp only [ha, hb, ↓reduceIte, jwAnnihilate_mulVec_ket, hm, Matrix.mulVec_zero]
    · simp only [ha, hb, one_ne_zero, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
        jwAnnihilate_mulVec_ket, Function.update_of_ne hma, Function.update_of_ne hmb, hm,
        Matrix.mulVec_zero, smul_zero, add_zero]
    · simp only [ha, hb, one_ne_zero, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
        jwAnnihilate_mulVec_ket, Function.update_of_ne hma, Function.update_of_ne hmb, hm,
        Matrix.mulVec_zero, smul_zero, add_zero]
    · simp only [ha, hb, one_ne_zero, ↓reduceIte, jwAnnihilate_mulVec_ket, hm, Matrix.mulVec_zero]
  · simp only [hm, one_ne_zero, ↓reduceIte]
    set sgn : ℂ := (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < m), (β q).val
    have hcs := cos_sq_add_sin_sq_complex α
    rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
    · simp only [ha, hb, ↓reduceIte, jwAnnihilate_mulVec_ket, Matrix.mulVec_smul, hm, one_ne_zero]
      dsimp only [G]
      rw [ket_givens2Unitary a b hab α (Function.update β m 0)]
      simp only [Function.update_of_ne hma.symm, Function.update_of_ne hmb.symm, ha, hb, ↓reduceIte]
      rfl
    · simp only [ha, hb, hm, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.cos_neg, neg_neg,
        Complex.ofReal_neg, Matrix.mulVec_add, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
        Function.update_of_ne hma, Function.update_of_ne hmb, hcomm_upd,
        hpar β 1 0 (by simp [ha, hb])]
      dsimp only [G]
      rw [ket_givens2Unitary a b hab α (Function.update (Function.update (Function.update β m 0) a 1) b 0),
        ket_givens2Unitary a b hab α (Function.update β m 0)]
      have hback : Function.update (Function.update (Function.update (Function.update
          (Function.update β m 0) a 1) b 0) a 0) b 1 =
          Function.update β m 0 := by
        funext q; by_cases hqb : q = b
        · subst hqb; simp [hmb.symm, hb]
        · by_cases hqa : q = a
          · subst hqa; simp [hma.symm, hqb, ha]
          · simp [hqb, hqa]
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
        Function.update_of_ne hma.symm, Function.update_of_ne hmb.symm, ha, hb,
        one_ne_zero, ↓reduceIte, hback, smul_add, smul_smul]
      set v1 := ket (Function.update (Function.update (Function.update β m 0) a 1) b 0)
      set v0 := ket (Function.update β m 0)
      have hcomb :
          ((Real.sin α : ℂ) * (sgn * (Real.cos α : ℂ))) • v1 +
            ((Real.sin α : ℂ) * (sgn * (Real.sin α : ℂ))) • v0 +
            ((Real.cos α : ℂ) * (sgn * -(Real.sin α : ℂ))) • v1 +
            ((Real.cos α : ℂ) * (sgn * (Real.cos α : ℂ))) • v0 =
          (sgn * ((Real.cos α : ℂ) * (Real.cos α : ℂ) +
            (Real.sin α : ℂ) * (Real.sin α : ℂ))) • v0 := by module
      simp only [add_assoc]
      have hreorder :
          ((Real.sin α : ℂ) * (sgn * (Real.cos α : ℂ))) • v1 +
            (((Real.sin α : ℂ) * (sgn * (Real.sin α : ℂ))) • v0 +
              (((Real.cos α : ℂ) * (sgn * -(Real.sin α : ℂ))) • v1 +
                ((Real.cos α : ℂ) * (sgn * (Real.cos α : ℂ))) • v0)) =
          ((Real.sin α : ℂ) * (sgn * (Real.cos α : ℂ))) • v1 +
            ((Real.sin α : ℂ) * (sgn * (Real.sin α : ℂ))) • v0 +
            ((Real.cos α : ℂ) * (sgn * -(Real.sin α : ℂ))) • v1 +
            ((Real.cos α : ℂ) * (sgn * (Real.cos α : ℂ))) • v0 := by abel
      exact hreorder.trans (by rw [hcomb, hcs, mul_one])
    · simp only [ha, hb, hm, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.cos_neg,
        Complex.ofReal_neg, Matrix.mulVec_add, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
        Function.update_of_ne hma, Function.update_of_ne hmb, hcomm_upd,
        hpar β 0 1 (by simp [ha, hb])]
      change ((Real.cos α : ℂ) • (sgn • (((QRegister.pair a b hab).embedUnitary (givens2Unitary α)).1 *ᵥ
            ket (Function.update β m 0))) +
          (-(Real.sin α : ℂ)) • (sgn • (((QRegister.pair a b hab).embedUnitary (givens2Unitary α)).1 *ᵥ
            ket (Function.update (Function.update (Function.update β m 0) a 0) b 1)))) = _
      rw [ket_givens2Unitary a b hab α (Function.update (Function.update (Function.update β m 0) a 0) b 1),
        ket_givens2Unitary a b hab α (Function.update β m 0)]
      have hback : Function.update (Function.update (Function.update (Function.update
          (Function.update β m 0) a 0) b 1) a 1) b 0 =
          Function.update β m 0 := by
        funext q; by_cases hqb : q = b
        · subst hqb; simp [hmb.symm, hb]
        · by_cases hqa : q = a
          · subst hqa; simp [hma.symm, hqb, ha]
          · simp [hqb, hqa]
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
        Function.update_of_ne hma.symm, Function.update_of_ne hmb.symm, ha, hb,
        one_ne_zero, ↓reduceIte, hback, smul_add, smul_smul]
      set v1 := ket (Function.update (Function.update (Function.update β m 0) a 0) b 1)
      set v0 := ket (Function.update β m 0)
      have hcomb :
          ((Real.cos α : ℂ) * (sgn * (Real.cos α : ℂ))) • v0 +
            ((Real.cos α : ℂ) * (sgn * (Real.sin α : ℂ))) • v1 +
            (-(Real.sin α : ℂ) * (sgn * -(Real.sin α : ℂ))) • v0 +
            (-(Real.sin α : ℂ) * (sgn * (Real.cos α : ℂ))) • v1 =
          (sgn * ((Real.cos α : ℂ) * (Real.cos α : ℂ) +
            (Real.sin α : ℂ) * (Real.sin α : ℂ))) • v0 := by module
      simp only [add_assoc]
      have hreorder :
          ((Real.cos α : ℂ) * (sgn * (Real.cos α : ℂ))) • v0 +
            (((Real.cos α : ℂ) * (sgn * (Real.sin α : ℂ))) • v1 +
              ((-(Real.sin α : ℂ) * (sgn * -(Real.sin α : ℂ))) • v0 +
                (-(Real.sin α : ℂ) * (sgn * (Real.cos α : ℂ))) • v1)) =
          ((Real.cos α : ℂ) * (sgn * (Real.cos α : ℂ))) • v0 +
            ((Real.cos α : ℂ) * (sgn * (Real.sin α : ℂ))) • v1 +
            (-(Real.sin α : ℂ) * (sgn * -(Real.sin α : ℂ))) • v0 +
            (-(Real.sin α : ℂ) * (sgn * (Real.cos α : ℂ))) • v1 := by abel
      exact hreorder.trans (by rw [hcomb, hcs, mul_one])
    · simp only [ha, hb, hm, one_ne_zero, ↓reduceIte, jwAnnihilate_mulVec_ket, Matrix.mulVec_smul]
      change sgn • (((QRegister.pair a b hab).embedUnitary (givens2Unitary α)).1 *ᵥ
          ket (Function.update β m 0)) = _
      rw [ket_givens2Unitary a b hab α (Function.update β m 0)]
      simp [Function.update_of_ne hma.symm, Function.update_of_ne hmb.symm, ha, hb]

/-- Exact operator-level Jordan–Wigner conjugation on the right wire `j + 1`:
`G(α) · a_{j+1} · G(α)ᴴ = -sin(α) • a_j + cos(α) • a_{j+1}`! -/
theorem givens2_conj_jw_right {k : ℕ} (j : ℕ) (hj : j + 1 < k) (α : ℝ) :
    let a : Fin k := ⟨j, by omega⟩
    let b : Fin k := ⟨j + 1, hj⟩
    let G := ((QRegister.pair a b (by intro h; have : j = j + 1 := congrArg Fin.val h; omega)).embedUnitary
      (givens2Unitary α)).1
    G * jwAnnihilate k b * Gᴴ =
      (-(Real.sin α : ℂ)) • jwAnnihilate k a + (Real.cos α : ℂ) • jwAnnihilate k b := by
  intro a b G
  have hab : a ≠ b := by intro h; have : j = j + 1 := congrArg Fin.val h; omega
  have hGh : Gᴴ = ((QRegister.pair a b hab).embedUnitary (givens2Unitary (-α))).1 :=
    embedded_givens2_conjTranspose a b hab α
  have hfilt_b : Finset.univ.filter (· < b) = insert a (Finset.univ.filter (· < a)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, a, b]; omega
  have ha_notin : a ∉ Finset.univ.filter (· < a) := by simp
  have hsum_b : ∀ (γ : BitAssignment k),
      ∑ q ∈ Finset.univ.filter (· < b), (γ q).val =
        (γ a).val + ∑ q ∈ Finset.univ.filter (· < a), (γ q).val := fun γ ↦ by
    rw [hfilt_b, Finset.sum_insert ha_notin]
  have hpar_eq : ∀ (β : BitAssignment k) (x y : ZMod 2),
      ∑ q ∈ Finset.univ.filter (· < a), (Function.update (Function.update β a x) b y q).val =
      ∑ q ∈ Finset.univ.filter (· < a), (β q).val := fun β x y ↦
    Finset.sum_congr rfl fun q hq ↦ by
      have hlt : q.val < j := (Finset.mem_filter.mp hq).2
      rw [Function.update_of_ne (by intro h; have : q.val = j + 1 := congrArg Fin.val h; omega),
        Function.update_of_ne (by intro h; have : q.val = j := congrArg Fin.val h; omega)]
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGh,
    ket_givens2Unitary a b hab (-α) β, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    jwAnnihilate_mulVec_ket a β, jwAnnihilate_mulVec_ket b β]
  rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
  · simp only [ha, hb, ↓reduceIte, smul_zero, add_zero]
    rw [jwAnnihilate_mulVec_ket b β, if_pos hb, Matrix.mulVec_zero]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.cos_neg, neg_neg,
      Complex.ofReal_neg, Matrix.mulVec_add, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      smul_zero, add_zero, zero_add, hpar_eq, hsum_b, ZMod.val_zero, pow_zero, one_mul]
    dsimp only [G]
    rw [ket_givens2Unitary a b hab α (Function.update β b 0)]
    simp only [Function.update_of_ne hab, Function.update_self, ha, ↓reduceIte,
      smul_add, smul_smul, add_comm]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, Real.sin_neg, Real.cos_neg,
      Complex.ofReal_neg, Matrix.mulVec_add, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      smul_zero, add_zero, zero_add, hpar_eq, hsum_b, ZMod.val_zero, pow_zero, one_mul]
    have h00 : Function.update (Function.update (Function.update β a 0) b 1) b 0 =
        Function.update β a 0 := by
      funext q; by_cases hqb : q = b
      · rw [hqb]; simp [hb, hab.symm]
      · simp [hqb]
    rw [h00]; dsimp only [G]
    rw [ket_givens2Unitary a b hab α (Function.update β a 0)]
    simp only [Function.update_self, Function.update_of_ne hab.symm, hb, ↓reduceIte,
      smul_add, smul_smul]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, jwAnnihilate_mulVec_ket,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      hsum_b, ZMod.val_one, pow_add, pow_one, Matrix.mulVec_smul]
    dsimp only [G]
    rw [ket_givens2Unitary a b hab α (Function.update β b 0)]
    simp only [Function.update_of_ne hab, Function.update_self, ha, one_ne_zero, ↓reduceIte]
    have hflip : Function.update (Function.update (Function.update β b 0) a 0) b 1 =
        Function.update β a 0 := by
      funext q; by_cases hqb : q = b
      · rw [hqb]; simp [hb, hab.symm, hqb]
      · by_cases hqa : q = a
        · rw [hqa, Function.update_of_ne hab, Function.update_self, Function.update_self]
        · simp [hqb, hqa]
    rw [hflip, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
    refine congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

/-! ## Section 2: `fSWAP` Jordan–Wigner Conjugation -/

theorem fSWAP_conj_jw_left {k : ℕ} (j : ℕ) (hj : j + 1 < k) :
    let a : Fin k := ⟨j, by omega⟩
    let b : Fin k := ⟨j + 1, hj⟩
    let S := (fSWAP a b (by intro h; have : j = j + 1 := congrArg Fin.val h; omega)).eval.1
    S * jwAnnihilate k a * Sᴴ = jwAnnihilate k b := by
  intro a b S
  have hab : a ≠ b := by intro h; have : j = j + 1 := congrArg Fin.val h; omega
  have hS_herm : Sᴴ = S := by
    apply matrix_ext_ket; intro β
    have hmul : S *ᵥ (S *ᵥ ket β) = ket β := by
      dsimp only [S]; rw [ket_fSWAP, Matrix.mulVec_smul, ket_fSWAP]
      have hback : Function.update (Function.update (Function.update (Function.update β a (β b)) b (β a))
          a (Function.update (Function.update β a (β b)) b (β a) b))
          b (Function.update (Function.update β a (β b)) b (β a) a) = β := by
        funext q; by_cases hqb : q = b
        · rw [hqb]; simp [hab, hab.symm]
        · by_cases hqa : q = a
          · rw [hqa]; simp [hqb, hab, hab.symm]
          · simp [hqb, hqa]
      rw [hback, Function.update_self, Function.update_of_ne hab, Function.update_self,
        mul_comm (β b) (β a), smul_smul]
      rcases bit_cases (β a * β b) with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]
    have hu : Sᴴ * S = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (fSWAP a b hab).eval.2.1
    have h1 := congrArg (Sᴴ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] at h1
    exact h1.symm
  have hfilt_b : Finset.univ.filter (· < b) = insert a (Finset.univ.filter (· < a)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, a, b]; omega
  have hsum_b : ∀ (γ : BitAssignment k),
      ∑ q ∈ Finset.univ.filter (· < b), (γ q).val =
        (γ a).val + ∑ q ∈ Finset.univ.filter (· < a), (γ q).val := fun γ ↦ by
    rw [hfilt_b, Finset.sum_insert (by simp)]
  have hpar_eq : ∀ (β : BitAssignment k) (x y : ZMod 2),
      ∑ q ∈ Finset.univ.filter (· < a), (Function.update (Function.update β a x) b y q).val =
      ∑ q ∈ Finset.univ.filter (· < a), (β q).val := fun β x y ↦
    Finset.sum_congr rfl fun q hq ↦ by
      have hlt : q.val < j := (Finset.mem_filter.mp hq).2
      rw [Function.update_of_ne (by intro h; have : q.val = j + 1 := congrArg Fin.val h; omega),
        Function.update_of_ne (by intro h; have : q.val = j := congrArg Fin.val h; omega)]
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS_herm]
  dsimp only [S]
  rw [ket_fSWAP, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket a, jwAnnihilate_mulVec_ket b]
  rw [Function.update_of_ne hab, Function.update_self]
  rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
  · simp [ha, hb]
  · simp only [ha, hb, zero_mul, ZMod.val_zero, pow_zero, one_smul, one_ne_zero, ↓reduceIte,
      Matrix.mulVec_smul, ket_fSWAP, hpar_eq, hsum_b, Function.update_self,
      Function.update_of_ne hab, Function.update_of_ne hab.symm, mul_zero, smul_smul, one_mul]
    rw [zero_add]
    congr 2; funext q; by_cases hqb : q = b
    · subst hqb; simp [hb]
    · by_cases hqa : q = a
      · subst hqa; simp [hqb, ha]
      · simp [hqb, hqa]
  · simp [ha, hb]
  · simp only [ha, hb, mul_one, ZMod.val_one, pow_one, one_ne_zero, ↓reduceIte,
      Matrix.mulVec_smul, ket_fSWAP, hpar_eq, hsum_b, Function.update_self,
      Function.update_of_ne hab, Function.update_of_ne hab.symm, zero_mul, ZMod.val_zero,
      pow_zero, smul_smul, pow_add]
    have hst : Function.update (Function.update (Function.update (Function.update (Function.update β a 1) b 1) a 0) a 1) b 0 =
        Function.update β b 0 := by
      funext q; by_cases hqb : q = b
      · subst hqb; simp
      · by_cases hqa : q = a
        · subst hqa; simp [hqb, ha]
        · simp [hqb, hqa]
    rw [hst]

theorem fSWAP_conj_jw_right {k : ℕ} (j : ℕ) (hj : j + 1 < k) :
    let a : Fin k := ⟨j, by omega⟩
    let b : Fin k := ⟨j + 1, hj⟩
    let S := (fSWAP a b (by intro h; have : j = j + 1 := congrArg Fin.val h; omega)).eval.1
    S * jwAnnihilate k b * Sᴴ = jwAnnihilate k a := by
  intro a b S
  have hab : a ≠ b := by intro h; have : j = j + 1 := congrArg Fin.val h; omega
  have hS_inv : S * S = 1 := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    dsimp only [S]; rw [ket_fSWAP, Matrix.mulVec_smul, ket_fSWAP]
    have hback : Function.update (Function.update (Function.update (Function.update β a (β b)) b (β a))
        a (Function.update (Function.update β a (β b)) b (β a) b))
        b (Function.update (Function.update β a (β b)) b (β a) a) = β := by
      funext q; by_cases hqb : q = b
      · subst hqb; simp [hab]
      · by_cases hqa : q = a
        · subst hqa; simp [hqb]
        · simp [hqb, hqa]
    rw [hback, Function.update_self, Function.update_of_ne hab, Function.update_self,
      mul_comm (β b) (β a), smul_smul]
    rcases bit_cases (β a * β b) with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]
  have hS_herm : Sᴴ = S := by
    have hu : Sᴴ * S = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (fSWAP a b hab).eval.2.1
    calc Sᴴ = Sᴴ * 1 := (Matrix.mul_one _).symm
      _ = Sᴴ * (S * S) := by rw [hS_inv]
      _ = (Sᴴ * S) * S := by rw [Matrix.mul_assoc]
      _ = S := by rw [hu, Matrix.one_mul]
  have hl := fSWAP_conj_jw_left j hj
  change S * jwAnnihilate k a * Sᴴ = jwAnnihilate k b at hl
  rw [← hl, hS_herm]
  calc S * (S * jwAnnihilate k a * S) * S
      = (S * S) * jwAnnihilate k a * (S * S) := by simp only [Matrix.mul_assoc]
    _ = jwAnnihilate k a := by rw [hS_inv, Matrix.one_mul, Matrix.mul_one]

theorem fSWAP_conj_jw_other {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (m : Fin k) (hm1 : m.val ≠ j) (hm2 : m.val ≠ j + 1) :
    let a : Fin k := ⟨j, by omega⟩
    let b : Fin k := ⟨j + 1, hj⟩
    let S := (fSWAP a b (by intro h; have : j = j + 1 := congrArg Fin.val h; omega)).eval.1
    S * jwAnnihilate k m * Sᴴ = jwAnnihilate k m := by
  intro a b S
  have hab : a ≠ b := by intro h; have : j = j + 1 := congrArg Fin.val h; omega
  have hma : m ≠ a := by intro h; exact hm1 (congrArg Fin.val h)
  have hmb : m ≠ b := by intro h; exact hm2 (congrArg Fin.val h)
  have hS_inv : S * S = 1 := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    dsimp only [S]; rw [ket_fSWAP, Matrix.mulVec_smul, ket_fSWAP]
    have hback : Function.update (Function.update (Function.update (Function.update β a (β b)) b (β a))
        a (Function.update (Function.update β a (β b)) b (β a) b))
        b (Function.update (Function.update β a (β b)) b (β a) a) = β := by
      funext q; by_cases hqb : q = b
      · subst hqb; simp [hab]
      · by_cases hqa : q = a
        · subst hqa; simp [hqb]
        · simp [hqb, hqa]
    rw [hback, Function.update_self, Function.update_of_ne hab, Function.update_self,
      mul_comm (β b) (β a), smul_smul]
    rcases bit_cases (β a * β b) with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]
  have hS_herm : Sᴴ = S := by
    have hu : Sᴴ * S = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (fSWAP a b hab).eval.2.1
    calc Sᴴ = Sᴴ * 1 := (Matrix.mul_one _).symm
      _ = Sᴴ * (S * S) := by rw [hS_inv]
      _ = (Sᴴ * S) * S := by rw [Matrix.mul_assoc]
      _ = S := by rw [hu, Matrix.one_mul]
  have hpar : ∀ (β : BitAssignment k),
      ((-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < m),
        (Function.update (Function.update β a (β b)) b (β a) q).val) =
      (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < m), (β q).val := fun β ↦ by
    by_cases hlt : m.val < j
    · refine congrArg (fun s ↦ (-1 : ℂ) ^ s) (Finset.sum_congr rfl fun q hq ↦ ?_)
      have hqm : q.val < m.val := (Finset.mem_filter.mp hq).2
      rw [Function.update_of_ne (by intro h; have : q.val = j + 1 := congrArg Fin.val h; omega),
        Function.update_of_ne (by intro h; have : q.val = j := congrArg Fin.val h; omega)]
    · have hgt : j + 1 < m.val := by omega
      have ham : a ∈ Finset.univ.filter (· < m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a.val < m.val from by dsimp [a]; omega⟩
      have hbm : b ∈ Finset.univ.filter (· < m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show b.val < m.val from by dsimp [b]; omega⟩
      let R := ((Finset.univ.filter (· < m)).erase b).erase a
      have hdecomp : ∀ (γ : BitAssignment k),
          ∑ q ∈ Finset.univ.filter (· < m), (γ q).val =
            (γ b).val + ((γ a).val + ∑ q ∈ R, (γ q).val) := fun γ ↦ by
        rw [← Finset.add_sum_erase _ _ hbm,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, ham⟩)]
      have hR_eq : ∑ q ∈ R, (Function.update (Function.update β a (β b)) b (β a) q).val =
          ∑ q ∈ R, (β q).val :=
        Finset.sum_congr rfl fun q hq ↦ by
          have hqa : q ≠ a := (Finset.mem_erase.mp hq).1
          have hqb : q ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          rw [Function.update_of_ne hqb, Function.update_of_ne hqa]
      refine congrArg (fun s ↦ (-1 : ℂ) ^ s) ?_
      rw [hdecomp, hdecomp, Function.update_self, Function.update_of_ne hab,
        Function.update_self, hR_eq]; omega
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS_herm]
  dsimp only [S]
  rw [ket_fSWAP, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket m, jwAnnihilate_mulVec_ket m,
    Function.update_of_ne hmb, Function.update_of_ne hma]
  rcases bit_cases (β m) with hm | hm
  · simp [hm]
  · simp only [hm, one_ne_zero, ↓reduceIte, Matrix.mulVec_smul, ket_fSWAP,
      Function.update_of_ne hmb.symm, Function.update_of_ne hma.symm,
      Function.update_of_ne hma, Function.update_of_ne hmb, hpar, smul_smul]
    have hback : Function.update (Function.update (Function.update (Function.update
        (Function.update β a (β b)) b (β a)) m 0) a (β a)) b (β b) =
        Function.update β m 0 := by
      funext q; by_cases hqb : q = b
      · rw [hqb]; simp [hmb.symm, hab.symm]
      · by_cases hqa : q = a
        · rw [hqa, Function.update_of_ne hab, Function.update_self,
            Function.update_of_ne hma.symm]
        · rw [Function.update_of_ne hqb, Function.update_of_ne hqa]
          by_cases hqm : q = m
          · rw [hqm, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hqm, Function.update_of_ne hqm,
              Function.update_of_ne hqb, Function.update_of_ne hqa]
    simp only [Function.update_of_ne hab, Function.update_self, hback]
    rw [mul_comm (β b) (β a)]
    rcases bit_cases (β a * β b) with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]

/-! ## Section 3: Complete Givens Sweep `V = G_{m-1} · ... · G_0` → `givensLeaf`! -/

/-- Exact recursive Givens sweep unitary `G_{m-1}(α_{m-1}) · ... · G_0(α_0)` on wires `0..m`
inside a `k`-qubit register (`m < k`). -/
noncomputable def givensSweepUnitary {k : ℕ} (α : ℕ → ℝ) : (m : ℕ) → m < k → Unitary (2 ^ k)
  | 0, _ => 1
  | m + 1, hm =>
    let a : Fin k := ⟨m, by omega⟩
    let b : Fin k := ⟨m + 1, hm⟩
    let G := (QRegister.pair a b (by intro h; have : m = m + 1 := congrArg Fin.val h; omega)).embedUnitary
      (givens2Unitary (α m))
    G * givensSweepUnitary α m (by omega)

/-- Exact Jordan–Wigner conjugation of `a_0` by `givensSweepUnitary α m`:
produces the exact `givensLeaf` expansion on wires `0..m`! -/
theorem givensSweep_conj_jw0 {k : ℕ} (α : ℕ → ℝ) :
    ∀ (m : ℕ) (hm : m < k),
      (givensSweepUnitary α m hm).1 * jwAnnihilate k ⟨0, by omega⟩ *
        (givensSweepUnitary α m hm).1ᴴ =
      ∑ p : Fin (m + 1),
        (((∏ q ∈ Finset.range p.val, Real.sin (α q)) *
          (if p.val = m then 1 else Real.cos (α p.val)) : ℝ) : ℂ) •
          jwAnnihilate k ⟨p.val, by omega⟩
  | 0, hm => by
    simp [givensSweepUnitary]
  | m + 1, hm => by
    unfold givensSweepUnitary
    set a : Fin k := ⟨m, by omega⟩
    set b : Fin k := ⟨m + 1, hm⟩
    set hab : a ≠ b := by intro h; have : m = m + 1 := congrArg Fin.val h; omega
    set G := ((QRegister.pair a b hab).embedUnitary (givens2Unitary (α m))).1
    have hmk : m < k := Nat.lt_of_succ_lt hm
    set V := (givensSweepUnitary α m hmk).1
    have hmul : (G * V) * jwAnnihilate k ⟨0, by omega⟩ * (G * V)ᴴ =
        G * (V * jwAnnihilate k ⟨0, by omega⟩ * Vᴴ) * Gᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    change (G * V) * jwAnnihilate k ⟨0, by omega⟩ * (G * V)ᴴ = _
    rw [hmul, givensSweep_conj_jw0 α m (by omega)]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlt_terms : ∀ p : Fin m,
        G * jwAnnihilate k ⟨p.val, by omega⟩ * Gᴴ = jwAnnihilate k ⟨p.val, by omega⟩ := fun p ↦
      givens2_conj_jw_other m hm (α m) ⟨p.val, by omega⟩
        (show p.val ≠ m by have := p.is_lt; omega)
        (show p.val ≠ m + 1 by have := p.is_lt; omega)
    have hleft_term : G * jwAnnihilate k ⟨m, by omega⟩ * Gᴴ =
        (Real.cos (α m) : ℂ) • jwAnnihilate k ⟨m, by omega⟩ +
        (Real.sin (α m) : ℂ) • jwAnnihilate k ⟨m + 1, hm⟩ :=
      givens2_conj_jw_left m hm (α m)
    have hsum_eq : ∑ p : Fin m,
        (((∏ q ∈ Finset.range p.val, Real.sin (α q)) *
          (if p.val = m then 1 else Real.cos (α p.val)) : ℝ) : ℂ) •
          (G * jwAnnihilate k ⟨p.val, by omega⟩ * Gᴴ) =
        ∑ p : Fin m,
        (((∏ q ∈ Finset.range p.val, Real.sin (α q)) *
          (if p.val = m + 1 then 1 else Real.cos (α p.val)) : ℝ) : ℂ) •
          jwAnnihilate k ⟨p.val, by omega⟩ :=
      Finset.sum_congr rfl fun p _ ↦ by
        have hp_lt : p.val < m := p.is_lt
        have h1 : p.val ≠ m := by omega
        have h2 : p.val ≠ m + 1 := by omega
        simp [hlt_terms p, h1, h2]
    change (∑ p : Fin m, _ • (G * jwAnnihilate k ⟨p.val, _⟩ * Gᴴ)) +
        _ • (G * jwAnnihilate k ⟨m, _⟩ * Gᴴ) = _
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hsum_eq, hleft_term]
    simp only [↓reduceIte, mul_one,
      show m ≠ m + 1 by omega, Finset.prod_range_succ,
      Complex.ofReal_mul, smul_add, smul_smul, add_assoc]

/-- Exact match to `THCFactorization.givensLeaf`:
for `α q = 2 * (2 * π * k q / 2 ^ b)`, `givensSweepUnitary α (N - 1)` conjugates `a_0`
to `∑ p, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) ⟨p.val, _⟩`! -/
theorem givensSweep_conj_jw0_leaf {N : ℕ} [NeZero N] (b : ℕ) (k : Fin N → ℤ) :
    let α : ℕ → ℝ := fun q ↦ if h : q < N then 2 * (2 * π * k ⟨q, h⟩ / 2 ^ b) else 0
    let V := givensSweepUnitary (k := 2 * N) α (N - 1) (by have := NeZero.pos N; omega)
    V.1 * jwAnnihilate (2 * N) ⟨0, by have := NeZero.pos N; omega⟩ * V.1ᴴ =
      ∑ p : Fin N, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) ⟨p.val, by omega⟩ := by
  intro α V
  have hNpos : 0 < N := NeZero.pos N
  have hstep := givensSweep_conj_jw0 (k := 2 * N) α (N - 1) (by omega)
  change V.1 * jwAnnihilate (2 * N) ⟨0, _⟩ * V.1ᴴ = _ at hstep
  rw [hstep]
  have hN_eq : N - 1 + 1 = N := by omega
  refine Finset.sum_bij (fun (p : Fin (N - 1 + 1)) _ ↦ ⟨p.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ Fin.ext (by exact congrArg (Fin.val : Fin N → ℕ) h))
    (fun p _ ↦ ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    fun p _ ↦ ?_
  have hmap : (Finset.univ.filter (· < (⟨p.val, by omega⟩ : Fin N))).map Fin.valEmbedding =
      Finset.range p.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  have hprod : ∏ q ∈ Finset.range p.val, Real.sin (α q) =
      ∏ q ∈ Finset.univ.filter (· < (⟨p.val, by omega⟩ : Fin N)),
        Real.sin (2 * (2 * π * k q / 2 ^ b)) := by
    rw [← hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp [α, q.is_lt]
  have hcos : (if p.val = N - 1 then 1 else Real.cos (α p.val)) =
      if p.val + 1 = N then 1 else Real.cos (2 * (2 * π * k ⟨p.val, by omega⟩ / 2 ^ b)) := by
    have hiff : p.val = N - 1 ↔ p.val + 1 = N := by omega
    by_cases h : p.val = N - 1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
      simp [α, show p.val < N by omega]
  congr 1
  simp only [givensLeaf, hprod, hcos]

/-- Exact conjugation of `Z_0 = 1 - 2 a_0† a_0` by `givensSweepUnitary` gives the exact
orbital reflection `1 - 2 b_χ† b_χ` on wires `0..N-1`! -/
theorem givensSweep_conj_Z0_leaf {N : ℕ} [NeZero N] (b : ℕ) (k : Fin N → ℤ) :
    let α : ℕ → ℝ := fun q ↦ if h : q < N then 2 * (2 * π * k ⟨q, h⟩ / 2 ^ b) else 0
    let V := givensSweepUnitary (k := 2 * N) α (N - 1) (by have := NeZero.pos N; omega)
    let a0 := jwAnnihilate (2 * N) ⟨0, by have := NeZero.pos N; omega⟩
    let bLeaf := ∑ p : Fin N, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) ⟨p.val, by omega⟩
    V.1 * (1 - (2 : ℂ) • (a0ᴴ * a0)) * V.1ᴴ = 1 - (2 : ℂ) • (bLeafᴴ * bLeaf) := by
  intro α V a0 bLeaf
  have hVV : V.1 * V.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.2.2
  have hV_a0 : V.1 * a0 * V.1ᴴ = bLeaf := givensSweep_conj_jw0_leaf b k
  have hV_a0h : V.1 * a0ᴴ * V.1ᴴ = bLeafᴴ := by
    rw [← hV_a0, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc V.1 * (1 - (2 : ℂ) • (a0ᴴ * a0)) * V.1ᴴ
      = V.1 * V.1ᴴ - (2 : ℂ) • (V.1 * (a0ᴴ * a0) * V.1ᴴ) := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 - (2 : ℂ) • ((V.1 * a0ᴴ * V.1ᴴ) * (V.1 * a0 * V.1ᴴ)) := by
          rw [hVV]
          congr 2
          calc V.1 * (a0ᴴ * a0) * V.1ᴴ
              = V.1 * a0ᴴ * 1 * a0 * V.1ᴴ := by simp only [Matrix.mul_assoc, Matrix.mul_one]
            _ = V.1 * a0ᴴ * (V.1ᴴ * V.1) * a0 * V.1ᴴ := by
                  rw [show V.1ᴴ * V.1 = 1 by simpa [Matrix.star_eq_conjTranspose] using V.2.1]
            _ = (V.1 * a0ᴴ * V.1ᴴ) * (V.1 * a0 * V.1ᴴ) := by simp only [Matrix.mul_assoc]
    _ = 1 - (2 : ℂ) • (bLeafᴴ * bLeaf) := by rw [hV_a0h, hV_a0]

/-! ## Section 4: Spin-Block Swap on Deinterleaved Wires `[α_0..α_{N-1}, β_0..β_{N-1}]` -/

/-- Pure-Clifford block swap swapping wire `p` with wire `N + p` for every `p < N`. -/
def spinSwapCirc (N : ℕ) : (m : ℕ) → m ≤ N → Circuit (2 * N)
  | 0, _ => Circuit.identity
  | m + 1, hm =>
    spinSwapCirc N m (by omega) ;;ᶜ
      swapCirc ⟨m, by omega⟩ ⟨N + m, by omega⟩
        (by intro h; have : m = N + m := congrArg Fin.val h; omega)

theorem count_spinSwapCirc {N a : ℕ} (m : ℕ) (hm : m ≤ N) (g : PrimitiveGate a)
    (hgC : ∀ (u v : Wire (2 * N)) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0) :
    (spinSwapCirc N m hm).count g = 0 := by
  induction m with
  | zero => simp [spinSwapCirc, Circuit.identity]
  | succ m ih =>
    simp [spinSwapCirc, ih (by omega), count_swapCirc _ _ _ g hgC]

theorem ket_spinSwapCirc (N : ℕ) : ∀ (m : ℕ) (hm : m ≤ N) (β : BitAssignment (2 * N)),
    (spinSwapCirc N m hm).eval.1 *ᵥ ket β =
      ket (fun q ↦
        if h1 : q.val < m then β ⟨N + q.val, by omega⟩
        else if h2 : N ≤ q.val ∧ q.val < N + m then β ⟨q.val - N, by omega⟩
        else β q)
  | 0, _, β => by
    change (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) *ᵥ ket β = _
    rw [Matrix.one_mulVec]
    congr 1; funext q; simp [show ¬(q.val < 0) by omega, show ¬(N ≤ q.val ∧ q.val < N) by omega]
  | m + 1, hm, β => by
    unfold spinSwapCirc
    rw [eval_seq_mulVec, ket_spinSwapCirc N m (by omega) β, ket_swapCirc]
    congr 1; funext q
    by_cases hqm : q.val = m
    · have hq : q = ⟨m, by omega⟩ := Fin.ext hqm
      rw [hq]
      have hne : (⟨m, by omega⟩ : Fin (2 * N)) ≠ ⟨N + m, by omega⟩ := by
        intro h; have : m = N + m := congrArg Fin.val h; omega
      simp [hne, show ¬(N ≤ m) by omega, show ¬(m < m) by omega, show m < m + 1 by omega]
    · by_cases hqNm : q.val = N + m
      · have hq : q = ⟨N + m, by omega⟩ := Fin.ext hqNm
        rw [hq]
        have hmN : ¬(N ≤ m) := by omega
        simp [hmN, show ¬(N + m < m) by omega, show N + m < N + (m + 1) by omega,
          show ¬(N + m < m + 1) by omega, show ¬(N + m < N + m) by omega,
          show N ≤ N + m by omega, show N + m - N = m by omega]
      · have hne1 : q ≠ ⟨m, by omega⟩ := by intro h; exact hqm (congrArg Fin.val h)
        have hne2 : q ≠ ⟨N + m, by omega⟩ := by intro h; exact hqNm (congrArg Fin.val h)
        rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
        by_cases h1 : q.val < m
        · simp [h1, show q.val < m + 1 by omega]
        · by_cases h2 : N ≤ q.val ∧ q.val < N + m
          · simp [h1, show ¬(q.val < m + 1) by omega, h2, show q.val < N + (m + 1) by omega]
          · simp [h1, show ¬(q.val < m + 1) by omega, h2,
              show ¬(N ≤ q.val ∧ q.val < N + (m + 1)) by omega]

/-- Exact conjugation: `spinSwapCirc N N le_rfl` maps `a_p† · a_q` to `a_{N+p}† · a_{N+q}`
for ALL `p, q < N`, with ZERO `CZ`s and ZERO errors! -/
theorem spinSwap_conj_jw_pair {N : ℕ} (p q : Fin N) :
    let S := (spinSwapCirc N N le_rfl).eval.1
    S * ((jwAnnihilate (2 * N) ⟨p.val, by omega⟩)ᴴ * jwAnnihilate (2 * N) ⟨q.val, by omega⟩) * Sᴴ =
      (jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩)ᴴ *
        jwAnnihilate (2 * N) ⟨N + q.val, by omega⟩ := by
  intro S
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) p.is_lt
  let f : BitAssignment (2 * N) → BitAssignment (2 * N) := fun β idx ↦
    if h1 : idx.val < N then β ⟨N + idx.val, by omega⟩
    else β ⟨idx.val - N, by have := idx.is_lt; omega⟩
  have hf_invol : ∀ β, f (f β) = β := fun β ↦ by
    funext idx; dsimp only [f]
    have hi := idx.is_lt
    by_cases h1 : idx.val < N
    · simp only [dif_pos h1, dif_neg (by omega : ¬(N + idx.val < N))]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [dif_neg h1, dif_pos (by omega : idx.val - N < N)]
      congr 1; apply Fin.ext; dsimp; omega
  have hS_ket : ∀ β, S *ᵥ ket β = ket (f β) := fun β ↦ by
    dsimp only [S]; rw [ket_spinSwapCirc N N le_rfl β]
    congr 1; funext idx; dsimp only [f]
    have hi := idx.is_lt
    by_cases h1 : idx.val < N
    · simp [h1]
    · have h2 : N ≤ idx.val ∧ idx.val < N + N := ⟨by omega, by omega⟩
      simp [h1, h2]
  have hS_inv : S * S = 1 := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, hS_ket, hS_ket, hf_invol, Matrix.one_mulVec]
  have hS_herm : Sᴴ = S := by
    have hu : Sᴴ * S = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (spinSwapCirc N N le_rfl).eval.2.1
    calc Sᴴ = Sᴴ * 1 := (Matrix.mul_one _).symm
      _ = Sᴴ * (S * S) := by rw [hS_inv]
      _ = (Sᴴ * S) * S := by rw [Matrix.mul_assoc]
      _ = S := by rw [hu, Matrix.one_mul]
  have h_jw_pair : ∀ (a b : Fin (2 * N)) (γ : BitAssignment (2 * N)),
      ((jwAnnihilate (2 * N) a)ᴴ * jwAnnihilate (2 * N) b) *ᵥ ket γ =
        if γ b = 0 then 0
        else if Function.update γ b 0 a = 1 then 0
        else
          ((-1 : ℂ) ^ (∑ r ∈ Finset.univ.filter (· < b), (γ r).val +
            ∑ r ∈ Finset.univ.filter (· < a), (Function.update γ b 0 r).val)) •
            ket (Function.update (Function.update γ b 0) a 1) := by
    intro a b γ
    rw [← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket b γ]
    by_cases hb : γ b = 0
    · simp [hb]
    · rw [if_neg hb, Matrix.mulVec_smul, jwAnnihilate_conjTranspose_mulVec_ket a]
      by_cases ha : Function.update γ b 0 a = 1
      · simp [ha]
      · simp [hb, ha, smul_smul, pow_add]
  have hf_upd : ∀ (γ : BitAssignment (2 * N)) (x : Fin N) (v : ZMod 2),
      f (Function.update γ ⟨x.val, by omega⟩ v) =
        Function.update (f γ) ⟨N + x.val, by omega⟩ v := by
    intro γ x v; funext idx
    have hx := x.is_lt; have hi := idx.is_lt
    by_cases h1 : idx.val < N
    · have hne1 : (⟨N + idx.val, by omega⟩ : Fin (2 * N)) ≠ ⟨x.val, by omega⟩ := by
        intro h; have hv : N + idx.val = x.val := congrArg Fin.val h; omega
      have hne2 : idx ≠ ⟨N + x.val, by omega⟩ := by
        intro h; have hv : idx.val = N + x.val := congrArg Fin.val h; omega
      change (if h : idx.val < N then Function.update γ ⟨x.val, by omega⟩ v ⟨N + idx.val, by omega⟩
        else Function.update γ ⟨x.val, by omega⟩ v ⟨idx.val - N, by omega⟩) =
        Function.update (f γ) ⟨N + x.val, by omega⟩ v idx
      rw [dif_pos h1, Function.update_of_ne hne1, Function.update_of_ne hne2]
      dsimp only [f]; rw [dif_pos h1]
    · by_cases hix : idx.val = N + x.val
      · have hsub : (⟨idx.val - N, by omega⟩ : Fin (2 * N)) = ⟨x.val, by omega⟩ :=
          Fin.ext (by show idx.val - N = x.val; omega)
        have heq2 : idx = ⟨N + x.val, by omega⟩ := Fin.ext hix
        change (if h : idx.val < N then Function.update γ ⟨x.val, by omega⟩ v ⟨N + idx.val, by omega⟩
          else Function.update γ ⟨x.val, by omega⟩ v ⟨idx.val - N, by omega⟩) =
          Function.update (f γ) ⟨N + x.val, by omega⟩ v idx
        rw [dif_neg h1, hsub, Function.update_self]
        symm
        exact (congrArg (Function.update (f γ) ⟨N + x.val, by omega⟩ v) heq2).trans
          (Function.update_self _ _ _)
      · have hne1 : (⟨idx.val - N, by omega⟩ : Fin (2 * N)) ≠ ⟨x.val, by omega⟩ := by
          intro h; have hv : idx.val - N = x.val := congrArg Fin.val h; omega
        have hne2 : idx ≠ ⟨N + x.val, by omega⟩ := by
          intro h; exact hix (congrArg Fin.val h)
        change (if h : idx.val < N then Function.update γ ⟨x.val, by omega⟩ v ⟨N + idx.val, by omega⟩
          else Function.update γ ⟨x.val, by omega⟩ v ⟨idx.val - N, by omega⟩) =
          Function.update (f γ) ⟨N + x.val, by omega⟩ v idx
        rw [dif_neg h1, Function.update_of_ne hne1, Function.update_of_ne hne2]
        dsimp only [f]; rw [dif_neg h1]
  have hsum_shift : ∀ (γ : BitAssignment (2 * N)) (x : Fin N),
      ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨N + x.val, by omega⟩ : Fin (2 * N))), (γ r).val) =
      ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨N, by omega⟩ : Fin (2 * N))), (γ r).val) *
      ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨x.val, by omega⟩ : Fin (2 * N))), (f γ r).val) := by
    intro γ x
    have hx := x.is_lt
    rw [← pow_add]
    refine congrArg (fun s ↦ (-1 : ℂ) ^ s) ?_
    let S1 := Finset.univ.filter (· < (⟨N, by omega⟩ : Fin (2 * N)))
    let S2 := Finset.univ.filter (fun r : Fin (2 * N) ↦ N ≤ r.val ∧ r.val < N + x.val)
    have hsplit : Finset.univ.filter (· < (⟨N + x.val, by omega⟩ : Fin (2 * N))) = S1 ∪ S2 := by
      ext r; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Fin.lt_def]; omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_bij (fun (r : Fin (2 * N)) _ ↦ (⟨r.val - N, by have := r.is_lt; omega⟩ : Fin (2 * N)))
      (fun r hr ↦ by
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr ⊢; omega)
      (fun r₁ h1 r₂ h2 heq ↦ by
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.ext (by have := congrArg (Fin.val : Fin (2 * N) → ℕ) heq; dsimp at this; omega))
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hs
        have hs_lt : s.val < x.val := hs
        refine ⟨⟨N + s.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      fun r hr ↦ by
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        dsimp only [f]
        rw [dif_pos (by omega : r.val - N < N)]
        exact congrArg (fun idx ↦ (γ idx).val) (Fin.ext (show r.val = N + (r.val - N) by omega))
  have hp_lt := p.is_lt; have hq_lt := q.is_lt
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS_herm, hS_ket,
    h_jw_pair ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ (f β),
    h_jw_pair ⟨N + p.val, by omega⟩ ⟨N + q.val, by omega⟩ β]
  have hfb : f β ⟨q.val, by omega⟩ = β ⟨N + q.val, by omega⟩ := by
    dsimp only [f]; rw [dif_pos q.is_lt]
  have hfa : Function.update (f β) ⟨q.val, by omega⟩ 0 ⟨p.val, by omega⟩ =
      Function.update β ⟨N + q.val, by omega⟩ 0 ⟨N + p.val, by omega⟩ := by
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [Function.update_of_ne (by intro h; exact hpq (Fin.ext (congrArg (Fin.val : Fin (2 * N) → ℕ) h))),
        Function.update_of_ne (by intro h; exact hpq (Fin.ext (by have := congrArg (Fin.val : Fin (2 * N) → ℕ) h; dsimp at this; omega)))]
      dsimp only [f]; rw [dif_pos p.is_lt]
  rw [hfb, hfa]
  by_cases hbq : β ⟨N + q.val, by omega⟩ = 0
  · simp [hbq]
  · rw [if_neg hbq, if_neg hbq]
    by_cases hap : Function.update β ⟨N + q.val, by omega⟩ 0 ⟨N + p.val, by omega⟩ = 1
    · simp [hap]
    · rw [if_neg hap, if_neg hap, Matrix.mulVec_smul, hS_ket]
      have hket_eq : f (Function.update (Function.update (f β) ⟨q.val, by omega⟩ 0)
            ⟨p.val, by omega⟩ 1) =
          Function.update (Function.update β ⟨N + q.val, by omega⟩ 0)
            ⟨N + p.val, by omega⟩ 1 := by
        rw [hf_upd, hf_upd, hf_invol]
      rw [hket_eq]
      congr 1
      have hpref_eq :
          ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨N, by omega⟩ : Fin (2 * N))),
            (Function.update β ⟨N + q.val, by omega⟩ 0 r).val) =
          ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨N, by omega⟩ : Fin (2 * N))), (β r).val) := by
        refine congrArg (fun s ↦ (-1 : ℂ) ^ s) (Finset.sum_congr rfl fun r hr ↦ ?_)
        have hlt : r.val < N := (Finset.mem_filter.mp hr).2
        rw [Function.update_of_ne (by intro h; have : r.val = N + q.val := congrArg Fin.val h; omega)]
      have hf_u0 : f (Function.update β ⟨N + q.val, by omega⟩ 0) =
          Function.update (f β) ⟨q.val, by omega⟩ 0 := by
        have h := hf_upd (f β) q 0
        rw [hf_invol] at h
        have h2 := congrArg f h
        rw [hf_invol] at h2
        exact h2.symm
      rw [pow_add, pow_add, hsum_shift β q,
        hsum_shift (Function.update β ⟨N + q.val, by omega⟩ 0) p, hpref_eq, hf_u0]
      set pref : ℂ := (-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨N, by omega⟩ : Fin (2 * N))), (β r).val
      have hpref_sq : pref * pref = 1 := by
        dsimp only [pref]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨q.val, by omega⟩ : Fin (2 * N))), (f β r).val) *
            ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨p.val, by omega⟩ : Fin (2 * N))),
              (Function.update (f β) ⟨q.val, by omega⟩ 0 r).val)
          = (pref * pref) *
            (((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨q.val, by omega⟩ : Fin (2 * N))), (f β r).val) *
              ((-1 : ℂ) ^ ∑ r ∈ Finset.univ.filter (· < (⟨p.val, by omega⟩ : Fin (2 * N))),
                (Function.update (f β) ⟨q.val, by omega⟩ 0 r).val)) := by rw [hpref_sq, one_mul]
        _ = _ := by ring

end QuantumComputation.THC
