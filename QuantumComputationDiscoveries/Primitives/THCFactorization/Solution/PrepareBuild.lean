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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareWire

/-!
# Complete `PREPARE`: AA Superposition, Flat Alias Table, & Upper-Triangular Symmetrization

1. `aaPrepUnitary` + `aaPrepUnitary_apply_zero` + `prepAADyn_cat` (exact 1-step phase-gradient AA).
2. `andCompute` / `andUncompute` clean-ancilla helpers (`4` `T` / `0` `T`, `0` `TOFF`).
3. `flatAliasDyn` + `count_T` / `count_TOFF` + `flatAliasDyn_cleanSim`.
4. `triSymmDyn` + `count_T` / `count_TOFF` + `triSymmDyn_cleanSim`.
5. `thcPrepareDyn` + `count_T` / `count_TOFF` + `thcPrepareDyn_cat`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: `hadAll`, `aaPrepUnitary`, & `aaPrepUnitary_apply_zero` -/

/-- Hadamard layer `H^⊗w` on register `r`. -/
def hadAll {w n : ℕ} (r : QRegister w n) : Circuit n :=
  (List.finRange w).foldr (fun i acc ↦ Circuit.H (r i) ;;ᶜ acc) .identity

theorem count_hadAll {w n a : ℕ} (r : QRegister w n) (g : PrimitiveGate a)
    (hg : ∀ q : Wire n, (Circuit.H q).count g = 0) :
    (hadAll r).count g = 0 := by
  unfold hadAll
  induction List.finRange w with
  | nil => simp
  | cons i is ih => simp [hg, ih]

theorem hadAll_onRegister {w n : ℕ} (r : QRegister w n) :
    (hadAll (QRegister.whole w)).onRegister r = hadAll r := by
  unfold hadAll
  have h : ∀ l : List (Fin w),
      (l.foldr (fun i acc ↦ Circuit.H (QRegister.whole w i) ;;ᶜ acc) .identity).onRegister r =
      l.foldr (fun i acc ↦ Circuit.H (r i) ;;ᶜ acc) .identity := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons, Circuit.onRegister_seq, ih, Circuit.H,
        Circuit.onRegister_relocates_gate]
      congr 2
  exact h (List.finRange w)

theorem hadAll_eval_mulVec_ket_zero (w : ℕ) :
    (hadAll (QRegister.whole w)).eval.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2)) =
      fun x : Fin (2 ^ w) ↦ ((√(2 ^ w : ℝ) : ℂ)⁻¹) := by
  have hH_col : ∀ (l : List (Fin w)), l.Nodup →
      let c := (l.foldr (fun i acc ↦ Circuit.H (QRegister.whole w i) ;;ᶜ acc) .identity).eval.1
      c *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2)) =
        fun x : Fin (2 ^ w) ↦
          if ∀ i : Fin w, i ∉ l → basisBits w x i = 0 then
            ((√(2 : ℝ) : ℂ)⁻¹) ^ l.length
          else 0 := by
    · intro l hnd; induction l using List.reverseRecOn with
    | nil =>
      simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
        List.not_mem_nil, not_false_eq_true, forall_true_left, List.length_nil, pow_zero]
      funext x; simp only [ket, Pi.single_apply]
      by_cases hx : x = (basisBits w).symm (fun _ ↦ 0)
      · subst hx; rw [ite_eq_left rfl, ite_eq_left (fun i ↦ congrFun (Equiv.apply_symm_apply _ _) i)]
      · rw [ite_eq_right hx, ite_eq_right (fun h ↦ hx ((basisBits w).injective (by
          rw [Equiv.apply_symm_apply]; exact funext h)))]
    | append_singleton is i ih =>
      have hnd_is : is.Nodup := (List.nodup_append.mp hnd).1
      have hi_not : i ∉ is := fun hm ↦
        (List.nodup_append.mp hnd).2.2 i hm i List.mem_cons_self rfl
      have hstep := ih hnd_is
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hfold : ∀ (ls : List (Fin w)) (c : Circuit w),
          (ls.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc) c).eval =
          c.eval * (ls.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc) .identity).eval := by
        intro ls c; induction ls with
        | nil => simp
        | cons j js ihj =>
          simp only [List.foldr_cons, Circuit.eval_seq, ihj, mul_assoc]
      change ((is.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc)
          (Circuit.H (QRegister.whole w i) ;;ᶜ .identity)).eval.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) = _
      rw [hfold is _, Circuit.eval_seq, Circuit.eval_identity, one_mul,
        Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      have hH_single : ∀ (v : Fin (2 ^ w) → ℂ) (row : Fin (2 ^ w)),
          ((Circuit.H i).eval.1 *ᵥ v) row =
            ((√(2 : ℝ) : ℂ)⁻¹) *
              (v ((basisBits w).symm (Function.update (basisBits w row) i 0)) +
               (if basisBits w row i = 0 then (1 : ℂ) else -1) *
               v ((basisBits w).symm (Function.update (basisBits w row) i 1))) := fun v row ↦ by
        let γ0 := Function.update (basisBits w row) i 0
        let γ1 := Function.update (basisBits w row) i 1
        have hH_ket : ∀ (β : BitAssignment w),
            (Circuit.H i).eval.1 *ᵥ ket β =
              ((√(2 : ℝ) : ℂ)⁻¹) • (ket (Function.update β i 0) +
                (if β i = 0 then (1 : ℂ) else -1) • ket (Function.update β i 1)) := fun β ↦ by
          rw [Circuit.H, Circuit.eval_gate, QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
          have hloc : localIdx (QRegister.singleton i) β = if β i = 0 then 0 else 1 := by
            apply (basisBits 1).injective; funext q; fin_cases q
            have h1 : basisBits 1 (localIdx (QRegister.singleton i) β) 0 = β i :=
              congrFun (Equiv.apply_symm_apply (basisBits 1) _) 0
            change basisBits 1 (localIdx (QRegister.singleton i) β) 0 = _
            rw [h1]; rcases bit_cases (β i) with h | h
            · simp only [h, ite_true]; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
            · simp only [h, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
              apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
          have hw0 : writeReg β (QRegister.singleton i) (basisBits 1 0) = Function.update β i 0 :=
            funext fun idx ↦ by
              by_cases hm : idx = i
              · rw [hm]; refine (writeReg_apply_reg β (QRegister.singleton i) _ 0).trans ?_
                rw [Function.update_self]; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
              · rw [Function.update_of_ne hm]
                exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨q, hq⟩; fin_cases q; exact hm hq.symm)
          have hw1 : writeReg β (QRegister.singleton i) (basisBits 1 1) = Function.update β i 1 :=
            funext fun idx ↦ by
              by_cases hm : idx = i
              · rw [hm]; refine (writeReg_apply_reg β (QRegister.singleton i) _ 0).trans ?_
                rw [Function.update_self]; apply ZMod.val_injective 2; simp [basisBits_eq_div_mod]; rfl
              · rw [Function.update_of_ne hm]
                exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨q, hq⟩; fin_cases q; exact hm hq.symm)
          change (∑ l : Fin 2, _ • ket (writeReg β (QRegister.singleton i) (basisBits 1 l))) = _
          rw [Fin.sum_univ_two, hw0, hw1, hloc]
          rcases bit_cases (β i) with h | h <;>
            simp [PrimitiveGate.eval, Qubit.H, h, smul_add, smul_smul]
        have hdecomp : v = ∑ c : Fin (2 ^ w), v c • ket (basisBits w c) := by
          funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
          · simp [ket, Pi.single_apply, Equiv.symm_apply_apply]
          · intro c _ hcr; simp [ket, Pi.single_apply, Equiv.symm_apply_apply, Ne.symm hcr]
          · simp
        conv_lhs => rw [hdecomp]
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        have hsum_eq : ∑ c : Fin (2 ^ w), ((Circuit.H i).eval.1 *ᵥ (v c • ket (basisBits w c))) row =
            ((√(2 : ℝ) : ℂ)⁻¹) * (
              (∑ c, if Function.update (basisBits w c) i 0 = basisBits w row then v c else 0) +
              (∑ c, if Function.update (basisBits w c) i 1 = basisBits w row then
                (if basisBits w c i = 0 then (1 : ℂ) else -1) * v c else 0)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.mulVec_smul, hH_ket, Pi.smul_apply, Pi.smul_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          simp only [ket, Pi.single_apply]
          have hkeq : ∀ (g : BitAssignment w),
              (row = (basisBits w).symm g) ↔ g = basisBits w row := fun g ↦
            ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply], fun h ↦ by rw [h, Equiv.symm_apply_apply]⟩
          simp only [hkeq]
          split_ifs <;> ring
        rw [hsum_eq]
        congr 1
        by_cases hri : basisBits w row i = 0
        · rw [if_pos hri, one_mul]
          have hS0 : (∑ c, if Function.update (basisBits w c) i 0 = basisBits w row then v c else 0) =
              v ((basisBits w).symm γ0) + v ((basisBits w).symm γ1) := by
            have hne : (basisBits w).symm γ0 ≠ (basisBits w).symm γ1 := by
              intro h; have := congrFun (congrArg (basisBits w) h) i
              simp [γ0, γ1] at this
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ((basisBits w).symm γ1)),
              Finset.sum_eq_single ((basisBits w).symm γ0)]
            · simp [γ0, γ1, Equiv.apply_symm_apply, hri, Function.update_eq_self]
            · intro c hc hne0
              rw [if_neg]; intro heq
              have hc1 : ∀ j, j ≠ i → basisBits w c j = basisBits w row j := fun j hj ↦ by
                have := congrFun heq j; rwa [Function.update_of_ne hj] at this
              rcases bit_cases (basisBits w c i) with hci | hci
              · apply hne0; apply (basisBits w).injective; rw [Equiv.apply_symm_apply]
                funext j; by_cases hj : j = i
                · rw [hj, hci]; simp [γ0]
                · rw [hc1 j hj]; simp [γ0, hj]
              · exact (Finset.mem_erase.mp hc).1 (by
                  apply (basisBits w).injective; rw [Equiv.apply_symm_apply]
                  funext j; by_cases hj : j = i
                  · rw [hj, hci]; simp [γ1]
                  · rw [hc1 j hj]; simp [γ1, hj])
            · simp [hne]
          have hS1 : (∑ c, if Function.update (basisBits w c) i 1 = basisBits w row then
              (if basisBits w c i = 0 then (1 : ℂ) else -1) * v c else 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _
            rw [if_neg]; intro heq
            have := congrFun heq i; simp [hri] at this
          rw [hS0, hS1, add_zero]
        · have hri1 : basisBits w row i = 1 := (bit_cases (basisBits w row i)).resolve_left hri
          rw [if_neg hri]
          have hS0 : (∑ c, if Function.update (basisBits w c) i 0 = basisBits w row then v c else 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _
            rw [if_neg]; intro heq
            have := congrFun heq i; simp [hri1] at this
          have hS1 : (∑ c, if Function.update (basisBits w c) i 1 = basisBits w row then
              (if basisBits w c i = 0 then (1 : ℂ) else -1) * v c else 0) =
              v ((basisBits w).symm γ0) + (-1) * v ((basisBits w).symm γ1) := by
            have hne : (basisBits w).symm γ0 ≠ (basisBits w).symm γ1 := by
              intro h; have := congrFun (congrArg (basisBits w) h) i
              simp [γ0, γ1] at this
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ((basisBits w).symm γ1)),
              Finset.sum_eq_single ((basisBits w).symm γ0)]
            · simp [γ0, γ1, Equiv.apply_symm_apply, hri1, Function.update_eq_self]
            · intro c hc hne0
              rw [if_neg]; intro heq
              have hc1 : ∀ j, j ≠ i → basisBits w c j = basisBits w row j := fun j hj ↦ by
                have := congrFun heq j; rwa [Function.update_of_ne hj] at this
              rcases bit_cases (basisBits w c i) with hci | hci
              · apply hne0; apply (basisBits w).injective; rw [Equiv.apply_symm_apply]
                funext j; by_cases hj : j = i
                · rw [hj, hci]; simp [γ0]
                · rw [hc1 j hj]; simp [γ0, hj]
              · exact (Finset.mem_erase.mp hc).1 (by
                  apply (basisBits w).injective; rw [Equiv.apply_symm_apply]
                  funext j; by_cases hj : j = i
                  · rw [hj, hci]; simp [γ1]
                  · rw [hc1 j hj]; simp [γ1, hj])
            · simp [hne]
          rw [hS0, zero_add, hS1]
      funext row
      rw [show (Circuit.H (QRegister.whole w i)).eval.1 = (Circuit.H i).eval.1 from rfl, hH_single, hstep]
      dsimp only
      have hcond0 : (∀ j : Fin w, j ∉ is → basisBits w ((basisBits w).symm (Function.update (basisBits w row) i 0)) j = 0) ↔
          (∀ j : Fin w, j ∉ is ++ [i] → basisBits w row j = 0) := by
        rw [Equiv.apply_symm_apply]; constructor
        · intro h j hj
          have hj1 : j ≠ i := fun heq ↦ hj (by rw [heq]; simp)
          have hj2 : j ∉ is := fun hm ↦ hj (by simp [hm])
          simpa [Function.update_of_ne hj1] using h j hj2
        · intro h j hj; by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji]; exact h j (by simp [hji, hj])
      have hcond1 : ¬(∀ j : Fin w, j ∉ is → basisBits w ((basisBits w).symm (Function.update (basisBits w row) i 1)) j = 0) := by
        rw [Equiv.apply_symm_apply]; intro h; have := h i hi_not; simp at this
      rw [ite_eq_right hcond1, mul_zero, add_zero]
      by_cases hc : ∀ j : Fin w, j ∉ is ++ [i] → basisBits w row j = 0
      · rw [ite_eq_left (hcond0.mpr hc), ite_eq_left hc, List.length_append, List.length_singleton, pow_succ']
      · rw [ite_eq_right (mt hcond0.mp hc), ite_eq_right hc, mul_zero]
  have h := hH_col (List.finRange w) (List.nodup_finRange w)
  have hlen : (List.finRange w).length = w := List.length_finRange
  have hall : ∀ (x : Fin (2 ^ w)), ∀ i : Fin w, i ∉ List.finRange w → basisBits w x i = 0 :=
    fun _ i hi ↦ absurd (List.mem_finRange i) hi
  funext x
  have hx := congrFun h x
  change ((hadAll (QRegister.whole w)).eval.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) x = _ at hx
  simp only [implies_true, ite_true, hlen] at hx
  rw [hx, ite_eq_left (hall x)]
  have hpow : ((√(2 : ℝ) : ℂ)⁻¹) ^ w = (√(2 ^ w : ℝ) : ℂ)⁻¹ := by
    rw [inv_pow]
    congr 1
    rw [← Complex.ofReal_pow]
    congr 1
    exact (Real.sqrt_eq_iff_mul_self_eq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) w)
      (pow_nonneg (Real.sqrt_nonneg 2) w)).mpr (by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) |>.symm
  exact hpow

/-- Diagonal phase-oracle unitary multiplying `|i⟩` by `exp(2πi k / 2^bCat)` iff `i.val < d`. -/
noncomputable def aaOracleUnitary (w bCat d k : ℕ) : Unitary (2 ^ w) :=
  let φ : ℂ := Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))
  let diag : Fin (2 ^ w) → ℂ := fun i ↦ if i.val < d then φ else 1
  have hnorm : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [show (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) =
      ((2 * π * (k : ℝ) / (2 ^ bCat : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hm : ∀ i, star (diag i) * diag i = 1 := fun i ↦ by
    dsimp only [diag]; split_ifs
    · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    · simp
  ⟨Matrix.diagonal diag, by
    constructor
    · ext i j; rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simpa [Matrix.diagonal_apply] using hm i
      · simp [Matrix.diagonal_apply, hij]
    · ext i j; rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simpa [Matrix.diagonal_apply, mul_comm] using hm i
      · simp [Matrix.diagonal_apply, hij]⟩

/-- Full 1-step phase-gradient AA state-preparation unitary `D(φ) · O_d(φ) · H^⊗w`. -/
noncomputable def aaPrepUnitary (w bCat d k : ℕ) : Unitary (2 ^ w) :=
  if w = 0 then 1
  else
    let Hw := (hadAll (QRegister.whole w)).eval
    let Xw := (xAll (QRegister.whole w)).eval
    let D := Hw * (Xw * (mcPhaseKickUnitary bCat k w * (Xw * Hw)))
    D * (aaOracleUnitary w bCat d k * Hw)

/-- Exact statevector amplitudes produced by `aaPrepUnitary w bCat d k |0^w⟩`:
- For ALL `i < d`: identical constant amplitude `c_good` with `|c_good|² = aaSuccessProb p θ / d`!
- For ALL `i ≥ d`: exact amplitude `2^{-w/2} * exp(I * θ) * aaFailFactor p θ`! -/
theorem aaPrepUnitary_apply_zero (w bCat d k : ℕ) (hw : 0 < w) (hd : 0 < d) (hd_le : d ≤ 2 ^ w) :
    let p : ℝ := (d : ℝ) / (2 ^ w : ℝ)
    let θ : ℝ := 2 * π * (k : ℝ) / (2 ^ bCat : ℝ)
    let e : ℂ := Complex.exp (Complex.I * θ)
    let cBad : ℂ := (√(2 ^ w : ℝ) : ℂ)⁻¹ * (e * (aaFailFactor p θ : ℂ))
    let cGood : ℂ := (√(2 ^ w : ℝ) : ℂ)⁻¹ * (e - (1 - e) * (1 - (p : ℂ) * (1 - e)))
    ∀ i : Fin (2 ^ w),
      ((aaPrepUnitary w bCat d k).1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) i =
        if i.val < d then cGood else cBad := by
  intro p θ e cBad cGood i
  have hw0 : w ≠ 0 := by omega
  · have hH_self : (hadAll (QRegister.whole w)).eval.1ᴴ = (hadAll (QRegister.whole w)).eval.1 := by
      have hsq : ∀ l : List (Fin w), l.Nodup →
          (l.foldr (fun q acc ↦ Circuit.H (QRegister.whole w q) ;;ᶜ acc) .identity).eval.1ᴴ =
          (l.foldr (fun q acc ↦ Circuit.H (QRegister.whole w q) ;;ᶜ acc) .identity).eval.1 := by
        intro l hnd; induction l with
        | nil => simp
        | cons q qs ih =>
          have hq_not : q ∉ qs := (List.nodup_cons.mp hnd).1
          have hnd_qs : qs.Nodup := (List.nodup_cons.mp hnd).2
          have hH_h : (Circuit.H q).eval.1ᴴ = (Circuit.H q).eval.1 := by
            rw [Circuit.H, Circuit.eval_gate, QRegister.embedUnitary_val,
              ← QRegister.embedMatrix_conjTranspose]
            congr 1; ext a b; fin_cases a <;> fin_cases b <;>
              simp [PrimitiveGate.eval, Qubit.H]
          have hcomm : ∀ (rs : List (Fin w)), q ∉ rs →
              (Circuit.H q).eval.1 *
                (rs.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc) .identity).eval.1 =
              (rs.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc) .identity).eval.1 *
                (Circuit.H q).eval.1 := by
            intro rs hqr; induction rs with
            | nil => simp
            | cons r rs ihr =>
              simp only [List.mem_cons, not_or] at hqr
              have hcr : (Circuit.H q).eval.1 * (Circuit.H r).eval.1 =
                  (Circuit.H r).eval.1 * (Circuit.H q).eval.1 := by
                rw [Circuit.H, Circuit.H, Circuit.eval_gate, Circuit.eval_gate,
                  QRegister.embedUnitary_val, QRegister.embedUnitary_val]
                exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton q)
                  (QRegister.singleton r) (QRegister.singleton_disjoint hqr.1) _ _
              simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul]
              change (Circuit.H q).eval.1 * (_ * (Circuit.H r).eval.1) =
                (_ * (Circuit.H r).eval.1) * (Circuit.H q).eval.1
              rw [← Matrix.mul_assoc, ihr hqr.2, Matrix.mul_assoc, hcr, ← Matrix.mul_assoc]
          simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul,
            Matrix.conjTranspose_mul, ih hnd_qs]
          change (Circuit.H q).eval.1ᴴ * _ = _ * (Circuit.H q).eval.1
          rw [hH_h, hcomm qs hq_not]
      exact hsq (List.finRange w) (List.nodup_finRange w)
    let Hw := (hadAll (QRegister.whole w)).eval
    let Xw := (xAll (QRegister.whole w)).eval
    let uVec : Fin (2 ^ w) → ℂ := fun _ ↦ (√(2 ^ w : ℝ) : ℂ)⁻¹
    have hu : Hw.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2)) = uVec := hadAll_eval_mulVec_ket_zero w
    have hX0 : Xw.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2)) = ket (fun _ : Fin w ↦ (1 : ZMod 2)) := by
      have h := ket_xAll (QRegister.whole w) (fun _ : Fin w ↦ (0 : ZMod 2))
      exact h.trans (congrArg ket (funext fun q ↦ by
        exact (writeReg_apply_reg _ (QRegister.whole w) _ q).trans (zero_add 1)))
    have hX1 : Xw.1 *ᵥ ket (fun _ : Fin w ↦ (1 : ZMod 2)) = ket (fun _ : Fin w ↦ (0 : ZMod 2)) := by
      have h := ket_xAll (QRegister.whole w) (fun _ : Fin w ↦ (1 : ZMod 2))
      exact h.trans (congrArg ket (funext fun q ↦ by
        exact (writeReg_apply_reg _ (QRegister.whole w) _ q).trans (show (1 : ZMod 2) + 1 = 0 by decide)))
    have hP0_eq : ∀ v : Fin (2 ^ w) → ℂ,
        (Xw * (mcPhaseKickUnitary bCat k w * Xw)).1 *ᵥ v =
          v - (1 - e) • (v ((basisBits w).symm (fun _ ↦ 0)) • ket (fun _ : Fin w ↦ (0 : ZMod 2))) := by
      intro v
      have hX_perm : ∀ β : BitAssignment w, Xw.1 *ᵥ ket β = ket (fun q ↦ β q + 1) := fun β ↦
        (ket_xAll (QRegister.whole w) β).trans (congrArg ket (funext fun q ↦
          writeReg_apply_reg β (QRegister.whole w) _ q))
      have hket_act : ∀ β : BitAssignment w,
          (Xw * (mcPhaseKickUnitary bCat k w * Xw)).1 *ᵥ ket β =
            if β = fun _ ↦ 0 then e • ket β else ket β := fun β ↦ by
        simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [hX_perm β, mcPhaseKickUnitary_mulVec_ket, Matrix.mulVec_smul, hX_perm]
        have hinv : (fun q ↦ β q + 1 + 1) = β := funext fun q ↦ by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hinv]
        have he_eq : Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) = e :=
          congrArg Complex.exp (by dsimp only [θ]; push_cast; ring)
        rw [he_eq]
        have hiff : (∀ j : Fin w, β j + 1 = 1) ↔ β = fun _ ↦ 0 := by
          constructor
          · intro h; funext j; have := h j
            have h1 := congrArg (· + 1) this
            simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1; exact h1
          · rintro rfl j; simp
        by_cases hβ : β = fun _ ↦ 0
        · rw [if_pos (hiff.mpr hβ), if_pos hβ]
        · rw [if_neg (mt hiff.mp hβ), if_neg hβ, one_smul]
      have hdecomp : v = ∑ c : Fin (2 ^ w), v c • ket (basisBits w c) := by
        funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp [ket, Pi.single_apply, Equiv.symm_apply_apply]
        · intro c _ hcr; simp [ket, Pi.single_apply, Equiv.symm_apply_apply, Ne.symm hcr]
        · simp
      conv_lhs => rw [hdecomp]
      rw [Matrix.mulVec_sum]
      conv_rhs => arg 1; rw [hdecomp]
      have hsum : ∑ c : Fin (2 ^ w),
            (Xw * (mcPhaseKickUnitary bCat k w * Xw)).1 *ᵥ (v c • ket (basisBits w c)) =
          ∑ c : Fin (2 ^ w),
            (v c • ket (basisBits w c) -
              if c = (basisBits w).symm (fun _ ↦ 0) then (1 - e) • (v c • ket (fun _ ↦ 0)) else 0) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [Matrix.mulVec_smul, hket_act]
          by_cases hc : c = (basisBits w).symm (fun _ ↦ 0)
          · subst hc; rw [Equiv.apply_symm_apply, if_pos rfl, if_pos rfl]
            ext r; simp; ring
          · have hne : basisBits w c ≠ fun _ ↦ 0 := fun h ↦ hc ((basisBits w).injective (by
              rw [Equiv.apply_symm_apply]; exact h))
            rw [if_neg hne, if_neg hc, sub_zero]
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    let wVec := (aaOracleUnitary w bCat d k).1 *ᵥ uVec
    have hw_val : ∀ j : Fin (2 ^ w), wVec j = (if j.val < d then e else 1) * (√(2 ^ w : ℝ) : ℂ)⁻¹ := fun j ↦ by
      dsimp only [wVec, aaOracleUnitary, uVec]
      rw [Matrix.mulVec_diagonal]
      have he_eq : Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) = e :=
        congrArg Complex.exp (by dsimp only [θ]; push_cast; ring)
      rw [he_eq]
    have hHw_0 : (Hw.1 *ᵥ wVec) ((basisBits w).symm (fun _ ↦ 0)) =
        (1 - (p : ℂ) * (1 - e)) := by
      have hdot : (Hw.1 *ᵥ wVec) ((basisBits w).symm (fun _ ↦ 0)) =
          ∑ j : Fin (2 ^ w), uVec j * wVec j := by
        change (∑ j : Fin (2 ^ w), Hw.1 ((basisBits w).symm (fun _ ↦ 0)) j * wVec j) = _
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hrow := congrFun hu j
        have he1 : (Hw.1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2))) j =
            Hw.1 j ((basisBits w).symm (fun _ ↦ 0)) := by
          change (∑ c, Hw.1 j c * ket (fun _ ↦ 0) c) = _
          simp only [ket, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
        rw [he1] at hrow
        have hsym := congrFun (congrFun hH_self ((basisBits w).symm (fun _ ↦ 0))) j
        rw [Matrix.conjTranspose_apply] at hsym
        have hreal : star (uVec j) = uVec j := by
          dsimp only [uVec]; rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
        rw [← hsym, hrow, hreal]
      rw [hdot]
      have hsum_e : ∑ j : Fin (2 ^ w), uVec j * wVec j =
          ((√(2 ^ w : ℝ) : ℂ)⁻¹) ^ 2 * ∑ j : Fin (2 ^ w), (if j.val < d then e else 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hw_val j]; dsimp only [uVec]; ring
      rw [hsum_e]
      have hcnt : (∑ j : Fin (2 ^ w), (if j.val < d then e else (1 : ℂ))) =
          (2 ^ w : ℂ) - (d : ℂ) * (1 - e) := by
        have hsplit : ∀ j : Fin (2 ^ w), (if j.val < d then e else (1 : ℂ)) =
            1 - (if j.val < d then 1 - e else 0) := fun j ↦ by split_ifs <;> ring
        have hsum_sub : (∑ j : Fin (2 ^ w), (if j.val < d then e else (1 : ℂ))) =
            (∑ _j : Fin (2 ^ w), (1 : ℂ)) - ∑ j : Fin (2 ^ w), (if j.val < d then 1 - e else 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hsplit j
        rw [hsum_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        have hcard : (Finset.univ.filter fun j : Fin (2 ^ w) ↦ j.val < d).card = d := by
          refine (Finset.card_bij (fun (j : Fin (2 ^ w)) _ ↦ j.val)
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hd_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
            (Finset.card_range d)
        rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hcnt]
      have hsq : ((√(2 ^ w : ℝ) : ℂ)⁻¹) ^ 2 = ((2 ^ w : ℂ))⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (pow_nonneg (by norm_num) w)]; push_cast; rfl
      rw [hsq]
      dsimp only [p]
      push_cast
      have h2ne : (2 ^ w : ℂ) ≠ 0 := pow_ne_zero w (by norm_num)
      field_simp [h2ne]
    have hprod_eq : (aaPrepUnitary w bCat d k).1 *ᵥ ket (fun _ : Fin w ↦ (0 : ZMod 2)) =
        Hw.1 *ᵥ ((Xw * (mcPhaseKickUnitary bCat k w * Xw)).1 *ᵥ (Hw.1 *ᵥ wVec)) := by
      have haa : (aaPrepUnitary w bCat d k).1 =
          Hw.1 * ((Xw * (mcPhaseKickUnitary bCat k w * Xw)).1 * (Hw.1 * ((aaOracleUnitary w bCat d k).1 * Hw.1))) := by
        unfold aaPrepUnitary
        rw [ite_eq_right hw0]
        change (Hw.1 * (Xw.1 * ((mcPhaseKickUnitary bCat k w).1 * (Xw.1 * Hw.1)))) *
            ((aaOracleUnitary w bCat d k).1 * Hw.1) = _
        change _ = Hw.1 * ((Xw.1 * ((mcPhaseKickUnitary bCat k w).1 * Xw.1)) *
            (Hw.1 * ((aaOracleUnitary w bCat d k).1 * Hw.1)))
        simp only [Matrix.mul_assoc]
      rw [haa]
      simp only [← Matrix.mulVec_mulVec, hu]
      rfl
    rw [congrFun hprod_eq i, hP0_eq (Hw.1 *ᵥ wVec), Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hHw_0]
    have hHH : Hw.1 *ᵥ (Hw.1 *ᵥ wVec) = wVec := by
      rw [Matrix.mulVec_mulVec, show Hw.1 * Hw.1 = 1 by
        conv_lhs => arg 1; rw [← hH_self]
        simpa [Matrix.star_eq_conjTranspose] using Hw.2.1, Matrix.one_mulVec]
    rw [hHH, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw_val i]
    dsimp only [uVec, cGood, cBad]
    by_cases hi : i.val < d
    · rw [ite_eq_left hi, ite_eq_left hi]; ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hbad := aa_bad_amp_identity p θ
      change (1 : ℂ) - (1 - e) * (1 - (p : ℂ) * (1 - e)) = e * (aaFailFactor p θ : ℂ) at hbad
      linear_combination (√(2 ^ w : ℝ) : ℂ)⁻¹ * hbad

/-! ## Section 2: `prepAADyn_cat` & `prepAAInvDyn_cat` (`isGoodBar` as clean oracle flag) -/

/-- Inverse quantized phase index `kInv = (2^bCat - k % 2^bCat) % 2^bCat`. -/
def invPhaseIdx (bCat k : ℕ) : ℕ := (2 ^ bCat - k % 2 ^ bCat) % 2 ^ bCat

theorem exp_invPhaseIdx (bCat k : ℕ) :
    Complex.exp (2 * π * Complex.I * (invPhaseIdx bCat k : ℂ) / (2 ^ bCat : ℂ)) =
      star (Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))) := by
  have hconj : star (Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))) =
      Complex.exp (-(2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]
    ring
  rw [hconj]
  have hpos : 0 < 2 ^ bCat := Nat.two_pow_pos bCat
  have h2ne : (2 ^ bCat : ℂ) ≠ 0 := pow_ne_zero bCat (by norm_num)
  by_cases h0 : k % 2 ^ bCat = 0
  · have hi0 : invPhaseIdx bCat k = 0 := by simp [invPhaseIdx, h0]
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨qn, hqn⟩
    rw [hi0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
    symm
    rw [hqn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show -(2 * π * Complex.I * ((2 ^ bCat : ℂ) * (qn : ℂ)) / (2 ^ bCat : ℂ)) =
        ((-(qn : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by field_simp [h2ne]; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  · have hlt : k % 2 ^ bCat < 2 ^ bCat := Nat.mod_lt k hpos
    have hsub : invPhaseIdx bCat k = 2 ^ bCat - k % 2 ^ bCat := by
      unfold invPhaseIdx; exact Nat.mod_eq_of_lt (by omega)
    have hdiv := Nat.div_add_mod k (2 ^ bCat)
    have hdiff : (invPhaseIdx bCat k : ℂ) + (k : ℂ) = ((k / 2 ^ bCat + 1 : ℕ) : ℂ) * (2 ^ bCat : ℂ) := by
      have hnat : invPhaseIdx bCat k + k = (k / 2 ^ bCat + 1) * 2 ^ bCat :=
        calc invPhaseIdx bCat k + k
            = (2 ^ bCat - k % 2 ^ bCat) + (2 ^ bCat * (k / 2 ^ bCat) + k % 2 ^ bCat) := by
                rw [hsub, hdiv]
          _ = (2 ^ bCat - k % 2 ^ bCat + k % 2 ^ bCat) + 2 ^ bCat * (k / 2 ^ bCat) := by ring
          _ = (k / 2 ^ bCat + 1) * 2 ^ bCat := by rw [Nat.sub_add_cancel hlt.le]; ring
      exact_mod_cast hnat
    have heq : 2 * π * Complex.I * (invPhaseIdx bCat k : ℂ) / (2 ^ bCat : ℂ) =
        -(2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) +
          (((k / 2 ^ bCat + 1 : ℕ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
      have h1 : (invPhaseIdx bCat k : ℂ) = ((k / 2 ^ bCat + 1 : ℕ) : ℂ) * (2 ^ bCat : ℂ) - (k : ℂ) :=
        eq_sub_of_add_eq hdiff
      rw [h1]; field_simp [h2ne]
      rw [Int.cast_natCast]; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem star_aaOracleUnitary (w bCat d k : ℕ) :
    star (aaOracleUnitary w bCat d k) = aaOracleUnitary w bCat d (invPhaseIdx bCat k) := by
  apply Subtype.ext; ext i j
  change (aaOracleUnitary w bCat d k).1ᴴ i j = (aaOracleUnitary w bCat d (invPhaseIdx bCat k)).1 i j
  unfold aaOracleUnitary
  rw [Matrix.diagonal_conjTranspose]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
    split_ifs
    · exact (exp_invPhaseIdx bCat k).symm
    · simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem star_mcPhaseKickUnitary (bCat k w : ℕ) :
    star (mcPhaseKickUnitary bCat k w) = mcPhaseKickUnitary bCat (invPhaseIdx bCat k) w := by
  apply Subtype.ext; ext i j
  change (mcPhaseKickUnitary bCat k w).1ᴴ i j = (mcPhaseKickUnitary bCat (invPhaseIdx bCat k) w).1 i j
  unfold mcPhaseKickUnitary
  rw [Matrix.diagonal_conjTranspose]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
    split_ifs
    · exact (exp_invPhaseIdx bCat k).symm
    · simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem hadAll_eval_herm {w : ℕ} :
    star (hadAll (QRegister.whole w)).eval = (hadAll (QRegister.whole w)).eval := by
  apply Subtype.ext
  change (hadAll (QRegister.whole w)).eval.1ᴴ = (hadAll (QRegister.whole w)).eval.1
  unfold hadAll
  have hsq : ∀ l : List (Fin w), l.Nodup →
      (l.foldr (fun q acc ↦ Circuit.H (QRegister.whole w q) ;;ᶜ acc) .identity).eval.1ᴴ =
      (l.foldr (fun q acc ↦ Circuit.H (QRegister.whole w q) ;;ᶜ acc) .identity).eval.1 := by
    intro l hnd; induction l with
    | nil => simp
    | cons q qs ih =>
      have hq_not : q ∉ qs := (List.nodup_cons.mp hnd).1
      have hnd_qs : qs.Nodup := (List.nodup_cons.mp hnd).2
      have hH_h : (Circuit.H q).eval.1ᴴ = (Circuit.H q).eval.1 := by
        rw [Circuit.H, Circuit.eval_gate, QRegister.embedUnitary_val,
          ← QRegister.embedMatrix_conjTranspose]
        congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [PrimitiveGate.eval, Qubit.H]
      have hcomm : ∀ (rs : List (Fin w)), q ∉ rs →
          (Circuit.H q).eval.1 *
            (rs.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc) .identity).eval.1 =
          (rs.foldr (fun j acc ↦ Circuit.H (QRegister.whole w j) ;;ᶜ acc) .identity).eval.1 *
            (Circuit.H q).eval.1 := by
        intro rs hqr; induction rs with
        | nil => simp
        | cons r rs ihr =>
          simp only [List.mem_cons, not_or] at hqr
          have hcr : (Circuit.H q).eval.1 * (Circuit.H r).eval.1 =
              (Circuit.H r).eval.1 * (Circuit.H q).eval.1 := by
            rw [Circuit.H, Circuit.H, Circuit.eval_gate, Circuit.eval_gate,
              QRegister.embedUnitary_val, QRegister.embedUnitary_val]
            exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton q)
              (QRegister.singleton r) (QRegister.singleton_disjoint hqr.1) _ _
          simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul]
          change (Circuit.H q).eval.1 * (_ * (Circuit.H r).eval.1) =
            (_ * (Circuit.H r).eval.1) * (Circuit.H q).eval.1
          rw [← Matrix.mul_assoc, ihr hqr.2, Matrix.mul_assoc, hcr, ← Matrix.mul_assoc]
      simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul,
        Matrix.conjTranspose_mul, ih hnd_qs]
      change (Circuit.H q).eval.1ᴴ * _ = _ * (Circuit.H q).eval.1
      rw [hH_h, hcomm qs hq_not]
  exact hsq (List.finRange w) (List.nodup_finRange w)

theorem xAll_eval_herm {w : ℕ} :
    star (xAll (QRegister.whole w)).eval = (xAll (QRegister.whole w)).eval := by
  apply Subtype.ext
  have hsq : (xAll (QRegister.whole w)).eval.1 * (xAll (QRegister.whole w)).eval.1 = 1 := by
    apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, ket_xAll (QRegister.whole w) γ, ket_xAll (QRegister.whole w) _,
      Matrix.one_mulVec]
    congr 1; funext q
    change writeReg (writeReg γ (QRegister.whole w) _) (QRegister.whole w) _ ((QRegister.whole w) q) = _
    rw [writeReg_apply_reg, writeReg_apply_reg]
    change (γ q + 1) + 1 = γ q
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hunit : (xAll (QRegister.whole w)).eval.1ᴴ * (xAll (QRegister.whole w)).eval.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (xAll (QRegister.whole w)).eval.2.1
  calc (xAll (QRegister.whole w)).eval.1ᴴ
      = (xAll (QRegister.whole w)).eval.1ᴴ *
          ((xAll (QRegister.whole w)).eval.1 * (xAll (QRegister.whole w)).eval.1) := by
          rw [hsq, Matrix.mul_one]
    _ = ((xAll (QRegister.whole w)).eval.1ᴴ * (xAll (QRegister.whole w)).eval.1) *
          (xAll (QRegister.whole w)).eval.1 := (Matrix.mul_assoc _ _ _).symm
    _ = (xAll (QRegister.whole w)).eval.1 := by rw [hunit, Matrix.one_mul]

/-- Exact AA inverse unitary: `star (aaPrepUnitary w bCat d k)`. -/
noncomputable def aaPrepInvUnitary (w bCat d k : ℕ) : Unitary (2 ^ w) :=
  if w = 0 then 1
  else
    let kInv := invPhaseIdx bCat k
    let Hw := (hadAll (QRegister.whole w)).eval
    let Xw := (xAll (QRegister.whole w)).eval
    let Dinv := Hw * (Xw * (mcPhaseKickUnitary bCat kInv w * (Xw * Hw)))
    Hw * (aaOracleUnitary w bCat d kInv * Dinv)

theorem aaPrepInvUnitary_eq_star (w bCat d k : ℕ) :
    aaPrepInvUnitary w bCat d k = star (aaPrepUnitary w bCat d k) := by
  unfold aaPrepInvUnitary aaPrepUnitary
  split_ifs
  · exact (star_one _).symm
  · simp only [star_mul, hadAll_eval_herm, xAll_eval_herm, star_aaOracleUnitary,
      star_mcPhaseKickUnitary, mul_assoc]

/-- Exact 1-step phase-gradient AA circuit handling ALL edge cases (`d ≤ 1`, `d = 2^w`,
and `1 < d < 2^w`), using `flag` (`isGoodBar`, guaranteed `|0⟩`!) as its oracle ancilla so
scratch size is strictly `2 * w + 2 * bCat - 1` (`= qAA`!). -/
def prepAADynExact {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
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
    (h_a_cat : rAnc.DisjointWires rCat) (h_a_m : rAnc.DisjointWires rMask)
    (h_a_p : rAnc.DisjointWires rCatAnc)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_p : rMask.DisjointWires rCatAnc)
    (h_cat_p : rCat.DisjointWires rCatAnc) : DynamicCircuit Var n :=
  if d ≤ 1 then .identity
  else if d = 2 ^ w then .circuit (hadAll rIdx)
  else
    prepAADyn v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p

/-- Exact inverse of `prepAADynExact` (using `invPhaseIdx bCat kAA` and reversed order). -/
def prepAAInvDynExact {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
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
    (h_a_cat : rAnc.DisjointWires rCat) (h_a_m : rAnc.DisjointWires rMask)
    (h_a_p : rAnc.DisjointWires rCatAnc)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_p : rMask.DisjointWires rCatAnc)
    (h_cat_p : rCat.DisjointWires rCatAnc) : DynamicCircuit Var n :=
  if d ≤ 1 then .identity
  else if d = 2 ^ w then .circuit (hadAll rIdx)
  else if hw : w = 0 then .identity
  else
    let kInv := invPhaseIdx bCat kAA
    let h := hadAll rIdx
    let oracle : DynamicCircuit Var n :=
      .seq (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf)
        (.seq (phaseKickConstDyn v kInv flag rCat rMask rCatAnc hfc hfm hfp h_m_cat h_m_p h_cat_p)
          (cmpLtConstDyn v d rIdx rConst rAnc flag hic hia hif hca hcf haf))
    let rAncW : QRegister (w - 1) n :=
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
    have h_i_aw : rIdx.DisjointWires rAncW := by
      rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩
    let pkBody : Wire n → DynamicCircuit Var n := fun q ↦
      if hq : (∀ j : Fin bCat, q ≠ rCat j) ∧
              (∀ j : Fin bCat, q ≠ rMask j) ∧
              (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
        phaseKickConstDyn v kInv q rCat rMask rCatAnc
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.1 j)
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.2 j)
          h_m_cat h_m_p h_cat_p
      else .identity
    let diff : DynamicCircuit Var n :=
      .seq (.circuit h)
        (.seq (.circuit (xAll rIdx))
          (.seq (mcAndApply v pkBody w rIdx rAncW h_i_aw flag)
            (.seq (.circuit (xAll rIdx))
              (.circuit h))))
    .seq diff (.seq oracle (.circuit h))

theorem count_T_prepAADynExact {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
    h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p :
    (prepAADynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).count PrimitiveGate.T ≤
      2 * (4 * w) + 4 * (w - 1) + 2 * (4 * (bCat - 1)) := by
  unfold prepAADynExact
  split_ifs
  · simp [DynamicCircuit.identity]
  · simp [count_hadAll rIdx PrimitiveGate.T (fun _ ↦ by simp)]
  · exact count_T_prepAADyn ..

theorem count_TOFF_prepAADynExact {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
    h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p :
    (prepAADynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).count PrimitiveGate.TOFF = 0 := by
  unfold prepAADynExact
  split_ifs
  · simp [DynamicCircuit.identity]
  · simp [count_hadAll rIdx PrimitiveGate.TOFF (fun _ ↦ by simp)]
  · exact count_TOFF_prepAADyn ..

theorem count_T_prepAAInvDynExact {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
    h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p :
    (prepAAInvDynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).count PrimitiveGate.T ≤
      2 * (4 * w) + 4 * (w - 1) + 2 * (4 * (bCat - 1)) := by
  unfold prepAAInvDynExact
  by_cases hd1 : d ≤ 1
  · simp [hd1, DynamicCircuit.identity]
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · simp [hfull, count_hadAll rIdx PrimitiveGate.T (fun _ ↦ by simp)]
    · simp only [ite_eq_right hfull]
      by_cases hw0 : w = 0
      · simp [hw0, DynamicCircuit.identity]
      · simp only [dite_eq_right hw0]
        let rAncW : QRegister (w - 1) n :=
          { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
              fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
        have h_i_aw : rIdx.DisjointWires rAncW := by
          rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩
        simp only [DynamicCircuit.count,
          count_hadAll rIdx PrimitiveGate.T (fun _ ↦ by simp),
          count_xAll rIdx PrimitiveGate.T (fun _ ↦ by simp),
          count_T_cmpLtConstDyn]
        have hpk := count_T_phaseKickConstDyn (Var := Var) v (invPhaseIdx bCat kAA) flag rCat rMask rCatAnc
          hfc hfm hfp h_m_cat h_m_p h_cat_p
        have hmc := count_T_mcAndApply (Var := Var) v
          (fun q ↦ if hq : (∀ j : Fin bCat, q ≠ rCat j) ∧
                          (∀ j : Fin bCat, q ≠ rMask j) ∧
                          (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
            phaseKickConstDyn v (invPhaseIdx bCat kAA) q rCat rMask rCatAnc
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.1 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.1 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.2 j)
              h_m_cat h_m_p h_cat_p
          else .identity)
          (4 * (bCat - 1))
          (fun q ↦ by
            by_cases hq : (∀ j : Fin bCat, q ≠ rCat j) ∧
                          (∀ j : Fin bCat, q ≠ rMask j) ∧
                          (∀ j : Fin (bCat - 1), q ≠ rCatAnc j)
            · rw [dif_pos hq]
              exact count_T_phaseKickConstDyn (Var := Var) v (invPhaseIdx bCat kAA) q rCat rMask rCatAnc
                _ _ _ h_m_cat h_m_p h_cat_p
            · rw [dif_neg hq]; simp [DynamicCircuit.identity])
          w rIdx rAncW h_i_aw flag
        have h_mc_goal : (mcAndApply v
          (fun q ↦ if hq : (∀ j : Fin bCat, q ≠ rCat j) ∧
                          (∀ j : Fin bCat, q ≠ rMask j) ∧
                          (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
            phaseKickConstDyn v (invPhaseIdx bCat kAA) q rCat rMask rCatAnc
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.1 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.1 j)
              (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.2 j)
              h_m_cat h_m_p h_cat_p
          else .identity) w rIdx rAncW h_i_aw flag).count PrimitiveGate.T ≤
            4 * (w - 1) + 4 * (bCat - 1) := hmc
        refine le_trans (Nat.add_le_add
          (by simp only [zero_add, add_zero]; exact h_mc_goal)
          (by simp only [add_zero]; exact Nat.add_le_add_left (Nat.add_le_add_right hpk _) _))
          (by omega)

theorem count_TOFF_prepAAInvDynExact {Var : Type} {w bCat n : ℕ} (v : Var) (d kAA : ℕ)
    (rIdx rConst rAnc : QRegister w n) (rCat rMask : QRegister bCat n)
    (rCatAnc : QRegister (bCat - 1) n) (flag : Wire n)
    hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
    h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p :
    (prepAAInvDynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
      hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
      h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).count PrimitiveGate.TOFF = 0 := by
  unfold prepAAInvDynExact
  by_cases hd1 : d ≤ 1
  · simp [hd1, DynamicCircuit.identity]
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · simp [hfull, count_hadAll rIdx PrimitiveGate.TOFF (fun _ ↦ by simp)]
    · simp only [ite_eq_right hfull]
      by_cases hw0 : w = 0
      · simp [hw0, DynamicCircuit.identity]
      · simp only [dite_eq_right hw0]
        let rAncW : QRegister (w - 1) n :=
          { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
              fun x y hxy ↦ Fin.ext (by have := congrArg Fin.val (rAnc.wires.injective hxy); omega)⟩ }
        have h_i_aw : rIdx.DisjointWires rAncW := by
          rw [QRegister.disjoint_iff]; intro i j; exact hia.ne i ⟨j.val, by omega⟩
        simp only [DynamicCircuit.count,
          count_hadAll rIdx PrimitiveGate.TOFF (fun _ ↦ by simp),
          count_xAll rIdx PrimitiveGate.TOFF (fun _ ↦ by simp),
          count_TOFF_cmpLtConstDyn, count_TOFF_phaseKickConstDyn]
        exact by
          have := count_TOFF_mcAndApply (Var := Var) v
            (fun q ↦ if hq : (∀ j : Fin bCat, q ≠ rCat j) ∧
                            (∀ j : Fin bCat, q ≠ rMask j) ∧
                            (∀ j : Fin (bCat - 1), q ≠ rCatAnc j) then
              phaseKickConstDyn v (invPhaseIdx bCat kAA) q rCat rMask rCatAnc
                (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.1 j)
                (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.1 j)
                (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.singleton_apply] using hq.2.2 j)
                h_m_cat h_m_p h_cat_p
            else .identity)
            (fun q ↦ by
              by_cases hq : (∀ j : Fin bCat, q ≠ rCat j) ∧
                            (∀ j : Fin bCat, q ≠ rMask j) ∧
                            (∀ j : Fin (bCat - 1), q ≠ rCatAnc j)
              · rw [dif_pos hq]
                exact count_TOFF_phaseKickConstDyn (Var := Var) v (invPhaseIdx bCat kAA) q rCat rMask rCatAnc
                  _ _ _ h_m_cat h_m_p h_cat_p
              · rw [dif_neg hq]; simp [DynamicCircuit.identity])
            w rIdx rAncW h_i_aw flag
          simpa using this

/-- Exact unitary of `prepAADynExact` on `rIdx` (`d ≤ 1` → `1`, `d = 2^w` → `H^⊗w`, else `aaPrepUnitary`). -/
noncomputable def aaPrepExactUnitary (w bCat d kAA : ℕ) : Unitary (2 ^ w) :=
  if d ≤ 1 then 1
  else if d = 2 ^ w then (hadAll (QRegister.whole w)).eval
  else aaPrepUnitary w bCat d kAA

/-- Helper: `cmpLtConstUnitary · phaseKick1Unitary · cmpLtConstUnitary` equals `aaOracleUnitary`
on `flag = 0` and `aaOracleUnitary⁻¹` on `flag = 1` (so it ALWAYS commutes with `|0⟩⟨0|_flag`!). -/
private theorem oracle_conj_eq_on_flag (w bCat d k : ℕ) (hd_lt : d < 2 ^ w) :
    let U_c := cmpLtConstUnitary w d
    let U_p := (QRegister.singleton (Fin.natAdd w 0) : QRegister 1 (w + 1)).embedUnitary
      (phaseKick1Unitary bCat k)
    let U_o := U_c * (U_p * U_c)
    let P0 := (QRegister.singleton (Fin.natAdd w 0) : QRegister 1 (w + 1)).basisOutcomeProjector 0
    let rI : QRegister w (w + 1) := QRegister.block 0 w (by omega)
    P0 * U_o.1 = U_o.1 * P0 ∧
    P0 * U_o.1 * P0 = P0 * (rI.embedUnitary (aaOracleUnitary w bCat d k)).1 * P0 := by
  intro U_c U_p U_o P0 rI
  have hmod : d % 2 ^ w = d := Nat.mod_eq_of_lt hd_lt
  have hbit_ket : ∀ γ : BitAssignment (w + 1),
      U_o.1 *ᵥ ket γ =
      (if bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) < d then
        if γ (Fin.natAdd w 0) = 0 then
          Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))
        else 1
      else
        if γ (Fin.natAdd w 0) = 1 then
          Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ))
        else 1) • ket γ := by
    intro γ
    have hUc : ∀ β : BitAssignment (w + 1),
        U_c.1 *ᵥ ket β =
          ket (Function.update β (Fin.natAdd w 0)
            (β (Fin.natAdd w 0) + if bitsVal (fun i : Fin w ↦ β (Fin.castAdd 1 i)) < d then 1 else 0)) := by
      intro β
      let fn (γ' : BitAssignment (w + 1)) : BitAssignment (w + 1) :=
        Function.update γ' (Fin.natAdd w 0)
          (γ' (Fin.natAdd w 0) + if bitsVal (fun i : Fin w ↦ γ' (Fin.castAdd 1 i)) < d then 1 else 0)
      have hinv : ∀ γ', fn (fn γ') = γ' := fun γ' ↦ by
        dsimp only [fn]
        have hne : ∀ i : Fin w, Fin.castAdd 1 i ≠ Fin.natAdd w 0 := fun i h ↦ by
          have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        simp_rw [Function.update_of_ne (hne _), Function.update_self, Function.update_idem,
          add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
      have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (w + 1)) ⟨fn, fn, hinv, hinv⟩ β
      rw [QRegister.whole_embedUnitary] at h
      have hw : ∀ f, writeReg β (QRegister.whole (w + 1)) f = f := fun f ↦ by
        funext i; exact writeReg_apply_reg β (QRegister.whole (w + 1)) f i
      have hUc_eq : U_c = bitPermUnitary ⟨fn, fn, hinv, hinv⟩ := by
        dsimp only [U_c]; unfold cmpLtConstUnitary
        exact congrArg bitPermUnitary (Equiv.ext fun γ' ↦ by simp [fn, hmod])
      rw [hUc_eq, h, hw]; rfl
    have hUp : ∀ β : BitAssignment (w + 1),
        U_p.1 *ᵥ ket β =
          (if β (Fin.natAdd w 0) = 1 then
            Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) else 1) • ket β := by
      intro β
      have h := embedMatrix_mulVec_ket (QRegister.singleton (Fin.natAdd w 0))
        (phaseKick1Unitary bCat k).1 β
      change (QRegister.singleton (Fin.natAdd w 0)).embedMatrix (phaseKick1Unitary bCat k).1 *ᵥ ket β = _
      rw [h]
      change (∑ l : Fin 2, (phaseKick1Unitary bCat k).1 l (localIdx (QRegister.singleton (Fin.natAdd w 0)) β) •
        ket (writeReg β (QRegister.singleton (Fin.natAdd w 0)) (basisBits 1 l))) = _
      rw [Fin.sum_univ_two]
      have hloc : localIdx (QRegister.singleton (Fin.natAdd w 0)) β =
          if β (Fin.natAdd w 0) = 0 then 0 else 1 := by
        apply (basisBits 1).injective; funext q; fin_cases q
        have h1 : basisBits 1 (localIdx (QRegister.singleton (Fin.natAdd w 0)) β) 0 =
            β (Fin.natAdd w 0) := congrFun (Equiv.apply_symm_apply (basisBits 1) _) 0
        change basisBits 1 (localIdx (QRegister.singleton (Fin.natAdd w 0)) β) 0 = _
        rw [h1]; rcases bit_cases (β (Fin.natAdd w 0)) with hb | hb <;>
          (apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, hb]; rfl)
      have hw_self : ∀ l : Fin 2, basisBits 1 l 0 = β (Fin.natAdd w 0) →
          writeReg β (QRegister.singleton (Fin.natAdd w 0)) (basisBits 1 l) = β := fun l hl ↦ by
        funext idx; by_cases hm : idx = Fin.natAdd w 0
        · rw [hm]; exact (writeReg_apply_reg β _ _ 0).trans hl
        · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨q, hq⟩; fin_cases q; exact hm hq.symm)
      rw [hloc]
      rcases bit_cases (β (Fin.natAdd w 0)) with hb | hb
      · simp only [hb, ite_true, show (0 : ZMod 2) ≠ 1 by decide, ite_false]
        have h00 : (phaseKick1Unitary bCat k).1 0 0 = 1 := by
          simp [phaseKick1Unitary, Matrix.diagonal_apply]
        have h10 : (phaseKick1Unitary bCat k).1 1 0 = 0 := by
          simp [phaseKick1Unitary, Matrix.diagonal_apply]
        rw [h00, h10, zero_smul, add_zero, hw_self 0 (by apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, hb]; rfl)]
      · simp only [hb, show (1 : ZMod 2) ≠ 0 by decide, ite_false, ite_true]
        have h01 : (phaseKick1Unitary bCat k).1 0 1 = 0 := by
          simp [phaseKick1Unitary, Matrix.diagonal_apply]
        have h11 : (phaseKick1Unitary bCat k).1 1 1 =
            Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) := by
          simp [phaseKick1Unitary, Matrix.diagonal_apply]
          congr 1; ring
        rw [h01, h11, zero_smul, zero_add, hw_self 1 (by apply ZMod.val_injective 2; simp [basisBits_eq_div_mod, hb]; rfl)]
    simp only [U_o, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hUc, hUp, Matrix.mulVec_smul]
    have hne : ∀ i : Fin w, Fin.castAdd 1 i ≠ Fin.natAdd w 0 := fun i h ↦ by
      have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    have hsame : (fun i : Fin w ↦ Function.update γ (Fin.natAdd w 0)
        (γ (Fin.natAdd w 0) + if bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) < d then 1 else 0)
        (Fin.castAdd 1 i)) = fun i : Fin w ↦ γ (Fin.castAdd 1 i) :=
      funext fun i ↦ Function.update_of_ne (hne i) _ _
    simp_rw [hsame, Function.update_self, Function.update_idem, add_assoc,
      CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
    by_cases hlt : bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) < d
    · rcases bit_cases (γ (Fin.natAdd w 0)) with hb | hb <;> simp [hlt, hb]
    · rcases bit_cases (γ (Fin.natAdd w 0)) with hb | hb <;> simp [hlt, hb]
  have hP0_ket : ∀ β : BitAssignment (w + 1),
      P0 *ᵥ ket β = (if β (Fin.natAdd w 0) = 0 then (1 : ℂ) else 0) • ket β := fun β ↦ by
    rw [show P0 = _ from rfl, ket_basisOutcomeProjector_zero]
    by_cases h : β (Fin.natAdd w 0) = 0
    · rw [ite_eq_left (fun i ↦ by fin_cases i; exact h), ite_eq_left h, one_smul]
    · rw [ite_eq_right (fun hall ↦ h (hall 0)), ite_eq_right h, zero_smul]
  constructor
  · apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hbit_ket γ, hP0_ket γ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hP0_ket γ, hbit_ket γ, smul_smul, smul_smul, mul_comm]
  · apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hP0_ket γ]
    by_cases h0 : γ (Fin.natAdd w 0) = 0
    · simp only [h0, ite_true, one_smul]
      rw [hbit_ket γ, Matrix.mulVec_smul, hP0_ket γ]
      simp only [h0, ite_true, one_smul]
      have hR : (rI.embedUnitary (aaOracleUnitary w bCat d k)).1 *ᵥ ket γ =
          (if bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) < d then
            Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) else 1) • ket γ := by
        change rI.embedMatrix (aaOracleUnitary w bCat d k).1 *ᵥ ket γ = _
        rw [embedMatrix_mulVec_ket]
        have hdiag : ∀ l : Fin (2 ^ w),
            (aaOracleUnitary w bCat d k).1 l (localIdx rI γ) =
              if l = localIdx rI γ then
                if (localIdx rI γ).val < d then
                  Complex.exp (2 * π * Complex.I * (k : ℂ) / (2 ^ bCat : ℂ)) else 1
              else 0 := fun l ↦ by
          simp only [aaOracleUnitary, Matrix.diagonal_apply]
          by_cases hl : l = localIdx rI γ
          · subst hl; simp
          · simp [hl]
        simp_rw [hdiag, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hval_eq : (localIdx rI γ).val = bitsVal (fun i : Fin w ↦ γ (Fin.castAdd 1 i)) := by
          have : localIdx rI γ = ⟨bitsVal (fun i : Fin w ↦ γ (rI i)), bitsVal_lt _⟩ := by
            apply (basisBits w).injective; rw [Equiv.apply_symm_apply]
            funext i; apply ZMod.val_injective 2
            rw [basisBits_val_eq_div_mod (fun j ↦ γ (rI j)) i, basisBits_eq_div_mod]
            simp [ZMod.val_natCast, Nat.mod_mod]
          rw [this]
          exact congrArg bitsVal (funext fun i ↦ congrArg γ (Fin.ext (Nat.zero_add i.val)))
        have hw_id : writeReg γ rI (basisBits w (localIdx rI γ)) = γ := by
          funext idx; by_cases hm : idx ∈ Set.range rI.wires
          · obtain ⟨j, rfl⟩ := hm; rw [writeReg_apply_reg]
            exact congrFun (Equiv.apply_symm_apply (basisBits w) _) j
          · exact writeReg_apply_of_not_mem _ _ _ _ hm
        rw [hval_eq, hw_id]
      rw [hR, Matrix.mulVec_smul, hP0_ket γ, ite_eq_left h0, one_smul]
      simp [h0]
    · rw [ite_eq_right h0, zero_smul, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero]

private theorem dropCleanWire_exact {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    (rTarget : QRegister k n) (anc : Wire n) (rScr : QRegister m n) (rCat : QRegister b n)
    (hif : rTarget.DisjointWires (QRegister.singleton anc))
    (hsc : rScr.DisjointWires rCat)
    (h_i_s : rTarget.DisjointWires rScr)
    (h_f_s : (QRegister.singleton anc).DisjointWires rScr)
    (h_ic_cat : rTarget.DisjointWires rCat)
    (hfc : (QRegister.singleton anc).DisjointWires rCat)
    (h_if_all : (rTarget.concat (QRegister.singleton anc) hif).DisjointWires (rScr.concat rCat hsc))
    (hscF : ((QRegister.singleton anc).concat rScr h_f_s).DisjointWires rCat)
    (hdisjF : rTarget.DisjointWires (((QRegister.singleton anc).concat rScr h_f_s).concat rCat hscF))
    (U_o : Unitary (2 ^ (k + 1))) (U_eff : Unitary (2 ^ k))
    (hcomm : (QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0 * U_o.1 =
      U_o.1 * (QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0)
    (hzero : (QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0 * U_o.1 *
        (QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0 =
      (QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0 *
        ((QRegister.block 0 k (by omega) : QRegister k (k + 1)).embedUnitary U_eff).1 *
        (QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0)
    {P : QProg Var (2 ^ n)}
    (hor_full : RealizesCatalyticSubroutine (rTarget.concat (QRegister.singleton anc) hif) rScr rCat
      hsc h_if_all U_o P) :
    RealizesCatalyticSubroutine rTarget ((QRegister.singleton anc).concat rScr h_f_s) rCat
      hscF hdisjF U_eff P := by
  let rIF := rTarget.concat (QRegister.singleton anc) hif
  have hPf : rIF.embedMatrix
      ((QRegister.singleton (Fin.natAdd k 0) : QRegister 1 (k + 1)).basisOutcomeProjector 0) =
      (QRegister.singleton anc).basisOutcomeProjector 0 :=
    (embedMatrix_comp (QRegister.singleton anc) rIF
      (QRegister.singleton (Fin.natAdd k 0))
      (fun j ↦ by fin_cases j; exact (QRegister.concat_apply_right rTarget (QRegister.singleton anc) hif 0).symm)
      (compProj 0)).symm
  have hcomm_emb : (QRegister.singleton anc).basisOutcomeProjector 0 * (rIF.embedUnitary U_o).1 =
      (rIF.embedUnitary U_o).1 * (QRegister.singleton anc).basisOutcomeProjector 0 := by
    have h := congrArg rIF.embedMatrix hcomm
    simp only [QRegister.embedMatrix_mul, hPf] at h
    exact h
  have hzero_emb : (QRegister.singleton anc).basisOutcomeProjector 0 *
        (rIF.embedUnitary U_o).1 * (QRegister.singleton anc).basisOutcomeProjector 0 =
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff).1 *
        (QRegister.singleton anc).basisOutcomeProjector 0 := by
    have h := congrArg rIF.embedMatrix hzero
    have hPi : rIF.embedMatrix
        ((QRegister.block 0 k (by omega) : QRegister k (k + 1)).embedUnitary U_eff).1 =
        (rTarget.embedUnitary U_eff).1 :=
      (embedMatrix_comp rTarget rIF (QRegister.block 0 k (by omega))
        (fun j ↦ by
          have h1 : QRegister.block 0 k (by omega) j = Fin.castAdd 1 j := Fin.ext (Nat.zero_add j.val)
          exact ((congrArg rIF.wires h1).trans
            (QRegister.concat_apply_left rTarget (QRegister.singleton anc) hif j)).symm)
        U_eff.1).symm
    simp only [QRegister.embedMatrix_mul, hPf, hPi] at h
    exact h
  exact RealizesCatalyticSubroutine.dropCleanWire rTarget anc rScr rCat
    hif hsc (disjoint_concat_right hsc h_i_s h_ic_cat)
    (disjoint_concat_right hsc h_f_s hfc)
    U_o U_eff hcomm_emb hzero_emb hor_full

set_option maxHeartbeats 400000 in
/-- Main catalytic theorem for `prepAADynExact`: realizes `aaPrepExactUnitary w bCat d kAA`
on `rIdx` using clean scratch `flag ⊕ rConst ⊕ rAnc ⊕ rMask ⊕ rCatAnc` and catalyst `rCat`!
(Note: callers may lift `flag` to a clean block ancilla using `ofSubScratch`, or drop `flag` directly.) -/
theorem prepAADynExact_cat {Var : Type} [DecidableEq Var] {w bCat n : ℕ} (v : Var)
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
    let rScr := rConst.concat (rAnc.concat (rMask.concat rCatAnc h_m_p)
      (disjoint_concat_right h_m_p h_a_m h_a_p))
      (disjoint_concat_right _ hca (disjoint_concat_right h_m_p h_c_m h_c_p))
    let hsc : rScr.DisjointWires rCat :=
      disjoint_concat_left _ h_c_cat
        (disjoint_concat_left _ h_a_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
    let rScrF := (QRegister.singleton flag).concat rScr
      (disjoint_concat_right _ hcf.symm
        (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
    let hscF : rScrF.DisjointWires rCat := disjoint_concat_left _ hfc hsc
    let hdisjF : rIdx.DisjointWires (rScrF.concat rCat hscF) :=
      disjoint_concat_right hscF
        (disjoint_concat_right _ hif
          (disjoint_concat_right _ hic
            (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))))
        h_ic_cat
    RealizesCatalyticSubroutine rIdx rScrF rCat hscF hdisjF
      (aaPrepExactUnitary w bCat d kAA)
      (prepAADynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
        hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
        h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).compile := by
  intro rScr hsc rScrF hscF hdisjF
  unfold prepAADynExact aaPrepExactUnitary
  by_cases hd1 : d ≤ 1
  · simp only [ite_eq_left hd1]
    exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF 1 _
      (CleanSim.ofCircuit_eq rIdx rScrF
        (disjoint_concat_right _ hif (disjoint_concat_right _ hic
          (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))))
        Circuit.identity 1 (by simp))
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · simp only [ite_eq_left hfull]
      have hH := CleanSim.ofCircuit (Var := Var) rIdx rScrF
        (disjoint_concat_right _ hif (disjoint_concat_right _ hic
          (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))))
        (hadAll (QRegister.whole w))
      rw [hadAll_onRegister] at hH
      exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF _ _ hH
    · simp only [ite_eq_right hfull]
      have hd_lt : d < 2 ^ w := lt_of_le_of_ne hd_le hfull
      have hw_pos : 0 < w := by
        by_contra h0; push Not at h0; have hw0 : w = 0 := by omega
        subst hw0; simp at hd_lt; omega
      have hw0 : w ≠ 0 := by omega
      unfold aaPrepUnitary
      simp only [ite_eq_right hw0]
      let Hw := (hadAll (QRegister.whole w)).eval
      let Xw := (xAll (QRegister.whole w)).eval
      have h_i_sf : rIdx.DisjointWires rScrF :=
        disjoint_concat_right _ hif (disjoint_concat_right _ hic
          (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
      -- Helper: `hadAll` and `xAll` on `rIdx`
      have hH_cat : RealizesCatalyticSubroutine rIdx rScrF rCat hscF hdisjF Hw
          (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile := by
        have hH := CleanSim.ofCircuit (Var := Var) rIdx rScrF h_i_sf (hadAll (QRegister.whole w))
        rw [hadAll_onRegister] at hH
        exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF Hw _ hH
      have hxAll_onReg : (xAll (QRegister.whole w)).onRegister rIdx = xAll rIdx := by
        unfold xAll
        have h : ∀ l : List (Fin w),
            (l.foldr (fun i acc ↦ Circuit.X (QRegister.whole w i) ;;ᶜ acc) .identity).onRegister rIdx =
            l.foldr (fun i acc ↦ Circuit.X (rIdx i) ;;ᶜ acc) .identity := fun l ↦ by
          induction l with
          | nil => simp
          | cons i is ih =>
            simp only [List.foldr_cons, Circuit.onRegister_seq, ih, Circuit.X,
              Circuit.onRegister_relocates_gate]; congr 2
        have hseq : ∀ l : List (Fin w),
            (l.map (fun i ↦ Circuit.X (QRegister.whole w i))).foldr (· ;;ᶜ ·) .identity =
            l.foldr (fun i acc ↦ Circuit.X (QRegister.whole w i) ;;ᶜ acc) .identity :=
          fun l ↦ List.foldr_map ..
        have hseq2 : ∀ l : List (Fin w),
            (l.map (fun i ↦ Circuit.X (rIdx i))).foldr (· ;;ᶜ ·) .identity =
            l.foldr (fun i acc ↦ Circuit.X (rIdx i) ;;ᶜ acc) .identity :=
          fun l ↦ List.foldr_map ..
        rw [List.ofFn_eq_map, List.ofFn_eq_map, hseq, hseq2]
        exact h (List.finRange w)
      have hX_cat : RealizesCatalyticSubroutine rIdx rScrF rCat hscF hdisjF Xw
          (DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile := by
        have hX := CleanSim.ofCircuit (Var := Var) rIdx rScrF h_i_sf (xAll (QRegister.whole w))
        rw [hxAll_onReg] at hX
        exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF Xw _ hX
      -- `oracle` on `rIdx` via `dropCleanWire` on `flag`!
      have h_if_s : (rIdx.concat (QRegister.singleton flag) hif).DisjointWires rScr :=
        disjoint_concat_left hif
          (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
          (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
      have h_if_all : (rIdx.concat (QRegister.singleton flag) hif).DisjointWires (rScr.concat rCat hsc) :=
        disjoint_concat_right hsc h_if_s (disjoint_concat_left hif h_ic_cat hfc)
      have hcmp_cat : RealizesCatalyticSubroutine (rIdx.concat (QRegister.singleton flag) hif) rScr rCat
          hsc h_if_all (cmpLtConstUnitary w d)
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
      have hor_full := RealizesCatalyticSubroutine.ofEq (mul_assoc _ _ _)
        (RealizesCatalyticSubroutine.seq hcmp_cat (RealizesCatalyticSubroutine.seq hpk_cat hcmp_cat))
      have hor_props := oracle_conj_eq_on_flag w bCat d kAA hd_lt
      have hor_cat := dropCleanWire_exact rIdx flag rScr rCat hif hsc
          (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
          (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
          h_ic_cat hfc h_if_all hscF hdisjF _ (aaOracleUnitary w bCat d kAA)
          hor_props.1 hor_props.2 hor_full
      -- `mcAndApply` phase kick on `rIdx`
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
      have hmc_cat := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left _ h_aw_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
        hscF hdisjF
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd (bCat + (bCat - 1)) ⟨a.val, by omega⟩)), by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl⟩)
          (fun p ↦ Fin.addCases
            (fun m0 ↦ ⟨Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w (Fin.castAdd (bCat - 1) m0))), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_left]⟩)
            (fun p0 ↦ ⟨Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w (Fin.natAdd bCat p0))), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) p) i)
        hmc_raw
      have hdiff := RealizesCatalyticSubroutine.seq hH_cat
        (RealizesCatalyticSubroutine.seq hX_cat
          (RealizesCatalyticSubroutine.seq hmc_cat
            (RealizesCatalyticSubroutine.seq hX_cat hH_cat)))
      have hseq := RealizesCatalyticSubroutine.seq (hsc := hscF) (hdisj := hdisjF) hH_cat
        (RealizesCatalyticSubroutine.seq (hsc := hscF) (hdisj := hdisjF) hor_cat hdiff)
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
        unfold prepAADyn; simp only [ite_eq_right hw0]
        rfl
      rw [hP_eq] at hseq
      exact RealizesCatalyticSubroutine.ofEq (by dsimp only [Hw, Xw]; simp only [mul_assoc]) hseq

set_option maxHeartbeats 400000 in
theorem prepAAInvDynExact_cat {Var : Type} [DecidableEq Var] {w bCat n : ℕ} (v : Var)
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
    let rScr := rConst.concat (rAnc.concat (rMask.concat rCatAnc h_m_p)
      (disjoint_concat_right h_m_p h_a_m h_a_p))
      (disjoint_concat_right _ hca (disjoint_concat_right h_m_p h_c_m h_c_p))
    let hsc : rScr.DisjointWires rCat :=
      disjoint_concat_left _ h_c_cat
        (disjoint_concat_left _ h_a_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
    let rScrF := (QRegister.singleton flag).concat rScr
      (disjoint_concat_right _ hcf.symm
        (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
    let hscF : rScrF.DisjointWires rCat := disjoint_concat_left _ hfc hsc
    let hdisjF : rIdx.DisjointWires (rScrF.concat rCat hscF) :=
      disjoint_concat_right hscF
        (disjoint_concat_right _ hif
          (disjoint_concat_right _ hic
            (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))))
        h_ic_cat
    RealizesCatalyticSubroutine rIdx rScrF rCat hscF hdisjF
      (star (aaPrepExactUnitary w bCat d kAA))
      (prepAAInvDynExact (Var := Var) v d kAA rIdx rConst rAnc rCat rMask rCatAnc flag
        hic hia hif hca hcf haf hfc hfm hfp h_ic_cat h_ic_m h_ic_p
        h_a_cat h_a_m h_a_p h_m_cat h_m_p h_cat_p).compile := by
  intro rScr hsc rScrF hscF hdisjF
  unfold aaPrepExactUnitary
  by_cases hd1 : d ≤ 1
  · unfold prepAAInvDynExact; simp only [ite_eq_left hd1, star_one]
    exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF 1 _
      (CleanSim.ofCircuit_eq rIdx rScrF
        (disjoint_concat_right _ hif (disjoint_concat_right _ hic
          (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))))
        Circuit.identity 1 (by simp))
  · simp only [ite_eq_right hd1]
    by_cases hfull : d = 2 ^ w
    · unfold prepAAInvDynExact; simp only [ite_eq_right hd1, ite_eq_left hfull, hadAll_eval_herm]
      have hH := CleanSim.ofCircuit (Var := Var) rIdx rScrF
        (disjoint_concat_right _ hif (disjoint_concat_right _ hic
          (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p))))
        (hadAll (QRegister.whole w))
      rw [hadAll_onRegister] at hH
      exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF _ _ hH
    · simp only [ite_eq_right hfull]
      have hd_lt : d < 2 ^ w := lt_of_le_of_ne hd_le hfull
      have hw_pos : 0 < w := by
        by_contra h0; push Not at h0; have hw0 : w = 0 := by omega
        subst hw0; simp at hd_lt; omega
      have hw0 : w ≠ 0 := by omega
      rw [← aaPrepInvUnitary_eq_star]
      unfold aaPrepInvUnitary; simp only [ite_eq_right hw0]
      let kInv := invPhaseIdx bCat kAA
      let Hw := (hadAll (QRegister.whole w)).eval
      let Xw := (xAll (QRegister.whole w)).eval
      have h_i_sf : rIdx.DisjointWires rScrF :=
        disjoint_concat_right _ hif (disjoint_concat_right _ hic
          (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
      have hH_cat : RealizesCatalyticSubroutine rIdx rScrF rCat hscF hdisjF Hw
          (DynamicCircuit.circuit (Var := Var) (hadAll rIdx)).compile := by
        have hH := CleanSim.ofCircuit (Var := Var) rIdx rScrF h_i_sf (hadAll (QRegister.whole w))
        rw [hadAll_onRegister] at hH
        exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF Hw _ hH
      have hxAll_onReg : (xAll (QRegister.whole w)).onRegister rIdx = xAll rIdx := by
        unfold xAll
        have h : ∀ l : List (Fin w),
            (l.foldr (fun i acc ↦ Circuit.X (QRegister.whole w i) ;;ᶜ acc) .identity).onRegister rIdx =
            l.foldr (fun i acc ↦ Circuit.X (rIdx i) ;;ᶜ acc) .identity := fun l ↦ by
          induction l with
          | nil => simp
          | cons i is ih =>
            simp only [List.foldr_cons, Circuit.onRegister_seq, ih, Circuit.X,
              Circuit.onRegister_relocates_gate]; congr 2
        have hseq : ∀ l : List (Fin w),
            (l.map (fun i ↦ Circuit.X (QRegister.whole w i))).foldr (· ;;ᶜ ·) .identity =
            l.foldr (fun i acc ↦ Circuit.X (QRegister.whole w i) ;;ᶜ acc) .identity :=
          fun l ↦ List.foldr_map ..
        have hseq2 : ∀ l : List (Fin w),
            (l.map (fun i ↦ Circuit.X (rIdx i))).foldr (· ;;ᶜ ·) .identity =
            l.foldr (fun i acc ↦ Circuit.X (rIdx i) ;;ᶜ acc) .identity :=
          fun l ↦ List.foldr_map ..
        rw [List.ofFn_eq_map, List.ofFn_eq_map, hseq, hseq2]
        exact h (List.finRange w)
      have hX_cat : RealizesCatalyticSubroutine rIdx rScrF rCat hscF hdisjF Xw
          (DynamicCircuit.circuit (Var := Var) (xAll rIdx)).compile := by
        have hX := CleanSim.ofCircuit (Var := Var) rIdx rScrF h_i_sf (xAll (QRegister.whole w))
        rw [hxAll_onReg] at hX
        exact RealizesCatalyticSubroutine.ofCleanSim rIdx rScrF rCat hscF hdisjF Xw _ hX
      have h_if_s : (rIdx.concat (QRegister.singleton flag) hif).DisjointWires rScr :=
        disjoint_concat_left hif
          (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
          (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
      have h_if_all : (rIdx.concat (QRegister.singleton flag) hif).DisjointWires (rScr.concat rCat hsc) :=
        disjoint_concat_right hsc h_if_s (disjoint_concat_left hif h_ic_cat hfc)
      have hcmp_cat : RealizesCatalyticSubroutine (rIdx.concat (QRegister.singleton flag) hif) rScr rCat
          hsc h_if_all (cmpLtConstUnitary w d)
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
      have hor_full := RealizesCatalyticSubroutine.ofEq (mul_assoc _ _ _)
        (RealizesCatalyticSubroutine.seq hcmp_cat (RealizesCatalyticSubroutine.seq hpk_cat hcmp_cat))
      have hor_props := oracle_conj_eq_on_flag w bCat d kInv hd_lt
      have hor_cat := dropCleanWire_exact rIdx flag rScr rCat hif hsc
          (disjoint_concat_right _ hic (disjoint_concat_right _ hia (disjoint_concat_right h_m_p h_ic_m h_ic_p)))
          (disjoint_concat_right _ hcf.symm (disjoint_concat_right _ haf.symm (disjoint_concat_right h_m_p hfm hfp)))
          h_ic_cat hfc h_if_all hscF hdisjF _ (aaOracleUnitary w bCat d kInv)
          hor_props.1 hor_props.2 hor_full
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
      have hmc_cat := RealizesCatalyticSubroutine.ofSubScratch
        (disjoint_concat_left _ h_aw_cat (disjoint_concat_left h_m_p h_m_cat h_cat_p.symm))
        hscF hdisjF
        (fun i ↦ Fin.addCases
          (fun a ↦ ⟨Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd (bCat + (bCat - 1)) ⟨a.val, by omega⟩)), by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
              QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl⟩)
          (fun p ↦ Fin.addCases
            (fun m0 ↦ ⟨Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w (Fin.castAdd (bCat - 1) m0))), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_left]⟩)
            (fun p0 ↦ ⟨Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w (Fin.natAdd bCat p0))), by
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_right,
                QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) p) i)
        hmc_raw
      have hdiff := RealizesCatalyticSubroutine.seq hH_cat
        (RealizesCatalyticSubroutine.seq hX_cat
          (RealizesCatalyticSubroutine.seq hmc_cat
            (RealizesCatalyticSubroutine.seq hX_cat hH_cat)))
      have hseq := RealizesCatalyticSubroutine.seq (hsc := hscF) (hdisj := hdisjF) hdiff
        (RealizesCatalyticSubroutine.seq (hsc := hscF) (hdisj := hdisjF) hor_cat hH_cat)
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
      rw [hP_eq] at hseq
      exact RealizesCatalyticSubroutine.ofEq (by dsimp only [Hw, Xw, kInv]; simp only [mul_assoc]) hseq

end QuantumComputation.THC
