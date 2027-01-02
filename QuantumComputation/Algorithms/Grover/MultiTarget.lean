/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputation.Algorithms.Grover.EarlyStoppingAnalysis
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.PowerLawCost

/-!
# Multi-target Grover search

Phase oracles for a marked set, closed-form amplitude evolution, while-program verification and
exact iteration costs, and universal 4-trial BBHT window-average failure and query-cost bounds.
-/

@[expose] public section

set_option autoImplicit false

open Operator ResourceCounting QProg QProg.Notation
open scoped Matrix NNReal QHLExpectation Real
open Store (Expr)

namespace Grover

variable {Var : Type} [DecidableEq Var] {n : ℕ}
local notation "d" => 2 ^ n

/-! ## Multi-target oracle, Grover operators, and closed-form amplitudes -/

/-- Phase flip on the marked basis states. -/
def multiOracleMatrix (marked : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i ↦ if i ∈ marked then -1 else 1)

@[simps]
noncomputable def multiOracleUnitary (marked : Finset (Fin d)) : Unitary d :=
  ⟨multiOracleMatrix marked, by
    rw [multiOracleMatrix, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    split <;> simp⟩

theorem diffuserUnitary_ne_multiOracleUnitary (hn : 1 ≤ n) (marked : Finset (Fin d)) :
    diffuserUnitary ≠ multiOracleUnitary marked := by
  intro h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := congr(($h).1 0 1)
  simp [diffuserUnitary_coe, multiOracleUnitary_coe, diffuserMatrix, multiOracleMatrix] at h

theorem hadamardUnitary_ne_multiOracleUnitary (hn : 1 ≤ n) (marked : Finset (Fin d)) :
    (hadamardUnitary : Unitary d) ≠ multiOracleUnitary marked := by
  intro h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := congr(($h).1 0 1)
  norm_num [hadamardUnitary_coe, multiOracleUnitary_coe, hadamardMatrix_zero_apply,
    multiOracleMatrix] at h

/-- One iteration, in forward matrix order. -/
noncomputable def multiGroverOperator (marked : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  diffuserMatrix * multiOracleMatrix marked

/-- Hadamard preparation followed by the specified number of iterations. -/
noncomputable def multiGroverMatrix (marked : Finset (Fin d)) : ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => hadamardMatrix n
  | k + 1 => diffuserMatrix * (multiOracleMatrix marked * multiGroverMatrix marked k)

/-- The state reached from the uniform superposition. -/
noncomputable def multiGroverState (marked : Finset (Fin d)) : ℕ → (Fin d → ℂ)
  | 0 => fun _ ↦ (1 / √d : ℝ)
  | k + 1 => diffuserMatrix *ᵥ multiOracleMatrix marked *ᵥ multiGroverState marked k

@[simp]
lemma multiGroverMatrix_eq_pow_mul_hadamard (marked : Finset (Fin d)) (k : ℕ) :
    multiGroverMatrix marked k = (multiGroverOperator marked) ^ k * hadamardMatrix n := by
  induction k with
  | zero => simp [multiGroverMatrix]
  | succ k ih =>
      rw [multiGroverMatrix, ih]
      simp only [multiGroverOperator, pow_succ']
      noncomm_ring

@[simp]
lemma multiGroverMatrix_apply_zero (marked : Finset (Fin d)) (k : ℕ) (i : Fin d) :
    multiGroverMatrix marked k i 0 = multiGroverState marked k i := by
  induction k generalizing i with
  | zero => simp [multiGroverMatrix, multiGroverState]
  | succ k ih =>
      simp only [multiGroverMatrix, multiGroverState, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp_rw [ih]

/-- The half-angle of the rotation in the marked/unmarked plane. -/
noncomputable def multiHalfAngle (t dim : ℕ) : ℝ := Real.arcsin (√((t : ℝ) / dim))

/-- Total success probability after `K` iterations. -/
noncomputable def p_succ_multi (K t dim : ℕ) : ℝ :=
  Real.sin ((2 * (K : ℝ) + 1) * multiHalfAngle t dim) ^ 2

lemma p_succ_multi_one (K dim : ℕ) : p_succ_multi K 1 dim = p_succ K dim := by
  simp [p_succ_multi, multiHalfAngle, p_succ_eq_sin_sq]

lemma p_succ_multi_nonneg (K t dim : ℕ) : 0 ≤ p_succ_multi K t dim := sq_nonneg _

lemma p_succ_multi_le_one (K t dim : ℕ) : p_succ_multi K t dim ≤ 1 := Real.sin_sq_le_one _

@[simp]
lemma p_succ_multi_zero (K dim : ℕ) : p_succ_multi K 0 dim = 0 := by
  simp [p_succ_multi, multiHalfAngle]

lemma p_succ_multi_self (K dim : ℕ) (hdim : 0 < dim) : p_succ_multi K dim dim = 1 := by
  have hd : (dim : ℝ) ≠ 0 := by exact_mod_cast hdim.ne'
  rw [p_succ_multi, multiHalfAngle, div_self hd, Real.sqrt_one, Real.arcsin_one,
    show (2 * (K : ℝ) + 1) * (π / 2) = (K : ℝ) * π + π / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ K with h | h <;> simp [h]

private lemma multiOracleMatrix_mulVec (marked : Finset (Fin d)) (v : Fin d → ℂ) (i : Fin d) :
    (multiOracleMatrix marked *ᵥ v) i = if i ∈ marked then -v i else v i := by
  simp [multiOracleMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- With no marked states, the state stays uniform. -/
theorem multiGroverState_apply_of_empty (k : ℕ) (i : Fin d) :
    multiGroverState (∅ : Finset (Fin d)) k i = (1 / √d : ℝ) := by
  induction k generalizing i with
  | zero => simp [multiGroverState]
  | succ k ih =>
      rw [multiGroverState, diffuserMatrix_mulVec]
      simp_rw [multiOracleMatrix_mulVec, Finset.notMem_empty, ite_false, ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by norm_num : (2 : ℕ) ≠ 0))
      push_cast
      field_simp
      ring

/-- When every state is marked, each iteration multiplies the uniform state by `-1`. -/
theorem multiGroverState_apply_of_univ (k : ℕ) (i : Fin d) :
    multiGroverState (Finset.univ : Finset (Fin d)) k i = ((-1 : ℝ) ^ k / √d : ℝ) := by
  induction k generalizing i with
  | zero => simp [multiGroverState]
  | succ k ih =>
      rw [multiGroverState, diffuserMatrix_mulVec]
      simp_rw [multiOracleMatrix_mulVec, Finset.mem_univ, ite_true, ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by norm_num : (2 : ℕ) ≠ 0))
      push_cast
      field_simp
      ring

/-- Closed-form uniform amplitudes on `marked` and `markedᶜ` when `0 < marked.card < 2 ^ n`. -/
theorem multiGroverState_apply (marked : Finset (Fin d)) (hpos : 0 < marked.card)
    (hlt : marked.card < d) (k : ℕ) (i : Fin d) :
    multiGroverState marked k i =
      if i ∈ marked then
        ((Real.sin ((2 * (k : ℝ) + 1) * multiHalfAngle marked.card d) /
          √(marked.card : ℝ) : ℝ) : ℂ)
      else
        ((Real.cos ((2 * (k : ℝ) + 1) * multiHalfAngle marked.card d) /
          √((d - marked.card : ℕ) : ℝ) : ℝ) : ℂ) := by
  set t := marked.card
  set θ := multiHalfAngle t d
  have hd_pos : (0 : ℝ) < d := by positivity
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast hpos
  have hdt_pos : (0 : ℝ) < ((d - t : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hlt)
  have hu0 : (0 : ℝ) ≤ (t : ℝ) / d := by positivity
  have hu1 : (t : ℝ) / d ≤ 1 := (div_le_one hd_pos).2 (by exact_mod_cast hlt.le)
  have hsqrt_t : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.2 ht_pos).ne'
  have hsqrt_dt : √((d - t : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdt_pos).ne'
  have hsqrt_d : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
  have hθ : θ = Real.arcsin (√((t : ℝ) / d)) := by simp [θ, multiHalfAngle]
  have hsin : Real.sin θ = √(t : ℝ) / √(d : ℝ) := by
    rw [hθ,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) / d)]) (Real.sqrt_le_one.2 hu1),
      Real.sqrt_div (by positivity)]
  have hcos : Real.cos θ = √((d - t : ℕ) : ℝ) / √(d : ℝ) := by
    rw [hθ, Real.cos_arcsin, Real.sq_sqrt hu0,
      show 1 - (t : ℝ) / d = ((d - t : ℕ) : ℝ) / d by
        rw [Nat.cast_sub hlt.le]; field_simp; push_cast; rfl,
      Real.sqrt_div (by positivity)]
  induction k generalizing i with
  | zero =>
      simp only [multiGroverState, Nat.cast_zero, mul_zero, zero_add, one_mul]
      split_ifs
      · norm_cast; rw [hsin]; push_cast; field_simp
      · norm_cast; rw [hcos]; push_cast; field_simp
  | succ k ih =>
      rw [multiGroverState, diffuserMatrix_mulVec]
      set s := Real.sin ((2 * (k : ℝ) + 1) * θ)
      set c := Real.cos ((2 * (k : ℝ) + 1) * θ)
      have hsum_real :
          -(t : ℝ) * (s / √(t : ℝ)) + ((d - t : ℕ) : ℝ) * (c / √((d - t : ℕ) : ℝ)) =
            √(d : ℝ) * Real.cos ((2 * (k : ℝ) + 2) * θ) := by
        have ht_eq : (t : ℝ) / √(t : ℝ) = √(t : ℝ) := Real.div_sqrt
        have hdt_eq : ((d - t : ℕ) : ℝ) / √((d - t : ℕ) : ℝ) = √((d - t : ℕ) : ℝ) := Real.div_sqrt
        have h1 : √(t : ℝ) = √(d : ℝ) * Real.sin θ := by rw [hsin]; field_simp
        have h2 : √((d - t : ℕ) : ℝ) = √(d : ℝ) * Real.cos θ := by rw [hcos]; field_simp
        have hadd : Real.cos ((2 * (k : ℝ) + 2) * θ) =
            c * Real.cos θ - s * Real.sin θ := by
          rw [show (2 * (k : ℝ) + 2) * θ = (2 * (k : ℝ) + 1) * θ + θ by ring, Real.cos_add]
        calc
          -(t : ℝ) * (s / √(t : ℝ)) + ((d - t : ℕ) : ℝ) * (c / √((d - t : ℕ) : ℝ))
              = -((t : ℝ) / √(t : ℝ)) * s + (((d - t : ℕ) : ℝ) / √((d - t : ℕ) : ℝ)) * c := by ring
          _ = -√(t : ℝ) * s + √((d - t : ℕ) : ℝ) * c := by rw [ht_eq, hdt_eq]
          _ = √(d : ℝ) * (c * Real.cos θ - s * Real.sin θ) := by rw [h1, h2]; ring
          _ = √(d : ℝ) * Real.cos ((2 * (k : ℝ) + 2) * θ) := by rw [hadd]
      have hsum :
          ∑ j : Fin d, (multiOracleMatrix marked *ᵥ multiGroverState marked k) j =
            ((√(d : ℝ) * Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) := by
        have hfun : ∀ j : Fin d,
            (multiOracleMatrix marked *ᵥ multiGroverState marked k) j =
              if j ∈ marked then -((s / √(t : ℝ) : ℝ) : ℂ)
              else ((c / √((d - t : ℕ) : ℝ) : ℝ) : ℂ) := by
          intro j
          rw [multiOracleMatrix_mulVec, ih j]
          split_ifs <;> rfl
        simp_rw [hfun]
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hcompl : (Finset.univ.filter fun j : Fin d ↦ j ∉ marked).card = d - t := by
          have : (Finset.univ.filter fun j : Fin d ↦ j ∉ marked) = markedᶜ := by
            ext j; simp
          rw [this, Finset.card_compl, Fintype.card_fin]
        rw [hcompl]
        have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hsum_real
        push_cast at hc ⊢
        simpa [t] using hc
      rw [hsum, multiOracleMatrix_mulVec, ih i]
      have h2d : (2 : ℝ) / d * (√(d : ℝ) * Real.cos ((2 * (k : ℝ) + 2) * θ)) =
          2 * Real.cos ((2 * (k : ℝ) + 2) * θ) / √(d : ℝ) := by
        have hsq : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd_pos.le
        field_simp
        rw [hsq]
      split_ifs with hi
      · have htrig :
            Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) =
              s + 2 * Real.cos ((2 * (k : ℝ) + 2) * θ) * Real.sin θ := by
          have ha := Real.sin_add ((2 * (k : ℝ) + 2) * θ) θ
          have hs := Real.sin_sub ((2 * (k : ℝ) + 2) * θ) θ
          have h1 : (2 * (k : ℝ) + 2) * θ + θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
            push_cast; ring
          have h2 : (2 * (k : ℝ) + 2) * θ - θ = (2 * (k : ℝ) + 1) * θ := by ring
          rw [h1] at ha; rw [h2] at hs
          linarith
        have hreal :
            (2 : ℝ) / d * (√(d : ℝ) * Real.cos ((2 * (k : ℝ) + 2) * θ)) - -(s / √(t : ℝ)) =
              Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / √(t : ℝ) := by
          rw [h2d, htrig, hsin]
          field_simp
          ring
        have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
        push_cast at hc ⊢
        simpa [sub_neg_eq_add] using hc
      · have htrig :
            Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) =
              2 * Real.cos ((2 * (k : ℝ) + 2) * θ) * Real.cos θ - c := by
          have ha := Real.cos_add ((2 * (k : ℝ) + 2) * θ) θ
          have hs := Real.cos_sub ((2 * (k : ℝ) + 2) * θ) θ
          have h1 : (2 * (k : ℝ) + 2) * θ + θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
            push_cast; ring
          have h2 : (2 * (k : ℝ) + 2) * θ - θ = (2 * (k : ℝ) + 1) * θ := by ring
          rw [h1] at ha; rw [h2] at hs
          linarith
        have hreal :
            (2 : ℝ) / d * (√(d : ℝ) * Real.cos ((2 * (k : ℝ) + 2) * θ)) -
                c / √((d - t : ℕ) : ℝ) =
              Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / √((d - t : ℕ) : ℝ) := by
          rw [h2d, htrig, hcos]
          field_simp
        have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
        push_cast at hc ⊢
        simpa using hc

/-- The `(0, 0)` entry of the conjugated projector onto any marked state `i` is
`p_succ_multi k marked.card d / marked.card`. -/
theorem multiGrover_entry_mem (marked : Finset (Fin d)) (k : ℕ) {i : Fin d} (hi : i ∈ marked) :
    ((multiGroverMatrix marked k)ᴴ * compProj i * multiGroverMatrix marked k) 0 0 =
      ((p_succ_multi k marked.card d / marked.card : ℝ) : ℂ) := by
  rw [conjTranspose_compProj_mul_apply, multiGroverMatrix_apply_zero]
  by_cases hlt : marked.card < d
  · have hpos : 0 < marked.card := Finset.card_pos.2 ⟨i, hi⟩
    rw [multiGroverState_apply marked hpos hlt k i, ite_eq_left hi,
      starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, p_succ_multi]
    norm_cast
    rw [← sq, div_pow, Real.sq_sqrt (by positivity)]
  · have hcard : marked.card = d := le_antisymm (by simpa using marked.card_le_univ) (not_lt.1 hlt)
    have huniv : marked = Finset.univ := Finset.eq_univ_of_card marked (by simpa using hcard)
    subst huniv
    have hd_pos : 0 < d := pow_pos (by norm_num) n
    rw [multiGroverState_apply_of_univ k i,
      starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
    simp only [Finset.card_univ, Fintype.card_fin, p_succ_multi_self k d hd_pos]
    norm_cast
    push_cast
    rw [← sq, div_pow, show ((-1 : ℝ) ^ k) ^ 2 = 1 by
      rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h],
      Real.sq_sqrt (by positivity)]

/-- The `(0, 0)` entry of the conjugated projector onto the full marked set is
`p_succ_multi k marked.card d`. -/
theorem multiGrover_total_entry (marked : Finset (Fin d)) (k : ℕ) :
    ((multiGroverMatrix marked k)ᴴ * (∑ i ∈ marked, compProj i) * multiGroverMatrix marked k) 0 0 =
      (p_succ_multi k marked.card d : ℂ) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  have hsum :
      ∑ i ∈ marked,
          ((multiGroverMatrix marked k)ᴴ * compProj i * multiGroverMatrix marked k) 0 0 =
        ∑ _i ∈ marked, ((p_succ_multi k marked.card d / marked.card : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i hi ↦ multiGrover_entry_mem marked k hi
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  by_cases h0 : marked.card = 0
  · simp [h0]
  · have hc : (marked.card : ℝ) ≠ 0 := by exact_mod_cast h0
    norm_cast
    exact mul_div_cancel₀ _ hc

/-! ## QHL program, exact verification, termination, and cost -/

/-- One oracle call, one diffuser, and a counter increment. -/
noncomputable def multiGroverStep (k : Var) (marked : Finset (Fin d)) : QProg Var d :=
  apply (multiOracleUnitary marked) ;;
  apply diffuserUnitary ;;
  k ≔ (fun σ ↦ σ k + 1)

/-- The bounded Grover loop. -/
noncomputable def multiGroverLoop (k : Var) (K : ℕ) (marked : Finset (Fin d)) : QProg Var d :=
  qwhile (fun σ ↦ σ k < K) loop (multiGroverStep k marked)

/-- Reset, prepare, iterate, and measure. -/
noncomputable def multiGroverAlgo (k res : Var) (K : ℕ) (marked : Finset (Fin d)) : QProg Var d :=
  qset ;;
  apply hadamardUnitary ;;
  k ≔ 0 ;;
  multiGroverLoop k K marked ;;
  res ≔ measure compMeasurement

/-- An oracle call followed by the diffuser conjugates the precondition of the rest of the program
by the Grover operator. -/
lemma wp_multiOracle_diffuser_seq (marked : Finset (Fin d)) (c : QProg Var d)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) :
    ((wp (apply (multiOracleUnitary marked) ;; apply diffuserUnitary ;; c) Θ) σ).1.mat =
      (multiGroverOperator marked)ᴴ * ((wp c Θ) σ).1.mat * multiGroverOperator marked := by
  simp only [wp, CQAssertion.qAssign_qAssign, CQAssertion.qAssign_apply_mat]
  rfl

/-- Propagating a store-independent postcondition matrix `Q` backwards through any unrolling of
the Grover loop with more than `r` steps, from a store whose counter is `r` iterations short of
`K`, conjugates `Q` by the `r`-th power of the Grover operator: the finite unrollings
stabilize. -/
lemma whileRecWP_multiGrover_const (k : Var) (marked : Finset (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℂ) (Φ : CQAssertion (Store Var) d)
    (hΦ : ∀ σ, (Φ σ).1.mat = Q) (K j r m : ℕ) (σ : Store Var)
    (hcount : σ k = ↑j) (hbound : j + r = K) (hm : r < m) :
    ((whileRecWP (wp (multiGroverStep k marked)) (fun τ ↦ τ k < K) m Φ) σ).1.mat =
      ((multiGroverOperator marked) ^ r)ᴴ * Q * (multiGroverOperator marked) ^ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  clear hm
  induction r generalizing K j m σ with
  | zero =>
      have hj : j = K := by omega
      rw [whileRecWP_succ_matrix, ite_eq_right (by simp [hcount, hj]), hΦ]
      simp
  | succ r ih =>
      have hlt : σ k < (K : ℤ) := by
        rw [hcount]
        exact Nat.cast_lt.mpr (by omega)
      have hstep (Θ : CQAssertion (Store Var) d) :
          ((wp (multiGroverStep k marked) Θ) σ).1.mat = (multiGroverOperator marked)ᴴ *
            (Θ (Store.subst σ k (fun τ => τ k + 1))).1.mat * multiGroverOperator marked :=
        wp_multiOracle_diffuser_seq marked _ Θ σ
      rw [show r + 1 + m + 1 = (r + m + 1) + 1 by omega, whileRecWP_succ_matrix,
        ite_eq_left hlt, hstep, ih (K := K) (j := j + 1) (m := m)
          (σ := Store.subst σ k (fun τ => τ k + 1))]
      · exact (Matrix.conjTranspose_pow_succ_mul_mul_pow_succ _ _ _).symm
      · simp [Store.subst, hcount]
      · omega

/-- After the counter reset `k ≔ 0`, the Grover loop conjugates a store-independent
postcondition matrix `Q` by the `K`-th power of the Grover operator. -/
lemma wp_multiGroverLoop_const (k : Var) (marked : Finset (Fin d)) (Q : Matrix (Fin d) (Fin d) ℂ)
    (Φ : CQAssertion (Store Var) d) (hΦ : ∀ σ, (Φ σ).1.mat = Q) (K : ℕ) (σ : Store Var) :
    ((wp (k ≔ (0 : Expr Var) ;; multiGroverLoop k K marked) Φ) σ).1.mat =
      ((multiGroverOperator marked) ^ K)ᴴ * Q * (multiGroverOperator marked) ^ K := by
  have hcount : Store.subst σ k (0 : Expr Var) k = ↑0 := by simp [Store.subst]
  have h (m : ℕ) (hm : K < m) :=
    whileRecWP_multiGrover_const k marked Q Φ hΦ K 0 K m _ hcount (by simp) hm
  change ((wp (.qWhile _ (multiGroverStep k marked)) Φ) (Store.subst σ k (0 : Expr Var))).1.mat = _
  rw [wp_qWhile_eq_of_stabilizes _ _ _ _
    (whileRecWP (wp (multiGroverStep k marked)) _ (K + 1) Φ
      (Store.subst σ k (0 : Expr Var))) (K + 1)
    fun m hm ↦ Subtype.ext (HermitianMat.ext ((h m (by omega)).trans (h (K + 1) (by omega)).symm))]
  exact h (K + 1) (by omega)

/-- Grover's preparation followed by `K` iterations turns a store-independent postcondition
matrix `Q` into the scalar `⟨ψ_K| Q |ψ_K⟩`, where `ψ_K` is the Grover state after `K`
iterations. -/
lemma wp_multiGroverPrep_const (k : Var) (marked : Finset (Fin d)) (Q : Matrix (Fin d) (Fin d) ℂ)
    (Φ : CQAssertion (Store Var) d) (hΦ : ∀ σ, (Φ σ).1.mat = Q) (K : ℕ) (σ : Store Var) :
    ((wp (qset ;; apply hadamardUnitary ;; k ≔ (0 : Expr Var) ;;
        multiGroverLoop k K marked) Φ) σ).1.mat =
      ((multiGroverMatrix marked K)ᴴ * Q * multiGroverMatrix marked K) 0 0 •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hH : ((wp (apply hadamardUnitary ;; k ≔ (0 : Expr Var) ;;
      multiGroverLoop k K marked) Φ) σ).1.mat =
        (multiGroverMatrix marked K)ᴴ * Q * multiGroverMatrix marked K := by
    refine (CQAssertion.qAssign_apply_mat hadamardUnitary _ σ).trans ?_
    rw [wp_multiGroverLoop_const k marked Q Φ hΦ, multiGroverMatrix_eq_pow_mul_hadamard,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, hadamardUnitary_coe]
  exact (CQAssertion.qSet_apply_mat _ σ).trans (by rw [hH])

private lemma wp_measure_single_mat (res : Var) (target : Fin d) (σ : Store Var) :
    (wp (res ≔ measure compMeasurement) (fun τ ↦ ⌜τ res = target.val⌝) σ).1.mat =
      compProj target := by
  simp [wp, Store.subst, Fin.val_inj, Observable.ofProp, apply_ite, compProj]

private lemma wp_measure_marked_mat (res : Var) (marked : Finset (Fin d)) (σ : Store Var) :
    (wp (res ≔ measure compMeasurement)
      (fun τ ↦ ⌜∃ x : Fin d, x ∈ marked ∧ τ res = x.val⌝) σ).1.mat =
        ∑ i ∈ marked, compProj i := by
  have heq (o : Fin d) : (∃ x : Fin d, x ∈ marked ∧ o.val = x.val) ↔ o ∈ marked := by
    constructor
    · rintro ⟨x, hx, hval⟩; exact Fin.ext hval ▸ hx
    · intro ho; exact ⟨o, ho, rfl⟩
  simp [wp, Store.subst, heq, Observable.ofProp, apply_ite, compProj, Finset.univ_inter]

/-- `multiGroverAlgo` measures any fixed marked state `i ∈ marked` with probability exactly
`p_succ_multi K marked.card d / marked.card`. -/
theorem wp_multiGroverAlgo_eq (k res : Var) (K : ℕ) (marked : Finset (Fin d))
    {i : Fin d} (hi : i ∈ marked) :
    wp (multiGroverAlgo k res K marked) (fun σ ↦ ⌜σ res = i.val⌝) =
      .ofProb (p_succ_multi K marked.card d / marked.card) := by
  have h0 : 0 ≤ p_succ_multi K marked.card d / marked.card := by
    have := p_succ_multi_nonneg K marked.card d
    positivity
  have h1 : p_succ_multi K marked.card d / marked.card ≤ 1 := by
    have hcard : (1 : ℝ) ≤ marked.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
    exact (div_le_one (by linarith)).2 ((p_succ_multi_le_one K marked.card d).trans hcard)
  funext σ
  refine Subtype.ext (HermitianMat.ext ?_)
  rw [show (wp (multiGroverAlgo k res K marked) (fun σ ↦ ⌜σ res = i.val⌝) σ).1.mat = _ from
      wp_multiGroverPrep_const k marked (compProj i) _
        (fun τ ↦ wp_measure_single_mat res i τ) K σ,
    multiGrover_entry_mem marked K hi, CQAssertion.ofProb_apply_of_bounds _ h0 h1 σ]
  ext a b
  simp [Complex.real_smul]

/-- `multiGroverAlgo` measures some marked state with probability exactly
`p_succ_multi K marked.card d`. -/
theorem wp_multiGroverAlgo (k res : Var) (K : ℕ) (marked : Finset (Fin d)) :
    wp (multiGroverAlgo k res K marked) (fun σ ↦ ⌜∃ x : Fin d, x ∈ marked ∧ σ res = x.val⌝) =
      .ofProb (p_succ_multi K marked.card d) := by
  funext σ
  refine Subtype.ext (HermitianMat.ext ?_)
  rw [show (wp (multiGroverAlgo k res K marked)
        (fun σ ↦ ⌜∃ x : Fin d, x ∈ marked ∧ σ res = x.val⌝) σ).1.mat = _ from
      wp_multiGroverPrep_const k marked (∑ i ∈ marked, compProj i) _
        (fun τ ↦ wp_measure_marked_mat res marked τ) K σ,
    multiGrover_total_entry marked K,
    CQAssertion.ofProb_apply_of_bounds _ (p_succ_multi_nonneg _ _ _) (p_succ_multi_le_one _ _ _) σ]
  simp

/-- The loop-continuation assertion of the Grover loop after `m` iterations is the identity on
stores whose counter is more than `m` iterations short of `K`, and zero otherwise. -/
private theorem whileActiveWP_multiGroverStep (k : Var) (K : ℕ) (marked : Finset (Fin d)) (m : ℕ)
    (σ : Store Var) :
    (whileActiveWP (wp (multiGroverStep k marked)) (fun σ ↦ σ k < K) m σ) =
      if σ k + m < K then 1 else 0 := by
  induction m generalizing σ with
  | zero =>
      by_cases h : σ k < K <;> simp [whileActiveWP, h]
  | succ m ih =>
      simp only [whileActiveWP]
      by_cases hg : σ k < K
      · rw [ite_eq_left hg, funext ih]
        simp only [multiGroverStep, wp, CQAssertion.qAssign_apply, CQAssertion.subst_apply]
        rw [show Store.subst σ k (fun τ ↦ τ k + 1) k + m = σ k + ↑(m + 1) by
          simp [Store.subst]; ring]
        split_ifs <;> simp
      · simp [hg]
        omega

/-- After the reset `k ≔ 0`, the mass entering iteration `m + 1` of the Grover loop is the whole
mass for `m < K` and zero afterwards. -/
private theorem trace_activeIter_multiGroverLoop (k : Var) (K : ℕ) (marked : Finset (Fin d)) (m : ℕ)
    (Δ : CQState (Store Var) d) :
    (activeIter (fun σ ↦ σ k < K) (multiGroverStep k marked) m
        (Δ.assign k 0)).trace =
      if m < K then Δ.trace else 0 := by
  have hwp : (whileActiveWP (wp (multiGroverStep k marked)) (fun σ ↦ σ k < K) m).subst k 0 =
      if m < K then ⊤ else ⊥ := by
    funext σ
    refine (whileActiveWP_multiGroverStep k K marked m _).trans ?_
    split_ifs <;> simp_all [Store.subst]
  ext
  rw [← expect_whileActiveWP, expect_assign, hwp]
  split_ifs <;> simp [expect_top]

/-- Starting from `k = 0`, the Grover loop runs exactly `K` iterations. -/
theorem expectedIterations_multiGroverLoop (k : Var) (K : ℕ) (marked : Finset (Fin d))
    (Δ : CQState (Store Var) d) :
    expectedIterations (fun σ ↦ σ k < K) (multiGroverStep k marked)
        (Δ.assign k (0 : Expr Var)) = Δ.trace * K := by
  rw [expectedIterations_eq_sum (K := K) (by simp [trace_activeIter_multiGroverLoop])]
  simp [trace_activeIter_multiGroverLoop, Finset.sum_ite_of_true, mul_comm]

/-- After the reset `k ≔ 0`, the Grover loop terminates. -/
theorem trace_multiGroverLoop (k : Var) (K : ℕ) (marked : Finset (Fin d))
    (Δ : CQState (Store Var) d) :
    ((interp (multiGroverLoop k K marked)).toStateFun
      (Δ.assign k 0)).trace = Δ.trace :=
  (trace_qWhile_of_expectedIterations_ne_top (body := multiGroverStep k marked)
    ((Lossless.qAssign _).seq ((Lossless.qAssign _).seq (Lossless.assign _ _)))
    (by rw [expectedIterations_multiGroverLoop]; finiteness)).trans (Δ.trace_assign k 0)

/-- `multiGroverAlgo` terminates from every input state. -/
theorem multiGroverAlgo_lossless (k res : Var) (K : ℕ) (marked : Finset (Fin d)) :
    (multiGroverAlgo k res K marked).Lossless :=
  .seq .qSet <| .seq (.qAssign _) <| .of_trace_eq fun Δ ↦
    (CQState.trace_qMeasurement_of_complete res compCompleteMeasurement _).trans
      (trace_multiGroverLoop k K marked Δ)

/-- One Grover iteration costs an oracle call, a diffuser and an assignment. -/
theorem expectedCost_multiGroverStep (model : CostModel d) (k : Var) (marked : Finset (Fin d))
    (Δ : CQState (Store Var) d) :
    expectedCost model (multiGroverStep k marked) Δ = Δ.trace *
      (model.unitaryCost (multiOracleUnitary marked) + model.unitaryCost diffuserUnitary +
        model.assignmentCost) := by
  simp only [multiGroverStep, expectedCost_qSeq, expectedCost_qAssign, expectedCost_assign,
    Lossless.qAssign _ |>.trace_eq]
  ring

/-- After the reset `k ≔ 0`, the Grover loop costs exactly `K` Grover iterations. -/
theorem expectedCost_multiGroverLoop (model : CostModel d) (k : Var) (K : ℕ)
    (marked : Finset (Fin d)) (Δ : CQState (Store Var) d) :
    expectedCost model (multiGroverLoop k K marked) (Δ.assign k 0) =
      Δ.trace * K * (model.unitaryCost (multiOracleUnitary marked) +
        model.unitaryCost diffuserUnitary + model.assignmentCost) := by
  rw [multiGroverLoop, expectedCost_qWhile_eq_mul (expectedCost_multiGroverStep model k marked),
    expectedIterations_multiGroverLoop]

/-- Expected cost of `multiGroverAlgo` in an arbitrary cost model: one reset, one Hadamard and one
assignment, exactly `K` Grover iterations, and one final measurement. -/
theorem expectedCost_multiGroverAlgo (model : CostModel d) (k res : Var) (K : ℕ)
    (marked : Finset (Fin d)) (Δ : CQState (Store Var) d) :
    expectedCost model (multiGroverAlgo k res K marked) Δ = Δ.trace *
      (model.resetCost + model.unitaryCost hadamardUnitary + model.assignmentCost +
        K * (model.unitaryCost (multiOracleUnitary marked) + model.unitaryCost diffuserUnitary +
          model.assignmentCost) + model.measurementCost compMeasurement) := by
  simp only [multiGroverAlgo, expectedCost_qSeq, expectedCost_qSet, expectedCost_qAssign,
    expectedCost_assign, expectedCost_qMeasure, interp_qSet, interp_qAssign, interp_assign,
    QMonad.Q.toStateFun_qSet, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_assign,
    trace_multiGroverLoop, expectedCost_multiGroverLoop, CQState.trace_qAssign, CQState.trace_qSet]
  ring

/-! ## Window-average failure probability, Chebyshev recurrence, and 4-trial BBHT bounds -/

/-- Average failure probability over a uniformly random iteration count `k ∈ {0, ..., M - 1}`. -/
noncomputable def avgFail (M t dim : ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, (1 - p_succ_multi k t dim)

lemma avgFail_nonneg (M t dim : ℕ) : 0 ≤ avgFail M t dim := by
  unfold avgFail
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  linarith [p_succ_multi_le_one k t dim]

lemma avgFail_le_one (M t dim : ℕ) : avgFail M t dim ≤ 1 := by
  unfold avgFail
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsum : ∑ k ∈ Finset.range M, (1 - p_succ_multi k t dim) ≤ (M : ℝ) := by
      calc ∑ k ∈ Finset.range M, (1 - p_succ_multi k t dim)
          ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [p_succ_multi_nonneg k t dim]
        _ = (M : ℝ) := by simp
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    calc (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, (1 - p_succ_multi k t dim)
        ≤ (M : ℝ)⁻¹ * (M : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hM'.ne'

lemma avgFail_one (t dim : ℕ) (ht : t ≤ dim) : avgFail 1 t dim = 1 - (t : ℝ) / dim := by
  have hu0 : (0 : ℝ) ≤ (t : ℝ) / dim := by positivity
  have hu1 : (t : ℝ) / dim ≤ 1 := by
    by_cases hd : dim = 0
    · subst hd; simp
    · exact (div_le_one (by positivity)).2 (by exact_mod_cast ht)
  simp only [avgFail, Nat.cast_one, inv_one, Finset.range_one, Finset.sum_singleton, one_mul,
    p_succ_multi, Nat.cast_zero, mul_zero, zero_add, multiHalfAngle]
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) / dim)]) (Real.sqrt_le_one.2 hu1),
    Real.sq_sqrt hu0]

lemma avgFail_self (M dim : ℕ) (hdim : 0 < dim) : avgFail M dim dim = 0 := by
  simp [avgFail, p_succ_multi_self _ dim hdim]

lemma sin_two_multiHalfAngle (t dim : ℕ) (ht : t ≤ dim) :
    Real.sin (2 * multiHalfAngle t dim) =
      2 * √((t : ℝ) / dim * (1 - (t : ℝ) / dim)) := by
  have hu0 : (0 : ℝ) ≤ (t : ℝ) / dim := by positivity
  have hu1 : (t : ℝ) / dim ≤ 1 := by
    by_cases hd : dim = 0
    · subst hd; simp
    · exact (div_le_one (by positivity)).2 (by exact_mod_cast ht)
  rw [Real.sin_two_mul, multiHalfAngle,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) / dim)]) (Real.sqrt_le_one.2 hu1),
    Real.cos_arcsin, Real.sq_sqrt hu0, mul_assoc, ← Real.sqrt_mul hu0]

private lemma sin_two_multiHalfAngle_pos {t dim : ℕ} (ht : 0 < t) (htd : t < dim) :
    0 < Real.sin (2 * multiHalfAngle t dim) := by
  rw [sin_two_multiHalfAngle t dim htd.le]
  have hd : (0 : ℝ) < dim := by exact_mod_cast (lt_trans ht htd)
  have hu0 : (0 : ℝ) < (t : ℝ) / dim := by positivity
  have hu1 : (t : ℝ) / dim < 1 := (div_lt_one hd).2 (by exact_mod_cast htd)
  exact mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hu0 (by linarith)))

/-- Exact telescoping identity for the window-average failure probability. -/
theorem avgFail_eq (M t dim : ℕ) (ht : 0 < t) (htd : t < dim) (hM : 1 ≤ M) :
    avgFail M t dim =
      1 / 2 + Real.sin (4 * (M : ℝ) * multiHalfAngle t dim) /
        (4 * (M : ℝ) * Real.sin (2 * multiHalfAngle t dim)) := by
  set θ := multiHalfAngle t dim
  have hsin_pos : 0 < Real.sin (2 * θ) := sin_two_multiHalfAngle_pos ht htd
  have htele : ∀ m : ℕ,
      2 * Real.sin (2 * θ) * ∑ k ∈ Finset.range m, (1 - p_succ_multi k t dim) =
        (m : ℝ) * Real.sin (2 * θ) + Real.sin (4 * (m : ℝ) * θ) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hp : 1 - p_succ_multi m t dim = (1 + Real.cos ((4 * (m : ℝ) + 2) * θ)) / 2 := by
          rw [p_succ_multi, show (4 * (m : ℝ) + 2) * θ = 2 * ((2 * (m : ℝ) + 1) * θ) by ring,
            Real.cos_two_mul_eq_one_sub]
          ring
        have hdiff :
            Real.sin (4 * ((m + 1 : ℕ) : ℝ) * θ) - Real.sin (4 * (m : ℝ) * θ) =
              2 * Real.sin (2 * θ) * Real.cos ((4 * (m : ℝ) + 2) * θ) := by
          have ha := Real.sin_add ((4 * (m : ℝ) + 2) * θ) (2 * θ)
          have hs := Real.sin_sub ((4 * (m : ℝ) + 2) * θ) (2 * θ)
          have h1 : (4 * (m : ℝ) + 2) * θ + 2 * θ = 4 * ((m + 1 : ℕ) : ℝ) * θ := by
            push_cast; ring
          have h2 : (4 * (m : ℝ) + 2) * θ - 2 * θ = 4 * (m : ℝ) * θ := by ring
          rw [h1] at ha; rw [h2] at hs
          linarith
        rw [hp]
        push_cast at hdiff ⊢
        linarith
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsin_ne : Real.sin (2 * θ) ≠ 0 := hsin_pos.ne'
  have hsum := htele M
  unfold avgFail
  field_simp
  rw [show (M : ℝ) * 4 * θ = 4 * (M : ℝ) * θ by ring]
  linarith

/-- Chebyshev bias `A_s = 2 (avgFail (2^s) t dim - 1/2) = sin(2^{s+2} θ) / (2^{s+1} sin 2θ)`. -/
noncomputable def avgFailChebA (t dim s : ℕ) : ℝ :=
  Real.sin ((2 ^ (s + 2) : ℕ) * multiHalfAngle t dim) /
    ((2 ^ (s + 1) : ℕ) * Real.sin (2 * multiHalfAngle t dim))

/-- Chebyshev cosine term `T_s = cos(2^{s+1} θ)`. -/
noncomputable def avgFailChebT (t dim s : ℕ) : ℝ :=
  Real.cos ((2 ^ (s + 1) : ℕ) * multiHalfAngle t dim)

theorem avgFail_two_pow_eq_cheb (t dim s : ℕ) (ht : 0 < t) (htd : t < dim) :
    avgFail (2 ^ s) t dim = (1 + avgFailChebA t dim s) / 2 := by
  rw [avgFail_eq (2 ^ s) t dim ht htd (Nat.one_le_two_pow)]
  simp only [avgFailChebA]
  have h1 : 4 * ((2 ^ s : ℕ) : ℝ) = ((2 ^ (s + 2) : ℕ) : ℝ) := by
    push_cast; ring
  have h2 : ((2 ^ (s + 2) : ℕ) : ℝ) = 2 * ((2 ^ (s + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [h1]
  rw [show ((2 ^ (s + 2) : ℕ) : ℝ) * Real.sin (2 * multiHalfAngle t dim) =
        2 * (((2 ^ (s + 1) : ℕ) : ℝ) * Real.sin (2 * multiHalfAngle t dim)) by
      rw [h2]; ring]
  ring

theorem avgFailCheb_zero (t dim : ℕ) (ht : 0 < t) (htd : t < dim) :
    avgFailChebA t dim 0 = avgFailChebT t dim 0 ∧
      avgFailChebT t dim 0 = 1 - 2 * (t : ℝ) / dim := by
  have hsin_ne : Real.sin (2 * multiHalfAngle t dim) ≠ 0 :=
    (sin_two_multiHalfAngle_pos ht htd).ne'
  have hu0 : (0 : ℝ) ≤ (t : ℝ) / dim := by positivity
  have hd : (0 : ℝ) < dim := by exact_mod_cast (lt_trans ht htd)
  have hu1 : (t : ℝ) / dim ≤ 1 := (div_le_one hd).2 (by exact_mod_cast htd.le)
  have hT : avgFailChebT t dim 0 = 1 - 2 * (t : ℝ) / dim := by
    simp only [avgFailChebT, zero_add, pow_one, Nat.cast_ofNat]
    rw [Real.cos_two_mul_eq_one_sub, multiHalfAngle,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) / dim)]) (Real.sqrt_le_one.2 hu1),
      Real.sq_sqrt hu0]
    ring
  refine ⟨?_, hT⟩
  simp only [avgFailChebA, avgFailChebT, zero_add]
  rw [show ((2 ^ 2 : ℕ) : ℝ) * multiHalfAngle t dim = 2 * (2 * multiHalfAngle t dim) by
        norm_num; ring,
    show ((2 ^ 1 : ℕ) : ℝ) = 2 by norm_num, Real.sin_two_mul]
  field_simp

theorem avgFailCheb_succ (t dim s : ℕ) :
    avgFailChebT t dim (s + 1) = 2 * avgFailChebT t dim s ^ 2 - 1 ∧
      avgFailChebA t dim (s + 1) = avgFailChebA t dim s * avgFailChebT t dim (s + 1) := by
  constructor
  · simp only [avgFailChebT]
    rw [show ((2 ^ (s + 1 + 1) : ℕ) : ℝ) * multiHalfAngle t dim =
          2 * (((2 ^ (s + 1) : ℕ) : ℝ) * multiHalfAngle t dim) by push_cast; ring,
      Real.cos_two_mul]
  · simp only [avgFailChebA, avgFailChebT]
    rw [show ((2 ^ (s + 1 + 2) : ℕ) : ℝ) * multiHalfAngle t dim =
          2 * (((2 ^ (s + 2) : ℕ) : ℝ) * multiHalfAngle t dim) by push_cast; ring,
      show ((2 ^ (s + 1 + 1) : ℕ) : ℝ) * multiHalfAngle t dim =
          ((2 ^ (s + 2) : ℕ) : ℝ) * multiHalfAngle t dim by rfl,
      show ((2 ^ (s + 1 + 1) : ℕ) : ℝ) = 2 * ((2 ^ (s + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.sin_two_mul]
    ring

/-- Once `M ≥ 1 / sin(2θ)`, the window-average failure probability is at most `3 / 4`. -/
theorem avgFail_le_three_fourths (M t dim : ℕ) (ht : 0 < t) (htd : t < dim)
    (hM : 1 / Real.sin (2 * multiHalfAngle t dim) ≤ (M : ℝ)) :
    avgFail M t dim ≤ 3 / 4 := by
  have hsin_pos : 0 < Real.sin (2 * multiHalfAngle t dim) := sin_two_multiHalfAngle_pos ht htd
  have hprod : 1 ≤ (M : ℝ) * Real.sin (2 * multiHalfAngle t dim) := by
    rwa [div_le_iff₀ hsin_pos] at hM
  have hM_ge : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by
      have hle : Real.sin (2 * multiHalfAngle t dim) ≤ 1 := Real.sin_le_one _
      nlinarith
    exact_mod_cast this
  rw [avgFail_eq M t dim ht htd hM_ge]
  have hdiv : Real.sin (4 * (M : ℝ) * multiHalfAngle t dim) /
      (4 * (M : ℝ) * Real.sin (2 * multiHalfAngle t dim)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.sin_le_one (4 * (M : ℝ) * multiHalfAngle t dim)]
  linarith

/-! ## Universal 4-trial BBHT bounds -/

/-- Stage failure probability after 4 independent random-count trials at window `2 ^ s`. -/
noncomputable def fourTrialStageFail (t dim s : ℕ) : ℝ :=
  (avgFail (2 ^ s) t dim) ^ 4

/-- Expected oracle calls inside stage `s` (mean `(2^s - 1)/2` per trial, up to 4 trials). -/
noncomputable def fourTrialStageCost (t dim s : ℕ) : ℝ :=
  (((2 ^ s : ℕ) : ℝ) - 1) / 2 * (∑ r ∈ Finset.range 4, (avgFail (2 ^ s) t dim) ^ r)

/-- Probability of failing all of the first `L` stages. -/
noncomputable def fourTrialPassFail (t dim L : ℕ) : ℝ :=
  ∏ s ∈ Finset.range L, fourTrialStageFail t dim s

/-- Expected oracle calls across the first `L` stages of one 4-trial pass. -/
noncomputable def fourTrialPassCost (t dim : ℕ) : ℕ → ℝ
  | 0 => 0
  | L + 1 => fourTrialPassCost t dim L + fourTrialPassFail t dim L * fourTrialStageCost t dim L

private lemma fourTrialStageFail_nonneg (t dim s : ℕ) : 0 ≤ fourTrialStageFail t dim s :=
  pow_nonneg (avgFail_nonneg _ _ _) 4

private lemma fourTrialStageFail_le_one (t dim s : ℕ) : fourTrialStageFail t dim s ≤ 1 :=
  pow_le_one₀ (avgFail_nonneg _ _ _) (avgFail_le_one _ _ _)

private lemma fourTrialStageCost_zero (t dim : ℕ) : fourTrialStageCost t dim 0 = 0 := by
  simp [fourTrialStageCost]

private lemma fourTrialStageCost_nonneg (t dim s : ℕ) : 0 ≤ fourTrialStageCost t dim s := by
  unfold fourTrialStageCost
  have h1 : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ s)
  exact mul_nonneg (by linarith) (Finset.sum_nonneg fun r _ ↦ pow_nonneg (avgFail_nonneg _ _ _) r)

private lemma fourTrialStageCost_le (t dim s : ℕ) :
    fourTrialStageCost t dim s ≤ 2 * (2 : ℝ) ^ s := by
  unfold fourTrialStageCost
  have hsum : ∑ r ∈ Finset.range 4, (avgFail (2 ^ s) t dim) ^ r ≤ 4 := by
    calc ∑ r ∈ Finset.range 4, (avgFail (2 ^ s) t dim) ^ r
        ≤ ∑ _r ∈ Finset.range 4, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ pow_le_one₀ (avgFail_nonneg _ _ _) (avgFail_le_one _ _ _)
      _ = 4 := by norm_num
  have hpow : (((2 ^ s : ℕ) : ℝ)) = (2 : ℝ) ^ s := by push_cast; rfl
  rw [hpow]
  have hpos : 0 ≤ ((2 : ℝ) ^ s - 1) / 2 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    linarith
  nlinarith

lemma fourTrialPassFail_nonneg (t dim L : ℕ) : 0 ≤ fourTrialPassFail t dim L :=
  Finset.prod_nonneg fun s _ ↦ fourTrialStageFail_nonneg t dim s

private lemma fourTrialPassFail_le_one (t dim L : ℕ) : fourTrialPassFail t dim L ≤ 1 := by
  induction L with
  | zero => simp [fourTrialPassFail]
  | succ L ih =>
      rw [fourTrialPassFail, Finset.prod_range_succ, ← fourTrialPassFail]
      exact (mul_le_of_le_one_right (fourTrialPassFail_nonneg t dim L)
        (fourTrialStageFail_le_one t dim L)).trans ih

private lemma fourTrialPassFail_antitone (t dim : ℕ) {a b : ℕ} (hab : a ≤ b) :
    fourTrialPassFail t dim b ≤ fourTrialPassFail t dim a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
      rw [fourTrialPassFail, Finset.prod_range_succ, ← fourTrialPassFail]
      exact (mul_le_of_le_one_right (fourTrialPassFail_nonneg t dim b)
        (fourTrialStageFail_le_one t dim b)).trans ih

private lemma fourTrialPassFail_add_le_pow {t dim s1 j : ℕ} (ht : 0 < t) (htd : t < dim)
    (hsin : 1 / Real.sin (2 * multiHalfAngle t dim) ≤ (2 : ℝ) ^ s1) :
    fourTrialPassFail t dim (s1 + j) ≤ fourTrialPassFail t dim s1 * (81 / 256 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show s1 + (j + 1) = (s1 + j) + 1 by omega, fourTrialPassFail, Finset.prod_range_succ,
        ← fourTrialPassFail, pow_succ, ← mul_assoc]
      have hpow : (2 : ℝ) ^ s1 ≤ ((2 ^ (s1 + j) : ℕ) : ℝ) := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right s1 j)
      have havg : avgFail (2 ^ (s1 + j)) t dim ≤ 3 / 4 :=
        avgFail_le_three_fourths (2 ^ (s1 + j)) t dim ht htd (hsin.trans hpow)
      have hstage : fourTrialStageFail t dim (s1 + j) ≤ 81 / 256 := by
        calc fourTrialStageFail t dim (s1 + j)
            = (avgFail (2 ^ (s1 + j)) t dim) ^ 4 := rfl
          _ ≤ (3 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (avgFail_nonneg _ _ _) havg 4
          _ = 81 / 256 := by norm_num
      exact mul_le_mul ih hstage (fourTrialStageFail_nonneg t dim (s1 + j))
        (mul_nonneg (fourTrialPassFail_nonneg t dim s1) (by positivity))

private lemma fourTrialPassCost_eq_sum (t dim L : ℕ) :
    fourTrialPassCost t dim L =
      ∑ s ∈ Finset.range L, fourTrialPassFail t dim s * fourTrialStageCost t dim s := by
  induction L with
  | zero => simp [fourTrialPassCost]
  | succ L ih => simp [fourTrialPassCost, ih, Finset.sum_range_succ]

lemma fourTrialPassCost_nonneg (t dim L : ℕ) : 0 ≤ fourTrialPassCost t dim L := by
  rw [fourTrialPassCost_eq_sum]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (fourTrialPassFail_nonneg t dim s) (fourTrialStageCost_nonneg t dim s)

private lemma exists_threshold_pow (t dim : ℕ) (hn : 1 ≤ n) (ht : 0 < t) (htd : t < dim)
    (hdim : dim = d) :
    ∃ s0 : ℕ, s0 ≤ (n + 1) / 2 ∧
      1 / Real.sin (2 * multiHalfAngle t dim) ≤ (2 : ℝ) ^ s0 ∧
      ∀ s : ℕ, s < s0 → (2 : ℝ) ^ s < 1 / Real.sin (2 * multiHalfAngle t dim) := by
  have hsin_pos : 0 < Real.sin (2 * multiHalfAngle t dim) := sin_two_multiHalfAngle_pos ht htd
  have hbound : 1 / Real.sin (2 * multiHalfAngle t dim) ≤ (2 : ℝ) ^ ((n + 1) / 2) := by
    subst hdim
    have hd_pos : (0 : ℝ) < d := by positivity
    have hprod_ge : (1 : ℝ) / (2 * d) ≤ (t : ℝ) / d * (1 - (t : ℝ) / d) := by
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hdt1 : (1 : ℝ) ≤ (d : ℝ) - t := by
        have : (t : ℝ) + 1 ≤ d := by exact_mod_cast (show t + 1 ≤ d from htd)
        linarith
      have h1 : (t : ℝ) * ((d : ℝ) - t) ≥ (d : ℝ) - 1 := by nlinarith
      have hd2 : (2 : ℝ) ≤ d := by
        exact_mod_cast
          (show 2 ≤ 2 ^ n from le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn))
      have h2 : (d : ℝ) ≤ 2 * ((t : ℝ) * ((d : ℝ) - t)) := by nlinarith
      have : (t : ℝ) / d * (1 - (t : ℝ) / d) = ((t : ℝ) * ((d : ℝ) - t)) / (d : ℝ) ^ 2 := by
        field_simp
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsin_ge : 1 / √(d : ℝ) ≤ Real.sin (2 * multiHalfAngle t d) := by
      rw [sin_two_multiHalfAngle t d htd.le]
      push_cast
      have hsqrt_le : √((1 : ℝ) / (2 * d)) ≤ √((t : ℝ) / d * (1 - (t : ℝ) / d)) :=
        Real.sqrt_le_sqrt hprod_ge
      have h2eq : 2 * √((1 : ℝ) / (2 * d)) = √(2 / (d : ℝ)) := by
        have h4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [show (2 : ℝ) / d = 4 * (1 / (2 * d)) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
      have h1le : 1 / √(d : ℝ) ≤ √(2 / (d : ℝ)) := by
        rw [show 1 / √(d : ℝ) = √((1 : ℝ) / d) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by gcongr; norm_num)
      linarith
    have hinv_le : 1 / Real.sin (2 * multiHalfAngle t d) ≤ √(d : ℝ) := by
      calc 1 / Real.sin (2 * multiHalfAngle t d)
          ≤ 1 / (1 / √(d : ℝ)) := by gcongr
        _ = √(d : ℝ) := by rw [one_div_one_div]
    have hpow_ge : √(d : ℝ) ≤ (2 : ℝ) ^ ((n + 1) / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul]
      have hexp : n ≤ ((n + 1) / 2) * 2 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
    exact hinv_le.trans hpow_ge
  classical
  have hex : ∃ s : ℕ, 1 / Real.sin (2 * multiHalfAngle t dim) ≤ (2 : ℝ) ^ s :=
    ⟨(n + 1) / 2, hbound⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hbound, Nat.find_spec hex, fun s hs ↦ ?_⟩
  exact lt_of_not_ge (Nat.find_min hex hs)

private lemma fourTrialPassCost_le_of_threshold {t dim L s1 : ℕ} {R : ℝ}
    (hR0 : 0 ≤ R) (hreach : ∀ s : ℕ, 1 ≤ s → fourTrialPassFail t dim s ≤ R)
    (hs1 : 1 ≤ s1) (ht : 0 < t) (htd : t < dim)
    (hsin : 1 / Real.sin (2 * multiHalfAngle t dim) ≤ (2 : ℝ) ^ s1) :
    fourTrialPassCost t dim L ≤ R * (2 * (2 : ℝ) ^ s1 * (175 / 47)) := by
  rw [fourTrialPassCost_eq_sum]
  have hpre :
      ∑ s ∈ Finset.range (min L s1), fourTrialPassFail t dim s * fourTrialStageCost t dim s ≤
        R * (2 * (2 : ℝ) ^ s1) := by
    calc ∑ s ∈ Finset.range (min L s1), fourTrialPassFail t dim s * fourTrialStageCost t dim s
        ≤ ∑ s ∈ Finset.range (min L s1), R * (2 * (2 : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · rw [fourTrialStageCost_zero, mul_zero]; positivity
          · exact mul_le_mul (hreach s hs) (fourTrialStageCost_le t dim s)
              (fourTrialStageCost_nonneg t dim s) hR0
      _ ≤ ∑ s ∈ Finset.range s1, R * (2 * (2 : ℝ) ^ s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right L s1))
            fun _ _ _ ↦ by positivity
      _ = R * (2 * ∑ s ∈ Finset.range s1, (2 : ℝ) ^ s) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ = R * (2 * ((2 : ℝ) ^ s1 - 1)) := by
          congr 2
          have := geom_sum_mul (2 : ℝ) s1
          linarith
      _ ≤ R * (2 * (2 : ℝ) ^ s1) := by nlinarith
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (81 / 128 : ℝ) ^ j ≤ 128 / 47 := by
    intro m
    have hmul := geom_sum_mul_neg (81 / 128 : ℝ) m
    have hnonneg : (0 : ℝ) ≤ (81 / 128 : ℝ) ^ m := by positivity
    linarith
  have hpost :
      ∑ j ∈ Finset.range (L - s1),
          fourTrialPassFail t dim (s1 + j) * fourTrialStageCost t dim (s1 + j) ≤
        R * (2 * (2 : ℝ) ^ s1 * (128 / 47)) := by
    calc ∑ j ∈ Finset.range (L - s1),
            fourTrialPassFail t dim (s1 + j) * fourTrialStageCost t dim (s1 + j)
        ≤ ∑ j ∈ Finset.range (L - s1),
            (R * (81 / 256 : ℝ) ^ j) * (2 * (2 : ℝ) ^ (s1 + j)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : fourTrialPassFail t dim (s1 + j) ≤ R * (81 / 256 : ℝ) ^ j :=
            (fourTrialPassFail_add_le_pow ht htd hsin).trans
              (mul_le_mul_of_nonneg_right (hreach s1 hs1) (by positivity))
          exact mul_le_mul h1 (fourTrialStageCost_le t dim (s1 + j))
            (fourTrialStageCost_nonneg t dim (s1 + j)) (by positivity)
      _ = R * (2 * (2 : ℝ) ^ s1) * ∑ j ∈ Finset.range (L - s1), (81 / 128 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add, show (81 / 128 : ℝ) ^ j = (81 / 256 : ℝ) ^ j * (2 : ℝ) ^ j by
            rw [← mul_pow]; norm_num]
          ring
      _ ≤ R * (2 * (2 : ℝ) ^ s1) * (128 / 47) := by
          gcongr; exact hgeom (L - s1)
      _ = R * (2 * (2 : ℝ) ^ s1 * (128 / 47)) := by ring
  by_cases hL : L ≤ s1
  · rw [min_eq_left hL] at hpre
    linarith [show 0 ≤ R * (2 * (2 : ℝ) ^ s1 * (128 / 47)) by positivity]
  · have hsplit :
        ∑ s ∈ Finset.range L, fourTrialPassFail t dim s * fourTrialStageCost t dim s =
          ∑ s ∈ Finset.range s1, fourTrialPassFail t dim s * fourTrialStageCost t dim s +
          ∑ j ∈ Finset.range (L - s1),
            fourTrialPassFail t dim (s1 + j) * fourTrialStageCost t dim (s1 + j) := by
      have h := Finset.sum_range_add
        (fun s ↦ fourTrialPassFail t dim s * fourTrialStageCost t dim s) s1 (L - s1)
      rwa [Nat.add_sub_of_le (not_le.1 hL).le] at h
    rw [min_eq_right (not_le.1 hL).le] at hpre
    linarith

/-- After `L = (n + 1) / 2 + 1` stages, a single 4-trial BBHT pass fails with probability
at most `81 / 256` for every `1 ≤ n` and `1 ≤ t ≤ 2 ^ n`. -/
theorem fourTrialPassFail_le (hn : 1 ≤ n) {t : ℕ} (ht : 1 ≤ t) (htd : t ≤ d) :
    fourTrialPassFail t d ((n + 1) / 2 + 1) ≤ 81 / 256 := by
  by_cases hlt : t < d
  · obtain ⟨s0, hs0_le, hsin, _⟩ := exists_threshold_pow (n := n) t d hn ht hlt rfl
    have h1 : fourTrialPassFail t d (s0 + 1) ≤ 81 / 256 := by
      have := fourTrialPassFail_add_le_pow (j := 1) ht hlt hsin
      calc fourTrialPassFail t d (s0 + 1)
          ≤ fourTrialPassFail t d s0 * (81 / 256 : ℝ) ^ 1 := this
        _ ≤ 1 * (81 / 256 : ℝ) := by
            rw [pow_one]
            gcongr; exact fourTrialPassFail_le_one t d s0
        _ = 81 / 256 := one_mul _
    exact (fourTrialPassFail_antitone t d (by omega : s0 + 1 ≤ (n + 1) / 2 + 1)).trans h1
  · have heq : t = d := le_antisymm htd (not_lt.1 hlt)
    subst heq
    have hd_pos : 0 < d := pow_pos (by norm_num) n
    have h0 : fourTrialPassFail d d ((n + 1) / 2 + 1) = 0 := by
      rw [fourTrialPassFail]
      exact Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 0 < (n + 1) / 2 + 1))
        (by simp [fourTrialStageFail, avgFail_self 1 d hd_pos])
    rw [h0]
    norm_num

/-- After `L = (n + 1) / 2 + 1` stages, a single 4-trial BBHT pass uses at most `16 √(2^n / t)`
expected oracle calls for every `1 ≤ n` and `1 ≤ t ≤ 2 ^ n`. -/
theorem fourTrialPassCost_le (hn : 1 ≤ n) {t : ℕ} (ht : 1 ≤ t) (htd : t ≤ d) :
    fourTrialPassCost t d ((n + 1) / 2 + 1) ≤ 16 * √((d : ℝ) / t) := by
  by_cases hlt : t < d
  · obtain ⟨s0, _, hsin0, hmin0⟩ := exists_threshold_pow (n := n) t d hn ht hlt rfl
    set s1 := max s0 1
    have hs1_ge : 1 ≤ s1 := le_max_right s0 1
    have hsin1 : 1 / Real.sin (2 * multiHalfAngle t d) ≤ (2 : ℝ) ^ s1 :=
      hsin0.trans (pow_le_pow_right₀ (by norm_num) (le_max_left s0 1))
    have hd_pos : (0 : ℝ) < d := by positivity
    have ht_pos : (0 : ℝ) < t := by positivity
    set u : ℝ := (t : ℝ) / d
    have hu0 : 0 < u := div_pos ht_pos hd_pos
    have hu1 : u < 1 := (div_lt_one hd_pos).2 (by exact_mod_cast hlt)
    have hsin_eq : Real.sin (2 * multiHalfAngle t d) = 2 * √(u * (1 - u)) := by
      simpa [u] using sin_two_multiHalfAngle t d hlt.le
    by_cases hhalf : 2 * t ≤ d
    · have hu_le : u ≤ 1 / 2 := by
        rw [show u = (t : ℝ) / d from rfl, div_le_div_iff₀ hd_pos (by norm_num)]
        have : (2 : ℝ) * t ≤ d := by exact_mod_cast hhalf
        linarith
      have hinv : 1 / Real.sin (2 * multiHalfAngle t d) ≤ √((d : ℝ) / (2 * t)) := by
        rw [hsin_eq]
        have hsqrt_ge : √(u / 2) ≤ √(u * (1 - u)) := Real.sqrt_le_sqrt (by nlinarith)
        have h2 : √(2 * u) ≤ 2 * √(u * (1 - u)) := by
          have : √(2 * u) = 2 * √(u / 2) := by
            have h4 : √(4 : ℝ) = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [show (2 : ℝ) * u = 4 * (u / 2) by ring,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
          linarith
        calc 1 / (2 * √(u * (1 - u)))
            ≤ 1 / √(2 * u) := by
              gcongr
          _ = √((d : ℝ) / (2 * t)) := by
              rw [show (2 : ℝ) * u = (2 * (t : ℝ)) / d by simp [u]; ring,
                Real.sqrt_div (by positivity), one_div_div, ← Real.sqrt_div hd_pos.le]
      have hpow_le : (2 : ℝ) ^ s1 ≤ √2 * √((d : ℝ) / t) := by
        rcases Nat.eq_zero_or_pos s0 with hs0 | hs0
        · rw [show s1 = 1 by simp [s1, hs0], pow_one]
          have hge : (2 : ℝ) ≤ (d : ℝ) / t := by
            rw [le_div_iff₀ ht_pos]; exact_mod_cast hhalf
          have hsqrt : √2 ≤ √((d : ℝ) / t) := Real.sqrt_le_sqrt hge
          calc (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt (by norm_num)).symm
            _ ≤ √2 * √((d : ℝ) / t) := by gcongr
        · have hs1_eq : s1 = s0 := max_eq_left hs0
          have hprev : (2 : ℝ) ^ (s0 - 1) < 1 / Real.sin (2 * multiHalfAngle t d) :=
            hmin0 (s0 - 1) (by omega)
          have hdouble : (2 : ℝ) ^ s1 = 2 * (2 : ℝ) ^ (s0 - 1) := by
            rw [hs1_eq]
            conv_lhs => rw [show s0 = (s0 - 1) + 1 by omega, pow_succ]
            ring
          rw [hdouble]
          have hmul : 2 * √((d : ℝ) / (2 * t)) = √2 * √((d : ℝ) / t) := by
            rw [show (d : ℝ) / (2 * t) = (d : ℝ) / t / 2 by ring,
              Real.sqrt_div (by positivity), ← mul_div_assoc]
            have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
            field_simp
            nlinarith
          linarith
      have hcost := fourTrialPassCost_le_of_threshold (L := (n + 1) / 2 + 1) (R := 1)
        zero_le_one (fun s _ ↦ fourTrialPassFail_le_one t d s) hs1_ge ht hlt hsin1
      have hconst : 2 * √2 * (175 / 47 : ℝ) ≤ 16 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc fourTrialPassCost t d ((n + 1) / 2 + 1)
          ≤ 1 * (2 * (2 : ℝ) ^ s1 * (175 / 47)) := hcost
        _ ≤ 2 * (√2 * √((d : ℝ) / t)) * (175 / 47) := by nlinarith
        _ = (2 * √2 * (175 / 47)) * √((d : ℝ) / t) := by ring
        _ ≤ 16 * √((d : ℝ) / t) := by gcongr
    · set v : ℝ := 1 - u
      have hv0 : 0 < v := by linarith
      have hv_lt : v < 1 / 2 := by
        have hgt : (d : ℝ) < 2 * t := by exact_mod_cast (not_le.1 hhalf)
        have : 1 / 2 < u := by
          rw [show u = (t : ℝ) / d from rfl, div_lt_div_iff₀ (by norm_num) hd_pos]
          linarith
        linarith
      have hinv : 1 / Real.sin (2 * multiHalfAngle t d) ≤ 1 / √(2 * v) := by
        rw [hsin_eq]
        have hsqrt_ge : √(v / 2) ≤ √(u * v) := Real.sqrt_le_sqrt (by nlinarith)
        have h2 : √(2 * v) ≤ 2 * √(u * v) := by
          have : √(2 * v) = 2 * √(v / 2) := by
            have h4 : √(4 : ℝ) = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [show (2 : ℝ) * v = 4 * (v / 2) by ring,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
          linarith
        exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) h2
      have hpow_le : (2 : ℝ) ^ s1 ≤ √2 / √v := by
        rcases Nat.eq_zero_or_pos s0 with hs0 | hs0
        · rw [show s1 = 1 by simp [s1, hs0], pow_one, le_div_iff₀ (Real.sqrt_pos.2 hv0)]
          have : √v ≤ √(1 / 2 : ℝ) := Real.sqrt_le_sqrt hv_lt.le
          have : 2 * √(1 / 2 : ℝ) = √2 := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
            have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
            field_simp
            linarith
          nlinarith
        · have hs1_eq : s1 = s0 := max_eq_left hs0
          have hprev : (2 : ℝ) ^ (s0 - 1) < 1 / Real.sin (2 * multiHalfAngle t d) :=
            hmin0 (s0 - 1) (by omega)
          have hdouble : (2 : ℝ) ^ s1 = 2 * (2 : ℝ) ^ (s0 - 1) := by
            rw [hs1_eq]
            conv_lhs => rw [show s0 = (s0 - 1) + 1 by omega, pow_succ]
            ring
          rw [hdouble]
          have hmul : 2 * (1 / √(2 * v)) = √2 / √v := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hv_ne : √v ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
            have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
            field_simp
            nlinarith
          linarith
      have hreach : ∀ s : ℕ, 1 ≤ s → fourTrialPassFail t d s ≤ v ^ 4 := by
        intro s hs
        calc fourTrialPassFail t d s
            ≤ fourTrialPassFail t d 1 := fourTrialPassFail_antitone t d hs
          _ = v ^ 4 := by
              simp [fourTrialPassFail, fourTrialStageFail, avgFail_one t d hlt.le, v, u]
      have hcost := fourTrialPassCost_le_of_threshold (L := (n + 1) / 2 + 1) (R := v ^ 4)
        (by positivity) hreach hs1_ge ht hlt hsin1
      have hv_bound : v ^ 4 / √v ≤ 1 / 8 := by
        have hsqrt_le : √v ≤ 1 := Real.sqrt_le_one.2 (by linarith)
        have hsq : √v * √v = v := Real.mul_self_sqrt hv0.le
        have h1 : v ^ 4 / √v = v ^ 3 * √v := by
          have hv_ne : √v ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
          field_simp
          nlinarith
        rw [h1]
        have hv3 : v ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hv0.le hv_lt.le 3
        nlinarith [Real.sqrt_nonneg v]
      have hconst : 2 * √2 * (175 / 47 : ℝ) * (1 / 8) ≤ 16 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hsqrt_ge_one : (1 : ℝ) ≤ √((d : ℝ) / t) :=
        Real.one_le_sqrt.2 ((one_le_div ht_pos).2 (by exact_mod_cast hlt.le))
      calc fourTrialPassCost t d ((n + 1) / 2 + 1)
          ≤ v ^ 4 * (2 * (2 : ℝ) ^ s1 * (175 / 47)) := hcost
        _ ≤ v ^ 4 * (2 * (√2 / √v) * (175 / 47)) := by gcongr
        _ = (2 * √2 * (175 / 47)) * (v ^ 4 / √v) := by ring
        _ ≤ (2 * √2 * (175 / 47)) * (1 / 8) := by gcongr
        _ ≤ 16 := hconst
        _ ≤ 16 * √((d : ℝ) / t) := by linarith
  · have heq : t = d := le_antisymm htd (not_lt.1 hlt)
    subst heq
    have hd_pos : 0 < d := pow_pos (by norm_num) n
    have hzero : fourTrialPassCost d d ((n + 1) / 2 + 1) = 0 := by
      rw [fourTrialPassCost_eq_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [fourTrialStageCost_zero, mul_zero]
      · have : fourTrialPassFail d d s = 0 := by
          rw [fourTrialPassFail]
          exact Finset.prod_eq_zero (Finset.mem_range.2 hs)
            (by simp [fourTrialStageFail, avgFail_self 1 d hd_pos])
        rw [this, zero_mul]
    rw [hzero]
    positivity

/-- Repeating the `L`-stage 4-trial BBHT pass (`L = (n + 1) / 2 + 1`) until success uses at most
`24 √(2^n / t)` expected oracle calls for every `1 ≤ n` and `1 ≤ t ≤ 2 ^ n`. -/
theorem fourTrialRepeatCost_le (hn : 1 ≤ n) {t : ℕ} (ht : 1 ≤ t) (htd : t ≤ d) :
    fourTrialPassCost t d ((n + 1) / 2 + 1) /
      (1 - fourTrialPassFail t d ((n + 1) / 2 + 1)) ≤ 24 * √((d : ℝ) / t) := by
  have hfail := fourTrialPassFail_le hn ht htd
  have hcost := fourTrialPassCost_le hn ht htd
  have hden : (175 / 256 : ℝ) ≤ 1 - fourTrialPassFail t d ((n + 1) / 2 + 1) := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg ((d : ℝ) / t)]

end Grover
