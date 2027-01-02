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

public import QuantumComputation.Algorithms.Grover.MultiTarget
import QuantumComputation.Maths.Tsum

/-!
# Dürr–Høyer quantum minimum finding

Full `QProg` formalization of Dürr–Høyer minimum finding for arbitrary functions
`f : Fin (2 ^ n) → ℤ` (with arbitrary ties) and every `n ≥ 1`.

* `smallerSet`, `isMin`, and the threshold oracle cost model `thresholdOracleCalls`.
* `bbhtPass`: unrolled 4-trial BBHT stages `s = 0, …, (n + 1) / 2` with exact uniform window
  sampling `r % 2 ^ s` (no modulo bias since `s ≤ n`), exact exit-state uniformity
  (`wp_bbhtPass_eq`), exact oracle cost matching `fourTrialPassCost` (`expectedCost_bbhtPass`), and
  preservation of minimizers (`wp_bbhtPass_isMin`).
* `idealDurrHoyer`: ideal loop terminating once a minimizer is found, proved lossless and bounded
  in expectation by `48 √(2 ^ n)` threshold oracle queries via the telescoping rank potential.
* `durrHoyer`: actual budgeted algorithm with NO `isMin` in any guard (terminating solely on the
  query counter `q < Q_max n` with `Q_max n = ⌈96 √(2 ^ n)⌉`), proved:
  - `durrHoyer_lossless`: terminates with probability `1`;
  - `durrHoyer_oracleCalls_le`: deterministic `CostBound` of
    `Q_max n + 4 (2 ^ (S + 1) - 1) ≤ 113 √N`;
  - `durrHoyer_powerLawCost`: `PowerLawCost` bound `113 · N^(1/2)`;
  - `durrHoyer_correct`: returns a global minimizer with probability at least `1 / 2`.
-/

@[expose] public section

set_option autoImplicit false

open Operator ResourceCounting QProg
open scoped Matrix ComplexOrder MatrixOrder NNReal ENNReal QHLExpectation Real InnerProductSpace
open Store (Expr)

namespace Grover

/-! ## Threshold sets, minimizers, and oracle cost model -/

section Setup

variable {n : ℕ}
local notation "d" => 2 ^ n

/-- The set of indices where `f` takes a value strictly smaller than `f y`. -/
def smallerSet (f : Fin d → ℤ) (y : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun x ↦ f x < f y)

/-- `x` is a global minimizer of `f`. -/
def isMin (f : Fin d → ℤ) (x : Fin d) : Prop :=
  ∀ y : Fin d, f x ≤ f y

instance instDecidableIsMin (f : Fin d → ℤ) (x : Fin d) : Decidable (isMin f x) :=
  inferInstanceAs (Decidable (∀ y : Fin d, f x ≤ f y))

lemma smallerSet_eq_empty_iff (f : Fin d → ℤ) (y : Fin d) :
    smallerSet f y = ∅ ↔ isMin f y := by
  simp [smallerSet, isMin, Finset.eq_empty_iff_forall_notMem]

lemma not_mem_smallerSet_self (f : Fin d → ℤ) (y : Fin d) : y ∉ smallerSet f y := by
  simp [smallerSet]

lemma smallerSet_card_lt (f : Fin d → ℤ) (y : Fin d) : (smallerSet f y).card < d := by
  have h : (smallerSet f y).card < (Finset.univ : Finset (Fin d)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦
      not_mem_smallerSet_self f y (h ▸ Finset.mem_univ y))
  simpa using h

lemma smallerSet_ssubset_of_lt (f : Fin d → ℤ) {x y : Fin d} (h : f x < f y) :
    smallerSet f x ⊂ smallerSet f y := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
  · simp only [smallerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  · have hx : x ∈ smallerSet f y := by simp [smallerSet, h]
    exact not_mem_smallerSet_self f x (heq ▸ hx)

lemma smallerSet_card_lt_of_lt (f : Fin d → ℤ) {x y : Fin d} (h : f x < f y) :
    (smallerSet f x).card < (smallerSet f y).card :=
  Finset.card_lt_card (smallerSet_ssubset_of_lt f h)

/-- Cost model charging `1` for each threshold oracle `multiOracleUnitary (smallerSet f y)` and
`0` for all other operations. -/
noncomputable def thresholdOracleCalls (f : Fin d → ℤ) : CostModel d := by
  classical
  exact {
    assignmentCost := 0
    measurementCost := fun _ ↦ 0
    resetCost := 0
    unitaryCost := fun U ↦ if ∃ y : Fin d, U = multiOracleUnitary (smallerSet f y) then 1 else 0
  }

@[simp] theorem thresholdOracleCalls_assignmentCost (f : Fin d → ℤ) :
    (thresholdOracleCalls f).assignmentCost = 0 := rfl

@[simp] theorem thresholdOracleCalls_measurementCost {outcomes : ℕ} (f : Fin d → ℤ)
    (measurement : Measurement d outcomes) :
    (thresholdOracleCalls f).measurementCost measurement = 0 := rfl

@[simp] theorem thresholdOracleCalls_resetCost (f : Fin d → ℤ) :
    (thresholdOracleCalls f).resetCost = 0 := rfl

@[simp] theorem thresholdOracleCalls_multiOracleUnitary (f : Fin d → ℤ) (y : Fin d) :
    (thresholdOracleCalls f).unitaryCost (multiOracleUnitary (smallerSet f y)) = 1 := by
  classical
  exact ite_eq_left ⟨y, rfl⟩

theorem thresholdOracleCalls_diffuser_eq_zero (hn : 1 ≤ n) (f : Fin d → ℤ) :
    (thresholdOracleCalls f).unitaryCost diffuserUnitary = 0 := by
  classical
  refine ite_eq_right ?_
  rintro ⟨y, hy⟩
  exact diffuserUnitary_ne_multiOracleUnitary hn (smallerSet f y) hy

theorem thresholdOracleCalls_hadamard_eq_zero (hn : 1 ≤ n) (f : Fin d → ℤ) :
    (thresholdOracleCalls f).unitaryCost hadamardUnitary = 0 := by
  classical
  refine ite_eq_right ?_
  rintro ⟨y, hy⟩
  exact hadamardUnitary_ne_multiOracleUnitary hn (smallerSet f y) hy

end Setup

/-! ## Classical variables and finite `qIf` dispatch helpers -/

/-- Classical variables used by Dürr–Høyer minimum finding. The variable `r` holds the sampled
random window index before dispatch and is reused as the Grover loop counter inside each branch;
`cand` holds the Grover measurement outcome. -/
inductive DurrHoyerVar
  | best
  | cand
  | r
  | improved
  | q
  deriving DecidableEq

instance : Fintype DurrHoyerVar :=
  ⟨{.best, .cand, .r, .improved, .q}, fun x ↦ by cases x <;> simp⟩

section Dispatch

open QProg.Notation

variable {Var : Type} [DecidableEq Var] {n : ℕ}
local notation "d" => 2 ^ n

/-- Finite classical dispatch matching `e σ = key a` for `a ∈ l`, falling back to `skip`. -/
noncomputable def dispatchList {α : Type} (e : Expr Var) (key : α → ℤ)
    (prog : α → QProg Var d) : List α → QProg Var d
  | [] => skip
  | a :: rest => qif (fun σ ↦ e σ = key a) then prog a else dispatchList e key prog rest

/-- Finite classical dispatch over `m : Fin N` keyed on `e σ = m.val`, falling back to `skip`. -/
noncomputable def dispatchFin (N : ℕ) (e : Expr Var) (prog : Fin N → QProg Var d) : QProg Var d :=
  dispatchList e (fun m : Fin N ↦ (m.val : ℤ)) prog (List.finRange N)

private lemma fin_val_int_injective (N : ℕ) :
    Function.Injective (fun m : Fin N ↦ (m.val : ℤ)) := fun _ _ h ↦
  Fin.ext (Int.ofNat.inj h)

private lemma dispatchList_lossless {α : Type} (e : Expr Var) (key : α → ℤ)
    (prog : α → QProg Var d) (l : List α) (h : ∀ a ∈ l, (prog a).Lossless) :
    (dispatchList e key prog l).Lossless := by
  induction l with
  | nil => exact .skip
  | cons a rest ih =>
      exact .qIf _ (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma dispatchFin_lossless (N : ℕ) (e : Expr Var) (prog : Fin N → QProg Var d)
    (h : ∀ m : Fin N, (prog m).Lossless) :
    (dispatchFin N e prog).Lossless :=
  dispatchList_lossless e _ prog _ fun m _ ↦ h m

private lemma wp_dispatchList_mem {α : Type} (e : Expr Var) (key : α → ℤ)
    (hkey : Function.Injective key) (prog : α → QProg Var d) (l : List α) {a : α} (ha : a ∈ l)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) (he : e σ = key a) :
    wp (dispatchList e key prog l) Θ σ = wp (prog a) Θ σ := by
  induction l with
  | nil => cases ha
  | cons head tail ih =>
      simp only [dispatchList, wp_qIf]
      by_cases hhead : a = head
      · subst hhead; simp [he]
      · have hne : e σ ≠ key head := by rw [he]; exact fun h ↦ hhead (hkey h)
        simp only [hne, ↓reduceIte]
        exact ih (List.mem_of_ne_of_mem hhead ha)

private lemma wp_dispatchList_not_mem {α : Type} (e : Expr Var) (key : α → ℤ)
    (prog : α → QProg Var d) (l : List α)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) (hnot : ∀ a ∈ l, e σ ≠ key a) :
    wp (dispatchList e key prog l) Θ σ = Θ σ := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
      simp only [dispatchList, wp_qIf, hnot head List.mem_cons_self, ↓reduceIte]
      exact ih fun a ha ↦ hnot a (List.mem_cons_of_mem head ha)

private lemma wp_dispatchFin_eq (N : ℕ) (e : Expr Var) (prog : Fin N → QProg Var d) (m : Fin N)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) (he : e σ = (m.val : ℤ)) :
    wp (dispatchFin N e prog) Θ σ = wp (prog m) Θ σ :=
  wp_dispatchList_mem e _ (fin_val_int_injective N) prog (List.finRange N) (List.mem_finRange m)
    Θ σ he

private lemma wp_dispatchFin_not_mem (N : ℕ) (e : Expr Var) (prog : Fin N → QProg Var d)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) (hnot : ∀ m : Fin N, e σ ≠ (m.val : ℤ)) :
    wp (dispatchFin N e prog) Θ σ = Θ σ :=
  wp_dispatchList_not_mem e _ prog (List.finRange N) Θ σ fun m _ ↦ hnot m

end Dispatch

private lemma restrict_restrict_of_imp {State : Type*} {d : ℕ}
    (p q : State → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ σ, q σ → p σ)
    (Δ : CQState State d) :
    (Δ.restrict p).restrict q = Δ.restrict q := by
  refine Subtype.ext <| funext fun σ ↦ ?_
  by_cases hq : q σ
  · simp [hq, h σ hq]
  · simp [hq]

private lemma expectedCost_dispatchFin_eq_sum {Var : Type} [DecidableEq Var] {n : ℕ}
    (model : CostModel (2 ^ n)) (N : ℕ) (e : Expr Var) (prog : Fin N → QProg Var (2 ^ n))
    (Δ : CQState (Store Var) (2 ^ n)) :
    expectedCost model (dispatchFin N e prog) Δ =
      ∑ m : Fin N, expectedCost model (prog m) (Δ.restrict fun σ ↦ e σ = (m.val : ℤ)) := by
  have haux : ∀ (l : List (Fin N)), l.Nodup → ∀ (Δ : CQState (Store Var) (2 ^ n)),
      expectedCost model (dispatchList e (fun m : Fin N ↦ (m.val : ℤ)) prog l) Δ =
        ∑ m ∈ l.toFinset, expectedCost model (prog m) (Δ.restrict fun σ ↦ e σ = (m.val : ℤ)) := by
    intro l hl
    induction l with
    | nil => intro Δ; simp [dispatchList]
    | cons a rest ih =>
        intro Δ
        have ⟨ha_not, hrest⟩ := List.nodup_cons.mp hl
        simp only [dispatchList, expectedCost_qIf, ih hrest, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using ha_not)]
        congr 1
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hba : b ≠ a := fun h ↦ ha_not (h ▸ List.mem_toFinset.mp hb)
        rw [restrict_restrict_of_imp _ _ fun σ hσ ↦ by
          rw [hσ]; exact fun heq ↦ hba (fin_val_int_injective N heq)]
  rw [dispatchFin, haux (List.finRange N) (List.nodup_finRange N)]
  congr 1
  ext m
  simp

/-! ## Helper lemmas on states, expectations, and uniform sampling -/

section Helpers

variable {n : ℕ}
local notation "d" => 2 ^ n

private lemma pdo_eq_zero_of_trace_eq_zero {d' : ℕ} (ρ : 𝒟 (Fin d')) (h : ρ.trace = 0) :
    ρ = 0 :=
  PartialDensityOperator.trace_eq_zero.mp h

private lemma support_of_wp_eq_top {Var : Type} [DecidableEq Var] (c : QProg Var d)
    (P : Store Var → Prop) (Δ : CQState (Store Var) d)
    (hwp : ∀ σ, Δ σ ≠ 0 → wp c (fun τ ↦ ⌜P τ⌝) σ = ⊤) :
    ∀ τ, ((interp c).toStateFun Δ) τ ≠ 0 → P τ := by
  classical
  set Δ' := (interp c).toStateFun Δ
  have hexp : 𝔼[Δ' ⊨ fun τ ↦ ⌜P τ⌝] = Δ.trace := by
    rw [← expect_wp, expect_eq_tsum, CQState.coe_trace_eq_tsum]
    refine tsum_congr fun σ ↦ ?_
    by_cases hσ : Δ σ = 0
    · simp [hσ]
    · simp [hwp σ hσ]
  rw [expect_ofProp] at hexp
  have hpart := Δ'.trace_restrict_add_trace_restrict_not P
  have hle : Δ'.trace ≤ Δ.trace := (interp c).trace_toStateFun_le Δ
  have hnot0 : (Δ'.restrict (¬ P ·)).trace = 0 := by
    have htr : (Δ'.restrict P).trace = Δ.trace := NNReal.coe_inj.mp hexp
    have hsub : Δ.trace + (Δ'.restrict (¬ P ·)).trace ≤ Δ.trace + 0 := by
      calc Δ.trace + (Δ'.restrict (¬ P ·)).trace
          = (Δ'.restrict P).trace + (Δ'.restrict (¬ P ·)).trace := by rw [htr]
        _ = Δ'.trace := hpart
        _ ≤ Δ.trace := hle
        _ = Δ.trace + 0 := (add_zero _).symm
    exact le_antisymm (le_of_add_le_add_left hsub) zero_le
  intro τ hτ
  by_contra hP
  have hleτ : (Δ' τ).trace ≤ (Δ'.restrict (¬ P ·)).trace := by
    have := (Δ'.restrict (¬ P ·)).trace_apply_le_trace τ
    simpa [hP] using this
  exact hτ (pdo_eq_zero_of_trace_eq_zero (Δ' τ) (le_antisymm (hleτ.trans_eq hnot0) zero_le))

private lemma obs_le_of_forall_inner_le {d' : ℕ} (O₁ O₂ : Observable (Fin d'))
    (h : ∀ ρ : 𝒟 (Fin d'), ⟪O₁.1, ρ.1⟫_ℝ ≤ ⟪O₂.1, ρ.1⟫_ℝ) : O₁ ≤ O₂ := by
  rw [Subtype.mk_le_mk, ← sub_nonneg]
  by_contra hnot
  have hpos : ¬ ∀ v : Fin d' → ℂ, 0 ≤ star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v) := fun hpsd ↦
    hnot (HermitianMat.zero_le_iff.mpr
      (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨(O₂.1 - O₁.1).2, hpsd⟩))
  push Not at hpos
  obtain ⟨v, hv⟩ := hpos
  have hv0 : v ≠ 0 := fun hz ↦ by
    rw [hz, star_zero, zero_dotProduct] at hv
    exact hv le_rfl
  have hnorm : 0 < ∑ i : Fin d', ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun x ↦ ‖v x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  set S : ℝ := ∑ i : Fin d', ‖v i‖ ^ 2
  set s : ℝ := √S
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm
  have hs_sq : s * s = S := Real.mul_self_sqrt hnorm.le
  let w : Fin d' → ℂ := ((s : ℂ)⁻¹) • v
  let M : Matrix (Fin d') (Fin d') ℂ := Matrix.vecMulVec w (star w)
  have hM_psd : M.PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hs_inv_sq : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ = (S : ℂ)⁻¹ := by
    rw [← mul_inv]; norm_cast; rw [hs_sq]
  have hM_tr : M.trace = 1 := by
    simp only [M, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, w,
      Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hterm (i : Fin d') :
        (s : ℂ)⁻¹ * v i * ((s : ℂ)⁻¹ * (starRingEnd ℂ) (v i)) = ((‖v i‖ ^ 2 / S : ℝ) : ℂ) := by
      have hsq : v i * (starRingEnd ℂ) (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (s : ℂ)⁻¹ * v i * ((s : ℂ)⁻¹ * (starRingEnd ℂ) (v i))
          = (v i * (starRingEnd ℂ) (v i)) * ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) := by ring
        _ = ((‖v i‖ ^ 2 : ℝ) : ℂ) * (S : ℂ)⁻¹ := by rw [hsq, hs_inv_sq]
        _ = ((‖v i‖ ^ 2 / S : ℝ) : ℂ) := by push_cast; ring
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    rw [show (∑ i : Fin d', ((‖v i‖ ^ 2 / S : ℝ) : ℂ)) =
        ((∑ i : Fin d', ‖v i‖ ^ 2 / S : ℝ) : ℂ) by push_cast; rfl,
      ← Finset.sum_div, div_self hnorm.ne', Complex.ofReal_one]
  let ρ : 𝒟 (Fin d') := ⟨⟨M, hM_psd.1⟩,
    HermitianMat.zero_le_iff.mpr hM_psd,
    show M.trace.re ≤ 1 by rw [hM_tr]; norm_num⟩
  have hsub : 0 ≤ ⟪O₂.1 - O₁.1, ρ.1⟫_ℝ := by rw [inner_sub_left]; linarith [h ρ]
  rw [HermitianMat.inner_eq_re_trace] at hsub
  have htr_val : ((O₂.1 - O₁.1).mat * ρ.1.mat).trace = star w ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ w) := by
    change ((O₂.1 - O₁.1).mat * M).trace = star w ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ w)
    simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.star_apply]; ring
  have hscale : star w ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ w) =
      ((S⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v)) := by
    have hsw : star w = ((s : ℂ)⁻¹) • star v := by
      funext i; simp [w]
    rw [hsw, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hs_inv_sq, Complex.ofReal_inv]
  rw [htr_val, hscale] at hsub
  change 0 ≤ (((S⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v))).re at hsub
  rw [Complex.re_ofReal_mul] at hsub
  have hv_re : (star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v)).re < 0 := by
    by_contra hge
    push Not at hge
    have hself : star (star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v)) =
        star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v) := by
      have hH : ((O₂.1 - O₁.1).mat)ᴴ = (O₂.1 - O₁.1).mat := (O₂.1 - O₁.1).2
      have hswap (i j : Fin d') :
          (starRingEnd ℂ) ((O₂.1 - O₁.1).mat i j) = (O₂.1 - O₁.1).mat j i := by
        have h := congrFun (congrFun hH j) i
        rw [Matrix.conjTranspose_apply] at h
        exact h
      simp only [Complex.star_def, dotProduct, Matrix.mulVec, map_sum, map_mul,
        Pi.star_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum, hswap]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have him : (star v ⬝ᵥ ((O₂.1 - O₁.1).mat *ᵥ v)).im = 0 := by
      have := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact hv (Complex.le_def.mpr ⟨hge, him.symm⟩)
  nlinarith [inv_pos.mpr hnorm]

private lemma wp_mono_on {Var : Type} [DecidableEq Var] (c : QProg Var d)
    (P : Store Var → Prop) (A B : CQAssertion (Store Var) d)
    (hpres : ∀ σ, P σ → wp c (fun τ ↦ ⌜P τ⌝) σ = ⊤)
    (hAB : ∀ τ, P τ → A τ ≤ B τ)
    {σ : Store Var} (hσ : P σ) :
    wp c A σ ≤ wp c B σ := by
  classical
  refine obs_le_of_forall_inner_le _ _ fun ρ ↦ ?_
  let Δ : CQState (Store Var) d :=
    ⟨fun σ' ↦ if σ' = σ then ρ else 0,
      ⟨ρ.trace, (hasSum_ite_eq σ ρ.trace).congr_fun fun σ' ↦ by
        by_cases h : σ' = σ <;> simp [h], ρ.trace_le_one⟩⟩
  have hΔ' : ∀ τ, ((interp c).toStateFun Δ) τ ≠ 0 → P τ :=
    support_of_wp_eq_top c P Δ fun σ' hσ' ↦ by
      by_cases h : σ' = σ
      · exact h ▸ hpres σ hσ
      · simp [Δ, h] at hσ'
  have hle : 𝔼[Δ ⊨ wp c A] ≤ 𝔼[Δ ⊨ wp c B] := by
    rw [expect_wp, expect_wp, expect_eq_tsum, expect_eq_tsum]
    refine (summable_expect _ A).tsum_le_tsum (fun τ ↦ ?_) (summable_expect _ B)
    by_cases hτ : ((interp c).toStateFun Δ) τ = 0
    · simp [hτ]
    · exact HermitianMat.inner_mono' (((interp c).toStateFun Δ) τ).2.1 (hAB τ (hΔ' τ hτ))
  have hl : 𝔼[Δ ⊨ wp c A] = ⟪(wp c A σ).1, ρ.1⟫_ℝ := by
    rw [expect_eq_tsum]
    refine (tsum_eq_single σ fun σ' hne ↦ by simp [Δ, hne]).trans (by simp [Δ])
  have hr : 𝔼[Δ ⊨ wp c B] = ⟪(wp c B σ).1, ρ.1⟫_ℝ := by
    rw [expect_eq_tsum]
    refine (tsum_eq_single σ fun σ' hne ↦ by simp [Δ, hne]).trans (by simp [Δ])
  linarith

private lemma wp_eq_on {Var : Type} [DecidableEq Var] (c : QProg Var d)
    (P : Store Var → Prop) (A B : CQAssertion (Store Var) d)
    (hpres : ∀ σ, P σ → wp c (fun τ ↦ ⌜P τ⌝) σ = ⊤)
    (hAB : ∀ τ, P τ → A τ = B τ)
    {σ : Store Var} (hσ : P σ) :
    wp c A σ = wp c B σ :=
  le_antisymm (wp_mono_on c P A B hpres (fun τ h ↦ (hAB τ h).le) hσ)
    (wp_mono_on c P B A hpres (fun τ h ↦ (hAB τ h).ge) hσ)

private lemma wp_ofProb_of_lossless {Var : Type} [DecidableEq Var] (c : QProg Var d)
    (hc : c.Lossless) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    wp c (.ofProb p) = .ofProb p := by
  classical
  funext σ
  let P : CQAssertion (Store Var) d := .ofProb p
  have heq (ρ : 𝒟 (Fin d)) : ⟪(wp c P σ).1, ρ.1⟫_ℝ = ⟪(P σ).1, ρ.1⟫_ℝ := by
    let Δ : CQState (Store Var) d :=
      ⟨fun σ' ↦ if σ' = σ then ρ else 0,
        ⟨ρ.trace, (hasSum_ite_eq σ ρ.trace).congr_fun fun σ' ↦ by
          by_cases h : σ' = σ <;> simp [h], ρ.trace_le_one⟩⟩
    have he := expect_wp c Δ P
    rw [expect_ofProb p _ ⟨hp0, hp1⟩, hc.trace_eq Δ, ← expect_ofProb p Δ ⟨hp0, hp1⟩] at he
    have hl : 𝔼[Δ ⊨ wp c P] = ⟪(wp c P σ).1, ρ.1⟫_ℝ := by
      rw [expect_eq_tsum]
      refine (tsum_eq_single σ fun σ' hne ↦ ?_).trans ?_
      · change ⟪(wp c P σ').1, (if σ' = σ then ρ else 0).1⟫_ℝ = 0; simp [hne]
      · change ⟪(wp c P σ).1, (if σ = σ then ρ else 0).1⟫_ℝ = _; simp
    have hr : 𝔼[Δ ⊨ P] = ⟪(P σ).1, ρ.1⟫_ℝ := by
      rw [expect_eq_tsum]
      refine (tsum_eq_single σ fun σ' hne ↦ ?_).trans ?_
      · change ⟪(P σ').1, (if σ' = σ then ρ else 0).1⟫_ℝ = 0; simp [hne]
      · change ⟪(P σ).1, (if σ = σ then ρ else 0).1⟫_ℝ = _; simp
    linarith
  exact le_antisymm
    (obs_le_of_forall_inner_le _ _ fun ρ ↦ (heq ρ).le)
    (obs_le_of_forall_inner_le _ _ fun ρ ↦ (heq ρ).ge)

private lemma wp_not_eq_bot_of_wp_eq_top {Var : Type} [DecidableEq Var] (c : QProg Var d)
    (P : Store Var → Prop) (σ : Store Var)
    (hwp : wp c (fun τ ↦ ⌜P τ⌝) σ = ⊤) :
    wp c (fun τ ↦ ⌜¬ P τ⌝) σ = ⊥ := by
  classical
  refine le_antisymm ?_ bot_le
  refine obs_le_of_forall_inner_le _ _ fun ρ ↦ ?_
  let Δ : CQState (Store Var) d :=
    ⟨fun σ' ↦ if σ' = σ then ρ else 0,
      ⟨ρ.trace, (hasSum_ite_eq σ ρ.trace).congr_fun fun σ' ↦ by
        by_cases h : σ' = σ <;> simp [h], ρ.trace_le_one⟩⟩
  have hno := support_of_wp_eq_top c P Δ fun σ' hσ' ↦ by
    by_cases h : σ' = σ
    · exact h ▸ hwp
    · simp [Δ, h] at hσ'
  have he : 𝔼[Δ ⊨ wp c (fun τ ↦ ⌜¬ P τ⌝)] = 0 := by
    rw [expect_wp, expect_ofProp]
    have h0 : ((interp c).toStateFun Δ).restrict (¬ P ·) = 0 :=
      Subtype.ext <| funext fun τ ↦ by
        by_cases hτ : ((interp c).toStateFun Δ) τ = 0
        · simp [hτ]
        · simp [hno τ hτ]
    simp [h0]
  have hl : 𝔼[Δ ⊨ wp c (fun τ ↦ ⌜¬ P τ⌝)] = ⟪(wp c (fun τ ↦ ⌜¬ P τ⌝) σ).1, ρ.1⟫_ℝ := by
    rw [expect_eq_tsum]
    exact (tsum_eq_single σ fun σ' hne ↦ by simp [Δ, hne]).trans (by simp [Δ])
  simpa [Observable.coe_zero] using (hl.symm.trans he).le

private lemma interp_add {Var : Type} [DecidableEq Var] (p : QProg Var d)
    (Δ₁ Δ₂ : CQState (Store Var) d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    ((interp p).toStateFun (Δ₁.add Δ₂ h)) =
      ((interp p).toStateFun Δ₁).add ((interp p).toStateFun Δ₂)
        (by grw [(interp p).trace_toStateFun_le, (interp p).trace_toStateFun_le, h]) := by
  induction p generalizing Δ₁ Δ₂ with
  | skip => rfl
  | abort => exact Subtype.ext <| funext fun _ ↦ Subtype.ext (by simp)
  | assign x e =>
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
      simp only [interp_assign, QMonad.Q.toStateFun_assign, CQState.add_coe,
        PartialDensityOperator.add_coe, CQState.assign, CQState.map_coe_coe]
      exact (Δ₁.summable.subtype _).tsum_add (Δ₂.summable.subtype _)
  | qMeasure x ℳ =>
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
      simp only [interp_qMeasure, QMonad.Q.toStateFun_qMeasurement, CQState.add_coe,
        PartialDensityOperator.add_coe, CQState.qMeasurement, CQState.sum_coe,
        PartialDensityOperator.sum_coe]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      simp only [CQState.assign, CQState.map_coe_coe, CQState.conj_coe,
        PartialDensityOperator.conj_coe]
      have h1 := (Δ₁.conj (ℳ.1 o) (ℳ.le_one o)).summable.subtype
        (fun τ : Store Var ↦ τ.subst x (o.val : ℤ) = σ)
      have h2 := (Δ₂.conj (ℳ.1 o) (ℳ.le_one o)).summable.subtype
        (fun τ : Store Var ↦ τ.subst x (o.val : ℤ) = σ)
      have hpt : (∑' τ : {τ : Store Var // τ.subst x (o.val : ℤ) = σ},
          (HermitianMat.conj (ℳ.1 o)) ((Δ₁ τ.1).1 + (Δ₂ τ.1).1)) =
          ∑' τ : {τ : Store Var // τ.subst x (o.val : ℤ) = σ},
            ((HermitianMat.conj (ℳ.1 o)) (Δ₁ τ.1).1 +
             (HermitianMat.conj (ℳ.1 o)) (Δ₂ τ.1).1) :=
        tsum_congr fun τ ↦ HermitianMat.ext (by simp [HermitianMat.conj_apply_mat])
      exact hpt.trans (h1.tsum_add h2)
  | qSet => exact Subtype.ext <| funext fun σ ↦ Subtype.ext (by simp [HermitianMat.single_add])
  | qAssign U =>
      exact Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext
        (by simp [HermitianMat.conj_apply_mat])
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [interp_qSeq, QMonad.Q.toStateFun_bind]
      rw [ih₁, ih₂]
  | qIf b c₁ c₂ ih₁ ih₂ =>
      have hres (q : Store Var → Prop) [DecidablePred q] :
          (Δ₁.add Δ₂ h).restrict q =
            (Δ₁.restrict q).add (Δ₂.restrict q)
              (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, h]) :=
        Subtype.ext <| funext fun σ ↦ Subtype.ext (by by_cases hq : q σ <;> simp [hq])
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
      simp only [interp_qIf, QMonad.Q.toStateFun_cqIf, hres, CQState.add_coe,
        PartialDensityOperator.add_coe]
      have h1 := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1)
        (ih₁ (Δ₁.restrict b) (Δ₂.restrict b)
          (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, h]))
      have h2 := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1)
        (ih₂ (Δ₁.restrict (¬ b ·)) (Δ₂.restrict (¬ b ·))
          (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, h]))
      simp only [CQState.add_coe, PartialDensityOperator.add_coe] at h1 h2
      rw [h1, h2]
      exact add_add_add_comm _ _ _ _
  | qWhile b body ih =>
      have hrec (m : ℕ) (A B : CQState (Store Var) d) (hAB : A.trace + B.trace ≤ 1) :
          (QMonad.Q.whileRec (interp body) b m).toStateFun (A.add B hAB) =
            ((QMonad.Q.whileRec (interp body) b m).toStateFun A).add
              ((QMonad.Q.whileRec (interp body) b m).toStateFun B)
              (by grw [(QMonad.Q.whileRec (interp body) b m).trace_toStateFun_le,
                (QMonad.Q.whileRec (interp body) b m).trace_toStateFun_le, hAB]) := by
        induction m generalizing A B with
        | zero => exact Subtype.ext <| funext fun _ ↦ Subtype.ext (by simp)
        | succ m ihm =>
            have hres (q : Store Var → Prop) [DecidablePred q] :
                (A.add B hAB).restrict q =
                  (A.restrict q).add (B.restrict q)
                    (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, hAB]) :=
              Subtype.ext <| funext fun σ ↦ Subtype.ext (by by_cases hq : q σ <;> simp [hq])
            refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
            simp only [QMonad.Q.whileRec_succ, QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_bind,
              hres, CQState.add_coe, PartialDensityOperator.add_coe]
            have hb_add := ih (A.restrict b) (B.restrict b)
              (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, hAB])
            rw [hb_add]
            have h1 := congrArg (fun S : CQState (Store Var) d ↦ (S σ).1)
              (ihm ((interp body).toStateFun (A.restrict b))
                ((interp body).toStateFun (B.restrict b))
                (by grw [(interp body).trace_toStateFun_le, (interp body).trace_toStateFun_le,
                  CQState.trace_restrict_le, CQState.trace_restrict_le, hAB]))
            simp only [CQState.add_coe, PartialDensityOperator.add_coe] at h1
            rw [h1]
            exact add_add_add_comm _ _ _ _
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
      let c₁ : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
        ⟨fun m ↦ (QMonad.Q.whileRec (interp body) b m).toStateFun Δ₁ σ,
          fun _ _ hm ↦ QMonad.Q.whileRec_monotone (interp body) b hm Δ₁ σ⟩
      let c₂ : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
        ⟨fun m ↦ (QMonad.Q.whileRec (interp body) b m).toStateFun Δ₂ σ,
          fun _ _ hm ↦ QMonad.Q.whileRec_monotone (interp body) b hm Δ₂ σ⟩
      let c₁₂ : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
        ⟨fun m ↦ (QMonad.Q.whileRec (interp body) b m).toStateFun (Δ₁.add Δ₂ h) σ,
          fun _ _ hm ↦ QMonad.Q.whileRec_monotone (interp body) b hm (Δ₁.add Δ₂ h) σ⟩
      have hadd_t : Filter.Tendsto (fun m ↦ (c₁ m).1 + (c₂ m).1) Filter.atTop
          (nhds ((OmegaCompletePartialOrder.ωSup c₁).1 +
            (OmegaCompletePartialOrder.ωSup c₂).1)) :=
        (continuous_subtype_val.tendsto _ |>.comp (OmegaCompletePartialOrder.tendsto_ωSup c₁)).add
          (continuous_subtype_val.tendsto _ |>.comp (OmegaCompletePartialOrder.tendsto_ωSup c₂))
      have h12_t : Filter.Tendsto (fun m ↦ (c₁₂ m).1) Filter.atTop
          (nhds (OmegaCompletePartialOrder.ωSup c₁₂).1) :=
        continuous_subtype_val.tendsto _ |>.comp (OmegaCompletePartialOrder.tendsto_ωSup c₁₂)
      have heq_f : (fun m ↦ (c₁₂ m).1) = (fun m ↦ (c₁ m).1 + (c₂ m).1) := by
        funext m; exact congrArg (fun S : CQState (Store Var) d ↦ (S σ).1) (hrec m Δ₁ Δ₂ h)
      rw [heq_f] at h12_t
      exact tendsto_nhds_unique h12_t hadd_t

private lemma expectedCost_add {Var : Type} [DecidableEq Var] (model : CostModel d)
    (c : QProg Var d) (Δ₁ Δ₂ : CQState (Store Var) d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    expectedCost model c (Δ₁.add Δ₂ h) =
      expectedCost model c Δ₁ + expectedCost model c Δ₂ := by
  induction c generalizing Δ₁ Δ₂ with
  | skip => simp
  | abort => simp
  | assign x e => simp [add_mul]
  | qMeasure x ℳ => simp [add_mul]
  | qSet => simp [add_mul]
  | qAssign U => simp [add_mul]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      rw [expectedCost_qSeq, expectedCost_qSeq, expectedCost_qSeq, ih₁, interp_add c₁, ih₂]
      ring
  | qIf b c₁ c₂ ih₁ ih₂ =>
      have hres (q : Store Var → Prop) [DecidablePred q] :
          (Δ₁.add Δ₂ h).restrict q =
            (Δ₁.restrict q).add (Δ₂.restrict q)
              (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, h]) :=
        Subtype.ext <| funext fun σ ↦ Subtype.ext (by by_cases hq : q σ <;> simp [hq])
      rw [expectedCost_qIf, expectedCost_qIf, expectedCost_qIf, hres, hres, ih₁, ih₂]
      ring
  | qWhile b body ih =>
      have hrec_cost (m : ℕ) (A B : CQState (Store Var) d) (hAB : A.trace + B.trace ≤ 1) :
          whileRecCost (expectedCost model body) (interp body).toStateFun b m (A.add B hAB) =
            whileRecCost (expectedCost model body) (interp body).toStateFun b m A +
            whileRecCost (expectedCost model body) (interp body).toStateFun b m B := by
        induction m generalizing A B with
        | zero => simp
        | succ m ihm =>
            have hres : (A.add B hAB).restrict b =
                (A.restrict b).add (B.restrict b)
                  (by grw [CQState.trace_restrict_le, CQState.trace_restrict_le, hAB]) :=
              Subtype.ext <| funext fun σ ↦ Subtype.ext (by by_cases hp : b σ <;> simp [hp])
            rw [whileRecCost_succ, whileRecCost_succ, whileRecCost_succ, hres, ih,
              interp_add body, ihm]
            ring
      rw [expectedCost_qWhile, expectedCost_qWhile, expectedCost_qWhile]
      simp_rw [hrec_cost]
      have hm₁ : Monotone (fun m ↦ whileRecCost (expectedCost model body)
          (interp body).toStateFun b m Δ₁) := fun a₁ a₂ hab ↦ by
        dsimp only
        rw [whileRecCost_eq_sum, whileRecCost_eq_sum]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
      have hm₂ : Monotone (fun m ↦ whileRecCost (expectedCost model body)
          (interp body).toStateFun b m Δ₂) := fun a₁ a₂ hab ↦ by
        dsimp only
        rw [whileRecCost_eq_sum, whileRecCost_eq_sum]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
      exact (ENNReal.iSup_add_iSup_of_monotone hm₁ hm₂).symm

private lemma card_mod_two_pow (s : ℕ) (hs : s ≤ n) (m : Fin (2 ^ s)) :
    (Finset.univ.filter (fun o : Fin d ↦ (o.val : ℤ) % (2 ^ s : ℤ) = m.val)).card =
      2 ^ (n - s) := by
  let S := Finset.univ.filter (fun o : Fin d ↦ (o.val : ℤ) % (2 ^ s : ℤ) = m.val)
  have hmul : 2 ^ (n - s) * 2 ^ s = d := by rw [← pow_add, Nat.sub_add_cancel hs]
  have hpos : 0 < 2 ^ s := pow_pos (by norm_num) s
  let e : Fin (2 ^ (n - s)) ≃ {o : Fin d // o ∈ S} :=
    { toFun := fun j ↦
        ⟨⟨j.val * 2 ^ s + m.val, by
            have hj : j.val + 1 ≤ 2 ^ (n - s) := j.isLt
            have hm : m.val < 2 ^ s := m.isLt
            nlinarith⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmod : (j.val * 2 ^ s + m.val) % 2 ^ s = m.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m.isLt]
          exact_mod_cast hmod⟩
      invFun := fun o ↦
        ⟨o.1.val / 2 ^ s, by
          have ho : o.1.val < 2 ^ (n - s) * 2 ^ s := hmul.symm ▸ o.1.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      left_inv := fun j ↦ by
        ext
        dsimp
        rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt m.isLt, add_zero]
      right_inv := fun o ↦ by
        ext
        dsimp
        have hm_eq : o.1.val % 2 ^ s = m.val := by
          have ho := o.2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ho
          exact_mod_cast ho
        rw [mul_comm, ← hm_eq, Nat.div_add_mod] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.symm

open QProg.Notation in
/-- Prepare a uniform superposition on all `n` qubits and measure into `v`. -/
noncomputable def uniformSample (v : DurrHoyerVar) : QProg DurrHoyerVar d :=
  qset ;; apply hadamardUnitary ;; v ≔ measure compMeasurement

private lemma uniformSample_lossless (v : DurrHoyerVar) : (uniformSample (n := n) v).Lossless :=
  .seq .qSet (.seq (.qAssign _) (.qMeasure v compCompleteMeasurement))

private lemma wp_uniformSample_of_scalar (v : DurrHoyerVar) (Θ : CQAssertion (Store DurrHoyerVar) d)
    (p : Store DurrHoyerVar → ℝ) (σ : Store DurrHoyerVar)
    (hp : ∀ o : Fin d, (Θ (σ.subst v o.val)).1 =
      p (σ.subst v o.val) • (1 : HermitianMat (Fin d) ℂ)) :
    (wp (uniformSample v) Θ σ).1 =
      ((d : ℝ)⁻¹ * ∑ o : Fin d, p (σ.subst v o.val)) • (1 : HermitianMat (Fin d) ℂ) := by
  apply HermitianMat.ext
  have hmat :
      (wp (uniformSample v) Θ σ).1.mat =
        ((hadamardMatrix n)ᴴ *
          (∑ o : Fin d, (compProj o)ᴴ * (Θ (σ.subst v o.val)).1.mat * compProj o) *
          hadamardMatrix n) 0 0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [uniformSample, wp_qSeq, wp_qSeq, wp_qSet, wp_qAssign, wp_qMeasure,
      CQAssertion.qSet_apply_mat, CQAssertion.qAssign_apply_mat, CQAssertion.qMeasure_coe,
      HermitianMat.mat_finset_sum]
    simp only [hadamardUnitary_coe, HermitianMat.conj_apply_mat, compMeasurement,
      Matrix.conjTranspose_conjTranspose]
  rw [hmat]
  simp only [HermitianMat.mat_smul, HermitianMat.mat_one]
  have hsum_mat :
      ∑ o : Fin d, (compProj o)ᴴ * (Θ (σ.subst v o.val)).1.mat * compProj o =
        ∑ o : Fin d, p (σ.subst v o.val) • compProj o := by
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [congrArg HermitianMat.mat (hp o), HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      compProj_conjTranspose, compProj_mul_self]
  rw [hsum_mat]
  have hterm (o : Fin d) :
      ((hadamardMatrix n)ᴴ * (p (σ.subst v o.val) • compProj o) * hadamardMatrix n) 0 0 =
        ((d : ℝ)⁻¹ * p (σ.subst v o.val) : ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, conjTranspose_compProj_mul_apply,
      hadamardMatrix_apply_zero, Complex.real_smul, one_div, starRingEnd_apply, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : ((√(d : ℝ) : ℂ))⁻¹ * ((√(d : ℝ) : ℂ))⁻¹ = ((d : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← sq]
      norm_cast
      rw [Real.sq_sqrt (by positivity)]
    calc ((p (σ.subst v o.val) : ℂ)) * (((√(d : ℝ) : ℂ))⁻¹ * ((√(d : ℝ) : ℂ))⁻¹)
        = (p (σ.subst v o.val) : ℂ) * ((d : ℝ) : ℂ)⁻¹ := by rw [hsq]
      _ = (((d : ℝ)⁻¹ : ℝ) : ℂ) * (p (σ.subst v o.val) : ℂ) := by push_cast; ring
  have hsum_c :
      ((hadamardMatrix n)ᴴ * (∑ o : Fin d, p (σ.subst v o.val) • compProj o) *
        hadamardMatrix n) 0 0 =
      (((d : ℝ)⁻¹ * ∑ o : Fin d, p (σ.subst v o.val) : ℝ) : ℂ) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
      Finset.sum_congr rfl fun o _ ↦ hterm o, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hsum_c]
  ext a b
  simp [Matrix.smul_apply, Complex.real_smul]

private lemma trace_restrict_uniformSample_mod (s : ℕ) (hs : s ≤ n) (m : Fin (2 ^ s))
    (Δ : CQState (Store DurrHoyerVar) d) :
    (((interp (uniformSample DurrHoyerVar.r)).toStateFun Δ).restrict
        fun σ ↦ σ DurrHoyerVar.r % (2 ^ s : ℤ) = m.val).trace =
      Δ.trace * ((2 ^ s : ℝ≥0)⁻¹) := by
  ext
  rw [← expect_ofProp (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ))
    ((interp (uniformSample DurrHoyerVar.r)).toStateFun Δ)]
  rw [← expect_wp (c := uniformSample (n := n) DurrHoyerVar.r)]
  have hwp :
      wp (uniformSample (n := n) DurrHoyerVar.r)
        (fun τ ↦ ⌜τ DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ)⌝) =
        .ofProb (((2 ^ s : ℕ) : ℝ)⁻¹) := by
    funext σ
    apply Subtype.ext
    rw [wp_uniformSample_of_scalar DurrHoyerVar.r _
      (fun τ ↦ if τ DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ) then 1 else 0) σ
      (fun o ↦ by
        by_cases h : (σ.subst DurrHoyerVar.r o.val) DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ)
        · have h' : (o.val : ℤ) % (2 ^ s : ℤ) = (m.val : ℤ) := by simpa [Store.subst_self] using h
          simp [h']
        · have h' : ¬ (o.val : ℤ) % (2 ^ s : ℤ) = (m.val : ℤ) := by simpa [Store.subst_self] using h
          simp [h'])]
    rw [CQAssertion.ofProb_apply_of_bounds _ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ s))) σ]
    congr 1
    simp only [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun o : Fin d ↦
        (σ.subst DurrHoyerVar.r (o.val : ℤ)) DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ)) =
        Finset.univ.filter fun o : Fin d ↦ (o.val : ℤ) % (2 ^ s : ℤ) = (m.val : ℤ) :=
      Finset.filter_congr fun o _ ↦ by simp [Store.subst_self]
    have hcard := card_mod_two_pow s hs m
    have hcard' : (Finset.univ.filter fun o : Fin d ↦
        (σ.subst DurrHoyerVar.r (o.val : ℤ)) DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ)).card =
        2 ^ (n - s) := by
      have h1 := congrArg Finset.card hfilt
      exact h1.trans (by simpa using hcard)
    have hcard'' : (Finset.univ.filter fun x : Fin d ↦
        (σ.subst DurrHoyerVar.r (x.val : ℤ)) DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ)).card =
        2 ^ (n - s) := hcard'
    simpa [Store.subst_self] using (by
      rw [show (Finset.univ.filter fun x : Fin d ↦ (x.val : ℤ) % (2 ^ s : ℤ) = (m.val : ℤ)).card =
          2 ^ (n - s) by simpa using hcard]
      have hmul : (2 ^ (n - s) : ℝ) * (2 ^ s : ℝ) = (d : ℝ) := by
        exact_mod_cast (show 2 ^ (n - s) * 2 ^ s = d by rw [← pow_add, Nat.sub_add_cancel hs])
      have h2s : ((2 ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      push_cast at hmul ⊢
      field_simp [h2s, hd_ne]
      exact hmul : (d : ℝ)⁻¹ * ↑(Finset.univ.filter fun x : Fin d ↦
        (x.val : ℤ) % (2 ^ s : ℤ) = (m.val : ℤ)).card = ((2 ^ s : ℕ) : ℝ)⁻¹)
  rw [hwp, expect_ofProb _ _ ⟨by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ s))⟩]
  push_cast
  ring

open QProg.Notation in
private lemma wp_multiGroverAlgo_other_const (marked : Finset (Fin d)) (K : ℕ)
    (Φ : CQAssertion (Store DurrHoyerVar) d) (σ : Store DurrHoyerVar)
    (Q : Matrix (Fin d) (Fin d) ℂ)
    (hΦ : ∀ τ : Store DurrHoyerVar,
      τ DurrHoyerVar.best = σ DurrHoyerVar.best →
      τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
      τ DurrHoyerVar.q = σ DurrHoyerVar.q →
      (wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ τ).1.mat = Q) :
    (wp (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K marked) Φ σ).1.mat =
      ((multiGroverMatrix marked K)ᴴ * Q * multiGroverMatrix marked K) 0 0 •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let Φ' : CQAssertion (Store DurrHoyerVar) d := fun τ ↦
    Φ (((τ.subst DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
          DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
          DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar))
  have hQ' : ∀ τ : Store DurrHoyerVar,
      (wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ' τ).1.mat = Q := by
    intro τ
    have heq : wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ' τ =
        wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ
          (((τ.subst DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
            DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
            DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar)) := by
      apply Subtype.ext; apply HermitianMat.ext
      simp only [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum,
        HermitianMat.conj_apply_mat, Φ']
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      have harg : ((((τ.subst DurrHoyerVar.cand (o.val : ℤ)).subst
            DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
            DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
            DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar)) =
          ((((τ.subst DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
            DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
            DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar)).subst
            DurrHoyerVar.cand (o.val : ℤ)) := by
        funext v; cases v <;> simp [Store.subst]
      change _ * (Φ ((((τ.subst DurrHoyerVar.cand (o.val : ℤ)).subst
            DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
            DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
            DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar))).1.mat * _ =
          _ * (Φ ((((τ.subst DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
            DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
            DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar)).subst
            DurrHoyerVar.cand (o.val : ℤ))).1.mat * _
      rw [harg]
    rw [heq]
    exact hΦ _ (by simp [Store.subst]) (by simp [Store.subst]) (by simp [Store.subst])
  have hstep_eq : ∀ (Ψ₁ Ψ₂ : CQAssertion (Store DurrHoyerVar) d)
      (hΨ : ∀ τ, τ DurrHoyerVar.best = σ DurrHoyerVar.best →
        τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
        τ DurrHoyerVar.q = σ DurrHoyerVar.q → Ψ₁ τ = Ψ₂ τ)
      (τ : Store DurrHoyerVar),
      τ DurrHoyerVar.best = σ DurrHoyerVar.best →
      τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
      τ DurrHoyerVar.q = σ DurrHoyerVar.q →
      wp (multiGroverStep DurrHoyerVar.r marked) Ψ₁ τ =
        wp (multiGroverStep DurrHoyerVar.r marked) Ψ₂ τ := by
    intro Ψ₁ Ψ₂ hΨ τ hb hi hq
    simp only [multiGroverStep, wp_qSeq, wp_qAssign, wp_assign, CQAssertion.qAssign_apply,
      CQAssertion.subst_apply]
    congr 2
    exact hΨ _ (by simp [Store.subst, hb]) (by simp [Store.subst, hi]) (by simp [Store.subst, hq])
  have hrec_eq : ∀ (m : ℕ) (Ψ₁ Ψ₂ : CQAssertion (Store DurrHoyerVar) d),
      (∀ τ, τ DurrHoyerVar.best = σ DurrHoyerVar.best →
        τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
        τ DurrHoyerVar.q = σ DurrHoyerVar.q → Ψ₁ τ = Ψ₂ τ) →
      ∀ τ, τ DurrHoyerVar.best = σ DurrHoyerVar.best →
        τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
        τ DurrHoyerVar.q = σ DurrHoyerVar.q →
        whileRecWP (wp (multiGroverStep DurrHoyerVar.r marked))
          (fun τ' ↦ τ' DurrHoyerVar.r < K) m Ψ₁ τ =
        whileRecWP (wp (multiGroverStep DurrHoyerVar.r marked))
          (fun τ' ↦ τ' DurrHoyerVar.r < K) m Ψ₂ τ := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _; rfl
    | succ m ih =>
        intro Ψ₁ Ψ₂ hΨ τ hb hi hq
        simp only [whileRecWP]
        split_ifs
        · exact hstep_eq _ _ (ih Ψ₁ Ψ₂ hΨ) τ hb hi hq
        · exact hΨ τ hb hi hq
  have hmeas_eq : ∀ τ,
      τ DurrHoyerVar.best = σ DurrHoyerVar.best →
      τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
      τ DurrHoyerVar.q = σ DurrHoyerVar.q →
      wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ τ =
        wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ' τ := by
    intro τ hb hi hq
    apply Subtype.ext; apply HermitianMat.ext
    simp only [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum,
      HermitianMat.conj_apply_mat, Φ']
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have harg : ((((τ.subst DurrHoyerVar.cand (o.val : ℤ)).subst
          DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
          DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
          DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar)) =
        ((τ.subst DurrHoyerVar.cand (o.val : ℤ))) := by
      funext v; cases v <;> simp [Store.subst, hb, hi, hq]
    change _ * (Φ (τ.subst DurrHoyerVar.cand (o.val : ℤ))).1.mat * _ =
      _ * (Φ ((((τ.subst DurrHoyerVar.cand (o.val : ℤ)).subst
          DurrHoyerVar.best (σ DurrHoyerVar.best : Expr DurrHoyerVar)).subst
          DurrHoyerVar.improved (σ DurrHoyerVar.improved : Expr DurrHoyerVar)).subst
          DurrHoyerVar.q (σ DurrHoyerVar.q : Expr DurrHoyerVar))).1.mat * _
    rw [harg]
  have hloop_eq : ∀ τ,
      τ DurrHoyerVar.best = σ DurrHoyerVar.best →
      τ DurrHoyerVar.improved = σ DurrHoyerVar.improved →
      τ DurrHoyerVar.q = σ DurrHoyerVar.q →
      wp (multiGroverLoop DurrHoyerVar.r K marked)
        (wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ) τ =
      wp (multiGroverLoop DurrHoyerVar.r K marked)
        (wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ') τ := by
    intro τ hb hi hq
    rw [multiGroverLoop, wp_qWhile, wp_qWhile]
    congr 1
    exact OmegaCompletePartialOrder.Chain.ext
      (funext fun m ↦ hrec_eq m _ _ hmeas_eq τ hb hi hq)
  have hprog_eq : wp (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K marked) Φ σ =
      wp (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K marked) Φ' σ := by
    simp only [multiGroverAlgo, wp_qSeq, wp_qSet, wp_qAssign, wp_assign]
    have hb : (σ.subst DurrHoyerVar.r (0 : Expr DurrHoyerVar)) DurrHoyerVar.best =
        σ DurrHoyerVar.best := by simp [Store.subst]
    have hi : (σ.subst DurrHoyerVar.r (0 : Expr DurrHoyerVar)) DurrHoyerVar.improved =
        σ DurrHoyerVar.improved := by simp [Store.subst]
    have hq : (σ.subst DurrHoyerVar.r (0 : Expr DurrHoyerVar)) DurrHoyerVar.q =
        σ DurrHoyerVar.q := by simp [Store.subst]
    have he := hloop_eq _ hb hi hq
    apply Subtype.ext
    apply HermitianMat.ext
    rw [CQAssertion.qSet_apply_mat, CQAssertion.qSet_apply_mat,
      CQAssertion.qAssign_apply_mat, CQAssertion.qAssign_apply_mat]
    simp only [CQAssertion.subst_apply, he]
  rw [hprog_eq]
  exact wp_multiGroverPrep_const DurrHoyerVar.r marked Q
    (wp (DurrHoyerVar.cand ≔ measure compMeasurement) Φ') hQ' K σ

private lemma multiGroverMatrix_mem_unitary (marked : Finset (Fin d)) (k : ℕ) :
    multiGroverMatrix marked k ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  induction k with
  | zero => exact (hadamardUnitary : Unitary d).2
  | succ k ih =>
      have h1 : diffuserMatrix ∈ Matrix.unitaryGroup (Fin d) ℂ := (diffuserUnitary : Unitary d).2
      have h2 : multiOracleMatrix marked ∈ Matrix.unitaryGroup (Fin d) ℂ :=
        (multiOracleUnitary marked).2
      simpa [multiGroverMatrix] using mul_mem h1 (mul_mem h2 ih)

private lemma multiGrover_compl_entry (marked : Finset (Fin d)) (k : ℕ) :
    ((multiGroverMatrix marked k)ᴴ * (∑ i ∈ markedᶜ, compProj i) * multiGroverMatrix marked k)
      0 0 = ((1 - p_succ_multi k marked.card d : ℝ) : ℂ) := by
  have hsum : ∑ i ∈ marked, compProj i + ∑ i ∈ markedᶜ, compProj i =
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h := Finset.sum_add_sum_compl marked (fun i : Fin d ↦ compProj i)
    have hall : ∑ i : Fin d, compProj i = (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, compProj, Matrix.single_apply, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · simp [h]
    exact h.trans hall
  have heq : ∑ i ∈ markedᶜ, compProj i = 1 - ∑ i ∈ marked, compProj i :=
    eq_sub_of_add_eq' hsum
  have hU : (multiGroverMatrix marked k)ᴴ * multiGroverMatrix marked k = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (multiGroverMatrix_mem_unitary marked k)
  rw [heq, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_one, hU,
    Matrix.one_apply_eq, multiGrover_total_entry]
  push_cast
  rfl

private lemma expectedCost_multiGroverAlgo_threshold (hn : 1 ≤ n) (f : Fin d → ℤ)
    (y : Fin d) (K : ℕ) (Δ : CQState (Store DurrHoyerVar) d) :
    expectedCost (thresholdOracleCalls f)
      (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K (smallerSet f y)) Δ =
      Δ.trace * K := by
  rw [expectedCost_multiGroverAlgo]
  simp [thresholdOracleCalls_diffuser_eq_zero hn f, thresholdOracleCalls_hadamard_eq_zero hn f]

private lemma sum_fin_val_real (M : ℕ) :
    ∑ m : Fin M, (m.val : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  have h : 2 * ∑ m : Fin M, m.val = M * (M - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k)]
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases M with
        | zero => simp
        | succ M => simp only [Nat.add_sub_cancel]; ring
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hc : (2 : ℝ) * ∑ m : Fin M, (m.val : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
      have := congrArg (fun k : ℕ ↦ (k : ℝ)) h
      push_cast [Nat.cast_sub hM] at this
      exact this
    linarith

private lemma avg_range_eq_one_sub_avgFail (M t dim : ℕ) (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, p_succ_multi m.val t dim = 1 - avgFail M t dim := by
  rw [avgFail, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ p_succ_multi k t dim)]
  have hsub : ∑ k ∈ Finset.range M, (1 - p_succ_multi k t dim) =
      (M : ℝ) - ∑ k ∈ Finset.range M, p_succ_multi k t dim := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsub]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  field_simp
  ring

end Helpers

/-! ## The BBHT pass as a `QProg` -/

section BBHTPass

open QProg.Notation

variable {n : ℕ}
local notation "d" => 2 ^ n

/-- One random-count multi-target Grover trial inside stage `s` for fixed threshold `y`. -/
noncomputable def bbhtTrialBody (f : Fin d → ℤ) (s : ℕ) (y : Fin d) : QProg DurrHoyerVar d :=
  uniformSample DurrHoyerVar.r ;;
  dispatchFin (2 ^ s) (fun σ ↦ σ DurrHoyerVar.r % (2 ^ s : ℤ)) (fun m ↦
    multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
    DurrHoyerVar.q ≔ (fun σ ↦ σ DurrHoyerVar.q + m.val) ;;
    qif (fun σ ↦ ∃ x : Fin d, σ DurrHoyerVar.cand = x.val ∧ f x < f y)
    then (DurrHoyerVar.best ≔ (fun σ ↦ σ DurrHoyerVar.cand) ;; DurrHoyerVar.improved ≔ 1)
    else skip)

/-- One guarded trial: runs `bbhtTrialBody` for the current threshold `best` when `improved = 0`. -/
noncomputable def bbhtTrial (f : Fin d → ℤ) (s : ℕ) : QProg DurrHoyerVar d :=
  qif (fun σ ↦ σ DurrHoyerVar.improved = 0)
  then dispatchFin d (fun σ ↦ σ DurrHoyerVar.best) (bbhtTrialBody f s)
  else skip

/-- One BBHT stage: 4 independent random-count trials at window size `2 ^ s`. -/
noncomputable def bbhtStage (f : Fin d → ℤ) (s : ℕ) : QProg DurrHoyerVar d :=
  bbhtTrial f s ;; bbhtTrial f s ;; bbhtTrial f s ;; bbhtTrial f s

/-- Runs stages `0, 1, …, L - 1` of the 4-trial BBHT schedule. -/
noncomputable def bbhtPassFrom (f : Fin d → ℤ) : ℕ → QProg DurrHoyerVar d
  | 0 => skip
  | L + 1 => bbhtPassFrom f L ;; bbhtStage f L

/-- One full 4-trial BBHT pass covering stages `0, 1, …, (n + 1) / 2`. -/
noncomputable def bbhtPass (f : Fin d → ℤ) : QProg DurrHoyerVar d :=
  DurrHoyerVar.improved ≔ 0 ;; bbhtPassFrom f ((n + 1) / 2 + 1)

theorem bbhtTrialBody_lossless (f : Fin d → ℤ) (s : ℕ) (y : Fin d) :
    (bbhtTrialBody f s y).Lossless :=
  (uniformSample_lossless DurrHoyerVar.r).seq <|
    dispatchFin_lossless (2 ^ s) _ _ fun m ↦
      (multiGroverAlgo_lossless _ _ m.val _).seq <|
        (Lossless.assign _ _).seq <|
          Lossless.qIf _ ((Lossless.assign _ _).seq (Lossless.assign _ _)) .skip

theorem bbhtTrial_lossless (f : Fin d → ℤ) (s : ℕ) : (bbhtTrial f s).Lossless :=
  .qIf _ (dispatchFin_lossless d _ _ (bbhtTrialBody_lossless f s)) .skip

theorem bbhtStage_lossless (f : Fin d → ℤ) (s : ℕ) : (bbhtStage f s).Lossless :=
  (bbhtTrial_lossless f s).seq <|
    (bbhtTrial_lossless f s).seq <| (bbhtTrial_lossless f s).seq (bbhtTrial_lossless f s)

theorem bbhtPassFrom_lossless (f : Fin d → ℤ) (L : ℕ) : (bbhtPassFrom f L).Lossless := by
  induction L with
  | zero => exact .skip
  | succ L ih => exact ih.seq (bbhtStage_lossless f L)

theorem bbhtPass_lossless (f : Fin d → ℤ) : (bbhtPass f).Lossless :=
  (Lossless.assign _ _).seq (bbhtPassFrom_lossless f _)

/-! ### Classical postcondition calculus for `bbhtPass` -/

/-- Classical scalar assertion depending only on `(improved, best)`, clamped to `[0, 1]`. -/
private noncomputable def clAssert (g : ℤ → ℤ → ℝ) : CQAssertion (Store DurrHoyerVar) d :=
  fun τ ↦ .diagonal fun _ ↦ ⟨max 0 (min (g (τ DurrHoyerVar.improved) (τ DurrHoyerVar.best)) 1),
    by simp⟩

private lemma clAssert_apply_one (g : ℤ → ℤ → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1)
    (τ : Store DurrHoyerVar) :
    (clAssert (n := n) g τ).1 =
      g (τ DurrHoyerVar.improved) (τ DurrHoyerVar.best) • (1 : HermitianMat (Fin d) ℂ) := by
  simp [clAssert, min_eq_left (hg _ _).2, max_eq_right (hg _ _).1,
    HermitianMat.smul_one_eq_diagonal]

private lemma clAssert_eq_ofProp (p : ℤ → ℤ → Prop) [∀ a b, Decidable (p a b)] :
    clAssert (n := n) (fun a b ↦ if p a b then 1 else 0) =
      fun τ ↦ ⌜p (τ DurrHoyerVar.improved) (τ DurrHoyerVar.best)⌝ := by
  funext τ
  apply Subtype.ext
  rw [clAssert_apply_one _ (fun a b ↦ by split_ifs <;> norm_num)]
  by_cases h : p (τ DurrHoyerVar.improved) (τ DurrHoyerVar.best) <;> simp [h]

/-- Exact characterization of how `c` transforms classical assertions on `(improved, best)`. -/
private def HasPassWP (f : Fin d → ℤ) (c : QProg DurrHoyerVar d) (failProb : Fin d → ℝ) : Prop :=
  (∀ y : Fin d, 0 ≤ failProb y ∧ failProb y ≤ 1) ∧
  (∀ (g : ℤ → ℤ → ℝ), (∀ a b, 0 ≤ g a b ∧ g a b ≤ 1) →
    ∀ σ : Store DurrHoyerVar,
      (σ DurrHoyerVar.improved ≠ 0 → wp c (clAssert g) σ = clAssert g σ) ∧
      ((∀ y : Fin d, σ DurrHoyerVar.best ≠ y.val) → wp c (clAssert g) σ = clAssert g σ) ∧
      (∀ y : Fin d, σ DurrHoyerVar.improved = 0 → σ DurrHoyerVar.best = y.val →
        (wp c (clAssert g) σ).1 =
          (failProb y * g 0 y.val +
            if (smallerSet f y).card = 0 then 0
            else ((1 - failProb y) / (smallerSet f y).card) *
              ∑ x ∈ smallerSet f y, g 1 x.val) • (1 : HermitianMat (Fin d) ℂ)))

private noncomputable def passTransform (f : Fin d → ℤ) (failProb : Fin d → ℝ)
    (g : ℤ → ℤ → ℝ) (a b : ℤ) : ℝ :=
  open Classical in
  if a ≠ 0 then g a b
  else if h : ∃ y : Fin d, b = y.val then
    let y := h.choose
    failProb y * g 0 y.val +
      if (smallerSet f y).card = 0 then 0
      else ((1 - failProb y) / (smallerSet f y).card) * ∑ x ∈ smallerSet f y, g 1 x.val
  else g a b

private lemma passTransform_bounds (f : Fin d → ℤ) (failProb : Fin d → ℝ)
    (hf : ∀ y : Fin d, 0 ≤ failProb y ∧ failProb y ≤ 1)
    (g : ℤ → ℤ → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1) :
    ∀ a b, 0 ≤ passTransform f failProb g a b ∧ passTransform f failProb g a b ≤ 1 := by
  intro a b
  classical
  unfold passTransform
  split_ifs with ha hy
  · exact hg a b
  · by_cases hc : (smallerSet f hy.choose).card = 0
    · simp only [hc, ↓reduceIte, add_zero]
      have := hf hy.choose; have := hg 0 hy.choose.val; constructor <;> nlinarith
    · simp only [hc, ↓reduceIte]
      have hq := hf hy.choose
      have ht_pos : (0 : ℝ) < (smallerSet f hy.choose).card :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hsum0 : 0 ≤ ∑ x ∈ smallerSet f hy.choose, g 1 x.val :=
        Finset.sum_nonneg fun x _ ↦ (hg 1 x.val).1
      have hsum1 : ∑ x ∈ smallerSet f hy.choose, g 1 x.val ≤ (smallerSet f hy.choose).card := by
        calc ∑ x ∈ smallerSet f hy.choose, g 1 x.val
            ≤ ∑ _x ∈ smallerSet f hy.choose, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ (hg 1 x.val).2
          _ = (smallerSet f hy.choose).card := by simp
      have havg0 : 0 ≤ (∑ x ∈ smallerSet f hy.choose, g 1 x.val) / (smallerSet f hy.choose).card :=
        div_nonneg hsum0 ht_pos.le
      have havg1 : (∑ x ∈ smallerSet f hy.choose, g 1 x.val) / (smallerSet f hy.choose).card ≤ 1 :=
        (div_le_one ht_pos).mpr hsum1
      have hrew : ((1 - failProb hy.choose) / (smallerSet f hy.choose).card) *
            ∑ x ∈ smallerSet f hy.choose, g 1 x.val =
          (1 - failProb hy.choose) *
            ((∑ x ∈ smallerSet f hy.choose, g 1 x.val) / (smallerSet f hy.choose).card) := by ring
      rw [hrew]
      have hg0 := hg 0 hy.choose.val
      constructor <;> nlinarith
  · exact hg a b

private lemma wp_eq_clAssert_passTransform {f : Fin d → ℤ} {c : QProg DurrHoyerVar d}
    {failProb : Fin d → ℝ} (hc : HasPassWP f c failProb)
    (g : ℤ → ℤ → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1) :
    wp c (clAssert g) = clAssert (passTransform f failProb g) := by
  funext σ
  have hb := passTransform_bounds f failProb hc.1 g hg
  by_cases hi : σ DurrHoyerVar.improved ≠ 0
  · apply Subtype.ext
    rw [(hc.2 g hg σ).1 hi, clAssert_apply_one g hg, clAssert_apply_one _ hb]
    simp [passTransform, hi]
  · push Not at hi
    by_cases hy : ∃ y : Fin d, σ DurrHoyerVar.best = y.val
    · obtain ⟨y, hby⟩ := hy
      apply Subtype.ext
      rw [(hc.2 g hg σ).2.2 y hi hby, clAssert_apply_one _ hb]
      congr 1
      classical
      have hex : ∃ z : Fin d, σ DurrHoyerVar.best = z.val := ⟨y, hby⟩
      have hch : hex.choose = y := Fin.ext (Int.ofNat.inj (hex.choose_spec.symm.trans hby))
      simp [passTransform, hi, hex, hch]
    · push Not at hy
      apply Subtype.ext
      rw [(hc.2 g hg σ).2.1 hy, clAssert_apply_one g hg, clAssert_apply_one _ hb]
      classical
      simp [passTransform, hi, hy]

private lemma HasPassWP.skip (f : Fin d → ℤ) : HasPassWP f .skip (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun g hg σ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun y hi hby ↦ ?_⟩⟩
  simp [clAssert_apply_one g hg, hi, hby]

private lemma HasPassWP.seq {f : Fin d → ℤ} {c₁ c₂ : QProg DurrHoyerVar d}
    {q₁ q₂ : Fin d → ℝ} (h₁ : HasPassWP f c₁ q₁) (h₂ : HasPassWP f c₂ q₂) :
    HasPassWP f (c₁ ;; c₂) (fun y ↦ q₁ y * q₂ y) := by
  refine ⟨fun y ↦ ⟨mul_nonneg (h₁.1 y).1 (h₂.1 y).1,
      by nlinarith [h₁.1 y, h₂.1 y]⟩, fun g hg σ ↦ ?_⟩
  have hwp₂ := wp_eq_clAssert_passTransform h₂ g hg
  have hg' := passTransform_bounds f q₂ h₂.1 g hg
  have hpt_ne (a b : ℤ) (ha : a ≠ 0) : passTransform f q₂ g a b = g a b := by
    classical simp [passTransform, ha]
  have hpt_not_fin (a b : ℤ) (hnot : ∀ y : Fin d, b ≠ y.val) :
      passTransform f q₂ g a b = g a b := by
    classical
    by_cases ha : a ≠ 0 <;> simp [passTransform, ha, hnot]
  have hpt_y (y : Fin d) :
      passTransform f q₂ g 0 y.val =
        q₂ y * g 0 y.val +
          if (smallerSet f y).card = 0 then 0
          else ((1 - q₂ y) / (smallerSet f y).card) * ∑ x ∈ smallerSet f y, g 1 x.val := by
    classical
    have hex : ∃ z : Fin d, (y.val : ℤ) = z.val := ⟨y, rfl⟩
    have hch : hex.choose = y := Fin.ext (Int.ofNat.inj hex.choose_spec.symm)
    unfold passTransform
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hex, ↓reduceDIte, hch]
  refine ⟨fun hi ↦ ?_, fun hnot ↦ ?_, fun y hi hby ↦ ?_⟩
  · rw [wp_qSeq, hwp₂, (h₁.2 _ hg' σ).1 hi]
    apply Subtype.ext
    rw [clAssert_apply_one _ hg', clAssert_apply_one g hg, hpt_ne _ _ hi]
  · rw [wp_qSeq, hwp₂, (h₁.2 _ hg' σ).2.1 hnot]
    apply Subtype.ext
    rw [clAssert_apply_one _ hg', clAssert_apply_one g hg, hpt_not_fin _ _ hnot]
  · rw [wp_qSeq, hwp₂, (h₁.2 _ hg' σ).2.2 y hi hby]
    congr 1
    rw [hpt_y y]
    have hsum : ∑ x ∈ smallerSet f y, passTransform f q₂ g 1 x.val =
        ∑ x ∈ smallerSet f y, g 1 x.val :=
      Finset.sum_congr rfl fun x _ ↦ hpt_ne 1 x.val one_ne_zero
    rw [hsum]
    by_cases ht : (smallerSet f y).card = 0 <;> simp [ht] <;> ring

private lemma HasPassWP_bbhtTrial (_hn : 1 ≤ n) (f : Fin d → ℤ) (s : ℕ) (hs : s ≤ n) :
    HasPassWP f (bbhtTrial f s) (fun y ↦ avgFail (2 ^ s) (smallerSet f y).card d) := by
  refine ⟨fun y ↦ ⟨avgFail_nonneg _ _ _, avgFail_le_one _ _ _⟩,
    fun g hg σ ↦ ⟨fun hi ↦ by simp [bbhtTrial, hi], fun hnot ↦ ?_, fun y hi hby ↦ ?_⟩⟩
  · simp only [bbhtTrial, wp_qIf]
    by_cases hi0 : σ DurrHoyerVar.improved = 0
    · simp only [hi0, ↓reduceIte]
      exact wp_dispatchFin_not_mem d (fun σ' ↦ σ' DurrHoyerVar.best) (bbhtTrialBody f s) _ σ hnot
    · simp [hi0]
  · simp only [bbhtTrial, wp_qIf, hi, ↓reduceIte]
    rw [wp_dispatchFin_eq d _ _ y _ σ hby]
    have hinner (m : Fin (2 ^ s)) (τ : Store DurrHoyerVar)
        (hτb : τ DurrHoyerVar.best = y.val) (hτi : τ DurrHoyerVar.improved = 0) :
        (wp (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
            DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
            qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
            then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                  DurrHoyerVar.improved ≔ 1)
            else skip) (clAssert g) τ).1 =
          (g 0 y.val * (1 - p_succ_multi m.val (smallerSet f y).card d) +
            if (smallerSet f y).card = 0 then 0
            else (p_succ_multi m.val (smallerSet f y).card d / (smallerSet f y).card) *
              ∑ x ∈ smallerSet f y, g 1 x.val) • (1 : HermitianMat (Fin d) ℂ) := by
      set M := smallerSet f y
      set Q : Matrix (Fin d) (Fin d) ℂ :=
        (∑ x ∈ M, g 1 x.val • compProj x) + g 0 y.val • ∑ x ∈ Mᶜ, compProj x
      have hQ_meas (τ' : Store DurrHoyerVar)
          (hb' : τ' DurrHoyerVar.best = τ DurrHoyerVar.best)
          (hi' : τ' DurrHoyerVar.improved = τ DurrHoyerVar.improved)
          (_hq' : τ' DurrHoyerVar.q = τ DurrHoyerVar.q) :
          (wp (DurrHoyerVar.cand ≔ measure compMeasurement)
            (wp (DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
              qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
              then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                    DurrHoyerVar.improved ≔ 1)
              else skip) (clAssert g)) τ').1.mat = Q := by
        simp only [wp_qSeq, wp_assign, wp_qIf, wp_skip]
        rw [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
        simp only [HermitianMat.conj_apply_mat, CQAssertion.subst_apply,
          Matrix.conjTranspose_conjTranspose]
        dsimp only [compMeasurement]
        refine (Finset.sum_congr rfl
          (g := fun o : Fin d ↦ if o ∈ M then g 1 o.val • compProj o else g 0 y.val • compProj o)
          fun o _ ↦ ?_).trans ?_
        · have hcond : (∃ x : Fin d, (o.val : ℤ) = x.val ∧ f x < f y) ↔ o ∈ M := by
            constructor
            · rintro ⟨x, hox, hfx⟩
              have hx : o = x := Fin.ext (by exact_mod_cast hox)
              simp [M, smallerSet, hx, hfx]
            · intro ho
              simp only [M, smallerSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
              exact ⟨o, rfl, ho⟩
          have hprojH : (compProj o : Matrix (Fin d) (Fin d) ℂ)ᴴ = compProj o :=
            compProj_conjTranspose o
          have hcl1 := congrArg HermitianMat.mat (clAssert_apply_one (n := n) g hg
            ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
              DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)).subst
              DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
              DurrHoyerVar.improved (1 : Expr DurrHoyerVar)))
          have hcl0 := congrArg HermitianMat.mat (clAssert_apply_one (n := n) g hg
            ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
              DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)))
          have hτ1_i : ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
              DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)).subst
              DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
              DurrHoyerVar.improved (1 : Expr DurrHoyerVar)) DurrHoyerVar.improved = 1 := by
            simp [Store.subst]
          have hτ1_b : ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
              DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)).subst
              DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
              DurrHoyerVar.improved (1 : Expr DurrHoyerVar)) DurrHoyerVar.best = (o.val : ℤ) := by
            simp [Store.subst]
          have hτ0_i : ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
              DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)) DurrHoyerVar.improved = 0 := by
            simp [Store.subst, hi', hτi]
          have hτ0_b : ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
              DurrHoyerVar.q (fun σ' ↦
                σ' DurrHoyerVar.q + m.val)) DurrHoyerVar.best = (y.val : ℤ) := by
            simp [Store.subst, hb', hτb]
          rw [hτ1_i, hτ1_b, HermitianMat.mat_smul, HermitianMat.mat_one] at hcl1
          rw [hτ0_i, hτ0_b, HermitianMat.mat_smul, HermitianMat.mat_one] at hcl0
          have hcond_eq : (∃ x : Fin d,
              ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)) DurrHoyerVar.cand =
              (x.val : ℤ) ∧ f x < f y) ↔ o ∈ M := by
            simpa [Store.subst] using hcond
          split_ifs with h1 h2 h3
          · exact (congrArg (fun X ↦ (compProj o)ᴴ * X * compProj o)
              (by simpa [Store.subst] using hcl1)).trans (by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hprojH, compProj_mul_self])
          · exact (h2 (hcond_eq.mp h1)).elim
          · exact (h1 (hcond_eq.mpr h3)).elim
          · exact (congrArg (fun X ↦ (compProj o)ᴴ * X * compProj o)
              (by simpa [Store.subst] using hcl0)).trans (by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hprojH, compProj_mul_self])
        · have hsimp := Finset.sum_ite (s := Finset.univ) (p := (· ∈ M))
            (fun o ↦ g 1 o.val • compProj o) (fun o ↦ g 0 y.val • compProj o)
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsimp
          have hcompl : Finset.univ.filter (fun o : Fin d ↦ o ∉ M) = Mᶜ := by ext o; simp
          rw [hsimp, hcompl, ← Finset.smul_sum]
      have hmat := wp_multiGroverAlgo_other_const M m.val _ τ Q hQ_meas
      apply HermitianMat.ext
      rw [wp_qSeq, hmat]
      suffices hval :
          (((multiGroverMatrix M m.val)ᴴ *
              ((∑ x ∈ M, g 1 x.val • compProj x) + g 0 y.val • ∑ x ∈ Mᶜ, compProj x) *
              multiGroverMatrix M m.val) 0 0) =
          (((g 0 y.val * (1 - p_succ_multi m.val M.card d) +
              if M.card = 0 then 0
              else (p_succ_multi m.val M.card d / M.card) * ∑ x ∈ M, g 1 x.val : ℝ) : ℂ)) by
        rw [hval]
        ext a b
        simp [Matrix.smul_apply, Complex.real_smul]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        multiGrover_compl_entry]
      have hsumM :
          ∑ x ∈ M, ((g 1 x.val : ℝ) •
            ((multiGroverMatrix M m.val)ᴴ * compProj x * multiGroverMatrix M m.val) 0 0) =
          if M.card = 0 then 0
          else (((p_succ_multi m.val M.card d / M.card) * ∑ x ∈ M, g 1 x.val : ℝ) : ℂ) := by
        by_cases h0 : M.card = 0
        · simp [Finset.card_eq_zero.mp h0]
        · rw [ite_eq_right h0]
          have hcong : ∀ x ∈ M,
              (g 1 x.val : ℝ) •
                ((multiGroverMatrix M m.val)ᴴ * compProj x * multiGroverMatrix M m.val) 0 0 =
              ((g 1 x.val * (p_succ_multi m.val M.card d / M.card) : ℝ) : ℂ) := by
            intro x hx
            rw [multiGrover_entry_mem M m.val hx]
            simp [Complex.real_smul]
          rw [Finset.sum_congr rfl hcong]
          push_cast
          rw [← Finset.sum_mul]
          ring
      have hsumM' :
          ∑ x ∈ M, ((multiGroverMatrix M m.val)ᴴ * (g 1 x.val • compProj x) *
              multiGroverMatrix M m.val) 0 0 =
          if M.card = 0 then 0
          else (((p_succ_multi m.val M.card d / M.card) * ∑ x ∈ M, g 1 x.val : ℝ) : ℂ) := by
        rw [← hsumM]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
      rw [hsumM']
      simp only [Complex.real_smul]
      by_cases h0 : M.card = 0
      · simp [h0]
      · simp [h0]; ring
    have hdisp (τ : Store DurrHoyerVar)
        (hτb : τ DurrHoyerVar.best = y.val) (hτi : τ DurrHoyerVar.improved = 0) :
        (wp (dispatchFin (2 ^ s) (fun σ' ↦ σ' DurrHoyerVar.r % (2 ^ s : ℤ)) (fun m ↦
            multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
            DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
            qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
            then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                  DurrHoyerVar.improved ≔ 1)
            else skip)) (clAssert g) τ).1 =
          (let mv : ℕ := (τ DurrHoyerVar.r % (2 ^ s : ℤ)).toNat
           g 0 y.val * (1 - p_succ_multi mv (smallerSet f y).card d) +
            if (smallerSet f y).card = 0 then 0
            else (p_succ_multi mv (smallerSet f y).card d / (smallerSet f y).card) *
              ∑ x ∈ smallerSet f y, g 1 x.val) • (1 : HermitianMat (Fin d) ℂ) := by
      have hpos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
      have hnn : 0 ≤ τ DurrHoyerVar.r % (2 ^ s : ℤ) := Int.emod_nonneg _ hpos.ne'
      have hlt : τ DurrHoyerVar.r % (2 ^ s : ℤ) < (2 : ℤ) ^ s := Int.emod_lt_of_pos _ hpos
      have hlt_nat : (τ DurrHoyerVar.r % (2 ^ s : ℤ)).toNat < 2 ^ s := by
        have hc : ((2 ^ s : ℕ) : ℤ) = (2 : ℤ) ^ s := by push_cast; rfl
        omega
      let m : Fin (2 ^ s) := ⟨(τ DurrHoyerVar.r % (2 ^ s : ℤ)).toNat, hlt_nat⟩
      have hm_eq : τ DurrHoyerVar.r % (2 ^ s : ℤ) = (m.val : ℤ) := by
        simp [m, Int.toNat_of_nonneg hnn]
      rw [wp_dispatchFin_eq (2 ^ s) _ _ m _ τ hm_eq]
      exact hinner m τ hτb hτi
    rw [bbhtTrialBody, wp_qSeq]
    rw [wp_uniformSample_of_scalar DurrHoyerVar.r _
      (fun τ ↦
        let mv : ℕ := (τ DurrHoyerVar.r % (2 ^ s : ℤ)).toNat
        g 0 y.val * (1 - p_succ_multi mv (smallerSet f y).card d) +
          if (smallerSet f y).card = 0 then 0
          else (p_succ_multi mv (smallerSet f y).card d / (smallerSet f y).card) *
            ∑ x ∈ smallerSet f y, g 1 x.val) σ
      (fun o ↦ hdisp (σ.subst DurrHoyerVar.r o.val)
        (by simp [Store.subst, hby]) (by simp [Store.subst, hi]))]
    congr 1
    have hsum_mod : ∀ (φ : ℕ → ℝ),
        (d : ℝ)⁻¹ * ∑ o : Fin d, φ ((o.val : ℤ) % (2 ^ s : ℤ)).toNat =
          ((2 ^ s : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 ^ s), φ m.val := by
      intro φ
      have hpart : ∑ o : Fin d, φ ((o.val : ℤ) % (2 ^ s : ℤ)).toNat =
          ∑ m : Fin (2 ^ s), ∑ o ∈ Finset.univ.filter
            (fun o : Fin d ↦ (o.val : ℤ) % (2 ^ s : ℤ) = m.val), φ m.val := by
        symm
        calc ∑ m : Fin (2 ^ s), ∑ o ∈ Finset.univ.filter
                (fun o : Fin d ↦ (o.val : ℤ) % (2 ^ s : ℤ) = m.val), φ m.val
            = ∑ m : Fin (2 ^ s), ∑ o ∈ Finset.univ.filter
                (fun o : Fin d ↦ (o.val : ℤ) % (2 ^ s : ℤ) = m.val),
                φ ((o.val : ℤ) % (2 ^ s : ℤ)).toNat := by
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun o ho ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
              simp [ho]
          _ = ∑ o : Fin d, φ ((o.val : ℤ) % (2 ^ s : ℤ)).toNat := by
              rw [← Finset.sum_biUnion]
              · congr 1
                ext o
                simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
                  iff_true]
                have hpos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
                have hnn := Int.emod_nonneg (o.val : ℤ) hpos.ne'
                have hlt := Int.emod_lt_of_pos (o.val : ℤ) hpos
                have hc : ((2 ^ s : ℕ) : ℤ) = (2 : ℤ) ^ s := by push_cast; rfl
                exact ⟨⟨((o.val : ℤ) % (2 ^ s : ℤ)).toNat, by omega⟩,
                  (Int.toNat_of_nonneg hnn).symm⟩
              · intro m₁ _ m₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro o ho₁ ho₂
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
                exact hne (fin_val_int_injective (2 ^ s) (ho₁.symm.trans ho₂))
      rw [hpart]
      simp_rw [Finset.sum_const, card_mod_two_pow s hs, nsmul_eq_mul, ← Finset.mul_sum]
      have hmul : (2 ^ (n - s) : ℝ) * (2 ^ s : ℝ) = (d : ℝ) := by
        exact_mod_cast (show 2 ^ (n - s) * 2 ^ s = d by rw [← pow_add, Nat.sub_add_cancel hs])
      have h2s : ((2 ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      push_cast at hmul ⊢
      field_simp
      rw [← hmul]
      ring
    simp only [Store.subst_self]
    have hsum_app := hsum_mod (fun mv ↦
      g 0 y.val * (1 - p_succ_multi mv (smallerSet f y).card d) +
        if (smallerSet f y).card = 0 then 0
        else (p_succ_multi mv (smallerSet f y).card d / (smallerSet f y).card) *
          ∑ x ∈ smallerSet f y, g 1 x.val)
    have hlhs : ((d : ℝ)⁻¹ * ∑ o : Fin d,
        (g 0 y.val * (1 - p_succ_multi ((σ.subst DurrHoyerVar.r (o.val : ℤ)) DurrHoyerVar.r % (2 ^
          s : ℤ)).toNat
            (smallerSet f y).card d) +
          if (smallerSet f y).card = 0 then 0
          else (p_succ_multi ((σ.subst DurrHoyerVar.r (o.val : ℤ)) DurrHoyerVar.r % (2 ^ s :
            ℤ)).toNat
            (smallerSet f y).card d / (smallerSet f y).card) * ∑ x ∈ smallerSet f y, g 1 x.val)) =
        (d : ℝ)⁻¹ * ∑ o : Fin d,
          (g 0 y.val * (1 - p_succ_multi ((o.val : ℤ) % (2 ^ s : ℤ)).toNat (smallerSet f y).card
            d) +
            if (smallerSet f y).card = 0 then 0
            else (p_succ_multi ((o.val : ℤ) % (2 ^ s : ℤ)).toNat (smallerSet f y).card d /
              (smallerSet f y).card) * ∑ x ∈ smallerSet f y, g 1 x.val) := by
      exact congrArg ((d : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun o _ ↦ by
        simp [Store.subst])
    have h1 : ((2 ^ s : ℕ) : ℝ)⁻¹ *
        ∑ m : Fin (2 ^ s), g 0 y.val * (1 - p_succ_multi m.val (smallerSet f y).card d) =
        avgFail (2 ^ s) (smallerSet f y).card d * g 0 y.val := by
      rw [← Finset.mul_sum, avgFail,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 1 - p_succ_multi k (smallerSet f y).card d)]
      ring
    refine hsum_app.trans ?_
    rw [Finset.sum_add_distrib, mul_add, h1]
    congr 1
    by_cases ht : (smallerSet f y).card = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte, ← Finset.sum_mul, ← mul_assoc]
      have h2 := avg_range_eq_one_sub_avgFail (2 ^ s) (smallerSet f y).card d Nat.one_le_two_pow
      rw [show ((2 ^ s : ℕ) : ℝ)⁻¹ *
          ∑ m : Fin (2 ^ s), p_succ_multi m.val (smallerSet f y).card d / (smallerSet f y).card =
          (((2 ^ s : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 ^ s), p_succ_multi m.val (smallerSet f y).card d) /
            (smallerSet f y).card by rw [← Finset.sum_div]; ring, h2]

private lemma HasPassWP_bbhtStage (hn : 1 ≤ n) (f : Fin d → ℤ) (s : ℕ) (hs : s ≤ n) :
    HasPassWP f (bbhtStage f s) (fun y ↦ fourTrialStageFail (smallerSet f y).card d s) := by
  have ht := HasPassWP_bbhtTrial hn f s hs
  have h4 := ht.seq (ht.seq (ht.seq ht))
  have heq : (fun y : Fin d ↦
      avgFail (2 ^ s) (smallerSet f y).card d *
        (avgFail (2 ^ s) (smallerSet f y).card d *
          (avgFail (2 ^ s) (smallerSet f y).card d *
            avgFail (2 ^ s) (smallerSet f y).card d))) =
      fun y ↦ fourTrialStageFail (smallerSet f y).card d s := by
    funext y; simp [fourTrialStageFail]; ring
  rwa [heq] at h4

private lemma HasPassWP_bbhtPassFrom (hn : 1 ≤ n) (f : Fin d → ℤ) (L : ℕ) (hL : L ≤ n + 1) :
    HasPassWP f (bbhtPassFrom f L) (fun y ↦ fourTrialPassFail (smallerSet f y).card d L) := by
  induction L with
  | zero => simpa [bbhtPassFrom, fourTrialPassFail] using HasPassWP.skip f
  | succ L ih =>
      have hseq := (ih (by omega)).seq (HasPassWP_bbhtStage hn f L (by omega))
      have heq : (fun y : Fin d ↦
          fourTrialPassFail (smallerSet f y).card d L *
            fourTrialStageFail (smallerSet f y).card d L) =
          fun y ↦ fourTrialPassFail (smallerSet f y).card d (L + 1) := by
        funext y; simp [fourTrialPassFail, Finset.prod_range_succ]
      rwa [heq] at hseq

private lemma wp_bbhtPass_clAssert (hn : 1 ≤ n) (f : Fin d → ℤ)
    (g : ℤ → ℤ → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1)
    (y : Fin d) (σ : Store DurrHoyerVar) (hby : σ DurrHoyerVar.best = y.val) :
    (wp (bbhtPass f) (clAssert g) σ).1 =
      (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) * g 0 y.val +
        if (smallerSet f y).card = 0 then 0
        else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
          (smallerSet f y).card) * ∑ x ∈ smallerSet f y, g 1 x.val) •
        (1 : HermitianMat (Fin d) ℂ) := by
  have hL : (n + 1) / 2 + 1 ≤ n + 1 := by omega
  have hpass := HasPassWP_bbhtPassFrom hn f ((n + 1) / 2 + 1) hL
  rw [bbhtPass, wp_qSeq, wp_assign, CQAssertion.subst_apply]
  exact (hpass.2 g hg (σ.subst DurrHoyerVar.improved 0)).2.2 y
    (by simp [Store.subst]) (by simp [Store.subst, hby])

/-- Exact per-state exit uniformity of `bbhtPass`: when `smallerSet f y` is nonempty, every
strictly better candidate `x ∈ smallerSet f y` is returned with `improved = 1` with the exact same
probability `(1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
(smallerSet f y).card`. -/
theorem wp_bbhtPass_eq (hn : 1 ≤ n) (f : Fin d → ℤ) {y x : Fin d} (hx : x ∈ smallerSet f y)
    (σ : Store DurrHoyerVar) (hby : σ DurrHoyerVar.best = y.val) :
    (wp (bbhtPass f) (fun τ ↦ ⌜τ DurrHoyerVar.improved = 1 ∧ τ DurrHoyerVar.best = x.val⌝) σ).1 =
      ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
        (smallerSet f y).card) • (1 : HermitianMat (Fin d) ℂ) := by
  rw [← clAssert_eq_ofProp (fun a b ↦ a = 1 ∧ b = x.val)]
  rw [wp_bbhtPass_clAssert hn f _ (fun a b ↦ by split_ifs <;> norm_num) y σ hby]
  have hne : (smallerSet f y).card ≠ 0 := (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  simp [hne, Fin.val_inj, hx]

/-- `bbhtPass` preserves global minimizers of `f`. -/
theorem wp_bbhtPass_isMin (hn : 1 ≤ n) (f : Fin d → ℤ) {y : Fin d} (hy : isMin f y)
    (σ : Store DurrHoyerVar) (hby : σ DurrHoyerVar.best = y.val) :
    wp (bbhtPass f) (fun τ ↦ ⌜∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ isMin f x⌝) σ = ⊤ := by
  classical
  have heq : (fun τ : Store DurrHoyerVar ↦
      ⌜∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ isMin f x⌝) =
      clAssert (n := n) (fun _ b ↦ if ∃ x : Fin d, b = x.val ∧ isMin f x then 1 else 0) := by
    funext τ; apply Subtype.ext
    rw [clAssert_apply_one _ (fun _ _ ↦ by split_ifs <;> norm_num)]
    by_cases h : ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ isMin f x <;> simp [h]
  rw [heq]
  apply Subtype.ext
  rw [wp_bbhtPass_clAssert hn f _ (fun _ _ ↦ by split_ifs <;> norm_num) y σ hby]
  have h0 : (smallerSet f y).card = 0 := by
    rw [(smallerSet_eq_empty_iff f y).mpr hy]; rfl
  have hfail : fourTrialPassFail 0 d ((n + 1) / 2 + 1) = 1 := by
    simp [fourTrialPassFail, fourTrialStageFail, avgFail]
  simp only [h0, hfail, one_mul, add_zero, ↓reduceIte,
    show ∃ x : Fin d, (y.val : ℤ) = x.val ∧ isMin f x from ⟨y, rfl, hy⟩, one_smul]
  rfl

/-- `bbhtPass` preserves the invariant `∃ y : Fin d, σ best = y.val`. -/
private lemma wp_bbhtPass_best_valid (hn : 1 ≤ n) (f : Fin d → ℤ)
    (σ : Store DurrHoyerVar) (hbest : ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
    wp (bbhtPass f) (fun τ ↦ ⌜∃ x : Fin d, τ DurrHoyerVar.best = x.val⌝) σ = ⊤ := by
  classical
  obtain ⟨y, hby⟩ := hbest
  have heq : (fun τ : Store DurrHoyerVar ↦ ⌜∃ x : Fin d, τ DurrHoyerVar.best = x.val⌝) =
      clAssert (n := n) (fun _ b ↦ if ∃ x : Fin d, b = x.val then 1 else 0) := by
    funext τ; apply Subtype.ext
    rw [clAssert_apply_one _ (fun _ _ ↦ by split_ifs <;> norm_num)]
    by_cases h : ∃ x : Fin d, τ DurrHoyerVar.best = x.val <;> simp [h]
  rw [heq]
  apply Subtype.ext
  rw [wp_bbhtPass_clAssert hn f _ (fun _ _ ↦ by split_ifs <;> norm_num) y σ hby]
  have hsum : ∑ x ∈ smallerSet f y, (if ∃ z : Fin d, (x.val : ℤ) = z.val then (1 : ℝ) else 0) =
      (smallerSet f y).card := by
    rw [Finset.sum_congr rfl (fun x _ ↦ ite_eq_left ⟨x, rfl⟩)]
    simp
  rw [hsum]
  by_cases h0 : (smallerSet f y).card = 0
  · have hfail : fourTrialPassFail 0 d ((n + 1) / 2 + 1) = 1 := by
      simp [fourTrialPassFail, fourTrialStageFail, avgFail]
    simp [h0, hfail]
  · have hne : ((smallerSet f y).card : ℝ) ≠ 0 := by exact_mod_cast h0
    simp [h0, div_mul_cancel₀ _ hne]

/-- `bbhtPass` preserves `¬ isMin` only by staying at `improved = 0` or moving to a strictly
smaller element, and never turns a minimizer into a non-minimizer. -/
private lemma wp_bbhtPass_not_isMin_of_isMin (hn : 1 ≤ n) (f : Fin d → ℤ)
    {y : Fin d} (hy : isMin f y) (σ : Store DurrHoyerVar) (hby : σ DurrHoyerVar.best = y.val) :
    wp (bbhtPass f) (fun τ ↦ ⌜¬ ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ isMin f x⌝) σ = ⊥ := by
  classical
  have heq : (fun τ : Store DurrHoyerVar ↦
      ⌜¬ ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ isMin f x⌝) =
      clAssert (n := n) (fun _ b ↦ if ¬ ∃ x : Fin d, b = x.val ∧ isMin f x then 1 else 0) := by
    funext τ; apply Subtype.ext
    rw [clAssert_apply_one _ (fun _ _ ↦ by split_ifs <;> norm_num)]
    by_cases h : ¬ ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ isMin f x <;> simp [h]
  rw [heq]
  apply Subtype.ext
  rw [wp_bbhtPass_clAssert hn f _ (fun _ _ ↦ by split_ifs <;> norm_num) y σ hby]
  have h0 : (smallerSet f y).card = 0 := by
    rw [(smallerSet_eq_empty_iff f y).mpr hy]; rfl
  simp only [h0, ↓reduceIte, add_zero,
    show ∃ x : Fin d, (y.val : ℤ) = x.val ∧ isMin f x from ⟨y, rfl, hy⟩, not_true_eq_false,
    mul_zero, zero_smul]
  rfl

/-! ### Exact oracle cost of `bbhtPass` -/

private lemma expectedCost_bbhtTrialBody (hn : 1 ≤ n) (f : Fin d → ℤ) (s : ℕ) (hs : s ≤ n)
    (y : Fin d) (Δ : CQState (Store DurrHoyerVar) d) :
    expectedCost (thresholdOracleCalls f) (bbhtTrialBody f s y) Δ =
      Δ.trace * ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2) := by
  rw [bbhtTrialBody, expectedCost_qSeq]
  have hsamp_cost : expectedCost (thresholdOracleCalls f) (uniformSample DurrHoyerVar.r) Δ = 0 := by
    simp [uniformSample, thresholdOracleCalls_hadamard_eq_zero hn f]
  rw [hsamp_cost, zero_add, expectedCost_dispatchFin_eq_sum]
  have hterm (m : Fin (2 ^ s)) :
      expectedCost (thresholdOracleCalls f)
        (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
          DurrHoyerVar.q ≔ (fun σ ↦ σ DurrHoyerVar.q + m.val) ;;
          qif (fun σ ↦ ∃ x : Fin d, σ DurrHoyerVar.cand = x.val ∧ f x < f y)
          then (DurrHoyerVar.best ≔ (fun σ ↦ σ DurrHoyerVar.cand) ;; DurrHoyerVar.improved ≔ 1)
          else skip)
        (((interp (uniformSample DurrHoyerVar.r)).toStateFun Δ).restrict
          fun σ ↦ σ DurrHoyerVar.r % (2 ^ s : ℤ) = m.val) =
      Δ.trace * ((2 ^ s : ℝ≥0)⁻¹) * m.val := by
    rw [expectedCost_qSeq, expectedCost_multiGroverAlgo_threshold hn f y m.val,
      trace_restrict_uniformSample_mod s hs m Δ]
    simp
  simp_rw [hterm, ← Finset.mul_sum]
  have hcast : (∑ m : Fin (2 ^ s), (m.val : ℝ≥0∞)) =
      ((2 ^ s : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2) := by
    rw [show (∑ m : Fin (2 ^ s), (m.val : ℝ≥0∞)) =
        ENNReal.ofReal (∑ m : Fin (2 ^ s), (m.val : ℝ)) by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]; simp,
      sum_fin_val_real (2 ^ s),
      show ((2 ^ s : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) - 1) / 2 =
        ((2 ^ s : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ) - 1) / 2) by ring,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp [ENNReal.ofReal_pow]
  rw [hcast]
  have h2s_ne0 : ((2 ^ s : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  have h2s_top : ((2 ^ s : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [ENNReal.coe_inv (by positivity : (2 ^ s : ℝ≥0) ≠ 0)]
  calc Δ.trace * (((2 ^ s : ℝ≥0) : ℝ≥0∞)⁻¹) *
        (((2 ^ s : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2))
      = Δ.trace * ((((2 ^ s : ℝ≥0) : ℝ≥0∞)⁻¹ * ((2 ^ s : ℝ≥0) : ℝ≥0∞)) *
          ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2)) := by ring
    _ = Δ.trace * ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2) := by
        rw [ENNReal.inv_mul_cancel h2s_ne0 h2s_top, one_mul]

private lemma expectedCost_bbhtTrial_of_best (hn : 1 ≤ n) (f : Fin d → ℤ) (s : ℕ) (hs : s ≤ n)
    (y : Fin d) (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → σ DurrHoyerVar.best = (y.val : ℤ)) :
    expectedCost (thresholdOracleCalls f) (bbhtTrial f s) Δ =
      (Δ.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
        ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2) := by
  rw [bbhtTrial, expectedCost_qIf]
  have hskip : expectedCost (thresholdOracleCalls f) skip
      (Δ.restrict fun σ ↦ ¬ σ DurrHoyerVar.improved = 0) = 0 := rfl
  rw [hskip, add_zero, expectedCost_dispatchFin_eq_sum]
  rw [Finset.sum_eq_single y]
  · have hres : (Δ.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).restrict
        (fun σ ↦ σ DurrHoyerVar.best = (y.val : ℤ)) =
        Δ.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0) := by
      refine Subtype.ext <| funext fun σ ↦ ?_
      by_cases hσ : Δ σ = 0
      · simp [hσ]
      · simp [hΔ σ hσ]
    rw [hres, expectedCost_bbhtTrialBody hn f s hs y]
  · intro z _ hzy
    have hzero : (Δ.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).restrict
        (fun σ ↦ σ DurrHoyerVar.best = (z.val : ℤ)) = 0 := by
      refine Subtype.ext <| funext fun σ ↦ ?_
      by_cases hσ : Δ σ = 0
      · simp [hσ]
      · have hne : σ DurrHoyerVar.best ≠ (z.val : ℤ) := by
          rw [hΔ σ hσ]
          exact fun heq ↦ hzy (fin_val_int_injective d heq.symm)
        simp [hne]
    rw [hzero, expectedCost_bbhtTrialBody hn f s hs z]
    simp
  · intro hy; exact (hy (Finset.mem_univ y)).elim

private lemma expectedCost_bbhtStage_of_best (hn : 1 ≤ n) (f : Fin d → ℤ) (s : ℕ) (hs : s ≤ n)
    (y : Fin d) (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → σ DurrHoyerVar.best = y.val ∧ σ DurrHoyerVar.improved = 0) :
    expectedCost (thresholdOracleCalls f) (bbhtStage f s) Δ =
      Δ.trace * ENNReal.ofReal (fourTrialStageCost (smallerSet f y).card d s) := by
  have hΔb : ∀ σ, Δ σ ≠ 0 → σ DurrHoyerVar.best = y.val := fun σ h ↦ (hΔ σ h).1
  have hΔ0 : Δ.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0) = Δ := by
    refine Subtype.ext <| funext fun σ ↦ ?_
    by_cases hσ : Δ σ = 0
    · simp [hσ]
    · simp [(hΔ σ hσ).2]
  have ht_spec := HasPassWP_bbhtTrial hn f s hs
  have hfail_one : (smallerSet f y).card = 0 →
      avgFail (2 ^ s) (smallerSet f y).card d = 1 := fun h0 ↦ by
    simp [h0, avgFail]
  have hstep : ∀ (Δ' : CQState (Store DurrHoyerVar) d),
      (∀ σ, Δ' σ ≠ 0 → σ DurrHoyerVar.best = y.val) →
      (∀ τ, (((interp (bbhtTrial f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)) τ ≠ 0 → τ DurrHoyerVar.best = y.val) ∧
      (((interp (bbhtTrial f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace =
        (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
          ENNReal.ofReal (avgFail (2 ^ s) (smallerSet f y).card d) := by
    intro Δ' hΔ'
    refine ⟨?_, ?_⟩
    · intro τ hτ
      have hτ' : ((interp (bbhtTrial f s)).toStateFun Δ') τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
      have hi0 : τ DurrHoyerVar.improved = 0 := by by_contra hne; simp [hne] at hτ
      exact support_of_wp_eq_top (bbhtTrial f s)
        (fun τ' ↦ τ' DurrHoyerVar.improved = 0 → τ' DurrHoyerVar.best = y.val) Δ'
        (fun σ hσ ↦ by
          have hby := hΔ' σ hσ
          have heq : (fun τ' : Store DurrHoyerVar ↦
              ⌜τ' DurrHoyerVar.improved = 0 → τ' DurrHoyerVar.best = y.val⌝) =
              clAssert (n := n) (fun a b ↦ if a = 0 → b = y.val then 1 else 0) := by
            simpa using (clAssert_eq_ofProp (n := n) (fun a b ↦ a = 0 → b = y.val)).symm
          rw [heq]
          by_cases hi : σ DurrHoyerVar.improved = 0
          · apply Subtype.ext
            rw [(ht_spec.2 _ (fun _ _ ↦ by split_ifs <;> norm_num) σ).2.2 y hi hby]
            by_cases h0 : (smallerSet f y).card = 0
            · have hf1 : avgFail (2 ^ s) 0 d = 1 := by simpa [h0] using hfail_one h0
              simp only [h0, hf1, ↓reduceIte, true_imp_iff, mul_one, add_zero, one_smul]
              rfl
            · have hne : ((smallerSet f y).card : ℝ) ≠ 0 := by exact_mod_cast h0
              have hsum : ∑ x ∈ smallerSet f y, (if (1 : ℤ) = 0 → (x.val : ℤ) =
                y.val then (1 : ℝ) else 0) =
                  (smallerSet f y).card := by simp
              simp only [h0, ↓reduceIte, true_imp_iff, hsum, mul_one, div_mul_cancel₀ _ hne,
                add_sub_cancel, one_smul]
              rfl
          · rw [(ht_spec.2 _ (fun _ _ ↦ by split_ifs <;> norm_num) σ).1 hi]
            apply Subtype.ext
            rw [clAssert_apply_one _ (fun _ _ ↦ by split_ifs <;> norm_num)]
            simp [hi]) τ hτ' hi0
    · have hexp : 𝔼[(interp (bbhtTrial f s)).toStateFun Δ' ⊨
          fun τ ↦ ⌜τ DurrHoyerVar.improved = 0⌝] =
          avgFail (2 ^ s) (smallerSet f y).card d *
            (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace := by
        rw [← expect_wp]
        have heq : (fun τ : Store DurrHoyerVar ↦ ⌜τ DurrHoyerVar.improved = 0⌝) =
            clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0) := by
          simpa using (clAssert_eq_ofProp (n := n) (fun a _ ↦ a = 0)).symm
        rw [heq]
        have hsp_i : 𝔼[Δ' ⊨ wp (bbhtTrial f s) (clAssert (n :=
          n) (fun a _ ↦ if a = 0 then 1 else 0))] =
            𝔼[Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0) ⊨
              wp (bbhtTrial f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0))] +
            𝔼[Δ'.restrict (fun σ ↦ ¬ σ DurrHoyerVar.improved = 0) ⊨
              wp (bbhtTrial f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0))] := by
          simpa using expect_ite_partition (fun σ : Store DurrHoyerVar ↦
            σ DurrHoyerVar.improved = 0)
            Δ' (wp (bbhtTrial f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0)))
            (wp (bbhtTrial f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0)))
        rw [hsp_i]
        have hzero : 𝔼[Δ'.restrict (fun σ ↦ ¬ σ DurrHoyerVar.improved = 0) ⊨
            wp (bbhtTrial f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0))] = 0 := by
          have hbd0 : ∀ a b : ℤ, 0 ≤ (if a = 0 then (1 : ℝ) else 0) ∧
              (if a = 0 then (1 : ℝ) else 0) ≤ 1 := fun _ _ ↦ by split_ifs <;> norm_num
          rw [expect_eq_tsum]
          refine (tsum_congr fun σ ↦ ?_).trans tsum_zero
          by_cases hi : σ DurrHoyerVar.improved = 0
          · simp [hi]
          · rw [(ht_spec.2 _ hbd0 σ).1 hi]
            simp [clAssert_apply_one _ hbd0, hi]
        rw [hzero, add_zero, expect_eq_tsum, CQState.coe_trace_eq_tsum, ← tsum_mul_left]
        refine tsum_congr fun σ ↦ ?_
        by_cases hσ : Δ' σ = 0
        · simp [hσ]
        · by_cases hi : σ DurrHoyerVar.improved = 0
          · rw [(ht_spec.2 _ (fun _ _ ↦ by split_ifs <;> norm_num) σ).2.2 y hi (hΔ' σ hσ)]
            simp [hi, HermitianMat.inner_smul_left]
          · simp [hi]
      rw [expect_ofProp] at hexp
      have hreal : (((interp (bbhtTrial f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace =
          (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
            ENNReal.ofReal (avgFail (2 ^ s) (smallerSet f y).card d) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (avgFail_nonneg _ _ _), ← ENNReal.coe_mul]
        congr 1
        apply NNReal.coe_inj.mp
        push_cast
        linarith
      exact hreal
  -- Unroll the 4 sequential trials!
  have hcost_seq (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → σ DurrHoyerVar.best = y.val) :
      expectedCost (thresholdOracleCalls f) (bbhtTrial f s) Δ' =
        (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
          ENNReal.ofReal ((((2 ^ s : ℕ) : ℝ) - 1) / 2) :=
    expectedCost_bbhtTrial_of_best hn f s hs y Δ' hΔ'
  have hstep_res (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → σ DurrHoyerVar.best = y.val) :
      (∀ τ, (((interp (bbhtTrial f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)) τ ≠ 0 → τ DurrHoyerVar.best = y.val) ∧
      (((interp (bbhtTrial f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace =
        (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
          ENNReal.ofReal (avgFail (2 ^ s) (smallerSet f y).card d) :=
    hstep Δ' hΔ'
  set q := avgFail (2 ^ s) (smallerSet f y).card d
  set c := (((2 ^ s : ℕ) : ℝ) - 1) / 2
  have hq0 : 0 ≤ q := avgFail_nonneg _ _ _
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ s)
    dsimp [c]; linarith
  have htrial_split (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → σ DurrHoyerVar.best = y.val) :
      ∀ (m : ℕ),
        expectedCost (thresholdOracleCalls f)
          (Nat.recOn m skip (fun _ acc ↦ bbhtTrial f s ;; acc)) Δ' =
          (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
            ENNReal.ofReal (c * ∑ r ∈ Finset.range m, q ^ r) := by
    intro m
    induction m generalizing Δ' with
    | zero => simp
    | succ m ih =>
        dsimp only
        rw [expectedCost_qSeq, hcost_seq Δ' hΔ']
        set Δ₁ := (interp (bbhtTrial f s)).toStateFun Δ'
        have hΔ₁_best : ∀ σ, Δ₁ σ ≠ 0 → σ DurrHoyerVar.improved = 0 →
            σ DurrHoyerVar.best = y.val := fun σ hσ hi ↦
          (hstep_res Δ' hΔ').1 σ (by simp [Δ₁, hσ, hi])
        have hrest_eq : ∀ (r : ℕ) (Δ₂ : CQState (Store DurrHoyerVar) d),
            expectedCost (thresholdOracleCalls f)
              (Nat.recOn r skip (fun _ acc ↦ bbhtTrial f s ;; acc)) Δ₂ =
            expectedCost (thresholdOracleCalls f)
              (Nat.recOn r skip (fun _ acc ↦ bbhtTrial f s ;; acc))
              (Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) := by
          intro r
          induction r with
          | zero => intro Δ₂; simp
          | succ r ihr =>
              intro Δ₂
              dsimp only
              rw [expectedCost_qSeq, expectedCost_qSeq]
              have hres_eq : (Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).restrict
                  (fun σ ↦ σ DurrHoyerVar.improved = 0) =
                  Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0) :=
                restrict_restrict_of_imp _ _ (fun _ h ↦ h) Δ₂
              have h1_eq : expectedCost (thresholdOracleCalls f) (bbhtTrial f s) Δ₂ =
                  expectedCost (thresholdOracleCalls f) (bbhtTrial f s)
                    (Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) := by
                simp only [bbhtTrial, expectedCost_qIf, expectedCost_skip, add_zero, hres_eq]
              rw [h1_eq]
              congr 1
              rw [ihr ((interp (bbhtTrial f s)).toStateFun Δ₂),
                ihr ((interp (bbhtTrial f s)).toStateFun
                  (Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)))]
              refine congrArg (expectedCost (thresholdOracleCalls f) _) ?_
              refine Subtype.ext <| funext fun σ ↦ ?_
              simp only [CQState.restrict_coe]
              by_cases hi : σ DurrHoyerVar.improved = 0
              · refine Subtype.ext ?_
                have hzero_r : (Δ₂.restrict (fun σ ↦ ¬ σ DurrHoyerVar.improved = 0)).restrict
                    (fun σ ↦ σ DurrHoyerVar.improved = 0) = 0 :=
                  Subtype.ext <| funext fun τ ↦ by
                    by_cases h : τ DurrHoyerVar.improved = 0 <;> simp [h]
                simp only [bbhtTrial, interp_qIf, QMonad.Q.toStateFun_cqIf, interp_skip,
                  CQState.add_coe, PartialDensityOperator.add_coe, hres_eq,
                  CQState.restrict_coe, hi, ↓reduceIte, not_true_eq_false,
                  QMonad.Q.toStateFun_pure]
              · simp only [hi, ↓reduceIte]
        rw [hrest_eq m Δ₁, ih _ (fun σ hσ ↦ (hstep_res Δ' hΔ').1 σ hσ),
          restrict_restrict_of_imp _ _ (fun _ h ↦ h) Δ₁,
          (hstep_res Δ' hΔ').2]
        rw [mul_assoc, ← mul_add, ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add hc0
          (mul_nonneg hq0 (mul_nonneg hc0 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)))]
        congr 2
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_add, mul_one, ← Finset.mul_sum, pow_succ']
        ring
  have h4 := htrial_split Δ hΔb 4
  have h4_eq : expectedCost (thresholdOracleCalls f)
      (Nat.recOn 4 skip (fun _ acc ↦ bbhtTrial f s ;; acc)) Δ =
      expectedCost (thresholdOracleCalls f) (bbhtStage f s) Δ := by
    change expectedCost _ (bbhtTrial f s ;; bbhtTrial f s ;; bbhtTrial f s ;; bbhtTrial f s ;;
      skip) Δ = _
    simp only [bbhtStage, expectedCost_qSeq, expectedCost_skip, add_zero]
  rw [h4_eq, hΔ0] at h4
  simpa [fourTrialStageCost, c, q] using h4

private lemma expectedCost_bbhtPassFrom_of_best (hn : 1 ≤ n) (f : Fin d → ℤ) (L : ℕ)
    (hL : L ≤ n + 1) (y : Fin d) (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → σ DurrHoyerVar.best = y.val ∧ σ DurrHoyerVar.improved = 0) :
    expectedCost (thresholdOracleCalls f) (bbhtPassFrom f L) Δ =
      Δ.trace * ENNReal.ofReal (fourTrialPassCost (smallerSet f y).card d L) := by
  -- Helper: any `bbhtStage f s` leaves `improved = 0` sub-state supported on `best = y`,
  -- with trace scaled by `fourTrialStageFail`, and acts as `skip` when `improved ≠ 0`.
  have hstage_restrict (s : ℕ) (hs : s ≤ n) (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → σ DurrHoyerVar.improved = 0 → σ DurrHoyerVar.best = y.val) :
      (∀ τ, (((interp (bbhtStage f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)) τ ≠ 0 → τ DurrHoyerVar.best = y.val) ∧
      (((interp (bbhtStage f s)).toStateFun Δ').restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace =
        (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
          ENNReal.ofReal (fourTrialStageFail (smallerSet f y).card d s) := by
    have hsp := HasPassWP_bbhtStage hn f s hs
    have hfail1 : (smallerSet f y).card = 0 →
        fourTrialStageFail (smallerSet f y).card d s = 1 := fun h0 ↦ by
      simp [fourTrialStageFail, h0, avgFail]
    constructor
    · intro τ hτ
      have hτ' : ((interp (bbhtStage f s)).toStateFun Δ') τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
      have hi0 : τ DurrHoyerVar.improved = 0 := by by_contra hne; simp [hne] at hτ
      exact support_of_wp_eq_top (bbhtStage f s)
        (fun τ' ↦ τ' DurrHoyerVar.improved = 0 → τ' DurrHoyerVar.best = y.val) Δ'
        (fun σ hσ ↦ by
          have heq : (fun τ' : Store DurrHoyerVar ↦
              ⌜τ' DurrHoyerVar.improved = 0 → τ' DurrHoyerVar.best = y.val⌝) =
              clAssert (n := n) (fun a b ↦ if a = 0 → b = y.val then 1 else 0) := by
            simpa using (clAssert_eq_ofProp (n := n) (fun a b ↦ a = 0 → b = y.val)).symm
          rw [heq]
          by_cases hi : σ DurrHoyerVar.improved = 0
          · apply Subtype.ext
            rw [(hsp.2 _ (fun _ _ ↦ by split_ifs <;> norm_num) σ).2.2 y hi (hΔ' σ hσ hi)]
            by_cases h0 : (smallerSet f y).card = 0
            · have hf1 : fourTrialStageFail 0 d s = 1 := by simpa [h0] using hfail1 h0
              simp only [h0, hf1, ↓reduceIte, true_imp_iff, mul_one, add_zero, one_smul]
              rfl
            · have hne : ((smallerSet f y).card : ℝ) ≠ 0 := by exact_mod_cast h0
              have hsum : ∑ x ∈ smallerSet f y, (if (1 : ℤ) = 0 → (x.val : ℤ) =
                y.val then (1 : ℝ) else 0) =
                  (smallerSet f y).card := by simp
              simp only [h0, ↓reduceIte, true_imp_iff, hsum, mul_one, div_mul_cancel₀ _ hne,
                add_sub_cancel, one_smul]
              rfl
          · rw [(hsp.2 _ (fun _ _ ↦ by split_ifs <;> norm_num) σ).1 hi]
            apply Subtype.ext
            rw [clAssert_apply_one _ (fun _ _ ↦ by split_ifs <;> norm_num)]
            simp [hi]) τ hτ' hi0
    · have hexp : 𝔼[(interp (bbhtStage f s)).toStateFun Δ' ⊨
          fun τ ↦ ⌜τ DurrHoyerVar.improved = 0⌝] =
          fourTrialStageFail (smallerSet f y).card d s *
            (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace := by
        rw [← expect_wp]
        have heq : (fun τ : Store DurrHoyerVar ↦ ⌜τ DurrHoyerVar.improved = 0⌝) =
            clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0) := by
          simpa using (clAssert_eq_ofProp (n := n) (fun a _ ↦ a = 0)).symm
        rw [heq]
        have hsp_i : 𝔼[Δ' ⊨ wp (bbhtStage f s) (clAssert (n :=
          n) (fun a _ ↦ if a = 0 then 1 else 0))] =
            𝔼[Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0) ⊨
              wp (bbhtStage f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0))] +
            𝔼[Δ'.restrict (fun σ ↦ ¬ σ DurrHoyerVar.improved = 0) ⊨
              wp (bbhtStage f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0))] := by
          simpa using expect_ite_partition (fun σ : Store DurrHoyerVar ↦
            σ DurrHoyerVar.improved = 0)
            Δ' (wp (bbhtStage f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0)))
            (wp (bbhtStage f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0)))
        rw [hsp_i]
        have hzero : 𝔼[Δ'.restrict (fun σ ↦ ¬ σ DurrHoyerVar.improved = 0) ⊨
            wp (bbhtStage f s) (clAssert (n := n) (fun a _ ↦ if a = 0 then 1 else 0))] = 0 := by
          have hbd0 : ∀ a b : ℤ, 0 ≤ (if a = 0 then (1 : ℝ) else 0) ∧
              (if a = 0 then (1 : ℝ) else 0) ≤ 1 := fun _ _ ↦ by split_ifs <;> norm_num
          rw [expect_eq_tsum]
          refine (tsum_congr fun σ ↦ ?_).trans tsum_zero
          by_cases hi : σ DurrHoyerVar.improved = 0
          · simp [hi]
          · rw [(hsp.2 _ hbd0 σ).1 hi]
            simp [clAssert_apply_one _ hbd0, hi]
        rw [hzero, add_zero, expect_eq_tsum, CQState.coe_trace_eq_tsum, ← tsum_mul_left]
        refine tsum_congr fun σ ↦ ?_
        by_cases hσ : Δ' σ = 0
        · simp [hσ]
        · by_cases hi : σ DurrHoyerVar.improved = 0
          · rw [(hsp.2 _ (fun _ _ ↦ by split_ifs <;> norm_num) σ).2.2 y hi (hΔ' σ hσ hi)]
            simp [hi, HermitianMat.inner_smul_left]
          · simp [hi]
      rw [expect_ofProp] at hexp
      rw [ENNReal.ofReal_eq_coe_nnreal (hsp.1 y).1, ← ENNReal.coe_mul]
      congr 1
      apply NNReal.coe_inj.mp
      push_cast
      linarith
  have hcost_stage_restrict (s : ℕ) (hs : s ≤ n) (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → σ DurrHoyerVar.improved = 0 → σ DurrHoyerVar.best = y.val) :
      expectedCost (thresholdOracleCalls f) (bbhtStage f s) Δ' =
        (Δ'.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace *
          ENNReal.ofReal (fourTrialStageCost (smallerSet f y).card d s) := by
    have htrial_eq (Δ₀ : CQState (Store DurrHoyerVar) d) :
        expectedCost (thresholdOracleCalls f) (bbhtStage f s) Δ₀ =
          expectedCost (thresholdOracleCalls f) (bbhtStage f s)
            (Δ₀.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) := by
      have hskip_t (k : QProg DurrHoyerVar d) (Δ₁ : CQState (Store DurrHoyerVar) d)
          (hk : ∀ Δ₂, expectedCost (thresholdOracleCalls f) k Δ₂ =
            expectedCost (thresholdOracleCalls f) k
              (Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0))) :
          expectedCost (thresholdOracleCalls f) (bbhtTrial f s ;; k) Δ₁ =
            expectedCost (thresholdOracleCalls f) (bbhtTrial f s ;; k)
              (Δ₁.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) := by
        rw [expectedCost_qSeq, expectedCost_qSeq]
        have hres_eq := restrict_restrict_of_imp
          (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.improved = 0)
          (fun σ ↦ σ DurrHoyerVar.improved = 0) (fun _ h ↦ h) Δ₁
        have ht : expectedCost (thresholdOracleCalls f) (bbhtTrial f s) Δ₁ =
            expectedCost (thresholdOracleCalls f) (bbhtTrial f s)
              (Δ₁.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) := by
          simp [bbhtTrial, hres_eq]
        rw [ht, hk ((interp (bbhtTrial f s)).toStateFun Δ₁),
          hk ((interp (bbhtTrial f s)).toStateFun
            (Δ₁.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)))]
        refine congrArg (fun X ↦ expectedCost (thresholdOracleCalls f) (bbhtTrial f s)
          (Δ₁.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) +
          expectedCost (thresholdOracleCalls f) k X) ?_
        refine Subtype.ext <| funext fun σ ↦ ?_
        simp only [CQState.restrict_coe]
        by_cases hi : σ DurrHoyerVar.improved = 0
        · refine Subtype.ext ?_
          have h0_imp : (Δ₁.restrict (fun σ : Store DurrHoyerVar ↦
            σ DurrHoyerVar.improved = 0)).restrict
              (fun σ : Store DurrHoyerVar ↦ ¬ σ DurrHoyerVar.improved = 0) = 0 :=
            Subtype.ext <| funext fun τ ↦ by by_cases h : τ DurrHoyerVar.improved = 0 <;> simp [h]
          simp only [bbhtTrial, interp_qIf, QMonad.Q.toStateFun_cqIf, interp_skip,
            CQState.add_coe, PartialDensityOperator.add_coe, hres_eq, h0_imp,
            CQState.restrict_coe, hi, ↓reduceIte, not_true_eq_false,
            QMonad.Q.toStateFun_pure]
          simp
        · simp only [hi, ↓reduceIte]
      have h1 : ∀ Δ₂, expectedCost (thresholdOracleCalls f) (bbhtTrial f s) Δ₂ =
          expectedCost (thresholdOracleCalls f) (bbhtTrial f s)
            (Δ₂.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0)) := fun Δ₂ ↦ by
        simp [bbhtTrial, restrict_restrict_of_imp (fun σ : Store DurrHoyerVar ↦
          σ DurrHoyerVar.improved = 0) _ (fun _ h ↦ h)]
      exact hskip_t _ Δ₀ (fun Δ₁ ↦ hskip_t _ Δ₁ (fun Δ₂ ↦ hskip_t _ Δ₂ h1))
    rw [htrial_eq Δ']
    exact expectedCost_bbhtStage_of_best hn f s hs y _ fun σ hσ ↦ by
      by_cases hi : σ DurrHoyerVar.improved = 0
      · have hσ' : Δ' σ ≠ 0 := by intro h0; simp [h0] at hσ
        exact ⟨hΔ' σ hσ' hi, hi⟩
      · simp [hi] at hσ
  -- Stronger inductive hypothesis tracking both the `improved = 0` output sub-state and the cost.
  have hmain : ∀ k ≤ n + 1,
      (∀ τ, (((interp (bbhtPassFrom f k)).toStateFun Δ).restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)) τ ≠ 0 → τ DurrHoyerVar.best = y.val) ∧
      (((interp (bbhtPassFrom f k)).toStateFun Δ).restrict
          (fun σ ↦ σ DurrHoyerVar.improved = 0)).trace =
        Δ.trace * ENNReal.ofReal (fourTrialPassFail (smallerSet f y).card d k) ∧
      expectedCost (thresholdOracleCalls f) (bbhtPassFrom f k) Δ =
        Δ.trace * ENNReal.ofReal (fourTrialPassCost (smallerSet f y).card d k) := by
    intro k hk
    induction k with
    | zero =>
        have hΔ0 : Δ.restrict (fun σ ↦ σ DurrHoyerVar.improved = 0) = Δ := by
          refine Subtype.ext <| funext fun σ ↦ ?_
          by_cases hσ : Δ σ = 0
          · simp [hσ]
          · simp [(hΔ σ hσ).2]
        refine ⟨fun τ hτ ↦ by
            have hτ' : Δ τ ≠ 0 := by intro h0; simp [bbhtPassFrom, h0] at hτ
            exact (hΔ τ hτ').1, ?_, ?_⟩
        · simp [bbhtPassFrom, hΔ0, fourTrialPassFail]
        · simp [bbhtPassFrom, fourTrialPassCost]
    | succ k ih =>
        obtain ⟨hbest, htr, hcost⟩ := ih (by omega)
        set Δk := (interp (bbhtPassFrom f k)).toStateFun Δ
        have hΔk : ∀ σ, Δk σ ≠ 0 → σ DurrHoyerVar.improved = 0 → σ DurrHoyerVar.best = y.val :=
          fun σ hσ hi ↦ hbest σ (by simp [Δk, hσ, hi])
        have hsr := hstage_restrict k (by omega) Δk hΔk
        refine ⟨hsr.1, ?_, ?_⟩
        · rw [bbhtPassFrom, interp_qSeq, QMonad.Q.toStateFun_bind]
          change ((((interp (bbhtStage f k)).toStateFun Δk).restrict
            (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.improved = 0)).trace : ℝ≥0∞) = _
          rw [hsr.2, htr, mul_assoc, ← ENNReal.ofReal_mul (fourTrialPassFail_nonneg _ _ _),
            show fourTrialPassFail (smallerSet f y).card d k *
                fourTrialStageFail (smallerSet f y).card d k =
              fourTrialPassFail (smallerSet f y).card d (k + 1) by
              simp [fourTrialPassFail, Finset.prod_range_succ]]
        · rw [bbhtPassFrom, expectedCost_qSeq, hcost, hcost_stage_restrict k (by omega) Δk hΔk, htr,
            mul_assoc, ← mul_add, ← ENNReal.ofReal_mul (fourTrialPassFail_nonneg _ _ _),
            ← ENNReal.ofReal_add (fourTrialPassCost_nonneg _ _ _)
              (mul_nonneg (fourTrialPassFail_nonneg _ _ _)
                (by unfold fourTrialStageCost
                    have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
                      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
                    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦
                      pow_nonneg (avgFail_nonneg _ _ _) _))),
            show fourTrialPassCost (smallerSet f y).card d k +
                fourTrialPassFail (smallerSet f y).card d k *
                  fourTrialStageCost (smallerSet f y).card d k =
              fourTrialPassCost (smallerSet f y).card d (k + 1) by
              simp [fourTrialPassCost]]
  exact (hmain L hL).2.2

/-- Exact expected threshold-oracle cost of `bbhtPass` partitioned by the initial threshold `y`. -/
theorem expectedCost_bbhtPass (hn : 1 ≤ n) (f : Fin d → ℤ)
    (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = (y.val : ℤ)) :
    expectedCost (thresholdOracleCalls f) (bbhtPass f) Δ =
      ∑ y : Fin d,
        (Δ.restrict (fun σ ↦ σ DurrHoyerVar.best = (y.val : ℤ))).trace *
          ENNReal.ofReal (fourTrialPassCost (smallerSet f y).card d ((n + 1) / 2 + 1)) := by
  rw [bbhtPass, expectedCost_qSeq, expectedCost_assign, thresholdOracleCalls_assignmentCost]
  simp only [Nat.cast_zero, mul_zero, zero_add, interp_assign, QMonad.Q.toStateFun_assign]
  set Δ0 := Δ.assign DurrHoyerVar.improved 0
  have hadd_all := expectedCost_add (Var := DurrHoyerVar) (thresholdOracleCalls f)
  have hsum_cost : ∀ (S : Finset (Fin d)) (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → ∃ y ∈ S, σ DurrHoyerVar.best = y.val),
      expectedCost (thresholdOracleCalls f) (bbhtPassFrom f ((n + 1) / 2 + 1)) Δ' =
        ∑ y ∈ S, expectedCost (thresholdOracleCalls f) (bbhtPassFrom f ((n + 1) / 2 + 1))
          (Δ'.restrict fun σ ↦ σ DurrHoyerVar.best = y.val) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro Δ' hΔ'
        have h0 : Δ' = 0 := Subtype.ext <| funext fun σ ↦ by
          by_contra hne; obtain ⟨_, hy, _⟩ := hΔ' σ hne; exact Finset.notMem_empty _ hy
        subst h0
        simp only [Finset.sum_empty]
        have hz : ∀ k, expectedCost (thresholdOracleCalls f) (bbhtPassFrom f k)
            (0 : CQState (Store DurrHoyerVar) d) = 0 := by
          intro k
          induction k with
          | zero => simp [bbhtPassFrom]
          | succ k ihk =>
              have h0k : (interp (bbhtPassFrom f k)).toStateFun 0 = 0 := by
                have hle := (interp (bbhtPassFrom f k)).trace_toStateFun_le 0
                simp only [CQState.trace_zero, nonpos_iff_eq_zero] at hle
                exact Subtype.ext <| funext fun σ ↦
                  PartialDensityOperator.trace_eq_zero.mp
                    (le_antisymm (((interp (bbhtPassFrom f k)).toStateFun 0).trace_apply_le_trace σ
                      |>.trans_eq hle) zero_le)
              have hzero_cost : ∀ (c : QProg DurrHoyerVar d),
                  expectedCost (thresholdOracleCalls f) c 0 = 0 := by
                intro c
                induction c with
                | «skip» => simp
                | «abort» => simp
                | «assign» x e => simp
                | qMeasure x ℳ => simp
                | qSet => simp
                | qAssign U => simp
                | qSeq c₁ c₂ ih₁ ih₂ =>
                    have h01 : (interp c₁).toStateFun 0 = 0 := by
                      have hle := (interp c₁).trace_toStateFun_le 0
                      simp only [CQState.trace_zero, nonpos_iff_eq_zero] at hle
                      exact Subtype.ext <| funext fun σ ↦ PartialDensityOperator.trace_eq_zero.mp
                        (le_antisymm (((interp c₁).toStateFun 0).trace_apply_le_trace σ
                          |>.trans_eq hle) zero_le)
                    rw [expectedCost_qSeq, ih₁, h01, ih₂, zero_add]
                | qIf b c₁ c₂ ih₁ ih₂ =>
                    have hr1 : (0 : CQState (Store DurrHoyerVar) d).restrict b = 0 :=
                      Subtype.ext <| funext fun σ ↦ by simp
                    have hr2 : (0 : CQState (Store DurrHoyerVar) d).restrict (¬ b ·) = 0 :=
                      Subtype.ext <| funext fun σ ↦ by simp
                    rw [expectedCost_qIf, hr1, hr2, ih₁, ih₂, zero_add]
                | qWhile b body ihb =>
                    rw [expectedCost_qWhile]
                    refine le_antisymm (iSup_le fun m ↦ ?_) bot_le
                    induction m with
                    | zero => simp
                    | succ m ihm =>
                        have hr : (0 : CQState (Store DurrHoyerVar) d).restrict b = 0 :=
                          Subtype.ext <| funext fun σ ↦ by simp
                        have h0b : (interp body).toStateFun 0 = 0 := by
                          have hle := (interp body).trace_toStateFun_le 0
                          simp only [CQState.trace_zero, nonpos_iff_eq_zero] at hle
                          exact Subtype.ext <| funext fun σ ↦
                            PartialDensityOperator.trace_eq_zero.mp
                              (le_antisymm (((interp body).toStateFun 0).trace_apply_le_trace σ
                                |>.trans_eq hle) zero_le)
                        rw [whileRecCost_succ, hr, ihb, h0b, zero_add]
                        exact ihm
              exact hzero_cost _
        exact hz _
    | insert a S ha ih =>
        intro Δ' hΔ'
        set Δa := Δ'.restrict (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.best = a.val)
        set ΔS := Δ'.restrict (fun σ : Store DurrHoyerVar ↦ ¬ σ DurrHoyerVar.best = a.val)
        have hpart : Δ' = Δa.add ΔS
            (by rw [show Δa.trace + ΔS.trace = Δ'.trace from
              CQState.trace_restrict_add_trace_restrict_not _ Δ']; exact Δ'.trace_le_one) :=
          Subtype.ext <| funext fun σ ↦
            Subtype.ext (by by_cases h : σ DurrHoyerVar.best = a.val <;> simp [Δa, ΔS, h])
        conv_lhs => rw [hpart]
        rw [hadd_all, Finset.sum_insert ha]
        refine congrArg₂ (· + ·) rfl ?_
        rw [ih ΔS fun σ hσ ↦ by
            have hσ' : Δ' σ ≠ 0 := fun h0 ↦ by simp [ΔS, h0] at hσ
            have hne : σ DurrHoyerVar.best ≠ a.val := by
              intro heq; simp [ΔS, heq] at hσ
            obtain ⟨y, hy, hby⟩ := hΔ' σ hσ'
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact (hne hby).elim
            · exact ⟨y, hyS, hby⟩]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        congr 1
        refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
        have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
        by_cases hby : σ DurrHoyerVar.best = y.val
        · have hne : (y.val : ℤ) ≠ a.val := fun heq ↦ hya (fin_val_int_injective d heq)
          simp only [ΔS, CQState.restrict_coe, hby, hne, not_false_eq_true, ↓reduceIte]
        · simp only [ΔS, CQState.restrict_coe, hby, ↓reduceIte]
  rw [hsum_cost Finset.univ Δ0 fun σ hσ ↦ by
    obtain ⟨τ, hτeq⟩ : ∃ τ : Store DurrHoyerVar, τ.subst DurrHoyerVar.improved 0 = σ ∧ Δ τ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hσ
      apply Subtype.ext
      simp only [Δ0]
      exact (tsum_congr fun x ↦ by simp [hnone x.1 x.2]).trans tsum_zero
    obtain ⟨y, hby⟩ := hΔ τ hτeq.2
    exact ⟨y, Finset.mem_univ y, by rw [← hτeq.1]; simp [Store.subst, hby]⟩]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [expectedCost_bbhtPassFrom_of_best hn f ((n + 1) / 2 + 1) (by omega) y]
  · congr 1
    change (((Δ.assign DurrHoyerVar.improved 0).restrict
        (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.best = (y.val : ℤ))).trace : ℝ≥0∞) =
      ((Δ.restrict (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.best = (y.val : ℤ))).trace : ℝ≥0∞)
    rw [CQState.restrict_assign, CQState.trace_assign]
    congr 2
  · intro σ hσ
    have hby : σ DurrHoyerVar.best = y.val := by by_contra hne; simp [hne] at hσ
    have hσ0 : Δ0 σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
    obtain ⟨τ, hτeq, _⟩ : ∃ τ : Store DurrHoyerVar, τ.subst DurrHoyerVar.improved 0 =
      σ ∧ Δ τ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hσ0
      apply Subtype.ext
      simp only [Δ0]
      exact (tsum_congr fun x ↦ by simp [hnone x.1 x.2]).trans tsum_zero
    exact ⟨hby, by rw [← hτeq]; simp [Store.subst]⟩

/-! ### Query-counter monotonicity, exact tracking, and overshoot bound -/

private noncomputable def expectedQ (Δ : CQState (Store DurrHoyerVar) d) : ℝ≥0∞ :=
  ∑' σ, (Δ σ).trace * ((σ DurrHoyerVar.q).toNat : ℝ≥0∞)

private lemma expectedQ_zero : expectedQ (n := n) 0 = 0 := by simp [expectedQ]

private lemma expectedQ_add (Δ₁ Δ₂ : CQState (Store DurrHoyerVar) d)
    (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    expectedQ (Δ₁.add Δ₂ h) = expectedQ Δ₁ + expectedQ Δ₂ := by
  simp only [expectedQ, CQState.add_coe, PartialDensityOperator.trace_add, ENNReal.coe_add,
    add_mul, ENNReal.tsum_add]

private lemma expectedQ_sum {ι : Type*} [Fintype ι] (Δ : ι → CQState (Store DurrHoyerVar) d)
    (h : ∑ i, (Δ i).trace ≤ 1) :
    expectedQ (CQState.sum Δ h) = ∑ i, expectedQ (Δ i) := by
  simp only [expectedQ, CQState.sum_coe, PartialDensityOperator.trace_sum,
    ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable

private lemma expectedQ_restrict_add_not (p : Store DurrHoyerVar → Prop) [DecidablePred p]
    (Δ : CQState (Store DurrHoyerVar) d) :
    expectedQ (Δ.restrict p) + expectedQ (Δ.restrict (¬ p ·)) = expectedQ Δ := by
  simp only [expectedQ, ← ENNReal.tsum_add]
  refine tsum_congr fun σ ↦ ?_
  by_cases hp : p σ <;> simp [hp]

private lemma expectedQ_map (g : Store DurrHoyerVar → Store DurrHoyerVar)
    (Δ : CQState (Store DurrHoyerVar) d) :
    expectedQ (Δ.map g) = ∑' σ, (Δ σ).trace * (((g σ) DurrHoyerVar.q).toNat : ℝ≥0∞) := by
  simp only [expectedQ]
  have hpoint (σ' : Store DurrHoyerVar) :
      (((Δ.map g) σ').trace : ℝ≥0∞) * ((σ' DurrHoyerVar.q).toNat : ℝ≥0∞) =
        ∑' σ : {σ // g σ = σ'},
          ((Δ σ.1).trace : ℝ≥0∞) * (((g σ.1) DurrHoyerVar.q).toNat : ℝ≥0∞) := by
    have htr : (((Δ.map g) σ').trace : ℝ≥0∞) =
        ∑' σ : {σ // g σ = σ'}, ((Δ σ.1).trace : ℝ≥0∞) := by
      have hs : Summable (fun σ : {σ // g σ = σ'} ↦ (Δ σ.1).1) := Δ.summable.subtype _
      have hreal : ((Δ.map g) σ').1.trace = ∑' σ : {σ // g σ = σ'}, (Δ σ.1).1.trace :=
        HermitianMat.trace_tsum hs
      have hnn : ∀ (ρ : 𝒟 (Fin d)), (ρ.trace : ℝ≥0∞) = ENNReal.ofReal ρ.1.trace := fun ρ ↦ by
        rw [← ENNReal.ofReal_coe_nnreal, PartialDensityOperator.coe_trace]
      have hsum_r : Summable (fun σ : {σ // g σ = σ'} ↦ (Δ σ.1).1.trace) :=
        Δ.summable_trace_val.subtype _
      have htsum_eq := ENNReal.ofReal_tsum_of_nonneg
        (f := fun σ : {σ // g σ = σ'} ↦ (Δ σ.1).1.trace)
        (fun σ ↦ (Δ σ.1).trace_val_nonneg) hsum_r
      rw [hnn, hreal, htsum_eq]
      exact tsum_congr fun σ ↦ (hnn (Δ σ.1)).symm
    rw [htr, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun σ ↦ by rw [σ.2]
  rw [tsum_congr hpoint]
  exact ENNReal.tsum_fiberwise (fun σ ↦
    ((Δ σ).trace : ℝ≥0∞) * (((g σ) DurrHoyerVar.q).toNat : ℝ≥0∞)) g

private lemma expectedQ_assign_of_ne (v : DurrHoyerVar) (hv : v ≠ DurrHoyerVar.q)
    (e : Expr DurrHoyerVar) (Δ : CQState (Store DurrHoyerVar) d) :
    expectedQ (Δ.assign v e) = expectedQ Δ := by
  rw [CQState.assign, expectedQ_map]
  exact tsum_congr fun σ ↦ by rw [Store.subst_of_ne σ v DurrHoyerVar.q e hv.symm]

private lemma expectedQ_assign_q_add (m : ℕ) (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q) :
    expectedQ (Δ.assign DurrHoyerVar.q (fun σ ↦ σ DurrHoyerVar.q + m)) =
      expectedQ Δ + Δ.trace * m := by
  rw [CQState.assign, expectedQ_map]
  have hadd : (∑' σ, ((Δ σ).trace : ℝ≥0∞) *
      (((σ.subst DurrHoyerVar.q (fun τ ↦ τ DurrHoyerVar.q + m)) DurrHoyerVar.q).toNat : ℝ≥0∞)) =
      ∑' σ, (((Δ σ).trace : ℝ≥0∞) * ((σ DurrHoyerVar.q).toNat : ℝ≥0∞) +
        ((Δ σ).trace : ℝ≥0∞) * (m : ℝ≥0∞)) := by
    refine tsum_congr fun σ ↦ ?_
    by_cases hσ : Δ σ = 0
    · simp [hσ]
    · have hnn : 0 ≤ σ DurrHoyerVar.q := hΔ σ hσ
      have hgq : ((σ.subst DurrHoyerVar.q (fun τ ↦ τ DurrHoyerVar.q + m)) DurrHoyerVar.q).toNat =
          (σ DurrHoyerVar.q).toNat + m := by simp only [Store.subst_self]; omega
      rw [hgq, Nat.cast_add, mul_add]
  rw [hadd, ENNReal.tsum_add, ENNReal.tsum_mul_right,
    CQState.trace_eq_tsum, ENNReal.coe_tsum Δ.summable_trace]
  rfl

private lemma expectedQ_qSet (Δ : CQState (Store DurrHoyerVar) d) :
    expectedQ Δ.qSet = expectedQ Δ := by
  refine tsum_congr fun σ ↦ ?_
  have htr : ((Δ.qSet σ).trace : ℝ≥0∞) = (Δ σ).trace := by
    rw [CQState.qSet_val, PartialDensityOperator.trace_single]
    congr 1
  rw [htr]

private lemma expectedQ_qAssign (U : Unitary d) (Δ : CQState (Store DurrHoyerVar) d) :
    expectedQ (Δ.qAssign U) = expectedQ Δ := by
  simp only [expectedQ, CQState.qAssign_val]
  refine tsum_congr fun σ ↦ ?_
  congr 1; congr 1; ext
  simp [PartialDensityOperator.coe_trace, PartialDensityOperator.conj_coe,
    HermitianMat.trace_conj_unitary]

private lemma expectedQ_qMeasurement_of_ne (v : DurrHoyerVar) (hv : v ≠ DurrHoyerVar.q)
    (Δ : CQState (Store DurrHoyerVar) d) :
    expectedQ (Δ.qMeasurement v compCompleteMeasurement.toMeasurement) = expectedQ Δ := by
  rw [CQState.qMeasurement, expectedQ_sum]
  simp_rw [expectedQ_assign_of_ne v hv]
  simp only [expectedQ, ← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable), ← Finset.sum_mul]
  refine tsum_congr fun σ ↦ ?_
  congr 1
  rw [← ENNReal.ofNNReal_finsetSum]
  congr 1
  ext
  simpa using compCompleteMeasurement.sum_trace_conj (A := (Δ σ).1)

private lemma expectedQ_ωSup (ch : OmegaCompletePartialOrder.Chain (CQState (Store DurrHoyerVar)
  d)) :
    expectedQ (OmegaCompletePartialOrder.ωSup ch) = ⨆ k, expectedQ (ch k) := by
  have htr_sup (σ : Store DurrHoyerVar) :
      (((OmegaCompletePartialOrder.ωSup ch) σ).trace : ℝ≥0∞) = ⨆ k, ((ch k σ).trace : ℝ≥0∞) := by
    let cσ : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
      ⟨fun k ↦ ch k σ, fun _ _ h ↦ ch.monotone h σ⟩
    have ht := PartialDensityOperator.tendsto_trace_ωSup cσ
    have hmono : Monotone (fun k ↦ (ch k σ).trace) := fun _ _ h ↦
      PartialDensityOperator.trace_mono (ch.monotone h σ)
    have heq : (OmegaCompletePartialOrder.ωSup cσ).trace = ⨆ k, (ch k σ).trace :=
      (isLUB_of_tendsto_atTop hmono ht).ciSup_eq.symm
    change ((OmegaCompletePartialOrder.ωSup cσ).trace : ℝ≥0∞) = _
    rw [heq, ENNReal.coe_iSup ⟨1, by rintro _ ⟨k, rfl⟩; exact (ch k σ).trace_le_one⟩]
  have hterm (σ : Store DurrHoyerVar) :
      (((OmegaCompletePartialOrder.ωSup ch) σ).trace : ℝ≥0∞) * ((σ DurrHoyerVar.q).toNat : ℝ≥0∞) =
        ⨆ k, ((ch k σ).trace : ℝ≥0∞) * ((σ DurrHoyerVar.q).toNat : ℝ≥0∞) := by
    rw [htr_sup, ENNReal.iSup_mul]
  simp only [expectedQ, hterm]
  rw [ENNReal.tsum_eq_iSup_sum]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  conv_rhs => rw [iSup_comm]
  refine iSup_congr fun s ↦ ?_
  have hmono_s (σ : Store DurrHoyerVar) :
      Monotone (fun k ↦ ((ch k σ).trace : ℝ≥0∞) * ((σ DurrHoyerVar.q).toNat : ℝ≥0∞)) :=
    fun _ _ h ↦ mul_le_mul_left
      (ENNReal.coe_le_coe.mpr (PartialDensityOperator.trace_mono (ch.monotone h σ))) _
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      simp_rw [Finset.sum_insert ha]
      have hms : Monotone (fun k ↦
        ∑ σ ∈ s, ((ch k σ).trace : ℝ≥0∞) * ((σ DurrHoyerVar.q).toNat : ℝ≥0∞)) :=
        fun _ _ h ↦ Finset.sum_le_sum fun σ _ ↦ hmono_s σ h
      exact ENNReal.iSup_add_iSup_of_monotone (hmono_s a) hms

private lemma markov_q (Q : ℕ) (Δ : CQState (Store DurrHoyerVar) d) :
    (Δ.restrict (fun σ ↦ (Q : ℤ) ≤ σ DurrHoyerVar.q)).trace * (Q : ℝ≥0∞) ≤ expectedQ Δ := by
  rw [CQState.trace_eq_tsum, ENNReal.coe_tsum (Δ.restrict _).summable_trace,
    ← ENNReal.tsum_mul_right, expectedQ]
  refine ENNReal.tsum_le_tsum fun σ ↦ ?_
  by_cases hQ : (Q : ℤ) ≤ σ DurrHoyerVar.q
  · simp only [CQState.restrict_coe, hQ, ↓reduceIte]
    gcongr
    exact_mod_cast (by omega : Q ≤ (σ DurrHoyerVar.q).toNat)
  · simp [hQ]

private lemma expectedQ_le_of_support (M : ℕ) (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → σ DurrHoyerVar.q ≤ (M : ℤ)) :
    expectedQ Δ ≤ Δ.trace * (M : ℝ≥0∞) := by
  rw [expectedQ, CQState.trace_eq_tsum, ENNReal.coe_tsum Δ.summable_trace,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun σ ↦ ?_
  by_cases hσ : Δ σ = 0
  · simp [hσ]
  · gcongr
    exact_mod_cast (by have := hΔ σ hσ; omega : (σ DurrHoyerVar.q).toNat ≤ M)

/-- Exact lockstep tracking between `σ q` and `expectedCost (thresholdOracleCalls f)`. -/
private def ExactQCost (f : Fin d → ℤ) (c : QProg DurrHoyerVar d) : Prop :=
  (∀ (q₀ : ℤ) (σ : Store DurrHoyerVar), q₀ ≤ σ DurrHoyerVar.q →
    wp c (fun τ ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝) σ = ⊤) ∧
  (∀ Δ : CQState (Store DurrHoyerVar) d, (∀ σ, Δ σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q) →
    expectedQ ((interp c).toStateFun Δ) =
      expectedQ Δ + expectedCost (thresholdOracleCalls f) c Δ)

private lemma ExactQCost.skip (f : Fin d → ℤ) : ExactQCost f .skip :=
  ⟨fun _ _ h ↦ by simp [h], fun Δ _ ↦ by simp⟩

private lemma ExactQCost.seq {f : Fin d → ℤ} {c₁ c₂ : QProg DurrHoyerVar d}
    (h₁ : ExactQCost f c₁) (h₂ : ExactQCost f c₂) : ExactQCost f (c₁ ;; c₂) := by
  refine ⟨fun q₀ σ hq ↦ ?_, fun Δ hΔ ↦ ?_⟩
  · rw [wp_qSeq]
    refine top_unique ?_
    have hle : (fun τ : Store DurrHoyerVar ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝) ≤
        wp c₂ (fun τ ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝) := fun τ ↦ by
      by_cases hτ : q₀ ≤ τ DurrHoyerVar.q
      · simp [hτ, h₂.1 q₀ τ hτ]
      · simp [hτ]
    exact (h₁.1 q₀ σ hq).ge.trans (wp_mono c₁ hle σ)
  · rw [interp_qSeq, QMonad.Q.toStateFun_bind, expectedCost_qSeq, h₂.2, h₁.2 Δ hΔ, add_assoc]
    exact support_of_wp_eq_top c₁ (fun τ ↦ 0 ≤ τ DurrHoyerVar.q) Δ fun σ hσ ↦ h₁.1 0 σ (hΔ σ hσ)

private lemma ExactQCost.qIf {f : Fin d → ℤ} (b : Store DurrHoyerVar → Prop) [DecidablePred b]
    {c₁ c₂ : QProg DurrHoyerVar d} (h₁ : ExactQCost f c₁) (h₂ : ExactQCost f c₂) :
    ExactQCost f (.qIf b c₁ c₂) := by
  refine ⟨fun q₀ σ hq ↦ by simp only [wp_qIf]; split_ifs; exacts [h₁.1 q₀ σ hq, h₂.1 q₀ σ hq],
    fun Δ hΔ ↦ ?_⟩
  rw [interp_qIf, QMonad.Q.toStateFun_cqIf, expectedQ_add, expectedCost_qIf,
    h₁.2 _ (fun σ hσ ↦ hΔ σ (fun h0 ↦ by simp [h0] at hσ)),
    h₂.2 _ (fun σ hσ ↦ hΔ σ (fun h0 ↦ by simp [h0] at hσ))]
  rw [← expectedQ_restrict_add_not b Δ]
  ring

private lemma ExactQCost.dispatchFin {f : Fin d → ℤ} (N : ℕ) (e : Expr DurrHoyerVar)
    (prog : Fin N → QProg DurrHoyerVar d) (h : ∀ m : Fin N, ExactQCost f (prog m)) :
    ExactQCost f (dispatchFin N e prog) := by
  have haux : ∀ l : List (Fin N), ExactQCost f (dispatchList e (fun m : Fin N ↦
    (m.val : ℤ)) prog l) := by
    intro l
    induction l with
    | nil => exact .skip f
    | cons a rest ih => exact .qIf _ (h a) ih
  exact haux (List.finRange N)

private lemma ExactQCost.assign_of_ne (f : Fin d → ℤ) (v : DurrHoyerVar) (hv : v ≠ DurrHoyerVar.q)
    (e : Expr DurrHoyerVar) : ExactQCost f (v ≔ e) :=
  ⟨fun q₀ σ hq ↦ by simp [Store.subst_of_ne σ v DurrHoyerVar.q e hv.symm, hq],
   fun Δ _ ↦ by simp [expectedQ_assign_of_ne v hv]⟩

private lemma ExactQCost.seq_assoc {f : Fin d → ℤ} {c₁ c₂ c₃ : QProg DurrHoyerVar d}
    (h : ExactQCost f ((c₁ ;; c₂) ;; c₃)) : ExactQCost f (c₁ ;; (c₂ ;; c₃)) :=
  ⟨fun q₀ σ hq ↦ by simpa only [wp_qSeq] using h.1 q₀ σ hq,
   fun Δ hΔ ↦ by
     simpa only [interp_qSeq, QMonad.Q.toStateFun_bind, expectedCost_qSeq, add_assoc] using
       h.2 Δ hΔ⟩

private lemma ExactQCost.uniformSample (hn : 1 ≤ n) (f : Fin d → ℤ)
    (v : DurrHoyerVar) (hv : v ≠ DurrHoyerVar.q) :
    ExactQCost f (Grover.uniformSample v) := by
  refine ⟨fun q₀ σ hq ↦ ?_, fun Δ _ ↦ ?_⟩
  · apply Subtype.ext
    rw [wp_uniformSample_of_scalar v _ (fun τ ↦ if q₀ ≤ τ DurrHoyerVar.q then 1 else 0) σ
      (fun o ↦ by by_cases h : q₀ ≤ (σ.subst v o.val) DurrHoyerVar.q <;> simp [h])]
    simp [Store.subst_of_ne σ v DurrHoyerVar.q _ hv.symm, hq]
  · rw [Grover.uniformSample, interp_qSeq, interp_qSeq, QMonad.Q.toStateFun_bind,
      QMonad.Q.toStateFun_bind, expectedCost_qSeq, expectedCost_qSeq]
    simp only [interp_qSet, QMonad.Q.toStateFun_qSet, interp_qAssign, QMonad.Q.toStateFun_qAssign,
      interp_qMeasure, QMonad.Q.toStateFun_qMeasurement, expectedCost_qSet, expectedCost_qAssign,
      expectedCost_qMeasure, thresholdOracleCalls_hadamard_eq_zero hn f,
      thresholdOracleCalls_resetCost, thresholdOracleCalls_measurementCost,
      Nat.cast_zero, mul_zero, add_zero]
    have hmeas_eq : (compMeasurement : Measurement (2 ^ n) (2 ^ n)) =
        compCompleteMeasurement.toMeasurement := rfl
    rw [hmeas_eq, expectedQ_qMeasurement_of_ne v hv _, expectedQ_qAssign, expectedQ_qSet]

private lemma ExactQCost_multiGroverAlgo_addQ (hn : 1 ≤ n) (f : Fin d → ℤ) (y : Fin d) (K : ℕ) :
    ExactQCost f
      (Grover.multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K (smallerSet f y) ;;
        DurrHoyerVar.q ≔ (fun σ ↦ σ DurrHoyerVar.q + K)) := by
  have hq_mono : ∀ (q₀ : ℤ) (σ : Store DurrHoyerVar), q₀ ≤ σ DurrHoyerVar.q →
      wp (Grover.multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K (smallerSet f y))
        (fun τ ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝) σ = ⊤ := by
    intro q₀ σ hq
    have hloop_q (k : ℕ) (τ : Store DurrHoyerVar) (hτ : q₀ ≤ τ DurrHoyerVar.q)
        (hk : τ DurrHoyerVar.r = k) (hle : k ≤ K) :
        whileRecWP (wp (multiGroverStep DurrHoyerVar.r (smallerSet f y)))
          (fun τ' ↦ τ' DurrHoyerVar.r < (K : ℤ)) (K - k + 1)
          (fun τ' ↦ ⌜q₀ ≤ τ' DurrHoyerVar.q⌝) τ = ⊤ := by
      generalize hr : K - k = r
      induction r generalizing τ k with
      | zero =>
          have hnot : ¬ τ DurrHoyerVar.r < (K : ℤ) := by rw [hk]; omega
          simp [whileRecWP, hnot, hτ]
      | succ r ih =>
          have hlt : τ DurrHoyerVar.r < (K : ℤ) := by rw [hk]; omega
          have hnext := ih (k + 1) (τ.subst DurrHoyerVar.r (fun τ' ↦ τ' DurrHoyerVar.r + 1))
            (by simp [Store.subst, hτ]) (by simp [Store.subst, hk]) (by omega) (by omega)
          rw [whileRecWP]
          dsimp only
          rw [ite_eq_left hlt]
          simp only [multiGroverStep, wp_qSeq, wp_qAssign, wp_assign, CQAssertion.qAssign_apply,
            CQAssertion.subst_apply]
          change Observable.conjUnitary _ (Observable.conjUnitary _
            (whileRecWP (wp (multiGroverStep DurrHoyerVar.r (smallerSet f y)))
              (fun τ' ↦ τ' DurrHoyerVar.r < (K : ℤ)) (r + 1)
              (fun τ' ↦ ⌜q₀ ≤ τ' DurrHoyerVar.q⌝)
              (τ.subst DurrHoyerVar.r (fun τ' ↦ τ' DurrHoyerVar.r + 1)))) = ⊤
          rw [hnext]
          simp
    simp only [Grover.multiGroverAlgo, wp_qSeq, wp_qSet, wp_qAssign, wp_assign]
    have hmeas : wp (DurrHoyerVar.cand ≔ measure compMeasurement)
        (fun τ : Store DurrHoyerVar ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝) =
        fun τ : Store DurrHoyerVar ↦ (⌜q₀ ≤ τ DurrHoyerVar.q⌝ : Observable (Fin d)) := by
      funext τ
      apply Subtype.ext; apply HermitianMat.ext
      rw [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
      simp only [HermitianMat.conj_apply_mat,
        Store.subst_of_ne τ DurrHoyerVar.cand DurrHoyerVar.q _ (by decide)]
      by_cases hτ : q₀ ≤ τ DurrHoyerVar.q
      · simp only [hτ, Observable.ofProp_true]
        simp [compMeasurement]
      · simp [hτ]
    rw [hmeas]
    have htop : wp (multiGroverLoop DurrHoyerVar.r K (smallerSet f y))
        (fun τ ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝) (σ.subst DurrHoyerVar.r 0) = ⊤ :=
      top_unique <| (hloop_q 0 (σ.subst DurrHoyerVar.r 0) (by simp [Store.subst, hq])
        (by simp [Store.subst]) (Nat.zero_le K)).ge.trans
        (whileRecWP_le_wp_qWhile _ _ (K - 0 + 1) _ _)
    change (CQAssertion.qSet (CQAssertion.qAssign hadamardUnitary
      ((wp (multiGroverLoop DurrHoyerVar.r K (smallerSet f y))
        (fun τ ↦ ⌜q₀ ≤ τ DurrHoyerVar.q⌝)).subst DurrHoyerVar.r 0))) σ = ⊤
    apply Subtype.ext; apply HermitianMat.ext
    rw [CQAssertion.qSet_apply_mat, CQAssertion.qAssign_apply_mat, CQAssertion.subst_apply, htop]
    simp
  refine ⟨fun q₀ σ hq ↦ ?_, fun Δ hΔ ↦ ?_⟩
  · rw [wp_qSeq]
    refine top_unique <| (hq_mono q₀ σ hq).ge.trans <| wp_mono _ (fun τ ↦ ?_) σ
    by_cases hτ : q₀ ≤ τ DurrHoyerVar.q
    · have hadd : q₀ ≤ τ DurrHoyerVar.q + (K : ℤ) := by omega
      simp [hτ, hadd]
    · simp [hτ]
  · rw [interp_qSeq, QMonad.Q.toStateFun_bind, interp_assign, QMonad.Q.toStateFun_assign,
      expectedCost_qSeq, expectedCost_assign, thresholdOracleCalls_assignmentCost,
      expectedCost_multiGroverAlgo_threshold hn f y K]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hΔ1 : ∀ σ, ((interp (Grover.multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K
        (smallerSet f y))).toStateFun Δ) σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q :=
      support_of_wp_eq_top _ (fun τ ↦ 0 ≤ τ DurrHoyerVar.q) Δ fun σ hσ ↦ hq_mono 0 σ (hΔ σ hσ)
    have hloop_eqQ (Δ' : CQState (Store DurrHoyerVar) d)
        (hr0 : ∀ τ, Δ' τ ≠ 0 → τ DurrHoyerVar.r = 0) :
        expectedQ ((interp (multiGroverLoop DurrHoyerVar.r K (smallerSet f y))).toStateFun Δ') =
          expectedQ Δ' := by
      have hrec (m : ℕ) (A : CQState (Store DurrHoyerVar) d) :
          expectedQ ((QMonad.Q.whileRec (interp (multiGroverStep DurrHoyerVar.r (smallerSet f y)))
              (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) m).toStateFun A) ≤ expectedQ A := by
        induction m generalizing A with
        | zero => simp [expectedQ_zero]
        | succ m ih =>
            simp only [QMonad.Q.whileRec_succ, QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_bind,
              QMonad.Q.toStateFun_pure]
            rw [expectedQ_add]
            refine (add_le_add (ih _) le_rfl).trans ?_
            have hstepQ : expectedQ ((interp (multiGroverStep DurrHoyerVar.r (smallerSet f
              y))).toStateFun
                (A.restrict fun τ ↦ τ DurrHoyerVar.r < (K : ℤ))) =
                expectedQ (A.restrict fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) := by
              simp [multiGroverStep, expectedQ_qAssign,
                expectedQ_assign_of_ne _ (by decide : DurrHoyerVar.r ≠ DurrHoyerVar.q)]
            rw [hstepQ, expectedQ_restrict_add_not]
      have hrec_ge : ∀ (r m : ℕ) (A : CQState (Store DurrHoyerVar) d),
          (∀ τ, A τ ≠ 0 → τ DurrHoyerVar.r ≤ (K : ℤ) ∧ (K - τ DurrHoyerVar.r).toNat ≤ r) →
          r < m →
          expectedQ ((QMonad.Q.whileRec (interp (multiGroverStep DurrHoyerVar.r (smallerSet f y)))
            (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) m).toStateFun A) = expectedQ A := by
        intro r
        induction r with
        | zero =>
            intro m A hA hm
            cases m with
            | zero => omega
            | succ m =>
                simp only [QMonad.Q.whileRec_succ, QMonad.Q.toStateFun_cqIf,
                  QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_pure]
                have hzero : A.restrict (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) = 0 := by
                  refine Subtype.ext <| funext fun τ ↦ ?_
                  by_cases hτ : A τ = 0
                  · simp [hτ]
                  · have := hA τ hτ
                    have hnot : ¬ τ DurrHoyerVar.r < (K : ℤ) := by omega
                    simp [hnot]
                have hfull : A.restrict (fun τ ↦ ¬ τ DurrHoyerVar.r < (K : ℤ)) = A := by
                  refine Subtype.ext <| funext fun τ ↦ ?_
                  by_cases hτ : A τ = 0
                  · simp [hτ]
                  · have := hA τ hτ
                    have hnot : ¬ τ DurrHoyerVar.r < (K : ℤ) := by omega
                    simp [hnot]
                rw [expectedQ_add, hzero, hfull]
                have hstep0 : (interp (multiGroverStep DurrHoyerVar.r (smallerSet f
                  y))).toStateFun 0 = 0 := by
                  refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
                  simp [multiGroverStep, CQState.assign, CQState.map_coe_coe]
                have h0 : (QMonad.Q.whileRec (interp (multiGroverStep DurrHoyerVar.r (smallerSet f
                  y)))
                    (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) m).toStateFun 0 = 0 := by
                  have hle := (QMonad.Q.whileRec (interp (multiGroverStep DurrHoyerVar.r
                    (smallerSet f y)))
                    (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) m).trace_toStateFun_le 0
                  simp only [CQState.trace_zero, nonpos_iff_eq_zero] at hle
                  exact Subtype.ext <| funext fun σ ↦
                    PartialDensityOperator.trace_eq_zero.mp
                      (le_antisymm (((QMonad.Q.whileRec _ _ m).toStateFun 0).trace_apply_le_trace σ
                        |>.trans_eq hle) zero_le)
                rw [hstep0, h0, expectedQ_zero, zero_add]
        | succ r ih =>
            intro m A hA hm
            cases m with
            | zero => omega
            | succ m =>
                simp only [QMonad.Q.whileRec_succ, QMonad.Q.toStateFun_cqIf,
                  QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_pure]
                rw [expectedQ_add]
                have hnext := ih m
                  ((interp (multiGroverStep DurrHoyerVar.r (smallerSet f y))).toStateFun
                    (A.restrict fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)))
                  (fun τ hτ ↦ by
                    have hwp : ∀ σ, (A.restrict fun τ' ↦ τ' DurrHoyerVar.r < (K : ℤ)) σ ≠ 0 →
                        wp (multiGroverStep DurrHoyerVar.r (smallerSet f y))
                          (fun τ' ↦ ⌜τ' DurrHoyerVar.r ≤ (K : ℤ) ∧
                            (K - τ' DurrHoyerVar.r).toNat ≤ r⌝) σ = ⊤ := by
                      intro σ hσ
                      have hσA : A σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
                      have hlt : σ DurrHoyerVar.r < (K : ℤ) := by by_contra hn; simp [hn] at hσ
                      have := hA σ hσA
                      have hok : σ DurrHoyerVar.r + 1 ≤ (K : ℤ) ∧
                          ((K : ℤ) - (σ DurrHoyerVar.r + 1)).toNat ≤ r := by omega
                      have hsub : (fun τ' : Store DurrHoyerVar ↦
                          (⌜τ' DurrHoyerVar.r ≤ (K : ℤ) ∧
                            ((K : ℤ) - τ' DurrHoyerVar.r).toNat ≤ r⌝ : Observable (Fin d)))
                          (σ.subst DurrHoyerVar.r (fun τ' ↦ τ' DurrHoyerVar.r + 1)) = ⊤ := by
                        simp [Store.subst, hok]
                      simp only [multiGroverStep, wp_qSeq, wp_qAssign, wp_assign,
                        CQAssertion.qAssign_apply, CQAssertion.subst_apply, hsub]
                      have hct : ∀ (U : Unitary d),
                        Observable.conjUnitary U (⊤ : Observable (Fin d)) = ⊤ :=
                        fun U ↦ Subtype.ext <| HermitianMat.ext (by
                          change (U.1 : Matrix (Fin d) (Fin d) ℂ) * 1 *
                            (U.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1
                          rw [Matrix.mul_one]
                          exact Matrix.mem_unitaryGroup_iff.mp U.2)
                      rw [hct, hct]
                    exact support_of_wp_eq_top _ _ _ hwp τ hτ)
                  (by omega)
                rw [hnext]
                have hstepQ : expectedQ ((interp (multiGroverStep DurrHoyerVar.r (smallerSet f
                  y))).toStateFun
                    (A.restrict fun τ ↦ τ DurrHoyerVar.r < (K : ℤ))) =
                    expectedQ (A.restrict fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) := by
                  simp [multiGroverStep, expectedQ_qAssign,
                    expectedQ_assign_of_ne _ (by decide : DurrHoyerVar.r ≠ DurrHoyerVar.q)]
                rw [hstepQ, expectedQ_restrict_add_not]
      rw [multiGroverLoop, interp_qWhile]
      change expectedQ (OmegaCompletePartialOrder.ωSup
        ⟨fun m ↦ (QMonad.Q.whileRec (interp (multiGroverStep DurrHoyerVar.r (smallerSet f y)))
          (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) m).toStateFun Δ',
          fun _ _ h ↦ QMonad.Q.whileRec_monotone _ _ h Δ'⟩) = _
      rw [expectedQ_ωSup]
      refine le_antisymm (iSup_le fun m ↦ hrec m Δ') ?_
      have hK := hrec_ge K (K + 1) Δ' (fun τ hτ ↦ by rw [hr0 τ hτ]; omega) (Nat.lt_succ_self K)
      exact hK.symm.le.trans (le_iSup (fun m ↦ expectedQ
        ((QMonad.Q.whileRec (interp (multiGroverStep DurrHoyerVar.r (smallerSet f y)))
          (fun τ ↦ τ DurrHoyerVar.r < (K : ℤ)) m).toStateFun Δ')) (K + 1))
    have htr_algo : ((interp (Grover.multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K
        (smallerSet f y))).toStateFun Δ).trace = Δ.trace :=
      (multiGroverAlgo_lossless DurrHoyerVar.r DurrHoyerVar.cand K (smallerSet f y)).trace_eq Δ
    rw [expectedQ_assign_q_add K _ hΔ1, htr_algo]
    congr 1
    simp only [Grover.multiGroverAlgo, interp_qSeq, QMonad.Q.toStateFun_bind, interp_qSet,
      QMonad.Q.toStateFun_qSet, interp_qAssign, QMonad.Q.toStateFun_qAssign, interp_assign,
      QMonad.Q.toStateFun_assign, interp_qMeasure, QMonad.Q.toStateFun_qMeasurement]
    change expectedQ (CQState.qMeasurement DurrHoyerVar.cand compCompleteMeasurement.toMeasurement
      _) = _
    rw [expectedQ_qMeasurement_of_ne DurrHoyerVar.cand (by decide),
      hloop_eqQ _ (fun τ hτ ↦ by
        by_contra hne
        apply hτ
        apply Subtype.ext
        simp only [CQState.assign, CQState.map_coe_coe]
        exact (tsum_congr fun x ↦ by
          have hx : (x.1 : Store DurrHoyerVar).subst DurrHoyerVar.r 0 DurrHoyerVar.r = 0 :=
            Store.subst_self _ _ _
          have hτr : τ DurrHoyerVar.r = 0 := (congrFun x.2 DurrHoyerVar.r).symm.trans hx
          exact (hne hτr).elim).trans tsum_zero),
      expectedQ_assign_of_ne DurrHoyerVar.r (by decide),
      expectedQ_qAssign, expectedQ_qSet]

/-- `exactQ` invariant on finite loop unrollings:
`expectedQ (whileRec (k + 1) Δ) + expectedQ (activeIter k Δ) = expectedQ Δ + whileRecCost k Δ`. -/
private lemma exactQ_whileRec_eq (f : Fin d → ℤ) (g : Store DurrHoyerVar → Prop) [DecidablePred g]
    (body : QProg DurrHoyerVar d) (hbody : ExactQCost f body)
    (k : ℕ) (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q) :
    expectedQ ((QMonad.Q.whileRec (interp body) g (k + 1)).toStateFun Δ) +
      expectedQ (activeIter g body k Δ) =
    expectedQ Δ +
      whileRecCost (expectedCost (thresholdOracleCalls f) body) (interp body).toStateFun g k Δ := by
  induction k generalizing Δ with
  | zero =>
      simp only [QMonad.Q.whileRec_succ, QMonad.Q.whileRec_zero, QMonad.Q.toStateFun_cqIf,
        QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_abort, activeIter_zero,
        whileRecCost_zero, add_zero]
      rw [expectedQ_add]
      change expectedQ 0 + expectedQ (Δ.restrict (¬ g ·)) + expectedQ (Δ.restrict g) = expectedQ Δ
      rw [expectedQ_zero, zero_add, add_comm, expectedQ_restrict_add_not]
  | succ k ih =>
      simp only [QMonad.Q.whileRec_succ, QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_bind,
        activeIter_succ, whileRecCost_succ]
      rw [expectedQ_add]
      have hΔg : ∀ σ, (Δ.restrict g) σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q :=
        fun σ hσ ↦ hΔ σ (fun h0 ↦ by simp [h0] at hσ)
      have hΔ1 : ∀ σ, ((interp body).toStateFun (Δ.restrict g)) σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q :=
        support_of_wp_eq_top body (fun τ ↦ 0 ≤ τ DurrHoyerVar.q) (Δ.restrict g)
          fun σ hσ ↦ hbody.1 0 σ (hΔg σ hσ)
      have hih := ih ((interp body).toStateFun (Δ.restrict g)) hΔ1
      calc expectedQ ((QMonad.Q.whileRec (interp body) g (k + 1)).toStateFun
              ((interp body).toStateFun (Δ.restrict g))) +
            expectedQ (Δ.restrict (¬ g ·)) +
            expectedQ (activeIter g body k ((interp body).toStateFun (Δ.restrict g)))
          = (expectedQ ((QMonad.Q.whileRec (interp body) g (k + 1)).toStateFun
                ((interp body).toStateFun (Δ.restrict g))) +
              expectedQ (activeIter g body k ((interp body).toStateFun (Δ.restrict g)))) +
            expectedQ (Δ.restrict (¬ g ·)) := by ring
        _ = (expectedQ ((interp body).toStateFun (Δ.restrict g)) +
              whileRecCost (expectedCost (thresholdOracleCalls f) body)
                (interp body).toStateFun g k ((interp body).toStateFun (Δ.restrict g))) +
            expectedQ (Δ.restrict (¬ g ·)) := by rw [hih]
        _ = (expectedQ (Δ.restrict g) + expectedQ (Δ.restrict (¬ g ·))) +
            (expectedCost (thresholdOracleCalls f) body (Δ.restrict g) +
              whileRecCost (expectedCost (thresholdOracleCalls f) body)
                (interp body).toStateFun g k ((interp body).toStateFun (Δ.restrict g))) := by
            rw [hbody.2 (Δ.restrict g) hΔg]; ring
        _ = expectedQ Δ +
            (expectedCost (thresholdOracleCalls f) body (Δ.restrict g) +
              whileRecCost (expectedCost (thresholdOracleCalls f) body)
                (interp body).toStateFun g k ((interp body).toStateFun (Δ.restrict g))) := by
            rw [expectedQ_restrict_add_not]

private lemma expectedQ_qWhile_le (f : Fin d → ℤ) (g : Store DurrHoyerVar → Prop) [DecidablePred g]
    (body : QProg DurrHoyerVar d) (hbody : ExactQCost f body)
    (Δ : CQState (Store DurrHoyerVar) d) (hΔ : ∀ σ, Δ σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q) :
    expectedQ ((interp (.qWhile g body)).toStateFun Δ) ≤
      expectedQ Δ + expectedCost (thresholdOracleCalls f) (.qWhile g body) Δ := by
  rw [interp_qWhile]
  change expectedQ (OmegaCompletePartialOrder.ωSup
    ⟨fun k ↦ (QMonad.Q.whileRec (interp body) g k).toStateFun Δ,
      fun _ _ h ↦ QMonad.Q.whileRec_monotone (interp body) g h Δ⟩) ≤ _
  rw [expectedQ_ωSup]
  refine iSup_le fun k ↦ ?_
  cases k with
  | zero =>
      change expectedQ 0 ≤ _
      simp [expectedQ_zero]
  | succ k =>
      have h := exactQ_whileRec_eq f g body hbody k Δ hΔ
      refine (le_self_add.trans_eq h).trans ?_
      gcongr
      rw [expectedCost_qWhile]
      exact le_iSup (fun m ↦ whileRecCost (expectedCost (thresholdOracleCalls f) body)
        (interp body).toStateFun g m Δ) k

end BBHTPass

/-! ## Ideal and budgeted Dürr–Høyer minimum finding -/

section DurrHoyerMain

open QProg.Notation

variable {n : ℕ}
local notation "d" => 2 ^ n

/-- Maximum deterministic query-counter increment during a single `bbhtPass`. -/
def bbhtPassOvershoot (n : ℕ) : ℕ :=
  4 * (2 ^ ((n + 1) / 2 + 1) - 1)

/-- Query budget for the budgeted Dürr–Høyer algorithm: `⌈96 √(2 ^ n)⌉`. -/
noncomputable def Q_max (n : ℕ) : ℕ :=
  Nat.ceil (96 * √((2 ^ n : ℕ) : ℝ))

/-- Deterministic upper bound on threshold oracle queries executed by `durrHoyer`. -/
noncomputable def durrHoyerCostBound (n : ℕ) : ℝ≥0 :=
  Q_max n + bbhtPassOvershoot n

/-- Explicit power-law cost descriptor `113 · N^(1/2)` for Dürr–Høyer minimum finding. -/
def durrHoyerPowerLaw : PowerLawCost :=
  ⟨1 / 2, 113, by norm_num⟩

/-- Loop body of the ideal Dürr–Høyer algorithm (stops once `best` holds a global minimizer). -/
noncomputable def idealDurrHoyerLoop (f : Fin d → ℤ) : QProg DurrHoyerVar d :=
  qwhile (fun σ ↦ ∃ y : Fin d, σ DurrHoyerVar.best = y.val ∧ ¬ isMin f y) loop (bbhtPass f)

/-- Ideal Dürr–Høyer minimum finding (used to bound the expected query count
prior to truncation). -/
noncomputable def idealDurrHoyer (f : Fin d → ℤ) : QProg DurrHoyerVar d :=
  uniformSample DurrHoyerVar.best ;;
  DurrHoyerVar.q ≔ 0 ;;
  idealDurrHoyerLoop f

/-- Loop body of the actual budgeted Dürr–Høyer algorithm (NO `isMin` in any guard). -/
noncomputable def durrHoyerLoop (f : Fin d → ℤ) : QProg DurrHoyerVar d :=
  qwhile (fun σ ↦ σ DurrHoyerVar.q < Q_max n) loop (bbhtPass f)

/-- Budgeted Dürr–Høyer quantum minimum finding algorithm (NO `isMin` in any guard). -/
noncomputable def durrHoyer (f : Fin d → ℤ) : QProg DurrHoyerVar d :=
  uniformSample DurrHoyerVar.best ;;
  DurrHoyerVar.q ≔ 0 ;;
  durrHoyerLoop f

private lemma ExactQCost_bbhtPass (hn : 1 ≤ n) (f : Fin d → ℤ) : ExactQCost f (bbhtPass f) := by
  have hbody (s : ℕ) (y : Fin d) : ExactQCost f (bbhtTrialBody f s y) :=
    (ExactQCost.uniformSample hn f DurrHoyerVar.r (by decide)).seq <|
      ExactQCost.dispatchFin (2 ^ s) _ _ fun m ↦
        ExactQCost.seq_assoc <|
          (ExactQCost_multiGroverAlgo_addQ hn f y m.val).seq <|
            ExactQCost.qIf _
              ((ExactQCost.assign_of_ne f DurrHoyerVar.best (by decide) _).seq
                (ExactQCost.assign_of_ne f DurrHoyerVar.improved (by decide) _))
              (.skip f)
  have htrial (s : ℕ) : ExactQCost f (bbhtTrial f s) :=
    .qIf _ (ExactQCost.dispatchFin d _ _ (hbody s)) (.skip f)
  have hstage (s : ℕ) : ExactQCost f (bbhtStage f s) :=
    (htrial s).seq ((htrial s).seq ((htrial s).seq (htrial s)))
  have hfrom (L : ℕ) : ExactQCost f (bbhtPassFrom f L) := by
    induction L with
    | zero => exact .skip f
    | succ L ih => exact ih.seq (hstage L)
  exact (ExactQCost.assign_of_ne f DurrHoyerVar.improved (by decide) _).seq (hfrom _)

/-- Exact upper bound on query-counter growth in a single `QProg` fragment. -/
private def BoundedQInc (c : QProg DurrHoyerVar d) (B : ℕ) : Prop :=
  ∀ (q₀ : ℤ) (σ : Store DurrHoyerVar), σ DurrHoyerVar.q ≤ q₀ →
    wp c (fun τ ↦ ⌜τ DurrHoyerVar.q ≤ q₀ + B⌝) σ = ⊤

private lemma BoundedQInc.skip (B : ℕ) : BoundedQInc (n := n) .skip B :=
  fun q₀ σ h ↦ by
    simp only [wp_skip]
    have h' : σ DurrHoyerVar.q ≤ q₀ + (B : ℤ) := by omega
    simp [h']

private lemma BoundedQInc.mono {c : QProg DurrHoyerVar d} {A B : ℕ}
    (hc : BoundedQInc c A) (hAB : A ≤ B) : BoundedQInc c B := fun q₀ σ hq ↦
  top_unique <| (hc q₀ σ hq).ge.trans <| wp_mono c (fun τ ↦ by
    by_cases h : τ DurrHoyerVar.q ≤ q₀ + A
    · have h' : τ DurrHoyerVar.q ≤ q₀ + B := by omega
      simp [h, h']
    · simp [h]) σ

private lemma BoundedQInc.seq {c₁ c₂ : QProg DurrHoyerVar d} {A B : ℕ}
    (h₁ : BoundedQInc c₁ A) (h₂ : BoundedQInc c₂ B) : BoundedQInc (c₁ ;; c₂) (A + B) := by
  intro q₀ σ hq
  rw [wp_qSeq]
  refine top_unique ?_
  have hle : (fun τ : Store DurrHoyerVar ↦ ⌜τ DurrHoyerVar.q ≤ q₀ + A⌝) ≤
      wp c₂ (fun τ ↦ ⌜τ DurrHoyerVar.q ≤ q₀ + (A + B)⌝) := fun τ ↦ by
    by_cases hτ : τ DurrHoyerVar.q ≤ q₀ + A
    · have := h₂ (q₀ + A) τ hτ
      have heq : q₀ + A + (B : ℤ) = q₀ + ↑(A + B) := by push_cast; ring
      rw [heq] at this
      have heq' : q₀ + ((A : ℤ) + (B : ℤ)) = q₀ + ↑(A + B) := by push_cast; ring
      rw [heq']
      simp only [hτ, Observable.ofProp_true]
      exact this.ge
    · simp [hτ]
  exact (h₁ q₀ σ hq).ge.trans (wp_mono c₁ hle σ)

private lemma BoundedQInc.qIf (b : Store DurrHoyerVar → Prop) [DecidablePred b]
    {c₁ c₂ : QProg DurrHoyerVar d} {B : ℕ}
    (h₁ : BoundedQInc c₁ B) (h₂ : BoundedQInc c₂ B) : BoundedQInc (.qIf b c₁ c₂) B := by
  intro q₀ σ hq
  simp only [wp_qIf]
  split_ifs
  exacts [h₁ q₀ σ hq, h₂ q₀ σ hq]

private lemma BoundedQInc.dispatchFin (N : ℕ) (e : Expr DurrHoyerVar)
    (prog : Fin N → QProg DurrHoyerVar d) (B : ℕ) (h : ∀ m : Fin N, BoundedQInc (prog m) B) :
    BoundedQInc (dispatchFin N e prog) B := by
  have haux : ∀ l : List (Fin N),
      BoundedQInc (dispatchList e (fun m : Fin N ↦ (m.val : ℤ)) prog l) B := by
    intro l
    induction l with
    | nil => exact .skip B
    | cons a rest ih => exact .qIf _ (h a) ih
  exact haux (List.finRange N)

private lemma BoundedQInc_assign_of_ne (v : DurrHoyerVar) (hv : v ≠ DurrHoyerVar.q)
    (e : Expr DurrHoyerVar) : BoundedQInc (n := n) (v ≔ e) 0 :=
  fun q₀ σ hq ↦ by simp [Store.subst_of_ne σ v DurrHoyerVar.q e hv.symm, hq]

private lemma BoundedQInc_uniformSample (v : DurrHoyerVar) (hv : v ≠ DurrHoyerVar.q) :
    BoundedQInc (n := n) (uniformSample v) 0 := by
  intro q₀ σ hq
  apply Subtype.ext
  rw [wp_uniformSample_of_scalar v _ (fun τ ↦ if τ DurrHoyerVar.q ≤ q₀ + (0 : ℕ) then 1 else 0) σ
    (fun o ↦ by
      by_cases h : (σ.subst v o.val) DurrHoyerVar.q ≤ q₀ + (0 : ℕ)
      · rw [ite_eq_left h]
        have h' : (σ.subst v o.val) DurrHoyerVar.q ≤ q₀ := by simpa using h
        simp [h']
      · rw [ite_eq_right h]
        have h' : ¬ (σ.subst v o.val) DurrHoyerVar.q ≤ q₀ := by simpa using h
        simp [h'])]
  simp [Store.subst_of_ne σ v DurrHoyerVar.q _ hv.symm, hq]

private lemma BoundedQInc_multiGroverAlgo (marked : Finset (Fin d)) (K : ℕ) :
    BoundedQInc (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand K marked) 0 := by
  intro q₀ σ hq
  have hloop_q (k : ℕ) (τ : Store DurrHoyerVar) (hτ : τ DurrHoyerVar.q ≤ q₀)
      (hk : τ DurrHoyerVar.r = k) (hle : k ≤ K) :
      whileRecWP (wp (multiGroverStep DurrHoyerVar.r marked))
        (fun τ' ↦ τ' DurrHoyerVar.r < K) (K - k + 1)
        (fun τ' ↦ ⌜τ' DurrHoyerVar.q ≤ q₀ + (0 : ℕ)⌝) τ = ⊤ := by
    generalize hr : K - k = r
    induction r generalizing τ k with
    | zero =>
        have hnot : ¬ τ DurrHoyerVar.r < (K : ℤ) := by rw [hk]; omega
        simp [whileRecWP, hnot, hτ]
    | succ r ih =>
        have hlt : τ DurrHoyerVar.r < (K : ℤ) := by rw [hk]; omega
        have hnext := ih (k + 1) (τ.subst DurrHoyerVar.r (fun τ' ↦ τ' DurrHoyerVar.r + 1))
          (by simp [Store.subst, hτ]) (by simp [Store.subst, hk]) (by omega) (by omega)
        rw [whileRecWP]
        dsimp only
        rw [ite_eq_left hlt]
        simp only [multiGroverStep, wp_qSeq, wp_qAssign, wp_assign, CQAssertion.qAssign_apply,
          CQAssertion.subst_apply]
        change Observable.conjUnitary _ (Observable.conjUnitary _
          (whileRecWP (wp (multiGroverStep DurrHoyerVar.r marked))
            (fun τ' ↦ τ' DurrHoyerVar.r < (K : ℤ)) (r + 1)
            (fun τ' ↦ ⌜τ' DurrHoyerVar.q ≤ q₀ + (0 : ℕ)⌝)
            (τ.subst DurrHoyerVar.r (fun τ' ↦ τ' DurrHoyerVar.r + 1)))) = ⊤
        rw [hnext]
        simp
  simp only [multiGroverAlgo, wp_qSeq, wp_qSet, wp_qAssign, wp_assign]
  have hmeas : wp (DurrHoyerVar.cand ≔ measure compMeasurement)
      (fun τ : Store DurrHoyerVar ↦ ⌜τ DurrHoyerVar.q ≤ q₀ + (0 : ℕ)⌝) =
      fun τ : Store DurrHoyerVar ↦ (⌜τ DurrHoyerVar.q ≤ q₀ + (0 : ℕ)⌝ : Observable (Fin d)) := by
    funext τ
    apply Subtype.ext; apply HermitianMat.ext
    simp only [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum,
      HermitianMat.conj_apply_mat,
      Store.subst_of_ne τ DurrHoyerVar.cand DurrHoyerVar.q _ (by decide)]
    by_cases hτ : τ DurrHoyerVar.q ≤ q₀ + (0 : ℕ)
    · simp only [hτ, Observable.ofProp_true]
      simp [compMeasurement]
    · have hτ' : ¬ τ DurrHoyerVar.q ≤ q₀ := by simpa using hτ
      simp [hτ']
  rw [hmeas]
  have htop : wp (multiGroverLoop DurrHoyerVar.r K marked)
      (fun τ ↦ ⌜τ DurrHoyerVar.q ≤ q₀ + (0 : ℕ)⌝) (σ.subst DurrHoyerVar.r 0) = ⊤ :=
    top_unique <| (hloop_q 0 (σ.subst DurrHoyerVar.r 0) (by simp [Store.subst, hq])
      (by simp [Store.subst]) (Nat.zero_le K)).ge.trans
      (whileRecWP_le_wp_qWhile _ _ (K - 0 + 1) _ _)
  change ((CQAssertion.qSet (CQAssertion.qAssign hadamardUnitary
    (wp (multiGroverLoop DurrHoyerVar.r K marked)
      (fun τ ↦ ⌜τ DurrHoyerVar.q ≤ q₀ + (0 : ℕ)⌝) |>.subst DurrHoyerVar.r 0))) σ) = ⊤
  apply Subtype.ext; apply HermitianMat.ext
  rw [CQAssertion.qSet_apply_mat, CQAssertion.qAssign_apply_mat, CQAssertion.subst_apply, htop]
  simp

private lemma BoundedQInc_bbhtTrial (f : Fin d → ℤ) (s : ℕ) :
    BoundedQInc (bbhtTrial f s) (2 ^ s) := by
  refine .qIf _ (BoundedQInc.dispatchFin d _ _ (2 ^ s) fun y ↦ ?_) (.skip _)
  have h := (BoundedQInc_uniformSample (n := n) DurrHoyerVar.r (by decide)).seq
    (BoundedQInc.dispatchFin (2 ^ s) (fun σ ↦ σ DurrHoyerVar.r % (2 ^ s : ℤ)) (fun m ↦
      multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
      DurrHoyerVar.q ≔ (fun σ ↦ σ DurrHoyerVar.q + m.val) ;;
      qif (fun σ ↦ ∃ x : Fin d, σ DurrHoyerVar.cand = x.val ∧ f x < f y)
      then (DurrHoyerVar.best ≔ (fun σ ↦ σ DurrHoyerVar.cand) ;; DurrHoyerVar.improved ≔ 1)
      else skip) (2 ^ s) fun m ↦ by
      have hm := (BoundedQInc_multiGroverAlgo (smallerSet f y) m.val).seq
        ((show BoundedQInc (n := n) (DurrHoyerVar.q ≔ (fun σ ↦ σ DurrHoyerVar.q + m.val)) m.val from
          fun q₀ σ hq ↦ by
            simp only [wp_assign, CQAssertion.subst_apply, Store.subst_self]
            have : σ DurrHoyerVar.q + (m.val : ℤ) ≤ q₀ + (m.val : ℤ) := by omega
            simp [this]).seq
          (BoundedQInc.qIf (fun σ ↦ ∃ x : Fin d, σ DurrHoyerVar.cand = x.val ∧ f x < f y)
            ((BoundedQInc_assign_of_ne DurrHoyerVar.best (by decide) (fun σ ↦
              σ DurrHoyerVar.cand)).seq
              (BoundedQInc_assign_of_ne DurrHoyerVar.improved (by decide) 1))
            (.skip 0)))
      exact hm.mono (by have := m.isLt; omega))
  exact h.mono (by omega)

private lemma BoundedQInc_bbhtStage (f : Fin d → ℤ) (s : ℕ) :
    BoundedQInc (bbhtStage f s) (4 * 2 ^ s) := by
  have ht := BoundedQInc_bbhtTrial f s
  exact (ht.seq (ht.seq (ht.seq ht))).mono (by omega)

private lemma BoundedQInc_bbhtPassFrom (f : Fin d → ℤ) (L : ℕ) :
    BoundedQInc (bbhtPassFrom f L) (4 * (2 ^ L - 1)) := by
  induction L with
  | zero => exact .skip 0
  | succ L ih =>
      exact (ih.seq (BoundedQInc_bbhtStage f L)).mono (by
        have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        omega)

private lemma BoundedQInc_bbhtPass (f : Fin d → ℤ) :
    BoundedQInc (bbhtPass f) (bbhtPassOvershoot n) := by
  have h := (BoundedQInc_assign_of_ne (n := n) DurrHoyerVar.improved (by decide) 0).seq
    (BoundedQInc_bbhtPassFrom f ((n + 1) / 2 + 1))
  exact h.mono (by simp [bbhtPassOvershoot])

/-! ### Stage-1 progress bound for termination of `durrHoyer` -/

private noncomputable def stage1FailAssert (q₀ : ℤ) (c : ℝ) : CQAssertion (Store DurrHoyerVar) d :=
  fun τ ↦ .diagonal fun _ ↦
    ⟨max 0 (min (if τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
        ∃ y : Fin d, τ DurrHoyerVar.best = y.val then c else 0) 1), by simp⟩

private lemma stage1FailAssert_apply (q₀ : ℤ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (τ : Store DurrHoyerVar) :
    (stage1FailAssert (n := n) q₀ c τ).1 =
      (if τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
        ∃ y : Fin d, τ DurrHoyerVar.best = y.val then c else 0) •
        (1 : HermitianMat (Fin d) ℂ) := by
  by_cases h : τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
      ∃ y : Fin d, τ DurrHoyerVar.best = y.val
  · simp [stage1FailAssert, h, min_eq_left hc1, max_eq_right hc0, HermitianMat.smul_one_eq_diagonal]
  · simp [stage1FailAssert, h]; rfl

private lemma wp_bbhtTrial_stage1Fail_le (hn : 1 ≤ n) (f : Fin d → ℤ) (s : ℕ) (hs : s ≤ n)
    (q₀ : ℤ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (σ : Store DurrHoyerVar)
    (hq : q₀ ≤ σ DurrHoyerVar.q) :
    wp (bbhtTrial f s) (stage1FailAssert q₀ c) σ ≤
      stage1FailAssert q₀ (if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ * c) σ := by
  have hfactor0 : 0 ≤ (if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ * c) := by
    split_ifs <;> positivity
  have hfactor1 : (if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ * c) ≤ 1 := by
    split_ifs
    · exact hc1
    · have hinv : ((2 ^ s : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ s))
      nlinarith
  have hq_trial : ∀ (q₁ : ℤ) (τ : Store DurrHoyerVar), q₁ ≤ τ DurrHoyerVar.q →
      wp (bbhtTrial f s) (fun τ' ↦ ⌜q₁ ≤ τ' DurrHoyerVar.q⌝) τ = ⊤ := by
    have hbody (y : Fin d) : ExactQCost f (bbhtTrialBody f s y) :=
      (ExactQCost.uniformSample hn f DurrHoyerVar.r (by decide)).seq <|
        ExactQCost.dispatchFin (2 ^ s) _ _ fun m ↦
          ExactQCost.seq_assoc <|
            (ExactQCost_multiGroverAlgo_addQ hn f y m.val).seq <|
              ExactQCost.qIf _
                ((ExactQCost.assign_of_ne f DurrHoyerVar.best (by decide) _).seq
                  (ExactQCost.assign_of_ne f DurrHoyerVar.improved (by decide) _))
                (.skip f)
    exact (ExactQCost.qIf _ (ExactQCost.dispatchFin d _ _ hbody) (.skip f)).1
  by_cases hi : σ DurrHoyerVar.improved = 0
  · by_cases hy : ∃ y : Fin d, σ DurrHoyerVar.best = y.val
    · by_cases hqe : σ DurrHoyerVar.q = q₀
      · obtain ⟨y, hby⟩ := hy
        have hrhs : (stage1FailAssert (n := n) q₀
            (if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ * c) σ).1 =
            (if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ * c) • (1 : HermitianMat (Fin d) ℂ) := by
          rw [stage1FailAssert_apply _ _ hfactor0 hfactor1]
          simp [hqe, hi, show ∃ z : Fin d, σ DurrHoyerVar.best = z.val from ⟨y, hby⟩]
        change (wp (bbhtTrial f s) (stage1FailAssert q₀ c) σ).1 ≤ _
        rw [hrhs]
        simp only [bbhtTrial, wp_qIf, hi, ↓reduceIte]
        rw [wp_dispatchFin_eq d _ _ y _ σ hby, bbhtTrialBody, wp_qSeq]
        have hinner (m : Fin (2 ^ s)) (τ : Store DurrHoyerVar)
            (hτq : τ DurrHoyerVar.q = q₀) (hτi : τ DurrHoyerVar.improved = 0)
            (hτb : τ DurrHoyerVar.best = y.val) :
            (wp (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
                DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
                qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
                then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                      DurrHoyerVar.improved ≔ 1)
                else skip) (stage1FailAssert q₀ c) τ).1 ≤
              (if m.val = 0 then c else 0) • (1 : HermitianMat (Fin d) ℂ) := by
          by_cases hm0 : m.val = 0
          · simp only [hm0, ↓reduceIte]
            have hle : stage1FailAssert (n := n) q₀ c ≤ CQAssertion.ofProb c := fun τ' ↦ by
              change (stage1FailAssert (n := n) q₀ c τ').1 ≤ _
              rw [stage1FailAssert_apply _ _ hc0 hc1,
                CQAssertion.ofProb_apply_of_bounds c hc0 hc1]
              split_ifs
              · exact le_rfl
              · rw [zero_smul, HermitianMat.smul_one_eq_diagonal, HermitianMat.zero_le_iff]
                exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by
                  rw [Complex.le_def]; exact ⟨hc0, rfl⟩
            have hQ_bound : ∀ τ' : Store DurrHoyerVar,
                τ' DurrHoyerVar.best = τ DurrHoyerVar.best →
                τ' DurrHoyerVar.improved = τ DurrHoyerVar.improved →
                τ' DurrHoyerVar.q = τ DurrHoyerVar.q →
                (wp (DurrHoyerVar.cand ≔ measure compMeasurement)
                  (wp (DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + ((0 : ℕ) : ℤ)) ;;
                    qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
                    then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                          DurrHoyerVar.improved ≔ 1)
                    else skip) (CQAssertion.ofProb c)) τ').1.mat =
                  (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
              intro τ' _ _ _
              simp only [wp_qSeq, wp_assign, wp_qIf, wp_skip]
              rw [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
              simp only [HermitianMat.conj_apply_mat, CQAssertion.subst_apply,
                Matrix.conjTranspose_conjTranspose]
              dsimp only [compMeasurement]
              have hproj_eq : ∀ o : Fin d,
                  (compProj o)ᴴ *
                    (if ∃ x : Fin d, ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + ((0 : ℕ) : ℤ)))
                        DurrHoyerVar.cand = x.val ∧ f x < f y then
                      CQAssertion.ofProb c ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + ((0 : ℕ) : ℤ))).subst
                        DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
                        DurrHoyerVar.improved 1)
                    else
                      CQAssertion.ofProb c ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + ((0 : ℕ) : ℤ)))).1.mat *
                    compProj o = c • compProj o := fun o ↦ by
                have hprojH : (compProj o : Matrix (Fin d) (Fin d) ℂ)ᴴ = compProj o :=
                  compProj_conjTranspose o
                split_ifs <;>
                  simp only [CQAssertion.ofProb_apply_of_bounds c hc0 hc1,
                    HermitianMat.mat_smul, HermitianMat.mat_one, hprojH,
                    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, compProj_mul_self]
              rw [Finset.sum_congr rfl (g := fun o : Fin d ↦ c • compProj o) fun o _ ↦ by
                have hprojH : (compProj o : Matrix (Fin d) (Fin d) ℂ)ᴴ = compProj o :=
                  compProj_conjTranspose o
                simp only [hprojH]
                split_ifs <;>
                  simp only [CQAssertion.ofProb_apply_of_bounds c hc0 hc1,
                    HermitianMat.mat_smul, HermitianMat.mat_one,
                    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, compProj_mul_self],
                ← Finset.smul_sum]
              have hall : ∑ o : Fin d, compProj o = (1 : Matrix (Fin d) (Fin d) ℂ) := by
                ext a b
                by_cases hab : a = b <;> simp [Matrix.sum_apply, compProj, Matrix.one_apply,
                  Matrix.single_apply, hab]
              rw [hall]
              ext a b
              simp [Complex.real_smul]
            set bodyP := multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand 0 (smallerSet f y) ;;
              DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + ((0 : ℕ) : ℤ)) ;;
              qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
              then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                    DurrHoyerVar.improved ≔ 1)
              else skip
            have hofP : wp bodyP (CQAssertion.ofProb c) τ = CQAssertion.ofProb c τ := by
              apply Subtype.ext; apply HermitianMat.ext
              rw [CQAssertion.ofProb_apply_of_bounds c hc0 hc1]
              dsimp only [bodyP]
              rw [wp_qSeq, wp_multiGroverAlgo_other_const (smallerSet f y) 0 _ τ _ hQ_bound]
              have hU : (multiGroverMatrix (smallerSet f y) 0)ᴴ *
                  multiGroverMatrix (smallerSet f y) 0 = 1 :=
                Matrix.mem_unitaryGroup_iff'.mp
                  (multiGroverMatrix_mem_unitary (smallerSet f y) 0)
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
              ext a b
              simp [Matrix.smul_apply, Complex.real_smul]
            have hm : (wp bodyP (stage1FailAssert q₀ c) τ).1 ≤
              (wp bodyP (CQAssertion.ofProb c) τ).1 :=
              wp_mono bodyP hle τ
            have hval : (wp bodyP (CQAssertion.ofProb c) τ).1 = c • (1 : HermitianMat (Fin d) ℂ) :=
              (congrArg Subtype.val hofP).trans (CQAssertion.ofProb_apply_of_bounds c hc0 hc1 τ)
            exact le_trans hm hval.le
          · rw [ite_eq_right hm0, zero_smul]
            have h0_eq : (wp (multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f
              y) ;;
                DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
                qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
                then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                      DurrHoyerVar.improved ≔ 1)
                else skip) (stage1FailAssert q₀ c) τ).1 = 0 := by
              apply HermitianMat.ext
              have hQ_zero : ∀ τ' : Store DurrHoyerVar,
                  τ' DurrHoyerVar.best = τ DurrHoyerVar.best →
                  τ' DurrHoyerVar.improved = τ DurrHoyerVar.improved →
                  τ' DurrHoyerVar.q = τ DurrHoyerVar.q →
                  (wp (DurrHoyerVar.cand ≔ measure (@compMeasurement (2 ^ n)))
                    (wp (DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
                      qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
                      then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                            DurrHoyerVar.improved ≔ 1)
                      else skip) (stage1FailAssert (n := n) q₀ c)) τ').1.mat = 0 := by
                intro τ' _ _ hτ'q
                rw [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
                simp only [HermitianMat.conj_apply_mat, CQAssertion.subst_apply, wp_qSeq, wp_assign,
                  wp_qIf, wp_skip, compMeasurement]
                refine Finset.sum_eq_zero fun o _ ↦ ?_
                have hne : q₀ + (m.val : ℤ) ≠ q₀ := by omega
                split_ifs
                · have hmat0 := congrArg HermitianMat.mat
                    (stage1FailAssert_apply (n := n) q₀ c hc0 hc1
                      ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)).subst
                        DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
                        DurrHoyerVar.improved (1 : Expr DurrHoyerVar)))
                  have hq1 : ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                      DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)).subst
                      DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
                      DurrHoyerVar.improved (1 : Expr DurrHoyerVar)) DurrHoyerVar.q =
                      q₀ + (m.val : ℤ) := by
                    simp [Store.subst, hτ'q, hτq]
                  rw [hq1, ite_eq_right (fun h ↦ hne h.1), zero_smul,
                    HermitianMat.mat_zero] at hmat0
                  have hzero : (stage1FailAssert (n := n) q₀ c
                      ((((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)).subst
                        DurrHoyerVar.best (fun σ' ↦ σ' DurrHoyerVar.cand)).subst
                        DurrHoyerVar.improved (1 : Expr DurrHoyerVar))).1.mat = 0 := hmat0
                  simpa [Store.subst, hτ'q, hτq, hne] using
                    congrArg (fun X ↦ (compProj o)ᴴ * X * (compProj o)ᴴᴴ) hzero
                · have hmat0 := congrArg HermitianMat.mat
                    (stage1FailAssert_apply (n := n) q₀ c hc0 hc1
                      ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)))
                  have hq0 : ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                      DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val)) DurrHoyerVar.q =
                      q₀ + (m.val : ℤ) := by
                    simp [Store.subst, hτ'q, hτq]
                  rw [hq0, ite_eq_right (fun h ↦ hne h.1), zero_smul,
                    HermitianMat.mat_zero] at hmat0
                  have hzero : (stage1FailAssert (n := n) q₀ c
                      ((τ'.subst DurrHoyerVar.cand (o.val : ℤ)).subst
                        DurrHoyerVar.q (fun σ' ↦ σ' DurrHoyerVar.q + m.val))).1.mat = 0 := hmat0
                  simpa [Store.subst, hτ'q, hτq, hne] using
                    congrArg (fun X ↦ (compProj o)ᴴ * X * (compProj o)ᴴᴴ) hzero
              rw [wp_qSeq, wp_multiGroverAlgo_other_const (smallerSet f y) m.val _ τ 0 hQ_zero]
              simp
            exact h0_eq.le
        have hdom : ∀ τ : Store DurrHoyerVar,
            τ DurrHoyerVar.q = q₀ → τ DurrHoyerVar.improved = 0 → τ DurrHoyerVar.best = y.val →
            (wp (dispatchFin (2 ^ s) (fun σ' ↦ σ' DurrHoyerVar.r % (2 ^ s : ℤ)) (fun m ↦
              multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
              DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
              qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
              then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                    DurrHoyerVar.improved ≔ 1)
              else skip)) (stage1FailAssert q₀ c) τ).1 ≤
            (if τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 then c else 0) •
              (1 : HermitianMat (Fin d) ℂ) := by
          intro τ hτq hτi hτb
          have hpos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
          have hnn := Int.emod_nonneg (τ DurrHoyerVar.r) hpos.ne'
          have hlt := Int.emod_lt_of_pos (τ DurrHoyerVar.r) hpos
          have hlt_nat : (τ DurrHoyerVar.r % (2 ^ s : ℤ)).toNat < 2 ^ s := by
            have hc : ((2 ^ s : ℕ) : ℤ) = (2 : ℤ) ^ s := by push_cast; rfl
            omega
          let m : Fin (2 ^ s) := ⟨(τ DurrHoyerVar.r % (2 ^ s : ℤ)).toNat, hlt_nat⟩
          have hm_eq : τ DurrHoyerVar.r % (2 ^ s : ℤ) = m.val := (Int.toNat_of_nonneg hnn).symm
          rw [wp_dispatchFin_eq (2 ^ s) _ _ m _ τ hm_eq]
          have hm0_iff : m.val = 0 ↔ τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 := by
            rw [hm_eq]; exact_mod_cast Iff.rfl
          simpa [hm0_iff] using hinner m τ hτq hτi hτb
        let ψdom : CQAssertion (Store DurrHoyerVar) d := fun τ ↦
          .diagonal fun _ ↦ ⟨max 0 (min (if τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 then c else 0) 1),
            by simp⟩
        have hψdom_apply (τ : Store DurrHoyerVar) :
            (ψdom τ).1 = (if τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 then c else 0) •
              (1 : HermitianMat (Fin d) ℂ) := by
          by_cases h : τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0
          · change HermitianMat.diagonal ℂ (fun _ ↦ max 0 (min
              (if τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 then c else 0) 1)) = _
            rw [ite_eq_left h]
            change HermitianMat.diagonal ℂ (fun _ ↦ max 0 (min c 1)) = c • 1
            rw [min_eq_left hc1, max_eq_right hc0, HermitianMat.smul_one_eq_diagonal]
          · change HermitianMat.diagonal ℂ (fun _ ↦ max 0 (min
              (if τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 then c else 0) 1)) = _
            rw [ite_eq_right h, min_eq_left zero_le_one, max_self, zero_smul]
            exact HermitianMat.ext (by ext a b; simp [HermitianMat.diagonal])
        have hle_dom :
            (wp (uniformSample DurrHoyerVar.r)
              (wp (dispatchFin (2 ^ s) (fun σ' ↦ σ' DurrHoyerVar.r % (2 ^ s : ℤ)) (fun m ↦
                multiGroverAlgo DurrHoyerVar.r DurrHoyerVar.cand m.val (smallerSet f y) ;;
                DurrHoyerVar.q ≔ (fun σ' ↦ σ' DurrHoyerVar.q + m.val) ;;
                qif (fun σ' ↦ ∃ x : Fin d, σ' DurrHoyerVar.cand = x.val ∧ f x < f y)
                then (DurrHoyerVar.best ≔ (fun σ' ↦ σ' DurrHoyerVar.cand) ;;
                      DurrHoyerVar.improved ≔ 1)
                else skip)) (stage1FailAssert q₀ c)) σ).1 ≤
            (wp (uniformSample DurrHoyerVar.r) ψdom σ).1 := by
          have hmat_le : ∀ (A B : CQAssertion (Store DurrHoyerVar) d),
              (∀ o : Fin d, A (σ.subst DurrHoyerVar.r o.val) ≤ B (σ.subst DurrHoyerVar.r o.val)) →
              wp (uniformSample DurrHoyerVar.r) A σ ≤ wp (uniformSample DurrHoyerVar.r) B σ := by
            intro A B hAB
            have hmeas_le : (CQAssertion.qMeasure compMeasurement DurrHoyerVar.r A σ).1 ≤
                (CQAssertion.qMeasure compMeasurement DurrHoyerVar.r B σ).1 := by
              rw [CQAssertion.qMeasure_coe, CQAssertion.qMeasure_coe]
              exact Finset.sum_le_sum fun o _ ↦ HermitianMat.conj_mono' (hAB o)
            have hassign_le :
                (CQAssertion.qAssign (hadamardUnitary (q := n))
                  (CQAssertion.qMeasure compMeasurement DurrHoyerVar.r A) σ).1 ≤
                (CQAssertion.qAssign (hadamardUnitary (q := n))
                  (CQAssertion.qMeasure compMeasurement DurrHoyerVar.r B) σ).1 := by
              rw [CQAssertion.qAssign_apply, CQAssertion.qAssign_apply]
              exact HermitianMat.conj_mono' hmeas_le
            simp only [uniformSample, wp_qSeq, wp_qSet, wp_qAssign, wp_qMeasure]
            change (CQAssertion.qSet _ σ).1 ≤ (CQAssertion.qSet _ σ).1
            rw [CQAssertion.qSet_coe, CQAssertion.qSet_coe]
            exact Finset.sum_le_sum fun i _ ↦ HermitianMat.conj_mono' hassign_le
          exact hmat_le _ _ fun o ↦ by
            change (wp _ _ _).1 ≤ (ψdom _).1
            rw [hψdom_apply]
            exact hdom _ (by simp [Store.subst, hqe]) (by simp [Store.subst, hi])
              (by simp [Store.subst, hby])
        refine hle_dom.trans ?_
        rw [wp_uniformSample_of_scalar DurrHoyerVar.r ψdom
          (fun τ ↦ if τ DurrHoyerVar.r % (2 ^ s : ℤ) = 0 then c else 0) σ
          (fun o ↦ hψdom_apply _)]
        have hsum_eq :
            (d : ℝ)⁻¹ * ∑ o : Fin d, (if (o.val : ℤ) % (2 ^ s : ℤ) = 0 then c else 0) =
              ((2 ^ s : ℕ) : ℝ)⁻¹ * c := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard := card_mod_two_pow s hs ⟨0, pow_pos (by norm_num) s⟩
          simp only [Nat.cast_zero] at hcard
          rw [hcard]
          have hmul : (2 ^ (n - s) : ℝ) * (2 ^ s : ℝ) = (d : ℝ) := by
            exact_mod_cast (show 2 ^ (n - s) * 2 ^ s = d by rw [← pow_add, Nat.sub_add_cancel hs])
          have h2s : ((2 ^ s : ℕ) : ℝ) ≠ 0 := by positivity
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          push_cast at hmul ⊢
          field_simp
          calc (2 : ℝ) ^ (n - s) * c * 2 ^ s = (2 ^ (n - s) * 2 ^ s) * c := by ring
            _ = 2 ^ n * c := by rw [hmul]
        have hlhs_eq : ((2 ^ n : ℝ)⁻¹ * ∑ o : Fin (2 ^ n),
            if (σ.subst DurrHoyerVar.r (o.val : ℤ)) DurrHoyerVar.r % 2 ^ s = 0
              then c else 0) = ((2 ^ s : ℕ) : ℝ)⁻¹ * c := by
          have hsub : ∑ o : Fin (2 ^ n),
              (if (σ.subst DurrHoyerVar.r (o.val : ℤ)) DurrHoyerVar.r % 2 ^ s = 0
                then c else 0) =
              ∑ o : Fin d, (if (o.val : ℤ) % (2 ^ s : ℤ) = 0 then c else 0) :=
            Finset.sum_congr rfl fun o _ ↦ by simp [Store.subst]
          rw [hsub]
          simpa [Nat.cast_pow, Nat.cast_ofNat] using hsum_eq
        refine (congrArg (· • (1 : HermitianMat (Fin d) ℂ)) hlhs_eq).le.trans ?_
        split_ifs with hs0
        · subst hs0
          simp only [pow_zero, Nat.cast_one, inv_one, one_mul, le_rfl]
        · exact le_rfl
      · -- `q₀ < σ q`: `q` never decreases, so `stage1FailAssert q₀ c` evaluates to `0`.
        have hlt : q₀ < σ DurrHoyerVar.q := lt_of_le_of_ne hq (Ne.symm hqe)
        have hle : stage1FailAssert (n := n) q₀ c ≤ fun τ ↦ ⌜¬ (q₀ + 1 ≤ τ DurrHoyerVar.q)⌝ := by
          intro τ
          change (stage1FailAssert (n := n) q₀ c τ).1 ≤ _
          rw [stage1FailAssert_apply _ _ hc0 hc1]
          by_cases hτ : q₀ + 1 ≤ τ DurrHoyerVar.q
          · have hne : τ DurrHoyerVar.q ≠ q₀ := by omega
            simp [hτ, hne]
          · by_cases hcond : τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
                ∃ y : Fin d, τ DurrHoyerVar.best = y.val
            · rw [ite_eq_left hcond]
              change c • 1 ≤ (⌜¬ (q₀ + 1 ≤ τ DurrHoyerVar.q)⌝ : Observable (Fin d)).1
              simp only [hτ, not_false_eq_true, Observable.ofProp_true]
              change c • (1 : HermitianMat (Fin d) ℂ) ≤ (1 : HermitianMat (Fin d) ℂ)
              rw [HermitianMat.smul_one_eq_diagonal, ← HermitianMat.diagonal_one,
                HermitianMat.diagonal_le_diagonal]
              exact fun _ ↦ hc1
            · rw [ite_eq_right hcond, zero_smul]
              exact (⌜¬ (q₀ + 1 ≤ τ DurrHoyerVar.q)⌝ : Observable (Fin d)).2.1
        have h0 : wp (bbhtTrial f s) (fun τ ↦ ⌜¬ (q₀ + 1 ≤ τ DurrHoyerVar.q)⌝) σ = ⊥ :=
          wp_not_eq_bot_of_wp_eq_top (bbhtTrial f s) (fun τ ↦ q₀ + 1 ≤ τ DurrHoyerVar.q) σ
            (hq_trial (q₀ + 1) σ (by omega))
        exact (wp_mono _ hle σ).trans (by rw [h0]; exact bot_le)
    · -- `∀ y, σ best ≠ y.val`: `bbhtTrial` is `skip`, and `stage1FailAssert` is `0`.
      simp only [bbhtTrial, wp_qIf, hi, ↓reduceIte]
      rw [wp_dispatchFin_not_mem d _ _ _ σ (by push Not at hy; exact hy)]
      change (stage1FailAssert (n := n) q₀ c σ).1 ≤ _
      rw [stage1FailAssert_apply _ _ hc0 hc1, stage1FailAssert_apply _ _ hfactor0 hfactor1]
      simp [hy]
  · -- `σ improved ≠ 0`: `bbhtTrial` is `skip`, and `stage1FailAssert` is `0`.
    simp only [bbhtTrial, wp_qIf, hi, ↓reduceIte, wp_skip]
    change (stage1FailAssert (n := n) q₀ c σ).1 ≤ _
    rw [stage1FailAssert_apply _ _ hc0 hc1, stage1FailAssert_apply _ _ hfactor0 hfactor1]
    simp [hi]

private lemma wp_bbhtPass_stage1Fail_le (hn : 1 ≤ n) (f : Fin d → ℤ) (q₀ : ℤ)
    (σ : Store DurrHoyerVar) (hq : q₀ ≤ σ DurrHoyerVar.q) :
    wp (bbhtPass f) (fun τ ↦ ⌜τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
      ∃ y : Fin d, τ DurrHoyerVar.best = y.val⌝) σ ≤
      (.ofProb (1 / 16) : CQAssertion (Store DurrHoyerVar) d) σ := by
  have heq : (fun τ : Store DurrHoyerVar ↦ ⌜τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
      ∃ y : Fin d, τ DurrHoyerVar.best = y.val⌝) = stage1FailAssert (n := n) q₀ 1 := by
    funext τ
    apply Subtype.ext
    rw [stage1FailAssert_apply q₀ 1 zero_le_one le_rfl]
    by_cases h : τ DurrHoyerVar.q = q₀ ∧ τ DurrHoyerVar.improved = 0 ∧
        ∃ y : Fin d, τ DurrHoyerVar.best = y.val <;> simp [h]
  rw [heq]
  have htail : ∀ (L : ℕ), 2 ≤ L → L ≤ n + 1 →
      ∀ τ : Store DurrHoyerVar, q₀ ≤ τ DurrHoyerVar.q →
        wp (bbhtPassFrom f L) (stage1FailAssert q₀ 1) τ ≤
          (.ofProb (1 / 16) : CQAssertion (Store DurrHoyerVar) d) τ := by
    have hstage_le (s : ℕ) (hs : s ≤ n) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
        (τ : Store DurrHoyerVar) (hτq : q₀ ≤ τ DurrHoyerVar.q) :
        wp (bbhtStage f s) (stage1FailAssert q₀ c) τ ≤
          stage1FailAssert q₀ (if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ ^ 4 * c) τ := by
      set α : ℝ := if s = 0 then 1 else ((2 ^ s : ℕ) : ℝ)⁻¹
      have hα0 : 0 ≤ α := by dsimp [α]; split_ifs <;> positivity
      have hα1 : α ≤ 1 := by
        dsimp [α]; split_ifs
        · exact le_rfl
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ s))
      have hq_pres : ∀ (q₁ : ℤ) (τ' : Store DurrHoyerVar), q₁ ≤ τ' DurrHoyerVar.q →
          wp (bbhtTrial f s) (fun σ' ↦ ⌜q₁ ≤ σ' DurrHoyerVar.q⌝) τ' = ⊤ := by
        have hbody (y : Fin d) : ExactQCost f (bbhtTrialBody f s y) :=
          (ExactQCost.uniformSample hn f DurrHoyerVar.r (by decide)).seq <|
            ExactQCost.dispatchFin (2 ^ s) _ _ fun m ↦
              ExactQCost.seq_assoc <|
                (ExactQCost_multiGroverAlgo_addQ hn f y m.val).seq <|
                  ExactQCost.qIf _
                    ((ExactQCost.assign_of_ne f DurrHoyerVar.best (by decide) _).seq
                      (ExactQCost.assign_of_ne f DurrHoyerVar.improved (by decide) _))
                    (.skip f)
        exact (ExactQCost.qIf _ (ExactQCost.dispatchFin d _ _ hbody) (.skip f)).1
      have hstep (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (τ' : Store DurrHoyerVar)
          (hτ'q : q₀ ≤ τ' DurrHoyerVar.q) :
          wp (bbhtTrial f s) (stage1FailAssert q₀ r) τ' ≤
            stage1FailAssert q₀ (α * r) τ' := by
        simpa [α] using wp_bbhtTrial_stage1Fail_le hn f s hs q₀ r hr0 hr1 τ' hτ'q
      have hmono_ge (A B : CQAssertion (Store DurrHoyerVar) d)
          (hAB : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q → A τ' ≤ B τ')
          (τ' : Store DurrHoyerVar) (hτ'q : q₀ ≤ τ' DurrHoyerVar.q) :
          wp (bbhtTrial f s) A τ' ≤ wp (bbhtTrial f s) B τ' :=
        wp_mono_on (bbhtTrial f s) (fun σ' ↦ q₀ ≤ σ' DurrHoyerVar.q) A B (hq_pres q₀) hAB hτ'q
      have h1 := hstep c hc0 hc1
      have hαc1 : α * c ≤ 1 := by nlinarith
      have hα2c1 : α * (α * c) ≤ 1 := by nlinarith
      have hα3c1 : α * (α * (α * c)) ≤ 1 := by nlinarith
      have h2 : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q →
          wp (bbhtTrial f s) (wp (bbhtTrial f s) (stage1FailAssert q₀ c)) τ' ≤
            stage1FailAssert q₀ (α * (α * c)) τ' := fun τ' hτ'q ↦
        (hmono_ge _ _ h1 τ' hτ'q).trans
          (hstep (α * c) (mul_nonneg hα0 hc0) hαc1 τ' hτ'q)
      have h3 : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q →
          wp (bbhtTrial f s) (wp (bbhtTrial f s) (wp (bbhtTrial f s) (stage1FailAssert q₀ c))) τ' ≤
            stage1FailAssert q₀ (α * (α * (α * c))) τ' := fun τ' hτ'q ↦
        (hmono_ge _ _ h2 τ' hτ'q).trans
          (hstep _ (by positivity) hα2c1 τ' hτ'q)
      have h4 := (hmono_ge _ _ h3 τ hτq).trans (hstep _ (by positivity) hα3c1 τ hτq)
      have hcoeff : α * (α * (α * (α * c))) =
          if s = 0 then c else ((2 ^ s : ℕ) : ℝ)⁻¹ ^ 4 * c := by
        dsimp [α]; split_ifs <;> ring
      simpa [bbhtStage, hcoeff] using h4
    intro L hL2 hLn
    induction L with
    | zero => omega
    | succ L ih =>
        by_cases h2 : L < 2
        · have hL1 : L = 1 := by omega
          subst hL1
          intro τ hτq
          rw [bbhtPassFrom, wp_qSeq]
          have h1 : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q →
              wp (bbhtStage f 1) (stage1FailAssert q₀ 1) τ' ≤
                (.ofProb (1 / 16) : CQAssertion (Store DurrHoyerVar) d) τ' := fun τ' hτ'q ↦ by
            have := hstage_le 1 (by omega) 1 zero_le_one le_rfl τ' hτ'q
            refine this.trans ?_
            change (stage1FailAssert (n := n) q₀ _ τ').1 ≤ _
            have hc_eq : (if (1 : ℕ) = 0 then (1 : ℝ) else ((2 ^ 1 : ℕ) : ℝ)⁻¹ ^ 4 * 1) =
              1 / 16 := by
              norm_num
            rw [hc_eq, stage1FailAssert_apply _ _ (by norm_num) (by norm_num),
              CQAssertion.ofProb_apply_of_bounds (1 / 16) (by norm_num) (by norm_num)]
            split_ifs
            · exact le_rfl
            · rw [zero_smul, HermitianMat.smul_one_eq_diagonal, HermitianMat.zero_le_iff]
              exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by
                rw [Complex.le_def]; exact ⟨by norm_num, rfl⟩
          have hloss0 : (bbhtPassFrom f 1).Lossless := bbhtPassFrom_lossless f 1
          have hq_pres0 : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q →
              wp (bbhtPassFrom f 1) (fun σ' ↦ ⌜q₀ ≤ σ' DurrHoyerVar.q⌝) τ' = ⊤ := by
            have hbody (s : ℕ) (y : Fin d) : ExactQCost f (bbhtTrialBody f s y) :=
              (ExactQCost.uniformSample hn f DurrHoyerVar.r (by decide)).seq <|
                ExactQCost.dispatchFin (2 ^ s) _ _ fun m ↦
                  ExactQCost.seq_assoc <|
                    (ExactQCost_multiGroverAlgo_addQ hn f y m.val).seq <|
                      ExactQCost.qIf _
                        ((ExactQCost.assign_of_ne f DurrHoyerVar.best (by decide) _).seq
                          (ExactQCost.assign_of_ne f DurrHoyerVar.improved (by decide) _))
                        (.skip f)
            have ht : ExactQCost f (bbhtTrial f 0) :=
              ExactQCost.qIf _ (ExactQCost.dispatchFin d _ _ (hbody 0)) (.skip f)
            have hfrom : ExactQCost f (bbhtPassFrom f 1) :=
              (ExactQCost.skip f).seq (ht.seq (ht.seq (ht.seq ht)))
            exact hfrom.1 q₀
          -- Use `wp_mono` on `{τ' | q₀ ≤ τ' q}`: on `τ'`, `wp (bbhtPassFrom f 1) A τ ≤ wp
          -- (bbhtPassFrom f 1) (.ofProb (1/16)) τ = .ofProb (1/16) τ`!
          have hstep0 : wp (bbhtPassFrom f 1) (wp (bbhtStage f 1) (stage1FailAssert q₀ 1)) τ ≤
              wp (bbhtPassFrom f 1) (.ofProb (1 / 16)) τ :=
            wp_mono_on (bbhtPassFrom f 1) (fun σ' ↦ q₀ ≤ σ' DurrHoyerVar.q) _ _ hq_pres0 h1 hτq
          have hofP : wp (bbhtPassFrom f 1) (.ofProb (1 / 16)) τ =
              (.ofProb (1 / 16) : CQAssertion (Store DurrHoyerVar) d) τ :=
            congrFun (wp_ofProb_of_lossless (bbhtPassFrom f 1) hloss0 (1 / 16)
              (by norm_num) (by norm_num)) τ
          exact hstep0.trans_eq hofP
        · intro τ hτq
          rw [bbhtPassFrom, wp_qSeq]
          have hstageL : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q →
              wp (bbhtStage f L) (stage1FailAssert q₀ 1) τ' ≤ stage1FailAssert q₀ 1 τ' := by
            intro τ' hτ'q
            have h := hstage_le L (by omega) 1 zero_le_one le_rfl τ' hτ'q
            refine h.trans ?_
            change (stage1FailAssert (n := n) q₀ _ τ').1 ≤ _
            rw [stage1FailAssert_apply _ _ (by split_ifs <;> positivity)
                (by split_ifs
                    · exact le_rfl
                    · have hinv : ((2 ^ L : ℕ) : ℝ)⁻¹ ≤ 1 :=
                        inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ L))
                      simpa using pow_le_one₀ (by positivity) hinv),
              stage1FailAssert_apply _ _ zero_le_one le_rfl]
            split_ifs with hc hs0
            · exact le_rfl
            · rw [one_smul, HermitianMat.smul_one_eq_diagonal, ← HermitianMat.diagonal_one,
                HermitianMat.diagonal_le_diagonal]
              intro _
              have hinv : ((2 ^ L : ℕ) : ℝ)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ L))
              simpa using pow_le_one₀ (by positivity) hinv
            · exact le_rfl
          have hq_presL : ∀ τ', q₀ ≤ τ' DurrHoyerVar.q →
              wp (bbhtPassFrom f L) (fun σ' ↦ ⌜q₀ ≤ σ' DurrHoyerVar.q⌝) τ' = ⊤ := by
            have hbody (s : ℕ) (y : Fin d) : ExactQCost f (bbhtTrialBody f s y) :=
              (ExactQCost.uniformSample hn f DurrHoyerVar.r (by decide)).seq <|
                ExactQCost.dispatchFin (2 ^ s) _ _ fun m ↦
                  ExactQCost.seq_assoc <|
                    (ExactQCost_multiGroverAlgo_addQ hn f y m.val).seq <|
                      ExactQCost.qIf _
                        ((ExactQCost.assign_of_ne f DurrHoyerVar.best (by decide) _).seq
                          (ExactQCost.assign_of_ne f DurrHoyerVar.improved (by decide) _))
                        (.skip f)
            have htrial (s : ℕ) : ExactQCost f (bbhtTrial f s) :=
              .qIf _ (ExactQCost.dispatchFin d _ _ (hbody s)) (.skip f)
            have hstage (s : ℕ) : ExactQCost f (bbhtStage f s) :=
              (htrial s).seq ((htrial s).seq ((htrial s).seq (htrial s)))
            have hfrom : ∀ k, ExactQCost f (bbhtPassFrom f k) := fun k ↦ by
              induction k with
              | zero => exact .skip f
              | succ k ihk => exact ihk.seq (hstage k)
            exact (hfrom L).1 q₀
          have hstepL : wp (bbhtPassFrom f L) (wp (bbhtStage f L) (stage1FailAssert q₀ 1)) τ ≤
              wp (bbhtPassFrom f L) (stage1FailAssert q₀ 1) τ :=
            wp_mono_on (bbhtPassFrom f L) (fun σ' ↦ q₀ ≤ σ' DurrHoyerVar.q) _ _ hq_presL hstageL hτq
          exact hstepL.trans (ih (by omega) (by omega) τ hτq)
  rw [bbhtPass, wp_qSeq, wp_assign, CQAssertion.subst_apply]
  exact htail ((n + 1) / 2 + 1) (by omega) (by omega) _ (by simp [Store.subst, hq])

/-! ### Elementary telescoping lemma and tie-universal ideal bound -/

/-- Elementary telescoping inequality for strictly increasing positive integer sequences:
`∑ i, (a_{i+1} - a_i) / (a_{i+1} √a_i) ≤ 2 (1/√a_0 - 1/√a_m) ≤ 2`. -/
theorem sum_step_div_mul_sqrt_le {m : ℕ} (a : Fin (m + 1) → ℕ)
    (ha0 : 1 ≤ a 0) (hmono : StrictMono a) :
    ∑ i : Fin m, ((a i.succ - a i.castSucc : ℕ) : ℝ) /
        ((a i.succ : ℝ) * √(a i.castSucc : ℝ)) ≤
      2 * (1 / √(a 0 : ℝ) - 1 / √(a (Fin.last m) : ℝ)) ∧
    2 * (1 / √(a 0 : ℝ) - 1 / √(a (Fin.last m) : ℝ)) ≤ 2 := by
  have hterm (i : Fin m) :
      ((a i.succ - a i.castSucc : ℕ) : ℝ) / ((a i.succ : ℝ) * √(a i.castSucc : ℝ)) ≤
        2 * (1 / √(a i.castSucc : ℝ) - 1 / √(a i.succ : ℝ)) := by
    have hlt : a i.castSucc < a i.succ := hmono Fin.castSucc_lt_succ
    have hpos_i : (0 : ℝ) < a i.castSucc := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < a 0) (hmono.monotone (Fin.zero_le _))
    have hpos_j : (0 : ℝ) < a i.succ := by
      exact_mod_cast lt_trans (by omega : 0 < a 0) (hmono (Fin.pos_of_ne_zero (Fin.succ_ne_zero i)))
    have hsi : 0 < √(a i.castSucc : ℝ) := Real.sqrt_pos.mpr hpos_i
    have hsj : 0 < √(a i.succ : ℝ) := Real.sqrt_pos.mpr hpos_j
    have hsq_i : √(a i.castSucc : ℝ) ^ 2 = (a i.castSucc : ℝ) := Real.sq_sqrt hpos_i.le
    have hsq_j : √(a i.succ : ℝ) ^ 2 = (a i.succ : ℝ) := Real.sq_sqrt hpos_j.le
    have hs_le : √(a i.castSucc : ℝ) ≤ √(a i.succ : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)
    rw [Nat.cast_sub hlt.le]
    have hdiff : (a i.succ : ℝ) - a i.castSucc =
        (√(a i.succ : ℝ) - √(a i.castSucc : ℝ)) * (√(a i.succ : ℝ) + √(a i.castSucc : ℝ)) := by
      nlinarith
    rw [hdiff, show 1 / √(a i.castSucc : ℝ) - 1 / √(a i.succ : ℝ) =
        (√(a i.succ : ℝ) - √(a i.castSucc : ℝ)) / (√(a i.castSucc : ℝ) * √(a i.succ : ℝ)) by
      field_simp]
    rw [show 2 * ((√(a i.succ : ℝ) - √(a i.castSucc : ℝ)) /
          (√(a i.castSucc : ℝ) * √(a i.succ : ℝ))) =
        (√(a i.succ : ℝ) - √(a i.castSucc : ℝ)) * (2 * √(a i.succ : ℝ)) /
          ((a i.succ : ℝ) * √(a i.castSucc : ℝ)) by
      field_simp; nlinarith]
    gcongr
    linarith
  have htele : ∀ (k : ℕ) (b : Fin (k + 1) → ℕ),
      ∑ i : Fin k, (1 / √(b i.castSucc : ℝ) - 1 / √(b i.succ : ℝ)) =
        1 / √(b 0 : ℝ) - 1 / √(b (Fin.last k) : ℝ) := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih =>
        intro b
        rw [Fin.sum_univ_castSucc]
        have hih := ih (fun j ↦ b j.castSucc)
        simp only [Fin.succ_castSucc] at hih ⊢
        change (∑ i : Fin k, (1 / √(b i.castSucc.castSucc : ℝ) - 1 / √(b i.succ.castSucc : ℝ))) +
          _ = _
        rw [hih]
        change (1 / √(b 0 : ℝ) - 1 / √(b (Fin.last k).castSucc : ℝ)) +
          (1 / √(b (Fin.last k).castSucc : ℝ) - 1 / √(b (Fin.last (k + 1)) : ℝ)) = _
        ring
  constructor
  · calc ∑ i : Fin m, ((a i.succ - a i.castSucc : ℕ) : ℝ) /
            ((a i.succ : ℝ) * √(a i.castSucc : ℝ))
        ≤ ∑ i : Fin m, 2 * (1 / √(a i.castSucc : ℝ) - 1 / √(a i.succ : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * ∑ i : Fin m, (1 / √(a i.castSucc : ℝ) - 1 / √(a i.succ : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * (1 / √(a 0 : ℝ) - 1 / √(a (Fin.last m) : ℝ)) := by rw [htele m a]
  · have h1 : 1 / √(a 0 : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ √(a 0 : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ha0)
      exact (div_le_one (by linarith)).mpr this
    have h2 : 0 ≤ 1 / √(a (Fin.last m) : ℝ) := by positivity
    linarith

/-- Tie-universal lower bound on `∑_{x ∈ smallerSet f y} (if |M_x| = 0 then 2 else 1 / √|M_x|)`
via strong induction on `(smallerSet f y).card` (peeling off the top tied layer). -/
private lemma dhSumBound (f : Fin d → ℤ) :
    ∀ (y : Fin d),
      2 * √((smallerSet f y).card : ℝ) ≤
        ∑ x ∈ smallerSet f y,
          (if (smallerSet f x).card = 0 then (2 : ℝ) else 1 / √((smallerSet f x).card : ℝ)) := by
  intro y
  generalize hk : (smallerSet f y).card = k
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih =>
      by_cases h0 : (smallerSet f y).card = 0
      · have hem : smallerSet f y = ∅ := Finset.card_eq_zero.mp h0
        have hk0 : k = 0 := hk.symm.trans h0
        simp only [hem, hk0, Nat.cast_zero, Real.sqrt_zero, mul_zero, Finset.sum_empty, le_rfl]
      · have hne : (smallerSet f y).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image (smallerSet f y) f hne
        let S' := (smallerSet f y).filter (fun x ↦ f x < f z)
        let T := (smallerSet f y).filter (fun x ↦ f x = f z)
        have hS'_eq : S' = smallerSet f z := by
          ext x
          simp only [S', smallerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz_mem ⊢
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hz_mem, h⟩⟩
        have hT_eq : ∀ x ∈ T, smallerSet f x = S' := by
          intro x hx
          simp only [T, Finset.mem_filter] at hx
          rw [hS'_eq]
          ext w
          simp [smallerSet, hx.2]
        have hdisj : Disjoint S' T := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [S', T, Finset.mem_filter] at hx1 hx2
          omega
        have hunion : S' ∪ T = smallerSet f y := by
          ext x
          simp only [Finset.mem_union, S', T, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro hx
            have hle := hz_max x hx
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact Or.inl ⟨hx, hlt⟩
            · exact Or.inr ⟨hx, heq⟩
        have hcard_lt : S'.card < k := by
          rw [← hk, hS'_eq]
          simp only [smallerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz_mem
          exact smallerSet_card_lt_of_lt f hz_mem
        have hcard_add : S'.card + T.card = k := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hk]
        have hih : 2 * √(S'.card : ℝ) ≤
            ∑ x ∈ S', (if (smallerSet f x).card = 0 then (2 : ℝ)
              else 1 / √((smallerSet f x).card : ℝ)) := by
          rw [hS'_eq]
          exact ih (smallerSet f z).card (hS'_eq ▸ hcard_lt) z rfl
        rw [← hunion, Finset.sum_union hdisj]
        have hT_sum :
            ∑ x ∈ T, (if (smallerSet f x).card = 0 then (2 : ℝ)
              else 1 / √((smallerSet f x).card : ℝ)) =
            (T.card : ℝ) * (if S'.card = 0 then 2 else 1 / √(S'.card : ℝ)) := by
          have : ∀ x ∈ T,
              (if (smallerSet f x).card = 0 then (2 : ℝ)
                else 1 / √((smallerSet f x).card : ℝ)) =
              (if S'.card = 0 then 2 else 1 / √(S'.card : ℝ)) := fun x hx ↦ by
            rw [hT_eq x hx]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        rw [hT_sum]
        by_cases ha0 : S'.card = 0
        · have hTk : T.card = k := by omega
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.pos_of_ne_zero (hk ▸ h0))
          have hsq : √(k : ℝ) ≤ k := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
          simp only [ha0, ↓reduceIte, hTk, Nat.cast_zero, Real.sqrt_zero, mul_zero] at hih ⊢
          linarith
        · simp only [ha0, ↓reduceIte]
          have ha_pos : (0 : ℝ) < S'.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (hk ▸ h0))
          have hT_real : (T.card : ℝ) = (k : ℝ) - S'.card := by
            have := congrArg (fun m : ℕ ↦ (m : ℝ)) hcard_add
            push_cast at this; linarith
          have hsa : 0 < √(S'.card : ℝ) := Real.sqrt_pos.mpr ha_pos
          have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
          have hsa_le : √(S'.card : ℝ) ≤ √(k : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hcard_lt.le)
          have hsq_a : √(S'.card : ℝ) ^ 2 = (S'.card : ℝ) := Real.sq_sqrt ha_pos.le
          have hsq_k : √(k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          have hstep : 2 * (√(k : ℝ) - √(S'.card : ℝ)) ≤ (T.card : ℝ) * (1 / √(S'.card : ℝ)) := by
            rw [hT_real, mul_one_div, le_div_iff₀ hsa]
            nlinarith
          linarith

/-- Rank potential `Φ(t) = 24 √d · (2 - 1/√t)` for `t ≥ 1` and `Φ(0) = 0`. -/
private noncomputable def dhPotential (dim t : ℕ) : ℝ :=
  if t = 0 then 0 else 24 * √(dim : ℝ) * (2 - 1 / √(t : ℝ))

private lemma dhPotential_nonneg (dim t : ℕ) : 0 ≤ dhPotential dim t := by
  unfold dhPotential
  split_ifs with h0
  · exact le_rfl
  · have ht1 : (1 : ℝ) ≤ √(t : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0)
    have hinv : 1 / √(t : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr ht1
    exact mul_nonneg (by positivity) (by linarith)

private lemma dhPotential_le (dim t : ℕ) : dhPotential dim t ≤ 48 * √(dim : ℝ) := by
  unfold dhPotential
  split_ifs
  · positivity
  · have hinv : 0 ≤ 1 / √(t : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (dim : ℝ)]

private lemma dhPotential_step_le (hn : 1 ≤ n) (f : Fin d → ℤ) {y : Fin d} (hy : ¬ isMin f y) :
    let t := (smallerSet f y).card
    let L := (n + 1) / 2 + 1
    fourTrialPassCost t d L +
      fourTrialPassFail t d L * dhPotential d t +
      ((1 - fourTrialPassFail t d L) / t) * ∑ x ∈ smallerSet f y,
        dhPotential d (smallerSet f x).card ≤
    dhPotential d t := by
  intro t L
  have ht_pos : 1 ≤ t := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt (smallerSet_eq_empty_iff f y).mp hy))
  have ht_le : t ≤ d := (smallerSet_card_lt f y).le
  have hrep := fourTrialRepeatCost_le hn ht_pos ht_le
  have hfail := fourTrialPassFail_le hn ht_pos ht_le
  have hp_pos : 0 < 1 - fourTrialPassFail t d L := by linarith
  have hsum_eq : ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card =
      24 * √(d : ℝ) * (2 * (t : ℝ) -
        ∑ x ∈ smallerSet f y,
          (if (smallerSet f x).card = 0 then (2 : ℝ) else 1 / √((smallerSet f x).card : ℝ))) := by
    have hpt (x : Fin d) : dhPotential d (smallerSet f x).card =
        24 * √(d : ℝ) * (2 - if (smallerSet f x).card = 0 then (2 : ℝ)
          else 1 / √((smallerSet f x).card : ℝ)) := by
      by_cases hx : (smallerSet f x).card = 0
      · simp [dhPotential, hx]
      · simp [dhPotential, hx]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_le : (1 / (t : ℝ)) * ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card ≤
      24 * √(d : ℝ) * (2 - 2 / √(t : ℝ)) := by
    rw [hsum_eq]
    have hbd := dhSumBound f y
    have ht_r : (0 : ℝ) < t := by positivity
    have hsub : 2 * (t : ℝ) -
        ∑ x ∈ smallerSet f y,
          (if (smallerSet f x).card = 0 then (2 : ℝ) else 1 / √((smallerSet f x).card : ℝ)) ≤
        2 * (t : ℝ) - 2 * √(t : ℝ) := by linarith
    have hdiv : (2 * (t : ℝ) - 2 * √(t : ℝ)) / (t : ℝ) = 2 - 2 / √(t : ℝ) := by
      have hsq : √(t : ℝ) * √(t : ℝ) = (t : ℝ) := Real.mul_self_sqrt ht_r.le
      have hne : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_r).ne'
      field_simp; nlinarith
    calc (1 / (t : ℝ)) * (24 * √(d : ℝ) * (2 * (t : ℝ) -
            ∑ x ∈ smallerSet f y,
              (if (smallerSet f x).card = 0 then (2 : ℝ) else 1 / √((smallerSet f x).card : ℝ))))
        ≤ (1 / (t : ℝ)) * (24 * √(d : ℝ) * (2 * (t : ℝ) - 2 * √(t : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
      _ = 24 * √(d : ℝ) * ((2 * (t : ℝ) - 2 * √(t : ℝ)) / (t : ℝ)) := by ring
      _ = 24 * √(d : ℝ) * (2 - 2 / √(t : ℝ)) := by rw [hdiv]
  have hkey : fourTrialPassCost t d L / (1 - fourTrialPassFail t d L) +
      (1 / (t : ℝ)) * ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card ≤
      dhPotential d t := by
    have hsqrt_div : √((d : ℝ) / t) = √(d : ℝ) / √(t : ℝ) := Real.sqrt_div (by positivity) _
    have hdh : dhPotential d t = 24 * √(d : ℝ) * (2 - 1 / √(t : ℝ)) := by
      have htne : t ≠ 0 := by omega
      simp only [dhPotential, htne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hrep' : fourTrialPassCost t d L / (1 - fourTrialPassFail t d L) ≤
        24 * (√(d : ℝ) / √(t : ℝ)) := by
      rw [← hsqrt_div]; exact hrep
    rw [hdh]
    have hsum_le' : (1 / (t : ℝ)) * ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card ≤
        24 * √(d : ℝ) * (2 - 2 / √(t : ℝ)) := hsum_le
    have halg : 24 * (√(d : ℝ) / √(t : ℝ)) + 24 * √(d : ℝ) * (2 - 2 / √(t : ℝ)) =
        24 * √(d : ℝ) * (2 - 1 / √(t : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkey hp_pos.le
  rw [mul_add, mul_div_cancel₀ _ hp_pos.ne'] at hmul
  have : (1 - fourTrialPassFail t d L) *
      ((1 / (t : ℝ)) * ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card) =
      ((1 - fourTrialPassFail t d L) / t) *
        ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card := by ring
  linarith

private lemma idealDurrHoyerLoop_expectedIterations_ne_top (hn : 1 ≤ n) (f : Fin d → ℤ)
    (Δ : CQState (Store DurrHoyerVar) d) :
    expectedIterations
      (fun σ ↦ ∃ y : Fin d, σ DurrHoyerVar.best = y.val ∧ ¬ isMin f y) (bbhtPass f) Δ ≠ ⊤ := by
  let g : Store DurrHoyerVar → Prop :=
    fun σ ↦ ∃ y : Fin d, σ DurrHoyerVar.best = y.val ∧ ¬ isMin f y
  let rankFn (σ : Store DurrHoyerVar) : ℕ :=
    open Classical in
    if h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val then (smallerSet f h.choose).card else 0
  have hrank_fin (y : Fin d) (σ : Store DurrHoyerVar) (hby : σ DurrHoyerVar.best = y.val) :
      rankFn σ = (smallerSet f y).card := by
    classical
    have hex : ∃ z : Fin d, σ DurrHoyerVar.best = z.val := ⟨y, hby⟩
    have hch : hex.choose = y := Fin.ext (Int.ofNat.inj (hex.choose_spec.symm.trans hby))
    simp [rankFn, hex, hch]
  have hrank_le (σ : Store DurrHoyerVar) : rankFn σ ≤ d := by
    classical unfold rankFn; split_ifs
    · exact (smallerSet_card_lt f _).le
    · exact Nat.zero_le d
  let expectedRank (Δ' : CQState (Store DurrHoyerVar) d) : ℝ≥0∞ :=
    ∑' σ, (Δ' σ).trace * (rankFn σ : ℝ≥0∞)
  have hdrop (Δ' : CQState (Store DurrHoyerVar) d) :
      expectedRank ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) +
        ENNReal.ofReal (175 / 256) * (Δ'.restrict g).trace ≤
      expectedRank Δ' := by
    have hM : (0 : ℝ) < ((d : ℕ) : ℝ) := by positivity
    let rNorm : ℤ → ℤ → ℝ := fun _ b ↦
      open Classical in
      if h : ∃ y : Fin d, b = y.val then ((smallerSet f h.choose).card : ℝ) / ((d : ℕ) : ℝ) else 0
    have hr_bd : ∀ a b : ℤ, 0 ≤ rNorm a b ∧ rNorm a b ≤ 1 := by
      intro _ b; classical dsimp [rNorm]; split_ifs
      · exact ⟨by positivity, (div_le_one hM).mpr (by exact_mod_cast (smallerSet_card_lt f _).le)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hr_eq (Δ'' : CQState (Store DurrHoyerVar) d) :
        expectedRank Δ'' = ENNReal.ofReal ((d : ℕ) : ℝ) * ENNReal.ofReal 𝔼[Δ'' ⊨ clAssert (n :=
          n) rNorm] := by
      have hreal : 𝔼[Δ'' ⊨ clAssert (n := n) rNorm] =
          ∑' σ, (Δ'' σ).1.trace * ((rankFn σ : ℝ) / ((d : ℕ) : ℝ)) := by
        rw [expect_eq_tsum]
        refine tsum_congr fun σ ↦ ?_
        rw [clAssert_apply_one _ hr_bd, HermitianMat.inner_smul_left, HermitianMat.one_inner,
          mul_comm]
        congr 1; classical
        by_cases h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val
        · simp [rNorm, rankFn, h, Nat.cast_pow]
        · simp [rNorm, rankFn, h]
      have hsumm : Summable (fun σ ↦ (Δ'' σ).1.trace * ((rankFn σ : ℝ) / ((d : ℕ) : ℝ))) :=
        Summable.of_nonneg_of_le (fun σ ↦ mul_nonneg (Δ'' σ).trace_val_nonneg (by positivity))
          (fun σ ↦ by
            have hle_r : ((rankFn σ : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hrank_le σ
            have : (rankFn σ : ℝ) / ((d : ℕ) : ℝ) ≤ 1 := (div_le_one hM).mpr hle_r
            nlinarith [(Δ'' σ).trace_val_nonneg]) Δ''.summable_trace_val
      rw [hreal, ENNReal.ofReal_tsum_of_nonneg
        (fun σ ↦ mul_nonneg (Δ'' σ).trace_val_nonneg (by positivity)) hsumm,
          ← ENNReal.tsum_mul_left]
      refine tsum_congr fun σ ↦ ?_
      rw [← ENNReal.ofReal_mul hM.le,
        show ((d : ℕ) : ℝ) * ((Δ'' σ).1.trace * ((rankFn σ : ℝ) / ((d : ℕ) : ℝ))) =
          (Δ'' σ).1.trace * rankFn σ by field_simp,
        ENNReal.ofReal_mul (Δ'' σ).trace_val_nonneg,
        ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, PartialDensityOperator.coe_trace]
    have hstep_r :
        𝔼[(interp (bbhtPass f)).toStateFun (Δ'.restrict g) ⊨ clAssert rNorm] +
          (175 / 256 : ℝ) / d * (Δ'.restrict g).trace ≤
        𝔼[Δ'.restrict g ⊨ clAssert rNorm] := by
      rw [← expect_wp, CQState.coe_trace_eq_tsum, ← tsum_mul_left, expect_eq_tsum,
        expect_eq_tsum,
          ← (summable_expect _ _).tsum_add ((Δ'.restrict g).summable_trace_val.mul_left _)]
      refine ((summable_expect _ _).add ((Δ'.restrict g).summable_trace_val.mul_left
        _)).tsum_le_tsum
        (fun σ ↦ ?_) (summable_expect _ _)
      by_cases hgσ : g σ
      · obtain ⟨y, hby, hnot⟩ := hgσ
        rw [wp_bbhtPass_clAssert hn f rNorm hr_bd y σ hby,
          HermitianMat.inner_smul_left, HermitianMat.one_inner,
          clAssert_apply_one _ hr_bd, HermitianMat.inner_smul_left, HermitianMat.one_inner]
        have hpos : 1 ≤ (smallerSet f y).card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (mt (smallerSet_eq_empty_iff f y).mp hnot))
        have hle : (smallerSet f y).card ≤ d := (smallerSet_card_lt f y).le
        have hfail := fourTrialPassFail_le hn hpos hle
        have hr_y : rNorm 0 y.val = ((smallerSet f y).card : ℝ) / ((d : ℕ) : ℝ) := by
          classical
          have hz : ∃ w : Fin d, (y.val : ℤ) = w.val := ⟨y, rfl⟩
          have hzc : hz.choose = y := Fin.ext (Int.ofNat.inj hz.choose_spec.symm)
          dsimp [rNorm]; rw [dite_eq_left hz, hzc]
        have hr_x (x : Fin d) (hx : x ∈ smallerSet f y) :
            rNorm 1 x.val ≤ (((smallerSet f y).card : ℝ) - 1) / ((d : ℕ) : ℝ) := by
          classical
          have hz : ∃ w : Fin d, (x.val : ℤ) = w.val := ⟨x, rfl⟩
          have hzc : hz.choose = x := Fin.ext (Int.ofNat.inj hz.choose_spec.symm)
          have hlt : (smallerSet f x).card < (smallerSet f y).card := by
            simp only [smallerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact smallerSet_card_lt_of_lt f hx
          dsimp [rNorm]; rw [dite_eq_left hz, hzc]
          gcongr
          have : (smallerSet f x).card + 1 ≤ (smallerSet f y).card := hlt
          have hcr : ((smallerSet f x).card : ℝ) + 1 ≤ (smallerSet f y).card := by
            exact_mod_cast this
          linarith
        have hsum_le : ∑ x ∈ smallerSet f y, rNorm 1 x.val ≤
            ((smallerSet f y).card : ℝ) * ((((smallerSet f y).card : ℝ) - 1) / ((d : ℕ) : ℝ)) := by
          calc _ ≤ ∑ _x ∈ smallerSet f y, ((((smallerSet f y).card : ℝ) - 1) / ((d : ℕ) : ℝ)) :=
                Finset.sum_le_sum hr_x
            _ = _ := by simp
        have hp_nn : 0 ≤ 1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) := by
          linarith
        have ht_r : (0 : ℝ) < (smallerSet f y).card := by positivity
        have hcoeff : fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
              (((smallerSet f y).card : ℝ) / d) +
            ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
              (smallerSet f y).card) * ∑ x ∈ smallerSet f y, rNorm 1 x.val +
            (175 / 256 : ℝ) / d ≤ ((smallerSet f y).card : ℝ) / d := by
          have h1 : ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
              (smallerSet f y).card) * ∑ x ∈ smallerSet f y, rNorm 1 x.val ≤
              (1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) *
                ((((smallerSet f y).card : ℝ) - 1) / d) := by
            calc _ ≤ ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                    (smallerSet f y).card) *
                    (((smallerSet f y).card : ℝ) *
                      ((((smallerSet f y).card : ℝ) - 1) / ((d : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hsum_le (div_nonneg hp_nn ht_r.le)
              _ = _ := by push_cast; field_simp
          have h2 : (1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) *
                (((smallerSet f y).card : ℝ) / d) -
              (1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) *
                ((((smallerSet f y).card : ℝ) - 1) / d) =
              (1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) / d := by ring
          have h3 : (175 / 256 : ℝ) / d ≤
              (1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) / d := by
            gcongr; linarith
          linarith
        simp only [ite_eq_right (by omega : (smallerSet f y).card ≠ 0), hr_y]
        have hr_by : rNorm (σ DurrHoyerVar.improved) (σ DurrHoyerVar.best) =
            ((smallerSet f y).card : ℝ) / ((d : ℕ) : ℝ) := by rw [hby]; exact hr_y
        rw [hr_by]
        have htr_nn : 0 ≤ ((Δ'.restrict g) σ).1.trace := ((Δ'.restrict g) σ).trace_val_nonneg
        have hcoeff' : fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
              (((smallerSet f y).card : ℝ) / ((d : ℕ) : ℝ)) +
            ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
              (smallerSet f y).card) * ∑ x ∈ smallerSet f y, rNorm 1 x.val +
            (175 / 256 : ℝ) / ((d : ℕ) : ℝ) ≤ ((smallerSet f y).card : ℝ) / ((d : ℕ) : ℝ) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcoeff
        have hmul_tr := mul_le_mul_of_nonneg_right hcoeff' htr_nn
        have hsum_eq' : ((Δ'.restrict g) σ).1.trace *
            (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
              (((smallerSet f y).card : ℝ) / ((d : ℕ) : ℝ)) +
            ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
              (smallerSet f y).card) * ∑ x ∈ smallerSet f y, rNorm 1 x.val) +
            (175 / 256 : ℝ) / ((d : ℕ) : ℝ) * ((Δ'.restrict g) σ).1.trace ≤
            ((Δ'.restrict g) σ).1.trace * (((smallerSet f y).card : ℝ) / ((d : ℕ) : ℝ)) := by
          linarith
        simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hsum_eq'
      · simp [hgσ]
    have hmul := ENNReal.ofReal_le_ofReal hstep_r
    rw [ENNReal.ofReal_add (expect_eq_tsum _ _ ▸ tsum_nonneg fun _ ↦ expect_term_nonneg _ _ _)
      (by positivity)] at hmul
    rw [hr_eq ((interp (bbhtPass f)).toStateFun (Δ'.restrict g))]
    calc ENNReal.ofReal ((d : ℕ) : ℝ) *
            ENNReal.ofReal 𝔼[(interp (bbhtPass f)).toStateFun (Δ'.restrict g) ⊨ clAssert (n :=
              n) rNorm] +
          ENNReal.ofReal (175 / 256) * (Δ'.restrict g).trace
        = ENNReal.ofReal ((d : ℕ) : ℝ) *
            (ENNReal.ofReal 𝔼[(interp (bbhtPass f)).toStateFun (Δ'.restrict g) ⊨ clAssert (n :=
              n) rNorm] +
              ENNReal.ofReal ((175 / 256 : ℝ) / ((d : ℕ) : ℝ) * (Δ'.restrict g).trace)) := by
          rw [mul_add]
          congr 1
          rw [← ENNReal.ofReal_mul hM.le,
            show ((d : ℕ) : ℝ) * (175 / 256 / ((d : ℕ) : ℝ) * (Δ'.restrict g).trace) =
              (175 / 256 : ℝ) * (Δ'.restrict g).trace by field_simp [hM.ne'],
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 175 / 256),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal ((d : ℕ) : ℝ) * ENNReal.ofReal 𝔼[Δ'.restrict g ⊨ clAssert (n :=
        n) rNorm] :=
          mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmul)
            bot_le
      _ = expectedRank (Δ'.restrict g) := (hr_eq (Δ'.restrict g)).symm
      _ ≤ expectedRank Δ' := ENNReal.tsum_le_tsum fun σ ↦ by by_cases h : g σ <;> simp [h]
  have hind (k : ℕ) (Δ' : CQState (Store DurrHoyerVar) d) :
      ENNReal.ofReal (175 / 256) * ∑ i ∈ Finset.range k,
        ((activeIter g (bbhtPass f) i Δ').trace : ℝ≥0∞) +
        expectedRank (activeIter g (bbhtPass f) k Δ') ≤ expectedRank Δ' := by
    induction k generalizing Δ' with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, activeIter_zero]
        exact ENNReal.tsum_le_tsum fun σ ↦ by by_cases h : g σ <;> simp [h]
    | succ k ih =>
        rw [Finset.sum_range_succ', mul_add, activeIter_zero]
        have hstep_k := ih ((interp (bbhtPass f)).toStateFun (Δ'.restrict g))
        calc ENNReal.ofReal (175 / 256) * ∑ i ∈ Finset.range k,
                ((activeIter g (bbhtPass f) (i + 1) Δ').trace : ℝ≥0∞) +
              ENNReal.ofReal (175 / 256) * (Δ'.restrict g).trace +
              expectedRank (activeIter g (bbhtPass f) (k + 1) Δ')
            = (ENNReal.ofReal (175 / 256) * ∑ i ∈ Finset.range k,
                ((activeIter g (bbhtPass f) i ((interp (bbhtPass f)).toStateFun (Δ'.restrict
                  g))).trace : ℝ≥0∞) +
                expectedRank (activeIter g (bbhtPass f) k
                  ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)))) +
                ENNReal.ofReal (175 / 256) * (Δ'.restrict g).trace := by
              simp only [activeIter_succ]; ring
          _ ≤ expectedRank ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) +
                ENNReal.ofReal (175 / 256) * (Δ'.restrict g).trace := by gcongr
          _ ≤ expectedRank Δ' := hdrop Δ'
  have hle_fin : ENNReal.ofReal (175 / 256) * expectedIterations g (bbhtPass f) Δ ≤
      Δ.trace * (d : ℝ≥0∞) := by
    rw [expectedIterations, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
    refine iSup_le fun k ↦ (le_self_add.trans (hind k Δ)).trans ?_
    dsimp only [expectedRank]
    rw [CQState.trace_eq_tsum, ENNReal.coe_tsum Δ.summable_trace,
      ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun σ ↦ by gcongr; exact_mod_cast hrank_le σ
  intro htop
  rw [htop, ENNReal.mul_top (by positivity)] at hle_fin
  have hfin : (Δ.trace : ℝ≥0∞) * (d : ℝ≥0∞) ≠ ⊤ := by finiteness
  exact hfin (top_unique hle_fin)

/-- Ideal Dürr–Høyer terminates almost surely for all `n ≥ 1` and all `f : Fin (2^n) → ℤ`. -/
theorem idealDurrHoyer_lossless (hn : 1 ≤ n) (f : Fin d → ℤ) : (idealDurrHoyer f).Lossless :=
  (uniformSample_lossless DurrHoyerVar.best).seq <|
    (Lossless.assign _ _).seq <| (bbhtPass_lossless f).qWhile
      (idealDurrHoyerLoop_expectedIterations_ne_top hn f)

/-- Tie-universal expected oracle-query bound for `idealDurrHoyer`: at most `48 √(2 ^ n)`
threshold oracle calls for every `n ≥ 1` and every `f : Fin (2 ^ n) → ℤ` (arbitrary ties). -/
theorem idealDurrHoyer_expected_oracleCalls_le (hn : 1 ≤ n) (f : Fin d → ℤ)
    (Δ : CQState (Store DurrHoyerVar) d) :
    expectedCost (thresholdOracleCalls f) (idealDurrHoyer f) Δ ≤
      Δ.trace * ENNReal.ofReal (48 * √(d : ℝ)) := by
  let g : Store DurrHoyerVar → Prop :=
    fun σ ↦ ∃ y : Fin d, σ DurrHoyerVar.best = y.val ∧ ¬ isMin f y
  let potFn (σ : Store DurrHoyerVar) : ℝ :=
    open Classical in
    if h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val then
      dhPotential d (smallerSet f h.choose).card
    else 0
  let expectedPot (Δ' : CQState (Store DurrHoyerVar) d) : ℝ≥0∞ :=
    ∑' σ, (Δ' σ).trace * ENNReal.ofReal (potFn σ)
  have hpot_fin (y : Fin d) (σ : Store DurrHoyerVar) (hby : σ DurrHoyerVar.best = y.val) :
      potFn σ = dhPotential d (smallerSet f y).card := by
    classical
    have hex : ∃ z : Fin d, σ DurrHoyerVar.best = z.val := ⟨y, hby⟩
    have hch : hex.choose = y := Fin.ext (Int.ofNat.inj (hex.choose_spec.symm.trans hby))
    simp [potFn, hex, hch]
  have hpot_nonneg (σ : Store DurrHoyerVar) : 0 ≤ potFn σ := by
    classical unfold potFn; split_ifs
    · exact dhPotential_nonneg _ _
    · exact le_rfl
  have hpot_le (σ : Store DurrHoyerVar) : potFn σ ≤ 48 * √(d : ℝ) := by
    classical unfold potFn; split_ifs
    · exact_mod_cast dhPotential_le d (smallerSet f _).card
    · positivity
  let potNorm : ℤ → ℤ → ℝ := fun _ b ↦
    open Classical in
    if h : ∃ y : Fin d, b = y.val then
      dhPotential d (smallerSet f h.choose).card / (48 * √(d : ℝ))
    else 0
  have hpot_as_expect (Δ' : CQState (Store DurrHoyerVar) d) :
      expectedPot Δ' = ENNReal.ofReal (48 * √(d : ℝ)) *
        ENNReal.ofReal 𝔼[Δ' ⊨ clAssert (n := n) potNorm] := by
    have hM : 0 < 48 * √(d : ℝ) := by positivity
    have hcl_bd : ∀ a b : ℤ, 0 ≤ potNorm a b ∧ potNorm a b ≤ 1 := by
      intro _ b; classical dsimp [potNorm]; split_ifs
      · exact ⟨div_nonneg (dhPotential_nonneg _ _) hM.le,
          (div_le_one hM).mpr (by exact_mod_cast dhPotential_le d (smallerSet f _).card)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hreal : 𝔼[Δ' ⊨ clAssert (n := n) potNorm] =
        ∑' σ, (Δ' σ).1.trace * (potFn σ / (48 * √(d : ℝ))) := by
      rw [expect_eq_tsum]
      refine tsum_congr fun σ ↦ ?_
      rw [clAssert_apply_one _ hcl_bd, HermitianMat.inner_smul_left,
        HermitianMat.one_inner, mul_comm]
      congr 1
      classical
      by_cases h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val
      · simp [potNorm, potFn, h]
      · simp [potNorm, potFn, h]
    have hsumm : Summable (fun σ ↦ (Δ' σ).1.trace * (potFn σ / (48 * √(d : ℝ)))) :=
      Summable.of_nonneg_of_le (fun σ ↦
        mul_nonneg (Δ' σ).trace_val_nonneg (div_nonneg (hpot_nonneg σ) hM.le))
        (fun σ ↦ by
          have : potFn σ / (48 * √(d : ℝ)) ≤ 1 := (div_le_one hM).mpr (hpot_le σ)
          nlinarith [(Δ' σ).trace_val_nonneg])
        Δ'.summable_trace_val
    rw [hreal, ENNReal.ofReal_tsum_of_nonneg
      (fun σ ↦ mul_nonneg (Δ' σ).trace_val_nonneg (div_nonneg (hpot_nonneg σ) hM.le)) hsumm,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ ↦ ?_
    rw [← ENNReal.ofReal_mul hM.le, show (48 * √(d : ℝ)) *
        ((Δ' σ).1.trace * (potFn σ / (48 * √(d : ℝ)))) = (Δ' σ).1.trace * potFn σ by field_simp,
      ENNReal.ofReal_mul (Δ' σ).trace_val_nonneg, ← ENNReal.ofReal_coe_nnreal,
      PartialDensityOperator.coe_trace]
  have hsingle_drop (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
      expectedCost (thresholdOracleCalls f) (bbhtPass f) (Δ'.restrict g) +
        expectedPot ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) ≤
      expectedPot Δ' := by
    have hΔ'g : ∀ σ, (Δ'.restrict g) σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val :=
      fun σ hσ ↦ hΔ' σ (fun h0 ↦ by simp [h0] at hσ)
    rw [expectedCost_bbhtPass hn f (Δ'.restrict g) hΔ'g]
    have hM : 0 < 48 * √(d : ℝ) := by positivity
    have hcl_bd : ∀ a b : ℤ, 0 ≤ potNorm a b ∧ potNorm a b ≤ 1 := by
      intro _ b; classical dsimp [potNorm]; split_ifs
      · exact ⟨div_nonneg (dhPotential_nonneg _ _) hM.le,
          (div_le_one hM).mpr (by exact_mod_cast dhPotential_le d (smallerSet f _).card)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hpot_after :
        expectedPot ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) ≤
          ∑ y : Fin d, ((Δ'.restrict g).restrict (fun σ : Store DurrHoyerVar ↦
            σ DurrHoyerVar.best = y.val)).trace *
            ENNReal.ofReal (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
              dhPotential d (smallerSet f y).card +
              (if (smallerSet f y).card = 0 then 0
               else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                 (smallerSet f y).card) *
                 ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card)) := by
      rw [hpot_as_expect, ← expect_wp]
      have hreal : 𝔼[Δ'.restrict g ⊨ wp (bbhtPass f) (clAssert potNorm)] =
          ∑' σ, ((Δ'.restrict g) σ).1.trace *
            (if h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val then
              (fourTrialPassFail (smallerSet f h.choose).card d ((n + 1) / 2 + 1) *
                dhPotential d (smallerSet f h.choose).card +
                if (smallerSet f h.choose).card = 0 then 0
                else ((1 - fourTrialPassFail (smallerSet f h.choose).card d ((n + 1) / 2 + 1)) /
                  (smallerSet f h.choose).card) *
                  ∑ x ∈ smallerSet f h.choose, dhPotential d (smallerSet f x).card) /
                (48 * √(d : ℝ))
            else 0) := by
        rw [expect_eq_tsum]
        refine tsum_congr fun σ ↦ ?_
        by_cases hσ : (Δ'.restrict g) σ = 0
        · have h0 : ((Δ'.restrict g) σ).1 = 0 := congrArg Subtype.val hσ
          simp only [h0, inner_zero_right, HermitianMat.trace_zero, zero_mul]
        · have hex := hΔ'g σ hσ
          have ⟨y, hby⟩ := hex
          have hch : hex.choose = y := Fin.ext (Int.ofNat.inj (hex.choose_spec.symm.trans hby))
          rw [wp_bbhtPass_clAssert hn f potNorm hcl_bd y σ hby,
            HermitianMat.inner_smul_left, HermitianMat.one_inner, mul_comm]
          congr 1
          classical
          rw [dite_eq_left hex, hch]
          have hpn (z : Fin d) : potNorm 0 z.val =
              dhPotential d (smallerSet f z).card / (48 * √(d : ℝ)) := by
            have hz : ∃ w : Fin d, (z.val : ℤ) = w.val := ⟨z, rfl⟩
            have hzc : hz.choose = z := Fin.ext (Int.ofNat.inj hz.choose_spec.symm)
            dsimp [potNorm]; rw [dite_eq_left hz, hzc]
          have hpn1 (z : Fin d) : potNorm 1 z.val =
              dhPotential d (smallerSet f z).card / (48 * √(d : ℝ)) := hpn z
          rw [hpn y]
          simp_rw [hpn1]
          split_ifs
          · ring
          · rw [← Finset.sum_div]; ring
      rw [hreal]
      let φ : Store DurrHoyerVar → ℝ := fun σ ↦ ((Δ'.restrict g) σ).1.trace *
        (if h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val then
          (fourTrialPassFail (smallerSet f h.choose).card d ((n + 1) / 2 + 1) *
            dhPotential d (smallerSet f h.choose).card +
            if (smallerSet f h.choose).card = 0 then 0
            else ((1 - fourTrialPassFail (smallerSet f h.choose).card d ((n + 1) / 2 + 1)) /
              (smallerSet f h.choose).card) *
              ∑ x ∈ smallerSet f h.choose, dhPotential d (smallerSet f x).card) /
            (48 * √(d : ℝ))
        else 0)
      have hφ_nonneg : ∀ σ, 0 ≤ φ σ := fun σ ↦ by
        dsimp only [φ]
        by_cases h : ∃ y : Fin d, σ DurrHoyerVar.best = y.val
        · rw [dite_eq_left h]
          refine mul_nonneg ((Δ'.restrict g) σ).trace_val_nonneg (div_nonneg ?_ hM.le)
          refine add_nonneg (mul_nonneg (fourTrialPassFail_nonneg _ _ _) (dhPotential_nonneg _ _))
            ?_
          by_cases h0 : (smallerSet f h.choose).card = 0
          · rw [ite_eq_left h0]
          · rw [ite_eq_right h0]
            have hfail1 : fourTrialPassFail (smallerSet f h.choose).card d ((n + 1) / 2 +
              1) ≤ 1 := by
              have := fourTrialPassFail_le hn
                (Nat.pos_of_ne_zero h0) (smallerSet_card_lt f h.choose).le
              linarith
            exact mul_nonneg (div_nonneg (by linarith) (by positivity))
              (Finset.sum_nonneg fun _ _ ↦ dhPotential_nonneg _ _)
        · rw [dite_eq_right h, mul_zero]
      have hsumm : Summable φ := by
        refine Summable.of_nonneg_of_le hφ_nonneg (fun σ ↦ ?_) (Δ'.restrict g).summable_trace_val
        dsimp only [φ]
        by_cases hex : ∃ y : Fin d, σ DurrHoyerVar.best = y.val
        · rw [dite_eq_left hex]
          set y := hex.choose
          have hdiv1 : (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
              dhPotential d (smallerSet f y).card +
              if (smallerSet f y).card = 0 then 0
              else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                (smallerSet f y).card) *
                ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card) /
              (48 * √(d : ℝ)) ≤ 1 := by
            rw [div_le_one hM]
            split_ifs with h0
            · simp [h0, dhPotential]
            · have hnot : ¬ isMin f y := mt (smallerSet_eq_empty_iff f y).mpr
                (fun hem ↦ h0 (by rw [hem]; rfl))
              have hst := dhPotential_step_le hn f hnot
              have hpl : dhPotential d (smallerSet f y).card ≤ 48 * √(d : ℝ) := by
                simpa [Nat.cast_pow, Nat.cast_ofNat] using dhPotential_le d (smallerSet f y).card
              have hcost := fourTrialPassCost_nonneg (smallerSet f y).card d ((n + 1) / 2 + 1)
              have hst' : fourTrialPassCost (smallerSet f y).card d ((n + 1) / 2 + 1) +
                  fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
                    dhPotential d (smallerSet f y).card +
                  ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                    ((smallerSet f y).card : ℝ)) *
                    ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card ≤
                  dhPotential d (smallerSet f y).card := hst
              linarith
          have htr := ((Δ'.restrict g) σ).trace_val_nonneg
          calc ((Δ'.restrict g) σ).1.trace * _
              ≤ ((Δ'.restrict g) σ).1.trace * 1 := mul_le_mul_of_nonneg_left hdiv1 htr
            _ = ((Δ'.restrict g) σ).1.trace := mul_one _
        · rw [dite_eq_right hex, mul_zero]
          exact ((Δ'.restrict g) σ).trace_val_nonneg
      rw [ENNReal.ofReal_tsum_of_nonneg hφ_nonneg hsumm, ← ENNReal.tsum_mul_left]
      refine le_of_eq ?_
      calc ∑' σ, _ = ∑' σ, ∑ y : Fin d,
              (((Δ'.restrict g).restrict (fun τ : Store DurrHoyerVar ↦
                τ DurrHoyerVar.best = y.val)) σ).trace *
                ENNReal.ofReal (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
                  dhPotential d (smallerSet f y).card +
                  if (smallerSet f y).card = 0 then 0
                  else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                    (smallerSet f y).card) *
                    ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card) :=
            tsum_congr (fun (σ : Store DurrHoyerVar) ↦ by
              dsimp only [φ]
              by_cases hσ : (Δ'.restrict g) σ = 0
              · have hz : ((Δ'.restrict g) σ).trace = 0 := by
                  rw [hσ]; exact PartialDensityOperator.trace_zero
                have hz' : ((Δ'.restrict g) σ).1.trace = 0 := by
                  rw [congrArg Subtype.val hσ]; exact HermitianMat.trace_zero
                rw [hz', zero_mul, ENNReal.ofReal_zero, mul_zero]
                refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
                have hz'' : ((Δ'.restrict g).restrict (fun τ : Store DurrHoyerVar ↦
                    τ DurrHoyerVar.best = (y.val : ℤ)) σ).trace = 0 := by
                  simp only [CQState.restrict_coe]
                  by_cases hby : σ DurrHoyerVar.best = y.val
                  · rw [ite_eq_left hby]; exact hz
                  · rw [ite_eq_right hby]; exact PartialDensityOperator.trace_zero
                rw [hz'']; simp
              · have hex := hΔ'g σ hσ
                let y := hex.choose
                have hby : σ DurrHoyerVar.best = y.val := hex.choose_spec
                rw [Finset.sum_eq_single y]
                · set A : ℝ := fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
                    dhPotential d (smallerSet f y).card +
                    if (smallerSet f y).card = 0 then 0
                    else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                      (smallerSet f y).card) *
                      ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card
                  rw [dite_eq_left hex, ← ENNReal.ofReal_mul hM.le,
                    show 48 * √(d : ℝ) * (((Δ'.restrict g) σ).1.trace * (A / (48 * √(d : ℝ)))) =
                      ((Δ'.restrict g) σ).1.trace * A by field_simp [hM.ne'],
                    ENNReal.ofReal_mul ((Δ'.restrict g) σ).trace_val_nonneg,
                    ← PartialDensityOperator.coe_trace, ENNReal.ofReal_coe_nnreal]
                  simp only [CQState.restrict_coe, hby, ↓reduceIte, A]
                · intro z _ hzy
                  have hne : σ DurrHoyerVar.best ≠ z.val := by
                    rw [hby]; exact fun heq ↦ hzy (fin_val_int_injective d heq.symm)
                  simp [hne]
                · intro hy; exact (hy (Finset.mem_univ y)).elim)
        _ = ∑ y : Fin d,
              ((Δ'.restrict g).restrict (fun τ : Store DurrHoyerVar ↦
                τ DurrHoyerVar.best = (y.val : ℤ))).trace *
                ENNReal.ofReal (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
                  dhPotential d (smallerSet f y).card +
                  if (smallerSet f y).card = 0 then 0
                  else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                    (smallerSet f y).card) *
                    ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card) := by
            rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [ENNReal.tsum_mul_right, CQState.trace_eq_tsum,
              ENNReal.coe_tsum ((Δ'.restrict g).restrict _).summable_trace]
    refine (add_le_add le_rfl hpot_after).trans ?_
    rw [← Finset.sum_add_distrib]
    have hzero_res (y : Fin d) (hnot : isMin f y) :
        (Δ'.restrict g).restrict (fun σ : Store DurrHoyerVar ↦ σ DurrHoyerVar.best = y.val) = 0 :=
          by
      refine Subtype.ext <| funext fun σ ↦ ?_
      by_cases hby : σ DurrHoyerVar.best = y.val
      · have hng : ¬ g σ := by
          rintro ⟨z, hbz, hz⟩
          exact hz (Fin.ext (Int.ofNat.inj (hbz.symm.trans hby)) ▸ hnot)
        simp [hby, hng]
      · simp [hby]
    calc ∑ y : Fin d,
            (((Δ'.restrict g).restrict (fun σ : Store DurrHoyerVar ↦
              σ DurrHoyerVar.best = y.val)).trace *
                ENNReal.ofReal (fourTrialPassCost (smallerSet f y).card d ((n + 1) / 2 + 1)) +
              ((Δ'.restrict g).restrict (fun σ : Store DurrHoyerVar ↦
                σ DurrHoyerVar.best = y.val)).trace *
                ENNReal.ofReal (fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) *
                  dhPotential d (smallerSet f y).card +
                  if (smallerSet f y).card = 0 then 0
                  else ((1 - fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1)) /
                    (smallerSet f y).card) *
                    ∑ x ∈ smallerSet f y, dhPotential d (smallerSet f x).card))
        ≤ ∑ y : Fin d,
            ((Δ'.restrict g).restrict (fun σ : Store DurrHoyerVar ↦
              σ DurrHoyerVar.best = y.val)).trace *
              ENNReal.ofReal (dhPotential d (smallerSet f y).card) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hnot : isMin f y
          · simp [hzero_res y hnot]
          · rw [← mul_add]
            gcongr
            have h0 : (smallerSet f y).card ≠ 0 := fun h ↦
              hnot ((smallerSet_eq_empty_iff f y).mp (Finset.card_eq_zero.mp h))
            rw [ite_eq_right h0]
            have hstep := dhPotential_step_le hn f hnot
            rw [← ENNReal.ofReal_add (fourTrialPassCost_nonneg _ _ _) (by
              have hfail1 : fourTrialPassFail (smallerSet f y).card d ((n + 1) / 2 + 1) ≤ 1 := by
                have := fourTrialPassFail_le hn (Nat.pos_of_ne_zero h0) (smallerSet_card_lt f y).le
                linarith
              exact add_nonneg (mul_nonneg (fourTrialPassFail_nonneg _ _ _) (dhPotential_nonneg _
                _))
                (mul_nonneg (div_nonneg (by linarith) (by positivity))
                  (Finset.sum_nonneg fun _ _ ↦ dhPotential_nonneg _ _)))]
            exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ expectedPot Δ' := by
          have hsum_eq : ∑ y : Fin d,
              ((Δ'.restrict g).restrict (fun σ : Store DurrHoyerVar ↦
                σ DurrHoyerVar.best = y.val)).trace *
                ENNReal.ofReal (dhPotential d (smallerSet f y).card) =
              expectedPot (Δ'.restrict g) := by
            simp_rw [CQState.trace_eq_tsum,
              ENNReal.coe_tsum ((Δ'.restrict g).restrict _).summable_trace,
              ← ENNReal.tsum_mul_right]
            rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
            refine tsum_congr fun σ ↦ ?_
            by_cases hσ : (Δ'.restrict g) σ = 0
            · have hz : ((Δ'.restrict g) σ).trace = 0 := by
                rw [hσ]; exact PartialDensityOperator.trace_zero
              rw [hz]
              simp only [ENNReal.coe_zero, zero_mul]
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              have hz'' : ((Δ'.restrict g).restrict (fun τ : Store DurrHoyerVar ↦
                  τ DurrHoyerVar.best = (y.val : ℤ)) σ).trace = 0 := by
                simp only [CQState.restrict_coe]
                by_cases hby : σ DurrHoyerVar.best = y.val
                · rw [ite_eq_left hby]; exact hz
                · rw [ite_eq_right hby]; exact PartialDensityOperator.trace_zero
              rw [hz'']; simp
            · have hgσ : g σ := by by_contra hn; simp [hn] at hσ
              obtain ⟨y, hby⟩ := hΔ'g σ hσ
              rw [Finset.sum_eq_single y]
              · simp [hgσ, hby, hpot_fin y σ hby]
              · intro z _ hzy
                have hne : σ DurrHoyerVar.best ≠ z.val := by
                  rw [hby]; exact fun heq ↦ hzy (fin_val_int_injective d heq.symm)
                simp [hne]
              · intro hy; exact (hy (Finset.mem_univ y)).elim
          rw [hsum_eq]
          exact ENNReal.tsum_le_tsum fun σ ↦ by
            by_cases hgσ : g σ <;> simp [hgσ]
  have hloop_pot (k : ℕ) (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
      whileRecCost (expectedCost (thresholdOracleCalls f) (bbhtPass f))
        (interp (bbhtPass f)).toStateFun g k Δ' +
        expectedPot (activeIter g (bbhtPass f) k Δ') ≤ expectedPot Δ' := by
    induction k generalizing Δ' with
    | zero =>
        simp only [whileRecCost_zero, zero_add, activeIter_zero]
        exact ENNReal.tsum_le_tsum fun σ ↦ by by_cases h : g σ <;> simp [h]
    | succ k ih =>
        rw [whileRecCost_succ, activeIter_succ]
        have hΔ'g : ∀ σ, (Δ'.restrict g) σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val :=
          fun σ hσ ↦ hΔ' σ (fun h0 ↦ by simp [h0] at hσ)
        have hΔ1 : ∀ σ, ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) σ ≠ 0 →
            ∃ y : Fin d, σ DurrHoyerVar.best = y.val :=
          support_of_wp_eq_top (bbhtPass f) _ (Δ'.restrict g)
            fun σ hσ ↦ wp_bbhtPass_best_valid hn f σ (hΔ'g σ hσ)
        calc expectedCost (thresholdOracleCalls f) (bbhtPass f) (Δ'.restrict g) +
              whileRecCost _ _ g k ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) +
              expectedPot (activeIter g (bbhtPass f) k ((interp (bbhtPass f)).toStateFun
                (Δ'.restrict g)))
            = expectedCost (thresholdOracleCalls f) (bbhtPass f) (Δ'.restrict g) +
                (whileRecCost _ _ g k ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) +
                  expectedPot (activeIter g (bbhtPass f) k ((interp (bbhtPass f)).toStateFun
                    (Δ'.restrict g)))) := by
              ring
          _ ≤ expectedCost (thresholdOracleCalls f) (bbhtPass f) (Δ'.restrict g) +
                expectedPot ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) :=
              add_le_add le_rfl (ih _ hΔ1)
          _ ≤ expectedPot Δ' := hsingle_drop Δ' hΔ'
  set Δ0 := (interp (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)).toStateFun Δ
  have hΔ0_best : ∀ σ, Δ0 σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val := by
    refine support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ ∃ y : Fin d, τ DurrHoyerVar.best = y.val) Δ fun σ _ ↦ ?_
    apply Subtype.ext
    rw [wp_qSeq, wp_assign, wp_uniformSample_of_scalar DurrHoyerVar.best _
      (fun τ ↦ if ∃ y : Fin d, τ DurrHoyerVar.best = y.val then 1 else 0) σ
      (fun o ↦ by
        simp only [CQAssertion.subst_apply]
        by_cases h : ∃ y : Fin d, ((σ.subst DurrHoyerVar.best (o.val : ℤ)).subst DurrHoyerVar.q 0)
            DurrHoyerVar.best = y.val <;> simp)]
    simp [show (d : ℝ) ≠ 0 by positivity]
  have hinit_cost : expectedCost (thresholdOracleCalls f)
      (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0) Δ = 0 := by
    simp [uniformSample, expectedCost_qSeq, expectedCost_qSet, expectedCost_qAssign,
      expectedCost_qMeasure, thresholdOracleCalls_hadamard_eq_zero hn f]
  have hΔ0_tr : Δ0.trace = Δ.trace :=
    ((uniformSample_lossless DurrHoyerVar.best).seq (Lossless.assign _ _)).trace_eq Δ
  have hideal_cost : expectedCost (thresholdOracleCalls f) (idealDurrHoyer f) Δ =
      expectedCost (thresholdOracleCalls f) (idealDurrHoyerLoop f) Δ0 := by
    rw [idealDurrHoyer, uniformSample, expectedCost_qSeq, expectedCost_qSeq,
      expectedCost_qSeq, expectedCost_qSeq]
    simp only [expectedCost_qSet, expectedCost_qAssign, expectedCost_qMeasure,
      expectedCost_assign, thresholdOracleCalls_hadamard_eq_zero hn f,
      thresholdOracleCalls_assignmentCost, thresholdOracleCalls_resetCost,
      thresholdOracleCalls_measurementCost, Nat.cast_zero, mul_zero, zero_add]
    simp only [Δ0, uniformSample, interp_qSeq, QMonad.Q.toStateFun_bind,
      interp_qSet, interp_qAssign, interp_qMeasure, interp_assign,
      QMonad.Q.toStateFun_qSet, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement,
      QMonad.Q.toStateFun_assign]
  rw [hideal_cost]
  rw [idealDurrHoyerLoop, expectedCost_qWhile]
  refine iSup_le fun k ↦ ?_
  calc whileRecCost _ _ g k Δ0
      ≤ whileRecCost _ _ g k Δ0 + expectedPot (activeIter g (bbhtPass f) k Δ0) := le_self_add
    _ ≤ expectedPot Δ0 := hloop_pot k Δ0 hΔ0_best
    _ ≤ Δ0.trace * ENNReal.ofReal (48 * √(d : ℝ)) := by
        dsimp only [expectedPot]
        rw [CQState.trace_eq_tsum, ENNReal.coe_tsum Δ0.summable_trace,
          ← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum fun σ ↦ by gcongr; exact hpot_le σ
    _ = Δ.trace * ENNReal.ofReal (48 * √(d : ℝ)) := by rw [hΔ0_tr]

/-! ### Headline theorems for the actual budgeted `durrHoyer` algorithm -/

/-- The explicit deterministic query bound is at most `113 √(2 ^ n)` for all `n ≥ 1`. -/
theorem durrHoyerCostBound_le (hn : 1 ≤ n) :
    (durrHoyerCostBound n : ℝ) ≤ 113 * √(d : ℝ) := by
  have hd_ge2 : (2 : ℝ) ≤ d := by
    exact_mod_cast
      (show 2 ≤ 2 ^ n from le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn))
  have hsqrt_ge1 : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hQ_le : (Q_max n : ℝ) ≤ 97 * √(d : ℝ) := by
    have hc : (Q_max n : ℝ) < 96 * √((2 ^ n : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 96 * √((2 ^ n : ℕ) : ℝ))
    have hcast : ((2 ^ n : ℕ) : ℝ) = (d : ℝ) := by push_cast; rfl
    rw [hcast] at hc
    linarith
  have hS_sq : ((2 : ℝ) ^ ((n + 1) / 2)) ^ 2 ≤ 2 * (d : ℝ) := by
    rw [← pow_mul]
    have hexp : ((n + 1) / 2) * 2 ≤ n + 1 := by omega
    have hnat : 2 ^ (((n + 1) / 2) * 2) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hexp
    have hreal : (2 : ℝ) ^ (((n + 1) / 2) * 2) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hnat
    simpa [pow_succ'] using hreal
  have hS_le : (2 : ℝ) ^ ((n + 1) / 2) ≤ √2 * √(d : ℝ) := by
    have : √(((2 : ℝ) ^ ((n + 1) / 2)) ^ 2) ≤ √(2 * (d : ℝ)) := Real.sqrt_le_sqrt hS_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at this
    exact this
  have hover_le : (bbhtPassOvershoot n : ℝ) ≤ 16 * √(d : ℝ) := by
    unfold bbhtPassOvershoot
    have h1 : 1 ≤ 2 ^ ((n + 1) / 2 + 1) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    rw [pow_succ']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2,
      Real.sqrt_nonneg (d : ℝ)]
  change (Q_max n : ℝ) + (bbhtPassOvershoot n : ℝ) ≤ 113 * √(d : ℝ)
  linarith

private lemma durrHoyer_expectedIterations_ne_top (hn : 1 ≤ n) (f : Fin d → ℤ)
    (Δ : CQState (Store DurrHoyerVar) d)
    (hΔ : ∀ σ, Δ σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q ∧ ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
    expectedIterations (fun σ ↦ σ DurrHoyerVar.q < Q_max n) (bbhtPass f) Δ ≠ ⊤ := by
  let g : Store DurrHoyerVar → Prop := fun σ ↦ σ DurrHoyerVar.q < Q_max n
  let smallerCard (b : ℤ) : ℕ :=
    open Classical in
    if h : ∃ y : Fin d, b = y.val then (smallerSet f h.choose).card else 0
  have hsmallerCard_fin (y : Fin d) : smallerCard y.val = (smallerSet f y).card := by
    classical
    have hex : ∃ z : Fin d, (y.val : ℤ) = z.val := ⟨y, rfl⟩
    have hch : hex.choose = y := Fin.ext (Int.ofNat.inj hex.choose_spec.symm)
    dsimp only [smallerCard]
    rw [dite_eq_left hex, hch]
  let termPotNat (σ : Store DurrHoyerVar) : ℕ :=
    if σ DurrHoyerVar.q < Q_max n then
      ((Q_max n : ℤ) - σ DurrHoyerVar.q).toNat + smallerCard (σ DurrHoyerVar.best)
    else 0
  let expectedTermPot (Δ' : CQState (Store DurrHoyerVar) d) : ℝ≥0∞ :=
    ∑' σ, (Δ' σ).trace * (termPotNat σ : ℝ≥0∞)
  have htermPot_add (Δ₁ Δ₂ : CQState (Store DurrHoyerVar) d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
      expectedTermPot (Δ₁.add Δ₂ h) = expectedTermPot Δ₁ + expectedTermPot Δ₂ := by
    simp only [expectedTermPot, CQState.add_coe, PartialDensityOperator.trace_add, ENNReal.coe_add,
      add_mul, ENNReal.tsum_add]
  have htermPot_le_of_support (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q) :
      expectedTermPot Δ' ≤ Δ'.trace * ((Q_max n + d : ℕ) : ℝ≥0∞) := by
    dsimp only [expectedTermPot]
    rw [CQState.trace_eq_tsum, ENNReal.coe_tsum Δ'.summable_trace,
      ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    by_cases hσ : Δ' σ = 0
    · simp [hσ]
    · gcongr
      have hnn := hΔ' σ hσ
      have hsc : smallerCard (σ DurrHoyerVar.best) ≤ d := by
        classical unfold smallerCard; split_ifs
        · exact (smallerSet_card_lt f _).le
        · exact Nat.zero_le d
      exact_mod_cast (by unfold termPotNat; split_ifs <;> omega : termPotNat σ ≤ Q_max n + d)
  have hsingle_pair (q₀ : Fin (Q_max n)) (y : Fin d) (Δqy : CQState (Store DurrHoyerVar) d)
      (hΔqy : ∀ σ, Δqy σ ≠ 0 → σ DurrHoyerVar.q = q₀.val ∧ σ DurrHoyerVar.best = y.val) :
      expectedTermPot ((interp (bbhtPass f)).toStateFun Δqy) +
        ENNReal.ofReal (15 / 16) * Δqy.trace ≤
      expectedTermPot Δqy := by
    set M : ℕ := (Q_max n - q₀.val) + (smallerSet f y).card
    have hM_pos : 1 ≤ M := by have := q₀.isLt; omega
    have hpre_eq : expectedTermPot Δqy = Δqy.trace * (M : ℝ≥0∞) := by
      dsimp only [expectedTermPot]
      rw [CQState.trace_eq_tsum, ENNReal.coe_tsum Δqy.summable_trace,
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun σ ↦ ?_
      by_cases hσ : Δqy σ = 0
      · simp [hσ]
      · obtain ⟨hqe, hby⟩ := hΔqy σ hσ
        have hlt : σ DurrHoyerVar.q < Q_max n := by rw [hqe]; exact_mod_cast q₀.isLt
        congr 1
        exact_mod_cast (by simp [termPotNat, hqe, hby, hsmallerCard_fin, M] :
          termPotNat σ = M)
    set Δ' := (interp (bbhtPass f)).toStateFun Δqy
    have hwp_inv : ∀ σ, Δqy σ ≠ 0 →
        wp (bbhtPass f) (fun τ ↦ ⌜(q₀.val : ℤ) ≤ τ DurrHoyerVar.q ∧
          (τ DurrHoyerVar.improved = 0 → τ DurrHoyerVar.best = y.val) ∧
          (τ DurrHoyerVar.improved = 1 →
            ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ f x < f y)⌝) σ = ⊤ := by
      intro σ hσ
      obtain ⟨hqe, hby⟩ := hΔqy σ hσ
      have hq_top : wp (bbhtPass f) (fun τ ↦ ⌜(q₀.val : ℤ) ≤ τ DurrHoyerVar.q⌝) σ = ⊤ :=
        (ExactQCost_bbhtPass hn f).1 q₀.val σ (by omega)
      have hcl_top : wp (bbhtPass f) (fun τ ↦
        ⌜(τ DurrHoyerVar.improved = 0 → τ DurrHoyerVar.best = y.val) ∧
          (τ DurrHoyerVar.improved = 1 →
            ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ f x < f y)⌝) σ = ⊤ := by
        have heq : (fun τ' : Store DurrHoyerVar ↦
              ⌜(τ' DurrHoyerVar.improved = 0 → τ' DurrHoyerVar.best = y.val) ∧
                (τ' DurrHoyerVar.improved = 1 →
                  ∃ x : Fin d, τ' DurrHoyerVar.best = x.val ∧ f x < f y)⌝) =
            clAssert (n := n) (fun a b ↦
              if (a = 0 → b = y.val) ∧ (a = 1 → ∃ x : Fin d, b =
                x.val ∧ f x < f y) then 1 else 0) := by
          simpa using (clAssert_eq_ofProp (n := n) (fun a b ↦
            (a = 0 → b = y.val) ∧ (a = 1 → ∃ x : Fin d, b = x.val ∧ f x < f y))).symm
        rw [heq]
        apply Subtype.ext
        rw [wp_bbhtPass_clAssert hn f _ (fun _ _ ↦ by split_ifs <;> norm_num) y σ hby]
        have hsum : ∑ x ∈ smallerSet f y,
            (if ((1 : ℤ) = 0 → (x.val : ℤ) = y.val) ∧
                ((1 : ℤ) = 1 → ∃ z : Fin d, (x.val : ℤ) = z.val ∧ f z < f y)
              then (1 : ℝ) else 0) = (smallerSet f y).card := by
          rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left ⟨by omega, fun _ ↦ by
            simp only [smallerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact ⟨x, rfl, hx⟩⟩]
          simp
        rw [hsum]
        by_cases h0 : (smallerSet f y).card = 0
        · have hfail : fourTrialPassFail 0 d ((n + 1) / 2 + 1) = 1 := by
            simp [fourTrialPassFail, fourTrialStageFail, avgFail]
          simp [h0, hfail]
        · have hne : ((smallerSet f y).card : ℝ) ≠ 0 := by exact_mod_cast h0
          simp [h0, div_mul_cancel₀ _ hne]
      refine le_antisymm le_top ?_
      have hnot := wp_not_eq_bot_of_wp_eq_top (bbhtPass f) _ σ hq_top
      have hnot2 := wp_not_eq_bot_of_wp_eq_top (bbhtPass f) _ σ hcl_top
      refine obs_le_of_forall_inner_le _ _ fun ρ ↦ ?_
      let Δ1 : CQState (Store DurrHoyerVar) d :=
        ⟨fun σ' ↦ if σ' = σ then ρ else 0,
          ⟨ρ.trace, (hasSum_ite_eq σ ρ.trace).congr_fun fun σ' ↦ by
            by_cases h : σ' = σ <;> simp [h], ρ.trace_le_one⟩⟩
      have h1 := support_of_wp_eq_top (bbhtPass f) _ Δ1 fun σ' hσ' ↦ by
        by_cases h : σ' = σ
        · exact h ▸ hq_top
        · simp [Δ1, h] at hσ'
      have h2 := support_of_wp_eq_top (bbhtPass f) _ Δ1 fun σ' hσ' ↦ by
        by_cases h : σ' = σ
        · exact h ▸ hcl_top
        · simp [Δ1, h] at hσ'
      have he : 𝔼[Δ1 ⊨ wp (bbhtPass f) (fun τ ↦ ⌜(q₀.val : ℤ) ≤ τ DurrHoyerVar.q ∧
            (τ DurrHoyerVar.improved = 0 → τ DurrHoyerVar.best = y.val) ∧
            (τ DurrHoyerVar.improved = 1 →
              ∃ x : Fin d, τ DurrHoyerVar.best = x.val ∧ f x < f y)⌝)] = Δ1.trace := by
        rw [expect_wp, expect_ofProp]
        have hfull : ((interp (bbhtPass f)).toStateFun Δ1).restrict
            (fun τ ↦ (q₀.val : ℤ) ≤ τ DurrHoyerVar.q ∧
              (τ DurrHoyerVar.improved = 0 → τ DurrHoyerVar.best = (y.val : ℤ)) ∧
              (τ DurrHoyerVar.improved = 1 →
                ∃ x : Fin d, τ DurrHoyerVar.best = (x.val : ℤ) ∧ f x < f y)) =
            (interp (bbhtPass f)).toStateFun Δ1 :=
          Subtype.ext <| funext fun τ ↦ by
            by_cases h0 : ((interp (bbhtPass f)).toStateFun Δ1) τ = 0
            · simp [h0]
            · have hmem : (q₀.val : ℤ) ≤ τ DurrHoyerVar.q ∧
                  (τ DurrHoyerVar.improved = 0 → τ DurrHoyerVar.best = (y.val : ℤ)) ∧
                  (τ DurrHoyerVar.improved = 1 →
                    ∃ x : Fin d, τ DurrHoyerVar.best = (x.val : ℤ) ∧ f x < f y) :=
                ⟨h1 τ h0, (h2 τ h0).1, (h2 τ h0).2⟩
              simp only [CQState.restrict_coe, ite_eq_left hmem]
        rw [hfull, (bbhtPass_lossless f).trace_eq Δ1]
      have hge := he.ge
      rw [expect_eq_tsum, tsum_eq_single σ fun σ' hne ↦ by simp [Δ1, hne]] at hge
      have htr1 : (Δ1.trace : ℝ) = ρ.1.trace := by
        rw [CQState.coe_trace_eq_tsum, tsum_eq_single σ fun σ' hne ↦ by simp [Δ1, hne]]
        simp [Δ1]
      rw [htr1] at hge
      simpa [Δ1] using hge
    have hsup := support_of_wp_eq_top (bbhtPass f) _ Δqy hwp_inv
    let failEv : Store DurrHoyerVar → Prop := fun τ ↦
      τ DurrHoyerVar.q = q₀.val ∧ τ DurrHoyerVar.improved = 0 ∧
        ∃ x : Fin d, τ DurrHoyerVar.best = x.val
    have hfail_tr : (Δ'.restrict failEv).trace ≤ ENNReal.ofReal (1 / 16) * Δqy.trace := by
      have he : 𝔼[Δ' ⊨ fun τ ↦ ⌜failEv τ⌝] ≤ (1 / 16 : ℝ) * Δqy.trace := by
        rw [← expect_wp, expect_eq_tsum, CQState.coe_trace_eq_tsum, ← tsum_mul_left]
        refine (summable_expect _ _).tsum_le_tsum (fun σ ↦ ?_)
          (Δqy.summable_trace_val.mul_left _)
        by_cases hσ : Δqy σ = 0
        · simp [hσ]
        · have hle := wp_bbhtPass_stage1Fail_le hn f q₀.val σ (by rw [(hΔqy σ hσ).1])
          have hi := HermitianMat.inner_mono' (Δqy σ).2.1 hle
          have h1 : ⟪((CQAssertion.ofProb (1 / 16) : CQAssertion (Store DurrHoyerVar) (2 ^ n)) σ).1,
              (Δqy σ).1⟫_ℝ = (1 / 16 : ℝ) * (Δqy σ).1.trace := by
            rw [CQAssertion.ofProb_apply_of_bounds (1 / 16) (by norm_num) (by norm_num),
              HermitianMat.inner_smul_left, HermitianMat.one_inner]
          exact hi.trans_eq h1
      rw [expect_ofProp] at he
      have h1 : (((Δ'.restrict failEv).trace : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ((Δ'.restrict failEv).trace : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      have h2 : ((Δqy.trace : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Δqy.trace : ℝ) :=
        ENNReal.ofReal_coe_nnreal.symm
      rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      exact ENNReal.ofReal_le_ofReal he
    have himp_top : ∀ σ, Δqy σ ≠ 0 →
        wp (bbhtPass f) (fun τ ↦
          ⌜τ DurrHoyerVar.improved = 0 ∨ τ DurrHoyerVar.improved = 1⌝) σ = ⊤ := by
      intro σ hσ
      have heq : (fun τ : Store DurrHoyerVar ↦
            ⌜τ DurrHoyerVar.improved = 0 ∨ τ DurrHoyerVar.improved = 1⌝) =
          clAssert (n := n) (fun a _ ↦ if a = 0 ∨ a = 1 then 1 else 0) := by
        simpa using (clAssert_eq_ofProp (n := n) (fun a _ ↦ a = 0 ∨ a = 1)).symm
      rw [heq]
      apply Subtype.ext
      rw [wp_bbhtPass_clAssert hn f _ (fun _ _ ↦ by split_ifs <;> norm_num) y σ (hΔqy σ hσ).2]
      by_cases h0 : (smallerSet f y).card = 0
      · have hfail : fourTrialPassFail 0 d ((n + 1) / 2 + 1) = 1 := by
          simp [fourTrialPassFail, fourTrialStageFail, avgFail]
        simp [h0, hfail]
      · have hne : ((smallerSet f y).card : ℝ) ≠ 0 := by exact_mod_cast h0
        simp [h0, div_mul_cancel₀ _ hne]
    have himp_sup := support_of_wp_eq_top (bbhtPass f) _ Δqy himp_top
    have hfail_pot : expectedTermPot (Δ'.restrict failEv) ≤
        (Δ'.restrict failEv).trace * (M : ℝ≥0∞) := by
      dsimp only [expectedTermPot]
      rw [CQState.trace_eq_tsum, ENNReal.coe_tsum (Δ'.restrict _).summable_trace,
        ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun τ ↦ ?_
      by_cases hτ : (Δ'.restrict failEv) τ = 0
      · have hz : ((Δ'.restrict failEv) τ).trace = 0 := by
          rw [hτ]; exact PartialDensityOperator.trace_zero
        rw [hz]; simp
      · have hτ' : Δ' τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
        have hfτ : failEv τ := by by_contra hn; simp [hn] at hτ
        have hby := (hsup τ hτ').2.1 hfτ.2.1
        have hlt : τ DurrHoyerVar.q < Q_max n := by rw [hfτ.1]; exact_mod_cast q₀.isLt
        have : termPotNat τ = M := by
          simp [termPotNat, hfτ.1, hby, hsmallerCard_fin, M]
        rw [this]
    have hprog_pot : expectedTermPot (Δ'.restrict (¬ failEv ·)) ≤
        (Δ'.restrict (¬ failEv ·)).trace * ((M - 1 : ℕ) : ℝ≥0∞) := by
      dsimp only [expectedTermPot]
      rw [CQState.trace_eq_tsum, ENNReal.coe_tsum (Δ'.restrict _).summable_trace,
        ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun τ ↦ ?_
      by_cases hτ : (Δ'.restrict (¬ failEv ·)) τ = 0
      · have hz : ((Δ'.restrict (¬ failEv ·)) τ).trace = 0 := by
          rw [hτ]; exact PartialDensityOperator.trace_zero
        rw [hz]; simp
      · have hτ' : Δ' τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
        have hnf : ¬ failEv τ := by by_contra hp; simp [hp] at hτ
        obtain ⟨hqge, h0b, h1b⟩ := hsup τ hτ'
        have himp := himp_sup τ hτ'
        have hle_m : termPotNat τ ≤ M - 1 := by
          by_cases hlt : τ DurrHoyerVar.q < Q_max n
          · rcases himp with hi0 | hi1
            · have hby := h0b hi0
              have hq_gt : (q₀.val : ℤ) + 1 ≤ τ DurrHoyerVar.q := by
                by_contra hng
                have hqe : τ DurrHoyerVar.q = q₀.val := by omega
                exact hnf ⟨hqe, hi0, ⟨y, hby⟩⟩
              simp [termPotNat, hlt, hby, hsmallerCard_fin, M]; omega
            · obtain ⟨x, hbx, hfx⟩ := h1b hi1
              have hclt := smallerSet_card_lt_of_lt f hfx
              simp [termPotNat, hlt, hbx, hsmallerCard_fin, M]; omega
          · simp [termPotNat, hlt]
        gcongr
    have hsplit : expectedTermPot Δ' =
        expectedTermPot (Δ'.restrict failEv) + expectedTermPot (Δ'.restrict (¬ failEv ·)) := by
      simp only [expectedTermPot, ← ENNReal.tsum_add]
      exact tsum_congr fun τ ↦ by by_cases h : failEv τ <;> simp [h]
    have htr_part : (Δ'.restrict failEv).trace + (Δ'.restrict (¬ failEv ·)).trace = Δqy.trace :=
      (Δ'.trace_restrict_add_trace_restrict_not failEv).trans ((bbhtPass_lossless f).trace_eq Δqy)
    have h1_eq : ENNReal.ofReal (1 / 16) + ENNReal.ofReal (15 / 16) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hsplit, hpre_eq]
    calc expectedTermPot (Δ'.restrict failEv) + expectedTermPot (Δ'.restrict (¬ failEv ·)) +
            ENNReal.ofReal (15 / 16) * Δqy.trace
        ≤ (Δ'.restrict failEv).trace * (M : ℝ≥0∞) +
            (Δ'.restrict (¬ failEv ·)).trace * ((M - 1 : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (15 / 16) * Δqy.trace := by gcongr
      _ = ((Δ'.restrict failEv).trace + (Δ'.restrict (¬ failEv ·)).trace) * ((M - 1 : ℕ) : ℝ≥0∞) +
            (Δ'.restrict failEv).trace + ENNReal.ofReal (15 / 16) * Δqy.trace := by
          have hM1 : (M : ℝ≥0∞) = ((M - 1 : ℕ) : ℝ≥0∞) + 1 := by
            exact_mod_cast (by omega : M = (M - 1) + 1)
          rw [hM1, mul_add, mul_one]; ring
      _ ≤ Δqy.trace * ((M - 1 : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (1 / 16) * Δqy.trace + ENNReal.ofReal (15 / 16) * Δqy.trace := by
          have htr_part' : ((Δ'.restrict failEv).trace : ℝ≥0∞) +
              ((Δ'.restrict (¬ failEv ·)).trace : ℝ≥0∞) = (Δqy.trace : ℝ≥0∞) := by
            exact_mod_cast htr_part
          rw [htr_part']; gcongr
      _ = Δqy.trace * ((M - 1 : ℕ) : ℝ≥0∞) +
            (ENNReal.ofReal (1 / 16) + ENNReal.ofReal (15 / 16)) * Δqy.trace := by ring
      _ = Δqy.trace * (M : ℝ≥0∞) := by
          rw [h1_eq, one_mul]
          have hM1 : (M : ℝ≥0∞) = ((M - 1 : ℕ) : ℝ≥0∞) + 1 := by
            exact_mod_cast (by omega : M = (M - 1) + 1)
          rw [hM1, mul_add, mul_one]
  have hsingle_drop (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q ∧ ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
      expectedTermPot ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) +
        ENNReal.ofReal (15 / 16) * (Δ'.restrict g).trace ≤
      expectedTermPot Δ' := by
    have hsum_drop : ∀ (S : Finset (Fin (Q_max n) × Fin d)) (A : CQState (Store DurrHoyerVar) d),
        (∀ σ, A σ ≠ 0 → ∃ p ∈ S, σ DurrHoyerVar.q = p.1.val ∧ σ DurrHoyerVar.best = p.2.val) →
        expectedTermPot ((interp (bbhtPass f)).toStateFun A) +
          ENNReal.ofReal (15 / 16) * A.trace ≤
        expectedTermPot A := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro A hA
          have h0 : A = 0 := Subtype.ext <| funext fun σ ↦ by
            by_contra hne; obtain ⟨_, hp, _⟩ := hA σ hne; exact Finset.notMem_empty _ hp
          subst h0
          have hz : (interp (bbhtPass f)).toStateFun 0 = 0 := by
            have hle := (interp (bbhtPass f)).trace_toStateFun_le 0
            simp only [CQState.trace_zero, nonpos_iff_eq_zero] at hle
            exact Subtype.ext <| funext fun σ ↦ pdo_eq_zero_of_trace_eq_zero _
              (le_antisymm (((interp (bbhtPass f)).toStateFun 0).trace_apply_le_trace σ
                |>.trans_eq hle) zero_le)
          simp [hz, expectedTermPot]
      | insert p S hp ih =>
          intro A hA
          let cond : Store DurrHoyerVar → Prop :=
            fun σ ↦ σ DurrHoyerVar.q = p.1.val ∧ σ DurrHoyerVar.best = p.2.val
          set Ap := A.restrict cond
          set AS := A.restrict (¬ cond ·)
          have htr_le : Ap.trace + AS.trace ≤ 1 := by
            rw [CQState.trace_restrict_add_trace_restrict_not]; exact A.trace_le_one
          have hpart : A = Ap.add AS htr_le := Subtype.ext <| funext fun σ ↦ Subtype.ext
            (by by_cases hc : cond σ <;> simp [Ap, AS, hc])
          have h1 := hsingle_pair p.1 p.2 Ap fun σ hσ ↦ by by_contra hn; simp [Ap, cond, hn] at hσ
          have h2 := ih AS fun σ hσ ↦ by
            have hσA : A σ ≠ 0 := fun h0 ↦ by simp [AS, h0] at hσ
            have hnc : ¬ cond σ := fun hc ↦ by simp [AS, hc] at hσ
            obtain ⟨q, hq, hqm⟩ := hA σ hσA
            rcases Finset.mem_insert.mp hq with rfl | hqS
            · exact (hnc hqm).elim
            · exact ⟨q, hqS, hqm⟩
          rw [hpart, interp_add (bbhtPass f) Ap AS htr_le, htermPot_add, htermPot_add,
            CQState.trace_add, ENNReal.coe_add, mul_add]
          calc expectedTermPot ((interp (bbhtPass f)).toStateFun Ap) +
                expectedTermPot ((interp (bbhtPass f)).toStateFun AS) +
                (ENNReal.ofReal (15 / 16) * Ap.trace + ENNReal.ofReal (15 / 16) * AS.trace)
              = (expectedTermPot ((interp (bbhtPass f)).toStateFun Ap) +
                  ENNReal.ofReal (15 / 16) * Ap.trace) +
                (expectedTermPot ((interp (bbhtPass f)).toStateFun AS) +
                  ENNReal.ofReal (15 / 16) * AS.trace) := by ring
            _ ≤ expectedTermPot Ap + expectedTermPot AS := add_le_add h1 h2
    refine (hsum_drop Finset.univ (Δ'.restrict g) fun σ hσ ↦ ?_).trans
      (ENNReal.tsum_le_tsum fun σ ↦ by by_cases h : g σ <;> simp [h])
    have hσ' : Δ' σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
    have hlt : σ DurrHoyerVar.q < Q_max n := by by_contra hn; simp [g, hn] at hσ
    obtain ⟨hnn, y, hby⟩ := hΔ' σ hσ'
    exact ⟨(⟨(σ DurrHoyerVar.q).toNat, by omega⟩, y), Finset.mem_univ _,
      ⟨(Int.toNat_of_nonneg hnn).symm, hby⟩⟩
  have hind (k : ℕ) (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → 0 ≤ σ DurrHoyerVar.q ∧ ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
      ENNReal.ofReal (15 / 16) * ∑ i ∈ Finset.range k,
        ((activeIter g (bbhtPass f) i Δ').trace : ℝ≥0∞) +
        expectedTermPot (activeIter g (bbhtPass f) k Δ') ≤ expectedTermPot Δ' := by
    induction k generalizing Δ' with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, activeIter_zero]
        exact ENNReal.tsum_le_tsum fun σ ↦ by by_cases h : g σ <;> simp [h]
    | succ k ih =>
        rw [Finset.sum_range_succ', mul_add, activeIter_zero]
        have hΔ'g : ∀ σ, (Δ'.restrict g) σ ≠ 0 →
            0 ≤ σ DurrHoyerVar.q ∧ ∃ y : Fin d, σ DurrHoyerVar.best = y.val :=
          fun σ hσ ↦ hΔ' σ (fun h0 ↦ by simp [h0] at hσ)
        have hnext : ∀ σ, ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) σ ≠ 0 →
            0 ≤ σ DurrHoyerVar.q ∧ ∃ y : Fin d, σ DurrHoyerVar.best = y.val := fun σ hσ ↦
          ⟨support_of_wp_eq_top (bbhtPass f) (fun τ ↦ 0 ≤ τ DurrHoyerVar.q) (Δ'.restrict g)
              (fun τ hτ ↦ (ExactQCost_bbhtPass hn f).1 0 τ (hΔ'g τ hτ).1) σ hσ,
           support_of_wp_eq_top (bbhtPass f) (fun τ ↦ ∃ y : Fin d, τ DurrHoyerVar.best = y.val)
              (Δ'.restrict g) (fun τ hτ ↦ wp_bbhtPass_best_valid hn f τ (hΔ'g τ hτ).2) σ hσ⟩
        have hih := ih ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) hnext
        calc ENNReal.ofReal (15 / 16) * ∑ i ∈ Finset.range k,
                ((activeIter g (bbhtPass f) (i + 1) Δ').trace : ℝ≥0∞) +
              ENNReal.ofReal (15 / 16) * (Δ'.restrict g).trace +
              expectedTermPot (activeIter g (bbhtPass f) (k + 1) Δ')
            = (ENNReal.ofReal (15 / 16) * ∑ i ∈ Finset.range k,
                ((activeIter g (bbhtPass f) i ((interp (bbhtPass f)).toStateFun (Δ'.restrict
                  g))).trace : ℝ≥0∞) +
                expectedTermPot (activeIter g (bbhtPass f) k
                  ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)))) +
                ENNReal.ofReal (15 / 16) * (Δ'.restrict g).trace := by
              simp only [activeIter_succ]; ring
          _ ≤ expectedTermPot ((interp (bbhtPass f)).toStateFun (Δ'.restrict g)) +
                ENNReal.ofReal (15 / 16) * (Δ'.restrict g).trace := by gcongr
          _ ≤ expectedTermPot Δ' := hsingle_drop Δ' hΔ'
  have hle_fin : ENNReal.ofReal (15 / 16) * expectedIterations g (bbhtPass f) Δ ≤
      Δ.trace * ((Q_max n + d : ℕ) : ℝ≥0∞) := by
    rw [expectedIterations, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
    exact iSup_le fun k ↦ (le_self_add.trans (hind k Δ hΔ)).trans
      (htermPot_le_of_support Δ fun σ hσ ↦ (hΔ σ hσ).1)
  intro htop
  rw [htop, ENNReal.mul_top (by positivity)] at hle_fin
  have hfin : (Δ.trace : ℝ≥0∞) * ((Q_max n + d : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  exact hfin (top_unique hle_fin)

/-- **Headline Theorem 1**: The actual budgeted `durrHoyer` algorithm terminates with probability
`1` for every `n ≥ 1` and every `f : Fin (2 ^ n) → ℤ`. -/
theorem durrHoyer_lossless (hn : 1 ≤ n) (f : Fin d → ℤ) : (durrHoyer f).Lossless := by
  refine .of_trace_eq fun Δ ↦ ?_
  set Δ0 := (interp (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)).toStateFun Δ
  have hΔ0_init : ∀ σ, Δ0 σ ≠ 0 →
      0 ≤ σ DurrHoyerVar.q ∧ ∃ y : Fin d, σ DurrHoyerVar.best = y.val := fun σ hσ ↦
    ⟨support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ 0 ≤ τ DurrHoyerVar.q) Δ (fun τ _ ↦ by
        rw [wp_qSeq, wp_assign]
        have hsub : CQAssertion.subst DurrHoyerVar.q 0
            (fun σ' : Store DurrHoyerVar ↦ (⌜0 ≤ σ' DurrHoyerVar.q⌝ : Observable (Fin d))) = ⊤ := by
          funext σ'; simp [CQAssertion.subst_apply, Store.subst]
        rw [hsub]
        apply Subtype.ext
        rw [wp_uniformSample_of_scalar DurrHoyerVar.best _ (fun _ ↦ 1) τ (fun _ ↦ by simp)]
        simp [show (d : ℝ) ≠ 0 by positivity]) σ hσ,
     support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ ∃ y : Fin d, τ DurrHoyerVar.best = y.val) Δ (fun τ _ ↦ by
        apply Subtype.ext
        rw [wp_qSeq, wp_assign, wp_uniformSample_of_scalar DurrHoyerVar.best _
          (fun σ' ↦ if ∃ y : Fin d, σ' DurrHoyerVar.best = y.val then 1 else 0) τ
          (fun o ↦ by
            simp only [CQAssertion.subst_apply]
            by_cases h : ∃ y : Fin d, ((τ.subst DurrHoyerVar.best (o.val : ℤ)).subst
                DurrHoyerVar.q 0) DurrHoyerVar.best = y.val <;> simp)]
        simp [show (d : ℝ) ≠ 0 by positivity]) σ hσ⟩
  have hinit_tr : Δ0.trace = Δ.trace :=
    ((uniformSample_lossless DurrHoyerVar.best).seq (Lossless.assign _ _)).trace_eq Δ
  have hdurr_eq : (interp (durrHoyer f)).toStateFun Δ =
      (interp (durrHoyerLoop f)).toStateFun Δ0 := by
    simp only [durrHoyer, Δ0, interp_qSeq, QMonad.Q.toStateFun_bind]
  rw [hdurr_eq]
  exact (trace_qWhile_of_expectedIterations_ne_top (bbhtPass_lossless f)
    (durrHoyer_expectedIterations_ne_top hn f Δ0 hΔ0_init)).trans hinit_tr

/-- **Headline Theorem 2**: The actual budgeted `durrHoyer` algorithm obeys the deterministic
threshold-oracle `CostBound` `Q_max n + 4 (2 ^ ((n + 1) / 2 + 1) - 1) ≤ 113 √(2 ^ n)`. -/
theorem durrHoyer_oracleCalls_le (hn : 1 ≤ n) (f : Fin d → ℤ) :
    CostBound (thresholdOracleCalls f) (durrHoyer f) (durrHoyerCostBound n) := by
  intro Δ
  set g : Store DurrHoyerVar → Prop := fun σ ↦ σ DurrHoyerVar.q < Q_max n
  set Δ0 := (interp (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)).toStateFun Δ
  have hΔ0_best : ∀ σ, Δ0 σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val := by
    refine support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ ∃ y : Fin d, τ DurrHoyerVar.best = y.val) Δ fun σ _ ↦ ?_
    apply Subtype.ext
    rw [wp_qSeq, wp_assign, wp_uniformSample_of_scalar DurrHoyerVar.best _
      (fun τ ↦ if ∃ y : Fin d, τ DurrHoyerVar.best = y.val then 1 else 0) σ
      (fun o ↦ by
        simp only [CQAssertion.subst_apply]
        by_cases h : ∃ y : Fin d, ((σ.subst DurrHoyerVar.best (o.val : ℤ)).subst
            DurrHoyerVar.q 0) DurrHoyerVar.best = y.val <;> simp)]
    simp [show (d : ℝ) ≠ 0 by positivity]
  have hΔ0_q : ∀ σ, Δ0 σ ≠ 0 → σ DurrHoyerVar.q = 0 :=
    support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ τ DurrHoyerVar.q = 0) Δ fun σ _ ↦ by
        rw [wp_qSeq, wp_assign]
        have hsub : CQAssertion.subst DurrHoyerVar.q 0
            (fun τ : Store DurrHoyerVar ↦ (⌜τ DurrHoyerVar.q = 0⌝ : Observable (Fin d))) = ⊤ := by
          funext τ; simp [CQAssertion.subst_apply, Store.subst]
        rw [hsub]
        apply Subtype.ext
        rw [wp_uniformSample_of_scalar DurrHoyerVar.best _ (fun _ ↦ 1) σ (fun _ ↦ by simp)]
        simp [show (d : ℝ) ≠ 0 by positivity]
  have hinit_cost : expectedCost (thresholdOracleCalls f)
      (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0) Δ = 0 := by
    simp [uniformSample, expectedCost_qSeq, expectedCost_qSet, expectedCost_qAssign,
      expectedCost_qMeasure, thresholdOracleCalls_hadamard_eq_zero hn f]
  have hΔ0_tr : Δ0.trace = Δ.trace :=
    ((uniformSample_lossless DurrHoyerVar.best).seq (Lossless.assign _ _)).trace_eq Δ
  have hΔ0_expQ : expectedQ Δ0 = 0 := by
    rw [expectedQ]
    refine (tsum_congr fun σ ↦ ?_).trans tsum_zero
    by_cases hσ : Δ0 σ = 0
    · simp [hσ]
    · simp [hΔ0_q σ hσ]
  have hrec_q_le : ∀ (k : ℕ) (A : CQState (Store DurrHoyerVar) d),
      (∀ σ, A σ ≠ 0 → σ DurrHoyerVar.q ≤ (Q_max n + bbhtPassOvershoot n : ℕ)) →
      ∀ σ, ((QMonad.Q.whileRec (interp (bbhtPass f)) g k).toStateFun A) σ ≠ 0 →
        σ DurrHoyerVar.q ≤ (Q_max n + bbhtPassOvershoot n : ℕ) := by
    intro k
    induction k with
    | zero => intro A _ σ hσ; simp [QMonad.Q.whileRec_zero] at hσ
    | succ k ih =>
        intro A hA
        have hstep_le : ∀ σ, ((interp (bbhtPass f)).toStateFun (A.restrict g)) σ ≠ 0 →
            σ DurrHoyerVar.q ≤ (Q_max n + bbhtPassOvershoot n : ℕ) :=
          support_of_wp_eq_top (bbhtPass f) _ (A.restrict g) fun σ hσ ↦ by
            have hlt : σ DurrHoyerVar.q < (Q_max n : ℤ) := by by_contra hn; simp [g, hn] at hσ
            have h := BoundedQInc_bbhtPass f (Q_max n) σ hlt.le
            simpa [Nat.cast_add] using h
        intro σ hσ
        simp only [QMonad.Q.whileRec_succ, QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_bind,
          CQState.add_coe] at hσ
        have hcases : ((QMonad.Q.whileRec (interp (bbhtPass f)) g k).toStateFun
            ((interp (bbhtPass f)).toStateFun (A.restrict g))) σ ≠ 0 ∨
            (A.restrict (¬ g ·)) σ ≠ 0 := by
          by_contra hboth; push Not at hboth
          apply hσ; apply Subtype.ext
          change (((QMonad.Q.whileRec (interp (bbhtPass f)) g k).toStateFun
              ((interp (bbhtPass f)).toStateFun (A.restrict g))) σ).1 +
              ((A.restrict (¬ g ·)) σ).1 = 0
          rw [congrArg Subtype.val hboth.1, congrArg Subtype.val hboth.2]; simp
        rcases hcases with h1 | h2
        · exact ih _ hstep_le σ h1
        · exact hA σ (fun h0 ↦ by simp [h0] at h2)
  have hact_le : ∀ (k : ℕ) (σ : Store DurrHoyerVar),
      (activeIter g (bbhtPass f) k Δ0) σ ≠ 0 → σ DurrHoyerVar.q ≤ (Q_max n : ℕ) := by
    intro k σ hσ
    cases k with
    | zero =>
        have hlt : σ DurrHoyerVar.q < (Q_max n : ℤ) := by
          by_contra hn; simp [activeIter_zero, g, hn] at hσ
        omega
    | succ k =>
        rw [activeIter_succ'] at hσ
        have hlt : σ DurrHoyerVar.q < (Q_max n : ℤ) := by by_contra hn; simp [g, hn] at hσ
        omega
  have hiter_ne_top := durrHoyer_expectedIterations_ne_top hn f Δ0
    (fun σ hσ ↦ ⟨by rw [hΔ0_q σ hσ], hΔ0_best σ hσ⟩)
  have htend_zero : Filter.Tendsto (fun k ↦ ((activeIter g (bbhtPass f) k Δ0).trace : ℝ≥0∞))
      Filter.atTop (nhds 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hiter_ne_top
  have hbound_k (k : ℕ) :
      whileRecCost (expectedCost (thresholdOracleCalls f) (bbhtPass f))
        (interp (bbhtPass f)).toStateFun g k Δ0 ≤
      Δ.trace * (durrHoyerCostBound n : ℝ≥0∞) +
        (activeIter g (bbhtPass f) k Δ0).trace * (Q_max n : ℝ≥0∞) := by
    have heq := exactQ_whileRec_eq f g (bbhtPass f) (ExactQCost_bbhtPass hn f) k Δ0
      (fun σ hσ ↦ by rw [hΔ0_q σ hσ])
    rw [hΔ0_expQ, zero_add] at heq
    rw [← heq]
    refine add_le_add ?_ (expectedQ_le_of_support (Q_max n) _ (hact_le k))
    calc expectedQ ((QMonad.Q.whileRec (interp (bbhtPass f)) g (k + 1)).toStateFun Δ0)
        ≤ ((QMonad.Q.whileRec (interp (bbhtPass f)) g (k + 1)).toStateFun Δ0).trace *
            ((Q_max n + bbhtPassOvershoot n : ℕ) : ℝ≥0∞) :=
          expectedQ_le_of_support _ _ (hrec_q_le (k + 1) Δ0 fun σ hσ ↦ by rw [hΔ0_q σ hσ]; omega)
      _ ≤ Δ0.trace * ((Q_max n + bbhtPassOvershoot n : ℕ) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_right
            (ENNReal.coe_le_coe.mpr
              ((QMonad.Q.whileRec (interp (bbhtPass f)) g (k + 1)).trace_toStateFun_le Δ0)) bot_le
      _ = Δ.trace * (durrHoyerCostBound n : ℝ≥0∞) := by
          rw [hΔ0_tr]; simp [durrHoyerCostBound]
  have hdurr_cost : expectedCost (thresholdOracleCalls f) (durrHoyer f) Δ =
      expectedCost (thresholdOracleCalls f) (durrHoyerLoop f) Δ0 := by
    rw [durrHoyer, uniformSample, expectedCost_qSeq, expectedCost_qSeq,
      expectedCost_qSeq, expectedCost_qSeq]
    simp only [expectedCost_qSet, expectedCost_qAssign, expectedCost_qMeasure,
      expectedCost_assign, thresholdOracleCalls_hadamard_eq_zero hn f,
      thresholdOracleCalls_assignmentCost, thresholdOracleCalls_resetCost,
      thresholdOracleCalls_measurementCost, Nat.cast_zero, mul_zero, zero_add]
    simp only [Δ0, uniformSample, interp_qSeq, QMonad.Q.toStateFun_bind,
      interp_qSet, interp_qAssign, interp_qMeasure, interp_assign,
      QMonad.Q.toStateFun_qSet, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement,
      QMonad.Q.toStateFun_assign]
  rw [hdurr_cost, durrHoyerLoop, expectedCost_qWhile]
  have hmono_cost : Monotone (fun k ↦
    whileRecCost (expectedCost (thresholdOracleCalls f) (bbhtPass f))
      (interp (bbhtPass f)).toStateFun g k Δ0) := by
    have hstep : ∀ k A, whileRecCost (expectedCost (thresholdOracleCalls f) (bbhtPass f))
        (interp (bbhtPass f)).toStateFun g k A ≤
        whileRecCost (expectedCost (thresholdOracleCalls f) (bbhtPass f))
        (interp (bbhtPass f)).toStateFun g (k + 1) A := by
      intro k
      induction k with
      | zero => intro A; simp
      | succ k ih =>
          intro A
          simp only [whileRecCost_succ]
          exact add_le_add le_rfl (ih _)
    exact monotone_nat_of_le_succ fun k ↦ hstep k Δ0
  have htend_lhs := tendsto_atTop_iSup hmono_cost
  have htend_rhs : Filter.Tendsto (fun k ↦ Δ.trace * (durrHoyerCostBound n : ℝ≥0∞) +
        (activeIter g (bbhtPass f) k Δ0).trace * (Q_max n : ℝ≥0∞))
      Filter.atTop (nhds (Δ.trace * (durrHoyerCostBound n : ℝ≥0∞))) := by
    have h1 : Filter.Tendsto (fun k ↦ (activeIter g (bbhtPass f) k Δ0).trace * (Q_max n : ℝ≥0∞))
        Filter.atTop (nhds (0 * (Q_max n : ℝ≥0∞))) :=
      ENNReal.Tendsto.mul_const htend_zero (Or.inr (ENNReal.natCast_ne_top (Q_max n)))
    have h2 := h1.const_add (Δ.trace * (durrHoyerCostBound n : ℝ≥0∞))
    simpa [zero_mul] using h2
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hbound_k)

/-- **Headline Theorem 3**: Expected threshold-oracle cost of `durrHoyer` fits the power-law
metric `113 · N^(1/2)` for every `n ≥ 1` and every `f : Fin (2 ^ n) → ℤ`. -/
theorem durrHoyer_powerLawCost (hn : 1 ≤ n) (f : Fin d → ℤ)
    (Δ : CQState (Store DurrHoyerVar) d) :
    expectedCost (thresholdOracleCalls f) (durrHoyer f) Δ ≤
      Δ.trace * ENNReal.ofReal (durrHoyerPowerLaw.eval (d : ℝ)) := by
  refine (durrHoyer_oracleCalls_le hn f Δ).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have heval : durrHoyerPowerLaw.eval (d : ℝ) = 113 * √(d : ℝ) := by
    simp [durrHoyerPowerLaw, PowerLawCost.eval, Real.sqrt_eq_rpow]
  rw [heval]
  exact durrHoyerCostBound_le hn

/-- **Headline Theorem 4**: The actual budgeted `durrHoyer` algorithm returns a global minimizer
of `f` with probability at least `1 / 2` for every `n ≥ 1` and every `f : Fin (2 ^ n) → ℤ`. -/
theorem durrHoyer_correct (hn : 1 ≤ n) (f : Fin d → ℤ) :
    ⦃ .ofProb (1 / 2) ⦄ durrHoyer f
      ⦃ fun σ ↦ ⌜∃ x : Fin d, σ DurrHoyerVar.best = x.val ∧ isMin f x⌝ ⦄ := by
  let g_real : Store DurrHoyerVar → Prop := fun σ ↦ σ DurrHoyerVar.q < Q_max n
  let g_ideal : Store DurrHoyerVar → Prop :=
    fun σ ↦ ∃ y : Fin d, σ DurrHoyerVar.best = y.val ∧ ¬ isMin f y
  let isMinBest : Store DurrHoyerVar → Prop :=
    fun σ ↦ ∃ x : Fin d, σ DurrHoyerVar.best = x.val ∧ isMin f x
  let bad : Store DurrHoyerVar → Prop := fun σ ↦ ¬ isMinBest σ
  have hwp_bad_zero_of_isMin (m : ℕ) (σ : Store DurrHoyerVar) (hmin : isMinBest σ) :
      whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝) σ = ⊥ := by
    induction m generalizing σ with
    | zero => rfl
    | succ m ih =>
        simp only [whileRecWP]
        split_ifs with hgr
        · obtain ⟨y, hby, hy⟩ := hmin
          have hle : whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝) ≤
              fun τ ↦ ⌜bad τ⌝ := fun τ ↦ by
            by_cases hm : isMinBest τ
            · rw [ih τ hm]; exact bot_le
            · have hb : bad τ := hm
              simp only [hb, Observable.ofProp_true]; exact le_top
          exact le_antisymm
            ((wp_mono (bbhtPass f) hle σ).trans_eq (wp_bbhtPass_not_isMin_of_isMin hn f hy σ hby))
            bot_le
        · simp [bad, hmin]
  have hwp_ideal_q_one (σ : Store DurrHoyerVar) (hq : (Q_max n : ℤ) ≤ σ DurrHoyerVar.q) :
      wp (idealDurrHoyerLoop f) (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝) σ = ⊤ := by
    have hinv : ∀ k : ℕ, ∀ τ : Store DurrHoyerVar, (Q_max n : ℤ) ≤ τ DurrHoyerVar.q →
        whileRecWP (wp (bbhtPass f)) g_ideal k
          (fun τ' ↦ ⌜(Q_max n : ℤ) ≤ τ' DurrHoyerVar.q⌝) τ =
        whileRecWP (wp (bbhtPass f)) g_ideal k ⊤ τ := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro τ hτ
          simp only [whileRecWP]
          split_ifs with hg
          · exact wp_eq_on (bbhtPass f) (fun τ' ↦ (Q_max n : ℤ) ≤ τ' DurrHoyerVar.q) _ _
              ((ExactQCost_bbhtPass hn f).1 (Q_max n)) (fun τ' hτ' ↦ ih τ' hτ') hτ
          · simp [hτ]
    have hloss : (idealDurrHoyerLoop f).Lossless :=
      (bbhtPass_lossless f).qWhile (idealDurrHoyerLoop_expectedIterations_ne_top hn f)
    have htop_loss : wp (idealDurrHoyerLoop f) ⊤ σ = ⊤ := by
      have h0 := congrFun (wp_ofProb_of_lossless (idealDurrHoyerLoop f) hloss 1 zero_le_one
        le_rfl) σ
      have h1 : (CQAssertion.ofProb 1 : CQAssertion (Store DurrHoyerVar) (2 ^ n)) = ⊤ := by
        funext τ; apply Subtype.ext; simp
      rwa [h1] at h0
    rw [idealDurrHoyerLoop, wp_qWhile] at htop_loss ⊢
    change OmegaCompletePartialOrder.ωSup
      ⟨fun k ↦ whileRecWP (wp (bbhtPass f)) g_ideal k
        (fun τ' ↦ ⌜(Q_max n : ℤ) ≤ τ' DurrHoyerVar.q⌝) σ,
        fun _ _ h ↦ whileRecWP_mono (wp_mono _) g_ideal _ h σ⟩ = ⊤
    rw [← htop_loss]
    change _ = OmegaCompletePartialOrder.ωSup
      ⟨fun k ↦ whileRecWP (wp (bbhtPass f)) g_ideal k ⊤ σ,
        fun _ _ h ↦ whileRecWP_mono (wp_mono _) g_ideal _ h σ⟩
    congr 1
    exact OmegaCompletePartialOrder.Chain.ext (funext fun k ↦ hinv k σ hq)
  have hcouple (m : ℕ) (Δ' : CQState (Store DurrHoyerVar) d)
      (hΔ' : ∀ σ, Δ' σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val) :
      𝔼[Δ' ⊨ whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝)] ≤
        𝔼[Δ' ⊨ wp (idealDurrHoyerLoop f) (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)] := by
    induction m generalizing Δ' with
    | zero =>
        simp only [whileRecWP, expect_bot]
        rw [expect_eq_tsum]
        exact tsum_nonneg fun σ ↦ expect_term_nonneg _ _ σ
    | succ m ih =>
        have hpart (p : Store DurrHoyerVar → Prop) [DecidablePred p]
            (A : CQState (Store DurrHoyerVar) d) (θ : CQAssertion (Store DurrHoyerVar) d) :
            𝔼[A ⊨ θ] = 𝔼[A.restrict p ⊨ θ] + 𝔼[A.restrict (¬ p ·) ⊨ θ] := by
          simpa using expect_ite_partition p A θ θ
        have hstep_on (A : CQState (Store DurrHoyerVar) d) (hA : ∀ σ, A σ ≠ 0 → g_real σ) :
            𝔼[A ⊨ whileRecWP (wp (bbhtPass f)) g_real (m + 1) (fun τ ↦ ⌜bad τ⌝)] =
            𝔼[A ⊨ wp (bbhtPass f) (whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝))] := by
          rw [expect_eq_tsum, expect_eq_tsum]
          refine tsum_congr fun σ ↦ ?_
          by_cases hσ : A σ = 0
          · have hz : (A σ).1 = 0 := congrArg Subtype.val hσ
            simp only [hz, inner_zero_right]
          · simp [whileRecWP, hA σ hσ]
        have hexit_on (A : CQState (Store DurrHoyerVar) d) (hA : ∀ σ, A σ ≠ 0 → ¬ g_real σ) :
            𝔼[A ⊨ whileRecWP (wp (bbhtPass f)) g_real (m + 1) (fun τ ↦ ⌜bad τ⌝)] =
            𝔼[A ⊨ fun τ ↦ ⌜bad τ⌝] := by
          rw [expect_eq_tsum, expect_eq_tsum]
          refine tsum_congr fun σ ↦ ?_
          by_cases hσ : A σ = 0
          · have hz : (A σ).1 = 0 := congrArg Subtype.val hσ
            simp only [hz, inner_zero_right]
          · simp [whileRecWP, hA σ hσ]
        rw [hpart g_real Δ', hpart g_real Δ']
        refine add_le_add ?_ ?_
        · -- Active branch: `g_real σ` holds (`σ q < Q_max n`). Split on `isMinBest`.
          rw [hpart isMinBest (Δ'.restrict g_real), hpart isMinBest (Δ'.restrict g_real)]
          refine add_le_add ?_ ?_
          · -- Subcase `isMinBest`: LHS is 0!
            have hact1 : ∀ σ, ((Δ'.restrict g_real).restrict isMinBest) σ ≠ 0 → g_real σ :=
              fun σ hσ ↦ by by_contra hn; simp [hn] at hσ
            rw [hstep_on _ hact1]
            have h0 : 𝔼[(Δ'.restrict g_real).restrict isMinBest ⊨
                wp (bbhtPass f) (whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝))] = 0 := by
              have hle_m : whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝) ≤
                  fun τ ↦ ⌜bad τ⌝ := fun τ ↦ by
                by_cases hm : isMinBest τ
                · rw [hwp_bad_zero_of_isMin m τ hm]; exact bot_le
                · have hb : bad τ := hm
                  simp only [hb, Observable.ofProp_true]; exact le_top
              have hnn : 0 ≤ 𝔼[(Δ'.restrict g_real).restrict isMinBest ⊨
                  wp (bbhtPass f) (whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝))] := by
                rw [expect_eq_tsum]
                exact tsum_nonneg fun _ ↦ expect_term_nonneg _ _ _
              refine le_antisymm ?_ hnn
              calc 𝔼[(Δ'.restrict g_real).restrict isMinBest ⊨
                      wp (bbhtPass f) (whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝))]
                  ≤ 𝔼[(Δ'.restrict g_real).restrict isMinBest ⊨ wp (bbhtPass f) (fun τ ↦
                    ⌜bad τ⌝)] :=
                    expect_mono le_rfl (wp_mono _ hle_m)
                _ = 0 := by
                    rw [expect_eq_tsum]
                    refine (tsum_congr fun σ ↦ ?_).trans tsum_zero
                    by_cases hσ : ((Δ'.restrict g_real).restrict isMinBest) σ = 0
                    · have hz : (((Δ'.restrict g_real).restrict isMinBest) σ).1 = 0 :=
                      congrArg Subtype.val hσ
                      simp only [hz, inner_zero_right]
                    · have hmin : isMinBest σ := by by_contra hn; simp [hn] at hσ
                      obtain ⟨y, hby, hy⟩ := hmin
                      have hz := wp_bbhtPass_not_isMin_of_isMin hn f hy σ hby
                      have hbad_eq : (fun τ : Store DurrHoyerVar ↦
                          (⌜bad τ⌝ : Observable (Fin d))) =
                          fun τ ↦ ⌜¬ ∃ x : Fin d, τ DurrHoyerVar.best =
                            (x.val : ℤ) ∧ isMin f x⌝ := rfl
                      rw [hbad_eq, hz]
                      simp
            rw [h0, expect_eq_tsum]
            exact tsum_nonneg fun _ ↦ expect_term_nonneg _ _ _
          · -- Subcase `bad` (so `g_ideal` holds!): unfold `idealDurrHoyerLoop` once and apply IH.
            set Δ4 := (Δ'.restrict g_real).restrict (¬ isMinBest ·)
            have hΔ4_real : ∀ σ, Δ4 σ ≠ 0 → g_real σ :=
              fun σ hσ ↦ by by_contra hn; simp [Δ4, hn] at hσ
            have hΔ4_best : ∀ σ, Δ4 σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val :=
              fun σ hσ ↦ hΔ' σ (fun h0 ↦ by simp [Δ4, h0] at hσ)
            have hΔ4_ideal : ∀ σ, Δ4 σ ≠ 0 → g_ideal σ := fun σ hσ ↦ by
              obtain ⟨y, hby⟩ := hΔ4_best σ hσ
              have hnb : ¬ isMinBest σ := by by_contra hm; simp [Δ4, hm] at hσ
              exact ⟨y, hby, fun hy ↦ hnb ⟨y, hby, hy⟩⟩
            have hbody_best : ∀ σ, ((interp (bbhtPass f)).toStateFun Δ4) σ ≠ 0 →
                ∃ y : Fin d, σ DurrHoyerVar.best = y.val :=
              support_of_wp_eq_top (bbhtPass f) _ Δ4 fun σ hσ ↦
                wp_bbhtPass_best_valid hn f σ (hΔ4_best σ hσ)
            have hbdd_k (c' : ℕ → CQAssertion (Store DurrHoyerVar) d) :
                BddAbove (Set.range fun k ↦ 𝔼[Δ4 ⊨ c' k]) :=
              ⟨Δ4.trace, by
                rintro _ ⟨k, rfl⟩
                dsimp only
                rw [expect_eq_tsum, CQState.coe_trace_eq_tsum]
                refine (summable_expect _ _).tsum_le_tsum (fun σ ↦ ?_) Δ4.summable_trace_val
                calc ⟪(c' k σ).1, (Δ4 σ).1⟫_ℝ
                    ≤ ⟪(1 : HermitianMat (Fin d) ℂ), (Δ4 σ).1⟫_ℝ :=
                      HermitianMat.inner_mono' (Δ4 σ).2.1 (c' k σ).2.2
                  _ = (Δ4 σ).1.trace := by rw [HermitianMat.one_inner]⟩
            rw [hstep_on Δ4 hΔ4_real]
            calc 𝔼[Δ4 ⊨ wp (bbhtPass f) (whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝))]
                = 𝔼[(interp (bbhtPass f)).toStateFun Δ4 ⊨
                    whileRecWP (wp (bbhtPass f)) g_real m (fun τ ↦ ⌜bad τ⌝)] := expect_wp _ _ _
              _ ≤ 𝔼[(interp (bbhtPass f)).toStateFun Δ4 ⊨
                    wp (idealDurrHoyerLoop f) (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)] :=
                  ih _ hbody_best
              _ = 𝔼[Δ4 ⊨ wp (bbhtPass f)
                    (wp (idealDurrHoyerLoop f) (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝))] :=
                  (expect_wp _ _ _).symm
              _ = ⨆ k, 𝔼[Δ4 ⊨ wp (bbhtPass f)
                    (whileRecWP (wp (bbhtPass f)) g_ideal k
                      (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝))] := by
                  rw [expect_wp, idealDurrHoyerLoop, wp_qWhile, expect_assertion_ωSup]
                  exact iSup_congr fun k ↦ (expect_wp _ _ _).symm
              _ = ⨆ k, 𝔼[Δ4 ⊨ whileRecWP (wp (bbhtPass f)) g_ideal (k + 1)
                    (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)] := by
                  refine iSup_congr fun k ↦ ?_
                  rw [expect_eq_tsum, expect_eq_tsum]
                  refine tsum_congr fun σ ↦ ?_
                  by_cases hσ : Δ4 σ = 0
                  · simp [hσ]
                  · simp [whileRecWP, hΔ4_ideal σ hσ]
              _ ≤ ⨆ k, 𝔼[Δ4 ⊨ whileRecWP (wp (bbhtPass f)) g_ideal k
                    (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)] :=
                  ciSup_le fun k ↦ le_ciSup (hbdd_k fun j ↦
                    whileRecWP (wp (bbhtPass f)) g_ideal j
                      (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)) (k + 1)
              _ = 𝔼[Δ4 ⊨ wp (idealDurrHoyerLoop f) (fun τ ↦
                ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)] := by
                  rw [idealDurrHoyerLoop, wp_qWhile, expect_assertion_ωSup]; rfl
        · -- Inactive branch: `Q_max n ≤ σ q`. Split on `bad` vs `isMinBest`.
          rw [hpart bad (Δ'.restrict (¬ g_real ·)), hpart bad (Δ'.restrict (¬ g_real ·))]
          refine add_le_add ?_ ?_
          · set Δ1 := (Δ'.restrict (¬ g_real ·)).restrict bad
            have hΔ1_nreal : ∀ σ, Δ1 σ ≠ 0 → ¬ g_real σ :=
              fun σ hσ hn ↦ by simp [Δ1, hn] at hσ
            have h1 : 𝔼[Δ1 ⊨ fun τ ↦ ⌜bad τ⌝] = Δ1.trace := by
              rw [expect_ofProp]
              have hfull : Δ1.restrict bad = Δ1 :=
                Subtype.ext <| funext fun σ ↦ by by_cases h : bad σ <;> simp [Δ1, h]
              rw [hfull]
            have h2 : 𝔼[Δ1 ⊨ wp (idealDurrHoyerLoop f)
                (fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝)] = Δ1.trace := by
              rw [expect_eq_tsum, CQState.coe_trace_eq_tsum]
              refine tsum_congr fun σ ↦ ?_
              by_cases hσ : Δ1 σ = 0
              · simp [hσ]
              · have hq : (Q_max n : ℤ) ≤ σ DurrHoyerVar.q := by
                  by_contra hn; simp [Δ1, g_real, show σ DurrHoyerVar.q < Q_max n by omega] at hσ
                simp [hwp_ideal_q_one σ hq]
            rw [hexit_on Δ1 hΔ1_nreal, h1, h2]
          · set Δ2 := (Δ'.restrict (¬ g_real ·)).restrict (¬ bad ·)
            have hΔ2_nreal : ∀ σ, Δ2 σ ≠ 0 → ¬ g_real σ :=
              fun σ hσ hn ↦ by simp [Δ2, hn] at hσ
            have h0 : 𝔼[Δ2 ⊨ fun τ ↦ ⌜bad τ⌝] = 0 := by
              rw [expect_ofProp]
              have hem : Δ2.restrict bad = 0 := Subtype.ext <| funext fun σ ↦ by
                by_cases h : bad σ <;> simp [Δ2, h]
              simp [hem]
            rw [hexit_on Δ2 hΔ2_nreal, h0, expect_eq_tsum]
            exact tsum_nonneg fun _ ↦ expect_term_nonneg _ _ _
  intro Δ
  set Δ0 := (interp (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)).toStateFun Δ
  have hΔ0_best : ∀ σ, Δ0 σ ≠ 0 → ∃ y : Fin d, σ DurrHoyerVar.best = y.val := by
    refine support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ ∃ y : Fin d, τ DurrHoyerVar.best = y.val) Δ fun σ _ ↦ ?_
    apply Subtype.ext
    rw [wp_qSeq, wp_assign, wp_uniformSample_of_scalar DurrHoyerVar.best _
      (fun τ ↦ if ∃ y : Fin d, τ DurrHoyerVar.best = y.val then 1 else 0) σ
      (fun o ↦ by
        simp only [CQAssertion.subst_apply]
        by_cases h : ∃ y : Fin d, ((σ.subst DurrHoyerVar.best (o.val : ℤ)).subst
            DurrHoyerVar.q 0) DurrHoyerVar.best = y.val <;> simp)]
    simp [show (d : ℝ) ≠ 0 by positivity]
  have hΔ0_q : ∀ σ, Δ0 σ ≠ 0 → σ DurrHoyerVar.q = 0 :=
    support_of_wp_eq_top (uniformSample DurrHoyerVar.best ;; DurrHoyerVar.q ≔ 0)
      (fun τ ↦ τ DurrHoyerVar.q = 0) Δ fun σ _ ↦ by
        rw [wp_qSeq, wp_assign]
        have hsub : CQAssertion.subst DurrHoyerVar.q 0
            (fun τ : Store DurrHoyerVar ↦ (⌜τ DurrHoyerVar.q = 0⌝ : Observable (Fin d))) = ⊤ := by
          funext τ; simp [CQAssertion.subst_apply, Store.subst]
        rw [hsub]
        apply Subtype.ext
        rw [wp_uniformSample_of_scalar DurrHoyerVar.best _ (fun _ ↦ 1) σ (fun _ ↦ by simp)]
        simp [show (d : ℝ) ≠ 0 by positivity]
  have hΔ0_expQ : expectedQ Δ0 = 0 := by
    rw [expectedQ]
    refine (tsum_congr fun σ ↦ ?_).trans tsum_zero
    by_cases hσ : Δ0 σ = 0
    · simp [hσ]
    · simp [hΔ0_q σ hσ]
  have hΔ0_tr : Δ0.trace = Δ.trace :=
    ((uniformSample_lossless DurrHoyerVar.best).seq (Lossless.assign _ _)).trace_eq Δ
  have hbad_le_ideal :
      𝔼[(interp (durrHoyer f)).toStateFun Δ ⊨ fun τ ↦ ⌜bad τ⌝] ≤
        𝔼[(interp (idealDurrHoyer f)).toStateFun Δ ⊨
          fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝] := by
    have hd_eq : (interp (durrHoyer f)).toStateFun Δ =
        (interp (durrHoyerLoop f)).toStateFun Δ0 := by
      simp only [durrHoyer, Δ0, interp_qSeq, QMonad.Q.toStateFun_bind]
    have hi_eq : (interp (idealDurrHoyer f)).toStateFun Δ =
        (interp (idealDurrHoyerLoop f)).toStateFun Δ0 := by
      simp only [idealDurrHoyer, Δ0, interp_qSeq, QMonad.Q.toStateFun_bind]
    rw [hd_eq, hi_eq]
    conv_lhs => rw [← expect_wp, durrHoyerLoop, wp_qWhile, expect_assertion_ωSup]
    conv_rhs => rw [← expect_wp]
    exact ciSup_le fun m ↦ hcouple m Δ0 hΔ0_best
  have hmarkov :
      𝔼[(interp (idealDurrHoyer f)).toStateFun Δ ⊨
        fun τ ↦ ⌜(Q_max n : ℤ) ≤ τ DurrHoyerVar.q⌝] ≤ (1 / 2 : ℝ) * Δ.trace := by
    have hq_le : expectedQ ((interp (idealDurrHoyer f)).toStateFun Δ) ≤
        Δ.trace * ENNReal.ofReal (48 * √(d : ℝ)) := by
      have hi_eq : (interp (idealDurrHoyer f)).toStateFun Δ =
          (interp (idealDurrHoyerLoop f)).toStateFun Δ0 := by
        simp only [idealDurrHoyer, Δ0, interp_qSeq, QMonad.Q.toStateFun_bind]
      have h1 := expectedQ_qWhile_le f g_ideal (bbhtPass f) (ExactQCost_bbhtPass hn f) Δ0
        (fun σ hσ ↦ by rw [hΔ0_q σ hσ])
      rw [hΔ0_expQ, zero_add] at h1
      have h2 := idealDurrHoyer_expected_oracleCalls_le hn f Δ
      have hc_eq : expectedCost (thresholdOracleCalls f) (idealDurrHoyer f) Δ =
          expectedCost (thresholdOracleCalls f) (idealDurrHoyerLoop f) Δ0 := by
        rw [idealDurrHoyer, uniformSample, expectedCost_qSeq, expectedCost_qSeq,
          expectedCost_qSeq, expectedCost_qSeq]
        simp only [expectedCost_qSet, expectedCost_qAssign, expectedCost_qMeasure,
          expectedCost_assign, thresholdOracleCalls_hadamard_eq_zero hn f,
          thresholdOracleCalls_assignmentCost, thresholdOracleCalls_resetCost,
          thresholdOracleCalls_measurementCost, Nat.cast_zero, mul_zero, zero_add]
        simp only [Δ0, uniformSample, interp_qSeq, QMonad.Q.toStateFun_bind,
          interp_qSet, interp_qAssign, interp_qMeasure, interp_assign,
          QMonad.Q.toStateFun_qSet, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement,
          QMonad.Q.toStateFun_assign]
      rw [hc_eq] at h2
      rw [hi_eq]
      exact h1.trans h2
    have hm := (markov_q (Q_max n) ((interp (idealDurrHoyer f)).toStateFun Δ)).trans hq_le
    rw [expect_ofProp]
    have hQ_pos : (0 : ℝ) < Q_max n := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    have hreal : (((interp (idealDurrHoyer f)).toStateFun Δ).restrict
        (fun τ ↦ (Q_max n : ℤ) ≤ τ DurrHoyerVar.q)).trace * (Q_max n : ℝ) ≤
        Δ.trace * (48 * √(d : ℝ)) := by
      have := ENNReal.toReal_mono (by finiteness) hm
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 48 * √(d : ℝ))]
        using this
    have hQ_ge : 96 * √(d : ℝ) ≤ (Q_max n : ℝ) := by
      have h := Nat.le_ceil (96 * √((2 ^ n : ℕ) : ℝ))
      simpa [Q_max] using h
    nlinarith [((interp (idealDurrHoyer f)).toStateFun Δ).restrict
      (fun τ ↦ (Q_max n : ℤ) ≤ τ DurrHoyerVar.q) |>.trace_le_one, Δ.trace.coe_nonneg]
  have hloss := (durrHoyer_lossless hn f).trace_eq Δ
  have hpart := ((interp (durrHoyer f)).toStateFun Δ).trace_restrict_add_trace_restrict_not
    isMinBest
  rw [hloss] at hpart
  have hpart_r : (((interp (durrHoyer f)).toStateFun Δ).restrict isMinBest).trace +
      (((interp (durrHoyer f)).toStateFun Δ).restrict bad).trace = (Δ.trace : ℝ) := by
    exact_mod_cast hpart
  rw [expect_ofProp] at hbad_le_ideal ⊢
  have hpre : 𝔼[Δ ⊨ .ofProb (1 / 2)] = (1 / 2 : ℝ) * Δ.trace := by
    rw [expect_eq_tsum, CQState.coe_trace_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun σ ↦ by
      rw [CQAssertion.ofProb_apply_of_bounds (1 / 2) (by norm_num) (by norm_num),
        HermitianMat.inner_smul_left, HermitianMat.one_inner]
  linarith

end DurrHoyerMain

end Grover
