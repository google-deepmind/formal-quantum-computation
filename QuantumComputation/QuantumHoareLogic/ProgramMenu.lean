/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.WP
public import QuantumInfo.ForMathlib.HermitianMat.Proj

/-! # Common-law program-menu coverage

A retained finite menu of native quantum programs may use a probability law
depending on the terminal assertion but not on the input classical store.
The uniform law works for all terminal assertions at additive tolerance
`1 - (1 - ε) / m` (capped at one). A separate relative Loewner coverage
premise, rather than an additive tolerance, composes multiplicatively
under genuine sequential program composition.
-/

@[expose] public section

open Operator QProg QMonad QMonad.Q
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace ProgramMenu

variable {d : ℕ} {State : Type*} {ι : Type*} [Fintype ι]

/-- Expected score of an actual quantum effect on a partial density operator. -/
noncomputable def score (ρ : 𝒟 (Fin d)) (A : Observable (Fin d)) : ℝ :=
  ⟪A.1, ρ.1⟫_ℝ

/-- The matrix supplied by the certificate. -/
noncomputable def mixture (A : ι → Observable (Fin d)) (w : ι → ℝ) :
    HermitianMat (Fin d) ℂ := ∑ i, w i • (A i).1

/-- Testing all trace-one density matrices detects PSD order, by the Physlib
self-duality theorem and positive trace normalization. -/
theorem nonneg_of_normalized_tests (B : HermitianMat (Fin d) ℂ)
    (h : ∀ ρ : 𝒟 (Fin d), ρ.trace = 1 → 0 ≤ ⟪B, ρ.1⟫_ℝ) : 0 ≤ B := by
  apply (HermitianMat.nonneg_iff_inner_nonneg B).2
  intro C hC
  by_cases hc : C = 0
  · simp [hc]
  have ht : 0 < C.trace := HermitianMat.trace_pos (lt_of_le_of_ne hC (Ne.symm hc))
  have hnorm : ((C.trace⁻¹ : ℝ) • C).trace = 1 := by
    rw [HermitianMat.trace_smul]
    exact inv_mul_cancel₀ ht.ne'
  let ρ : 𝒟 (Fin d) := ⟨C.trace⁻¹ • C,
    smul_nonneg (inv_nonneg.mpr ht.le) hC, hnorm.le⟩
  have hr : ρ.trace = 1 := by
    apply Subtype.ext
    exact hnorm
  have hh := h ρ hr
  change 0 ≤ ⟪B, (C.trace⁻¹ : ℝ) • C⟫_ℝ at hh
  rw [HermitianMat.inner_smul_right] at hh
  by_contra! hneg
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg (inv_pos.mpr ht) hneg)

/-- Probability laws on a finite menu. -/
def weights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem weights_single (i : ι) [DecidableEq ι] :
    Pi.single i 1 ∈ weights ι := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.single_apply]
    split <;> norm_num
  · simp

/-- A common-weight Loewner certificate for a whole classical-quantum assertion. -/
def StorewiseWitness (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ σ, (E σ).1 ≤ mixture (fun i ↦ A i σ) w + δ • 1

/-- Storewise matrix dominance implies weighted aggregate expectation dominance,
without assuming finite classical state space. -/
theorem weighted_loss (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hdom : StorewiseWitness A E w δ) (Δ : CQState State d) :
    expect Δ E ≤ (∑ i, w i * expect Δ (A i)) + δ * (Δ.trace : ℝ) := by
  let f : State → ℝ := fun σ ↦ ∑ i, w i * ⟪(A i σ).1, (Δ σ).1⟫_ℝ
  have hf0 (σ : State) : 0 ≤ f σ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (expect_term_nonneg Δ (A i) σ)
  have hf1 (σ : State) : f σ ≤ (Δ σ).1.trace := by
    calc
      f σ ≤ ∑ i, w i * (Δ σ).1.trace := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (expect_term_le_trace Δ (A i) σ) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hf1 Δ.summable_trace_val
  have hδ : Summable (fun σ ↦ δ * (Δ σ).1.trace) :=
    Δ.summable_trace_val.mul_left δ
  have hp (σ : State) :
      ⟪(E σ).1, (Δ σ).1⟫_ℝ ≤ f σ + δ * (Δ σ).1.trace := by
    calc
      _ ≤ ⟪mixture (fun i ↦ A i σ) w + δ • 1, (Δ σ).1⟫_ℝ :=
        HermitianMat.inner_mono' (Δ σ).2.1 (hdom σ)
      _ = _ := by simp [mixture, f, sum_inner, HermitianMat.inner_add_left,
          HermitianMat.inner_smul_left, HermitianMat.one_inner]
  rw [expect_eq_tsum]
  calc
    _ ≤ ∑' σ, (f σ + δ * (Δ σ).1.trace) :=
      (summable_expect Δ E).tsum_le_tsum hp (hf.add hδ)
    _ = (∑ i, w i * expect Δ (A i)) + δ * (Δ.trace : ℝ) := by
      rw [hf.tsum_add hδ, CQState.coe_trace_eq_tsum, tsum_mul_left]
      congr 1
      unfold f
      rw [Summable.tsum_finsetSum (fun i _ ↦ (summable_expect Δ (A i)).mul_left (w i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [tsum_mul_left, expect_eq_tsum]

/-- Concentrate an actual partial density operator in one classical store. -/
noncomputable def pointState (σ : State) (ρ : 𝒟 (Fin d)) : CQState State d := by
  classical
  refine ⟨fun τ ↦ if τ = σ then ρ else 0, ⟨ρ.trace, ?_, ρ.trace_le_one⟩⟩
  convert hasSum_single σ (f := fun τ : State ↦ (if τ = σ then ρ else 0).trace)
    (fun τ h ↦ by simp [h]) using 1
  simp

theorem trace_pointState (σ : State) (ρ : 𝒟 (Fin d)) :
    (pointState σ ρ).trace = ρ.trace := by
  classical
  rw [CQState.trace_eq_tsum, tsum_eq_single σ]
  · simp [pointState]
  · intro τ hτ
    simp [pointState, hτ]

theorem expect_pointState (σ : State) (ρ : 𝒟 (Fin d)) (E : CQAssertion State d) :
    expect (pointState σ ρ) E = score ρ (E σ) := by
  classical
  rw [expect_eq_tsum, tsum_eq_single σ]
  · simp [pointState, score]
  · intro τ hτ
    simp [pointState, hτ]

/-- Scale an actual CQ assertion by a real fraction between zero and
one. The result is still an actual effect at every store. -/
noncomputable def scaleAssertion (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (Θ : CQAssertion State d) : CQAssertion State d :=
  fun σ ↦ ⟨q • (Θ σ).1, smul_nonneg hq (Θ σ).2.1, by
    calc
      _ ≤ q • (1 : HermitianMat (Fin d) ℂ) := smul_le_smul_of_nonneg_left (Θ σ).2.2 hq
      _ ≤ (1 : ℝ) • (1 : HermitianMat (Fin d) ℂ) :=
        smul_le_smul_of_nonneg_right hq' zero_le_one
      _ = 1 := one_smul _ _⟩

theorem expect_scaleAssertion (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (Θ : CQAssertion State d) (Δ : CQState State d) :
    expect Δ (scaleAssertion q hq hq' Θ) = q * expect Δ Θ :=
  expect_eq_mul_of_apply_eq_smul Δ q (fun _ ↦ rfl)

/-- Relative operator coverage implies relative weighted expectation
coverage for every actual input, including substates. -/
theorem relative_weighted_loss (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (hw : w ∈ weights ι) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hdom : ∀ σ, q • (E σ).1 ≤ mixture (fun i ↦ A i σ) w)
    (Δ : CQState State d) :
    q * expect Δ E ≤ ∑ i, w i * expect Δ (A i) := by
  have hh : StorewiseWitness A (scaleAssertion q hq hq' E) w 0 := fun σ ↦
    by simpa [scaleAssertion] using hdom σ
  have h := weighted_loss A (scaleAssertion q hq hq' E) w hw.1 hw.2 0 hh Δ
  simpa only [expect_scaleAssertion, zero_mul, add_zero] using h

variable {Var : Type} [DecidableEq Var] [NeZero d]

/-- One fixed law certifies the replacement of an original program
uniformly over all terminal assertions and all input stores. -/
def UniversalWitness (retained : ι → QProg Var d) (original : QProg Var d)
    (w : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ Θ : CQAssertion (Store Var) d,
    StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w δ

/-- Two native program components: an original and a finite retained menu. -/
structure Menu (Var : Type) (d : ℕ) (ι : Type*) where
  original : QProg Var d
  retained : ι → QProg Var d

variable [Nonempty ι]

/-- Additive normalized-loss tariff for replacing per-continuation
weights by one law, for a finite menu of the given cardinality. -/
noncomputable def tariff (m : ℕ) (ε : ℝ) : ℝ := 1 - (1-ε)/(m : ℝ)

/-- The uniform law on a nonempty finite retained program menu. -/
noncomputable def uniformLaw (_ : ι) : ℝ := 1/(Fintype.card ι : ℝ)

theorem uniformLaw_mem : (uniformLaw : ι → ℝ) ∈ weights ι := by
  refine ⟨fun _ ↦ by unfold uniformLaw; positivity, ?_⟩
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card ι))
  simp [uniformLaw, Finset.sum_const, nsmul_eq_mul, hp]

/-- The universal conversion theorem on actual QProg weakest
preconditions. Valid for any real ε satisfying the premise; in
particular the sharp useful range is 0≤ε≤1. -/
theorem uniform_conversion (retained : ι → QProg Var d) (original : QProg Var d)
    (ε : ℝ)
    (h : ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ, w ∈ weights ι ∧
      StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w ε) :
    UniversalWitness retained original uniformLaw (tariff (Fintype.card ι) ε) := by
  intro Θ σ
  obtain ⟨w, hw, hdom⟩ := h Θ
  let E := (wp original Θ σ).1
  let A (i : ι) := (wp (retained i) Θ σ).1
  let a : ℝ := 1/(Fintype.card ι : ℝ)
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hm : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have ha : 0 ≤ a := by positivity
  have ha' : a ≤ 1 := (div_le_one hp).2 hm
  have he : E ≤ 1 := (wp original Θ σ).2.2
  have hw₁ (i : ι) : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have hs : mixture (fun i ↦ wp (retained i) Θ σ) w ≤ ∑ i, A i := by
    change (∑ i, w i • A i) ≤ ∑ i, A i
    apply Finset.sum_le_sum
    intro i _
    calc
      w i • A i ≤ (1 : ℝ) • A i :=
        smul_le_smul_of_nonneg_right (hw₁ i) (wp (retained i) Θ σ).2.1
      _ = _ := one_smul _ _
  have hM : a • (∑ i, A i) = mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw := by
    simp [mixture, uniformLaw, Finset.smul_sum, a, A]
  have hsc : a • E ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw +
      (a*ε) • 1 := by
    calc
      a • E ≤ a • (mixture (fun i ↦ wp (retained i) Θ σ) w + ε • 1) :=
        smul_le_smul_of_nonneg_left (hdom σ) ha
      _ = a • mixture (fun i ↦ wp (retained i) Θ σ) w + (a*ε) • 1 := by
        rw [smul_add, smul_smul]
      _ ≤ a • (∑ i, A i) + (a*ε) • 1 :=
        add_le_add (smul_le_smul_of_nonneg_left hs ha) le_rfl
      _ = _ := by rw [hM]
  change E ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw +
    tariff (Fintype.card ι) ε • 1
  calc
    E = a • E + (1-a) • E := by
      rw [← add_smul, show a + (1-a) = 1 by ring, one_smul]
    _ ≤ (mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw + (a*ε) • 1) +
        (1-a) • 1 := add_le_add hsc (smul_le_smul_of_nonneg_left he (sub_nonneg.mpr ha'))
    _ = _ := by
      rw [add_assoc, ← add_smul]
      have ht : a * ε + (1-a) = tariff (Fintype.card ι) ε := by
        unfold tariff a
        ring
      rw [ht]

/-- The same uniform law always has tolerance one, even without a
continuation-wise witness. -/
theorem uniform_one (retained : ι → QProg Var d) (original : QProg Var d) :
    UniversalWitness retained original uniformLaw 1 := by
  intro Θ σ
  have h : 0 ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw := by
    unfold mixture
    exact Finset.sum_nonneg fun i _ ↦ smul_nonneg ((uniformLaw_mem (ι := ι)).1 i)
      (wp (retained i) Θ σ).2.1
  calc
    (wp original Θ σ).1 ≤ 1 := (wp original Θ σ).2.2
    _ ≤ _ := by simpa using (le_add_of_nonneg_left h :
      (1 : HermitianMat (Fin d) ℂ) ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw + 1)

/-- A universally valid capped tolerance, including ε above one. -/
theorem uniform_conversion_capped (retained : ι → QProg Var d) (original : QProg Var d)
    (ε : ℝ)
    (h : ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ, w ∈ weights ι ∧
      StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w ε) :
    UniversalWitness retained original uniformLaw (min 1 (tariff (Fintype.card ι) ε)) := by
  by_cases h' : tariff (Fintype.card ι) ε ≤ 1
  · simpa only [min_eq_right h'] using uniform_conversion retained original ε h
  · simpa only [min_eq_left (le_of_lt (lt_of_not_ge h'))] using uniform_one retained original

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Sequential composition uses the Cartesian product of retained programs. -/
def pairProgram (s : Menu Var d ι) (t : Menu Var d κ) (p : ι × κ) : QProg Var d :=
  .qSeq (s.retained p.1) (t.retained p.2)

/-- Compose two native menus without introducing any new program syntax. -/
def composeMenu (s : Menu Var d ι) (t : Menu Var d κ) : Menu Var d (ι × κ) :=
  ⟨.qSeq s.original t.original, pairProgram s t⟩

omit [Nonempty ι] [Nonempty κ] in
/-- The independent product of two probability laws is a law on the
Cartesian product of the two menus. -/
theorem pair_weights (w : ι → ℝ) (v : κ → ℝ) (hw : w ∈ weights ι) (hv : v ∈ weights κ) :
    (fun p : ι × κ ↦ w p.1 * v p.2) ∈ weights (ι × κ) := by
  refine ⟨fun p ↦ mul_nonneg (hw.1 p.1) (hv.1 p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hv.2, mul_one, hw.2]

/-- Stronger continuation premise on a native program menu:
a nonnegative relative fraction q of the original effect is
dominated without an additive identity shift. -/
def RelativeCoverage (s : Menu Var d ι) (q : ℝ) : Prop :=
  ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ, w ∈ weights ι ∧
    ∀ σ, q • (wp s.original Θ σ).1 ≤ mixture (fun i ↦ wp (s.retained i) Θ σ) w

omit [Nonempty ι] [Nonempty κ] in
/-- The relative factors multiply for two actual composed native
stages with different action menu types. -/
theorem pair_relative (s : Menu Var d ι) (t : Menu Var d κ) (q r : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : RelativeCoverage s q) (ht : RelativeCoverage t r) :
    RelativeCoverage (composeMenu s t) (q*r) := by
  intro Θ
  obtain ⟨w, hw, hs'⟩ := hs (wp t.original Θ)
  obtain ⟨v, hv, ht'⟩ := ht Θ
  have hAll (Δ : CQState (Store Var) d) :
      q*r * expect Δ (wp (.qSeq s.original t.original) Θ) ≤
        ∑ p : ι × κ, (w p.1 * v p.2) * expect Δ (wp (pairProgram s t p) Θ) := by
    have hfirst := relative_weighted_loss (fun i ↦ wp (s.retained i) (wp t.original Θ))
      (wp s.original (wp t.original Θ)) w hw q hq hq' hs' Δ
    have hsecond (i : ι) :
        r * expect Δ (wp (s.retained i) (wp t.original Θ)) ≤
          ∑ j, v j * expect Δ (wp (s.retained i) (wp (t.retained j) Θ)) := by
      simpa only [expect_wp] using relative_weighted_loss
        (fun j ↦ wp (t.retained j) Θ) (wp t.original Θ) v hv r hr hr' ht'
        ((interp (s.retained i)).toStateFun Δ)
    have heq : (∑ i, w i * (∑ j, v j *
        expect Δ (wp (s.retained i) (wp (t.retained j) Θ)))) =
        ∑ p : ι × κ, (w p.1 * v p.2) * expect Δ (wp (pairProgram s t p) Θ) := by
      rw [Fintype.sum_prod_type]
      simp only [pairProgram, wp_qSeq, Finset.mul_sum, mul_assoc]
    rw [wp_qSeq]
    calc
      _ = r * (q * expect Δ (wp s.original (wp t.original Θ))) := by ring
      _ ≤ r * (∑ i, w i * expect Δ (wp (s.retained i) (wp t.original Θ))) :=
        mul_le_mul_of_nonneg_left hfirst hr
      _ = ∑ i, w i * (r * expect Δ (wp (s.retained i) (wp t.original Θ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, w i * (∑ j, v j *
          expect Δ (wp (s.retained i) (wp (t.retained j) Θ))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsecond i) (hw.1 i)
      _ = _ := heq
  refine ⟨fun p ↦ w p.1 * v p.2, pair_weights w v hw hv, fun σ ↦ sub_nonneg.mp ?_⟩
  apply nonneg_of_normalized_tests
  intro ρ _hρ
  have hh := hAll (pointState σ ρ)
  simp only [expect_pointState, score] at hh
  change 0 ≤ ⟪mixture (fun p ↦ wp (pairProgram s t p) Θ σ) (fun p ↦ w p.1 * v p.2) -
    (q*r) • (wp (.qSeq s.original t.original) Θ σ).1, ρ.1⟫_ℝ
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_smul_left]
  simp only [mixture, sum_inner, HermitianMat.inner_smul_left]
  linarith only [hh]

/-- The uniform law retains at least q divided by the menu cardinality
in genuine operator order, simultaneously for every terminal effect. -/
theorem uniform_relative (s : Menu Var d ι) (q : ℝ) (h : RelativeCoverage s q)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) :
    (q/(Fintype.card ι : ℝ)) • (wp s.original Θ σ).1 ≤
      mixture (fun i ↦ wp (s.retained i) Θ σ) uniformLaw := by
  obtain ⟨w, hw, hdom⟩ := h Θ
  let a : ℝ := 1/(Fintype.card ι : ℝ)
  have ha : 0 ≤ a := by positivity
  have hw₁ (i : ι) : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have hs : mixture (fun i ↦ wp (s.retained i) Θ σ) w ≤ ∑ i, (wp (s.retained i) Θ σ).1 := by
    unfold mixture
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (1 : ℝ) • (wp (s.retained i) Θ σ).1 :=
        smul_le_smul_of_nonneg_right (hw₁ i) (wp (s.retained i) Θ σ).2.1
      _ = _ := one_smul _ _
  calc
    _ = a • (q • (wp s.original Θ σ).1) := by
      rw [smul_smul]
      congr 1
      unfold a
      ring
    _ ≤ a • mixture (fun i ↦ wp (s.retained i) Θ σ) w :=
      smul_le_smul_of_nonneg_left (hdom σ) ha
    _ ≤ a • (∑ i, (wp (s.retained i) Θ σ).1) := smul_le_smul_of_nonneg_left hs ha
    _ = _ := by simp [a, mixture, uniformLaw, Finset.smul_sum]

/-- Relative domination supplies the universal additive tariff one
minus q divided by the complete menu cardinality. -/
theorem relative_universal (s : Menu Var d ι) (q : ℝ) (hq' : q ≤ 1)
    (h : RelativeCoverage s q) :
    UniversalWitness s.retained s.original uniformLaw (1-q/(Fintype.card ι : ℝ)) := by
  intro Θ σ
  let a : ℝ := q/(Fintype.card ι : ℝ)
  let E := (wp s.original Θ σ).1
  have hp : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hm : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have ha : a ≤ 1 := (div_le_one hp).2 (hq'.trans hm)
  change E ≤ mixture (fun i ↦ wp (s.retained i) Θ σ) uniformLaw + (1-a) • 1
  calc
    E = a • E + (1-a) • E := by rw [← add_smul, show a + (1-a) = 1 by ring, one_smul]
    _ ≤ _ := add_le_add (uniform_relative s q h Θ σ)
      (smul_le_smul_of_nonneg_left (wp s.original Θ σ).2.2 (sub_nonneg.mpr ha))

end ProgramMenu
