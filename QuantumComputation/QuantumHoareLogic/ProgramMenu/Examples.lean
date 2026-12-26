/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.ProgramMenu

/-! # Sharp one-dimensional program menu examples
A binary store reset has a zero-loss law for each terminal assertion, but
any one fixed law for all assertions has loss at least one half. This is
a classical-in-quantum example, not a claim of quantum advantage.
-/

@[expose] public section

open Operator ProgramMenu
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace ProgramMenu.Examples

/-- Two actually distinguishable classical stores. -/
def storeAt (i : Fin 2) : Store Unit := fun _ ↦ i.val

/-- The action whose label agrees with the observed classical store. -/
def storeAction (σ : Store Unit) : Fin 2 := if σ () = 0 then 0 else 1

theorem storeAction_at (i : Fin 2) : storeAction (storeAt i) = i := by
  fin_cases i <;> norm_num [storeAt, storeAction]

/-- A menu with complementary classical success events. -/
noncomputable def storeMenu (i : Fin 2) : CQAssertion (Store Unit) 1 :=
  fun σ ↦ if i = storeAction σ then ⊤ else ⊥

/-- A genuine normalized state on one test store (rather than the
half-mass version used by the preceding finite-test controls). -/
noncomputable def fullInput (j : Fin 2) : CQState (Store Unit) 1 :=
  pointState (storeAt j) (PartialDensityOperator.single 0 1)

theorem fullInput_trace (j : Fin 2) : (fullInput j).trace = 1 := by
  simp [fullInput, trace_pointState, PartialDensityOperator.trace_single]

/-- A one-dimensional Hermitian matrix is exactly its real trace times
the identity; hence its Loewner order is total. -/
theorem scalar_trace_form (A : HermitianMat (Fin 1) ℂ) : A = A.trace • 1 := by
  have h : (A.trace : ℂ) = A.mat 0 0 := by
    exact (HermitianMat.trace_eq_trace_rc A).trans (by simp [Matrix.trace])
  apply HermitianMat.ext
  ext i j
  fin_cases i
  fin_cases j
  simpa [HermitianMat.mat_smul, Matrix.smul_apply] using h.symm

theorem scalar_total (A B : HermitianMat (Fin 1) ℂ) : A ≤ B ∨ B ≤ A := by
  rcases le_total A.trace B.trace with h | h
  · left
    calc
      A = A.trace • 1 := scalar_trace_form A
      _ ≤ B.trace • (1 : HermitianMat (Fin 1) ℂ) :=
        smul_le_smul_of_nonneg_right h zero_le_one
      _ = B := (scalar_trace_form B).symm
  · right
    calc
      B = B.trace • 1 := scalar_trace_form B
      _ ≤ A.trace • (1 : HermitianMat (Fin 1) ℂ) :=
        smul_le_smul_of_nonneg_right h zero_le_one
      _ = A := (scalar_trace_form A).symm

/-- A retained program writes one constant binary output to the store. -/
def constantReset (i : Fin 2) : QProg Unit 1 := .assign () (fun _ ↦ i.val)

/-- The original program writes the binary class of its own input
store; this is the identity on the two representative stores. -/
def binaryReset : QProg Unit 1 :=
  .qIf (fun σ ↦ σ () = 0) (constantReset 0) (constantReset 1)

theorem constant_wp (i : Fin 2) (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp (constantReset i) Θ σ = Θ (storeAt i) := by
  rw [constantReset, wp_assign, CQAssertion.subst_apply]
  congr 1

theorem binary_wp (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp binaryReset Θ σ = if σ () = 0 then Θ (storeAt 0) else Θ (storeAt 1) := by
  rw [binaryReset, wp_qIf]
  by_cases h : σ () = 0 <;> simp [h, constant_wp]

theorem single_reset_mix (i : Fin 2) (Θ : CQAssertion (Store Unit) 1)
    (σ : Store Unit) :
    mixture (fun j ↦ wp (constantReset j) Θ σ) (Pi.single i 1) = (Θ (storeAt i)).1 := by
  simp [mixture, Pi.single_apply, Finset.sum_ite_eq', constant_wp]

/-- Every terminal effect has one zero-loss common law for all stores.
The law can depend on the terminal effect, but not on the input. -/
theorem per_terminal_zero (Θ : CQAssertion (Store Unit) 1) :
    ∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧
      StorewiseWitness (fun i ↦ wp (constantReset i) Θ) (wp binaryReset Θ) w 0 := by
  rcases scalar_total (Θ (storeAt 0)).1 (Θ (storeAt 1)).1 with h | h
  · refine ⟨Pi.single 1 1, weights_single _, fun σ ↦ ?_⟩
    rw [single_reset_mix]
    by_cases hh : σ () = 0
    · simpa [binary_wp, hh] using h
    · simp [binary_wp, hh]
  · refine ⟨Pi.single 0 1, weights_single _, fun σ ↦ ?_⟩
    rw [single_reset_mix]
    by_cases hh : σ () = 0
    · simp [binary_wp, hh]
    · simpa [binary_wp, hh] using h

/-- The original preserves each representative input's matching output
test, with acceptance one on the normalized CQ preparation. -/
theorem original_test (j : Fin 2) :
    expect (fullInput j) (wp binaryReset (storeMenu j)) = 1 := by
  rw [fullInput, expect_pointState, binary_wp]
  fin_cases j <;>
    norm_num [storeAt, storeMenu, storeAction, score, PartialDensityOperator.single,
      HermitianMat.one_inner]

/-- A constant reset succeeds on the matching output test exactly when
its chosen binary output is that test's label. -/
theorem retained_test (i j : Fin 2) :
    expect (fullInput j) (wp (constantReset i) (storeMenu j)) =
      if i = j then 1 else 0 := by
  rw [fullInput, expect_pointState, constant_wp]
  unfold storeMenu
  rw [storeAction_at]
  by_cases h : i = j
  · subst i
    simp [score, PartialDensityOperator.single, HermitianMat.one_inner]
  · simp [h, Ne.symm h, score]

/-- Any single prior valid for every terminal effect must lose at least
one half: the two normalized matching output tests force w(j)+δ≥1. -/
theorem universal_lower (w : Fin 2 → ℝ) (hw : w ∈ weights (Fin 2)) (δ : ℝ)
    (h : UniversalWitness constantReset binaryReset w δ) : 1/2 ≤ δ := by
  have hh (j : Fin 2) : 1 ≤ w j + δ := by
    have ht := weighted_loss (fun i ↦ wp (constantReset i) (storeMenu j))
      (wp binaryReset (storeMenu j)) w hw.1 hw.2 δ (h (storeMenu j)) (fullInput j)
    rw [original_test, fullInput_trace] at ht
    simpa [retained_test, mul_ite, Finset.sum_ite_eq'] using ht
  have hs : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.2
  linarith only [hh 0, hh 1, hs]

/-- The universal conversion theorem is sharp on this actual menu. -/
theorem binary_uniform_upper :
    UniversalWitness constantReset binaryReset uniformLaw (1/2) := by
  have h := uniform_conversion constantReset binaryReset 0 per_terminal_zero
  norm_num [tariff] at h
  exact h

/-- Relative coverage of the native reset menu at factor one. -/
theorem binary_relative :
    RelativeCoverage (⟨binaryReset, constantReset⟩ : Menu Unit 1 (Fin 2)) 1 := by
  intro Θ
  obtain ⟨w, hw, hdom⟩ := per_terminal_zero Θ
  exact ⟨w, hw, fun σ ↦ by simpa using hdom σ⟩

/-- A native two-stage relative client with two distinct retained choices
per stage. The uniform path law has tolerance at most three quarters. -/
theorem binary_pair_uniform :
    UniversalWitness
      (pairProgram (⟨binaryReset, constantReset⟩ : Menu Unit 1 (Fin 2))
        (⟨binaryReset, constantReset⟩ : Menu Unit 1 (Fin 2)))
      (.qSeq binaryReset binaryReset) uniformLaw (3/4) := by
  let s : Menu Unit 1 (Fin 2) := ⟨binaryReset, constantReset⟩
  have h := pair_relative s s 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) binary_relative binary_relative
  have hu := relative_universal (composeMenu s s) (1*1) (by norm_num) h
  norm_num [composeMenu, s, Fintype.card_prod] at hu
  exact hu

end ProgramMenu.Examples
