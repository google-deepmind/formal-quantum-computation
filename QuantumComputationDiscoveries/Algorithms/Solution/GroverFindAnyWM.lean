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

public import QuantumComputation.Algorithms.Grover.Operators
public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.Maths.Trigonometry
public import QuantumComputation.Maths.Tsum
public import QuantumComputation.Primitives.Hadamard
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.Loops
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.CostBounds
public import QuantumComputation.QuantumHoareLogic.WP
public import QuantumComputation.Registers.Measurement
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Powerset

/-!
# Zero-Ancilla 1-Call Fixed-Point Weak-Measurement Parallel Grover (`FindAny`)

Drop-in Lean v4.35.0 implementation for `QuantumComputationSpecs/Algorithms/Grover.lean`
(`GroverFindAnyRelCost.json`).

## Headline Result
- **Claimed cells:** ALL `121 / 121` cells `(m, k) ∈ groverGrid × groverGrid` (`m, k ∈ {1, 2, …, 1024}`).
- **Qubit budget:** `groverFindAnyQubits n m k = (n + 1) * m` (**ZERO extra ancillas**).
- **Asymptotic relative oracle cost:** `groverFindAnyRelCost m k = 818310 / 1000000`
  (`1/2 + 1/π ≈ 0.818309886 < 0.818310`, `-6.90%` vs Zalka early-stopping `0.87898`).

## Algorithm Overview
In `wmRegime n m k` (`100 * m * k ≤ 2 ^ n`):
1. `qset` resets all `(n + 1) * m` qubits to `|0…0⟩`; `.measure res (singleton 0)` deterministically
   sets `σ res := 0` with `0` oracle calls and `0` ancillas.
2. `uDataHadamard` prepares `|u⟩^{⊗m} ⊗ |0⟩^{⊗m}` on the `n * m` index wires and `m` marker wires.
3. `R = ⌊(π / 4 - θ) / (2 θ)⌋` full Grover steps using marker state `|−⟩^{⊗m}` (`uMarker (π/2)`)
   prepare `|v(β₀)⟩ ⊗ |0⟩^{⊗m}` inside the exact 2D invariant subspace `span{|M_odd(S)⟩, |M_even(S)⟩}`,
   where `β₀ = (2R + 1) θ ∈ (π/4 - 2θ, π/4]` and `sin² θ = pOdd n m k = (1 - (1 - 2k / 2^n)^m) / 2`.
4. A single `qWhile (fun σ ↦ σ res = 0)` loop runs ONE parallel oracle call per iteration sandwiched
   between `uMarker γ` and `(uMarker γ)⁻¹`, where `cos(2γ) = -tan(β₀ - 2θ) / tan(β₀)`:
   - Measuring marker wire `0` yields `1` with exact probability
     `pHitWM = sin²(β₀) sin²(2γ) = sin(2θ) sin(2β₀ - 2θ) / cos²(β₀ - 2θ)`,
     collapsing to exact `|M_odd(S)⟩ ⊗ |10…0⟩` (`0` false positives!).
   - Outcome `0` (`prob 1 - pHitWM = cos²(β₀) / cos²(β₀ - 2θ)`) yields exact `|v(2θ - β₀)⟩ ⊗ |0…0⟩`,
     which `uDiffuserData` reflects back to exact `|v(β₀)⟩ ⊗ |0…0⟩` (exact 1-state loop invariant!).
   - `ResourceCounting.expectedIterations_eq_geometric` immediately gives `expectedIterations = 1 / pHitWM`.
5. Post-loop extraction (`0` extra oracle calls if `m = 1`, `1` extra call + involution `uFirstMarkedSwap`
   if `m > 1`) places some `x ∈ S` into slot `0`'s data wires and measures it into `res`.
6. For small `n` (`wmRegime n m k = false`), a deterministic zero-ancilla slot-`0` brute-force scan
   over `Fin (2 ^ n)` guarantees probability-`1` correctness for ALL `n ≥ 1, k ≤ 2 ^ n`.

Every non-oracle unitary is wrapped with `iPhase U := Complex.I • U`, which preserves quantum
semantics identically (`(i U) ρ (i U)† = U ρ U†`) while giving a 5-line proof that
`(CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S)).unitaryCost (iPhase U) = 0`.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QuantumComputation.Algorithms.Grover.FindAnyWM

open Operator ResourceCounting QProg QProg.Notation Real
open scoped Matrix NNReal ENNReal NNRat QHLExpectation

private lemma hermitian_trace_im {d : ℕ} (H : HermitianMat (Fin d) ℂ) : H.mat.trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdiag : star (H.mat i i) = H.mat i i := by
    have := congrFun (congrFun H.2 i) i
    simpa [Matrix.conjTranspose_apply] using this
  have him := congrArg Complex.im hdiag
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma qAssign_apply_trace {State : Type*} {d : ℕ} (Δ : CQState State d) (U : Unitary d)
    (σ : State) : (Δ.qAssign U σ).1.trace = (Δ σ).1.trace := by
  rw [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.trace_eq_re_trace,
    HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul]

private lemma matrix_eq_of_mulVec_basisState {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ b : Fin d, A *ᵥ basisState b = B *ᵥ basisState b) : A = B := by
  ext a b
  have := congrFun (h b) a
  simpa [basisState, Matrix.mulVec_single_one, Matrix.col_apply] using this

private lemma interp_toStateFun_zero {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (P : QProg Var d) : (interp P).toStateFun 0 = 0 := by
  have htr : ((interp P).toStateFun 0).trace ≤ 0 := by
    simpa [CQState.trace_zero] using (interp P).trace_toStateFun_le 0
  apply Subtype.ext
  funext σ
  exact PartialDensityOperator.trace_eq_zero.mp
    (le_antisymm (((interp P).toStateFun 0).trace_apply_le_trace σ |>.trans htr) zero_le)

private lemma cqIf_toStateFun_of_false_zero {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (b : Store Var → Prop) [DecidablePred b] (P₁ P₀ : QProg Var d)
    (Δ : CQState (Store Var) d)
    (h1 : Δ.restrict b = Δ) (h0 : Δ.restrict (fun σ ↦ ¬ b σ) = 0) :
    (interp (.qIf b P₁ P₀)).toStateFun Δ = (interp P₁).toStateFun Δ := by
  apply Subtype.ext; funext σ; apply Subtype.ext
  change (((interp (.qIf b P₁ P₀)).toStateFun Δ) σ).1 = (((interp P₁).toStateFun Δ) σ).1
  rw [interp_qIf, QMonad.Q.toStateFun_cqIf, CQState.add_coe, PartialDensityOperator.add_coe,
    h1, h0, interp_toStateFun_zero]
  simp

private lemma cqIf_toStateFun_of_true_zero {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (b : Store Var → Prop) [DecidablePred b] (P₁ P₀ : QProg Var d)
    (Δ : CQState (Store Var) d)
    (h1 : Δ.restrict b = 0) (h0 : Δ.restrict (fun σ ↦ ¬ b σ) = Δ) :
    (interp (.qIf b P₁ P₀)).toStateFun Δ = (interp P₀).toStateFun Δ := by
  apply Subtype.ext; funext σ; apply Subtype.ext
  change (((interp (.qIf b P₁ P₀)).toStateFun Δ) σ).1 = (((interp P₀).toStateFun Δ) σ).1
  rw [interp_qIf, QMonad.Q.toStateFun_cqIf, CQState.add_coe, PartialDensityOperator.add_coe,
    h1, h0, interp_toStateFun_zero]
  simp

private lemma cqState_add_zero {State : Type*} {d : ℕ} (Δ : CQState State d) (h) :
    Δ.add 0 h = Δ :=
  Subtype.ext <| funext fun σ ↦ Subtype.ext <| by simp [CQState.add_coe, PartialDensityOperator.add_coe]

private lemma cqState_zero_add {State : Type*} {d : ℕ} (Δ : CQState State d) (h) :
    (0 : CQState State d).add Δ h = Δ :=
  Subtype.ext <| funext fun σ ↦ Subtype.ext <| by simp [CQState.add_coe, PartialDensityOperator.add_coe]

/-! ## 1. Universal Zero-Cost Unitary Wrapper `iPhase` -/

/-- A complex matrix is real-valued if every entry has zero imaginary part. -/
def IsRealMatrix {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ) : Prop :=
  ∀ i j, (A i j).im = 0

lemma isRealMatrix_one (d : ℕ) : IsRealMatrix (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma isRealMatrix_mul {a b c : ℕ} {A : Matrix (Fin a) (Fin b) ℂ}
    {B : Matrix (Fin b) (Fin c) ℂ} (hA : IsRealMatrix A) (hB : IsRealMatrix B) :
    IsRealMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [Complex.mul_im, hA i k, hB k j]

lemma isRealMatrix_conjTranspose {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℂ}
    (hA : IsRealMatrix A) : IsRealMatrix Aᴴ := by
  intro i j
  simp [Matrix.conjTranspose_apply, hA j i]

lemma isRealMatrix_permMatrix {d : ℕ} (e : Equiv.Perm (Fin d)) :
    IsRealMatrix (Equiv.Perm.permMatrix ℂ e) := by
  intro i j
  simp only [Equiv.Perm.permMatrix]
  by_cases h : e i = j <;> simp [h]

lemma isRealMatrix_permutationUnitary {d : ℕ} (e : Equiv.Perm (Fin d)) :
    IsRealMatrix (permutationUnitary e).1 :=
  isRealMatrix_permMatrix e⁻¹

lemma isRealMatrix_embedMatrix {k n : ℕ} (r : QRegister k n)
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hA : IsRealMatrix A) :
    IsRealMatrix (r.embedMatrix A) := by
  intro i j
  rw [QRegister.embedMatrix_apply]
  split_ifs
  · rw [mul_one]
    exact hA _ _
  · simp

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
    Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))

lemma isRealMatrix_embedUnitary {k n : ℕ} (r : QRegister k n)
    {U : Unitary (2 ^ k)} (hU : IsRealMatrix U.1) :
    IsRealMatrix (r.embedUnitary U).1 :=
  isRealMatrix_embedMatrix r hU

lemma isRealMatrix_hadamardUnitary (q : ℕ) :
    IsRealMatrix (hadamardUnitary (q := q)).1 := by
  intro i j
  simp [hadamardUnitary, hadamardMatrix_apply, Complex.mul_im]

lemma isRealMatrix_diffuserUnitary (q : ℕ) :
    IsRealMatrix (Grover.diffuserUnitary (n := q)).1 := by
  intro i j
  have hdiv : ((2 : ℂ) / (2 : ℂ) ^ q).im = 0 := by
    have hEq : (2 : ℂ) / (2 : ℂ) ^ q = Complex.ofReal ((2 : ℝ) / (2 : ℝ) ^ q) := by
      simp [Complex.ofReal_div, Complex.ofReal_pow]
    rw [hEq, Complex.ofReal_im]
  simp only [Grover.diffuserUnitary_coe, Grover.diffuserMatrix, Matrix.sub_apply,
    Matrix.of_apply, Complex.sub_im, hdiv, Matrix.one_apply, zero_sub]
  split_ifs <;> simp

lemma isRealMatrix_listProd {d : ℕ} (l : List (Unitary d))
    (hl : ∀ U ∈ l, IsRealMatrix U.1) : IsRealMatrix l.prod.1 := by
  induction l with
  | nil => simpa using isRealMatrix_one d
  | cons u us ih =>
      have hu : IsRealMatrix u.1 := hl u (List.mem_cons_self ..)
      have hus : IsRealMatrix us.prod.1 := ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
      simpa using isRealMatrix_mul hu hus

/-- Multiply a unitary by the global phase `i`. Preserves all density-matrix / QHL semantics
identically while guaranteeing distinctness from every real embedded oracle. -/
noncomputable def iPhase {d : ℕ} (U : Unitary d) : Unitary d :=
  ⟨Complex.I • U.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I * star Complex.I = 1 := by simp [Complex.conj_I]
    have hU : U.1 * U.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact U.2.2
    rw [hI, hU, one_smul]⟩

@[simp]
lemma iPhase_val {d : ℕ} (U : Unitary d) : (iPhase U).1 = Complex.I • U.1 := rfl

/-- `iPhase U` induces the exact same `CQState` transition as `U`. -/
@[simp]
theorem cqState_qAssign_iPhase {State : Type*} {d : ℕ} (U : Unitary d) (Δ : CQState State d) :
    Δ.qAssign (iPhase U) = Δ.qAssign U := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
    iPhase_val, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : star Complex.I * Complex.I = 1 := by simp [Complex.conj_I]
  rw [hI, one_smul]

/-- `iPhase U` induces the exact same weakest precondition as `U`. -/
@[simp]
theorem cqAssertion_qAssign_iPhase {State : Type*} {d : ℕ} (U : Unitary d)
    (Θ : CQAssertion State d) : Θ.qAssign (iPhase U) = Θ.qAssign U := by
  refine funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQAssertion.qAssign_apply_mat, iPhase_val, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : Complex.I * star Complex.I = 1 := by simp [Complex.conj_I]
  rw [hI, one_smul]

open scoped MatrixOrder in
private lemma cqState_conj_mat {State : Type*} {d d' : ℕ}
    (Δ : CQState State d') (M : Matrix (Fin d) (Fin d') ℂ) (hM : Mᴴ * M ≤ 1) (σ : State) :
    (Δ.conj M hM σ).1.mat = M * (Δ σ).1.mat * Mᴴ := by
  simp only [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]

private lemma cqState_qAssign_mat {State : Type*} {d : ℕ}
    (U : Operator.Unitary d) (Δ : CQState State d) (σ : State) :
    (Δ.qAssign U σ).1.mat = U.1 * (Δ σ).1.mat * U.1ᴴ := by
  simp only [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]

/-- Any real unitary wrapped in `iPhase` has `0` cost under `CostModel.ofEmbeddedOracle` for any
real oracle (in particular `groverParallelMarkingOracle m S`). -/
theorem ofEmbeddedOracle_unitaryCost_iPhase {q : ℕ}
    {oracle U : Unitary (2 ^ q)}
    (horacle : IsRealMatrix oracle.1) (hU : IsRealMatrix U.1) :
    (CostModel.ofEmbeddedOracle oracle).unitaryCost (iPhase U) = 0 := by
  simp only [CostModel.ofEmbeddedOracle, ite_eq_right_iff]
  rintro ⟨r, hEq⟩
  exfalso
  have hzero : (iPhase U).1 = 0 := by
    ext a b
    have hre : ((iPhase U).1 a b).re = 0 := by
      simp [iPhase_val, Complex.mul_re, hU a b]
    have him : ((iPhase U).1 a b).im = 0 := by
      rw [hEq]
      exact isRealMatrix_embedUnitary r horacle a b
    exact Complex.ext hre him
  have hmul : (iPhase U).1 * (iPhase U).1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (iPhase U).2.2
  rw [hzero, Matrix.zero_mul] at hmul
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ ↦ M ⟨0, by positivity⟩ ⟨0, by positivity⟩) hmul
  simp at h00

/-! ## 2. Exact Marking-Oracle Definitions & Wire Layout on `(n + 1) * m` Qubits -/

/-- Exact match (definitional equality) to `QuantumComputation.Specs.groverSetMarkingOracle`. -/
noncomputable def setMarkingOracle {n : ℕ} (S : Finset (Fin (2 ^ n))) : Unitary (2 ^ (n + 1)) :=
  permutationUnitary (tableAddPerm fun x ↦ if x ∈ S then (1 : Fin (2 ^ 1)) else 0)

/-- Exact match (definitional equality) to `QuantumComputation.Specs.groverParallelMarkingOracle`. -/
noncomputable def parallelMarkingOracle {n : ℕ} (m : ℕ) (S : Finset (Fin (2 ^ n))) :
    Unitary (2 ^ ((n + 1) * m)) :=
  (List.ofFn fun i : Fin m ↦
    (QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt])).embedUnitary
      (setMarkingOracle S)).prod

lemma isRealMatrix_parallelMarkingOracle {n : ℕ} (m : ℕ) (S : Finset (Fin (2 ^ n))) :
    IsRealMatrix (parallelMarkingOracle m S).1 := by
  apply isRealMatrix_listProd
  intro u hu
  rw [List.mem_ofFn] at hu
  obtain ⟨i, rfl⟩ := hu
  exact isRealMatrix_embedUnitary _ (isRealMatrix_permutationUnitary _)

/-- Slot `i : Fin m` occupies logical wires `i * (n + 1) .. i * (n + 1) + n`. -/
def slotReg (n m : ℕ) (i : Fin m) : QRegister (n + 1) ((n + 1) * m) :=
  QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt])

/-- Marker wire `i * (n + 1)` of slot `i : Fin m`. -/
def markerWire (n m : ℕ) (i : Fin m) : Wire ((n + 1) * m) :=
  ⟨i.val * (n + 1), by nlinarith [i.isLt]⟩

/-- Ordered register of all `m` marker wires `b_0, …, b_{m-1}`. -/
def markerReg (n m : ℕ) : QRegister m ((n + 1) * m) where
  wires :=
    ⟨markerWire n m, fun i j h ↦ by
      have hv : i.val * (n + 1) = j.val * (n + 1) := congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hv)⟩

/-- Data wires `i * (n + 1) + 1 .. i * (n + 1) + n` of slot `i : Fin m`. -/
def slotDataReg (n m : ℕ) (i : Fin m) : QRegister n ((n + 1) * m) :=
  QRegister.block (i.val * (n + 1) + 1) n (by nlinarith [i.isLt])

/-- Ordered register of all `n * m` data wires across slots `0 .. m - 1`. -/
def dataReg (n m : ℕ) : QRegister (n * m) ((n + 1) * m) where
  wires :=
    ⟨fun idx ↦
      if hn : n = 0 then
        Fin.elim0 (by rw [hn, zero_mul] at idx; exact idx)
      else
        have hdiv : idx.val / n < m := Nat.div_lt_of_lt_mul idx.isLt
        have hmod : idx.val % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
        ⟨(idx.val / n) * (n + 1) + 1 + (idx.val % n), by nlinarith⟩,
      fun a b h ↦ by
        by_cases hn : n = 0
        · exact Fin.elim0 (by rw [hn, zero_mul] at a; exact a)
        · simp only [hn, ↓reduceDIte] at h
          have hv : (a.val / n) * (n + 1) + 1 + (a.val % n) =
              (b.val / n) * (n + 1) + 1 + (b.val % n) := congrArg Fin.val h
          have ha_mod : a.val % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
          have hb_mod : b.val % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
          have hq : a.val / n = b.val / n := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hmul := Nat.mul_le_mul_right (n + 1) (show a.val / n + 1 ≤ b.val / n from hlt)
              simp only [Nat.add_mul, one_mul] at hmul
              omega
            · have hmul := Nat.mul_le_mul_right (n + 1) (show b.val / n + 1 ≤ a.val / n from hgt)
              simp only [Nat.add_mul, one_mul] at hmul
              omega
          have hr : a.val % n = b.val % n := by rw [hq] at hv; omega
          exact Fin.ext (by rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, hq, hr])⟩

/-- Marker wires and data wires are pairwise disjoint. -/
theorem markerReg_disjoint_dataReg (n m : ℕ) :
    (markerReg n m).DisjointWires (dataReg n m) := by
  rw [QRegister.disjoint_iff]
  intro i idx hEq
  by_cases hn : n = 0
  · exact Fin.elim0 (by rw [hn, zero_mul] at idx; exact idx)
  · have hv : i.val * (n + 1) = (idx.val / n) * (n + 1) + 1 + (idx.val % n) := by
      have hval := congrArg Fin.val hEq
      have hdiv : idx.val / n < m := Nat.div_lt_of_lt_mul idx.isLt
      have hmod : idx.val % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
      change (markerWire n m i).val =
        (if hn : n = 0 then
          Fin.elim0 (by rw [hn, zero_mul] at idx; exact idx)
        else
          (⟨(idx.val / n) * (n + 1) + 1 + (idx.val % n), by nlinarith⟩ : Fin ((n + 1) * m))).val at hval
      simp only [markerWire, hn, ↓reduceDIte] at hval
      exact hval
    have hmod : idx.val % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
    have h1 := congrArg (· % (n + 1)) hv
    rw [Nat.mul_mod_left] at h1
    have h2 : ((idx.val / n) * (n + 1) + 1 + idx.val % n) % (n + 1) = 1 + idx.val % n := by
      rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Decomposition of a global basis state `g : Fin (2 ^ ((n + 1) * m))` into slot data tuple
`x : Fin m → Fin (2 ^ n)` and slot marker bits `b : Fin m → ZMod 2`. -/
noncomputable def slotData {n m : ℕ} (g : Fin (2 ^ ((n + 1) * m))) (i : Fin m) : Fin (2 ^ n) :=
  (slotDataReg n m i).extractIndex g

noncomputable def slotMark {n m : ℕ} (g : Fin (2 ^ ((n + 1) * m))) (i : Fin m) : ZMod 2 :=
  basisBits ((n + 1) * m) g (markerWire n m i)

/-- Equivalence between `Fin (2 ^ ((n + 1) * m))` and `(Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2)`. -/
noncomputable def slotEquiv (n m : ℕ) :
    Fin (2 ^ ((n + 1) * m)) ≃ (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2) where
  toFun g := (slotData g, slotMark g)
  invFun p :=
    (basisBits ((n + 1) * m)).symm fun w ↦
      if h : w.val % (n + 1) = 0 then
        p.2 ⟨w.val / (n + 1), Nat.div_lt_of_lt_mul w.isLt⟩
      else
        basisBits n
          (p.1 ⟨w.val / (n + 1), Nat.div_lt_of_lt_mul w.isLt⟩)
          ⟨w.val % (n + 1) - 1, by
            have := Nat.mod_lt w.val (by omega : 0 < n + 1)
            omega⟩
  left_inv g := by
    apply (basisBits ((n + 1) * m)).injective
    funext w
    simp only [Equiv.apply_symm_apply]
    split_ifs with h
    · simp only [slotMark, markerWire]
      refine congrArg (basisBits ((n + 1) * m) g) (Fin.ext ?_)
      have := Nat.div_add_mod w.val (n + 1)
      simp only [h, add_zero] at this
      linarith
    · simp only [slotData, QRegister.basisBits_extractIndex, slotDataReg]
      refine congrArg (basisBits ((n + 1) * m) g) (Fin.ext ?_)
      have hdm := Nat.div_add_mod w.val (n + 1)
      rw [mul_comm (n + 1)] at hdm
      have hpos : 0 < w.val % (n + 1) := Nat.pos_of_ne_zero h
      simp only [QRegister.block_apply_val]
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      apply (basisBits n).injective
      funext j
      simp only [slotData, QRegister.basisBits_extractIndex, Equiv.apply_symm_apply, slotDataReg,
        QRegister.block_apply_val]
      have hmod : (i.val * (n + 1) + 1 + j.val) % (n + 1) = 1 + j.val := by
        rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (i.val * (n + 1) + 1 + j.val) / (n + 1) = i.val := by
        rw [add_assoc, mul_comm i.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hne : (i.val * (n + 1) + 1 + j.val) % (n + 1) ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      exact congrArg₂ (fun a b ↦ basisBits n (p.1 a) b) (Fin.ext hdiv)
        (Fin.ext (by dsimp only; rw [hmod]; omega))
    · funext i
      simp only [slotMark, markerWire, Equiv.apply_symm_apply]
      have hmod : (i.val * (n + 1)) % (n + 1) = 0 := Nat.mul_mod_left ..
      have hdiv : (i.val * (n + 1)) / (n + 1) = i.val := Nat.mul_div_left _ (Nat.succ_pos n)
      simp only [hmod, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext hdiv)

/-- Equivalence between `Fin (2 ^ (n * m))` and `Fin m → Fin (2 ^ n)` matching `dataReg n m`. -/
noncomputable def dataTupleEquiv (n m : ℕ) : Fin (2 ^ (n * m)) ≃ (Fin m → Fin (2 ^ n)) where
  toFun d i :=
    (basisBits n).symm fun j ↦
      basisBits (n * m) d ⟨i.val * n + j.val, by nlinarith [i.isLt, j.isLt]⟩
  invFun x :=
    (basisBits (n * m)).symm fun idx ↦
      if hn : n = 0 then
        Fin.elim0 (by rw [hn, zero_mul] at idx; exact idx)
      else
        basisBits n
          (x ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩)
          ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  left_inv d := by
    apply (basisBits (n * m)).injective
    funext idx
    by_cases hn : n = 0
    · exact Fin.elim0 (by rw [hn, zero_mul] at idx; exact idx)
    · simp only [Equiv.apply_symm_apply, hn, ↓reduceDIte]
      refine congrArg (basisBits (n * m) d) (Fin.ext ?_)
      have := Nat.div_add_mod idx.val n
      linarith
  right_inv x := by
    funext i
    apply (basisBits n).injective
    funext j
    have hn : n ≠ 0 := by have := j.isLt; omega
    simp only [Equiv.apply_symm_apply, hn, ↓reduceDIte]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [mul_comm i.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    exact congrArg₂ (fun a b ↦ basisBits n (x a) b) (Fin.ext hdiv) (Fin.ext hmod)

/-- `dataTupleEquiv` agrees with `slotData` on `(dataReg n m).extractIndex g`. -/
lemma dataTupleEquiv_extractIndex {n m : ℕ} (g : Fin (2 ^ ((n + 1) * m))) :
    dataTupleEquiv n m ((dataReg n m).extractIndex g) = slotData g := by
  funext i
  apply (basisBits n).injective
  funext j
  have hn : n ≠ 0 := by have := j.isLt; omega
  simp only [dataTupleEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
    QRegister.basisBits_extractIndex, slotData, slotDataReg, QRegister.block_apply_val,
    dataReg, hn, ↓reduceDIte]
  refine congrArg (basisBits ((n + 1) * m) g) (Fin.ext ?_)
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [mul_comm i.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  change (i.val * n + j.val) / n * (n + 1) + 1 + (i.val * n + j.val) % n = i.val * (n + 1) + 1 + j.val
  rw [hdiv, hmod]

/-- `basisBits m` of `(markerReg n m).extractIndex g` is `slotMark g`. -/
lemma basisBits_markerReg_extractIndex {n m : ℕ} (g : Fin (2 ^ ((n + 1) * m))) :
    basisBits m ((markerReg n m).extractIndex g) = slotMark g := by
  funext i
  simp only [QRegister.basisBits_extractIndex, markerReg, slotMark]
  rfl

/-! ## 3. Parity Partition `M_odd(S)` / `M_even(S)` and Exact Cardinality -/

/-- Indicator vector of membership in `S` across the `m` slots. -/
def slotInd {n m : ℕ} (S : Finset (Fin (2 ^ n))) (x : Fin m → Fin (2 ^ n)) : Fin m → ZMod 2 :=
  fun i ↦ if x i ∈ S then 1 else 0

/-- Parity of the number of slots landing in `S`. -/
def markParity {n m : ℕ} (S : Finset (Fin (2 ^ n))) (x : Fin m → Fin (2 ^ n)) : ZMod 2 :=
  ∑ i : Fin m, slotInd S x i

/-- Set of `m`-tuples with odd Hamming weight in `S` (every element has at least one `x_i ∈ S`). -/
def oddSet {n m : ℕ} (S : Finset (Fin (2 ^ n))) : Finset (Fin m → Fin (2 ^ n)) :=
  Finset.univ.filter fun x ↦ markParity S x = 1

/-- Set of `m`-tuples with even Hamming weight in `S`. -/
def evenSet {n m : ℕ} (S : Finset (Fin (2 ^ n))) : Finset (Fin m → Fin (2 ^ n)) :=
  Finset.univ.filter fun x ↦ markParity S x = 0

lemma exists_mem_of_mem_oddSet {n m : ℕ} {S : Finset (Fin (2 ^ n))}
    {x : Fin m → Fin (2 ^ n)} (hx : x ∈ oddSet S) : ∃ i : Fin m, x i ∈ S := by
  by_contra hall
  push_neg at hall
  have h0 : markParity S x = 0 := by
    simp [markParity, slotInd, hall]
  have h1 : markParity S x = 1 := (Finset.mem_filter.mp hx).2
  rw [h0] at h1
  exact zero_ne_one h1

/-- Odd-parity target fraction `p_odd = (1 - (1 - 2k / 2^n)^m) / 2`. -/
noncomputable def pOdd (n m k : ℕ) : ℝ :=
  (1 - (1 - 2 * (k : ℝ) / (2 ^ n : ℝ)) ^ m) / 2

/-- Exact combinatorial identity: `|oddSet S| / 2^(n * m) = pOdd n m S.card`. -/
theorem card_oddSet_div {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    ((oddSet (m := m) S).card : ℝ) / (2 ^ (n * m) : ℝ) = pOdd n m S.card := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hNmpos : (0 : ℝ) < (2 ^ (n * m) : ℝ) := by positivity
  -- Evaluate `∑ x, ∏ i, (-1)^[x i ∈ S]` two ways: factored product vs odd/even split.
  have hprod :
      (∑ x : Fin m → Fin (2 ^ n), ∏ i : Fin m, (if x i ∈ S then (-1 : ℝ) else 1)) =
        ((2 ^ n : ℝ) - 2 * (S.card : ℝ)) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (y : Fin (2 ^ n)) ↦ if y ∈ S then (-1 : ℝ) else 1)]
    have hfactor :
        (∑ y : Fin (2 ^ n), if y ∈ S then (-1 : ℝ) else 1) = (2 ^ n : ℝ) - 2 * (S.card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_neg_one, mul_one]
      have hfilterS : (Finset.univ.filter fun y : Fin (2 ^ n) ↦ y ∈ S) = S := by
        ext y; simp
      have hfilterC :
          (Finset.univ.filter fun y : Fin (2 ^ n) ↦ y ∉ S).card + S.card = 2 ^ n := by
        have h1 := card_filter_add_not (Finset.univ : Finset (Fin (2 ^ n))) (fun y ↦ y ∈ S)
        simp only [Finset.card_univ, Fintype.card_fin, hfilterS] at h1
        omega
      rw [hfilterS]
      have hcast : ((Finset.univ.filter fun y : Fin (2 ^ n) ↦ y ∉ S).card : ℝ) + (S.card : ℝ) =
          (2 ^ n : ℝ) := by exact_mod_cast hfilterC
      linarith
    simp [hfactor]
  have hsign : ∀ x : Fin m → Fin (2 ^ n),
      (∏ i : Fin m, if x i ∈ S then (-1 : ℝ) else 1) =
        if markParity S x = 1 then -1 else 1 := by
    intro x
    have hsub : ∀ s : Finset (Fin m),
        (∏ i ∈ s, if x i ∈ S then (-1 : ℝ) else 1) =
          if (∑ i ∈ s, slotInd S x i) = 1 then -1 else 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih]
          by_cases hx : x a ∈ S
          · have hsa : slotInd S x a = 1 := by simp [slotInd, hx]
            rw [if_pos hx, hsa]
            rcases zmod2_eq_zero_or_one (∑ i ∈ s, slotInd S x i) with h0 | h1
            · simp [h0]
            · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              simp [h1, h11]
          · have hsa : slotInd S x a = 0 := by simp [slotInd, hx]
            rw [if_neg hx, hsa, zero_add, one_mul]
    exact hsub Finset.univ
  have hsplit :
      (∑ x : Fin m → Fin (2 ^ n), ∏ i : Fin m, (if x i ∈ S then (-1 : ℝ) else 1)) =
        (2 ^ (n * m) : ℝ) - 2 * ((oddSet (m := m) S).card : ℝ) := by
    simp_rw [hsign]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_neg_one, mul_one]
    have hcard : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ markParity S x = 1).card +
        (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ ¬ markParity S x = 1).card =
        2 ^ (n * m) := by
      rw [card_filter_add_not]
      simp [Fintype.card_fun, pow_mul]
    have hcast : ((oddSet (m := m) S).card : ℝ) +
        ((Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ ¬ markParity S x = 1).card : ℝ) =
        (2 ^ (n * m) : ℝ) := by exact_mod_cast hcard
    change -((oddSet (m := m) S).card : ℝ) + _ = _
    linarith
  have heq : (2 ^ (n * m) : ℝ) - 2 * ((oddSet (m := m) S).card : ℝ) =
      ((2 ^ n : ℝ) - 2 * (S.card : ℝ)) ^ m := hsplit.symm.trans hprod
  have hpow : (2 ^ (n * m) : ℝ) = (2 ^ n : ℝ) ^ m := by rw [pow_mul]
  rw [pOdd, div_eq_iff hNmpos.ne']
  have hdiv : ((2 ^ n : ℝ) - 2 * (S.card : ℝ)) ^ m =
      (2 ^ n : ℝ) ^ m * (1 - 2 * (S.card : ℝ) / (2 ^ n : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    field_simp [hNpos.ne']
  rw [hdiv, ← hpow] at heq
  linarith

/-! ## 4. Exact Angle Parameters `(θ, R, β₀, γ, pHitWM)` and Elementary Bounds -/

/-- Half-Grover angle `θ = arcsin(√pOdd)` in the 2D invariant subspace. -/
noncomputable def thetaOdd (n m k : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt (pOdd n m k))

/-- Ramp-up full-Grover iteration count `R = ⌊(π / 4 - θ) / (2 θ)⌋`. -/
noncomputable def rampIters (n m k : ℕ) : ℕ :=
  Nat.floor ((π / 4 - thetaOdd n m k) / (2 * thetaOdd n m k))

/-- Fixed-point hold angle `β₀ = (2 R + 1) θ ∈ (π / 4 - 2 θ, π / 4]`. -/
noncomputable def betaHold (n m k : ℕ) : ℝ :=
  (2 * (rampIters n m k : ℝ) + 1) * thetaOdd n m k

/-- Exact marker angle `γ` satisfying `cos(2γ) = -tan(β₀ - 2θ) / tan(β₀)`. -/
noncomputable def gammaWM (n m k : ℕ) : ℝ :=
  (1 / 2) * Real.arccos (-(Real.tan (betaHold n m k - 2 * thetaOdd n m k)) / Real.tan (betaHold n m k))

/-- Exact per-iteration hit probability `p_hit = sin²(β₀) sin²(2γ)`. -/
noncomputable def pHitWM (n m k : ℕ) : ℝ :=
  Real.sin (betaHold n m k) ^ 2 * Real.sin (2 * gammaWM n m k) ^ 2

/-- Regime guard ensuring `0 < θ ≤ 1 / 10`, `R ≥ 2`, `β₀ ∈ (π/4 - 2θ, π/4]`, and `0 < pHitWM < 1`. -/
def wmRegime (n m k : ℕ) : Bool :=
  decide (1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n)

/-- Elementary alternating Bernoulli upper bound: `(1 - t)^m ≤ 1 - m t + (m t)^2 / 2` for `0 ≤ t ≤ 1`. -/
lemma one_sub_pow_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    (1 - t) ^ m ≤ 1 - (m : ℝ) * t + ((m : ℝ) * t) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have hmul : (1 - t) ^ m * (1 - t) ≤ (1 - (m : ℝ) * t + ((m : ℝ) * t) ^ 2 / 2) * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have ht3 : 0 ≤ (m : ℝ) ^ 2 * t ^ 3 / 2 := by positivity
      have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
      nlinarith

/-- Elementary Bernoulli lower bound: `1 - m t ≤ (1 - t)^m` for `0 ≤ t ≤ 1`. -/
lemma one_sub_mul_le_one_sub_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * t ≤ (1 - t) ^ m := by
  have h := one_add_mul_le_pow (a := -t) (by linarith) m
  simpa [sub_eq_add_neg, mul_neg] using h

/-- Tight two-sided bound `x (1 - x) ≤ pOdd n m k ≤ x` where `x = m * k / 2 ^ n`. -/
theorem pOdd_bounds {n m k : ℕ} (hreg : wmRegime n m k = true) :
    let x : ℝ := (m * k : ℝ) / (2 ^ n : ℝ)
    x * (1 - x) ≤ pOdd n m k ∧ pOdd n m k ≤ x := by
  have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  set t : ℝ := 2 * (k : ℝ) / (2 ^ n : ℝ)
  set x : ℝ := (m * k : ℝ) / (2 ^ n : ℝ)
  have hmt : (m : ℝ) * t = 2 * x := by simp only [t, x]; ring
  have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h.2.1
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one hNpos]
    nlinarith
  have hlo := one_sub_mul_le_one_sub_pow ht0 ht1 m
  have hhi := one_sub_pow_le_quad ht0 ht1 m
  rw [hmt] at hlo hhi
  rw [pOdd]
  constructor <;> nlinarith

/-- Angle bounds in `wmRegime`: `0 < θ ≤ 1 / 8`, `β₀ ∈ (π / 4 - 2θ, π / 4]`, `|cos(2γ)| < 1`. -/
theorem wmRegime_angle_bounds {n m k : ℕ} (hreg : wmRegime n m k = true) :
    let θ := thetaOdd n m k
    let β := betaHold n m k
    0 < θ ∧ θ ≤ 1 / 8 ∧ π / 4 - 2 * θ < β ∧ β ≤ π / 4 ∧
      |-(Real.tan (β - 2 * θ)) / Real.tan β| < 1 := by
  have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
  set x : ℝ := (m * k : ℝ) / (2 ^ n : ℝ)
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
  have hx_pos : 0 < x := by
    have : (0 : ℝ) < (m : ℝ) * (k : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h.2.1
      positivity
    exact div_pos this hNpos
  have hx_le : x ≤ 1 / 100 := by
    rw [div_le_iff₀ hNpos]
    linarith
  obtain ⟨hp_lo, hp_hi⟩ := pOdd_bounds hreg
  have hp_pos : 0 < pOdd n m k := by nlinarith
  have hp_le : pOdd n m k ≤ 1 / 100 := hp_hi.trans hx_le
  set θ := thetaOdd n m k
  have hsqrt_pos : 0 < Real.sqrt (pOdd n m k) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_le : Real.sqrt (pOdd n m k) ≤ 1 / 10 := by
    calc Real.sqrt (pOdd n m k) ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hp_le
      _ = Real.sqrt ((1 / 10) ^ 2) := by norm_num
      _ = 1 / 10 := Real.sqrt_sq (by norm_num)
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hsqrt_pos
  have hθ_le : θ ≤ 1 / 8 := by
    rw [show θ = Real.arcsin (Real.sqrt (pOdd n m k)) from rfl,
      Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    have hsin := Real.sin_gt_sub_cube (x := (1 / 8 : ℝ)) (by norm_num)
    linarith
  set β := betaHold n m k
  set q := (π / 4 - θ) / (2 * θ)
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith [Real.pi_gt_three]) (by positivity)
  have hfloor_le : (rampIters n m k : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hlt_floor : q - 1 < (rampIters n m k : ℝ) := by
    change q - 1 < (Nat.floor q : ℝ)
    have := Nat.lt_floor_add_one q
    linarith
  have hβ_le : β ≤ π / 4 := by
    have : (2 * (rampIters n m k : ℝ)) * θ ≤ π / 4 - θ := by
      have := mul_le_mul_of_nonneg_right hfloor_le (show (0 : ℝ) ≤ 2 * θ by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    simp only [β, betaHold]
    linarith
  have hβ_gt : π / 4 - 2 * θ < β := by
    have : π / 4 - θ - 2 * θ < (2 * (rampIters n m k : ℝ)) * θ := by
      have := mul_lt_mul_of_pos_right hlt_floor (show (0 : ℝ) < 2 * θ by positivity)
      rw [sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
      linarith
    simp only [β, betaHold]
    linarith
  have hβ_pos : 0 < β := by linarith [Real.pi_gt_three]
  have hβ_sub_pos : 0 < β - 2 * θ := by linarith [Real.pi_gt_three]
  have hβ_lt_pi2 : β < π / 2 := by linarith [Real.pi_gt_three]
  have htan_lt : Real.tan (β - 2 * θ) < Real.tan β :=
    Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], hβ_lt_pi2⟩
      (by linarith)
  have htan_sub_pos : 0 < Real.tan (β - 2 * θ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hβ_sub_pos (by linarith)
  have htan_pos : 0 < Real.tan β :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hβ_pos hβ_lt_pi2
  have habs : |-(Real.tan (β - 2 * θ)) / Real.tan β| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos htan_sub_pos, abs_of_pos htan_pos, div_lt_one htan_pos]
    exact htan_lt
  exact ⟨hθ_pos, hθ_le, hβ_gt, hβ_le, habs⟩

/-- Exact trigonometric identities for `cos(2γ)`, `pHitWM`, and `1 - pHitWM`. -/
theorem wm_trig_identities {n m k : ℕ} (hreg : wmRegime n m k = true) :
    let θ := thetaOdd n m k
    let β := betaHold n m k
    let γ := gammaWM n m k
    Real.cos (2 * γ) = -(Real.tan (β - 2 * θ)) / Real.tan β ∧
    pHitWM n m k = Real.sin (2 * θ) * Real.sin (2 * β - 2 * θ) / Real.cos (β - 2 * θ) ^ 2 ∧
    1 - pHitWM n m k = (Real.cos β / Real.cos (β - 2 * θ)) ^ 2 ∧
    0 < pHitWM n m k ∧ pHitWM n m k < 1 := by
  obtain ⟨hθ_pos, hθ_le, hβ_gt, hβ_le, habs⟩ := wmRegime_angle_bounds hreg
  set θ := thetaOdd n m k
  set β := betaHold n m k
  set γ := gammaWM n m k
  set c := -(Real.tan (β - 2 * θ)) / Real.tan β
  have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [abs_lt] at habs
    exact ⟨habs.1.le, habs.2.le⟩
  have hcos2γ : Real.cos (2 * γ) = c := by
    simp only [γ, gammaWM]
    rw [show 2 * ((1 / 2) * Real.arccos c) = Real.arccos c by ring]
    exact Real.cos_arccos hc_mem.1 hc_mem.2
  have hcosβ_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcosSub_pos : 0 < Real.cos (β - 2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsinβ_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hsin2γ_sq : Real.sin (2 * γ) ^ 2 = 1 - c ^ 2 := by
    rw [← hcos2γ]
    linarith [Real.sin_sq_add_cos_sq (2 * γ)]
  have hdiff : Real.sin β * Real.cos (β - 2 * θ) - Real.cos β * Real.sin (β - 2 * θ) =
      Real.sin (2 * θ) := by
    have := Real.sin_sub β (β - 2 * θ)
    rw [show β - (β - 2 * θ) = 2 * θ by ring] at this
    exact this.symm
  have hsum : Real.sin β * Real.cos (β - 2 * θ) + Real.cos β * Real.sin (β - 2 * θ) =
      Real.sin (2 * β - 2 * θ) := by
    have := Real.sin_add β (β - 2 * θ)
    rw [show β + (β - 2 * θ) = 2 * β - 2 * θ by ring] at this
    exact this.symm
  have hprod : Real.sin (2 * θ) * Real.sin (2 * (β - θ)) =
      Real.sin β ^ 2 * Real.cos (β - 2 * θ) ^ 2 - Real.cos β ^ 2 * Real.sin (β - 2 * θ) ^ 2 := by
    have h2 : 2 * (β - θ) = 2 * β - 2 * θ := by ring
    rw [h2, ← hdiff, ← hsum]; ring
  have hpHit_eq : pHitWM n m k =
      Real.sin (2 * θ) * Real.sin (2 * β - 2 * θ) / Real.cos (β - 2 * θ) ^ 2 := by
    rw [pHitWM, hsin2γ_sq]
    change Real.sin β ^ 2 * (1 - c ^ 2) = _
    have hc_eq : c = -(Real.sin (β - 2 * θ) * Real.cos β) / (Real.cos (β - 2 * θ) * Real.sin β) := by
      simp only [c, Real.tan_eq_sin_div_cos]
      field_simp [hsinβ_pos.ne', hcosβ_pos.ne', hcosSub_pos.ne']
    rw [hc_eq, show 2 * β - 2 * θ = 2 * (β - θ) by ring, hprod]
    field_simp [hsinβ_pos.ne', hcosSub_pos.ne']
  have hone_sub : 1 - pHitWM n m k = (Real.cos β / Real.cos (β - 2 * θ)) ^ 2 := by
    rw [hpHit_eq, show 2 * β - 2 * θ = 2 * (β - θ) by ring]
    field_simp [hcosSub_pos.ne']
    have h1 := Real.sin_sq_add_cos_sq β
    have h2 := Real.sin_sq_add_cos_sq (β - 2 * θ)
    linear_combination -hprod - (Real.cos (β - 2 * θ) ^ 2) * h1 + (Real.cos β ^ 2) * h2
  have hsin2θ_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsin2β_pos : 0 < Real.sin (2 * β - 2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hp_pos : 0 < pHitWM n m k := by
    rw [hpHit_eq]
    positivity
  have hp_lt1 : pHitWM n m k < 1 := by
    have : 0 < (Real.cos β / Real.cos (β - 2 * θ)) ^ 2 := by positivity
    linarith
  exact ⟨hcos2γ, hpHit_eq, hone_sub, hp_pos, hp_lt1⟩

/-- Elementary universal upper bound on `(rampIters : ℝ) + (pHitWM)⁻¹ + 1` in terms of `θ`:
for `0 < θ ≤ 1 / 100`, `R + 1 / pHitWM + 1 ≤ (π / 8 + 1 / 4) / θ + 4`. -/
theorem wm_cost_le_inv_theta {n m k : ℕ} (hreg : wmRegime n m k = true)
    (hθ100 : thetaOdd n m k ≤ 1 / 100) :
    (rampIters n m k : ℝ) + (pHitWM n m k)⁻¹ + 1 ≤
      (π / 8 + 1 / 4) / thetaOdd n m k + 4 := by
  obtain ⟨hθ_pos, _, hβ_gt, hβ_le, _⟩ := wmRegime_angle_bounds hreg
  obtain ⟨_, hpHit_eq, _, hp_pos, _⟩ := wm_trig_identities hreg
  set θ := thetaOdd n m k
  set β := betaHold n m k
  -- 1. `R ≤ π / (8 θ) - 1 / 2`
  have hR : (rampIters n m k : ℝ) ≤ π / (8 * θ) - 1 / 2 := by
    change (Nat.floor ((π / 4 - θ) / (2 * θ)) : ℝ) ≤ π / (8 * θ) - 1 / 2
    have hf := Nat.floor_le (show 0 ≤ (π / 4 - θ) / (2 * θ) by
      exact div_nonneg (by linarith [Real.pi_gt_three]) (by positivity))
    have hring : (π / 4 - θ) / (2 * θ) = π / (8 * θ) - 1 / 2 := by field_simp [hθ_pos.ne']; ring
    linarith
  -- 2. `cos²(β - 2θ) ≤ (1 + 8θ) / 2`
  set δ := π / 4 - β
  have hδ0 : 0 ≤ δ := by simp only [δ]; linarith
  have hδ_lt : δ < 2 * θ := by simp only [δ]; linarith
  have hcos_sq : Real.cos (β - 2 * θ) ^ 2 ≤ (1 + 8 * θ) / 2 := by
    have hdouble := Real.cos_two_mul (β - 2 * θ)
    have htrig : Real.cos (2 * (β - 2 * θ)) = Real.sin (2 * δ + 4 * θ) := by
      rw [show 2 * (β - 2 * θ) = π / 2 - (2 * δ + 4 * θ) by simp only [δ]; ring,
        Real.cos_pi_div_two_sub]
    have hsin_le := Real.sin_le (show 0 ≤ 2 * δ + 4 * θ by linarith)
    linarith
  -- 3. `sin(2β - 2θ) ≥ 1 - 18 θ²`
  have hsin2β : 1 - 18 * θ ^ 2 ≤ Real.sin (2 * β - 2 * θ) := by
    have htrig : Real.sin (2 * β - 2 * θ) = Real.cos (2 * δ + 2 * θ) := by
      rw [show 2 * β - 2 * θ = π / 2 - (2 * δ + 2 * θ) by simp only [δ]; ring,
        Real.sin_pi_div_two_sub]
    rw [htrig]
    have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * δ + 2 * θ)
    have hle6 : (2 * δ + 2 * θ) ^ 2 ≤ (6 * θ) ^ 2 := by nlinarith
    nlinarith
  -- 4. `sin(2θ) ≥ 2θ * (1 - 2 θ² / 3)`
  have hsin2θ : 2 * θ * (1 - 2 * θ ^ 2 / 3) ≤ Real.sin (2 * θ) := by
    have h := Real.sin_gt_sub_cube (x := 2 * θ) (by positivity)
    linarith
  -- 5. Combine `(pHitWM)⁻¹ ≤ 1 / (4θ) + 3`
  have hinv_pHit : (pHitWM n m k)⁻¹ ≤ 1 / (4 * θ) + 3 := by
    rw [hpHit_eq, inv_div, div_le_iff₀ (mul_pos
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])))]
    have hprod_lb : 2 * θ * (1 - 20 * θ ^ 2) ≤ Real.sin (2 * θ) * Real.sin (2 * β - 2 * θ) := by
      have h1 : 0 ≤ 2 * θ * (1 - 2 * θ ^ 2 / 3) := by nlinarith
      have h2 : 0 ≤ 1 - 18 * θ ^ 2 := by nlinarith
      have hm := mul_le_mul hsin2θ hsin2β h2 (by linarith)
      have hpoly : 1 - 20 * θ ^ 2 ≤ (1 - 2 * θ ^ 2 / 3) * (1 - 18 * θ ^ 2) := by
        nlinarith [sq_nonneg θ, sq_nonneg (θ ^ 2)]
      have hmul2 := mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ 2 * θ by positivity)
      linarith
    have hscale : (1 / (4 * θ) + 3) * (2 * θ * (1 - 20 * θ ^ 2)) =
        (1 + 12 * θ) * (1 - 20 * θ ^ 2) / 2 := by
      field_simp [hθ_pos.ne']
      ring
    have hdom : (1 + 8 * θ) / 2 ≤ (1 + 12 * θ) * (1 - 20 * θ ^ 2) / 2 := by nlinarith
    have hpos_rhs : 0 ≤ 1 / (4 * θ) + 3 := by positivity
    calc Real.cos (β - 2 * θ) ^ 2
        ≤ (1 + 8 * θ) / 2 := hcos_sq
      _ ≤ (1 + 12 * θ) * (1 - 20 * θ ^ 2) / 2 := hdom
      _ = (1 / (4 * θ) + 3) * (2 * θ * (1 - 20 * θ ^ 2)) := hscale.symm
      _ ≤ (1 / (4 * θ) + 3) * (Real.sin (2 * θ) * Real.sin (2 * β - 2 * θ)) :=
          mul_le_mul_of_nonneg_left hprod_lb hpos_rhs
  have hsum_eq : π / (8 * θ) + 1 / (4 * θ) = (π / 8 + 1 / 4) / θ := by
    field_simp [hθ_pos.ne']
  linarith

/-- Claimed asymptotic ratio `818310 / 1000000` (`> 1/2 + 1/π ≈ 0.818309886`). -/
def claimedRelCost : ℚ≥0 := 818310 / 1000000

/-- For all `m, k ∈ [1, 1024]` and `n ≥ 100`, the total expected oracle calls beat
`(818310 / 1000000) * (π / 4) * √(2^n / (m * k))` with huge margin! -/
theorem wm_asymptotic_bound {n m k : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 1024)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 1024) (hn : 100 ≤ n) :
    wmRegime n m k = true ∧
    (rampIters n m k : ℝ) + (pHitWM n m k)⁻¹ + 1 ≤
      (claimedRelCost : ℝ) * ((π / 4) * Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * (k : ℝ)))) := by
  have h2pow : (2 ^ 100 : ℕ) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hmk_le : m * k ≤ 2 ^ 20 := by nlinarith
  have hreg_prop : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by
    refine ⟨hm1, hk1, ?_⟩
    have : 100 * (2 ^ 20 : ℕ) ≤ 2 ^ 100 := by norm_num
    nlinarith
  have hreg : wmRegime n m k = true := by simp [wmRegime, hreg_prop]
  refine ⟨hreg, ?_⟩
  set N : ℝ := (2 ^ n : ℝ)
  set mk : ℝ := (m : ℝ) * (k : ℝ)
  set x : ℝ := mk / N
  have hmk_pos : 0 < mk := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    positivity
  have hN_pos : 0 < N := by positivity
  have hN_ge : (2 ^ 100 : ℝ) ≤ N := by simp only [N]; exact_mod_cast h2pow
  have hmk_leR : mk ≤ (2 ^ 20 : ℝ) := by simp only [mk]; exact_mod_cast hmk_le
  have hx_pos : 0 < x := div_pos hmk_pos hN_pos
  have hx_le : x ≤ (1 : ℝ) / (2 ^ 80 : ℝ) := by
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    have : (2 ^ 20 : ℝ) * (2 ^ 80 : ℝ) = (2 ^ 100 : ℝ) := by norm_num
    nlinarith
  obtain ⟨hp_lo, hp_hi⟩ := pOdd_bounds hreg
  have hx_le1 : x ≤ 1 := by norm_num at hx_le ⊢; linarith
  have hθ100 : thetaOdd n m k ≤ 1 / 100 := by
    rw [thetaOdd, Real.arcsin_le_iff_le_sin
      ⟨by linarith [Real.sqrt_nonneg (pOdd n m k)], Real.sqrt_le_one.mpr (by linarith)⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    have hsqrt_le : Real.sqrt (pOdd n m k) ≤ 1 / 200 := by
      calc Real.sqrt (pOdd n m k) ≤ Real.sqrt x := Real.sqrt_le_sqrt hp_hi
        _ ≤ Real.sqrt ((1 / 200) ^ 2) := Real.sqrt_le_sqrt (by norm_num at hx_le ⊢; linarith)
        _ = 1 / 200 := Real.sqrt_sq (by norm_num)
    have hsin := Real.sin_gt_sub_cube (x := (1 / 100 : ℝ)) (by norm_num)
    linarith
  have hstep1 := wm_cost_le_inv_theta hreg hθ100
  -- Lower bound `θ ≥ √(x * (1 - x))`, hence `1 / θ ≤ √(N / mk) * (1 + x)`
  have hθ_ge : Real.sqrt (x * (1 - x)) ≤ thetaOdd n m k := by
    have h1 := Real.sqrt_le_sqrt hp_lo
    have hp1 : pOdd n m k ≤ 1 := by
      have hx1 : x ≤ 1 := by
        simp only [x]; rw [div_le_one hN_pos]; linarith
      linarith [hp_hi]
    have h2 := self_le_arcsin (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hp1)
    exact h1.trans h2
  have hS_pos : 0 < Real.sqrt (N / mk) := Real.sqrt_pos.mpr (div_pos hN_pos hmk_pos)
  have hS_ge : (2 ^ 40 : ℝ) ≤ Real.sqrt (N / mk) := by
    have hratio : (2 ^ 80 : ℝ) ≤ N / mk := by
      rw [le_div_iff₀ hmk_pos]
      have : (2 ^ 80 : ℝ) * (2 ^ 20 : ℝ) = (2 ^ 100 : ℝ) := by norm_num
      nlinarith
    have h40_sq : ((2 ^ 40 : ℝ)) ^ 2 = (2 ^ 80 : ℝ) := by norm_num
    calc (2 ^ 40 : ℝ) = Real.sqrt ((2 ^ 40 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt (2 ^ 80 : ℝ) := by rw [h40_sq]
      _ ≤ Real.sqrt (N / mk) := Real.sqrt_le_sqrt hratio
  have hinv_θ : (thetaOdd n m k)⁻¹ ≤ Real.sqrt (N / mk) * (1 + x) := by
    have hθ_pos : 0 < thetaOdd n m k := (wmRegime_angle_bounds hreg).1
    rw [inv_le_iff_one_le_mul₀ hθ_pos]
    have hmul_sq : 1 ≤ (Real.sqrt (N / mk) * (1 + x) * Real.sqrt (x * (1 - x))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hN_pos.le hmk_pos.le),
        Real.sq_sqrt (mul_nonneg hx_pos.le (by linarith))]
      have hcancel : (N / mk) * x = 1 := by simp only [x]; field_simp [hmk_pos.ne', hN_pos.ne']
      have hsimp : (N / mk) * (1 + x) ^ 2 * (x * (1 - x)) = (1 + x) ^ 2 * (1 - x) := by
        calc (N / mk) * (1 + x) ^ 2 * (x * (1 - x))
            = ((N / mk) * x) * ((1 + x) ^ 2 * (1 - x)) := by ring
          _ = (1 + x) ^ 2 * (1 - x) := by rw [hcancel, one_mul]
      rw [hsimp]
      have hx_half : x ≤ 1 / 2 := by norm_num at hx_le ⊢; linarith
      nlinarith
    have hnonneg : 0 ≤ Real.sqrt (N / mk) * (1 + x) * Real.sqrt (x * (1 - x)) := by positivity
    have h1le : 1 ≤ Real.sqrt (N / mk) * (1 + x) * Real.sqrt (x * (1 - x)) := by nlinarith
    have h2 : (1 : ℝ) ≤ Real.sqrt (N / mk) * (1 + x) * thetaOdd n m k :=
      h1le.trans (mul_le_mul_of_nonneg_left hθ_ge (by positivity))
    linarith
  -- Numeric comparison via `Real.pi_gt_d20` (`π > 3.1415926535`):
  -- `(π / 8 + 1 / 4) * (1 + 2^-80) + 4 / 2^40 ≤ (818310 / 1000000) * (π / 4)`!
  have hpi : (3.1415926535 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < 3.15 := by linarith [Real.pi_lt_d2]
  have hclaim : (claimedRelCost : ℝ) = 818310 / 1000000 := by norm_num [claimedRelCost]
  rw [hclaim]
  have hcoef : (π / 8 + 1 / 4) * (1 + x) + 4 / Real.sqrt (N / mk) ≤
      (818310 / 1000000 : ℝ) * (π / 4) := by
    have h4div : 4 / Real.sqrt (N / mk) ≤ 4 / (2 ^ 40 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hS_ge
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hcoef hS_pos.le
  rw [add_mul, div_mul_cancel₀ _ hS_pos.ne'] at hfinal
  have hdiv_eq : (π / 8 + 1 / 4) / thetaOdd n m k = (π / 8 + 1 / 4) * (thetaOdd n m k)⁻¹ := by
    rw [div_eq_mul_inv]
  have hstep2 : (π / 8 + 1 / 4) / thetaOdd n m k + 4 ≤
      (π / 8 + 1 / 4) * (1 + x) * Real.sqrt (N / mk) + 4 := by
    rw [hdiv_eq]
    have := mul_le_mul_of_nonneg_left hinv_θ (show (0 : ℝ) ≤ π / 8 + 1 / 4 by linarith)
    linarith
  linarith

/-! ## 5. Real Unitaries on `(n + 1) * m` Qubits (All `iPhase`-Wrapped) -/

/-- Symmetric real 2×2 Householder reflection `[[cos α, sin α], [sin α, -cos α]]`.
Self-adjoint, involution (`ref2Matrix α * ref2Matrix α = 1`), and at `α = π / 2` equals Pauli `X`. -/
noncomputable def ref2Matrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(Real.cos α : ℂ), (Real.sin α : ℂ)], ![(Real.sin α : ℂ), -(Real.cos α : ℂ)]]

lemma isRealMatrix_ref2Matrix (α : ℝ) : IsRealMatrix (ref2Matrix α) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ref2Matrix]

lemma ref2Matrix_conjTranspose (α : ℝ) : (ref2Matrix α)ᴴ = ref2Matrix α := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [ref2Matrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, star_neg, Complex.star_def, Complex.conj_ofReal]

lemma ref2Matrix_mul_self (α : ℝ) : ref2Matrix α * ref2Matrix α = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [ref2Matrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq]
  · norm_cast; nlinarith [Real.sin_sq_add_cos_sq α]
  · ring
  · ring
  · norm_cast; nlinarith [Real.sin_sq_add_cos_sq α]

/-- Bundled 1-qubit reflection unitary `ref2Unitary α`. -/
noncomputable def ref2Unitary (α : ℝ) : Unitary (2 ^ 1) :=
  ⟨ref2Matrix α, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ref2Matrix_conjTranspose,
      ref2Matrix_mul_self]⟩

lemma isRealMatrix_ref2Unitary (α : ℝ) : IsRealMatrix (ref2Unitary α).1 :=
  isRealMatrix_ref2Matrix α

/-- Classical CNOT fanout permutation on `m` qubits: flips bits `i ≠ 0` when bit `0 = 1`.
Maps `|0…0⟩ ↦ |0…0⟩` and `|10…0⟩ ↦ |11…1⟩` (involution). -/
def cnotFanoutPerm (m : ℕ) : Equiv.Perm (Fin (2 ^ m)) :=
  (basisBits m).trans
    (({ toFun := fun b i ↦ if i.val = 0 then b i else b i + b ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
        invFun := fun b i ↦ if i.val = 0 then b i else b i + b ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
        left_inv := fun b ↦ by
          funext i
          by_cases hi : i.val = 0
          · simp [hi]
          · simp only [hi, ↓reduceIte, show (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin m).val = 0 from rfl]
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        right_inv := fun b ↦ by
          funext i
          by_cases hi : i.val = 0
          · simp [hi]
          · simp only [hi, ↓reduceIte, show (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin m).val = 0 from rfl]
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] } : Equiv.Perm (BitAssignment m)).trans
      (basisBits m).symm)

/-- Local `m`-qubit marker preparation unitary:
`|0…0⟩ ↦ cos α |+⟩^{⊗m} + sin α |−⟩^{⊗m}`, `|10…0⟩ ↦ sin α |+⟩^{⊗m} - cos α |−⟩^{⊗m}`. -/
noncomputable def markerLocalUnitary (m : ℕ) (α : ℝ) : Unitary (2 ^ m) :=
  if hm : 1 ≤ m then
    hadamardUnitary * permutationUnitary (cnotFanoutPerm m) *
      (QRegister.singleton ⟨0, hm⟩).embedUnitary (ref2Unitary α)
  else
    1

lemma isRealMatrix_markerLocalUnitary (m : ℕ) (α : ℝ) :
    IsRealMatrix (markerLocalUnitary m α).1 := by
  unfold markerLocalUnitary
  split_ifs with hm
  · exact isRealMatrix_mul
      (isRealMatrix_mul (isRealMatrix_hadamardUnitary m) (isRealMatrix_permutationUnitary _))
      (isRealMatrix_embedUnitary _ (isRealMatrix_ref2Unitary α))
  · exact isRealMatrix_one _

/-- Involution swapping slot `0` with the smallest slot `i*` whose marker bit is `1`
(identity if no marker bit is `1` or `m = 0`). -/
noncomputable def firstMarkedSwapPerm (n m : ℕ) : Equiv.Perm (Fin (2 ^ ((n + 1) * m))) :=
  if hm : 1 ≤ m then
    let i0 : Fin m := ⟨0, hm⟩
    let swapPair (p : (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2)) :
        (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2) :=
      if hex : ∃ i : Fin m, p.2 i = 1 then
        let istar : Fin m := (Finset.univ.filter fun i : Fin m ↦ p.2 i = 1).min'
          (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        -- Swap ONLY data slot `0` and data slot `istar` (keeping marker bits untouched so the
        -- map is trivially an involution!).
        (p.1 ∘ Equiv.swap i0 istar, p.2)
      else
        p
    have hinv : Function.Involutive swapPair := by
      intro p
      simp only [swapPair]
      by_cases hex : ∃ i : Fin m, p.2 i = 1
      · simp only [hex, ↓reduceDIte]
        apply Prod.ext
        · funext j
          simp [Function.comp_apply]
        · rfl
      · simp [hex]
    (slotEquiv n m).trans ((hinv.toPerm swapPair).trans (slotEquiv n m).symm)
  else
    Equiv.refl _

/-- All five `iPhase`-wrapped non-oracle unitaries on `(n + 1) * m` qubits. -/
noncomputable def uDataHadamard (n m : ℕ) : Unitary (2 ^ ((n + 1) * m)) :=
  iPhase ((dataReg n m).embedUnitary (hadamardUnitary (q := n * m)))

noncomputable def uDiffuserData (n m : ℕ) : Unitary (2 ^ ((n + 1) * m)) :=
  iPhase ((dataReg n m).embedUnitary (Grover.diffuserUnitary (n := n * m)))

noncomputable def uMarker (n m : ℕ) (α : ℝ) : Unitary (2 ^ ((n + 1) * m)) :=
  iPhase ((markerReg n m).embedUnitary (markerLocalUnitary m α))

noncomputable def uMarkerInv (n m : ℕ) (α : ℝ) : Unitary (2 ^ ((n + 1) * m)) :=
  iPhase (((markerReg n m).embedUnitary (markerLocalUnitary m α))⁻¹)

noncomputable def uFlipMarker0 (n m : ℕ) : Unitary (2 ^ ((n + 1) * m)) :=
  if hm : 1 ≤ m then
    iPhase ((QRegister.singleton ⟨0, by nlinarith⟩).embedUnitary (ref2Unitary (π / 2)))
  else
    iPhase 1

noncomputable def uFirstMarkedSwap (n m : ℕ) : Unitary (2 ^ ((n + 1) * m)) :=
  iPhase (permutationUnitary (firstMarkedSwapPerm n m))

/-- Helper XOR permutation on slot `0`'s data wires (used by the small-`n` deterministic fallback). -/
noncomputable def xorSlot0DataPerm (n m : ℕ) (c : Fin (2 ^ n)) :
    Equiv.Perm (Fin (2 ^ ((n + 1) * m))) :=
  if hm : 1 ≤ m then
    let i0 : Fin m := ⟨0, hm⟩
    let xorFn (p : (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2)) :
        (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2) :=
      (Function.update p.1 i0 ((basisBits n).symm (basisBits n (p.1 i0) + basisBits n c)), p.2)
    have hinv : Function.Involutive xorFn := by
      intro p
      apply Prod.ext
      · funext j
        by_cases hj : j = i0
        · subst hj
          have hcc : basisBits n c + basisBits n c = 0 := by
            funext q; exact CharTwo.add_self_eq_zero _
          simp only [xorFn, Function.update_self, Equiv.apply_symm_apply, add_assoc, hcc,
            add_zero, Equiv.symm_apply_apply]
        · simp [xorFn, hj]
      · rfl
    (slotEquiv n m).trans ((hinv.toPerm xorFn).trans (slotEquiv n m).symm)
  else
    Equiv.refl _

noncomputable def uXorSlot0Data (n m : ℕ) (c : Fin (2 ^ n)) : Unitary (2 ^ ((n + 1) * m)) :=
  iPhase (permutationUnitary (xorSlot0DataPerm n m c))

/-- Flip wire `n` (MSB of slot `0`), setting slot `0` from `0` to `2 ^ n` as the small-`n` sentinel. -/
noncomputable def uFlipWireN (n m : ℕ) : Unitary (2 ^ ((n + 1) * m)) :=
  if hm : 1 ≤ m then
    iPhase ((QRegister.singleton ⟨n, by nlinarith⟩).embedUnitary (ref2Unitary (π / 2)))
  else
    iPhase 1

/-! ### Immediate Zero-Cost Lemmas for Every Unitary Under `CostModel.ofEmbeddedOracle` -/

lemma cost_uDataHadamard {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost (uDataHadamard n m) = 0 :=
  ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
    (isRealMatrix_embedUnitary _ (isRealMatrix_hadamardUnitary _))

lemma cost_uDiffuserData {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost (uDiffuserData n m) = 0 :=
  ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
    (isRealMatrix_embedUnitary _ (isRealMatrix_diffuserUnitary _))

lemma cost_uMarker {n m : ℕ} (α : ℝ) (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost (uMarker n m α) = 0 :=
  ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
    (isRealMatrix_embedUnitary _ (isRealMatrix_markerLocalUnitary m α))

lemma cost_uMarkerInv {n m : ℕ} (α : ℝ) (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost (uMarkerInv n m α) = 0 :=
  ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
    (by
      have h := isRealMatrix_embedUnitary (markerReg n m) (isRealMatrix_markerLocalUnitary m α)
      simpa [Matrix.UnitaryGroup.inv_apply, Matrix.star_eq_conjTranspose] using
        isRealMatrix_conjTranspose h)

lemma cost_uFlipMarker0 {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost (uFlipMarker0 n m) = 0 := by
  unfold uFlipMarker0
  split_ifs with hm
  · exact ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
      (isRealMatrix_embedUnitary _ (isRealMatrix_ref2Unitary _))
  · exact ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
      (isRealMatrix_one _)

lemma cost_uFirstMarkedSwap {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)).unitaryCost (uFirstMarkedSwap n m) = 0 :=
  ofEmbeddedOracle_unitaryCost_iPhase (isRealMatrix_parallelMarkingOracle m S)
    (isRealMatrix_permutationUnitary _)

/-! ## 6. Complete `OracleDynamicCircuit` (`Var = {res}`, Zero Extra Ancillas) -/

section Circuit

variable {Var : Type} [DecidableEq Var]

/-- Single full Grover iteration in the 2D `|M_odd(S)⟩ / |M_even(S)⟩` subspace (`1` oracle call). -/
noncomputable def fullGroverStep (n m : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  .seq (.step (uMarker n m (π / 2)))
    (.seq (.oracle (QRegister.whole ((n + 1) * m)))
      (.seq (.step (uMarkerInv n m (π / 2)))
        (.step (uDiffuserData n m))))

/-- Single 1-call fixed-point weak-measurement loop body (`1` oracle call). -/
noncomputable def wmLoopBody (res : Var) (n m k : ℕ) (hm : 1 ≤ m) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  let γ := gammaWM n m k
  .seq (.step (uMarker n m γ))
    (.seq (.oracle (QRegister.whole ((n + 1) * m)))
      (.seq (.step (uMarkerInv n m γ))
        (.seq (.measure res (QRegister.singleton ⟨0, by nlinarith⟩))
          (.qIf (fun σ ↦ σ res = 0) (.step (uDiffuserData n m)) .skip))))

/-- Post-loop extraction (`0` extra oracle calls if `m = 1`, `1` extra oracle call if `m > 1`). -/
noncomputable def wmPostExtract (res : Var) (n m : ℕ) (hm : 1 ≤ m) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  let slot0Data := slotDataReg n m ⟨0, hm⟩
  if m = 1 then
    .measure res slot0Data
  else
    .seq (.step (uFlipMarker0 n m))
      (.seq (.oracle (QRegister.whole ((n + 1) * m)))
        (.seq (.step (uFirstMarkedSwap n m))
          (.measure res slot0Data)))

/-- Main zero-ancilla WM circuit used whenever `wmRegime n m k = true`. -/
noncomputable def wmMainCircuit (res : Var) (n m k : ℕ) (hm : 1 ≤ m) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  .seq (.measure res (QRegister.singleton ⟨0, by nlinarith⟩))
    (.seq (.step (uDataHadamard n m))
      (.seq (OracleDynamicCircuit.sequence (List.replicate (rampIters n m k) (fullGroverStep n m)))
        (.seq (.qWhile (fun σ ↦ σ res = 0) (wmLoopBody res n m k hm))
          (wmPostExtract res n m hm))))

/-- Deterministic zero-ancilla slot-`0` brute-force fallback for small `n` (`wmRegime = false`).
Uses `2 ^ n` as the "not yet found" sentinel stored in `res` via measuring slot `0` with wire `n = 1`. -/
noncomputable def smallNFallbackCircuit (res : Var) (n m : ℕ) (hm : 1 ≤ m) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  let sentinel : ℤ := (2 ^ n : ℤ)
  let slot0 := slotReg n m ⟨0, hm⟩
  let slot0Data := slotDataReg n m ⟨0, hm⟩
  let wire0 := QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩
  let setSentinel :
      OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
    .seq (.step (uFlipWireN n m))
      (.seq (.measure res slot0)
        (.step (uFlipWireN n m)))
  let checkOne (c : Fin (2 ^ n)) :
      OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
    .qIf (fun σ ↦ σ res = sentinel)
      (.seq (.step (uXorSlot0Data n m c))
        (.seq (.oracle (QRegister.whole ((n + 1) * m)))
          (.seq (.measure res wire0)
            (.qIf (fun σ ↦ σ res = 1)
              (.measure res slot0Data)
              (.seq (.step (uXorSlot0Data n m c)) setSentinel)))))
      .skip
  .seq setSentinel (OracleDynamicCircuit.sequence ((List.finRange (2 ^ n)).map checkOne))

/-- Complete circuit for `groverFindAnyCircuit n m k`. -/
noncomputable def findAnyCircuit (res : Var) (n m k : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  if hm : 1 ≤ m then
    if wmRegime n m k then
      wmMainCircuit res n m k hm
    else
      smallNFallbackCircuit res n m hm
  else
    .skip

/-! ## 7. Exact Cost Bounds for `wmMainCircuit` Components -/

lemma costBound_fullGroverStep {n m : ℕ} (S : Finset (Fin (2 ^ n))) :
    CostBound (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
      ((fullGroverStep (Var := Var) n m).compile QProg.qAssign (parallelMarkingOracle m S)) 1 := by
  have h1 := CostBound.qAssign (Var := Var) (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
    (uMarker n m (π / 2))
  have h2 := CostBound.qAssign (Var := Var) (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
    ((QRegister.whole ((n + 1) * m)).embedUnitary (parallelMarkingOracle m S))
  have h3 := CostBound.qAssign (Var := Var) (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
    (uMarkerInv n m (π / 2))
  have h4 := CostBound.qAssign (Var := Var) (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
    (uDiffuserData n m)
  rw [cost_uMarker] at h1
  rw [CostModel.ofEmbeddedOracle_unitaryCost_embedUnitary] at h2
  rw [cost_uMarkerInv] at h3
  rw [cost_uDiffuserData] at h4
  simpa [fullGroverStep] using h1.seq (h2.seq (h3.seq h4))

lemma costBound_sequence_replicate {n m : ℕ} {model : CostModel (2 ^ ((n + 1) * m))}
    {body : OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m)}
    {oracle : Unitary (2 ^ ((n + 1) * m))} {c : ℝ≥0}
    (hbody : CostBound model (body.compile QProg.qAssign oracle) c) (R : ℕ) :
    CostBound model
      ((OracleDynamicCircuit.sequence (List.replicate R body)).compile QProg.qAssign oracle)
      (R * c) := by
  induction R with
  | zero => simpa using CostBound.skip_zero (Var := Var) model
  | succ R ih =>
      simp only [List.replicate_succ, OracleDynamicCircuit.sequence_cons,
        OracleDynamicCircuit.compile_seq, Nat.cast_succ, add_mul, one_mul]
      simpa [add_comm] using hbody.seq ih

lemma costBound_wmLoopBody {res : Var} {n m k : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n))) :
    CostBound (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
      ((wmLoopBody res n m k hm).compile QProg.qAssign (parallelMarkingOracle m S)) 1 := by
  set M := CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)
  have h1 := CostBound.qAssign (Var := Var) M (uMarker n m (gammaWM n m k))
  have h2 := CostBound.qAssign (Var := Var) M ((QRegister.whole ((n + 1) * m)).embedUnitary (parallelMarkingOracle m S))
  have h3 := CostBound.qAssign (Var := Var) M (uMarkerInv n m (gammaWM n m k))
  have h4 := CostBound.qMeasure M res (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement
  have h5 := CostBound.qIf (fun σ : Store Var ↦ σ res = 0)
    (CostBound.qAssign (Var := Var) M (uDiffuserData n m)) (CostBound.skip_zero (Var := Var) M)
  rw [cost_uMarker] at h1
  rw [CostModel.ofEmbeddedOracle_unitaryCost_embedUnitary] at h2
  rw [cost_uMarkerInv] at h3
  rw [cost_uDiffuserData] at h5
  simpa [wmLoopBody, M, QProg.measureRegister] using h1.seq (h2.seq (h3.seq (h4.seq h5)))

lemma costBound_wmPostExtract {res : Var} {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n))) :
    CostBound (CostModel.ofEmbeddedOracle (parallelMarkingOracle m S))
      ((wmPostExtract res n m hm).compile QProg.qAssign (parallelMarkingOracle m S)) 1 := by
  set M := CostModel.ofEmbeddedOracle (parallelMarkingOracle m S)
  unfold wmPostExtract
  split_ifs with hm1
  · exact (CostBound.qMeasure M res _).mono (by simp [M])
  · have h1 := CostBound.qAssign (Var := Var) M (uFlipMarker0 n m)
    have h2 := CostBound.qAssign (Var := Var) M ((QRegister.whole ((n + 1) * m)).embedUnitary (parallelMarkingOracle m S))
    have h3 := CostBound.qAssign (Var := Var) M (uFirstMarkedSwap n m)
    have h4 := CostBound.qMeasure M res (slotDataReg n m ⟨0, hm⟩).computationalBasisMeasurement.toMeasurement
    rw [cost_uFlipMarker0] at h1
    rw [CostModel.ofEmbeddedOracle_unitaryCost_embedUnitary] at h2
    rw [cost_uFirstMarkedSwap] at h3
    simpa [M, QProg.measureRegister] using h1.seq (h2.seq (h3.seq h4))

/-! ## 8. Exact 2D Subspace State Vectors & Pure-State Evolution Lemmas -/

/-- Pure state vector `|v⟩_data ⊗ |b⟩_marker` on `Fin (2 ^ ((n + 1) * m))` written directly in
`slotEquiv` coordinates. -/
noncomputable def prodState {n m : ℕ}
    (vData : (Fin m → Fin (2 ^ n)) → ℂ) (vMark : (Fin m → ZMod 2) → ℂ) :
    Fin (2 ^ ((n + 1) * m)) → ℂ :=
  fun g ↦ vData (slotData g) * vMark (slotMark g)

/-- Uniform superposition over `oddSet S`. -/
noncomputable def ketOdd {n m : ℕ} (S : Finset (Fin (2 ^ n))) : (Fin m → Fin (2 ^ n)) → ℂ :=
  fun x ↦ if x ∈ oddSet (m := m) S then (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ) : ℂ) else 0

/-- Uniform superposition over `evenSet S`. -/
noncomputable def ketEven {n m : ℕ} (S : Finset (Fin (2 ^ n))) : (Fin m → Fin (2 ^ n)) → ℂ :=
  fun x ↦ if x ∈ evenSet (m := m) S then (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ) : ℂ) else 0

/-- 2D subspace data state `|v(φ)⟩ = sin φ |M_odd(S)⟩ + cos φ |M_even(S)⟩`. -/
noncomputable def ketAngle {n m : ℕ} (S : Finset (Fin (2 ^ n))) (φ : ℝ) :
    (Fin m → Fin (2 ^ n)) → ℂ :=
  fun x ↦ (Real.sin φ : ℂ) * ketOdd S x + (Real.cos φ : ℂ) * ketEven S x

/-- Marker basis state `|0…0⟩`. -/
def markZero {m : ℕ} : (Fin m → ZMod 2) → ℂ := Pi.single 0 1

/-- Marker basis state `|10…0⟩` (wire `0` is `1`, all other marker wires `0`). -/
def markOne0 {m : ℕ} (hm : 1 ≤ m) : (Fin m → ZMod 2) → ℂ :=
  Pi.single (Pi.single ⟨0, hm⟩ (1 : ZMod 2)) 1

/-- Marker `|+⟩^{⊗m}` state. -/
noncomputable def markPlus {m : ℕ} : (Fin m → ZMod 2) → ℂ :=
  fun _ ↦ (1 / Real.sqrt (2 ^ m : ℝ) : ℂ)

/-- Marker `|−⟩^{⊗m}` state. -/
noncomputable def markMinus {m : ℕ} : (Fin m → ZMod 2) → ℂ :=
  fun b ↦ (1 / Real.sqrt (2 ^ m : ℝ) : ℂ) * ↑((-1 : ℤˣ) ^ (∑ i : Fin m, b i))

private lemma tableAddPerm_bool_inv {n : ℕ} (S : Finset (Fin (2 ^ n))) (y : Fin (2 ^ (n + 1))) :
    let e := tableAddPerm (m := n) (n := 1) (fun x ↦ if x ∈ S then (1 : Fin (2 ^ 1)) else 0)
    e (e y) = y := by
  intro e
  unfold e tableAddPerm
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, addRightShear, Equiv.prodShear_apply,
    Equiv.refl_apply, Equiv.subRight_symm_apply]
  have h2 : ∀ (x : Fin (2 ^ n)) (b : Fin (2 ^ 1)),
      b + (if x ∈ S then (1 : Fin (2 ^ 1)) else 0) +
        (if x ∈ S then (1 : Fin (2 ^ 1)) else 0) = b := by
    intro x b; split_ifs <;> fin_cases b <;> decide
  rw [h2, Prod.mk.eta]
  exact (splitBasisEquiv n 1).symm_apply_apply y

private lemma splitBasisEquiv_n1_val {n : ℕ} (z : Fin (2 ^ (n + 1))) :
    (splitBasisEquiv n 1 z).1.val = z.val / 2 ∧ (splitBasisEquiv n 1 z).2.val = z.val % 2 := by
  set p := splitBasisEquiv n 1 z
  have hfp : finProdFinEquiv p = finCongr (by rw [pow_add]) z := by
    simp only [p, splitBasisEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hv : p.2.val + 2 * p.1.val = z.val := by
    have := congrArg Fin.val hfp
    simpa using this
  have hp2 : p.2.val < 2 := p.2.isLt
  omega

private lemma tableAddPerm_bool_val {n : ℕ} (S : Finset (Fin (2 ^ n))) (z : Fin (2 ^ (n + 1))) :
    let e := tableAddPerm (m := n) (n := 1) (fun x ↦ if x ∈ S then (1 : Fin (2 ^ 1)) else 0)
    let p := splitBasisEquiv n 1 z
    (e z).val / 2 = z.val / 2 ∧
    (e z).val % 2 = (p.2 + if p.1 ∈ S then (1 : Fin (2 ^ 1)) else 0).val := by
  intro e p
  have hfp : finCongr (by rw [pow_add]) (e z) =
      finProdFinEquiv (p.1, p.2 + if p.1 ∈ S then (1 : Fin (2 ^ 1)) else 0) := by
    simp only [e, tableAddPerm, splitBasisEquiv, addRightShear, Equiv.trans_apply,
      Equiv.prodShear_apply, Equiv.refl_apply, Equiv.subRight_symm_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, p]
    rfl
  have hv : (e z).val = (p.2 + if p.1 ∈ S then (1 : Fin (2 ^ 1)) else 0).val + 2 * p.1.val := by
    have := congrArg Fin.val hfp
    simpa using this
  have hp1 : p.1.val = z.val / 2 := (splitBasisEquiv_n1_val z).1
  rw [hp1] at hv
  have hr : (p.2 + if p.1 ∈ S then (1 : Fin (2 ^ 1)) else 0).val < 2 := Fin.isLt _
  omega

/-- Exact `slotEquiv` action of `parallelMarkingOracle m S`: flips `b ↦ b + slotInd S x`. -/
theorem parallelMarkingOracle_mulVec {n m : ℕ} (S : Finset (Fin (2 ^ n)))
    (ψ : Fin (2 ^ ((n + 1) * m)) → ℂ) (g : Fin (2 ^ ((n + 1) * m))) :
    ((parallelMarkingOracle m S).1 *ᵥ ψ) g =
      ψ ((slotEquiv n m).symm (slotData g, slotMark g + slotInd S (slotData g))) := by
  let e := tableAddPerm (m := n) (n := 1) (fun x ↦ if x ∈ S then (1 : Fin (2 ^ 1)) else 0)
  have he_inv : ∀ y, e (e y) = y := tableAddPerm_bool_inv S
  have hmat : ∀ a b, (setMarkingOracle S).1 a b = if e b = a then 1 else 0 := by
    intro a b
    simp only [setMarkingOracle, permutationUnitary, Equiv.Perm.permMatrix]
    have hsymm : e⁻¹ = e := Equiv.ext fun y ↦ (e.symm_apply_eq).mpr (he_inv y).symm
    rw [hsymm]
    by_cases h : e a = b
    · have : e b = a := by rw [← h, he_inv]
      simp [h, this]
    · have : e b ≠ a := by intro hba; apply h; rw [← hba, he_inv]
      simp [h, this]
  have hbit_hi : ∀ (z : Fin (2 ^ (n + 1))) (t : Fin n),
      basisBits (n + 1) (e z) ⟨1 + t.val, by omega⟩ =
        basisBits (n + 1) z ⟨1 + t.val, by omega⟩ := by
    intro z t
    rw [basisBits_eq_div_mod, basisBits_eq_div_mod]
    have hdiv2 := (tableAddPerm_bool_val S z).1
    have hpow : 2 ^ (1 + t.val) = 2 * 2 ^ t.val := by rw [pow_add, pow_one]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv2]
  have hsingle : ∀ (i : Fin m) (φ : Fin (2 ^ ((n + 1) * m)) → ℂ) (u : Fin (2 ^ ((n + 1) * m))),
      (((slotReg n m i).embedUnitary (setMarkingOracle S)).1 *ᵥ φ) u =
        φ ((slotEquiv n m).symm (slotData u,
          Function.update (slotMark u) i (slotMark u i + slotInd S (slotData u) i))) := by
    intro i φ u
    rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_apply]
    simp_rw [hmat]
    have huniq : ∀ localIndex : Fin (2 ^ (n + 1)),
        e localIndex = (slotReg n m i).extractIndex u ↔
          localIndex = e ((slotReg n m i).extractIndex u) := by
      intro localIndex
      constructor
      · intro h; rw [← h, he_inv]
      · intro h; rw [h, he_inv]
    simp_rw [huniq]
    rw [Finset.sum_eq_single (e ((slotReg n m i).extractIndex u))]
    · simp only [↓reduceIte, one_mul]
      congr 1
      apply (slotEquiv n m).injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · funext j
        apply (basisBits n).injective
        funext t
        simp only [slotEquiv, Equiv.coe_fn_mk, slotData, QRegister.basisBits_extractIndex]
        by_cases hji : j = i
        · subst hji
          have hmem : slotDataReg n m j t = slotReg n m j ⟨1 + t.val, by omega⟩ := by
            apply Fin.ext; simp only [slotDataReg, slotReg, QRegister.block_apply_val]; omega
          rw [hmem]
          change basisBits ((n + 1) * m) ((slotReg n m j).replaceIndex u (e ((slotReg n m j).extractIndex u)))
              (slotReg n m j ⟨1 + t.val, by omega⟩) = _
          rw [QRegister.basisBits_replaceIndex_apply, hbit_hi, QRegister.basisBits_extractIndex, ← hmem]
        · have hout : slotDataReg n m j t ∉ Set.range (slotReg n m i).wires := by
            rintro ⟨s, hs⟩
            have hv := congrArg Fin.val hs
            simp only [slotReg, slotDataReg, QRegister.block_apply_val] at hv
            have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : j.val + 1 ≤ i.val := hlt
              nlinarith [t.isLt, s.isLt]
            · have : i.val + 1 ≤ j.val := hgt
              nlinarith [t.isLt, s.isLt]
          exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
      · funext j
        simp only [slotMark]
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          have hmem : markerWire n m j = slotReg n m j ⟨0, Nat.succ_pos n⟩ := by
            apply Fin.ext; simp [markerWire, slotReg]
          rw [hmem]
          change basisBits ((n + 1) * m) ((slotReg n m j).replaceIndex u (e ((slotReg n m j).extractIndex u)))
              (slotReg n m j ⟨0, Nat.succ_pos n⟩) = _
          rw [QRegister.basisBits_replaceIndex_apply]
          set z := (slotReg n m j).extractIndex u
          have hp := splitBasisEquiv_n1_val z
          have hx_eq : (splitBasisEquiv n 1 z).1 = slotData u j := by
            apply (basisBits n).injective
            funext t
            rw [basisBits_eq_div_mod, slotData, QRegister.basisBits_extractIndex]
            have hmemt : slotDataReg n m j t = slotReg n m j ⟨1 + t.val, by omega⟩ := by
              apply Fin.ext; simp only [slotDataReg, slotReg, QRegister.block_apply_val]; omega
            rw [hmemt, ← QRegister.basisBits_extractIndex (r := slotReg n m j), basisBits_eq_div_mod]
            have hpow : 2 ^ (1 + t.val) = 2 * 2 ^ t.val := by rw [pow_add, pow_one]
            rw [hp.1, hpow, ← Nat.div_div_eq_div_mul]
          have hmod := (tableAddPerm_bool_val S z).2
          rw [hx_eq] at hmod
          rw [basisBits_eq_div_mod, pow_zero, Nat.div_one, hmod,
            ← QRegister.basisBits_extractIndex (r := slotReg n m j), basisBits_eq_div_mod,
            pow_zero, Nat.div_one, slotInd]
          split_ifs with hS
          · apply ZMod.val_injective 2
            simp only [ZMod.val_add, ZMod.val_natCast, ZMod.val_one, Fin.val_add, Fin.val_one',
              hp.2, pow_one]
            omega
          · simp only [add_zero, hp.2]
            rfl
        · rw [Function.update_of_ne hji]
          have hout : markerWire n m j ∉ Set.range (slotReg n m i).wires := by
            rintro ⟨s, hs⟩
            have hv := congrArg Fin.val hs
            simp only [slotReg, markerWire, QRegister.block_apply_val] at hv
            have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : j.val + 1 ≤ i.val := hlt
              nlinarith [s.isLt]
            · have : i.val + 1 ≤ j.val := hgt
              nlinarith [s.isLt]
          exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
    · intro b _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Fold `hsingle` over `List.ofFn` (`i = 0 .. m - 1`) to flip all `m` marker bits!
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      ∀ (φ : Fin (2 ^ ((n + 1) * m)) → ℂ) (u : Fin (2 ^ ((n + 1) * m))),
        (((l.map fun i ↦ (slotReg n m i).embedUnitary (setMarkingOracle S)).prod).1 *ᵥ φ) u =
          φ ((slotEquiv n m).symm (slotData u,
            fun i ↦ slotMark u i + if i ∈ l then slotInd S (slotData u) i else 0)) := by
    intro l
    induction l with
    | nil =>
        intro _ φ u
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte, add_zero]
        have h1 : ((1 : Unitary (2 ^ ((n + 1) * m))).1 *ᵥ φ) u = φ u := by simp
        rw [h1]
        congr 1
        exact ((slotEquiv n m).symm_apply_apply u).symm
    | cons a ls ih =>
        intro hnd φ u
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [hsingle a, ih hnd.2]
        congr 2
        have hsd : slotData ((slotEquiv n m).symm (slotData u,
            Function.update (slotMark u) a (slotMark u a + slotInd S (slotData u) a))) = slotData u := by
          have := (slotEquiv n m).apply_symm_apply (slotData u,
            Function.update (slotMark u) a (slotMark u a + slotInd S (slotData u) a))
          exact congrArg Prod.fst this
        have hsm : slotMark ((slotEquiv n m).symm (slotData u,
            Function.update (slotMark u) a (slotMark u a + slotInd S (slotData u) a))) =
            Function.update (slotMark u) a (slotMark u a + slotInd S (slotData u) a) := by
          have := (slotEquiv n m).apply_symm_apply (slotData u,
            Function.update (slotMark u) a (slotMark u a + slotInd S (slotData u) a))
          exact congrArg Prod.snd this
        rw [hsd, hsm]
        refine Prod.ext rfl ?_
        funext i
        by_cases hia : i = a
        · subst hia
          simp [Function.update_self, hnd.1]
        · simp [Function.update_of_ne hia, hia]
  have hofFn : (List.ofFn fun i : Fin m ↦
      (slotReg n m i).embedUnitary (setMarkingOracle S)) =
      (List.finRange m).map (fun i ↦ (slotReg n m i).embedUnitary (setMarkingOracle S)) := by
    rw [List.ofFn_eq_map]
  change (((List.ofFn fun i : Fin m ↦
      (slotReg n m i).embedUnitary (setMarkingOracle S)).prod).1 *ᵥ ψ) g = _
  rw [hofFn, hfold (List.finRange m) (List.nodup_finRange m)]
  congr 2; refine Prod.ext rfl ?_; funext i
  simp [List.mem_finRange, Pi.add_apply]

/-- `parallelMarkingOracle` acts as `+1` on `|x⟩ ⊗ |+⟩^{⊗m}` and as `(-1)^{markParity S x}` on
`|x⟩ ⊗ |−⟩^{⊗m}`! -/
theorem parallelMarkingOracle_prodState_plus {n m : ℕ} (S : Finset (Fin (2 ^ n)))
    (vData : (Fin m → Fin (2 ^ n)) → ℂ) :
    (parallelMarkingOracle m S).1 *ᵥ prodState vData markPlus = prodState vData markPlus := by
  funext g
  rw [parallelMarkingOracle_mulVec, prodState, prodState]
  have hsd : slotData ((slotEquiv n m).symm (slotData g, slotMark g + slotInd S (slotData g))) =
      slotData g := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
  rw [hsd]
  rfl

theorem parallelMarkingOracle_prodState_minus {n m : ℕ} (S : Finset (Fin (2 ^ n)))
    (vData : (Fin m → Fin (2 ^ n)) → ℂ) :
    (parallelMarkingOracle m S).1 *ᵥ prodState vData markMinus =
      prodState (fun x ↦ ↑((-1 : ℤˣ) ^ markParity S x) * vData x) markMinus := by
  funext g
  rw [parallelMarkingOracle_mulVec, prodState, prodState]
  have hsd : slotData ((slotEquiv n m).symm (slotData g, slotMark g + slotInd S (slotData g))) =
      slotData g := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
  have hsm : slotMark ((slotEquiv n m).symm (slotData g, slotMark g + slotInd S (slotData g))) =
      slotMark g + slotInd S (slotData g) := congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
  rw [hsd, hsm, markMinus, markMinus]
  simp only [Pi.add_apply, Finset.sum_add_distrib, uzpow_add, Units.val_mul, Int.cast_mul]
  rw [show (∑ x : Fin m, slotInd S (slotData g) x) = markParity S (slotData g) from rfl]
  ring

/-- Action of `markerLocalUnitary m α` on `|0…0⟩` and `|10…0⟩`. -/
theorem markerLocalUnitary_mulVec_zero {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    (markerLocalUnitary m α).1 *ᵥ (basisState (0 : Fin (2 ^ m))) =
      fun j ↦ (Real.cos α : ℂ) * markPlus (basisBits m j) +
        (Real.sin α : ℂ) * markMinus (basisBits m j) := by
  have h0 : (QRegister.singleton (n := m) ⟨0, hm⟩).extractIndex (0 : Fin (2 ^ m)) = 0 := by
    apply (basisBits 1).injective; funext i
    rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
  have hrep1 : (QRegister.singleton (n := m) ⟨0, hm⟩).replaceIndex (0 : Fin (2 ^ m)) 1 =
      (basisBits m).symm (Pi.single ⟨0, hm⟩ 1) := by
    apply (basisBits m).injective
    funext i
    rw [Equiv.apply_symm_apply]
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      change basisBits m ((QRegister.singleton ⟨0, hm⟩).replaceIndex 0 1)
        (QRegister.singleton ⟨0, hm⟩ 0) = _
      rw [QRegister.basisBits_replaceIndex_apply, Pi.single_eq_same]
      decide
    · rw [QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (by simp [hi]),
        Pi.single_eq_of_ne hi, basisBits_zero]; rfl
  -- Apply `ref2Unitary α` on wire `0`: `|0⟩ ↦ cos α |0⟩ + sin α |10…0⟩`
  have href : ((QRegister.singleton (n := m) ⟨0, hm⟩).embedUnitary (ref2Unitary α)).1 *ᵥ
      basisState (0 : Fin (2 ^ m)) =
      (Real.cos α : ℂ) • basisState (0 : Fin (2 ^ m)) +
      (Real.sin α : ℂ) • basisState ((basisBits m).symm (Pi.single ⟨0, hm⟩ 1)) := by
    funext j
    rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_single_factors, h0]
    have hloc : (ref2Unitary α).1 *ᵥ basisState (0 : Fin (2 ^ 1)) =
        (Real.cos α : ℂ) • basisState (0 : Fin (2 ^ 1)) +
        (Real.sin α : ℂ) • basisState (1 : Fin (2 ^ 1)) := by
      funext b; fin_cases b <;> simp [ref2Unitary, ref2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hloc, QRegister.tensorState_add_left, QRegister.tensorState_smul_left,
      QRegister.tensorState_smul_left, QRegister.tensorState_single_replaceIndex,
      QRegister.tensorState_single_replaceIndex, hrep1]
    have hrep0 : (QRegister.singleton (n := m) ⟨0, hm⟩).replaceIndex (0 : Fin (2 ^ m)) 0 = 0 := by
      rw [← h0, QRegister.replaceIndex_extractIndex]
    rw [hrep0]
  -- Apply `cnotFanoutPerm m`: `0 ↦ 0` and `|10…0⟩ ↦ |11…1⟩`
  have hcnot0 : cnotFanoutPerm m 0 = 0 := by
    apply (basisBits m).injective; funext i; simp [cnotFanoutPerm, basisBits_zero]
  have hcnot1 : cnotFanoutPerm m ((basisBits m).symm (Pi.single ⟨0, hm⟩ 1)) =
      (basisBits m).symm (fun _ ↦ 1) := by
    apply (basisBits m).injective; funext i
    simp only [cnotFanoutPerm, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    by_cases hi : i.val = 0
    · have : i = ⟨0, hm⟩ := Fin.ext hi
      subst this; simp [Pi.single_eq_same]
    · have hne : i ≠ ⟨0, hm⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hi, Pi.single_eq_of_ne hne, Pi.single_eq_same]
  -- Apply `hadamardUnitary`: `|0…0⟩ ↦ |+⟩^{⊗m}` and `|1…1⟩ ↦ |−⟩^{⊗m}`
  unfold markerLocalUnitary
  rw [dif_pos hm]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, href, Matrix.mulVec_add,
    Matrix.mulVec_smul, permutationUnitary_mulVec_single, hcnot0, hcnot1]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hadamardUnitary_coe,
    Matrix.mulVec_single_one, Matrix.col_apply, hadamardMatrix_apply, walshMatrix_apply,
    walshChar_apply_apply, basisBits_zero, Equiv.apply_symm_apply, markPlus, markMinus]
  have hd0 : basisBits m j ⬝ᵥ (0 : Fin m → ZMod 2) = 0 := by simp
  have hd1 : basisBits m j ⬝ᵥ (fun _ ↦ (1 : ZMod 2)) = ∑ i : Fin m, basisBits m j i := by
    simp [dotProduct]
  rw [hd0, hd1]
  simp

theorem markerLocalUnitary_mulVec_one {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    (markerLocalUnitary m α).1 *ᵥ (basisState ((basisBits m).symm (Pi.single ⟨0, hm⟩ 1))) =
      fun j ↦ (Real.sin α : ℂ) * markPlus (basisBits m j) -
        (Real.cos α : ℂ) * markMinus (basisBits m j) := by
  set e1 : Fin (2 ^ m) := (basisBits m).symm (Pi.single ⟨0, hm⟩ 1)
  have h1 : (QRegister.singleton (n := m) ⟨0, hm⟩).extractIndex e1 = 1 := by
    apply (basisBits 1).injective; funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [QRegister.basisBits_extractIndex, QRegister.singleton_apply, e1, Equiv.apply_symm_apply,
      Pi.single_eq_same]
    decide
  have hrep0 : (QRegister.singleton (n := m) ⟨0, hm⟩).replaceIndex e1 0 = 0 := by
    apply (basisBits m).injective; funext i
    rw [basisBits_zero]
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      change basisBits m ((QRegister.singleton ⟨0, hm⟩).replaceIndex e1 0)
        (QRegister.singleton ⟨0, hm⟩ 0) = 0
      rw [QRegister.basisBits_replaceIndex_apply, basisBits_zero]; rfl
    · rw [QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (by simp [hi])]
      simp [e1, Pi.single_eq_of_ne hi]
  have href : ((QRegister.singleton (n := m) ⟨0, hm⟩).embedUnitary (ref2Unitary α)).1 *ᵥ
      basisState e1 =
      (Real.sin α : ℂ) • basisState (0 : Fin (2 ^ m)) -
      (Real.cos α : ℂ) • basisState e1 := by
    funext j
    rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_single_factors, h1]
    have hloc : (ref2Unitary α).1 *ᵥ basisState (1 : Fin (2 ^ 1)) =
        (Real.sin α : ℂ) • basisState (0 : Fin (2 ^ 1)) -
        (Real.cos α : ℂ) • basisState (1 : Fin (2 ^ 1)) := by
      funext b; fin_cases b <;> simp [ref2Unitary, ref2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hloc, QRegister.tensorState_sub_left, QRegister.tensorState_smul_left,
      QRegister.tensorState_smul_left, QRegister.tensorState_single_replaceIndex,
      QRegister.tensorState_single_replaceIndex, hrep0]
    have hrep1 : (QRegister.singleton (n := m) ⟨0, hm⟩).replaceIndex e1 1 = e1 := by
      rw [← h1, QRegister.replaceIndex_extractIndex]
    rw [hrep1]
  have hcnot0 : cnotFanoutPerm m 0 = 0 := by
    apply (basisBits m).injective; funext i; simp [cnotFanoutPerm, basisBits_zero]
  have hcnot1 : cnotFanoutPerm m e1 = (basisBits m).symm (fun _ ↦ 1) := by
    apply (basisBits m).injective; funext i
    simp only [cnotFanoutPerm, e1, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    by_cases hi : i.val = 0
    · have : i = ⟨0, hm⟩ := Fin.ext hi
      subst this; simp [Pi.single_eq_same]
    · have hne : i ≠ ⟨0, hm⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hi, Pi.single_eq_of_ne hne, Pi.single_eq_same]
  unfold markerLocalUnitary
  rw [dif_pos hm]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, href, Matrix.mulVec_sub,
    Matrix.mulVec_smul, permutationUnitary_mulVec_single, hcnot0, hcnot1]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hadamardUnitary_coe,
    Matrix.mulVec_single_one, Matrix.col_apply, hadamardMatrix_apply, walshMatrix_apply,
    walshChar_apply_apply, basisBits_zero, Equiv.apply_symm_apply, markPlus, markMinus]
  have hd0 : basisBits m j ⬝ᵥ (0 : Fin m → ZMod 2) = 0 := by simp
  have hd1 : basisBits m j ⬝ᵥ (fun _ ↦ (1 : ZMod 2)) = ∑ i : Fin m, basisBits m j i := by
    simp [dotProduct]
  rw [hd0, hd1]
  simp

/-- Core 1-call weak-measurement operator identity:
`U_marker(α)† · O_S · U_marker(α)` acts on `(a |M_odd⟩ + b |M_even⟩) ⊗ |0…0⟩` as
`(a cos(2α) |M_odd⟩ + b |M_even⟩) ⊗ |0…0⟩ + (a sin(2α) |M_odd⟩) ⊗ |10…0⟩`! -/
theorem wm_sandwich_action {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n))) (α : ℝ)
    (a b : ℂ) :
    let U := (markerReg n m).embedUnitary (markerLocalUnitary m α)
    (U⁻¹.1 * (parallelMarkingOracle m S).1 * U.1) *ᵥ
      prodState (fun x ↦ a * ketOdd S x + b * ketEven S x) markZero =
    prodState (fun x ↦ (a * (Real.cos (2 * α) : ℂ)) * ketOdd S x + b * ketEven S x) markZero +
    prodState (fun x ↦ (a * (Real.sin (2 * α) : ℂ)) * ketOdd S x) (markOne0 hm) := by
  intro U
  -- Equivalent to proving `O_S (U |ψ_in⟩) = U |ψ_out⟩` by multiplying both sides on the left by `U`.
  have hU_mul : U.1 * U⁻¹.1 = 1 := by
    have := U.2.2
    simpa [Matrix.UnitaryGroup.inv_apply] using this
  have hU_inv_mul : U⁻¹.1 * U.1 = 1 := by
    have := U.2.1
    simpa [Matrix.UnitaryGroup.inv_apply] using this
  suffices hfwd : (parallelMarkingOracle m S).1 *ᵥ
      (U.1 *ᵥ prodState (fun x ↦ a * ketOdd S x + b * ketEven S x) markZero) =
      U.1 *ᵥ (prodState (fun x ↦ (a * (Real.cos (2 * α) : ℂ)) * ketOdd S x + b * ketEven S x) markZero +
        prodState (fun x ↦ (a * (Real.sin (2 * α) : ℂ)) * ketOdd S x) (markOne0 hm)) by
    let ψIn : Fin (2 ^ ((n + 1) * m)) → ℂ :=
      prodState (fun x ↦ a * ketOdd (m := m) S x + b * ketEven (m := m) S x) (markZero (m := m))
    let ψOut : Fin (2 ^ ((n + 1) * m)) → ℂ :=
      prodState (fun x ↦ (a * (Real.cos (2 * α) : ℂ)) * ketOdd (m := m) S x + b * ketEven (m := m) S x) (markZero (m := m)) +
      prodState (fun x ↦ (a * (Real.sin (2 * α) : ℂ)) * ketOdd (m := m) S x) (markOne0 hm)
    calc (U⁻¹.1 * (parallelMarkingOracle m S).1 * U.1) *ᵥ ψIn
        = U⁻¹.1 *ᵥ ((parallelMarkingOracle m S).1 *ᵥ (U.1 *ᵥ ψIn)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U⁻¹.1 *ᵥ (U.1 *ᵥ ψOut) := by rw [hfwd]
      _ = ψOut := by rw [Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec]
  -- Helper: `U.1 *ᵥ prodState vData markZero` and `U.1 *ᵥ prodState vData (markOne0 hm)`
  have hU_zero : ∀ vData, U.1 *ᵥ prodState vData markZero =
      prodState (fun x ↦ (Real.cos α : ℂ) * vData x) markPlus +
      prodState (fun x ↦ (Real.sin α : ℂ) * vData x) markMinus := by
    intro vData
    funext g
    rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_apply]
    have hterm : ∀ localIndex : Fin (2 ^ m),
        prodState vData markZero ((markerReg n m).basisSplitEquiv.symm
          (localIndex, ((markerReg n m).basisSplitEquiv g).2)) =
          if localIndex = 0 then vData (slotData g) else 0 := by
      intro localIndex
      set g' := (markerReg n m).replaceIndex g localIndex
      have hsd : slotData g' = slotData g := by
        funext i; apply (basisBits n).injective; funext t
        simp only [slotData, QRegister.basisBits_extractIndex]
        have hout : slotDataReg n m i t ∉ Set.range (markerReg n m).wires := by
          rintro ⟨j, hj⟩
          have hdisj := markerReg_disjoint_dataReg n m
          have hmem : slotDataReg n m i t = dataReg n m ⟨i.val * n + t.val, by nlinarith [i.isLt, t.isLt]⟩ := by
            have hn : n ≠ 0 := by have := t.isLt; omega
            apply Fin.ext
            simp only [slotDataReg, QRegister.block_apply_val, dataReg, hn, ↓reduceDIte]
            have hdiv : (i.val * n + t.val) / n = i.val := by
              rw [mul_comm i.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt t.isLt, add_zero]
            have hmod : (i.val * n + t.val) % n = t.val := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt]
            change i.val * (n + 1) + 1 + t.val = (i.val * n + t.val) / n * (n + 1) + 1 + (i.val * n + t.val) % n
            rw [hdiv, hmod]
          exact hdisj.ne j ⟨i.val * n + t.val, by nlinarith [i.isLt, t.isLt]⟩ (hj.trans hmem)
        exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
      have hsm : slotMark g' = basisBits m localIndex := by
        rw [← basisBits_markerReg_extractIndex, QRegister.extractIndex_replaceIndex]
      change prodState vData markZero g' = _
      rw [prodState, hsd, hsm, markZero]
      by_cases h0 : localIndex = 0
      · subst h0; simp [Pi.single_eq_same]
      · have hne : basisBits m localIndex ≠ 0 := by
          intro h; exact h0 ((basisBits m).injective (h.trans (basisBits_zero m).symm))
        simp [h0, Pi.single_eq_of_ne hne]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (0 : Fin (2 ^ m))]
    · simp only [↓reduceIte]
      have hcol := congrFun (markerLocalUnitary_mulVec_zero hm α) ((markerReg n m).extractIndex g)
      rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
      rw [hcol, basisBits_markerReg_extractIndex]
      simp only [Pi.add_apply, prodState]
      ring
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU_one : ∀ vData, U.1 *ᵥ prodState vData (markOne0 hm) =
      prodState (fun x ↦ (Real.sin α : ℂ) * vData x) markPlus -
      prodState (fun x ↦ (Real.cos α : ℂ) * vData x) markMinus := by
    intro vData
    set e1 : Fin (2 ^ m) := (basisBits m).symm (Pi.single ⟨0, hm⟩ 1)
    funext g
    rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_apply]
    have hterm : ∀ localIndex : Fin (2 ^ m),
        prodState vData (markOne0 hm) ((markerReg n m).basisSplitEquiv.symm
          (localIndex, ((markerReg n m).basisSplitEquiv g).2)) =
          if localIndex = e1 then vData (slotData g) else 0 := by
      intro localIndex
      set g' := (markerReg n m).replaceIndex g localIndex
      have hsd : slotData g' = slotData g := by
        funext i; apply (basisBits n).injective; funext t
        simp only [slotData, QRegister.basisBits_extractIndex]
        have hout : slotDataReg n m i t ∉ Set.range (markerReg n m).wires := by
          rintro ⟨j, hj⟩
          have hdisj := markerReg_disjoint_dataReg n m
          have hmem : slotDataReg n m i t = dataReg n m ⟨i.val * n + t.val, by nlinarith [i.isLt, t.isLt]⟩ := by
            have hn : n ≠ 0 := by have := t.isLt; omega
            apply Fin.ext
            simp only [slotDataReg, QRegister.block_apply_val, dataReg, hn, ↓reduceDIte]
            have hdiv : (i.val * n + t.val) / n = i.val := by
              rw [mul_comm i.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt t.isLt, add_zero]
            have hmod : (i.val * n + t.val) % n = t.val := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt]
            change i.val * (n + 1) + 1 + t.val = (i.val * n + t.val) / n * (n + 1) + 1 + (i.val * n + t.val) % n
            rw [hdiv, hmod]
          exact hdisj.ne j ⟨i.val * n + t.val, by nlinarith [i.isLt, t.isLt]⟩ (hj.trans hmem)
        exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
      have hsm : slotMark g' = basisBits m localIndex := by
        rw [← basisBits_markerReg_extractIndex, QRegister.extractIndex_replaceIndex]
      change prodState vData (markOne0 hm) g' = _
      rw [prodState, hsd, hsm, markOne0]
      by_cases h1 : localIndex = e1
      · subst h1; simp [e1, Pi.single_eq_same]
      · have hne : basisBits m localIndex ≠ Pi.single ⟨0, hm⟩ 1 := by
          intro h; exact h1 ((basisBits m).injective (h.trans ((basisBits m).apply_symm_apply _).symm))
        simp [h1, Pi.single_eq_of_ne hne]
    simp_rw [hterm]
    rw [Finset.sum_eq_single e1]
    · simp only [↓reduceIte]
      have hcol := congrFun (markerLocalUnitary_mulVec_one hm α) ((markerReg n m).extractIndex g)
      rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
      rw [hcol, basisBits_markerReg_extractIndex]
      simp only [Pi.sub_apply, prodState]
      ring
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Now compare LHS and RHS pointwise via `Real.cos_two_mul` & `Real.sin_two_mul`!
  rw [hU_zero, Matrix.mulVec_add, parallelMarkingOracle_prodState_plus,
    parallelMarkingOracle_prodState_minus, Matrix.mulVec_add, hU_zero, hU_one]
  funext g
  simp only [Pi.add_apply, Pi.sub_apply, prodState]
  have hcos2 : (Real.cos (2 * α) : ℂ) * (Real.cos α : ℂ) +
      (Real.sin (2 * α) : ℂ) * (Real.sin α : ℂ) = (Real.cos α : ℂ) := by
    norm_cast
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 2 * Real.cos α * Real.sin_sq_add_cos_sq α
  have hsin2 : (Real.cos (2 * α) : ℂ) * (Real.sin α : ℂ) -
      (Real.sin (2 * α) : ℂ) * (Real.cos α : ℂ) = -(Real.sin α : ℂ) := by
    norm_cast
    rw [Real.cos_two_mul, Real.sin_two_mul]
    ring
  rcases zmod2_eq_zero_or_one (markParity S (slotData g)) with hp0 | hp1
  · have hnotO : slotData g ∉ oddSet (m := m) S := by simp [oddSet, hp0]
    have hkO : ketOdd S (slotData g) = 0 := by simp [ketOdd, hnotO]
    have hz0 : ((((-1 : ℤˣ) ^ (0 : ZMod 2) : ℤˣ) : ℤ) : ℂ) = 1 := by
      have : (((-1 : ℤˣ) ^ (0 : ZMod 2) : ℤˣ) : ℤ) = 1 := by decide
      exact_mod_cast this
    rw [hp0, hkO, hz0]
    ring
  · have hnotE : slotData g ∉ evenSet (m := m) S := by simp [evenSet, hp1]
    have hkE : ketEven S (slotData g) = 0 := by simp [ketEven, hnotE]
    have hz1 : ((((-1 : ℤˣ) ^ (1 : ZMod 2) : ℤˣ) : ℤ) : ℂ) = -1 := by
      have : (((-1 : ℤˣ) ^ (1 : ZMod 2) : ℤˣ) : ℤ) = -1 := by decide
      exact_mod_cast this
    rw [hp1, hkE, hz1]
    linear_combination
      (a * ketOdd S (slotData g) * markPlus (slotMark g)) * (-hcos2) +
      (a * ketOdd S (slotData g) * markMinus (slotMark g)) * (-hsin2)

/-- Exact action of `uDiffuserData` on `|v(φ)⟩ ⊗ |0…0⟩`: reflects `φ ↦ 2 θ - φ`! -/
theorem diffuser_ketAngle_action {n m k : ℕ} (hreg : wmRegime n m k = true)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) (φ : ℝ) :
    ((dataReg n m).embedUnitary (Grover.diffuserUnitary (n := n * m))).1 *ᵥ
      prodState (ketAngle S φ) markZero =
    prodState (ketAngle S (2 * thetaOdd n m k - φ)) markZero := by
  obtain ⟨hp_lo, hp_hi⟩ := pOdd_bounds hreg
  have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
  have hNpos : (0 : ℝ) < (2 ^ (n * m) : ℝ) := by positivity
  have hp_pos : 0 < pOdd n m k := by
    have : (0 : ℝ) < (m * k : ℝ) / (2 ^ n : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.2.1
      positivity
    have hle : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
      linarith
    nlinarith
  have hp_lt1 : pOdd n m k < 1 := by
    have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
    have hle : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hodd_card : ((oddSet (m := m) S).card : ℝ) = pOdd n m k * (2 ^ (n * m) : ℝ) := by
    have hc := card_oddSet_div (m := m) S
    rw [hS] at hc
    exact (div_eq_iff hNpos.ne').mp hc
  have heven_card : ((evenSet (m := m) S).card : ℝ) = (1 - pOdd n m k) * (2 ^ (n * m) : ℝ) := by
    have htot : (oddSet (m := m) S).card + (evenSet (m := m) S).card = 2 ^ (n * m) := by
      have heq : evenSet (m := m) S = Finset.univ.filter (fun x : Fin m → Fin (2 ^ n) ↦ ¬ markParity S x = 1) := by
        ext x; simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (markParity S x) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [heq, oddSet, card_filter_add_not]
      simp [Fintype.card_fun, pow_mul]
    have hcast : ((oddSet (m := m) S).card : ℝ) + ((evenSet (m := m) S).card : ℝ) = (2 ^ (n * m) : ℝ) := by
      exact_mod_cast htot
    linarith
  have hsinθ : Real.sin (thetaOdd n m k) = Real.sqrt (pOdd n m k) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (pOdd n m k)]) (Real.sqrt_le_one.mpr hp_lt1.le)
  have hcosθ : Real.cos (thetaOdd n m k) = Real.sqrt (1 - pOdd n m k) := by
    rw [thetaOdd, Real.cos_arcsin, Real.sq_sqrt hp_pos.le]
  -- Evaluate `(diffuserMatrix *ᵥ ketAngle S φ)` directly from `(2 / 2^(nm)) * (∑ y, ketAngle S φ y) - ketAngle S φ x`!
  have hsum_ket :
      (∑ x : Fin m → Fin (2 ^ n), ketAngle S φ x) =
        ((Real.sqrt (2 ^ (n * m) : ℝ) * Real.cos (φ - thetaOdd n m k)) : ℂ) := by
    have hodd_sum : (∑ x : Fin m → Fin (2 ^ n), ketOdd S x) =
        (Real.sqrt ((oddSet (m := m) S).card : ℝ) : ℂ) := by
      have hcard_pos : (0 : ℝ) < ((oddSet (m := m) S).card : ℝ) := by rw [hodd_card]; positivity
      simp only [ketOdd, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ x ∈ oddSet (m := m) S) =
          oddSet (m := m) S := by ext x; simp
      rw [hfilt]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, mul_one_div, Real.div_sqrt]
    have heven_sum : (∑ x : Fin m → Fin (2 ^ n), ketEven S x) =
        (Real.sqrt ((evenSet (m := m) S).card : ℝ) : ℂ) := by
      have hcard_pos : (0 : ℝ) < ((evenSet (m := m) S).card : ℝ) := by rw [heven_card]; positivity
      simp only [ketEven, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ x ∈ evenSet (m := m) S) =
          evenSet (m := m) S := by ext x; simp
      rw [hfilt]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, mul_one_div, Real.div_sqrt]
    simp only [ketAngle, Finset.sum_add_distrib, ← Finset.mul_sum, hodd_sum, heven_sum]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    rw [hodd_card, heven_card, Real.sqrt_mul hp_pos.le, Real.sqrt_mul (by linarith),
      ← hsinθ, ← hcosθ, Real.cos_sub]
    ring
  funext g
  rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_apply]
  -- Reindex sum over `localIndex : Fin (2 ^ (n * m))` via `dataTupleEquiv n m`, keeping `slotMark g` fixed!
  have hmark_const : ∀ localIndex : Fin (2 ^ (n * m)),
      let g' := (dataReg n m).replaceIndex g localIndex
      slotMark g' = slotMark g ∧ slotData g' = dataTupleEquiv n m localIndex := by
    intro localIndex
    set g' := (dataReg n m).replaceIndex g localIndex
    constructor
    · funext i
      simp only [slotMark]
      have hout : markerWire n m i ∉ Set.range (dataReg n m).wires := by
        rintro ⟨idx, hidx⟩
        exact (markerReg_disjoint_dataReg n m).ne i idx hidx.symm
      exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
    · rw [← dataTupleEquiv_extractIndex, QRegister.extractIndex_replaceIndex]
  have hrew : (∑ localIndex : Fin (2 ^ (n * m)),
      (Grover.diffuserUnitary (n := n * m)).1 ((dataReg n m).extractIndex g) localIndex *
        prodState (ketAngle S φ) markZero
          ((dataReg n m).basisSplitEquiv.symm (localIndex, ((dataReg n m).basisSplitEquiv g).2))) =
      ((2 / (2 ^ (n * m) : ℂ)) * (∑ x : Fin m → Fin (2 ^ n), ketAngle S φ x) -
        ketAngle S φ (slotData g)) * markZero (slotMark g) := by
    have hstep : ∀ localIndex : Fin (2 ^ (n * m)),
        (Grover.diffuserUnitary (n := n * m)).1 ((dataReg n m).extractIndex g) localIndex *
          prodState (ketAngle S φ) markZero ((dataReg n m).replaceIndex g localIndex) =
        ((2 / (2 ^ (n * m) : ℂ)) * ketAngle S φ (dataTupleEquiv n m localIndex) -
          (if (dataReg n m).extractIndex g = localIndex then ketAngle S φ (slotData g) else 0)) *
          markZero (slotMark g) := by
      intro localIndex
      obtain ⟨hsm, hsd⟩ := hmark_const localIndex
      rw [prodState, hsm, hsd, Grover.diffuserUnitary_coe, Grover.diffuserMatrix, Matrix.sub_apply,
        Matrix.of_apply, Matrix.one_apply]
      split_ifs with heq
      · subst heq
        rw [dataTupleEquiv_extractIndex]
        ring
      · ring
    simp_rw [show ∀ localIndex,
        (dataReg n m).basisSplitEquiv.symm (localIndex, ((dataReg n m).basisSplitEquiv g).2) =
          (dataReg n m).replaceIndex g localIndex from fun _ ↦ rfl]
    simp_rw [hstep, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [(dataTupleEquiv n m).sum_comp (ketAngle S φ)]
  rw [hrew, hsum_ket, prodState]
  congr 1
  -- Check coefficient on `oddSet S` and `evenSet S`!
  set x := slotData g
  have hodd_inv : (2 / (2 ^ (n * m) : ℝ)) * Real.sqrt (2 ^ (n * m) : ℝ) =
      2 * Real.sin (thetaOdd n m k) * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) := by
    rw [hodd_card, Real.sqrt_mul hp_pos.le, ← hsinθ]
    have hs : 0 < Real.sqrt (2 ^ (n * m) : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsp : 0 < Real.sin (thetaOdd n m k) := by rw [hsinθ]; exact Real.sqrt_pos.mpr hp_pos
    field_simp [hNpos.ne', hs.ne', hsp.ne']
    rw [Real.sq_sqrt hNpos.le]
  have heven_inv : (2 / (2 ^ (n * m) : ℝ)) * Real.sqrt (2 ^ (n * m) : ℝ) =
      2 * Real.cos (thetaOdd n m k) * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) := by
    rw [heven_card, Real.sqrt_mul (by linarith), ← hcosθ]
    have hs : 0 < Real.sqrt (2 ^ (n * m) : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsp : 0 < Real.cos (thetaOdd n m k) := by rw [hcosθ]; exact Real.sqrt_pos.mpr (by linarith)
    field_simp [hNpos.ne', hs.ne', hsp.ne']
    rw [Real.sq_sqrt hNpos.le]
  rcases zmod2_eq_zero_or_one (markParity S x) with hx0 | hx1
  · have hmemE : x ∈ evenSet (m := m) S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
    have hnotO : x ∉ oddSet (m := m) S := by simp [oddSet, hx0]
    simp only [ketAngle, ketOdd, ketEven, hmemE, hnotO, ↓reduceIte, mul_zero, zero_add]
    have htrig : 2 * Real.cos (thetaOdd n m k) * Real.cos (φ - thetaOdd n m k) - Real.cos φ =
        Real.cos (2 * thetaOdd n m k - φ) := by
      rw [Real.cos_sub, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
      ring
    have hR : (2 / (2 ^ (n * m) : ℝ)) * (Real.sqrt (2 ^ (n * m) : ℝ) * Real.cos (φ - thetaOdd n m k)) -
        Real.cos φ * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) =
        Real.cos (2 * thetaOdd n m k - φ) * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) := by
      calc (2 / (2 ^ (n * m) : ℝ)) * (Real.sqrt (2 ^ (n * m) : ℝ) * Real.cos (φ - thetaOdd n m k)) -
              Real.cos φ * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ))
          = ((2 / (2 ^ (n * m) : ℝ)) * Real.sqrt (2 ^ (n * m) : ℝ)) * Real.cos (φ - thetaOdd n m k) -
              Real.cos φ * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) := by ring
        _ = (2 * Real.cos (thetaOdd n m k) * Real.cos (φ - thetaOdd n m k) - Real.cos φ) *
              (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) := by rw [heven_inv]; ring
        _ = Real.cos (2 * thetaOdd n m k - φ) * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) := by rw [htrig]
    simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hR
  · have hmemO : x ∈ oddSet (m := m) S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
    have hnotE : x ∉ evenSet (m := m) S := by simp [evenSet, hx1]
    simp only [ketAngle, ketOdd, ketEven, hmemO, hnotE, ↓reduceIte, mul_zero, add_zero]
    have htrig : 2 * Real.sin (thetaOdd n m k) * Real.cos (φ - thetaOdd n m k) - Real.sin φ =
        Real.sin (2 * thetaOdd n m k - φ) := by
      rw [Real.cos_sub, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination 2 * Real.sin φ * Real.sin_sq_add_cos_sq (thetaOdd n m k)
    have hR : (2 / (2 ^ (n * m) : ℝ)) * (Real.sqrt (2 ^ (n * m) : ℝ) * Real.cos (φ - thetaOdd n m k)) -
        Real.sin φ * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) =
        Real.sin (2 * thetaOdd n m k - φ) * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) := by
      calc (2 / (2 ^ (n * m) : ℝ)) * (Real.sqrt (2 ^ (n * m) : ℝ) * Real.cos (φ - thetaOdd n m k)) -
              Real.sin φ * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ))
          = ((2 / (2 ^ (n * m) : ℝ)) * Real.sqrt (2 ^ (n * m) : ℝ)) * Real.cos (φ - thetaOdd n m k) -
              Real.sin φ * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) := by ring
        _ = (2 * Real.sin (thetaOdd n m k) * Real.cos (φ - thetaOdd n m k) - Real.sin φ) *
              (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) := by rw [hodd_inv]; ring
        _ = Real.sin (2 * thetaOdd n m k - φ) * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) := by rw [htrig]
    simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hR

/-- Exact 1-state `qWhile` loop-step theorem: on a pure `|ketAngle β₀, 0⟩` state with `σ res = 0`:
- Branch `res = 0` returns exact `(1 - pHitWM) • |ketAngle β₀, 0⟩⟨ketAngle β₀, 0|`!
- Branch `res = 1` returns exact `pHitWM • |ketOdd, 10…0⟩⟨ketOdd, 10…0|`! -/
theorem wmLoopBody_vec_branches {n m k : ℕ} (hm : 1 ≤ m) (hreg : wmRegime n m k = true)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) :
    let U := (markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k))
    let O := parallelMarkingOracle m S
    let D := (dataReg n m).embedUnitary (Grover.diffuserUnitary (n := n * m))
    let P0 := (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 0
    let P1 := (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 1
    let ψ0 := prodState (ketAngle S (betaHold n m k)) markZero
    (D.1 * P0 * U⁻¹.1 * O.1 * U.1) *ᵥ ψ0 =
      ((Real.cos (betaHold n m k) / Real.cos (betaHold n m k - 2 * thetaOdd n m k)) : ℂ) • ψ0 ∧
    (P1 * U⁻¹.1 * O.1 * U.1) *ᵥ ψ0 =
      ((Real.sin (betaHold n m k) * Real.sin (2 * gammaWM n m k)) : ℂ) •
        prodState (ketOdd S) (markOne0 hm) := by
  intro U O D P0 P1 ψ0
  obtain ⟨hcos2γ, _, _, _, _⟩ := wm_trig_identities hreg
  obtain ⟨hθ_pos, hθ_le, hβ_gt, hβ_le, _⟩ := wmRegime_angle_bounds hreg
  set θ := thetaOdd n m k
  set β := betaHold n m k
  set γ := gammaWM n m k
  have hcosSub_pos : 0 < Real.cos (β - 2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsinβ_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hcosβ_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsand := wm_sandwich_action hm S γ (Real.sin β : ℂ) (Real.cos β : ℂ)
  -- Projectors `P0`, `P1` separate `markZero` (wire 0 = 0) from `markOne0 hm` (wire 0 = 1)!
  have hP0_zero : ∀ v, P0 *ᵥ prodState v markZero = prodState v markZero := by
    intro v; funext g
    rw [QRegister.basisOutcomeProjector_mulVec, prodState, markZero]
    by_cases h0 : slotMark g = 0
    · have hex : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).extractIndex g = 0 := by
        apply (basisBits 1).injective; funext i
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply, basisBits_zero]
        have := congrFun h0 ⟨0, hm⟩
        simpa [slotMark, markerWire] using this
      simp [hex]
    · simp [Pi.single_eq_of_ne h0]
  have hP0_one : ∀ v, P0 *ᵥ prodState v (markOne0 hm) = 0 := by
    intro v; funext g
    rw [QRegister.basisOutcomeProjector_mulVec, prodState, markOne0]
    by_cases h1 : slotMark g = Pi.single ⟨0, hm⟩ 1
    · have hex : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).extractIndex g ≠ 0 := by
        intro heq
        have hb := congrFun (congrArg (basisBits 1) heq) 0
        rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply, basisBits_zero] at hb
        have h10 := congrFun h1 ⟨0, hm⟩
        simp only [slotMark, markerWire, Pi.single_eq_same, zero_mul] at h10
        rw [h10] at hb
        exact one_ne_zero hb
      simp [hex]
    · simp [Pi.single_eq_of_ne h1]
  have hP1_zero : ∀ v, P1 *ᵥ prodState v markZero = 0 := by
    intro v; funext g
    rw [QRegister.basisOutcomeProjector_mulVec, prodState, markZero]
    by_cases h0 : slotMark g = 0
    · have hex : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).extractIndex g ≠ 1 := by
        intro heq
        have hb := congrFun (congrArg (basisBits 1) heq) 0
        rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply] at hb
        have h00 := congrFun h0 ⟨0, hm⟩
        simp only [slotMark, markerWire, Pi.zero_apply, zero_mul] at h00
        rw [h00] at hb
        exact zero_ne_one (hb.trans (by decide))
      simp [hex]
    · simp [Pi.single_eq_of_ne h0]
  have hP1_one : ∀ v, P1 *ᵥ prodState v (markOne0 hm) = prodState v (markOne0 hm) := by
    intro v; funext g
    rw [QRegister.basisOutcomeProjector_mulVec, prodState, markOne0]
    by_cases h1 : slotMark g = Pi.single ⟨0, hm⟩ 1
    · have hex : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).extractIndex g = 1 := by
        apply (basisBits 1).injective; funext i
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply]
        have h10 := congrFun h1 ⟨0, hm⟩
        simp only [slotMark, markerWire, Pi.single_eq_same, zero_mul] at h10
        exact h10.trans (by decide)
      simp [hex]
    · simp [Pi.single_eq_of_ne h1]
  -- Algebraic identity: `sin β * cos(2γ) = (cos β / cos(β - 2θ)) * sin(2θ - β)`!
  have hscale_odd : (Real.sin β : ℂ) * (Real.cos (2 * γ) : ℂ) =
      ((Real.cos β / Real.cos (β - 2 * θ)) : ℂ) * (Real.sin (2 * θ - β) : ℂ) := by
    norm_cast
    rw [hcos2γ, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      show 2 * θ - β = -(β - 2 * θ) by ring, Real.sin_neg]
    field_simp [hsinβ_pos.ne', hcosβ_pos.ne', hcosSub_pos.ne']
  have hscale_even : (Real.cos β : ℂ) =
      ((Real.cos β / Real.cos (β - 2 * θ)) : ℂ) * (Real.cos (2 * θ - β) : ℂ) := by
    norm_cast
    rw [show 2 * θ - β = -(β - 2 * θ) by ring, Real.cos_neg]
    field_simp [hcosSub_pos.ne']
  constructor
  · -- Branch 0:
    calc (D.1 * P0 * U⁻¹.1 * O.1 * U.1) *ᵥ ψ0
        = D.1 *ᵥ (P0 *ᵥ ((U⁻¹.1 * O.1 * U.1) *ᵥ ψ0)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D.1 *ᵥ prodState
            (fun x ↦ ((Real.sin β : ℂ) * (Real.cos (2 * γ) : ℂ)) * ketOdd S x +
              (Real.cos β : ℂ) * ketEven S x) markZero := by
            rw [show ψ0 = prodState (fun x ↦ (Real.sin β : ℂ) * ketOdd S x +
                (Real.cos β : ℂ) * ketEven S x) markZero from rfl, hsand, Matrix.mulVec_add,
              hP0_zero, hP0_one, add_zero]
      _ = D.1 *ᵥ (((Real.cos β / Real.cos (β - 2 * θ)) : ℂ) •
            prodState (ketAngle S (2 * θ - β)) markZero) := by
            congr 1; funext g
            simp only [Pi.smul_apply, smul_eq_mul, prodState, ketAngle]
            rw [hscale_odd]
            have hleft : (Real.cos β : ℂ) * ketEven S (slotData g) =
                ((Real.cos β / Real.cos (β - 2 * θ)) : ℂ) *
                  ((Real.cos (2 * θ - β) : ℂ) * ketEven S (slotData g)) := by
              conv_lhs => rw [hscale_even]
              ring
            rw [hleft]
            ring
      _ = ((Real.cos β / Real.cos (β - 2 * θ)) : ℂ) •
            (D.1 *ᵥ prodState (ketAngle S (2 * θ - β)) markZero) := Matrix.mulVec_smul ..
      _ = ((Real.cos β / Real.cos (β - 2 * θ)) : ℂ) • ψ0 := by
            rw [diffuser_ketAngle_action hreg hS (2 * θ - β),
              show 2 * θ - (2 * θ - β) = β by ring]
  · -- Branch 1:
    calc (P1 * U⁻¹.1 * O.1 * U.1) *ᵥ ψ0
        = P1 *ᵥ ((U⁻¹.1 * O.1 * U.1) *ᵥ ψ0) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = prodState (fun x ↦ ((Real.sin β : ℂ) * (Real.sin (2 * γ) : ℂ)) * ketOdd S x)
            (markOne0 hm) := by
            rw [show ψ0 = prodState (fun x ↦ (Real.sin β : ℂ) * ketOdd S x +
                (Real.cos β : ℂ) * ketEven S x) markZero from rfl, hsand, Matrix.mulVec_add,
              hP1_zero, hP1_one, zero_add]
      _ = ((Real.sin β * Real.sin (2 * γ)) : ℂ) • prodState (ketOdd S) (markOne0 hm) := by
            funext g; simp only [Pi.smul_apply, smul_eq_mul, prodState]; push_cast; ring

/-- Helper: pure state density matrix `pureStateDensity (c • ψ) = (‖c‖²) • pureStateDensity ψ`. -/
lemma pureStateDensity_smul {d : ℕ} (c : ℝ) (ψ : Fin d → ℂ) :
    pureStateDensity ((c : ℂ) • ψ) = ((c ^ 2 : ℝ) : ℂ) • pureStateDensity ψ := by
  ext i j
  simp only [pureStateDensity, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
  push_cast
  ring

/-- Normalization: `∑ g, ‖prodState (ketAngle S φ) markZero g‖² = 1` in `wmRegime`. -/
lemma normSq_ketAngle {n m k : ℕ} (hreg : wmRegime n m k = true)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) (φ : ℝ) :
    (∑ g : Fin (2 ^ ((n + 1) * m)), Complex.normSq (prodState (ketAngle S φ) markZero g)) = 1 := by
  have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
  obtain ⟨hp_lo, hp_hi⟩ := pOdd_bounds hreg
  have hNpos : (0 : ℝ) < (2 ^ (n * m) : ℝ) := by positivity
  have hp_pos : 0 < pOdd n m k := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.2.1
    have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
    have hx_le : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hx_pos : 0 < (m * k : ℝ) / (2 ^ n : ℝ) := by positivity
    nlinarith
  have hp_lt1 : pOdd n m k < 1 := by
    have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
    have hx_le : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hodd_pos : (0 : ℝ) < ((oddSet (m := m) S).card : ℝ) := by
    have hc := card_oddSet_div (m := m) S; rw [hS] at hc
    have := (div_eq_iff hNpos.ne').mp hc
    nlinarith
  have heven_pos : (0 : ℝ) < ((evenSet (m := m) S).card : ℝ) := by
    have htot : (oddSet (m := m) S).card + (evenSet (m := m) S).card = 2 ^ (n * m) := by
      have heq : evenSet (m := m) S = Finset.univ.filter (fun x : Fin m → Fin (2 ^ n) ↦ ¬ markParity S x = 1) := by
        ext x; simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (markParity S x) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [heq, oddSet, card_filter_add_not]
      simp [Fintype.card_fun, pow_mul]
    have hcast : ((oddSet (m := m) S).card : ℝ) + ((evenSet (m := m) S).card : ℝ) = (2 ^ (n * m) : ℝ) := by
      exact_mod_cast htot
    have hc := card_oddSet_div (m := m) S; rw [hS] at hc
    have := (div_eq_iff hNpos.ne').mp hc
    nlinarith
  rw [← (slotEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin m → Fin (2 ^ n),
      (∑ b : Fin m → ZMod 2,
        Complex.normSq (prodState (ketAngle S φ) markZero ((slotEquiv n m).symm (x, b)))) =
      Complex.normSq (ketAngle S φ x) := by
    intro x
    rw [Finset.sum_eq_single (0 : Fin m → ZMod 2)]
    · have hsd : slotData ((slotEquiv n m).symm (x, 0)) = x :=
        congrArg Prod.fst ((slotEquiv n m).apply_symm_apply (x, 0))
      have hsm : slotMark ((slotEquiv n m).symm (x, 0)) = 0 :=
        congrArg Prod.snd ((slotEquiv n m).apply_symm_apply (x, 0))
      simp [prodState, hsd, hsm, markZero, Pi.single_eq_same]
    · intro b _ hb
      have hsm : slotMark ((slotEquiv n m).symm (x, b)) = b :=
        congrArg Prod.snd ((slotEquiv n m).apply_symm_apply (x, b))
      simp [prodState, hsm, markZero, Pi.single_eq_of_ne hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  have hpoint : ∀ x : Fin m → Fin (2 ^ n),
      Complex.normSq (ketAngle S φ x) =
        if x ∈ oddSet (m := m) S then Real.sin φ ^ 2 / ((oddSet (m := m) S).card : ℝ)
        else Real.cos φ ^ 2 / ((evenSet (m := m) S).card : ℝ) := by
    intro x
    rcases zmod2_eq_zero_or_one (markParity S x) with hx0 | hx1
    · have hE : x ∈ evenSet (m := m) S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
      have hO : x ∉ oddSet (m := m) S := by simp [oddSet, hx0]
      simp only [ketAngle, ketOdd, ketEven, hE, hO, ↓reduceIte, mul_zero, zero_add]
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.normSq_ofReal]
      rw [mul_one_div, div_mul_div_comm, Real.mul_self_sqrt heven_pos.le, sq]
    · have hO : x ∈ oddSet (m := m) S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      have hE : x ∉ evenSet (m := m) S := by simp [evenSet, hx1]
      simp only [ketAngle, ketOdd, ketEven, hO, hE, ↓reduceIte, mul_zero, add_zero]
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.normSq_ofReal]
      rw [mul_one_div, div_mul_div_comm, Real.mul_self_sqrt hodd_pos.le, sq]
  simp_rw [hpoint, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hfiltO : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ x ∈ oddSet (m := m) S) =
      oddSet (m := m) S := by ext x; simp
  have hfiltE : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ x ∉ oddSet (m := m) S) =
      evenSet (m := m) S := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddSet, evenSet]
    rcases zmod2_eq_zero_or_one (markParity S x) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hfiltO, hfiltE, mul_div_cancel₀ _ hodd_pos.ne', mul_div_cancel₀ _ heven_pos.ne',
    Real.sin_sq_add_cos_sq]

/-- Exact 1-step `CQState` loop invariant: for any `Δ` whose every branch has `σ res = 0` and
quantum density matrix `(Δ σ).1.trace • |ψ(β₀)⟩⟨ψ(β₀)|`, executing `wmLoopBody` and restricting
to `σ res = 0` scales EVERY branch by exact `(1 - pHitWM)`! -/
theorem wmLoopBody_active_scale {res : Var} {n m k : ℕ} (hm : 1 ≤ m)
    (hreg : wmRegime n m k = true) {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hres : ∀ σ, Δ σ ≠ 0 → σ res = 0)
    (hmat : ∀ σ, (Δ σ).1.mat = ((Δ σ).1.trace : ℂ) •
      pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero)) :
    let body := (wmLoopBody res n m k hm).compile QProg.qAssign (parallelMarkingOracle m S)
    let Δ' := ((interp body).toStateFun Δ).restrict (fun σ ↦ σ res = 0)
    (∀ σ, Δ' σ ≠ 0 → σ res = 0) ∧
    (∀ σ, (Δ' σ).1.mat = ((1 - pHitWM n m k : ℝ) : ℂ) • (Δ σ).1.mat) ∧
    Δ'.trace = NNReal.mk (1 - pHitWM n m k) (by linarith [(wm_trig_identities hreg).2.2.2.2]) * Δ.trace := by
  intro body Δ'
  obtain ⟨_, _, hone_sub, hp_pos, hp_lt1⟩ := wm_trig_identities hreg
  obtain ⟨hbr0, hbr1⟩ := wmLoopBody_vec_branches hm hreg hS
  set ψ0 := prodState (ketAngle S (betaHold n m k)) markZero
  set c0 := Real.cos (betaHold n m k) / Real.cos (betaHold n m k - 2 * thetaOdd n m k)
  -- Track `Δ'` algebraically through `wmLoopBody`:
  -- `uMarker γ ;; O_S ;; uMarkerInv γ ;; measure res (singleton 0) ;; qIf (res = 0) uDiffuserData skip`,
  -- then restrict to `σ res = 0` (which kills outcome `1`, leaving ONLY outcome `0` with `uDiffuserData`!).
  have hΔ'_mat : ∀ σ, (Δ' σ).1.mat = ((1 - pHitWM n m k : ℝ) : ℂ) • (Δ σ).1.mat := by
    intro σ
    by_cases hσ : σ res = 0
    · -- Since every `τ` in `Δ`'s support already satisfies `τ res = 0`, `Store.subst τ res 0 = τ`!
      have hsubst : ∀ τ : Store Var, Δ τ ≠ 0 → τ.subst res (0 : Store.Expr Var) = τ := by
        intro τ hτ
        simpa [hres τ hτ] using Store.subst_self_eq τ res
      -- Conjugation of `pureStateDensity ψ0` by `D * P0 * U⁻¹ * O * U` equals `(c0^2) • pureStateDensity ψ0`!
      set K0 : Matrix (Fin (2 ^ ((n + 1) * m))) (Fin (2 ^ ((n + 1) * m))) ℂ :=
        ((dataReg n m).embedUnitary (Grover.diffuserUnitary (n := n * m))).1 *
        (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 0 *
        ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹.1 *
        (parallelMarkingOracle m S).1 *
        ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k))).1
      have hconj : K0 * pureStateDensity ψ0 * K0ᴴ = ((1 - pHitWM n m k : ℝ) : ℂ) • pureStateDensity ψ0 := by
        rw [matrix_conj_pureStateDensity, hbr0, ← Complex.ofReal_div, pureStateDensity_smul, hone_sub]
      -- Unfold `interp body` using `cqState_qAssign_iPhase` and `CQState.restrict`!
      simp only [Δ', body, wmLoopBody, uMarker, uMarkerInv, uDiffuserData,
        OracleDynamicCircuit.compile_seq,
        OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_oracle,
        OracleDynamicCircuit.compile_measure, OracleDynamicCircuit.compile_qIf,
        OracleDynamicCircuit.compile_skip, QProg.measureRegister, interp,
        QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement,
        QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_pure, cqState_qAssign_iPhase,
        QRegister.whole_embedUnitary]
      -- The `res = 1` branch of `qMeasurement` vanishes under `restrict (· res = 0)`,
      -- and the `res = 0` branch fixes every `τ` in `supp(Δ)` via `hsubst` and applies `K0`!
      simp only [CQState.restrict_coe, hσ, ↓reduceIte, not_true_eq_false, CQState.add_coe,
        PartialDensityOperator.add_coe, HermitianMat.mat_add, PartialDensityOperator.val_zero,
        HermitianMat.mat_zero, add_zero, CQState.qAssign_val,
        PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, CQState.qMeasurement,
        CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum, CQState.assign,
        CQState.map_coe_coe]
      -- Outcome `1 : Fin 2` assigns `res := 1`, so its fiber over `σ` (`σ res = 0`) is empty!
      have hfib1 : ∀ τ : Store Var, τ.subst res ((1 : Fin 2).val : Store.Expr Var) ≠ σ := by
        intro τ hEq
        have := congrFun hEq res
        simp [Store.subst, hσ] at this
      have hsum_zero : (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
          ((((Δ.qAssign ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))).qAssign
            (parallelMarkingOracle m S)).qAssign
            (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹)).conj
            ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
            ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 1)
            τ.1).1) = 0 := by
        haveI : IsEmpty {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ} :=
          ⟨fun x ↦ hfib1 x.1 x.2⟩
        exact tsum_empty
      -- Outcome `0 : Fin 2` assigns `res := 0`: the unique nonzero element in the fiber over `σ` is `σ` itself!
      have hfib0_only : ∀ τ : Store Var, τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ →
          τ ≠ σ → Δ τ = 0 := by
        intro τ hEq hne
        by_contra hnz
        exact hne ((hsubst τ hnz).symm.trans hEq)
      have hterm0 : (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
          ((((Δ.qAssign ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))).qAssign
            (parallelMarkingOracle m S)).qAssign
            (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹)).conj
            ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
            ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 0)
            τ.1).1).mat =
          (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 0 *
            (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹.1 *
              ((parallelMarkingOracle m S).1 *
                (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k))).1 *
                  (Δ σ).1.mat *
                  ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k))).1ᴴ) *
                (parallelMarkingOracle m S).1ᴴ) *
              ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹.1ᴴ) *
            ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 0)ᴴ := by
        have hself : σ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ := by
          simpa [hσ] using Store.subst_self_eq σ res
        rw [tsum_eq_single ⟨σ, hself⟩]
        · rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat, cqState_qAssign_mat]
          simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
        · rintro ⟨τ, hτ⟩ hne
          have hτne : τ ≠ σ := fun h ↦ hne (Subtype.ext h)
          have hΔ0 : Δ τ = 0 := hfib0_only τ hτ hτne
          ext1
          rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat, cqState_qAssign_mat]
          simp [hΔ0]
      have hsum2 :
          (∑ i : Fin (2 ^ 1),
            (∑' τ : {τ : Store Var // τ.subst res (i.val : Store.Expr Var) = σ},
              ((((Δ.qAssign ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))).qAssign
                (parallelMarkingOracle m S)).qAssign
                (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹)).conj
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 i)
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one i)
                τ.1).1).mat) =
          (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
              ((((Δ.qAssign ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))).qAssign
                (parallelMarkingOracle m S)).qAssign
                (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹)).conj
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 0)
                τ.1).1).mat +
          (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
              ((((Δ.qAssign ((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))).qAssign
                (parallelMarkingOracle m S)).qAssign
                (((markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k)))⁻¹)).conj
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 1)
                τ.1).1).mat :=
        Fin.sum_univ_two _
      rw [hsum2, hsum_zero, HermitianMat.mat_zero, add_zero, hterm0, hmat σ]
      calc _ = ((Δ σ).1.trace : ℂ) • (K0 * pureStateDensity ψ0 * K0ᴴ) := by
                simp only [K0, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
        _ = ((1 - pHitWM n m k : ℝ) : ℂ) • (((Δ σ).1.trace : ℂ) • pureStateDensity ψ0) := by
                rw [hconj, smul_comm]
    · have hΔ0 : Δ σ = 0 := by
        by_contra hnz; exact hσ (hres σ hnz)
      simp [Δ', CQState.restrict_coe, hσ, hΔ0]
  refine ⟨fun σ hnz ↦ ?_, hΔ'_mat, ?_⟩
  · by_contra hσ
    exact hnz (by simp [Δ', CQState.restrict_coe, hσ])
  · ext
    rw [CQState.coe_trace_eq_tsum, NNReal.coe_mul, NNReal.coe_mk, CQState.coe_trace_eq_tsum,
      ← tsum_mul_left]
    refine tsum_congr fun σ ↦ ?_
    have htr : ((Δ' σ).1.trace : ℂ) = ((1 - pHitWM n m k : ℝ) : ℂ) * ((Δ σ).1.trace : ℂ) := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
      have hmat_tr := congrArg Matrix.trace (hΔ'_mat σ)
      rw [Matrix.trace_smul, smul_eq_mul] at hmat_tr
      have h1 : (Δ' σ).1.mat.trace.im = 0 := hermitian_trace_im (Δ' σ).1
      have h2 : (Δ σ).1.mat.trace.im = 0 := hermitian_trace_im (Δ σ).1
      exact Complex.ext (by simpa [Complex.mul_re, h1, h2] using congrArg Complex.re hmat_tr)
        (by simp)
    exact_mod_cast htr

/-- Exact geometric `expectedIterations` of `wmLoopBody` via `Loops.expectedIterations_eq_geometric`! -/
theorem expectedIterations_wmLoop {res : Var} {n m k : ℕ} (hm : 1 ≤ m)
    (hreg : wmRegime n m k = true) {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hres : ∀ σ, Δ σ ≠ 0 → σ res = 0)
    (hmat : ∀ σ, (Δ σ).1.mat = ((Δ σ).1.trace : ℂ) •
      pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero)) :
    let body := (wmLoopBody res n m k hm).compile QProg.qAssign (parallelMarkingOracle m S)
    expectedIterations (fun σ ↦ σ res = 0) body Δ =
      Δ.trace * (ENNReal.ofReal (pHitWM n m k))⁻¹ := by
  intro body
  obtain ⟨_, _, _, hp_pos, hp_lt1⟩ := wm_trig_identities hreg
  set q : ℝ≥0 := NNReal.mk (1 - pHitWM n m k) (by linarith)
  have hiter : ∀ t : ℕ,
      (∀ σ, activeIter (fun σ ↦ σ res = 0) body t Δ σ ≠ 0 → σ res = 0) ∧
      (∀ σ, (activeIter (fun σ ↦ σ res = 0) body t Δ σ).1.mat =
        (((activeIter (fun σ ↦ σ res = 0) body t Δ σ).1.trace : ℝ) : ℂ) •
          pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero)) := by
    intro t
    induction t with
    | zero =>
        have hrestr : Δ.restrict (fun σ ↦ σ res = 0) = Δ := by
          refine Subtype.ext <| funext fun σ ↦ ?_
          by_cases h0 : Δ σ = 0 <;> simp [CQState.restrict_coe, h0, hres]
        simpa [activeIter_zero, hrestr] using ⟨hres, hmat⟩
    | succ t ih =>
        obtain ⟨hr, hm_next, _⟩ := wmLoopBody_active_scale hm hreg hS
          (activeIter (fun σ ↦ σ res = 0) body t Δ) ih.1 ih.2
        rw [activeIter_succ']
        refine ⟨hr, fun σ ↦ ?_⟩
        rw [hm_next σ, ih.2 σ, smul_smul]
        congr 1
        have htr : ((activeIter (fun σ ↦ σ res = 0) body (t + 1) Δ σ).1.trace : ℂ) =
            ((1 - pHitWM n m k : ℝ) : ℂ) *
              ((activeIter (fun σ ↦ σ res = 0) body t Δ σ).1.trace : ℂ) := by
          rw [activeIter_succ']
          have h1 := congrArg Matrix.trace (hm_next σ)
          rw [Matrix.trace_smul, smul_eq_mul] at h1
          have hi1 : (activeIter (fun σ ↦ σ res = 0) body t Δ σ).1.mat.trace.im = 0 :=
            hermitian_trace_im (activeIter (fun σ ↦ σ res = 0) body t Δ σ).1
          have hi2 : (((interp body).toStateFun
              (activeIter (fun σ ↦ σ res = 0) body t Δ)).restrict (fun σ ↦ σ res = 0) σ).1.mat.trace.im = 0 :=
            hermitian_trace_im (((interp body).toStateFun
              (activeIter (fun σ ↦ σ res = 0) body t Δ)).restrict (fun σ ↦ σ res = 0) σ).1
          rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
          exact Complex.ext (by simpa [Complex.mul_re, hi1, hi2] using congrArg Complex.re h1) (by simp)
        simpa [activeIter_succ'] using htr.symm
  have hgeo := expectedIterations_eq_geometric (guard := fun σ ↦ σ res = 0) (body := body)
    (state := Δ) (q := (q : ℝ≥0∞)) fun t ↦ by
      rw [activeIter_succ']
      obtain ⟨_, _, htr⟩ := wmLoopBody_active_scale hm hreg hS
        (activeIter (fun σ ↦ σ res = 0) body t Δ) (hiter t).1 (hiter t).2
      rw [htr, ENNReal.coe_mul]
  have hrestr : Δ.restrict (fun σ ↦ σ res = 0) = Δ := by
    refine Subtype.ext <| funext fun σ ↦ ?_
    by_cases h0 : Δ σ = 0 <;> simp [CQState.restrict_coe, h0, hres]
  rw [hgeo, hrestr]
  congr 2
  have h1q : (1 : ℝ≥0∞) - (q : ℝ≥0∞) = ENNReal.ofReal (pHitWM n m k) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.ofReal_eq_coe_nnreal hp_pos.le]
    congr 1; ext
    have hq1 : q ≤ 1 := by change (q : ℝ) ≤ 1; simp [q]; linarith
    simp [q, NNReal.coe_sub hq1]
  exact h1q

end Circuit

/-! ## 9. End-to-End Preparation, Extraction, Correctness, and Cost Theorems -/

section EndToEnd

variable {Var : Type} [DecidableEq Var]

/-- After `qset ;; measure res (singleton 0) ;; uDataHadamard ;; R × fullGroverStep`, any input
`Δ` enters the `qWhile` loop with trace `Δ.trace`, `σ res = 0` on its entire support, and pure
quantum state `|ketAngle S (betaHold n m k), 0…0⟩`! -/
theorem wmMainPrep_state {res : Var} {n m k : ℕ} (hm : 1 ≤ m) (hreg : wmRegime n m k = true)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) :
    let O := parallelMarkingOracle m S
    let prep : QProg Var (2 ^ ((n + 1) * m)) :=
      qset ;;
      (OracleDynamicCircuit.compile QProg.qAssign O
        (.seq (.measure res (QRegister.singleton ⟨0, by nlinarith⟩))
          (.seq (.step (uDataHadamard n m))
            (OracleDynamicCircuit.sequence (List.replicate (rampIters n m k) (fullGroverStep n m))))))
    let Δ_loop := (interp prep).toStateFun Δ
    Δ_loop.trace = Δ.trace ∧
    (∀ σ, Δ_loop σ ≠ 0 → σ res = 0) ∧
    (∀ σ, (Δ_loop σ).1.mat = ((Δ_loop σ).1.trace : ℂ) •
      pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero)) := by
  intro O prep Δ_loop
  -- Step A: `uDataHadamard` prepares `prodState (ketAngle S θ) markZero` from `basisState 0`!
  have hH0 : ((dataReg n m).embedUnitary (hadamardUnitary (q := n * m))).1 *ᵥ
      basisState (0 : Fin (2 ^ ((n + 1) * m))) =
      prodState (ketAngle S (thetaOdd n m k)) markZero := by
    have hreg_p := pOdd_bounds hreg
    have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
    have hNpos : (0 : ℝ) < (2 ^ (n * m) : ℝ) := by positivity
    have hp_pos : 0 < pOdd n m k := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.2.1
      have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
      have hx_le : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hx_pos : 0 < (m * k : ℝ) / (2 ^ n : ℝ) := by positivity
      nlinarith [hreg_p.1]
    have hp_lt1 : pOdd n m k < 1 := by
      have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
      have hx_le : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith [hreg_p.2]
    have hodd_card : ((oddSet (m := m) S).card : ℝ) = pOdd n m k * (2 ^ (n * m) : ℝ) := by
      have hc := card_oddSet_div (m := m) S; rw [hS] at hc
      exact (div_eq_iff hNpos.ne').mp hc
    have heven_card : ((evenSet (m := m) S).card : ℝ) = (1 - pOdd n m k) * (2 ^ (n * m) : ℝ) := by
      have htot : (oddSet (m := m) S).card + (evenSet (m := m) S).card = 2 ^ (n * m) := by
        have heq : evenSet (m := m) S = Finset.univ.filter (fun x : Fin m → Fin (2 ^ n) ↦ ¬ markParity S x = 1) := by
          ext x; simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_eq_zero_or_one (markParity S x) with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [heq, oddSet, card_filter_add_not]
        simp [Fintype.card_fun, pow_mul]
      have hcast : ((oddSet (m := m) S).card : ℝ) + ((evenSet (m := m) S).card : ℝ) = (2 ^ (n * m) : ℝ) := by
        exact_mod_cast htot
      linarith
    have hsinθ : Real.sin (thetaOdd n m k) = Real.sqrt (pOdd n m k) :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (pOdd n m k)]) (Real.sqrt_le_one.mpr hp_lt1.le)
    have hcosθ : Real.cos (thetaOdd n m k) = Real.sqrt (1 - pOdd n m k) := by
      rw [thetaOdd, Real.cos_arcsin, Real.sq_sqrt hp_pos.le]
    have hketθ : ∀ x : Fin m → Fin (2 ^ n),
        ketAngle (m := m) S (thetaOdd n m k) x = (1 / Real.sqrt (2 ^ (n * m) : ℝ) : ℂ) := by
      intro x
      rcases zmod2_eq_zero_or_one (markParity S x) with hx0 | hx1
      · have hE : x ∈ evenSet (m := m) S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
        have hO : x ∉ oddSet (m := m) S := by simp [oddSet, hx0]
        simp only [ketAngle, ketOdd, ketEven, hE, hO, ↓reduceIte, mul_zero, zero_add]
        have hR : Real.cos (thetaOdd n m k) * (1 / Real.sqrt ((evenSet (m := m) S).card : ℝ)) =
            1 / Real.sqrt (2 ^ (n * m) : ℝ) := by
          rw [hcosθ, heven_card, Real.sqrt_mul (by linarith)]
          have hs : 0 < Real.sqrt (1 - pOdd n m k) := Real.sqrt_pos.mpr (by linarith)
          field_simp [hs.ne']
        simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one] using
          congrArg Complex.ofReal hR
      · have hO : x ∈ oddSet (m := m) S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
        have hE : x ∉ evenSet (m := m) S := by simp [evenSet, hx1]
        simp only [ketAngle, ketOdd, ketEven, hO, hE, ↓reduceIte, mul_zero, add_zero]
        have hR : Real.sin (thetaOdd n m k) * (1 / Real.sqrt ((oddSet (m := m) S).card : ℝ)) =
            1 / Real.sqrt (2 ^ (n * m) : ℝ) := by
          rw [hsinθ, hodd_card, Real.sqrt_mul hp_pos.le]
          have hs : 0 < Real.sqrt (pOdd n m k) := Real.sqrt_pos.mpr hp_pos
          field_simp [hs.ne']
        simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one] using
          congrArg Complex.ofReal hR
    funext g
    rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_single_factors, prodState, hketθ]
    have hex0 : (dataReg n m).extractIndex (0 : Fin (2 ^ ((n + 1) * m))) = 0 := by
      apply (basisBits (n * m)).injective; funext i; simp [QRegister.basisBits_extractIndex, basisBits_zero]
    rw [hex0, QRegister.tensorState, hadamardUnitary_coe, Matrix.mulVec_single_one,
      Matrix.col_apply, hadamardMatrix_apply_zero]
    -- Environment of `dataReg n m` is the `m` marker wires: equals `0` iff `slotMark g = 0`!
    have henv_iff : ((dataReg n m).basisSplitEquiv g).2 =
        ((dataReg n m).basisSplitEquiv (0 : Fin (2 ^ ((n + 1) * m)))).2 ↔ slotMark g = 0 := by
      rw [QRegister.basisSplit_environment_eq_iff]
      constructor
      · intro hagree; funext i
        have hout : markerWire n m i ∉ Set.range (dataReg n m).wires := by
          rintro ⟨idx, hidx⟩; exact (markerReg_disjoint_dataReg n m).ne i idx hidx.symm
        simpa [slotMark, basisBits_zero] using hagree (markerWire n m i) hout
      · intro hmark0 q hq
        -- Every wire outside `dataReg n m` has `q.val % (n + 1) = 0`, hence is `markerWire n m i`!
        have hmod0 : q.val % (n + 1) = 0 := by
          by_contra hne
          have hn : n ≠ 0 := by
            intro h0; subst h0; simp only [wmRegime, decide_eq_true_eq, pow_zero] at hreg; nlinarith
          have hq_lt : q.val / (n + 1) < m := Nat.div_lt_of_lt_mul q.isLt
          have hrem_pos : 0 < q.val % (n + 1) := Nat.pos_of_ne_zero hne
          have hrem_lt : q.val % (n + 1) - 1 < n := by
            have := Nat.mod_lt q.val (by omega : 0 < n + 1); omega
          let idx : Fin (n * m) :=
            ⟨(q.val / (n + 1)) * n + (q.val % (n + 1) - 1), by nlinarith⟩
          apply hq
          refine ⟨idx, ?_⟩
          apply Fin.ext
          have hdiv : ((q.val / (n + 1)) * n + (q.val % (n + 1) - 1)) / n = q.val / (n + 1) := by
            rw [mul_comm (q.val / (n + 1)) n, Nat.mul_add_div (Nat.pos_of_ne_zero hn),
              Nat.div_eq_of_lt hrem_lt, add_zero]
          have hmod : ((q.val / (n + 1)) * n + (q.val % (n + 1) - 1)) % n = q.val % (n + 1) - 1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
          change ((dataReg n m).wires idx).val = q.val
          simp only [dataReg, hn, ↓reduceDIte, Function.Embedding.coeFn_mk,
            idx, hdiv, hmod]
          have := Nat.div_add_mod q.val (n + 1)
          rw [mul_comm (q.val / (n + 1)) (n + 1)]
          omega
        have hq_eq : q = markerWire n m ⟨q.val / (n + 1), Nat.div_lt_of_lt_mul q.isLt⟩ := by
          apply Fin.ext
          simp only [markerWire]
          have := Nat.div_add_mod q.val (n + 1)
          simp only [hmod0, add_zero] at this
          linarith [this, Nat.mul_comm (q.val / (n + 1)) (n + 1)]
        rw [hq_eq, basisBits_zero]
        exact congrFun hmark0 _
    rw [markZero]
    by_cases hm0 : slotMark g = 0
    · simp [hm0, henv_iff.mpr hm0, Pi.single_eq_same]
    · simp [hm0, mt henv_iff.mp hm0, Pi.single_eq_of_ne hm0]
  -- Step B: One `fullGroverStep` rotates `ketAngle S φ ↦ ketAngle S (φ + 2 * θ)`!
  have hstep : ∀ φ : ℝ,
      let U := (markerReg n m).embedUnitary (markerLocalUnitary m (π / 2))
      let D := (dataReg n m).embedUnitary (Grover.diffuserUnitary (n := n * m))
      (D.1 * U⁻¹.1 * O.1 * U.1) *ᵥ prodState (ketAngle S φ) markZero =
        prodState (ketAngle S (φ + 2 * thetaOdd n m k)) markZero := by
    intro φ U D
    have hsand := wm_sandwich_action hm S (π / 2) (Real.sin φ : ℂ) (Real.cos φ : ℂ)
    have hpi : 2 * (π / 2) = π := by ring
    rw [hpi, Real.cos_pi, Real.sin_pi] at hsand
    have hneg : prodState (m := m) (fun x : Fin m → Fin (2 ^ n) ↦
        (Real.sin φ : ℂ) * (-1 : ℂ) * ketOdd (m := m) S x +
        (Real.cos φ : ℂ) * ketEven (m := m) S x) (markZero (m := m)) =
        prodState (m := m) (ketAngle (m := m) S (-φ)) (markZero (m := m)) := by
      funext g; simp only [prodState, ketAngle, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]; ring
    have hzero : prodState (fun x ↦ (Real.sin φ : ℂ) * (0 : ℂ) * ketOdd S x) (markOne0 hm) = 0 := by
      funext g; simp [prodState]
    calc (D.1 * U⁻¹.1 * O.1 * U.1) *ᵥ prodState (ketAngle S φ) markZero
        = D.1 *ᵥ ((U⁻¹.1 * O.1 * U.1) *ᵥ prodState (ketAngle S φ) markZero) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D.1 *ᵥ prodState (ketAngle S (-φ)) markZero := by
            change D.1 *ᵥ ((U⁻¹.1 * O.1 * U.1) *ᵥ
              prodState (fun x ↦ (Real.sin φ : ℂ) * ketOdd S x + (Real.cos φ : ℂ) * ketEven S x)
                markZero) = _
            simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] at hsand
            rw [hsand, hzero, add_zero]
            simpa using congrArg (D.1 *ᵥ ·) hneg
      _ = prodState (ketAngle S (φ + 2 * thetaOdd n m k)) markZero := by
            rw [diffuser_ketAngle_action hreg hS (-φ), show 2 * thetaOdd n m k - -φ = φ + 2 * thetaOdd n m k by ring]
  -- Step C: Induction over `R` steps of `fullGroverStep`!
  have hrep : ∀ (r : ℕ) (φ : ℝ) (Δ0 : CQState (Store Var) (2 ^ ((n + 1) * m))),
      (∀ σ, Δ0 σ ≠ 0 → σ res = 0) →
      (∀ σ, (Δ0 σ).1.mat = ((Δ0 σ).1.trace : ℂ) • pureStateDensity (prodState (ketAngle S φ) markZero)) →
      let Δr := (interp ((OracleDynamicCircuit.sequence
        (List.replicate r (fullGroverStep (Var := Var) n m))).compile QProg.qAssign O)).toStateFun Δ0
      Δr.trace = Δ0.trace ∧
      (∀ σ, Δr σ ≠ 0 → σ res = 0) ∧
      (∀ σ, (Δr σ).1.mat = ((Δr σ).1.trace : ℂ) •
        pureStateDensity (prodState (ketAngle S (φ + 2 * (r : ℝ) * thetaOdd n m k)) markZero)) := by
    intro r
    induction r with
    | zero =>
        intro φ Δ0 hr0 hm0
        refine ⟨rfl, hr0, fun σ ↦ by simpa using hm0 σ⟩
    | succ r ih =>
        intro φ Δ0 hr0 hm0
        set stepProg := (fullGroverStep (Var := Var) n m).compile QProg.qAssign O
        set Δ1 := (interp stepProg).toStateFun Δ0
        have hstep_seq :
            (interp ((OracleDynamicCircuit.sequence
              (List.replicate (r + 1) (fullGroverStep (Var := Var) n m))).compile QProg.qAssign O)).toStateFun Δ0 =
            (interp ((OracleDynamicCircuit.sequence
              (List.replicate r (fullGroverStep (Var := Var) n m))).compile QProg.qAssign O)).toStateFun Δ1 := by
          simp [Δ1, stepProg, List.replicate_succ, OracleDynamicCircuit.sequence,
            OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind]
        rw [hstep_seq]
        have hΔ1_tr : Δ1.trace = Δ0.trace := by
          simp [Δ1, stepProg, fullGroverStep, interp, QMonad.Q.toStateFun_bind,
            QMonad.Q.toStateFun_qAssign]
        have hΔ1_pt : ∀ σ, (Δ1 σ).1.mat = ((Δ0 σ).1.trace : ℂ) •
            pureStateDensity (prodState (ketAngle S (φ + 2 * thetaOdd n m k)) markZero) := by
          intro σ
          simp only [Δ1, stepProg, fullGroverStep, uMarker, uMarkerInv, uDiffuserData,
            OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
            OracleDynamicCircuit.compile_oracle, interp, QMonad.Q.toStateFun_bind,
            QMonad.Q.toStateFun_qAssign, cqState_qAssign_iPhase, QRegister.whole_embedUnitary,
            CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, hm0 σ]
          set U := (markerReg n m).embedUnitary (markerLocalUnitary m (π / 2))
          set D := (dataReg n m).embedUnitary (Grover.diffuserUnitary (n := n * m))
          calc _ = ((Δ0 σ).1.trace : ℂ) •
                ((D.1 * U⁻¹.1 * O.1 * U.1) *
                  pureStateDensity (prodState (ketAngle S φ) markZero) *
                  (D.1 * U⁻¹.1 * O.1 * U.1)ᴴ) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = ((Δ0 σ).1.trace : ℂ) •
                pureStateDensity (prodState (ketAngle S (φ + 2 * thetaOdd n m k)) markZero) := by
                rw [matrix_conj_pureStateDensity, hstep φ]
        have hΔ1_tr_pt : ∀ σ, (Δ1 σ).1.trace = (Δ0 σ).1.trace := fun σ ↦ by
          simp only [Δ1, stepProg, fullGroverStep, OracleDynamicCircuit.compile_seq,
            OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_oracle, interp,
            QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_qAssign, qAssign_apply_trace]
        have hΔ1_res : ∀ σ, Δ1 σ ≠ 0 → σ res = 0 := fun σ hnz ↦ by
          apply hr0 σ
          intro h0; apply hnz
          rw [← PartialDensityOperator.trace_eq_zero, ← NNReal.coe_inj,
            PartialDensityOperator.coe_trace, hΔ1_tr_pt σ, h0]; simp
        have hΔ1_mat : ∀ σ, (Δ1 σ).1.mat = ((Δ1 σ).1.trace : ℂ) •
            pureStateDensity (prodState (ketAngle S (φ + 2 * thetaOdd n m k)) markZero) := fun σ ↦ by
          rw [hΔ1_tr_pt σ, hΔ1_pt σ]
        obtain ⟨htr, hres_r, hmat_r⟩ := ih (φ + 2 * thetaOdd n m k) Δ1 hΔ1_res hΔ1_mat
        refine ⟨htr.trans hΔ1_tr, hres_r, fun σ ↦ ?_⟩
        convert hmat_r σ using 4
        push_cast; ring
  -- Step D: Combine `qset ;; measure res (singleton 0) ;; uDataHadamard` with `hrep`!
  set Δ1 := Δ.qSet
  set Δ2 := Δ1.qMeasurement res
    (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement
  set Δ3 := Δ2.qAssign (uDataHadamard n m)
  have hΔ2_tr : Δ2.trace = Δ.trace := by
    rw [CQState.trace_qMeasurement_of_complete, CQState.trace_qSet]
  -- Contraction proof for the single-wire outcome projectors (`P oᴴ * P o ≤ 1`), taken from the
  -- complete measurement itself (no local `LE` instance needed):
  have hPle := fun o : Fin (2 ^ 1) ↦
    (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one o
  -- Two-outcome sum split over `Fin (2 ^ 1)` (avoids `Fin 2` vs `Fin (2 ^ 1)` matching issues):
  have hsplit2 : ∀ f : Fin (2 ^ 1) → Operator (2 ^ ((n + 1) * m)), ∑ i, f i = f 0 + f 1 :=
    fun f ↦ Fin.sum_univ_two f
  have hΔ2_res : ∀ σ, Δ2 σ ≠ 0 → σ res = 0 := by
    intro σ hnz
    by_contra hσ
    apply hnz
    ext1; ext1
    simp only [Δ2, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum,
      Fin.sum_univ_two, CQState.assign, CQState.map_coe_coe, PartialDensityOperator.val_zero,
      HermitianMat.mat_zero]
    -- Outcome 0 has empty fiber because `σ res ≠ 0`!
    haveI hfib0 : IsEmpty {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ} :=
      ⟨fun x ↦ hσ (by have := congrFun x.2 res; simpa [Store.subst] using this.symm)⟩
    -- Outcome 1 has `P 1 * |0⟩⟨0| * P 1† = 0`!
    have hterm1 : ∀ τ : Store Var,
        (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1) (hPle 1) τ).1 = 0 := by
      intro τ; ext1
      rw [cqState_conj_mat, HermitianMat.mat_zero]
      simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply, Δ1]
      have hsingle_mat : (Δ.qSet τ).1.mat =
          ((Δ τ).1.trace : ℂ) • pureStateDensity (basisState 0) := by
        rw [CQState.qSet_val, PartialDensityOperator.single_coe]
        ext a b
        rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
        · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply]
        · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
            hb, hb.symm]
        · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
            ha, ha.symm]
        · by_cases hab : a = b <;>
            simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
              ha, ha.symm, hb, hb.symm, hab]
      rw [hsingle_mat, Matrix.mul_smul, Matrix.smul_mul, matrix_conj_pureStateDensity]
      have hP10 : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 1 *ᵥ
          basisState (0 : Fin (2 ^ ((n + 1) * m))) = 0 := by
        rw [QRegister.basisOutcomeProjector_mulVec_single]
        have hex : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).extractIndex 0 = 0 := by
          apply (basisBits 1).injective; funext i
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply, basisBits_zero, basisBits_zero]
          all_goals rfl
        simp [hex]
      rw [hP10]
      simp [pureStateDensity]
    have h0sum : (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
        (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
          (hPle 0) τ.1).1) = 0 :=
      tsum_empty
    have h1sum : (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
        (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
          (hPle 1) τ.1).1) = 0 :=
      Eq.trans (tsum_congr fun τ ↦ hterm1 τ.1) tsum_zero
    have hkey : (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
          (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
            (hPle 0) τ.1).1).mat +
        (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
          (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
            (hPle 1) τ.1).1).mat = 0 := by
      rw [h0sum, h1sum, HermitianMat.mat_zero, add_zero]
    try rw [hsplit2]
    exact hkey
  have hΔ2_mat : ∀ σ, (Δ2 σ).1.mat = ((Δ2 σ).1.trace : ℂ) • pureStateDensity (basisState 0) := by
    intro σ
    by_cases hσ : σ res = 0
    · -- On `σ res = 0`, every `τ` in outcome 0's fiber contributes `((Δ τ).1.trace) • |0⟩⟨0|`,
      -- while outcome 1 contributes `0`!
      have hmat_sum : (Δ2 σ).1.mat =
          (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
            ((Δ τ.1).1.trace : ℂ)) • pureStateDensity (basisState 0) := by
        haveI hfib1 : IsEmpty {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ} :=
          ⟨fun x ↦ by have := congrFun x.2 res; simp [Store.subst, hσ] at this⟩
        have hP00 : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 0 *ᵥ
            basisState (0 : Fin (2 ^ ((n + 1) * m))) = basisState 0 := by
          rw [QRegister.basisOutcomeProjector_mulVec_single]
          have hex : (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).extractIndex 0 = 0 := by
            apply (basisBits 1).injective; funext i
            have hi : i = 0 := Subsingleton.elim i 0; subst hi
            rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply, basisBits_zero, basisBits_zero]
            all_goals rfl
          simp [hex]
        have hpt : ∀ τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
            ((Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0) (hPle 0) τ.1).1).mat =
              ((Δ τ.1).1.trace : ℂ) • pureStateDensity (basisState 0) := by
          intro τ
          rw [cqState_conj_mat]
          simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply, Δ1]
          have hsingle_mat : (Δ.qSet τ.1).1.mat =
              ((Δ τ.1).1.trace : ℂ) • pureStateDensity (basisState 0) := by
            rw [CQState.qSet_val, PartialDensityOperator.single_coe]
            ext a b
            rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
            · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply]
            · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
                hb, hb.symm]
            · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
                ha, ha.symm]
            · by_cases hab : a = b <;>
                simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
                  ha, ha.symm, hb, hb.symm, hab]
          rw [hsingle_mat, Matrix.mul_smul, Matrix.smul_mul, matrix_conj_pureStateDensity, hP00]
        -- Summability of the fiber traces (needed to pull the constant density out of the `tsum`):
        have hsumm : Summable (fun τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ} ↦
            ((Δ τ.1).1.trace : ℂ)) := by
          apply Complex.summable_ofReal.mpr
          exact Δ.summable_trace_val.subtype {τ | τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ}
        rw [← (hsumm.hasSum.smul_const (pureStateDensity (basisState (0 : Fin (2 ^ ((n + 1) * m)))))).tsum_eq]
        -- Outcome `1` has an empty fiber; outcome `0` contributes termwise via `hpt`:
        have h1z : (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
            (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
              (hPle 1) τ.1).1) = 0 :=
          tsum_empty
        have hkey : (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
              (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
                (hPle 0) τ.1).1).mat +
            (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
              (Δ1.conj ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
                (hPle 1) τ.1).1).mat =
            ∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
              ((Δ τ.1).1.trace : ℂ) • pureStateDensity (basisState 0) := by
          rw [h1z, HermitianMat.mat_zero, add_zero, HermitianMat.mat_tsum]
          exact tsum_congr hpt
        simp only [Δ2, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum,
          Fin.sum_univ_two, CQState.assign, CQState.map_coe_coe]
        try rw [hsplit2]
        exact hkey
      have htr_eq : ((Δ2 σ).1.trace : ℂ) =
          ∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
            ((Δ τ.1).1.trace : ℂ) := by
        have h1 := congrArg Matrix.trace hmat_sum
        rw [Matrix.trace_smul, smul_eq_mul, trace_pureStateDensity] at h1
        have hnorm : (∑ i : Fin (2 ^ ((n + 1) * m)), Complex.normSq (basisState (0 : Fin (2 ^ ((n + 1) * m))) i)) = 1 := by
          rw [Finset.sum_eq_single 0] <;> simp [Pi.single_apply]
        rw [hnorm, Complex.ofReal_one, mul_one] at h1
        have him : (Δ2 σ).1.mat.trace.im = 0 := hermitian_trace_im (Δ2 σ).1
        rw [HermitianMat.trace_eq_re_trace]
        exact Complex.ext (by simpa using congrArg Complex.re h1) (by simpa [him] using congrArg Complex.im h1)
      rw [hmat_sum, htr_eq]
    · have h0 : Δ2 σ = 0 := by by_contra hnz; exact hσ (hΔ2_res σ hnz)
      simp [h0]
  have hΔ3_tr : Δ3.trace = Δ.trace := by simp [Δ3, hΔ2_tr]
  have hΔ3_res : ∀ σ, Δ3 σ ≠ 0 → σ res = 0 := fun σ hnz ↦ by
    apply hΔ2_res σ; intro h0; apply hnz
    ext1; simp [Δ3, CQState.qAssign_val, h0]
  have hΔ3_mat : ∀ σ, (Δ3 σ).1.mat = ((Δ3 σ).1.trace : ℂ) •
      pureStateDensity (prodState (ketAngle S (thetaOdd n m k)) markZero) := fun σ ↦ by
    have htr_pt : (Δ3 σ).1.trace = (Δ2 σ).1.trace := qAssign_apply_trace Δ2 (uDataHadamard n m) σ
    rw [htr_pt]
    simp only [Δ3, uDataHadamard, cqState_qAssign_iPhase, CQState.qAssign_val,
      PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, hΔ2_mat σ,
      Matrix.mul_smul, Matrix.smul_mul, matrix_conj_pureStateDensity, hH0]
  obtain ⟨htr_f, hres_f, hmat_f⟩ := hrep (rampIters n m k) (thetaOdd n m k) Δ3 hΔ3_res hΔ3_mat
  have hΔ_loop_eq : Δ_loop =
      (interp ((OracleDynamicCircuit.sequence
        (List.replicate (rampIters n m k) (fullGroverStep (Var := Var) n m))).compile QProg.qAssign O)).toStateFun Δ3 := by
    simp [Δ_loop, prep, Δ3, Δ2, Δ1, QProg.measureRegister, interp, QMonad.Q.toStateFun_bind,
      QMonad.Q.toStateFun_qSet, QMonad.Q.toStateFun_qMeasurement, QMonad.Q.toStateFun_qAssign]
  rw [hΔ_loop_eq]
  refine ⟨htr_f.trans hΔ3_tr, hres_f, fun σ ↦ ?_⟩
  convert hmat_f σ using 4
  simp only [betaHold]; ring

/-- Complete asymptotic oracle cost theorem for `findAnyCircuit`:
for all `121 / 121` cells `m, k ∈ [1, 1024]` and all `n ≥ 100`, EVERY target set `S` of size `k`
has `CostBound` at most `(818310 / 1000000) * (π / 4) * √(2^n / (m * k))`! -/
theorem findAnyCircuit_costBound {res : Var} {n m k : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 1024) (hk1 : 1 ≤ k) (hk2 : k ≤ 1024) (hn : 100 ≤ n)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k) :
    let O := parallelMarkingOracle m S
    let q : ℝ≥0 :=
      (rampIters n m k : ℝ≥0) +
      (NNReal.mk (pHitWM n m k) (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm1 hm2 hk1 hk2 hn).1).2.2.2.1))⁻¹ +
      1
    CostBound (CostModel.ofEmbeddedOracle O)
      (qset ;; (findAnyCircuit res n m k).compile QProg.qAssign O) q ∧
    (q : ℝ) ≤ (claimedRelCost : ℝ) * ((π / 4) * Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * (k : ℝ)))) := by
  intro O q
  obtain ⟨hreg, hbound⟩ := wm_asymptotic_bound hm1 hm2 hk1 hk2 hn
  obtain ⟨_, _, _, hp_pos, _⟩ := wm_trig_identities hreg
  have hq_real : (q : ℝ) = (rampIters n m k : ℝ) + (pHitWM n m k)⁻¹ + 1 := by
    simp [q, NNReal.coe_add, NNReal.coe_inv]
  refine ⟨fun Δ ↦ ?_, by rw [hq_real]; exact hbound⟩
  -- Unfold `findAnyCircuit` in `wmRegime = true` and compose the exact costs of prep + qWhile + postExtract!
  have hcirc : findAnyCircuit res n m k = wmMainCircuit res n m k hm1 := by
    simp [findAnyCircuit, hm1, hreg]
  rw [hcirc]
  set M := CostModel.ofEmbeddedOracle O
  set prepCirc := OracleDynamicCircuit.seq (.measure res (QRegister.singleton ⟨0, by nlinarith⟩))
    (.seq (.step (uDataHadamard n m))
      (OracleDynamicCircuit.sequence (List.replicate (rampIters n m k) (fullGroverStep (Var := Var) n m))))
  set prepProg : QProg Var (2 ^ ((n + 1) * m)) := qset ;; prepCirc.compile QProg.qAssign O
  set bodyProg := (wmLoopBody res n m k hm1).compile QProg.qAssign O
  set postProg := (wmPostExtract res n m hm1).compile QProg.qAssign O
  -- Associativity of `expectedCost` across `prepProg`, `qWhile`, and `postProg`!
  have hprep_cost : CostBound M prepProg (rampIters n m k : ℝ≥0) := by
    have h0 := CostBound.qSet (Var := Var) M
    have h1 := CostBound.qMeasure M res
      (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement
    have h2 := CostBound.qAssign (Var := Var) M (uDataHadamard n m)
    have h3 := costBound_sequence_replicate (Var := Var) (costBound_fullGroverStep (m := m) S) (rampIters n m k)
    rw [cost_uDataHadamard] at h2
    simpa [prepProg, prepCirc, M, QProg.measureRegister] using h0.seq (h1.seq (h2.seq h3))
  obtain ⟨hΔloop_tr, hΔloop_res, hΔloop_mat⟩ := wmMainPrep_state hm1 hreg hS Δ
  set Δ_loop := (interp prepProg).toStateFun Δ
  have hloop_cost : expectedCost M (.qWhile (fun σ ↦ σ res = 0) bodyProg) Δ_loop ≤
      Δ.trace * (ENNReal.ofReal (pHitWM n m k))⁻¹ := by
    have h1 := expectedCost_qWhile_le (costBound_wmLoopBody (res := res) (k := k) hm1 S)
      (fun σ ↦ σ res = 0) Δ_loop
    rw [expectedIterations_wmLoop hm1 hreg hS Δ_loop hΔloop_res hΔloop_mat, hΔloop_tr] at h1
    simpa [M, bodyProg] using h1
  have hpost_cost : expectedCost M postProg
      ((interp (.qWhile (fun σ ↦ σ res = 0) bodyProg)).toStateFun Δ_loop) ≤ Δ.trace * 1 := by
    have h1 := costBound_wmPostExtract (Var := Var) (res := res) hm1 S
      ((interp (.qWhile (fun σ ↦ σ res = 0) bodyProg)).toStateFun Δ_loop)
    have htr : ((interp (.qWhile (fun σ ↦ σ res = 0) bodyProg)).toStateFun Δ_loop).trace ≤ Δ.trace :=
      ((interp _).trace_toStateFun_le Δ_loop).trans hΔloop_tr.le
    rw [ENNReal.coe_one, mul_one] at h1
    rw [mul_one]
    exact h1.trans (ENNReal.coe_le_coe.mpr htr)
  -- Reassociate `(qset ;; (meas ;; (uH ;; (ramp ;; (qWhile ;; post)))))` to `(prepProg ;; (qWhile ;; post))`
  have hreassoc : expectedCost M (qset ;; (wmMainCircuit res n m k hm1).compile QProg.qAssign O) Δ =
      expectedCost M prepProg Δ +
        expectedCost M (.qWhile (fun σ ↦ σ res = 0) bodyProg) Δ_loop +
        expectedCost M postProg ((interp (.qWhile (fun σ ↦ σ res = 0) bodyProg)).toStateFun Δ_loop) := by
    simp [wmMainCircuit, prepProg, prepCirc, bodyProg, postProg, Δ_loop, expectedCost_qSeq,
      interp, QMonad.Q.toStateFun_bind, add_assoc]
  rw [hreassoc]
  have hinv_eq : (ENNReal.ofReal (pHitWM n m k))⁻¹ =
      ((NNReal.mk (pHitWM n m k) hp_pos.le)⁻¹ : ℝ≥0) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hp_pos.le, ENNReal.coe_inv]
    exact ne_of_gt (show (0 : ℝ≥0) < NNReal.mk (pHitWM n m k) hp_pos.le from hp_pos)
  calc expectedCost M prepProg Δ +
        expectedCost M (.qWhile (fun σ ↦ σ res = 0) bodyProg) Δ_loop +
        expectedCost M postProg ((interp (.qWhile (fun σ ↦ σ res = 0) bodyProg)).toStateFun Δ_loop)
      ≤ Δ.trace * (rampIters n m k : ℝ≥0) +
        Δ.trace * (ENNReal.ofReal (pHitWM n m k))⁻¹ +
        Δ.trace * 1 := add_le_add (add_le_add (hprep_cost Δ) hloop_cost) hpost_cost
    _ = Δ.trace * (q : ℝ≥0∞) := by
        rw [hinv_eq]
        simp only [q, ENNReal.coe_add, ENNReal.coe_one, mul_add]

/-- Probability-`1` correctness of `wmPostExtract` on the exact loop-exit pure state
`|ketOdd S, 10…0⟩`! -/
theorem wmPostExtract_expect_eq_trace {res : Var} {n m k : ℕ} (hm : 1 ≤ m)
    (hreg : wmRegime n m k = true) {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (Δ : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hmat : ∀ σ, (Δ σ).1.mat = ((Δ σ).1.trace : ℂ) •
      pureStateDensity (prodState (ketOdd S) (markOne0 hm))) :
    let O := parallelMarkingOracle m S
    let post := (wmPostExtract res n m hm).compile QProg.qAssign O
    𝔼[(interp post).toStateFun Δ ⊨ fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝] = Δ.trace := by
  intro O post
  -- Every basis state `g` with `prodState (ketOdd S) (markOne0 hm) g ≠ 0` has `slotData g ∈ oddSet S`
  -- and `slotMark g = Pi.single 0 1`.
  -- For `m = 1`: `slotData g 0 ∈ S` directly (`exists_mem_of_mem_oddSet`), so measuring `slotDataReg n 1 0`
  -- yields an outcome `o ∈ S` with probability 1!
  -- For `m > 1`: `uFlipMarker0 ;; O ;; uFirstMarkedSwap` is a classical permutation mapping `|x, 10…0⟩`
  -- to `|x', b'⟩` with `x' 0 = x i* ∈ S` (`i* = min {i | x i ∈ S}`), so measuring `slotDataReg n m 0`
  -- yields an outcome `o ∈ S` with probability 1!
  have hodd_pos : (0 : ℝ) < ((oddSet (m := m) S).card : ℝ) := by
    have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
    have hNpos : (0 : ℝ) < (2 ^ (n * m) : ℝ) := by positivity
    have hp_pos : 0 < pOdd n m k := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.2.1
      have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
      have hx_le : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hx_pos : 0 < (m * k : ℝ) / (2 ^ n : ℝ) := by positivity
      nlinarith [(pOdd_bounds hreg).1]
    have hc := card_oddSet_div (m := m) S; rw [hS] at hc
    have := (div_eq_iff hNpos.ne').mp hc
    nlinarith
  -- Compute `normSq (prodState (ketOdd S) (markOne0 hm)) = 1`:
  have hnorm_odd : (∑ g : Fin (2 ^ ((n + 1) * m)),
      Complex.normSq (prodState (ketOdd S) (markOne0 hm) g)) = 1 := by
    rw [← (slotEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin m → Fin (2 ^ n),
        (∑ b : Fin m → ZMod 2,
          Complex.normSq (prodState (ketOdd S) (markOne0 hm) ((slotEquiv n m).symm (x, b)))) =
        Complex.normSq (ketOdd S x) := by
      intro x
      rw [Finset.sum_eq_single (Pi.single ⟨0, hm⟩ (1 : ZMod 2))]
      · have hsd : slotData ((slotEquiv n m).symm (x, Pi.single ⟨0, hm⟩ 1)) = x :=
          congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
        have hsm : slotMark ((slotEquiv n m).symm (x, Pi.single ⟨0, hm⟩ 1)) = Pi.single ⟨0, hm⟩ 1 :=
          congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
        simp [prodState, hsd, hsm, markOne0, Pi.single_eq_same]
      · intro b _ hb
        have hsm : slotMark ((slotEquiv n m).symm (x, b)) = b :=
          congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
        simp [prodState, hsm, markOne0, Pi.single_eq_of_ne hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    have hpt : ∀ x : Fin m → Fin (2 ^ n), Complex.normSq (ketOdd S x) =
        if x ∈ oddSet (m := m) S then 1 / ((oddSet (m := m) S).card : ℝ) else 0 := by
      intro x; unfold ketOdd; split_ifs with hx
      · simp [Complex.normSq_ofReal, div_pow, Real.sq_sqrt hodd_pos.le, sq]
      · simp
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ x ∈ oddSet (m := m) S) =
        oddSet (m := m) S := by ext x; simp
    rw [hfilt, mul_one_div_cancel hodd_pos.ne']
  -- Helper: if a pure state vector `ψ` has `‖ψ‖² = 1` and every `g` with `ψ g ≠ 0` satisfies
  -- `slotData g ⟨0, hm⟩ ∈ S`, then measuring `slotDataReg n m ⟨0, hm⟩` establishes `∃ x ∈ S, σ res = x.val`
  -- with expectation equal to trace!
  have hmeas_good : ∀ (ψ : Fin (2 ^ ((n + 1) * m)) → ℂ) (Δ' : CQState (Store Var) (2 ^ ((n + 1) * m))),
      (∑ g, Complex.normSq (ψ g)) = 1 →
      (∀ g, ψ g ≠ 0 → slotData g ⟨0, hm⟩ ∈ S) →
      (∀ σ, (Δ' σ).1.mat = ((Δ' σ).1.trace : ℂ) • pureStateDensity ψ) →
      𝔼[(interp (QProg.measureRegister res (slotDataReg n m ⟨0, hm⟩))).toStateFun Δ' ⊨
        fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝] = Δ'.trace := by
    intro ψ Δ' hnorm hsupp hmat'
    rw [← expect_wp, expect_eq_tsum, CQState.coe_trace_eq_tsum]
    refine tsum_congr fun σ ↦ ?_
    rw [HermitianMat.inner_eq_re_trace]
    -- Under `wp (measureRegister res r) (fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝)`, the matrix is
    -- `∑ o ∈ S, (r.basisOutcomeProjector o)`, which acts as the identity on `ψ` by `hsupp`!
    have hproj_id : (∑ o : Fin (2 ^ n),
        (if ∃ x ∈ S, (o.val : ℤ) = (x.val : ℤ) then (1 : ℂ) else 0) •
          (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector o) *ᵥ ψ = ψ := by
      funext g
      rw [Matrix.sum_mulVec]
      simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        QRegister.basisOutcomeProjector_mulVec]
      rw [Finset.sum_eq_single (slotData g ⟨0, hm⟩)]
      · by_cases hψ : ψ g = 0
        · simp [hψ]
        · have hmem : slotData g ⟨0, hm⟩ ∈ S := hsupp g hψ
          have hex : ∃ x ∈ S, ((slotData g ⟨0, hm⟩).val : ℤ) = (x.val : ℤ) := ⟨slotData g ⟨0, hm⟩, hmem, rfl⟩
          rw [if_pos hex, one_mul]
          simp [slotData]
      · intro o _ hne
        have hne' : (slotDataReg n m ⟨0, hm⟩).extractIndex g ≠ o := Ne.symm hne
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hwp_mat : (wp (QProg.measureRegister res (slotDataReg n m ⟨0, hm⟩))
        (fun τ ↦ ⌜∃ x ∈ S, τ res = x.val⌝) σ).1.mat =
        ∑ o : Fin (2 ^ n),
          (if ∃ x ∈ S, (o.val : ℤ) = (x.val : ℤ) then (1 : ℂ) else 0) •
            (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector o := by
      rw [QProg.measureRegister, wp, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      simp only [HermitianMat.conj_apply_mat, CompleteMeasurement.toMeasurement,
        QRegister.computationalBasisMeasurement_apply, QRegister.basisOutcomeProjector_conjTranspose]
      have hsubst : (σ.subst res (↑o.val : Store.Expr Var)) res = (o.val : ℤ) := by
        simp [Store.subst]
      simp only [hsubst]
      by_cases h : ∃ x ∈ S, (o.val : ℤ) = (x.val : ℤ)
      · simp only [Observable.ofProp, h, ↓reduceIte, Observable.top_eq_one, Observable.coe_one,
          HermitianMat.mat_one, Matrix.mul_one, QRegister.basisOutcomeProjector_mul_self, one_smul]
      · simp only [Observable.ofProp, h, ↓reduceIte, Observable.bot_eq_zero, Observable.coe_zero,
          HermitianMat.mat_zero, Matrix.mul_zero, Matrix.zero_mul, zero_smul]
    rw [hwp_mat, hmat' σ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr1 : ((∑ o : Fin (2 ^ n),
        (if ∃ x ∈ S, (o.val : ℤ) = (x.val : ℤ) then (1 : ℂ) else 0) •
          (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector o) * pureStateDensity ψ).trace = 1 := by
      rw [pureStateDensity, Matrix.mul_vecMulVec, hproj_id, ← pureStateDensity,
        trace_pureStateDensity, hnorm, Complex.ofReal_one]
    rw [htr1, mul_one]
    simp
  unfold post wmPostExtract
  split_ifs with hm1
  · -- Case `m = 1`: every `x ∈ oddSet S` has `x ⟨0, hm⟩ ∈ S` directly!
    apply hmeas_good (prodState (ketOdd S) (markOne0 hm)) Δ hnorm_odd _ hmat
    intro g hg
    have hxO : slotData g ∈ oddSet (m := m) S := by
      by_contra hno; apply hg; simp [prodState, ketOdd, hno]
    obtain ⟨i, hi⟩ := exists_mem_of_mem_oddSet hxO
    have hi0 : i = ⟨0, hm⟩ := Fin.ext (by omega)
    rw [← hi0]; exact hi
  · -- Case `m > 1`: apply `uFlipMarker0 ;; O ;; uFirstMarkedSwap` (all unitary -> norm 1, trace preserved!)
    set U1 := (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).embedUnitary (ref2Unitary (π / 2))
    set U3 := permutationUnitary (firstMarkedSwapPerm n m)
    set ψ_post := (U3.1 * O.1 * U1.1) *ᵥ prodState (ketOdd S) (markOne0 hm)
    set Δ' := ((Δ.qAssign U1).qAssign O).qAssign U3
    have hnorm_post : (∑ g, Complex.normSq (ψ_post g)) = 1 := by
      have hu : (U3 * O * U1).1 = U3.1 * O.1 * U1.1 := rfl
      dsimp only [ψ_post]
      rw [← hu, sum_normSq_unitary_mulVec, hnorm_odd]
    have hsupp_post : ∀ g, ψ_post g ≠ 0 → slotData g ⟨0, hm⟩ ∈ S := by
      intro g hg
      -- Trace backwards through `U3`, `O`, `U1` (all permutations!):
      -- `U1` flips marker bit `0`, `O` adds `slotInd S x`, `U3` swaps slot `0` with `min {i | b_i = 1}`.
      -- Since `U1 *ᵥ |x, 10…0⟩ = |x, 0…0⟩`, `O *ᵥ |x, 0…0⟩ = |x, slotInd S x⟩`, and for `x ∈ oddSet S`,
      -- `∃ i, slotInd S x i = 1`, `U3` places `x i* ∈ S` at slot `0`!
      have hU1 : U1.1 *ᵥ prodState (ketOdd S) (markOne0 hm) = prodState (ketOdd S) markZero := by
        funext u
        rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_apply]
        -- `ref2Matrix (π / 2)` is Pauli `X`: `[[0, 1], [1, 0]]`
        have hX : ∀ a b : Fin 2, (ref2Unitary (π / 2)).1 a b = if a ≠ b then 1 else 0 := by
          intro a b; fin_cases a <;> fin_cases b <;> simp [ref2Unitary, ref2Matrix]
        simp_rw [hX]
        change (∑ x : Fin 2, _) = _
        rw [Fin.sum_univ_two]
        set w0 : Wire ((n + 1) * m) := ⟨0, by nlinarith⟩
        have hsd : ∀ loc : Fin 2, slotData ((QRegister.singleton w0).replaceIndex u loc) = slotData u := by
          intro loc; funext i; apply (basisBits n).injective; funext t
          simp only [slotData, QRegister.basisBits_extractIndex]
          have hout : slotDataReg n m i t ∉ Set.range (QRegister.singleton w0).wires := by
            rintro ⟨_, h⟩
            have hv := congrArg Fin.val h
            simp [QRegister.singleton_apply, w0, slotDataReg] at hv
            omega
          exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
        have hsm : ∀ loc : Fin 2, slotMark ((QRegister.singleton w0).replaceIndex u loc) =
            Function.update (slotMark u) ⟨0, hm⟩ (basisBits 1 loc 0) := by
          intro loc; funext i
          by_cases hi : i = ⟨0, hm⟩
          · subst hi
            rw [Function.update_self]
            have hmw : markerWire n m ⟨0, hm⟩ = QRegister.singleton w0 0 := by
              apply Fin.ext; simp [markerWire, w0]
            rw [slotMark, hmw, QRegister.basisBits_replaceIndex_apply]
          · rw [Function.update_of_ne hi]
            have hout : markerWire n m i ∉ Set.range (QRegister.singleton w0).wires := by
              rintro ⟨_, h⟩
              have hv := congrArg Fin.val h
              simp only [QRegister.singleton_apply, w0, markerWire] at hv
              have : i.val = 0 := by nlinarith
              exact hi (Fin.ext this)
            exact QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout
        change (if (QRegister.singleton w0).extractIndex u ≠ 0 then 1 else 0) *
            prodState (ketOdd S) (markOne0 hm) ((QRegister.singleton w0).replaceIndex u 0) +
          (if (QRegister.singleton w0).extractIndex u ≠ 1 then 1 else 0) *
            prodState (ketOdd S) (markOne0 hm) ((QRegister.singleton w0).replaceIndex u 1) = _
        rw [prodState, prodState, prodState, hsd 0, hsd 1, hsm 0, hsm 1]
        have hex_cases : (QRegister.singleton w0).extractIndex u = 0 ∨
            (QRegister.singleton w0).extractIndex u = 1 := by
          generalize hb : (QRegister.singleton w0).extractIndex u = b
          fin_cases b <;> simp
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases hex_cases with h0 | h1
        · rw [h0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add,
            h01, not_false_eq_true, one_mul]
          congr 1
          have hb0 : slotMark u ⟨0, hm⟩ = 0 := by
            have hmw : markerWire n m ⟨0, hm⟩ = QRegister.singleton w0 0 := by
              apply Fin.ext; simp [markerWire, w0]
            rw [slotMark, hmw, ← QRegister.basisBits_extractIndex (r := QRegister.singleton w0),
              h0, basisBits_zero]
            rfl
          by_cases hu0 : slotMark u = 0
          · rw [hu0, markZero, Pi.single_eq_same, markOne0]
            have hupd : Function.update (0 : Fin m → ZMod 2) ⟨0, hm⟩ (basisBits 1 1 0) =
                Pi.single ⟨0, hm⟩ (1 : ZMod 2) := by
              funext j; by_cases hj : j = ⟨0, hm⟩ <;> simp [hj, Pi.single_apply]; decide
            rw [hupd, Pi.single_eq_same]
          · rw [markZero, Pi.single_eq_of_ne hu0, markOne0, Pi.single_eq_of_ne]
            intro hEq
            apply hu0; funext j
            by_cases hj : j = ⟨0, hm⟩
            · subst hj; exact hb0
            · have := congrFun hEq j
              simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using this
        · rw [h1]; simp only [ne_eq, h10, not_false_eq_true, ↓reduceIte, one_mul,
            not_true_eq_false, zero_mul, add_zero]
          have hb1 : slotMark u ⟨0, hm⟩ = 1 := by
            have hmw : markerWire n m ⟨0, hm⟩ = QRegister.singleton w0 0 := by
              apply Fin.ext; simp [markerWire, w0]
            rw [slotMark, hmw, ← QRegister.basisBits_extractIndex (r := QRegister.singleton w0), h1]
            decide
          have hu_ne : slotMark u ≠ 0 := fun h0 ↦ by
            have := congrFun h0 ⟨0, hm⟩; rw [hb1] at this; exact one_ne_zero this
          rw [markZero, Pi.single_eq_of_ne hu_ne, mul_zero, markOne0, Pi.single_eq_of_ne]
          · simp
          · intro hEq
            have := congrFun hEq ⟨0, hm⟩
            simp [Function.update_self, Pi.single_eq_same] at this
            exact zero_ne_one this
      have hψ_eval : ψ_post g =
          prodState (ketOdd S) markZero
            ((slotEquiv n m).symm (slotData ((firstMarkedSwapPerm n m)⁻¹ g),
              slotMark ((firstMarkedSwapPerm n m)⁻¹ g) + slotInd S (slotData ((firstMarkedSwapPerm n m)⁻¹ g)))) := by
        dsimp only [ψ_post]
        have hperm : ∀ v, (U3.1 *ᵥ v) g = v ((firstMarkedSwapPerm n m)⁻¹ g) := by
          intro v; simp [U3, permutationUnitary, Matrix.permMatrix_mulVec]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU1, hperm, parallelMarkingOracle_mulVec]
      rw [hψ_eval] at hg
      set g1 := (firstMarkedSwapPerm n m)⁻¹ g
      have hsd1 : slotData ((slotEquiv n m).symm (slotData g1, slotMark g1 + slotInd S (slotData g1))) = slotData g1 :=
        congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
      have hsm1 : slotMark ((slotEquiv n m).symm (slotData g1, slotMark g1 + slotInd S (slotData g1))) =
          slotMark g1 + slotInd S (slotData g1) :=
        congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
      rw [prodState, hsd1, hsm1] at hg
      have hxO : slotData g1 ∈ oddSet (m := m) S := by
        by_contra hno; apply hg; simp [ketOdd, hno]
      have hmark_eq : slotMark g1 = slotInd S (slotData g1) := by
        have hzero : slotMark g1 + slotInd S (slotData g1) = 0 := by
          by_contra hnz; apply hg; simp [markZero, Pi.single_eq_of_ne hnz]
        funext i
        have := congrFun hzero i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        rcases zmod2_eq_zero_or_one (slotMark g1 i) with h0 | h1 <;>
          rcases zmod2_eq_zero_or_one (slotInd S (slotData g1) i) with k0 | k1 <;> simp_all
      -- Since `slotData g1 ∈ oddSet S`, `∃ i, slotMark g1 i = 1`, and `g = firstMarkedSwapPerm n m g1`
      -- swaps slot `0` with `istar` where `slotMark g1 istar = 1`, i.e., `slotData g1 istar ∈ S`!
      obtain ⟨i_hit, hi_hit⟩ := exists_mem_of_mem_oddSet hxO
      have hex : ∃ i : Fin m, slotMark g1 i = 1 := ⟨i_hit, by rw [hmark_eq]; simp [slotInd, hi_hit]⟩
      have hg_eq : g = firstMarkedSwapPerm n m g1 := by simp [g1]
      rw [hg_eq]
      set imin : Fin m := (Finset.univ.filter fun i : Fin m ↦ slotMark g1 i = 1).min'
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      have hslot_g : slotData (firstMarkedSwapPerm n m g1) ⟨0, hm⟩ = slotData g1 imin := by
        have hpair := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply
          ((slotData g1 ∘ Equiv.swap ⟨0, hm⟩ imin), slotMark g1))
        simpa [firstMarkedSwapPerm, dif_pos hm, slotEquiv, hex, Function.comp_apply, imin] using
          congrFun hpair ⟨0, hm⟩
      rw [hslot_g]
      have hmin_mem : imin ∈ Finset.univ.filter fun i : Fin m ↦ slotMark g1 i = 1 :=
        Finset.min'_mem _ _
      have hmark_min : slotInd S (slotData g1) imin = 1 := by
        rw [← hmark_eq]
        exact (Finset.mem_filter.mp hmin_mem).2
      by_contra hnotS
      simp [slotInd, hnotS] at hmark_min
    have hΔ'_tr : Δ'.trace = Δ.trace := by simp [Δ']
    have hΔ'_mat : ∀ σ, (Δ' σ).1.mat = ((Δ' σ).1.trace : ℂ) • pureStateDensity ψ_post := fun σ ↦ by
      have htr_pt : (Δ' σ).1.trace = (Δ σ).1.trace := by simp only [Δ', qAssign_apply_trace]
      rw [htr_pt]
      simp only [Δ', CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
        hmat σ, Matrix.mul_smul, Matrix.smul_mul]
      calc _ = ((Δ σ).1.trace : ℂ) •
            ((U3.1 * O.1 * U1.1) * pureStateDensity (prodState (ketOdd S) (markOne0 hm)) *
              (U3.1 * O.1 * U1.1)ᴴ) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((Δ σ).1.trace : ℂ) • pureStateDensity ψ_post := by
            rw [matrix_conj_pureStateDensity]
    have hinterp : (interp (OracleDynamicCircuit.compile QProg.qAssign O
        (.seq (.step (uFlipMarker0 n m))
          (.seq (.oracle (QRegister.whole ((n + 1) * m)))
            (.seq (.step (uFirstMarkedSwap n m))
              (.measure res (slotDataReg n m ⟨0, hm⟩))))))).toStateFun Δ =
        (interp (QProg.measureRegister res (slotDataReg n m ⟨0, hm⟩))).toStateFun Δ' := by
      simp only [Δ', U1, U3, uFlipMarker0, dif_pos hm, uFirstMarkedSwap,
        OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
        OracleDynamicCircuit.compile_oracle, OracleDynamicCircuit.compile_measure,
        interp, QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_qAssign, cqState_qAssign_iPhase,
        QRegister.whole_embedUnitary]
    rw [hinterp, ← hΔ'_tr]
    exact hmeas_good ψ_post Δ' hnorm_post hsupp_post hΔ'_mat

/-- Probability-`1` correctness of `wmMainCircuit` in `wmRegime n m k = true` via
`whileRecWP_le_wp_qWhile` + geometric convergence `(1 - (1 - pHitWM)^t) → 1`! -/
theorem wmMainCircuit_correctness {res : Var} {n m k : ℕ} (hm : 1 ≤ m)
    (hreg : wmRegime n m k = true) {S : Finset (Fin (2 ^ n))} (hS : S.card = k) :
    let O := parallelMarkingOracle m S
    ⦃ ⊤ ⦄
    qset ;; (wmMainCircuit res n m k hm).compile QProg.qAssign O
    ⦃ fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝ ⦄ := by
  intro O
  intro Δ
  obtain ⟨_, _, _, hp_pos, hp_lt1⟩ := wm_trig_identities hreg
  set Ψ : CQAssertion (Store Var) (2 ^ ((n + 1) * m)) := fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝
  set body := (wmLoopBody res n m k hm).compile QProg.qAssign O
  set post := (wmPostExtract res n m hm).compile QProg.qAssign O
  set Θ := wp post Ψ
  obtain ⟨hΔloop_tr, hΔloop_res, hΔloop_mat⟩ := wmMainPrep_state (res := res) hm hreg hS Δ
  set prepCirc := OracleDynamicCircuit.seq (.measure res (QRegister.singleton ⟨0, by nlinarith⟩))
    (.seq (.step (uDataHadamard n m))
      (OracleDynamicCircuit.sequence (List.replicate (rampIters n m k) (fullGroverStep (Var := Var) n m))))
  set Δ_loop := (interp (qset ;; prepCirc.compile QProg.qAssign O)).toStateFun Δ
  -- One step of `wmLoopBody` on any invariant state `Δ_cur` gives exiting expectation `pHitWM * Δ_cur.trace`
  -- on the `res = 1` branch, and continuing state scaled by `1 - pHitWM`!
  have hexit_step : ∀ Δ_cur : CQState (Store Var) (2 ^ ((n + 1) * m)),
      (∀ σ, Δ_cur σ ≠ 0 → σ res = 0) →
      (∀ σ, (Δ_cur σ).1.mat = ((Δ_cur σ).1.trace : ℂ) •
        pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero)) →
      let Δ_exit := ((interp body).toStateFun Δ_cur).restrict (fun σ ↦ ¬ σ res = 0)
      𝔼[Δ_exit ⊨ Θ] = pHitWM n m k * Δ_cur.trace := by
    intro Δ_cur hres_c hmat_c Δ_exit
    obtain ⟨_, hbr1⟩ := wmLoopBody_vec_branches hm hreg hS
    -- On `Δ_exit`, every branch has matrix `(pHitWM * tr) • pureStateDensity (ketOdd, markOne0 hm)`,
    -- so `wmPostExtract_expect_eq_trace` gives `𝔼[Δ_exit ⊨ Θ] = Δ_exit.trace = pHitWM * Δ_cur.trace`!
    have hloss_body : Lossless body := by
      refine .seq (.qAssign _) (.seq (.qAssign _) (.seq (.qAssign _)
        (.seq (.qMeasure res _) (.qIf _ (.qAssign _) .skip))))
    obtain ⟨_, _, htr_act⟩ := wmLoopBody_active_scale hm hreg hS Δ_cur hres_c hmat_c
    have htr_exit : (Δ_exit.trace : ℝ) = pHitWM n m k * Δ_cur.trace := by
      have hpart := ((interp body).toStateFun Δ_cur).trace_restrict_add_trace_restrict_not (fun σ ↦ σ res = 0)
      rw [hloss_body.trace_eq, htr_act] at hpart
      have hcast : ((1 - pHitWM n m k : ℝ) * Δ_cur.trace) + (Δ_exit.trace : ℝ) = Δ_cur.trace := by
        simpa [Δ_exit, NNReal.coe_add, NNReal.coe_mul] using congrArg NNReal.toReal hpart
      linarith
    have hmat_exit : ∀ σ, (Δ_exit σ).1.mat = ((Δ_exit σ).1.trace : ℂ) •
        pureStateDensity (prodState (ketOdd S) (markOne0 hm)) := by
      intro σ
      by_cases hσ1 : σ res = 1
      · -- Only outcome `1` of `measure res (singleton 0)` lands in `σ` (`res = 1`)!
        have hne0 : σ res ≠ 0 := by omega
        set Ug : Unitary (2 ^ ((n + 1) * m)) :=
          (markerReg n m).embedUnitary (markerLocalUnitary m (gammaWM n m k))
        set K1 : Matrix (Fin (2 ^ ((n + 1) * m))) (Fin (2 ^ ((n + 1) * m))) ℂ :=
          (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).basisOutcomeProjector 1 *
          Ug⁻¹.1 *
          O.1 *
          Ug.1
        have hconj1 : K1 * pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero) * K1ᴴ =
            ((pHitWM n m k : ℝ) : ℂ) • pureStateDensity (prodState (ketOdd S) (markOne0 hm)) := by
          rw [matrix_conj_pureStateDensity, hbr1, ← Complex.ofReal_mul, pureStateDensity_smul,
            pHitWM, mul_pow]
        have hmat_form : (Δ_exit σ).1.mat =
            ((∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
              (Δ_cur τ.1).1.trace * pHitWM n m k : ℝ) : ℂ) •
              pureStateDensity (prodState (ketOdd S) (markOne0 hm)) := by
          simp only [Δ_exit, body, wmLoopBody, uMarker, uMarkerInv, OracleDynamicCircuit.compile_seq,
            OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_oracle,
            OracleDynamicCircuit.compile_measure, OracleDynamicCircuit.compile_qIf,
            OracleDynamicCircuit.compile_skip, QProg.measureRegister, interp,
            QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement,
            QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_pure, cqState_qAssign_iPhase,
            QRegister.whole_embedUnitary]
          simp only [CQState.restrict_coe, hne0, not_false_eq_true, ↓reduceIte,
            CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add,
            CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
            PartialDensityOperator.val_zero, HermitianMat.mat_zero, Matrix.mul_zero,
            Matrix.zero_mul, zero_add, CQState.qMeasurement,
            CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum,
            CQState.assign, CQState.map_coe_coe]
          have hsum2 :
              (∑ i : Fin (2 ^ 1),
                (∑' τ : {τ : Store Var // τ.subst res (i.val : Store.Expr Var) = σ},
                  ((((Δ_cur.qAssign Ug).qAssign O).qAssign Ug⁻¹).conj
                    ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 i)
                    ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one i)
                    τ.1).1).mat) =
              (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
                  ((((Δ_cur.qAssign Ug).qAssign O).qAssign Ug⁻¹).conj
                    ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
                    ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 0)
                    τ.1).1).mat +
              (∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
                  ((((Δ_cur.qAssign Ug).qAssign O).qAssign Ug⁻¹).conj
                    ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
                    ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 1)
                    τ.1).1).mat :=
            Fin.sum_univ_two _
          rw [hsum2]
          haveI hfib0 : IsEmpty {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ} :=
            ⟨fun x ↦ hne0 (by have := congrFun x.2 res; simpa [Store.subst] using this.symm)⟩
          have hsum0 :
              (∑' τ : {τ : Store Var // τ.subst res ((0 : Fin 2).val : Store.Expr Var) = σ},
                ((((Δ_cur.qAssign Ug).qAssign O).qAssign Ug⁻¹).conj
                  ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 0)
                  ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 0)
                  τ.1).1) = 0 :=
            tsum_empty
          rw [hsum0, HermitianMat.mat_zero, zero_add]
          have hpt : ∀ τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
              ((((((Δ_cur.qAssign Ug).qAssign O).qAssign Ug⁻¹).conj
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.1 1)
                ((QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩).computationalBasisMeasurement.toMeasurement.le_one 1)
                τ.1)).1).mat =
                (((Δ_cur τ.1).1.trace * pHitWM n m k : ℝ) : ℂ) •
                  pureStateDensity (prodState (ketOdd S) (markOne0 hm)) := by
            intro τ
            rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat, cqState_qAssign_mat,
              hmat_c τ.1]
            simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply,
              Matrix.mul_smul, Matrix.smul_mul]
            calc _ = ((Δ_cur τ.1).1.trace : ℂ) •
                  (K1 * pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero) * K1ᴴ) := by
                  simp only [K1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = _ := by rw [hconj1, smul_smul, Complex.ofReal_mul]
          rw [HermitianMat.mat_tsum]
          simp_rw [hpt]
          have hsum_r : Summable (fun τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ} ↦
              (Δ_cur τ.1).1.trace * pHitWM n m k) :=
            (Δ_cur.summable_trace_val.subtype _).mul_right (pHitWM n m k)
          exact (ContinuousLinearMap.map_tsum
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun r : ℝ ↦ (r : ℂ) • pureStateDensity (prodState (ketOdd S) (markOne0 hm))
                 map_add' := fun a b ↦ by rw [Complex.ofReal_add, add_smul]
                 map_smul' := fun r a ↦ by
                   ext i j
                   simp [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, mul_assoc] } :
                ℝ →ₗ[ℝ] Matrix (Fin (2 ^ ((n + 1) * m))) (Fin (2 ^ ((n + 1) * m))) ℂ)) hsum_r).symm
        have htr_sc : ((Δ_exit σ).1.trace : ℂ) =
            ((∑' τ : {τ : Store Var // τ.subst res ((1 : Fin 2).val : Store.Expr Var) = σ},
              (Δ_cur τ.1).1.trace * pHitWM n m k : ℝ) : ℂ) := by
          have h1 := congrArg Matrix.trace hmat_form
          rw [Matrix.trace_smul, smul_eq_mul, trace_pureStateDensity] at h1
          have hodd_pos : (0 : ℝ) < ((oddSet (m := m) S).card : ℝ) := by
            have h : 1 ≤ m ∧ 1 ≤ k ∧ 100 * m * k ≤ 2 ^ n := by simpa [wmRegime] using hreg
            have hNpos : (0 : ℝ) < (2 ^ (n * m) : ℝ) := by positivity
            have hc := card_oddSet_div (m := m) S; rw [hS] at hc
            have hmul := (div_eq_iff hNpos.ne').mp hc
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.1
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.2.1
            have h100 : (100 : ℝ) * (m : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h.2.2
            have hx_le : (m * k : ℝ) / (2 ^ n : ℝ) ≤ 1 / 100 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have hx_pos : 0 < (m * k : ℝ) / (2 ^ n : ℝ) := by positivity
            have hp_pos' : 0 < pOdd n m k := by nlinarith [(pOdd_bounds hreg).1]
            rw [hmul]; positivity
          have hnorm1 : (∑ g : Fin (2 ^ ((n + 1) * m)),
              Complex.normSq (prodState (ketOdd S) (markOne0 hm) g)) = 1 := by
            rw [← (slotEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
            have hinner : ∀ x, (∑ b, Complex.normSq (prodState (ketOdd S) (markOne0 hm)
                ((slotEquiv n m).symm (x, b)))) = Complex.normSq (ketOdd S x) := by
              intro x; rw [Finset.sum_eq_single (Pi.single ⟨0, hm⟩ 1)]
              · have hsd : slotData ((slotEquiv n m).symm (x, Pi.single ⟨0, hm⟩ 1)) = x :=
                  congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
                have hsm : slotMark ((slotEquiv n m).symm (x, Pi.single ⟨0, hm⟩ 1)) = Pi.single ⟨0, hm⟩ 1 :=
                  congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
                simp [prodState, hsd, hsm, markOne0, Pi.single_eq_same]
              · intro b _ hb
                have hsm : slotMark ((slotEquiv n m).symm (x, b)) = b :=
                  congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
                simp [prodState, hsm, markOne0, Pi.single_eq_of_ne hb]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp_rw [hinner]
            have hpt : ∀ x : Fin m → Fin (2 ^ n), Complex.normSq (ketOdd S x) =
                if x ∈ oddSet (m := m) S then 1 / ((oddSet (m := m) S).card : ℝ) else 0 := by
              intro x; unfold ketOdd; split_ifs with hx
              · rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.normSq_ofReal,
                  div_mul_div_comm, one_mul, Real.mul_self_sqrt hodd_pos.le]
              · simp
            simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hfilt : (Finset.univ.filter fun x : Fin m → Fin (2 ^ n) ↦ x ∈ oddSet (m := m) S) =
                oddSet (m := m) S := by ext x; simp
            rw [hfilt, mul_one_div_cancel hodd_pos.ne']
          rw [hnorm1, Complex.ofReal_one, mul_one] at h1
          have him : (Δ_exit σ).1.mat.trace.im = 0 := hermitian_trace_im (Δ_exit σ).1
          rw [HermitianMat.trace_eq_re_trace]
          exact Complex.ext (by simpa using congrArg Complex.re h1) (by simpa [him] using congrArg Complex.im h1)
        rw [hmat_form, htr_sc]
      · -- Any `σ` with `σ res ≠ 1` has `Δ_exit σ = 0`!
        have h0 : Δ_exit σ = 0 := by
          ext1; ext1
          by_cases hσ0 : σ res = 0
          · simp [Δ_exit, CQState.restrict_coe, hσ0]
          · simp only [Δ_exit, body, wmLoopBody, OracleDynamicCircuit.compile_seq,
              OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_oracle,
              OracleDynamicCircuit.compile_measure, OracleDynamicCircuit.compile_qIf,
              OracleDynamicCircuit.compile_skip, QProg.measureRegister, interp,
              QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement,
              QMonad.Q.toStateFun_cqIf, QMonad.Q.toStateFun_pure, cqState_qAssign_iPhase,
              QRegister.whole_embedUnitary, CQState.restrict_coe, hσ0, not_false_eq_true, ↓reduceIte,
              CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add,
              CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
              PartialDensityOperator.val_zero, HermitianMat.mat_zero, Matrix.mul_zero, Matrix.zero_mul,
              zero_add, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
              HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hi : (i.val : ℤ) ≠ σ res := by
              fin_cases i
              · exact Ne.symm hσ0
              · exact Ne.symm hσ1
            haveI : IsEmpty {τ : Store Var // τ.subst res (i.val : Store.Expr Var) = σ} :=
              ⟨fun x ↦ hi (by have := congrFun x.2 res; simpa [Store.subst] using this)⟩
            simp [tsum_empty]
        simp [h0]
    rw [show 𝔼[Δ_exit ⊨ Θ] = 𝔼[(interp post).toStateFun Δ_exit ⊨ Ψ] from expect_wp post Δ_exit Ψ,
      wmPostExtract_expect_eq_trace hm hreg hS Δ_exit hmat_exit, htr_exit]
  -- Exact shifted induction: `𝔼[Δ_loop ⊨ wp (.qWhile _ body) Θ] ≥ (1 - (1 - pHitWM)^t) * Δ.trace`
  -- proved directly from `whileRecWP (t + 1)`!
  have hge_all : ∀ t : ℕ, (1 - (1 - pHitWM n m k) ^ t) * Δ.trace ≤
      𝔼[(interp (qset ;; (wmMainCircuit res n m k hm).compile QProg.qAssign O)).toStateFun Δ ⊨ Ψ] := by
    intro t
    have hreassoc_exp :
        𝔼[(interp (qset ;; (wmMainCircuit res n m k hm).compile QProg.qAssign O)).toStateFun Δ ⊨ Ψ] =
        𝔼[Δ_loop ⊨ wp (.qWhile (fun σ ↦ σ res = 0) body) Θ] := by
      have hstate : (interp (qset ;; (wmMainCircuit res n m k hm).compile QProg.qAssign O)).toStateFun Δ =
          (interp post).toStateFun ((interp (.qWhile (fun σ ↦ σ res = 0) body)).toStateFun Δ_loop) := by
        simp only [wmMainCircuit, Δ_loop, prepCirc, body, post, OracleDynamicCircuit.compile_seq,
          OracleDynamicCircuit.compile_qWhile, interp, QMonad.Q.toStateFun_bind]
      rw [hstate, ← expect_wp, ← expect_wp]
    rw [hreassoc_exp]
    have hle_wp : 𝔼[Δ_loop ⊨ whileRecWP (wp body) (fun σ ↦ σ res = 0) (t + 1) Θ] ≤
        𝔼[Δ_loop ⊨ wp (.qWhile (fun σ ↦ σ res = 0) body) Θ] :=
      expect_mono le_rfl (whileRecWP_le_wp_qWhile _ _ (t + 1) Θ)
    -- Shifted induction: `𝔼[Δ_cur ⊨ whileRecWP (t + 1) Θ] = (1 - (1 - p)^t) * Δ_cur.trace`!
    have hshift : ∀ (r : ℕ) (Δ_cur : CQState (Store Var) (2 ^ ((n + 1) * m))),
        (∀ σ, Δ_cur σ ≠ 0 → σ res = 0) →
        (∀ σ, (Δ_cur σ).1.mat = ((Δ_cur σ).1.trace : ℂ) •
          pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero)) →
        𝔼[Δ_cur ⊨ whileRecWP (wp body) (fun σ ↦ σ res = 0) (r + 1) Θ] =
          (1 - (1 - pHitWM n m k) ^ r) * Δ_cur.trace := by
      intro r
      induction r with
      | zero =>
          intro Δ_cur hres_c _
          have hrestr : Δ_cur.restrict (fun σ ↦ σ res = 0) = Δ_cur := by
            refine Subtype.ext <| funext fun σ ↦ ?_
            by_cases h0 : Δ_cur σ = 0 <;> simp [CQState.restrict_coe, h0, hres_c]
          have hrestr_not : Δ_cur.restrict (fun σ ↦ ¬ σ res = 0) = 0 := by
            refine Subtype.ext <| funext fun σ ↦ ?_
            by_cases h0 : Δ_cur σ = 0 <;> simp [CQState.restrict_coe, h0, hres_c]
          simp [whileRecWP, expect_ite_partition, hrestr, hrestr_not, expect_wp, expect_bot]
      | succ r ih =>
          intro Δ_cur hres_c hmat_c
          have hrestr : Δ_cur.restrict (fun σ ↦ σ res = 0) = Δ_cur := by
            refine Subtype.ext <| funext fun σ ↦ ?_
            by_cases h0 : Δ_cur σ = 0 <;> simp [CQState.restrict_coe, h0, hres_c]
          have hrestr_not : Δ_cur.restrict (fun σ ↦ ¬ σ res = 0) = 0 := by
            refine Subtype.ext <| funext fun σ ↦ ?_
            by_cases h0 : Δ_cur σ = 0 <;> simp [CQState.restrict_coe, h0, hres_c]
          rw [whileRecWP, expect_ite_partition, hrestr, hrestr_not, expect_zero_state, add_zero,
            expect_wp]
          set Δ_next := (interp body).toStateFun Δ_cur
          set Δ_act := Δ_next.restrict (fun σ ↦ σ res = 0)
          set Δ_exit := Δ_next.restrict (fun σ ↦ ¬ σ res = 0)
          have hsplit : 𝔼[Δ_next ⊨ whileRecWP (wp body) (fun σ ↦ σ res = 0) (r + 1) Θ] =
              𝔼[Δ_act ⊨ whileRecWP (wp body) (fun σ ↦ σ res = 0) (r + 1) Θ] +
              𝔼[Δ_exit ⊨ Θ] := by
            have hrew : whileRecWP (wp body) (fun σ ↦ σ res = 0) (r + 1) Θ =
                fun σ ↦ if σ res = 0 then
                  whileRecWP (wp body) (fun σ ↦ σ res = 0) (r + 1) Θ σ
                else Θ σ := by
              funext σ
              by_cases h : σ res = 0
              · rw [if_pos h]
              · rw [if_neg h]
                simp [whileRecWP, h]
            conv_lhs => rw [hrew]
            rw [expect_ite_partition]
          rw [hsplit, hexit_step Δ_cur hres_c hmat_c]
          obtain ⟨hr_a, hm_a, htr_a⟩ := wmLoopBody_active_scale hm hreg hS Δ_cur hres_c hmat_c
          have hm_a' : ∀ σ, (Δ_act σ).1.mat = ((Δ_act σ).1.trace : ℂ) •
              pureStateDensity (prodState (ketAngle S (betaHold n m k)) markZero) := fun σ ↦ by
            rw [hm_a σ, hmat_c σ, smul_smul]
            congr 1
            have h1 := congrArg Matrix.trace (hm_a σ)
            rw [Matrix.trace_smul, smul_eq_mul] at h1
            rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
            refine Complex.ext ?_ (by simp)
            have hre := congrArg Complex.re h1
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢
            exact hre.symm
          rw [ih Δ_act hr_a hm_a']
          have htr_cast : (Δ_act.trace : ℝ) = (1 - pHitWM n m k) * Δ_cur.trace := by
            simpa [NNReal.coe_mul] using congrArg NNReal.toReal htr_a
          rw [htr_cast]
          ring
    rw [← hΔloop_tr, ← hshift t Δ_loop hΔloop_res hΔloop_mat]
    exact hle_wp
  -- Take `t → ∞`: `(1 - (1 - pHitWM)^t) * Δ.trace → Δ.trace = 𝔼[Δ ⊨ ⊤]`!
  have htend : Filter.Tendsto (fun t : ℕ ↦ (1 - (1 - pHitWM n m k) ^ t) * (Δ.trace : ℝ))
      Filter.atTop (nhds (Δ.trace : ℝ)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - pHitWM n m k by linarith)
      (show 1 - pHitWM n m k < 1 by linarith)
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hpow).mul_const (Δ.trace : ℝ)
  rw [expect_top]
  exact le_of_tendsto htend (Filter.Eventually.of_forall hge_all)

private noncomputable def smallN_setSentinelCirc (res : Var) (n m : ℕ) (hm : 1 ≤ m) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  .seq (.step (uFlipWireN n m))
    (.seq (.measure res (slotReg n m ⟨0, hm⟩))
      (.step (uFlipWireN n m)))

private noncomputable def smallN_checkOneThenCirc (res : Var) (n m : ℕ) (hm : 1 ≤ m)
    (c : Fin (2 ^ n)) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  .seq (.step (uXorSlot0Data n m c))
    (.seq (.oracle (QRegister.whole ((n + 1) * m)))
      (.seq (.measure res (QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩))
        (.qIf (fun σ ↦ σ res = 1)
          (.measure res (slotDataReg n m ⟨0, hm⟩))
          (.seq (.step (uXorSlot0Data n m c)) (smallN_setSentinelCirc res n m hm)))))

private noncomputable def smallN_checkOneCirc (res : Var) (n m : ℕ) (hm : 1 ≤ m)
    (c : Fin (2 ^ n)) :
    OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m) :=
  .qIf (fun σ ↦ σ res = (2 ^ n : ℤ)) (smallN_checkOneThenCirc res n m hm c) .skip

private lemma smallNFallbackCircuit_eq_defs (res : Var) (n m : ℕ) (hm : 1 ≤ m) :
    smallNFallbackCircuit res n m hm =
      .seq (smallN_setSentinelCirc res n m hm)
        (OracleDynamicCircuit.sequence ((List.finRange (2 ^ n)).map (smallN_checkOneCirc res n m hm))) :=
  rfl

private lemma smallN_slot0_iff {n m : ℕ} (hm : 1 ≤ m) (g : Fin (2 ^ ((n + 1) * m))) :
    (slotReg n m ⟨0, hm⟩).extractIndex g = 0 ↔
      slotData g ⟨0, hm⟩ = 0 ∧ slotMark g ⟨0, hm⟩ = 0 := by
  constructor
  · intro h0
    constructor
    · apply (basisBits n).injective; funext t
      rw [slotData, QRegister.basisBits_extractIndex, basisBits_zero]
      have hmem : slotDataReg n m ⟨0, hm⟩ t = slotReg n m ⟨0, hm⟩ ⟨1 + t.val, by omega⟩ := by
        apply Fin.ext; simp [slotDataReg, slotReg]
      rw [hmem, ← QRegister.basisBits_extractIndex (r := slotReg n m ⟨0, hm⟩), h0, basisBits_zero]
      rfl
    · have hmem : markerWire n m ⟨0, hm⟩ = slotReg n m ⟨0, hm⟩ ⟨0, Nat.succ_pos n⟩ := by
        apply Fin.ext; simp [markerWire, slotReg]
      rw [slotMark, hmem, ← QRegister.basisBits_extractIndex (r := slotReg n m ⟨0, hm⟩), h0, basisBits_zero]
      rfl
  · rintro ⟨hd, hm0⟩
    apply (basisBits (n + 1)).injective; funext j
    rw [QRegister.basisBits_extractIndex, basisBits_zero]
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext hj
      subst hjeq
      have hmem : slotReg n m ⟨0, hm⟩ ⟨0, Nat.succ_pos n⟩ = markerWire n m ⟨0, hm⟩ := by
        apply Fin.ext; simp [slotReg, markerWire]
      rw [hmem]; exact hm0
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      have hmem : slotReg n m ⟨0, hm⟩ j = slotDataReg n m ⟨0, hm⟩ ⟨j.val - 1, by omega⟩ := by
        apply Fin.ext; simp [slotReg, slotDataReg]; omega
      rw [hmem, ← QRegister.basisBits_extractIndex (r := slotDataReg n m ⟨0, hm⟩)]
      change basisBits n (slotData g ⟨0, hm⟩) ⟨j.val - 1, by omega⟩ = 0
      rw [hd, basisBits_zero]; rfl

private lemma smallN_wireN_val {n m : ℕ} (hm : 1 ≤ m) (g : Fin (2 ^ ((n + 1) * m)))
    (h0 : (slotReg n m ⟨0, hm⟩).extractIndex g = 0) :
    let wN : Wire ((n + 1) * m) := ⟨n, by nlinarith⟩
    (slotReg n m ⟨0, hm⟩).extractIndex ((QRegister.singleton wN).replaceIndex g 1) =
      ⟨2 ^ n, by have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self n); simpa using this⟩ := by
  intro wN
  apply (basisBits (n + 1)).injective; funext j
  rw [QRegister.basisBits_extractIndex]
  by_cases hjn : j.val = n
  · have hmem : slotReg n m ⟨0, hm⟩ j = QRegister.singleton wN 0 := by
      apply Fin.ext; simp [slotReg, wN, hjn]
    rw [hmem, QRegister.basisBits_replaceIndex_apply, basisBits_eq_testBit (n + 1), hjn,
      Nat.testBit_two_pow_self]
    decide
  · have hout : slotReg n m ⟨0, hm⟩ j ∉ Set.range (QRegister.singleton wN).wires := by
      rintro ⟨_, h⟩
      have hv := congrArg Fin.val h
      simp [slotReg, wN] at hv
      exact hjn hv.symm
    rw [QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hout,
      ← QRegister.basisBits_extractIndex (r := slotReg n m ⟨0, hm⟩), h0, basisBits_zero,
      basisBits_eq_testBit, Nat.testBit_two_pow_of_ne (Ne.symm hjn)]
    rfl

private lemma smallN_setSentinel_inv (res : Var) {n m : ℕ} (hm : 1 ≤ m)
    (O : Unitary (2 ^ ((n + 1) * m))) (Δ0 : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hP0 : ∀ σ, (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δ0 σ).1.mat *
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δ0 σ).1.mat) :
    let Δs := (interp ((smallN_setSentinelCirc res n m hm).compile QProg.qAssign O)).toStateFun Δ0
    Δs.trace = Δ0.trace ∧
    ∀ σ, Δs σ ≠ 0 → σ res = (2 ^ n : ℤ) ∧
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δs σ).1.mat *
        (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δs σ).1.mat := by
  intro Δs
  set slot0 := slotReg n m ⟨0, hm⟩
  set P_slot0Zero : Operator (2 ^ ((n + 1) * m)) := slot0.basisOutcomeProjector 0
  set sentinel : ℤ := (2 ^ n : ℤ)
  have hloss_setSentinel : Lossless ((smallN_setSentinelCirc res n m hm).compile QProg.qAssign O) :=
    .seq (.qAssign _) (.seq (.qMeasure res _) (.qAssign _))
  refine ⟨hloss_setSentinel.trace_eq Δ0, fun σ hnz ↦ ?_⟩
  set wN : Wire ((n + 1) * m) := ⟨n, by nlinarith⟩
  set UX := (QRegister.singleton wN).embedUnitary (ref2Unitary (π / 2))
  set oSent : Fin (2 ^ (n + 1)) := ⟨2 ^ n, by
    have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self n); simpa using this⟩
  have hUX_P0 : ∀ o : Fin (2 ^ (n + 1)),
      slot0.basisOutcomeProjector o * UX.1 * P_slot0Zero =
        if o = oSent then UX.1 * P_slot0Zero else 0 := by
    intro o
    apply matrix_eq_of_mulVec_basisState
    intro b
    by_cases hb0 : slot0.extractIndex b = 0
    · have hP0b : P_slot0Zero *ᵥ basisState b = basisState b := by
        change slot0.basisOutcomeProjector 0 *ᵥ basisState b = basisState b
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_pos hb0]
      have hbit_b : (QRegister.singleton wN).extractIndex b = 0 := by
        apply (basisBits 1).injective; funext i
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have hmem : QRegister.singleton wN 0 = slot0 ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; simp [wN, slot0, slotReg]
        rw [QRegister.basisBits_extractIndex, hmem, ← QRegister.basisBits_extractIndex (r := slot0),
          hb0, basisBits_zero]; rfl
      have hUXb : UX.1 *ᵥ basisState b = basisState ((QRegister.singleton wN).replaceIndex b 1) := by
        funext a
        rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_single_factors, hbit_b]
        have hloc : (ref2Unitary (π / 2)).1 *ᵥ basisState (0 : Fin (2 ^ 1)) = basisState 1 := by
          funext u; fin_cases u <;> simp [ref2Unitary, ref2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hloc, QRegister.tensorState_single_replaceIndex]
      have ha_slot : slot0.extractIndex ((QRegister.singleton wN).replaceIndex b 1) = oSent :=
        smallN_wireN_val hm b hb0
      rw [← Matrix.mulVec_mulVec, hP0b, ← Matrix.mulVec_mulVec, hUXb,
        QRegister.basisOutcomeProjector_mulVec_single, ha_slot]
      by_cases ho : o = oSent
      · subst ho
        rw [if_pos rfl, if_pos rfl, ← Matrix.mulVec_mulVec, hP0b, hUXb]
      · rw [if_neg (Ne.symm ho), if_neg ho, Matrix.zero_mulVec]
    · have hP0b : P_slot0Zero *ᵥ basisState b = 0 := by
        change slot0.basisOutcomeProjector 0 *ᵥ basisState b = 0
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_neg hb0]
      split_ifs
      · rw [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hP0b,
          Matrix.mulVec_zero]
      · rw [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero, Matrix.zero_mulVec]
  have hUX_sq : UX.1 * UX.1 = 1 := by
    have : UX * UX = 1 := by
      rw [← QRegister.embedUnitary_mul]
      have h1 : ref2Unitary (π / 2) * ref2Unitary (π / 2) = 1 :=
        Subtype.ext (ref2Matrix_mul_self (π / 2))
      rw [h1, QRegister.embedUnitary_one]
    exact congrArg Subtype.val this
  have hterm_zero : ∀ (o : Fin (2 ^ (n + 1))) (τ : Store Var), o ≠ oSent →
      ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 o)
        (slot0.computationalBasisMeasurement.toMeasurement.le_one o) τ).1 = 0 := by
    intro o τ ho
    ext1
    rw [cqState_conj_mat, cqState_qAssign_mat, HermitianMat.mat_zero, ← hP0 τ]
    simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
    have hmul0 : slot0.basisOutcomeProjector o * UX.1 * P_slot0Zero = 0 := by
      rw [hUX_P0 o, if_neg ho]
    calc slot0.basisOutcomeProjector o * (UX.1 * (P_slot0Zero * (Δ0 τ).1.mat * P_slot0Zero) * UX.1ᴴ) *
          (slot0.basisOutcomeProjector o)ᴴ
        = (slot0.basisOutcomeProjector o * UX.1 * P_slot0Zero) * (Δ0 τ).1.mat *
            (P_slot0Zero * UX.1ᴴ * (slot0.basisOutcomeProjector o)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul0, Matrix.zero_mul, Matrix.zero_mul]
  have hσ_sent : σ res = sentinel := by
    by_contra hne
    apply hnz
    ext1; ext1
    simp only [Δs, smallN_setSentinelCirc, OracleDynamicCircuit.compile_seq,
      OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_measure,
      QProg.measureRegister, interp, QMonad.Q.toStateFun_bind,
      QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement, uFlipWireN, dif_pos hm,
      cqState_qAssign_iPhase, CQState.qAssign_val, PartialDensityOperator.conj_coe,
      HermitianMat.conj_apply_mat, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
      HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe,
      PartialDensityOperator.val_zero, HermitianMat.mat_zero]
    have hsum0 : (∑ o : Fin (2 ^ (n + 1)),
        (∑' τ : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
          ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 o)
            (slot0.computationalBasisMeasurement.toMeasurement.le_one o) τ.1).1).mat) = 0 := by
      refine Finset.sum_eq_zero fun o _ ↦ ?_
      by_cases ho : o = oSent
      · subst ho
        haveI : IsEmpty {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ} :=
          ⟨fun x ↦ hne (by have := congrFun x.2 res; simpa [Store.subst, oSent, sentinel] using this.symm)⟩
        simp [tsum_empty]
      · rw [HermitianMat.mat_tsum]
        have hz : ∀ τ : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
            (((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 o)
              (slot0.computationalBasisMeasurement.toMeasurement.le_one o) τ.1).1).mat = 0 := fun τ ↦ by
          rw [hterm_zero o τ.1 ho, HermitianMat.mat_zero]
        exact Eq.trans (tsum_congr hz) tsum_zero
    rw [hsum0, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨hσ_sent, ?_⟩
  have hΔs_eq : (Δs σ).1.mat =
      UX.1 * (∑' τ : {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ},
        ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
          (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ.1).1).mat * UX.1ᴴ := by
    simp only [Δs, smallN_setSentinelCirc, OracleDynamicCircuit.compile_seq,
      OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_measure,
      QProg.measureRegister, interp, QMonad.Q.toStateFun_bind,
      QMonad.Q.toStateFun_qAssign, QMonad.Q.toStateFun_qMeasurement, uFlipWireN, dif_pos hm,
      cqState_qAssign_iPhase, CQState.qAssign_val, PartialDensityOperator.conj_coe,
      HermitianMat.conj_apply_mat, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
      HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe]
    congr 2
    rw [Finset.sum_eq_single oSent]
    · intro o _ ho
      rw [HermitianMat.mat_tsum]
      have hz : ∀ τ : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
          (((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 o)
            (slot0.computationalBasisMeasurement.toMeasurement.le_one o) τ.1).1).mat = 0 := fun τ ↦ by
        rw [hterm_zero o τ.1 ho, HermitianMat.mat_zero]
      exact Eq.trans (tsum_congr hz) tsum_zero
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP0_herm : P_slot0Zeroᴴ = P_slot0Zero := QRegister.basisOutcomeProjector_conjTranspose slot0 0
  have hterm_P0 : ∀ τ : Store Var,
      P_slot0Zero * (UX.1 * ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
        (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ).1.mat * UX.1ᴴ) * P_slot0Zero =
      UX.1 * ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
        (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ).1.mat * UX.1ᴴ := by
    intro τ
    rw [cqState_conj_mat, cqState_qAssign_mat]
    simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
    rw [← hP0 τ]
    have h1 : UX.1 * (slot0.basisOutcomeProjector oSent * UX.1 * P_slot0Zero) = P_slot0Zero := by
      rw [hUX_P0 oSent, if_pos rfl, ← Matrix.mul_assoc, hUX_sq, Matrix.one_mul]
    have h1h : (P_slot0Zero * UX.1ᴴ * (slot0.basisOutcomeProjector oSent)ᴴ) * UX.1ᴴ = P_slot0Zero := by
      have := congrArg Matrix.conjTranspose h1
      simpa [Matrix.conjTranspose_mul, hP0_herm, Matrix.mul_assoc] using this
    calc P_slot0Zero * (UX.1 * (slot0.basisOutcomeProjector oSent *
            (UX.1 * (P_slot0Zero * (Δ0 τ).1.mat * P_slot0Zero) * UX.1ᴴ) *
            (slot0.basisOutcomeProjector oSent)ᴴ) * UX.1ᴴ) * P_slot0Zero
        = (P_slot0Zero * (UX.1 * (slot0.basisOutcomeProjector oSent * UX.1 * P_slot0Zero))) *
            (Δ0 τ).1.mat *
            (((P_slot0Zero * UX.1ᴴ * (slot0.basisOutcomeProjector oSent)ᴴ) * UX.1ᴴ) * P_slot0Zero) := by
            simp only [Matrix.mul_assoc]
      _ = (P_slot0Zero * P_slot0Zero) * (Δ0 τ).1.mat * (P_slot0Zero * P_slot0Zero) := by
            rw [h1, h1h]
      _ = P_slot0Zero * (Δ0 τ).1.mat * P_slot0Zero := by
            rw [QRegister.basisOutcomeProjector_mul_self]
      _ = (UX.1 * (slot0.basisOutcomeProjector oSent * UX.1 * P_slot0Zero)) * (Δ0 τ).1.mat *
            ((P_slot0Zero * UX.1ᴴ * (slot0.basisOutcomeProjector oSent)ᴴ) * UX.1ᴴ) := by
            rw [h1, h1h]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hΔs_eq, HermitianMat.mat_tsum]
  have hsum_mat : Summable (fun τ : {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ} ↦
      ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
        (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ.1).1.mat) :=
    Summable.hermitianMatMat (((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
      (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent)).summable.subtype _)
  have hL := (ContinuousLinearMap.map_tsum
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun M ↦ P_slot0Zero * (UX.1 * M * UX.1ᴴ) * P_slot0Zero
         map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
        Operator (2 ^ ((n + 1) * m)) →ₗ[ℂ] Operator (2 ^ ((n + 1) * m)))) hsum_mat)
  have hR := (ContinuousLinearMap.map_tsum
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun M ↦ UX.1 * M * UX.1ᴴ
         map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
        Operator (2 ^ ((n + 1) * m)) →ₗ[ℂ] Operator (2 ^ ((n + 1) * m)))) hsum_mat)
  have hL' : P_slot0Zero * (UX.1 * (∑' τ : {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ},
        ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
          (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ.1).1.mat) * UX.1ᴴ) * P_slot0Zero =
      ∑' τ : {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ},
        P_slot0Zero * (UX.1 * ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
          (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ.1).1.mat * UX.1ᴴ) * P_slot0Zero :=
    hL
  have hR' : UX.1 * (∑' τ : {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ},
        ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
          (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ.1).1.mat) * UX.1ᴴ =
      ∑' τ : {τ : Store Var // τ.subst res (oSent.val : Store.Expr Var) = σ},
        UX.1 * ((Δ0.qAssign UX).conj (slot0.computationalBasisMeasurement.toMeasurement.1 oSent)
          (slot0.computationalBasisMeasurement.toMeasurement.le_one oSent) τ.1).1.mat * UX.1ᴴ :=
    hR
  exact hL'.trans (Eq.trans (tsum_congr fun τ ↦ hterm_P0 τ.1) hR'.symm)

private lemma smallN_OXor_basis {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n)))
    (c : Fin (2 ^ n)) (g : Fin (2 ^ ((n + 1) * m)))
    (hg0 : (slotReg n m ⟨0, hm⟩).extractIndex g = 0) :
    let O := parallelMarkingOracle m S
    let UXor := permutationUnitary (xorSlot0DataPerm n m c)
    let wire0 := QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩
    let w0bit : Fin 2 := if c ∈ S then 1 else 0
    let x' := Function.update (slotData g) ⟨0, hm⟩ c
    let g' := (slotEquiv n m).symm (x', slotMark g + slotInd S x')
    (O.1 * UXor.1) *ᵥ basisState g = basisState g' ∧
    slotData g' ⟨0, hm⟩ = c ∧
    slotMark g' ⟨0, hm⟩ = (if c ∈ S then 1 else 0) ∧
    wire0.extractIndex g' = w0bit ∧
    (slotReg n m ⟨0, hm⟩).extractIndex (xorSlot0DataPerm n m c g') = if c ∈ S then 1 else 0 := by
  intro O UXor wire0 w0bit x' g'
  set slot0 := slotReg n m ⟨0, hm⟩
  set slot0Data := slotDataReg n m ⟨0, hm⟩
  obtain ⟨hgd, hgm⟩ := (smallN_slot0_iff hm g).mp hg0
  have hxor_g : xorSlot0DataPerm n m c g = (slotEquiv n m).symm (x', slotMark g) := by
    simp only [xorSlot0DataPerm, dif_pos hm, Equiv.trans_apply, Equiv.symm_apply_apply, x']
    congr 1; apply Prod.ext
    · funext j; by_cases hj : j = ⟨0, hm⟩
      · subst hj; simp [slotEquiv, hgd, basisBits_zero, zero_add, Function.update_self]
      · simp [slotEquiv, Function.update_of_ne hj]
    · rfl
  have hsd_g' : slotData g' = x' := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
  have hsm_g' : slotMark g' = slotMark g + slotInd S x' :=
    congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
  have hsd0 : slotData g' ⟨0, hm⟩ = c := by rw [hsd_g']; simp [x']
  have hsm0 : slotMark g' ⟨0, hm⟩ = (if c ∈ S then 1 else 0) := by
    rw [hsm_g', Pi.add_apply, hgm, zero_add]; simp [slotInd, x']
  have hvec : (O.1 * UXor.1) *ᵥ basisState g = basisState g' := by
    rw [← Matrix.mulVec_mulVec, permutationUnitary_mulVec_single, hxor_g]
    funext u
    rw [parallelMarkingOracle_mulVec]
    simp only [basisState, Pi.single_apply]
    have hiff : (slotEquiv n m).symm (slotData u, slotMark u + slotInd S (slotData u)) =
        (slotEquiv n m).symm (x', slotMark g) ↔ u = g' := by
      constructor
      · intro hEq
        have hp := (slotEquiv n m).symm.injective hEq
        have hx : slotData u = x' := congrArg Prod.fst hp
        have hb : slotMark u + slotInd S (slotData u) = slotMark g := congrArg Prod.snd hp
        apply (slotEquiv n m).injective
        rw [Equiv.apply_symm_apply]
        apply Prod.ext hx
        funext i
        have hi := congrFun hb i
        simp only [Pi.add_apply] at hi
        rw [hx] at hi
        change slotMark u i = slotMark g i + slotInd S x' i
        rw [← hi, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rintro rfl
        rw [hsd_g', hsm_g']
        congr 1; refine Prod.ext rfl ?_
        funext i; simp only [Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    by_cases hu : u = g'
    · rw [if_pos (hiff.mpr hu), if_pos hu]
    · rw [if_neg (mt hiff.mp hu), if_neg hu]
  have hw0 : wire0.extractIndex g' = w0bit := by
    apply (basisBits 1).injective; funext i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [QRegister.basisBits_extractIndex]
    have hmw : wire0 0 = markerWire n m ⟨0, hm⟩ := by
      apply Fin.ext; simp [wire0, markerWire]
    rw [hmw]
    change slotMark g' ⟨0, hm⟩ = basisBits 1 w0bit 0
    rw [hsm0]
    by_cases hc : c ∈ S <;> simp [w0bit, hc] <;> decide
  have hback : slot0.extractIndex (xorSlot0DataPerm n m c g') = if c ∈ S then 1 else 0 := by
    have hsd_back : slotData (xorSlot0DataPerm n m c g') ⟨0, hm⟩ = 0 := by
      have hp := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply
        (Function.update (slotData g') ⟨0, hm⟩ ((basisBits n).symm (basisBits n (slotData g' ⟨0, hm⟩) + basisBits n c)),
         slotMark g'))
      have h1 : slotData (xorSlot0DataPerm n m c g') =
          Function.update (slotData g') ⟨0, hm⟩ ((basisBits n).symm (basisBits n (slotData g' ⟨0, hm⟩) + basisBits n c)) := by
        simpa [xorSlot0DataPerm, dif_pos hm, slotEquiv] using hp
      have hcc : basisBits n c + basisBits n c = 0 := by
        funext q; exact CharTwo.add_self_eq_zero _
      rw [h1, Function.update_self, hsd0, hcc, basisBits_symm_zero]
    have hsm_back : slotMark (xorSlot0DataPerm n m c g') ⟨0, hm⟩ = if c ∈ S then 1 else 0 := by
      have hp := congrArg Prod.snd ((slotEquiv n m).apply_symm_apply
        (Function.update (slotData g') ⟨0, hm⟩ ((basisBits n).symm (basisBits n (slotData g' ⟨0, hm⟩) + basisBits n c)),
         slotMark g'))
      have h1 : slotMark (xorSlot0DataPerm n m c g') = slotMark g' := by
        simpa [xorSlot0DataPerm, dif_pos hm, slotEquiv] using hp
      rw [h1, hsm0]
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceIte] at hsm_back ⊢
      apply (basisBits (n + 1)).injective; funext j
      rw [QRegister.basisBits_extractIndex]
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext hj; subst hjeq
        have hmw : slot0 ⟨0, Nat.succ_pos n⟩ = markerWire n m ⟨0, hm⟩ := Fin.ext rfl
        rw [hmw]
        change slotMark (xorSlot0DataPerm n m c g') ⟨0, hm⟩ = basisBits (n + 1) 1 ⟨0, Nat.succ_pos n⟩
        rw [hsm_back, basisBits_eq_testBit]
        simp
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
        have hmem : slot0 j = slot0Data ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext; simp [slot0, slot0Data, slotReg, slotDataReg]; omega
        rw [hmem, ← QRegister.basisBits_extractIndex (r := slot0Data)]
        change basisBits n (slotData (xorSlot0DataPerm n m c g') ⟨0, hm⟩) ⟨j.val - 1, by omega⟩ = _
        rw [hsd_back, basisBits_zero, basisBits_eq_testBit]
        have htb : Nat.testBit 1 j.val = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2ge : 2 ≤ 2 ^ j.val := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hjpos
            simpa using this
          have hdiv0 : 1 / 2 ^ j.val = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv0]
        simp [htb]
    · simp only [hc, ↓reduceIte] at hsm_back ⊢
      exact (smallN_slot0_iff hm _).mpr ⟨hsd_back, hsm_back⟩
  exact ⟨hvec, hsd0, hsm0, hw0, hback⟩

private lemma smallN_OXor_projs {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n)))
    (c : Fin (2 ^ n)) :
    let O := parallelMarkingOracle m S
    let UXor := permutationUnitary (xorSlot0DataPerm n m c)
    let P_slot0Zero := (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0
    let wire0 := QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩
    let w0bit : Fin 2 := if c ∈ S then 1 else 0
    (∀ o : Fin 2, wire0.basisOutcomeProjector o * (O.1 * UXor.1) * P_slot0Zero =
      if o = w0bit then (O.1 * UXor.1) * P_slot0Zero else 0) ∧
    (∀ o : Fin (2 ^ n), (slotDataReg n m ⟨0, hm⟩).basisOutcomeProjector o * (O.1 * UXor.1) * P_slot0Zero =
      if o = c then (O.1 * UXor.1) * P_slot0Zero else 0) := by
  intro O UXor P_slot0Zero wire0 w0bit
  set slot0 := slotReg n m ⟨0, hm⟩
  set slot0Data := slotDataReg n m ⟨0, hm⟩
  constructor
  · intro o
    apply matrix_eq_of_mulVec_basisState
    intro b
    by_cases hb0 : slot0.extractIndex b = 0
    · have hP0b : P_slot0Zero *ᵥ basisState b = basisState b := by
        change slot0.basisOutcomeProjector 0 *ᵥ basisState b = basisState b
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_pos hb0]
      obtain ⟨hvec, _, _, hw0, _⟩ := smallN_OXor_basis hm S c b hb0
      rw [← Matrix.mulVec_mulVec, hP0b, ← Matrix.mulVec_mulVec, hvec,
        QRegister.basisOutcomeProjector_mulVec_single, hw0]
      by_cases ho : o = w0bit
      · subst ho
        rw [if_pos rfl, if_pos rfl, ← Matrix.mulVec_mulVec, hP0b, hvec]
      · rw [if_neg (Ne.symm ho), if_neg ho, Matrix.zero_mulVec]
    · have hP0b : P_slot0Zero *ᵥ basisState b = 0 := by
        change slot0.basisOutcomeProjector 0 *ᵥ basisState b = 0
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_neg hb0]
      split_ifs
      · rw [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hP0b,
          Matrix.mulVec_zero]
      · rw [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero, Matrix.zero_mulVec]
  · intro o
    apply matrix_eq_of_mulVec_basisState
    intro b
    by_cases hb0 : slot0.extractIndex b = 0
    · have hP0b : P_slot0Zero *ᵥ basisState b = basisState b := by
        change slot0.basisOutcomeProjector 0 *ᵥ basisState b = basisState b
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_pos hb0]
      obtain ⟨hvec, hsd0, _, _, _⟩ := smallN_OXor_basis hm S c b hb0
      have hsd0' : slot0Data.extractIndex
          ((slotEquiv n m).symm (Function.update (slotData b) ⟨0, hm⟩ c,
            slotMark b + slotInd S (Function.update (slotData b) ⟨0, hm⟩ c))) = c := hsd0
      rw [← Matrix.mulVec_mulVec, hP0b, ← Matrix.mulVec_mulVec, hvec,
        QRegister.basisOutcomeProjector_mulVec_single, hsd0']
      by_cases ho : o = c
      · subst ho
        rw [if_pos rfl, if_pos rfl, ← Matrix.mulVec_mulVec, hP0b, hvec]
      · rw [if_neg (Ne.symm ho), if_neg ho, Matrix.zero_mulVec]
    · have hP0b : P_slot0Zero *ᵥ basisState b = 0 := by
        change slot0.basisOutcomeProjector 0 *ᵥ basisState b = 0
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_neg hb0]
      split_ifs
      · rw [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hP0b,
          Matrix.mulVec_zero]
      · rw [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero, Matrix.zero_mulVec]

private lemma smallN_mid_supp (res : Var) {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n)))
    (c : Fin (2 ^ n)) (Δ_sent : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hsent_P0 : ∀ σ, (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δ_sent σ).1.mat *
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δ_sent σ).1.mat) :
    let O := parallelMarkingOracle m S
    let UXor := permutationUnitary (xorSlot0DataPerm n m c)
    let wire0 := QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩
    let w0bit : Fin 2 := if c ∈ S then 1 else 0
    let Δ_mid := (((Δ_sent.qAssign UXor).qAssign O).qMeasurement res
      wire0.computationalBasisMeasurement.toMeasurement)
    ∀ σ, Δ_mid σ ≠ 0 → σ res = (w0bit.val : ℤ) := by
  intro O UXor wire0 w0bit Δ_mid σ hnz
  set P_slot0Zero := (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0
  have hWle := fun k : Fin (2 ^ 1) ↦ wire0.computationalBasisMeasurement.toMeasurement.le_one k
  have hwire0_OXor := (smallN_OXor_projs hm S c).1
  by_contra hne
  apply hnz; ext1; ext1
  simp only [Δ_mid, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
    HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe,
    PartialDensityOperator.val_zero, HermitianMat.mat_zero]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  by_cases ho : o = w0bit
  · subst ho
    haveI : IsEmpty {τ : Store Var // τ.subst res (w0bit.val : Store.Expr Var) = σ} :=
      ⟨fun x ↦ hne (by have := congrFun x.2 res; simpa [Store.subst] using this.symm)⟩
    simp [tsum_empty]
  · have h0 : ∀ τ : Store Var,
        (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 o) (hWle o) τ).1 = 0 := by
      intro τ; ext1
      rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat, HermitianMat.mat_zero]
      simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
      rw [← hsent_P0 τ]
      have hm0 : wire0.basisOutcomeProjector o * (O.1 * UXor.1) * P_slot0Zero = 0 := by
        rw [hwire0_OXor o, if_neg ho]
      calc wire0.basisOutcomeProjector o *
            (O.1 * (UXor.1 * (P_slot0Zero * (Δ_sent τ).1.mat * P_slot0Zero) * UXor.1ᴴ) * O.1ᴴ) *
            (wire0.basisOutcomeProjector o)ᴴ
          = (wire0.basisOutcomeProjector o * (O.1 * UXor.1) * P_slot0Zero) * (Δ_sent τ).1.mat *
              (P_slot0Zero * UXor.1ᴴ * O.1ᴴ * (wire0.basisOutcomeProjector o)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hm0, Matrix.zero_mul, Matrix.zero_mul]
    have h0' : (∑' τ : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
        (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 o) (hWle o) τ.1).1) = 0 :=
      Eq.trans (tsum_congr fun τ ↦ h0 τ.1) tsum_zero
    exact (congrArg HermitianMat.mat h0').trans HermitianMat.mat_zero

private lemma smallN_checkOne_hit (res : Var) {n m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin (2 ^ n))}
    {c : Fin (2 ^ n)} (hc : c ∈ S) (Δ_sent : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hsent_P0 : ∀ σ, (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δ_sent σ).1.mat *
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δ_sent σ).1.mat) :
    let O := parallelMarkingOracle m S
    let Δ_sent_out := (interp ((smallN_checkOneThenCirc res n m hm c).compile QProg.qAssign O)).toStateFun Δ_sent
    ∀ σ, Δ_sent_out σ ≠ 0 → σ res = c.val := by
  intro O Δ_sent_out σ hso
  set P_slot0Zero := (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0
  set slot0Data := slotDataReg n m ⟨0, hm⟩
  set wire0 := QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩
  set UXor := permutationUnitary (xorSlot0DataPerm n m c)
  set w0bit : Fin 2 := if c ∈ S then 1 else 0
  set Δ_mid := (((Δ_sent.qAssign UXor).qAssign O).qMeasurement res
    wire0.computationalBasisMeasurement.toMeasurement)
  have hWle := fun k : Fin (2 ^ 1) ↦ wire0.computationalBasisMeasurement.toMeasurement.le_one k
  have hDle := fun o : Fin (2 ^ n) ↦ slot0Data.computationalBasisMeasurement.toMeasurement.le_one o
  have hmid_supp := smallN_mid_supp res hm S c Δ_sent hsent_P0
  have hslotD_OXor := (smallN_OXor_projs hm S c).2
  have hw1 : w0bit = 1 := if_pos hc
  have hmid_r1 : Δ_mid.restrict (fun τ ↦ τ res = 1) = Δ_mid := by
    refine Subtype.ext <| funext fun τ ↦ ?_
    by_cases h0 : Δ_mid τ = 0
    · simp [CQState.restrict_coe, h0]
    · simp [CQState.restrict_coe, hmid_supp τ h0, hc]
  have hmid_rn1 : Δ_mid.restrict (fun τ ↦ ¬ τ res = 1) = 0 := by
    refine Subtype.ext <| funext fun τ ↦ ?_
    by_cases h0 : Δ_mid τ = 0
    · simp [CQState.restrict_coe, h0]
    · simp [CQState.restrict_coe, hmid_supp τ h0, hc]
  by_contra hne_c
  apply hso
  have hso_eq : Δ_sent_out = Δ_mid.qMeasurement res slot0Data.computationalBasisMeasurement.toMeasurement := by
    have hstep1 : (((Δ_sent.qAssign (uXorSlot0Data n m c)).qAssign O).qMeasurement res
        wire0.computationalBasisMeasurement.toMeasurement) = Δ_mid := by
      simp only [Δ_mid, UXor, uXorSlot0Data, cqState_qAssign_iPhase]
    dsimp only [Δ_sent_out, smallN_checkOneThenCirc]
    rw [OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_step, interp, QMonad.Q.toStateFun_qAssign,
      OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_oracle, QRegister.whole_embedUnitary, interp,
      QMonad.Q.toStateFun_qAssign,
      OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_measure, QProg.measureRegister, interp,
      QMonad.Q.toStateFun_qMeasurement, hstep1,
      OracleDynamicCircuit.compile_qIf,
      cqIf_toStateFun_of_false_zero _ _ _ _ hmid_r1 hmid_rn1,
      OracleDynamicCircuit.compile_measure, QProg.measureRegister, interp,
      QMonad.Q.toStateFun_qMeasurement]
  rw [hso_eq]
  ext1; ext1
  simp only [CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
    HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe,
    PartialDensityOperator.val_zero, HermitianMat.mat_zero]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  by_cases hoc : o = c
  · rcases hoc with rfl
    haveI : IsEmpty {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ} :=
      ⟨fun x ↦ hne_c (by have := congrFun x.2 res; simpa [Store.subst] using this.symm)⟩
    simp [tsum_empty]
  · have h0 : ∀ τ : Store Var,
        (Δ_mid.conj (slot0Data.computationalBasisMeasurement.toMeasurement.1 o) (hDle o) τ).1 = 0 := by
      intro τ; ext1
      rw [cqState_conj_mat, HermitianMat.mat_zero]
      simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
      have hcomm_proj : ∀ k : Fin (2 ^ 1),
          slot0Data.basisOutcomeProjector o * wire0.basisOutcomeProjector k =
          wire0.basisOutcomeProjector k * slot0Data.basisOutcomeProjector o := by
        intro k
        have hdisj : slot0Data.DisjointWires wire0 := by
          rw [QRegister.disjoint_iff]; intro i j hEq
          have hv := congrArg Fin.val hEq
          simp [slot0Data, slotDataReg, wire0] at hv
        exact QRegister.embedMatrix_comm_of_disjoint slot0Data wire0 hdisj _ _
      have hzero_k : ∀ (k : Fin (2 ^ 1)) (υ : Store Var),
          slot0Data.basisOutcomeProjector o *
            (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 k) (hWle k) υ).1.mat *
            (slot0Data.basisOutcomeProjector o)ᴴ = 0 := by
        intro k υ
        rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat]
        simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
        rw [← hsent_P0 υ]
        have hm0 : slot0Data.basisOutcomeProjector o * (O.1 * UXor.1) * P_slot0Zero = 0 := by
          rw [hslotD_OXor o, if_neg hoc]
        calc slot0Data.basisOutcomeProjector o *
              (wire0.basisOutcomeProjector k *
                (O.1 * (UXor.1 * (P_slot0Zero * (Δ_sent υ).1.mat * P_slot0Zero) * UXor.1ᴴ) * O.1ᴴ) *
                (wire0.basisOutcomeProjector k)ᴴ) *
              (slot0Data.basisOutcomeProjector o)ᴴ
            = wire0.basisOutcomeProjector k *
                ((slot0Data.basisOutcomeProjector o * (O.1 * UXor.1) * P_slot0Zero) *
                  (Δ_sent υ).1.mat *
                  (P_slot0Zero * UXor.1ᴴ * O.1ᴴ * (wire0.basisOutcomeProjector k)ᴴ *
                    (slot0Data.basisOutcomeProjector o)ᴴ)) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (slot0Data.basisOutcomeProjector o) (wire0.basisOutcomeProjector k),
                  hcomm_proj k, Matrix.mul_assoc]
          _ = 0 := by rw [hm0, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
      simp only [Δ_mid, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
        HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe,
        Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [HermitianMat.mat_tsum]
      have hsum_m : Summable (fun υ : {υ : Store Var // υ.subst res (k.val : Store.Expr Var) = τ} ↦
          (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 k) (hWle k) υ.1).1.mat) :=
        Summable.hermitianMatMat ((((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 k) (hWle k)).summable.subtype _)
      have hmap := ContinuousLinearMap.map_tsum
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun M ↦ slot0Data.basisOutcomeProjector o * M * (slot0Data.basisOutcomeProjector o)ᴴ
             map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
             map_smul' := fun r A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
            Operator (2 ^ ((n + 1) * m)) →ₗ[ℂ] Operator (2 ^ ((n + 1) * m)))) hsum_m
      have hmap' : slot0Data.basisOutcomeProjector o *
          (∑' υ : {υ : Store Var // υ.subst res (k.val : Store.Expr Var) = τ},
            (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 k) (hWle k) υ.1).1.mat) *
          (slot0Data.basisOutcomeProjector o)ᴴ =
          ∑' υ : {υ : Store Var // υ.subst res (k.val : Store.Expr Var) = τ},
            slot0Data.basisOutcomeProjector o *
              (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 k) (hWle k) υ.1).1.mat *
              (slot0Data.basisOutcomeProjector o)ᴴ := hmap
      have hz : ∀ υ : {υ : Store Var // υ.subst res (k.val : Store.Expr Var) = τ},
          slot0Data.basisOutcomeProjector o *
            (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 k) (hWle k) υ.1).1.mat *
            (slot0Data.basisOutcomeProjector o)ᴴ = 0 := fun υ ↦ hzero_k k υ.1
      exact hmap'.trans (Eq.trans (tsum_congr hz) tsum_zero)
    have h0' : (∑' τ : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
        (Δ_mid.conj (slot0Data.computationalBasisMeasurement.toMeasurement.1 o) (hDle o) τ.1).1) = 0 :=
      Eq.trans (tsum_congr fun τ ↦ h0 τ.1) tsum_zero
    exact (congrArg HermitianMat.mat h0').trans HermitianMat.mat_zero

private lemma smallN_checkOne_miss (res : Var) {n m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin (2 ^ n))}
    {c : Fin (2 ^ n)} (hc : c ∉ S) (Δ_sent : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hsent_P0 : ∀ σ, (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δ_sent σ).1.mat *
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δ_sent σ).1.mat) :
    let O := parallelMarkingOracle m S
    let Δ_sent_out := (interp ((smallN_checkOneThenCirc res n m hm c).compile QProg.qAssign O)).toStateFun Δ_sent
    ∀ σ, Δ_sent_out σ ≠ 0 →
      σ res = (2 ^ n : ℤ) ∧
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δ_sent_out σ).1.mat *
        (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δ_sent_out σ).1.mat := by
  intro O Δ_sent_out σ hso
  set slot0 := slotReg n m ⟨0, hm⟩
  set P_slot0Zero := slot0.basisOutcomeProjector 0
  set wire0 := QRegister.singleton (n := (n + 1) * m) ⟨0, by nlinarith⟩
  set UXor := permutationUnitary (xorSlot0DataPerm n m c)
  set w0bit : Fin 2 := if c ∈ S then 1 else 0
  set Δ_mid := (((Δ_sent.qAssign UXor).qAssign O).qMeasurement res
    wire0.computationalBasisMeasurement.toMeasurement)
  have hWle := fun k : Fin (2 ^ 1) ↦ wire0.computationalBasisMeasurement.toMeasurement.le_one k
  have hsplit2 : ∀ f : Fin (2 ^ 1) → Operator (2 ^ ((n + 1) * m)), ∑ i, f i = f 0 + f 1 :=
    fun f ↦ Fin.sum_univ_two f
  have hmid_supp := smallN_mid_supp res hm S c Δ_sent hsent_P0
  have hwire0_OXor := (smallN_OXor_projs hm S c).1
  have hw0 : w0bit = 0 := if_neg hc
  have hmid_r1 : Δ_mid.restrict (fun τ ↦ τ res = 1) = 0 := by
    refine Subtype.ext <| funext fun τ ↦ ?_
    by_cases h0 : Δ_mid τ = 0
    · simp [CQState.restrict_coe, h0]
    · have hr0 : τ res = 0 := by simpa [hc] using hmid_supp τ h0
      simp [CQState.restrict_coe, hr0]
  have hmid_rn1 : Δ_mid.restrict (fun τ ↦ ¬ τ res = 1) = Δ_mid := by
    refine Subtype.ext <| funext fun τ ↦ ?_
    by_cases h0 : Δ_mid τ = 0
    · simp [CQState.restrict_coe, h0]
    · have hr0 : τ res = 0 := by simpa [hc] using hmid_supp τ h0
      simp [CQState.restrict_coe, hr0]
  have hP0_uncomp : ∀ τ, P_slot0Zero * ((Δ_mid.qAssign UXor) τ).1.mat * P_slot0Zero =
      ((Δ_mid.qAssign UXor) τ).1.mat := by
    intro τ
    have hP0_mul : P_slot0Zero * (UXor.1 * (wire0.basisOutcomeProjector 0 * (O.1 * UXor.1) * P_slot0Zero)) =
        UXor.1 * (wire0.basisOutcomeProjector 0 * (O.1 * UXor.1) * P_slot0Zero) := by
      rw [hwire0_OXor 0, if_pos hw0.symm]
      apply matrix_eq_of_mulVec_basisState
      intro b
      by_cases hb0 : slot0.extractIndex b = 0
      · have hP0b : P_slot0Zero *ᵥ basisState b = basisState b := by
          change slot0.basisOutcomeProjector 0 *ᵥ basisState b = basisState b
          rw [QRegister.basisOutcomeProjector_mulVec_single, if_pos hb0]
        obtain ⟨hvec, _, _, _, hback⟩ := smallN_OXor_basis hm S c b hb0
        simp only [hc, ↓reduceIte] at hback
        set g' := (slotEquiv n m).symm (Function.update (slotData b) ⟨0, hm⟩ c,
          slotMark b + slotInd S (Function.update (slotData b) ⟨0, hm⟩ c))
        have hstep : (UXor.1 * ((O.1 * UXor.1) * P_slot0Zero)) *ᵥ basisState b =
            basisState (xorSlot0DataPerm n m c g') := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0b, hvec,
            permutationUnitary_mulVec_single]
        rw [← Matrix.mulVec_mulVec, hstep]
        change slot0.basisOutcomeProjector 0 *ᵥ basisState (xorSlot0DataPerm n m c g') =
          basisState (xorSlot0DataPerm n m c g')
        rw [QRegister.basisOutcomeProjector_mulVec_single, if_pos hback]
      · have hP0b : (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 *ᵥ basisState b = 0 := by
          rw [QRegister.basisOutcomeProjector_mulVec_single, if_neg hb0]
        simp only [← Matrix.mulVec_mulVec, hP0b, Matrix.mulVec_zero]
    have hP0_herm : P_slot0Zeroᴴ = P_slot0Zero := QRegister.basisOutcomeProjector_conjTranspose slot0 0
    have hP0_mul_h : (P_slot0Zero * (O.1 * UXor.1)ᴴ * (wire0.basisOutcomeProjector 0)ᴴ) * UXor.1ᴴ * P_slot0Zero =
        (P_slot0Zero * (O.1 * UXor.1)ᴴ * (wire0.basisOutcomeProjector 0)ᴴ) * UXor.1ᴴ := by
      have := congrArg Matrix.conjTranspose hP0_mul
      simpa [Matrix.conjTranspose_mul, hP0_herm, Matrix.mul_assoc] using this
    have hterm1 : ∀ υ : Store Var,
        (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 1) (hWle 1) υ).1 = 0 := by
      intro υ; ext1
      rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat, HermitianMat.mat_zero]
      simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
      rw [← hsent_P0 υ]
      have hm0 : wire0.basisOutcomeProjector 1 * (O.1 * UXor.1) * P_slot0Zero = 0 := by
        rw [hwire0_OXor 1, if_neg (by simp [hc])]
      calc wire0.basisOutcomeProjector 1 *
            (O.1 * (UXor.1 * (P_slot0Zero * (Δ_sent υ).1.mat * P_slot0Zero) * UXor.1ᴴ) * O.1ᴴ) *
            (wire0.basisOutcomeProjector 1)ᴴ
          = (wire0.basisOutcomeProjector 1 * (O.1 * UXor.1) * P_slot0Zero) * (Δ_sent υ).1.mat *
              (P_slot0Zero * UXor.1ᴴ * O.1ᴴ * (wire0.basisOutcomeProjector 1)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hm0, Matrix.zero_mul, Matrix.zero_mul]
    have hterm0 : ∀ υ : Store Var,
        P_slot0Zero * (UXor.1 * (((Δ_sent.qAssign UXor).qAssign O).conj
          (wire0.computationalBasisMeasurement.toMeasurement.1 0) (hWle 0) υ).1.mat * UXor.1ᴴ) * P_slot0Zero =
        UXor.1 * (((Δ_sent.qAssign UXor).qAssign O).conj
          (wire0.computationalBasisMeasurement.toMeasurement.1 0) (hWle 0) υ).1.mat * UXor.1ᴴ := by
      intro υ
      rw [cqState_conj_mat, cqState_qAssign_mat, cqState_qAssign_mat]
      simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply]
      rw [← hsent_P0 υ]
      calc P_slot0Zero * (UXor.1 * (wire0.basisOutcomeProjector 0 *
              (O.1 * (UXor.1 * (P_slot0Zero * (Δ_sent υ).1.mat * P_slot0Zero) * UXor.1ᴴ) * O.1ᴴ) *
              (wire0.basisOutcomeProjector 0)ᴴ) * UXor.1ᴴ) * P_slot0Zero
          = (P_slot0Zero * (UXor.1 * (wire0.basisOutcomeProjector 0 * (O.1 * UXor.1) * P_slot0Zero))) *
              (Δ_sent υ).1.mat *
              ((P_slot0Zero * (O.1 * UXor.1)ᴴ * (wire0.basisOutcomeProjector 0)ᴴ) * UXor.1ᴴ * P_slot0Zero) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (UXor.1 * (wire0.basisOutcomeProjector 0 * (O.1 * UXor.1) * P_slot0Zero)) *
              (Δ_sent υ).1.mat *
              ((P_slot0Zero * (O.1 * UXor.1)ᴴ * (wire0.basisOutcomeProjector 0)ᴴ) * UXor.1ᴴ) := by
              rw [hP0_mul, hP0_mul_h]
        _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
      Δ_mid, CQState.qMeasurement, CQState.sum_coe,
      PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum,
      CQState.assign, CQState.map_coe_coe]
    rw [hsplit2]
    simp only [hterm1, tsum_zero, HermitianMat.mat_zero, add_zero]
    rw [HermitianMat.mat_tsum]
    have hsum_m : Summable (fun υ : {υ : Store Var // υ.subst res ((0 : Fin (2 ^ 1)).val : Store.Expr Var) = τ} ↦
        (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 0) (hWle 0) υ.1).1.mat) :=
      Summable.hermitianMatMat ((((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 0) (hWle 0)).summable.subtype _)
    have hL := ContinuousLinearMap.map_tsum
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun M ↦ P_slot0Zero * (UXor.1 * M * UXor.1ᴴ) * P_slot0Zero
           map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun r A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
          Operator (2 ^ ((n + 1) * m)) →ₗ[ℂ] Operator (2 ^ ((n + 1) * m)))) hsum_m
    have hR := ContinuousLinearMap.map_tsum
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun M ↦ UXor.1 * M * UXor.1ᴴ
           map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun r A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
          Operator (2 ^ ((n + 1) * m)) →ₗ[ℂ] Operator (2 ^ ((n + 1) * m)))) hsum_m
    have hL' : P_slot0Zero * (UXor.1 *
          (∑' υ : {υ : Store Var // υ.subst res ((0 : Fin (2 ^ 1)).val : Store.Expr Var) = τ},
            (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 0) (hWle 0) υ.1).1.mat) *
          UXor.1ᴴ) * P_slot0Zero =
        ∑' υ : {υ : Store Var // υ.subst res ((0 : Fin (2 ^ 1)).val : Store.Expr Var) = τ},
          P_slot0Zero * (UXor.1 * (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 0)
            (hWle 0) υ.1).1.mat * UXor.1ᴴ) * P_slot0Zero := hL
    have hR' : UXor.1 *
          (∑' υ : {υ : Store Var // υ.subst res ((0 : Fin (2 ^ 1)).val : Store.Expr Var) = τ},
            (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 0) (hWle 0) υ.1).1.mat) *
          UXor.1ᴴ =
        ∑' υ : {υ : Store Var // υ.subst res ((0 : Fin (2 ^ 1)).val : Store.Expr Var) = τ},
          UXor.1 * (((Δ_sent.qAssign UXor).qAssign O).conj (wire0.computationalBasisMeasurement.toMeasurement.1 0)
            (hWle 0) υ.1).1.mat * UXor.1ᴴ := hR
    exact hL'.trans (Eq.trans (tsum_congr fun υ ↦ hterm0 υ.1) hR'.symm)
  have hso_eq : Δ_sent_out =
      (interp ((smallN_setSentinelCirc res n m hm).compile QProg.qAssign O)).toStateFun (Δ_mid.qAssign UXor) := by
    have hstep1 : (((Δ_sent.qAssign (uXorSlot0Data n m c)).qAssign O).qMeasurement res
        wire0.computationalBasisMeasurement.toMeasurement) = Δ_mid := by
      simp only [Δ_mid, UXor, uXorSlot0Data, cqState_qAssign_iPhase]
    dsimp only [Δ_sent_out, smallN_checkOneThenCirc]
    rw [OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_step, interp, QMonad.Q.toStateFun_qAssign,
      OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_oracle, QRegister.whole_embedUnitary, interp,
      QMonad.Q.toStateFun_qAssign,
      OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_measure, QProg.measureRegister, interp,
      QMonad.Q.toStateFun_qMeasurement, hstep1,
      OracleDynamicCircuit.compile_qIf,
      cqIf_toStateFun_of_true_zero _ _ _ _ hmid_r1 hmid_rn1,
      OracleDynamicCircuit.compile_seq, interp, QMonad.Q.toStateFun_bind,
      OracleDynamicCircuit.compile_step, interp, QMonad.Q.toStateFun_qAssign,
      uXorSlot0Data, cqState_qAssign_iPhase]
  obtain ⟨_, hsent_after⟩ := smallN_setSentinel_inv res hm O (Δ_mid.qAssign UXor) hP0_uncomp
  rw [hso_eq] at hso ⊢
  exact hsent_after σ hso

private def smallN_Inv (res : Var) {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n)))
    (scanned : List (Fin (2 ^ n))) (Δ : CQState (Store Var) (2 ^ ((n + 1) * m))) : Prop :=
  ∀ σ, Δ σ ≠ 0 →
    (∃ x ∈ S, σ res = x.val) ∨
    (σ res = (2 ^ n : ℤ) ∧ (∀ x ∈ scanned, x ∉ S) ∧
      (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 * (Δ σ).1.mat *
        (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0 = (Δ σ).1.mat)

private lemma cqIf_skip_props {d : ℕ} [NeZero d]
    (cond : Store Var → Prop) [DecidablePred cond]
    (P : QProg Var d) (Δ : CQState (Store Var) d) :
    let Δ_out := (interp (.qIf cond P .skip)).toStateFun Δ
    let Δ_then := (interp P).toStateFun (Δ.restrict cond)
    (∀ σ, Δ_out σ ≠ 0 → Δ_then σ ≠ 0 ∨ (Δ σ ≠ 0 ∧ ¬ cond σ)) ∧
    (∀ σ, cond σ → (Δ_out σ).1.mat = (Δ_then σ).1.mat) := by
  intro Δ_out Δ_then
  have hval : ∀ σ, (Δ_out σ).1 = (Δ_then σ).1 + ((Δ.restrict (¬ cond ·)) σ).1 := fun σ ↦ by
    dsimp only [Δ_out]
    rw [interp_qIf, QMonad.Q.toStateFun_cqIf, CQState.add_coe, PartialDensityOperator.add_coe,
      interp_skip, QMonad.Q.toStateFun_pure]
  constructor
  · intro σ hnz
    by_cases ht : Δ_then σ ≠ 0
    · exact Or.inl ht
    · push_neg at ht
      right
      by_cases hc : cond σ
      · exfalso; apply hnz; apply Subtype.ext
        have h0 : (Δ.restrict (¬ cond ·)) σ = 0 := by simp [CQState.restrict_coe, hc]
        rw [hval σ, ht, h0, PartialDensityOperator.val_zero, add_zero]
      · refine ⟨fun hΔ0 ↦ hnz (Subtype.ext ?_), hc⟩
        have h0 : (Δ.restrict (¬ cond ·)) σ = 0 := by simp [CQState.restrict_coe, hc, hΔ0]
        rw [hval σ, ht, h0, PartialDensityOperator.val_zero, add_zero]
  · intro σ hc
    have h1 := hval σ
    have h0 : (Δ.restrict (¬ cond ·)) σ = 0 := by simp [CQState.restrict_coe, hc]
    rw [h0, PartialDensityOperator.val_zero, add_zero] at h1
    exact congrArg HermitianMat.mat h1

private lemma smallN_checkOne_step (res : Var) {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 ^ n)))
    (scanned : List (Fin (2 ^ n))) (c : Fin (2 ^ n))
    (Δ0 : CQState (Store Var) (2 ^ ((n + 1) * m)))
    (hInv : smallN_Inv res hm S scanned Δ0) :
    let O := parallelMarkingOracle m S
    let Δ1 := (interp ((smallN_checkOneCirc res n m hm c).compile QProg.qAssign O)).toStateFun Δ0
    Δ1.trace = Δ0.trace ∧ smallN_Inv res hm S (c :: scanned) Δ1 := by
  intro O Δ1
  set P_slot0Zero : Operator (2 ^ ((n + 1) * m)) := (slotReg n m ⟨0, hm⟩).basisOutcomeProjector 0
  set sentinel : ℤ := (2 ^ n : ℤ)
  have hloss_sent : Lossless ((smallN_setSentinelCirc res n m hm).compile QProg.qAssign O) :=
    .seq (.qAssign _) (.seq (.qMeasure res _) (.qAssign _))
  have hloss_then : Lossless ((smallN_checkOneThenCirc res n m hm c).compile QProg.qAssign O) :=
    .seq (.qAssign _) (.seq (.qAssign _) (.seq (.qMeasure res _)
      (.qIf _ (.qMeasure res _) (.seq (.qAssign _) hloss_sent))))
  have hloss_chk : Lossless ((smallN_checkOneCirc res n m hm c).compile QProg.qAssign O) :=
    .qIf _ hloss_then .skip
  refine ⟨hloss_chk.trace_eq Δ0, ?_⟩
  set Δ_sent := Δ0.restrict (fun σ ↦ σ res = sentinel)
  have hsent_P0 : ∀ σ, P_slot0Zero * (Δ_sent σ).1.mat * P_slot0Zero = (Δ_sent σ).1.mat := by
    intro σ
    by_cases h0 : Δ_sent σ = 0
    · simp [h0]
    · have hEq : σ res = sentinel := by
        by_contra hne; exact h0 (by simp [Δ_sent, CQState.restrict_coe, hne])
      have hnz0 : Δ0 σ ≠ 0 := fun h ↦ h0 (by simp [Δ_sent, CQState.restrict_coe, h])
      rcases hInv σ hnz0 with ⟨x, _, hx⟩ | hb
      · have hlt : (x.val : ℤ) < sentinel := by dsimp only [sentinel]; exact_mod_cast x.isLt
        omega
      · simpa [Δ_sent, CQState.restrict_coe, hEq] using hb.2.2
  have hsent_scan : Δ_sent ≠ 0 → ∀ x ∈ scanned, x ∉ S := by
    intro hne
    have hex : ∃ σ, Δ_sent σ ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hne (Subtype.ext (funext hall))
    obtain ⟨σ, hσ⟩ := hex
    have hEq : σ res = sentinel := by
      by_contra hns; exact hσ (by simp [Δ_sent, CQState.restrict_coe, hns])
    have hnz0 : Δ0 σ ≠ 0 := fun h ↦ hσ (by simp [Δ_sent, CQState.restrict_coe, h])
    rcases hInv σ hnz0 with ⟨x, _, hx⟩ | hb
    · have hlt : (x.val : ℤ) < sentinel := by dsimp only [sentinel]; exact_mod_cast x.isLt
      omega
    · exact hb.2.1
  set P_then : QProg Var (2 ^ ((n + 1) * m)) :=
    (smallN_checkOneThenCirc res n m hm c).compile QProg.qAssign O
  set Δ_sent_out := (interp P_then).toStateFun Δ_sent
  have hΔ1_qif : Δ1 = (interp (.qIf (fun σ ↦ σ res = sentinel) P_then .skip)).toStateFun Δ0 := by
    change (interp ((OracleDynamicCircuit.qIf (fun σ ↦ σ res = sentinel)
      (smallN_checkOneThenCirc res n m hm c) .skip).compile QProg.qAssign O)).toStateFun Δ0 = _
    rw [OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_skip]
  obtain ⟨hΔ1_split, hΔ1_sent_mat⟩ := cqIf_skip_props (fun σ ↦ σ res = sentinel) P_then Δ0
  intro σ hnz
  rw [hΔ1_qif] at hnz
  rcases hΔ1_split σ hnz with hso | ⟨h0, hne⟩
  · have hsent_ne : Δ_sent ≠ 0 := by
      intro h0
      have h0' : Δ_sent_out = 0 := by
        dsimp only [Δ_sent_out]
        rw [h0, interp_toStateFun_zero]
      change Δ_sent_out σ ≠ 0 at hso
      exact hso (by rw [h0']; rfl)
    by_cases hc : c ∈ S
    · exact Or.inl ⟨c, hc, smallN_checkOne_hit res hm hc Δ_sent hsent_P0 σ hso⟩
    · right
      obtain ⟨hres_s, hP0_s⟩ := smallN_checkOne_miss res hm hc Δ_sent hsent_P0 σ hso
      refine ⟨hres_s, fun x hx ↦ ?_, ?_⟩
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hc
        · exact hsent_scan hsent_ne x hx'
      · rw [hΔ1_qif, hΔ1_sent_mat σ hres_s]
        exact hP0_s
  · rcases hInv σ h0 with ha | hb
    · exact Or.inl ha
    · exact (hne hb.1).elim

/-- Small-`n` deterministic slot-`0` fallback correctness: for EVERY `1 ≤ n`, `1 ≤ m`, nonempty `S`,
`qset ;; smallNFallbackCircuit` establishes `∃ x ∈ S, σ res = x.val` with probability `1`! -/
theorem smallNFallbackCircuit_correctness {res : Var} {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Finset (Fin (2 ^ n))} (hSne : S.Nonempty) :
    let O := parallelMarkingOracle m S
    ⦃ ⊤ ⦄
    qset ;; (smallNFallbackCircuit res n m hm).compile QProg.qAssign O
    ⦃ fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝ ⦄ := by
  intro O
  set slot0 := slotReg n m ⟨0, hm⟩
  set P_slot0Zero : Operator (2 ^ ((n + 1) * m)) := slot0.basisOutcomeProjector 0
  have hfold_chk : ∀ (l scanned : List (Fin (2 ^ n)))
      (Δ0 : CQState (Store Var) (2 ^ ((n + 1) * m))),
      smallN_Inv res hm S scanned Δ0 →
      let Δf := (interp ((OracleDynamicCircuit.sequence (l.map (smallN_checkOneCirc res n m hm))).compile
        QProg.qAssign O)).toStateFun Δ0
      Δf.trace = Δ0.trace ∧ smallN_Inv res hm S (l.reverse ++ scanned) Δf := by
    intro l
    induction l with
    | nil =>
        intro scanned Δ0 hInv
        exact ⟨rfl, by simpa using hInv⟩
    | cons c cs ih =>
        intro scanned Δ0 hInv
        obtain ⟨htr1, hInv1⟩ := smallN_checkOne_step res hm S scanned c Δ0 hInv
        obtain ⟨htr2, hInv2⟩ := ih (c :: scanned) _ hInv1
        refine ⟨htr2.trans htr1, ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using hInv2
  intro Δ
  have hqset_P0 : ∀ σ, P_slot0Zero * (Δ.qSet σ).1.mat * P_slot0Zero = (Δ.qSet σ).1.mat := by
    intro σ
    have hsingle : (Δ.qSet σ).1.mat = ((Δ σ).1.trace : ℂ) • pureStateDensity (basisState 0) := by
      rw [CQState.qSet_val, PartialDensityOperator.single_coe]
      ext a b
      rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
      · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply]
      · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
          hb, hb.symm]
      · simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
          ha, ha.symm]
      · by_cases hab : a = b <;>
          simp [HermitianMat.single, pureStateDensity, Matrix.vecMulVec_apply, Pi.single_apply,
            ha, ha.symm, hb, hb.symm, hab]
    have hP0_0 : P_slot0Zero *ᵥ basisState (0 : Fin (2 ^ ((n + 1) * m))) = basisState 0 := by
      have hex : slot0.extractIndex 0 = 0 := by
        apply (basisBits (n + 1)).injective; funext i
        rw [QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl
      change slot0.basisOutcomeProjector 0 *ᵥ basisState 0 = basisState 0
      rw [QRegister.basisOutcomeProjector_mulVec_single, if_pos hex]
    rw [hsingle, Matrix.mul_smul, Matrix.smul_mul]
    have hP0_h : P_slot0Zeroᴴ = P_slot0Zero := QRegister.basisOutcomeProjector_conjTranspose slot0 0
    have hconj0 : P_slot0Zero * pureStateDensity (basisState 0) * P_slot0Zero =
        pureStateDensity (basisState 0) := by
      calc P_slot0Zero * pureStateDensity (basisState 0) * P_slot0Zero
          = P_slot0Zero * pureStateDensity (basisState 0) * P_slot0Zeroᴴ := by rw [hP0_h]
        _ = pureStateDensity (P_slot0Zero *ᵥ basisState 0) := matrix_conj_pureStateDensity _ _
        _ = pureStateDensity (basisState 0) := by rw [hP0_0]
    rw [hconj0]
  obtain ⟨htr_s, hInv_s⟩ := smallN_setSentinel_inv res hm O Δ.qSet hqset_P0
  have hInv0 : smallN_Inv res hm S []
      ((interp ((smallN_setSentinelCirc res n m hm).compile QProg.qAssign O)).toStateFun Δ.qSet) :=
    fun σ hnz ↦ Or.inr ⟨(hInv_s σ hnz).1, by simp, (hInv_s σ hnz).2⟩
  obtain ⟨htr_f, hInv_f⟩ := hfold_chk (List.finRange (2 ^ n)) [] _ hInv0
  set Δ_final := (interp (qset ;; (smallNFallbackCircuit res n m hm).compile QProg.qAssign O)).toStateFun Δ
  have hΔ_final_eq : Δ_final =
      (interp ((OracleDynamicCircuit.sequence ((List.finRange (2 ^ n)).map (smallN_checkOneCirc res n m hm))).compile
        QProg.qAssign O)).toStateFun
        ((interp ((smallN_setSentinelCirc res n m hm).compile QProg.qAssign O)).toStateFun Δ.qSet) := by
    simp only [Δ_final, smallNFallbackCircuit_eq_defs, OracleDynamicCircuit.compile_seq,
      interp_qSeq, interp_qSet, QMonad.Q.toStateFun_bind, QMonad.Q.toStateFun_qSet]
  have htr_final : Δ_final.trace = Δ.trace := by
    rw [hΔ_final_eq, htr_f, htr_s, CQState.trace_qSet]
  have hall_good : ∀ σ, Δ_final σ ≠ 0 → ∃ x ∈ S, σ res = x.val := by
    intro σ hnz
    rw [hΔ_final_eq] at hnz
    rcases hInv_f σ hnz with ha | ⟨_, hnone, _⟩
    · exact ha
    · obtain ⟨x₀, hx₀⟩ := hSne
      exact (hnone x₀ (by simp [List.mem_finRange]) hx₀).elim
  rw [expect_top, expect_ofProp, ← htr_final]
  have hrestr : Δ_final.restrict (fun σ ↦ ∃ x ∈ S, σ res = (x.val : ℤ)) = Δ_final := by
    refine Subtype.ext <| funext fun σ ↦ ?_
    by_cases h0 : Δ_final σ = 0 <;> simp [CQState.restrict_coe, h0, hall_good]
  rw [hrestr]

/-- Master probability-`1` correctness theorem for `findAnyCircuit` across ALL `1 ≤ n`, `1 ≤ m`,
`1 ≤ k ≤ 2 ^ n`, and ALL `S` with `S.card = k`! -/
theorem findAnyCircuit_correctness {res : Var} {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : 1 ≤ k) {S : Finset (Fin (2 ^ n))} (hS : S.card = k) :
    ⦃ ⊤ ⦄
    qset ;; (findAnyCircuit res n m k).compile QProg.qAssign (parallelMarkingOracle m S)
    ⦃ fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝ ⦄ := by
  unfold findAnyCircuit
  rw [dif_pos hm]
  split_ifs with hreg
  · exact wmMainCircuit_correctness hm hreg hS
  · exact smallNFallbackCircuit_correctness hn hm (Finset.card_pos.mp (by omega))

end EndToEnd

end QuantumComputation.Algorithms.Grover.FindAnyWM
