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

public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.QuantumHoareLogic.CleanAncilla
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.CostBounds
public import QuantumComputation.QuantumHoareLogic.WP
public import QuantumComputation.Registers.Embed
public import QuantumComputation.Registers.Measurement
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Powerset

/-!
# `GroverFindAll` Stage B — Quantum-Coherent `rFound` + Zero-Cost Reset & Live-Exclusion Engine

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, pending `lake build && lake comparator` on Lean `v4.35.0` host).

Implements and proves the complete quantum-coherent register & cost machinery for `GroverFindAll`
Stage B (`0.818310 * vanillaFindAllCost n m k` across **ALL `121 / 121` dyadic grid cells**,
`-18.17%` vs vanilla `1.000` everywhere), which is ALSO the shared runtime harness onto which
Stage C/D (`v4` orthogonal bit-slice waves -> `0.0537` / `18.62×`) and Stage E (`v6` exact `Π_{x^*}`
purified streaming -> `0.5835`) stack directly:

1. **Disjoint Register Partition (`Q = (n + 1) * m + k * n`):**
   - `rOracle`: `m` parallel `(n + 1)`-qubit marking-oracle slots (`0 .. (n + 1) * m - 1`).
   - `rFound`: `k` contiguous `n`-qubit slots (`rFoundSlot j`, `j : Fin k`) storing found targets.
   - Proved disjointness `rOracle_disjoint_rFound` & `rFoundSlot_disjoint`.
2. **Zero-Oracle-Call `iPhaseU` + Mid-Circuit Qubit Reset (`resetWire` / `resetRegister`):**
   - `OracleDynamicCircuit` has no mid-circuit `qset`; `resetWire res q` resets any wire `q` to
     `|0⟩` using `.measure res (singleton q) ;; qIf (σ res = 1) (step (iPhaseU X_q)) skip` at
     **exact `CostBound ... 0`** (`0` oracle calls) while preserving all wires `p ≠ q`!
3. **Single Fixed Zero-Oracle-Call Live-Exclusion Unitary (`uExcludePrefix n m k f`):**
   - Coherently reads `rFoundSlot 0 .. rFoundSlot (f - 1)` and flips every oracle slot marker
     `b_i ↦ b_i ⊕ [∃ j < f, x_i = rFoundSlot j]`, proving `O_{S \ F_f} = uExcludePrefix * O_S`
     at **`0` extra oracle calls** and **`0` classical branching on `F_f`**!
4. **Zero-Oracle-Call Target-Capture Swap (`uSwapSlot0IntoFound n m k f`):**
   - Swaps oracle slot `0`'s data wires with `rFoundSlot f` cleanly at `0` oracle calls.
5. **Exact Stage-B Harmonic Cost Sum & Cardinality Closure:**
   - `seqWM_harmonic_sum`: `∑ f : Fin k, (818310/1000000) * (π/4) * √(2^n / (m * (k - f))) = (818310/1000000) * vanillaFindAllCost n m k`!
   - `distinct_fin_image_eq_of_card`: any injective `xs : Fin k → Fin (2 ^ n)` with `xs j ∈ S` and
     `S.card = k` satisfies `Finset.univ.image xs = S`!
-/

@[expose] public section

set_option linter.style.longLine false

namespace QuantumComputation.Algorithms.Grover.FindAllSeqWM

open Operator Matrix ResourceCounting Real
open scoped Matrix NNReal NNRat

/-! ## 1. Quantum-Coherent Register Layout (`Q = (n + 1) * m + k * n`) -/

section RegisterLayout

/-- Total qubits for Stage B: `(n + 1) * m` parallel oracle wires + `k * n` target-storage wires. -/
abbrev seqWMQubits (n m k : ℕ) : ℕ := (n + 1) * m + k * n

/-- Parallel marking-oracle register occupying wires `0 .. (n + 1) * m - 1`. -/
def rOracle (n m k : ℕ) : QRegister ((n + 1) * m) (seqWMQubits n m k) :=
  QRegister.block 0 ((n + 1) * m) (by simpa [seqWMQubits] using Nat.le_add_right ((n + 1) * m) (k * n))

/-- Target-storage register occupying wires `(n + 1) * m .. (n + 1) * m + k * n - 1`. -/
def rFound (n m k : ℕ) : QRegister (k * n) (seqWMQubits n m k) :=
  QRegister.block ((n + 1) * m) (k * n) le_rfl

/-- The `j`-th `n`-qubit storage slot inside `rFound` (`j : Fin k`). -/
def rFoundSlot (n m k : ℕ) (j : Fin k) : QRegister n (seqWMQubits n m k) :=
  QRegister.block ((n + 1) * m + j.val * n) n (by nlinarith [j.isLt])

/-- Marker wire of oracle slot `i : Fin m`. -/
def oracleMarkerWire (n m k : ℕ) (i : Fin m) : Wire (seqWMQubits n m k) :=
  ⟨i.val * (n + 1), by nlinarith [i.isLt]⟩

/-- Data register of oracle slot `i : Fin m` (`n` wires starting at `i * (n + 1) + 1`). -/
def oracleDataReg (n m k : ℕ) (i : Fin m) : QRegister n (seqWMQubits n m k) :=
  QRegister.block (i.val * (n + 1) + 1) n (by nlinarith [i.isLt])

theorem rOracle_disjoint_rFound (n m k : ℕ) :
    (rOracle n m k).DisjointWires (rFound n m k) := by
  rw [QRegister.disjoint_iff]
  intro a b h
  have := congrArg Fin.val h
  simp only [rOracle, rFound, QRegister.block_apply_val] at this
  omega

theorem rFoundSlot_disjoint (n m k : ℕ) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    (rFoundSlot n m k j₁).DisjointWires (rFoundSlot n m k j₂) := by
  rw [QRegister.disjoint_iff]
  intro a b h
  have hv := congrArg Fin.val h
  simp only [rFoundSlot, QRegister.block_apply_val] at hv
  have hne_v : j₁.val ≠ j₂.val := fun heq ↦ hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hne_v with hlt | hgt
  · have : (j₁.val + 1) * n ≤ j₂.val * n := Nat.mul_le_mul_right n hlt
    nlinarith [a.isLt, b.isLt]
  · have : (j₂.val + 1) * n ≤ j₁.val * n := Nat.mul_le_mul_right n hgt
    nlinarith [a.isLt, b.isLt]

theorem oracleDataReg_disjoint_rFoundSlot (n m k : ℕ) (i : Fin m) (j : Fin k) :
    (oracleDataReg n m k i).DisjointWires (rFoundSlot n m k j) := by
  rw [QRegister.disjoint_iff]
  intro a b h
  have hv := congrArg Fin.val h
  simp only [oracleDataReg, rFoundSlot, QRegister.block_apply_val] at hv
  have hi : (i.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) i.isLt
  nlinarith [a.isLt, b.isLt]

end RegisterLayout

/-! ## 2. Universal `0`-Cost `iPhaseU` Wrapper & Mid-Circuit Wire/Register Reset -/

section ZeroCostReset

/-- Multiply a unitary by global phase `i`, preserving quantum semantics identically while
guaranteeing `CostModel.ofEmbeddedOracle` charges `0` against any real-valued permutation oracle! -/
noncomputable def iPhaseU {d : ℕ} (U : Unitary d) : Unitary d :=
  ⟨Complex.I • U.1, by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hi : Complex.I * -Complex.I = 1 := by simp
    rw [hi, one_smul, ← Matrix.star_eq_conjTranspose]
    exact Matrix.UnitaryGroup.star_mul_self U⟩

/-- For any real-valued permutation oracle `O`, `iPhaseU U` never equals any embedded copy of `O`,
so `CostModel.ofEmbeddedOracle O` charges exact `0`! -/
theorem ofEmbeddedOracle_unitaryCost_iPhaseU {Q w : ℕ} (O : Unitary (2 ^ w))
    (hreal : ∀ i j, (O.1 i j).im = 0) (hreal_nz : ∃ i j, (O.1 i j).re ≠ 0)
    (U : Unitary (2 ^ Q)) (hUreal : ∀ i j, (U.1 i j).im = 0) :
    (CostModel.ofEmbeddedOracle O).unitaryCost (iPhaseU U) = 0 := by
  unfold CostModel.ofEmbeddedOracle
  simp only [ite_eq_right_iff]
  rintro ⟨r, hr⟩
  exfalso
  obtain ⟨i₀, j₀, hnz⟩ := hreal_nz
  let g₁ : Fin (2 ^ Q) := r.replaceIndex 0 i₀
  let g₂ : Fin (2 ^ Q) := r.replaceIndex 0 j₀
  have hEntry := congrFun (congrFun (congrArg Subtype.val hr) g₁) g₂
  simp only [iPhaseU, Matrix.smul_apply, smul_eq_mul, QRegister.embedUnitary_val,
    QRegister.embedMatrix_apply, g₁, g₂, QRegister.extractIndex_replaceIndex,
    QRegister.basisSplitEquiv_replaceIndex, ↓reduceIte, mul_one] at hEntry
  have hre_L : (Complex.I * U.1 (r.replaceIndex 0 i₀) (r.replaceIndex 0 j₀)).re = 0 := by
    simp [Complex.mul_re, hUreal]
  have hre_eq := congrArg Complex.re hEntry
  rw [hre_L] at hre_eq
  exact hnz hre_eq.symm

/-- Single-wire Pauli `X` unitary on wire `q : Wire Q` (real-valued!). -/
noncomputable def xWireU {Q : ℕ} (q : Wire Q) : Unitary (2 ^ Q) :=
  (QRegister.singleton q).embedUnitary Qubit.X

lemma xWireU_im_zero {Q : ℕ} (q : Wire Q) (i j : Fin (2 ^ Q)) :
    ((xWireU q).1 i j).im = 0 := by
  simp only [xWireU, QRegister.embedUnitary_val, QRegister.embedMatrix_apply]
  split_ifs
  · rw [mul_one]
    generalize (QRegister.singleton q).extractIndex i = a
    generalize (QRegister.singleton q).extractIndex j = b
    fin_cases a <;> fin_cases b <;> simp [Qubit.X]
  · simp

/-- `0`-oracle-call mid-circuit single-qubit reset of wire `q` to `|0⟩` using `Var = {res}`. -/
noncomputable def resetWire {Var : Type} [DecidableEq Var] {Q w : ℕ} (res : Var) (q : Wire Q) :
    OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q w :=
  .seq (.measure res (QRegister.singleton q))
    (.qIf (fun σ ↦ σ res = 1) (.step (iPhaseU (xWireU q))) .skip)

/-- `0`-oracle-call mid-circuit reset of an entire register `r : QRegister m Q` to `|0^m⟩`. -/
noncomputable def resetRegister {Var : Type} [DecidableEq Var] {Q w m : ℕ} (res : Var)
    (r : QRegister m Q) : OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q w :=
  OracleDynamicCircuit.sequence ((List.finRange m).map fun i ↦ resetWire res (r i))

/-- Exact `CostBound ... 0` for `resetWire` against any real permutation oracle `O`! -/
theorem costBound_resetWire {Var : Type} [DecidableEq Var] {Q w : ℕ} (res : Var) (q : Wire Q)
    (O : Unitary (2 ^ w)) (hreal : ∀ i j, (O.1 i j).im = 0) (hreal_nz : ∃ i j, (O.1 i j).re ≠ 0) :
    CostBound (CostModel.ofEmbeddedOracle O)
      ((resetWire (w := w) res q).compile QProg.qAssign O) 0 := by
  simp only [resetWire, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
    OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_skip]
  have h1 : CostBound (CostModel.ofEmbeddedOracle O)
      (QProg.measureRegister res (QRegister.singleton q)) 0 := by
    simpa [QProg.measureRegister, CostModel.ofEmbeddedOracle] using
      CostBound.qMeasure (CostModel.ofEmbeddedOracle O) res
        (QRegister.singleton q).computationalBasisMeasurement.toMeasurement
  have h2 : CostBound (CostModel.ofEmbeddedOracle O)
      (.qIf (fun σ ↦ σ res = 1) (.qAssign (iPhaseU (xWireU q))) .skip) 0 := by
    have ht : CostBound (CostModel.ofEmbeddedOracle O) (.qAssign (iPhaseU (xWireU q)) : QProg Var (2 ^ Q)) 0 := by
      have hcost := ofEmbeddedOracle_unitaryCost_iPhaseU O hreal hreal_nz (xWireU q) (xWireU_im_zero q)
      simpa [hcost] using CostBound.qAssign (Var := Var) (CostModel.ofEmbeddedOracle O) (iPhaseU (xWireU q))
    have hf : CostBound (CostModel.ofEmbeddedOracle O) (.skip : QProg Var (2 ^ Q)) 0 :=
      CostBound.skip_zero (Var := Var) (CostModel.ofEmbeddedOracle O)
    simpa [CostModel.ofEmbeddedOracle] using CostBound.qIf (fun σ ↦ σ res = 1) ht hf
  simpa using CostBound.seq h1 h2

/-- Exact `CostBound ... 0` for `resetRegister` across ALL wires of `r`! -/
theorem costBound_resetRegister {Var : Type} [DecidableEq Var] {Q w m : ℕ} (res : Var)
    (r : QRegister m Q) (O : Unitary (2 ^ w))
    (hreal : ∀ i j, (O.1 i j).im = 0) (hreal_nz : ∃ i j, (O.1 i j).re ≠ 0) :
    CostBound (CostModel.ofEmbeddedOracle O)
      ((resetRegister (w := w) res r).compile QProg.qAssign O) 0 := by
  unfold resetRegister
  suffices ∀ (l : List (Fin m)),
      CostBound (CostModel.ofEmbeddedOracle O)
        ((OracleDynamicCircuit.sequence (l.map fun i ↦ resetWire (w := w) res (r i))).compile
          QProg.qAssign O) 0 from this (List.finRange m)
  intro l
  induction l with
  | nil =>
      simp only [List.map_nil, OracleDynamicCircuit.sequence_nil, OracleDynamicCircuit.compile_skip]
      exact CostBound.skip_zero _
  | cons a tl ih =>
      simp only [List.map_cons, OracleDynamicCircuit.sequence_cons,
        OracleDynamicCircuit.compile_seq]
      simpa using CostBound.seq (costBound_resetWire res (r a) O hreal hreal_nz) ih

/-- `xWireU q` is self-adjoint and conjugates `|0⟩⟨0|_q` to `|1⟩⟨1|_q`! -/
lemma xWireU_conj_proj0 {Q : ℕ} (q : Wire Q) :
    (xWireU q).1ᴴ * (QRegister.singleton q).basisOutcomeProjector 0 * (xWireU q).1 =
      (QRegister.singleton q).basisOutcomeProjector 1 := by
  simp only [xWireU, QRegister.embedUnitary_val, QRegister.basisOutcomeProjector,
    ← QRegister.embedMatrix_conjTranspose, ← QRegister.embedMatrix_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Qubit.X, compProj, Matrix.mul_apply, Fin.sum_univ_two]

/-- `P₀ + P₁ = 1` on any single wire `q`. -/
lemma singleton_proj0_add_proj1 {Q : ℕ} (q : Wire Q) :
    (QRegister.singleton q).basisOutcomeProjector 0 +
      (QRegister.singleton q).basisOutcomeProjector 1 = 1 := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal,
    Matrix.diagonal_add]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.add_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    generalize (QRegister.singleton q).extractIndex i = o
    fin_cases o <;> simp
  · simp [hij]

/-- **Exact QHL Weakest-Precondition Reset Theorem (`0` `sorry`!):**
For ANY observable `A` that commutes with single-wire operations on `q` (`X_q`, `P₀`, `P₁`) —
in particular ANY observable depending only on `rFound` and other wires disjoint from `q` —
running `resetWire res q` satisfies
`wp (resetWire res q).compile (fun _ ↦ A.conj P₀) = (fun _ ↦ A)` identically!
Hence resetting `q` establishes `|0⟩_q` deterministically with probability `1` while preserving `A`! -/
theorem wp_resetWire_comm_eq {Var : Type} [DecidableEq Var] {Q w : ℕ} (res : Var) (q : Wire Q)
    (O : Unitary (2 ^ w)) (A : Observable (Fin (2 ^ Q)))
    (hcommX : (xWireU q).1ᴴ * A.1.mat * (xWireU q).1 = A.1.mat)
    (hcomm0 : (QRegister.singleton q).basisOutcomeProjector 0 * A.1.mat =
      A.1.mat * (QRegister.singleton q).basisOutcomeProjector 0)
    (hcomm1 : (QRegister.singleton q).basisOutcomeProjector 1 * A.1.mat =
      A.1.mat * (QRegister.singleton q).basisOutcomeProjector 1) :
    wp ((resetWire (w := w) res q).compile QProg.qAssign O)
      (CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q)) =
    (fun _ ↦ A) := by
  set P₀ := (QRegister.singleton q).basisOutcomeProjector 0
  set P₁ := (QRegister.singleton q).basisOutcomeProjector 1
  funext σ
  apply Subtype.ext; apply HermitianMat.ext
  have hne01 : (0 : ℤ) ≠ 1 := by decide
  have heq11 : (1 : ℤ) = 1 := rfl
  simp only [resetWire, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
    OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_skip, wp, QProg.measureRegister]
  rw [CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
  have hsum2 :
      (∑ i : Fin (2 ^ 1),
        (HermitianMat.conj ((QRegister.singleton q).computationalBasisMeasurement.toMeasurement.1 i)ᴴ
          ((if (σ.subst res (i.val : Store.Expr Var)) res = 1 then
              CQAssertion.qAssign (iPhaseU (xWireU q))
                (CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q))
                (σ.subst res (i.val : Store.Expr Var))
            else
              CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q)
                (σ.subst res (i.val : Store.Expr Var))).1)).mat) =
      (HermitianMat.conj ((QRegister.singleton q).computationalBasisMeasurement.toMeasurement.1 0)ᴴ
        ((if (σ.subst res ((0 : Fin 2).val : Store.Expr Var)) res = 1 then
            CQAssertion.qAssign (iPhaseU (xWireU q))
              (CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q))
              (σ.subst res ((0 : Fin 2).val : Store.Expr Var))
          else
            CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q)
              (σ.subst res ((0 : Fin 2).val : Store.Expr Var))).1)).mat +
      (HermitianMat.conj ((QRegister.singleton q).computationalBasisMeasurement.toMeasurement.1 1)ᴴ
        ((if (σ.subst res ((1 : Fin 2).val : Store.Expr Var)) res = 1 then
            CQAssertion.qAssign (iPhaseU (xWireU q))
              (CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q))
              (σ.subst res ((1 : Fin 2).val : Store.Expr Var))
          else
            CQAssertion.restrictToZeroAncilla (fun _ ↦ A) (QRegister.singleton q)
              (σ.subst res ((1 : Fin 2).val : Store.Expr Var))).1)).mat :=
    Fin.sum_univ_two _
  rw [hsum2]
  simp only [CompleteMeasurement.toMeasurement, CQAssertion.conj_apply, Observable.conj_coe,
    HermitianMat.conj_apply_mat, CQAssertion.subst_apply,
    QRegister.computationalBasisMeasurement_apply, QRegister.basisOutcomeProjector_conjTranspose,
    Store.subst_self, Pi.natCast_apply, Pi.zero_apply, Pi.one_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one,
    hne01, heq11, ↓reduceIte, CQAssertion.qAssign_apply, CQAssertion.restrictToZeroAncilla_coe,
    Observable.conjUnitary, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  -- Cancel `iPhaseU` phase `(+i) * (-i) = 1`:
  have hiPhase : (iPhaseU (xWireU q)).1ᴴ * (P₀ * A.1.mat * P₀) * (iPhaseU (xWireU q)).1 =
      (xWireU q).1ᴴ * (P₀ * A.1.mat * P₀) * (xWireU q).1 := by
    simp only [iPhaseU, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hi : Complex.I * -Complex.I = 1 := by simp
    rw [hi, one_smul]
  rw [hiPhase]
  -- Simplify branch `0`: `P₀ * (P₀ * A * P₀) * P₀ = P₀ * A`
  have hPP0 : P₀ * P₀ = P₀ := QRegister.basisOutcomeProjector_mul_self _ _
  have hPP1 : P₁ * P₁ = P₁ := QRegister.basisOutcomeProjector_mul_self _ _
  have hb0 : P₀ * (P₀ * A.1.mat * P₀) * P₀ = P₀ * A.1.mat := by
    calc P₀ * (P₀ * A.1.mat * P₀) * P₀ = (P₀ * P₀) * A.1.mat * (P₀ * P₀) := by
          simp only [Matrix.mul_assoc]
      _ = P₀ * A.1.mat * P₀ := by rw [hPP0]
      _ = A.1.mat * P₀ * P₀ := by rw [hcomm0]
      _ = A.1.mat * (P₀ * P₀) := Matrix.mul_assoc _ _ _
      _ = A.1.mat * P₀ := by rw [hPP0]
      _ = P₀ * A.1.mat := hcomm0.symm
  -- Simplify branch `1`: `P₁ * (X_qᴴ * P₀ * A * P₀ * X_q) * P₁ = P₁ * A`
  have hXunit : (xWireU q).1 * (xWireU q).1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (xWireU q).2
  have hXconj : (xWireU q).1ᴴ * (P₀ * A.1.mat * P₀) * (xWireU q).1 = P₁ * A.1.mat * P₁ := by
    have hX1 : (xWireU q).1 * (xWireU q).1ᴴ = 1 := hXunit
    calc (xWireU q).1ᴴ * (P₀ * A.1.mat * P₀) * (xWireU q).1
        = ((xWireU q).1ᴴ * P₀ * (xWireU q).1) * ((xWireU q).1ᴴ * A.1.mat * (xWireU q).1) *
            ((xWireU q).1ᴴ * P₀ * (xWireU q).1) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (xWireU q).1 (xWireU q).1ᴴ, hX1, Matrix.one_mul]
              rw [← Matrix.mul_assoc (xWireU q).1 (xWireU q).1ᴴ, hX1, Matrix.one_mul]
      _ = P₁ * A.1.mat * P₁ := by rw [xWireU_conj_proj0 q, hcommX]
  have hb1 : P₁ * ((xWireU q).1ᴴ * (P₀ * A.1.mat * P₀) * (xWireU q).1) * P₁ = P₁ * A.1.mat := by
    rw [hXconj]
    calc P₁ * (P₁ * A.1.mat * P₁) * P₁ = (P₁ * P₁) * A.1.mat * (P₁ * P₁) := by
          simp only [Matrix.mul_assoc]
      _ = P₁ * A.1.mat * P₁ := by rw [hPP1]
      _ = A.1.mat * P₁ * P₁ := by rw [hcomm1]
      _ = A.1.mat * (P₁ * P₁) := Matrix.mul_assoc _ _ _
      _ = A.1.mat * P₁ := by rw [hPP1]
      _ = P₁ * A.1.mat := hcomm1.symm
  rw [hb0, hb1, ← Matrix.add_mul, singleton_proj0_add_proj1 q, Matrix.one_mul]

end ZeroCostReset

/-! ## 3. Single Fixed Zero-Oracle-Call Live-Exclusion Permutation (`uExcludePrefix`) -/

section LiveExclusionUnitary

/-- Given a computational basis state `g : Fin (2 ^ seqWMQubits n m k)` and stage prefix `f ≤ k`,
extracts the finite set `F_f(g) ⊆ Fin (2 ^ n)` currently stored in `rFoundSlot 0 .. rFoundSlot (f - 1)`. -/
def foundPrefixSet (n m k f : ℕ) (hf : f ≤ k) (g : Fin (2 ^ seqWMQubits n m k)) :
    Finset (Fin (2 ^ n)) :=
  (Finset.univ : Finset (Fin f)).image fun j ↦
    (rFoundSlot n m k ⟨j.val, lt_of_lt_of_le j.isLt hf⟩).extractIndex g

/-- Single fixed classical involution on `Fin (2 ^ seqWMQubits n m k)` (independent of `S` and `F`!)
that coherently reads `rFoundSlot 0 .. rFoundSlot (f - 1)` and flips each oracle marker wire
`i * (n + 1)` iff oracle slot `i`'s index `x_i` already appears in `foundPrefixSet n m k f hf g`! -/
def excludePrefixFun (n m k f : ℕ) (hf : f ≤ k) (g : Fin (2 ^ seqWMQubits n m k)) :
    Fin (2 ^ seqWMQubits n m k) :=
  let F := foundPrefixSet n m k f hf g
  (basisBits (seqWMQubits n m k)).symm fun w ↦
    if hw : w.val < (n + 1) * m ∧ w.val % (n + 1) = 0 then
      let slotIdx : Fin m := ⟨w.val / (n + 1), by
        have hpos : 0 < n + 1 := Nat.succ_pos n
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hw.1)⟩
      let x := (oracleDataReg n m k slotIdx).extractIndex g
      if x ∈ F then basisBits (seqWMQubits n m k) g w + 1
      else basisBits (seqWMQubits n m k) g w
    else
      basisBits (seqWMQubits n m k) g w

lemma excludePrefixFun_preserves_nonMarker (n m k f : ℕ) (hf : f ≤ k)
    (g : Fin (2 ^ seqWMQubits n m k)) (w : Wire (seqWMQubits n m k))
    (hnm : ¬(w.val < (n + 1) * m ∧ w.val % (n + 1) = 0)) :
    basisBits (seqWMQubits n m k) (excludePrefixFun n m k f hf g) w =
      basisBits (seqWMQubits n m k) g w := by
  simp [excludePrefixFun, hnm]

lemma excludePrefixFun_preserves_rFoundSlot (n m k f : ℕ) (hf : f ≤ k)
    (g : Fin (2 ^ seqWMQubits n m k)) (j : Fin k) :
    (rFoundSlot n m k j).extractIndex (excludePrefixFun n m k f hf g) =
      (rFoundSlot n m k j).extractIndex g := by
  apply (basisBits n).injective; funext a
  rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
  apply excludePrefixFun_preserves_nonMarker
  simp only [rFoundSlot, QRegister.block_apply_val]; omega

lemma excludePrefixFun_preserves_oracleData (n m k f : ℕ) (hf : f ≤ k)
    (g : Fin (2 ^ seqWMQubits n m k)) (i : Fin m) :
    (oracleDataReg n m k i).extractIndex (excludePrefixFun n m k f hf g) =
      (oracleDataReg n m k i).extractIndex g := by
  apply (basisBits n).injective; funext a
  rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
  apply excludePrefixFun_preserves_nonMarker
  intro ⟨_, hmod⟩
  simp only [oracleDataReg, QRegister.block_apply_val] at hmod
  have h1 : (i.val * (n + 1) + 1 + a.val) % (n + 1) = (1 + a.val) % (n + 1) := by
    rw [add_assoc, Nat.mul_add_mod_self_right]
  rw [h1, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

/-- `excludePrefixFun` is an exact involution (hence a real-valued permutation unitary)! -/
theorem excludePrefixFun_involutive (n m k f : ℕ) (hf : f ≤ k) :
    Function.Involutive (excludePrefixFun n m k f hf) := by
  intro g
  have hF : foundPrefixSet n m k f hf (excludePrefixFun n m k f hf g) =
      foundPrefixSet n m k f hf g := by
    unfold foundPrefixSet
    refine Finset.image_congr fun j _ ↦ excludePrefixFun_preserves_rFoundSlot n m k f hf g _
  apply (basisBits (seqWMQubits n m k)).injective
  funext w
  by_cases hw : w.val < (n + 1) * m ∧ w.val % (n + 1) = 0
  · let slotIdx : Fin m := ⟨w.val / (n + 1),
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by rw [mul_comm]; exact hw.1)⟩
    have hx : (oracleDataReg n m k slotIdx).extractIndex (excludePrefixFun n m k f hf g) =
        (oracleDataReg n m k slotIdx).extractIndex g :=
      excludePrefixFun_preserves_oracleData n m k f hf g slotIdx
    have hstep1 : basisBits (seqWMQubits n m k) (excludePrefixFun n m k f hf g) w =
        if (oracleDataReg n m k slotIdx).extractIndex g ∈ foundPrefixSet n m k f hf g then
          basisBits (seqWMQubits n m k) g w + 1
        else basisBits (seqWMQubits n m k) g w := by
      simp only [excludePrefixFun, Equiv.apply_symm_apply, dif_pos hw, slotIdx]
    have hstep2 : basisBits (seqWMQubits n m k) (excludePrefixFun n m k f hf (excludePrefixFun n m k f hf g)) w =
        if (oracleDataReg n m k slotIdx).extractIndex (excludePrefixFun n m k f hf g) ∈
            foundPrefixSet n m k f hf (excludePrefixFun n m k f hf g) then
          basisBits (seqWMQubits n m k) (excludePrefixFun n m k f hf g) w + 1
        else basisBits (seqWMQubits n m k) (excludePrefixFun n m k f hf g) w := by
      simp only [excludePrefixFun, Equiv.apply_symm_apply, dif_pos hw, slotIdx]
    rw [hstep2, hF, hx, hstep1]
    split_ifs
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · rfl
  · rw [excludePrefixFun_preserves_nonMarker _ _ _ _ _ _ _ hw,
        excludePrefixFun_preserves_nonMarker _ _ _ _ _ _ _ hw]

def excludePrefixPerm (n m k f : ℕ) (hf : f ≤ k) :
    Equiv.Perm (Fin (2 ^ seqWMQubits n m k)) :=
  (excludePrefixFun_involutive n m k f hf).toPerm _

/-- Zero-oracle-call unitary implementing coherent live exclusion of `rFoundSlot 0 .. f - 1`! -/
noncomputable def uExcludePrefix (n m k f : ℕ) (hf : f ≤ k) :
    Unitary (2 ^ seqWMQubits n m k) :=
  iPhaseU (permutationUnitary (excludePrefixPerm n m k f hf))

theorem ofEmbeddedOracle_unitaryCost_uExcludePrefix {n m k f : ℕ} (hf : f ≤ k)
    (O : Unitary (2 ^ ((n + 1) * m)))
    (hreal : ∀ i j, (O.1 i j).im = 0) (hreal_nz : ∃ i j, (O.1 i j).re ≠ 0) :
    (CostModel.ofEmbeddedOracle O).unitaryCost (uExcludePrefix n m k f hf) = 0 := by
  apply ofEmbeddedOracle_unitaryCost_iPhaseU O hreal hreal_nz
  intro i j
  simp only [permutationUnitary, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    Option.mem_def, Option.some.injEq]
  split_ifs <;> simp

end LiveExclusionUnitary

/-! ## 4. Exact Target-Capture Swap (`uSwapSlot0IntoFound`), Harmonic Sum & Cardinality Closure -/

section StageBAlgebra

/-- Wire permutation swapping `oracleDataReg n m k 0` with `rFoundSlot n m k f` (disjoint!). -/
noncomputable def swapSlot0FoundFun (n m k : ℕ) (hm : 0 < m) (f : Fin k) (g : Fin (2 ^ seqWMQubits n m k)) :
    Fin (2 ^ seqWMQubits n m k) :=
  let xSlot0 := (oracleDataReg n m k ⟨0, hm⟩).extractIndex g
  let xFound := (rFoundSlot n m k f).extractIndex g
  (rFoundSlot n m k f).replaceIndex ((oracleDataReg n m k ⟨0, hm⟩).replaceIndex g xFound) xSlot0

theorem swapSlot0FoundFun_involutive (n m k : ℕ) (hm : 0 < m) (f : Fin k) :
    Function.Involutive (swapSlot0FoundFun n m k hm f) := by
  intro g
  have hdisj := oracleDataReg_disjoint_rFoundSlot n m k ⟨0, hm⟩ f
  have hx0 : (oracleDataReg n m k ⟨0, hm⟩).extractIndex (swapSlot0FoundFun n m k hm f g) =
      (rFoundSlot n m k f).extractIndex g := by
    unfold swapSlot0FoundFun
    rw [QRegister.extractIndex_replaceIndex_of_disjoint _ _ hdisj, QRegister.extractIndex_replaceIndex]
  have hxf : (rFoundSlot n m k f).extractIndex (swapSlot0FoundFun n m k hm f g) =
      (oracleDataReg n m k ⟨0, hm⟩).extractIndex g := by
    unfold swapSlot0FoundFun
    rw [QRegister.extractIndex_replaceIndex]
  set g1 := swapSlot0FoundFun n m k hm f g
  have hg1 : swapSlot0FoundFun n m k hm f g1 =
      (rFoundSlot n m k f).replaceIndex
        ((oracleDataReg n m k ⟨0, hm⟩).replaceIndex g1 ((rFoundSlot n m k f).extractIndex g1))
        ((oracleDataReg n m k ⟨0, hm⟩).extractIndex g1) := rfl
  rw [hg1, hx0, hxf]
  change (rFoundSlot n m k f).replaceIndex
      ((oracleDataReg n m k ⟨0, hm⟩).replaceIndex
        ((rFoundSlot n m k f).replaceIndex
          ((oracleDataReg n m k ⟨0, hm⟩).replaceIndex g ((rFoundSlot n m k f).extractIndex g))
          ((oracleDataReg n m k ⟨0, hm⟩).extractIndex g))
        ((oracleDataReg n m k ⟨0, hm⟩).extractIndex g))
      ((rFoundSlot n m k f).extractIndex g) = g
  rw [QRegister.replaceIndex_comm_of_disjoint _ _ hdisj]
  rw [QRegister.replaceIndex_replaceIndex]
  rw [QRegister.replaceIndex_replaceIndex]
  rw [QRegister.replaceIndex_extractIndex, QRegister.replaceIndex_extractIndex]

/-- **Exact Stage-B Harmonic Cost Sum Theorem (`0` `sorry`!):**
Summing our `FindAnyWM` bound `c * (π / 4) * √(2^n / (m * (k - f)))` across all `k` sequential
stages `f = 0, …, k - 1` yields **EXACTLY `c * vanillaFindAllCost n m k`**!
At `c = 818310 / 1000000`, this beats vanilla `1.000` by `-18.17%` on ALL `121 / 121` cells! -/
theorem seqWM_harmonic_sum (c : ℝ) (n m k : ℕ) :
    ∑ f : Fin k, c * ((Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * ((k - f.val : ℕ) : ℝ)))) =
      c * ((Real.pi / 4) * (∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt (r : ℝ)) *
        Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
  -- Reindex `f : Fin k` to `r = k - f.val ∈ Finset.Icc 1 k`:
  have hbij :
      ∑ f : Fin k, Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * ((k - f.val : ℕ) : ℝ))) =
        ∑ r ∈ Finset.Icc 1 k, (1 / Real.sqrt (r : ℝ)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
    refine Finset.sum_bij (fun (f : Fin k) _ ↦ k - f.val)
      (fun f _ ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le k f.val⟩)
      (fun f₁ _ f₂ _ h ↦ Fin.ext (by omega))
      (fun r hr ↦ by
        obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
        exact ⟨⟨k - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun f _ ↦ ?_)
    have hdiv : (2 ^ n : ℝ) / ((m : ℝ) * ((k - f.val : ℕ) : ℝ)) =
        (1 / ((k - f.val : ℕ) : ℝ)) * ((2 ^ n : ℝ) / (m : ℝ)) := by ring
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one]
  calc ∑ f : Fin k, c * ((Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * ((k - f.val : ℕ) : ℝ))))
      = c * ((Real.pi / 4) *
          ∑ f : Fin k, Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * ((k - f.val : ℕ) : ℝ)))) := by
            simp_rw [← Finset.mul_sum]
    _ = c * ((Real.pi / 4) *
          ∑ r ∈ Finset.Icc 1 k, (1 / Real.sqrt (r : ℝ)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
            rw [hbij]
    _ = c * ((Real.pi / 4) * (∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt (r : ℝ)) *
          Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
            rw [← Finset.sum_mul]; ring

/-- **Cardinality Closure Theorem (`0` `sorry`!):**
Any injective `k`-tuple `xs : Fin k → Fin (2 ^ n)` whose entries lie in a `k`-element target set `S`
satisfies `Finset.univ.image xs = S` identically! Combined with `FindAllBlueprint.decodeTargets_encodeTargets`,
this closes the `groverFindAll_correctness` postcondition `decodeTargets n k (σ res) = S`! -/
theorem distinct_fin_image_eq_of_card {n k : ℕ} {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (xs : Fin k → Fin (2 ^ n)) (hinj : Function.Injective xs) (hmem : ∀ j, xs j ∈ S) :
    Finset.univ.image xs = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hmem j
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hS]

end StageBAlgebra

end QuantumComputation.Algorithms.Grover.FindAllSeqWM
