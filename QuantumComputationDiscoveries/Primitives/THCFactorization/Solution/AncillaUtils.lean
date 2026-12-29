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

public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.Circuits.ResourceCounting
public import QuantumComputation.Circuits.Toffoli
public import QuantumComputation.QuantumHoareLogic.CleanAncilla
public import QuantumComputation.Registers.Embed

/-!
# Clean-Ancilla Compositional Algebra & `0`-`TOFF` Primitives

Provides:
- `CleanSim`: store-independent clean-ancilla weakest-precondition simulation with
  O(1)-effort sequential composition (`CleanSim.seq`, `CleanSim.dseq`), pure-circuit
  lifting (`CleanSim.ofCircuit`), `jonesToffoli` lifting (`CleanSim.ofJonesToffoli`),
  `andCompute`/`andUncompute` bracketing (`CleanSim.andBracket`), and bridge to
  `RealizesCleanSubroutine`.
- `dseq`: sequential list composition for `DynamicCircuit` with exact gate counts.
- `jonesCSWAP`: 4-`T`, 0-`TOFF` Fredkin gate built from `jonesToffoli`.
- `measureBatch`: single-`Var` recursive X-basis measurement combinator whose `T` count
  is the `max` over classical outcomes (zero AST blowup in symbolic bounds).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg HermitianMat DynamicCircuit
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open CQAssertion (restrictToZeroAncilla restrictToZeroAncilla_coe)

/-! ## Section 1: `dseq` and `measureBatch` Combinators & Gate Counting -/

/-- Sequential composition of a list of dynamic circuits. -/
def dseq {Var : Type} {n : ℕ} : List (DynamicCircuit Var n) → DynamicCircuit Var n
  | [] => .identity
  | p :: ps => .seq p (dseq ps)

@[simp]
theorem dseq_nil {Var : Type} {n : ℕ} :
    (dseq ([] : List (DynamicCircuit Var n))) = .identity := rfl

@[simp]
theorem dseq_cons {Var : Type} {n : ℕ} (p : DynamicCircuit Var n)
    (ps : List (DynamicCircuit Var n)) :
    dseq (p :: ps) = .seq p (dseq ps) := rfl

@[simp]
theorem count_dseq {Var : Type} {n a : ℕ} (g : PrimitiveGate a)
    (ps : List (DynamicCircuit Var n)) :
    (dseq ps).count g = (ps.map (fun p ↦ p.count g)).sum := by
  induction ps with
  | nil => simp [dseq]
  | cons p ps ih => simp [dseq, ih]

theorem count_dseq_append {Var : Type} {n a : ℕ} (g : PrimitiveGate a)
    (ps qs : List (DynamicCircuit Var n)) :
    (dseq (ps ++ qs)).count g = (dseq ps).count g + (dseq qs).count g := by
  simp [count_dseq]

@[simp]
theorem count_dseq_zero_of_forall {Var : Type} {n a : ℕ} (g : PrimitiveGate a)
    (ps : List (DynamicCircuit Var n)) (h : ∀ p ∈ ps, p.count g = 0) :
    (dseq ps).count g = 0 := by
  rw [count_dseq, List.sum_eq_zero_iff]
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  exact h p hp

/-- Single-`Var` recursive X-basis measurement of a list of wires, resetting each measured wire
to `|0⟩` and passing the collected bit outcomes to a continuation `cont`. -/
def measureBatch {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) :
    List (Wire n) → List Bool → (List Bool → DynamicCircuit Var n) → DynamicCircuit Var n
  | [], acc, cont => cont acc.reverse
  | q :: qs, acc, cont =>
    .seq (.circuit (Circuit.H q))
      (.seq (.measure v (QRegister.singleton q))
        (.qIf (fun σ ↦ σ v = 1)
          (.seq (.circuit (Circuit.X q)) (measureBatch v qs (true :: acc) cont))
          (measureBatch v qs (false :: acc) cont)))

/-- Any `T` or `TOFF` gate count bound holding uniformly over all classical outcomes `m` lifts
through `measureBatch` without any multiplicative overhead (`H`, `measure`, `X` cost `0` `T`). -/
theorem count_measureBatch_le {Var : Type} [DecidableEq Var] {n a : ℕ} (v : Var)
    (g : PrimitiveGate a)
    (hgH : ∀ q : Wire n, (Circuit.H q).count g = 0)
    (hgX : ∀ q : Wire n, (Circuit.X q).count g = 0)
    (wires : List (Wire n)) (acc : List Bool)
    (cont : List Bool → DynamicCircuit Var n) (B : ℕ)
    (hB : ∀ m, (cont m).count g ≤ B) :
    (measureBatch v wires acc cont).count g ≤ B := by
  induction wires generalizing acc with
  | nil => exact hB acc.reverse
  | cons q qs ih =>
    simp only [measureBatch, DynamicCircuit.count, hgH q, hgX q, zero_add]
    exact max_le (ih (true :: acc)) (ih (false :: acc))

theorem count_measureBatch_T_le {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (wires : List (Wire n)) (acc : List Bool)
    (cont : List Bool → DynamicCircuit Var n) (B : ℕ)
    (hB : ∀ m, (cont m).count PrimitiveGate.T ≤ B) :
    (measureBatch v wires acc cont).count PrimitiveGate.T ≤ B :=
  count_measureBatch_le v PrimitiveGate.T (fun _ ↦ by simp) (fun _ ↦ by simp) wires acc cont B hB

theorem count_measureBatch_TOFF_eq_zero {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (wires : List (Wire n)) (acc : List Bool)
    (cont : List Bool → DynamicCircuit Var n)
    (h0 : ∀ m, (cont m).count PrimitiveGate.TOFF = 0) :
    (measureBatch v wires acc cont).count PrimitiveGate.TOFF = 0 :=
  Nat.le_zero.mp <|
    count_measureBatch_le v PrimitiveGate.TOFF (fun _ ↦ by simp) (fun _ ↦ by simp)
      wires acc cont 0 (fun m ↦ Nat.le_of_eq (h0 m))

/-! ## Section 2: Zero-Projector Subregister Algebra -/

theorem extractIndex_eq_zero_iff {n k : ℕ} (r : QRegister k n) (g : Fin (2 ^ n)) :
    r.extractIndex g = 0 ↔ ∀ i : Fin k, basisBits n g (r i) = 0 := by
  constructor
  · intro h i
    have hi := congrFun (congrArg (basisBits k) h) i
    simpa [QRegister.basisBits_extractIndex, basisBits_zero] using hi
  · intro h
    apply (basisBits k).injective
    funext i
    simp [QRegister.basisBits_extractIndex, basisBits_zero, h i]

theorem basisOutcomeProjector_zero_mul_singleton {n m : ℕ} (r : QRegister m n) (idx : Fin m) :
    r.basisOutcomeProjector 0 * (QRegister.singleton (r idx)).basisOutcomeProjector 0 =
      r.basisOutcomeProjector 0 := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext g
  by_cases h : r.extractIndex g = 0
  · have hq : (QRegister.singleton (r idx)).extractIndex g = 0 := by
      rw [extractIndex_eq_zero_iff]
      intro j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact (extractIndex_eq_zero_iff r g).mp h idx
    simp [h, hq]
  · simp [h]

theorem singleton_mul_basisOutcomeProjector_zero {n m : ℕ} (r : QRegister m n) (idx : Fin m) :
    (QRegister.singleton (r idx)).basisOutcomeProjector 0 * r.basisOutcomeProjector 0 =
      r.basisOutcomeProjector 0 := by
  have h := congrArg Matrix.conjTranspose (basisOutcomeProjector_zero_mul_singleton r idx)
  simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using h

theorem restrictToZeroAncilla_absorb_singleton {Var : Type} {n m : ℕ}
    (Θ : CQAssertion (Store Var) (2 ^ n)) (r : QRegister m n) (idx : Fin m) :
    (Θ.restrictToZeroAncilla r).restrictToZeroAncilla (QRegister.singleton (r idx)) =
      Θ.restrictToZeroAncilla r := by
  funext σ
  apply Subtype.ext
  simp only [restrictToZeroAncilla_coe, HermitianMat.conj_conj,
    singleton_mul_basisOutcomeProjector_zero]

theorem basisOutcomeProjector_zero_concat {n m₁ m₂ : ℕ}
    (r₁ : QRegister m₁ n) (r₂ : QRegister m₂ n) (h : r₁.DisjointWires r₂) :
    (r₁.concat r₂ h).basisOutcomeProjector 0 =
      r₁.basisOutcomeProjector 0 * r₂.basisOutcomeProjector 0 := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal,
    QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext g
  by_cases h1 : r₁.extractIndex g = 0 <;> by_cases h2 : r₂.extractIndex g = 0
  · have hc : (r₁.concat r₂ h).extractIndex g = 0 := by
      rw [extractIndex_eq_zero_iff]
      intro i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simpa [QRegister.concat_apply_left] using (extractIndex_eq_zero_iff r₁ g).mp h1 i₁
      · simpa [QRegister.concat_apply_right] using (extractIndex_eq_zero_iff r₂ g).mp h2 i₂
    simp [h1, h2, hc]
  · have hnc : (r₁.concat r₂ h).extractIndex g ≠ 0 := by
      intro hc
      apply h2
      rw [extractIndex_eq_zero_iff]
      intro i₂
      simpa [QRegister.concat_apply_right] using
        (extractIndex_eq_zero_iff (r₁.concat r₂ h) g).mp hc (Fin.natAdd m₁ i₂)
    simp [h1, h2, hnc]
  · have hnc : (r₁.concat r₂ h).extractIndex g ≠ 0 := by
      intro hc
      apply h1
      rw [extractIndex_eq_zero_iff]
      intro i₁
      simpa [QRegister.concat_apply_left] using
        (extractIndex_eq_zero_iff (r₁.concat r₂ h) g).mp hc (Fin.castAdd m₂ i₁)
    simp [h1, h2, hnc]
  · have hnc : (r₁.concat r₂ h).extractIndex g ≠ 0 := by
      intro hc
      apply h1
      rw [extractIndex_eq_zero_iff]
      intro i₁
      simpa [QRegister.concat_apply_left] using
        (extractIndex_eq_zero_iff (r₁.concat r₂ h) g).mp hc (Fin.castAdd m₂ i₁)
    simp [h1, h2, hnc]

theorem restrictToZeroAncilla_concat {Var : Type} {n m₁ m₂ : ℕ}
    (Θ : CQAssertion (Store Var) (2 ^ n))
    (r₁ : QRegister m₁ n) (r₂ : QRegister m₂ n) (h : r₁.DisjointWires r₂) :
    Θ.restrictToZeroAncilla (r₁.concat r₂ h) =
      (Θ.restrictToZeroAncilla r₁).restrictToZeroAncilla r₂ := by
  funext σ
  apply Subtype.ext
  have hcomm :
      r₂.basisOutcomeProjector 0 * r₁.basisOutcomeProjector 0 =
        r₁.basisOutcomeProjector 0 * r₂.basisOutcomeProjector 0 := by
    simpa [QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint r₂ r₁ h.symm (compProj 0) (compProj 0)
  simp only [restrictToZeroAncilla_coe, HermitianMat.conj_conj,
    basisOutcomeProjector_zero_concat r₁ r₂ h, hcomm]

/-! ## Section 3: `CleanSim` Compositional Weakest-Precondition Algebra -/

/-- Store-independent predicate on classical-quantum assertions. -/
def StoreIndep {Var : Type} {d : ℕ} (Θ : CQAssertion (Store Var) d) : Prop :=
  ∀ σ₁ σ₂, Θ σ₁ = Θ σ₂

theorem storeIndep_const {Var : Type} {d : ℕ} (M : Observable (Fin d)) :
    StoreIndep (fun _ : Store Var ↦ M) := fun _ _ ↦ rfl

theorem StoreIndep.restrictToZeroAncilla {Var : Type} {n m : ℕ}
    {Θ : CQAssertion (Store Var) (2 ^ n)} (hΘ : StoreIndep Θ) (rAnc : QRegister m n) :
    StoreIndep (Θ.restrictToZeroAncilla rAnc) := by
  intro σ₁ σ₂
  apply Subtype.ext
  simp [restrictToZeroAncilla_coe, hΘ σ₁ σ₂]

theorem StoreIndep.qAssign {Var : Type} {d : ℕ}
    {Θ : CQAssertion (Store Var) d} (hΘ : StoreIndep Θ) (U : Unitary d) :
    StoreIndep (Θ.qAssign U) := by
  intro σ₁ σ₂
  apply Subtype.ext
  simp [CQAssertion.qAssign_apply, hΘ σ₁ σ₂]

/-- `P` cleanly simulates unitary `U` on `rTarget` using scratch `rScratch` (which starts and
ends in `|0^m⟩`), for every store-independent postcondition. -/
def CleanSim {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n)
    (U : Unitary (2 ^ k)) (P : DynamicCircuit Var n) : Prop :=
  ∀ (Θ : CQAssertion (Store Var) (2 ^ n)), StoreIndep Θ →
    ((Θ.restrictToZeroAncilla rScratch).qAssign (rTarget.embedUnitary U)).restrictToZeroAncilla
      rScratch ≤
    wp P.compile (Θ.restrictToZeroAncilla rScratch)

/-- Bridge from `CleanSim` to the specification predicate `RealizesCleanSubroutine`. -/
theorem CleanSim.toRealizesCleanSubroutine {Var : Type} [DecidableEq Var] {n k m : ℕ}
    {rTarget : QRegister k n} {rScratch : QRegister m n}
    (hdisj : rTarget.DisjointWires rScratch)
    {U : Unitary (2 ^ k)} {P : DynamicCircuit Var n}
    (h : CleanSim rTarget rScratch U P) :
    RealizesCleanSubroutine rTarget rScratch hdisj U P.compile := by
  intro M
  exact Triple.of_le_wp (h (fun _ ↦ M) (storeIndep_const M))

/-- Any disjoint-wire embedded unitary commutes with the scratch `|0⟩` projector, so
`restrictToZeroAncilla` absorbs after `qAssign`. -/
theorem restrictToZeroAncilla_qAssign_embedUnitary {Var : Type} {n k m : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch)
    (U : Unitary (2 ^ k)) (Θ : CQAssertion (Store Var) (2 ^ n)) :
    ((Θ.restrictToZeroAncilla rScratch).qAssign (rTarget.embedUnitary U)).restrictToZeroAncilla
      rScratch =
    (Θ.restrictToZeroAncilla rScratch).qAssign (rTarget.embedUnitary U) := by
  have hcomm :
      (rTarget.embedUnitary U).1 * rScratch.basisOutcomeProjector 0 =
        rScratch.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1 := by
    simpa [QRegister.embedUnitary, QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint rTarget rScratch hdisj U.1 (compProj 0)
  have hcomm_adj :
      rScratch.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1ᴴ =
        (rTarget.embedUnitary U).1ᴴ * rScratch.basisOutcomeProjector 0 := by
    have := congrArg Matrix.conjTranspose hcomm
    simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using this
  have hPU :
      rScratch.basisOutcomeProjector 0 * (rTarget.embedUnitary U).1ᴴ *
          rScratch.basisOutcomeProjector 0 =
        (rTarget.embedUnitary U).1ᴴ * rScratch.basisOutcomeProjector 0 := by
    rw [hcomm_adj, Matrix.mul_assoc, QRegister.basisOutcomeProjector_mul_self]
  funext σ
  apply Subtype.ext
  simp only [restrictToZeroAncilla_coe, CQAssertion.qAssign_apply, Observable.conj_coe,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj, ← Matrix.mul_assoc,
    hPU]

/-- Identity circuit cleanly simulates `1`. -/
theorem CleanSim.identity {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch) :
    CleanSim rTarget rScratch (1 : Unitary (2 ^ k)) (.identity : DynamicCircuit Var n) := by
  intro Θ _
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj]
  simp [DynamicCircuit.identity, DynamicCircuit.compile_circuit, Circuit.compile_identity]

/-- Sequential composition of `CleanSim` subroutines. Note `U₂ * U₁` because `P₁` runs first. -/
theorem CleanSim.seq {Var : Type} [DecidableEq Var] {n k m : ℕ}
    {rTarget : QRegister k n} {rScratch : QRegister m n}
    (hdisj : rTarget.DisjointWires rScratch)
    {U₁ U₂ : Unitary (2 ^ k)} {P₁ P₂ : DynamicCircuit Var n}
    (h₁ : CleanSim rTarget rScratch U₁ P₁)
    (h₂ : CleanSim rTarget rScratch U₂ P₂) :
    CleanSim rTarget rScratch (U₂ * U₁) (.seq P₁ P₂) := by
  intro Θ hΘ
  let Θ' : CQAssertion (Store Var) (2 ^ n) :=
    (Θ.restrictToZeroAncilla rScratch).qAssign (rTarget.embedUnitary U₂)
  have hΘ' : StoreIndep Θ' := (hΘ.restrictToZeroAncilla rScratch).qAssign _
  have step₂ :
      Θ'.restrictToZeroAncilla rScratch ≤
      wp P₂.compile (Θ.restrictToZeroAncilla rScratch) :=
    h₂ Θ hΘ
  have step₁ :
      ((Θ'.restrictToZeroAncilla rScratch).qAssign
        (rTarget.embedUnitary U₁)).restrictToZeroAncilla rScratch ≤
      wp P₁.compile (Θ'.restrictToZeroAncilla rScratch) :=
    h₁ Θ' hΘ'
  have hmono :
      wp P₁.compile (Θ'.restrictToZeroAncilla rScratch) ≤
      wp P₁.compile (wp P₂.compile (Θ.restrictToZeroAncilla rScratch)) :=
    wp_mono P₁.compile step₂
  have hmerge :
      ((Θ'.restrictToZeroAncilla rScratch).qAssign
        (rTarget.embedUnitary U₁)).restrictToZeroAncilla rScratch =
      ((Θ.restrictToZeroAncilla rScratch).qAssign
        (rTarget.embedUnitary (U₂ * U₁))).restrictToZeroAncilla rScratch := by
    dsimp only [Θ']
    rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj U₂ Θ]
    rw [CQAssertion.qAssign_qAssign]
    simp [QRegister.embedUnitary_mul]
  rw [← hmerge]
  simpa [DynamicCircuit.compile_seq, wp] using le_trans step₁ hmono

/-- Pure unitary circuit on `rTarget` cleanly simulates its unitary with any disjoint scratch. -/
theorem CleanSim.ofCircuit {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch)
    (c : Circuit k) :
    CleanSim rTarget rScratch c.eval (.circuit (c.onRegister rTarget) : DynamicCircuit Var n) := by
  intro Θ _
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj]
  have hwp :
      wp ((.circuit (c.onRegister rTarget) : DynamicCircuit Var n).compile)
        (Θ.restrictToZeroAncilla rScratch) =
      (Θ.restrictToZeroAncilla rScratch).qAssign (c.onRegister rTarget).eval := by
    rw [DynamicCircuit.compile_circuit, wp_circuit_compile]
  rw [hwp, Circuit.eval_onRegister]

/-- Lifting Cody Jones' `4`-`T`, `0`-`TOFF` Toffoli on 3 logical wires of `rTarget` using any
single scratch wire `rScratch idx` into `CleanSim`. -/
theorem CleanSim.ofJonesToffoli {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (v : Var) (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch)
    (i₁ i₂ it : Wire k) (idx : Fin m)
    (h₁₂ : i₁ ≠ i₂) (h₁t : i₁ ≠ it) (h₂t : i₂ ≠ it) :
    CleanSim rTarget rScratch
      (Circuit.TOFF i₁ i₂ it h₁₂ h₁t h₂t).eval
      (DynamicCircuit.jonesToffoli v (rTarget i₁) (rTarget i₂) (rTarget it) (rScratch idx)
        (rTarget.wires.injective.ne h₁₂)
        (hdisj.ne i₁ idx) (hdisj.ne i₂ idx) (hdisj.ne it idx)) := by
  intro Θ hΘ
  let c₁ := rTarget i₁
  let c₂ := rTarget i₂
  let t := rTarget it
  let anc := rScratch idx
  have hc₁₂ : c₁ ≠ c₂ := rTarget.wires.injective.ne h₁₂
  have hc₁t : c₁ ≠ t := rTarget.wires.injective.ne h₁t
  have hc₂t : c₂ ≠ t := rTarget.wires.injective.ne h₂t
  have hc₁a : c₁ ≠ anc := hdisj.ne i₁ idx
  have hc₂a : c₂ ≠ anc := hdisj.ne i₂ idx
  have hta : t ≠ anc := hdisj.ne it idx
  have hupd : ∀ σ val,
      (Θ.restrictToZeroAncilla rScratch) (Function.update σ v val) =
        (Θ.restrictToZeroAncilla rScratch) σ :=
    fun σ val ↦ (hΘ.restrictToZeroAncilla rScratch) _ _
  have hbase := DynamicCircuit.restrictToZeroAncilla_le_wp_jonesToffoli_of_update_eq
    v c₁ c₂ t anc hc₁₂ hc₁t hc₂t hc₁a hc₂a hta (Θ.restrictToZeroAncilla rScratch) hupd
  have heval :
      (Circuit.TOFF c₁ c₂ t hc₁₂ hc₁t hc₂t).eval =
        rTarget.embedUnitary (Circuit.TOFF i₁ i₂ it h₁₂ h₁t h₂t).eval := by
    have hon : (Circuit.TOFF i₁ i₂ it h₁₂ h₁t h₂t).onRegister rTarget =
        Circuit.TOFF c₁ c₂ t hc₁₂ hc₁t hc₂t := by
      simp only [Circuit.TOFF, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
        heq_eq_eq, true_and]
      ext j
      fin_cases j <;> rfl
    rw [← hon, Circuit.eval_onRegister]
  rw [heval] at hbase
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj]
  have habs :
      ((Θ.restrictToZeroAncilla rScratch).qAssign
        (rTarget.embedUnitary (Circuit.TOFF i₁ i₂ it h₁₂ h₁t h₂t).eval)).restrictToZeroAncilla
          (QRegister.singleton anc) =
      (Θ.restrictToZeroAncilla rScratch).qAssign
        (rTarget.embedUnitary (Circuit.TOFF i₁ i₂ it h₁₂ h₁t h₂t).eval) := by
    rw [← restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj,
      restrictToZeroAncilla_absorb_singleton _ rScratch idx,
      restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj]
  rw [← habs]
  exact hbase

/-! ## Section 4: 4-`T`, 0-`TOFF` Fredkin (`jonesCSWAP`) -/

/-- Fredkin (`CSWAP`) gate built from two `CNOT`s and one Cody Jones `4`-`T` `jonesToffoli`.
Uses `4` `T` gates, `0` `TOFF` gates, and returns `ancilla` to `|0⟩`. -/
def jonesCSWAP {Var : Type} {n : ℕ} (v : Var) (ctrl a b ancilla : Wire n)
    (hca : ctrl ≠ a) (_hcb : ctrl ≠ b) (hab : a ≠ b)
    (hca' : ctrl ≠ ancilla) (haa' : a ≠ ancilla) (hba' : b ≠ ancilla) :
    DynamicCircuit Var n :=
  .seq (.circuit (Circuit.CNOT b a hab.symm))
    (.seq (DynamicCircuit.jonesToffoli v ctrl a b ancilla hca hca' haa' hba')
      (.circuit (Circuit.CNOT b a hab.symm)))

/-- Reference unitary for 3-wire Fredkin (`CSWAP`) on `(ctrl, a, b)`. -/
def cswapCircuit {k : ℕ} (ctrl a b : Wire k)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) : Circuit k :=
  Circuit.CNOT b a hab.symm ;;ᶜ
  Circuit.TOFF ctrl a b hca hcb hab ;;ᶜ
  Circuit.CNOT b a hab.symm

@[simp]
theorem count_T_jonesCSWAP {Var : Type} {n : ℕ} (v : Var) (ctrl a b ancilla : Wire n)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (hca' : ctrl ≠ ancilla) (haa' : a ≠ ancilla) (hba' : b ≠ ancilla) :
    (jonesCSWAP v ctrl a b ancilla hca hcb hab hca' haa' hba').count PrimitiveGate.T = 4 := by
  simp [jonesCSWAP, DynamicCircuit.jonesToffoli, DynamicCircuit.andCompute,
    DynamicCircuit.andUncompute, Circuit.andCompute, Circuit.andUncomputeFixup,
    Circuit.inverseGate, Circuit.sequence]

@[simp]
theorem count_TOFF_jonesCSWAP {Var : Type} {n : ℕ} (v : Var) (ctrl a b ancilla : Wire n)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (hca' : ctrl ≠ ancilla) (haa' : a ≠ ancilla) (hba' : b ≠ ancilla) :
    (jonesCSWAP v ctrl a b ancilla hca hcb hab hca' haa' hba').count PrimitiveGate.TOFF = 0 := by
  simp [jonesCSWAP, DynamicCircuit.jonesToffoli, DynamicCircuit.andCompute,
    DynamicCircuit.andUncompute, Circuit.andCompute, Circuit.andUncomputeFixup,
    Circuit.inverseGate, Circuit.sequence]

/-- `jonesCSWAP` cleanly simulates `cswapCircuit.eval` using 1 scratch wire, `4` `T`, `0` `TOFF`. -/
theorem CleanSim.ofJonesCSWAP {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (v : Var) (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch)
    (ic ia ib : Wire k) (idx : Fin m)
    (hca : ic ≠ ia) (hcb : ic ≠ ib) (hab : ia ≠ ib) :
    CleanSim rTarget rScratch
      (cswapCircuit ic ia ib hca hcb hab).eval
      (jonesCSWAP v (rTarget ic) (rTarget ia) (rTarget ib) (rScratch idx)
        (rTarget.wires.injective.ne hca) (rTarget.wires.injective.ne hcb)
        (rTarget.wires.injective.ne hab)
        (hdisj.ne ic idx) (hdisj.ne ia idx) (hdisj.ne ib idx)) := by
  have hcnot_on :
      (Circuit.CNOT ib ia hab.symm).onRegister rTarget =
        Circuit.CNOT (rTarget ib) (rTarget ia) (rTarget.wires.injective.ne hab.symm) := by
    simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
      heq_eq_eq, true_and]
    ext j
    fin_cases j <;> rfl
  have h1 := CleanSim.ofCircuit (Var := Var) rTarget rScratch hdisj (Circuit.CNOT ib ia hab.symm)
  rw [hcnot_on] at h1
  have h2 := CleanSim.ofJonesToffoli v rTarget rScratch hdisj ic ia ib idx hca hcb hab
  have h12 := CleanSim.seq hdisj h1 (CleanSim.seq hdisj h2 h1)
  have heq :
      ((Circuit.CNOT ib ia hab.symm).eval * (Circuit.TOFF ic ia ib hca hcb hab).eval) *
        (Circuit.CNOT ib ia hab.symm).eval =
      (cswapCircuit ic ia ib hca hcb hab).eval := by
    simp [cswapCircuit, Circuit.eval, mul_assoc]
  rw [heq] at h12
  exact h12


/-! ## Section 5: General `n`-Qubit Ket Calculus & `andBracket` (`4` `T` + `body`, `0` `TOFF`) -/

/-- Computational-basis ket `|β⟩` for a bit assignment `β : BitAssignment n`. -/
noncomputable abbrev ket {n : ℕ} (β : BitAssignment n) : Fin (2 ^ n) → ℂ :=
  basisState ((basisBits n).symm β)

theorem matrix_ext_ket {n : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ β : BitAssignment n, A *ᵥ ket β = B *ᵥ ket β) : A = B := by
  ext i j
  have hj : (Pi.single j (1 : ℂ) : Fin (2 ^ n) → ℂ) = ket (basisBits n j) := by
    simp [ket, basisState]
  have hcol := congrFun (h (basisBits n j)) i
  simpa [← hj, Matrix.mulVec, dotProduct, Pi.single_apply] using hcol

/-- Write local bit assignment `γ` onto register `r` inside global bit assignment `β`. -/
noncomputable def writeReg {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) : BitAssignment n :=
  basisBits n (r.replaceIndex ((basisBits n).symm β) ((basisBits k).symm γ))

theorem writeReg_apply_reg {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (i : Fin k) :
    writeReg β r γ (r i) = γ i := by
  simp [writeReg, QRegister.basisBits_replaceIndex_apply]

theorem writeReg_apply_of_not_mem {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (w : Wire n) (hw : w ∉ Set.range r.wires) :
    writeReg β r γ w = β w := by
  simp [writeReg, QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hw]

theorem writeReg_eq_update {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (i₀ : Fin k) (hγ : ∀ i, i ≠ i₀ → γ i = β (r i)) :
    writeReg β r γ = Function.update β (r i₀) (γ i₀) := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨i, rfl⟩ := hw
    rw [writeReg_apply_reg]
    by_cases hi : i = i₀
    · subst hi; simp
    · rw [Function.update_of_ne (fun h ↦ hi (r.wires.injective h)), hγ i hi]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hw, Function.update_of_ne]
    exact fun h ↦ hw ⟨i₀, h.symm⟩

noncomputable abbrev localIdx {n k : ℕ} (r : QRegister k n) (β : BitAssignment n) :
    Fin (2 ^ k) :=
  (basisBits k).symm (fun i ↦ β (r i))

theorem embedMatrix_mulVec_ket {n k : ℕ} (r : QRegister k n)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (β : BitAssignment n) :
    r.embedMatrix A *ᵥ ket β =
      ∑ l : Fin (2 ^ k), A l (localIdx r β) • ket (writeReg β r (basisBits k l)) := by
  have hext : r.extractIndex ((basisBits n).symm β) = localIdx r β := by
    simp [QRegister.extractIndex]
  have hcol (j : Fin (2 ^ k)) :
      A *ᵥ Pi.single j 1 = ∑ l : Fin (2 ^ k), A l j • Pi.single l 1 := by
    funext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [ket, basisState, r.embedMatrix_mulVec_single_factors, hext, hcol,
    QRegister.tensorState_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [QRegister.tensorState_smul_left, QRegister.tensorState_single_replaceIndex]
  simp [writeReg, ket, basisState]

theorem singleton_embedMatrix_mulVec_ket {n : ℕ} (q : Wire n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (β : BitAssignment n) :
    (QRegister.singleton q).embedMatrix A *ᵥ ket β =
      A 0 (if β q = 0 then 0 else 1) • ket (Function.update β q 0) +
        A 1 (if β q = 0 then 0 else 1) • ket (Function.update β q 1) := by
  have hloc : localIdx (QRegister.singleton q) β = if β q = 0 then 0 else 1 := by
    have h : ∀ b : ZMod 2,
        ((basisBits 1).symm (fun _ ↦ b) : Fin 2) = if b = 0 then 0 else 1 := by decide
    exact h (β q)
  have hw (l : Fin 2) (b : ZMod 2) (hb : basisBits 1 l = fun _ ↦ b) :
      writeReg β (QRegister.singleton q) (basisBits 1 l) = Function.update β q b := by
    rw [writeReg_eq_update _ _ _ 0 (fun i hi ↦ absurd (Subsingleton.elim i 0) hi), hb]
    rfl
  rw [embedMatrix_mulVec_ket, hloc]
  change ∑ l : Fin 2, _ = _
  rw [Fin.sum_univ_two, hw 0 0 (by decide), hw 1 1 (by decide)]

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := rfl

noncomputable def omega8 : ℂ := (1 + Complex.I) / (√2 : ℂ)

theorem ket_X {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (Circuit.X q).eval.1 *ᵥ ket β = ket (Function.update β q (β q + 1)) := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![0, 1; 1, 0] *ᵥ ket β = _
  rw [singleton_embedMatrix_mulVec_ket]
  rcases bit_cases (β q) with h | h <;> simp [h, one_add_one_zmod2]

theorem ket_Z {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (Circuit.Z q).eval.1 *ᵥ ket β = (if β q = 0 then (1 : ℂ) else -1) • ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![1, 0; 0, -1] *ᵥ ket β = _
  rw [singleton_embedMatrix_mulVec_ket]
  have e := Function.update_eq_self q β
  rcases bit_cases (β q) with h | h <;> rw [h] at e <;> simp [h, e]

theorem ket_S {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (Circuit.S q).eval.1 *ᵥ ket β = (if β q = 0 then (1 : ℂ) else Complex.I) • ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![1, 0; 0, Complex.I] *ᵥ ket β = _
  rw [singleton_embedMatrix_mulVec_ket]
  have e := Function.update_eq_self q β
  rcases bit_cases (β q) with h | h <;> rw [h] at e <;> simp [h, e]

theorem ket_T {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (Circuit.T q).eval.1 *ᵥ ket β =
      (if β q = 0 then (1 : ℂ) else omega8) • ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![1, 0; 0, omega8] *ᵥ ket β = _
  rw [singleton_embedMatrix_mulVec_ket]
  have e := Function.update_eq_self q β
  rcases bit_cases (β q) with h | h <;> rw [h] at e <;> simp [h, e]

theorem eval_seq_mulVec {n : ℕ} (c₁ c₂ : Circuit n) (v : Fin (2 ^ n) → ℂ) :
    (c₁ ;;ᶜ c₂).eval.1 *ᵥ v = c₂.eval.1 *ᵥ (c₁.eval.1 *ᵥ v) := by
  rw [Circuit.eval_seq, Submonoid.coe_mul, Matrix.mulVec_mulVec]

theorem embedMatrix_permMatrix_mulVec_ket {n k : ℕ} (r : QRegister k n)
    (σ : Equiv.Perm (Fin (2 ^ k))) (β : BitAssignment n) :
    r.embedMatrix (σ.permMatrix ℂ) *ᵥ ket β =
      ket (writeReg β r (basisBits k (σ.symm (localIdx r β)))) := by
  rw [embedMatrix_mulVec_ket]
  have hsum : ∀ l : Fin (2 ^ k),
      (σ.permMatrix ℂ) l (localIdx r β) • ket (writeReg β r (basisBits k l)) =
        if l = σ.symm (localIdx r β) then ket (writeReg β r (basisBits k l)) else 0 := by
    intro l
    have hpeq : (σ.permMatrix ℂ) l (localIdx r β) = if σ l = localIdx r β then 1 else 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [hpeq]
    by_cases h : l = σ.symm (localIdx r β)
    · subst h; simp
    · have h' : σ l ≠ localIdx r β := fun heq ↦ h (by rw [← heq, Equiv.symm_apply_apply])
      simp [h, h']
  simp_rw [hsum]
  simp

theorem ket_Tinv {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    ((Circuit.T q).inverse).eval.1 *ᵥ ket β =
      (if β q = 0 then (1 : ℂ) else (1 - Complex.I) / (√2 : ℂ)) • ket β := by
  change (Circuit.T q ;;ᶜ (Circuit.S q ;;ᶜ (Circuit.Z q ;;ᶜ .identity))).eval.1 *ᵥ ket β = _
  simp only [eval_seq_mulVec, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
    ket_T, ket_S, ket_Z, Matrix.mulVec_smul, smul_smul]
  rcases bit_cases (β q) with h | h
  · simp [h]
  · simp only [h, one_ne_zero, ↓reduceIte]
    congr 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only [omega8]
    calc
      ((1 + Complex.I) / (√2 : ℂ)) * (Complex.I * -1)
        = (-Complex.I - Complex.I * Complex.I) / (√2 : ℂ) := by ring
      _ = (1 - Complex.I) / (√2 : ℂ) := by rw [hI2]; ring

theorem ket_H {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (Circuit.H q).eval.1 *ᵥ ket β =
      (√(1 / 2) : ℂ) • ket (Function.update β q 0) +
        (if β q = 0 then (√(1 / 2) : ℂ) else -(√(1 / 2) : ℂ)) • ket (Function.update β q 1) := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix
    (√(1 / 2) • !![(1 : ℂ), 1; 1, -1]) *ᵥ ket β = _
  rw [singleton_embedMatrix_mulVec_ket]
  rcases bit_cases (β q) with h | h <;> simp [h, Complex.real_smul]

theorem ket_CNOT {n : ℕ} (c t : Wire n) (hct : c ≠ t) (β : BitAssignment n) :
    (Circuit.CNOT c t hct).eval.1 *ᵥ ket β =
      ket (Function.update β t (β t + β c)) := by
  rw [Circuit.eval_gate, QRegister.embedUnitary_val, PrimitiveGate.eval_cnot_val,
    embedMatrix_permMatrix_mulVec_ket]
  have hloc : ∀ γ : BitAssignment 2,
      basisBits 2 ((Equiv.swap (1 : Fin 4) 3).symm ((basisBits 2).symm γ)) =
        Function.update γ 1 (γ 1 + γ 0) := by decide
  rw [localIdx, hloc, writeReg_eq_update _ _ _ 1]
  · simp
  · intro i hi
    fin_cases i
    · simp
    · exact absurd rfl hi

theorem ket_TOFF {n : ℕ} (c₁ c₂ t : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (β : BitAssignment n) :
    (Circuit.TOFF c₁ c₂ t h₁₂ h₁t h₂t).eval.1 *ᵥ ket β =
      ket (Function.update β t (β t + β c₁ * β c₂)) := by
  rw [Circuit.eval_gate, QRegister.embedUnitary_val, PrimitiveGate.eval_toffoli_val,
    embedMatrix_permMatrix_mulVec_ket]
  have hloc : ∀ γ : BitAssignment 3,
      basisBits 3 ((Equiv.swap (3 : Fin 8) 7).symm ((basisBits 3).symm γ)) =
        Function.update γ 2 (γ 2 + γ 0 * γ 1) := by decide
  rw [localIdx, hloc, writeReg_eq_update _ _ _ 2]
  · simp
  · intro i hi
    fin_cases i
    · simp
    · simp
    · exact absurd rfl hi

/-- General `n`-qubit identity: `P_anc * TOFF(c₁, c₂, anc) * andCompute(c₁, c₂, anc) = P_anc`. -/
theorem projector_zero_mul_toffoli_mul_andCompute {n : ℕ}
    (c₁ c₂ anc : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc) :
    (QRegister.singleton anc).basisOutcomeProjector 0 *
      (Circuit.TOFF c₁ c₂ anc h₁₂ h₁a h₂a).eval.1 *
      (Circuit.andCompute c₁ c₂ anc h₁a h₂a).eval.1 =
    (QRegister.singleton anc).basisOutcomeProjector 0 := by
  let P₀ := (QRegister.singleton anc).basisOutcomeProjector 0
  let C_and := (Circuit.andCompute c₁ c₂ anc h₁a h₂a).eval
  let T_anc := (Circuit.TOFF c₁ c₂ anc h₁₂ h₁a h₂a).eval
  have hCP : C_and.1 * P₀ = T_anc.1 * P₀ := by
    apply matrix_ext_ket
    intro β
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPβ : P₀ *ᵥ ket β = if β anc = 0 then ket β else 0 := by
      have hext : (QRegister.singleton anc).extractIndex ((basisBits n).symm β) = 0 ↔
          β anc = 0 := by
        rw [extractIndex_eq_zero_iff]
        have hw : (QRegister.singleton anc) 0 = anc := rfl
        constructor
        · intro h; simpa [hw] using h 0
        · intro h i; cases Subsingleton.elim i 0; simpa [hw] using h
      rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
      by_cases h : β anc = 0
      · simp [h, hext.mpr h]
      · simp [h, mt hext.mp h]
    rw [hPβ]
    by_cases hanc : β anc = 0
    · simp only [hanc, ↓reduceIte, T_anc, ket_TOFF, zero_add]
      set β₀ := Function.update β anc 0
      set β₁ := Function.update β anc 1
      have hβ₀ : β₀ = β := Function.update_eq_self_iff.mpr hanc.symm
      have h0a : β₀ anc = 0 := Function.update_self anc 0 β
      have h1a' : β₁ anc = 1 := Function.update_self anc 1 β
      have hu00 : Function.update β₀ anc 0 = β₀ := Function.update_idem 0 0 β
      have hu01 : Function.update β₀ anc 1 = β₁ := Function.update_idem 0 1 β
      have hu10 : Function.update β₁ anc 0 = β₀ := Function.update_idem 1 0 β
      have hu11 : Function.update β₁ anc 1 = β₁ := Function.update_idem 1 1 β
      let v : ℂ → ℂ → (Fin (2 ^ n) → ℂ) := fun a b ↦ a • ket β₀ + b • ket β₁
      let s : ℂ := (√(1 / 2) : ℂ)
      let ω : ℂ := omega8
      let ω' : ℂ := (1 - Complex.I) / (√2 : ℂ)
      have hvH : ∀ a b, (Circuit.H anc).eval.1 *ᵥ v a b = v (s * (a + b)) (s * (a - b)) := by
        intro a b
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, ket_H, h0a, h1a', hu00, hu01, hu10,
          hu11, one_ne_zero, ↓reduceIte, smul_add, smul_smul, s]
        module
      have hvT : ∀ a b, (Circuit.T anc).eval.1 *ᵥ v a b = v a (ω * b) := by
        intro a b
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, ket_T, h0a, h1a', one_ne_zero,
          ↓reduceIte, one_smul, smul_smul, ω]
        module
      have hvTinv : ∀ a b, (Circuit.T anc).inverse.eval.1 *ᵥ v a b = v a (ω' * b) := by
        intro a b
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, ket_Tinv, h0a, h1a', one_ne_zero,
          ↓reduceIte, one_smul, smul_smul, ω']
        module
      have hvS : ∀ a b, (Circuit.S anc).eval.1 *ᵥ v a b = v a (Complex.I * b) := by
        intro a b
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, ket_S, h0a, h1a', one_ne_zero,
          ↓reduceIte, one_smul, smul_smul]
        module
      have hvCNOT : ∀ (c : Wire n) (hca : c ≠ anc) (a b : ℂ),
          (Circuit.CNOT c anc hca).eval.1 *ᵥ v a b =
            if β c = 0 then v a b else v b a := by
        intro c hca a b
        have hc0 : β₀ c = β c := Function.update_of_ne hca 0 β
        have hc1 : β₁ c = β c := Function.update_of_ne hca 1 β
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, ket_CNOT, h0a, h1a', hc0, hc1]
        rcases bit_cases (β c) with hc | hc
        · simp [hc, hu00, hu11]
        · simp [hc, one_add_one_zmod2, hu01, hu10, add_comm]
      have hsq2 : (√2 : ℂ) * (√2 : ℂ) = 2 := by
        rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsq2_ne : (√2 : ℂ) ≠ 0 := by
        intro h; have := congrArg (· * (√2 : ℂ)) h; rw [zero_mul, hsq2] at this; norm_num at this
      have hs2 : s * s = (2 : ℂ)⁻¹ := by
        dsimp only [s]; rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hωω' : ω * ω' = 1 := by
        dsimp only [ω, omega8, ω']
        rw [div_mul_div_comm, hsq2]
        linear_combination (2 : ℂ)⁻¹ * (-Complex.I_sq)
      have hω2 : ω * ω = Complex.I := by
        dsimp only [ω, omega8]
        rw [div_mul_div_comm, hsq2]
        linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
      have hω'2 : ω' * ω' = -Complex.I := by
        dsimp only [ω']
        rw [div_mul_div_comm, hsq2]
        linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
      have hket0 : ket β = v 1 0 := by simp [v, hβ₀]
      have hv0 : ∀ a b, a = 1 → b = 0 → v a b = ket β₀ := fun a b ha hb ↦ by
        rw [ha, hb]; simp [v]
      have hv1 : ∀ a b, a = 0 → b = 1 → v a b = ket β₁ := fun a b ha hb ↦ by
        rw [ha, hb]; simp [v]
      rw [hket0]
      unfold C_and Circuit.andCompute
      simp only [eval_seq_mulVec]
      rcases bit_cases (β c₁) with hc1 | hc1 <;> rcases bit_cases (β c₂) with hc2 | hc2
      · -- (0, 0) -> ket β₀
        simp only [hvH, hvT, hvTinv, hvS, hvCNOT, hc1, hc2, mul_zero, ↓reduceIte]
        exact hv0 _ _
          (by linear_combination 2 * hs2 + s * s * (ω' * ω * hωω' + hωω'))
          (by linear_combination -Complex.I * (s * s) * (ω' * ω * hωω' + hωω'))
      · -- (0, 1) -> ket β₀
        simp only [hvH, hvT, hvTinv, hvS, hvCNOT, hc1, hc2, zero_mul, one_ne_zero, ↓reduceIte]
        exact hv0 _ _
          (by linear_combination 2 * hs2 + 2 * (s * s) * hωω')
          (by ring)
      · -- (1, 0) -> ket β₀
        simp only [hvH, hvT, hvTinv, hvS, hvCNOT, hc1, hc2, mul_zero, one_ne_zero, ↓reduceIte]
        exact hv0 _ _
          (by linear_combination 2 * hs2 + 2 * (s * s) * hωω')
          (by ring)
      · -- (1, 1) -> ket β₁
        simp only [hvH, hvT, hvTinv, hvS, hvCNOT, hc1, hc2, mul_one, one_ne_zero, ↓reduceIte]
        exact hv1 _ _
          (by linear_combination s * s * (hω'2 + hω2))
          (by
            linear_combination
              Complex.I * (s * s) * (hω'2 - hω2) - 2 * Complex.I ^ 2 * hs2 - Complex.I_sq)
    · simp [hanc]
  have hP₀_herm : P₀ᴴ = P₀ := QRegister.basisOutcomeProjector_conjTranspose _ 0
  have hT_herm : T_anc.1ᴴ = T_anc.1 := by
    have hT2 : T_anc.1 * T_anc.1 = 1 := by
      apply matrix_ext_ket
      intro γ
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      simp only [T_anc, ket_TOFF, Function.update_self, Function.update_of_ne h₁a,
        Function.update_of_ne h₂a, Function.update_idem]
      have : γ anc + γ c₁ * γ c₂ + γ c₁ * γ c₂ = γ anc := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [this, Function.update_eq_self]
    have hunit : T_anc.1ᴴ * T_anc.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self T_anc
    calc T_anc.1ᴴ = T_anc.1ᴴ * 1 := (Matrix.mul_one _).symm
      _ = T_anc.1ᴴ * (T_anc.1 * T_anc.1) := by rw [hT2]
      _ = (T_anc.1ᴴ * T_anc.1) * T_anc.1 := (Matrix.mul_assoc _ _ _).symm
      _ = T_anc.1 := by rw [hunit, Matrix.one_mul]
  have hadj : P₀ * T_anc.1 = P₀ * C_and.1ᴴ := by
    have h := congrArg Matrix.conjTranspose hCP
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP₀_herm, hT_herm] at h
    exact h.symm
  have hunit : C_and.1ᴴ * C_and.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self C_and
  calc
    P₀ * T_anc.1 * C_and.1 = P₀ * C_and.1ᴴ * C_and.1 := by rw [hadj]
    _ = P₀ * (C_and.1ᴴ * C_and.1) := Matrix.mul_assoc _ _ _
    _ = P₀ := by rw [hunit, Matrix.mul_one]

/-- Bracket any dynamic circuit `body` by Cody Jones' `4`-`T` `andCompute` and `0`-`T`
`andUncompute` on `(c₁, c₂, anc)`. Core building block for Gidney's `4(b-1)`-`T` adder,
monomial unary iteration `QROM`, and multi-controlled `Z`. -/
def andBracket {Var : Type} {n : ℕ} (v : Var) (c₁ c₂ anc : Wire n)
    (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (body : DynamicCircuit Var n) : DynamicCircuit Var n :=
  .seq (DynamicCircuit.andCompute c₁ c₂ anc h₁a h₂a)
    (.seq body (DynamicCircuit.andUncompute v c₁ c₂ anc h₁₂))

@[simp]
theorem count_T_andBracket {Var : Type} {n : ℕ} (v : Var) (c₁ c₂ anc : Wire n)
    (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (body : DynamicCircuit Var n) :
    (andBracket v c₁ c₂ anc h₁₂ h₁a h₂a body).count PrimitiveGate.T =
      4 + body.count PrimitiveGate.T := by
  simp [andBracket]

@[simp]
theorem count_TOFF_andBracket {Var : Type} {n : ℕ} (v : Var) (c₁ c₂ anc : Wire n)
    (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (body : DynamicCircuit Var n) :
    (andBracket v c₁ c₂ anc h₁₂ h₁a h₂a body).count PrimitiveGate.TOFF =
      body.count PrimitiveGate.TOFF := by
  simp [andBracket]

/-- Abstract algebraic collapse for `andBracket` (avoids unfolding concrete circuit evaluations). -/
private theorem andBracket_collapse {Var : Type} {n k m : ℕ}
    (rTarget : QRegister k n) (anc : Wire n) (rRest : QRegister m n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_ar : (QRegister.singleton anc).DisjointWires rRest)
    (hdisj_t_scr : rTarget.DisjointWires ((QRegister.singleton anc).concat rRest h_ar))
    (T_anc C_and : Unitary (2 ^ n))
    (U_body : Unitary (2 ^ (k + 1))) (U_eff : Unitary (2 ^ k))
    (Θ : CQAssertion (Store Var) (2 ^ n))
    (hconj :
      (QRegister.singleton anc).basisOutcomeProjector 0 * T_anc.1 *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 =
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff).1 * T_anc.1)
    (hTC :
      (QRegister.singleton anc).basisOutcomeProjector 0 * T_anc.1 * C_and.1 =
        (QRegister.singleton anc).basisOutcomeProjector 0) :
    let rScr := (QRegister.singleton anc).concat rRest h_ar
    let Θ_s := Θ.restrictToZeroAncilla rScr
    (((Θ_s.qAssign T_anc).qAssign
      ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body)).qAssign C_and) =
      (Θ_s.qAssign (rTarget.embedUnitary U_eff)).restrictToZeroAncilla rScr := by
  intro rScr Θ_s
  let rExt := rTarget.concat (QRegister.singleton anc) h_ta
  let P_anc := (QRegister.singleton anc).basisOutcomeProjector 0
  have hwire : rScr (Fin.castAdd m 0) = anc := by
    change ((QRegister.singleton anc).concat rRest h_ar) (Fin.castAdd m 0) = anc
    rw [QRegister.concat_apply_left]
    rfl
  have hΘ_s_anc : Θ_s.restrictToZeroAncilla (QRegister.singleton anc) = Θ_s := by
    rw [← hwire]
    exact restrictToZeroAncilla_absorb_singleton Θ rScr (Fin.castAdd m 0)
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rScr hdisj_t_scr]
  have hswap :
      (Θ_s.qAssign T_anc).qAssign (rExt.embedUnitary U_body) =
        (Θ_s.qAssign (rTarget.embedUnitary U_eff)).qAssign T_anc := by
    have hadj :
        (rExt.embedUnitary U_body).1ᴴ * (T_anc.1ᴴ * P_anc) =
          T_anc.1ᴴ * ((rTarget.embedUnitary U_eff).1ᴴ * P_anc) := by
      have h := congrArg Matrix.conjTranspose hconj
      simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose,
        Matrix.mul_assoc] using h
    funext σ
    apply Subtype.ext
    rw [← hΘ_s_anc]
    simp only [CQAssertion.qAssign_apply, restrictToZeroAncilla_coe, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
    rw [← Matrix.mul_assoc (rExt.embedUnitary U_body).1ᴴ, Matrix.mul_assoc _ T_anc.1ᴴ P_anc,
      hadj, ← Matrix.mul_assoc]
  rw [hswap]
  have hUeff_anc :
      (Θ_s.qAssign (rTarget.embedUnitary U_eff)).restrictToZeroAncilla (QRegister.singleton anc) =
        Θ_s.qAssign (rTarget.embedUnitary U_eff) := by
    rw [← restrictToZeroAncilla_qAssign_embedUnitary rTarget rScr hdisj_t_scr, ← hwire,
      restrictToZeroAncilla_absorb_singleton _ rScr (Fin.castAdd m 0),
      restrictToZeroAncilla_qAssign_embedUnitary rTarget rScr hdisj_t_scr]
  have hTC_adj : C_and.1ᴴ * (T_anc.1ᴴ * P_anc) = P_anc := by
    have h := congrArg Matrix.conjTranspose hTC
    simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose,
      Matrix.mul_assoc] using h
  funext σ
  apply Subtype.ext
  rw [← hUeff_anc]
  simp only [CQAssertion.qAssign_apply, restrictToZeroAncilla_coe, Observable.conj_coe,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
  rw [← Matrix.mul_assoc T_anc.1ᴴ, ← Matrix.mul_assoc C_and.1ᴴ, hTC_adj]

private theorem wp_qSeq_eq {Var : Type} [DecidableEq Var] {n : ℕ}
    (P Q : QProg Var (2 ^ n)) (Θ : CQAssertion (Store Var) (2 ^ n)) :
    wp (.qSeq P Q) Θ = wp P (wp Q Θ) := rfl

private theorem CleanSim.andBracket_aux {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rTarget : QRegister k n) (anc : Wire n) (rRest : QRegister m n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_tr : rTarget.DisjointWires rRest)
    (h_ar : (QRegister.singleton anc).DisjointWires rRest)
    (T_anc C_and : Unitary (2 ^ n))
    (U_body : Unitary (2 ^ (k + 1))) (U_eff : Unitary (2 ^ k))
    (P_comp body P_uncomp : DynamicCircuit Var n)
    (hPcomp : ∀ Θ : CQAssertion (Store Var) (2 ^ n), wp P_comp.compile Θ = Θ.qAssign C_and)
    (hT_comm : ∀ Θ : CQAssertion (Store Var) (2 ^ n),
      ((Θ.restrictToZeroAncilla ((QRegister.singleton anc).concat rRest h_ar)).qAssign
          T_anc).restrictToZeroAncilla rRest =
        (Θ.restrictToZeroAncilla ((QRegister.singleton anc).concat rRest h_ar)).qAssign T_anc)
    (huncomp : ∀ Θ : CQAssertion (Store Var) (2 ^ n), StoreIndep Θ →
      (Θ.restrictToZeroAncilla ((QRegister.singleton anc).concat rRest h_ar)).qAssign T_anc ≤
        wp P_uncomp.compile (Θ.restrictToZeroAncilla ((QRegister.singleton anc).concat rRest h_ar)))
    (hbody : CleanSim (rTarget.concat (QRegister.singleton anc) h_ta) rRest U_body body)
    (hconj :
      (QRegister.singleton anc).basisOutcomeProjector 0 * T_anc.1 *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 =
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff).1 * T_anc.1)
    (hTC :
      (QRegister.singleton anc).basisOutcomeProjector 0 * T_anc.1 * C_and.1 =
        (QRegister.singleton anc).basisOutcomeProjector 0) :
    CleanSim rTarget ((QRegister.singleton anc).concat rRest h_ar) U_eff
      (.seq P_comp (.seq body P_uncomp)) := by
  intro Θ hΘ
  let rExt := rTarget.concat (QRegister.singleton anc) h_ta
  let rScr := (QRegister.singleton anc).concat rRest h_ar
  let Θ_s := Θ.restrictToZeroAncilla rScr
  have hΘ_s_indep : StoreIndep Θ_s := hΘ.restrictToZeroAncilla rScr
  have hdisj_t_scr : rTarget.DisjointWires rScr := by
    rw [QRegister.disjoint_iff]
    intro i j
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simpa [rScr, QRegister.concat_apply_left] using h_ta.ne i j₁
    · simpa [rScr, QRegister.concat_apply_right] using h_tr.ne i j₂
  have hdisj_ext_rest : rExt.DisjointWires rRest := by
    rw [QRegister.disjoint_iff]
    intro i j
    refine Fin.addCases (fun i₁' ↦ ?_) (fun i₂' ↦ ?_) i
    · simpa [rExt, QRegister.concat_apply_left] using h_tr.ne i₁' j
    · simpa [rExt, QRegister.concat_apply_right] using h_ar.ne i₂' j
  have hT_c := hT_comm Θ
  have hbody_step := hbody (Θ_s.qAssign T_anc) (hΘ_s_indep.qAssign T_anc)
  rw [hT_c] at hbody_step
  have hbody_le :
      ((Θ_s.qAssign T_anc).qAssign (rExt.embedUnitary U_body)).restrictToZeroAncilla rRest ≤
        wp body.compile (wp P_uncomp.compile Θ_s) :=
    le_trans hbody_step (wp_mono body.compile (huncomp Θ hΘ))
  have hbody_abs :
      ((Θ_s.qAssign T_anc).qAssign (rExt.embedUnitary U_body)).restrictToZeroAncilla rRest =
        (Θ_s.qAssign T_anc).qAssign (rExt.embedUnitary U_body) := by
    rw [← hT_c]
    exact restrictToZeroAncilla_qAssign_embedUnitary rExt rRest hdisj_ext_rest U_body _
  rw [hbody_abs] at hbody_le
  have hfull_le :
      (((Θ_s.qAssign T_anc).qAssign (rExt.embedUnitary U_body)).qAssign C_and) ≤
        wp (DynamicCircuit.seq P_comp (.seq body P_uncomp)).compile Θ_s := by
    have hmono := CQAssertion.qAssign_mono C_and hbody_le
    rw [DynamicCircuit.compile_seq, DynamicCircuit.compile_seq, wp_qSeq_eq, wp_qSeq_eq, hPcomp]
    exact hmono
  have hcollapse := andBracket_collapse rTarget anc rRest h_ta h_ar hdisj_t_scr
    T_anc C_and U_body U_eff Θ hconj hTC
  dsimp only at hcollapse
  rw [← hcollapse]
  exact hfull_le

/-- Key unitary composition theorem for `andBracket`:
If `body` cleanly simulates `U_body` on `rTarget ⊕ {anc}` using scratch `rRest`, and
`U_body` commutes with `anc = c₁ ∧ c₂` into `U_eff` on `rTarget` in the sense that
`P_anc * T_anc * U_body = P_anc * U_eff * T_anc`, then `andBracket v c₁ c₂ anc body`
cleanly simulates `U_eff` on `rTarget` using scratch `{anc} ⊕ rRest`, adding only `4` `T`
gates (`0` `TOFF`). -/
theorem CleanSim.andBracket {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (v : Var) (rTarget : QRegister k n) (anc : Wire n) (rRest : QRegister m n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (h_tr : rTarget.DisjointWires rRest)
    (h_ar : (QRegister.singleton anc).DisjointWires rRest)
    (i₁ i₂ : Wire k) (h₁₂ : i₁ ≠ i₂)
    {U_body : Unitary (2 ^ (k + 1))} {U_eff : Unitary (2 ^ k)}
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rTarget.concat (QRegister.singleton anc) h_ta) rRest U_body body)
    (hconj :
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
          (rTarget.wires.injective.ne h₁₂)
          (h_ta.ne i₁ 0) (h_ta.ne i₂ 0)).eval.1 *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 =
      (QRegister.singleton anc).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff).1 *
        (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
          (rTarget.wires.injective.ne h₁₂)
          (h_ta.ne i₁ 0) (h_ta.ne i₂ 0)).eval.1) :
    CleanSim rTarget ((QRegister.singleton anc).concat rRest h_ar) U_eff
      (QuantumComputation.THC.andBracket v (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂) (h_ta.ne i₁ 0) (h_ta.ne i₂ 0) body) := by
  let rScr := (QRegister.singleton anc).concat rRest h_ar
  have hc₁₂ : rTarget i₁ ≠ rTarget i₂ := rTarget.wires.injective.ne h₁₂
  have hc₁a : rTarget i₁ ≠ anc := h_ta.ne i₁ 0
  have hc₂a : rTarget i₂ ≠ anc := h_ta.ne i₂ 0
  have hdisj_toff_rest :
      (QRegister.triple (rTarget i₁) (rTarget i₂) anc hc₁₂ hc₁a hc₂a).DisjointWires rRest := by
    rw [QRegister.disjoint_iff]
    intro i j
    fin_cases i
    · exact h_tr.ne i₁ j
    · exact h_tr.ne i₂ j
    · exact h_ar.ne 0 j
  have hwire : rScr (Fin.castAdd m 0) = anc := by
    change ((QRegister.singleton anc).concat rRest h_ar) (Fin.castAdd m 0) = anc
    rw [QRegister.concat_apply_left]
    rfl
  exact CleanSim.andBracket_aux rTarget anc rRest h_ta h_tr h_ar
    (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc hc₁₂ hc₁a hc₂a).eval
    (Circuit.andCompute (rTarget i₁) (rTarget i₂) anc hc₁a hc₂a).eval
    U_body U_eff
    (DynamicCircuit.andCompute (rTarget i₁) (rTarget i₂) anc hc₁a hc₂a)
    body
    (DynamicCircuit.andUncompute v (rTarget i₁) (rTarget i₂) anc hc₁₂)
    (fun Θ ↦ by
      rw [DynamicCircuit.andCompute, DynamicCircuit.compile_circuit, wp_circuit_compile])
    (fun Θ ↦ by
      have hT_eq :
          (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc hc₁₂ hc₁a hc₂a).eval =
            (QRegister.triple (rTarget i₁) (rTarget i₂) anc hc₁₂ hc₁a hc₂a).embedUnitary
              PrimitiveGate.TOFF.eval :=
        Circuit.eval_gate PrimitiveGate.TOFF _
      rw [hT_eq, restrictToZeroAncilla_concat Θ (QRegister.singleton anc) rRest h_ar]
      exact restrictToZeroAncilla_qAssign_embedUnitary _ rRest hdisj_toff_rest _ _)
    (fun Θ hΘ ↦ by
      have hΘ_s_indep : StoreIndep (Θ.restrictToZeroAncilla rScr) := hΘ.restrictToZeroAncilla rScr
      have hΘ_s_anc :
          (Θ.restrictToZeroAncilla rScr).restrictToZeroAncilla (QRegister.singleton anc) =
            Θ.restrictToZeroAncilla rScr := by
        rw [← hwire]
        exact restrictToZeroAncilla_absorb_singleton Θ rScr (Fin.castAdd m 0)
      have h := DynamicCircuit.qAssign_toffoli_clean_post_le_wp_andUncompute_of_update_eq
        v (rTarget i₁) (rTarget i₂) anc hc₁₂ hc₁a hc₂a
        (Θ.restrictToZeroAncilla rScr) (fun σ val ↦ hΘ_s_indep _ _)
      rw [hΘ_s_anc] at h
      exact h)
    hbody hconj
    (projector_zero_mul_toffoli_mul_andCompute (rTarget i₁) (rTarget i₂) anc hc₁₂ hc₁a hc₂a)

end QuantumComputation.THC
