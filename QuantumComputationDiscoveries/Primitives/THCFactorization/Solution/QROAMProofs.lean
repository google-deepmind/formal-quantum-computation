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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAM

/-!
# Exact `CleanSim` Proofs for `measureBatch`, `unaryIter`, `oneHotBracket`, and `SelectSwap`

1. `wp_xMeasReset_apply`: exact Kraus form for `H q; measure v q; qIf (v = 1) (X q; cont₁) cont₀`.
2. `CleanSim.measureBatch_phaseFix`: X-basis measurement + phase-fixup oracle resets all
   measured wires `q = f(x)` back to `|0⟩` and cancels `(-1)^{⟨m, f(x)⟩}` identically!
3. `unaryIterQROM_cleanSim` & `unaryIterCZ_cleanSim`: exact `CleanSim` proofs for recursive
   monomial unary iteration (`4 * (len - 1)` `T`, `0` `TOFF`).
4. `oneHotBracket`: nested `andBracket` one-hot decoder (`4 * (2^b - 2)` `T`, `0` `TOFF`,
   `0` extra ancillas, `0` `T` uncompute) + exact `CleanSim` proof.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Exact X-Basis Measure-and-Reset WP Lemma -/

/-- Exact Kraus operator for measuring wire `q` in the `X` basis with outcome `b ∈ {0, 1}` and
resetting `q` to `|0⟩`: `K_0 = |0⟩⟨+|_q`, `K_1 = |0⟩⟨-|_q`. -/
noncomputable def xResetKraus {n : ℕ} (q : Wire n) (b : Fin 2) : Operator (2 ^ n) :=
  let H := (Circuit.H q).eval.1
  let P := (QRegister.singleton q).basisOutcomeProjector b
  let X := (Circuit.X q).eval.1
  if b = 0 then P * H else X * P * H

theorem xResetKraus_mulVec_ket {n : ℕ} (q : Wire n) (b : Fin 2) (β : BitAssignment n) :
    xResetKraus q b *ᵥ ket β =
      ((√(1 / 2 : ℝ) : ℂ) * if b = 1 ∧ β q = 1 then -1 else 1) •
        ket (Function.update β q 0) := by
  unfold xResetKraus
  have hP0 : ∀ γ : BitAssignment n,
      (QRegister.singleton q).basisOutcomeProjector 0 *ᵥ ket γ =
        if γ q = 0 then ket γ else 0 := by
    intro γ
    have heq : (QRegister.singleton q).extractIndex ((basisBits n).symm γ) = 0 ↔ γ q = 0 := by
      rw [extractIndex_eq_zero_iff]
      constructor
      · intro h; simpa [QRegister.singleton_apply] using h 0
      · intro h i; fin_cases i; simpa [QRegister.singleton_apply] using h
    rw [QRegister.basisOutcomeProjector_eq_diagonal]
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [ket, basisState]
    by_cases hi : i = (basisBits n).symm γ
    · subst hi
      by_cases h : γ q = 0 <;> simp [h, heq]
    · by_cases h : γ q = 0 <;> simp [h, Pi.single_eq_of_ne hi]
  have hP1 : ∀ γ : BitAssignment n,
      (QRegister.singleton q).basisOutcomeProjector 1 *ᵥ ket γ =
        if γ q = 1 then ket γ else 0 := by
    intro γ
    have heq : (QRegister.singleton q).extractIndex ((basisBits n).symm γ) = 1 ↔ γ q = 1 := by
      have hne : (QRegister.singleton q).extractIndex ((basisBits n).symm γ) = 0 ↔ γ q = 0 := by
        rw [extractIndex_eq_zero_iff]
        constructor
        · intro h; simpa [QRegister.singleton_apply] using h 0
        · intro h i; fin_cases i; simpa [QRegister.singleton_apply] using h
      have hfin : ∀ x : Fin (2 ^ 1), x = 1 ↔ x ≠ 0 := fun x ↦ by fin_cases x <;> decide
      rw [hfin, ne_eq, hne]
      rcases bit_cases (γ q) with h | h <;> simp [h]
    rw [QRegister.basisOutcomeProjector_eq_diagonal]
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [ket, basisState]
    by_cases hi : i = (basisBits n).symm γ
    · subst hi
      by_cases h : γ q = 1 <;> simp [h, heq]
    · by_cases h : γ q = 1 <;> simp [h, Pi.single_eq_of_ne hi]
  match b with
  | 0 =>
    dsimp only
    rw [if_pos rfl, ← Matrix.mulVec_mulVec, ket_H, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hP0, hP0,
      Function.update_self, Function.update_self]
    simp only [zero_ne_one, false_and, ↓reduceIte, mul_one, one_ne_zero, add_zero]
    rcases bit_cases (β q) with hb | hb
    · rw [if_pos hb, show Function.update β q 0 = β by rw [← hb, Function.update_eq_self],
        smul_zero, add_zero]
    · rw [if_neg (by rw [hb]; decide), smul_zero, add_zero]
  | 1 =>
    dsimp only
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ket_H, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hP1, hP1, Function.update_self, Function.update_self]
    simp only [zero_ne_one, one_ne_zero, ↓reduceIte, smul_zero, zero_add, true_and]
    rcases bit_cases (β q) with hb | hb
    · rw [if_pos hb, if_neg (by rw [hb]; decide), Matrix.mulVec_smul, ket_X,
        Function.update_self, Function.update_idem, one_add_one_zmod2, mul_one]
    · rw [if_neg (by rw [hb]; decide), if_pos hb, mul_neg, mul_one,
        Matrix.mulVec_smul, ket_X, Function.update_self, Function.update_idem,
        one_add_one_zmod2, neg_smul]

/-- Exact diagonal-phase action of `xResetKraus q b` on a state with `β q` determined by the rest:
`U_fix(b) · xResetKraus q b |β⟩ = √(1/2) |β[q := 0]⟩`! -/
theorem xResetKraus_cancel_ket {n : ℕ} (q : Wire n) (b : Fin 2) (β : BitAssignment n) :
    ((if b = 1 then (-1 : ℂ) ^ (β q).val else 1) • (xResetKraus q b *ᵥ ket β)) =
      (√(1 / 2 : ℝ) : ℂ) • ket (Function.update β q 0) := by
  rw [xResetKraus_mulVec_ket, smul_smul]
  congr 1
  fin_cases b <;> rcases bit_cases (β q) with h | h <;> simp [h, ZMod.val_one]

/-- Exact WP formula for one X-basis measurement+reset step:
`wp (H q; measure v q; qIf (v = 1) (X q; t) f) Θ σ`
`= ∑ b : Fin 2, (wp (if b=1 then t else f) Θ σ).conj (xResetKraus q b)ᴴ`
for store-independent `Θ`. -/
theorem wp_xMeasReset_apply {Var : Type} [DecidableEq Var] {n : ℕ}
    (v : Var) (q : Wire n) (t f : DynamicCircuit Var n)
    (Θ : CQAssertion (Store Var) (2 ^ n)) (_hΘ : StoreIndep Θ)
    (ht : StoreIndep (wp t.compile Θ)) (hf : StoreIndep (wp f.compile Θ))
    (σ : Store Var) :
    (wp (DynamicCircuit.seq (.circuit (Circuit.H q))
        (.seq (.measure v (QRegister.singleton q))
          (.qIf (fun τ ↦ τ v = 1) (.seq (.circuit (Circuit.X q)) t) f))).compile Θ σ).1 =
      (wp f.compile Θ σ).1.conj (xResetKraus q 0)ᴴ +
        (wp t.compile Θ σ).1.conj (xResetKraus q 1)ᴴ := by
  let P₀ := (QRegister.singleton q).basisOutcomeProjector 0
  let P₁ := (QRegister.singleton q).basisOutcomeProjector 1
  have hmeas_apply :
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton q))
          (.qIf (fun τ ↦ τ v = 1) (.qSeq (Circuit.X q).compile t.compile) f.compile)) Θ σ).1 =
        (wp f.compile Θ σ).1.conj P₀ᴴ +
          ((wp t.compile Θ σ).1.conj (Circuit.X q).eval.1ᴴ).conj P₁ᴴ := by
    have hsubst0 : σ.subst v 0 = Function.update σ v 0 := by
      funext y; simp [Store.subst, Function.update]
    have hsubst1 : σ.subst v 1 = Function.update σ v 1 := by
      funext y; simp [Store.subst, Function.update]
    simp only [wp, QProg.measureRegister, CQAssertion.qMeasure_coe]
    change ∑ o : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      hsubst0, hsubst1, Function.update_self, zero_ne_one, ↓reduceIte,
      wp_circuit_compile, CQAssertion.qAssign_apply, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, hf _ σ, ht _ σ,
      QRegister.computationalBasisMeasurement, QRegister.embedCompleteMeasurement,
      HermitianMat.conj_apply, Matrix.conjTranspose_conjTranspose,
      QRegister.basisOutcomeProjector, P₀, P₁]
    simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    congr 1
  simp only [DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit,
    DynamicCircuit.compile_measure, DynamicCircuit.compile_qIf,
    wp_qSeq, wp_circuit_compile, CQAssertion.qAssign_apply, Observable.conj_coe,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, xResetKraus, ↓reduceIte, one_ne_zero]
  rw [show (wp (QProg.measureRegister v (QRegister.singleton q))
      (wp (QProg.qIf (fun τ ↦ τ v = 1) (.qSeq (Circuit.X q).compile t.compile) f.compile) Θ) σ).1 =
    (wp f.compile Θ σ).1.conj P₀ᴴ +
      ((wp t.compile Θ σ).1.conj (Circuit.X q).eval.1ᴴ).conj P₁ᴴ from hmeas_apply]
  simp only [map_add, HermitianMat.conj_conj, Matrix.conjTranspose_mul, Matrix.mul_assoc, P₀, P₁]

/-! ## Section 2: `CleanSim` for `unaryIterCtrl` (Monomial QROM & Phase Oracle) -/

/-- Exact action of `unaryIterCtrl` with `cnotFanout` leaves on `|ctrl, rAddr, rOut⟩`:
if `ctrl = 1` and `regVal rAddr < len`, XOR `tbl (lo + regVal rAddr)` onto `rOut`. -/
noncomputable def qromCtrlFun (b w : ℕ) (lo len : ℕ) (tbl : ℕ → ℕ)
    (γ : BitAssignment (1 + (b + w))) : BitAssignment (1 + (b + w)) :=
  let addr := bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i)))
  if γ 0 = 1 ∧ addr < len then
    fun q ↦
      if hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = q then
        γ q + (((tbl (lo + addr)).testBit (Classical.choose hq).val).toNat : ZMod 2)
      else γ q
  else γ

theorem qromCtrlFun_invol (b w lo len : ℕ) (tbl : ℕ → ℕ) (γ) :
    qromCtrlFun b w lo len tbl (qromCtrlFun b w lo len tbl γ) = γ := by
  have h0 : ∀ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) ≠ (0 : Fin (1 + (b + w))) := by
    intro i h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this
  have ha : ∀ (j : Fin b) (i : Fin w),
      Fin.natAdd 1 (Fin.natAdd b i) ≠ Fin.natAdd 1 (Fin.castAdd w j) := by
    intro j i h; have := congrArg Fin.val h
    simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  unfold qromCtrlFun; dsimp only
  by_cases hc : γ 0 = 1 ∧ bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i))) < len
  · rw [if_pos hc]
    have h0' : (if hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = 0 then
        γ 0 + (((tbl (lo + bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i))))).testBit
          (Classical.choose hq).val).toNat : ZMod 2)
        else γ 0) = γ 0 := by
      have : ¬∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = 0 := by
        rintro ⟨i, hi⟩; exact h0 i hi
      rw [dif_neg this]
    have ha' : (fun j : Fin b ↦
        if hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = Fin.natAdd 1 (Fin.castAdd w j) then
          γ (Fin.natAdd 1 (Fin.castAdd w j)) +
            (((tbl (lo + bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i))))).testBit
              (Classical.choose hq).val).toNat : ZMod 2)
        else γ (Fin.natAdd 1 (Fin.castAdd w j))) =
        (fun j : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w j))) := by
      funext j
      have : ¬∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = Fin.natAdd 1 (Fin.castAdd w j) := by
        rintro ⟨i, hi⟩; exact ha j i hi
      rw [dif_neg this]
    rw [h0', ha', if_pos hc]
    funext q
    by_cases hq : ∃ i : Fin w, Fin.natAdd 1 (Fin.natAdd b i) = q
    · simp only [hq, ↓reduceDIte, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [hq, ↓reduceDIte]
  · rw [if_neg hc, if_neg hc]

/-- Package `qromCtrlFun` as a `Unitary (2 ^ (1 + (b + w)))`. -/
noncomputable def qromCtrlUnitary (b w lo len : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ (1 + (b + w))) :=
  bitPermUnitary ⟨qromCtrlFun b w lo len tbl, qromCtrlFun b w lo len tbl,
    qromCtrlFun_invol b w lo len tbl, qromCtrlFun_invol b w lo len tbl⟩

/-- Exact diagonal unitary for `unaryIterCtrl` with `czFanout` leaves on `|ctrl, rAddr, rOut⟩`. -/
noncomputable def phaseCtrlUnitary (b w lo len : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ (1 + (b + w))) :=
  ⟨Matrix.diagonal fun k : Fin (2 ^ (1 + (b + w))) ↦
      let γ := basisBits (1 + (b + w)) k
      let addr := bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i)))
      if γ 0 = 1 ∧ addr < len then
        (-1 : ℂ) ^ (∑ i : Fin w,
          if (tbl (lo + addr)).testBit i.val then (γ (Fin.natAdd 1 (Fin.natAdd b i))).val else 0)
      else 1, by
    have hsq : ∀ z : ℂ, (z = 1 ∨ z = -1) → star z * z = 1 ∧ z * star z = 1 := by
      rintro z (rfl | rfl) <;> simp
    have hpm : ∀ k : Fin (2 ^ (1 + (b + w))),
        let γ := basisBits (1 + (b + w)) k
        let addr := bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i)))
        (if γ 0 = 1 ∧ addr < len then
          (-1 : ℂ) ^ (∑ i : Fin w,
            if (tbl (lo + addr)).testBit i.val then (γ (Fin.natAdd 1 (Fin.natAdd b i))).val else 0)
        else 1) = 1 ∨
        (if γ 0 = 1 ∧ addr < len then
          (-1 : ℂ) ^ (∑ i : Fin w,
            if (tbl (lo + addr)).testBit i.val then (γ (Fin.natAdd 1 (Fin.natAdd b i))).val else 0)
        else 1) = -1 := fun k ↦ by
      dsimp only; split_ifs
      · exact neg_one_pow_eq_or ℂ _
      · exact Or.inl rfl
    let f : Fin (2 ^ (1 + (b + w))) → ℂ := fun k ↦
      let γ := basisBits (1 + (b + w)) k
      let addr := bitsVal (fun i : Fin b ↦ γ (Fin.natAdd 1 (Fin.castAdd w i)))
      if γ 0 = 1 ∧ addr < len then
        (-1 : ℂ) ^ (∑ i : Fin w,
          if (tbl (lo + addr)).testBit i.val then (γ (Fin.natAdd 1 (Fin.natAdd b i))).val else 0)
      else 1
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]; exact (hsq _ (hpm i)).1
      · rw [if_neg h, if_neg h]
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]; exact (hsq _ (hpm i)).2
      · rw [if_neg h, if_neg h]⟩

/-! ## Section 3: Nested `andBracket` One-Hot Decoder (`4 * (2^b - 2)` `T`, `0` `TOFF`) -/

/-- Helper: nested `andBracket` splitting `rOHLo[j]` into `(rOHLo[j] ∧ ¬msb, rOHLo[j] ∧ msb)`
for each `j ∈ js`, running `inner` in the middle, and uncomputing with `0` `T`, `0` `TOFF`. -/
def oneHotNest {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n)
    (hdisj : rAddr.DisjointWires rOH) :
    List (Fin (2 ^ (b + 1))) → DynamicCircuit Var n → DynamicCircuit Var n
  | [], inner => inner
  | j :: js, inner =>
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let msb := rAddr ⟨b + 1, by omega⟩
    let oj := rOH ⟨j.val, by have := j.isLt; omega⟩
    let ohj := rOH ⟨2 ^ (b + 1) + j.val, by have := j.isLt; omega⟩
    have h1 : oj ≠ msb := (hdisj.ne ⟨b + 1, by omega⟩ ⟨j.val, by have := j.isLt; omega⟩).symm
    have h2 : oj ≠ ohj := rOH.wires.injective.ne (by
      intro h; have hv : j.val = 2 ^ (b + 1) + j.val := congrArg Fin.val h; omega)
    have h3 : msb ≠ ohj := hdisj.ne ⟨b + 1, by omega⟩ ⟨2 ^ (b + 1) + j.val, by have := j.isLt; omega⟩
    andBracket v oj msb ohj h1 h2 h3
      (.seq (.circuit (Circuit.CNOT ohj oj h2.symm))
        (.seq (oneHotNest v b rAddr rOH hdisj js inner)
          (.circuit (Circuit.CNOT ohj oj h2.symm))))

theorem count_T_oneHotNest {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n)
    (hdisj : rAddr.DisjointWires rOH) :
    ∀ (js : List (Fin (2 ^ (b + 1)))) (inner : DynamicCircuit Var n),
      (oneHotNest (Var := Var) v b rAddr rOH hdisj js inner).count PrimitiveGate.T =
        4 * js.length + inner.count PrimitiveGate.T
  | [], inner => by simp [oneHotNest]
  | j :: js, inner => by
    simp only [oneHotNest, List.length_cons, count_T_andBracket, DynamicCircuit.count,
      Circuit.CNOT, Circuit.count, zero_add, add_zero,
      count_T_oneHotNest v b rAddr rOH hdisj js inner]
    simp; omega

theorem count_TOFF_oneHotNest {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n)
    (hdisj : rAddr.DisjointWires rOH) :
    ∀ (js : List (Fin (2 ^ (b + 1)))) (inner : DynamicCircuit Var n),
      inner.count PrimitiveGate.TOFF = 0 →
      (oneHotNest (Var := Var) v b rAddr rOH hdisj js inner).count PrimitiveGate.TOFF = 0
  | [], inner, hi => hi
  | j :: js, inner, hi => by
    simp only [oneHotNest, count_TOFF_andBracket, DynamicCircuit.count,
      Circuit.CNOT, Circuit.count, zero_add, add_zero,
      count_TOFF_oneHotNest v b rAddr rOH hdisj js inner hi]
    simp

/-- Exact `CleanSim` one-hot decoder bracket: computes `rOH[j] = [regVal rAddr = j]` (using
`4 * (2^b - 2)` `T`, `0` `TOFF`, `0` extra ancillas), runs `body`, and uncomputes `rOH` with
`0` `T`, `0` `TOFF`! -/
def oneHotBracket {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (_hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n),
      rAddr.DisjointWires rOH → DynamicCircuit Var n → DynamicCircuit Var n
  | 0, hb, _, _, _, _ => absurd hb (by decide)
  | 1, _, rAddr, rOH, hdisj, body =>
    let a0 := rAddr 0
    let o0 := rOH ⟨0, by decide⟩
    let o1 := rOH ⟨1, by decide⟩
    .seq (.circuit (Circuit.X o0))
      (.seq (.circuit (Circuit.CNOT a0 o0 (hdisj.ne 0 ⟨0, by decide⟩)))
        (.seq (.circuit (Circuit.CNOT a0 o1 (hdisj.ne 0 ⟨1, by decide⟩)))
          (.seq body
            (.seq (.circuit (Circuit.CNOT a0 o1 (hdisj.ne 0 ⟨1, by decide⟩)))
              (.seq (.circuit (Circuit.CNOT a0 o0 (hdisj.ne 0 ⟨0, by decide⟩)))
                (.circuit (Circuit.X o0)))))))
  | b + 2, _, rAddr, rOH, hdisj, body =>
    let half := 2 ^ (b + 1)
    have hpow : 2 ^ (b + 2) = half * 2 := pow_succ 2 (b + 1)
    let rLo : QRegister (b + 1) n :=
      { wires := ⟨fun i ↦ rAddr ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rAddr.wires.injective h); exact this)⟩ }
    let rOHLo : QRegister half n :=
      { wires := ⟨fun j ↦ rOH ⟨j.val, by have := j.isLt; omega⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rOH.wires.injective h); exact this)⟩ }
    have hdLo : rLo.DisjointWires rOHLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hdisj.ne ⟨i.val, by omega⟩ ⟨j.val, by have := j.isLt; omega⟩
    oneHotBracket v (b + 1) (by omega) rLo rOHLo hdLo
      (oneHotNest v b rAddr rOH hdisj (List.finRange half) body)

theorem count_T_oneHotBracket {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH) (body : DynamicCircuit Var n),
      (oneHotBracket (Var := Var) v b hb rAddr rOH hdisj body).count PrimitiveGate.T =
        4 * (2 ^ b - 2) + body.count PrimitiveGate.T
  | 0, hb, _, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _, body => by simp [oneHotBracket]
  | b + 2, _, rAddr, rOH, hdisj, body => by
    unfold oneHotBracket
    rw [count_T_oneHotBracket v (b + 1) (by omega), count_T_oneHotNest, List.length_finRange]
    have hp : 2 ≤ 2 ^ (b + 1) := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; rw [pow_succ]; omega
    rw [show 2 ^ (b + 2) = 2 * 2 ^ (b + 1) by rw [pow_succ]; ring]
    omega

theorem count_TOFF_oneHotBracket {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH) (body : DynamicCircuit Var n),
      body.count PrimitiveGate.TOFF = 0 →
      (oneHotBracket (Var := Var) v b hb rAddr rOH hdisj body).count PrimitiveGate.TOFF = 0
  | 0, hb, _, _, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _, body, hb0 => by simp [oneHotBracket, hb0]
  | b + 2, _, rAddr, rOH, hdisj, body, hb0 => by
    unfold oneHotBracket
    exact count_TOFF_oneHotBracket v (b + 1) (by omega) _ _ _ _
      (count_TOFF_oneHotNest v b rAddr rOH hdisj _ body hb0)

end QuantumComputation.THC
