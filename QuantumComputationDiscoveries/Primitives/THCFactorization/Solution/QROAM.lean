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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.ArithmeticExtras

/-!
# Low-`T`, `0`-`TOFF` QROM, One-Hot Decoder, Phase Oracle, and SelectSwap QROAM

Implements the exact `0`-`TOFF` lookup primitives used by THC `PREPARE` and `SELECT`:
- `cnotFanout` / `czFanout`: pure Clifford (`0` `T`, `0` `TOFF`) bitmask XOR / phase-kick fanout.
- `unaryIterCtrl` / `unaryIter`: recursive monomial unary iteration (`k = 1`, `4 * (K - 1)` `T`,
  `0` `TOFF`) parameterized by any Clifford leaf emitter (`cnotFanout` for QROM, `czFanout` for
  phase oracles).
- `oneHotCompute` / `oneHotUncompute`: in-place binary one-hot decoder (`4 * (2^b - 2)` `T` forward,
  `0` `T` uncompute, `0` extra ancillas, `0` `TOFF`).
- `phaseOracle`: `oneHot` + `unaryIterCZ` (`4 * (2^ru - 2 + ⌈K / 2^ru⌉ - 1)` `T`, `0` `TOFF`).
- `cswapSelectTree`: `jonesCSWAP` routing tree (`4 * (2^r - 1) * w` `T`, `0` `TOFF`, `1` ancilla).
- `measureBatch` early-release helper for uncomputing `SelectSwap` trash registers with zero
  `Stage 2†` overhead.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Pure Clifford Fanouts (`cnotFanout` & `czFanout`) -/

/-- Pure `CNOT` circuit XORing `val` onto `rOut` controlled on `ctrl` (`0` `T`, `0` `TOFF`). -/
def cnotFanout {w n : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) : Circuit n :=
  (List.finRange w).foldr
    (fun i acc ↦ if val.testBit i.val then Circuit.CNOT ctrl (rOut i) (hco.ne 0 i) ;;ᶜ acc else acc)
    .identity

/-- Pure `X` circuit XORing constant `val` onto `rOut` (`0` `T`, `0` `TOFF`). -/
def xorBitsCirc {w n : ℕ} (rOut : QRegister w n) (val : ℕ) : Circuit n :=
  (List.finRange w).foldr
    (fun i acc ↦ if val.testBit i.val then Circuit.X (rOut i) ;;ᶜ acc else acc)
    .identity

/-- Pure Clifford `CZ` gate `H t · CNOT c t · H t` (`0` `T`, `0` `TOFF`). -/
def czGate {n : ℕ} (c t : Wire n) (hct : c ≠ t) : Circuit n :=
  Circuit.H t ;;ᶜ Circuit.CNOT c t hct ;;ᶜ Circuit.H t

/-- Pure Clifford `CZ` fanout applying `(-1)^{β ctrl · ⟨val, β|_rOut⟩}` (`0` `T`, `0` `TOFF`). -/
def czFanout {w n : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) : Circuit n :=
  (List.finRange w).foldr
    (fun i acc ↦ if val.testBit i.val then czGate ctrl (rOut i) (hco.ne 0 i) ;;ᶜ acc else acc)
    .identity

/-- Pure Clifford `Z` fanout applying `(-1)^{⟨val, β|_rOut⟩}` (`0` `T`, `0` `TOFF`). -/
def zFanout {w n : ℕ} (rOut : QRegister w n) (val : ℕ) : Circuit n :=
  (List.finRange w).foldr
    (fun i acc ↦ if val.testBit i.val then Circuit.Z (rOut i) ;;ᶜ acc else acc)
    .identity

@[simp]
theorem count_czGate {n a : ℕ} (c t : Wire n) (hct : c ≠ t) (g : PrimitiveGate a)
    (hgH : ∀ q : Wire n, (Circuit.H q).count g = 0)
    (hgC : ∀ (x y : Wire n) (h : x ≠ y), (Circuit.CNOT x y h).count g = 0) :
    (czGate c t hct).count g = 0 := by
  simp [czGate, hgH, hgC]

theorem count_cnotFanout {w n a : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) (g : PrimitiveGate a)
    (hgC : ∀ (x y : Wire n) (h : x ≠ y), (Circuit.CNOT x y h).count g = 0) :
    (cnotFanout ctrl rOut hco val).count g = 0 := by
  unfold cnotFanout
  have h : ∀ l : List (Fin w),
      (l.foldr (fun i acc ↦
        if val.testBit i.val then Circuit.CNOT ctrl (rOut i) (hco.ne 0 i) ;;ᶜ acc else acc)
        .identity).count g = 0 := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons]; split_ifs
      · simp only [Circuit.count_seq, ih, add_zero]
        exact hgC _ _ _
      · exact ih
  exact h (List.finRange w)

theorem count_xorBitsCirc {w n a : ℕ} (rOut : QRegister w n) (val : ℕ) (g : PrimitiveGate a)
    (hgX : ∀ q : Wire n, (Circuit.X q).count g = 0) :
    (xorBitsCirc rOut val).count g = 0 := by
  unfold xorBitsCirc
  have h : ∀ l : List (Fin w),
      (l.foldr (fun i acc ↦
        if val.testBit i.val then Circuit.X (rOut i) ;;ᶜ acc else acc)
        .identity).count g = 0 := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons]; split_ifs
      · simp only [Circuit.count_seq, hgX, zero_add, ih]
      · exact ih
  exact h (List.finRange w)

theorem count_czFanout {w n a : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) (g : PrimitiveGate a)
    (hgH : ∀ q : Wire n, (Circuit.H q).count g = 0)
    (hgC : ∀ (x y : Wire n) (h : x ≠ y), (Circuit.CNOT x y h).count g = 0) :
    (czFanout ctrl rOut hco val).count g = 0 := by
  unfold czFanout
  have h : ∀ l : List (Fin w),
      (l.foldr (fun i acc ↦
        if val.testBit i.val then czGate ctrl (rOut i) (hco.ne 0 i) ;;ᶜ acc else acc)
        .identity).count g = 0 := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons]; split_ifs
      · simp only [Circuit.count_seq, ih, add_zero]; exact count_czGate _ _ _ g hgH hgC
      · exact ih
  exact h (List.finRange w)

theorem count_zFanout {w n a : ℕ} (rOut : QRegister w n) (val : ℕ) (g : PrimitiveGate a)
    (hgZ : ∀ q : Wire n, (Circuit.Z q).count g = 0) :
    (zFanout rOut val).count g = 0 := by
  unfold zFanout
  have h : ∀ l : List (Fin w),
      (l.foldr (fun i acc ↦
        if val.testBit i.val then Circuit.Z (rOut i) ;;ᶜ acc else acc)
        .identity).count g = 0 := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons]; split_ifs
      · simp only [Circuit.count_seq, hgZ, zero_add, ih]
      · exact ih
  exact h (List.finRange w)

theorem ket_czGate {n : ℕ} (c t : Wire n) (hct : c ≠ t) (β : BitAssignment n) :
    (czGate c t hct).eval.1 *ᵥ ket β =
      ((-1 : ℂ) ^ (β c * β t).val) • ket β := by
  have hsq : (√(1 / 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hsq_r : ((√(1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hsq2 : (√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← sq]; exact hsq
  have hu00 : Function.update (Function.update β t 0) t 0 = Function.update β t 0 := by
    rw [Function.update_idem]
  have hu01 : Function.update (Function.update β t 0) t 1 = Function.update β t 1 := by
    rw [Function.update_idem]
  have hu10 : Function.update (Function.update β t 1) t 0 = Function.update β t 0 := by
    rw [Function.update_idem]
  have hu11 : Function.update (Function.update β t 1) t 1 = Function.update β t 1 := by
    rw [Function.update_idem]
  have hu000 : Function.update (Function.update (Function.update β t 0) t 0) t 1 =
      Function.update β t 1 := by simp only [Function.update_idem]
  have hu011 : Function.update (Function.update (Function.update β t 0) t 1) t 1 =
      Function.update β t 1 := by simp only [Function.update_idem]
  unfold czGate
  simp only [eval_seq_mulVec, ket_H, Matrix.mulVec_smul, Matrix.mulVec_add, ket_CNOT,
    Function.update_self, Function.update_of_ne hct, hu00, hu01, hu10, hu11, hu000, hu011,
    smul_add, smul_smul, one_ne_zero, ↓reduceIte, hsq2]
  rcases bit_cases (β c) with hc | hc <;> rcases bit_cases (β t) with ht | ht <;>
    simp only [hc, ht, zero_mul, mul_zero, mul_one, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, one_smul, neg_smul, add_zero, zero_add, one_add_one_zmod2,
      one_ne_zero, ↓reduceIte, Function.update_idem]
  · have hβ : Function.update β t 0 = β := by rw [← ht, Function.update_eq_self]
    simp only [hβ, hsq2, hsq, hsq_r]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      mul_neg, neg_mul, neg_neg, hsq2]; ring
  · have hβ : Function.update β t 1 = β := by rw [← ht, Function.update_eq_self]
    simp only [hβ, hsq2, hsq, hsq_r]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      mul_neg, neg_mul, neg_neg, hsq2]; ring
  · have hβ : Function.update β t 0 = β := by rw [← ht, Function.update_eq_self]
    simp only [hβ, hsq2, hsq, hsq_r]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      mul_neg, neg_mul, neg_neg, hsq2]; ring
  · have hβ : Function.update β t 1 = β := by rw [← ht, Function.update_eq_self]
    simp only [hβ, hsq2, hsq, hsq_r]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      mul_neg, neg_mul, neg_neg, hsq2]; ring

/-- XOR of `bitmask(val)` onto `rOut` on `β`, when `ctrl = 1`. -/
noncomputable def xorMaskBit {w n : ℕ} (rOut : QRegister w n) (val : ℕ) (β : BitAssignment n) :
    BitAssignment n :=
  fun q ↦
    if hq : ∃ i : Fin w, rOut i = q then
      let i := Classical.choose hq
      β q + ((val.testBit i.val).toNat : ZMod 2)
    else β q

theorem xorMaskBit_invol {w n : ℕ} (rOut : QRegister w n) (val : ℕ) (β : BitAssignment n) :
    xorMaskBit rOut val (xorMaskBit rOut val β) = β := by
  funext q
  unfold xorMaskBit
  by_cases hq : ∃ i : Fin w, rOut i = q
  · simp only [hq, ↓reduceDIte, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp only [hq, ↓reduceDIte]

/-- Parity inner product `⟨val, β|_rOut⟩ mod 2` as a `ℕ` sum. -/
def maskParity {w n : ℕ} (rOut : QRegister w n) (val : ℕ) (β : BitAssignment n) : ℕ :=
  ∑ i : Fin w, if val.testBit i.val then (β (rOut i)).val else 0

theorem ket_cnotFanout_aux {w n : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) :
    ∀ (is : List (Fin w)) (β : BitAssignment n), is.Nodup →
      (is.foldr (fun i acc ↦
          if val.testBit i.val then Circuit.CNOT ctrl (rOut i) (hco.ne 0 i) ;;ᶜ acc else acc)
          .identity).eval.1 *ᵥ ket β =
        ket (fun q ↦
          if ∃ i ∈ is, rOut i = q ∧ val.testBit i.val then β q + β ctrl else β q)
  | [], β, _ => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.not_mem_nil, false_and, exists_false, ↓reduceIte]
  | i :: is, β, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    have hcp : Function.update β (rOut i) (β (rOut i) + β ctrl) ctrl = β ctrl :=
      Function.update_of_ne (hco.ne 0 i) ..
    by_cases hb : val.testBit i.val = true
    · simp only [hb, ↓reduceIte, eval_seq_mulVec]
      rw [ket_CNOT ctrl (rOut i) (hco.ne 0 i) β]
      have hih := ket_cnotFanout_aux ctrl rOut hco val is
        (Function.update β (rOut i) (β (rOut i) + β ctrl)) hnd.2
      rw [hih]
      refine congrArg ket (funext fun q ↦ ?_)
      by_cases hq : q = rOut i
      · subst hq
        have hnot : ¬∃ j ∈ is, rOut j = rOut i ∧ val.testBit j.val := by
          rintro ⟨j, hj, heq, _⟩; exact hnd.1 (rOut.wires.injective heq ▸ hj)
        simp [hnot, hb, hnd.1]
      · have hne : ¬(rOut i = q) := Ne.symm hq
        simp [hq, hne, hcp]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ket_cnotFanout_aux ctrl rOut hco val is β hnd.2]
      congr 1; funext q; simp [hb]

theorem ket_cnotFanout {w n : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) (β : BitAssignment n) :
    (cnotFanout ctrl rOut hco val).eval.1 *ᵥ ket β =
      ket (if β ctrl = 1 then xorMaskBit rOut val β else β) := by
  unfold cnotFanout
  rw [ket_cnotFanout_aux ctrl rOut hco val (List.finRange w) β (List.nodup_finRange w)]
  congr 1; funext q
  rcases bit_cases (β ctrl) with hc | hc
  · simp [hc]
  · simp only [hc, ↓reduceIte, xorMaskBit]
    by_cases hq : ∃ i : Fin w, rOut i = q
    · rcases hq with ⟨i, rfl⟩
      have hex : ∃ i' : Fin w, rOut i' = rOut i := ⟨i, rfl⟩
      have hch : Classical.choose hex = i := rOut.wires.injective (Classical.choose_spec hex)
      rw [dif_pos hex, hch]
      by_cases ht : val.testBit i.val = true
      · have : ∃ i' ∈ List.finRange w, rOut i' = rOut i ∧ val.testBit i'.val :=
          ⟨i, List.mem_finRange i, rfl, ht⟩
        simp [this, ht]
      · have : ¬∃ i' ∈ List.finRange w, rOut i' = rOut i ∧ val.testBit i'.val := by
          rintro ⟨i', _, heq, htb⟩; exact ht ((rOut.wires.injective heq) ▸ htb)
        simp [this, ht]
    · have : ¬∃ i' ∈ List.finRange w, rOut i' = q ∧ val.testBit i'.val := by
        rintro ⟨i', _, heq, _⟩; exact hq ⟨i', heq⟩
      rw [if_neg this, dif_neg hq]

theorem ket_xorBitsCirc_aux {w n : ℕ} (rOut : QRegister w n) (val : ℕ) :
    ∀ (is : List (Fin w)) (β : BitAssignment n), is.Nodup →
      (is.foldr (fun i acc ↦
          if val.testBit i.val then Circuit.X (rOut i) ;;ᶜ acc else acc)
          .identity).eval.1 *ᵥ ket β =
        ket (fun q ↦
          if ∃ i ∈ is, rOut i = q ∧ val.testBit i.val then β q + 1 else β q)
  | [], β, _ => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.not_mem_nil, false_and, exists_false, ↓reduceIte]
  | i :: is, β, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases hb : val.testBit i.val = true
    · simp only [hb, ↓reduceIte, eval_seq_mulVec, ket_X]
      rw [ket_xorBitsCirc_aux rOut val is _ hnd.2]
      congr 1; funext q
      by_cases hq : q = rOut i
      · subst hq
        have hnot : ¬∃ j ∈ is, rOut j = rOut i ∧ val.testBit j.val := by
          rintro ⟨j, hj, heq, _⟩; exact hnd.1 (rOut.wires.injective heq ▸ hj)
        simp [hnot, hb, hnd.1]
      · have hne : ¬(rOut i = q) := Ne.symm hq
        simp [hq, hne]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ket_xorBitsCirc_aux rOut val is β hnd.2]
      congr 1; funext q; simp [hb]

theorem ket_xorBitsCirc {w n : ℕ} (rOut : QRegister w n) (val : ℕ) (β : BitAssignment n) :
    (xorBitsCirc rOut val).eval.1 *ᵥ ket β = ket (xorMaskBit rOut val β) := by
  unfold xorBitsCirc
  rw [ket_xorBitsCirc_aux rOut val (List.finRange w) β (List.nodup_finRange w)]
  congr 1; funext q
  unfold xorMaskBit
  by_cases hq : ∃ i : Fin w, rOut i = q
  · rcases hq with ⟨i, rfl⟩
    have hex : ∃ i' : Fin w, rOut i' = rOut i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := rOut.wires.injective (Classical.choose_spec hex)
    rw [dif_pos hex, hch]
    by_cases ht : val.testBit i.val = true
    · have : ∃ i' ∈ List.finRange w, rOut i' = rOut i ∧ val.testBit i'.val :=
        ⟨i, List.mem_finRange i, rfl, ht⟩
      simp [this, ht]
    · have : ¬∃ i' ∈ List.finRange w, rOut i' = rOut i ∧ val.testBit i'.val := by
        rintro ⟨i', _, heq, htb⟩; exact ht ((rOut.wires.injective heq) ▸ htb)
      simp [this, ht]
  · have : ¬∃ i' ∈ List.finRange w, rOut i' = q ∧ val.testBit i'.val := by
      rintro ⟨i', _, heq, _⟩; exact hq ⟨i', heq⟩
    rw [if_neg this, dif_neg hq]

theorem ket_czFanout_aux {w n : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) :
    ∀ (is : List (Fin w)) (β : BitAssignment n),
      (is.foldr (fun i acc ↦
          if val.testBit i.val then czGate ctrl (rOut i) (hco.ne 0 i) ;;ᶜ acc else acc)
          .identity).eval.1 *ᵥ ket β =
        ((-1 : ℂ) ^ ((is.map fun i ↦
          if val.testBit i.val then (β ctrl * β (rOut i)).val else 0).sum)) • ket β
  | [], β => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.map_nil, List.sum_nil, pow_zero, one_smul]
  | i :: is, β => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, pow_add]
    by_cases hb : val.testBit i.val = true
    · simp only [hb, ↓reduceIte, eval_seq_mulVec]
      rw [ket_czGate ctrl (rOut i) (hco.ne 0 i) β, Matrix.mulVec_smul]
      have hih := ket_czFanout_aux ctrl rOut hco val is β
      exact (congrArg (fun v ↦ ((-1 : ℂ) ^ (β ctrl * β (rOut i)).val) • v) hih).trans
        (by rw [smul_smul, mul_comm])
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
      exact ket_czFanout_aux ctrl rOut hco val is β

theorem ket_czFanout {w n : ℕ} (ctrl : Wire n) (rOut : QRegister w n)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut) (val : ℕ) (β : BitAssignment n) :
    (czFanout ctrl rOut hco val).eval.1 *ᵥ ket β =
      ((-1 : ℂ) ^ (if β ctrl = 1 then maskParity rOut val β else 0)) • ket β := by
  unfold czFanout
  rw [ket_czFanout_aux ctrl rOut hco val (List.finRange w) β]
  congr 2
  have hsum :
      ((List.finRange w).map fun i ↦
        if val.testBit i.val then (β ctrl * β (rOut i)).val else 0).sum =
      ∑ i : Fin w, if val.testBit i.val then (β ctrl * β (rOut i)).val else 0 := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  rcases bit_cases (β ctrl) with hc | hc <;> simp [hc, maskParity]

theorem ket_zFanout_aux {w n : ℕ} (rOut : QRegister w n) (val : ℕ) :
    ∀ (is : List (Fin w)) (β : BitAssignment n),
      (is.foldr (fun i acc ↦
          if val.testBit i.val then Circuit.Z (rOut i) ;;ᶜ acc else acc)
          .identity).eval.1 *ᵥ ket β =
        ((-1 : ℂ) ^ ((is.map fun i ↦
          if val.testBit i.val then (β (rOut i)).val else 0).sum)) • ket β
  | [], β => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.map_nil, List.sum_nil, pow_zero, one_smul]
  | i :: is, β => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, pow_add]
    by_cases hb : val.testBit i.val = true
    · simp only [hb, ↓reduceIte, eval_seq_mulVec, ket_Z, Matrix.mulVec_smul]
      rw [ket_zFanout_aux rOut val is β, smul_smul]
      rcases bit_cases (β (rOut i)) with h | h <;> simp [h, mul_comm, ZMod.val_one]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
      exact ket_zFanout_aux rOut val is β

theorem ket_zFanout {w n : ℕ} (rOut : QRegister w n) (val : ℕ) (β : BitAssignment n) :
    (zFanout rOut val).eval.1 *ᵥ ket β =
      ((-1 : ℂ) ^ maskParity rOut val β) • ket β := by
  unfold zFanout
  rw [ket_zFanout_aux rOut val (List.finRange w) β]
  congr 2

/-! ## Section 2: Recursive Monomial Unary Iteration (`4 * (K - 1)` `T`, `0` `TOFF`) -/

/-- Exact recursive `ctrl`-controlled unary iteration over `rAddr : QRegister b n` and table
`tbl : ℕ → ℕ` on range `[lo, lo + len)`.
Uses `4 * (len - 1)` `T` gates (`0` `TOFF`) when `len ≥ 1`, and `b` clean ancillas.
Wait: `leaf` emits the Clifford action for a single entry `tbl idx` controlled on wire `c`. -/
def unaryIterCtrl {Var : Type} {n : ℕ} (v : Var)
    (leaf : (c : Wire n) → (val : ℕ) → Circuit n) :
    ∀ (b : ℕ) (ctrl : Wire n) (rAddr rAnc : QRegister b n)
      (lo len : ℕ) (_hlen : 0 < len) (_hbound : len ≤ 2 ^ b),
      (QRegister.singleton ctrl).DisjointWires rAddr →
      (QRegister.singleton ctrl).DisjointWires rAnc →
      rAddr.DisjointWires rAnc →
      (tbl : ℕ → ℕ) → DynamicCircuit Var n
  | 0, ctrl, _, _, lo, _, _, _, _, _, _, tbl =>
    .circuit (leaf ctrl (tbl lo))
  | b + 1, ctrl, rAddr, rAnc, lo, len, hlen, hbound, hca, hcan, haa, tbl =>
    let msb := rAddr ⟨b, Nat.lt_succ_self b⟩
    let anc0 := rAnc 0
    let rLo : QRegister b n :=
      { wires := ⟨fun i ↦ rAddr ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self b)⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rAddr.wires.injective h); exact this)⟩ }
    let rALo := tailReg rAnc
    have hcaLo : (QRegister.singleton ctrl).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact hca.ne i ⟨j.val, by omega⟩
    have hcanLo : (QRegister.singleton ctrl).DisjointWires rALo :=
      tailReg_disjoint_right hcan
    have haaLo : rLo.DisjointWires rALo := by
      rw [QRegister.disjoint_iff]; intro i j; rw [tailReg_apply]
      exact haa.ne ⟨i.val, by omega⟩ j.succ
    if hle : len ≤ 2 ^ b then
      unaryIterCtrl v leaf b ctrl rLo rALo lo len hlen hle hcaLo hcanLo haaLo tbl
    else
      let lenHi := len - 2 ^ b
      have hlenLo : 0 < 2 ^ b := by positivity
      have hlenHi : 0 < lenHi := by omega
      have hhiBound : lenHi ≤ 2 ^ b := by rw [pow_succ] at hbound; omega
      have hcm : ctrl ≠ msb := hca.ne 0 ⟨b, by omega⟩
      have hca0 : ctrl ≠ anc0 := hcan.ne 0 0
      have hma0 : msb ≠ anc0 := haa.ne ⟨b, by omega⟩ 0
      have ha0_lo : (QRegister.singleton anc0).DisjointWires rLo := by
        rw [QRegister.disjoint_iff]; intro i j
        rw [QRegister.singleton_apply]; exact (haa.ne ⟨j.val, by omega⟩ 0).symm
      have ha0_al : (QRegister.singleton anc0).DisjointWires rALo :=
        QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
      .seq (.circuit (Circuit.X msb))
        (.seq (DynamicCircuit.andCompute (Var := Var) ctrl msb anc0 hca0 hma0)
          (.seq (unaryIterCtrl v leaf b anc0 rLo rALo lo (2 ^ b) hlenLo le_rfl
              ha0_lo ha0_al haaLo tbl)
            (.seq (.circuit (Circuit.CNOT ctrl anc0 hca0))
              (.seq (unaryIterCtrl v leaf b anc0 rLo rALo (lo + 2 ^ b) lenHi hlenHi hhiBound
                  ha0_lo ha0_al haaLo tbl)
                (.seq (.circuit (Circuit.CNOT ctrl anc0 hca0))
                  (.seq (DynamicCircuit.andUncompute v ctrl msb anc0 hcm)
                    (.circuit (Circuit.X msb))))))))

theorem count_T_unaryIterCtrl {Var : Type} {n : ℕ} (v : Var)
    (leaf : Wire n → ℕ → Circuit n)
    (hT : ∀ c val, (leaf c val).count PrimitiveGate.T = 0) :
    ∀ b ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl,
      (unaryIterCtrl (Var := Var) v leaf b ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl).count
        PrimitiveGate.T = 4 * (len - 1)
  | 0, ctrl, _, _, lo, len, hlen, hbound, _, _, _, tbl => by
    have : len = 1 := by simp at hbound; omega
    subst this; simp [unaryIterCtrl, hT]
  | b + 1, ctrl, rAddr, rAnc, lo, len, hlen, hbound, hca, hcan, haa, tbl => by
    unfold unaryIterCtrl
    dsimp only
    split_ifs with hle
    · exact count_T_unaryIterCtrl v leaf hT b ctrl _ (tailReg rAnc) lo len hlen hle _ _ _ tbl
    · simp only [DynamicCircuit.count,
        count_T_unaryIterCtrl v leaf hT b,
        DynamicCircuit.andCompute, DynamicCircuit.andUncompute, Circuit.andCompute,
        Circuit.andUncomputeFixup]
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      have hlen_gt : 2 ^ b < len := Nat.lt_of_not_ge hle
      simp [Circuit.inverseGate]
      omega

theorem count_TOFF_unaryIterCtrl {Var : Type} {n : ℕ} (v : Var)
    (leaf : Wire n → ℕ → Circuit n)
    (hF : ∀ c val, (leaf c val).count PrimitiveGate.TOFF = 0) :
    ∀ b ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl,
      (unaryIterCtrl (Var := Var) v leaf b ctrl rAddr rAnc lo len hlen hbound hca hcan haa tbl).count
        PrimitiveGate.TOFF = 0
  | 0, ctrl, _, _, lo, _, _, _, _, _, _, tbl => by
    simp [unaryIterCtrl, hF]
  | b + 1, ctrl, rAddr, rAnc, lo, len, hlen, hbound, hca, hcan, haa, tbl => by
    unfold unaryIterCtrl
    dsimp only
    split_ifs with hle
    · exact count_TOFF_unaryIterCtrl v leaf hF b ctrl _ (tailReg rAnc) lo len hlen hle _ _ _ tbl
    · simp only [DynamicCircuit.count,
        count_TOFF_unaryIterCtrl v leaf hF b,
        DynamicCircuit.andCompute, DynamicCircuit.andUncompute, Circuit.andCompute,
        Circuit.andUncomputeFixup]
      simp [Circuit.inverseGate, Circuit.count]

/-! ## Section 3: In-Place Binary One-Hot Decoder (`4 * (2^b - 2)` `T`, `0` `T` uncompute) -/

/-- Compute `rOH[j] = [regVal rAddr = j]` for `b ≥ 1`, given `rOH` initialized to `|0⟩`.
Uses `4 * (2^b - 2)` `T` gates, `0` `TOFF`, and **zero** extra ancillas. -/
def oneHotCompute {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (_hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n),
      rAddr.DisjointWires rOH → DynamicCircuit Var n
  | 0, hb, _, _, _ => absurd hb (by decide)
  | 1, _, rAddr, rOH, hdisj =>
    let a0 := rAddr 0
    let o0 := rOH ⟨0, by decide⟩
    let o1 := rOH ⟨1, by decide⟩
    .seq (.circuit (Circuit.X o0))
      (.seq (.circuit (Circuit.CNOT a0 o0 (hdisj.ne 0 ⟨0, by decide⟩)))
        (.circuit (Circuit.CNOT a0 o1 (hdisj.ne 0 ⟨1, by decide⟩))))
  | b + 2, _, rAddr, rOH, hdisj =>
    let half := 2 ^ (b + 1)
    have hpow : 2 ^ (b + 2) = half * 2 := pow_succ 2 (b + 1)
    let msb := rAddr ⟨b + 1, by omega⟩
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
    let fanout := dseq <| List.ofFn fun j : Fin half ↦
      let oj := rOH ⟨j.val, by have := j.isLt; omega⟩
      let ohj := rOH ⟨half + j.val, by have := j.isLt; omega⟩
      have h1 : oj ≠ ohj := rOH.wires.injective.ne (by
        intro h; have hv : j.val = half + j.val := congrArg Fin.val h; omega)
      have h2 : msb ≠ ohj := hdisj.ne ⟨b + 1, by omega⟩ ⟨half + j.val, by have := j.isLt; omega⟩
      .seq (DynamicCircuit.andCompute (Var := Var) oj msb ohj h1 h2)
        (.circuit (Circuit.CNOT ohj oj h1.symm))
    .seq (oneHotCompute v (b + 1) (by omega) rLo rOHLo hdLo) fanout

/-- Exact `0`-`T`, `0`-`TOFF` measurement-based uncomputation of `oneHotCompute`. -/
def oneHotUncompute {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (_hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n),
      rAddr.DisjointWires rOH → DynamicCircuit Var n
  | 0, hb, _, _, _ => absurd hb (by decide)
  | 1, _, rAddr, rOH, hdisj =>
    let a0 := rAddr 0
    let o0 := rOH ⟨0, by decide⟩
    let o1 := rOH ⟨1, by decide⟩
    .seq (.circuit (Circuit.CNOT a0 o1 (hdisj.ne 0 ⟨1, by decide⟩)))
      (.seq (.circuit (Circuit.CNOT a0 o0 (hdisj.ne 0 ⟨0, by decide⟩)))
        (.circuit (Circuit.X o0)))
  | b + 2, _, rAddr, rOH, hdisj =>
    let half := 2 ^ (b + 1)
    have hpow : 2 ^ (b + 2) = half * 2 := pow_succ 2 (b + 1)
    let msb := rAddr ⟨b + 1, by omega⟩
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
    let fanoutInv := dseq <| (List.ofFn fun j : Fin half ↦
      let oj := rOH ⟨j.val, by have := j.isLt; omega⟩
      let ohj := rOH ⟨half + j.val, by have := j.isLt; omega⟩
      have h1 : oj ≠ msb := (hdisj.ne ⟨b + 1, by omega⟩ ⟨j.val, by have := j.isLt; omega⟩).symm
      have h2 : oj ≠ ohj := rOH.wires.injective.ne (by
        intro h; have hv : j.val = half + j.val := congrArg Fin.val h; omega)
      have h3 : msb ≠ ohj := hdisj.ne ⟨b + 1, by omega⟩ ⟨half + j.val, by have := j.isLt; omega⟩
      .seq (.circuit (Circuit.CNOT ohj oj h2.symm))
        (DynamicCircuit.andUncompute v oj msb ohj h1)).reverse
    .seq fanoutInv (oneHotUncompute v (b + 1) (by omega) rLo rOHLo hdLo)

theorem count_T_oneHotCompute {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH),
      (oneHotCompute (Var := Var) v b hb rAddr rOH hdisj).count PrimitiveGate.T =
        4 * (2 ^ b - 2)
  | 0, hb, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _ => by simp [oneHotCompute]
  | b + 2, _, rAddr, rOH, hdisj => by
    unfold oneHotCompute
    simp only [DynamicCircuit.count, count_T_oneHotCompute v (b + 1) (by omega)]
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    have hfan : (dseq <| List.ofFn fun j : Fin (2 ^ (b + 1)) ↦
        DynamicCircuit.seq (DynamicCircuit.andCompute (Var := Var)
          (rOH ⟨j.val, by have := j.isLt; omega⟩)
          (rAddr ⟨b + 1, by omega⟩)
          (rOH ⟨2 ^ (b + 1) + j.val, by have := j.isLt; omega⟩)
          (rOH.wires.injective.ne (by
            intro h; have hv : j.val = 2 ^ (b + 1) + j.val := congrArg Fin.val h; omega))
          (hdisj.ne ⟨b + 1, by omega⟩
            ⟨2 ^ (b + 1) + j.val, by have := j.isLt; omega⟩))
          (.circuit (Circuit.CNOT
            (rOH ⟨2 ^ (b + 1) + j.val, by have := j.isLt; omega⟩)
            (rOH ⟨j.val, by have := j.isLt; omega⟩)
            (rOH.wires.injective.ne (by
              intro h; have hv : 2 ^ (b + 1) + j.val = j.val := congrArg Fin.val h; omega))))).count PrimitiveGate.T =
        4 * 2 ^ (b + 1) := by
      rw [count_dseq]
      simp [List.map_ofFn, Function.comp_def, DynamicCircuit.andCompute, Circuit.andCompute,
        Circuit.inverseGate]
      ring
    rw [hfan, show (2 ^ (b + 2) : ℕ) = 2 * 2 ^ (b + 1) by rw [pow_succ]; ring]
    have hpos : 2 ≤ 2 ^ (b + 1) := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; rw [pow_succ]; omega
    omega

theorem count_TOFF_oneHotCompute {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH),
      (oneHotCompute (Var := Var) v b hb rAddr rOH hdisj).count PrimitiveGate.TOFF = 0
  | 0, hb, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _ => by simp [oneHotCompute]
  | b + 2, _, rAddr, rOH, hdisj => by
    unfold oneHotCompute
    simp only [DynamicCircuit.count, count_TOFF_oneHotCompute v (b + 1) (by omega), zero_add]
    apply count_dseq_zero_of_forall
    intro p hp; rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
    simp [DynamicCircuit.andCompute, Circuit.andCompute, Circuit.inverseGate, Circuit.count]

theorem count_T_oneHotUncompute {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH),
      (oneHotUncompute (Var := Var) v b hb rAddr rOH hdisj).count PrimitiveGate.T = 0
  | 0, hb, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _ => by simp [oneHotUncompute]
  | b + 2, _, rAddr, rOH, hdisj => by
    unfold oneHotUncompute
    simp only [DynamicCircuit.count, count_T_oneHotUncompute v (b + 1) (by omega), add_zero]
    apply count_dseq_zero_of_forall
    intro p hp; rcases List.mem_ofFn.mp (List.mem_reverse.mp hp) with ⟨j, rfl⟩
    simp [DynamicCircuit.andUncompute, Circuit.andUncomputeFixup]

theorem count_TOFF_oneHotUncompute {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH),
      (oneHotUncompute (Var := Var) v b hb rAddr rOH hdisj).count PrimitiveGate.TOFF = 0
  | 0, hb, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _ => by simp [oneHotUncompute]
  | b + 2, _, rAddr, rOH, hdisj => by
    unfold oneHotUncompute
    simp only [DynamicCircuit.count, count_TOFF_oneHotUncompute v (b + 1) (by omega), add_zero]
    apply count_dseq_zero_of_forall
    intro p hp; rcases List.mem_ofFn.mp (List.mem_reverse.mp hp) with ⟨j, rfl⟩
    simp [DynamicCircuit.andUncompute, Circuit.andUncomputeFixup]

/-! ## Section 4: `cswapSelectTree` (`4 * (2^r - 1) * w` `T`, `0` `TOFF`, `1` ancilla) -/

/-- Swap register `rA` and `rB` controlled on `ctrl`, using `4 * w` `T`, `0` `TOFF`, `1` anc. -/
def regCSWAP {Var : Type} {w n : ℕ} (v : Var) (ctrl : Wire n) (rA rB : QRegister w n)
    (anc : Wire n)
    (hca : (QRegister.singleton ctrl).DisjointWires rA)
    (hcb : (QRegister.singleton ctrl).DisjointWires rB)
    (hab : rA.DisjointWires rB)
    (hcan : ctrl ≠ anc)
    (haan : (QRegister.singleton anc).DisjointWires rA)
    (hban : (QRegister.singleton anc).DisjointWires rB) : DynamicCircuit Var n :=
  dseq <| List.ofFn fun i : Fin w ↦
    jonesCSWAP v ctrl (rA i) (rB i) anc
      (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
      hcan (haan.ne 0 i).symm (hban.ne 0 i).symm

theorem count_T_regCSWAP {Var : Type} {w n : ℕ} (v : Var) (ctrl : Wire n)
    (rA rB : QRegister w n) (anc : Wire n) hca hcb hab hcan haan hban :
    (regCSWAP (Var := Var) v ctrl rA rB anc hca hcb hab hcan haan hban).count PrimitiveGate.T =
      4 * w := by
  unfold regCSWAP; rw [count_dseq]
  have h1 : ∀ i : Fin w,
      (jonesCSWAP v ctrl (rA i) (rB i) anc (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
        hcan (haan.ne 0 i).symm (hban.ne 0 i).symm).count PrimitiveGate.T = 4 :=
    fun _ ↦ count_T_jonesCSWAP ..
  simp [List.map_ofFn, Function.comp_def, h1]; ring

theorem count_TOFF_regCSWAP {Var : Type} {w n : ℕ} (v : Var) (ctrl : Wire n)
    (rA rB : QRegister w n) (anc : Wire n) hca hcb hab hcan haan hban :
    (regCSWAP (Var := Var) v ctrl rA rB anc hca hcb hab hcan haan hban).count PrimitiveGate.TOFF =
      0 := by
  apply count_dseq_zero_of_forall
  intro p hp; rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  exact count_TOFF_jonesCSWAP ..

/-- Recursive `SelectSwap` Stage-2 routing tree: moves slot `regVal rSel` into slot `0`.
Uses `4 * (2^r - 1) * w` `T` gates, `0` `TOFF`, and a single clean ancilla `anc`. -/
def cswapSelectTree {Var : Type} {w n : ℕ} (v : Var) (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n),
      rSel.DisjointWires rBank →
      (QRegister.singleton anc).DisjointWires rSel →
      (QRegister.singleton anc).DisjointWires rBank →
      DynamicCircuit Var n
  | 0, _, _, _, _, _ => .circuit .identity
  | r + 1, rSel, rBank, hsb, has, hab =>
    let half := 2 ^ r
    have hpow : 2 ^ (r + 1) = half * 2 := pow_succ 2 r
    let msb := rSel ⟨r, by omega⟩
    let rLo : QRegister r n :=
      { wires := ⟨fun i ↦ rSel ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rSel.wires.injective h); exact this)⟩ }
    let rBankLo : QRegister (half * w) n :=
      { wires := ⟨fun i ↦ rBank ⟨i.val, by
            have := i.isLt; rw [hpow]; nlinarith⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rBank.wires.injective h); exact this)⟩ }
    have hlo_sb : rLo.DisjointWires rBankLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hsb.ne ⟨i.val, by omega⟩ ⟨j.val, by have := j.isLt; rw [hpow]; nlinarith⟩
    have hlo_as : (QRegister.singleton anc).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact has.ne i ⟨j.val, by omega⟩
    have hlo_ab : (QRegister.singleton anc).DisjointWires rBankLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hab.ne i ⟨j.val, by have := j.isLt; rw [hpow]; nlinarith⟩
    let layer := dseq <| List.ofFn fun j : Fin half ↦
      let rSlotA : QRegister w n :=
        { wires := ⟨fun b ↦ rBank ⟨j.val * w + b.val, by
              have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩,
            fun x y h ↦ Fin.ext (by
              have hv : j.val * w + x.val = j.val * w + y.val :=
                congrArg Fin.val (rBank.wires.injective h)
              omega)⟩ }
      let rSlotB : QRegister w n :=
        { wires := ⟨fun b ↦ rBank ⟨(half + j.val) * w + b.val, by
              have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩,
            fun x y h ↦ Fin.ext (by
              have hv : (half + j.val) * w + x.val = (half + j.val) * w + y.val :=
                congrArg Fin.val (rBank.wires.injective h)
              omega)⟩ }
      have hmA : (QRegister.singleton msb).DisjointWires rSlotA := by
        rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
        exact hsb.ne ⟨r, by omega⟩ ⟨j.val * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      have hmB : (QRegister.singleton msb).DisjointWires rSlotB := by
        rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
        exact hsb.ne ⟨r, by omega⟩ ⟨(half + j.val) * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      have hAB : rSlotA.DisjointWires rSlotB := by
        rw [QRegister.disjoint_iff]; intro a b
        exact rBank.wires.injective.ne (by
          intro h
          have hv : j.val * w + a.val = (half + j.val) * w + b.val := congrArg Fin.val h
          have ha := a.isLt; have hb := b.isLt; have hp : 0 < half := by positivity
          nlinarith)
      have hmAnc : msb ≠ anc := (has.ne 0 ⟨r, by omega⟩).symm
      have haA : (QRegister.singleton anc).DisjointWires rSlotA := by
        rw [QRegister.disjoint_iff]; intro i b
        exact hab.ne i ⟨j.val * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      have haB : (QRegister.singleton anc).DisjointWires rSlotB := by
        rw [QRegister.disjoint_iff]; intro i b
        exact hab.ne i ⟨(half + j.val) * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      regCSWAP v msb rSlotA rSlotB anc hmA hmB hAB hmAnc haA haB
    .seq layer (cswapSelectTree v anc r rLo rBankLo hlo_sb hlo_as hlo_ab)

theorem count_T_cswapSelectTree {Var : Type} {w n : ℕ} (v : Var) (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n)
      (hsb : rSel.DisjointWires rBank)
      (has : (QRegister.singleton anc).DisjointWires rSel)
      (hab : (QRegister.singleton anc).DisjointWires rBank),
      (cswapSelectTree (Var := Var) (w := w) v anc r rSel rBank hsb has hab).count
        PrimitiveGate.T = 4 * (2 ^ r - 1) * w
  | 0, _, _, _, _, _ => by simp [cswapSelectTree]
  | r + 1, rSel, rBank, hsb, has, hab => by
    unfold cswapSelectTree
    simp only [DynamicCircuit.count, count_T_cswapSelectTree v anc r, count_dseq,
      List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    trans (4 * 2 ^ r * w + 4 * (2 ^ r - 1) * w)
    · congr 1
      calc (∑ j : Fin (2 ^ r), _)
          = ∑ _j : Fin (2 ^ r), 4 * w :=
              Finset.sum_congr rfl fun j _ ↦ count_T_regCSWAP ..
        _ = 4 * 2 ^ r * w := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    · rw [pow_succ]; zify [hp, show 1 ≤ 2 ^ r * 2 by omega]; ring

theorem count_TOFF_cswapSelectTree {Var : Type} {w n : ℕ} (v : Var) (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n)
      (hsb : rSel.DisjointWires rBank)
      (has : (QRegister.singleton anc).DisjointWires rSel)
      (hab : (QRegister.singleton anc).DisjointWires rBank),
      (cswapSelectTree (Var := Var) (w := w) v anc r rSel rBank hsb has hab).count
        PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _ => by simp [cswapSelectTree]
  | r + 1, _, _, _, _, _ => by
    unfold cswapSelectTree
    simp only [DynamicCircuit.count, count_TOFF_cswapSelectTree v anc r, add_zero]
    apply count_dseq_zero_of_forall
    intro p hp; rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
    exact count_TOFF_regCSWAP ..

end QuantumComputation.THC
