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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.CarryCmp
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecode

/-!
# Zero-Multiplication Shift-Only Restoring Triangular Decoder Circuit (`s ↦ (μ, ν)`)

Implements `triDecode` (`TriangularDecode.lean`) as a `0`-`TOFF` `DynamicCircuit` using our
bit-disjointness theorem `shift_add_triConst_eq_or`:
`Δ_j(ν) = (ν * 2^j) ||| triConst j` is loaded onto a clean `nS`-qubit register with **zero `T`
gates** (pure `X` and `CNOT` wire routing).

Each bit step `j` uses only `cmpLt` (`4 * nS` `T`), masked `andCompute`/`andUncompute` (`4 * nS`
`T`), and `gidneySub` (`4 * (nS - 1)` `T`) — total `12 * nS - 4` `T`, `0` `TOFF` per bit!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Pure Clifford Loader for `Δ_j(ν) = (ν * 2^j) ||| triConst j` -/

/-- Pure `X` circuit XORing the constant bits of `c` onto `rDelta` (`0` `T`, `0` `TOFF`). -/
def xorConstCirc {w n : ℕ} (r : QRegister w n) (c : ℕ) : Circuit n :=
  (List.finRange w).foldr (fun i acc ↦ if c.testBit i.val then Circuit.X (r i) ;;ᶜ acc else acc)
    .identity

theorem count_xorConstCirc {w n a : ℕ} (r : QRegister w n) (c : ℕ) (g : PrimitiveGate a)
    (hg : ∀ q : Wire n, (Circuit.X q).count g = 0) :
    (xorConstCirc r c).count g = 0 := by
  unfold xorConstCirc
  induction List.finRange w with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldr_cons]
    split_ifs <;> simp [hg, ih]

theorem ket_xorConstCirc_aux {w n : ℕ} (r : QRegister w n) (c : ℕ) :
    ∀ (is : List (Fin w)) (β : BitAssignment n),
      is.Nodup →
      (is.foldr (fun i acc ↦ if c.testBit i.val then Circuit.X (r i) ;;ᶜ acc else acc)
          .identity).eval.1 *ᵥ ket β =
        ket (fun q ↦ if ∃ i ∈ is, r i = q ∧ c.testBit i.val then β q + 1 else β q)
  | [], β, _ => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]
    simp
  | i :: is, β, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases hb : c.testBit i.val = true
    · simp only [hb, ↓reduceIte, eval_seq_mulVec, ket_X]
      rw [ket_xorConstCirc_aux r c is _ hnd.2]
      congr 1; funext q
      by_cases hq : q = r i
      · subst hq
        have hnot : ¬∃ j ∈ is, r j = r i ∧ c.testBit j.val := by
          rintro ⟨j, hj, heq, _⟩; exact hnd.1 (r.wires.injective heq ▸ hj)
        simp [hnot, hb, hnd.1]
      · have hne : ¬(r i = q) := Ne.symm hq
        simp [hq, hne]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ket_xorConstCirc_aux r c is β hnd.2]
      congr 1; funext q
      simp [hb]

/-- Pure `X`+`CNOT` circuit XORing `Δ_j(ν) = (ν * 2^j) ||| triConst j` onto `rDelta` (`0` `T`,
`0` `TOFF`), given `2 ^ (j + 1) ∣ regVal rNu β` and `regVal rDelta β = 0`. -/
def loadTriDeltaCirc {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister nS n)
    (hd : rNu.DisjointWires rDelta) : Circuit n :=
  xorConstCirc rDelta (triConst j) ;;ᶜ
    (List.finRange b).foldr
      (fun k acc ↦
        if h : j < k.val ∧ k.val + j < nS then
          Circuit.CNOT (rNu k) (rDelta ⟨k.val + j, h.2⟩) (hd.ne k ⟨k.val + j, h.2⟩) ;;ᶜ acc
        else acc)
      .identity

theorem count_loadTriDeltaCirc {b nS n a : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister nS n) (hd : rNu.DisjointWires rDelta)
    (g : PrimitiveGate a)
    (hgX : ∀ q : Wire n, (Circuit.X q).count g = 0)
    (hgC : ∀ (c t : Wire n) (hct : c ≠ t), (Circuit.CNOT c t hct).count g = 0) :
    (loadTriDeltaCirc j rNu rDelta hd).count g = 0 := by
  unfold loadTriDeltaCirc
  simp only [Circuit.count_seq, count_xorConstCirc rDelta _ g hgX, zero_add]
  have h : ∀ l : List (Fin b),
      (l.foldr (fun k acc ↦
        if h : j < k.val ∧ k.val + j < nS then
          Circuit.CNOT (rNu k) (rDelta ⟨k.val + j, h.2⟩) (hd.ne k ⟨k.val + j, h.2⟩) ;;ᶜ acc
        else acc) .identity).count g = 0 := by
    intro l; induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.foldr_cons]; split_ifs
      · simp only [Circuit.count_seq, ih, add_zero]; exact hgC _ _ _
      · exact ih
  exact h (List.finRange b)

theorem count_T_loadTriDeltaCirc {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister nS n) (hd : rNu.DisjointWires rDelta) :
    (loadTriDeltaCirc j rNu rDelta hd).count PrimitiveGate.T = 0 :=
  count_loadTriDeltaCirc j rNu rDelta hd PrimitiveGate.T (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem count_TOFF_loadTriDeltaCirc {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister nS n) (hd : rNu.DisjointWires rDelta) :
    (loadTriDeltaCirc j rNu rDelta hd).count PrimitiveGate.TOFF = 0 :=
  count_loadTriDeltaCirc j rNu rDelta hd PrimitiveGate.TOFF (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem ket_xorShiftNu_aux {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister nS n) (hd : rNu.DisjointWires rDelta) :
    ∀ (ks : List (Fin b)) (β : BitAssignment n),
      ks.Nodup →
      (ks.foldr (fun k acc ↦
          if h : j < k.val ∧ k.val + j < nS then
            Circuit.CNOT (rNu k) (rDelta ⟨k.val + j, h.2⟩) (hd.ne k ⟨k.val + j, h.2⟩) ;;ᶜ acc
          else acc) .identity).eval.1 *ᵥ ket β =
        ket (fun q ↦
          if h : ∃ k ∈ ks, ∃ hk : j < k.val ∧ k.val + j < nS, rDelta ⟨k.val + j, hk.2⟩ = q then
            let k := Classical.choose h
            β q + β (rNu k)
          else β q)
  | [], β, _ => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]
    simp
  | k :: ks, β, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases hk : j < k.val ∧ k.val + j < nS
    · rw [dite_eq_left hk, eval_seq_mulVec]
      rw [ket_CNOT (rNu k) (rDelta ⟨k.val + j, hk.2⟩) (hd.ne k ⟨k.val + j, hk.2⟩)]
      have hih := ket_xorShiftNu_aux j rNu rDelta hd ks
        (Function.update β (rDelta ⟨k.val + j, hk.2⟩) (β (rDelta ⟨k.val + j, hk.2⟩) + β (rNu k)))
        hnd.2
      rw [hih]
      refine congrArg ket (funext fun q ↦ ?_)
      have hnu_pres : ∀ k' : Fin b,
          Function.update β (rDelta ⟨k.val + j, hk.2⟩) (β (rDelta ⟨k.val + j, hk.2⟩) + β (rNu k))
            (rNu k') = β (rNu k') := fun k' ↦
        Function.update_of_ne (hd.ne k' ⟨k.val + j, hk.2⟩) ..
      by_cases hq : q = rDelta ⟨k.val + j, hk.2⟩
      · subst hq
        have hnot : ¬∃ k' ∈ ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
            rDelta ⟨k'.val + j, hk'.2⟩ = rDelta ⟨k.val + j, hk.2⟩ := by
          rintro ⟨k', hk', hk'b, heq⟩
          have hidx := congrArg Fin.val (rDelta.wires.injective heq)
          have hkeq : k' = k := Fin.ext (by dsimp at hidx; omega)
          exact hnd.1 (hkeq ▸ hk')
        have hex : ∃ k' ∈ k :: ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
            rDelta ⟨k'.val + j, hk'.2⟩ = rDelta ⟨k.val + j, hk.2⟩ :=
          ⟨k, List.mem_cons_self .., hk, rfl⟩
        rw [dif_neg hnot, dif_pos hex, Function.update_self]
        have hch : Classical.choose hex = k := by
          rcases Classical.choose_spec hex with ⟨hmem, _, heq⟩
          have hidx := congrArg Fin.val (rDelta.wires.injective heq)
          exact Fin.ext (by dsimp at hidx; omega)
        rw [hch]
      · by_cases h1 : ∃ k' ∈ ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
            rDelta ⟨k'.val + j, hk'.2⟩ = q
        · have h2 : ∃ k' ∈ k :: ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
              rDelta ⟨k'.val + j, hk'.2⟩ = q := by
            rcases h1 with ⟨k', hm, hb, heq⟩
            exact ⟨k', List.mem_cons_of_mem _ hm, hb, heq⟩
          rw [dif_pos h1, dif_pos h2]
          rcases Classical.choose_spec h1 with ⟨_, _, heq1⟩
          rcases Classical.choose_spec h2 with ⟨_, _, heq2⟩
          have hidx := congrArg Fin.val (rDelta.wires.injective (heq2.trans heq1.symm))
          have hch : Classical.choose h2 = Classical.choose h1 := Fin.ext (by dsimp at hidx; omega)
          rw [hch]; simp only [Function.update_of_ne hq, hnu_pres]
        · have h2 : ¬∃ k' ∈ k :: ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
              rDelta ⟨k'.val + j, hk'.2⟩ = q := by
            rintro ⟨k', hm, hb, heq⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hq heq.symm
            · exact h1 ⟨k', hm', hb, heq⟩
          rw [dif_neg h1, dif_neg h2, Function.update_of_ne hq]
    · rw [dite_eq_right hk]
      rw [ket_xorShiftNu_aux j rNu rDelta hd ks β hnd.2]
      refine congrArg ket (funext fun q ↦ ?_)
      have heqv : (∃ k' ∈ ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
            rDelta ⟨k'.val + j, hk'.2⟩ = q) ↔
          (∃ k' ∈ k :: ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
            rDelta ⟨k'.val + j, hk'.2⟩ = q) := by
        constructor
        · rintro ⟨k', hm, hb, heq⟩; exact ⟨k', List.mem_cons_of_mem _ hm, hb, heq⟩
        · rintro ⟨k', hm, hb, heq⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd hb hk
          · exact ⟨k', hm', hb, heq⟩
      by_cases h1 : ∃ k' ∈ ks, ∃ hk' : j < k'.val ∧ k'.val + j < nS,
          rDelta ⟨k'.val + j, hk'.2⟩ = q
      · have h2 := heqv.mp h1
        rw [dif_pos h1, dif_pos h2]
        have hch : Classical.choose h2 = Classical.choose h1 := by
          rcases Classical.choose_spec h1 with ⟨_, _, heq1⟩
          rcases Classical.choose_spec h2 with ⟨_, _, heq2⟩
          have hidx := congrArg Fin.val (rDelta.wires.injective (heq2.trans heq1.symm))
          exact Fin.ext (by dsimp at hidx; omega)
        rw [hch]
      · rw [dif_neg h1, dif_neg (mt heqv.mpr h1)]

/-- `loadTriDeltaCirc j` cleanly XORs `triConst j ||| (regVal rNu β * 2 ^ j)` onto `rDelta`
(leaving `rNu` untouched, using `0` `T` and `0` `TOFF`). -/
theorem ket_loadTriDeltaCirc {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister nS n) (hd : rNu.DisjointWires rDelta)
    (β : BitAssignment n)
    (hdiv : 2 ^ (j + 1) ∣ regVal rNu β) :
    (loadTriDeltaCirc j rNu rDelta hd).eval.1 *ᵥ ket β =
      ket (fun q ↦
        if hq : ∃ i : Fin nS, rDelta i = q then
          let i := Classical.choose hq
          β q + basisBits nS ⟨(regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS,
            Nat.mod_lt _ (by positivity)⟩ i
        else β q) := by
  unfold loadTriDeltaCirc
  rw [eval_seq_mulVec]
  unfold xorConstCirc
  rw [ket_xorConstCirc_aux rDelta (triConst j) (List.finRange nS) β (List.nodup_finRange nS),
    ket_xorShiftNu_aux j rNu rDelta hd (List.finRange b) _ (List.nodup_finRange b)]
  congr 1; funext q
  by_cases hq : ∃ i : Fin nS, rDelta i = q
  · rcases hq with ⟨i, rfl⟩
    have hex : ∃ i' : Fin nS, rDelta i' = rDelta i := ⟨i, rfl⟩
    have hch_i : Classical.choose hex = i := rDelta.wires.injective (Classical.choose_spec hex)
    rw [dif_pos hex, hch_i]
    have hconst_bit :
        (if ∃ i' ∈ List.finRange nS, rDelta i' = rDelta i ∧ (triConst j).testBit i'.val then
          β (rDelta i) + 1 else β (rDelta i)) =
        β (rDelta i) + ((triConst j).testBit i.val).toNat := by
      by_cases ht : (triConst j).testBit i.val = true
      · have : ∃ i' ∈ List.finRange nS, rDelta i' = rDelta i ∧ (triConst j).testBit i'.val :=
          ⟨i, List.mem_finRange i, rfl, ht⟩
        simp [this, ht]
      · have : ¬∃ i' ∈ List.finRange nS, rDelta i' = rDelta i ∧ (triConst j).testBit i'.val := by
          rintro ⟨i', _, heq, htb⟩
          have := rDelta.wires.injective heq; subst this; exact ht htb
        simp [this, ht]
    have hnu_bit : ∀ k : Fin b,
        (if ∃ i' ∈ List.finRange nS, rDelta i' = rNu k ∧ (triConst j).testBit i'.val then
          β (rNu k) + 1 else β (rNu k)) = β (rNu k) := by
      intro k
      have : ¬∃ i' ∈ List.finRange nS, rDelta i' = rNu k ∧ (triConst j).testBit i'.val := by
        rintro ⟨i', _, heq, _⟩; exact hd.ne k i' heq.symm
      rw [if_neg this]
    have hxor_eq :
        ((regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS).testBit i.val =
        ((regVal rNu β * 2 ^ j).testBit i.val != (triConst j).testBit i.val) := by
      rw [Nat.testBit_mod_two_pow]
      simp only [i.isLt, decide_true, Bool.true_and,
        shift_add_triConst_eq_or _ _ hdiv, Nat.testBit_or]
      -- Disjointness implies OR = XOR!
      by_cases hct : (triConst j).testBit i.val = true
      · have hlt : i.val < 2 * j + 1 := by
          by_contra hge; push Not at hge
          have h0 : (triConst j).testBit i.val = false := by
            apply Nat.testBit_lt_two_pow
            exact lt_of_lt_of_le (triConst_lt_pow j) (Nat.pow_le_pow_right (by decide) hge)
          rw [h0] at hct; cases hct
        rcases dvd_shift_of_dvd_succ (regVal rNu β) j hdiv with ⟨q0, hq0⟩
        have hs0 : (regVal rNu β * 2 ^ j).testBit i.val = false := by
          rw [hq0, show 2 ^ (2 * j + 1) * q0 = q0 <<< (2 * j + 1) by
            rw [Nat.shiftLeft_eq, mul_comm], Nat.testBit_shiftLeft]
          simp [show ¬(2 * j + 1 ≤ i.val) by omega]
        simp [hct, hs0]
      · simp [hct]
    -- Target bit `basisBits nS ⟨..., _⟩ i` equals `((val).testBit i.val).toNat : ZMod 2`
    have hbb : basisBits nS ⟨(regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS,
        Nat.mod_lt _ (by positivity)⟩ i =
        (((regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS).testBit i.val).toNat := by
      rw [basisBits_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hodd : ((regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS / 2 ^ i.val) % 2 = 1
      · simp [hodd]
      · have h0 : ((regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS / 2 ^ i.val) % 2 = 0 := by omega
        simp [h0]
    have htarget : basisBits nS ⟨(regVal rNu β * 2 ^ j + triConst j) % 2 ^ nS,
          Nat.mod_lt _ (by positivity)⟩ i =
        (((regVal rNu β * 2 ^ j).testBit i.val != (triConst j).testBit i.val).toNat : ZMod 2) :=
      hbb.trans (by rw [hxor_eq])
    simp only [htarget]
    by_cases hs : ∃ k ∈ List.finRange b, ∃ hk : j < k.val ∧ k.val + j < nS,
        rDelta ⟨k.val + j, hk.2⟩ = rDelta i
    · rw [dif_pos hs]
      rcases Classical.choose_spec hs with ⟨_, hk_spec, heq⟩
      have hidx : (Classical.choose hs).val + j = i.val := by
        simpa using congrArg Fin.val (rDelta.wires.injective heq)
      simp only [hconst_bit, hnu_bit]
      have hbit_nu : (regVal rNu β * 2 ^ j).testBit i.val =
          decide ((β (rNu (Classical.choose hs))).val = 1) := by
        rw [show regVal rNu β * 2 ^ j = regVal rNu β <<< j by rw [Nat.shiftLeft_eq],
          Nat.testBit_shiftLeft]
        simp only [show j ≤ i.val by omega, decide_true, Bool.true_and,
          show i.val - j = (Classical.choose hs).val by omega,
          Nat.testBit_eq_decide_div_mod_eq]
        rw [show regVal rNu β = bitsVal (fun m ↦ β (rNu m)) from rfl,
          ← basisBits_val_eq_div_mod (fun m ↦ β (rNu m))]
      rw [hbit_nu]
      generalize β (rDelta i) = xd; generalize β (rNu (Classical.choose hs)) = xk
      generalize (triConst j).testBit i.val = xc
      fin_cases xd <;> fin_cases xk <;> cases xc <;> decide
    · rw [dif_neg hs, hconst_bit]
      have hbit_nu : (regVal rNu β * 2 ^ j).testBit i.val = false := by
        rw [show regVal rNu β * 2 ^ j = regVal rNu β <<< j by rw [Nat.shiftLeft_eq],
          Nat.testBit_shiftLeft]
        by_cases hji : j ≤ i.val
        · simp only [hji, decide_true, Bool.true_and]
          by_cases hltb : i.val - j < b
          · by_cases hgt : j < i.val - j
            · exfalso; apply hs
              refine ⟨⟨i.val - j, hltb⟩, List.mem_finRange _,
                ⟨hgt, by rw [Nat.sub_add_cancel hji]; exact i.isLt⟩, ?_⟩
              have heq : (⟨i.val - j + j, by have := i.isLt; omega⟩ : Fin nS) = i :=
                Fin.ext (Nat.sub_add_cancel hji)
              exact congrArg rDelta.wires heq
            · push Not at hgt
              rcases hdiv with ⟨q0, hq0⟩
              have hd : (regVal rNu β / 2 ^ (i.val - j)) % 2 = 0 := by
                have h2 : 2 ^ (j + 1) = 2 ^ (i.val - j) * (2 * 2 ^ (j - (i.val - j))) := by
                  rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
                rw [hq0, h2, mul_assoc,
                  Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ (i.val - j)),
                  mul_assoc, Nat.mul_mod_right]
              rw [Nat.testBit_eq_decide_div_mod_eq, hd]; rfl
          · apply Nat.testBit_lt_two_pow
            exact lt_of_lt_of_le (regVal_lt rNu β) (Nat.pow_le_pow_right (by decide) (by omega))
        · simp [hji]
      rw [hbit_nu]; simp
  · rw [dif_neg hq]
    have hns : ¬∃ k ∈ List.finRange b, ∃ hk : j < k.val ∧ k.val + j < nS,
        rDelta ⟨k.val + j, hk.2⟩ = q := by
      rintro ⟨k, _, hk, heq⟩; exact hq ⟨⟨k.val + j, hk.2⟩, heq⟩
    have hnc : ¬∃ i' ∈ List.finRange nS, rDelta i' = q ∧ (triConst j).testBit i'.val := by
      rintro ⟨i', _, heq, _⟩; exact hq ⟨i', heq⟩
    rw [dif_neg hns, if_neg hnc]

/-! ## Section 2: Masked `andCompute` / `andUncompute` Fanout (`4 * w` `T`, `0` `TOFF`) -/

/-- Compute `rOut[i] = ctrl ∧ rIn[i]` for all `i : Fin w` using `4 * w` `T`, `0` `TOFF`. -/
def andMaskCompute {Var : Type} {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rIn rOut : QRegister w n)
    (hci : (QRegister.singleton ctrl).DisjointWires rIn)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hio : rIn.DisjointWires rOut) : DynamicCircuit Var n :=
  dseq <| List.ofFn fun i : Fin w ↦
    DynamicCircuit.andCompute (Var := Var) ctrl (rIn i) (rOut i)
      (hco.ne 0 i) (hio.ne i i)

/-- Uncompute `rOut[i] = ctrl ∧ rIn[i]` for all `i : Fin w` using `0` `T`, `0` `TOFF`. -/
def andMaskUncompute {Var : Type} {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rIn rOut : QRegister w n)
    (hci : (QRegister.singleton ctrl).DisjointWires rIn)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (hio : rIn.DisjointWires rOut) : DynamicCircuit Var n :=
  dseq <| (List.ofFn fun i : Fin w ↦
    DynamicCircuit.andUncompute v ctrl (rIn i) (rOut i) (hci.ne 0 i)).reverse

theorem count_T_andMaskCompute {Var : Type} {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rIn rOut : QRegister w n) hci hco hio :
    (andMaskCompute (Var := Var) v ctrl rIn rOut hci hco hio).count PrimitiveGate.T = 4 * w := by
  unfold andMaskCompute
  rw [count_dseq]
  have : ∀ i : Fin w,
      (DynamicCircuit.andCompute (Var := Var) ctrl (rIn i) (rOut i)
        (hco.ne 0 i) (hio.ne i i)).count PrimitiveGate.T = 4 := fun i ↦ by
    simp [DynamicCircuit.andCompute, Circuit.andCompute, Circuit.inverseGate, Circuit.count]
  simp [List.map_ofFn, Function.comp_def, this]; omega

theorem count_TOFF_andMaskCompute {Var : Type} {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rIn rOut : QRegister w n) hci hco hio :
    (andMaskCompute (Var := Var) v ctrl rIn rOut hci hco hio).count PrimitiveGate.TOFF = 0 := by
  apply count_dseq_zero_of_forall
  intro p hp; rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  simp [DynamicCircuit.andCompute, Circuit.andCompute, Circuit.inverseGate, Circuit.count]

theorem count_T_andMaskUncompute {Var : Type} {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rIn rOut : QRegister w n) hci hco hio :
    (andMaskUncompute (Var := Var) v ctrl rIn rOut hci hco hio).count PrimitiveGate.T = 0 := by
  apply count_dseq_zero_of_forall
  intro p hp
  have hp' := List.mem_reverse.mp hp
  rcases List.mem_ofFn.mp hp' with ⟨i, rfl⟩
  simp [DynamicCircuit.andUncompute, Circuit.andUncomputeFixup]

theorem count_TOFF_andMaskUncompute {Var : Type} {w n : ℕ} (v : Var)
    (ctrl : Wire n) (rIn rOut : QRegister w n) hci hco hio :
    (andMaskUncompute (Var := Var) v ctrl rIn rOut hci hco hio).count PrimitiveGate.TOFF = 0 := by
  apply count_dseq_zero_of_forall
  intro p hp
  have hp' := List.mem_reverse.mp hp
  rcases List.mem_ofFn.mp hp' with ⟨i, rfl⟩
  simp [DynamicCircuit.andUncompute, Circuit.andUncomputeFixup]

/-! ## Section 3: Exact Bit-Sliced `triStepDyn` & `triDecodeDyn` (`0` `TOFF`) -/

/-- Number of low zero bits in `Δ_j(ν) = (ν * 2^j) + triConst j` when `2^(j+1) ∣ ν`. -/
def triLowZero (j : ℕ) : ℕ := j - 1

theorem pow_dvd_triConst (j : ℕ) : 2 ^ triLowZero j ∣ triConst j := by
  unfold triLowZero triConst
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : 2 ^ (2 * (k + 1)) = 2 * (2 ^ k * 2 ^ (k + 1)) := by
      have : 2 * (k + 1) = 1 + k + (k + 1) := by omega
      rw [this, pow_add, pow_add, pow_one, mul_assoc]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    rw [h1, h2, ← mul_add, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_add (dvd_mul_right _ _) (dvd_refl _)

theorem pow_dvd_triDelta (ν j : ℕ) (hν : 2 ^ (j + 1) ∣ ν) :
    2 ^ triLowZero j ∣ ν * 2 ^ j + triConst j := by
  apply dvd_add
  · exact dvd_trans (Nat.pow_dvd_pow 2 (by unfold triLowZero; omega))
      (dvd_shift_of_dvd_succ ν j hν)
  · exact pow_dvd_triConst j

/-- Exact slicing lemma: when `2^lo ∣ d`, `a < d ↔ a / 2^lo < d / 2^lo`. -/
theorem lt_iff_div_lt_of_dvd {a d lo : ℕ} (hd : 2 ^ lo ∣ d) :
    a < d ↔ a / 2 ^ lo < d / 2 ^ lo := by
  rcases hd with ⟨q, rfl⟩
  have hpos : 0 < 2 ^ lo := by positivity
  rw [Nat.mul_div_cancel_left q hpos, Nat.div_lt_iff_lt_mul hpos, mul_comm]

/-- Exact slicing lemma: when `2^lo ∣ d` and `d ≤ a`, `(a - d) / 2^lo = a / 2^lo - d / 2^lo`
and `(a - d) % 2^lo = a % 2^lo`. -/
theorem sub_div_mod_of_dvd {a d lo : ℕ} (hd : 2 ^ lo ∣ d) (hle : d ≤ a) :
    (a - d) / 2 ^ lo = a / 2 ^ lo - d / 2 ^ lo ∧ (a - d) % 2 ^ lo = a % 2 ^ lo := by
  rcases hd with ⟨q, rfl⟩
  have hpos : 0 < 2 ^ lo := by positivity
  have hq : q ≤ a / 2 ^ lo := by
    rw [Nat.le_div_iff_mul_le hpos]; linarith
  have hdiv : (a - 2 ^ lo * q) / 2 ^ lo = a / 2 ^ lo - q := by
    have ha : a = (a - 2 ^ lo * q) + 2 ^ lo * q := by omega
    conv_rhs => rw [ha, Nat.add_mul_div_left _ _ hpos, Nat.add_sub_cancel]
  have hmod : (a - 2 ^ lo * q) % 2 ^ lo = a % 2 ^ lo := by
    have ha : a = (a - 2 ^ lo * q) + 2 ^ lo * q := by omega
    conv_rhs => rw [ha, Nat.add_mul_mod_self_left]
  exact ⟨by rw [Nat.mul_div_cancel_left q hpos, hdiv], hmod⟩

/-- High slice `r[lo .. lo + w - 1]` of a register `r : QRegister nS n`. -/
def sliceReg {nS n : ℕ} (r : QRegister nS n) (lo w : ℕ) (h : lo + w ≤ nS) : QRegister w n :=
  { wires := ⟨fun i ↦ r ⟨lo + i.val, by omega⟩,
      fun x y heq ↦ Fin.ext (by
        have := congrArg Fin.val (r.wires.injective heq); dsimp at this; omega)⟩ }

/-- Total `T` count of the bit-sliced `triDecodeDyn` (forward only):
`∑_{j=0}^{b-1} (12 * (nS - triLowZero j) - 4)` (`0` `TOFF`). -/
def triDecodeTCost (b nS : ℕ) : ℕ :=
  (List.range b).foldr (fun j acc ↦ (12 * (nS - triLowZero j) - 4) + acc) 0

/-- Pure Clifford loader for the bit-sliced trial step `Δ_j(ν) / 2^lo` (`0` `T`, `0` `TOFF`). -/
def loadTriStepC {b nS n : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister (nS - triLowZero j) n)
    (h_nd : rNu.DisjointWires rDelta) : Circuit n :=
  xorConstCirc rDelta (triConst j / 2 ^ triLowZero j) ;;ᶜ
    (List.finRange b).foldr
      (fun k acc ↦
        if h : j < k.val ∧ k.val + j - triLowZero j < nS - triLowZero j then
          Circuit.CNOT (rNu k) (rDelta ⟨k.val + j - triLowZero j, h.2⟩)
            (h_nd.ne k ⟨k.val + j - triLowZero j, h.2⟩) ;;ᶜ acc
        else acc)
      .identity

theorem count_loadTriStepC {b nS n a : ℕ} (j : ℕ)
    (rNu : QRegister b n) (rDelta : QRegister (nS - triLowZero j) n)
    (h_nd : rNu.DisjointWires rDelta) (g : PrimitiveGate a)
    (hgX : ∀ q : Wire n, (Circuit.X q).count g = 0)
    (hgC : ∀ (c t : Wire n) (hct : c ≠ t), (Circuit.CNOT c t hct).count g = 0) :
    (loadTriStepC j rNu rDelta h_nd).count g = 0 := by
  unfold loadTriStepC
  simp only [Circuit.count_seq, count_xorConstCirc rDelta _ g hgX, zero_add]
  have h : ∀ l : List (Fin b),
      (l.foldr (fun k acc ↦
        if h : j < k.val ∧ k.val + j - triLowZero j < nS - triLowZero j then
          Circuit.CNOT (rNu k) (rDelta ⟨k.val + j - triLowZero j, h.2⟩)
            (h_nd.ne k ⟨k.val + j - triLowZero j, h.2⟩) ;;ᶜ acc
        else acc) .identity).count g = 0 := by
    intro l; induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.foldr_cons]; split_ifs
      · simp only [Circuit.count_seq, ih, add_zero]; exact hgC _ _ _
      · exact ih
  exact h (List.finRange b)

/-- Single bit-sliced restoring step `j` (`12 * nEff - 4` `T`, `0` `TOFF`).
Uses `rRem` (width `nS`), `rNu` (width `b`), `rDelta` (width `nEff = nS - lo`), `rMask` (`nEff`),
`rAnc` (`nEff`), and `flag` (`1` wire = `rNu j`). -/
def triStepDyn {Var : Type} {b nS n : ℕ} (v : Var) (j : ℕ) (hj : j < b)
    (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    (h_rn : rRem.DisjointWires rNu)
    (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask)
    (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta)
    (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc)
    (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc)
    (h_ma : rMask.DisjointWires rAnc) : DynamicCircuit Var n :=
  let lo := triLowZero j
  let nEff := nS - lo
  let flag := rNu ⟨j, hj⟩
  let rRemHi := sliceReg rRem lo nEff (by omega)
  let rSubAnc : QRegister (nEff - 1) n :=
    { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
        fun x y h ↦ Fin.ext (by
          have := congrArg Fin.val (rAnc.wires.injective h); exact this)⟩ }
  let loadC : Circuit n := loadTriStepC j rNu rDelta h_nd
  have h_d_rhi : rDelta.DisjointWires rRemHi := by
    rw [QRegister.disjoint_iff]; intro i m; exact (h_rd.ne ⟨lo + m.val, by omega⟩ i).symm
  have h_d_anc : rDelta.DisjointWires rAnc := h_da
  have h_d_f : rDelta.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]
    exact (h_nd.ne ⟨j, hj⟩ i).symm
  have h_rhi_anc : rRemHi.DisjointWires rAnc := by
    rw [QRegister.disjoint_iff]; intro m i; exact h_ra.ne ⟨lo + m.val, by omega⟩ i
  have h_rhi_f : rRemHi.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro m i; rw [QRegister.singleton_apply]
    exact h_rn.ne ⟨lo + m.val, by omega⟩ ⟨j, hj⟩
  have h_anc_f : rAnc.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]
    exact (h_na.ne ⟨j, hj⟩ i).symm
  have h_f_d : (QRegister.singleton flag).DisjointWires rDelta :=
    QRegister.disjoint_comm.mp h_d_f
  have h_f_m : (QRegister.singleton flag).DisjointWires rMask := by
    rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]
    exact h_nm.ne ⟨j, hj⟩ m
  have h_m_rhi : rMask.DisjointWires rRemHi := by
    rw [QRegister.disjoint_iff]; intro i m; exact (h_rm.ne ⟨lo + m.val, by omega⟩ i).symm
  have h_m_sa : rMask.DisjointWires rSubAnc := by
    rw [QRegister.disjoint_iff]; intro i m; exact h_ma.ne i ⟨m.val, by omega⟩
  have h_rhi_sa : rRemHi.DisjointWires rSubAnc := by
    rw [QRegister.disjoint_iff]; intro m i; exact h_ra.ne ⟨lo + m.val, by omega⟩ ⟨i.val, by omega⟩
  match hn : nEff with
  | 0 => absurd hle_nS (by omega)
  | m + 1 =>
    let rMask' : QRegister (m + 1) n :=
      { wires := ⟨fun i ↦ rMask ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rMask.wires.injective h); exact this)⟩ }
    let rRemHi' : QRegister (m + 1) n :=
      { wires := ⟨fun i ↦ rRemHi ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rRemHi.wires.injective h); exact this)⟩ }
    let rSubAnc' : QRegister m n :=
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by
            have := congrArg Fin.val (rAnc.wires.injective h); exact this)⟩ }
    have h1 : rMask'.DisjointWires rRemHi' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_m_rhi.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have h2 : rMask'.DisjointWires rSubAnc' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ma.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have h3 : rRemHi'.DisjointWires rSubAnc' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_rhi_anc.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    .seq (.circuit loadC)
      (.seq (cmpLt v nEff rRemHi rDelta rAnc flag
          h_d_rhi.symm h_rhi_anc h_rhi_f h_d_anc h_d_f h_anc_f)
        (.seq (.circuit (Circuit.X flag))
          (.seq (andMaskCompute v flag rDelta rMask h_f_d h_f_m h_dm)
            (.seq (gidneySub v m rMask' rRemHi' rSubAnc' h1 h2 h3)
              (.seq (andMaskUncompute v flag rDelta rMask h_f_d h_f_m h_dm)
                (.circuit loadC))))))

end QuantumComputation.THC
