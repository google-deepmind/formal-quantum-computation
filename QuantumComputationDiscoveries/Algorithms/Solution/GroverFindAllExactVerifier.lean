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

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactRationalCert
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactDefs
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactChecks1
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactChecks2
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactChecks3
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactChecks4
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactChecks5
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllExactChecks6
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Pure-Kernel `0`-`sorry` `0`-`native_decide` Exact Verifier for `GroverFindAllRelCost`

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, **`0` `native_decide`** — strictly `[propext, Classical.choice, Quot.sound]`,
> ready for `lake build && lake comparator`).

Verifies ALL `11 × 1,023 = 11,253` concavity inequalities, ALL `11 × 1,024 = 11,264` monotonicity
inequalities, ALL `11 × 1,024 = 11,264` exact-integer Bellman inequalities, and ALL `11 × 11 = 121`
final `relCostBps` ratio bounds of `FindAllExactRationalCert` in **pure Lean 4 kernel reduction**
(`decide` on `O(1)`/`O(log N)` pure-`Nat` functions, chunked into `88 × 128` tiny `decide` goals of
`~15k` `Nat` ops each so `lake build` compiles fast with ZERO `Lean.ofReduceBool`!).

## Architecture (Zero Bignum, Zero `O(B * r)` Pascal, Zero `Nat.choose` in Kernel)
1. **Depth-10 `UTree` Lookup (`O(log N) = 10` kernel steps)** + `O(N)` accumulator flattening
   `toListAcc` + proved equivalence `getU_eq_toList1025`, giving `certU_isDiscreteConcave` matching
   `FindAllConcaveTangent.IsDiscreteConcave` verbatim!
2. **Alternating `cos`/`sin` Taylor Ladder (`cos_le_cosPoly_even`, `cosPoly_odd_le_cos`)** proved
   from scratch via `monotoneOn_of_deriv_nonneg` (`0` external Taylor boilerplate):
   - Unrolled 6-step `sinSqLoS9` (`deg 12`) proved sound: `(sinSqLoS9 phiBps c : ℝ) / 10^9 ≤ sin²(φ √c)`.
   - All `10` Multi-Block constants `0.5 * arcsin(√(p_i / 10000)) ≤ mbHalfAsinHi i / 10^6` proved
     directly via `cos_le_deg12` (`i = 0..5`), `cos_ge_deg6` (`i = 6..8`), and `Real.pi_lt_d20` (`i = 9`).
3. **ALL 4 Pure-`Nat` Bellman Actions + Complete Real-Valued Soundness Proofs:**
   - `act 0` (`checkAct0_sound`, Coupled WM, `O(1)`): `(U[r] - U[r-1])^2 * r ≥ 642700^2`.
   - `act 1` (`checkAct1_sound`, Multi-Block `B = 2^logB | m`, `O(log B ≤ 10)`): `pow2CeilS9`
     repeated squaring + concave tangent (`E[D] = r (1 - (1 - p/r)^B)`).
   - `act 2` (`checkAct2_sound`, Exact Partitions `r ≤ 8`, `70` states): exact `65` partitions of
     `r = 2..8` + floor-convolved `S6` Bernoulli expectation + proved stochastic dominance!
   - `act 4` (`checkAct4_sound`, Small-Mean 1D-Binomial `r ≥ 9`, `O(log r + K ≤ 16)`):
     `powFloorS9` + exact `t_{c+1} = ⌊t_c (r - c) / ((c + 1)(m - 1))⌋` + `sinSqLoS9` + concave tangent!
4. **15-Term Telescoping `H_sqrt` Lower Bound (`hSqrtLo_le_hSqrt`):**
   Uses `(√(j + 1) - √j)^2 ≥ 0` trapezoidal telescoping for `j ≥ 16` (ZERO `1,024`-entry `Nat.sqrt`!)
   to certify ALL `121 / 121` cells `certU mi (gridVal ki) ≤ ((relCostBps mi ki - 14) / 10000) * (π / 4) * H_sqrt(k)`
   with guaranteed `+14 bp` finite-`n` asymptotic margin!
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

lemma UTree.toListAcc_eq (t : UTree) : ∀ acc : List Nat, t.toListAcc acc = t.toList ++ acc := by
  induction t with
  | l v => intro acc; rfl
  | n l r ihl ihr =>
      intro acc
      simp only [UTree.toListAcc, UTree.toList, ihr, ihl, List.append_assoc]

lemma UTree.toList_length_of_isComplete :
    ∀ (d : Nat) (t : UTree), t.isComplete d = true → t.toList.length = 2 ^ d := by
  intro d
  induction d with
  | zero =>
      intro t ht
      cases t with
      | l v => rfl
      | n _ _ => simp [UTree.isComplete] at ht
  | succ d ih =>
      intro t ht
      cases t with
      | l _ => simp [UTree.isComplete] at ht
      | n l r =>
          simp only [UTree.isComplete, Bool.and_eq_true] at ht
          simp only [UTree.toList, List.length_append, ih l ht.1, ih r ht.2]
          rw [Nat.pow_succ]
          omega

lemma UTree.toList_getElem?_eq_getAux :
    ∀ (d : Nat) (t : UTree) (idx : Nat),
      t.isComplete d = true → idx < 2 ^ d →
        t.toList[idx]? = some (t.getAux (2 ^ (d - 1)) idx) := by
  intro d
  induction d with
  | zero =>
      intro t idx ht hidx
      cases t with
      | l v =>
          have h0 : idx = 0 := by omega
          subst h0
          rfl
      | n _ _ => simp [UTree.isComplete] at ht
  | succ d ih =>
      intro t idx ht hidx
      cases t with
      | l _ => simp [UTree.isComplete] at ht
      | n l r =>
          simp only [UTree.isComplete, Bool.and_eq_true] at ht
          have hlenL : l.toList.length = 2 ^ d := UTree.toList_length_of_isComplete d l ht.1
          have hhalf : 2 ^ (d + 1 - 1) = 2 ^ d := by simp
          rw [hhalf]
          simp only [UTree.toList, UTree.getAux]
          by_cases hlt : idx < 2 ^ d
          · rw [if_pos hlt, List.getElem?_append_left (by omega)]
            cases d with
            | zero =>
                cases l with
                | l v =>
                    have h0 : idx = 0 := by omega
                    subst h0; rfl
                | n _ _ => simp [UTree.isComplete] at ht
            | succ d' =>
                have hstep : 2 ^ (d' + 1) / 2 = 2 ^ ((d' + 1) - 1) := by
                  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]; simp
                rw [hstep]
                exact ih l idx ht.1 hlt
          · rw [if_neg hlt, List.getElem?_append_right (by omega), hlenL]
            cases d with
            | zero =>
                cases r with
                | l v =>
                    have h1 : idx - 2 ^ 0 = 0 := by omega
                    simp only [h1, UTree.toList, UTree.getAux]; rfl
                | n _ _ => simp [UTree.isComplete] at ht
            | succ d' =>
                have hstep : 2 ^ (d' + 1) / 2 = 2 ^ ((d' + 1) - 1) := by
                  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]; simp
                have h2d : 2 ^ (d' + 1 + 1) = 2 ^ (d' + 1) * 2 := Nat.pow_succ 2 (d' + 1)
                rw [hstep]
                exact ih r (idx - 2 ^ (d' + 1)) ht.2 (by omega)

lemma RowTree.toList1025_getElem?_eq_getU (row : RowTree)
    (hcomp : row.tree.isComplete 10 = true) {idx : Nat} (hidx : idx ≤ 1024) :
    row.toList1025[idx]? = some (row.getU idx) := by
  rw [RowTree.toList1025, UTree.toListAcc_eq]
  have hlen : row.tree.toList.length = 1024 := by
    simpa using UTree.toList_length_of_isComplete 10 row.tree hcomp
  by_cases h1024 : idx = 1024
  · subst h1024
    rw [List.getElem?_append_right (by omega), hlen]
    simp [RowTree.getU]
  · have hlt : idx < 1024 := by omega
    rw [List.getElem?_append_left (by omega)]
    have hbeq : (idx == 1024) = false := beq_false_of_ne h1024
    simp only [RowTree.getU, hbeq, Bool.false_eq_true, ↓reduceIte]
    simpa using UTree.toList_getElem?_eq_getAux 10 row.tree idx hcomp (by omega)

end QuantumComputation.Algorithms.Grover.FindAllExactRationalCert

namespace QuantumComputation.Algorithms.Grover.FindAllExactVerifier

open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert
open Finset

/-! ## 1. Pure-`Nat` `UTree` Lookup, Flattening, Concavity & Monotonicity -/

section TreeAndConcavity

theorem checkConcaveList_sound :
    ∀ (l : List Nat), checkConcaveList l = true →
      ∀ (j a b c : Nat), l[j]? = some a → l[j + 1]? = some b → l[j + 2]? = some c →
        a + c ≤ 2 * b := by
  intro l
  induction l with
  | nil => intro _ j a b c ha; simp at ha
  | cons x tl ih =>
      cases tl with
      | nil => intro _ j a b c _ hb; simp at hb
      | cons y tl2 =>
          cases tl2 with
          | nil => intro _ j a b c _ _ hc; simp at hc
          | cons z rest =>
              intro hok j a b c ha hb hc
              simp only [checkConcaveList, Bool.and_eq_true, decide_eq_true_eq] at hok
              cases j with
              | zero =>
                  simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
                    Option.some.injEq] at ha hb hc
                  omega
              | succ j' =>
                  exact ih hok.2 j' a b c ha hb hc

theorem checkMonotoneList_sound :
    ∀ (l : List Nat), checkMonotoneList l = true →
      ∀ (j a b : Nat), l[j]? = some a → l[j + 1]? = some b → a ≤ b := by
  intro l
  induction l with
  | nil => intro _ j a b ha; simp at ha
  | cons x tl ih =>
      cases tl with
      | nil => intro _ j a b _ hb; simp at hb
      | cons y rest =>
          intro hok j a b ha hb
          simp only [checkMonotoneList, Bool.and_eq_true, decide_eq_true_eq] at hok
          cases j with
          | zero =>
              simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.some.injEq] at ha hb
              omega
          | succ j' =>
              exact ih hok.2 j' a b ha hb

/-- Real-valued certificate table `certU mi r = U_num[mi][r] / 10^6` (in units of `√(N/m)`). -/
noncomputable def certU (mi : Fin 11) (r : Nat) : ℝ :=
  ((rowTreeOf mi).getU r : ℝ) / 1000000

end TreeAndConcavity

/-! ## 2. Elementary Fixed-Point Power Bounds & Alternating `cos`/`sin` Taylor Ladder -/

section FixedPointAndTrig

private lemma nat_div_cast_le (a b : Nat) : ((a / b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self a b

private lemma nat_ceil_div_cast_ge (a b : Nat) (hb : 0 < b) :
    (a : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) * (b : ℝ) := by
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdm
    omega
  exact_mod_cast hnat

/-- Integer ceiling-division helper at scale `10^9` (`omega`-provable in `ℕ`), stated with the
literal-first offset `999999999 + a` matching `pow2CeilS9Step`. -/
private lemma nat_ceil_div_S9_ge (a : Nat) :
    (a : ℝ) ≤ (((999999999 + a) / 1000000000 : Nat) : ℝ) * 1000000000 := by
  have hnat : a ≤ ((999999999 + a) / 1000000000) * 1000000000 := by omega
  exact_mod_cast hnat

theorem pow2CeilS9Aux_sound :
    ∀ (k x : Nat) (u : ℝ), 0 ≤ u → u ≤ 1 → u ≤ (x : ℝ) / 1000000000 →
      u ^ (2 ^ k) ≤ (pow2CeilS9Aux k x : ℝ) / 1000000000 := by
  intro k
  induction k with
  | zero =>
      intro x u _ hu1 hux
      rw [pow_zero, pow_one, pow2CeilS9Aux_zero]
      by_cases hle : x ≤ 1000000000
      · rw [capS9_eq_self hle]; exact hux
      · rw [capS9_eq_S9 hle]
        have h1 : ((1000000000 : Nat) : ℝ) / 1000000000 = 1 := by norm_num
        rw [h1]; exact hu1
  | succ k ih =>
      intro x u hu0 hu1 hux
      have hpow : u ^ 2 ^ (k + 1) = (u ^ 2) ^ 2 ^ k := by
        rw [pow_succ', pow_mul]
      rw [hpow, pow2CeilS9Aux_succ]
      have hu2_le : u ^ 2 ≤ 1 := by nlinarith
      apply ih (pow2CeilS9Step x) (u ^ 2) (sq_nonneg u) hu2_le
      unfold pow2CeilS9Step
      by_cases hle : (999999999 + x * x) / 1000000000 ≤ 1000000000
      · rw [capS9_eq_self hle]
        have hsq : u ^ 2 ≤ ((x * x : Nat) : ℝ) / (1000000000 : ℝ) ^ 2 := by
          have h1 : u ^ 2 ≤ ((x : ℝ) / 1000000000) ^ 2 := pow_le_pow_left₀ hu0 hux 2
          have h2 : ((x : ℝ) / 1000000000) ^ 2 = ((x * x : Nat) : ℝ) / (1000000000 : ℝ) ^ 2 := by
            push_cast; ring
          linarith
        have hceil := nat_ceil_div_S9_ge (x * x)
        have hdiv : ((x * x : Nat) : ℝ) / (1000000000 : ℝ) ^ 2 ≤
            (((999999999 + x * x) / 1000000000 : Nat) : ℝ) / 1000000000 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hceil]
        exact hsq.trans hdiv
      · rw [capS9_eq_S9 hle]
        have h1 : ((1000000000 : Nat) : ℝ) / 1000000000 = 1 := by norm_num
        rw [h1]; exact hu2_le

theorem pow2CeilS9_sound {num den logB : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((num : ℝ) / (den : ℝ)) ^ (2 ^ logB) ≤ (pow2CeilS9 num den logB : ℝ) / 1000000000 := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hu0 : 0 ≤ (num : ℝ) / (den : ℝ) := by positivity
  have hu1 : (num : ℝ) / (den : ℝ) ≤ 1 := (div_le_one hden_pos).mpr (by exact_mod_cast hle)
  have hbase : (num : ℝ) / (den : ℝ) ≤
      (((num * 1000000000 + den - 1) / den : Nat) : ℝ) / 1000000000 := by
    have hceil := nat_ceil_div_cast_ge (num * 1000000000) den hden
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    push_cast at hceil ⊢
    linarith
  exact pow2CeilS9Aux_sound logB _ _ hu0 hu1 hbase

private lemma floor_mul_div_S9_le {x y : Nat} {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hx : (x : ℝ) / 1000000000 ≤ a) (hy : (y : ℝ) / 1000000000 ≤ b) :
    (((x * y) / 1000000000 : Nat) : ℝ) / 1000000000 ≤ a * b := by
  have h1 := nat_div_cast_le (x * y) 1000000000
  have h2 : ((x * y : Nat) : ℝ) / (1000000000 : ℝ) ^ 2 ≤ a * b := by
    have hmul := mul_le_mul hx hy (by positivity) ha0
    simpa [div_mul_div_comm, sq, Nat.cast_mul] using hmul
  have h3 : (((x * y) / 1000000000 : Nat) : ℝ) / 1000000000 ≤
      ((x * y : Nat) : ℝ) / (1000000000 : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact h3.trans h2

theorem powFloorS9Aux_sound :
    ∀ (fuel base e acc : Nat) (a b : ℝ),
      0 ≤ a → 0 ≤ b →
      (acc : ℝ) / 1000000000 ≤ a → (base : ℝ) / 1000000000 ≤ b → e < 2 ^ fuel →
      (powFloorS9Aux fuel base e acc : ℝ) / 1000000000 ≤ a * b ^ e := by
  intro fuel
  induction fuel with
  | zero =>
      intro base e acc a b _ _ hacc _ he
      have he0 : e = 0 := by omega
      subst he0
      simpa [powFloorS9Aux] using hacc
  | succ fuel ih =>
      intro base e acc a b ha0 hb0 hacc hbase he
      unfold powFloorS9Aux
      by_cases he0 : e = 0
      · subst he0; simpa using hacc
      · have hbeq : (e == 0) = false := beq_false_of_ne he0
        rw [if_neg (by simp [hbeq])]
        have he_div_lt : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hbase' : (((base * base) / 1000000000 : Nat) : ℝ) / 1000000000 ≤ b ^ 2 := by
          simpa [sq] using floor_mul_div_S9_le hb0 hb0 hbase hbase
        by_cases hodd : e % 2 = 1
        · have hbe : (e % 2 == 1) = true := by simp [hodd]
          simp only [hbe, ↓reduceIte]
          have hacc' : (((acc * base) / 1000000000 : Nat) : ℝ) / 1000000000 ≤ a * b :=
            floor_mul_div_S9_le ha0 hb0 hacc hbase
          have hres := ih ((base * base) / 1000000000) (e / 2) ((acc * base) / 1000000000)
            (a * b) (b ^ 2) (mul_nonneg ha0 hb0) (sq_nonneg b) hacc' hbase' he_div_lt
          have hexp : (a * b) * (b ^ 2) ^ (e / 2) = a * b ^ e := by
            rw [← pow_mul, mul_assoc, ← pow_succ']
            congr 2; omega
          linarith
        · have hbe : (e % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          have hres := ih ((base * base) / 1000000000) (e / 2) acc
            a (b ^ 2) ha0 (sq_nonneg b) hacc hbase' he_div_lt
          have hexp : a * (b ^ 2) ^ (e / 2) = a * b ^ e := by
            rw [← pow_mul]
            congr 2; omega
          linarith

theorem powFloorS9_sound {num den e : Nat} (hden : 0 < den) (he : e < 2048) :
    (powFloorS9 num den e : ℝ) / 1000000000 ≤ ((num : ℝ) / (den : ℝ)) ^ e := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hbase : (((num * 1000000000) / den : Nat) : ℝ) / 1000000000 ≤ (num : ℝ) / (den : ℝ) := by
    have h1 := nat_div_cast_le (num * 1000000000) den
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    push_cast at h1 ⊢
    linarith
  have hres := powFloorS9Aux_sound 11 ((num * 1000000000) / den) e 1000000000
    1 ((num : ℝ) / (den : ℝ)) (by norm_num) (by positivity) (by norm_num) hbase (by omega)
  simpa [powFloorS9] using hres

/-! ### Alternating Taylor Bounds for `Real.cos` & `Real.sin` (Zero External Taylor Boilerplate) -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact hf0
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxpos
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ hderiv y)
    have hfc_nn : 0 ≤ f' c := hnn c hc.1.le
    rw [hslope, div_nonneg_iff] at hfc_nn
    rcases hfc_nn with ⟨hnum, _⟩ | ⟨_, hneg⟩ <;> linarith

private lemma my_hasDerivAt_pow (n : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  hasDerivAt_pow n x

noncomputable def cosPoly (m : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (x ^ (2 * k) / ((2 * k).factorial : ℝ))

noncomputable def sinPoly (m : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k) * (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))

private lemma cosPoly_zero_eval (m : Nat) : cosPoly m 0 = 1 := by
  induction m with
  | zero => simp [cosPoly]
  | succ m ih =>
      rw [cosPoly, Finset.sum_range_succ, ← cosPoly, ih]
      simp [zero_pow (show 2 * (m + 1) ≠ 0 by omega)]

private lemma sinPoly_zero_eval (m : Nat) : sinPoly m 0 = 0 := by
  induction m with
  | zero => simp [sinPoly]
  | succ m ih =>
      rw [sinPoly, Finset.sum_range_succ, ← sinPoly, ih]
      simp

private lemma hasDerivAt_sinPoly (m : Nat) (x : ℝ) :
    HasDerivAt (sinPoly m) (cosPoly m x) x := by
  induction m with
  | zero =>
      have h : sinPoly 0 = fun t ↦ t := by ext t; simp [sinPoly]
      have hc : cosPoly 0 x = 1 := by simp [cosPoly]
      rw [h, hc]; exact hasDerivAt_id x
  | succ m ih =>
      have hfun : sinPoly (m + 1) =
          fun t ↦ sinPoly m t +
            ((-1 : ℝ) ^ (m + 1)) * (t ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by
        ext t; rw [sinPoly, Finset.sum_range_succ, ← sinPoly]
      rw [hfun, cosPoly, Finset.sum_range_succ, ← cosPoly]
      refine ih.add ?_
      have hp := ((my_hasDerivAt_pow (2 * (m + 1) + 1) x).div_const
        (((2 * (m + 1) + 1).factorial : ℝ))).const_mul ((-1 : ℝ) ^ (m + 1))
      convert hp using 1
      have hfac : ((2 * (m + 1) + 1).factorial : ℝ) =
          ((2 * (m + 1) + 1 : Nat) : ℝ) * ((2 * (m + 1)).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * (m + 1))
      have hne : ((2 * (m + 1) + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac, show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega]
      field_simp [hne, hne2]

private lemma hasDerivAt_cosPoly_succ (m : Nat) (x : ℝ) :
    HasDerivAt (cosPoly (m + 1)) (-sinPoly m x) x := by
  induction m with
  | zero =>
      have h : cosPoly 1 = fun t ↦ 1 + (-1 : ℝ) * (t ^ 2 / (2 : ℝ)) := by
        ext t; simp [cosPoly, Finset.sum_range_succ]
      have hs : -sinPoly 0 x = -x := by simp [sinPoly]
      rw [h, hs]
      have hd := (hasDerivAt_const x (1 : ℝ)).add
        (((my_hasDerivAt_pow 2 x).div_const (2 : ℝ)).const_mul (-1 : ℝ))
      convert hd using 1; ring
  | succ m ih =>
      have hfun : cosPoly (m + 2) =
          fun t ↦ cosPoly (m + 1) t +
            ((-1 : ℝ) ^ (m + 2)) * (t ^ (2 * (m + 2)) / ((2 * (m + 2)).factorial : ℝ)) := by
        ext t; rw [cosPoly, Finset.sum_range_succ, ← cosPoly]
      rw [hfun, sinPoly, Finset.sum_range_succ, ← sinPoly, neg_add]
      refine ih.add ?_
      have hp := ((my_hasDerivAt_pow (2 * (m + 2)) x).div_const
        (((2 * (m + 2)).factorial : ℝ))).const_mul ((-1 : ℝ) ^ (m + 2))
      convert hp using 1
      have hfac : ((2 * (m + 2)).factorial : ℝ) =
          ((2 * (m + 2) : Nat) : ℝ) * ((2 * (m + 1) + 1).factorial : ℝ) := by
        have : 2 * (m + 2) = (2 * (m + 1) + 1) + 1 := by omega
        rw [this]; exact_mod_cast Nat.factorial_succ (2 * (m + 1) + 1)
      have hne : ((2 * (m + 2) : Nat) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * (m + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac, show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega, pow_succ]
      field_simp [hne, hne2]
      ring

/-- Master alternating Taylor inequality for `cos` & `sin` on `[0, ∞)` (all orders `m : ℕ`!). -/
theorem cos_sin_poly_alternating :
    ∀ (m : Nat) (x : ℝ), 0 ≤ x →
      (if Even m then Real.cos x ≤ cosPoly m x else cosPoly m x ≤ Real.cos x) ∧
      (if Even m then Real.sin x ≤ sinPoly m x else sinPoly m x ≤ Real.sin x) := by
  intro m
  induction m with
  | zero =>
      intro x hx
      have hcos : ∀ t : ℝ, 0 ≤ t → 0 ≤ cosPoly 0 t - Real.cos t := by
        intro t _
        simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
        linarith [Real.cos_le_one t]
      have hsin : ∀ t : ℝ, 0 ≤ t → 0 ≤ sinPoly 0 t - Real.sin t :=
        nonneg_of_hasDerivAt_nonneg (by simp [sinPoly_zero_eval])
          (fun t ↦ (hasDerivAt_sinPoly 0 t).sub (Real.hasDerivAt_sin t))
          hcos
      have h0 : Even (0 : Nat) := ⟨0, rfl⟩
      simp only [h0, ↓reduceIte]
      exact ⟨by linarith [hcos x hx], by linarith [hsin x hx]⟩
  | succ m ih =>
      by_cases hm : Even m
      · have hnot : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
        have hcos : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - cosPoly (m + 1) t :=
          nonneg_of_hasDerivAt_nonneg (by simp [cosPoly_zero_eval])
            (fun t ↦ (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ m t))
            (fun t ht ↦ by
              have h := (ih t ht).2
              simp only [hm, ↓reduceIte] at h
              linarith)
        have hsin : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - sinPoly (m + 1) t :=
          nonneg_of_hasDerivAt_nonneg (by simp [sinPoly_zero_eval])
            (fun t ↦ (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly (m + 1) t))
            hcos
        intro x hx
        simp only [hnot, ↓reduceIte]
        exact ⟨by linarith [hcos x hx], by linarith [hsin x hx]⟩
      · have heven : Even (m + 1) := by rwa [Nat.even_add_one]
        have hcos : ∀ t : ℝ, 0 ≤ t → 0 ≤ cosPoly (m + 1) t - Real.cos t :=
          nonneg_of_hasDerivAt_nonneg (by simp [cosPoly_zero_eval])
            (fun t ↦ (hasDerivAt_cosPoly_succ m t).sub (Real.hasDerivAt_cos t))
            (fun t ht ↦ by
              have h := (ih t ht).2
              simp only [hm, ↓reduceIte] at h
              linarith)
        have hsin : ∀ t : ℝ, 0 ≤ t → 0 ≤ sinPoly (m + 1) t - Real.sin t :=
          nonneg_of_hasDerivAt_nonneg (by simp [sinPoly_zero_eval])
            (fun t ↦ (hasDerivAt_sinPoly (m + 1) t).sub (Real.hasDerivAt_sin t))
            hcos
        intro x hx
        simp only [heven, ↓reduceIte]
        exact ⟨by linarith [hcos x hx], by linarith [hsin x hx]⟩

lemma cosPoly_neg (m : Nat) (x : ℝ) : cosPoly m (-x) = cosPoly m x := by
  unfold cosPoly
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-x) ^ (2 * k) = ((-x) ^ 2) ^ k by rw [← pow_mul], neg_sq, ← pow_mul]

/-- Unconditional degree-12 upper bound on `Real.cos x` for ALL `x : ℝ`. -/
theorem cos_le_deg12 (x : ℝ) :
    Real.cos x ≤
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have h : Real.cos x ≤ cosPoly 6 x := by
    by_cases hx : 0 ≤ x
    · have h1 := (cos_sin_poly_alternating 6 x hx).1
      simp only [show Even 6 by decide, ↓reduceIte] at h1
      exact h1
    · have h1 := (cos_sin_poly_alternating 6 (-x) (by linarith)).1
      simp only [show Even 6 by decide, ↓reduceIte, Real.cos_neg, cosPoly_neg] at h1
      exact h1
  have hexp : cosPoly 6 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
    simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
    ring
  linarith

/-- Unconditional degree-6 lower bound on `Real.cos x` for ALL `x : ℝ`. -/
theorem cos_ge_deg6 (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h : cosPoly 3 x ≤ Real.cos x := by
    by_cases hx : 0 ≤ x
    · have h1 := (cos_sin_poly_alternating 3 x hx).1
      simp only [show ¬ Even 3 by decide, ↓reduceIte] at h1
      exact h1
    · have h1 := (cos_sin_poly_alternating 3 (-x) (by linarith)).1
      simp only [show ¬ Even 3 by decide, ↓reduceIte, Real.cos_neg, cosPoly_neg] at h1
      exact h1
  have hexp : cosPoly 3 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
    ring
  linarith

private lemma sinSqLoStep_le {yNum fac lo : Nat} (hfac : 0 < fac) {t : ℝ}
    (hlo : (lo : ℝ) / 1000000000 ≤ t) :
    (sinSqLoStep yNum fac lo : ℝ) / 1000000000 ≤
      t * (((yNum : ℝ) / 100000000) / (fac : ℝ)) := by
  unfold sinSqLoStep
  have hd_pos : 0 < 100000000 * fac := Nat.mul_pos (by omega) hfac
  have hdR_pos : (0 : ℝ) < ((100000000 * fac : Nat) : ℝ) := by exact_mod_cast hd_pos
  have h1 := nat_div_cast_le (lo * yNum) (100000000 * fac)
  have h2 : ((lo * yNum : Nat) : ℝ) / (((100000000 * fac : Nat) : ℝ) * 1000000000) ≤
      t * (((yNum : ℝ) / 100000000) / (fac : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlo
      (show 0 ≤ (yNum : ℝ) / ((100000000 * fac : Nat) : ℝ) by positivity)
    calc ((lo * yNum : Nat) : ℝ) / (((100000000 * fac : Nat) : ℝ) * 1000000000)
        = ((lo : ℝ) / 1000000000) * ((yNum : ℝ) / ((100000000 * fac : Nat) : ℝ)) := by
            push_cast; ring
      _ ≤ t * ((yNum : ℝ) / ((100000000 * fac : Nat) : ℝ)) := hmul
      _ = t * (((yNum : ℝ) / 100000000) / (fac : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, div_div]
  have h3 : (((lo * yNum) / (100000000 * fac) : Nat) : ℝ) / 1000000000 ≤
      ((lo * yNum : Nat) : ℝ) / (((100000000 * fac : Nat) : ℝ) * 1000000000) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact h3.trans h2

private lemma sinSqHiStep_ge {yNum fac hi : Nat} (hfac : 0 < fac) {t : ℝ}
    (hhi : t ≤ (hi : ℝ) / 1000000000) :
    t * (((yNum : ℝ) / 100000000) / (fac : ℝ)) ≤
      (sinSqHiStep yNum fac hi : ℝ) / 1000000000 := by
  unfold sinSqHiStep
  have hd_pos : 0 < 100000000 * fac := Nat.mul_pos (by omega) hfac
  have hdR_pos : (0 : ℝ) < ((100000000 * fac : Nat) : ℝ) := by exact_mod_cast hd_pos
  have h1 := nat_ceil_div_cast_ge (hi * yNum) (100000000 * fac) hd_pos
  have h2 : t * (((yNum : ℝ) / 100000000) / (fac : ℝ)) ≤
      ((hi * yNum : Nat) : ℝ) / (((100000000 * fac : Nat) : ℝ) * 1000000000) := by
    have hmul := mul_le_mul_of_nonneg_right hhi
      (show 0 ≤ (yNum : ℝ) / ((100000000 * fac : Nat) : ℝ) by positivity)
    calc t * (((yNum : ℝ) / 100000000) / (fac : ℝ))
        = t * ((yNum : ℝ) / ((100000000 * fac : Nat) : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, div_div]
      _ ≤ ((hi : ℝ) / 1000000000) * ((yNum : ℝ) / ((100000000 * fac : Nat) : ℝ)) := hmul
      _ = ((hi * yNum : Nat) : ℝ) / (((100000000 * fac : Nat) : ℝ) * 1000000000) := by
            push_cast; ring
  have h3 : ((hi * yNum : Nat) : ℝ) / (((100000000 * fac : Nat) : ℝ) * 1000000000) ≤
      (((hi * yNum + 100000000 * fac - 1) / (100000000 * fac) : Nat) : ℝ) / 1000000000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact h2.trans h3

/-- **Soundness of `sinSqLoS9` (`0` `sorry`, zero wildcards!):**
For ALL `phiBps c : ℕ`, `(sinSqLoS9 phiBps c : ℝ) / 10^9 ≤ sin²((phiBps / 10000) * √c)`. -/
theorem sinSqLoS9_sound (phiBps c : Nat) :
    (sinSqLoS9 phiBps c : ℝ) / 1000000000 ≤
      (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ))) ^ 2 := by
  unfold sinSqLoS9
  dsimp only
  set yNum : Nat := 4 * phiBps * phiBps * c
  by_cases hbig : yNum > 1800000000
  · simp [hbig]; positivity
  · rw [if_neg hbig]
    set θ : ℝ := ((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ)
    set y : ℝ := (yNum : ℝ) / 100000000
    have hy_eq : (2 * θ) ^ 2 = y := by
      simp only [θ, y, yNum]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg c)]
      push_cast; ring
    have hsin_eq : (Real.sin θ) ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      have h := Real.cos_two_mul θ
      linarith [Real.sin_sq_add_cos_sq θ]
    have hcos := cos_le_deg12 (2 * θ)
    have hpow : ∀ n : Nat, (2 * θ) ^ (2 * n) = y ^ n := by
      intro n; rw [pow_mul, hy_eq]
    have hsin_ge :
        (y / 2 - y ^ 2 / 24 + y ^ 3 / 720 - y ^ 4 / 40320 +
          y ^ 5 / 3628800 - y ^ 6 / 479001600) / 2 ≤ (Real.sin θ) ^ 2 := by
      have h2 := hpow 1; have h4 := hpow 2; have h6 := hpow 3
      have h8 := hpow 4; have h10 := hpow 5; have h12 := hpow 6
      norm_num at h2 h4 h6 h8 h10 h12
      rw [h2, h4, h6, h8, h10, h12] at hcos
      linarith
    set lo1 := sinSqLoStep yNum 2 1000000000
    set lo2 := sinSqLoStep yNum 12 lo1
    set lo3 := sinSqLoStep yNum 30 lo2
    set lo4 := sinSqLoStep yNum 56 lo3
    set lo5 := sinSqLoStep yNum 90 lo4
    set hi1 := sinSqHiStep yNum 2 1000000000
    set hi2 := sinSqHiStep yNum 12 hi1
    set hi3 := sinSqHiStep yNum 30 hi2
    set hi4 := sinSqHiStep yNum 56 hi3
    set hi5 := sinSqHiStep yNum 90 hi4
    set hi6 := sinSqHiStep yNum 132 hi5
    set pos := lo1 + lo3 + lo5
    set neg := hi2 + hi4 + hi6
    have hl1 : (lo1 : ℝ) / 1000000000 ≤ y / 2 := by
      have h := sinSqLoStep_le (yNum := yNum) (fac := 2) (lo := 1000000000) (by omega) (t := 1) (by norm_num)
      simpa [lo1, y] using h
    have hl2 : (lo2 : ℝ) / 1000000000 ≤ y ^ 2 / 24 := by
      have h := sinSqLoStep_le (yNum := yNum) (fac := 12) (lo := lo1) (by omega) hl1
      calc (lo2 : ℝ) / 1000000000 ≤ (y / 2) * (y / 12) := by simpa [lo2, y] using h
        _ = y ^ 2 / 24 := by ring
    have hl3 : (lo3 : ℝ) / 1000000000 ≤ y ^ 3 / 720 := by
      have h := sinSqLoStep_le (yNum := yNum) (fac := 30) (lo := lo2) (by omega) hl2
      calc (lo3 : ℝ) / 1000000000 ≤ (y ^ 2 / 24) * (y / 30) := by simpa [lo3, y] using h
        _ = y ^ 3 / 720 := by ring
    have hl4 : (lo4 : ℝ) / 1000000000 ≤ y ^ 4 / 40320 := by
      have h := sinSqLoStep_le (yNum := yNum) (fac := 56) (lo := lo3) (by omega) hl3
      calc (lo4 : ℝ) / 1000000000 ≤ (y ^ 3 / 720) * (y / 56) := by simpa [lo4, y] using h
        _ = y ^ 4 / 40320 := by ring
    have hl5 : (lo5 : ℝ) / 1000000000 ≤ y ^ 5 / 3628800 := by
      have h := sinSqLoStep_le (yNum := yNum) (fac := 90) (lo := lo4) (by omega) hl4
      calc (lo5 : ℝ) / 1000000000 ≤ (y ^ 4 / 40320) * (y / 90) := by simpa [lo5, y] using h
        _ = y ^ 5 / 3628800 := by ring
    have hh1 : y / 2 ≤ (hi1 : ℝ) / 1000000000 := by
      have h := sinSqHiStep_ge (yNum := yNum) (fac := 2) (hi := 1000000000) (by omega) (t := 1) (by norm_num)
      simpa [hi1, y] using h
    have hh2 : y ^ 2 / 24 ≤ (hi2 : ℝ) / 1000000000 := by
      have h := sinSqHiStep_ge (yNum := yNum) (fac := 12) (hi := hi1) (by omega) hh1
      calc y ^ 2 / 24 = (y / 2) * (y / 12) := by ring
        _ ≤ (hi2 : ℝ) / 1000000000 := by simpa [hi2, y] using h
    have hh3 : y ^ 3 / 720 ≤ (hi3 : ℝ) / 1000000000 := by
      have h := sinSqHiStep_ge (yNum := yNum) (fac := 30) (hi := hi2) (by omega) hh2
      calc y ^ 3 / 720 = (y ^ 2 / 24) * (y / 30) := by ring
        _ ≤ (hi3 : ℝ) / 1000000000 := by simpa [hi3, y] using h
    have hh4 : y ^ 4 / 40320 ≤ (hi4 : ℝ) / 1000000000 := by
      have h := sinSqHiStep_ge (yNum := yNum) (fac := 56) (hi := hi3) (by omega) hh3
      calc y ^ 4 / 40320 = (y ^ 3 / 720) * (y / 56) := by ring
        _ ≤ (hi4 : ℝ) / 1000000000 := by simpa [hi4, y] using h
    have hh5 : y ^ 5 / 3628800 ≤ (hi5 : ℝ) / 1000000000 := by
      have h := sinSqHiStep_ge (yNum := yNum) (fac := 90) (hi := hi4) (by omega) hh4
      calc y ^ 5 / 3628800 = (y ^ 4 / 40320) * (y / 90) := by ring
        _ ≤ (hi5 : ℝ) / 1000000000 := by simpa [hi5, y] using h
    have hh6 : y ^ 6 / 479001600 ≤ (hi6 : ℝ) / 1000000000 := by
      have h := sinSqHiStep_ge (yNum := yNum) (fac := 132) (hi := hi5) (by omega) hh5
      calc y ^ 6 / 479001600 = (y ^ 5 / 3628800) * (y / 132) := by ring
        _ ≤ (hi6 : ℝ) / 1000000000 := by simpa [hi6, y] using h
    by_cases hle : pos ≤ neg
    · rw [if_pos hle]; simp only [Nat.cast_zero, zero_div]; exact sq_nonneg _
    · rw [if_neg hle]
      have hmin : ((min 1000000000 ((pos - neg) / 2) : Nat) : ℝ) ≤ (((pos - neg) / 2 : Nat) : ℝ) := by
        exact_mod_cast Nat.min_le_right 1000000000 ((pos - neg) / 2)
      have hdiv2 : (((pos - neg) / 2 : Nat) : ℝ) * 2 ≤ ((pos - neg : Nat) : ℝ) :=
        nat_div_cast_le (pos - neg) 2
      have hsub : ((pos - neg : Nat) : ℝ) = (pos : ℝ) - (neg : ℝ) :=
        Nat.cast_sub (by omega)
      have hpos_cast : (pos : ℝ) = (lo1 : ℝ) + (lo3 : ℝ) + (lo5 : ℝ) := by
        simp only [pos]; push_cast; ring
      have hneg_cast : (neg : ℝ) = (hi2 : ℝ) + (hi4 : ℝ) + (hi6 : ℝ) := by
        simp only [neg]; push_cast; ring
      linarith

end FixedPointAndTrig

/-! ## 3. Constants (`WM_HI`, `MB_P_BPS`, `MB_HALF_ASIN_HI`) & 15-Term Telescoping `H_sqrt` -/

section ConstantsAndHarmonic

theorem wmConst_le_wmHi : Real.pi / 8 + 1 / 4 ≤ (wmHi : ℝ) / 1000000 := by
  have hpi : Real.pi < 3.141593 := by linarith [Real.pi_lt_d20]
  unfold wmHi; norm_num; linarith

private lemma half_arcsin_le_of_deg12 {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh_pos : 0 < h) (hh_pi : 2 * h ≤ Real.pi / 2)
    (hpoly : p ≤ ((4 * (2 * h) ^ 2) / 2 - (4 * (2 * h) ^ 2) ^ 2 / 24 +
      (4 * (2 * h) ^ 2) ^ 3 / 720 - (4 * (2 * h) ^ 2) ^ 4 / 40320 +
      (4 * (2 * h) ^ 2) ^ 5 / 3628800 - (4 * (2 * h) ^ 2) ^ 6 / 479001600) / 2) :
    (1 / 2) * Real.arcsin (Real.sqrt p) ≤ h := by
  have hsin_nn : 0 ≤ Real.sin (2 * h) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le
  have hcos := cos_le_deg12 (2 * (2 * h))
  have hsin_sq : (Real.sin (2 * h)) ^ 2 = (1 - Real.cos (2 * (2 * h))) / 2 := by
    have := Real.cos_two_mul (2 * h); linarith [Real.sin_sq_add_cos_sq (2 * h)]
  have hsq_ge : p ≤ (Real.sin (2 * h)) ^ 2 := by
    have hp2 : (2 * (2 * h)) ^ 2 = 4 * (2 * h) ^ 2 := by ring
    have hp4 : (2 * (2 * h)) ^ 4 = (4 * (2 * h) ^ 2) ^ 2 := by ring
    have hp6 : (2 * (2 * h)) ^ 6 = (4 * (2 * h) ^ 2) ^ 3 := by ring
    have hp8 : (2 * (2 * h)) ^ 8 = (4 * (2 * h) ^ 2) ^ 4 := by ring
    have hp10 : (2 * (2 * h)) ^ 10 = (4 * (2 * h) ^ 2) ^ 5 := by ring
    have hp12 : (2 * (2 * h)) ^ 12 = (4 * (2 * h) ^ 2) ^ 6 := by ring
    rw [hp2, hp4, hp6, hp8, hp10, hp12] at hcos
    linarith
  have hsqrt_le : Real.sqrt p ≤ Real.sin (2 * h) := by
    have := Real.sqrt_le_sqrt hsq_ge
    rwa [Real.sqrt_sq hsin_nn] at this
  have harc : Real.arcsin (Real.sqrt p) ≤ 2 * h := by
    rw [Real.arcsin_le_iff_le_sin
      ⟨by linarith [Real.sqrt_nonneg p], Real.sqrt_le_one.mpr hp1⟩
      ⟨by linarith [Real.pi_pos], hh_pi⟩]
    exact hsqrt_le
  linarith

private lemma half_arcsin_le_of_cos_deg6 {p h δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hh0 : 0 ≤ h) (hh_pi : 2 * h ≤ Real.pi / 2)
    (hδ : Real.pi / 2 - 2 * h ≤ δ) (hδ_pi : δ ≤ Real.pi)
    (hcos_nn : 0 ≤ 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720)
    (hsq : p ≤ (1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720) ^ 2) :
    (1 / 2) * Real.arcsin (Real.sqrt p) ≤ h := by
  have hsin_eq : Real.sin (2 * h) = Real.cos (Real.pi / 2 - 2 * h) :=
    (Real.cos_pi_div_two_sub (2 * h)).symm
  have hcos_mono : Real.cos δ ≤ Real.cos (Real.pi / 2 - 2 * h) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hδ_pi hδ
  have hsin_ge : 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720 ≤ Real.sin (2 * h) :=
    (cos_ge_deg6 δ).trans (hcos_mono.trans hsin_eq.symm.le)
  have hsin_nn : 0 ≤ Real.sin (2 * h) := hcos_nn.trans hsin_ge
  have hsq_ge : p ≤ (Real.sin (2 * h)) ^ 2 :=
    hsq.trans (pow_le_pow_left₀ hcos_nn hsin_ge 2)
  have hsqrt_le : Real.sqrt p ≤ Real.sin (2 * h) := by
    have := Real.sqrt_le_sqrt hsq_ge; rwa [Real.sqrt_sq hsin_nn] at this
  have harc : Real.arcsin (Real.sqrt p) ≤ 2 * h := by
    rw [Real.arcsin_le_iff_le_sin
      ⟨by linarith [Real.sqrt_nonneg p], Real.sqrt_le_one.mpr hp1⟩
      ⟨by linarith [Real.pi_pos], hh_pi⟩]
    exact hsqrt_le
  linarith

/-- All `10` Multi-Block upper bounds `0.5 * arcsin(√(p_i / 10000)) ≤ mbHalfAsinHi i / 10^6` (`0` `sorry`!). -/
theorem mbHalfAsin_le (i : Nat) (hi : i < 10) :
    (1 / 2) * Real.arcsin (Real.sqrt ((mbPBps i : ℝ) / 10000)) ≤
      (mbHalfAsinHi i : ℝ) / 1000000 := by
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  have hfin : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    omega
  rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_deg12 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_deg12 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_deg12 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_deg12 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_deg12 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_deg12 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_cos_deg6 (δ := 0.2867524) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_cos_deg6 (δ := 0.2013524) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    exact half_arcsin_le_of_cos_deg6 (δ := 0.1001624) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  · simp only [mbPBps, mbHalfAsinHi]
    norm_num [Real.arcsin_one]
    linarith

/-- Exact harmonic square-root sum `H_sqrt k = ∑_{j=1}^k 1 / √j`. -/
noncomputable def hSqrt (k : Nat) : ℝ :=
  ∑ j ∈ Finset.range k, 1 / Real.sqrt ((j + 1 : Nat) : ℝ)

/-- 1-line trapezoidal step `(√(j + 1) - √j)^2 ≥ 0` ⇒ `(1/√j + 1/√(j+1))/2 ≥ 2(√(j+1) - √j)`. -/
private lemma inv_sqrt_trap_step (j : Nat) (hj : 1 ≤ j) :
    2 * (Real.sqrt ((j + 1 : Nat) : ℝ) - Real.sqrt (j : ℝ)) ≤
      (1 / Real.sqrt (j : ℝ) + 1 / Real.sqrt ((j + 1 : Nat) : ℝ)) / 2 := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have ha : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
  have hb : 0 < Real.sqrt ((j + 1 : Nat) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hdiff : Real.sqrt ((j + 1 : Nat) : ℝ) ^ 2 - Real.sqrt (j : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hj_pos.le]; push_cast; ring
  have hsum_pos : 0 < Real.sqrt ((j + 1 : Nat) : ℝ) + Real.sqrt (j : ℝ) := by linarith
  have h1 : Real.sqrt ((j + 1 : Nat) : ℝ) - Real.sqrt (j : ℝ) =
      1 / (Real.sqrt ((j + 1 : Nat) : ℝ) + Real.sqrt (j : ℝ)) := by
    field_simp [hsum_pos.ne']; linarith
  rw [h1]
  have h2 : (1 / Real.sqrt (j : ℝ) + 1 / Real.sqrt ((j + 1 : Nat) : ℝ)) / 2 =
      (Real.sqrt ((j + 1 : Nat) : ℝ) + Real.sqrt (j : ℝ)) /
        (2 * Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : Nat) : ℝ)) := by
    field_simp [ha.ne', hb.ne'] <;> ring
  rw [h2, show 2 * (1 / (Real.sqrt ((j + 1 : Nat) : ℝ) + Real.sqrt (j : ℝ))) =
    2 / (Real.sqrt ((j + 1 : Nat) : ℝ) + Real.sqrt (j : ℝ)) by ring]
  rw [div_le_div_iff₀ hsum_pos (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt ((j + 1 : Nat) : ℝ) - Real.sqrt (j : ℝ))]

/-- Telescoping lower bound on `hSqrt k` for ANY `k ≥ 16`:
`hSqrt 15 + 1/8 + 2 * (√k - 4) + 1 / (2 * √k) ≤ hSqrt k`! -/
theorem hSqrt_ge_telescoping {k : Nat} (hk : 16 ≤ k) :
    hSqrt 15 + 1 / 8 + 2 * (Real.sqrt (k : ℝ) - 4) + 1 / (2 * Real.sqrt (k : ℝ)) ≤ hSqrt k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
      simp only [add_zero, hSqrt, Finset.sum_range_succ]
      have h16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      push_cast; rw [h16]; ring_nf; linarith
  | succ d ih =>
      have hstep := inv_sqrt_trap_step (16 + d) (by omega)
      have hprev := ih (by omega)
      have hsucc : hSqrt (16 + (d + 1)) = hSqrt (16 + d) + 1 / Real.sqrt ((16 + d + 1 : Nat) : ℝ) := by
        rw [show 16 + (d + 1) = (16 + d) + 1 by omega, hSqrt, Finset.sum_range_succ, ← hSqrt]
      rw [hsucc, show ((16 + (d + 1) : Nat) : ℝ) = ((16 + d + 1 : Nat) : ℝ) by push_cast; ring]
      have e1 : 1 / (2 * Real.sqrt ((16 + d : Nat) : ℝ)) =
          (1 / Real.sqrt ((16 + d : Nat) : ℝ)) / 2 := by ring
      have e2 : 1 / (2 * Real.sqrt ((16 + d + 1 : Nat) : ℝ)) =
          (1 / Real.sqrt ((16 + d + 1 : Nat) : ℝ)) / 2 := by ring
      linarith

private lemma inv_sqrt_ge_of_sq_le {j : Nat} {q : ℝ} (hj : 0 < j) (hq0 : 0 ≤ q)
    (hsq : q ^ 2 * (j : ℝ) ≤ 1) : q ≤ 1 / Real.sqrt (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hs_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
  rw [le_div_iff₀ hs_pos]
  have h1 : (q * Real.sqrt (j : ℝ)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hj_pos.le]; linarith
  nlinarith [mul_nonneg hq0 hs_pos.le]

theorem hSqrtLo_le_hSqrt (ki : Fin 11) :
    (hSqrtLoTable ki : ℝ) / 1000000000 ≤ hSqrt (gridVal ki) := by
  have hq1  : (1000000000 : ℝ) / 10^9 ≤ 1 / Real.sqrt ((1 : Nat) : ℝ) :=
    inv_sqrt_ge_of_sq_le (by norm_num) (by norm_num) (by norm_num)
  have hq2  : (707106781 : ℝ) / 10^9 ≤ 1 / Real.sqrt (2 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have hq3  : (577350269 : ℝ) / 10^9 ≤ 1 / Real.sqrt (3 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have hq4  : (500000000 : ℝ) / 10^9 ≤ 1 / Real.sqrt (4 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 4) (by norm_num) (by norm_num) (by norm_num)
  have hq5  : (447213595 : ℝ) / 10^9 ≤ 1 / Real.sqrt (5 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 5) (by norm_num) (by norm_num) (by norm_num)
  have hq6  : (408248290 : ℝ) / 10^9 ≤ 1 / Real.sqrt (6 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 6) (by norm_num) (by norm_num) (by norm_num)
  have hq7  : (377964473 : ℝ) / 10^9 ≤ 1 / Real.sqrt (7 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 7) (by norm_num) (by norm_num) (by norm_num)
  have hq8  : (353553390 : ℝ) / 10^9 ≤ 1 / Real.sqrt (8 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 8) (by norm_num) (by norm_num) (by norm_num)
  have hq9  : (333333333 : ℝ) / 10^9 ≤ 1 / Real.sqrt (9 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 9) (by norm_num) (by norm_num) (by norm_num)
  have hq10 : (316227766 : ℝ) / 10^9 ≤ 1 / Real.sqrt (10 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 10) (by norm_num) (by norm_num) (by norm_num)
  have hq11 : (301511344 : ℝ) / 10^9 ≤ 1 / Real.sqrt (11 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 11) (by norm_num) (by norm_num) (by norm_num)
  have hq12 : (288675134 : ℝ) / 10^9 ≤ 1 / Real.sqrt (12 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 12) (by norm_num) (by norm_num) (by norm_num)
  have hq13 : (277350098 : ℝ) / 10^9 ≤ 1 / Real.sqrt (13 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 13) (by norm_num) (by norm_num) (by norm_num)
  have hq14 : (267261241 : ℝ) / 10^9 ≤ 1 / Real.sqrt (14 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 14) (by norm_num) (by norm_num) (by norm_num)
  have hq15 : (258198889 : ℝ) / 10^9 ≤ 1 / Real.sqrt (15 : ℝ) := by simpa using inv_sqrt_ge_of_sq_le (j := 15) (by norm_num) (by norm_num) (by norm_num)
  have hs2_lo : (1414213562 : ℝ) / 10^9 ≤ Real.sqrt 2 := by
    have : ((1414213562 : ℝ) / 10^9) ^ 2 ≤ 2 := by norm_num
    calc (1414213562 : ℝ) / 10^9 = Real.sqrt (((1414213562 : ℝ) / 10^9) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
  have h15 : (6413994603 : ℝ) / 10^9 ≤ hSqrt 15 := by
    simp only [hSqrt, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num at hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13 hq14 hq15 ⊢
    linarith
  fin_cases ki
  · simp only [hSqrtLoTable, gridVal, hSqrt, Finset.sum_range_one]; norm_num
  · simp only [hSqrtLoTable, gridVal, hSqrt, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num at hq1 hq2 ⊢; linarith
  · simp only [hSqrtLoTable, gridVal, hSqrt, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num at hq1 hq2 hq3 hq4 ⊢; linarith
  · simp only [hSqrtLoTable, gridVal, hSqrt, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num at hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 ⊢; linarith
  · have ht := hSqrt_ge_telescoping (k := 16) (by omega)
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht ⊢; rw [h16] at ht; linarith
  · have ht := hSqrt_ge_telescoping (k := 32) (by omega)
    have h32 : Real.sqrt (32 : ℝ) = 4 * Real.sqrt 2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hinv32 : (707106781 : ℝ) / (8 * 10^9) ≤ 1 / (2 * Real.sqrt (32 : ℝ)) := by
      rw [h32]; have : 1 / (2 * (4 * Real.sqrt 2)) = (1 / 8) * (1 / Real.sqrt 2) := by ring
      rw [this]; linarith
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht hinv32 ⊢; rw [h32] at ht hinv32; linarith
  · have ht := hSqrt_ge_telescoping (k := 64) (by omega)
    have h64 : Real.sqrt (64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht ⊢; rw [h64] at ht; linarith
  · have ht := hSqrt_ge_telescoping (k := 128) (by omega)
    have h128 : Real.sqrt (128 : ℝ) = 8 * Real.sqrt 2 := by
      rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hinv128 : (707106781 : ℝ) / (16 * 10^9) ≤ 1 / (2 * Real.sqrt (128 : ℝ)) := by
      rw [h128]; have : 1 / (2 * (8 * Real.sqrt 2)) = (1 / 16) * (1 / Real.sqrt 2) := by ring
      rw [this]; linarith
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht hinv128 ⊢; rw [h128] at ht hinv128; linarith
  · have ht := hSqrt_ge_telescoping (k := 256) (by omega)
    have h256 : Real.sqrt (256 : ℝ) = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht ⊢; rw [h256] at ht; linarith
  · have ht := hSqrt_ge_telescoping (k := 512) (by omega)
    have h512 : Real.sqrt (512 : ℝ) = 16 * Real.sqrt 2 := by
      rw [show (512 : ℝ) = 16 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hinv512 : (707106781 : ℝ) / (32 * 10^9) ≤ 1 / (2 * Real.sqrt (512 : ℝ)) := by
      rw [h512]; have : 1 / (2 * (16 * Real.sqrt 2)) = (1 / 32) * (1 / Real.sqrt 2) := by ring
      rw [this]; linarith
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht hinv512 ⊢; rw [h512] at ht hinv512; linarith
  · have ht := hSqrt_ge_telescoping (k := 1024) (by omega)
    have h1024 : Real.sqrt (1024 : ℝ) = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [hSqrtLoTable, gridVal] at ht ⊢; norm_num at ht ⊢; rw [h1024] at ht; linarith

end ConstantsAndHarmonic

/-! ## 4. Pure-`Nat` Bellman Checker (`act 0, 1, 2, 4`) & Real-Valued Soundness Theorems -/

section BellmanCheckerAndSoundness

theorem checkChunk_sound (m : Nat) (row : RowTree) :
    ∀ (l : List PolicyStep) (rStart idx : Nat),
      checkChunk m row rStart l = true → idx < l.length →
      ∃ st : PolicyStep, l[idx]? = some st ∧ checkStepNat m row (rStart + idx) st = true := by
  intro l
  induction l with
  | nil => intro _ _ _ hlt; simp at hlt
  | cons st rest ih =>
      intro rStart idx hok hlt
      simp only [checkChunk, Bool.and_eq_true] at hok
      cases idx with
      | zero => exact ⟨st, rfl, by simpa using hok.1⟩
      | succ idx' =>
          have ⟨st', hget, hchk⟩ := ih (rStart + 1) idx' hok.2 (by simpa using hlt)
          exact ⟨st', hget, by simpa [show rStart + 1 + idx' = rStart + (idx' + 1) by omega] using hchk⟩

/-! ### Exact Real-Valued Soundness Theorems for ALL 4 Actions (`0`, `1`, `2`, `4`) -/

/-- **Soundness of Action 0 (Coupled WM, `0` `sorry`!):** -/
theorem checkAct0_sound (mi : Fin 11) {r : Nat} (hr : 1 ≤ r)
    (hok : checkAct0 (rowTreeOf mi) r = true) :
    (Real.pi / 8 + 1 / 4) / Real.sqrt (r : ℝ) + certU mi (r - 1) ≤ certU mi r := by
  simp only [checkAct0, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hwm := wmConst_le_wmHi
  have hsq : ((wmHi : ℝ) / 1000000) ^ 2 ≤ ((certU mi r - certU mi (r - 1)) * Real.sqrt (r : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hr_pos.le]
    have hdiff : certU mi r - certU mi (r - 1) =
        ((((rowTreeOf mi).getU r - (rowTreeOf mi).getU (r - 1) : Nat) : ℝ) / 1000000) := by
      simp only [certU, Nat.cast_sub hok.1]; ring
    rw [hdiff, div_pow, div_pow, div_mul_eq_mul_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : ((wmHi * wmHi : Nat) : ℝ) ≤
        ((((rowTreeOf mi).getU r - (rowTreeOf mi).getU (r - 1)) *
          ((rowTreeOf mi).getU r - (rowTreeOf mi).getU (r - 1)) * r : Nat) : ℝ) := by
      exact_mod_cast hok.2
    push_cast at hnat
    nlinarith
  have hd_nn : 0 ≤ certU mi r - certU mi (r - 1) := by
    simp only [certU]; have : ((rowTreeOf mi).getU (r - 1) : ℝ) ≤ ((rowTreeOf mi).getU r : ℝ) :=
      by exact_mod_cast hok.1
    linarith
  have hlin : (wmHi : ℝ) / 1000000 ≤ (certU mi r - certU mi (r - 1)) * Real.sqrt (r : ℝ) := by
    nlinarith [mul_nonneg hd_nn hs_pos.le]
  have hdiv : (Real.pi / 8 + 1 / 4) / Real.sqrt (r : ℝ) ≤ certU mi r - certU mi (r - 1) := by
    rw [div_le_iff₀ hs_pos]; linarith
  linarith

/-- **Soundness of Action 1 (Multi-Block `B = 2^logB | m` + Concave-Tangent, `0` `sorry`!):** -/
theorem checkAct1_sound (mi : Fin 11) {r logB pIdx anc : Nat} (hr : 1 ≤ r)
    (hok : checkAct1 (gridVal mi) (rowTreeOf mi) r logB pIdx anc = true) :
    1 ≤ logB ∧ 2 ^ logB ≤ gridVal mi ∧ pIdx < 10 ∧ anc < r ∧
    (1 / 2) * Real.arcsin (Real.sqrt ((mbPBps pIdx : ℝ) / 10000)) *
        Real.sqrt ((2 ^ logB : ℝ) / (r : ℝ)) +
      certU mi anc + (certU mi (anc + 1) - certU mi anc) *
        ((r : ℝ) - (r : ℝ) * (1 - (1 - (mbPBps pIdx : ℝ) / (10000 * (r : ℝ))) ^ (2 ^ logB)) -
          (anc : ℝ)) ≤ certU mi r := by
  unfold checkAct1 at hok
  try dsimp only at hok
  split_ifs at hok with hguard hua hlhs
  all_goals try contradiction
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hguard
    have ⟨⟨⟨hlogB, hBm⟩, hpIdx⟩, hanc⟩ := hguard
    refine ⟨hlogB, hBm, hpIdx, hanc, ?_⟩
    have hua_le : (rowTreeOf mi).getU anc ≤ (rowTreeOf mi).getU (anc + 1) := by omega
    set qB := pow2CeilS9 (r * 10000 - mbPBps pIdx) (r * 10000) logB
    have hp_le_10k : mbPBps pIdx ≤ 10000 := by
      rcases pIdx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [mbPBps]
    have hqB_ge : (1 - (mbPBps pIdx : ℝ) / (10000 * (r : ℝ))) ^ (2 ^ logB) ≤
        (qB : ℝ) / 1000000000 := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hfrac : ((r * 10000 - mbPBps pIdx : Nat) : ℝ) / ((r * 10000 : Nat) : ℝ) =
          1 - (mbPBps pIdx : ℝ) / (10000 * (r : ℝ)) := by
        rw [Nat.cast_sub (by nlinarith)]
        push_cast; field_simp [hr_pos.ne']
      rw [← hfrac]
      exact pow2CeilS9_sound (by omega) (by omega)
    have hqB_le_S9 : qB ≤ 1000000000 := pow2CeilS9Aux_le_S9 logB _
    have hED_le : (((r * (1000000000 - qB) : Nat) : ℝ) / 1000000000) ≤
        (r : ℝ) * (1 - (1 - (mbPBps pIdx : ℝ) / (10000 * (r : ℝ))) ^ (2 ^ logB)) := by
      rw [Nat.cast_mul, Nat.cast_sub hqB_le_S9]
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
      nlinarith
    have hdU_nn : 0 ≤ certU mi (anc + 1) - certU mi anc := by
      simp only [certU]; have : ((rowTreeOf mi).getU anc : ℝ) ≤ ((rowTreeOf mi).getU (anc + 1) : ℝ) :=
        by exact_mod_cast hua_le
      linarith
    set lhsNat := (rowTreeOf mi).getU r * 1000000000 +
        ((rowTreeOf mi).getU (anc + 1) - (rowTreeOf mi).getU anc) * (r * (1000000000 - qB))
    set rhsNat := (rowTreeOf mi).getU anc * 1000000000 +
        ((rowTreeOf mi).getU (anc + 1) - (rowTreeOf mi).getU anc) * (r - anc) * 1000000000
    have hlhs_ge : rhsNat ≤ lhsNat := by omega
    have hmargin_nat : ((lhsNat - rhsNat) / 1000000000) * ((lhsNat - rhsNat) / 1000000000) * r ≥
        mbHalfAsinHi pIdx * mbHalfAsinHi pIdx * 2 ^ logB := by
      simpa [lhsNat, rhsNat] using of_decide_eq_true hok
    have hdiv_le := nat_div_cast_le (lhsNat - rhsNat) 1000000000
    have hmargin_le_gap : (((lhsNat - rhsNat) / 1000000000 : Nat) : ℝ) / 1000000 ≤
        certU mi r - certU mi anc - (certU mi (anc + 1) - certU mi anc) *
          ((r : ℝ) - (r : ℝ) * (1 - (1 - (mbPBps pIdx : ℝ) / (10000 * (r : ℝ))) ^ (2 ^ logB)) -
            (anc : ℝ)) := by
      have hsub : ((lhsNat - rhsNat : Nat) : ℝ) = (lhsNat : ℝ) - (rhsNat : ℝ) :=
        Nat.cast_sub hlhs_ge
      have hgap_nat : ((lhsNat : ℝ) - (rhsNat : ℝ)) / (1000000000 * 1000000 : ℝ) =
          certU mi r - certU mi anc - (certU mi (anc + 1) - certU mi anc) *
            ((r : ℝ) - (((r * (1000000000 - qB) : Nat) : ℝ) / 1000000000) - (anc : ℝ)) := by
        simp only [lhsNat, rhsNat, certU, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub hua_le, Nat.cast_sub (by omega : anc ≤ r)]
        ring
      have h1 : (((lhsNat - rhsNat) / 1000000000 : Nat) : ℝ) / 1000000 ≤
          ((lhsNat : ℝ) - (rhsNat : ℝ)) / (1000000000 * 1000000 : ℝ) := by
        linarith [hdiv_le, hsub]
      rw [hgap_nat] at h1
      nlinarith [hED_le, hdU_nn]
    have hasin := mbHalfAsin_le pIdx hpIdx
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hwave_le : (1 / 2) * Real.arcsin (Real.sqrt ((mbPBps pIdx : ℝ) / 10000)) *
        Real.sqrt ((2 ^ logB : ℝ) / (r : ℝ)) ≤
        (((lhsNat - rhsNat) / 1000000000 : Nat) : ℝ) / 1000000 := by
      have hsq1 : (((mbHalfAsinHi pIdx : ℝ) / 1000000) * Real.sqrt ((2 ^ logB : ℝ) / (r : ℝ))) ^ 2 ≤
          ((((lhsNat - rhsNat) / 1000000000 : Nat) : ℝ) / 1000000) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, div_mul_div_comm]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnatR : ((mbHalfAsinHi pIdx * mbHalfAsinHi pIdx * 2 ^ logB : Nat) : ℝ) ≤
            ((((lhsNat - rhsNat) / 1000000000) * ((lhsNat - rhsNat) / 1000000000) * r : Nat) : ℝ) := by
          exact_mod_cast hmargin_nat
        push_cast at hnatR
        nlinarith
      have hlin : ((mbHalfAsinHi pIdx : ℝ) / 1000000) * Real.sqrt ((2 ^ logB : ℝ) / (r : ℝ)) ≤
          (((lhsNat - rhsNat) / 1000000000 : Nat) : ℝ) / 1000000 := by
        nlinarith [Real.sqrt_nonneg ((2 ^ logB : ℝ) / (r : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hasin (Real.sqrt_nonneg ((2 ^ logB : ℝ) / (r : ℝ)))
      exact hmul.trans hlin
    linarith

/-! ### Exact Real Bernoulli Convolution, Stochastic Dominance & Soundness of Action 2 (`r ≤ 8`) -/

/-- Exact real Poisson-binomial convolution step for a single independent Bernoulli(`p`). -/
def convStepReal (p : ℝ) (dist : Nat → ℝ) (h : Nat) : ℝ :=
  dist h * (1 - p) + if h = 0 then 0 else dist (h - 1) * p

/-- Exact real Poisson-binomial PMF of independent Bernoullis with probabilities `ps`. -/
def convRealAux (acc : Nat → ℝ) : List ℝ → Nat → ℝ
  | [], h => acc h
  | p :: rest, h => convRealAux (convStepReal p acc) rest h

def convReal (ps : List ℝ) : Nat → ℝ :=
  convRealAux (fun h ↦ if h = 0 then 1 else 0) ps

private lemma convStepReal_nonneg {p : ℝ} {dist : Nat → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : ∀ h, 0 ≤ dist h) : ∀ h, 0 ≤ convStepReal p dist h := by
  intro h; unfold convStepReal; split_ifs <;> nlinarith [hd h, hd (h - 1)]

private lemma convStepReal_zero_of_gt {p : ℝ} {dist : Nat → ℝ} {k : Nat}
    (hsupp : ∀ h, k < h → dist h = 0) : ∀ h, k + 1 < h → convStepReal p dist h = 0 := by
  intro h hh
  unfold convStepReal
  rw [hsupp h (by omega), if_neg (by omega), hsupp (h - 1) (by omega)]
  ring

lemma convStepReal_expect {p : ℝ} {dist : Nat → ℝ} {k : Nat}
    (hsupp : ∀ h, k < h → dist h = 0) (g : Nat → ℝ) :
    ∑ h ∈ Finset.range (k + 2), convStepReal p dist h * g h =
      ∑ h ∈ Finset.range (k + 1), dist h * (g h + p * (g (h + 1) - g h)) := by
  have h1 : ∑ h ∈ Finset.range (k + 2), convStepReal p dist h * g h =
      (∑ h ∈ Finset.range (k + 2), dist h * (1 - p) * g h) +
      (∑ h ∈ Finset.range (k + 2), (if h = 0 then 0 else dist (h - 1) * p) * g h) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    unfold convStepReal; ring
  have hA : ∑ h ∈ Finset.range (k + 2), dist h * (1 - p) * g h =
      ∑ h ∈ Finset.range (k + 1), dist h * (1 - p) * g h := by
    rw [Finset.sum_range_succ, hsupp (k + 1) (by omega)]
    simp
  have hB : ∑ h ∈ Finset.range (k + 2), (if h = 0 then 0 else dist (h - 1) * p) * g h =
      ∑ h ∈ Finset.range (k + 1), dist h * p * g (h + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ by ring

/-- **Stochastic Dominance for Independent Bernoulli Sums (`0` `sorry`!):**
For ANY non-decreasing payoff `g : ℕ → ℝ` (`g h ≤ g (h + 1)`), increasing any Bernoulli success
probability `p_j ≤ p'_j` in `[0, 1]` ONLY INCREASES `E[g(H)]`! -/
theorem convRealAux_stoch_dom :
    ∀ (ps qs : List ℝ) (k : Nat) (acc : Nat → ℝ),
      ps.length = qs.length →
      (∀ i, (h1 : i < ps.length) → (h2 : i < qs.length) →
        0 ≤ ps[i] ∧ ps[i] ≤ qs[i] ∧ qs[i] ≤ 1) →
      (∀ h, 0 ≤ acc h) → (∀ h, k < h → acc h = 0) →
      ∀ (g : Nat → ℝ), (∀ h, g h ≤ g (h + 1)) →
        ∑ h ∈ Finset.range (k + ps.length + 1), convRealAux acc ps h * g h ≤
          ∑ h ∈ Finset.range (k + qs.length + 1), convRealAux acc qs h * g h := by
  intro ps
  induction ps with
  | nil =>
      intro qs k acc hlen _ _ _ g _
      cases qs with
      | nil => simp [convRealAux]
      | cons _ _ => simp at hlen
  | cons p ps' ih =>
      intro qs k acc hlen hbd hnn hsupp g hmono
      cases qs with
      | nil => simp at hlen
      | cons q qs' =>
          have hlen' : ps'.length = qs'.length := by simpa using hlen
          have hpq := hbd 0 (by simp) (by simp)
          have hbd' : ∀ i (h1 : i < ps'.length) (h2 : i < qs'.length),
              0 ≤ ps'[i] ∧ ps'[i] ≤ qs'[i] ∧ qs'[i] ≤ 1 := fun i h1 h2 ↦
            hbd (i + 1) (by simpa using h1) (by simpa using h2)
          -- Step 1: swap tail `ps'` -> `qs'` using `ih` on `convStepReal p acc`:
          have h1 : ∑ h ∈ Finset.range (k + (p :: ps').length + 1), convRealAux acc (p :: ps') h * g h ≤
              ∑ h ∈ Finset.range (k + (q :: qs').length + 1),
                convRealAux (convStepReal p acc) qs' h * g h := by
            have heq1 : k + (p :: ps').length + 1 = (k + 1) + ps'.length + 1 := by simp; omega
            have heq2 : k + (q :: qs').length + 1 = (k + 1) + qs'.length + 1 := by simp; omega
            rw [heq1, heq2]
            exact ih qs' (k + 1) (convStepReal p acc) hlen' hbd'
              (convStepReal_nonneg hpq.1 (hpq.2.1.trans hpq.2.2) hnn)
              (convStepReal_zero_of_gt hsupp) g hmono
          -- Step 2: swap head `p ≤ q` by pushing the monotone function `g` back through `qs'`!
          have hhead : ∀ (rs : List ℝ) (m : Nat) (d1 d2 : Nat → ℝ) (f : Nat → ℝ),
              (∀ r ∈ rs, 0 ≤ r ∧ r ≤ 1) →
              (∀ h, m < h → d1 h = 0) → (∀ h, m < h → d2 h = 0) →
              (∀ f' : Nat → ℝ, (∀ h, f' h ≤ f' (h + 1)) →
                ∑ h ∈ Finset.range (m + 1), d1 h * f' h ≤ ∑ h ∈ Finset.range (m + 1), d2 h * f' h) →
              (∀ h, f h ≤ f (h + 1)) →
              ∑ h ∈ Finset.range (m + rs.length + 1), convRealAux d1 rs h * f h ≤
                ∑ h ∈ Finset.range (m + rs.length + 1), convRealAux d2 rs h * f h := by
            intro rs
            induction rs with
            | nil =>
                intro m d1 d2 f _ _ _ hdom hf
                simpa [convRealAux] using hdom f hf
            | cons r rs' ihr =>
                intro m d1 d2 f hrs hd1 hd2 hdom hf
                have hr := hrs r (by simp)
                have hrs' : ∀ x ∈ rs', 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ hrs x (by simp [hx])
                have heq : m + (r :: rs').length + 1 = (m + 1) + rs'.length + 1 := by simp; omega
                rw [heq]
                refine ihr (m + 1) (convStepReal r d1) (convStepReal r d2) f hrs'
                  (convStepReal_zero_of_gt hd1) (convStepReal_zero_of_gt hd2) ?_ hf
                intro f' hf'
                rw [convStepReal_expect hd1 f', convStepReal_expect hd2 f']
                apply hdom (fun h ↦ f' h + r * (f' (h + 1) - f' h))
                intro h
                have h1' := hf' h; have h2' := hf' (h + 1)
                nlinarith [hr.1, hr.2]
          have h2 : ∑ h ∈ Finset.range (k + (q :: qs').length + 1),
                convRealAux (convStepReal p acc) qs' h * g h ≤
              ∑ h ∈ Finset.range (k + (q :: qs').length + 1),
                convRealAux (convStepReal q acc) qs' h * g h := by
            have heq : k + (q :: qs').length + 1 = (k + 1) + qs'.length + 1 := by simp; omega
            rw [heq]
            refine hhead qs' (k + 1) (convStepReal p acc) (convStepReal q acc) g
              (fun x hx ↦ by
                rw [List.mem_iff_getElem] at hx
                obtain ⟨i, hi, rfl⟩ := hx
                have hb := hbd' i (by omega) hi
                exact ⟨hb.1.trans hb.2.1, hb.2.2⟩)
              (convStepReal_zero_of_gt hsupp) (convStepReal_zero_of_gt hsupp) ?_ hmono
            intro f' hf'
            rw [convStepReal_expect hsupp f', convStepReal_expect hsupp f']
            have hpq' : p ≤ q := by simpa using hpq.2.1
            refine Finset.sum_le_sum fun h _ ↦ ?_
            have hfh := hf' h
            have hprod : 0 ≤ acc h * ((q - p) * (f' (h + 1) - f' h)) :=
              mul_nonneg (hnn h) (mul_nonneg (sub_nonneg.2 hpq') (sub_nonneg.2 hfh))
            nlinarith [hprod]
          exact h1.trans h2

/-- One floor-convolution step at scale `10^6` is a sound lower bound for the exact real step. -/
private lemma floor_div_S6_le_conv {cur prev qj : Nat} (hqj : qj ≤ 1000000) {a b : ℝ}
    (hcur : (cur : ℝ) / 1000000 ≤ a) (hprev : (prev : ℝ) / 1000000 ≤ b) :
    (((cur * (1000000 - qj) + prev * qj) / 1000000 : Nat) : ℝ) / 1000000 ≤
      a * (1 - (qj : ℝ) / 1000000) + b * ((qj : ℝ) / 1000000) := by
  have hq : (qj : ℝ) ≤ 1000000 := by exact_mod_cast hqj
  have hq0 : (0 : ℝ) ≤ (qj : ℝ) := Nat.cast_nonneg qj
  have hdiv := nat_div_cast_le (cur * (1000000 - qj) + prev * qj) 1000000
  have hcast : ((cur * (1000000 - qj) + prev * qj : Nat) : ℝ) =
      (cur : ℝ) * (1000000 - (qj : ℝ)) + (prev : ℝ) * (qj : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqj]
    norm_num
  have h1000 : ((1000000 : Nat) : ℝ) = 1000000 := by norm_num
  rw [hcast, h1000] at hdiv
  have hcur' : (cur : ℝ) ≤ a * 1000000 := by
    have h := mul_le_mul_of_nonneg_right hcur (show (0 : ℝ) ≤ 1000000 by norm_num)
    have he : (cur : ℝ) / 1000000 * 1000000 = (cur : ℝ) := by ring
    linarith
  have hprev' : (prev : ℝ) ≤ b * 1000000 := by
    have h := mul_le_mul_of_nonneg_right hprev (show (0 : ℝ) ≤ 1000000 by norm_num)
    have he : (prev : ℝ) / 1000000 * 1000000 = (prev : ℝ) := by ring
    linarith
  have h1 : (cur : ℝ) * (1000000 - (qj : ℝ)) ≤ a * 1000000 * (1000000 - (qj : ℝ)) :=
    mul_le_mul_of_nonneg_right hcur' (by linarith)
  have h2 : (prev : ℝ) * (qj : ℝ) ≤ b * 1000000 * (qj : ℝ) :=
    mul_le_mul_of_nonneg_right hprev' hq0
  have hX : (((cur * (1000000 - qj) + prev * qj) / 1000000 : Nat) : ℝ) ≤
      a * (1000000 - (qj : ℝ)) + b * (qj : ℝ) := by
    nlinarith [hdiv, h1, h2]
  have hgoal : a * (1 - (qj : ℝ) / 1000000) + b * ((qj : ℝ) / 1000000) =
      (a * (1000000 - (qj : ℝ)) + b * (qj : ℝ)) / 1000000 := by ring
  rw [hgoal]
  exact div_le_div_of_nonneg_right hX (by norm_num)

private lemma convStepS6Go_le (qj : Nat) (hqj : qj ≤ 1000000) :
    ∀ (l : List Nat) (prev : Nat) (dist : Nat → ℝ) (off : Nat),
      (∀ h, (l.getD h 0 : ℝ) / 1000000 ≤ dist (off + h)) →
      (if off = 0 then prev = 0 else (prev : ℝ) / 1000000 ≤ dist (off - 1)) →
      ∀ h, ((convStepS6Go qj (1000000 - qj) prev l).getD h 0 : ℝ) / 1000000 ≤
        convStepReal ((qj : ℝ) / 1000000) dist (off + h) := by
  have hq1 : (qj : ℝ) / 1000000 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hqj
  have hq0 : (0 : ℝ) ≤ (qj : ℝ) / 1000000 := by positivity
  intro l
  induction l with
  | nil =>
      intro prev dist off hdist hprev h
      have hd_nn : ∀ k, 0 ≤ dist (off + k) := fun k ↦ by
        have := hdist k
        simpa using this
      cases h with
      | zero =>
          simp only [convStepS6Go, List.getD, List.getElem?_cons_zero, Option.getD_some,
            add_zero, convStepReal]
          have hd0 : 0 ≤ dist off := by simpa using hd_nn 0
          have hm0 : 0 ≤ dist off * (1 - (qj : ℝ) / 1000000) := mul_nonneg hd0 (by linarith)
          by_cases ho : off = 0
          · subst ho; simp only [↓reduceIte] at hprev ⊢; subst hprev
            simp only [zero_mul, Nat.zero_div, Nat.cast_zero, zero_div, add_zero]
            exact hm0
          · simp only [ho, ↓reduceIte] at hprev ⊢
            have h1 := nat_div_cast_le (prev * qj) 1000000
            have h2 : (((prev * qj) / 1000000 : Nat) : ℝ) / 1000000 ≤
                dist (off - 1) * ((qj : ℝ) / 1000000) := by
              have hmul := mul_le_mul_of_nonneg_right hprev (show 0 ≤ (qj : ℝ) / 1000000 by positivity)
              have hstep : (((prev * qj) / 1000000 : Nat) : ℝ) / 1000000 ≤
                  ((prev : ℝ) / 1000000) * ((qj : ℝ) / 1000000) := by
                have hcast : ((prev * qj : Nat) : ℝ) = (prev : ℝ) * (qj : ℝ) := Nat.cast_mul prev qj
                linarith
              exact hstep.trans hmul
            linarith
      | succ h' =>
          simp only [convStepS6Go, List.getD, List.getElem?_cons_succ, List.getElem?_nil,
            Option.getD_none, Nat.cast_zero, zero_div]
          have hz : off + (h' + 1) ≠ 0 := by omega
          have hcur_nn := hd_nn (h' + 1)
          have hprev_nn : 0 ≤ dist (off + (h' + 1) - 1) := by
            rw [show off + (h' + 1) - 1 = off + h' by omega]; exact hd_nn h'
          rw [convStepReal, if_neg hz]
          have hA : 0 ≤ dist (off + (h' + 1)) * (1 - (qj : ℝ) / 1000000) :=
            mul_nonneg hcur_nn (by linarith)
          have hB : 0 ≤ dist (off + (h' + 1) - 1) * ((qj : ℝ) / 1000000) :=
            mul_nonneg hprev_nn hq0
          linarith
  | cons cur rest ih =>
      intro prev dist off hdist hprev h
      cases h with
      | zero =>
          simp only [convStepS6Go, List.getD, List.getElem?_cons_zero, Option.getD_some,
            add_zero, convStepReal]
          have hcur : (cur : ℝ) / 1000000 ≤ dist off := by simpa using hdist 0
          by_cases ho : off = 0
          · subst ho; simp only [↓reduceIte] at hprev ⊢; subst hprev
            have h0 := floor_div_S6_le_conv (prev := 0) hqj hcur (b := 0) (by simp)
            linarith
          · simp only [ho, ↓reduceIte] at hprev ⊢
            exact floor_div_S6_le_conv hqj hcur hprev
      | succ h' =>
          simp only [convStepS6Go, List.getD, List.getElem?_cons_succ]
          have hres := ih cur dist (off + 1)
            (fun k ↦ by
              have := hdist (k + 1)
              simpa [show off + (k + 1) = off + 1 + k by omega] using this)
            (by simpa using hdist 0) h'
          simpa [show off + 1 + h' = off + (h' + 1) by omega] using hres

private lemma convPartsS6_le_convReal (phiBps : Nat) (parts : List Nat) :
    ∀ h, ((convPartsS6 phiBps parts).getD h 0 : ℝ) / 1000000 ≤
      convReal (parts.map fun cj ↦ ((sinSqLoS9 phiBps cj / 1000 : Nat) : ℝ) / 1000000) h := by
  have hgen : ∀ (ps : List Nat) (accN : List Nat) (accR : Nat → ℝ),
      (∀ h, (accN.getD h 0 : ℝ) / 1000000 ≤ accR h) →
      ∀ h, ((ps.foldl (fun conv cj ↦ convStepS6 (sinSqLoS9 phiBps cj / 1000) conv) accN).getD h 0 : ℝ) / 1000000 ≤
        convRealAux accR (ps.map fun cj ↦ ((sinSqLoS9 phiBps cj / 1000 : Nat) : ℝ) / 1000000) h := by
    intro ps
    induction ps with
    | nil => intro accN accR hacc h; exact hacc h
    | cons cj rest ih =>
        intro accN accR hacc h
        simp only [List.foldl_cons, List.map_cons, convRealAux]
        apply ih
        intro k
        have hqj_le : sinSqLoS9 phiBps cj / 1000 ≤ 1000000 := by
          have hle : sinSqLoS9 phiBps cj ≤ 1000000000 := by
            unfold sinSqLoS9; dsimp only; split_ifs <;> omega
          omega
        simpa [convStepS6] using convStepS6Go_le (sinSqLoS9 phiBps cj / 1000) hqj_le accN 0 accR 0
          (by simpa using hacc) rfl k
  apply hgen parts [1000000] (fun h ↦ if h = 0 then 1 else 0)
  intro h
  cases h with
  | zero => norm_num
  | succ h' => simp

/-- Exact integer-partition probability `W_P / m^r` in the `m`-slice multinomial limit. -/
noncomputable def partProbReal (m r : Nat) (P : PartEntry) : ℝ :=
  if P.parts.length > m then 0
  else ((P.mult * fallingNat m P.parts.length : Nat) : ℝ) / ((m ^ r : Nat) : ℝ)

private lemma sumConvGainAux_le (mi : Fin 11) {r : Nat} (hr : r ≤ 8)
    (hmono : ∀ h ≤ r, (rowTreeOf mi).getU (r - h) ≤ (rowTreeOf mi).getU r)
    (l : List Nat) (dist : Nat → ℝ) (hlen : l.length ≤ r + 1)
    (hdist : ∀ h, (l.getD h 0 : ℝ) / 1000000 ≤ dist h) :
    ∀ (start : Nat),
      ((sumConvGainAux (rowTreeOf mi) r ((rowTreeOf mi).getU r) start (l.drop start) : Nat) : ℝ) /
          (1000000 * 1000000 : ℝ) ≤
        ∑ h ∈ Finset.Ico start l.length,
          dist h * (certU mi r - certU mi (r - h)) := by
  intro start
  have haux : ∀ (rem s : Nat) (sub : List Nat),
      sub.length = rem → s + rem = l.length → sub = l.drop s →
      ((sumConvGainAux (rowTreeOf mi) r ((rowTreeOf mi).getU r) s sub : Nat) : ℝ) /
          (1000000 * 1000000 : ℝ) ≤
        ∑ h ∈ Finset.Ico s (s + rem), dist h * (certU mi r - certU mi (r - h)) := by
    intro rem
    induction rem with
    | zero =>
        intro s sub hsub _ _
        cases sub with
        | nil => simp [sumConvGainAux]
        | cons _ _ => simp at hsub
    | succ rem ih =>
        intro s sub hsub hsum heq
        cases sub with
        | nil => simp at hsub
        | cons ch rest =>
            have hrest_eq : rest = l.drop (s + 1) := by
              have h1 := congrArg List.tail heq
              simpa [List.tail_drop] using h1
            have hch_eq : l.getD s 0 = ch := by
              have h1 : (l.drop s)[0]? = some ch := by rw [← heq]; rfl
              rw [List.getElem?_drop, add_zero] at h1
              simp [List.getD, h1]
            have hch_le : (ch : ℝ) / 1000000 ≤ dist s := by rw [← hch_eq]; exact hdist s
            have hih := ih (s + 1) rest (by simpa using hsub) (by omega) hrest_eq
            have hsplit : ∑ h ∈ Finset.Ico s (s + (rem + 1)),
                dist h * (certU mi r - certU mi (r - h)) =
                dist s * (certU mi r - certU mi (r - s)) +
                ∑ h ∈ Finset.Ico (s + 1) (s + 1 + rem),
                  dist h * (certU mi r - certU mi (r - h)) := by
              rw [show s + (rem + 1) = s + 1 + rem by omega,
                Finset.sum_eq_sum_Ico_succ_bot (show s < s + 1 + rem by omega)]
            rw [hsplit]
            simp only [sumConvGainAux, Nat.cast_add, add_div]
            have hhead : ((if s == 0 then 0 else ch * ((rowTreeOf mi).getU r - (rowTreeOf mi).getU (r - s)) : Nat) : ℝ) /
                (1000000 * 1000000 : ℝ) ≤ dist s * (certU mi r - certU mi (r - s)) := by
              by_cases hs0 : s = 0
              · subst hs0; simp [certU]
              · have hbeq : (s == 0) = false := beq_false_of_ne hs0
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                have hle_u : (rowTreeOf mi).getU (r - s) ≤ (rowTreeOf mi).getU r := hmono s (by omega)
                have hdiff : certU mi r - certU mi (r - s) =
                    (((rowTreeOf mi).getU r - (rowTreeOf mi).getU (r - s) : Nat) : ℝ) / 1000000 := by
                  simp only [certU, Nat.cast_sub hle_u]; ring
                rw [hdiff, Nat.cast_mul]
                have hmul := mul_le_mul_of_nonneg_right hch_le
                  (show 0 ≤ (((rowTreeOf mi).getU r - (rowTreeOf mi).getU (r - s) : Nat) : ℝ) / 1000000 by positivity)
                linarith
            linarith
  by_cases hs : start ≤ l.length
  · have h := haux (l.length - start) start (l.drop start) (by simp) (by omega) rfl
    simpa [show start + (l.length - start) = l.length by omega] using h
  · have hd : l.drop start = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]; simp [sumConvGainAux, Finset.Ico_eq_empty (by omega : ¬ start < l.length)]

/-- **Soundness of Action 2 (Exact Partitions `r ≤ 8` + Stochastic Dominance, `0` `sorry`!):**
Proves that `checkAct2 = true` implies the exact real Bellman gain inequality using the TRUE
`Real.sin ((phiBps / 10000) * √c)^2` firing probabilities across all partitions of `r ≤ 8`! -/
theorem checkAct2_sound (mi : Fin 11) {r phiBps : Nat}
    (hmono_all : ∀ a b, a ≤ b → b ≤ 1024 → (rowTreeOf mi).getU a ≤ (rowTreeOf mi).getU b)
    (hok : checkAct2 (gridVal mi) (rowTreeOf mi) r phiBps = true) :
    2 ≤ gridVal mi ∧ 2 ≤ r ∧ r ≤ 8 ∧ 100 ≤ phiBps ∧
    ((phiBps : ℝ) / 20000) ≤
      ((partitionsOf r).map fun P ↦
        partProbReal (gridVal mi) r P *
          ∑ h ∈ Finset.range (P.parts.length + 1),
            convReal (P.parts.map fun (cj : Nat) ↦
              (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2) h *
              (certU mi r - certU mi (r - h))).sum := by
  unfold checkAct2 at hok
  try dsimp only at hok
  split_ifs at hok with hguard hmono_chk
  all_goals try contradiction
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hguard
    have ⟨⟨⟨hm, hr2⟩, hr8⟩, hphi⟩ := hguard
    refine ⟨hm, hr2, hr8, hphi, ?_⟩
    set m := gridVal mi
    have hmono_r : ∀ h ≤ r, (rowTreeOf mi).getU (r - h) ≤ (rowTreeOf mi).getU r :=
      fun h hh ↦ hmono_all (r - h) r (Nat.sub_le r h) (by omega)
    have hg_mono : ∀ h, certU mi r - certU mi (r - h) ≤ certU mi r - certU mi (r - (h + 1)) := by
      intro h
      have : (rowTreeOf mi).getU (r - (h + 1)) ≤ (rowTreeOf mi).getU (r - h) :=
        hmono_all (r - (h + 1)) (r - h) (by omega) (by omega)
      simp only [certU]; have : ((rowTreeOf mi).getU (r - (h + 1)) : ℝ) ≤ ((rowTreeOf mi).getU (r - h) : ℝ) :=
        by exact_mod_cast this
      linarith
    -- Every partition `P ∈ partitionsOf r` has `P.parts.length ≤ r`:
    have hplen : ∀ P ∈ partitionsOf r, P.parts.length ≤ r := by
      have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hconv_len : ∀ (ps : List Nat) (l : List Nat),
        (ps.foldl (fun conv cj ↦ convStepS6 (sinSqLoS9 phiBps cj / 1000) conv) l).length =
          l.length + ps.length := by
      intro ps
      induction ps with
      | nil => intro l; simp
      | cons cj rest ih =>
          intro l
          have hstep : ∀ (qj oneM prev : Nat) (xs : List Nat),
              (convStepS6Go qj oneM prev xs).length = xs.length + 1 := by
            intro qj oneM prev xs; induction xs generalizing prev with
            | nil => rfl
            | cons x xs' ihx => simp [convStepS6Go, ihx]
          rw [List.foldl_cons, ih]
          simp only [convStepS6, hstep, List.length_cons]
          omega
    -- Show foldl sum ≤ exact real sum over `partitionsOf r`:
    have hfold : ∀ (ps : List PartEntry) (acc : Nat),
        (∀ P ∈ ps, P.parts.length ≤ r) →
        ((ps.foldl (fun acc P ↦
          let k := P.parts.length
          if k > m then acc
          else
            let pPartS6 := (P.mult * fallingNat m k * 1000000) / m ^ r
            if pPartS6 == 0 then acc
            else
              let conv := convPartsS6 phiBps P.parts
              let partGain := sumConvGainAux (rowTreeOf mi) r ((rowTreeOf mi).getU r) 0 conv
              acc + (pPartS6 * partGain) / 1000000) acc : Nat) : ℝ) / (1000000 * 1000000 : ℝ) ≤
        (acc : ℝ) / (1000000 * 1000000 : ℝ) +
          (ps.map fun P ↦
            partProbReal m r P *
              ∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map fun (cj : Nat) ↦
                  (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2) h *
                  (certU mi r - certU mi (r - h))).sum := by
      intro ps
      induction ps with
      | nil => intro acc _; simp
      | cons P rest ih =>
          intro acc hpl
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have hP_len : P.parts.length ≤ r := hpl P (by simp)
          have hrest_len : ∀ Q ∈ rest, Q.parts.length ≤ r := fun Q hQ ↦ hpl Q (by simp [hQ])
          have hterm_nn : 0 ≤ partProbReal m r P *
              ∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map fun (cj : Nat) ↦
                  (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2) h *
                  (certU mi r - certU mi (r - h)) := by
            have hpp_nn : 0 ≤ partProbReal m r P := by unfold partProbReal; split_ifs <;> positivity
            have hcv_nn : ∀ h, 0 ≤ convReal (P.parts.map fun (cj : Nat) ↦
                (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2) h := by
              have haux : ∀ (qs : List ℝ) (d : Nat → ℝ),
                  (∀ q ∈ qs, 0 ≤ q ∧ q ≤ 1) → (∀ h, 0 ≤ d h) → ∀ h, 0 ≤ convRealAux d qs h := by
                intro qs; induction qs with
                | nil => intro d _ hd h; exact hd h
                | cons q qs' ihq =>
                    intro d hqs hd h
                    exact ihq _ (fun x hx ↦ hqs x (by simp [hx]))
                      (convStepReal_nonneg (hqs q (by simp)).1 (hqs q (by simp)).2 hd) h
              exact haux _ _ (fun q hq ↦ by
                rw [List.mem_map] at hq; obtain ⟨cj, _, rfl⟩ := hq
                exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩)
                (fun h ↦ by split_ifs <;> norm_num)
            refine mul_nonneg hpp_nn (Finset.sum_nonneg fun h hh ↦ mul_nonneg (hcv_nn h) ?_)
            have : (rowTreeOf mi).getU (r - h) ≤ (rowTreeOf mi).getU r :=
              hmono_all (r - h) r (Nat.sub_le r h) (by omega)
            simp only [certU]; have : ((rowTreeOf mi).getU (r - h) : ℝ) ≤ ((rowTreeOf mi).getU r : ℝ) :=
              by exact_mod_cast this
            linarith
          split_ifs with hkm hp0
          · have h1 := ih acc hrest_len; linarith
          · have h1 := ih acc hrest_len; linarith
          · set k := P.parts.length
            set pPartS6 := (P.mult * fallingNat m k * 1000000) / m ^ r
            set conv := convPartsS6 phiBps P.parts
            set partGain := sumConvGainAux (rowTreeOf mi) r ((rowTreeOf mi).getU r) 0 conv
            have h1 := ih (acc + (pPartS6 * partGain) / 1000000) hrest_len
            have hpp_le : (pPartS6 : ℝ) / 1000000 ≤ partProbReal m r P := by
              have hkm' : ¬ P.parts.length > m := hkm
              simp only [partProbReal, hkm', ↓reduceIte, pPartS6, k]
              have hmr_pos : (0 : ℝ) < ((m ^ r : Nat) : ℝ) := by
                exact_mod_cast Nat.pow_pos (show 0 < m by omega)
              have hd := nat_div_cast_le (P.mult * fallingNat m P.parts.length * 1000000) (m ^ r)
              rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) hmr_pos]
              push_cast at hd ⊢; linarith
            have hclen : conv.length = k + 1 := by
              have := hconv_len P.parts [1000000]
              simpa [conv, convPartsS6, k, Nat.add_comm] using this
            have hgain_le_lo : (partGain : ℝ) / (1000000 * 1000000 : ℝ) ≤
                ∑ h ∈ Finset.range (k + 1),
                  convReal (P.parts.map fun cj ↦ ((sinSqLoS9 phiBps cj / 1000 : Nat) : ℝ) / 1000000) h *
                    (certU mi r - certU mi (r - h)) := by
              have hs := sumConvGainAux_le mi hr8 hmono_r conv
                (convReal (P.parts.map fun cj ↦ ((sinSqLoS9 phiBps cj / 1000 : Nat) : ℝ) / 1000000))
                (by omega) (convPartsS6_le_convReal phiBps P.parts) 0
              rw [List.drop_zero, hclen] at hs
              first
                | rw [← Finset.range_eq_Ico] at hs
                | rw [Nat.Ico_zero_eq_range] at hs
                | simp only [Nat.Ico_zero_eq_range] at hs
              exact hs
            have hdom :
                ∑ h ∈ Finset.range (k + 1),
                  convReal (P.parts.map fun cj ↦ ((sinSqLoS9 phiBps cj / 1000 : Nat) : ℝ) / 1000000) h *
                    (certU mi r - certU mi (r - h)) ≤
                ∑ h ∈ Finset.range (k + 1),
                  convReal (P.parts.map fun (cj : Nat) ↦
                    (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2) h *
                    (certU mi r - certU mi (r - h)) := by
              have hd := convRealAux_stoch_dom
                (P.parts.map fun cj ↦ ((sinSqLoS9 phiBps cj / 1000 : Nat) : ℝ) / 1000000)
                (P.parts.map fun (cj : Nat) ↦ (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2)
                0 (fun h ↦ if h = 0 then 1 else 0) (by simp)
                (fun i h1 h2 ↦ by
                  have hi : i < P.parts.length := by simpa using h1
                  simp only [List.getElem_map]
                  have hsin := sinSqLoS9_sound phiBps P.parts[i]
                  have hdiv := nat_div_cast_le (sinSqLoS9 phiBps P.parts[i]) 1000
                  refine ⟨by positivity, ?_, Real.sin_sq_le_one _⟩
                  push_cast at hdiv
                  linarith)
                (fun h ↦ by split_ifs <;> norm_num)
                (fun h hh ↦ by rw [if_neg (by omega)])
                (fun h ↦ certU mi r - certU mi (r - h)) hg_mono
              simpa [convReal, k] using hd
            have hmul_le : (((pPartS6 * partGain) / 1000000 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) ≤
                partProbReal m r P *
                  ∑ h ∈ Finset.range (k + 1),
                    convReal (P.parts.map fun (cj : Nat) ↦
                      (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (cj : ℝ))) ^ 2) h *
                      (certU mi r - certU mi (r - h)) := by
              have hd := nat_div_cast_le (pPartS6 * partGain) 1000000
              have hprod := mul_le_mul hpp_le (hgain_le_lo.trans hdom)
                (by positivity) (by unfold partProbReal; split_ifs <;> positivity)
              have hcast : ((pPartS6 * partGain : Nat) : ℝ) = (pPartS6 : ℝ) * (partGain : ℝ) :=
                Nat.cast_mul _ _
              have hstep : (((pPartS6 * partGain) / 1000000 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) ≤
                  ((pPartS6 : ℝ) / 1000000) * ((partGain : ℝ) / (1000000 * 1000000 : ℝ)) := by
                linarith
              exact hstep.trans hprod
            have hadd_cast : ((acc + (pPartS6 * partGain) / 1000000 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) =
                (acc : ℝ) / (1000000 * 1000000 : ℝ) +
                  (((pPartS6 * partGain) / 1000000 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) := by
              push_cast; ring
            linarith
    have hf := hfold (partitionsOf r) 0 hplen
    simp only [Nat.cast_zero, zero_div, zero_add] at hf
    have hok_nat : 50 * phiBps * 1000000 ≤
        (partitionsOf r).foldl (fun acc P ↦
          let k := P.parts.length
          if k > m then acc
          else
            let pPartS6 := (P.mult * fallingNat m k * 1000000) / m ^ r
            if pPartS6 == 0 then acc
            else
              let conv := convPartsS6 phiBps P.parts
              let partGain := sumConvGainAux (rowTreeOf mi) r ((rowTreeOf mi).getU r) 0 conv
              acc + (pPartS6 * partGain) / 1000000) 0 := by
      simpa [m] using of_decide_eq_true hok
    have hokR : ((50 * phiBps * 1000000 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) ≤
        (((partitionsOf r).foldl (fun acc P ↦
          let k := P.parts.length
          if k > m then acc
          else
            let pPartS6 := (P.mult * fallingNat m k * 1000000) / m ^ r
            if pPartS6 == 0 then acc
            else
              let conv := convPartsS6 phiBps P.parts
              let partGain := sumConvGainAux (rowTreeOf mi) r ((rowTreeOf mi).getU r) 0 conv
              acc + (pPartS6 * partGain) / 1000000) 0 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hok_nat) (by positivity)
    have hwave : ((50 * phiBps * 1000000 : Nat) : ℝ) / (1000000 * 1000000 : ℝ) =
        (phiBps : ℝ) / 20000 := by push_cast; ring
    linarith

/-- Exact 1D binomial PMF matching `FindAllConcaveTangent.binomialPMF`. -/
noncomputable def binomPMF (r c : Nat) (p : ℝ) : ℝ :=
  (r.choose c : ℝ) * p ^ c * (1 - p) ^ (r - c)

private lemma smallBin_step_le {m r c t : Nat} (hm : 2 ≤ m) (hcr : c ≤ r) (hc1 : 1 ≤ c)
    (ht : (t : ℝ) / 1000000000 ≤ binomPMF r (c - 1) (1 / (m : ℝ))) :
    (((t * (r + 1 - c)) / (c * (m - 1)) : Nat) : ℝ) / 1000000000 ≤ binomPMF r c (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  set p : ℝ := 1 / (m : ℝ)
  set q : ℝ := ((m - 1 : Nat) : ℝ) / (m : ℝ)
  have h1m : 1 - p = q := by
    simp only [p, q]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hm_pos.ne']
  have hchoose : ((r.choose c : Nat) : ℝ) * (c : ℝ) =
      ((r.choose (c - 1) : Nat) : ℝ) * ((r + 1 - c : Nat) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq r (c - 1)
    have h1 : c - 1 + 1 = c := by omega
    have h2 : r - (c - 1) = r + 1 - c := by omega
    rw [h1, h2] at hnat
    exact_mod_cast hnat
  have hratio : binomPMF r c p =
      binomPMF r (c - 1) p * (((r + 1 - c : Nat) : ℝ) / ((c : ℝ) * ((m - 1 : Nat) : ℝ))) := by
    unfold binomPMF
    rw [h1m]
    have hpc : p ^ c = p ^ (c - 1) * p := by
      rw [← pow_succ, show c - 1 + 1 = c by omega]
    have hpq : q ^ (r - (c - 1)) = q ^ (r - c) * q := by
      rw [← pow_succ, show r - c + 1 = r - (c - 1) by omega]
    have hp_div_q : p / q = 1 / ((m - 1 : Nat) : ℝ) := by
      simp only [p, q]; field_simp [hm_pos.ne', hm1_pos.ne']
    have hq_ne : q ≠ 0 := by simp only [q]; exact (div_pos hm1_pos hm_pos).ne'
    rw [hpc, hpq]
    calc (r.choose c : ℝ) * (p ^ (c - 1) * p) * q ^ (r - c)
        = ((r.choose c : ℝ) * (c : ℝ)) * (p ^ (c - 1) * q ^ (r - c)) * (p / (c : ℝ)) := by
            field_simp [hc_pos.ne'] <;> ring
      _ = ((r.choose (c - 1) : ℝ) * ((r + 1 - c : Nat) : ℝ)) *
            (p ^ (c - 1) * q ^ (r - c)) * (p / (c : ℝ)) := by rw [hchoose]
      _ = (r.choose (c - 1) : ℝ) * p ^ (c - 1) * (q ^ (r - c) * q) *
            (((r + 1 - c : Nat) : ℝ) / ((c : ℝ) * ((m - 1 : Nat) : ℝ))) := by
            have hpq_id : p = q * (1 / ((m - 1 : Nat) : ℝ)) := by
              rw [← hp_div_q]; field_simp [hq_ne]
            rw [hpq_id]; ring
  have hdiv := nat_div_cast_le (t * (r + 1 - c)) (c * (m - 1))
  rw [hratio]
  have hmul := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ((r + 1 - c : Nat) : ℝ) / ((c : ℝ) * ((m - 1 : Nat) : ℝ)) by positivity)
  have hstep : (((t * (r + 1 - c)) / (c * (m - 1)) : Nat) : ℝ) / 1000000000 ≤
      ((t : ℝ) / 1000000000) * (((r + 1 - c : Nat) : ℝ) / ((c : ℝ) * ((m - 1 : Nat) : ℝ))) := by
    have hd_pos : (0 : ℝ) < ((c * (m - 1) : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hc1 (by omega)
    rw [show ((t : ℝ) / 1000000000) * (((r + 1 - c : Nat) : ℝ) / ((c : ℝ) * ((m - 1 : Nat) : ℝ))) =
      ((t * (r + 1 - c) : Nat) : ℝ) / (1000000000 * ((c * (m - 1) : Nat) : ℝ)) by push_cast; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hstep.trans hmul

private lemma smallBinLoop_sound (m r phiBps : Nat) (hm : 2 ≤ m) :
    ∀ (rem c t acc : Nat), 1 ≤ c → c + rem ≤ r + 1 →
      (t : ℝ) / 1000000000 ≤ binomPMF r (c - 1) (1 / (m : ℝ)) →
      ((smallBinLoop m r phiBps rem c t acc : ℝ) - (acc : ℝ)) / 1000000000 ≤
        ∑ j ∈ Finset.Ico c (c + rem),
          binomPMF r j (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (j : ℝ))) ^ 2 := by
  intro rem
  induction rem with
  | zero => intro c t acc _ _ _; simp [smallBinLoop]
  | succ rem ih =>
      intro c t acc hc1 hbound ht
      unfold smallBinLoop
      dsimp only
      set tNext := (t * (r + 1 - c)) / (c * (m - 1))
      have hterm_nn : ∀ j, 0 ≤ binomPMF r j (1 / (m : ℝ)) *
          (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (j : ℝ))) ^ 2 := by
        intro j
        have hm1 : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (show 0 < m by omega))]; exact_mod_cast (by omega : 1 ≤ m)
        unfold binomPMF; positivity
      by_cases hlt : tNext < 1000
      · rw [if_pos hlt, sub_self, zero_div]
        exact Finset.sum_nonneg fun j _ ↦ hterm_nn j
      · rw [if_neg hlt]
        have htNext : (tNext : ℝ) / 1000000000 ≤ binomPMF r c (1 / (m : ℝ)) :=
          smallBin_step_le hm (by omega) hc1 ht
        have hpc := sinSqLoS9_sound phiBps c
        have hstep_le :
            (((if sinSqLoS9 phiBps c > 0 then acc + (tNext * sinSqLoS9 phiBps c) / 1000000000 else acc) : Nat) : ℝ) / 1000000000 -
              (acc : ℝ) / 1000000000 ≤
            binomPMF r c (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ))) ^ 2 := by
          split_ifs
          · rw [Nat.cast_add, add_div, add_sub_cancel_left]
            exact floor_mul_div_S9_le
              (by unfold binomPMF; have : 1 / (m : ℝ) ≤ 1 := by
                    rw [div_le_one (by exact_mod_cast (show 0 < m by omega))]; exact_mod_cast (by omega : 1 ≤ m)
                  positivity)
              (sq_nonneg _) htNext hpc
          · rw [sub_self]; exact hterm_nn c
        have hih := ih (c + 1) tNext
          (if sinSqLoS9 phiBps c > 0 then acc + (tNext * sinSqLoS9 phiBps c) / 1000000000 else acc)
          (by omega) (by omega) (by simpa using htNext)
        have hsplit : ∑ j ∈ Finset.Ico c (c + (rem + 1)),
            binomPMF r j (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (j : ℝ))) ^ 2 =
            binomPMF r c (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ))) ^ 2 +
            ∑ j ∈ Finset.Ico (c + 1) (c + 1 + rem),
              binomPMF r j (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (j : ℝ))) ^ 2 := by
          rw [show c + (rem + 1) = c + 1 + rem by omega,
            Finset.sum_eq_sum_Ico_succ_bot (show c < c + 1 + rem by omega)]
        rw [hsplit]
        linarith

/-- **Soundness of Action 4 (Small-Mean 1D-Binomial Concave-Tangent, `0` `sorry`!):** -/
theorem checkAct4_sound (mi : Fin 11) {r phiBps anc : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 1024)
    (hok : checkAct4 (gridVal mi) (rowTreeOf mi) r phiBps anc = true) :
    2 ≤ gridVal mi ∧ anc < r ∧
    ((phiBps : ℝ) / 20000) + certU mi anc + (certU mi (anc + 1) - certU mi anc) *
      ((r : ℝ) - (gridVal mi : ℝ) *
        (∑ c ∈ Finset.range (r + 1),
          binomPMF r c (1 / (gridVal mi : ℝ)) *
            (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ))) ^ 2) - (anc : ℝ)) ≤
      certU mi r := by
  unfold checkAct4 at hok
  try dsimp only at hok
  split_ifs at hok with hguard hua ht0
  all_goals try contradiction
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hguard
    have ⟨hm, hanc⟩ := hguard
    refine ⟨hm, hanc, ?_⟩
    have hua_le : (rowTreeOf mi).getU anc ≤ (rowTreeOf mi).getU (anc + 1) := by omega
    set m := gridVal mi
    have ht0_le : (powFloorS9 (m - 1) m r : ℝ) / 1000000000 ≤ binomPMF r 0 (1 / (m : ℝ)) := by
      have h1 := powFloorS9_sound (num := m - 1) (den := m) (e := r) (by omega) (by omega)
      have h1m : ((m - 1 : Nat) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp [hm_pos.ne']
      simpa [binomPMF, h1m] using h1
    set K := min r 16
    set sumS9 := smallBinLoop m r phiBps K 1 (powFloorS9 (m - 1) m r) 0
    have hsum_le : (sumS9 : ℝ) / 1000000000 ≤
        ∑ c ∈ Finset.range (r + 1),
          binomPMF r c (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ))) ^ 2 := by
      have hloop := smallBinLoop_sound m r phiBps hm K 1 (powFloorS9 (m - 1) m r) 0
        (by omega) (by omega) (by simpa using ht0_le)
      simp only [Nat.cast_zero, sub_zero] at hloop
      refine hloop.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]; omega
      · intro j _ _
        have hm1 : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (show 0 < m by omega))]; exact_mod_cast (by omega : 1 ≤ m)
        unfold binomPMF; positivity
    have hEH_le : ((m * sumS9 : Nat) : ℝ) / 1000000000 ≤
        (m : ℝ) * ∑ c ∈ Finset.range (r + 1),
          binomPMF r c (1 / (m : ℝ)) * (Real.sin (((phiBps : ℝ) / 10000) * Real.sqrt (c : ℝ))) ^ 2 := by
      rw [Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg m)
    have hineq : 50 * phiBps * 1000000000 + (rowTreeOf mi).getU anc * 1000000000 +
        ((rowTreeOf mi).getU (anc + 1) - (rowTreeOf mi).getU anc) * (r - anc) * 1000000000 ≤
        (rowTreeOf mi).getU r * 1000000000 +
        ((rowTreeOf mi).getU (anc + 1) - (rowTreeOf mi).getU anc) * (m * sumS9) := by
      simpa [m, K, sumS9] using of_decide_eq_true hok
    have hineqR : ((50 * phiBps * 1000000000 + (rowTreeOf mi).getU anc * 1000000000 +
        ((rowTreeOf mi).getU (anc + 1) - (rowTreeOf mi).getU anc) * (r - anc) * 1000000000 : Nat) : ℝ) ≤
        (((rowTreeOf mi).getU r * 1000000000 +
        ((rowTreeOf mi).getU (anc + 1) - (rowTreeOf mi).getU anc) * (m * sumS9) : Nat) : ℝ) := by
      exact_mod_cast hineq
    have hdU_nn : 0 ≤ certU mi (anc + 1) - certU mi anc := by
      simp only [certU]
      have : ((rowTreeOf mi).getU anc : ℝ) ≤ ((rowTreeOf mi).getU (anc + 1) : ℝ) :=
        by exact_mod_cast hua_le
      linarith
    have hscaled : ((phiBps : ℝ) / 20000) + certU mi anc + (certU mi (anc + 1) - certU mi anc) *
        ((r : ℝ) - ((m * sumS9 : Nat) : ℝ) / 1000000000 - (anc : ℝ)) ≤ certU mi r := by
      simp only [certU, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub hua_le, Nat.cast_sub (by omega : anc ≤ r)] at hineqR ⊢
      linarith
    nlinarith [hEH_le, hdU_nn]

end BellmanCheckerAndSoundness

/-! ## 5. Pure-Kernel `decide` Certificates (`0` `native_decide`!) & Master Theorems -/

section PureKernelCertificates

/-- Exact partition weight sanity: `∑ P ∈ partitionsOf r, P.mult * falling(m, |P|) = m^r`
for all `r ∈ {2..8}` and all `m ∈ {2, 4, ..., 1024}`. -/
theorem all_rows_concave (mi : Fin 11) : checkConcaveList (rowTreeOf mi).toList1025 = true := by
  fin_cases mi
  · exact row_concave_0
  · exact row_concave_1
  · exact row_concave_2
  · exact row_concave_3
  · exact row_concave_4
  · exact row_concave_5
  · exact row_concave_6
  · exact row_concave_7
  · exact row_concave_8
  · exact row_concave_9
  · exact row_concave_10

/-- **Master Discrete Concavity Theorem (`0` `sorry`, `0` `native_decide`!):**
Directly satisfies `FindAllConcaveTangent.IsDiscreteConcave (certU mi) 1024` for ALL `11` rows! -/
theorem certU_isDiscreteConcave (mi : Fin 11) :
    ∀ j : Nat, j + 2 ≤ 1024 →
      certU mi (j + 2) - certU mi (j + 1) ≤ certU mi (j + 1) - certU mi j := by
  intro j hj
  have hcomp := all_trees_complete mi
  have hconc := all_rows_concave mi
  have h0 := RowTree.toList1025_getElem?_eq_getU (rowTreeOf mi) hcomp (idx := j) (by omega)
  have h1 := RowTree.toList1025_getElem?_eq_getU (rowTreeOf mi) hcomp (idx := j + 1) (by omega)
  have h2 := RowTree.toList1025_getElem?_eq_getU (rowTreeOf mi) hcomp (idx := j + 2) (by omega)
  have hnat := checkConcaveList_sound _ hconc j _ _ _ h0 h1 h2
  have hreal : (((rowTreeOf mi).getU j : ℝ) + ((rowTreeOf mi).getU (j + 2) : ℝ)) ≤
      2 * ((rowTreeOf mi).getU (j + 1) : ℝ) := by exact_mod_cast hnat
  simp only [certU]; linarith

theorem all_rows_monotone (mi : Fin 11) : checkMonotoneList (rowTreeOf mi).toList1025 = true := by
  fin_cases mi
  · exact row_mono_0
  · exact row_mono_1
  · exact row_mono_2
  · exact row_mono_3
  · exact row_mono_4
  · exact row_mono_5
  · exact row_mono_6
  · exact row_mono_7
  · exact row_mono_8
  · exact row_mono_9
  · exact row_mono_10

theorem row_getU_monotone (mi : Fin 11) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 1024) :
    (rowTreeOf mi).getU a ≤ (rowTreeOf mi).getU b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hcomp := all_trees_complete mi
      have hmono := all_rows_monotone mi
      have h0 := RowTree.toList1025_getElem?_eq_getU (rowTreeOf mi) hcomp (idx := a + d) (by omega)
      have h1 := RowTree.toList1025_getElem?_eq_getU (rowTreeOf mi) hcomp (idx := a + d + 1) (by omega)
      have hstep := checkMonotoneList_sound _ hmono (a + d) _ _ h0 h1
      have hprev := ih (by omega)
      rw [show a + (d + 1) = a + d + 1 by omega]
      exact hprev.trans hstep

theorem certU_monotone (mi : Fin 11) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 1024) :
    certU mi a ≤ certU mi b := by
  have hnat := row_getU_monotone mi hab hb
  simp only [certU]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by norm_num)

/-! ### All `88` Chunked Pure-Kernel Bellman `decide` Theorems (`11 rows × 8 chunks × 128 states = 11,264`, `0` `native_decide`!) -/

theorem all_chunks_verified (mi : Fin 11) (ch : Fin 8) :
    checkChunk (gridVal mi) (rowTreeOf mi) (ch.val * 128 + 1) (policyChunk mi ch) = true := by
  fin_cases mi <;> fin_cases ch
  · exact bell_0_0
  · exact bell_0_1
  · exact bell_0_2
  · exact bell_0_3
  · exact bell_0_4
  · exact bell_0_5
  · exact bell_0_6
  · exact bell_0_7
  · exact bell_1_0
  · exact bell_1_1
  · exact bell_1_2
  · exact bell_1_3
  · exact bell_1_4
  · exact bell_1_5
  · exact bell_1_6
  · exact bell_1_7
  · exact bell_2_0
  · exact bell_2_1
  · exact bell_2_2
  · exact bell_2_3
  · exact bell_2_4
  · exact bell_2_5
  · exact bell_2_6
  · exact bell_2_7
  · exact bell_3_0
  · exact bell_3_1
  · exact bell_3_2
  · exact bell_3_3
  · exact bell_3_4
  · exact bell_3_5
  · exact bell_3_6
  · exact bell_3_7
  · exact bell_4_0
  · exact bell_4_1
  · exact bell_4_2
  · exact bell_4_3
  · exact bell_4_4
  · exact bell_4_5
  · exact bell_4_6
  · exact bell_4_7
  · exact bell_5_0
  · exact bell_5_1
  · exact bell_5_2
  · exact bell_5_3
  · exact bell_5_4
  · exact bell_5_5
  · exact bell_5_6
  · exact bell_5_7
  · exact bell_6_0
  · exact bell_6_1
  · exact bell_6_2
  · exact bell_6_3
  · exact bell_6_4
  · exact bell_6_5
  · exact bell_6_6
  · exact bell_6_7
  · exact bell_7_0
  · exact bell_7_1
  · exact bell_7_2
  · exact bell_7_3
  · exact bell_7_4
  · exact bell_7_5
  · exact bell_7_6
  · exact bell_7_7
  · exact bell_8_0
  · exact bell_8_1
  · exact bell_8_2
  · exact bell_8_3
  · exact bell_8_4
  · exact bell_8_5
  · exact bell_8_6
  · exact bell_8_7
  · exact bell_9_0
  · exact bell_9_1
  · exact bell_9_2
  · exact bell_9_3
  · exact bell_9_4
  · exact bell_9_5
  · exact bell_9_6
  · exact bell_9_7
  · exact bell_10_0
  · exact bell_10_1
  · exact bell_10_2
  · exact bell_10_3
  · exact bell_10_4
  · exact bell_10_5
  · exact bell_10_6
  · exact bell_10_7

/-- **Master Bellman Verification Theorem (ALL `11,264` states, `0` `sorry`, `0` `native_decide`!):** -/
theorem all_bellman_nat_verified (mi : Fin 11) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 1024) :
    ∃ st : PolicyStep, checkStepNat (gridVal mi) (rowTreeOf mi) r st = true := by
  let ch : Fin 8 := ⟨(r - 1) / 128, by omega⟩
  let off : Nat := (r - 1) % 128
  have hchk := all_chunks_verified mi ch
  have hlen := all_chunks_len_128 mi ch
  have ⟨st, _, hok⟩ := checkChunk_sound (gridVal mi) (rowTreeOf mi) (policyChunk mi ch)
    (ch.val * 128 + 1) off hchk (by rw [hlen]; omega)
  have hr_eq : ch.val * 128 + 1 + off = r := by
    dsimp only [ch, off]; omega
  rw [hr_eq] at hok
  exact ⟨st, hok⟩

/-- **Master `121`-Cell Ratio Theorem (`0` `sorry`, `0` `native_decide`!):**
For EVERY `(mi, ki) : Fin 11 × Fin 11`,
`certU mi (gridVal ki) ≤ ((relCostBps mi ki - 14 : ℝ) / 10000) * (π / 4) * hSqrt (gridVal ki)`! -/
theorem certU_le_relCostBps_mul_vanilla (mi ki : Fin 11) :
    certU mi (gridVal ki) ≤
      (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) := by
  have hnat := (all_121_relCostBps_nat mi ki).2
  have hpi : (3141592 : ℝ) / 1000000 ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hh := hSqrtLo_le_hSqrt ki
  have hnatR : ((rowTreeOf mi).getU (gridVal ki) : ℝ) * 40000000000000 ≤
      ((relCostBps mi ki - 14 : Nat) : ℝ) * 3141592 * (hSqrtLoTable ki : ℝ) := by
    exact_mod_cast hnat
  have hstep1 : certU mi (gridVal ki) ≤
      (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) * ((3141592 : ℝ) / 4000000) *
        ((hSqrtLoTable ki : ℝ) / 1000000000) := by
    simp only [certU]; linarith
  have hstep2 : ((3141592 : ℝ) / 4000000) * ((hSqrtLoTable ki : ℝ) / 1000000000) ≤
      (Real.pi / 4) * hSqrt (gridVal ki) := by
    exact mul_le_mul (by linarith) hh (by positivity) (by positivity)
  have hcoef : 0 ≤ (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) := by positivity
  calc certU mi (gridVal ki)
      ≤ (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) *
          (((3141592 : ℝ) / 4000000) * ((hSqrtLoTable ki : ℝ) / 1000000000)) := by linarith
    _ ≤ (((relCostBps mi ki - 14 : Nat) : ℝ) / 10000) * ((Real.pi / 4) * hSqrt (gridVal ki)) :=
        mul_le_mul_of_nonneg_left hstep2 hcoef
    _ = _ := by ring

end PureKernelCertificates

end QuantumComputation.Algorithms.Grover.FindAllExactVerifier
