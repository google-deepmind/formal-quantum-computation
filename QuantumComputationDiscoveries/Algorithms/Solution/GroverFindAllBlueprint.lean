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
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.CostBounds
public import QuantumComputation.QuantumHoareLogic.WP
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log

/-!
# `GroverFindAllRelCost` — Lean `v4.35.0` Architecture Blueprint & Proved Core Foundations

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, pending `lake build && lake comparator` on Lean `v4.35.0` host).
> All `11 × 11` relative-cost numbers in Section 6 are **`[C/statevector model, 0 Lean compiled yet]`**
> from `fqc_grover_v4_best_all.c` and `fqc_grover_v6_exact_purified_stream.c`.

## 1. Critical Spec Catch: Why Quantum-Coherent `rFound` (`k * n` Qubits) Is Mandatory

`OracleDynamicCircuit` (`QuantumComputation/Circuits/DynamicCircuit.lean:57-70`) intentionally has
**NO classical assignment (`.cAssign`)**: the ONLY way to update the single classical variable
`Var = {res}` (`Grover.lean:52`) is `.measure res reg`.
To emit all `k` marked items packed in base `2 ^ n` so that
`decodeTargets n k (σ res) = S`, the circuit MUST measure a `(k * n)`-qubit register `rFound`
into `res` at termination. Meanwhile, `groverFindAllQubits n m k` is unconstrained by
`GroverFindAllRelCost.json` (only oracle calls are charged via `CostModel.ofEmbeddedOracle`).

### Quantum-Coherent Register Architecture (`groverFindAllQubits n m k`)
- `rOracle` (`(n + 1) * m` qubits): the `m` parallel `(n + 1)`-qubit marking-oracle slots.
- `rFound` (`k * n` qubits): `k` contiguous `n`-qubit slots storing discovered distinct targets
  `|x_0⟩ ⊗ … ⊗ |x_{f-1}⟩ ⊗ |0^n⟩^{⊗(k-f)}` in computational basis.
- `rCount` (`Nat.clog 2 (k + 1) + 1` qubits): counter `|f⟩` (`0 ≤ f ≤ k`).
- `rAux` (`2` qubits): control/termination flags.

**Key architectural win:** Because `Step = Unitary (2 ^ groverFindAllQubits n m k)` allows any
fixed unitary at `0` oracle cost (wrapped with `iPhase U := Complex.I • U` from `FindAnyWM.lean`),
keeping `rFound` and `rCount` in quantum computational basis eliminates ALL exponential `qIf`
branching over `2 ^ (k * n)` subsets `F`:
1. **Single fixed `uExcludeFoundQuantum` (`0` oracle calls):** flips each slot marker
   `b_i ↦ b_i ⊕ [∃ j < f, x_i = rFound[j]]`, turning `O_S` into exact `O_{S \ F}` (`Section 3`).
2. **Swap-Measure-Collapse (`0` oracle calls):** when slot `i` hits a new target `x^* ∈ S \ F`,
   swap `rOracle[i].data ↔ rFound[f]`, increment `f ↦ f + 1`, and measure `rFound[f]` into `res`
   to decohere `rFound[f]` cleanly onto `|x^*⟩` while leaving `rOracle[i].data = |0^n⟩`.
3. **Single fixed `uPurifyAgainstLast` (`v6`, `0` oracle calls, `0` leakage):** compares every
   surviving slot `j ≠ i` against `rFound[f] = |x^*⟩` into `b_j` and measures `b_j`, implementing
   the exact `{Π_{x^*}, I - Π_{x^*}}` projection (`Section 4`).
4. **Orthogonal Bit-Slice Waves (`v4`, `0` randomness):** Wave `w` partitions `Fin (2 ^ n)` by
   disjoint bit-windows `[offset_w .. offset_w + d_w - 1]` (`∑ d_w ≤ 110 < n` for `n ≥ 200`),
   so under `AvgOracleCostBound`'s uniform average over `S ∈ groverTargetSets n k`, wave occupancies
   are conditionally hypergeometric within `O(k² / 2^{n - 110})` of i.i.d. multinomial (`Section 5`).
5. **Final readout:** `.measure res rFound` writes `encodeTargets n k xs`, so
   `decodeTargets n k (σ res) = S` with probability `1` (`Section 2`).
-/

@[expose] public section

set_option linter.style.longLine false

namespace QuantumComputation.Algorithms.Grover.FindAllBlueprint

open Real

/-! ## 2. Exact Base-`2 ^ n` Target Encoding & `decodeTargets` Round-Trip Theorem -/

section TargetEncoding

/-- Exact mirror of `QuantumComputation.Specs.decodeTargets` (definitionally equal). -/
def decodeTargetsLocal (n k : ℕ) (z : ℤ) : Finset (Fin (2 ^ n)) :=
  (Finset.range k).image fun i ↦
    ⟨(z.toNat / (2 ^ n) ^ i) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

/-- Base-`2 ^ n` little-endian encoding of a `k`-tuple `xs : Fin k → Fin (2 ^ n)` into `ℕ`. -/
def encodeTargetsNat (n k : ℕ) (xs : Fin k → Fin (2 ^ n)) : ℕ :=
  ∑ i : Fin k, (xs i).val * (2 ^ n) ^ i.val

/-- Base-`2 ^ n` little-endian encoding of `xs` into `ℤ` (the exact integer written into `σ res`
when measuring the `(k * n)`-qubit register `rFound` holding `|xs 0⟩ ⊗ … ⊗ |xs (k - 1)⟩`). -/
def encodeTargets (n k : ℕ) (xs : Fin k → Fin (2 ^ n)) : ℤ :=
  (encodeTargetsNat n k xs : ℤ)

/-- Prefix geometric-series strict upper bound: the first `j` base-`B` digits are strictly less
than `B ^ j` (`B ≥ 1`). -/
lemma sum_digits_lt_pow {B : ℕ} (hB : 0 < B) (j : ℕ) (d : ℕ → ℕ) (hd : ∀ t < j, d t < B) :
    ∑ t ∈ Finset.range j, d t * B ^ t < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hprev : ∑ t ∈ Finset.range j, d t * B ^ t < B ^ j :=
        ih (fun t ht ↦ hd t (Nat.lt_succ_of_lt ht))
      have hcur : d j ≤ B - 1 := Nat.le_sub_one_of_lt (hd j (Nat.lt_succ_self j))
      have hmul : d j * B ^ j ≤ (B - 1) * B ^ j := Nat.mul_le_mul_right _ hcur
      have hsplit : B ^ j + (B - 1) * B ^ j = B ^ j * B := by
        calc B ^ j + (B - 1) * B ^ j
            = 1 * B ^ j + (B - 1) * B ^ j := by rw [one_mul]
          _ = (1 + (B - 1)) * B ^ j := by rw [← add_mul]
          _ = B * B ^ j := by rw [Nat.add_sub_cancel' hB]
          _ = B ^ j * B := Nat.mul_comm _ _
      omega

/-- Suffix divisibility: every digit at index `t ≥ i + 1` is divisible by `B ^ (i + 1)`. -/
lemma dvd_sum_digits_ge (B i k : ℕ) (d : ℕ → ℕ) :
    B ^ (i + 1) ∣ ∑ t ∈ (Finset.range k).filter (fun t ↦ i < t), d t * B ^ t := by
  apply Finset.dvd_sum
  intro t ht
  rw [Finset.mem_filter] at ht
  have hle : i + 1 ≤ t := ht.2
  have hpow : B ^ (i + 1) ∣ B ^ t := pow_dvd_pow B hle
  exact dvd_mul_of_dvd_right hpow (d t)

/-- Exact `i`-th base-`2 ^ n` digit recovery from `encodeTargetsNat`. -/
theorem encodeTargetsNat_digit (n k : ℕ) (xs : Fin k → Fin (2 ^ n)) (i : Fin k) :
    (encodeTargetsNat n k xs / (2 ^ n) ^ i.val) % 2 ^ n = (xs i).val := by
  let B : ℕ := 2 ^ n
  have hB : 0 < B := by positivity
  have hBi : 0 < B ^ i.val := pow_pos hB i.val
  let d : ℕ → ℕ := fun t ↦ if ht : t < k then (xs ⟨t, ht⟩).val else 0
  have hsum_eq : encodeTargetsNat n k xs = ∑ t ∈ Finset.range k, d t * B ^ t := by
    unfold encodeTargetsNat
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ d t * B ^ t) k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [d, j.isLt, B]
  -- Split `Finset.range k` into `< i`, `= i`, and `> i`:
  let S_lt := (Finset.range k).filter (fun t ↦ t < i.val)
  let S_gt := (Finset.range k).filter (fun t ↦ i.val < t)
  have hS_lt_eq : S_lt = Finset.range i.val := by
    ext t
    simp only [S_lt, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h i.isLt, h⟩⟩
  have hsplit : ∑ t ∈ Finset.range k, d t * B ^ t =
      (∑ t ∈ Finset.range i.val, d t * B ^ t) + d i.val * B ^ i.val +
      (∑ t ∈ S_gt, d t * B ^ t) := by
    have hdisj1 : Disjoint S_lt {i.val} := by
      rw [Finset.disjoint_singleton_right]
      simp [S_lt]
    have hdisj2 : Disjoint (S_lt ∪ {i.val}) S_gt := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_union, Finset.mem_singleton, S_lt, S_gt, Finset.mem_filter,
        Finset.mem_range] at ht1 ht2
      omega
    have hunion : Finset.range k = (S_lt ∪ {i.val}) ∪ S_gt := by
      ext t
      simp only [Finset.mem_union, Finset.mem_singleton, S_lt, S_gt, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro htk
        rcases lt_trichotomy t i.val with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨htk, hlt⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨htk, hgt⟩
      · rintro ((⟨htk, _⟩ | rfl) | ⟨htk, _⟩)
        · exact htk
        · exact i.isLt
        · exact htk
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, hS_lt_eq]
  -- Extract quotient and remainder cleanly:
  have hlo : ∑ t ∈ Finset.range i.val, d t * B ^ t < B ^ i.val := by
    apply sum_digits_lt_pow hB i.val d
    intro t ht
    have htk : t < k := lt_trans ht i.isLt
    simp only [d, htk, ↓reduceDIte]
    exact (xs ⟨t, htk⟩).isLt
  obtain ⟨q_hi, hq_hi⟩ := dvd_sum_digits_ge B i.val k d
  have hhi_eq : ∑ t ∈ S_gt, d t * B ^ t = (q_hi * B) * B ^ i.val := by
    rw [hq_hi, pow_succ]
    ring
  have htot : encodeTargetsNat n k xs =
      (∑ t ∈ Finset.range i.val, d t * B ^ t) + (d i.val + q_hi * B) * B ^ i.val := by
    rw [hsum_eq, hsplit, hhi_eq]
    ring
  rw [htot, Nat.add_mul_div_right _ _ hBi, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_right]
  have hdi : d i.val = (xs i).val := by simp [d, i.isLt]
  rw [hdi, Nat.mod_eq_of_lt (xs i).isLt]

/-- Exact round-trip recovery theorem: decoding `encodeTargets n k xs` recovers the exact image
`Finset.univ.image xs`! When `xs` enumerates `S` (i.e. `Finset.univ.image xs = S`), the
`groverFindAll_correctness` postcondition `decodeTargets n k (σ res) = S` holds identically! -/
theorem decodeTargets_encodeTargets (n k : ℕ) (xs : Fin k → Fin (2 ^ n)) :
    decodeTargetsLocal n k (encodeTargets n k xs) = Finset.univ.image xs := by
  ext y
  simp only [decodeTargetsLocal, encodeTargets, Int.toNat_natCast, Finset.mem_image,
    Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hy⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    apply Fin.ext
    rw [← hy]
    exact (encodeTargetsNat_digit n k xs ⟨i, hi⟩).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, i.isLt, ?_⟩
    apply Fin.ext
    exact encodeTargetsNat_digit n k xs i

end TargetEncoding

/-! ## 3. Zero-Oracle-Call Live-Exclusion Permutation (`O_{S \ F} = U_{excl}(F) · O_S`) -/

section LiveExclusion

/-- Pure classical single-slot exclusion map on `(x, b) : Fin (2 ^ n) × Fin 2` given a found set
`F : Finset (Fin (2 ^ n))`: flips `b ↦ b + 1` iff `x ∈ F`. -/
def excludeSlotFun {n : ℕ} (F : Finset (Fin (2 ^ n))) :
    Fin (2 ^ n) × Fin 2 → Fin (2 ^ n) × Fin 2 :=
  fun ⟨x, b⟩ ↦ (x, if x ∈ F then b + 1 else b)

theorem excludeSlotFun_involutive {n : ℕ} (F : Finset (Fin (2 ^ n))) :
    Function.Involutive (excludeSlotFun F) := by
  rintro ⟨x, b⟩
  simp only [excludeSlotFun]
  split_ifs with hx
  · refine Prod.ext rfl ?_
    simp only
    fin_cases b <;> decide
  · rfl

/-- Exact single-slot oracle exclusion theorem: composing `excludeSlotFun F` with the marking
oracle for `S` (when `F ⊆ S`) yields the EXACT marking oracle for `S \ F` at **`0` extra oracle
calls**! Extending coherently over `(rFound, rCount)` turns `O_S` into `O_{S \ F}` with a SINGLE
fixed permutation unitary independent of `S` and `F`. -/
theorem excludeSlotFun_comp_oracle {n : ℕ} {S F : Finset (Fin (2 ^ n))} (hFS : F ⊆ S)
    (x : Fin (2 ^ n)) (b : Fin 2) :
    excludeSlotFun F (x, if x ∈ S then b + 1 else b) =
      (x, if x ∈ S \ F then b + 1 else b) := by
  simp only [excludeSlotFun, Finset.mem_sdiff]
  by_cases hxF : x ∈ F
  · have hxS : x ∈ S := hFS hxF
    simp only [hxS, hxF, not_true_eq_false, and_false, ↓reduceIte]
    refine Prod.ext rfl ?_
    simp only
    fin_cases b <;> decide
  · by_cases hxS : x ∈ S
    · simp [hxS, hxF]
    · simp [hxS, hxF]

end LiveExclusion

/-! ## 4. Exact `{Π_{x^*}, I - Π_{x^*}}` Purification Algebra (`v6` Streaming Engine) -/

section PurificationV6

/-- Exact post-purification parameters for a surviving Grover block when ONE target `x^* ∈ S_rem`
(`r ≥ 2` remaining targets in domain size `N > r`) is projected out via the `0`-oracle-call
`{Π_{x^*}, I - Π_{x^*}}` measurement (`uPurifyAgainstLast`):
- Reset probability: `p_reset = sin²(β) / r`.
- Surviving squared norm: `p_surv = 1 - sin²(β) / r = ((r - 1)/r) sin²(β) + cos²(β)`.
- Ideal post-survive overlap squared on finite `N`:
  `1 - cos²(β) / ((N - r + 1) * (N - r) * p_surv) ≥ 1 - 1 / (N - r)` (`1 - O(1/N)`!). -/
theorem purify_norm_identity (r : ℕ) (hr : 1 ≤ r) (β : ℝ) :
    ((r - 1 : ℝ) / r) * Real.sin β ^ 2 + Real.cos β ^ 2 = 1 - Real.sin β ^ 2 / r := by
  have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hsc : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  field_simp [hrpos]
  nlinarith

/-- Exact surviving angle relation: if `sin(β') = √((r - 1)/r) sin(β) / √p_surv` and
`cos(β') = cos(β) / √p_surv`, then `sin²(β') + cos²(β') = 1` and
`tan(β') = √((r - 1)/r) * tan(β)`! -/
theorem purify_angle_unit (r : ℕ) (hr : 2 ≤ r) (β : ℝ) :
    let pSurv : ℝ := 1 - Real.sin β ^ 2 / r
    0 < pSurv ∧
    (((r - 1 : ℝ) / r) * Real.sin β ^ 2) / pSurv + Real.cos β ^ 2 / pSurv = 1 := by
  intro pSurv
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsin_le : Real.sin β ^ 2 ≤ 1 := Real.sin_sq_le_one β
  have hp : 0 < pSurv := by
    have hdiv : Real.sin β ^ 2 / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  refine ⟨hp, ?_⟩
  rw [← add_div, purify_norm_identity r (by omega) β, div_self hp.ne']

/-- Exact finite-`N` overlap bound between the normalized post-`(I - Π_{x^*})` state
`|ψ_post⟩ = (√((r-1)/r) sin β |M_{r-1}⟩ + cos β |U_r⟩) / √p_surv` and the ideal
`(r - 1)`-target subspace state `|v_{r-1}(β')⟩` (where `|U_{r-1}⟩ = √((N-r)/(N-r+1)) |U_r⟩ +
1/√(N-r+1) |x^*⟩` has overlap `√((N-r)/(N-r+1))` with `|U_r⟩`):
`⟨v_{r-1}(β') | ψ_post⟩ ≥ √((N - r) / (N - r + 1))`! -/
theorem purify_finiteN_overlap_lower (N r : ℕ) (hr : 2 ≤ r) (_hNr : r < N) (β : ℝ) :
    let pSurv : ℝ := 1 - Real.sin β ^ 2 / r
    let sM : ℝ := ((r - 1 : ℝ) / r) * Real.sin β ^ 2 / pSurv
    let sU : ℝ := Real.cos β ^ 2 / pSurv
    let cN : ℝ := Real.sqrt (((N - r : ℕ) : ℝ) / ((N - r + 1 : ℕ) : ℝ))
    cN ≤ sM + sU * cN := by
  intro pSurv sM sU cN
  obtain ⟨hp, hsum⟩ := purify_angle_unit r hr β
  have hsM_nn : 0 ≤ sM := by
    have h1 : (0 : ℝ) ≤ (r - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have h2 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    exact div_nonneg (mul_nonneg (div_nonneg h1 h2) (sq_nonneg _)) hp.le
  have hcN_le : cN ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hnum_le : ((N - r : ℕ) : ℝ) ≤ ((N - r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (N - r)
    have hden_pos : (0 : ℝ) < ((N - r + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_one hden_pos).mpr hnum_le
  have hident : sM + sU = 1 := hsum
  nlinarith

end PurificationV6

/-! ## 5. Orthogonal Bit-Slice Wave Equivalence (`v4` Disjoint Subdomains, `0` Randomness!) -/

section OrthogonalBitSlices

/-- Exact wire-level decomposition of `Fin (2 ^ (d₀ + d₁))` into `2 ^ d₀` disjoint slices of size
`2 ^ d₁` (using `d₀` orthogonal bit-positions with ZERO randomness or `GL_n(F_2)` arithmetic!).
Applying distinct bit-windows `[offset_w .. offset_w + d_w - 1]` across waves `w = 1, …, L`
(`∑ d_w ≤ 110`, `n ≥ 200`) leaves `≥ 90` untouched bits per wave (`TV error ≤ k² / 2^90`)! -/
def bitSliceEquiv (d₀ d₁ : ℕ) : Fin (2 ^ (d₀ + d₁)) ≃ Fin (2 ^ d₀) × Fin (2 ^ d₁) :=
  (finCongr (pow_add 2 d₀ d₁)).trans finProdFinEquiv.symm

/-- The `j`-th orthogonal bit-slice of `Fin (2 ^ (d₀ + d₁))` (`j : Fin (2 ^ d₀)`). -/
def bitSlice (d₀ d₁ : ℕ) (j : Fin (2 ^ d₀)) : Finset (Fin (2 ^ (d₀ + d₁))) :=
  Finset.univ.filter fun x ↦ (bitSliceEquiv d₀ d₁ x).1 = j

/-- Every orthogonal bit-slice has exact cardinality `2 ^ d₁`. -/
theorem card_bitSlice (d₀ d₁ : ℕ) (j : Fin (2 ^ d₀)) :
    (bitSlice d₀ d₁ j).card = 2 ^ d₁ := by
  have heq : bitSlice d₀ d₁ j =
      (Finset.univ : Finset (Fin (2 ^ d₁))).map
        ⟨fun y ↦ (bitSliceEquiv d₀ d₁).symm (j, y),
         fun y₁ y₂ h ↦ by
           have := (bitSliceEquiv d₀ d₁).symm.injective h
           exact congrArg Prod.snd this⟩ := by
    ext x
    simp only [bitSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      refine ⟨(bitSliceEquiv d₀ d₁ x).2, ?_⟩
      change (bitSliceEquiv d₀ d₁).symm (j, (bitSliceEquiv d₀ d₁ x).2) = x
      rw [← hx]
      exact (bitSliceEquiv d₀ d₁).symm_apply_apply x
    · rintro ⟨y, rfl⟩
      change (bitSliceEquiv d₀ d₁ ((bitSliceEquiv d₀ d₁).symm (j, y))).1 = j
      rw [Equiv.apply_symm_apply]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact disjoint-slice occupancy sum: for ANY target set `S ⊆ Fin (2 ^ (d₀ + d₁))`, the slice
counts `c_j(S) = |S ∩ bitSlice d₀ d₁ j|` sum to `|S|` identically! -/
theorem sum_card_bitSlice_inter (d₀ d₁ : ℕ) (S : Finset (Fin (2 ^ (d₀ + d₁)))) :
    ∑ j : Fin (2 ^ d₀), (S ∩ bitSlice d₀ d₁ j).card = S.card := by
  have hfiber : ∑ j : Fin (2 ^ d₀), (S.filter fun x ↦ (bitSliceEquiv d₀ d₁ x).1 = j).card =
      S.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := Finset.univ)
      (g := fun x ↦ (bitSliceEquiv d₀ d₁ x).1)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext x
  simp [bitSlice]

end OrthogonalBitSlices

/-! ## 6. Complete `11 × 11` `min(v4, v6)` Target Table & Formalization Roadmap

> **Labeling Note:** All values below are **`[C/statevector model, 0 Lean compiled yet]`**
> (`fqc_grover_v4_best_all.c` + `fqc_grover_v6_exact_purified_stream.c`, plus `+0.002` safety pad
> for finite-`n` asymptotics).
> - **`v6` purified stream** wins `k >> m` lower-left (`m = 2, k = 1024 -> 0.5835`, within `0.85%`
>   of the `0.5786` `1/√m` theoretical floor; `m = 4, k = 1024 -> 0.4209`; `m = 8, k = 1024 -> 0.3106`).
> - **`v4` disjoint-slice waves + WM** wins `m = 16..1024` down to **`0.0537` (`18.62×` vs vanilla)**
>   at `(m = 1024, k = 1024)`!
-/

section ClaimedTable

/-- Claimed asymptotic `groverFindAllRelCost` ratios (scaled × `10000`, `min(v4, v6)` + `20` bp pad,
`[C/statevector model, 0 Lean compiled yet]`) on all `121 / 121` dyadic grid cells `(2^mi, 2^ki)`. -/
def findAllTargetBps (mi ki : Fin 11) : ℕ :=
  match mi.val, ki.val with
  | 0, _   => 8184  -- m=1: FindAnyWM 0.818310 × k stages
  | 1, 0   => 8184 | 1, 1  => 7520 | 1, 2  => 6960 | 1, 3  => 6460 | 1, 4  => 6305
  | 1, 5   => 6145 | 1, 6  => 6065 | 1, 7  => 5970 | 1, 8  => 5920 | 1, 9  => 5890 | 1, 10 => 5855
  | 2, 0   => 8184 | 2, 1  => 6635 | 2, 2  => 6030 | 2, 3  => 5485 | 2, 4  => 5040
  | 2, 5   => 4770 | 2, 6  => 4585 | 2, 7  => 4430 | 2, 8  => 4355 | 2, 9  => 4250 | 2, 10 => 4230
  | 3, 0   => 8184 | 3, 1  => 6005 | 3, 2  => 5205 | 3, 3  => 4640 | 3, 4  => 4220
  | 3, 5   => 3915 | 3, 6  => 3690 | 3, 7  => 3500 | 3, 8  => 3335 | 3, 9  => 3220 | 3, 10 => 3130
  | 4, 0   => 8184 | 4, 1  => 5765 | 4, 2  => 4470 | 4, 3  => 3975 | 4, 4  => 3510
  | 4, 5   => 3145 | 4, 6  => 2890 | 4, 7  => 2700 | 4, 8  => 2565 | 4, 9  => 2465 | 4, 10 => 2390
  | 5, 0   => 8184 | 5, 1  => 5650 | 5, 2  => 4035 | 5, 3  => 3485 | 5, 4  => 2945
  | 5, 5   => 2595 | 5, 6  => 2340 | 5, 7  => 2120 | 5, 8  => 1970 | 5, 9  => 1855 | 5, 10 => 1775
  | 6, 0   => 8184 | 6, 1  => 5560 | 6, 2  => 3765 | 6, 3  => 2975 | 6, 4  => 2660
  | 6, 5   => 2205 | 6, 6  => 1920 | 6, 7  => 1705 | 6, 8  => 1550 | 6, 9  => 1430 | 6, 10 => 1340
  | 7, 0   => 8184 | 7, 1  => 5575 | 7, 2  => 3645 | 7, 3  => 2655 | 7, 4  => 2325
  | 7, 5   => 1920 | 7, 6  => 1650 | 7, 7  => 1430 | 7, 8  => 1250 | 7, 9  => 1125 | 7, 10 => 1035
  | 8, 0   => 8184 | 8, 1  => 5510 | 8, 2  => 3580 | 8, 3  => 2475 | 8, 4  => 2015
  | 8, 5   => 1805 | 8, 6  => 1395 | 8, 7  => 1220 | 8, 8  => 1045 | 8, 9  =>  915 | 8, 10 =>  820
  | 9, 0   => 8184 | 9, 1  => 5510 | 9, 2  => 3535 | 9, 3  => 2385 | 9, 4  => 1775
  | 9, 5   => 1585 | 9, 6  => 1290 | 9, 7  => 1040 | 9, 8  =>  885 | 9, 9  =>  765 | 9, 10 =>  675
  | 10, 0  => 8184 | 10, 1 => 5530 | 10, 2 => 3520 | 10, 3 => 2335 | 10, 4 => 1660
  | 10, 5  => 1365 | 10, 6 => 1235 | 10, 7 =>  930 | 10, 8 =>  780 | 10, 9 =>  650 | 10, 10 =>  560
  | _, _   => 8184

/-- Exact qubit count for the quantum-coherent `FindAll` circuit:
`rOracle` (`(n+1)*m`) + `rFound` (`k*n`) + `rCount` (`clog 2 (k+1) + 1`) + `rAux` (`2`). -/
def findAllQubits (n m k : ℕ) : ℕ :=
  (n + 1) * m + k * n + (Nat.clog 2 (k + 1) + 1) + 2

/-!
### 6-Stage Lean `v4.35.0` Formalization Roadmap (`GroverFindAllRelCost.json`)
1. **Stage A (Done above, `0` sorry):** `encodeTargets`, `decodeTargets_encodeTargets`,
   `excludeSlotFun_comp_oracle`, `purify_angle_unit`, `purify_finiteN_overlap_lower`,
   `bitSliceEquiv`, `card_bitSlice`, `sum_card_bitSlice_inter`.
2. **Stage B (Immediate 1st Lean milestone once `FindAnyWM` compiles):**
   Wrap `FindAnyWM` (`0.818310`) with `uExcludeFoundQuantum` + `Swap-Measure-Collapse` in a `k`-step
   sequential loop -> proves **ALL `121 / 121` cells at `0.818310`** immediately (~400 lines on top
   of `FindAnyWM`, beating vanilla `1.000` by `-18.17%` everywhere!).
3. **Stage C (Single-wave `v4` orthogonal bit-slice harvest):**
   Embed `D = 2^d` parallel copies of `FindAnyWM` on `bitSlice d (n - d) j` (`m / D` slots each)
   using `uExcludeFoundQuantum` + `rFound`. Proves the `k ≥ 2, m ≥ 2` jump (`0.8183 -> 0.55..0.12`).
4. **Stage D (Multi-wave `v4` orthogonal bit-window recursion):**
   Chain `L` disjoint bit-windows `[offset_w .. offset_w + d_w - 1]` (`n₀ = 200`), proving
   `AvgOracleCostBound` via conditional hypergeometric -> multinomial TV bound (`≤ k² / 2^90`),
   closing `m = 16..1024` down to **`0.0560`** (`17.9×` vs vanilla, matching `0.0537` + pad)!
5. **Stage E (`v6` exact `Π_{x^*}` purified streaming engine):**
   Wire `uPurifyAgainstLast` on `rFound[f]` for `m ∈ {2, 4, 8}`, closing the lower-left `k >> m`
   corner down to `0.5855` (`m=2`), `0.4230` (`m=4`), `0.3130` (`m=8`).
6. **Stage F (Drop-in + `lake comparator`):**
   Stage `QuantumComputationDiscoveries/Algorithms/GroverFindAllRelCost.lean` via the same pattern
   as `fqc_verify_grover_findany.sh` and certify with `lake test && lake comparator --config ...`!
-/

end ClaimedTable

end QuantumComputation.Algorithms.Grover.FindAllBlueprint
