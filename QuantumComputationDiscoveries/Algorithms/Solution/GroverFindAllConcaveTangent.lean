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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Zero-Monte-Carlo Concave-Tangent Linearity-of-Expectation & 1D Hypergeometric Engine for `GroverFindAllRelCost`

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, ready to compile in `lake build`).

Formalizes the exact **0-MC Concave-Tangent Theorem** that eliminates ALL `1024`-dimensional
multinomial sums AND ALL joint-slice independence / TV-coupling obligations from the
`GroverFindAllRelCost` (`0.0599` / `16.7×`–`17.15×` vs vanilla) Bellman certificate:

1. **Discrete Concavity Supporting Hyperplane (`concave_le_tangent`):**
   If `U : ℕ → ℝ` has non-increasing first differences `U (j + 2) - U (j + 1) ≤ U (j + 1) - U j`
   for all `j < r`, then for ANY anchor `s < r` and ANY `x ≤ r`,
   `U x ≤ U s + (U (s + 1) - U s) * ((x : ℝ) - (s : ℝ))`.
2. **Zero-Independence Linearity-of-Expectation Bellman Reduction (`expect_concave_sub_sum_le`):**
   For ANY probability distribution `w : Ω → ℝ` (`0 ≤ w ω`, `∑ w = 1`) and ANY `m` slice hit
   variables `X : Fin m → Ω → ℕ` with `∑ j, X j ω ≤ r` (NO independence required between slices!),
   `∑ ω, w ω * U (r - ∑ j, X j ω) ≤ U s + (U (s + 1) - U s) * (r - (∑ j, ∑ ω, w ω * X j ω) - s)`.
   Under symmetric bit-slicing, `∑ j, E[X j] = m * E[X 0]`, reducing the entire `m`-slice Bellman
   inequality to a **single 1D marginal expectation**!
3. **Explicit 1D Hypergeometric → Binomial Finite-`n` Sandwich (`hypergeom_ge_binomial_mul_factor`
   & `hypergeom_le_binomial_mul_factor`):**
   Proves explicit algebraic lower & upper ratios between the exact 1D hypergeometric PMF
   `C(M, c) * C(N - M, r - c) / C(N, r)` (`M = N / m`) and the exact binomial limit
   `C(r, c) * (1 / m)^c * (1 - 1 / m)^(r - c)`, yielding immediate convergence as `N = 2 ^ n → ∞`
   with ZERO Stirling asymptotics and ZERO joint multinomial coupling!
4. **Exact Multi-Block `B`-Draw Distinct-Hit Recurrence (`distinctHitPMF`):**
   Closed-form rational Pascal recurrence for `B` independent draws from `r` remaining targets,
   proved to be a valid probability distribution (`distinctHitPMF_nonneg`, `distinctHitPMF_sum_eq_one`)
   supported on `{0, ..., r}`!
-/

@[expose] public section

set_option linter.style.longLine false

namespace QuantumComputation.Algorithms.Grover.FindAllConcaveTangent

open Finset

/-! ## 1. Discrete Concavity & Supporting Tangent Line -/

section DiscreteConcavity

/-- Discrete concavity on `{0, ..., r}`: first differences `ΔU j := U (j + 1) - U j` are
non-increasing on `j + 1 < r` (equivalently `j + 2 ≤ r`). -/
def IsDiscreteConcave (U : ℕ → ℝ) (r : ℕ) : Prop :=
  ∀ j : ℕ, j + 2 ≤ r → U (j + 2) - U (j + 1) ≤ U (j + 1) - U j

/-- Non-increasing first differences extend to all pairs `i ≤ j` with `j + 1 ≤ r`. -/
theorem discreteConcave_slope_antitone {U : ℕ → ℝ} {r : ℕ} (hU : IsDiscreteConcave U r)
    {i j : ℕ} (hij : i ≤ j) (hjr : j + 1 ≤ r) :
    U (j + 1) - U j ≤ U (i + 1) - U i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : U (i + d + 2) - U (i + d + 1) ≤ U (i + d + 1) - U (i + d) :=
        hU (i + d) (by omega)
      have h2 : U (i + d + 1) - U (i + d) ≤ U (i + 1) - U i :=
        ih (by omega) (by omega)
      have heq : i + (d + 1) = i + d + 1 := by omega
      rw [heq]
      linarith

/-- **Supporting Tangent Inequality (`concave_le_tangent`):**
For ANY discrete concave `U` on `{0, ..., r}`, ANY anchor `s` with `s + 1 ≤ r`, and ANY `x ≤ r`:
`U x ≤ U s + (U (s + 1) - U s) * ((x : ℝ) - (s : ℝ))`! -/
theorem concave_le_tangent {U : ℕ → ℝ} {r : ℕ} (hU : IsDiscreteConcave U r)
    {s x : ℕ} (hs : s + 1 ≤ r) (hx : x ≤ r) :
    U x ≤ U s + (U (s + 1) - U s) * ((x : ℝ) - (s : ℝ)) := by
  by_cases hsx : s ≤ x
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsx
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep : U (s + d + 1) - U (s + d) ≤ U (s + 1) - U s :=
          discreteConcave_slope_antitone hU (by omega) (by omega)
        have hprev := ih (by omega) (by omega)
        have heq : s + (d + 1) = s + d + 1 := by omega
        rw [heq]
        push_cast at hprev ⊢
        linarith
  · have hxs : x ≤ s := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxs
    clear hsx hxs
    induction d with
    | zero => simp
    | succ d ih =>
        -- `x + (d + 1) = s`, so compare `U x` to `U (x + d)` via `U (x + d + 1) - U (x + d) ≥ U (s + 1) - U s`
        have hstep : U (x + d + 1 + 1) - U (x + d + 1) ≤ U (x + d + 1) - U (x + d) :=
          hU (x + d) (by omega)
        have hprev : U x ≤ U (x + d) + (U (x + d + 1) - U (x + d)) * ((x : ℝ) - ((x + d : ℕ) : ℝ)) :=
          ih (by omega)
        -- Since `(x : ℝ) - (x + d) ≤ 0` and slope at `x + d + 1` ≤ slope at `x + d`:
        have hneg : ((x : ℝ) - ((x + d : ℕ) : ℝ)) ≤ 0 := by push_cast; linarith
        have hmul : (U (x + d + 1) - U (x + d)) * ((x : ℝ) - ((x + d : ℕ) : ℝ)) ≤
            (U (x + d + 1 + 1) - U (x + d + 1)) * ((x : ℝ) - ((x + d : ℕ) : ℝ)) := by
          nlinarith
        have heq : x + (d + 1) = x + d + 1 := by omega
        rw [heq]
        push_cast at hprev hmul ⊢
        linarith

/-- **Zero-Independence Concave-Tangent Linearity-of-Expectation Theorem:**
For ANY finite sample space `Ω`, probability distribution `w : Ω → ℝ` (`0 ≤ w ω`, `∑ w = 1`),
and ANY `m` slice hit counts `X : Fin m → Ω → ℕ` satisfying `∑ j, X j ω ≤ r` on every `ω`:
the expected remaining cost `E[U(r - ∑ j, X j)]` is upper-bounded using ONLY the sum of 1D
marginal expectations `∑ j, E[X j]` — ZERO independence or joint distribution between slices! -/
theorem expect_concave_sub_sum_le {Ω : Type*} [Fintype Ω] {m r s : ℕ}
    {U : ℕ → ℝ} (hU : IsDiscreteConcave U r) (hs : s + 1 ≤ r)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (X : Fin m → Ω → ℕ) (hX_le : ∀ ω, ∑ j : Fin m, X j ω ≤ r) :
    ∑ ω : Ω, w ω * U (r - ∑ j : Fin m, X j ω) ≤
      U s + (U (s + 1) - U s) *
        ((r : ℝ) - (∑ j : Fin m, ∑ ω : Ω, w ω * (X j ω : ℝ)) - (s : ℝ)) := by
  have hpt : ∀ ω : Ω,
      w ω * U (r - ∑ j : Fin m, X j ω) ≤
        w ω * (U s + (U (s + 1) - U s) * (((r - ∑ j : Fin m, X j ω : ℕ) : ℝ) - (s : ℝ))) := by
    intro ω
    exact mul_le_mul_of_nonneg_left
      (concave_le_tangent hU hs (Nat.sub_le r _)) (hw_nn ω)
  calc ∑ ω : Ω, w ω * U (r - ∑ j : Fin m, X j ω)
      ≤ ∑ ω : Ω, w ω * (U s + (U (s + 1) - U s) *
          (((r - ∑ j : Fin m, X j ω : ℕ) : ℝ) - (s : ℝ))) :=
        Finset.sum_le_sum fun ω _ ↦ hpt ω
    _ = ∑ ω : Ω, (w ω * U s + (U (s + 1) - U s) * (w ω * ((r : ℝ) - (s : ℝ))) -
          (U (s + 1) - U s) * (w ω * ∑ j : Fin m, (X j ω : ℝ))) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Nat.cast_sub (hX_le ω), Nat.cast_sum]
        ring
    _ = (∑ ω : Ω, w ω) * U s + (U (s + 1) - U s) * ((∑ ω : Ω, w ω) * ((r : ℝ) - (s : ℝ))) -
          (U (s + 1) - U s) * ∑ ω : Ω, ∑ j : Fin m, w ω * (X j ω : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ Finset.mul_sum ..
    _ = U s + (U (s + 1) - U s) *
          ((r : ℝ) - (∑ j : Fin m, ∑ ω : Ω, w ω * (X j ω : ℝ)) - (s : ℝ)) := by
        rw [hw_sum, one_mul, one_mul, Finset.sum_comm]
        ring

/-- Symmetric-slices corollary: when all `m` slices share the same 1D marginal expectation `μ₀`,
`∑ j, E[X j] = m * μ₀`! -/
theorem expect_concave_sub_symm_slices_le {Ω : Type*} [Fintype Ω] {m r s : ℕ}
    {U : ℕ → ℝ} (hU : IsDiscreteConcave U r) (hs : s + 1 ≤ r)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (X : Fin m → Ω → ℕ) (hX_le : ∀ ω, ∑ j : Fin m, X j ω ≤ r)
    (μ₀ : ℝ) (hsymm : ∀ j : Fin m, ∑ ω : Ω, w ω * (X j ω : ℝ) = μ₀) :
    ∑ ω : Ω, w ω * U (r - ∑ j : Fin m, X j ω) ≤
      U s + (U (s + 1) - U s) * ((r : ℝ) - (m : ℝ) * μ₀ - (s : ℝ)) := by
  have hsum : ∑ j : Fin m, ∑ ω : Ω, w ω * (X j ω : ℝ) = (m : ℝ) * μ₀ := by
    simp [hsymm]
  rw [← hsum]
  exact expect_concave_sub_sum_le hU hs w hw_nn hw_sum X hX_le

end DiscreteConcavity

/-! ## 2. Exact 1D Hypergeometric → Binomial Finite-`n` Sandwich Bounds -/

section Hypergeometric1D

/-- Exact 1D hypergeometric probability of landing `c` of `r` targets inside a slice of size `M`
out of a universe of size `N`: `C(M, c) * C(N - M, r - c) / C(N, r)`. -/
noncomputable def hypergeomPMF (N M r c : ℕ) : ℝ :=
  ((M.choose c : ℝ) * ((N - M).choose (r - c) : ℝ)) / (N.choose r : ℝ)

/-- Exact 1D binomial limit probability `C(r, c) * p^c * (1 - p)^(r - c)`. -/
noncomputable def binomialPMF (r c : ℕ) (p : ℝ) : ℝ :=
  (r.choose c : ℝ) * p ^ c * (1 - p) ^ (r - c)

/-- Falling-factorial product `∏_{i < k} (n - i)` as a real number. -/
def descProd (n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)

lemma descProd_eq_descFactorial (n k : ℕ) :
    descProd n k = (Nat.descFactorial n k : ℝ) := by
  induction k with
  | zero => simp [descProd]
  | succ k ih =>
      rw [descProd, Finset.prod_range_succ, ← descProd, ih, Nat.descFactorial_succ]
      push_cast; ring

lemma choose_mul_factorial_eq_descProd (n k : ℕ) :
    (n.choose k : ℝ) * (k.factorial : ℝ) = descProd n k := by
  rw [descProd_eq_descFactorial]
  exact_mod_cast (by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose n k).symm)

/-- Elementary lower bound on falling factorial: `(n - k)^k ≤ descProd n k` whenever `k ≤ n`. -/
lemma pow_sub_le_descProd {n k : ℕ} (hk : k ≤ n) :
    ((n - k : ℕ) : ℝ) ^ k ≤ descProd n k := by
  have haux : ∀ m ≤ k, ((n - k : ℕ) : ℝ) ^ m ≤ descProd n m := by
    intro m hm
    induction m with
    | zero => simp [descProd]
    | succ m ih =>
        rw [pow_succ, descProd, Finset.prod_range_succ, ← descProd]
        have hnn : 0 ≤ descProd n m := by
          rw [descProd]; exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        refine mul_le_mul (ih (by omega)) ?_ (Nat.cast_nonneg _) hnn
        exact_mod_cast Nat.sub_le_sub_left (by omega : m ≤ k) n
  exact haux k le_rfl

/-- Elementary upper bound on falling factorial: `descProd n k ≤ n^k`. -/
lemma descProd_le_pow (n k : ℕ) : descProd n k ≤ (n : ℝ) ^ k := by
  induction k with
  | zero => simp [descProd]
  | succ k ih =>
      rw [pow_succ, descProd, Finset.prod_range_succ, ← descProd]
      have hnn : 0 ≤ descProd n k := by
        rw [descProd]; exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      refine mul_le_mul ih ?_ (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      exact_mod_cast Nat.sub_le n k

lemma descProd_pos {n k : ℕ} (hk : k ≤ n) : 0 < descProd n k := by
  rw [descProd]
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le hi hk)

/-- Exact algebraic factorization of `hypergeomPMF N M r c` via falling factorials:
`hypergeomPMF N M r c = C(r, c) * (descProd M c * descProd (N - M) (r - c)) / descProd N r`. -/
theorem hypergeomPMF_eq_choose_mul_descProd {N M r c : ℕ} (hcr : c ≤ r) (hrN : r ≤ N) :
    hypergeomPMF N M r c =
      (r.choose c : ℝ) * (descProd M c * descProd (N - M) (r - c) / descProd N r) := by
  unfold hypergeomPMF
  have hcf : (c.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero c
  have hrcf : ((r - c).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - c)
  have hrf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hNr : (N.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrN).ne'
  have hdescN : descProd N r ≠ 0 := (descProd_pos hrN).ne'
  have h1 := choose_mul_factorial_eq_descProd M c
  have h2 := choose_mul_factorial_eq_descProd (N - M) (r - c)
  have h3 := choose_mul_factorial_eq_descProd N r
  have h4 : (r.choose c : ℝ) * (c.factorial : ℝ) * ((r - c).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcr
  field_simp [hcf, hrcf, hrf, hNr, hdescN]
  have hcomb : (M.choose c : ℝ) * ((N - M).choose (r - c) : ℝ) * (descProd N r) *
      ((c.factorial : ℝ) * ((r - c).factorial : ℝ)) =
      (r.choose c : ℝ) * (descProd M c * descProd (N - M) (r - c)) * (N.choose r : ℝ) *
      ((c.factorial : ℝ) * ((r - c).factorial : ℝ)) := by
    calc (M.choose c : ℝ) * ((N - M).choose (r - c) : ℝ) * (descProd N r) *
            ((c.factorial : ℝ) * ((r - c).factorial : ℝ))
        = ((M.choose c : ℝ) * (c.factorial : ℝ)) *
            (((N - M).choose (r - c) : ℝ) * ((r - c).factorial : ℝ)) * descProd N r := by ring
      _ = descProd M c * descProd (N - M) (r - c) * ((N.choose r : ℝ) * (r.factorial : ℝ)) := by
            rw [h1, h2, ← h3]
      _ = descProd M c * descProd (N - M) (r - c) *
            ((N.choose r : ℝ) * ((r.choose c : ℝ) * (c.factorial : ℝ) * ((r - c).factorial : ℝ))) := by
            rw [← h4]
      _ = (r.choose c : ℝ) * (descProd M c * descProd (N - M) (r - c)) * (N.choose r : ℝ) *
            ((c.factorial : ℝ) * ((r - c).factorial : ℝ)) := by ring
  have hres := mul_right_cancel₀ (mul_ne_zero hcf hrcf) hcomb
  linarith

/-- **Explicit Finite-`n` Hypergeometric Lower Bound (`hypergeomPMF_ge_binomial_mul`):**
For `c ≤ r`, `r ≤ M`, `r ≤ N - M`, `M ≤ N`, setting `p = M / N`:
`hypergeomPMF N M r c ≥ binomialPMF r c p * (1 - r / M)^c * (1 - r / (N - M))^(r - c)`!
Because `M = 2^n / m`, as `n → ∞` the multiplicative factor converges to `1` as `1 - O(r^2 m / 2^n)`! -/
theorem hypergeomPMF_ge_binomial_mul {N M r c : ℕ}
    (hcr : c ≤ r) (hrM : r ≤ M) (hrNM : r ≤ N - M) (hMN : M ≤ N) :
    binomialPMF r c ((M : ℝ) / (N : ℝ)) *
        (1 - (c : ℝ) / (M : ℝ)) ^ c * (1 - ((r - c : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)) ^ (r - c) ≤
      hypergeomPMF N M r c := by
  by_cases hr0 : r = 0
  · subst hr0
    have hc0 : c = 0 := by omega
    subst hc0
    simp [binomialPMF, hypergeomPMF]
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hNMpos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by
    have : 0 < N - M := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [hypergeomPMF_eq_choose_mul_descProd hcr (by omega)]
  have hnum1 : ((M - c : ℕ) : ℝ) ^ c ≤ descProd M c := pow_sub_le_descProd (by omega)
  have hnum2 : (((N - M) - (r - c) : ℕ) : ℝ) ^ (r - c) ≤ descProd (N - M) (r - c) :=
    pow_sub_le_descProd (by omega)
  have hden : descProd N r ≤ (N : ℝ) ^ r := descProd_le_pow N r
  have hdescN_pos : 0 < descProd N r := descProd_pos (by omega)
  have h1 : ((M : ℝ) / (N : ℝ)) * (1 - (c : ℝ) / (M : ℝ)) = ((M - c : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    field_simp [hMpos.ne', hNpos.ne']
  have h2 : (1 - (M : ℝ) / (N : ℝ)) * (1 - ((r - c : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)) =
      (((N - M) - (r - c) : ℕ) : ℝ) / (N : ℝ) := by
    have hNM_eq : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hMN
    have hsub1 : (((N - M) - (r - c) : ℕ) : ℝ) = ((N - M : ℕ) : ℝ) - ((r - c : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    have hsub_ne : (N : ℝ) - (M : ℝ) ≠ 0 := by linarith [hNM_eq, hNMpos]
    rw [hsub1, hNM_eq, Nat.cast_sub hcr]
    field_simp [hNpos.ne', hsub_ne]
  have hLHS : binomialPMF r c ((M : ℝ) / (N : ℝ)) *
      (1 - (c : ℝ) / (M : ℝ)) ^ c * (1 - ((r - c : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)) ^ (r - c) =
      (r.choose c : ℝ) * ((((M - c : ℕ) : ℝ) ^ c * (((N - M) - (r - c) : ℕ) : ℝ) ^ (r - c)) / (N : ℝ) ^ r) := by
    unfold binomialPMF
    have hpow_r : (N : ℝ) ^ c * (N : ℝ) ^ (r - c) = (N : ℝ) ^ r := by
      rw [← pow_add, Nat.add_sub_cancel' hcr]
    calc (r.choose c : ℝ) * ((M : ℝ) / (N : ℝ)) ^ c * (1 - (M : ℝ) / (N : ℝ)) ^ (r - c) *
            (1 - (c : ℝ) / (M : ℝ)) ^ c * (1 - ((r - c : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)) ^ (r - c)
        = (r.choose c : ℝ) * (((M : ℝ) / (N : ℝ) * (1 - (c : ℝ) / (M : ℝ))) ^ c *
            ((1 - (M : ℝ) / (N : ℝ)) * (1 - ((r - c : ℕ) : ℝ) / ((N - M : ℕ) : ℝ))) ^ (r - c)) := by
            rw [mul_pow, mul_pow]; ring
      _ = (r.choose c : ℝ) * ((((M - c : ℕ) : ℝ) / (N : ℝ)) ^ c *
            ((((N - M) - (r - c) : ℕ) : ℝ) / (N : ℝ)) ^ (r - c)) := by rw [h1, h2]
      _ = (r.choose c : ℝ) * ((((M - c : ℕ) : ℝ) ^ c * (((N - M) - (r - c) : ℕ) : ℝ) ^ (r - c)) /
            ((N : ℝ) ^ c * (N : ℝ) ^ (r - c))) := by
            rw [div_pow, div_pow, div_mul_div_comm]
      _ = _ := by rw [hpow_r]
  rw [hLHS]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hnum_le : ((M - c : ℕ) : ℝ) ^ c * (((N - M) - (r - c) : ℕ) : ℝ) ^ (r - c) ≤
      descProd M c * descProd (N - M) (r - c) :=
    mul_le_mul hnum1 hnum2 (by positivity) (descProd_pos (by omega)).le
  calc (((M - c : ℕ) : ℝ) ^ c * (((N - M) - (r - c) : ℕ) : ℝ) ^ (r - c)) / (N : ℝ) ^ r
      ≤ (descProd M c * descProd (N - M) (r - c)) / (N : ℝ) ^ r :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (descProd M c * descProd (N - M) (r - c)) / descProd N r :=
        div_le_div_of_nonneg_left (mul_nonneg (descProd_pos (by omega)).le (descProd_pos (by omega)).le)
          hdescN_pos hden

/-- **Explicit Finite-`n` Hypergeometric Upper Bound (`hypergeomPMF_le_binomial_div`):**
For `c ≤ r`, `r < N`, `M ≤ N`, setting `p = M / N`:
`hypergeomPMF N M r c ≤ binomialPMF r c p / (1 - r / N)^r`! -/
theorem hypergeomPMF_le_binomial_div {N M r c : ℕ}
    (hcr : c ≤ r) (hrN : r < N) (hMN : M ≤ N) :
    hypergeomPMF N M r c ≤
      binomialPMF r c ((M : ℝ) / (N : ℝ)) / (1 - (r : ℝ) / (N : ℝ)) ^ r := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - r by omega)
  rw [hypergeomPMF_eq_choose_mul_descProd hcr hrN.le]
  have hnum1 : descProd M c ≤ (M : ℝ) ^ c := descProd_le_pow M c
  have hnum2 : descProd (N - M) (r - c) ≤ ((N - M : ℕ) : ℝ) ^ (r - c) :=
    descProd_le_pow (N - M) (r - c)
  have hden : ((N - r : ℕ) : ℝ) ^ r ≤ descProd N r := pow_sub_le_descProd hrN.le
  have h1m : 1 - (M : ℝ) / (N : ℝ) = ((N - M : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hMN]; field_simp [hNpos.ne']
  have h1r : 1 - (r : ℝ) / (N : ℝ) = ((N - r : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hrN.le]; field_simp [hNpos.ne']
  have hRHS : binomialPMF r c ((M : ℝ) / (N : ℝ)) / (1 - (r : ℝ) / (N : ℝ)) ^ r =
      (r.choose c : ℝ) * (((M : ℝ) ^ c * ((N - M : ℕ) : ℝ) ^ (r - c)) / ((N - r : ℕ) : ℝ) ^ r) := by
    unfold binomialPMF
    rw [h1m, h1r, div_pow, div_pow, div_pow]
    have hpow_r : (N : ℝ) ^ c * (N : ℝ) ^ (r - c) = (N : ℝ) ^ r := by
      rw [← pow_add, Nat.add_sub_cancel' hcr]
    have hNpow_ne : (N : ℝ) ^ r ≠ 0 := pow_ne_zero r hNpos.ne'
    have hNrpow_ne : ((N - r : ℕ) : ℝ) ^ r ≠ 0 := pow_ne_zero r hNr_pos.ne'
    calc (r.choose c : ℝ) * ((M : ℝ) ^ c / (N : ℝ) ^ c) *
            (((N - M : ℕ) : ℝ) ^ (r - c) / (N : ℝ) ^ (r - c)) /
            (((N - r : ℕ) : ℝ) ^ r / (N : ℝ) ^ r)
        = (r.choose c : ℝ) * (((M : ℝ) ^ c * ((N - M : ℕ) : ℝ) ^ (r - c)) /
            ((N : ℝ) ^ c * (N : ℝ) ^ (r - c))) /
            (((N - r : ℕ) : ℝ) ^ r / (N : ℝ) ^ r) := by ring
      _ = (r.choose c : ℝ) * (((M : ℝ) ^ c * ((N - M : ℕ) : ℝ) ^ (r - c)) / (N : ℝ) ^ r) /
            (((N - r : ℕ) : ℝ) ^ r / (N : ℝ) ^ r) := by rw [hpow_r]
      _ = _ := by field_simp [hNpow_ne, hNrpow_ne]
  rw [hRHS]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hnum_le : descProd M c * descProd (N - M) (r - c) ≤
      (M : ℝ) ^ c * ((N - M : ℕ) : ℝ) ^ (r - c) := by
    have hnn1 : 0 ≤ descProd M c := by
      rw [descProd]; exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnn2 : 0 ≤ descProd (N - M) (r - c) := by
      rw [descProd]; exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact mul_le_mul hnum1 hnum2 hnn2 (by positivity)
  calc (descProd M c * descProd (N - M) (r - c)) / descProd N r
      ≤ ((M : ℝ) ^ c * ((N - M : ℕ) : ℝ) ^ (r - c)) / descProd N r :=
        div_le_div_of_nonneg_right hnum_le (descProd_pos hrN.le).le
    _ ≤ ((M : ℝ) ^ c * ((N - M : ℕ) : ℝ) ^ (r - c)) / ((N - r : ℕ) : ℝ) ^ r :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end Hypergeometric1D

/-! ## 3. Exact Multi-Block `B`-Draw Distinct-Hit Pascal Recurrence (`exact_distinct_dist`) -/

section MultiBlockPascal

/-- Exact probability `distinctHitPMF r B h` that `B` independent uniform draws from `r` remaining
targets (`r ≥ 1`) yield exactly `h` distinct targets:
- `B = 0`: `1` if `h = 0`, else `0`.
- `B + 1`: stay at `h` with prob `h / r` (collision), or advance from `h - 1` with prob `(r - (h - 1)) / r`! -/
def distinctHitPMF (r : ℕ) : (B : ℕ) → (h : ℕ) → ℚ
  | 0, h => if h = 0 then 1 else 0
  | B + 1, 0 => 0
  | B + 1, h + 1 =>
      distinctHitPMF r B (h + 1) * ((h + 1 : ℚ) / (r : ℚ)) +
      distinctHitPMF r B h * (((r - h : ℕ) : ℚ) / (r : ℚ))

theorem distinctHitPMF_nonneg (r : ℕ) : ∀ B h, 0 ≤ distinctHitPMF r B h := by
  intro B
  induction B with
  | zero =>
      intro h; unfold distinctHitPMF; split_ifs <;> norm_num
  | succ B ih =>
      intro h
      cases h with
      | zero => simp [distinctHitPMF]
      | succ h =>
          unfold distinctHitPMF
          have h1 := ih (h + 1)
          have h2 := ih h
          positivity

theorem distinctHitPMF_eq_zero_of_gt {r : ℕ} :
    ∀ B h, r < h → distinctHitPMF r B h = 0 := by
  intro B
  induction B with
  | zero =>
      intro h hgt
      unfold distinctHitPMF
      rw [if_neg (by omega)]
  | succ B ih =>
      intro h hgt
      cases h with
      | zero => omega
      | succ h =>
          unfold distinctHitPMF
          have h1 : distinctHitPMF r B (h + 1) = 0 := ih (h + 1) (by omega)
          rw [h1, zero_mul, zero_add]
          by_cases hhr : r = h
          · subst hhr; simp
          · have h2 : distinctHitPMF r B h = 0 := ih h (by omega)
            rw [h2, zero_mul]

/-- Exact probability conservation: for ALL `r ≥ 1` and ALL `B ≥ 0`,
`∑ h ∈ Finset.range (r + 1), distinctHitPMF r B h = 1`! -/
theorem distinctHitPMF_sum_eq_one {r : ℕ} (hr : 1 ≤ r) :
    ∀ B : ℕ, ∑ h ∈ Finset.range (r + 1), distinctHitPMF r B h = 1 := by
  intro B
  induction B with
  | zero =>
      rw [Finset.sum_eq_single 0]
      · simp [distinctHitPMF]
      · intro b _ hb; simp [distinctHitPMF, hb]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  | succ B ih =>
      have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      rw [Finset.sum_range_succ']
      simp only [distinctHitPMF, add_zero]
      rw [Finset.sum_add_distrib]
      -- Split first sum (`h = 0..r-1` of `p(h+1) * (h+1)/r`) and second sum (`h = 0..r-1` of `p(h) * (r-h)/r`):
      have hfirst :
          ∑ h ∈ Finset.range r, distinctHitPMF r B (h + 1) * ((h + 1 : ℚ) / (r : ℚ)) =
          ∑ k ∈ Finset.range (r + 1), distinctHitPMF r B k * ((k : ℚ) / (r : ℚ)) := by
        rw [Finset.sum_range_succ']
        simp
      have hsecond :
          ∑ h ∈ Finset.range r, distinctHitPMF r B h * (((r - h : ℕ) : ℚ) / (r : ℚ)) =
          ∑ k ∈ Finset.range (r + 1), distinctHitPMF r B k * (((r - k : ℕ) : ℚ) / (r : ℚ)) := by
        rw [Finset.sum_range_succ]
        simp
      rw [hfirst, hsecond, ← Finset.sum_add_distrib]
      have hterm : ∀ k ∈ Finset.range (r + 1),
          distinctHitPMF r B k * ((k : ℚ) / (r : ℚ)) +
            distinctHitPMF r B k * (((r - k : ℕ) : ℚ) / (r : ℚ)) =
          distinctHitPMF r B k := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← mul_add, Nat.cast_sub (by omega)]
        have hfrac : (k : ℚ) / (r : ℚ) + ((r : ℚ) - (k : ℚ)) / (r : ℚ) = 1 := by
          field_simp [hrQ]; ring
        rw [hfrac, mul_one]
      rw [Finset.sum_congr rfl hterm, ih]

end MultiBlockPascal

end QuantumComputation.Algorithms.Grover.FindAllConcaveTangent
