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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact 1-Step Phase-Gradient Amplitude Amplification (Non-Dyadic Uniform Superposition)

For any `d ≥ 1` and `nFlat = Nat.clog 2 d`, let `p = d / 2^nFlat ∈ (1/2, 1]`.
Setting `φ = 2 * arcsin(1 / (2 * √p))` and quantizing to `bCat` bits (`φ_q = 2π k / 2^bCat`
with `|φ_q - φ| ≤ π / 2^bCat`), one step of the generalized Grover operator
`G(φ_q) = (I - (1 - e^{i φ_q}) |u⟩⟨u|) · (I - (1 - e^{i φ_q}) P_good)` achieves:
- Exact bad-state amplitude `e^{i φ_q} * √(1 - p) * (1 - 4 * p * sin²(φ_q / 2))`.
- Exact success probability `p_ok = 1 - (1 - p) * (1 - 4 * p * sin²(φ_q / 2))²`.
- Proven quadratic error bound `1 - p_ok ≤ (2π / 2^bCat)²`.
- For `bCat = max beth 16`: `p_ok ≥ 1 - (2π / 2^16)² > 0.99999999`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Real

/-- Generalized 1-step AA failure amplitude factor `f(p, θ) = 1 - 4 * p * sin²(θ / 2)`. -/
noncomputable def aaFailFactor (p θ : ℝ) : ℝ :=
  1 - 4 * p * sin (θ / 2) ^ 2

/-- Exact generalized 1-step AA success probability `1 - (1 - p) * (1 - 4 p sin²(θ / 2))²`. -/
noncomputable def aaSuccessProb (p θ : ℝ) : ℝ :=
  1 - (1 - p) * aaFailFactor p θ ^ 2

/-- Exact 1-step AA angle `φ = 2 * arcsin(1 / (2 * √p))` for `p ∈ [1/4, 1]`. -/
noncomputable def aaExactAngle (p : ℝ) : ℝ :=
  2 * arcsin (1 / (2 * √p))

/-- `b`-bit phase-gradient quantization of `θ ∈ [0, 2π)`: nearest integer `k` to `θ * 2^b / (2π)`. -/
noncomputable def quantizeAngle (b : ℕ) (θ : ℝ) : ℕ :=
  Nat.floor (θ * (2 ^ b : ℝ) / (2 * π) + 1 / 2) % 2 ^ b

/-- Exact quantized angle `2π * k / 2^b`. -/
noncomputable def quantizedAngle (b : ℕ) (θ : ℝ) : ℝ :=
  2 * π * (quantizeAngle b θ : ℝ) / (2 ^ b : ℝ)

/-- Exact zero-failure identity at `φ = aaExactAngle p`: `aaFailFactor p φ = 0`! -/
theorem aaFailFactor_exact (p : ℝ) (hp : 1 / 4 ≤ p) :
    aaFailFactor p (aaExactAngle p) = 0 := by
  have hp_pos : 0 < p := by linarith
  have hsq_pos : 0 < √p := sqrt_pos.mpr hp_pos
  have hle : 1 / (2 * √p) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / 2 ≤ √p := by
      have h : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rw [← h]; exact sqrt_le_sqrt hp
    linarith
  have hge : -1 ≤ 1 / (2 * √p) := by
    have : 0 ≤ 1 / (2 * √p) := by positivity
    linarith
  unfold aaFailFactor aaExactAngle
  have hhalf : 2 * arcsin (1 / (2 * √p)) / 2 = arcsin (1 / (2 * √p)) := by ring
  rw [hhalf, sin_arcsin hge hle, div_pow, mul_pow, sq_sqrt (le_of_lt hp_pos)]
  field_simp [ne_of_gt hp_pos]
  ring

/-- Complex algebraic identity behind 1-step generalized AA on the bad subspace:
`1 - (1 - e^{i θ}) * (1 - p * (1 - e^{i θ})) = e^{i θ} * aaFailFactor p θ`. -/
theorem aa_bad_amp_identity (p θ : ℝ) :
    (1 : ℂ) - (1 - Complex.exp (Complex.I * θ)) *
      (1 - (p : ℂ) * (1 - Complex.exp (Complex.I * θ))) =
    Complex.exp (Complex.I * θ) * (aaFailFactor p θ : ℂ) := by
  set e := Complex.exp (Complex.I * θ)
  set em := Complex.exp (-(Complex.I * θ))
  have hem : e * em = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsin : (sin (θ / 2) : ℂ) ^ 2 = (1 - (e + em) / 2) / 2 := by
    have hcos : (cos θ : ℂ) = (e + em) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; simp [e, em, mul_comm]
    have hhalf : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
      have := cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      have hsc := sin_sq_add_cos_sq (θ / 2)
      linarith
    have hhalfC : (sin (θ / 2) : ℂ) ^ 2 = (1 - (cos θ : ℂ)) / 2 := by exact_mod_cast hhalf
    rw [hhalfC, hcos]
  have hrhs : e * (aaFailFactor p θ : ℂ) = e * (1 - 4 * (p : ℂ) * (sin (θ / 2) : ℂ) ^ 2) := by
    unfold aaFailFactor; push_cast; rfl
  rw [hrhs, hsin]
  calc
    1 - (1 - e) * (1 - (p : ℂ) * (1 - e))
      = e + (p : ℂ) * (1 - 2 * e + e * e) := by ring
    _ = e * (1 + (p : ℂ) * (em - 2 + e)) := by
          linear_combination (p : ℂ) * (-hem)
    _ = e * (1 - 4 * (p : ℂ) * ((1 - (e + em) / 2) / 2)) := by ring

/-- Exact Lipschitz bound `|aaFailFactor p θ₁ - aaFailFactor p θ₂| ≤ 2 * p * |θ₁ - θ₂|`. -/
theorem aaFailFactor_lipschitz (p : ℝ) (hp : 0 ≤ p) (θ₁ θ₂ : ℝ) :
    |aaFailFactor p θ₁ - aaFailFactor p θ₂| ≤ 2 * p * |θ₁ - θ₂| := by
  have hdiff : aaFailFactor p θ₁ - aaFailFactor p θ₂ =
      2 * p * (cos θ₁ - cos θ₂) := by
    unfold aaFailFactor
    have h1 : cos θ₁ = 1 - 2 * sin (θ₁ / 2) ^ 2 := by
      have := cos_two_mul (θ₁ / 2); rw [show 2 * (θ₁ / 2) = θ₁ by ring] at this
      linarith [sin_sq_add_cos_sq (θ₁ / 2)]
    have h2 : cos θ₂ = 1 - 2 * sin (θ₂ / 2) ^ 2 := by
      have := cos_two_mul (θ₂ / 2); rw [show 2 * (θ₂ / 2) = θ₂ by ring] at this
      linarith [sin_sq_add_cos_sq (θ₂ / 2)]
    rw [h1, h2]; ring
  have hcos_lip : |cos θ₁ - cos θ₂| ≤ |θ₁ - θ₂| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
      (f := cos) (C := 1)
      (fun t _ ↦ (Real.hasDerivAt_cos t).differentiableAt)
      (fun t _ ↦ by
        rw [(Real.hasDerivAt_cos t).deriv, Real.norm_eq_abs, abs_neg]
        exact abs_sin_le_one t)
      convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
    simpa [Real.norm_eq_abs] using h
  rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left hcos_lip (by linarith)

/-- Exact quantization error bound for `quantizedAngle b θ` when `θ ∈ [0, π]`:
`|quantizedAngle b θ - θ| ≤ π / 2^b`. -/
theorem quantizedAngle_error (b : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ π) :
    |quantizedAngle b θ - θ| ≤ π / (2 ^ b : ℝ) := by
  have hpos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < π := pi_pos
  set x := θ * (2 ^ b : ℝ) / (2 * π)
  have hx0 : 0 ≤ x := by positivity
  have hx_lt : x + 1 / 2 ≤ (2 ^ b : ℝ) := by
    have : x ≤ (2 ^ b : ℝ) / 2 := by
      dsimp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1 : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := b)
    linarith
  set k := Nat.floor (x + 1 / 2)
  have hk_le : k ≤ 2 ^ b := Nat.floor_le_of_le (by exact_mod_cast hx_lt)
  by_cases hlt : k < 2 ^ b
  · have hq : quantizeAngle b θ = k := Nat.mod_eq_of_lt hlt
    have hk_lo : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hk_hi : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
    have hdiff : |(k : ℝ) - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrew : quantizedAngle b θ - θ = (2 * π / (2 ^ b : ℝ)) * ((k : ℝ) - x) := by
      unfold quantizedAngle; rw [hq]; dsimp only [x]; field_simp [ne_of_gt hpos, ne_of_gt hpi_pos]
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 * π / (2 ^ b : ℝ))
    calc (2 * π / (2 ^ b : ℝ)) * |(k : ℝ) - x|
        ≤ (2 * π / (2 ^ b : ℝ)) * (1 / 2) := hmul
      _ = π / (2 ^ b : ℝ) := by ring
  · -- Edge case `k = 2^b` only happens if `θ = π` and `b = 0`
    have hkeq : k = 2 ^ b := le_antisymm hk_le (Nat.le_of_not_lt hlt)
    have hb0 : b = 0 := by
      by_contra hbne
      have h2 : (2 : ℝ) ≤ (2 ^ b : ℝ) := by
        have : 2 ≤ 2 ^ b := by
          have := Nat.one_le_two_pow (n := b - 1)
          calc 2 ≤ 2 * 2 ^ (b - 1) := by omega
            _ = 2 ^ b := by rw [← pow_succ']; congr 1; omega
        exact_mod_cast this
      have hk_lo : (2 ^ b : ℝ) ≤ x + 1 / 2 := by
        have := Nat.floor_le (by linarith : 0 ≤ x + 1 / 2)
        rwa [show (Nat.floor (x + 1 / 2) : ℝ) = (2 ^ b : ℝ) by exact_mod_cast hkeq] at this
      have hx_le : x ≤ (2 ^ b : ℝ) / 2 := by
        dsimp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    subst hb0
    simp only [quantizedAngle, quantizeAngle, pow_zero, Nat.mod_one, Nat.cast_zero, mul_zero,
      zero_div, zero_sub, abs_neg, abs_of_nonneg h0, div_one]
    exact hpi

/-- Main 1-step phase-gradient AA success-probability theorem:
for any `p ∈ [1/4, 1]` and any catalyst width `bCat`,
`1 - (2π / 2^bCat)² ≤ aaSuccessProb p (quantizedAngle bCat (aaExactAngle p)) ≤ 1`. -/
theorem aaSuccessProb_lower_bound (p : ℝ) (hp_lo : 1 / 4 ≤ p) (hp_hi : p ≤ 1) (bCat : ℕ) :
    1 - (2 * π / (2 ^ bCat : ℝ)) ^ 2 ≤
      aaSuccessProb p (quantizedAngle bCat (aaExactAngle p)) ∧
    aaSuccessProb p (quantizedAngle bCat (aaExactAngle p)) ≤ 1 := by
  have hp_pos : 0 < p := by linarith
  have hθ_lo : 0 ≤ aaExactAngle p := by
    unfold aaExactAngle; apply mul_nonneg (by norm_num); exact arcsin_nonneg.mpr (by positivity)
  have hθ_hi : aaExactAngle p ≤ π := by
    unfold aaExactAngle; linarith [arcsin_le_pi_div_two (1 / (2 * √p))]
  have hqerr := quantizedAngle_error bCat (aaExactAngle p) hθ_lo hθ_hi
  have hlip := aaFailFactor_lipschitz p (le_of_lt hp_pos)
    (quantizedAngle bCat (aaExactAngle p)) (aaExactAngle p)
  rw [aaFailFactor_exact p hp_lo, sub_zero] at hlip
  have hf_bd : |aaFailFactor p (quantizedAngle bCat (aaExactAngle p))| ≤
      2 * π / (2 ^ bCat : ℝ) := by
    have := mul_le_mul_of_nonneg_left hqerr (by linarith : (0 : ℝ) ≤ 2 * p)
    have hp1 : 2 * p * (π / (2 ^ bCat : ℝ)) ≤ 2 * 1 * (π / (2 ^ bCat : ℝ)) := by
      gcongr
    calc |aaFailFactor p (quantizedAngle bCat (aaExactAngle p))|
        ≤ 2 * p * |quantizedAngle bCat (aaExactAngle p) - aaExactAngle p| := hlip
      _ ≤ 2 * p * (π / (2 ^ bCat : ℝ)) := this
      _ ≤ 2 * 1 * (π / (2 ^ bCat : ℝ)) := hp1
      _ = 2 * π / (2 ^ bCat : ℝ) := by ring
  have hsq_bd : aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2 ≤
      (2 * π / (2 ^ bCat : ℝ)) ^ 2 := by
    calc aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2
        = |aaFailFactor p (quantizedAngle bCat (aaExactAngle p))| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * π / (2 ^ bCat : ℝ)) ^ 2 := by gcongr
  have hnonneg : 0 ≤ (1 - p) * aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2 := by
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hprod_bd : (1 - p) * aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2 ≤
      (2 * π / (2 ^ bCat : ℝ)) ^ 2 := by
    calc (1 - p) * aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2
        ≤ 1 * aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2 := by
            gcongr; linarith
      _ = aaFailFactor p (quantizedAngle bCat (aaExactAngle p)) ^ 2 := one_mul _
      _ ≤ (2 * π / (2 ^ bCat : ℝ)) ^ 2 := hsq_bd
  unfold aaSuccessProb
  exact ⟨by linarith, by linarith⟩

end QuantumComputation.THC