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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.FermionDeinterleave
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Params
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareData

/-!
# Core Mathematical Identities for THC `PREPARE` & `SELECT`

1. `aliasTable_strict`: 0-bit transformation replacing `keep i = K` with `(0, i)` so
   `∀ i, keep' i < K` while preserving the exact alias-sampling distribution (so `packAliasWord`
   with `aleph` keep-bits is 100% lossless!).
2. `thcAAProb_ge_min`: for `d ≥ 2`, `p := d / 2^(clog 2 d) ∈ (1/2, 1]`, so
   `aaSuccessProb p (quantizedAngle bCat (aaExactAngle p)) ≥ thcAAProbMin beth`.
3. `thc_lcu_operator_identity`: exact operator equality on the full `2^(2N)`-qubit space:
   `∑_ℓ (-t_ℓ) · (½ ∑_σ Z̃_{u_ℓ,σ}) + ⅛ ∑_{σ,τ,μ,ν} ζ_{μν} Z̃_{μ,σ} Z̃_{ν,τ} = H_THC - (∑_ℓ t_ℓ - ½ ∑_{μ,ν} ζ_{μν}) • 1`!
4. `thc_edge_zero_lam`: when `lamRep = 0` in `thc.IsRounded`, `thcHamiltonian thc = 0`.
5. `qpeWalkSteps_mono_of_nonneg`: monotonicity of `qpeWalkSteps` for ALL `εQPE : ℝ` (incl. `≤ 0`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QuantumComputation.Specs
open scoped Matrix Real

/-! ## Section 1: Strict Alias Table (`keep i < K`, Zero Extra Bits) -/

/-- For any `AliasTable` with `keep i ≤ K`, sending `keep i = K` to `(0, i)` gives an exact
`AliasTable` with `∀ i, keep' i < K` (when `0 < K`) and the exact same sampling probability! -/
theorem aliasTable_strict {d K : ℕ} (hK : 0 < K)
    (keep : Fin d → ℕ) (alt : Fin d → Fin d) (W : Fin d → ℕ)
    (hle : ∀ i, keep i ≤ K)
    (hexact : ∀ i, keep i + ∑ j ∈ Finset.univ.filter (fun j ↦ alt j = i), (K - keep j) = W i) :
    ∃ (keep' : Fin d → ℕ) (alt' : Fin d → Fin d),
      (∀ i, keep' i < K) ∧
      (∀ i, keep' i + ∑ j ∈ Finset.univ.filter (fun j ↦ alt' j = i), (K - keep' j) = W i) := by
  let keep' : Fin d → ℕ := fun i ↦ if keep i = K then 0 else keep i
  let alt' : Fin d → Fin d := fun i ↦ if keep i = K then i else alt i
  refine ⟨keep', alt', fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [keep']; split_ifs with h
    · exact hK
    · have := hle i; omega
  · have hsum_eq :
        keep' i + ∑ j ∈ Finset.univ.filter (fun j ↦ alt' j = i), (K - keep' j) =
        keep i + ∑ j ∈ Finset.univ.filter (fun j ↦ alt j = i), (K - keep j) := by
      have hterm : ∀ j : Fin d,
          (if alt' j = i then K - keep' j else 0) =
          (if alt j = i then K - keep j else 0) + (if j = i ∧ keep j = K then K else 0) := by
        intro j; dsimp only [keep', alt']
        by_cases hj : keep j = K
        · simp [hj]
        · simp [hj]
      rw [Finset.sum_filter, Finset.sum_filter]
      have hrew : ∑ j : Fin d, (if alt' j = i then K - keep' j else 0) =
          ∑ j : Fin d, (if alt j = i then K - keep j else 0) +
          ∑ j : Fin d, (if j = i ∧ keep j = K then K else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ hterm j
      rw [hrew]
      have hsing : ∑ j : Fin d, (if j = i ∧ keep j = K then K else 0) =
          if keep i = K then K else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
      rw [hsing]
      dsimp only [keep']
      split_ifs with hi
      · omega
      · omega
    exact hsum_eq.trans (hexact i)

/-! ## Section 2: Phase-Gradient AA Uniform Lower Bound -/

/-- Exact AA success probability for the uniform superposition over `d` items inside `2^(clog 2 d)`. -/
noncomputable def thcAAProb (N M beth : ℕ) : ℝ :=
  let d := thcNumTerms N M
  if d ≤ 1 then 1
  else
    let p := (d : ℝ) / (2 ^ thcNFlat N M : ℝ)
    aaSuccessProb p (quantizedAngle (thcBCat beth) (aaExactAngle p))

theorem thcAAProb_ge_min (N M beth : ℕ) : thcAAProbMin beth ≤ thcAAProb N M beth := by
  unfold thcAAProb
  dsimp only
  split_ifs with hd
  · unfold thcAAProbMin
    have : 0 ≤ (2 * π / (2 ^ thcBCat beth : ℝ)) ^ 2 := sq_nonneg _
    linarith
  · push_neg at hd
    set d := thcNumTerms N M
    set nF := thcNFlat N M
    have hpow_ge : d ≤ 2 ^ nF := Nat.le_pow_clog (by decide) d
    have hnF_pos : 0 < nF := Nat.clog_pos (by decide) hd
    have hpow_lt : 2 ^ (nF - 1) < d :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (Nat.sub_lt hnF_pos Nat.one_pos)
    have hpow_eq : 2 ^ nF = 2 * 2 ^ (nF - 1) := by
      have : nF = (nF - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hp_lo : (1 / 4 : ℝ) ≤ (d : ℝ) / (2 ^ nF : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : (2 ^ (nF - 1) : ℝ) < (d : ℝ) := by exact_mod_cast hpow_lt
      have h2 : (2 ^ nF : ℝ) = 2 * (2 ^ (nF - 1) : ℝ) := by exact_mod_cast hpow_eq
      linarith
    have hp_hi : (d : ℝ) / (2 ^ nF : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hpow_ge
    exact (aaSuccessProb_lower_bound ((d : ℝ) / (2 ^ nF : ℝ)) hp_lo hp_hi (thcBCat beth)).1

theorem thcAAProb_pos (N M beth : ℕ) : 0 < thcAAProb N M beth :=
  lt_of_lt_of_le (thcAAProbMin_pos beth) (thcAAProb_ge_min N M beth)

theorem qpeWalkSteps_mono_of_nonneg {α₁ α₂ εQPE : ℝ} (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) :
    qpeWalkSteps α₁ εQPE ≤ qpeWalkSteps α₂ εQPE := by
  unfold qpeWalkSteps
  by_cases hε : 0 < εQPE
  · apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le) (by linarith)
  · push_neg at hε
    by_cases hz : εQPE = 0
    · simp [hz]
    · have hneg : 2 * εQPE < 0 := by linarith [lt_of_le_of_ne hε hz]
      have hle1 : π * α₁ / (2 * εQPE) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (mul_nonneg Real.pi_pos.le h1) hneg.le
      have hle2 : π * α₂ / (2 * εQPE) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (mul_nonneg Real.pi_pos.le (h1.trans h12)) hneg.le
      simp [Nat.ceil_eq_zero.mpr hle1, Nat.ceil_eq_zero.mpr hle2]

/-! ## Section 3: Exact LCU Operator Identity for `H_THC` -/

private theorem orbitalReflection_eq_one_sub_two_number {N : ℕ} (χ : Fin N → ℝ) (σ : Fin 2) :
    orbitalReflection N χ σ = 1 - (2 : ℂ) • orbitalNumberOp N χ σ := by
  unfold orbitalReflection orbitalNumberOp
  rfl

/-- Exact algebraic operator identity on the FULL `2^(2N)`-qubit Hilbert space:
$$\sum_\ell (-t_\ell) \cdot \tfrac{1}{2} \sum_\sigma \tilde{Z}_{u_\ell,\sigma}
  + \tfrac{1}{8} \sum_{\sigma,\tau,\mu,\nu} \zeta_{\mu\nu} \tilde{Z}_{\mu,\sigma}\tilde{Z}_{\nu,\tau}
  = H_{\text{THC}} - \Bigl(\sum_\ell t_\ell - \tfrac{1}{2}\sum_{\mu,\nu} \zeta_{\mu\nu}\Bigr) I.$$ -/
theorem thc_lcu_operator_identity {N M : ℕ} (thc : THCFactorization N M)
    (t : Fin N → ℝ) (u : Fin N → Fin N → ℝ)
    (hT' : thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ)) :
    (∑ ℓ : Fin N, (-(t ℓ) : ℂ) • ((2 : ℂ)⁻¹ • ∑ σ : Fin 2, orbitalReflection N (u ℓ) σ)) +
      (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ) =
    thcHamiltonian thc -
      (((∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν : ℝ) : ℂ) •
        (1 : Operator (2 ^ (2 * N))) := by
  -- 1. Expand `∑_ℓ (-t_ℓ) * (1/2) * ∑_σ (1 - 2 ñ_{u_ℓ, σ}) = -(∑ t) • 1 + oneBodyHamiltonian T'`.
  have h1 :
      ∑ ℓ : Fin N, (-(t ℓ) : ℂ) • ((2 : ℂ)⁻¹ • ∑ σ : Fin 2, orbitalReflection N (u ℓ) σ) =
      -((∑ ℓ : Fin N, t ℓ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) +
        oneBodyHamiltonian (thcShiftedOneBody thc) := by
    have hT1 : oneBodyHamiltonian (thcShiftedOneBody thc) =
        ∑ ℓ : Fin N, ∑ σ : Fin 2, (t ℓ : ℂ) • orbitalNumberOp N (u ℓ) σ := by
      unfold oneBodyHamiltonian orbitalNumberOp
      have hterm : ∀ (σ : Fin 2),
          ∑ p : Fin N, ∑ q : Fin N, (thcShiftedOneBody thc p q : ℂ) •
              ((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ * jwAnnihilate (2 * N) (spinOrbital N q σ)) =
          ∑ ℓ : Fin N, (t ℓ : ℂ) •
              ((∑ p : Fin N, (u ℓ p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *
               ∑ q : Fin N, (u ℓ q : ℂ) • jwAnnihilate (2 * N) (spinOrbital N q σ)) := by
        intro σ
        let a : Fin N → Operator (2 ^ (2 * N)) := fun p ↦ jwAnnihilate (2 * N) (spinOrbital N p σ)
        have hstep : ∀ (ℓ : Fin N),
            (t ℓ : ℂ) • ((∑ p : Fin N, (u ℓ p : ℂ) • a p)ᴴ * ∑ q : Fin N, (u ℓ q : ℂ) • a q) =
            ∑ p : Fin N, ∑ q : Fin N, ((t ℓ * (u ℓ p * u ℓ q) : ℝ) : ℂ) • ((a p)ᴴ * a q) := fun ℓ ↦ by
          rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
          congr 1; push_cast; ring
        have hsum_lhs : ∀ p q : Fin N, (thcShiftedOneBody thc p q : ℂ) • ((a p)ᴴ * a q) =
            ∑ ℓ : Fin N, ((t ℓ * (u ℓ p * u ℓ q) : ℝ) : ℂ) • ((a p)ᴴ * a q) := fun p q ↦ by
          have hpq := congrFun (congrFun hT' p) q
          rw [hpq]
          simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
            Complex.ofReal_sum, Finset.sum_smul]
        change ∑ p, ∑ q, (thcShiftedOneBody thc p q : ℂ) • ((a p)ᴴ * a q) =
          ∑ ℓ, (t ℓ : ℂ) • ((∑ p, (u ℓ p : ℂ) • a p)ᴴ * ∑ q, (u ℓ q : ℂ) • a q)
        simp_rw [hsum_lhs, hstep]
        calc ∑ p, ∑ q, ∑ ℓ, _
            = ∑ p, ∑ ℓ, ∑ q, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ ℓ, ∑ p, ∑ q, _ := Finset.sum_comm
      calc ∑ σ : Fin 2, ∑ p : Fin N, ∑ q : Fin N, _
          = ∑ σ : Fin 2, ∑ ℓ : Fin N, (t ℓ : ℂ) • _ :=
              Finset.sum_congr rfl fun σ _ ↦ hterm σ
        _ = ∑ ℓ : Fin N, ∑ σ : Fin 2, (t ℓ : ℂ) • _ := Finset.sum_comm
    rw [hT1]
    have hper : ∀ (ℓ : Fin N),
        (-(t ℓ) : ℂ) • ((2 : ℂ)⁻¹ • ∑ σ : Fin 2, orbitalReflection N (u ℓ) σ) =
        (-(t ℓ) : ℂ) • (1 : Operator (2 ^ (2 * N))) +
          ∑ σ : Fin 2, (t ℓ : ℂ) • orbitalNumberOp N (u ℓ) σ := fun ℓ ↦ by
      rw [Fin.sum_univ_two, orbitalReflection_eq_one_sub_two_number,
        orbitalReflection_eq_one_sub_two_number, Fin.sum_univ_two]
      module
    simp_rw [hper]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  -- 2. Expand `1/8 ∑_{σ,τ,μ,ν} ζ_{μν} (1 - 2 ñ_{μ,σ})(1 - 2 ñ_{ν,τ})`
  have h2 :
      (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ) =
      ((2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) -
        (∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) +
        (2 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ) := by
    have hexp : ∀ (σ τ : Fin 2) (μ ν : Fin M),
        orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ =
        1 - (2 : ℂ) • orbitalNumberOp N (thc.chi μ) σ -
          (2 : ℂ) • orbitalNumberOp N (thc.chi ν) τ +
          (4 : ℂ) • (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ) := by
      intro σ τ μ ν
      simp only [orbitalReflection_eq_one_sub_two_number, sub_mul, mul_sub, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    have hsym_mid :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi ν) τ) =
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      have hsym : thc.zeta μ ν = thc.zeta ν μ := by
        simpa using congrFun (congrFun thc.zeta_symm ν) μ
      rw [hsym]
    have hpull2 : ∀ (μ ν : Fin M) (A : Operator (2 ^ (2 * N))),
        (thc.zeta μ ν : ℂ) • ((2 : ℂ) • A) = (2 : ℂ) • ((thc.zeta μ ν : ℂ) • A) :=
      fun _ _ A ↦ smul_comm _ _ A
    have hpull4 : ∀ (μ ν : Fin M) (A : Operator (2 ^ (2 * N))),
        (thc.zeta μ ν : ℂ) • ((4 : ℂ) • A) = (4 : ℂ) • ((thc.zeta μ ν : ℂ) • A) :=
      fun _ _ A ↦ smul_comm _ _ A
    simp only [hexp, smul_add, smul_sub, hpull2, hpull4,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hsym_mid]
    have hconst1 :
        (∑ _σ : Fin 2, ∑ _τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • (1 : Operator (2 ^ (2 * N)))) =
        (4 : ℂ) • ((∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ)) • (1 : Operator (2 ^ (2 * N)))) := by
      simp only [Fin.sum_univ_two, ← Finset.sum_smul]
      module
    have hconst_mid :
        (∑ σ : Fin 2, ∑ _τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) =
        (2 : ℂ) • ∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ := by
      simp only [Fin.sum_univ_two]
      module
    rw [hconst1, hconst_mid]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_sum,
      smul_add, smul_sub, smul_smul]
    have h18 : ∀ x : ℂ, (8 : ℂ)⁻¹ * (4 * x) = (2 : ℂ)⁻¹ * x := fun x ↦ by ring
    have h28 : (8 : ℂ)⁻¹ * (2 * 2) = (2 : ℂ)⁻¹ := by norm_num
    rw [h18, h28, show (8 : ℂ)⁻¹ * 4 = (2 : ℂ)⁻¹ by norm_num]
    set S := ∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
      (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ
    have hSS : (2 : ℂ)⁻¹ • S + (2 : ℂ)⁻¹ • S = S := by
      rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
    have hsub : ∀ (A C : Operator (2 ^ (2 * N))),
        A - (2 : ℂ)⁻¹ • S - (2 : ℂ)⁻¹ • S + C = A - ((2 : ℂ)⁻¹ • S + (2 : ℂ)⁻¹ • S) + C :=
      fun _ _ ↦ by abel
    rw [hsub, hSS]
  -- 3. Combine `h1` and `h2` using `oneBodyHamiltonian T' - ∑ ζ ñ = oneBodyHamiltonian h1eMod`.
  have hshift :
      oneBodyHamiltonian (thcShiftedOneBody thc) -
        (∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) =
      oneBodyHamiltonian thc.h1eMod := by
    unfold oneBodyHamiltonian thcShiftedOneBody orbitalNumberOp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let a : Fin N → Operator (2 ^ (2 * N)) := fun p ↦ jwAnnihilate (2 * N) (spinOrbital N p σ)
    have hmu : ∀ μ : Fin M,
        (∑ ν : Fin M, (thc.zeta μ ν : ℂ) •
          ((∑ p : Fin N, (thc.chi μ p : ℂ) • a p)ᴴ * ∑ q : Fin N, (thc.chi μ q : ℂ) • a q)) =
        ∑ ν : Fin M, ∑ p : Fin N, ∑ q : Fin N,
          ((thc.zeta μ ν * (thc.chi μ p * thc.chi μ q) : ℝ) : ℂ) • ((a p)ᴴ * a q) := fun μ ↦ by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1; push_cast; ring
    have hsplit : ∀ p q : Fin N,
        ((thc.h1eMod p q + ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν * thc.chi μ p * thc.chi μ q : ℝ) : ℂ) •
          ((a p)ᴴ * a q) =
        (thc.h1eMod p q : ℂ) • ((a p)ᴴ * a q) +
          ∑ μ : Fin M, ∑ ν : Fin M,
            ((thc.zeta μ ν * (thc.chi μ p * thc.chi μ q) : ℝ) : ℂ) • ((a p)ᴴ * a q) := fun p q ↦ by
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_sum, Finset.sum_smul]
      congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun ν _ ↦ by congr 1; push_cast; ring
    change (∑ p, ∑ q, _ • ((a p)ᴴ * a q)) -
        (∑ μ, ∑ ν, (thc.zeta μ ν : ℂ) • ((∑ p, (thc.chi μ p : ℂ) • a p)ᴴ * ∑ q, (thc.chi μ q : ℂ) • a q)) =
      ∑ p, ∑ q, (thc.h1eMod p q : ℂ) • ((a p)ᴴ * a q)
    simp_rw [hsplit, hmu, Finset.sum_add_distrib]
    have hEq :
        (∑ p : Fin N, ∑ q : Fin N, ∑ μ : Fin M, ∑ ν : Fin M,
          ((thc.zeta μ ν * (thc.chi μ p * thc.chi μ q) : ℝ) : ℂ) • ((a p)ᴴ * a q)) =
        (∑ μ : Fin M, ∑ ν : Fin M, ∑ p : Fin N, ∑ q : Fin N,
          ((thc.zeta μ ν * (thc.chi μ p * thc.chi μ q) : ℝ) : ℂ) • ((a p)ᴴ * a q)) := by
      calc ∑ p, ∑ q, ∑ μ, ∑ ν, _
          = ∑ p, ∑ μ, ∑ q, ∑ ν, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ μ, ∑ p, ∑ q, ∑ ν, _ := Finset.sum_comm
        _ = ∑ μ, ∑ p, ∑ ν, ∑ q, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ μ, ∑ ν, ∑ p, ∑ q, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hEq, add_sub_cancel_right]
  rw [h1, h2]
  unfold thcHamiltonian
  rw [show ((((∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν : ℝ) : ℂ) •
        (1 : Operator (2 ^ (2 * N)))) =
      ((∑ ℓ : Fin N, t ℓ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) -
        ((2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N)))
      by rw [Complex.ofReal_sub, sub_smul]]
  rw [← hshift]
  rw [show (-((∑ ℓ : Fin N, t ℓ : ℝ) : ℂ)) • (1 : Operator (2 ^ (2 * N))) =
      -(((∑ ℓ : Fin N, t ℓ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N)))) from neg_smul _ _]
  abel

/-! ## Section 4: Zero-`lamRep` Edge Case -/

/-- When `lamRep = 0` in `thc.IsRounded`, `thcHamiltonian thc = 0`! -/
theorem thcHamiltonian_eq_zero_of_lamRep_zero {N M : ℕ} (thc : THCFactorization N M)
    (t : Fin N → ℝ) (u : Fin N → Fin N → ℝ)
    (hT' : thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ))
    (hzero : ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν| = 0) :
    thcHamiltonian thc = 0 := by
  have ht_nn : 0 ≤ ∑ ℓ, |t ℓ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz_nn : 0 ≤ ∑ μ, ∑ ν, |thc.zeta μ ν| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht0 : ∀ ℓ, t ℓ = 0 := fun ℓ ↦ by
    have hsum : ∑ ℓ', |t ℓ'| = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum ℓ (Finset.mem_univ _)
    exact abs_eq_zero.mp this
  have hz0 : ∀ μ ν, thc.zeta μ ν = 0 := fun μ ν ↦ by
    have hsum : ∑ μ', ∑ ν', |thc.zeta μ' ν'| = 0 := by linarith
    have hμ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsum μ (Finset.mem_univ _)
    have hν := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hμ ν (Finset.mem_univ _)
    exact abs_eq_zero.mp hν
  have hh0 : ∀ p q, thc.h1eMod p q = 0 := fun p q ↦ by
    have h := congrFun (congrFun hT' p) q
    simp [thcShiftedOneBody, ht0, hz0] at h
    exact h
  simp [thcHamiltonian, oneBodyHamiltonian, hh0, hz0]

end QuantumComputation.THC
