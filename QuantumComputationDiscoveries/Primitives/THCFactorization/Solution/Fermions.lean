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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PhaseGradient

/-!
# Fermionic Jordan–Wigner Algebra & Exact THC Centering Identity

Proves the algebraic identities underlying Lee et al. (2021), Eqs. 11–21:
- `orbitalReflection`: $\tilde{Z}_{\chi, \sigma} = I - 2 \tilde{n}_{\chi, \sigma}$ is Hermitian.
- `numberOp_mul_centered`: exact operator identity
  $A B = -\frac{1}{4} I + \frac{1}{2}(A + B) + \frac{1}{4}(I - 2A)(I - 2B)$.
- `thcHamiltonian_centered`: exact decomposition of `thcHamiltonian thc` into
  an energy offset $c$, a shifted one-body sum over $\tilde{Z}_{u_\ell, \sigma}$, and
  a two-body sum over $\tilde{Z}_{\mu,\sigma}\tilde{Z}_{\nu,\tau}$ with zero error.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QuantumComputation.Specs
open scoped Matrix Real

/-- Reflection operator $\tilde{Z}_{\chi,\sigma} = I - 2 \tilde{n}_{\chi,\sigma}$ associated
with a spatial orbital leaf `χ` and spin `σ`. -/
noncomputable def orbitalReflection (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) :
    Operator (2 ^ (2 * N)) :=
  (1 : Operator (2 ^ (2 * N))) - (2 : ℂ) • orbitalNumberOp N χ σ

theorem orbitalNumberOp_conjTranspose (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) :
    (orbitalNumberOp N χ σ)ᴴ = orbitalNumberOp N χ σ := by
  simp [orbitalNumberOp, Matrix.conjTranspose_mul]

theorem orbitalReflection_conjTranspose (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) :
    (orbitalReflection N χ σ)ᴴ = orbitalReflection N χ σ := by
  simp [orbitalReflection, orbitalNumberOp_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul]

/-- Expanding `orbitalNumberOp` into quadratic `a_{p,σ}† a_{q,σ}` terms. -/
theorem orbitalNumberOp_eq_sum (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) :
    orbitalNumberOp N χ σ =
      ∑ p : Fin N, ∑ q : Fin N, ((χ p * χ q : ℝ) : ℂ) •
        ((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *
          jwAnnihilate (2 * N) (spinOrbital N q σ)) := by
  unfold orbitalNumberOp
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_comm (χ q : ℂ) (χ p : ℂ)]

/-- Exact centering identity for a single product of two operators:
$A B = -\frac{1}{4} I + \frac{1}{2}(A + B) + \frac{1}{4}(I - 2A)(I - 2B)$. -/
theorem numberOp_mul_centered {d : ℕ} (A B : Operator d) :
    A * B = (-(4 : ℂ)⁻¹) • (1 : Operator d) + (2 : ℂ)⁻¹ • (A + B) +
      (4 : ℂ)⁻¹ • ((1 - (2 : ℂ) • A) * (1 - (2 : ℂ) • B)) := by
  have hexp :
      (1 - (2 : ℂ) • A) * (1 - (2 : ℂ) • B) =
        1 - (2 : ℂ) • A - (2 : ℂ) • B + (4 : ℂ) • (A * B) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h4 : (2 : ℂ) * 2 = 4 := by norm_num
    rw [h4]
    abel
  rw [hexp]
  module

/-- Exact relation between `oneBodyHamiltonian (vecMulVec u u)` and `orbitalNumberOp u`. -/
theorem oneBodyHamiltonian_vecMulVec {N : ℕ} (u : Fin N → ℝ) :
    oneBodyHamiltonian (vecMulVec u u) =
      ∑ σ : Fin 2, orbitalNumberOp N u σ := by
  unfold oneBodyHamiltonian
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [orbitalNumberOp_eq_sum]
  simp [vecMulVec_apply]

/-- Linearity of `oneBodyHamiltonian` under matrix addition. -/
theorem oneBodyHamiltonian_add {N : ℕ} (h₁ h₂ : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (h₁ + h₂) = oneBodyHamiltonian h₁ + oneBodyHamiltonian h₂ := by
  unfold oneBodyHamiltonian
  simp only [Matrix.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- Linearity of `oneBodyHamiltonian` under real scalar multiplication. -/
theorem oneBodyHamiltonian_smul {N : ℕ} (c : ℝ) (h : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (c • h) = (c : ℂ) • oneBodyHamiltonian h := by
  unfold oneBodyHamiltonian
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul, Finset.smul_sum]

/-- Linearity of `oneBodyHamiltonian` over finite sums. -/
theorem oneBodyHamiltonian_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (∑ i ∈ s, f i) = ∑ i ∈ s, oneBodyHamiltonian (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oneBodyHamiltonian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, oneBodyHamiltonian_add, ih, Finset.sum_insert ha]

/-- Exact THC centering identity (Lee et al. 2021, Eqs. 11–18):
$$H_{\text{THC}} = \left(\sum_\ell t_\ell - \frac{1}{2}\sum_{\mu,\nu} \zeta_{\mu\nu}\right) I
  - \frac{1}{2} \sum_{\ell,\sigma} t_\ell \tilde{Z}_{u_\ell, \sigma}
  + \frac{1}{8} \sum_{\sigma,\tau,\mu,\nu} \zeta_{\mu\nu}
      \tilde{Z}_{\mu,\sigma}\tilde{Z}_{\nu,\tau}.$$ -/
theorem thcHamiltonian_centered {N M : ℕ} (thc : THCFactorization N M)
    (t : Fin N → ℝ) (u : Fin N → Fin N → ℝ)
    (hT : thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ)) :
    thcHamiltonian thc =
      (((∑ ℓ, t ℓ - 2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N)))) -
        (2 : ℂ)⁻¹ • (∑ ℓ : Fin N, ∑ σ : Fin 2, (t ℓ : ℂ) • orbitalReflection N (u ℓ) σ) +
        (8 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ *
            orbitalReflection N (thc.chi ν) τ)) := by
  -- Step 1: Center the two-body term using `numberOp_mul_centered` and `zeta_symm`.
  have h2b :
      (2 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        (thc.zeta μ ν : ℂ) • (orbitalNumberOp N (thc.chi μ) σ *
          orbitalNumberOp N (thc.chi ν) τ)) =
      (-(2 : ℂ)⁻¹ * ((∑ μ, ∑ ν, thc.zeta μ ν : ℝ) : ℂ)) • (1 : Operator (2 ^ (2 * N))) +
        (∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) +
        (8 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ *
            orbitalReflection N (thc.chi ν) τ)) := by
    have hpt :
        ∀ σ τ μ ν,
          (thc.zeta μ ν : ℂ) • (orbitalNumberOp N (thc.chi μ) σ *
            orbitalNumberOp N (thc.chi ν) τ) =
          (-(4 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • (1 : Operator (2 ^ (2 * N))) +
            ((2 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • orbitalNumberOp N (thc.chi μ) σ +
            ((2 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • orbitalNumberOp N (thc.chi ν) τ +
            ((4 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • (orbitalReflection N (thc.chi μ) σ *
              orbitalReflection N (thc.chi ν) τ) := by
      intro σ τ μ ν
      rw [numberOp_mul_centered (orbitalNumberOp N (thc.chi μ) σ)
        (orbitalNumberOp N (thc.chi ν) τ)]
      simp only [orbitalReflection, smul_add, smul_smul]
      ring_nf
      module
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsymm :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          ((2 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • orbitalNumberOp N (thc.chi ν) τ) =
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          ((2 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • orbitalNumberOp N (thc.chi μ) σ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      have hz : thc.zeta ν μ = thc.zeta μ ν := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun thc.zeta_symm.eq μ) ν
      rw [hz]
    rw [hsymm]
    -- Collapse constant & spin sums over Fin 2 (card = 2)
    have hconst :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (-(4 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • (1 : Operator (2 ^ (2 * N)))) =
        (-((∑ μ, ∑ ν, thc.zeta μ ν : ℝ) : ℂ)) • (1 : Operator (2 ^ (2 * N))) := by
      simp only [← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Complex.ofReal_sum]
      congr 1
      simp only [← Finset.mul_sum]
      ring
    have hlin :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          ((2 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • orbitalNumberOp N (thc.chi μ) σ) =
        ∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ 2]
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      congr 1
      ring
    have hquad :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          ((4 : ℂ)⁻¹ * (thc.zeta μ ν : ℂ)) • (orbitalReflection N (thc.chi μ) σ *
            orbitalReflection N (thc.chi ν) τ)) =
        (4 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ *
            orbitalReflection N (thc.chi ν) τ)) := by
      simp only [Finset.smul_sum, smul_smul]
    rw [hconst, hlin, hquad]
    simp only [smul_add, smul_smul]
    have h8 : (2 : ℂ)⁻¹ * (4 : ℂ)⁻¹ = (8 : ℂ)⁻¹ := by norm_num
    rw [h8]
    module
  -- Step 2: Combine `oneBodyHamiltonian thc.h1eMod` with linear shift to form `thcShiftedOneBody`.
  have h1b_shift :
      oneBodyHamiltonian thc.h1eMod +
        (∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) =
      oneBodyHamiltonian (thcShiftedOneBody thc) := by
    have hshift :
        thcShiftedOneBody thc =
          thc.h1eMod +
            ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν • vecMulVec (thc.chi μ) (thc.chi μ) := by
      ext p q
      simp [thcShiftedOneBody, Matrix.sum_apply, vecMulVec_apply, mul_assoc]
    rw [hshift, oneBodyHamiltonian_add]
    congr 1
    rw [oneBodyHamiltonian_sum]
    simp_rw [oneBodyHamiltonian_sum, oneBodyHamiltonian_smul, oneBodyHamiltonian_vecMulVec,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
  -- Step 3: Rewrite `oneBodyHamiltonian (thcShiftedOneBody thc)` in terms of `orbitalReflection`.
  have h1b_refl :
      oneBodyHamiltonian (thcShiftedOneBody thc) =
        ((∑ ℓ, t ℓ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) -
          (2 : ℂ)⁻¹ • (∑ ℓ : Fin N, ∑ σ : Fin 2,
            (t ℓ : ℂ) • orbitalReflection N (u ℓ) σ) := by
    rw [hT, oneBodyHamiltonian_sum]
    simp_rw [oneBodyHamiltonian_smul, oneBodyHamiltonian_vecMulVec, Finset.smul_sum]
    have hpt1 :
        ∀ ℓ σ, (t ℓ : ℂ) • orbitalNumberOp N (u ℓ) σ =
          ((2 : ℂ)⁻¹ * (t ℓ : ℂ)) • (1 : Operator (2 ^ (2 * N))) -
            (2 : ℂ)⁻¹ • ((t ℓ : ℂ) • orbitalReflection N (u ℓ) σ) := by
      intro ℓ σ
      simp only [orbitalReflection, smul_sub, smul_smul]
      module
    simp_rw [hpt1, Finset.sum_sub_distrib]
    have hinner : ∀ ℓ : Fin N,
        (∑ _σ : Fin 2, ((2 : ℂ)⁻¹ * (t ℓ : ℂ)) • (1 : Operator (2 ^ (2 * N)))) =
          (t ℓ : ℂ) • (1 : Operator (2 ^ (2 * N))) := by
      intro ℓ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ 2,
        smul_smul]
      congr 1
      ring
    simp_rw [hinner]
    rw [← Finset.sum_smul, Complex.ofReal_sum]
  -- Step 4: Assemble!
  unfold thcHamiltonian
  rw [h2b]
  have hrearr :
      oneBodyHamiltonian thc.h1eMod +
        ((-(2 : ℂ)⁻¹ * ((∑ μ, ∑ ν, thc.zeta μ ν : ℝ) : ℂ)) • (1 : Operator (2 ^ (2 * N))) +
          (∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
            (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ) +
          (8 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
            (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ *
              orbitalReflection N (thc.chi ν) τ))) =
      (-(2 : ℂ)⁻¹ * ((∑ μ, ∑ ν, thc.zeta μ ν : ℝ) : ℂ)) • (1 : Operator (2 ^ (2 * N))) +
        (oneBodyHamiltonian thc.h1eMod +
          (∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
            (thc.zeta μ ν : ℂ) • orbitalNumberOp N (thc.chi μ) σ)) +
        (8 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ *
            orbitalReflection N (thc.chi ν) τ)) := by abel
  rw [hrearr, h1b_shift, h1b_refl]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  module

end QuantumComputation.THC
