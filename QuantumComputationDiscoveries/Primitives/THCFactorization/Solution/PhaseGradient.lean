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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.Circuits.ResourceCounting
public import QuantumComputation.QuantumHoareLogic.CleanAncilla
public import QuantumComputation.Registers.Embed

/-!
# THC Spec Core Definitions & Phase-Gradient Catalyst Kickback Algebra

Provides the verbatim non-hole definitions from `QuantumComputationSpecs/Primitives/THCFactorization.lean`
(so the discovery module never imports the `sorry`-containing spec module) together with the exact
catalytic kickback identity for `QuantumComputation.Specs.phaseGradientState`:
adding an integer `j` modulo `2 ^ b` into a `b`-qubit register in `phaseGradientState b`
multiplies the state by `Complex.exp (2 * π * Complex.I * j / 2 ^ b)` while leaving
`phaseGradientState b` unchanged.
-/

@[expose] public section

namespace QuantumComputation.Specs

open Operator Matrix Circuit
open scoped Matrix Real

/-- Jordan–Wigner annihilation operator $a_j = Z_0 \cdots Z_{j-1} (|0\rangle\langle 1|)_j$ on `k`
wires. -/
noncomputable def jwAnnihilate (k : ℕ) (j : Fin k) : Operator (2 ^ k) :=
  Matrix.diagonal (fun i ↦ (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (basisBits k i q).val) *
    (QRegister.singleton j).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1)

/-- Spin-orbital wire `2 * p + σ` of spatial orbital `p` with spin `σ`. -/
def spinOrbital (N : ℕ) (p : Fin N) (σ : Fin 2) : Fin (2 * N) :=
  ⟨2 * p.val + σ.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left σ.isLt (2 * p.val))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 p.val).symm)
        (Nat.mul_le_mul_left 2 p.isLt))⟩

/-- Number operator $\tilde{n}_{\chi,\sigma} = b_{\chi,\sigma}^\dagger b_{\chi,\sigma}$ of the
spatial orbital with real coefficients `χ`, where $b_{\chi,\sigma} = \sum_p \chi_p a_{p,\sigma}$. -/
noncomputable def orbitalNumberOp (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) : Operator (2 ^ (2 * N)) :=
  let b := ∑ p : Fin N, (χ p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ)
  bᴴ * b

/-- Projector onto the `η`-electron sector of `k` spin-orbital wires (basis states of Hamming
weight `η`). -/
noncomputable def electronSectorProjector (k η : ℕ) : Operator (2 ^ k) :=
  Matrix.diagonal fun i ↦ if ∑ q, (basisBits k i q).val = η then 1 else 0

open scoped Matrix.Norms.L2Operator in
/-- `A` preserves the `η`-electron sector and agrees with `B` there to spectral norm `ε`. This
admits symmetry-shifted factorizations, which change the Hamiltonian only outside that sector. -/
def AgreesOnElectronSector (N η : ℕ) (A B : Operator (2 ^ (2 * N))) (ε : ℝ) : Prop :=
  let P := electronSectorProjector (2 * N) η
  A * P = P * A ∧ ‖P * (A - B) * P‖ ≤ ε

/-- `U` is a self-inverse `(α, m)`-block-encoding of `A`: `Uᴴ = U`, so a qubitization walk step
$(2|0^m\rangle\langle 0^m| - I) U$ uses one query to `U`, and
$(\langle 0^m| \otimes I) U (|0^m\rangle \otimes I) = A / \alpha$. -/
def IsQubitizedBlockEncodingUnitary {k m : ℕ} (α : ℝ) (A : Operator (2 ^ k))
    (U : Unitary (2 ^ (k + m))) : Prop :=
  let P := (QRegister.block k m le_rfl : QRegister m (k + m)).basisOutcomeProjector 0
  let sysA := (QRegister.block 0 k
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add k)) (Nat.le_add_right k m)) :
    QRegister k (k + m)).embedMatrix A
  0 < α ∧ U.1ᴴ = U.1 ∧ P * U.1 * P = (α : ℂ)⁻¹ • (P * sysA * P)

/-- Phase-gradient state $2^{-b/2} \sum_k e^{-2\pi i k / 2^b} |k\rangle$ on `b` qubits. Adding `j`
into it applies the phase $e^{2\pi i j / 2^b}$ and leaves the state intact, so it is a reusable
catalyst for rotations (Lee et al. 2021, Sec. III.C). -/
noncomputable def phaseGradientState (b : ℕ) : Fin (2 ^ b) → ℂ :=
  fun k ↦ (√(2 ^ b) : ℂ)⁻¹ * Complex.exp (-(2 * π * Complex.I * k.val) / 2 ^ b)

/-- `P` realizes `U` on `rTarget` with clean scratch `rScratch` and a catalyst `rCat` in the
phase-gradient state $|\phi_b\rangle$, which is restored:
$P (|\psi\rangle |0\rangle |\phi_b\rangle) = (U |\psi\rangle) |0\rangle |\phi_b\rangle$. Stated
as `RealizesCleanSubroutine` for $V^{-1} P V$, for any (uncounted) `V` preparing
$|\phi_b\rangle$ from $|0\rangle$. -/
def RealizesCatalyticSubroutine {Var : Type} [DecidableEq Var] {n k m b : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n) (rCat : QRegister b n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rTarget.DisjointWires (rScratch.concat rCat hsc))
    (U : Unitary (2 ^ k)) (P : QProg Var (2 ^ n)) : Prop :=
  ∀ V : Unitary (2 ^ b), (∀ i, V.1 i 0 = phaseGradientState b i) →
    RealizesCleanSubroutine rTarget (rScratch.concat rCat hsc) hdisj U
      (.qSeq (.qAssign (rCat.embedUnitary V)) (.qSeq P (.qAssign (rCat.embedUnitary V⁻¹))))

/-- Rank-`M` Tensor Hypercontraction (THC) factorization of an `N`-spatial-orbital electronic
Hamiltonian: modified one-body matrix $h'_{pq}$ (intended to include the normal-ordering shift
$h_{pq} - \frac{1}{2}\sum_r V_{prrq}$), normalized leaf vectors $\chi^\mu$, and symmetric core
matrix $\zeta_{\mu\nu}$. -/
structure THCFactorization (N M : ℕ) where
  /-- Modified symmetric one-body matrix $h'_{pq}$. -/
  h1eMod : Matrix (Fin N) (Fin N) ℝ
  /-- Symmetry of $h'_{pq}$. -/
  h1eMod_symm : h1eMod.IsSymm
  /-- Leaf vectors $\chi^\mu \in \mathbb{R}^N$. -/
  chi : Fin M → Fin N → ℝ
  /-- Each leaf vector is normalized, so $\tilde{n}_{\mu,\sigma}$ has spectrum $\{0, 1\}$. -/
  chi_norm : ∀ μ, ∑ p, chi μ p ^ 2 = 1
  /-- Core matrix $\zeta_{\mu\nu}$. -/
  zeta : Matrix (Fin M) (Fin M) ℝ
  /-- Symmetry of $\zeta_{\mu\nu}$. -/
  zeta_symm : zeta.IsSymm

/-- One-body term $\sum_{\sigma,p,q} h_{pq} a_{p,\sigma}^\dagger a_{q,\sigma}$. -/
noncomputable def oneBodyHamiltonian {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) :
    Operator (2 ^ (2 * N)) :=
  ∑ σ : Fin 2, ∑ p : Fin N, ∑ q : Fin N, (h p q : ℂ) •
    ((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ * jwAnnihilate (2 * N) (spinOrbital N q σ))

/-- THC Hamiltonian
$H_{\text{THC}} = \sum_{\sigma,p,q} h'_{pq} a_{p,\sigma}^\dagger a_{q,\sigma} +
\frac{1}{2} \sum_{\sigma,\tau} \sum_{\mu,\nu} \zeta_{\mu\nu}
\tilde{n}_{\mu,\sigma} \tilde{n}_{\nu,\tau}$
with $\tilde{n}_{\mu,\sigma} = \tilde{n}_{\chi^\mu,\sigma}$. -/
noncomputable def thcHamiltonian {N M : ℕ} (thc : THCFactorization N M) :
    Operator (2 ^ (2 * N)) :=
  oneBodyHamiltonian thc.h1eMod +
    (2 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
      (thc.zeta μ ν : ℂ) • (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ)

/-- Shifted one-body matrix
$T'_{pq} = h'_{pq} + \sum_{\mu,\nu} \zeta_{\mu\nu} \chi_p^\mu \chi_q^\mu$
obtained by centering $\tilde{n}_{\mu,\sigma}$ around $\frac{1}{2} I$ (Lee et al. 2021,
Eqs. 11–18). -/
noncomputable def thcShiftedOneBody {N M : ℕ} (thc : THCFactorization N M) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun p q ↦ thc.h1eMod p q + ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν * thc.chi μ p * thc.chi μ q

/-- Unit vector reached from $e_0$ by Givens rotations in the planes $(p, p + 1)$, $p < N - 1$,
with angles on the `b`-bit grid $\theta_p = 2\pi k_p / 2^b$ of Lee et al. (2021), Eq. 50: entry
`p` is $(\prod_{q<p} \sin 2\theta_q) \cos 2\theta_p$, their Eq. 49 with $\theta_{N-1} = 0$. -/
noncomputable def givensLeaf {N : ℕ} (b : ℕ) (k : Fin N → ℤ) : Fin N → ℝ :=
  let θ := fun p ↦ 2 * π * k p / 2 ^ b
  fun p ↦ (∏ q ∈ Finset.univ.filter (· < p), Real.sin (2 * θ q)) *
    if p.val + 1 = N then 1 else Real.cos (2 * θ p)

open Real in
/-- A `givensLeaf` is a unit vector. -/
theorem givensLeaf_sum_sq {N : ℕ} [NeZero N] (b : ℕ) (k : Fin N → ℤ) :
    ∑ p, givensLeaf b k p ^ 2 = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne N)).symm⟩
  let φ : ℕ → ℝ := fun q ↦ if h : q < n + 1 then 2 * (2 * π * k ⟨q, h⟩ / 2 ^ b) else 0
  let S : ℕ → ℝ := fun p ↦ ∏ q ∈ Finset.range p, sin (φ q)
  have hmap (p : Fin (n + 1)) :
      (Finset.univ.filter (· < p)).map Fin.valEmbedding = Finset.range p.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  have hleaf : ∀ p : Fin (n + 1), givensLeaf b k p =
      S p * if p.val + 1 = n + 1 then 1 else Real.cos (φ p) := by
    intro p
    have hprod : ∏ q ∈ Finset.univ.filter (· < p), sin (2 * (2 * π * k q / 2 ^ b)) =
        S p := by
      simp only [S, ← hmap p, Finset.prod_map, Fin.valEmbedding_apply, φ, Fin.is_lt,
        ↓reduceDIte, Fin.eta]
    simp only [givensLeaf, hprod, φ, p.is_lt, ↓reduceDIte, Fin.eta]
  have hsum : ∑ p : Fin (n + 1), givensLeaf b k p ^ 2 =
      ∑ p ∈ Finset.range (n + 1), (S p * if p + 1 = n + 1 then 1 else Real.cos (φ p)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hleaf p]
  rw [hsum, Finset.sum_range_succ]
  simp only [↓reduceIte, mul_one]
  have htel : ∀ p ∈ Finset.range n,
      (S p * if p + 1 = n + 1 then 1 else Real.cos (φ p)) ^ 2 = S p ^ 2 - S (p + 1) ^ 2 := by
    intro p hp
    have hne : p + 1 ≠ n + 1 := by
      have := Finset.mem_range.mp hp
      omega
    simp only [hne, ↓reduceIte, S, Finset.prod_range_succ]
    linear_combination (∏ q ∈ Finset.range p, sin (φ q)) ^ 2 * Real.sin_sq_add_cos_sq (φ p)
  rw [Finset.sum_congr rfl htel, Finset.sum_range_sub']
  simp [S]

/-- `thc` is rounded to the grids of the circuit of Lee et al. (2021, Secs. III.B–C), which then
implements `thcHamiltonian thc` exactly, with LCU 1-norm at most `lam`. Each leaf $\chi^\mu$, and
each leaf $u_\ell$ of the rounded eigendecomposition $T' = \sum_\ell t_\ell u_\ell u_\ell^T$ of
`thcShiftedOneBody thc`, is a `givensLeaf beth`. The alias-sampling weights $|t_\ell|$,
$|\zeta_{\mu\nu}|$ ($\mu < \nu$) and $|\zeta_{\mu\mu}| / 2$ are multiples of
$\lambda / (d \cdot 2^{\aleph})$, where $d = N + M(M+1)/2$ and
$\lambda = \sum_\ell |t_\ell| + \frac{1}{2} \sum_{\mu,\nu} |\zeta_{\mu\nu}| \le$ `lam`. For
orthonormal $u_\ell$, $\lambda$ is $\lambda_{\text{THC}}$ of Lee et al. (2021), Eq. 20. -/
def THCFactorization.IsRounded {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ)
    (lam : ℝ) : Prop :=
  (∀ μ, ∃ k, thc.chi μ = givensLeaf beth k) ∧
  ∃ (t : Fin N → ℝ) (k : Fin N → Fin N → ℤ),
    let u := fun ℓ ↦ givensLeaf beth (k ℓ)
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    let q := lamRep / (((N + M * (M + 1) / 2 : ℕ) : ℝ) * 2 ^ aleph)
    thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ) ∧ lamRep ≤ lam ∧
      (∀ ℓ, ∃ j : ℕ, |t ℓ| = j * q) ∧ (∀ μ ν, μ < ν → ∃ j : ℕ, |thc.zeta μ ν| = j * q) ∧
      ∀ μ, ∃ j : ℕ, |thc.zeta μ μ| = 2 * j * q

/-- Number of qubitization walk queries $\lceil \pi \alpha / (2 \varepsilon_{\text{QPE}}) \rceil$
for Heisenberg-limited phase estimation at subnormalization `α` and energy accuracy `εQPE`. -/
noncomputable def qpeWalkSteps (α εQPE : ℝ) : ℕ :=
  Nat.ceil ((π * α) / (2 * εQPE))

/-- By default we allow only a single variable. -/
inductive THCFactorization.Var where | v deriving DecidableEq, Inhabited

end QuantumComputation.Specs

namespace QuantumComputation.THC

open Operator Matrix QuantumComputation.Specs
open scoped Matrix Real

/-- Cyclic modular shift permutation `k ↦ (k + j) mod 2^b` on `Fin (2 ^ b)`. -/
def modAddPerm (b : ℕ) (j : ℕ) : Equiv.Perm (Fin (2 ^ b)) where
  toFun k := ⟨(k.val + j) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
  invFun k := ⟨(k.val + (2 ^ b - j % 2 ^ b)) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
  left_inv k := by
    ext
    dsimp only
    have hpow : 0 < 2 ^ b := by positivity
    have hlt : j % 2 ^ b < 2 ^ b := Nat.mod_lt j hpow
    calc
      ((k.val + j) % 2 ^ b + (2 ^ b - j % 2 ^ b)) % 2 ^ b
        = (k.val + j + (2 ^ b - j % 2 ^ b)) % 2 ^ b := by
            rw [Nat.mod_add_mod]
      _ = (k.val + (j / 2 ^ b * 2 ^ b + j % 2 ^ b) + (2 ^ b - j % 2 ^ b)) % 2 ^ b := by
            rw [Nat.div_add_mod' j (2 ^ b)]
      _ = (k.val + (j / 2 ^ b + 1) * 2 ^ b) % 2 ^ b := by
            congr 1; rw [Nat.add_mul, one_mul]; omega
      _ = k.val % 2 ^ b := by rw [Nat.add_mul_mod_self_right]
      _ = k.val := Nat.mod_eq_of_lt k.isLt
  right_inv k := by
    ext
    dsimp only
    have hpow : 0 < 2 ^ b := by positivity
    have hlt : j % 2 ^ b < 2 ^ b := Nat.mod_lt j hpow
    calc
      ((k.val + (2 ^ b - j % 2 ^ b)) % 2 ^ b + j) % 2 ^ b
        = (k.val + (2 ^ b - j % 2 ^ b) + j) % 2 ^ b := by
            rw [Nat.mod_add_mod]
      _ = (k.val + (2 ^ b - j % 2 ^ b) + (j / 2 ^ b * 2 ^ b + j % 2 ^ b)) % 2 ^ b := by
            rw [Nat.div_add_mod' j (2 ^ b)]
      _ = (k.val + (j / 2 ^ b + 1) * 2 ^ b) % 2 ^ b := by
            congr 1; rw [Nat.add_mul, one_mul]; omega
      _ = k.val % 2 ^ b := by rw [Nat.add_mul_mod_self_right]
      _ = k.val := Nat.mod_eq_of_lt k.isLt

/-- Complex exponential periodicity modulo `2 ^ b`:
`exp (-2πi ((k + (2^b - j % 2^b)) % 2^b) / 2^b) = exp (2πi j / 2^b) * exp (-2πi k / 2^b)`. -/
theorem phaseGradientState_modSub (b j : ℕ) (k : Fin (2 ^ b)) :
    phaseGradientState b ((modAddPerm b j).symm k) =
      Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ b : ℂ)) * phaseGradientState b k := by
  unfold phaseGradientState modAddPerm
  simp only [Equiv.coe_fn_symm_mk]
  have hpow : (2 ^ b : ℂ) ≠ 0 := pow_ne_zero b (by norm_num)
  have hpowN : 0 < 2 ^ b := by positivity
  set r := (k.val + (2 ^ b - j % 2 ^ b)) % 2 ^ b
  have hmod : (r + j) % 2 ^ b = k.val := by
    have hlt : j % 2 ^ b < 2 ^ b := Nat.mod_lt j hpowN
    calc
      (r + j) % 2 ^ b
        = (k.val + (2 ^ b - j % 2 ^ b) + j) % 2 ^ b := by
            dsimp only [r]; rw [Nat.mod_add_mod]
      _ = (k.val + (2 ^ b - j % 2 ^ b) + (j / 2 ^ b * 2 ^ b + j % 2 ^ b)) % 2 ^ b := by
            rw [Nat.div_add_mod' j (2 ^ b)]
      _ = (k.val + (j / 2 ^ b + 1) * 2 ^ b) % 2 ^ b := by
            congr 1; rw [Nat.add_mul, one_mul]; omega
      _ = k.val % 2 ^ b := by rw [Nat.add_mul_mod_self_right]
      _ = k.val := Nat.mod_eq_of_lt k.isLt
  -- Write r + j = q * 2^b + k.val for integer q
  set q := (r + j) / 2 ^ b
  have hdiv : q * 2 ^ b + k.val = r + j := by
    have h := Nat.div_add_mod' (r + j) (2 ^ b)
    rw [hmod] at h
    exact h
  have hdivC : (r : ℂ) = (k.val : ℂ) - (j : ℂ) + (q : ℂ) * (2 ^ b : ℂ) := by
    have hC : (q : ℂ) * (2 ^ b : ℂ) + (k.val : ℂ) = (r : ℂ) + (j : ℂ) := by
      exact_mod_cast hdiv
    linear_combination -hC
  have hexp :
      Complex.exp (-(2 * π * Complex.I * (r : ℂ)) / (2 ^ b : ℂ)) =
        Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ b : ℂ)) *
          Complex.exp (-(2 * π * Complex.I * (k.val : ℂ)) / (2 ^ b : ℂ)) := by
    rw [← Complex.exp_add]
    have hdiff :
        -(2 * π * Complex.I * (r : ℂ)) / (2 ^ b : ℂ) =
          ((2 * π * Complex.I * (j : ℂ)) / (2 ^ b : ℂ) +
            -(2 * π * Complex.I * (k.val : ℂ)) / (2 ^ b : ℂ)) +
          ((-q : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [hdivC]
      push_cast
      field_simp [hpow]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  ring

/-- Permutation matrix of modular addition `|k⟩ ↦ |(k + j) mod 2^b⟩`. -/
def modAddMatrix (b j : ℕ) : Operator (2 ^ b) :=
  Matrix.of fun r c ↦ if modAddPerm b j c = r then 1 else 0

/-- Exact catalytic eigenstate equation: applying the modular-addition permutation matrix
`modAddMatrix b j` (`|k⟩ ↦ |(k + j) mod 2^b⟩`) to `phaseGradientState b` yields
`exp (2πi j / 2^b) • phaseGradientState b` identically! -/
theorem modAddMatrix_mulVec_phaseGradientState (b j : ℕ) :
    modAddMatrix b j *ᵥ phaseGradientState b =
      Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ b : ℂ)) • phaseGradientState b := by
  ext k
  simp only [Matrix.mulVec, dotProduct, modAddMatrix, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((modAddPerm b j).symm k)]
  · simp [phaseGradientState_modSub]
  · intro m _ hm
    have hne : modAddPerm b j m ≠ k := fun h ↦ hm (by rw [← h]; simp)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `phaseGradientState b` is normalized (`∑ k, ‖φ_b k‖² = 1`). -/
theorem phaseGradientState_norm_sq (b : ℕ) :
    ∑ k : Fin (2 ^ b), ‖phaseGradientState b k‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hpt : ∀ k : Fin (2 ^ b), ‖phaseGradientState b k‖ ^ 2 = ((2 ^ b : ℝ))⁻¹ := by
    intro k
    unfold phaseGradientState
    rw [norm_mul, mul_pow]
    have hexp_norm :
        ‖Complex.exp (-(2 * π * Complex.I * (k.val : ℂ)) / (2 ^ b : ℂ))‖ = 1 := by
      have harg :
          -(2 * π * Complex.I * (k.val : ℂ)) / (2 ^ b : ℂ) =
            ((-(2 * π * (k.val : ℝ) / (2 ^ b : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_pow, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp

end QuantumComputation.THC
