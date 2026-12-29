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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareCore
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecode

/-!
# Flat Upper-Triangular Indexing & Exact Vose Alias Table for `thc.IsRounded`

1. `flatToPair` / `pairToFlat`: exact bijection between `[0, M*(M+1)/2)` and `{(μ, ν) | μ ≤ ν < M}`
   using `TriangularDecode.triDecode`.
2. `thcFlatTermSign` / `thcFlatWeight`: exact integer weights `j : Fin (N + M*(M+1)/2) → ℕ`
   summing to `d * 2 ^ aleph` and signs reconstructing `(-t_ℓ)` (`1`-body) and `ζ_{μν}` (`2`-body).
3. `thc_exists_strict_alias_table`: produces `(keep, alt, sign, altSign)` with
   `∀ i, keep i < 2 ^ aleph` and exact expectation
   `∑_i (p_i * (-1)^{sign i}) • op i = (1 / lamRep) • (thcHamiltonian thc - c_0 • 1)`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QuantumComputation.Specs
open scoped Matrix Real

/-! ## Section 1: Exact Bijection `s ∈ [0, tri M) ↔ {(μ, ν) | μ ≤ ν < M}` -/

theorem tri_mul_two (M : ℕ) : tri M = M * (M + 1) / 2 := rfl

theorem flatToTri_spec {M s : ℕ} (hs : s < M * (M + 1) / 2) :
    let (μ, ν) := triDecode (Nat.clog 2 M) s
    s = tri ν + μ ∧ μ ≤ ν ∧ ν < M := by
  have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by decide) M
  have hs' : s < tri (2 ^ Nat.clog 2 M) :=
    lt_of_lt_of_le (by simpa [tri_mul_two] using hs) (tri_mono hM_le)
  have h := triDecode_spec (Nat.clog 2 M) s hs'
  dsimp only at h ⊢
  rcases h with ⟨hsum, hle, _⟩
  refine ⟨hsum, hle, ?_⟩
  by_contra hge
  push_neg at hge
  have hmono : tri M ≤ tri (triDecode (Nat.clog 2 M) s).2 := tri_mono hge
  have : M * (M + 1) / 2 = tri M := rfl
  omega

/-- Bijection between upper-triangular pairs `{(μ, ν) : Fin M × Fin M | μ ≤ ν}` and `Fin (tri M)`. -/
def triPairEquiv (M : ℕ) :
    { p : Fin M × Fin M // p.1 ≤ p.2 } ≃ Fin (M * (M + 1) / 2) where
  toFun p := ⟨tri p.1.2.val + p.1.1.val, by
    have h1 : tri p.1.2.val + p.1.1.val < tri (p.1.2.val + 1) := by
      rw [tri_succ]; have : p.1.1.val ≤ p.1.2.val := p.2; omega
    exact lt_of_lt_of_le h1 (tri_mono p.1.2.isLt)⟩
  invFun s :=
    let r := triDecode (Nat.clog 2 M) s.val
    have hr := flatToTri_spec s.isLt
    ⟨(⟨r.1, lt_of_le_of_lt hr.2.1 hr.2.2⟩, ⟨r.2, hr.2.2⟩), by exact hr.2.1⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · have hν : p.1.2.val < 2 ^ Nat.clog 2 M :=
        lt_of_lt_of_le p.1.2.isLt (Nat.le_pow_clog (by decide) M)
      have h := triDecode_tri_add (Nat.clog 2 M) p.1.1.val p.1.2.val p.2 hν
      exact Fin.ext (congrArg Prod.fst h)
    · have hν : p.1.2.val < 2 ^ Nat.clog 2 M :=
        lt_of_lt_of_le p.1.2.isLt (Nat.le_pow_clog (by decide) M)
      have h := triDecode_tri_add (Nat.clog 2 M) p.1.1.val p.1.2.val p.2 hν
      exact Fin.ext (congrArg Prod.snd h)
  right_inv s := by
    apply Fin.ext
    dsimp only
    have hr := flatToTri_spec s.isLt
    exact hr.1.symm

/-! ## Section 2: Sum over Upper Triangle Equals `½ ∑ μ, ∑ ν` -/

theorem sum_tri_eq_half_sum_symm {M : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (f : Fin M → Fin M → α) (hsym : ∀ μ ν, f μ ν = f ν μ) :
    (∑ p : { p : Fin M × Fin M // p.1 ≤ p.2 },
      (if p.1.1 = p.1.2 then (2⁻¹ : ℝ) • f p.1.1 p.1.2 else f p.1.1 p.1.2)) =
    (2⁻¹ : ℝ) • ∑ μ : Fin M, ∑ ν : Fin M, f μ ν := by
  have h1 : ∑ μ : Fin M, ∑ ν : Fin M, f μ ν =
      ∑ p : Fin M × Fin M, f p.1 p.2 := (Fintype.sum_prod_type' f).symm
  rw [h1]
  have hsplit : ∑ p : Fin M × Fin M, f p.1 p.2 =
      (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), f p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 = p.2), f p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.2 < p.1), f p.1 p.2) := by
    have hdisj12 : Disjoint (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 = p.2) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact (ne_of_lt h1) h2
    have hdisj123 : Disjoint ((Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 = p.2))
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h
      · exact lt_asymm h hp2
      · exact (ne_of_gt hp2) h
    have hunion : ((Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 = p.2)) ∪
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.2 < p.1) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have hgt_eq_lt :
      (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.2 < p.1), f p.1 p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), f p.1 p.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩)
      (fun p _ ↦ hsym p.1 p.2)
  have hL :
      (∑ p : { p : Fin M × Fin M // p.1 ≤ p.2 },
        if p.1.1 = p.1.2 then (2⁻¹ : ℝ) • f p.1.1 p.1.2 else f p.1.1 p.1.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), f p.1 p.2) +
      (2⁻¹ : ℝ) • (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 = p.2), f p.1 p.2) := by
    rw [show (∑ p : { p : Fin M × Fin M // p.1 ≤ p.2 },
          if p.1.1 = p.1.2 then (2⁻¹ : ℝ) • f p.1.1 p.1.2 else f p.1.1 p.1.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≤ p.2),
          if p.1 = p.2 then (2⁻¹ : ℝ) • f p.1 p.2 else f p.1 p.2 from by
        symm
        exact Finset.sum_subtype (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≤ p.2)
          (p := fun p : Fin M × Fin M ↦ p.1 ≤ p.2)
          (fun p ↦ by simp)
          (fun p ↦ if p.1 = p.2 then (2⁻¹ : ℝ) • f p.1 p.2 else f p.1 p.2)]
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 = p.2) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact (ne_of_lt h1) h2
    have hu : (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 = p.2) =
        Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≤ p.2 := by
      ext p; simp [le_iff_lt_or_eq]
    rw [← hu, Finset.sum_union hdisj, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [if_neg (ne_of_lt hp)]
    · exact Finset.sum_congr rfl fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [if_pos hp]
  rw [hL, hsplit, hgt_eq_lt, smul_add, smul_add]
  set Slt := ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2), f p.1 p.2
  set Seq := ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 = p.2), f p.1 p.2
  have h2 : (2⁻¹ : ℝ) • Slt + (2⁻¹ : ℝ) • Slt = Slt := by
    rw [← add_smul, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul]
  calc Slt + (2⁻¹ : ℝ) • Seq
      = (2⁻¹ : ℝ) • Slt + (2⁻¹ : ℝ) • Slt + (2⁻¹ : ℝ) • Seq := by rw [h2]
    _ = (2⁻¹ : ℝ) • Slt + (2⁻¹ : ℝ) • Seq + (2⁻¹ : ℝ) • Slt := by abel

/-! ## Section 3: Exact Flat Alias Table From `THCFactorization.IsRounded` -/

/-- Exact signed operator contributed by flat entry `idx ∈ Fin (N + M*(M+1)/2)`
(without the sign `(-1)^{sign idx}`):
- `idx < N`: `½ ∑_σ Z̃_{u_ℓ, σ}`
- `idx ≥ N` (`s = idx - N`, decoded to `(μ, ν)` with `μ ≤ ν`):
  - `μ < ν`: `⅛ ∑_{σ,τ} (Z̃_{μ,σ} Z̃_{ν,τ} + Z̃_{ν,τ} Z̃_{μ,σ})`
  - `μ = ν`: `¼ ∑_{σ,τ} Z̃_{μ,σ} Z̃_{μ,τ}`. -/
noncomputable def thcFlatOp {N M : ℕ} (thc : THCFactorization N M)
    (u : Fin N → Fin N → ℝ) (idx : Fin (thcNumTerms N M)) : Operator (2 ^ (2 * N)) :=
  if h : idx.val < N then
    (2 : ℂ)⁻¹ • ∑ σ : Fin 2, orbitalReflection N (u ⟨idx.val, h⟩) σ
  else
    let s : Fin (M * (M + 1) / 2) := ⟨idx.val - N, by
      have hi : idx.val < N + M * (M + 1) / 2 := idx.isLt; omega⟩
    let p := (triPairEquiv M).symm s
    let μ := p.1.1
    let ν := p.1.2
    if μ = ν then
      (4 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
        orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi μ) τ
    else
      (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
        (orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ +
         orbitalReflection N (thc.chi ν) τ * orbitalReflection N (thc.chi μ) σ)

/-- Exact sign bit for flat entry `idx`:
- `1`-body (`idx < N`): `decide (0 ≤ t ℓ)` (so `(-1)^{sign} |t_ℓ| = -t_ℓ`!)
- `2`-body (`idx ≥ N`): `decide (zeta μ ν < 0)` (so `(-1)^{sign} |zeta μ ν| = zeta μ ν`!). -/
noncomputable def thcFlatSign {N M : ℕ} (thc : THCFactorization N M)
    (t : Fin N → ℝ) (idx : Fin (thcNumTerms N M)) : Bool :=
  if h : idx.val < N then
    decide (0 ≤ t ⟨idx.val, h⟩)
  else
    let s : Fin (M * (M + 1) / 2) := ⟨idx.val - N, by
      have hi : idx.val < N + M * (M + 1) / 2 := idx.isLt; omega⟩
    let p := (triPairEquiv M).symm s
    decide (thc.zeta p.1.1 p.1.2 < 0)

/-- Exact signed alias-table LCU sum equals `thcHamiltonian thc - c_0 • 1` on the entire space! -/
theorem thc_flat_alias_lcu_exact {N M aleph : ℕ} (thc : THCFactorization N M)
    (t : Fin N → ℝ) (u : Fin N → Fin N → ℝ)
    (hT' : thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ))
    (hpos : 0 < ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|)
    (hj1 : ∀ ℓ, ∃ j : ℕ, |t ℓ| = j * ((∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|) /
      ((thcNumTerms N M : ℝ) * 2 ^ aleph)))
    (hj2 : ∀ μ ν, μ < ν → ∃ j : ℕ, |thc.zeta μ ν| = j * ((∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|) /
      ((thcNumTerms N M : ℝ) * 2 ^ aleph)))
    (hj3 : ∀ μ, ∃ j : ℕ, |thc.zeta μ μ| = 2 * j * ((∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|) /
      ((thcNumTerms N M : ℝ) * 2 ^ aleph))) :
    let d := thcNumTerms N M
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    let c0 := (∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν
    ∃ (W : Fin d → ℕ) (keep : Fin d → ℕ) (alt : Fin d → Fin d),
      (∑ i : Fin d, W i = d * 2 ^ aleph) ∧
      (∀ i : Fin d, keep i < 2 ^ aleph) ∧
      (∀ i : Fin d, keep i + ∑ j ∈ Finset.univ.filter (fun j ↦ alt j = i), (2 ^ aleph - keep j) = W i) ∧
      (∑ i : Fin d, (((W i : ℝ) / ((d : ℝ) * 2 ^ aleph) *
          if thcFlatSign thc t i then -1 else 1 : ℝ) : ℂ) • thcFlatOp thc u i =
        (lamRep⁻¹ : ℂ) • (thcHamiltonian thc - (c0 : ℂ) • (1 : Operator (2 ^ (2 * N))))) := by
  intro d lamRep c0
  let q : ℝ := lamRep / ((d : ℝ) * 2 ^ aleph)
  have hd_pos : 0 < d := by
    by_contra h0; push_neg at h0
    have hd0 : d = 0 := Nat.le_zero.mp h0
    have hN0 : N = 0 := by unfold d thcNumTerms at hd0; omega
    have hM0 : M = 0 := by
      unfold d thcNumTerms at hd0
      by_contra hne
      have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hne
      have hpos_tri : 0 < M * (M + 1) / 2 := Nat.div_pos (by nlinarith) (by decide)
      omega
    subst hN0; subst hM0; simp [lamRep] at hpos
  have hq_pos : 0 < q := by unfold q; positivity
  let W1 : Fin N → ℕ := fun ℓ ↦ Classical.choose (hj1 ℓ)
  have hW1 : ∀ ℓ, |t ℓ| = (W1 ℓ : ℝ) * q := fun ℓ ↦ Classical.choose_spec (hj1 ℓ)
  let W2 : { p : Fin M × Fin M // p.1 ≤ p.2 } → ℕ := fun p ↦
    if h : p.1.1 = p.1.2 then Classical.choose (hj3 p.1.1)
    else Classical.choose (hj2 p.1.1 p.1.2 (lt_of_le_of_ne p.2 h))
  have hW2 : ∀ p : { p : Fin M × Fin M // p.1 ≤ p.2 },
      (W2 p : ℝ) * q = if p.1.1 = p.1.2 then 2⁻¹ * |thc.zeta p.1.1 p.1.2| else |thc.zeta p.1.1 p.1.2| := by
    intro p; dsimp only [W2]
    split_ifs with h
    · rw [h]
      have hs : ∃ j : ℕ, |thc.zeta p.1.2 p.1.2| = 2 * (j : ℝ) * q := hj3 p.1.2
      have hspec := Classical.choose_spec hs
      have hch : Classical.choose (hj3 p.1.2) = Classical.choose hs := rfl
      rw [hch]; linarith
    · exact (Classical.choose_spec (hj2 p.1.1 p.1.2 (lt_of_le_of_ne p.2 h))).symm
  let W : Fin d → ℕ := fun i ↦
    if h : i.val < N then W1 ⟨i.val, h⟩
    else W2 ((triPairEquiv M).symm ⟨i.val - N, by
      have hi : i.val < N + M * (M + 1) / 2 := i.isLt; omega⟩)
  have hW_real : ∑ i : Fin d, (W i : ℝ) * q = lamRep := by
    have hsplit : ∑ i : Fin d, (W i : ℝ) * q =
        (∑ ℓ : Fin N, (W1 ℓ : ℝ) * q) +
        (∑ s : Fin (M * (M + 1) / 2), (W2 ((triPairEquiv M).symm s) : ℝ) * q) := by
      change ∑ i : Fin (N + M * (M + 1) / 2), (W i : ℝ) * q = _
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp [W, ℓ.isLt]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [W, show ¬(N + s.val < N) by omega]
    rw [hsplit]
    have h1 : ∑ ℓ : Fin N, (W1 ℓ : ℝ) * q = ∑ ℓ : Fin N, |t ℓ| :=
      Finset.sum_congr rfl fun ℓ _ ↦ (hW1 ℓ).symm
    have h2 : ∑ s : Fin (M * (M + 1) / 2), (W2 ((triPairEquiv M).symm s) : ℝ) * q =
        2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, |thc.zeta μ ν| := by
      rw [Equiv.sum_comp (triPairEquiv M).symm (fun p ↦ (W2 p : ℝ) * q)]
      have hsym : ∀ μ ν : Fin M, |thc.zeta μ ν| = |thc.zeta ν μ| := fun μ ν ↦ by
        have := congrFun (congrFun thc.zeta_symm ν) μ; simp only [Matrix.transpose_apply] at this; rw [this]
      calc ∑ p : { p : Fin M × Fin M // p.1 ≤ p.2 }, (W2 p : ℝ) * q
          = ∑ p : { p : Fin M × Fin M // p.1 ≤ p.2 },
              if p.1.1 = p.1.2 then (2⁻¹ : ℝ) • |thc.zeta p.1.1 p.1.2| else |thc.zeta p.1.1 p.1.2| :=
            Finset.sum_congr rfl fun p _ ↦ by simpa [smul_eq_mul] using hW2 p
        _ = (2⁻¹ : ℝ) • ∑ μ : Fin M, ∑ ν : Fin M, |thc.zeta μ ν| :=
            sum_tri_eq_half_sum_symm (fun μ ν ↦ |thc.zeta μ ν|) hsym
        _ = 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, |thc.zeta μ ν| := rfl
    rw [h1, h2]
  have hW_sum : ∑ i : Fin d, W i = d * 2 ^ aleph := by
    have hr : (∑ i : Fin d, (W i : ℝ)) * q = ((d * 2 ^ aleph : ℕ) : ℝ) * q := by
      rw [Finset.sum_mul, hW_real]
      unfold q; push_cast
      field_simp
    have hreal : (∑ i : Fin d, (W i : ℝ)) = ((d * 2 ^ aleph : ℕ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hq_pos) hr
    have hcast : ((∑ i : Fin d, W i : ℕ) : ℝ) = ((d * 2 ^ aleph : ℕ) : ℝ) := by
      simpa only [Nat.cast_sum] using hreal
    exact Nat.cast_injective hcast
  obtain ⟨keep0, alt0, hle0, hexact0⟩ := exists_voseAlias (2 ^ aleph) W hW_sum
  obtain ⟨keep, alt, hlt, hexact⟩ := aliasTable_strict (by positivity : 0 < 2 ^ aleph)
    keep0 alt0 W hle0 hexact0
  refine ⟨W, keep, alt, hW_sum, hlt, hexact, ?_⟩
  have hprob : ∀ i : Fin d,
      (W i : ℝ) / ((d : ℝ) * 2 ^ aleph) = lamRep⁻¹ * ((W i : ℝ) * q) := fun i ↦ by
    unfold q
    have hl : lamRep ≠ 0 := ne_of_gt hpos
    have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp
  have hmain :
      ∑ i : Fin d, ((((W i : ℝ) * (if thcFlatSign thc t i then -1 else 1) * q : ℝ) : ℂ)) • thcFlatOp thc u i =
      thcHamiltonian thc - (c0 : ℂ) • (1 : Operator (2 ^ (2 * N))) := by
    rw [← thc_lcu_operator_identity thc t u hT']
    change ∑ i : Fin (N + M * (M + 1) / 2), _ = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hsign : (W1 ℓ : ℝ) * (if decide (0 ≤ t ℓ) then -1 else 1) * q = -t ℓ := by
        have := hW1 ℓ; by_cases ht : 0 ≤ t ℓ
        · simp [ht, abs_of_nonneg ht] at this ⊢; linarith
        · push_neg at ht; simp [not_le.mpr ht, abs_of_neg ht] at this ⊢; linarith
      simp only [W, thcFlatSign, thcFlatOp, Fin.val_castAdd, ℓ.isLt, ↓reduceDIte]
      rw [hsign]; push_cast; rfl
    · rw [show (∑ s : Fin (M * (M + 1) / 2),
          (((W (Fin.natAdd N s) : ℝ) * (if thcFlatSign thc t (Fin.natAdd N s) then -1 else 1) * q : ℝ) : ℂ) •
            thcFlatOp thc u (Fin.natAdd N s)) =
        ∑ s : Fin (M * (M + 1) / 2),
          ((((W2 ((triPairEquiv M).symm s) : ℝ) *
            (if decide (thc.zeta ((triPairEquiv M).symm s).1.1 ((triPairEquiv M).symm s).1.2 < 0)
              then -1 else 1) * q : ℝ) : ℂ)) •
            (if ((triPairEquiv M).symm s).1.1 = ((triPairEquiv M).symm s).1.2 then
              (4 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi ((triPairEquiv M).symm s).1.1) σ *
                orbitalReflection N (thc.chi ((triPairEquiv M).symm s).1.1) τ
             else
              (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
                (orbitalReflection N (thc.chi ((triPairEquiv M).symm s).1.1) σ *
                  orbitalReflection N (thc.chi ((triPairEquiv M).symm s).1.2) τ +
                 orbitalReflection N (thc.chi ((triPairEquiv M).symm s).1.2) τ *
                  orbitalReflection N (thc.chi ((triPairEquiv M).symm s).1.1) σ)) from
        Finset.sum_congr rfl fun s _ ↦ by
          simp [W, thcFlatSign, thcFlatOp, Fin.val_natAdd, show ¬(N + s.val < N) by omega]]
      rw [Equiv.sum_comp (triPairEquiv M).symm (fun p ↦
        ((((W2 p : ℝ) * (if decide (thc.zeta p.1.1 p.1.2 < 0) then -1 else 1) * q : ℝ) : ℂ)) •
          (if p.1.1 = p.1.2 then
            (4 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
              orbitalReflection N (thc.chi p.1.1) σ * orbitalReflection N (thc.chi p.1.1) τ
           else
            (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
              (orbitalReflection N (thc.chi p.1.1) σ * orbitalReflection N (thc.chi p.1.2) τ +
               orbitalReflection N (thc.chi p.1.2) τ * orbitalReflection N (thc.chi p.1.1) σ)))]
      have h2_eq :
          (∑ p : { p : Fin M × Fin M // p.1 ≤ p.2 },
            (((W2 p : ℝ) * (if decide (thc.zeta p.1.1 p.1.2 < 0) then -1 else 1) * q : ℝ) : ℂ) •
              (if p.1.1 = p.1.2 then
                (4 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
                  orbitalReflection N (thc.chi p.1.1) σ * orbitalReflection N (thc.chi p.1.1) τ
               else
                (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2,
                  (orbitalReflection N (thc.chi p.1.1) σ * orbitalReflection N (thc.chi p.1.2) τ +
                   orbitalReflection N (thc.chi p.1.2) τ * orbitalReflection N (thc.chi p.1.1) σ))) =
          (8 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
            (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ) := by
        have hswap_inner :
            (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
              (thc.zeta μ ν : ℂ) • (orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ)) =
            ∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) •
              ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ := by
          simp_rw [Finset.smul_sum]
          calc ∑ σ, ∑ τ, ∑ μ, ∑ ν, _
              = ∑ σ, ∑ μ, ∑ τ, ∑ ν, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ μ, ∑ σ, ∑ τ, ∑ ν, _ := Finset.sum_comm
            _ = ∑ μ, ∑ σ, ∑ ν, ∑ τ, _ :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ μ, ∑ ν, ∑ σ, ∑ τ, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap_inner]
        -- Direct symmetric pairing `g μ ν := ∑_{σ,τ} (Z_{μ,σ} Z_{ν,τ} + Z_{ν,τ} Z_{μ,σ})`!
        let g (μ ν : Fin M) : Operator (2 ^ (2 * N)) :=
          (thc.zeta μ ν : ℂ) •
            ∑ σ : Fin 2, ∑ τ : Fin 2,
              (orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ +
               orbitalReflection N (thc.chi ν) τ * orbitalReflection N (thc.chi μ) σ)
        have hg_sym : ∀ μ ν : Fin M, g μ ν = g ν μ := fun μ ν ↦ by
          dsimp only [g]
          have hsym : thc.zeta μ ν = thc.zeta ν μ := by
            simpa using congrFun (congrFun thc.zeta_symm ν) μ
          rw [hsym]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ add_comm _ _
        have hsum_g :
            (∑ μ : Fin M, ∑ ν : Fin M, g μ ν) =
            (2 : ℂ) • ∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) •
              ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ := by
          have hrev :
              (∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) •
                ∑ σ : Fin 2, ∑ τ : Fin 2,
                  orbitalReflection N (thc.chi ν) τ * orbitalReflection N (thc.chi μ) σ) =
              ∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) •
                ∑ σ : Fin 2, ∑ τ : Fin 2,
                  orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
            have hsym : thc.zeta μ ν = thc.zeta ν μ := by
              simpa using congrFun (congrFun thc.zeta_symm ν) μ
            rw [hsym]
            exact congrArg ((thc.zeta ν μ : ℂ) • ·) Finset.sum_comm
          have hadd_g : ∀ (μ ν : Fin M), g μ ν =
              (thc.zeta μ ν : ℂ) • ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi μ) σ * orbitalReflection N (thc.chi ν) τ +
              (thc.zeta μ ν : ℂ) • ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi ν) τ * orbitalReflection N (thc.chi μ) σ := by
            intro μ ν; dsimp only [g]
            simp_rw [Finset.sum_add_distrib, smul_add]
          simp_rw [hadd_g, Finset.sum_add_distrib]
          rw [hrev, two_smul]
        have htri := sum_tri_eq_half_sum_symm g hg_sym
        have hhalf2 : ∀ (A : Operator (2 ^ (2 * N))), (2⁻¹ : ℝ) • ((2 : ℂ) • A) = A := fun A ↦ by
          change ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • A) = A
          rw [smul_smul]; norm_num
        rw [hsum_g, hhalf2] at htri
        rw [← htri, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hsign_z : ∀ x : ℝ, |x| * (if decide (x < 0) then -1 else 1) = x := fun x ↦ by
          by_cases hx : x < 0
          · simp [hx, abs_of_neg hx]
          · push_neg at hx; simp [not_lt.mpr hx, abs_of_nonneg hx]
        have hw := hW2 p
        by_cases heq : p.1.1 = p.1.2
        · simp only [heq, ↓reduceIte, g, smul_add, Finset.sum_add_distrib]
          have hcoeff : ((W2 p : ℝ) * (if decide (thc.zeta p.1.2 p.1.2 < 0) then -1 else 1) * q : ℝ) =
              2⁻¹ * thc.zeta p.1.2 p.1.2 := by
            have := hw; simp only [heq, ↓reduceIte] at this
            calc (W2 p : ℝ) * (if decide (thc.zeta p.1.2 p.1.2 < 0) then -1 else 1) * q
                = ((W2 p : ℝ) * q) * (if decide (thc.zeta p.1.2 p.1.2 < 0) then -1 else 1) := by ring
              _ = 2⁻¹ * (|thc.zeta p.1.2 p.1.2| * (if decide (thc.zeta p.1.2 p.1.2 < 0) then -1 else 1)) := by
                  rw [this]; ring
              _ = 2⁻¹ * thc.zeta p.1.2 p.1.2 := by rw [hsign_z]
          rw [hcoeff, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul]
          have hcomm_sum :
              (∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi p.1.2) τ * orbitalReflection N (thc.chi p.1.2) σ) =
              ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi p.1.2) σ * orbitalReflection N (thc.chi p.1.2) τ :=
            Finset.sum_comm
          have hhalf_c : ∀ (A : Operator (2 ^ (2 * N))),
              (2⁻¹ : ℝ) • ((thc.zeta p.1.2 p.1.2 : ℂ) • A) =
                ((2⁻¹ : ℂ) * (thc.zeta p.1.2 p.1.2 : ℂ)) • A := fun A ↦ by
            change ((2⁻¹ : ℝ) : ℂ) • ((thc.zeta p.1.2 p.1.2 : ℂ) • A) = _
            rw [smul_smul]; push_cast; rfl
          rw [hcomm_sum, hhalf_c]
          simp only [smul_smul, ← add_smul]
          congr 1; ring
        · simp only [heq, ↓reduceIte, g, smul_smul]
          have hcoeff : ((W2 p : ℝ) * (if decide (thc.zeta p.1.1 p.1.2 < 0) then -1 else 1) * q : ℝ) =
              thc.zeta p.1.1 p.1.2 := by
            have := hw; simp only [heq, ↓reduceIte] at this
            calc (W2 p : ℝ) * (if decide (thc.zeta p.1.1 p.1.2 < 0) then -1 else 1) * q
                = ((W2 p : ℝ) * q) * (if decide (thc.zeta p.1.1 p.1.2 < 0) then -1 else 1) := by ring
              _ = |thc.zeta p.1.1 p.1.2| * (if decide (thc.zeta p.1.1 p.1.2 < 0) then -1 else 1) := by
                  rw [this]
              _ = thc.zeta p.1.1 p.1.2 := hsign_z _
          rw [hcoeff]
          congr 1; ring
      exact h2_eq
  rw [← hmain, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [show (W i : ℝ) / ((d : ℝ) * 2 ^ aleph) * (if thcFlatSign thc t i then -1 else 1) =
        lamRep⁻¹ * ((W i : ℝ) * (if thcFlatSign thc t i then -1 else 1) * q) by
      rw [hprob i]; ring]
  push_cast; rfl

end QuantumComputation.THC
