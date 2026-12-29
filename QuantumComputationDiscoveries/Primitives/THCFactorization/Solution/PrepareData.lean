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

public import Mathlib.Tactic

/-!
# Compressed Flat-Index Vose Alias Decomposition

Proves exact Vose alias sampling decomposition over arbitrary non-dyadic size `d ≥ 1`
and denominator `K = 2 ^ aleph`:
Given any weights `W : Fin d → ℕ` with `∑ i, W i = d * K`, there exist
`keep : Fin d → ℕ` (`keep i ≤ K`) and `alt : Fin d → Fin d` such that for every `x : Fin d`:
`keep x + ∑ i ∈ Finset.univ.filter (fun i ↦ alt i = x), (K - keep i) = W x`.

Because `alt` stores a single flat index `Fin d` (instead of unpacked `(μ, ν)` pairs),
each alias ROM word requires only `nFlat + aleph + 2` bits (`28` bits for Reiher FeMoco,
`29` bits for Li FeMoco vs `50/54` bits unpacked).
-/

@[expose] public section

namespace QuantumComputation.THC

/-- A valid Vose alias table for weights `W : Fin d → ℕ` with common denominator `K`. -/
structure AliasTable {d : ℕ} (K : ℕ) (W : Fin d → ℕ) where
  keep : Fin d → ℕ
  alt : Fin d → Fin d
  keep_le : ∀ i, keep i ≤ K
  exact : ∀ x : Fin d,
    keep x + ∑ i ∈ Finset.univ.filter (fun i ↦ alt i = x), (K - keep i) = W x

/-- Helper: if `∑ i ∈ s, f i = s.card * K` and some `i ∈ s` has `f i ≠ K`, then there exist
`u ∈ s` with `f u < K` and `o ∈ s` with `K < f o`. -/
theorem exists_under_over {ι : Type*} (s : Finset ι) (K : ℕ) (f : ι → ℕ)
    (hsum : ∑ i ∈ s, f i = s.card * K) (hne : ∃ i ∈ s, f i ≠ K) :
    (∃ u ∈ s, f u < K) ∧ (∃ o ∈ s, K < f o) := by
  constructor
  · by_contra hall
    push Not at hall
    rcases hne with ⟨i₀, hi₀, hfi₀⟩
    have hgt : K < f i₀ := lt_of_le_of_ne (hall i₀ hi₀) hfi₀.symm
    have hlt : s.card * K < ∑ i ∈ s, f i := by
      have hconst : s.card * K = ∑ _i ∈ s, K := by simp
      rw [hconst]
      exact Finset.sum_lt_sum (fun i hi ↦ hall i hi) ⟨i₀, hi₀, hgt⟩
    omega
  · by_contra hall
    push Not at hall
    rcases hne with ⟨i₀, hi₀, hfi₀⟩
    have hlt₀ : f i₀ < K := lt_of_le_of_ne (hall i₀ hi₀) hfi₀
    have hlt : ∑ i ∈ s, f i < s.card * K := by
      have hconst : s.card * K = ∑ _i ∈ s, K := by simp
      rw [hconst]
      exact Finset.sum_lt_sum (fun i hi ↦ hall i hi) ⟨i₀, hi₀, hlt₀⟩
    omega

/-- Auxiliary strong-induction construction of a Vose alias table over a subset `active` of
unassigned bins (while all `i ∉ active` have `W i = K` and `keep i = K`). -/
theorem voseAlias_aux {d : ℕ} (K : ℕ) :
    ∀ (m : ℕ) (active : Finset (Fin d)) (W : Fin d → ℕ),
      active.card = m →
      (∀ i, i ∉ active → W i = K) →
      ∑ i ∈ active, W i = active.card * K →
      ∃ T : AliasTable K W, ∀ i, i ∉ active → T.keep i = K := by
  intro m
  induction m with
  | zero =>
    intro active W hcard hfixed _
    have hempty : active = ∅ := Finset.card_eq_zero.mp hcard
    have hall : ∀ i, W i = K := fun i ↦ hfixed i (by simp [hempty])
    exact ⟨{
      keep := fun _ ↦ K
      alt := id
      keep_le := fun _ ↦ le_rfl
      exact := fun x ↦ by simp [hall x]
    }, fun _ _ ↦ rfl⟩
  | succ m ih =>
    intro active W hcard hfixed hsum
    by_cases hall : ∀ i ∈ active, W i = K
    · have hall' : ∀ i, W i = K := fun i ↦ by
        by_cases hi : i ∈ active
        · exact hall i hi
        · exact hfixed i hi
      exact ⟨{
        keep := fun _ ↦ K
        alt := id
        keep_le := fun _ ↦ le_rfl
        exact := fun x ↦ by simp [hall' x]
      }, fun _ _ ↦ rfl⟩
    · push Not at hall
      rcases exists_under_over active K W hsum hall with ⟨⟨u, hu, hult⟩, ⟨o, ho, hogt⟩⟩
      have huo : u ≠ o := fun h ↦ by subst h; omega
      let active' := active.erase u
      have hcard_erase : active'.card = active.card - 1 := Finset.card_erase_of_mem hu
      have hcard' : active'.card = m := by omega
      have hfixed' : ∀ i, i ∉ active' →
          (if i = u then K else if i = o then W o - (K - W u) else W i) = K := by
        intro i hi
        by_cases hiu : i = u
        · simp [hiu]
        · have hi' : i ∉ active := fun hmem ↦ hi (Finset.mem_erase.mpr ⟨hiu, hmem⟩)
          have hio : i ≠ o := fun h ↦ hi' (h ▸ ho)
          simp [hiu, hio, hfixed i hi']
      let W' : Fin d → ℕ := fun i ↦
        if i = u then K
        else if i = o then W o - (K - W u)
        else W i
      have ho' : o ∈ active' := Finset.mem_erase.mpr ⟨huo.symm, ho⟩
      have hsum' : ∑ i ∈ active', W' i = active'.card * K := by
        have hsplit1 : ∑ i ∈ active, W i = W u + ∑ i ∈ active', W i := by
          rw [← Finset.add_sum_erase active W hu]
        have hsplit2 : ∑ i ∈ active', W i = W o + ∑ i ∈ active'.erase o, W i := by
          rw [← Finset.add_sum_erase active' W ho']
        have hsplit3 : ∑ i ∈ active', W' i = W' o + ∑ i ∈ active'.erase o, W' i := by
          rw [← Finset.add_sum_erase active' W' ho']
        have hrest : ∑ i ∈ active'.erase o, W' i = ∑ i ∈ active'.erase o, W i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hio : i ≠ o := (Finset.mem_erase.mp hi).1
          have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [W', hiu, hio]
        have hWo : W' o = W o - (K - W u) := by simp [W', huo.symm]
        rw [hsplit3, hWo, hrest]
        have hcard_eq : active.card = active'.card + 1 := by omega
        rw [hcard_eq, Nat.add_mul, one_mul] at hsum
        omega
      rcases ih active' W' hcard' hfixed' hsum' with ⟨T', hT'fixed⟩
      have hu_not : u ∉ active' := Finset.notMem_erase u active
      have hT'u : T'.keep u = K := hT'fixed u hu_not
      let keepNew : Fin d → ℕ := fun i ↦ if i = u then W u else T'.keep i
      let altNew : Fin d → Fin d := fun i ↦ if i = u then o else T'.alt i
      -- Rewrite filtered sums as full sums over Finset.univ with indicator
      have hsum_ind : ∀ (x : Fin d),
          (∑ i ∈ Finset.univ.filter (fun i ↦ altNew i = x), (K - keepNew i)) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ T'.alt i = x), (K - T'.keep i)) +
            (if o = x then K - W u else 0) := by
        intro x
        simp only [Finset.sum_filter]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have hrest :
            ∑ i ∈ Finset.univ.erase u, (if altNew i = x then K - keepNew i else 0) =
            ∑ i ∈ Finset.univ.erase u, (if T'.alt i = x then K - T'.keep i else 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
          simp [altNew, keepNew, hiu]
        have hu_old : (if T'.alt u = x then K - T'.keep u else 0) = 0 := by
          simp [hT'u]
        have hu_new : (if altNew u = x then K - keepNew u else 0) =
            (if o = x then K - W u else 0) := by
          simp [altNew, keepNew]
        rw [hrest, hu_old, hu_new]
        omega
      refine ⟨{
        keep := keepNew
        alt := altNew
        keep_le := fun i ↦ by
          by_cases hiu : i = u
          · simp [keepNew, hiu]; omega
          · simp [keepNew, hiu, T'.keep_le i]
        exact := fun x ↦ by
          rw [hsum_ind x]
          have hT'x := T'.exact x
          by_cases hxu : x = u
          · subst x
            have hWu' : W' u = K := by simp [W']
            have hzero :
                ∑ i ∈ Finset.univ.filter (fun i ↦ T'.alt i = u), (K - T'.keep i) = 0 := by
              rw [hT'u, hWu'] at hT'x; omega
            simp [keepNew, hzero, huo.symm]
          · by_cases hxo : x = o
            · subst x
              have hWo' : W' o = W o - (K - W u) := by simp [W', huo.symm]
              simp only [keepNew, huo.symm, ↓reduceIte]
              rw [hWo'] at hT'x
              omega
            · have hWx' : W' x = W x := by simp [W', hxu, hxo]
              have hox : o ≠ x := Ne.symm hxo
              simp only [keepNew, hxu, hox, ↓reduceIte, add_zero]
              rw [hWx'] at hT'x
              exact hT'x
      }, fun i hi ↦ ?_⟩
      have hiu : i ≠ u := fun h ↦ hi (h ▸ hu)
      have hi' : i ∉ active' := fun h ↦ hi (Finset.mem_of_mem_erase h)
      simp [keepNew, hiu, hT'fixed i hi']

/-- Exact Vose alias decomposition exists for any weights summing to `d * K`. -/
theorem exists_voseAlias {d : ℕ} (K : ℕ) (W : Fin d → ℕ)
    (hsum : ∑ i : Fin d, W i = d * K) :
    Nonempty (AliasTable K W) :=
  let ⟨T, _⟩ := voseAlias_aux K d Finset.univ W (by simp) (by simp) (by simpa using hsum)
  ⟨T⟩

end QuantumComputation.THC
