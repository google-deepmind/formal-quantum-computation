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
# Bit-Disjoint Shift-Only Restoring Triangular Decoder (`s ↦ (μ, ν)`)

Decodes a flat upper-triangular index `s ∈ [0, M(M+1)/2)` into `(μ, ν)` satisfying
`0 ≤ μ ≤ ν < M` and `s = ν * (ν + 1) / 2 + μ`.

## Key Innovation (Zero Multiplications, Zero Additions to Form Trial Step `Δ_j`)
At bit step `j` (iterating MSB-down from `bitsNu - 1` down to `0`), the trial step
for setting bit `j` of `ν` is:
`Δ_j(ν) = (ν <<< j) + ((1 <<< (2 * j)) + (1 <<< j)) / 2`.

Because at step `j` all set bits of `ν` are strictly above `j`, `(ν <<< j)` occupies
only bit positions `≥ 2 * j + 1`, while `C_j = ((1 <<< (2 * j)) + (1 <<< j)) / 2`
occupies only bits `2 * j - 1` and `j - 1` (or bit `0` for `j = 0`).
Hence `(ν <<< j)` and `C_j` are **100% bit-disjoint** (`(ν <<< j) &&& C_j = 0`):
forming `Δ_j(ν)` requires **zero quantum gates and zero ancillas** (pure wire routing
of `ν` plus two constant `1` bits)!
-/

@[expose] public section

namespace QuantumComputation.THC

/-- Triangular number `T(ν) = ν * (ν + 1) / 2`. -/
def tri (ν : ℕ) : ℕ := ν * (ν + 1) / 2

theorem two_mul_tri (ν : ℕ) : 2 * tri ν = ν * (ν + 1) := by
  unfold tri
  have h : 2 ∣ ν * (ν + 1) := Nat.even_mul_succ_self ν |>.two_dvd
  exact Nat.mul_div_cancel' h

theorem tri_succ (ν : ℕ) : tri (ν + 1) = tri ν + (ν + 1) := by
  have h1 := two_mul_tri (ν + 1)
  have h2 := two_mul_tri ν
  have hexp : (ν + 1) * (ν + 1 + 1) = ν * (ν + 1) + 2 * (ν + 1) := by ring
  omega

theorem tri_mono : Monotone tri := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [tri_succ]; omega

theorem tri_strictMono : StrictMono tri := by
  intro a b hab
  have hle : a + 1 ≤ b := hab
  have := tri_mono hle
  rw [tri_succ] at this
  omega

/-- Constant part `C_j = (2^(2j) + 2^j) / 2` of the restoring step at bit `j`. -/
def triConst (j : ℕ) : ℕ := (2 ^ (2 * j) + 2 ^ j) / 2

theorem two_mul_triConst (j : ℕ) : 2 * triConst j = 2 ^ (2 * j) + 2 ^ j := by
  unfold triConst
  cases j with
  | zero => decide
  | succ k =>
    have h1 : 2 ∣ 2 ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    have h2 : 2 ∣ 2 ^ (k + 1) := by
      rw [pow_succ]; exact dvd_mul_left 2 _
    exact Nat.mul_div_cancel' (dvd_add h1 h2)

/-- Exact increment `tri (ν + 2^j) - tri ν = ν * 2^j + triConst j`. -/
theorem tri_add_pow_two (ν j : ℕ) :
    tri (ν + 2 ^ j) = tri ν + (ν * 2 ^ j + triConst j) := by
  have h1 := two_mul_tri (ν + 2 ^ j)
  have h2 := two_mul_tri ν
  have h3 := two_mul_triConst j
  have hsq : 2 ^ j * 2 ^ j = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
  have hexp : (ν + 2 ^ j) * (ν + 2 ^ j + 1) =
      ν * (ν + 1) + 2 * (ν * 2 ^ j) + (2 ^ (2 * j) + 2 ^ j) := by
    rw [← hsq]; ring
  omega

/-- Exact bit-disjointness: if `ν` is a multiple of `2^(j+1)`, then `triConst j < 2^(2*j+1)`
and `2^(2*j+1) ∣ ν * 2^j`, so `(ν * 2^j) + triConst j = (ν * 2^j) ||| triConst j`! -/
theorem triConst_lt_pow (j : ℕ) : triConst j < 2 ^ (2 * j + 1) := by
  have h := two_mul_triConst j
  have hle : 2 ^ j ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (2 * j) := Nat.pos_of_ne_zero (by positivity)
  have hpow : 2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) := by rw [pow_succ, mul_comm]
  omega

theorem dvd_shift_of_dvd_succ (ν j : ℕ) (hν : 2 ^ (j + 1) ∣ ν) :
    2 ^ (2 * j + 1) ∣ ν * 2 ^ j := by
  rcases hν with ⟨q, rfl⟩
  refine ⟨q, ?_⟩
  calc
    2 ^ (j + 1) * q * 2 ^ j = (2 ^ (j + 1) * 2 ^ j) * q := by ring
    _ = 2 ^ (2 * j + 1) * q := by rw [← pow_add]; congr 2; omega

theorem shift_add_triConst_eq_or (ν j : ℕ) (hν : 2 ^ (j + 1) ∣ ν) :
    ν * 2 ^ j + triConst j = (ν * 2 ^ j) ||| triConst j := by
  rcases dvd_shift_of_dvd_succ ν j hν with ⟨q, hq⟩
  rw [hq]
  have hlt := triConst_lt_pow j
  -- Write as (q <<< (2*j+1)) + triConst j = (q <<< (2*j+1)) ||| triConst j
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : 2 ^ (2 * j + 1) * q = q <<< (2 * j + 1) := by
    rw [Nat.shiftLeft_eq, mul_comm]
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.testBit_or]

/-- Single restoring step at bit `j`: subtract `Δ_j(ν)` if `rem ≥ Δ_j(ν)`, setting bit `j`. -/
def triStep (j : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let (rem, ν) := st
  let Δ := ν * 2 ^ j + triConst j
  if Δ ≤ rem then (rem - Δ, ν + 2 ^ j) else (rem, ν)

/-- Full MSB-down restoring triangular decoder over `b` bits (`b-1, ..., 0`). -/
def triDecodeAux : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | b + 1, st => triDecodeAux b (triStep b st)

/-- Decode `s` into `(μ, ν)` using `b` bits for `ν`. -/
def triDecode (b s : ℕ) : ℕ × ℕ := triDecodeAux b (s, 0)

/-- Loop invariant for `triDecodeAux`: at remaining bit count `b`,
1. `s = tri ν + rem`
2. `2 ^ b ∣ ν`
3. `tri ν + rem < tri (ν + 2 ^ b)` (equivalently `s < tri (ν + 2 ^ b)`). -/
theorem triDecodeAux_invariant (s : ℕ) :
    ∀ b rem ν,
      s = tri ν + rem →
      2 ^ b ∣ ν →
      s < tri (ν + 2 ^ b) →
      let (μ, ν') := triDecodeAux b (rem, ν)
      s = tri ν' + μ ∧ μ ≤ ν' := by
  intro b
  induction b with
  | zero =>
    intro rem ν hs _ hlt
    simp only [triDecodeAux, pow_zero] at *
    rw [tri_succ] at hlt
    exact ⟨hs, by omega⟩
  | succ b ih =>
    intro rem ν hs hdvd hlt
    simp only [triDecodeAux, triStep]
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    have hstep := tri_add_pow_two ν b
    split_ifs with hle
    · -- Branch: rem ≥ Δ, so set bit b of ν
      apply ih (rem - (ν * 2 ^ b + triConst b)) (ν + 2 ^ b)
      · omega
      · have hd1 : 2 ^ b ∣ ν := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ b)) hdvd
        exact dvd_add hd1 (dvd_refl _)
      · have : ν + 2 ^ b + 2 ^ b = ν + 2 ^ (b + 1) := by omega
        rw [this]; exact hlt
    · -- Branch: rem < Δ, so bit b of ν stays 0
      apply ih rem ν hs
      · exact dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ b)) hdvd
      · omega

/-- Main correctness theorem: for every `s < tri (2 ^ b)`, `triDecode b s = (μ, ν)` satisfies
`s = tri ν + μ` and `μ ≤ ν < 2 ^ b`. -/
theorem triDecode_spec (b s : ℕ) (hs : s < tri (2 ^ b)) :
    let (μ, ν) := triDecode b s
    s = tri ν + μ ∧ μ ≤ ν ∧ ν < 2 ^ b := by
  unfold triDecode
  have h := triDecodeAux_invariant s b s 0 (by simp [tri]) (dvd_zero _) (by simpa using hs)
  rcases h with ⟨hsum, hle⟩
  refine ⟨hsum, hle, ?_⟩
  by_contra hge
  push Not at hge
  have hmono : tri (2 ^ b) ≤ tri (triDecodeAux b (s, 0)).2 := tri_mono hge
  omega

/-- Exact left-inverse theorem: decoding `tri ν + μ` with `μ ≤ ν < 2 ^ b` recovers `(μ, ν)`! -/
theorem triDecode_tri_add (b μ ν : ℕ) (hμ : μ ≤ ν) (hν : ν < 2 ^ b) :
    triDecode b (tri ν + μ) = (μ, ν) := by
  have hs : tri ν + μ < tri (2 ^ b) := by
    have h1 : tri ν + μ < tri (ν + 1) := by rw [tri_succ]; omega
    exact lt_of_lt_of_le h1 (tri_mono hν)
  have hspec := triDecode_spec b (tri ν + μ) hs
  dsimp only at hspec
  rcases hspec with ⟨hsum, hle', _⟩
  set res := triDecode b (tri ν + μ) with hres
  have hν_eq : res.2 = ν := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : tri (res.2 + 1) ≤ tri ν := tri_mono hlt
      rw [tri_succ] at this
      omega
    · have : tri (ν + 1) ≤ tri res.2 := tri_mono hgt
      rw [tri_succ] at this
      omega
  have hμ_eq : res.1 = μ := by rw [hν_eq] at hsum; omega
  exact Prod.ext hμ_eq hν_eq

end QuantumComputation.THC
