/-
Copyright 2026 Contributors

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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TKet

@[expose] public section

/-!
# Sign-Gauged P450 Angle Table (`QuarterPhase96TGaugedTable`)

Defines the telescoping sign-gauged `14`-bit angle index `v2GaugedAngle` on the `319` P450
orbitals (`58` one-body + `261` leaf orbitals), verifies in the Lean kernel that `bitMid = 0`
on all `54` regular planes (`p ∈ {1..55} \ {50}`), and proves exact hyperspherical orbital
vector equality across all `319 × 58` entries.
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TGaugedTable

open Operator QProg Matrix
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.LowBitPi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.PhaseB154Pi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96T
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCascade

/-! ## 1. `319`-Orbital Angle Lookup and Telescoping Sign Gauge -/

/-- Raw `13`-bit angle index `k ∈ [0, 8192)` from `P450DFTHCData`
(`0..57` one-body, `58..318` leaf). -/
def rawOrbitalAngle (o : Fin 319) (q : Fin 57) : ℕ :=
  if h : o.val < 58 then
    (oneBodyAngleTable.getChunk₂ ⟨o.val, h⟩ q).toNat
  else
    (leafAngleTable.getChunk₂ ⟨o.val - 58, by omega⟩ q).toNat

/-- Sign choice `v2Neg o p` (`true` denotes `σ_p = -1`):
`σ_0 = +1`, `σ_1 = +1` (apex `p = 0` unchanged), `σ_51 = +1` (fallback `p = 50`),
`σ_57 = +1` (boundary `p = 56` unchanged). -/
def v2Neg (o : Fin 319) (p : ℕ) : Bool :=
  if h : 2 ≤ p ∧ p ≤ 56 ∧ p ≠ 51 then
    let k := rawOrbitalAngle o ⟨p - 1, by omega⟩
    decide (2048 ≤ k % 4096)
  else
    false

theorem v2Neg_zero (o : Fin 319) : v2Neg o 0 = false := by simp [v2Neg]
theorem v2Neg_one (o : Fin 319) : v2Neg o 1 = false := by simp [v2Neg]
theorem v2Neg_51 (o : Fin 319) : v2Neg o 51 = false := by simp [v2Neg]
theorem v2Neg_57 (o : Fin 319) : v2Neg o 57 = false := by simp [v2Neg]

/-- Computable sign-gauged `14`-bit angle index `K' ∈ [0, 16384)` for orbital `o` and plane `q`. -/
def v2GaugedAngle (o : Fin 319) (q : Fin 57) : ℕ :=
  let k := rawOrbitalAngle o q
  let kSigned := if v2Neg o (q.val + 1) then (16384 - k) % 16384 else k
  if v2Neg o q.val then (kSigned + 8192) % 16384 else kSigned

/-- All `319 × 57 = 18,183` raw angle indices lie in `[0, 8192)`. -/
theorem rawOrbitalAngle_lt_8192 :
    ∀ (o : Fin 319) (q : Fin 57), rawOrbitalAngle o q < 8192 := by
  intro o q
  dsimp only [rawOrbitalAngle]
  split_ifs <;> exact BitVec.isLt _

/-- All `319 × 57 = 18,183` sign-gauged angle indices lie in `[0, 16384)`. -/
theorem v2GaugedAngle_lt_16384 (o : Fin 319) (q : Fin 57) : v2GaugedAngle o q < 16384 := by
  have hk := rawOrbitalAngle_lt_8192 o q
  dsimp only [v2GaugedAngle]
  split_ifs <;> omega

/-- On all `54` quarter-phase planes (`1 ≤ q ≤ 55, q ≠ 50`) and all `319` orbitals
(`17,226` entries), `bitMid = 0`. -/
def checkAllQuarterBitMidZero : Bool :=
  (List.finRange 319).all fun o ↦
    (List.finRange 57).all fun q ↦
      if 1 ≤ q.val && isQuarterPlane q.val then
        (v2GaugedAngle o q / 2048) % 2 == 0
      else
        true

theorem checkAllQuarterBitMidZero_eq_true : checkAllQuarterBitMidZero = true := by
  decide +kernel

theorem v2GaugedAngle_bitMid_zero (o : Fin 319) (q : Fin 57)
    (h1 : 1 ≤ q.val) (hq : isQuarterPlane q.val = true) :
    (v2GaugedAngle o q / 2048) % 2 = 0 := by
  have hall := List.all_eq_true.mp checkAllQuarterBitMidZero_eq_true o (List.mem_finRange o)
  have hq' := List.all_eq_true.mp hall q (List.mem_finRange q)
  have hcond : (decide (1 ≤ q.val) && isQuarterPlane q.val) = true := by
    simp [h1, hq]
  simp only [hcond, ↓reduceIte, beq_iff_eq] at hq'
  exact hq'

/-! ## 2. Exact Real Equality: `v2GaugedAngle` Preserves Every Orbital Vector -/

noncomputable def v2SignReal (o : Fin 319) (p : ℕ) : ℝ :=
  if v2Neg o p then -1 else 1

theorem v2SignReal_pm1 (o : Fin 319) (p : ℕ) : v2SignReal o p = 1 ∨ v2SignReal o p = -1 := by
  dsimp only [v2SignReal]; cases v2Neg o p <;> simp

noncomputable def rawThetaReal (o : Fin 319) (p : ℕ) : ℝ :=
  if h : p < 57 then Real.pi * (rawOrbitalAngle o ⟨p, h⟩ : ℝ) / 8192 else 0

noncomputable def gaugedThetaReal (o : Fin 319) (p : ℕ) : ℝ :=
  if h : p < 57 then Real.pi * (v2GaugedAngle o ⟨p, h⟩ : ℝ) / 8192 else 0

private theorem cos_mod16384_eq (m : ℕ) :
    Real.cos (Real.pi * ((m % 16384 : ℕ) : ℝ) / 8192) =
      Real.cos (Real.pi * (m : ℝ) / 8192) := by
  let q : ℕ := m / 16384
  have hdiv : (m : ℝ) = ((m % 16384 : ℕ) : ℝ) + (q : ℝ) * 16384 := by
    have hnat : m = m % 16384 + q * 16384 := by
      simpa [q, mul_comm] using (Nat.mod_add_div m 16384).symm
    exact_mod_cast hnat
  have harg : Real.pi * (m : ℝ) / 8192 =
      Real.pi * ((m % 16384 : ℕ) : ℝ) / 8192 + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; simp only [Int.cast_natCast]; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem sin_mod16384_eq (m : ℕ) :
    Real.sin (Real.pi * ((m % 16384 : ℕ) : ℝ) / 8192) =
      Real.sin (Real.pi * (m : ℝ) / 8192) := by
  let q : ℕ := m / 16384
  have hdiv : (m : ℝ) = ((m % 16384 : ℕ) : ℝ) + (q : ℝ) * 16384 := by
    have hnat : m = m % 16384 + q * 16384 := by
      simpa [q, mul_comm] using (Nat.mod_add_div m 16384).symm
    exact_mod_cast hnat
  have harg : Real.pi * (m : ℝ) / 8192 =
      Real.pi * ((m % 16384 : ℕ) : ℝ) / 8192 + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; simp only [Int.cast_natCast]; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private theorem cos_gaugedThetaReal_eq (o : Fin 319) (p : ℕ) (hp : p < 57) :
    Real.cos (gaugedThetaReal o p) =
      Real.cos (gaugedAngle (v2SignReal o) (rawThetaReal o) p) := by
  have hk := rawOrbitalAngle_lt_8192 o ⟨p, hp⟩
  have hle : rawOrbitalAngle o ⟨p, hp⟩ ≤ 16384 := by omega
  dsimp only [gaugedThetaReal, gaugedAngle, v2SignReal, rawThetaReal, v2GaugedAngle]
  simp only [hp, ↓reduceDIte]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases Bool.eq_false_or_eq_true (v2Neg o p) with hcur | hcur <;>
    rcases Bool.eq_false_or_eq_true (v2Neg o (p + 1)) with hnxt | hnxt <;>
    simp only [hcur, hnxt, Bool.false_eq_true, ↓reduceIte, hne, one_mul, neg_one_mul, add_zero]
  · rw [cos_mod16384_eq]
    have harg1 : Real.pi * (((16384 - rawOrbitalAngle o ⟨p, hp⟩) % 16384 + 8192 : ℕ) : ℝ) / 8192 =
        Real.pi * (((16384 - rawOrbitalAngle o ⟨p, hp⟩) % 16384 : ℕ) : ℝ) / 8192 + Real.pi := by
      push_cast; ring
    rw [harg1, Real.cos_add_pi, Real.cos_add_pi, cos_mod16384_eq]
    have hsub : ((16384 - rawOrbitalAngle o ⟨p, hp⟩ : ℕ) : ℝ) =
        16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) := by
      rw [Nat.cast_sub hle]; norm_num
    rw [hsub]
    have harg2 : Real.pi * (16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ)) / 8192 =
        -(Real.pi * (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) / 8192) + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg2, Real.cos_add_int_mul_two_pi]
  · rw [cos_mod16384_eq]
    have harg : Real.pi * ((rawOrbitalAngle o ⟨p, hp⟩ + 8192 : ℕ) : ℝ) / 8192 =
        Real.pi * (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) / 8192 + Real.pi := by push_cast; ring
    rw [harg]
  · rw [cos_mod16384_eq]
    have hsub : ((16384 - rawOrbitalAngle o ⟨p, hp⟩ : ℕ) : ℝ) =
        16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) := by
      rw [Nat.cast_sub hle]; norm_num
    rw [hsub]
    have harg : Real.pi * (16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ)) / 8192 =
        -(Real.pi * (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) / 8192) + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]

private theorem sin_gaugedThetaReal_eq (o : Fin 319) (p : ℕ) (hp : p < 57) :
    Real.sin (gaugedThetaReal o p) =
      Real.sin (gaugedAngle (v2SignReal o) (rawThetaReal o) p) := by
  have hk := rawOrbitalAngle_lt_8192 o ⟨p, hp⟩
  have hle : rawOrbitalAngle o ⟨p, hp⟩ ≤ 16384 := by omega
  dsimp only [gaugedThetaReal, gaugedAngle, v2SignReal, rawThetaReal, v2GaugedAngle]
  simp only [hp, ↓reduceDIte]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases Bool.eq_false_or_eq_true (v2Neg o p) with hcur | hcur <;>
    rcases Bool.eq_false_or_eq_true (v2Neg o (p + 1)) with hnxt | hnxt <;>
    simp only [hcur, hnxt, Bool.false_eq_true, ↓reduceIte, hne, one_mul, neg_one_mul, add_zero]
  · rw [sin_mod16384_eq]
    have harg1 : Real.pi * (((16384 - rawOrbitalAngle o ⟨p, hp⟩) % 16384 + 8192 : ℕ) : ℝ) / 8192 =
        Real.pi * (((16384 - rawOrbitalAngle o ⟨p, hp⟩) % 16384 : ℕ) : ℝ) / 8192 + Real.pi := by
      push_cast; ring
    rw [harg1, Real.sin_add_pi, Real.sin_add_pi, sin_mod16384_eq]
    have hsub : ((16384 - rawOrbitalAngle o ⟨p, hp⟩ : ℕ) : ℝ) =
        16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) := by
      rw [Nat.cast_sub hle]; norm_num
    rw [hsub]
    have harg2 : Real.pi * (16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ)) / 8192 =
        -(Real.pi * (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) / 8192) + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg2, Real.sin_add_int_mul_two_pi]
  · rw [sin_mod16384_eq]
    have harg : Real.pi * ((rawOrbitalAngle o ⟨p, hp⟩ + 8192 : ℕ) : ℝ) / 8192 =
        Real.pi * (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) / 8192 + Real.pi := by push_cast; ring
    rw [harg]
  · rw [sin_mod16384_eq]
    have hsub : ((16384 - rawOrbitalAngle o ⟨p, hp⟩ : ℕ) : ℝ) =
        16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) := by
      rw [Nat.cast_sub hle]; norm_num
    rw [hsub]
    have harg : Real.pi * (16384 - (rawOrbitalAngle o ⟨p, hp⟩ : ℝ)) / 8192 =
        -(Real.pi * (rawOrbitalAngle o ⟨p, hp⟩ : ℝ) / 8192) + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]

/-- For all `319` P450 orbitals and all `58` modes, `v2GaugedAngle` produces the exact same
`58`-dimensional real orbital vector as `P450DFTHCData`, including mode `57`. -/
theorem v2Gauged_hyperspherical_eq (o : Fin 319) (m : Fin 58) :
    hypersphericalComp 57 (gaugedThetaReal o) m = hypersphericalComp 57 (rawThetaReal o) m := by
  have h1 : hypersphericalComp 57 (gaugedThetaReal o) m =
      hypersphericalComp 57 (gaugedAngle (v2SignReal o) (rawThetaReal o)) m := by
    dsimp only [hypersphericalComp]
    split_ifs with hm
    · congr 1
      · refine Finset.prod_congr rfl fun i hi ↦
          sin_gaugedThetaReal_eq o i (lt_trans (Finset.mem_range.mp hi) hm)
      · exact cos_gaugedThetaReal_eq o m.val hm
    · refine Finset.prod_congr rfl fun i hi ↦
        sin_gaugedThetaReal_eq o i (Finset.mem_range.mp hi)
  rw [h1]
  exact telescoping_hyperspherical_eq 57 (v2SignReal_pm1 o)
    (by simp [v2SignReal, v2Neg_zero]) (by simp [v2SignReal, v2Neg_57]) (rawThetaReal o) m

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TGaugedTable
