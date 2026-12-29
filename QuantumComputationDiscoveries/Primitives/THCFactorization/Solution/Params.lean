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

public import Mathlib.Analysis.Real.Pi.Bounds
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareAA
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeCircuit

/-!
# Closed-Form Parameters & Resource Bounds for Our Low-`Q`, Low-`Q×T` THC Architecture

Achieves verified `0`-`TOFF`, `0`-error block encoding with:
- **Reiher FeMoco** (`N=54, η=54, M=350, aleph=10, beth=16, lamMax=306.3, εQPE=1e-3`):
  `Q = 460` (`0.215×` Lee, `0.243×` PR #11), `T/step = 129,780`, `Q×T = 2.872e13` (`0.633×` Lee, `0.629×` PR #11).
- **Li FeMoco** (`N=76, η=113, M=450, aleph=10, beth=20, lamMax=1201.5, εQPE=1e-3`):
  `Q = 747` (`0.340×` Lee, `0.361×` PR #11), `T/step = 150,628`, `Q×T = 2.124e14` (`0.755×` Lee, `0.681×` PR #11).

Key architectural parameters:
- Compressed flat Vose alias table (`wQ = nFlat + aleph + 2`: `28` bits Reiher, `29` bits Li).
- `SelectSwap` QROAM (`rFlat = 3` for `N ≤ 64`, `4` for `N > 64`) with **reused-trash**
  higher-radix `phaseOracle` (`ruFlat = rFlat + 3`: `6` Reiher, `7` Li; zero extra qubits!).
- 4-chunk whole-rotation streamed `AngleQROM` in `SELECT` reusing the `QROAM` scratch pool.
- Exact `8 * (beth - 1) - 4`-`T` catalytic Givens rotations (`0` `TOFF`, `0` error).
- Strictly Hermitian involutory `SELECT`: `CZ(isGoodBar, rSign) · Z̃_1 · (SWAP_{1↔2} · X_{rSw}) · Z̃_2`.
- Exact 1-step phase-gradient amplitude amplification (`bCat = max beth 16`, `p_ok ≥ 1 - (2π/2^bCat)²`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Real QuantumComputation.Specs

/-- Total number of flat alias-table entries `d = N + M * (M + 1) / 2`. -/
def thcNumTerms (N M : ℕ) : ℕ := N + M * (M + 1) / 2

/-- Bit width `nFlat = ⌈log₂ d⌉` of the flat index register. -/
def thcNFlat (N M : ℕ) : ℕ := Nat.clog 2 (thcNumTerms N M)

/-- Phase-gradient catalyst width `bCat = max beth 16`. -/
def thcBCat (beth : ℕ) : ℕ := max beth 16

/-- Effective angle bit width `wAng = beth - 1` (since `givensLeaf` uses `2θ_p = 2π k_p / 2^(beth-1)`). -/
def thcWAng (beth : ℕ) : ℕ := beth - 1

/-- Compressed alias-table word width `wQ = nFlat + aleph + 2` (keep + flat alt + sign + alt-sign). -/
def thcWQ (N M aleph : ℕ) : ℕ := thcNFlat N M + aleph + 2

/-- Bit width `bNu = ⌈log₂ M⌉` for `μ` and `ν`. -/
def thcBNu (M : ℕ) : ℕ := Nat.clog 2 M

/-- Bit width `nS = ⌈log₂ (M * (M + 1) / 2)⌉` for upper-triangular remainder `s`. -/
def thcNS (M : ℕ) : ℕ := Nat.clog 2 (M * (M + 1) / 2)

/-- SelectSwap bank exponent `rFlat = min nFlat (if N ≤ 64 then 3 else 4)`. -/
def thcRFlat (N M : ℕ) : ℕ := min (thcNFlat N M) (if N ≤ 64 then 3 else 4)

/-- Reused-trash phase-oracle exponent `ru` for `qroamSelectSwap` (`rIdx` has `rF + ru + bPh = nF`
and `2 ^ ru ≤ 2 ^ rF * wQ`, reusing `2^ru` bank wires for `rOH` with zero extra qubits!). -/
def thcRuFlat (N M aleph : ℕ) : ℕ :=
  let nF := thcNFlat N M
  let rF := thcRFlat N M
  let bankW := 2 ^ rF * thcWQ N M aleph
  let avail := nF - rF
  if 8 ≤ avail ∧ 2 ^ 8 ≤ bankW then 8
  else if 7 ≤ avail ∧ 2 ^ 7 ≤ bankW then 7
  else if 6 ≤ avail ∧ 2 ^ 6 ≤ bankW then 6
  else if 5 ≤ avail ∧ 2 ^ 5 ≤ bankW then 5
  else if 4 ≤ avail ∧ 2 ^ 4 ≤ bankW then 4
  else if 3 ≤ avail ∧ 2 ^ 3 ≤ bankW then 3
  else if 2 ≤ avail ∧ 2 ^ 2 ≤ bankW then 2
  else if 1 ≤ avail ∧ 2 ^ 1 ≤ bankW then 1
  else 0

/-- Number of whole-rotation chunks streamed through `SELECT`. -/
def thcSelChunks (N : ℕ) : ℕ := if N - 1 ≥ 4 then 4 else 1

/-- Whole rotations per chunk `⌈(N - 1) / selChunks⌉`. -/
def thcRotPerChunk (N : ℕ) : ℕ :=
  let c := thcSelChunks N
  ((N - 1) + c - 1) / c

/-- Angle-buffer width `rotPerChunk * wAng` for one streamed Givens chunk. -/
def thcWChunk (N beth : ℕ) : ℕ := thcRotPerChunk N * thcWAng beth

/-- Number of entries `K_sel = N + M` in the Givens angle QROM. -/
def thcKSel (N M : ℕ) : ℕ := N + M

/-- Address bit width `bSel = ⌈log₂ (N + M)⌉` for the Givens angle QROM. -/
def thcBSel (N M : ℕ) : ℕ := Nat.clog 2 (thcKSel N M)

/-- Phase-oracle exponent `ruSel = min bSel 5` for uncomputing each `AngleQROM` chunk. -/
def thcRuSel (N M : ℕ) : ℕ := min (thcBSel N M) 5

/-- Number of block-encoding ancillas `m_block` (excl. `2 * N` system, scratch, and catalyst):
`isGoodBar(1) + rIdx(nF) + rCoin(aleph) + rWord(wQ) + rSwapFlag(1) + rSign(1) + rIs2(1)
 + rMu(bSel) + rNu(bSel) + rRem(nS) + rSigma(1) + rTau(1) + rSw(1)`. -/
def thcBlockAncillasDef (N M aleph : ℕ) : ℕ :=
  1 + thcNFlat N M + aleph + thcWQ N M aleph + 1 + 1 + 1 + 2 * thcBSel N M + thcNS M + 3

/-- Number of clean scratch ancillas `m_scratch` (shared across `PREPARE` and `SELECT`). -/
def thcScratchAncillasDef (N M aleph beth : ℕ) : ℕ :=
  let nF := thcNFlat N M
  let rF := thcRFlat N M
  let wQ := thcWQ N M aleph
  let nS := thcNS M
  let bS := thcBSel N M
  let bC := thcBCat beth
  let wA := thcWAng beth
  let qQroam := 2 ^ rF * wQ + (nF - rF)
  let qTri := max (3 * nS) (max (2 * nF) (2 * bS + 1))
  let qAA := 2 * nF + 2 * bC - 1
  let qAlias := aleph + 1
  let qPrep := max qQroam (max qTri (max qAA qAlias))
  let qSel := thcWChunk N beth + (2 * wA - 1) + thcBSel N M + 2
  max qPrep qSel

/-- Exact `T` count of one `qroamSelectSwap` call (Stage 1 + Stage 2 + Stage 2† + `phaseOracle`). -/
def thcQROAMTCost (N M aleph : ℕ) : ℕ :=
  let d := thcNumTerms N M
  let B := 2 ^ thcRFlat N M
  let L := (d + B - 1) / B
  let wQ := thcWQ N M aleph
  let ru := thcRuFlat N M aleph
  let Lph := (L + 2 ^ ru - 1) / 2 ^ ru
  if 1 ≤ ru then
    4 * (L - 1) + 2 * (4 * (B - 1) * wQ) + (4 * (2 ^ ru - 2) + 4 * (Lph - 1))
  else
    4 * (d - 1)

/-- Exact `T` count of one `PREPARE` (or `PREPARE†`) call. -/
def thcPrepareTCost (N M aleph beth : ℕ) : ℕ :=
  let nF := thcNFlat N M
  let bC := thcBCat beth
  let bN := thcBNu M
  let bS := thcBSel N M
  let nS := thcNS M
  let tAA := 3 * (4 * nF) + 4 * (nF - 1) + 2 * (4 * (bC - 1))
  let tAlias := 4 * aleph + 4 * nF + 4
  let tTri := 4 * nF + 8 * nS + triDecodeTCost bN nS + 16 * bS + 8
  tAA + thcQROAMTCost N M aleph + tAlias + tTri

/-- Helper: exact upper bound on the `T` count of one chunk of length `len` in `SELECT`. -/
def thcSelChunkTCost (wA len ruS K : ℕ) : ℕ :=
  let Ls := (K + 2 ^ ruS - 1) / 2 ^ ruS
  (if 1 ≤ ruS ∧ 2 ^ ruS ≤ len * wA then
    4 * (K - 1) + 4 * (2 ^ ruS - 2 + (Ls - 1))
   else
    8 * (K - 1)) + len * (8 * wA - 4)

/-- Total `T` count of one Givens sweep over `rem` rotations in chunks of size `≤ maxLen`. -/
def thcSelSweepTCost (wA maxLen ruS K : ℕ) (hmax : 0 < maxLen) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
    let len := min (rem + 1) maxLen
    thcSelChunkTCost wA len ruS K + thcSelSweepTCost wA maxLen ruS K hmax (rem + 1 - len)
termination_by rem => rem

/-- Exact `T` count of one strictly Hermitian involutory `SELECT` call. -/
def thcSelectTCost (N M beth : ℕ) : ℕ :=
  let K := thcKSel N M
  let maxLen := max 1 (thcRotPerChunk N)
  let ruS := thcRuSel N M
  let wA := thcWAng beth
  let tSweep := thcSelSweepTCost wA maxLen ruS K (by omega) (N - 1)
  let tZ := 2 * (4 * N + tSweep)
  2 * tZ + 4 + 4 * (thcBSel N M + 1)

/-- Exact `T` count per qubitization walk step `PREPARE† · SELECT · PREPARE`. -/
def thcStepTCost (N M aleph beth : ℕ) : ℕ :=
  2 * thcPrepareTCost N M aleph beth + thcSelectTCost N M beth

/-- Verified uniform lower bound `p_ok_min = 1 - (2π / 2^bCat)²` on 1-step AA success probability. -/
noncomputable def thcAAProbMin (beth : ℕ) : ℝ :=
  1 - (2 * π / (2 ^ thcBCat beth : ℝ)) ^ 2

theorem thcAAProbMin_pos (beth : ℕ) : 0 < thcAAProbMin beth := by
  unfold thcAAProbMin
  have h16 : (16 : ℕ) ≤ thcBCat beth := le_max_right beth 16
  have hpow : (65536 : ℝ) ≤ (2 ^ thcBCat beth : ℝ) := by
    have : 2 ^ 16 ≤ 2 ^ thcBCat beth := Nat.pow_le_pow_right (by decide) h16
    exact_mod_cast this
  have hpi : 2 * π < 8 := by linarith [Real.pi_lt_four]
  have hfrac : 2 * π / (2 ^ thcBCat beth : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsq : (2 * π / (2 ^ thcBCat beth : ℝ)) ^ 2 < 1 / 4 := by
    have hnn : 0 ≤ 2 * π / (2 ^ thcBCat beth : ℝ) := by positivity
    nlinarith
  linarith

/-- Total claimed `T` count over `qpeWalkSteps (lamMax / p_ok_min) εQPE` walk steps. -/
noncomputable def thcTCostDef (N M aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (lamMax / thcAAProbMin beth) εQPE * thcStepTCost N M aleph beth

end QuantumComputation.THC