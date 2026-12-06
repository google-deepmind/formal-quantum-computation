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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.LowBitPi145Select

@[expose] public section

/-!
# Telescoping Sign Gauge and `96 T` Quarter-Phase Kick (`QuarterPhase96T`)

Provides:
1. Exact real trigonometric telescoping sign-gauge invariance (`telescoping_hyperspherical_eq`):
   with boundary conditions `σ 0 = 1` and `σ N = 1`, all `N + 1` components of the hyperspherical
   orbital vector are unchanged.
2. An exact `3 T`, `0 TOFF` quarter-phase high block (`quarterHigh3TCircuit`) on the clean carry
   wire `c0`, replacing the `9 T` high stage when the middle angle bit is zero.
3. Exact `8 * B + 8 + 4 * d` `T`-count (`0 TOFF`, `0` extra qubits, `96 T` at `B = 11, d = 0`)
   with `RealizesCleanRef` correctness over the unchanged `streamedPrefixDyn` carry engine.
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96T

open Operator QProg Matrix
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CompactStepFast176Select
open CompactStepFast176Select.UnsignedGivens
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.PhaseB154Pi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.StepEncK
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open scoped Matrix BigOperators Circuit.Notation

/-! ## 1. Exact Real Telescoping Sign Gauge -/

/-- Sign-gauged angle `θ'(p) = σ(p+1) * θ(p) + π * (1 - σ(p)) / 2`. -/
noncomputable def gaugedAngle (σ : ℕ → ℝ) (θ : ℕ → ℝ) (p : ℕ) : ℝ :=
  σ (p + 1) * θ p + if σ p = 1 then 0 else Real.pi

theorem telescoping_cos {σ : ℕ → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (θ : ℕ → ℝ) (p : ℕ) :
    Real.cos (gaugedAngle σ θ p) = σ p * Real.cos (θ p) := by
  dsimp only [gaugedAngle]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hσ p with hp | hp <;> rcases hσ (p + 1) with hp1 | hp1 <;>
    simp [hp, hp1, hne, Real.cos_add_pi, Real.cos_neg]

theorem telescoping_sin {σ : ℕ → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (θ : ℕ → ℝ) (p : ℕ) :
    Real.sin (gaugedAngle σ θ p) = σ p * σ (p + 1) * Real.sin (θ p) := by
  dsimp only [gaugedAngle]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hσ p with hp | hp <;> rcases hσ (p + 1) with hp1 | hp1 <;>
    simp [hp, hp1, hne, Real.sin_add_pi, Real.sin_neg]

theorem sign_sq_one {x : ℝ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> ring

theorem telescoping_sin_prod {σ : ℕ → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (h0 : σ 0 = 1) (θ : ℕ → ℝ) :
    ∀ k : ℕ, (∏ i ∈ Finset.range k, Real.sin (gaugedAngle σ θ i)) =
      σ k * (∏ i ∈ Finset.range k, Real.sin (θ i))
  | 0 => by simp [h0]
  | k + 1 => by
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        telescoping_sin_prod hσ h0 θ k, telescoping_sin hσ θ k]
      have hsq : σ k * σ k = 1 := sign_sq_one (hσ k)
      calc
        σ k * (∏ x ∈ Finset.range k, Real.sin (θ x)) * (σ k * σ (k + 1) * Real.sin (θ k))
            = (σ k * σ k) * (σ (k + 1) *
                ((∏ x ∈ Finset.range k, Real.sin (θ x)) * Real.sin (θ k))) := by ring
        _ = σ (k + 1) * ((∏ x ∈ Finset.range k, Real.sin (θ x)) * Real.sin (θ k)) := by
              rw [hsq, one_mul]

/-- Hyperspherical orbital component `v_p(θ)` for `p < N` and terminal component `v_N(θ)`. -/
noncomputable def hypersphericalComp (N : ℕ) (θ : ℕ → ℝ) (p : Fin (N + 1)) : ℝ :=
  if p.val < N then
    (∏ i ∈ Finset.range p.val, Real.sin (θ i)) * Real.cos (θ p.val)
  else
    ∏ i ∈ Finset.range N, Real.sin (θ i)

/-- With `σ 0 = 1` and `σ N = 1`, all `N + 1` components of the hyperspherical orbital vector
(including the final component `N`) are invariant under the telescoping sign gauge. -/
theorem telescoping_hyperspherical_eq (N : ℕ) {σ : ℕ → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (h0 : σ 0 = 1) (hN : σ N = 1) (θ : ℕ → ℝ) (p : Fin (N + 1)) :
    hypersphericalComp N (gaugedAngle σ θ) p = hypersphericalComp N θ p := by
  dsimp only [hypersphericalComp]
  split_ifs with hp
  · rw [telescoping_sin_prod hσ h0 θ p.val, telescoping_cos hσ θ p.val]
    have hsq : σ p.val * σ p.val = 1 := sign_sq_one (hσ p.val)
    calc
      σ p.val * (∏ i ∈ Finset.range p.val, Real.sin (θ i)) * (σ p.val * Real.cos (θ p.val))
          = (σ p.val * σ p.val) *
              ((∏ i ∈ Finset.range p.val, Real.sin (θ i)) * Real.cos (θ p.val)) := by ring
      _ = (∏ i ∈ Finset.range p.val, Real.sin (θ i)) * Real.cos (θ p.val) := by rw [hsq, one_mul]
  · rw [telescoping_sin_prod hσ h0 θ N, hN, one_mul]

/-! ## 2. Exact Mod-8 Quarter-Phase Identity (`3 T`) and `omega8` Algebra -/

def bval (x : Bool) : ℕ := if x then 1 else 0
def bx (x y : Bool) : Bool := Bool.xor x y
def bitSel (a b u v : Bool) : Bool := (u && a) || (v && b)

/-- Target quarter-phase and half-turn modulo 8 (including `-w = 7*w` carry compensation). -/
def quarterPhaseSpec (a b h0 h1 u v w : Bool) : ℕ :=
  let t := bitSel a b u v
  let h := bitSel h0 h1 u v
  (2 * bval t + 4 * bval w * bval t + 7 * bval w + 4 * bval h) % 8

/-- Exact `3 T` synthesis with three `T` parities `l1, l2, l3` and a pure Clifford tail. -/
def quarterPhase3T (a b h0 h1 u v w : Bool) : ℕ :=
  let z := a || b
  let l1 := bx (bx u w) b
  let l2 := bx (bx v w) a
  let l3 := bx (bx (bx (bx u v) w) a) b
  (bval l1 + bval l2 + bval l3 +
   6 * (bval u + bval v) + 4 * bval w + 4 * bval w * (bval u + bval v) +
   6 * bval z + 4 * bval z * (bval u + bval v + bval w) +
   4 * bval u * bval h0 + 4 * bval v * bval h1) % 8

theorem quarter_high_phase_eq (a b h0 h1 u v w : Bool) (huv : (u && v) = false) :
    quarterPhaseSpec a b h0 h1 u v w = quarterPhase3T a b h0 h1 u v w := by
  revert huv
  cases a <;> cases b <;> cases h0 <;> cases h1 <;> cases u <;> cases v <;> cases w <;> decide

theorem omega8_pow_four : UnsignedGivens.omega8 ^ 4 = (-1 : ℂ) := by
  calc UnsignedGivens.omega8 ^ 4 = (UnsignedGivens.omega8 ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [UnsignedGivens.omega8_sq]
    _ = -1 := Complex.I_sq

theorem omega8_pow_six : UnsignedGivens.omega8 ^ 6 = -Complex.I := by
  calc UnsignedGivens.omega8 ^ 6
      = UnsignedGivens.omega8 ^ 4 * UnsignedGivens.omega8 ^ 2 := by ring
    _ = (-1) * Complex.I := by rw [omega8_pow_four, UnsignedGivens.omega8_sq]
    _ = -Complex.I := by ring

theorem omega8_pow_eight : UnsignedGivens.omega8 ^ 8 = 1 := by
  calc UnsignedGivens.omega8 ^ 8 = (UnsignedGivens.omega8 ^ 4) ^ 2 := by ring
    _ = (-1 : ℂ) ^ 2 := by rw [omega8_pow_four]
    _ = 1 := by ring

theorem omega8_pow_mod8 (k : ℕ) : UnsignedGivens.omega8 ^ k = UnsignedGivens.omega8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8]
  rw [pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]

theorem omega8_pow_eq_of_mod_eq {p q : ℕ} (h : p % 8 = q % 8) :
    UnsignedGivens.omega8 ^ p = UnsignedGivens.omega8 ^ q := by
  rw [omega8_pow_mod8 p, omega8_pow_mod8 q, h]

theorem neg_one_pow_eq_omega8 (k : ℕ) :
    (-1 : ℂ) ^ k = UnsignedGivens.omega8 ^ (4 * k) := by
  rw [pow_mul, omega8_pow_four]

theorem neg_I_pow_eq_omega8 (k : ℕ) :
    (-Complex.I) ^ k = UnsignedGivens.omega8 ^ (6 * k) := by
  rw [pow_mul, omega8_pow_six]

/-! ## 3. `3 T` Quarter-Phase High Block and `0 T` Clifford Tail on Clean Wire `c0` -/

section QuarterGadgets

variable {n G' : ℕ}

/-- `3 T` quarter-phase parity gadget on clean wire `c0`:
`L1 = w ⊕ u ⊕ mB` `[T]` → `L3 = L1 ⊕ v ⊕ mA` `[T]` → `L2 = L3 ⊕ u ⊕ mB` `[T]` → uncompute `c0`.
Uses `3 T`, `0 TOFF`, and acts as the identity on basis labels. -/
def quarter3TCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB : Fin (G' + 1) → Bool)
    (hwpc : w_p ≠ c0) (huc : u ≠ c0) (hvc : w_v ≠ c0)
    (hhc : ∀ g, rHot' g ≠ c0) : Circuit n :=
  let step1 := Circuit.CNOT w_p c0 hwpc ;;ᶜ Circuit.CNOT u c0 huc ;;ᶜ
    affineMaskReg G' rHot' c0 mB hhc
  let step2 := Circuit.CNOT w_v c0 hvc ;;ᶜ affineMaskReg G' rHot' c0 mA hhc
  let step3 := affineMaskReg G' rHot' c0 mB hhc ;;ᶜ Circuit.CNOT u c0 huc
  let step4 := affineMaskReg G' rHot' c0 mA hhc ;;ᶜ Circuit.CNOT w_v c0 hvc ;;ᶜ
    Circuit.CNOT w_p c0 hwpc
  step1 ;;ᶜ Circuit.T c0 ;;ᶜ step2 ;;ᶜ Circuit.T c0 ;;ᶜ step3 ;;ᶜ Circuit.T c0 ;;ᶜ step4

@[simp] theorem count_quarter3TCircuit_t (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB : Fin (G' + 1) → Bool)
    (hwpc : w_p ≠ c0) (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (quarter3TCircuit u w_v w_p c0 rHot' mA mB hwpc huc hvc hhc).count .T = 3 := by
  simp [quarter3TCircuit]

@[simp] theorem count_quarter3TCircuit_toff (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB : Fin (G' + 1) → Bool)
    (hwpc : w_p ≠ c0) (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (quarter3TCircuit u w_v w_p c0 rHot' mA mB hwpc huc hvc hhc).count .TOFF = 0 := by
  simp [quarter3TCircuit]

noncomputable def quarter3TPhaseFactor (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB : Fin (G' + 1) → Bool) (γ : BitAssignment n) : ℂ :=
  let bB := affineMaskBit rHot' mB γ
  let bA := affineMaskBit rHot' mA γ
  let p1 := γ c0 + γ w_p + γ u + bB
  let p2 := p1 + γ w_v + bA
  let p3 := p2 + bB + γ u
  UnsignedGivens.omega8 ^ p1.val * UnsignedGivens.omega8 ^ p2.val * UnsignedGivens.omega8 ^ p3.val

theorem phasedPerm_quarter3TCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB : Fin (G' + 1) → Bool)
    (hwpc : w_p ≠ c0) (huc : u ≠ c0) (hvc : w_v ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    UnsignedGivens.PhasedPerm
      (quarter3TCircuit u w_v w_p c0 rHot' mA mB hwpc huc hvc hhc)
      (quarter3TPhaseFactor u w_v w_p c0 rHot' mA mB) id := fun γ ↦ by
  dsimp only [UnsignedGivens.PhasedPerm, quarter3TCircuit, quarter3TPhaseFactor, id_eq]
  simp only [UnsignedGivens.eval_seq_mulVec, UnsignedGivens.evolve_CNOT_ket,
    evolve_affineMaskReg_ket, UnsignedGivens.evolve_T_ket, Matrix.mulVec_smul, smul_smul]
  congr 1
  · simp only [Function.update_self, Function.update_of_ne huc, Function.update_of_ne hvc,
      affineMaskBit_update_of_ne rHot' mB _ c0 hhc,
      affineMaskBit_update_of_ne rHot' mA _ c0 hhc]
    ring_nf
  · apply congrArg UnsignedGivens.ket; funext q
    by_cases hq : q = c0
    · subst q
      simp only [Function.update_self, Function.update_of_ne hwpc, Function.update_of_ne huc,
        Function.update_of_ne hvc, affineMaskBit_update_of_ne rHot' mB _ c0 hhc,
        affineMaskBit_update_of_ne rHot' mA _ c0 hhc]
      have hcancel : γ c0 + γ w_p + γ u + affineMaskBit rHot' mB γ + γ w_v +
          affineMaskBit rHot' mA γ + affineMaskBit rHot' mB γ + γ u +
          affineMaskBit rHot' mA γ + γ w_v + γ w_p =
          γ c0 + ((γ w_p + γ w_p) + (γ u + γ u) + (γ w_v + γ w_v) +
            (affineMaskBit rHot' mB γ + affineMaskBit rHot' mB γ) +
            (affineMaskBit rHot' mA γ + affineMaskBit rHot' mA γ)) := by ring
      rw [hcancel]
      simp only [UnsignedGivens.zmod2_add_self, add_zero]
    · simp only [Function.update_of_ne hq]

/-- Masked `S†(c0) + CZ(u,c0) + CZ(v,c0) + CZ(w,c0)` on `c0` (`0 T`, `0 TOFF`). -/
def maskZTailCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mZ : Fin (G' + 1) → Bool)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) : Circuit n :=
  affineMaskReg G' rHot' c0 mZ hhc ;;ᶜ
  UnsignedGivens.sdagCircuit c0 ;;ᶜ
  UnsignedGivens.czCircuit u c0 huc ;;ᶜ
  UnsignedGivens.czCircuit w_v c0 hvc ;;ᶜ
  UnsignedGivens.czCircuit w_p c0 hwc ;;ᶜ
  affineMaskReg G' rHot' c0 mZ hhc

@[simp] theorem count_maskZTailCircuit_t (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mZ : Fin (G' + 1) → Bool)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (maskZTailCircuit u w_v w_p c0 rHot' mZ huc hvc hwc hhc).count .T = 0 := by
  simp [maskZTailCircuit]

@[simp] theorem count_maskZTailCircuit_toff (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mZ : Fin (G' + 1) → Bool)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (maskZTailCircuit u w_v w_p c0 rHot' mZ huc hvc hwc hhc).count .TOFF = 0 := by
  simp [maskZTailCircuit]

theorem phasedPerm_maskZTailCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mZ : Fin (G' + 1) → Bool)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    UnsignedGivens.PhasedPerm (maskZTailCircuit u w_v w_p c0 rHot' mZ huc hvc hwc hhc)
      (fun γ ↦
        let bZ := γ c0 + affineMaskBit rHot' mZ γ
        (-Complex.I) ^ bZ.val *
        (-1 : ℂ) ^ (γ u * bZ).val *
        (-1 : ℂ) ^ (γ w_v * bZ).val *
        (-1 : ℂ) ^ (γ w_p * bZ).val) id := fun γ ↦ by
  dsimp only [UnsignedGivens.PhasedPerm, maskZTailCircuit, id_eq]
  simp only [UnsignedGivens.eval_seq_mulVec, evolve_affineMaskReg_ket,
    UnsignedGivens.evolve_sdagCircuit_ket, UnsignedGivens.evolve_czCircuit_ket,
    Matrix.mulVec_smul, smul_smul]
  congr 1
  · simp only [Function.update_self, Function.update_of_ne huc, Function.update_of_ne hvc,
      Function.update_of_ne hwc]
    ring
  · apply congrArg UnsignedGivens.ket; funext q
    by_cases hq : q = c0
    · subst q; simp only [Function.update_self, affineMaskBit_update_of_ne rHot' mZ _ c0 hhc,
        UnsignedGivens.zmod2_add_cancel_right]
    · simp only [Function.update_of_ne hq]

/-- Masked `CZ(ctrl, c0)` on `c0` (`0 T`, `0 TOFF`). -/
def maskCzCircuit (ctrl c0 : Wire n) (rHot' : QRegister G' n) (msk : Fin (G' + 1) → Bool)
    (hcc : ctrl ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) : Circuit n :=
  affineMaskReg G' rHot' c0 msk hhc ;;ᶜ UnsignedGivens.czCircuit ctrl c0 hcc ;;ᶜ
    affineMaskReg G' rHot' c0 msk hhc

@[simp] theorem count_maskCzCircuit_t (ctrl c0 : Wire n) (rHot' : QRegister G' n)
    (msk : Fin (G' + 1) → Bool) (hcc : ctrl ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (maskCzCircuit ctrl c0 rHot' msk hcc hhc).count .T = 0 := by simp [maskCzCircuit]

@[simp] theorem count_maskCzCircuit_toff (ctrl c0 : Wire n) (rHot' : QRegister G' n)
    (msk : Fin (G' + 1) → Bool) (hcc : ctrl ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (maskCzCircuit ctrl c0 rHot' msk hcc hhc).count .TOFF = 0 := by simp [maskCzCircuit]

theorem phasedPerm_maskCzCircuit (ctrl c0 : Wire n) (rHot' : QRegister G' n)
    (msk : Fin (G' + 1) → Bool) (hcc : ctrl ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    UnsignedGivens.PhasedPerm (maskCzCircuit ctrl c0 rHot' msk hcc hhc)
      (fun γ ↦ (-1 : ℂ) ^ (γ ctrl * (γ c0 + affineMaskBit rHot' msk γ)).val) id := fun γ ↦ by
  dsimp only [UnsignedGivens.PhasedPerm, maskCzCircuit, id_eq]
  rw [UnsignedGivens.eval_seq_mulVec, UnsignedGivens.eval_seq_mulVec, evolve_affineMaskReg_ket,
    UnsignedGivens.evolve_czCircuit_ket, Matrix.mulVec_smul, evolve_affineMaskReg_ket]
  congr 1
  · simp only [Function.update_self, Function.update_of_ne hcc]
  · apply congrArg UnsignedGivens.ket; funext q
    by_cases hq : q = c0
    · subst q; simp only [Function.update_self, affineMaskBit_update_of_ne rHot' msk _ c0 hhc,
        UnsignedGivens.zmod2_add_cancel_right]
    · simp only [Function.update_of_ne hq]

/-- Complete `0 T` Clifford tail for the quarter-phase and half-turn contribution. -/
def quarterTail0TCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) : Circuit n :=
  let mZ : Fin (G' + 1) → Bool := fun g ↦ mA g || mB g
  UnsignedGivens.sdagCircuit u ;;ᶜ
  UnsignedGivens.sdagCircuit w_v ;;ᶜ
  Circuit.Z w_p ;;ᶜ
  UnsignedGivens.czCircuit w_p u hu_wp.symm ;;ᶜ
  UnsignedGivens.czCircuit w_p w_v hv_wp.symm ;;ᶜ
  maskZTailCircuit u w_v w_p c0 rHot' mZ huc hvc hwc hhc ;;ᶜ
  maskCzCircuit u c0 rHot' mH0 huc hhc ;;ᶜ
  maskCzCircuit w_v c0 rHot' mH1 hvc hhc

@[simp] theorem count_quarterTail0TCircuit_t (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (quarterTail0TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
      hu_wp hv_wp huc hvc hwc hhc).count .T = 0 := by
  simp [quarterTail0TCircuit]

@[simp] theorem count_quarterTail0TCircuit_toff (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (quarterTail0TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
      hu_wp hv_wp huc hvc hwc hhc).count .TOFF = 0 := by
  simp [quarterTail0TCircuit]

/-- Complete `3 T`, `0 TOFF` quarter-phase high block (replaces the `9 T` high stage). -/
def quarterHigh3TCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) : Circuit n :=
  quarter3TCircuit u w_v w_p c0 rHot' mA mB hwc huc hvc hhc ;;ᶜ
  quarterTail0TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1 hu_wp hv_wp huc hvc hwc hhc

@[simp] theorem count_quarterHigh3TCircuit_t (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
      hu_wp hv_wp huc hvc hwc hhc).count .T = 3 := by
  simp [quarterHigh3TCircuit]

@[simp] theorem count_quarterHigh3TCircuit_toff (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    (quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
      hu_wp hv_wp huc hvc hwc hhc).count .TOFF = 0 := by
  simp [quarterHigh3TCircuit]

noncomputable def quarterTailPhaseFactor (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool) (γ : BitAssignment n) : ℂ :=
  let mZ : Fin (G' + 1) → Bool := fun g ↦ mA g || mB g
  let bZ := γ c0 + affineMaskBit rHot' mZ γ
  let bH0 := γ c0 + affineMaskBit rHot' mH0 γ
  let bH1 := γ c0 + affineMaskBit rHot' mH1 γ
  (-Complex.I) ^ (γ u).val *
  (-Complex.I) ^ (γ w_v).val *
  (-1 : ℂ) ^ (γ w_p).val *
  (-1 : ℂ) ^ (γ w_p * γ u).val *
  (-1 : ℂ) ^ (γ w_p * γ w_v).val *
  ((-Complex.I) ^ bZ.val * (-1 : ℂ) ^ (γ u * bZ).val *
   (-1 : ℂ) ^ (γ w_v * bZ).val * (-1 : ℂ) ^ (γ w_p * bZ).val) *
  (-1 : ℂ) ^ (γ u * bH0).val *
  (-1 : ℂ) ^ (γ w_v * bH1).val

theorem phasedPerm_quarterTail0TCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    UnsignedGivens.PhasedPerm
      (quarterTail0TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1 hu_wp hv_wp huc hvc hwc hhc)
      (quarterTailPhaseFactor u w_v w_p c0 rHot' mA mB mH0 mH1) id := by
  have h1 : UnsignedGivens.PhasedPerm (UnsignedGivens.sdagCircuit u)
      (fun γ ↦ (-Complex.I) ^ (γ u).val) id := fun γ ↦ UnsignedGivens.evolve_sdagCircuit_ket u γ
  have h2 : UnsignedGivens.PhasedPerm (UnsignedGivens.sdagCircuit w_v)
      (fun γ ↦ (-Complex.I) ^ (γ w_v).val) id := fun γ ↦ UnsignedGivens.evolve_sdagCircuit_ket w_v γ
  have h3 : UnsignedGivens.PhasedPerm (Circuit.Z w_p)
      (fun γ ↦ (-1 : ℂ) ^ (γ w_p).val) id := fun γ ↦ UnsignedGivens.evolve_Z_ket w_p γ
  have h4 : UnsignedGivens.PhasedPerm (UnsignedGivens.czCircuit w_p u hu_wp.symm)
      (fun γ ↦ (-1 : ℂ) ^ (γ w_p * γ u).val) id :=
    fun γ ↦ UnsignedGivens.evolve_czCircuit_ket w_p u hu_wp.symm γ
  have h5 : UnsignedGivens.PhasedPerm (UnsignedGivens.czCircuit w_p w_v hv_wp.symm)
      (fun γ ↦ (-1 : ℂ) ^ (γ w_p * γ w_v).val) id :=
    fun γ ↦ UnsignedGivens.evolve_czCircuit_ket w_p w_v hv_wp.symm γ
  have h6 := phasedPerm_maskZTailCircuit u w_v w_p c0 rHot' (fun g ↦ mA g || mB g) huc hvc hwc hhc
  have h7 := phasedPerm_maskCzCircuit u c0 rHot' mH0 huc hhc
  have h8 := phasedPerm_maskCzCircuit w_v c0 rHot' mH1 hvc hhc
  have hall := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))
  intro γ
  simpa only [quarterTail0TCircuit, quarterTailPhaseFactor,
    Function.comp_apply, id_eq, mul_assoc] using hall γ

theorem phasedPerm_quarterHigh3TCircuit (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p)
    (huc : u ≠ c0) (hvc : w_v ≠ c0) (hwc : w_p ≠ c0) (hhc : ∀ g, rHot' g ≠ c0) :
    UnsignedGivens.PhasedPerm
      (quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1 hu_wp hv_wp huc hvc hwc hhc)
      (fun γ ↦ quarter3TPhaseFactor u w_v w_p c0 rHot' mA mB γ *
        quarterTailPhaseFactor u w_v w_p c0 rHot' mA mB mH0 mH1 γ) id := by
  have h3 := phasedPerm_quarter3TCircuit u w_v w_p c0 rHot' mA mB hwc huc hvc hhc
  have ht := phasedPerm_quarterTail0TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp huc hvc hwc hhc
  intro γ
  simpa only [quarterHigh3TCircuit, Function.comp_apply, id_eq] using (h3.seq ht) γ

/-- Exact complex phase equality on valid one-hot states with clean `c0` and disjoint `u, v`. -/
theorem quarterHigh3T_phase_eq_spec (u w_v w_p c0 : Wire n) (rHot' : QRegister G' n)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool) (γ : BitAssignment n) (g : Fin (G' + 1))
    (hc0 : γ c0 = 0)
    (huv_disj : γ u * γ w_v = 0)
    (hA : affineMaskBit rHot' mA γ = if mA g then 1 else 0)
    (hB : affineMaskBit rHot' mB γ = if mB g then 1 else 0)
    (hZ : affineMaskBit rHot' (fun k ↦ mA k || mB k) γ = if (mA g || mB g) then 1 else 0)
    (hH0 : affineMaskBit rHot' mH0 γ = if mH0 g then 1 else 0)
    (hH1 : affineMaskBit rHot' mH1 γ = if mH1 g then 1 else 0) :
    quarter3TPhaseFactor u w_v w_p c0 rHot' mA mB γ *
      quarterTailPhaseFactor u w_v w_p c0 rHot' mA mB mH0 mH1 γ =
    UnsignedGivens.omega8 ^
      quarterPhaseSpec (mA g) (mB g) (mH0 g) (mH1 g) (γ u == 1) (γ w_v == 1) (γ w_p == 1) := by
  dsimp only [quarter3TPhaseFactor, quarterTailPhaseFactor]
  rw [hc0, hA, hB, hZ, hH0, hH1]
  simp only [zero_add, neg_I_pow_eq_omega8, neg_one_pow_eq_omega8, ← pow_add]
  apply omega8_pow_eq_of_mod_eq
  rcases UnsignedGivens.zmod2_eq_zero_or_one (γ u) with hu | hu <;>
  rcases UnsignedGivens.zmod2_eq_zero_or_one (γ w_v) with hv | hv <;>
  rcases UnsignedGivens.zmod2_eq_zero_or_one (γ w_p) with hw | hw
  all_goals
    rw [hu, hv] at huv_disj
    first
      | exact absurd huv_disj (by decide)
      | (rw [hu, hv, hw]; cases mA g <;> cases mB g <;> cases mH0 g <;> cases mH1 g <;> decide)

end QuarterGadgets

/-! ## 4. Complete `96 T` Quarter-Phase Kick (`8 * B + 8 + 4 * d`, `0 TOFF`, `RealizesCleanRef`) -/

section Kick96T

variable {Var : Type} {n B d G' : ℕ}

/-- Streamed quarter-phase kick with the `3 T` high block and unchanged low carry engine
(`8 * B + 4 + 4 * d` `T` inside `inPlaceUVStep`). -/
def compactQuarter96RawKickDyn (v : Var) (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    DynamicCircuit Var n :=
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let c0 := rC ⟨0, by omega⟩
  let kickHigh3T := quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩)
    (hd.ne_C_wp ⟨0, by omega⟩).symm (fun g ↦ hh_C g ⟨0, by omega⟩)
  let fan := UnsignedGivens.cnotFanoutReg B w_p rCat (fun j ↦ (hd.ne_cat_wp j).symm)
  let kickLo := DynamicCircuit.seq (.circuit fan)
    (DynamicCircuit.seq (streamedPrefixDyn v hdB rCat rASh rC w_p hd bs d le_rfl) (.circuit fan))
  DynamicCircuit.seq (.circuit kickHigh3T) kickLo

/-- Pure `Circuit n` reference for `compactQuarter96RawKickDyn`. -/
def compactQuarter96RawKickRef (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    Circuit n :=
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let c0 := rC ⟨0, by omega⟩
  let kickHigh3T := quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩)
    (hd.ne_C_wp ⟨0, by omega⟩).symm (fun g ↦ hh_C g ⟨0, by omega⟩)
  let fan := UnsignedGivens.cnotFanoutReg B w_p rCat (fun j ↦ (hd.ne_cat_wp j).symm)
  let kickLo := fan ;;ᶜ streamedPrefixRef hdB rCat rASh rC w_p hd bs d le_rfl ;;ᶜ fan
  kickHigh3T ;;ᶜ kickLo

/-- Drop-in quarter-phase kick (`8 * B + 8 + 4 * d` `T`, `0 TOFF`, `0` extra qubits). -/
def compactQuarter96Lac2KickDyn (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n)
    (rHot' : QRegister G' n) (rCat : QRegister B n) (rASh : QRegister (B - d) n)
    (rC : QRegister B n) (w_p : Wire n) (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    DynamicCircuit Var n :=
  (UnsignedGivens.inPlaceUVStep w_ctrl sub w_v hdk.hcs hdk.hcv hdk.hsv).wrapDynamic v
    (compactQuarter96RawKickDyn v hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl w_v rHot'
      rCat rASh rC w_p hd
      hdk.hcv hdk.hh_ctrl hdk.hh_v hdk.hctrl_wp hdk.hv_wp hdk.hh_wp hdk.hctrl_cat hdk.hv_cat
      hdk.hh_cat hdk.hctrl_A hdk.hv_A hdk.hh_A hdk.hctrl_C hdk.hv_C hdk.hh_C)

@[simp] theorem count_compactQuarter96RawKickDyn_toff (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    (compactQuarter96RawKickDyn v hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
      rCat rASh rC w_p hd
      huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C
      hh_C).count .TOFF = 0 := by
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  dsimp only [compactQuarter96RawKickDyn, DynamicCircuit.count]
  rw [(count_streamedPrefixDyn v hdB rCat rASh rC w_p hd bs d le_rfl).1]
  simp

@[simp] theorem count_compactQuarter96RawKickDyn_t (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    (compactQuarter96RawKickDyn v hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
      rCat rASh rC w_p hd
      huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C
      hh_C).count .T = 8 * B + 4 + 4 * d := by
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  dsimp only [compactQuarter96RawKickDyn, DynamicCircuit.count]
  rw [(count_streamedPrefixDyn v hdB rCat rASh rC w_p hd bs d le_rfl).2]
  simp
  omega

@[simp] theorem count_compactQuarter96Lac2KickDyn_toff (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n)
    (rHot' : QRegister G' n) (rCat : QRegister B n) (rASh : QRegister (B - d) n)
    (rC : QRegister B n) (w_p : Wire n) (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    (compactQuarter96Lac2KickDyn v hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl sub w_v rHot'
      rCat rASh rC w_p hd hdk).count .TOFF = 0 := by
  unfold compactQuarter96Lac2KickDyn
  rw [UnsignedGivens.PhasedStep.count_wrapDynamic_toff _ _ _
    (UnsignedGivens.isCliffordWrapper_inPlaceUVStep _ _ _ _ _ _),
    count_compactQuarter96RawKickDyn_toff]

@[simp] theorem count_compactQuarter96Lac2KickDyn_t (v : Var) (hdB : d < B)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (w_ctrl sub w_v : Wire n)
    (rHot' : QRegister G' n) (rCat : QRegister B n) (rASh : QRegister (B - d) n)
    (rC : QRegister B n) (w_p : Wire n) (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    (compactQuarter96Lac2KickDyn v hdB idxTop idxMid row mA mB mH0 mH1 w_ctrl sub w_v rHot'
      rCat rASh rC w_p hd hdk).count .T = 8 * B + 8 + 4 * d := by
  unfold compactQuarter96Lac2KickDyn
  rw [UnsignedGivens.PhasedStep.count_wrapDynamic_t _ _ _
    (UnsignedGivens.isCliffordWrapper_inPlaceUVStep _ _ _ _ _ _),
    count_compactQuarter96RawKickDyn_t]
  omega

/-- Regular planes (`B = 11, d = 0`): `96 T` (saves `6 T` per kick over `102 T`). -/
theorem count_quarter_regular_B11_d0_eq_96 (v : Var)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool) (w_ctrl sub w_v : Wire n)
    (rHot' : QRegister G' n) (rCat : QRegister 11 n) (rASh : QRegister (11 - 0) n)
    (rC : QRegister 11 n) (w_p : Wire n) (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    (compactQuarter96Lac2KickDyn v (by decide : 0 < 11) idxTop idxMid row mA mB mH0 mH1
      w_ctrl sub w_v rHot' rCat rASh rC w_p hd hdk).count .T = 96 := by
  simp

/-- Apex width (`B = 10, d = 0`): `88 T + 4 T = 92 T`. -/
theorem count_quarter_apex_B10_d0_eq_88_plus_4_eq_92 (v : Var)
    (idxTop idxMid : ℕ) (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool) (w_ctrl sub w_v : Wire n)
    (rHot' : QRegister G' n) (rCat : QRegister 10 n) (rASh : QRegister (10 - 0) n)
    (rC : QRegister 10 n) (w_p : Wire n) (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (hdk : CompactAffineKickDisjoint w_ctrl sub w_v rHot' rCat rASh rC w_p) :
    (compactQuarter96Lac2KickDyn v (by decide : 0 < 10) idxTop idxMid row mA mB mH0 mH1
      w_ctrl sub w_v rHot' rCat rASh rC w_p hd hdk).count .T + 4 = 92 := by
  simp

theorem compactQuarter96RawKickRef_phasedPerm (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    ∃ (φ : BitAssignment n → ℂ) (f : BitAssignment n → BitAssignment n),
      UnsignedGivens.PhasedPerm
        (compactQuarter96RawKickRef hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
          rCat rASh rC w_p hd
          huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C)
        φ f ∧ ∀ β (w : Wire n), w ∉ rCat.image → f β w = β w := by
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let c0 := rC ⟨0, by omega⟩
  have hp_high := phasedPerm_quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩)
    (hd.ne_C_wp ⟨0, by omega⟩).symm (fun g ↦ hh_C g ⟨0, by omega⟩)
  let fan := UnsignedGivens.cnotFanoutReg B w_p rCat (fun j ↦ (hd.ne_cat_wp j).symm)
  let f_fan (β : BitAssignment n) (w : Wire n) : ZMod 2 :=
    if w ∈ Set.range rCat.wires then β w + β w_p else β w
  have hperm_fan : UnsignedGivens.PhasedPerm fan (fun _ ↦ 1) f_fan := fun β ↦ by
    rw [one_smul]; exact UnsignedGivens.evolve_cnotFanoutReg_ket B w_p rCat _ β
  have hfix_fan : ∀ β (w : Wire n), w ∉ rCat.image → f_fan β w = β w := fun β w hw ↦
    ite_eq_right_of_eq_false _ _
      (eq_false fun ⟨j, hj⟩ ↦ hw (QRegister.mem_image rCat w |>.mpr ⟨j, hj⟩))
  obtain ⟨_, _, hp_lo, hfix_lo, _⟩ := streamedPrefixRef_spec hdB rCat rASh rC w_p hd bs d le_rfl
  refine ⟨_, _, hp_high.seq (hperm_fan.seq (hp_lo.seq hperm_fan)), fun β w hw ↦ ?_⟩
  dsimp only [Function.comp_apply, id_eq]
  rw [hfix_fan _ w hw,
    hfix_lo _ w fun m _ hm ↦ hw (QRegister.mem_image rCat w |>.mpr ⟨m, hm.symm⟩),
    hfix_fan _ w hw]

/-- `RealizesCleanRef` measurement correctness on the clean work register `rASh.concat rC`. -/
theorem realizesCleanRef_compactQuarter96RawKickDyn [Fintype Var] [DecidableEq Var]
    [NeZero (2 ^ n)] (v : Var) (hdB : d < B) (idxTop idxMid : ℕ)
    (row : Fin (G' + 1) → Bool → ℕ)
    (mA mB mH0 mH1 : Fin (G' + 1) → Bool)
    (u w_v : Wire n) (rHot' : QRegister G' n)
    (rCat : QRegister B n) (rASh : QRegister (B - d) n) (rC : QRegister B n) (w_p : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC w_p)
    (huv : u ≠ w_v) (hh_u : ∀ g, rHot' g ≠ u) (hh_v : ∀ g, rHot' g ≠ w_v)
    (hu_wp : u ≠ w_p) (hv_wp : w_v ≠ w_p) (hh_wp : ∀ g, rHot' g ≠ w_p)
    (hu_cat : ∀ i, u ≠ rCat i) (hv_cat : ∀ i, w_v ≠ rCat i) (hh_cat : ∀ g i, rHot' g ≠ rCat i)
    (hu_A : ∀ i, u ≠ rASh i) (hv_A : ∀ i, w_v ≠ rASh i) (hh_A : ∀ g i, rHot' g ≠ rASh i)
    (hu_C : ∀ i, u ≠ rC i) (hv_C : ∀ i, w_v ≠ rC i) (hh_C : ∀ g i, rHot' g ≠ rC i) :
    UnsignedGivens.RealizesCleanRef (rASh.concat rC hd.disj_A_C)
      (compactQuarter96RawKickRef hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
        rCat rASh rC w_p hd
        huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C)
      (compactQuarter96RawKickDyn v hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
        rCat rASh rC w_p hd
        huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C) := by
  let bs := compactAffineTableBitSteps hdB idxTop idxMid row u w_v rHot' rCat rASh rC w_p
    huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  let rWork := rASh.concat rC hd.disj_A_C
  let P₀ := rWork.basisOutcomeProjector 0
  obtain ⟨_, _, hp_all, hfix_all⟩ := compactQuarter96RawKickRef_phasedPerm hdB idxTop idxMid
    row mA mB mH0 mH1 u w_v rHot' rCat rASh rC w_p hd huv hh_u hh_v hu_wp hv_wp hh_wp
    hu_cat hv_cat hh_cat hu_A hv_A hh_A hu_C hv_C hh_C
  have hclean : (compactQuarter96RawKickRef hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
      rCat rASh rC w_p hd huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A
      hu_C hv_C hh_C).eval.1 * P₀ =
      P₀ * (compactQuarter96RawKickRef hdB idxTop idxMid row mA mB mH0 mH1 u w_v rHot'
        rCat rASh rC w_p hd huv hh_u hh_v hu_wp hv_wp hh_wp hu_cat hv_cat hh_cat hu_A hv_A hh_A
        hu_C hv_C hh_C).eval.1 * P₀ := by
    refine UnsignedGivens.cleanProjector_of_phasedPerm_fix rWork _ hp_all fun β idx hidx ↦ ?_
    have hnotin : rWork idx ∉ rCat.image := by
      rw [QRegister.mem_image]; rintro ⟨m, hm⟩
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx
      · exact hd.ne_cat_A m i (by simpa [rWork] using hm)
      · exact hd.ne_cat_C m j (by simpa [rWork] using hm)
    rw [hfix_all β (rWork idx) hnotin, hidx]
  refine realizesCleanRef_of_subspaceStepU rWork _ _ hclean ?_
  have hp_id : UnsignedGivens.PhasedPerm (.identity : Circuit n) (fun _ ↦ 1) id := fun β ↦ by
    rw [one_smul]; exact UnsignedGivens.eval_identity_mulVec (UnsignedGivens.ket β)
  have hWorkZero (idx : Fin ((B - d) + B)) : ZeroOnWire (rWork idx) P₀ := by
    simpa only [ZeroOnWire, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mul] using
      singleton_proj_zero_mul_eval_mul_work_eq (rWork idx) rWork .identity hp_id (fun _ h ↦ h idx)
  have hA0_P0 (i : Fin (B - d)) : ZeroOnWire (rASh i) P₀ := by
    simpa only [rWork, QRegister.concat_apply_left] using hWorkZero (Fin.castAdd B i)
  have hC0_P0 (m : Fin B) : ZeroOnWire (rC m) P₀ := by
    simpa only [rWork, QRegister.concat_apply_right] using hWorkZero (Fin.natAdd (B - d) m)
  let c0 := rC ⟨0, by omega⟩
  let kickHigh3T := quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩)
    (hd.ne_C_wp ⟨0, by omega⟩).symm (fun g ↦ hh_C g ⟨0, by omega⟩)
  have hp_high := phasedPerm_quarterHigh3TCircuit u w_v w_p c0 rHot' mA mB mH0 mH1
    hu_wp hv_wp (hu_C ⟨0, by omega⟩) (hv_C ⟨0, by omega⟩)
    (hd.ne_C_wp ⟨0, by omega⟩).symm (fun g ↦ hh_C g ⟨0, by omega⟩)
  let R₂ := kickHigh3T.eval.1 * P₀
  have hsHigh : SubspaceStepU (Var := Var) P₀ R₂ (.circuit kickHigh3T) :=
    SubspaceStepU.of_circuit (Var := Var) kickHigh3T rfl
  let fan := UnsignedGivens.cnotFanoutReg B w_p rCat (fun j ↦ (hd.ne_cat_wp j).symm)
  have hp_fan : UnsignedGivens.PhasedPerm fan (fun _ ↦ 1)
      (fun β w ↦ if w ∈ Set.range rCat.wires then β w + β w_p else β w) := fun β ↦ by
    rw [one_smul]; exact UnsignedGivens.evolve_cnotFanoutReg_ket B w_p rCat _ β
  let R₃ := fan.eval.1 * R₂
  have hA0_Main (i : Fin (B - d)) : ZeroOnWire (rASh i) R₃ :=
    zeroOnWire_mul_of_phasedPerm_fix _ fan hp_fan
      (fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false fun ⟨m, hm⟩ ↦ hd.ne_cat_A m i hm))
      (zeroOnWire_mul_of_phasedPerm_fix _ kickHigh3T hp_high (fun _ ↦ rfl) (hA0_P0 i))
  have hC0_Main (m : Fin B) (_ : d - d ≤ m.val) : ZeroOnWire (rC m) R₃ :=
    zeroOnWire_mul_of_phasedPerm_fix _ fan hp_fan
      (fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false fun ⟨k, hk⟩ ↦ hd.ne_cat_C k m hk))
      (zeroOnWire_mul_of_phasedPerm_fix _ kickHigh3T hp_high (fun _ ↦ rfl) (hC0_P0 m))
  have hsPref :=
    SubspaceStepU_streamedPrefixDyn v hdB rCat rASh rC w_p hd bs d le_rfl hA0_Main hC0_Main
  refine (hsHigh.seq ((SubspaceStepU.of_circuit fan rfl).seq
    (hsPref.seq (SubspaceStepU.of_circuit fan rfl)))).congr rfl ?_
  dsimp only [compactQuarter96RawKickRef, R₃, R₂, P₀, rWork, kickHigh3T, fan, bs, c0]
  simp only [Circuit.eval_seq, Submonoid.coe_mul, Matrix.mul_assoc]

end Kick96T

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96T
