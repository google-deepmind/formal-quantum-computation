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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Fermions
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAM
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeCircuit

/-!
# Exact Catalytic Givens Rotations & Pure-Clifford Fermionic Swap Network

Implements the exact `0`-`TOFF`, `0`-error Givens building blocks for THC `SELECT`:
- `fSWAP`: pure Clifford fermionic swap `CZ(a,b) · SWAP(a,b)` (`0` `T`, `0` `TOFF`, `0` ancillas),
  with exact `ket_fSWAP` action (`|00⟩→|00⟩, |01⟩→|10⟩, |10⟩→|01⟩, |11⟩→-|11⟩`).
- `givens2Unitary`: exact 2-qubit Givens rotation `G(2θ)` mapping
  `|10⟩ ↦ cos 2θ |10⟩ + sin 2θ |01⟩`, `|01⟩ ↦ -sin 2θ |10⟩ + cos 2θ |01⟩`,
  `|00⟩ ↦ |00⟩`, `|11⟩ ↦ |11⟩`.
- `givensPhaseUnitary`: exact diagonal `diag(1, 1, e^{+2iθ}, e^{-2iθ})` realized catalytically
  via `andMaskCompute` + `CNOT` fanout + `gidneyAddWithCarry` (`cin = q₁`) into the top `w` qubits
  of `phaseGradientState bCat`, using **`8 * w - 4` `T`**, **`0` `TOFF`**, **`0` error**!
- `givensGateDyn`: `CNOT(1→0) · (I⊗S†H) · givensPhase · (I⊗HS) · CNOT(1→0)`
  (**`8 * (beth - 1) - 4` `T`**, **`0` `TOFF`**, **`0` error**).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Pure-Clifford Fermionic Swap (`fSWAP`, `0` `T`, `0` `TOFF`) -/

/-- Pure Clifford `SWAP` gate (`CNOT a b; CNOT b a; CNOT a b`). -/
def swapCirc {n : ℕ} (a b : Wire n) (hab : a ≠ b) : Circuit n :=
  Circuit.CNOT a b hab ;;ᶜ Circuit.CNOT b a hab.symm ;;ᶜ Circuit.CNOT a b hab

/-- Pure Clifford fermionic swap `fSWAP(a, b) = SWAP(a, b) · CZ(a, b)`. -/
def fSWAP {n : ℕ} (a b : Wire n) (hab : a ≠ b) : Circuit n :=
  swapCirc a b hab ;;ᶜ czGate a b hab

/-- Pure Clifford `S† = S · Z`. -/
def sDagCirc {n : ℕ} (q : Wire n) : Circuit n :=
  Circuit.S q ;;ᶜ Circuit.Z q

theorem count_swapCirc {n a : ℕ} (x y : Wire n) (hxy : x ≠ y) (g : PrimitiveGate a)
    (hgC : ∀ (u v : Wire n) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0) :
    (swapCirc x y hxy).count g = 0 := by
  simp [swapCirc, hgC]

theorem count_fSWAP {n a : ℕ} (x y : Wire n) (hxy : x ≠ y) (g : PrimitiveGate a)
    (hgH : ∀ q : Wire n, (Circuit.H q).count g = 0)
    (hgC : ∀ (u v : Wire n) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0) :
    (fSWAP x y hxy).count g = 0 := by
  simp [fSWAP, count_swapCirc x y hxy g hgC, count_czGate x y hxy g hgH hgC]

theorem count_sDagCirc {n a : ℕ} (q : Wire n) (g : PrimitiveGate a)
    (hgS : ∀ w : Wire n, (Circuit.S w).count g = 0)
    (hgZ : ∀ w : Wire n, (Circuit.Z w).count g = 0) :
    (sDagCirc q).count g = 0 := by
  simp [sDagCirc, hgS, hgZ]

theorem ket_sDagCirc {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (sDagCirc q).eval.1 *ᵥ ket β =
      (if β q = 0 then (1 : ℂ) else -Complex.I) • ket β := by
  unfold sDagCirc
  rw [eval_seq_mulVec, ket_S, Matrix.mulVec_smul, ket_Z, smul_smul]
  rcases bit_cases (β q) with h | h <;> simp [h]

theorem ket_swapCirc {n : ℕ} (a b : Wire n) (hab : a ≠ b) (β : BitAssignment n) :
    (swapCirc a b hab).eval.1 *ᵥ ket β =
      ket (Function.update (Function.update β a (β b)) b (β a)) := by
  unfold swapCirc
  simp only [eval_seq_mulVec, ket_CNOT]
  congr 1; funext q
  by_cases hqa : q = a
  · rw [hqa]
    rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb <;>
      simp [ha, hb, hab, hab.symm, Function.update_of_ne, one_add_one_zmod2]
  · by_cases hqb : q = b
    · rw [hqb]
      rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb <;>
        simp [ha, hb, hab, hab.symm, Function.update_of_ne, one_add_one_zmod2]
    · simp [hqa, hqb, Function.update_of_ne]

theorem ket_fSWAP {n : ℕ} (a b : Wire n) (hab : a ≠ b) (β : BitAssignment n) :
    (fSWAP a b hab).eval.1 *ᵥ ket β =
      ((-1 : ℂ) ^ (β a * β b).val) •
        ket (Function.update (Function.update β a (β b)) b (β a)) := by
  unfold fSWAP
  rw [eval_seq_mulVec, ket_swapCirc, ket_czGate, Function.update_self,
    Function.update_of_ne hab, Function.update_self, mul_comm (β b) (β a)]

/-! ## Section 2: Exact `G(2θ)` Two-Qubit Givens Rotation Unitary -/

/-- Exact 2-qubit Givens rotation unitary on `(q0, q1)`:
`|00⟩ ↦ |00⟩`, `|11⟩ ↦ |11⟩`,
`|10⟩ ↦ cos(α)|10⟩ + sin(α)|01⟩`,
`|01⟩ ↦ -sin(α)|10⟩ + cos(α)|01⟩`. -/
noncomputable def givens2Unitary (α : ℝ) : Unitary (2 ^ 2) :=
  let c : ℂ := Real.cos α
  let s : ℂ := Real.sin α
  -- basisBits 2: 0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1)
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1,  0, 0, 0;
       0,  c, -s, 0;
       0,  s,  c, 0;
       0,  0, 0, 1]
  ⟨M, by
    have hcs1 : (Real.cos α : ℂ) * Real.cos α + (Real.sin α : ℂ) * Real.sin α = 1 := by
      exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq α] :
        Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1)
    have hcs2 : (Real.sin α : ℂ) * Real.sin α + (Real.cos α : ℂ) * Real.cos α = 1 := by
      rw [add_comm]; exact hcs1
    have hcs1s : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq α
    have hcs2s : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq α
    constructor <;> (
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Fin.sum_univ_four, c, s, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal,
          hcs1, hcs2, hcs1s, hcs2s]) <;> ring⟩

/-- Exact diagonal 2-qubit phase unitary `diag(1, 1, e^{+iα}, e^{-iα})` on `(q0, q1)`. -/
noncomputable def givensDiagUnitary (α : ℝ) : Unitary (2 ^ 2) :=
  let f : Fin 4 → ℂ := fun k ↦
    match k with
    | 0 => 1
    | 1 => Complex.exp (Complex.I * α)
    | 2 => 1
    | 3 => Complex.exp (-(Complex.I * α))
  ⟨Matrix.diagonal f, by
    have hunit : ∀ x : ℝ, star (Complex.exp (Complex.I * x)) * Complex.exp (Complex.I * x) = 1 :=
      fun x ↦ by
        rw [Complex.star_def, ← Complex.exp_conj]
        have : starRingEnd ℂ (Complex.I * (x : ℂ)) = -(Complex.I * (x : ℂ)) := by
          simp [map_mul]
        rw [this, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hunit' : ∀ x : ℝ, star (Complex.exp (-(Complex.I * x))) *
        Complex.exp (-(Complex.I * x)) = 1 := fun x ↦ by
      rw [Complex.star_def, ← Complex.exp_conj]
      have : starRingEnd ℂ (-(Complex.I * (x : ℂ))) = Complex.I * (x : ℂ) := by
        simp [map_mul]
      rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    constructor <;> (
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]
        fin_cases i
        · simp [f]
        · dsimp only [f]; first | exact hunit α | (rw [mul_comm]; exact hunit α)
        · simp [f]
        · dsimp only [f]; first | exact hunit' α | (rw [mul_comm]; exact hunit' α)
      · rw [if_neg h, if_neg h])⟩

/-- Exact 4-state Clifford-conjugation identity:
`CNOT(1→0) · (I ⊗ S†H) · diag(1, e^{+iα}, 1, e^{-iα}) · (I ⊗ HS) · CNOT(1→0) = G(α)`! -/
theorem givens2_decomp (α : ℝ) :
    let q0 : Wire 2 := 0
    let q1 : Wire 2 := 1
    let cPre : Circuit 2 := Circuit.CNOT q1 q0 (by decide) ;;ᶜ Circuit.S q1 ;;ᶜ Circuit.H q1
    let cPost : Circuit 2 := Circuit.H q1 ;;ᶜ sDagCirc q1 ;;ᶜ Circuit.CNOT q1 q0 (by decide)
    cPost.eval * givensDiagUnitary α * cPre.eval = givens2Unitary α := by
  intro q0 q1 cPre cPost
  apply Subtype.ext; apply matrix_ext_ket; intro β
  have hsq2 : (√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hcos : (Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α))) / 2 = Real.cos α := by
    rw [Complex.ofReal_cos, Complex.cos]; congr 1
    have : (α : ℂ) * Complex.I = Complex.I * α := mul_comm _ _
    simp [this]
  have hsin : (Complex.exp (Complex.I * α) - Complex.exp (-(Complex.I * α))) / (2 * Complex.I) =
      Real.sin α := by
    rw [Complex.ofReal_sin, Complex.sin]
    rw [show (α : ℂ) * Complex.I = Complex.I * α by ring]
    rw [show -(α : ℂ) * Complex.I = -(Complex.I * α) by ring]
    field_simp [Complex.I_ne_zero]
    ring_nf; simp [Complex.I_sq]; ring
  have hdiag : ∀ γ : BitAssignment 2,
      (givensDiagUnitary α).1 *ᵥ ket γ =
        (if γ q0 = 0 then (1 : ℂ)
         else if γ q1 = 0 then Complex.exp (Complex.I * α)
         else Complex.exp (-(Complex.I * α))) • ket γ := by
    intro γ; rw [givensDiagUnitary]; funext i; rw [Matrix.mulVec_diagonal]
    simp only [ket, basisState, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = (basisBits 2).symm γ
    · subst hi; rw [Pi.single_eq_same, mul_one]
      have h : ∀ x : Fin 4,
          (match x with
            | 0 => (1 : ℂ)
            | 1 => Complex.exp (Complex.I * α)
            | 2 => 1
            | 3 => Complex.exp (-(Complex.I * α))) =
          (if basisBits 2 x q0 = 0 then (1 : ℂ)
           else if basisBits 2 x q1 = 0 then Complex.exp (Complex.I * α)
           else Complex.exp (-(Complex.I * α))) := by
        have h00 : basisBits 2 0 q0 = 0 := by decide
        have h01 : basisBits 2 0 q1 = 0 := by decide
        have h10 : basisBits 2 1 q0 = 1 := by decide
        have h11 : basisBits 2 1 q1 = 0 := by decide
        have h20 : basisBits 2 2 q0 = 0 := by decide
        have h21 : basisBits 2 2 q1 = 1 := by decide
        have h30 : basisBits 2 3 q0 = 1 := by decide
        have h31 : basisBits 2 3 q1 = 1 := by decide
        intro x; fin_cases x <;> simp [h00, h01, h10, h11, h20, h21, h30, h31]
      have hγ := h ((basisBits 2).symm γ)
      rw [Equiv.apply_symm_apply] at hγ
      simpa only [mul_one, one_mul] using hγ
    · simp [Pi.single_eq_of_ne hi]
  have hsymm : ∀ x y : ZMod 2, (basisBits 2).symm (fun j : Fin 2 ↦ if j = 0 then x else y) =
      ⟨x.val + 2 * y.val, by have := x.val_lt; have := y.val_lt; omega⟩ := by
    intro x y; apply (basisBits 2).injective; rw [Equiv.apply_symm_apply]
    funext k
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
      fin_cases k <;> decide
  have hRHS : ∀ (a b : ZMod 2), (givens2Unitary α).1 *ᵥ
      ket (fun j : Fin 2 ↦ if j = 0 then a else b) =
      match a, b with
      | 0, 0 => ket (fun j : Fin 2 ↦ if j = 0 then 0 else 0)
      | 1, 0 => (Real.cos α : ℂ) • ket (fun j : Fin 2 ↦ if j = 0 then 1 else 0) +
                (Real.sin α : ℂ) • ket (fun j : Fin 2 ↦ if j = 0 then 0 else 1)
      | 0, 1 => (-(Real.sin α : ℂ)) • ket (fun j : Fin 2 ↦ if j = 0 then 1 else 0) +
                (Real.cos α : ℂ) • ket (fun j : Fin 2 ↦ if j = 0 then 0 else 1)
      | 1, 1 => ket (fun j : Fin 2 ↦ if j = 0 then 1 else 1) := by
    intro a b
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> (
      funext i; fin_cases i <;>
        simp [givens2Unitary, ket, basisState, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Pi.single_apply, hsymm, ZMod.val_zero, ZMod.val_one,
          show (basisBits 2).symm (fun _ : Fin 2 ↦ (0 : ZMod 2)) = 0 by decide,
          show (basisBits 2).symm (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 3 by decide])
  have hβ : β = fun j : Fin 2 ↦ if j = 0 then β 0 else β 1 := by
    funext j; fin_cases j <;> simp
  rw [hβ]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, cPre, cPost, eval_seq_mulVec,
    ket_CNOT, ket_S, ket_H, Matrix.mulVec_add, Matrix.mulVec_smul, hdiag, ket_sDagCirc,
    smul_add, smul_smul, hsq2]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hinv2 : ((√2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h10 : (Real.cos α : ℂ) = (Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α))) / 2 :=
    hcos.symm
  have h01 : (Real.sin α : ℂ) =
      (Complex.exp (Complex.I * α) - Complex.exp (-(Complex.I * α))) / (2 * Complex.I) :=
    hsin.symm
  have hidx_upd : ∀ (g : BitAssignment 2) (j : Wire 2) (x : ZMod 2),
      (basisBits 2).symm (Function.update g j x) =
        ⟨(if j = 0 then x else g 0).val + 2 * (if j = 1 then x else g 1).val,
          by have := (if j = 0 then x else g 0).val_lt
             have := (if j = 1 then x else g 1).val_lt; omega⟩ := by
    intro g j x; apply (basisBits 2).injective; rw [Equiv.apply_symm_apply]
    funext k
    have h0 := bit_cases (g 0); have h1 := bit_cases (g 1); have hx := bit_cases x
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hx with hx | hx <;>
      fin_cases j <;> fin_cases k <;>
      simp [Function.update, h0, h1, hx, ZMod.val_zero, ZMod.val_one, basisBits_eq_div_mod] <;>
      rfl
  have h00' : (basisBits 2).symm (fun _ : Fin 2 ↦ (0 : ZMod 2)) = 0 := by decide
  have h11' : (basisBits 2).symm (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 3 := by decide
  have hsq2_ne : (√2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq2_sq : (√2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hinv2' : ((√2 : ℂ)⁻¹) * ((√2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by rw [← sq]; exact hinv2
  rcases bit_cases (β 0) with ha | ha <;> rcases bit_cases (β 1) with hb | hb <;> (
    rw [ha, hb, hRHS]
    funext i; fin_cases i <;>
      simp [ket, basisState, Pi.single_apply, q0, q1, one_add_one_zmod2, ZMod.val_zero, ZMod.val_one,
        hsq2, hinv2, hinv2', h10, h01, hidx_upd, hsymm, h00', h11'] <;>
      (try simp only [show (⟨1 * 3, by decide⟩ : Fin 4) = 3 from rfl,
        show (⟨0 * 3, by decide⟩ : Fin 4) = 0 from rfl, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add]) <;>
      (try field_simp [Complex.I_ne_zero, hsq2_ne]) <;>
      (try simp only [hsq2_sq, Complex.I_sq, hI2, hinv2, hinv2']) <;>
      (try ring) <;>
      (try norm_num))

/-! ## Section 3: Exact `8 * w - 4` `T`, `0`-`TOFF` Catalytic Givens Gate -/

/-- Exact catalytic Givens gate circuit on `(q0, q1)` using `w`-bit angle register `rAng`,
`w`-bit mask register `rMask`, `(w - 1)`-bit adder ancillas `rAnc`, and top `w` bits `rCatTop`
of the phase-gradient catalyst (`8 * w - 4` `T`, `0` `TOFF`, `0` error when `w ≥ 1`). -/
def givensGateDyn {Var : Type} {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n)
      (rAnc : QRegister (w - 1) n),
      q0 ≠ q1 →
      (QRegister.singleton q0).DisjointWires rAng →
      (QRegister.singleton q0).DisjointWires rMask →
      (QRegister.singleton q0).DisjointWires rCatTop →
      (QRegister.singleton q0).DisjointWires rAnc →
      (QRegister.singleton q1).DisjointWires rAng →
      (QRegister.singleton q1).DisjointWires rMask →
      (QRegister.singleton q1).DisjointWires rCatTop →
      (QRegister.singleton q1).DisjointWires rAnc →
      rAng.DisjointWires rMask →
      rAng.DisjointWires rCatTop →
      rAng.DisjointWires rAnc →
      rMask.DisjointWires rCatTop →
      rMask.DisjointWires rAnc →
      rCatTop.DisjointWires rAnc →
      DynamicCircuit Var n
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => .identity
  | b + 1, q0, q1, rAng, rMask, rCatTop, rAnc,
    hq01, h0a, h0m, h0c, h0an, h1a, h1m, h1c, h1an, ham, hac, haan, hmc, hman, hcan =>
    let fan := cnotFanout q1 rMask h1m (2 ^ (b + 1) - 1)
    let phaseCore :=
      .seq (andMaskCompute v q0 rAng rMask h0a h0m ham)
        (.seq (.circuit fan)
          (.seq (gidneyAddWithCarry v b q1 rMask rCatTop rAnc
              h1m h1c h1an hmc hman hcan)
            (.seq (.circuit fan)
              (andMaskUncompute v q0 rAng rMask h0a h0m ham))))
    .seq (.circuit (Circuit.CNOT q1 q0 hq01.symm ;;ᶜ Circuit.S q1 ;;ᶜ Circuit.H q1))
      (.seq phaseCore
        (.circuit (Circuit.H q1 ;;ᶜ sDagCirc q1 ;;ᶜ Circuit.CNOT q1 q0 hq01.symm)))

theorem count_T_givensGateDyn {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan :
    (givensGateDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
      hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan).count
      PrimitiveGate.T = 8 * w - 4 := by
  cases w with
  | zero => simp [givensGateDyn]
  | succ b =>
    unfold givensGateDyn
    simp only [DynamicCircuit.count, Circuit.count_seq,
      count_cnotFanout q1 rMask h1m _ PrimitiveGate.T (fun _ _ _ ↦ by simp),
      count_sDagCirc q1 PrimitiveGate.T (fun _ ↦ by simp) (fun _ ↦ by simp),
      count_T_andMaskCompute, count_T_andMaskUncompute, count_T_gidneyAddWithCarry]
    simp; omega

theorem count_TOFF_givensGateDyn {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan :
    (givensGateDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
      hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan).count
      PrimitiveGate.TOFF = 0 := by
  cases w with
  | zero => simp [givensGateDyn]
  | succ b =>
    unfold givensGateDyn
    simp only [DynamicCircuit.count, Circuit.count_seq,
      count_cnotFanout q1 rMask h1m _ PrimitiveGate.TOFF (fun _ _ _ ↦ by simp),
      count_sDagCirc q1 PrimitiveGate.TOFF (fun _ ↦ by simp) (fun _ ↦ by simp),
      count_TOFF_andMaskCompute, count_TOFF_andMaskUncompute, count_TOFF_gidneyAddWithCarry]
    simp

/-- Exact 4-case arithmetic identity behind our `8 * w - 4` `T` catalytic Givens gate:
adding `(if q1 = 1 then (2^w - 1) ^^^ (if q0 = 1 then k else 0) else (if q0 = 1 then k else 0)) + q1`
modulo `2^w` yields `0` when `q0 = 0`, `+k` when `(q0, q1) = (1, 0)`, and `-k ≡ 2^w - k` when
`(q0, q1) = (1, 1)`! -/
theorem givens_add_identity (w k : ℕ) (hk : k < 2 ^ w) (q0 q1 : ZMod 2) :
    ((if q1 = 1 then (2 ^ w - 1) - (if q0 = 1 then k else 0)
      else (if q0 = 1 then k else 0)) + q1.val) % 2 ^ w =
    if q0 = 0 then 0 else if q1 = 0 then k else (2 ^ w - k) % 2 ^ w := by
  have hpos : 0 < 2 ^ w := by positivity
  rcases bit_cases q0 with h0 | h0 <;> rcases bit_cases q1 with h1 | h1 <;>
    simp only [h0, h1, ZMod.val_zero, ZMod.val_one, one_ne_zero, zero_ne_one, ↓reduceIte,
      Nat.sub_zero, add_zero]
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show 2 ^ w - 1 + 1 = 2 ^ w by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt hk
  · congr 1; omega

end QuantumComputation.THC