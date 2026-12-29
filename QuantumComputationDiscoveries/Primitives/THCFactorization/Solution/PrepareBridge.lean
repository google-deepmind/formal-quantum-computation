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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareAlias
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareTop
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectCat

/-!
# Exact Zero-Error Block-Encoding Bridge (`PREPARE† · SELECT · PREPARE`)

Connects `PrepareTop.thcPrepareUnitary`, `SelectFinal.thcSelectUnitary`,
`FermionDeinterleave.deinterleaved_givensSweep_conj_Z0_up`/`_down`, and
`PrepareAlias.thc_flat_alias_lcu_exact` to prove exact (`εSynth = 0`) qubitized block encoding:
$$\langle 0 | W_{\text{sys}}^\dagger U_P^\dagger U_S U_P W_{\text{sys}} | 0 \rangle
  = \frac{H_{\text{THC}} - c \cdot I}{\alpha}$$
for all `N ≥ 1`, `d = N + M*(M+1)/2 ≥ 2`, `beth ≥ 1`, `lamRep > 0`, with
`α = lamRep / thcAAProb N M beth` and
`c = c_0 - lamRep * (1 - thcAAProb N M beth) / thcAAProb N M beth`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit QuantumComputation.Specs
open scoped Matrix Real

/-! ## Section 1: Exact `Z_0` & Deinterleaved Single-Orbital Reflection Identity -/

private def spinSwapFunB (N : ℕ) (β : BitAssignment (2 * N)) : BitAssignment (2 * N) := fun q ↦
  if hq : q.val < N then β ⟨N + q.val, by omega⟩
  else if hq2 : N ≤ q.val ∧ q.val < N + N then β ⟨q.val - N, by omega⟩
  else β q

private theorem spinSwapFunB_invol (N : ℕ) (β : BitAssignment (2 * N)) :
    spinSwapFunB N (spinSwapFunB N β) = β := by
  funext q; dsimp only [spinSwapFunB]
  by_cases hq : q.val < N
  · rw [dif_pos hq, dif_neg (show ¬(N + q.val < N) by omega),
      dif_pos (show N ≤ N + q.val ∧ N + q.val < N + N by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  · by_cases hq2 : N ≤ q.val ∧ q.val < N + N
    · rw [dif_neg hq, dif_pos hq2, dif_pos (show q.val - N < N by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [dif_neg hq, dif_neg hq2, dif_neg hq, dif_neg hq2]

private theorem spinSwapCirc_eq_bitPermB (N : ℕ) :
    (spinSwapCirc N N le_rfl).eval =
      bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩ := by
  apply Subtype.ext; apply matrix_ext_ket; intro β
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (2 * N))
    ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩ β
  rw [QRegister.whole_embedUnitary] at h
  have hw : writeReg β (QRegister.whole (2 * N))
      (spinSwapFunB N fun j ↦ β (QRegister.whole (2 * N) j)) = spinSwapFunB N β :=
    funext fun i ↦ writeReg_apply_reg ..
  have h' : (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1 *ᵥ ket β =
      ket (writeReg β (QRegister.whole (2 * N)) (spinSwapFunB N fun j ↦ β (QRegister.whole (2 * N) j))) := h
  rw [h', hw, ket_spinSwapCirc]; rfl

private theorem basisBits1_zero : basisBits 1 0 0 = 0 := by
  apply ZMod.val_injective 2
  rw [basisBits_eq_div_mod]; simp

private theorem basisBits1_one : basisBits 1 1 0 = 1 := by
  apply ZMod.val_injective 2
  rw [basisBits_eq_div_mod]; decide

private theorem zmod2_val_one : (1 : ZMod 2).val = 1 := by decide

private theorem embed_Z0_ket {N : ℕ} (hN : 0 < N) (γ : BitAssignment (2 * N)) :
    ((QRegister.singleton (⟨0, by omega⟩ : Wire (2 * N))).embedUnitary
      (Circuit.Z (0 : Wire 1)).eval).1 *ᵥ ket γ =
    ((-1 : ℂ) ^ (γ ⟨0, by omega⟩).val) • ket γ := by
  let w0 : Wire (2 * N) := ⟨0, by omega⟩
  have hZ1 : (Circuit.Z (0 : Wire 1)).eval.1 = Qubit.Z := by
    rw [Circuit.Z, Circuit.eval_gate, QRegister.embedUnitary_val]
    have hw : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by
      ext i; fin_cases i; rfl
    rw [hw, QRegister.whole_embedMatrix]; rfl
  rw [QRegister.embedUnitary_val, hZ1, embedMatrix_mulVec_ket]
  change (∑ l : Fin 2, _ • ket _) = _
  rw [Fin.sum_univ_two]
  have hw0 : ∀ (l : Fin 2), basisBits 1 l 0 = γ w0 →
      writeReg γ (QRegister.singleton w0) (basisBits 1 l) = γ := fun l hl ↦ funext fun q ↦ by
    by_cases hq : q = w0
    · rw [hq]; exact (writeReg_apply_reg γ (QRegister.singleton w0) _ 0).trans hl
    · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨a, ha⟩; fin_cases a; exact hq ha.symm)
  rcases bit_cases (γ w0) with hb | hb
  · have hloc : localIdx (QRegister.singleton w0) γ = 0 := by
      apply (basisBits 1).injective; funext i; fin_cases i
      dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
      change γ w0 = basisBits 1 0 0; rw [basisBits1_zero]; exact hb
    dsimp only [w0] at hloc hw0 hb
    rw [hloc, hw0 0 (by rw [basisBits1_zero, hb])]
    simp [Qubit.Z, hb]
  · have hloc : localIdx (QRegister.singleton w0) γ = 1 := by
      apply (basisBits 1).injective; funext i; fin_cases i
      dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
      change γ w0 = basisBits 1 1 0; rw [basisBits1_one]; exact hb
    dsimp only [w0] at hloc hw0 hb
    rw [hloc, hw0 1 (by rw [basisBits1_one, hb])]
    simp [Qubit.Z, hb, zmod2_val_one]

theorem embed_Z0_eq_jw {N : ℕ} (hN : 0 < N) :
    ((QRegister.singleton (⟨0, by omega⟩ : Wire (2 * N))).embedUnitary
      (Circuit.Z (0 : Wire 1)).eval).1 =
    1 - (2 : ℂ) • ((jwAnnihilate (2 * N) ⟨0, by omega⟩)ᴴ *
      jwAnnihilate (2 * N) ⟨0, by omega⟩) := by
  let w0 : Wire (2 * N) := ⟨0, by omega⟩
  have ha0 : jwAnnihilate (2 * N) w0 =
      (QRegister.singleton w0).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) := by
    unfold jwAnnihilate
    have hempty : Finset.univ.filter (fun q : Fin (2 * N) ↦ q < w0) = ∅ := by
      ext q; simp [w0, Fin.lt_def]
    simp [hempty]
  apply matrix_ext_ket; intro γ
  rw [embed_Z0_ket hN γ, ha0, ← QRegister.embedMatrix_conjTranspose,
    ← QRegister.embedMatrix_mul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    embedMatrix_mulVec_ket]
  change _ = ket γ - (2 : ℂ) • ∑ l : Fin 2, _ • ket _
  rw [Fin.sum_univ_two]
  have hw0 : ∀ (l : Fin 2), basisBits 1 l 0 = γ w0 →
      writeReg γ (QRegister.singleton w0) (basisBits 1 l) = γ := fun l hl ↦ funext fun q ↦ by
    by_cases hq : q = w0
    · rw [hq]; exact (writeReg_apply_reg γ (QRegister.singleton w0) _ 0).trans hl
    · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨a, ha⟩; fin_cases a; exact hq ha.symm)
  rcases bit_cases (γ w0) with hb | hb
  · have hloc : localIdx (QRegister.singleton w0) γ = 0 := by
      apply (basisBits 1).injective; funext i; fin_cases i
      dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
      change γ w0 = basisBits 1 0 0; rw [basisBits1_zero]; exact hb
    dsimp only [w0] at hloc hw0 hb
    rw [hloc, hb]
    simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  · have hloc : localIdx (QRegister.singleton w0) γ = 1 := by
      apply (basisBits 1).injective; funext i; fin_cases i
      dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
      change γ w0 = basisBits 1 1 0; rw [basisBits1_one]; exact hb
    dsimp only [w0] at hloc hw0 hb
    rw [hloc, hw0 1 (by rw [basisBits1_one, hb]), hb]
    simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, zmod2_val_one]
    module

/-- Combined Givens-leaf integer angle lookup table (`1`-body followed by `2`-body). -/
def thcAngFn {N M : ℕ} (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ)
    (idx q : ℕ) : ℤ :=
  if hq : q < N then
    if h1 : idx < N then k1 ⟨idx, h1⟩ ⟨q, hq⟩
    else if h2 : idx < N + M then k2 ⟨idx - N, by omega⟩ ⟨q, hq⟩
    else 0
  else 0

theorem givensSweep_angFn_eq {N M : ℕ} (hN : 0 < N) (beth : ℕ) (hbeth : 1 ≤ beth)
    (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ) (idx : ℕ) (hidx : idx < N + M) :
    let k := if h1 : idx < N then k1 ⟨idx, h1⟩ else k2 ⟨idx - N, by omega⟩
    givensSweepUnitary (k := 2 * N)
      (fun q ↦ 2 * π * (thcAngFn k1 k2 idx q : ℝ) / (2 ^ (beth - 1) : ℝ))
      (N - 1) (by omega) =
    givensSweepUnitary (k := 2 * N)
      (fun q ↦ if h : q < N then 2 * (2 * π * (k ⟨q, h⟩ : ℝ) / (2 ^ beth : ℝ)) else 0)
      (N - 1) (by omega) := by
  intro k
  congr 1; funext q
  unfold thcAngFn
  have hpow : (2 ^ beth : ℝ) = 2 * (2 ^ (beth - 1) : ℝ) := by
    have hb : beth = (beth - 1) + 1 := by omega
    conv_lhs => rw [hb, pow_succ, mul_comm]
  by_cases hq : q < N
  · rw [dif_pos hq, dif_pos hq]
    by_cases h1 : idx < N
    · rw [dif_pos h1]; dsimp only [k]; rw [dif_pos h1, hpow]; field_simp
    · rw [dif_neg h1, dif_pos hidx]; dsimp only [k]; rw [dif_neg h1, hpow]; field_simp
  · rw [dif_neg hq, dif_neg hq]; simp

/-- Deinterleaved orbital reflection matrix `S^{σ} · V(idx) · Z_0 · V(idx)ᴴ · S^{σ}` on `2*N` qubits. -/
noncomputable def deintOrbReflMat {N M : ℕ} (hN : 0 < N) (beth : ℕ)
    (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ) (idx : ℕ) (σ : ZMod 2) :
    Operator (2 ^ (2 * N)) :=
  let V := givensSweepUnitary (k := 2 * N)
    (fun q ↦ 2 * π * (thcAngFn k1 k2 idx q : ℝ) / (2 ^ (beth - 1) : ℝ))
    (N - 1) (by omega)
  let Z0 := (QRegister.singleton (⟨0, by omega⟩ : Wire (2 * N))).embedUnitary
    (Circuit.Z (0 : Wire 1)).eval
  let S := if σ = 1 then (spinSwapCirc N N le_rfl).eval else 1
  S.1 * (V.1 * (Z0.1 * (V.1ᴴ * S.1ᴴ)))

theorem deintOrbReflMat_conj_eq {N M : ℕ} (hN : 0 < N) (beth : ℕ) (hbeth : 1 ≤ beth)
    (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ) (idx : ℕ) (hidx : idx < N + M)
    (σ : ZMod 2) :
    let W := (fDeinterleave N N le_rfl).eval
    let k := if h1 : idx < N then k1 ⟨idx, h1⟩ else k2 ⟨idx - N, by omega⟩
    let σf : Fin 2 := if σ = 1 then 1 else 0
    W.1ᴴ * deintOrbReflMat hN beth k1 k2 idx σ * W.1 =
      orbitalReflection N (givensLeaf beth k) σf := by
  intro W k σf
  haveI : NeZero N := ⟨by omega⟩
  unfold deintOrbReflMat; dsimp only
  rw [givensSweep_angFn_eq hN beth hbeth k1 k2 idx hidx, embed_Z0_eq_jw hN]
  rcases bit_cases σ with h0 | h1
  · have hσ : σ ≠ 1 := by rw [h0]; decide
    simp only [hσ, ↓reduceIte, Submonoid.coe_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
    have h := deinterleaved_givensSweep_conj_Z0_up beth k
    dsimp only at h
    simpa [σf, hσ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h
  · simp only [h1, ↓reduceIte]
    have h := deinterleaved_givensSweep_conj_Z0_down beth k
    dsimp only at h
    simpa [σf, h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h

theorem deintOrbReflMat_conj_eq_symm {N M : ℕ} (hN : 0 < N) (beth : ℕ) (hbeth : 1 ≤ beth)
    (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ) (idx : ℕ) (hidx : idx < N + M)
    (σ : ZMod 2) :
    let W := (fDeinterleave N N le_rfl).eval
    let k := if h1 : idx < N then k1 ⟨idx, h1⟩ else k2 ⟨idx - N, by omega⟩
    let σf : Fin 2 := if σ = 1 then 1 else 0
    deintOrbReflMat hN beth k1 k2 idx σ =
      W.1 * orbitalReflection N (givensLeaf beth k) σf * W.1ᴴ := by
  intro W k σf
  have hWW : W.1 * W.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using W.2.2
  have h := deintOrbReflMat_conj_eq hN beth hbeth k1 k2 idx hidx σ
  dsimp only at h
  rw [← h]
  calc deintOrbReflMat hN beth k1 k2 idx σ
      = (W.1 * W.1ᴴ) * deintOrbReflMat hN beth k1 k2 idx σ * (W.1 * W.1ᴴ) := by
          rw [hWW, Matrix.one_mul, Matrix.mul_one]
    _ = W.1 * (W.1ᴴ * deintOrbReflMat hN beth k1 k2 idx σ * W.1) * W.1ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

/-! ## Section 2: Action of `orbitalReflectOnBody` and `thcSelectUnitary` on Basis States -/

/-- Exact body state `(rMu, rNu, rSigma, rTau, rSw)` with system state `x`. -/
def mkBodyBits (N bS : ℕ) (x : BitAssignment (2 * N)) (mu nu : ℕ) (sig tau sw : ZMod 2) :
    BitAssignment (2 * N + (bS + bS) + 2 + 1) :=
  fun q ↦
    if h : q.val < 2 * N then x ⟨q.val, h⟩
    else if q.val < 2 * N + bS then ((mu.testBit (q.val - 2 * N)).toNat : ZMod 2)
    else if q.val < 2 * N + 2 * bS then ((nu.testBit (q.val - (2 * N + bS))).toNat : ZMod 2)
    else if q.val = 2 * N + 2 * bS then sig
    else if q.val = 2 * N + 2 * bS + 1 then tau
    else sw

theorem mkBodyBits_swap (N bS : ℕ) (x : BitAssignment (2 * N)) (mu nu : ℕ) (sig tau sw : ZMod 2) :
    thcPairSwapFun N bS (mkBodyBits N bS x mu nu sig tau sw) =
      mkBodyBits N bS x nu mu tau sig (sw + 1) := by
  funext q; have hq := q.isLt
  unfold thcPairSwapFun mkBodyBits
  by_cases h1 : q.val < 2 * N
  · simp [h1]
  · by_cases h2 : q.val < 2 * N + bS
    · simp [h1, h2, show ¬(q.val + bS < 2 * N) by omega,
        show ¬(q.val + bS < 2 * N + bS) by omega,
        show q.val + bS < 2 * N + 2 * bS by omega,
        show q.val + bS - (2 * N + bS) = q.val - 2 * N by omega]
    · by_cases h3 : q.val < 2 * N + 2 * bS
      · simp [h1, h2, h3, show ¬(q.val - bS < 2 * N) by omega,
          show q.val - bS < 2 * N + bS by omega,
          show q.val - bS - 2 * N = q.val - (2 * N + bS) by omega]
      · by_cases h4 : q.val = 2 * N + 2 * bS
        · have h1' : ¬(2 * N + 2 * bS < 2 * N) := by omega
          have h2' : ¬(2 * N + 2 * bS < 2 * N + bS) := by omega
          have h3' : ¬(2 * N + 2 * bS < 2 * N + 2 * bS) := by omega
          have h1p : ¬(2 * N + 2 * bS + 1 < 2 * N) := by omega
          have h2p : ¬(2 * N + 2 * bS + 1 < 2 * N + bS) := by omega
          have h3p : ¬(2 * N + 2 * bS + 1 < 2 * N + 2 * bS) := by omega
          simp [h4, h1', h2', h3', h1p, h2p, h3p]
        · by_cases h5 : q.val = 2 * N + 2 * bS + 1
          · have h1' : ¬(2 * N + 2 * bS < 2 * N) := by omega
            have h2' : ¬(2 * N + 2 * bS < 2 * N + bS) := by omega
            have h3' : ¬(2 * N + 2 * bS < 2 * N + 2 * bS) := by omega
            have h1p : ¬(2 * N + 2 * bS + 1 < 2 * N) := by omega
            have h2p : ¬(2 * N + 2 * bS + 1 < 2 * N + bS) := by omega
            have h3p : ¬(2 * N + 2 * bS + 1 < 2 * N + 2 * bS) := by omega
            simp [h5, h1', h2', h3', h1p, h2p, h3p]
          · simp [h1, h2, h3, h4, h5]

private theorem testBit_eq_basisBits {b : ℕ} {x : ℕ} (hx : x < 2 ^ b) (i : Fin b) :
    ((x.testBit i.val).toNat : ZMod 2) = basisBits b ⟨x, hx⟩ i := by
  apply ZMod.val_injective 2
  rw [basisBits_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
  cases Nat.mod_two_eq_zero_or_one (x / 2 ^ i.val) with
  | inl h0 => simp [h0]
  | inr h1 => simp [h1, zmod2_val_one]

private theorem bitsVal_testBit_lt {b x : ℕ} (hx : x < 2 ^ b) :
    bitsVal (fun i : Fin b ↦ ((x.testBit i.val).toNat : ZMod 2)) = x := by
  have hfn : (fun i : Fin b ↦ ((x.testBit i.val).toNat : ZMod 2)) = basisBits b ⟨x, hx⟩ :=
    funext (testBit_eq_basisBits hx)
  rw [hfn, bitsVal_basisBits]

/-- Exact ket action of `orbitalReflectOnBody` on `mkBodyBits`: applies `deintOrbReflMat` on `rSys`
and leaves `(rMu, rNu, rSigma, rTau, rSw)` completely intact! -/
theorem orbitalReflectOnBody_apply_ket {N M : ℕ} (hN : 0 < N) (beth : ℕ)
    (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ)
    (x : BitAssignment (2 * N)) (mu nu : ℕ) (hmu : mu < N + M) (sig tau sw : ZMod 2) :
    let bS := thcBSel N M
    let K := thcKSel N M
    let w := thcWAng beth
    let rSysB : QRegister (2 * N) (2 * N + (bS + bS) + 2 + 1) := QRegister.block 0 (2 * N) (by omega)
    (orbitalReflectOnBody hN w bS K (thcAngFn k1 k2)).1 *ᵥ ket (mkBodyBits N bS x mu nu sig tau sw) =
      ∑ x' : BitAssignment (2 * N),
        (deintOrbReflMat hN beth k1 k2 mu sig) ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x) •
          ket (mkBodyBits N bS x' mu nu sig tau sw) := by
  intro bS K w rSysB
  have hmu_pow : mu < 2 ^ bS := lt_of_lt_of_le hmu (Nat.le_pow_clog (by decide) K)
  let m := 2 * N + (bS + bS) + 2 + 1
  let rOrb : QRegister (2 * N + (1 + bS)) m :=
    { wires := ⟨fun idx ↦
        if idx.val < 2 * N then ⟨idx.val, by omega⟩
        else if idx.val = 2 * N then ⟨2 * N + (bS + bS), by omega⟩
        else ⟨idx.val - 1, by omega⟩,
        by
          intro a b hab
          have hv := congrArg Fin.val hab; dsimp at hv
          have ha := a.isLt; have hb := b.isLt
          split_ifs at hv <;> apply Fin.ext <;> simp only at hv <;> omega⟩ }
  let rS : QRegister (1 + 2 * N) m :=
    { wires := ⟨fun idx ↦
        if idx.val = 0 then ⟨2 * N + (bS + bS), by omega⟩
        else ⟨idx.val - 1, by omega⟩,
        by
          intro a b hab
          have hv := congrArg Fin.val hab; dsimp at hv
          have ha := a.isLt; have hb := b.isLt
          split_ifs at hv <;> apply Fin.ext <;> simp only at hv <;> omega⟩ }
  let rZ : QRegister 1 m := QRegister.singleton ⟨0, by omega⟩
  have hrOrb_val : ∀ idx : Fin (2 * N + (1 + bS)),
      (rOrb idx).val =
        if idx.val < 2 * N then idx.val
        else if idx.val = 2 * N then 2 * N + (bS + bS)
        else idx.val - 1 := fun idx ↦ by
    change (if idx.val < 2 * N then (⟨idx.val, _⟩ : Fin m)
      else if idx.val = 2 * N then ⟨2 * N + (bS + bS), _⟩ else ⟨idx.val - 1, _⟩).val = _
    split_ifs <;> rfl
  have hrS_val : ∀ idx : Fin (1 + 2 * N),
      (rS idx).val = if idx.val = 0 then 2 * N + (bS + bS) else idx.val - 1 := fun idx ↦ by
    change (if idx.val = 0 then (⟨2 * N + (bS + bS), _⟩ : Fin m) else ⟨idx.val - 1, _⟩).val = _
    split_ifs <;> rfl
  let Vm := givensSweepUnitary (k := 2 * N)
    (fun q ↦ 2 * π * (thcAngFn k1 k2 mu q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
  let Z0 := (QRegister.singleton (⟨0, by omega⟩ : Wire (2 * N))).embedUnitary
    (Circuit.Z (0 : Wire 1)).eval
  let Sm : Unitary (2 ^ (2 * N)) := if sig = 1 then (spinSwapCirc N N le_rfl).eval else 1
  -- Helper: action of `rS.embedUnitary (spinSwapCondUnitary N)` on `mkBodyBits y mu nu sig tau sw`
  have hS_act : ∀ y : BitAssignment (2 * N),
      (rS.embedUnitary (spinSwapCondUnitary N)).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
      ∑ y' : BitAssignment (2 * N),
        Sm.1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) •
          ket (mkBodyBits N bS y' mu nu sig tau sw) := fun y ↦ by
    have hperm : (rS.embedUnitary (spinSwapCondUnitary N)).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
        ket (mkBodyBits N bS (if sig = 1 then spinSwapFunB N y else y) mu nu sig tau sw) := by
      rw [show spinSwapCondUnitary N = bitPermUnitary
        ⟨spinSwapCondFun N, spinSwapCondFun N, spinSwapCondFun_inv N, spinSwapCondFun_inv N⟩ from rfl,
        embedUnitary_bitPermUnitary_mulVec_ket]
      congr 1; funext q; have hq := q.isLt
      have hr0_eq : rS 0 = ⟨2 * N + (bS + bS), by omega⟩ := Fin.ext (by rw [hrS_val]; simp)
      have hr_succ : ∀ j : ℕ, (hj : j < 2 * N) → rS ⟨j + 1, by omega⟩ = ⟨j, by omega⟩ := fun j hj ↦
        Fin.ext (by rw [hrS_val]; simp)
      by_cases h1 : q.val < 2 * N
      · have hmem : q = rS ⟨q.val + 1, by omega⟩ := (hr_succ q.val h1).symm
        rw [hmem, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
        have hr0 : mkBodyBits N bS y mu nu sig tau sw (rS 0) = sig := by
          rw [hr0_eq]; unfold mkBodyBits
          dsimp only
          rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hpos_val : ∀ k : ℕ, (hk : k < 2 * N) →
            mkBodyBits N bS y mu nu sig tau sw (rS ⟨k + 1, by omega⟩) = y ⟨k, hk⟩ := fun k hk ↦ by
          rw [hr_succ k hk]; simp [mkBodyBits, hk]
        simp only [hr0]
        by_cases hsig : sig = 1
        · have hq0 : q.val + 1 ≠ 0 := by omega
          rw [if_pos hsig, dif_neg hq0]; dsimp only [spinSwapFunB]
          rw [hr_succ q.val h1]
          simp only [mkBodyBits, h1, ↓reduceDIte, hsig, ↓reduceIte]
          by_cases hqN : q.val < N
          · rw [dif_pos (by omega)]
            have hidx_eq : (⟨1 + N + (q.val + 1 - 1), by omega⟩ : Fin (1 + 2 * N)) =
                ⟨(N + q.val) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx_eq, hr_succ (N + q.val) (by omega)]
            dsimp only; rw [dif_pos (by omega)]
            unfold spinSwapFunB; dsimp only; rw [dif_pos hqN]
          · rw [dif_neg (by omega)]
            have hidx_eq : (⟨1 + (q.val + 1 - 1 - N), by omega⟩ : Fin (1 + 2 * N)) =
                ⟨(q.val - N) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx_eq, hr_succ (q.val - N) (by omega)]
            dsimp only; rw [dif_pos (by omega)]
            unfold spinSwapFunB; dsimp only; rw [dif_neg hqN, dif_pos (by omega)]
        · rw [if_neg hsig, hr_succ q.val h1]; simp [mkBodyBits, h1, hsig]
      · by_cases hsigq : q.val = 2 * N + 2 * bS
        · have hmem : q = rS 0 := Fin.ext (by rw [hrS_val]; simp [hsigq]; omega)
          rw [hmem, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, spinSwapCondFun]
          split_ifs <;> simp [hr0_eq, mkBodyBits, show 2 * N + (bS + bS) = 2 * N + 2 * bS by omega]
        · rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨i, hi⟩ ↦ by
            have hv := congrArg Fin.val hi; rw [hrS_val] at hv; have := i.isLt
            split_ifs at hv <;> omega)]
          simp [mkBodyBits, h1]
    rw [hperm]
    by_cases hsig : sig = 1
    · simp only [Sm, hsig, ↓reduceIte, spinSwapCirc_eq_bitPermB N]
      have hs := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (2 * N))
        ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩ y
      rw [QRegister.whole_embedUnitary] at hs
      have hw : writeReg y (QRegister.whole (2 * N)) (spinSwapFunB N fun j ↦ y (QRegister.whole (2 * N) j)) =
          spinSwapFunB N y := funext fun i ↦ writeReg_apply_reg ..
      have hs' : (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1 *ᵥ ket y =
          ket (writeReg y (QRegister.whole (2 * N)) (spinSwapFunB N fun j ↦ y (QRegister.whole (2 * N) j))) := hs
      rw [hw] at hs'
      rw [Finset.sum_eq_single (spinSwapFunB N y)]
      · have he : (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1
            ((basisBits (2 * N)).symm (spinSwapFunB N y)) ((basisBits (2 * N)).symm y) = 1 := by
          have := congrFun hs' ((basisBits (2 * N)).symm (spinSwapFunB N y))
          simpa [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply] using this
        simp [he]
      · intro y' _ hy'
        have := congrFun hs' ((basisBits (2 * N)).symm y')
        have hne : (basisBits (2 * N)).symm y' ≠ (basisBits (2 * N)).symm (spinSwapFunB N y) :=
          fun h ↦ hy' ((basisBits (2 * N)).symm.injective h)
        simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply, hne] at this
        simp [this]
      · simp
    · simp only [Sm, hsig, ↓reduceIte, Submonoid.coe_one]
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'
        have hne : (basisBits (2 * N)).symm y' ≠ (basisBits (2 * N)).symm y :=
          fun h ↦ hy' ((basisBits (2 * N)).symm.injective h)
        simp [Matrix.one_apply, hne]
      · simp
  -- Helper: action of `rOrb.embedUnitary V_inner` (and `star`) on `mkBodyBits y mu nu sig tau sw`
  let V_inner : Unitary (2 ^ (2 * N + (1 + bS))) :=
    blockDiagUnitary fun sa : BitAssignment (1 + bS) ↦
      let idx := unaryIterEffIdx bS 0 K fun j ↦ sa (Fin.natAdd 1 j)
      givensSweepUnitary (k := 2 * N) (fun q ↦ 2 * π * (thcAngFn k1 k2 idx q : ℝ) / (2 ^ w : ℝ))
        (N - 1) (by omega)
  have hV_act : ∀ (inv : Bool) (y : BitAssignment (2 * N)),
      (rOrb.embedUnitary (if inv then star V_inner else V_inner)).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
      ∑ y' : BitAssignment (2 * N),
        (if inv then Vm.1ᴴ else Vm.1) ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) •
          ket (mkBodyBits N bS y' mu nu sig tau sw) := fun inv y ↦ by
    let Ublk : Unitary (2 ^ (2 * N)) := if inv then star Vm else Vm
    have hV_eq : (if inv then star V_inner else V_inner) =
        blockDiagUnitary (fun sa : BitAssignment (1 + bS) ↦
          let idx := unaryIterEffIdx bS 0 K fun j ↦ sa (Fin.natAdd 1 j)
          let Ui := givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (thcAngFn k1 k2 idx q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
          if inv then star Ui else Ui) := by
      cases inv
      · rfl
      · simp only [↓reduceIte, V_inner]; exact Subtype.ext (blockDiagUnitary_conjTranspose _)
    rw [hV_eq]
    have hbd : (rOrb.embedUnitary (blockDiagUnitary fun sa : BitAssignment (1 + bS) ↦
          let idx := unaryIterEffIdx bS 0 K fun j ↦ sa (Fin.natAdd 1 j)
          let Ui := givensSweepUnitary (k := 2 * N)
            (fun q ↦ 2 * π * (thcAngFn k1 k2 idx q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
          if inv then star Ui else Ui)).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
        ((regComp rOrb (QRegister.block 0 (2 * N) (by omega))).embedUnitary Ublk).1 *ᵥ
          ket (mkBodyBits N bS y mu nu sig tau sw) := by
      rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket,
        QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
      have hidx : unaryIterEffIdx bS 0 K (fun j : Fin bS ↦
          mkBodyBits N bS y mu nu sig tau sw (rOrb (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) = mu := by
        have hbits : (fun j : Fin bS ↦
            mkBodyBits N bS y mu nu sig tau sw (rOrb (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) =
            fun j : Fin bS ↦ ((mu.testBit j.val).toNat : ZMod 2) := funext fun j ↦ by
          have hr : rOrb (Fin.natAdd (2 * N) (Fin.natAdd 1 j)) = ⟨2 * N + j.val, by omega⟩ :=
            Fin.ext (by
              rw [hrOrb_val]
              simp only [Fin.val_natAdd]
              rw [if_neg (by omega), if_neg (by omega)]
              omega)
          rw [hr]; simp [mkBodyBits, show ¬(2 * N + j.val < 2 * N) by omega,
            show 2 * N + j.val < 2 * N + bS by omega]
        rw [hbits, unaryIterEffIdx_eq_of_lt bS 0 K _ (by rw [bitsVal_testBit_lt hmu_pow]; exact hmu),
          bitsVal_testBit_lt hmu_pow, zero_add]
      let e : Fin (2 ^ (2 * N)) × Fin (2 ^ (1 + bS)) ≃ Fin (2 ^ (2 * N + (1 + bS))) :=
        ((Equiv.prodCongr (basisBits (2 * N)) (basisBits (1 + bS))).trans
          { toFun := fun p ↦ Fin.addCases p.1 p.2
            invFun := fun g ↦ (fun i ↦ g (Fin.castAdd (1 + bS) i), fun j ↦ g (Fin.natAdd (2 * N) j))
            left_inv := fun ⟨a, b⟩ ↦ Prod.ext
              (funext fun i ↦ by dsimp only; exact Fin.addCases_left ..)
              (funext fun j ↦ by dsimp only; exact Fin.addCases_right ..)
            right_inv := fun g ↦ funext fun x ↦
              Fin.addCases (fun i ↦ Fin.addCases_left ..) (fun j ↦ Fin.addCases_right ..) x }).trans
          (basisBits (2 * N + (1 + bS))).symm
      let s0 : BitAssignment (1 + bS) := fun j ↦ mkBodyBits N bS y mu nu sig tau sw (rOrb (Fin.natAdd (2 * N) j))
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Finset.sum_eq_single ((basisBits (1 + bS)).symm s0)]
      · have hhi : (fun j ↦ basisBits (2 * N + (1 + bS)) (e (l', (basisBits (1 + bS)).symm s0)) (Fin.natAdd (2 * N) j)) = s0 := by
          dsimp only [e, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; funext j
          change Fin.addCases _ _ (Fin.natAdd (2 * N) j) = s0 j
          rw [Fin.addCases_right]; exact congrFun (Equiv.apply_symm_apply (basisBits (1 + bS)) s0) j
        have hlo : (fun i ↦ basisBits (2 * N + (1 + bS)) (e (l', (basisBits (1 + bS)).symm s0)) (Fin.castAdd (1 + bS) i)) =
            basisBits (2 * N) l' := by
          dsimp only [e, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; funext i
          change Fin.addCases _ _ (Fin.castAdd (1 + bS) i) = basisBits (2 * N) l' i
          rw [Fin.addCases_left]; rfl
        have hmat : (blockDiagUnitary fun sa : BitAssignment (1 + bS) ↦
            let idx := unaryIterEffIdx bS 0 K fun j ↦ sa (Fin.natAdd 1 j)
            let Ui := givensSweepUnitary (k := 2 * N)
              (fun q ↦ 2 * π * (thcAngFn k1 k2 idx q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
            if inv then star Ui else Ui).1 (e (l', (basisBits (1 + bS)).symm s0))
            (localIdx rOrb (mkBodyBits N bS y mu nu sig tau sw)) =
          Ublk.1 l' (localIdx (regComp rOrb (QRegister.block 0 (2 * N) (by omega))) (mkBodyBits N bS y mu nu sig tau sw)) := by
          unfold blockDiagUnitary; dsimp only; unfold blockDiagMat; dsimp only
          have hloc_hi : (fun j ↦ basisBits (2 * N + (1 + bS)) (localIdx rOrb (mkBodyBits N bS y mu nu sig tau sw)) (Fin.natAdd (2 * N) j)) = s0 := by
            dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
          have hrc_apply : ∀ i : Fin (2 * N),
              regComp rOrb (QRegister.block 0 (2 * N) (by omega)) i = rOrb (Fin.castAdd (1 + bS) i) :=
            fun i ↦ congrArg rOrb.wires (Fin.ext (by simp [QRegister.block]))
          have hloc_lo : (basisBits (2 * N)).symm (fun i ↦ basisBits (2 * N + (1 + bS)) (localIdx rOrb (mkBodyBits N bS y mu nu sig tau sw)) (Fin.castAdd (1 + bS) i)) =
              localIdx (regComp rOrb (QRegister.block 0 (2 * N) (by omega))) (mkBodyBits N bS y mu nu sig tau sw) := by
            dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
            congr 1; funext i; exact congrArg (mkBodyBits N bS y mu nu sig tau sw) (hrc_apply i).symm
          rw [hhi, hloc_hi, if_pos rfl, hlo, Equiv.symm_apply_apply, hloc_lo]
          have hfn_eq : (fun j : Fin bS ↦ basisBits (2 * N + (1 + bS))
              (localIdx rOrb (mkBodyBits N bS y mu nu sig tau sw)) (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) =
              (fun j : Fin bS ↦ mkBodyBits N bS y mu nu sig tau sw (rOrb (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))) := by
            funext j; dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
          have hidx_loc : unaryIterEffIdx bS 0 K (fun j : Fin bS ↦ basisBits (2 * N + (1 + bS))
              (localIdx rOrb (mkBodyBits N bS y mu nu sig tau sw)) (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) = mu := by
            rw [hfn_eq]; exact hidx
          rw [hidx_loc]
        have hrc_apply : ∀ i : Fin (2 * N),
            regComp rOrb (QRegister.block 0 (2 * N) (by omega)) i = rOrb (Fin.castAdd (1 + bS) i) :=
          fun i ↦ congrArg rOrb.wires (Fin.ext (by simp [QRegister.block]))
        rw [hmat]; congr 2; funext q
        by_cases hq : q.val < 2 * N
        · have h1 : q = rOrb (Fin.castAdd (1 + bS) ⟨q.val, hq⟩) :=
            Fin.ext (by rw [hrOrb_val]; simp [hq])
          have h2 : q = regComp rOrb (QRegister.block 0 (2 * N) (by omega)) ⟨q.val, hq⟩ := by
            rw [hrc_apply]; exact h1
          conv_lhs => rw [h1, writeReg_apply_reg]
          conv_rhs => rw [h2, writeReg_apply_reg]
          exact congrFun hlo ⟨q.val, hq⟩
        · by_cases hmem : q ∈ Set.range rOrb.wires
          · obtain ⟨idx, rfl⟩ := hmem
            have hidx_ge : 2 * N ≤ idx.val := by
              by_contra hlt; push Not at hlt
              have hv : (rOrb idx).val = idx.val := by rw [hrOrb_val]; simp [hlt]
              exact hq (by rw [hv]; exact hlt)
            have hj : idx = Fin.natAdd (2 * N) ⟨idx.val - 2 * N, by omega⟩ :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            rw [hj, writeReg_apply_reg, writeReg_apply_of_not_mem _ _ _ _ (by
              rintro ⟨i, hi⟩
              rw [hrc_apply] at hi
              have hv := congrArg Fin.val hi
              have hi_lt : i.val < 2 * N := i.isLt
              have hv1 : (rOrb (Fin.castAdd (1 + bS) i)).val = i.val := by
                rw [hrOrb_val]; simp [Fin.val_castAdd, hi_lt]
              have hv2 : 2 * N ≤ (rOrb (Fin.natAdd (2 * N) ⟨idx.val - 2 * N, by omega⟩)).val := by
                rw [hrOrb_val]; simp only [Fin.val_natAdd]; split_ifs <;> omega
              rw [hv1] at hv; omega)]
            exact congrFun hhi ⟨idx.val - 2 * N, by omega⟩
          · rw [writeReg_apply_of_not_mem _ _ _ _ hmem,
              writeReg_apply_of_not_mem _ _ _ _ (by
                rintro ⟨i, hi⟩; rw [hrc_apply] at hi; exact hmem ⟨Fin.castAdd (1 + bS) i, hi⟩)]
      · intro s' _ hs'
        have hhi_ne : (fun j ↦ basisBits (2 * N + (1 + bS)) (e (l', s')) (Fin.natAdd (2 * N) j)) ≠ s0 := by
          intro h; apply hs'; apply (basisBits (1 + bS)).injective
          rw [Equiv.apply_symm_apply]; funext j
          have hj := congrFun h j
          dsimp only [e, Equiv.trans_apply] at hj
          rw [Equiv.apply_symm_apply] at hj
          change Fin.addCases _ _ (Fin.natAdd (2 * N) j) = s0 j at hj
          rw [Fin.addCases_right] at hj; exact hj
        have hloc_hi : (fun j ↦ basisBits (2 * N + (1 + bS)) (localIdx rOrb (mkBodyBits N bS y mu nu sig tau sw)) (Fin.natAdd (2 * N) j)) = s0 := by
          dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
        unfold blockDiagUnitary; dsimp only; unfold blockDiagMat; dsimp only
        rw [hloc_hi, ite_eq_right hhi_ne, zero_smul]
      · simp
    rw [hbd, QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
    have hsys_eq : ∀ q : Fin (2 * N), regComp rOrb (QRegister.block 0 (2 * N) (by omega)) q = rSysB q :=
      fun q ↦ Fin.ext (by
        have hrc : regComp rOrb (QRegister.block 0 (2 * N) (by omega)) q = rOrb (Fin.castAdd (1 + bS) q) :=
          congrArg rOrb.wires (Fin.ext (by simp [QRegister.block]))
        rw [hrc, hrOrb_val]; simp [q.isLt, rSysB, QRegister.block])
    have hloc : localIdx (regComp rOrb (QRegister.block 0 (2 * N) (by omega))) (mkBodyBits N bS y mu nu sig tau sw) =
        (basisBits (2 * N)).symm y := by
      apply (basisBits (2 * N)).injective; funext q
      dsimp only [localIdx]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsys_eq q]
      simp [rSysB, QRegister.block, mkBodyBits, q.isLt]
    rw [hloc, ← Equiv.sum_comp (basisBits (2 * N)).symm]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    congr 1
    · cases inv <;> rfl
    · congr 1; funext q
      by_cases hq : q.val < 2 * N
      · have hq' : q = regComp rOrb (QRegister.block 0 (2 * N) (by omega)) ⟨q.val, hq⟩ :=
          Fin.ext (by rw [hsys_eq]; simp [rSysB, QRegister.block])
        conv_lhs => rw [hq', writeReg_apply_reg]
        rw [Equiv.apply_symm_apply]; simp [mkBodyBits, hq]
      · rw [writeReg_apply_of_not_mem _ _ _ _ (by
          rintro ⟨i, hi⟩; rw [hsys_eq] at hi; have hv := congrArg Fin.val hi
          simp [rSysB, QRegister.block] at hv; omega)]
        simp [mkBodyBits, hq]
  -- Helper: action of `rZ.embedUnitary (Circuit.Z 0).eval` on `mkBodyBits y mu nu sig tau sw`
  have hZ_act : ∀ y : BitAssignment (2 * N),
      (rZ.embedUnitary (Circuit.Z (0 : Wire 1)).eval).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
      ∑ y' : BitAssignment (2 * N),
        Z0.1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) •
          ket (mkBodyBits N bS y' mu nu sig tau sw) := fun y ↦ by
    have hZ_eq : rZ 0 = ⟨0, by omega⟩ := rfl
    have hZ1 : (Circuit.Z (0 : Wire 1)).eval.1 = Qubit.Z := by
      rw [Circuit.Z, Circuit.eval_gate, QRegister.embedUnitary_val]
      have hw : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by ext i; fin_cases i; rfl
      rw [hw, QRegister.whole_embedMatrix]; rfl
    have h1 : (rZ.embedUnitary (Circuit.Z (0 : Wire 1)).eval).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
        ((-1 : ℂ) ^ (y ⟨0, by omega⟩).val) • ket (mkBodyBits N bS y mu nu sig tau sw) := by
      rw [QRegister.embedUnitary_val, hZ1, embedMatrix_mulVec_ket]
      change ∑ l : Fin 2, _ • ket _ = _
      rw [Fin.sum_univ_two]
      have hw_self : ∀ l : Fin 2, basisBits 1 l 0 = y ⟨0, by omega⟩ →
          writeReg (mkBodyBits N bS y mu nu sig tau sw) rZ (basisBits 1 l) =
            mkBodyBits N bS y mu nu sig tau sw := fun l hl ↦ funext fun q ↦ by
        by_cases hm : q = ⟨0, by omega⟩
        · rw [hm, ← hZ_eq, writeReg_apply_reg, hl, hZ_eq]; simp [mkBodyBits, hN]
        · exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨a, ha⟩; fin_cases a; exact hm ha.symm)
      rcases bit_cases (y ⟨0, by omega⟩) with hb | hb
      · have hloc : localIdx rZ (mkBodyBits N bS y mu nu sig tau sw) = 0 := by
          apply (basisBits 1).injective; funext q; fin_cases q
          dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
          have h0 : rZ ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
          change mkBodyBits N bS y mu nu sig tau sw (rZ ⟨0, by omega⟩) = basisBits 1 0 0
          rw [h0, basisBits1_zero]; simp [mkBodyBits, hN, hb]
        rw [hloc, hw_self 0 (by rw [basisBits1_zero, hb]), hb]; simp [Qubit.Z]; rfl
      · have hloc : localIdx rZ (mkBodyBits N bS y mu nu sig tau sw) = 1 := by
          apply (basisBits 1).injective; funext q; fin_cases q
          dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
          have h0 : rZ ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
          change mkBodyBits N bS y mu nu sig tau sw (rZ ⟨0, by omega⟩) = basisBits 1 1 0
          rw [h0, basisBits1_one]; simp [mkBodyBits, hN, hb]
        rw [hloc, hw_self 1 (by rw [basisBits1_one, hb]), hb]; simp [Qubit.Z, zmod2_val_one]; rfl
    rw [h1, Finset.sum_eq_single y]
    · have hz := congrFun (embed_Z0_ket hN y) ((basisBits (2 * N)).symm y)
      have hdiag : Z0.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm y) =
          (-1 : ℂ) ^ (y ⟨0, by omega⟩).val := by
        simpa [Z0, Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply] using hz
      rw [hdiag]
    · intro y' _ hy'
      have hne : (basisBits (2 * N)).symm y' ≠ (basisBits (2 * N)).symm y :=
        fun h ↦ hy' ((basisBits (2 * N)).symm.injective h)
      have hz := congrFun (embed_Z0_ket hN y) ((basisBits (2 * N)).symm y')
      have h0 : Z0.1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) = 0 := by
        simpa [Z0, Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply, hne] using hz
      rw [h0, zero_smul]
    · simp
  -- Compose all 5 steps: `S * V * Z0 * Vᴴ * S = deintOrbReflMat`!
  have hstep_vec : ∀ (U : Operator (2 ^ m)) (M : Operator (2 ^ (2 * N))) (F : BitAssignment (2 * N) → ℂ),
      (∀ y, U *ᵥ ket (mkBodyBits N bS y mu nu sig tau sw) =
        ∑ y', M ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) •
          ket (mkBodyBits N bS y' mu nu sig tau sw)) →
      U *ᵥ (∑ y, F y • ket (mkBodyBits N bS y mu nu sig tau sw)) =
        ∑ y', (∑ y, M ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) * F y) •
          ket (mkBodyBits N bS y' mu nu sig tau sw) := by
    intro U M F hU
    rw [Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul, hU, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hmul_comp : ∀ (A B : Operator (2 ^ (2 * N))) (x' : BitAssignment (2 * N)),
      (∑ y, A ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm y) *
        B ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x)) =
      (A * B) ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x) := fun A B x' ↦ by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (basisBits (2 * N)).symm]
  have hSm_h : Sm.1ᴴ = Sm.1 := by
    by_cases hsig : sig = 1
    · simp only [Sm, hsig, ↓reduceIte, spinSwapCirc_eq_bitPermB N]
      have hsq : (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1 *
          (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1 = 1 := by
        apply matrix_ext_ket; intro γ
        have he : ∀ α, (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1 *ᵥ ket α =
            ket (spinSwapFunB N α) := fun α ↦ by
          have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (2 * N))
            ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩ α
          rw [QRegister.whole_embedUnitary] at h
          have hw : writeReg α (QRegister.whole (2 * N)) (spinSwapFunB N fun j ↦ α (QRegister.whole (2 * N) j)) =
              spinSwapFunB N α := funext fun i ↦ writeReg_apply_reg ..
          change _ = ket (writeReg α (QRegister.whole (2 * N)) (spinSwapFunB N fun j ↦ α (QRegister.whole (2 * N) j))) at h
          rw [hw] at h; exact h
        rw [← Matrix.mulVec_mulVec, he, he, spinSwapFunB_invol, Matrix.one_mulVec]
      have hu : (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1ᴴ *
          (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          (bitPermUnitary ⟨spinSwapFunB N, spinSwapFunB N, spinSwapFunB_invol N, spinSwapFunB_invol N⟩).2.1
      calc _ = _ * (_ * _) := by rw [hsq, Matrix.mul_one]
        _ = (_ * _) * _ := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [hu, Matrix.one_mul]
    · simp [Sm, hsig]
  unfold orbitalReflectOnBody; dsimp only
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [hS_act x]
  rw [hstep_vec _ (Vm.1ᴴ) _ (fun y ↦ by
    have h := hV_act true y
    simp only [↓reduceIte] at h
    have hstar : (rOrb.embedUnitary (star V_inner)).1 = (star (rOrb.embedUnitary V_inner)).1 := by
      change rOrb.embedMatrix V_inner.1ᴴ = (rOrb.embedMatrix V_inner.1)ᴴ
      exact QRegister.embedMatrix_conjTranspose rOrb V_inner.1
    rw [hstar] at h
    exact h)]
  rw [hstep_vec _ Z0.1 _ hZ_act]
  rw [hstep_vec _ Vm.1 _ (fun y ↦ by simpa using hV_act false y)]
  rw [hstep_vec _ Sm.1 _ hS_act]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  congr 1
  unfold deintOrbReflMat
  simp_rw [hmul_comp]
  change _ = (Sm.1 * (Vm.1 * (Z0.1 * (Vm.1ᴴ * Sm.1ᴴ)))) _ _
  rw [hSm_h]

/-! ## Section 3: Exact Zero-Error Block Encoding (`thc_block_encoding_eq`) -/

private theorem sliceReg_val_pb {k n : ℕ} (r : QRegister k n) (off len : ℕ) (h : off + len ≤ k)
    (i : Fin len) : (sliceReg r off len h i).val = (r ⟨off + i.val, by omega⟩).val := rfl

/-- Generic lift of a sub-register ket expansion along any injective `e : QRegister k m`. -/
theorem embed_apply_ket_of_sub {k m : ℕ} {ι : Type*} [Fintype ι] (e : QRegister k m)
    (U : Unitary (2 ^ k)) (γ : BitAssignment m) (c : ι → ℂ) (f : ι → BitAssignment k)
    (h : U.1 *ᵥ ket (fun i ↦ γ (e i)) = ∑ a : ι, c a • ket (f a)) :
    (e.embedUnitary U).1 *ᵥ ket γ = ∑ a : ι, c a • ket (writeReg γ e (f a)) := by
  rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
  have hcol : ∀ l : Fin (2 ^ k),
      U.1 l (localIdx e γ) = ∑ a : ι, c a * (if basisBits k l = f a then 1 else 0) := fun l ↦ by
    have hl := congrFun h l
    have hlhs : (U.1 *ᵥ ket (fun i ↦ γ (e i))) l = U.1 l (localIdx e γ) := by
      simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
    rw [hlhs] at hl
    rw [hl, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, ket, basisState, Pi.single_apply]
    by_cases hbf : basisBits k l = f a
    · have hle : l = (basisBits k).symm (f a) := (basisBits k).injective (by rw [hbf, Equiv.apply_symm_apply])
      rw [if_pos hle, if_pos hbf]
    · have hne : l ≠ (basisBits k).symm (f a) := fun heq ↦ hbf (by rw [heq, Equiv.apply_symm_apply])
      rw [if_neg hne, if_neg hbf]
  simp_rw [hcol, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single ((basisBits k).symm (f a))]
  · simp [Equiv.apply_symm_apply]
  · intro l _ hl
    have hne : basisBits k l ≠ f a := fun heq ↦ hl ((basisBits k).injective (by rw [heq, Equiv.apply_symm_apply]))
    simp [hne]
  · simp

/-- Exact `thcBlockAncillasDef N M aleph` basis state builder from all 16 named fields. -/
def mkBlockState (N M aleph : ℕ) (good : ZMod 2) (idx : ℕ) (coin : BitAssignment aleph)
    (keep alt : ℕ) (s0 s1 swAl sgn is2 : ZMod 2) (mu nu rem : ℕ) (sig tau swPair : ZMod 2) :
    BitAssignment (thcBlockAncillasDef N M aleph) :=
  let nF := thcNFlat N M
  let nS := thcNS M
  let oS0 := thcOffS0 N M aleph
  let oMu := thcOffMu N M aleph
  let oNu := thcOffNu N M aleph
  let oRem := thcOffRem N M aleph
  fun q ↦
    if q.val = 0 then good
    else if h1 : q.val < 1 + nF then ((idx.testBit (q.val - 1)).toNat : ZMod 2)
    else if h2 : q.val < 1 + nF + aleph then coin ⟨q.val - (1 + nF), by omega⟩
    else if q.val < 1 + nF + aleph + aleph then ((keep.testBit (q.val - (1 + nF + aleph))).toNat : ZMod 2)
    else if q.val < oS0 then ((alt.testBit (q.val - (1 + nF + aleph + aleph))).toNat : ZMod 2)
    else if q.val = oS0 then s0
    else if q.val = oS0 + 1 then s1
    else if q.val = oS0 + 2 then swAl
    else if q.val = oS0 + 3 then sgn
    else if q.val = oS0 + 4 then is2
    else if q.val < oNu then ((mu.testBit (q.val - oMu)).toNat : ZMod 2)
    else if q.val < oRem then ((nu.testBit (q.val - oNu)).toNat : ZMod 2)
    else if q.val < oRem + nS then ((rem.testBit (q.val - oRem)).toNat : ZMod 2)
    else if q.val = oRem + nS then sig
    else if q.val = oRem + nS + 1 then tau
    else swPair

/-! ### 16 Non-dependent `@[simp]` Coordinate Accessors for `mkBlockState` -/

private theorem mbs_good (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = 0) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = g := by
  simp only [mkBlockState, hv, ↓reduceIte]

private theorem mbs_idx (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (v : ℕ) (hv : q.val = 1 + v) (h : v < thcNFlat N M) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q =
      ((i.testBit v).toNat : ZMod 2) := by
  unfold mkBlockState
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg (fun t ↦ ((i.testBit t).toNat : ZMod 2)) (by omega)

private theorem mbs_coin (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (j : Fin aleph) (hv : q.val = 1 + thcNFlat N M + j.val) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = c j := by
  have hj := j.isLt
  unfold mkBlockState
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg c (Fin.ext (by dsimp only; omega))

private theorem mbs_keep (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (v : ℕ)
    (hv : q.val = 1 + thcNFlat N M + aleph + v) (h : v < aleph) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q =
      ((k.testBit v).toNat : ZMod 2) := by
  unfold mkBlockState
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
  exact congrArg (fun t ↦ ((k.testBit t).toNat : ZMod 2)) (by omega)

private theorem mbs_alt (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (v : ℕ)
    (hv : q.val = 1 + thcNFlat N M + aleph + aleph + v) (h : v < thcNFlat N M) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q =
      ((a.testBit v).toNat : ZMod 2) := by
  unfold mkBlockState
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by simp only [thcOffS0]; omega)]
  exact congrArg (fun t ↦ ((a.testBit t).toNat : ZMod 2)) (by omega)

private theorem mbs_s0 (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffS0 N M aleph) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = s0 := by
  unfold mkBlockState
  simp only [thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffS0]; omega)]

private theorem mbs_s1 (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffS0 N M aleph + 1) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = s1 := by
  unfold mkBlockState
  simp only [thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_left (by simp only [thcOffS0]; omega)]

private theorem mbs_swAl (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffS0 N M aleph + 2) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = swA := by
  unfold mkBlockState
  simp only [thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffS0]; omega)]

private theorem mbs_sgn (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffS0 N M aleph + 3) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = sg := by
  unfold mkBlockState
  simp only [thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_left (by simp only [thcOffS0]; omega)]

private theorem mbs_is2 (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffS0 N M aleph + 4) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = i2 := by
  unfold mkBlockState
  simp only [thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffS0]; omega)]

private theorem mbs_mu (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (v : ℕ)
    (hv : q.val = thcOffMu N M aleph + v) (h : v < thcBSel N M) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q =
      ((mu.testBit v).toNat : ZMod 2) := by
  unfold mkBlockState
  simp only [thcOffMu, thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega)]
  exact congrArg (fun t ↦ ((mu.testBit t).toNat : ZMod 2)) (by simp only [thcOffMu, thcOffS0]; omega)

private theorem mbs_nu (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (v : ℕ)
    (hv : q.val = thcOffNu N M aleph + v) (h : v < thcBSel N M) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q =
      ((nu.testBit v).toNat : ZMod 2) := by
  unfold mkBlockState
  simp only [thcOffNu, thcOffMu, thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega)]
  exact congrArg (fun t ↦ ((nu.testBit t).toNat : ZMod 2)) (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega)

private theorem mbs_rem (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (v : ℕ)
    (hv : q.val = thcOffRem N M aleph + v) (h : v < thcNS M) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q =
      ((rm.testBit v).toNat : ZMod 2) := by
  unfold mkBlockState
  simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega)]
  exact congrArg (fun t ↦ ((rm.testBit t).toNat : ZMod 2)) (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega)

private theorem mbs_sig (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffSig N M aleph) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = si := by
  unfold mkBlockState
  simp only [thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega)]

private theorem mbs_tau (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffTau N M aleph) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = ta := by
  unfold mkBlockState
  simp only [thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_left (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega)]

private theorem mbs_swP (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2)
    (q : Wire (thcBlockAncillasDef N M aleph)) (hv : q.val = thcOffSw N M aleph) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP q = swP := by
  unfold mkBlockState
  simp only [thcOffSw, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0] at hv
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega), ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega),
    ite_eq_right (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffS0]; omega)]

/-- Clean helper: `mkBlockState` agrees pointwise on `q.val` for zero-tail updates. -/
private theorem mbs_zero_tail (N M aleph : ℕ) (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg : ZMod 2) (q : Wire (thcBlockAncillasDef N M aleph))
    (hge : thcOffS0 N M aleph + 4 ≤ q.val) :
    mkBlockState N M aleph g i c k a s0 s1 swA sg 0 0 0 0 0 0 0 q = 0 := by
  have hq := q.isLt
  unfold thcBlockAncillasDef thcWQ at hq
  by_cases h1 : q.val = thcOffS0 N M aleph + 4
  · exact mbs_is2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h1
  · by_cases h2 : q.val < thcOffNu N M aleph
    · have := mbs_mu N M aleph g i c k a s0 s1 swA sg 0 0 0 0 0 0 0 q (q.val - thcOffMu N M aleph)
        (by simp only [thcOffMu, thcOffNu, thcOffS0] at hge h1 h2 ⊢; omega)
        (by simp only [thcOffMu, thcOffNu, thcOffS0] at hge h1 h2 ⊢; omega)
      simpa using this
    · by_cases h3 : q.val < thcOffRem N M aleph
      · have := mbs_nu N M aleph g i c k a s0 s1 swA sg 0 0 0 0 0 0 0 q (q.val - thcOffNu N M aleph)
          (by simp only [thcOffNu, thcOffRem, thcOffMu, thcOffS0] at hge h1 h2 h3 ⊢; omega)
          (by simp only [thcOffNu, thcOffRem, thcOffMu, thcOffS0] at hge h1 h2 h3 ⊢; omega)
        simpa using this
      · by_cases h4 : q.val < thcOffSig N M aleph
        · have := mbs_rem N M aleph g i c k a s0 s1 swA sg 0 0 0 0 0 0 0 q (q.val - thcOffRem N M aleph)
            (by simp only [thcOffRem, thcOffSig, thcOffNu, thcOffMu, thcOffS0] at hge h1 h2 h3 h4 ⊢; omega)
            (by simp only [thcOffRem, thcOffSig, thcOffNu, thcOffMu, thcOffS0] at hge h1 h2 h3 h4 ⊢; omega)
          simpa using this
        · by_cases h5 : q.val = thcOffSig N M aleph
          · exact mbs_sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h5
          · by_cases h6 : q.val = thcOffTau N M aleph
            · exact mbs_tau _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h6
            · exact mbs_swP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q (by
                simp only [thcOffSw, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0] at *
                omega)

/-- Exact AA norm identity: `d * ‖cGood‖² = thcAAProb N M beth` and
`(2^nF - d) * ‖cBad‖² = 1 - thcAAProb N M beth`. -/
theorem aaPrepExactOnFlag_zero_probs (N M beth : ℕ) (hd2 : 2 ≤ thcNumTerms N M) :
    let nF := thcNFlat N M
    let d := thcNumTerms N M
    let bC := thcBCat beth
    let p := (d : ℝ) / (2 ^ nF : ℝ)
    let kAA := quantizeAngle bC (aaExactAngle p)
    ∃ (cGood cBad : ℂ),
      (∀ i : Fin (2 ^ nF),
        ((aaPrepExactUnitary nF bC d kAA).1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) i =
          if i.val < d then cGood else cBad) ∧
      (d : ℝ) * ‖cGood‖ ^ 2 = thcAAProb N M beth ∧
      ((2 ^ nF - d : ℕ) : ℝ) * ‖cBad‖ ^ 2 = 1 - thcAAProb N M beth := by
  intro nF d bC p kAA
  have hd_le : d ≤ 2 ^ nF := Nat.le_pow_clog (by decide) d
  have hd_gt1 : ¬(d ≤ 1) := by omega
  have hd_pos : 0 < d := by omega
  have hnF_pos : 0 < nF := Nat.clog_pos (by decide) hd2
  by_cases hfull : d = 2 ^ nF
  · refine ⟨(√(2 ^ nF : ℝ) : ℂ)⁻¹, 0, ?_, ?_, ?_⟩
    · intro i
      unfold aaPrepExactUnitary
      rw [ite_eq_right hd_gt1, ite_eq_left hfull]
      have h := congrFun (hadAll_eval_mulVec_ket_zero nF) i
      rw [h, ite_eq_left (by omega)]
    · have hnorm : ‖((√(2 ^ nF : ℝ) : ℂ)⁻¹)‖ ^ 2 = ((2 ^ nF : ℝ))⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (by positivity)]
      rw [hnorm, hfull]; unfold thcAAProb; dsimp only; rw [ite_eq_right hd_gt1]
      have hcast : ((2 ^ nF : ℕ) : ℝ) = (2 ^ nF : ℝ) := by push_cast; rfl
      have h1 : (d : ℝ) / (2 ^ nF : ℝ) = 1 := by rw [hfull, hcast]; exact div_self (by positivity)
      unfold aaSuccessProb; rw [h1, sub_self, zero_mul, sub_zero, hcast]
      exact mul_inv_cancel₀ (by positivity)
    · rw [hfull, Nat.sub_self]; unfold thcAAProb; dsimp only; rw [ite_eq_right hd_gt1]
      have hcast : ((2 ^ nF : ℕ) : ℝ) = (2 ^ nF : ℝ) := by push_cast; rfl
      have h1 : (d : ℝ) / (2 ^ nF : ℝ) = 1 := by rw [hfull, hcast]; exact div_self (by positivity)
      unfold aaSuccessProb; rw [h1]; simp
  · have hd_lt : d < 2 ^ nF := lt_of_le_of_ne hd_le hfull
    let θ := quantizedAngle bC (aaExactAngle p)
    let e : ℂ := Complex.exp (Complex.I * θ)
    let cBad : ℂ := (√(2 ^ nF : ℝ) : ℂ)⁻¹ * (e * (aaFailFactor p θ : ℂ))
    let cGood : ℂ := (√(2 ^ nF : ℝ) : ℂ)⁻¹ * (e - (1 - e) * (1 - (p : ℂ) * (1 - e)))
    have hθ_eq : 2 * π * (kAA : ℝ) / (2 ^ bC : ℝ) = θ := rfl
    have hamp : ∀ i : Fin (2 ^ nF),
        ((aaPrepExactUnitary nF bC d kAA).1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) i =
          if i.val < d then cGood else cBad := fun i ↦ by
      unfold aaPrepExactUnitary
      rw [ite_eq_right hd_gt1, ite_eq_right hfull]
      simpa only [hθ_eq] using aaPrepUnitary_apply_zero nF bC d kAA hnF_pos hd_pos hd_le i
    have hcBad_sq : ((2 ^ nF - d : ℕ) : ℝ) * ‖cBad‖ ^ 2 = 1 - thcAAProb N M beth := by
      have he_n : ‖e‖ = 1 := by
        dsimp only [e]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      have hnb : ‖cBad‖ ^ 2 = (2 ^ nF : ℝ)⁻¹ * aaFailFactor p θ ^ 2 := by
        dsimp only [cBad]
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          he_n, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow,
          Real.sq_sqrt (by positivity), sq_abs]
      rw [hnb]
      unfold thcAAProb; dsimp only; rw [ite_eq_right hd_gt1]
      unfold aaSuccessProb
      have hsub : ((2 ^ nF - d : ℕ) : ℝ) = (2 ^ nF : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub hd_le]; push_cast; rfl
      rw [hsub]
      change ((2 ^ nF : ℝ) - (d : ℝ)) * ((2 ^ nF : ℝ)⁻¹ * aaFailFactor p θ ^ 2) =
        1 - (1 - (1 - p) * aaFailFactor p θ ^ 2)
      unfold p; field_simp; ring
    have hunit : ∑ i : Fin (2 ^ nF),
        ‖((aaPrepExactUnitary nF bC d kAA).1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) i‖ ^ 2 = 1 := by
      let U := aaPrepExactUnitary nF bC d kAA
      have hu : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
      have hdot : star (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ⬝ᵥ
          (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) = 1 := by
        calc star (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ⬝ᵥ (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2)))
            = (star (ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ᵥ* U.1ᴴ) ⬝ᵥ (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) := by
                rw [Matrix.star_mulVec]
          _ = star (ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ⬝ᵥ (U.1ᴴ *ᵥ (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2)))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star (ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ⬝ᵥ ((U.1ᴴ * U.1) *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) := by
                rw [Matrix.mulVec_mulVec]
          _ = star (ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ⬝ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2)) := by
                rw [hu, Matrix.one_mulVec]
          _ = 1 := by simp [dotProduct, ket, basisState, Pi.single_apply]
      have hre : (star (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) ⬝ᵥ
          (U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2)))).re =
          ∑ i : Fin (2 ^ nF), ‖(U.1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [← hre, hdot, Complex.one_re]
    have hsplit : ∑ i : Fin (2 ^ nF),
        ‖((aaPrepExactUnitary nF bC d kAA).1 *ᵥ ket (fun _ : Fin nF ↦ (0 : ZMod 2))) i‖ ^ 2 =
        (d : ℝ) * ‖cGood‖ ^ 2 + ((2 ^ nF - d : ℕ) : ℝ) * ‖cBad‖ ^ 2 := by
      simp_rw [hamp]
      have hterm : ∀ i : Fin (2 ^ nF),
          ‖if i.val < d then cGood else cBad‖ ^ 2 =
          (if i.val < d then ‖cGood‖ ^ 2 else 0) + (if d ≤ i.val then ‖cBad‖ ^ 2 else 0) := by
        intro i; by_cases hi : i.val < d
        · simp [hi, Nat.not_le.mpr hi]
        · simp [hi, Nat.le_of_not_lt hi]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hc1 : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ i.val < d).card = d := by
        have hbij : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ i.val < d).card = (Finset.range d).card :=
          Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hd_le⟩, by simp [Finset.mem_range.mp ha], rfl⟩)
        rw [hbij, Finset.card_range]
      have hc2 : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ d ≤ i.val).card = 2 ^ nF - d := by
        have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ nF))))
          (p := fun i ↦ i.val < d)
        have hnot : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ ¬(i.val < d)) =
            Finset.univ.filter fun i : Fin (2 ^ nF) ↦ d ≤ i.val := by ext i; simp
        rw [hc1, hnot, Finset.card_fin] at ht; omega
      rw [hc1, hc2]
    refine ⟨cGood, cBad, hamp, ?_, hcBad_sq⟩
    linarith

/-! ### Clean Register Coordinate Lemmas for `thcEmbSel`, `thcEmbAA`, `thcEmbAlias`, `thcEmbTri` -/

private theorem thcEmbSel_val {N M aleph : ℕ}
    (q : Fin ((2 * N + (thcBSel N M + thcBSel N M) + 2 + 1) + 3)) :
    (thcEmbSel N M aleph q).val =
      let bS := thcBSel N M
      if q.val < 2 * N then q.val
      else if q.val < 2 * N + bS then 2 * N + thcOffMu N M aleph + (q.val - 2 * N)
      else if q.val < 2 * N + (bS + bS) then 2 * N + thcOffNu N M aleph + (q.val - (2 * N + bS))
      else if q.val = 2 * N + (bS + bS) then 2 * N + thcOffSig N M aleph
      else if q.val = 2 * N + (bS + bS) + 1 then 2 * N + thcOffTau N M aleph
      else if q.val = 2 * N + (bS + bS) + 2 then 2 * N + thcOffSw N M aleph
      else if q.val = 2 * N + (bS + bS) + 3 then 2 * N + thcOffGood
      else if q.val = 2 * N + (bS + bS) + 4 then 2 * N + thcOffSign N M aleph
      else 2 * N + thcOffIs2 N M aleph := by
  dsimp only [thcEmbSel]
  change (if h1 : q.val < 2 * N then (⟨q.val, _⟩ : Wire _)
    else if h2 : q.val < 2 * N + thcBSel N M then ⟨2 * N + thcOffMu N M aleph + (q.val - 2 * N), _⟩
    else if h3 : q.val < 2 * N + (thcBSel N M + thcBSel N M) then ⟨2 * N + thcOffNu N M aleph + (q.val - (2 * N + thcBSel N M)), _⟩
    else if q.val = 2 * N + (thcBSel N M + thcBSel N M) then ⟨2 * N + thcOffSig N M aleph, _⟩
    else if q.val = 2 * N + (thcBSel N M + thcBSel N M) + 1 then ⟨2 * N + thcOffTau N M aleph, _⟩
    else if q.val = 2 * N + (thcBSel N M + thcBSel N M) + 2 then ⟨2 * N + thcOffSw N M aleph, _⟩
    else if q.val = 2 * N + (thcBSel N M + thcBSel N M) + 3 then ⟨2 * N + thcOffGood, _⟩
    else if q.val = 2 * N + (thcBSel N M + thcBSel N M) + 4 then ⟨2 * N + thcOffSign N M aleph, _⟩
    else ⟨2 * N + thcOffIs2 N M aleph, _⟩).val = _
  split_ifs <;> rfl

private theorem thcEmbAlias_val {N M aleph : ℕ}
    (q : Fin (flatAliasWidth (thcRFlat N M) (thcRuFlat N M aleph)
      (thcNFlat N M - thcRFlat N M - thcRuFlat N M aleph) aleph)) :
    (thcEmbAlias N M aleph q).val = q.val := by
  dsimp only [thcEmbAlias]; rw [regCast_apply, sliceReg_val_pb]; simp

private theorem thcEmbTri_val {N M aleph : ℕ}
    (q : Fin (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M))) :
    (thcEmbTri N M aleph q).val =
      if q.val < thcNFlat N M then 1 + q.val else thcOffIs2 N M aleph + (q.val - thcNFlat N M) := by
  dsimp only [thcEmbTri]; rw [regCast_apply]
  by_cases hq : q.val < thcNFlat N M
  · rw [ite_eq_left hq]
    have hc := congrArg Fin.val (QRegister.concat_apply_left
      (sliceReg (QRegister.whole (thcBlockAncillasDef N M aleph)) thcOffIdx (thcNFlat N M)
        (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
      (sliceReg (QRegister.whole (thcBlockAncillasDef N M aleph)) (thcOffIs2 N M aleph)
        (1 + thcBSel N M + thcBSel N M + thcNS M + 3)
        (by unfold thcOffIs2 thcOffS0 thcBlockAncillasDef thcWQ; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; intro h; have := congrArg Fin.val h
          simp [sliceReg_val_pb, thcOffIdx, thcOffIs2, thcOffS0] at this; have := i.isLt; omega)
      ⟨q.val, hq⟩)
    rw [sliceReg_val_pb] at hc; simpa [Fin.val_castAdd, thcOffIdx] using hc
  · rw [ite_eq_right hq]
    have hlt := q.isLt; unfold triTargetWidth at hlt
    have hc := congrArg Fin.val (QRegister.concat_apply_right
      (sliceReg (QRegister.whole (thcBlockAncillasDef N M aleph)) thcOffIdx (thcNFlat N M)
        (by unfold thcOffIdx thcBlockAncillasDef thcWQ; omega))
      (sliceReg (QRegister.whole (thcBlockAncillasDef N M aleph)) (thcOffIs2 N M aleph)
        (1 + thcBSel N M + thcBSel N M + thcNS M + 3)
        (by unfold thcOffIs2 thcOffS0 thcBlockAncillasDef thcWQ; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; intro h; have := congrArg Fin.val h
          simp [sliceReg_val_pb, thcOffIdx, thcOffIs2, thcOffS0] at this; have := i.isLt; omega)
      ⟨q.val - thcNFlat N M, by omega⟩)
    rw [sliceReg_val_pb] at hc
    simpa [Fin.val_natAdd, show thcNFlat N M + (q.val - thcNFlat N M) = q.val by omega] using hc

private theorem thcEmbAA_val {N M aleph : ℕ} (q : Fin (thcNFlat N M + 1)) :
    (thcEmbAA N M aleph q).val = if q.val < thcNFlat N M then 1 + q.val else 0 := by
  dsimp only [thcEmbAA]
  by_cases hq : q.val < thcNFlat N M
  · rw [ite_eq_left hq]
    have hfin : q = Fin.castAdd 1 ⟨q.val, hq⟩ := Fin.ext rfl
    rw [hfin, QRegister.concat_apply_left, sliceReg_val_pb]; simp [thcOffIdx]
  · rw [ite_eq_right hq]
    have hfin : q = Fin.natAdd (thcNFlat N M) 0 := Fin.ext (by simp [Fin.val_natAdd]; omega)
    rw [hfin, QRegister.concat_apply_right]; rfl

private theorem fin_addCases_of_lt {a b : ℕ} {α : Sort*} (f : Fin a → α) (g : Fin b → α)
    (q : Fin (a + b)) (h : q.val < a) :
    Fin.addCases f g q = f ⟨q.val, h⟩ := by
  have hq : q = Fin.castAdd b ⟨q.val, h⟩ := Fin.ext rfl
  conv_lhs => rw [hq]
  exact Fin.addCases_left ..

private theorem fin_addCases_of_ge {a b : ℕ} {α : Sort*} (f : Fin a → α) (g : Fin b → α)
    (q : Fin (a + b)) (h : a ≤ q.val) :
    Fin.addCases f g q = g ⟨q.val - a, by omega⟩ := by
  have hq : q = Fin.natAdd a ⟨q.val - a, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd]; omega)
  conv_lhs => rw [hq]
  exact Fin.addCases_right ..

private theorem mkBodyBits_val {N bS : ℕ} (x : BitAssignment (2 * N)) (mu nu : ℕ)
    (sig tau sw : ZMod 2) (q : Wire (2 * N + (bS + bS) + 2 + 1)) :
    mkBodyBits N bS x mu nu sig tau sw q =
      if h : q.val < 2 * N then x ⟨q.val, h⟩
      else if q.val < 2 * N + bS then ((mu.testBit (q.val - 2 * N)).toNat : ZMod 2)
      else if q.val < 2 * N + 2 * bS then ((nu.testBit (q.val - (2 * N + bS))).toNat : ZMod 2)
      else if q.val = 2 * N + 2 * bS then sig
      else if q.val = 2 * N + 2 * bS + 1 then tau
      else sw := rfl

private theorem select_ket_mkFull {N M aleph : ℕ} (hN : 0 < N) (beth : ℕ) (hbeth : 1 ≤ beth)
    (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ)
    (x : BitAssignment (2 * N)) (good sgn is2 : ZMod 2)
    (idx : ℕ) (coin : BitAssignment aleph) (keep alt : ℕ) (s0 s1 swAl : ZMod 2)
    (mu nu rem : ℕ) (hmu : mu < N + M) (hnu : is2 = 1 → nu < N + M) (sig tau swPair : ZMod 2) :
    let bS := thcBSel N M
    let K := thcKSel N M
    let w := thcWAng beth
    let m := thcBlockAncillasDef N M aleph
    let eSel := thcEmbSel N M aleph
    let mkF (y : BitAssignment (2 * N)) (mu' nu' : ℕ) (sig' tau' sw' : ZMod 2) :
        BitAssignment (2 * N + m) :=
      Fin.addCases y (mkBlockState N M aleph good idx coin keep alt s0 s1 swAl sgn is2 mu' nu' rem sig' tau' sw')
    (eSel.embedUnitary (thcSelectUnitary hN w bS K (thcAngFn k1 k2))).1 *ᵥ
        ket (mkF x mu nu sig tau swPair) =
      if good = 1 then ket (mkF x mu nu sig tau swPair)
      else
        let ph : ℂ := if sgn = 1 then -1 else 1
        if is2 = 0 then
          ∑ x' : BitAssignment (2 * N),
            (ph * deintOrbReflMat hN beth k1 k2 mu sig
              ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x)) •
              ket (mkF x' mu nu sig tau swPair)
        else
          ∑ x' : BitAssignment (2 * N),
            (ph * (deintOrbReflMat hN beth k1 k2 nu tau * deintOrbReflMat hN beth k1 k2 mu sig)
              ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x)) •
              ket (mkF x' nu mu tau sig (swPair + 1)) := by
  intro bS K w m eSel mkF
  let ctrl3 : BitAssignment 3 := fun c ↦ match c.val with | 0 => good | 1 => sgn | _ => is2
  have hread_sel : ∀ (y : BitAssignment (2 * N)) (mu' nu' : ℕ) (sig' tau' sw' : ZMod 2)
      (q : Fin ((2 * N + (bS + bS) + 2 + 1) + 3)),
      mkF y mu' nu' sig' tau' sw' (eSel q) =
        Fin.addCases (mkBodyBits N bS y mu' nu' sig' tau' sw') ctrl3 q := by
    intro y mu' nu' sig' tau' sw' q
    have hq := q.isLt
    have hv : (eSel q).val = _ := thcEmbSel_val (N := N) (M := M) (aleph := aleph) q
    dsimp only [bS] at hv ⊢
    simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0] at hv
    by_cases h1 : q.val < 2 * N
    · rw [ite_eq_left h1] at hv
      dsimp only [mkF]; rw [fin_addCases_of_lt _ _ _ (by omega), fin_addCases_of_lt _ _ _ (by omega), mkBodyBits_val, dite_eq_left h1]
      exact congrArg y (Fin.ext hv)
    · by_cases h2 : q.val < 2 * N + bS
      · rw [ite_eq_right h1, ite_eq_left h2] at hv
        dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_lt _ _ _ (by omega), mkBodyBits_val, dite_eq_right h1, ite_eq_left h2]
        exact mbs_mu N M aleph good idx coin keep alt s0 s1 swAl sgn is2 mu' nu' rem sig' tau' sw' _ (q.val - 2 * N) (by simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega) (by omega)
      · by_cases h3 : q.val < 2 * N + (bS + bS)
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hv
          dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_lt _ _ _ (by omega), mkBodyBits_val, dite_eq_right h1, ite_eq_right (by dsimp only [bS] at h2 ⊢; omega), ite_eq_left (by dsimp only [bS] at h3 ⊢; omega)]
          exact (mbs_nu N M aleph good idx coin keep alt s0 s1 swAl sgn is2 mu' nu' rem sig' tau' sw' _ (q.val - (2 * N + bS)) (by dsimp only [bS]; simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega) (by omega))
        · by_cases h4 : q.val = 2 * N + (bS + bS)
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hv
            dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_lt _ _ _ (by omega), mkBodyBits_val, dite_eq_right h1, ite_eq_right (by dsimp only [bS] at h4 ⊢; omega), ite_eq_right (by dsimp only [bS] at h4 ⊢; omega), ite_eq_left (by dsimp only [bS] at h4 ⊢; omega)]
            exact mbs_sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [bS] at h4 ⊢; simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega)
          · by_cases h5 : q.val = 2 * N + (bS + bS) + 1
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5] at hv
              dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_lt _ _ _ (by omega), mkBodyBits_val, dite_eq_right h1, ite_eq_right (by dsimp only [bS] at h5 ⊢; omega), ite_eq_right (by dsimp only [bS] at h5 ⊢; omega), ite_eq_right (by dsimp only [bS] at h5 ⊢; omega), ite_eq_left (by dsimp only [bS] at h5 ⊢; omega)]
              exact mbs_tau _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [bS] at h5 ⊢; simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega)
            · by_cases h6 : q.val = 2 * N + (bS + bS) + 2
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6] at hv
                dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_lt _ _ _ (by omega), mkBodyBits_val, dite_eq_right h1, ite_eq_right (by dsimp only [bS] at h6 ⊢; omega), ite_eq_right (by dsimp only [bS] at h6 ⊢; omega), ite_eq_right (by dsimp only [bS] at h6 ⊢; omega), ite_eq_right (by dsimp only [bS] at h6 ⊢; omega)]
                exact mbs_swP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [bS] at h6 ⊢; simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega)
              · by_cases h7 : q.val = 2 * N + (bS + bS) + 3
                · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7] at hv
                  dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_ge _ _ _ (by omega)]
                  exact (mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [bS, thcOffGood] at h7 hv ⊢; omega)).trans (by dsimp only [ctrl3]; rw [show q.val - (2 * N + (bS + bS) + 2 + 1) = 0 by omega]; rfl)
                · by_cases h8 : q.val = 2 * N + (bS + bS) + 4
                  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_left h8] at hv
                    dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_ge _ _ _ (by omega)]
                    exact (mbs_sgn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [bS] at h8 ⊢; simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega)).trans (by dsimp only [ctrl3]; rw [show q.val - (2 * N + (bS + bS) + 2 + 1) = 1 by omega]; rfl)
                  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8] at hv
                    dsimp only [mkF]; rw [fin_addCases_of_ge _ _ _ (by omega), fin_addCases_of_ge _ _ _ (by omega)]
                    exact (mbs_is2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [bS] at h8 hq ⊢; simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega)).trans (by dsimp only [ctrl3]; rw [show q.val - (2 * N + (bS + bS) + 2 + 1) = 2 by omega]; rfl)
  have hwrite_sel : ∀ (y : BitAssignment (2 * N)) (mu' nu' : ℕ) (sig' tau' sw' : ZMod 2),
      writeReg (mkF x mu nu sig tau swPair) eSel
        (Fin.addCases (mkBodyBits N bS y mu' nu' sig' tau' sw') ctrl3) =
      mkF y mu' nu' sig' tau' sw' := by
    intro y mu' nu' sig' tau' sw'
    funext q
    by_cases hmem : q ∈ Set.range eSel.wires
    · rcases hmem with ⟨a, rfl⟩
      rw [writeReg_apply_reg, hread_sel]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hmem]
      have hq_ge : 2 * N ≤ q.val := by
        by_contra hlt; push Not at hlt
        exact hmem ⟨⟨q.val, by omega⟩, Fin.ext (by
          have hv := thcEmbSel_val (N := N) (M := M) (aleph := aleph) ⟨q.val, by omega⟩
          dsimp only at hv; rwa [ite_eq_left hlt] at hv)⟩
      have hne_blk : ∀ a : Fin ((2 * N + (bS + bS) + 2 + 1) + 3), (eSel a).val ≠ q.val :=
        fun a ha ↦ hmem ⟨a, Fin.ext ha⟩
      dsimp only [mkF]
      rw [fin_addCases_of_ge _ _ _ hq_ge, fin_addCases_of_ge _ _ _ hq_ge]
      set k := q.val - 2 * N
      have hnot_mu : ¬(thcOffMu N M aleph ≤ k ∧ k < thcOffNu N M aleph) := by
        rintro ⟨h1, h2⟩
        have hlt_b : k - thcOffMu N M aleph < bS := by dsimp only [bS]; simp only [thcOffNu, thcOffMu] at h1 h2 ⊢; omega
        refine hne_blk ⟨2 * N + (k - thcOffMu N M aleph), by omega⟩ ?_
        have hv := thcEmbSel_val (N := N) (M := M) (aleph := aleph) ⟨2 * N + (k - thcOffMu N M aleph), by omega⟩
        change (eSel ⟨2 * N + (k - thcOffMu N M aleph), _⟩).val = _ at hv
        rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; dsimp only [bS] at hlt_b; omega)] at hv
        dsimp only at hv; omega
      have hnot_nu : ¬(thcOffNu N M aleph ≤ k ∧ k < thcOffRem N M aleph) := by
        rintro ⟨h1, h2⟩
        have hlt_b : k - thcOffNu N M aleph < bS := by dsimp only [bS]; simp only [thcOffRem, thcOffNu, thcOffMu] at h1 h2 ⊢; omega
        refine hne_blk ⟨2 * N + bS + (k - thcOffNu N M aleph), by omega⟩ ?_
        have hv := thcEmbSel_val (N := N) (M := M) (aleph := aleph) ⟨2 * N + bS + (k - thcOffNu N M aleph), by omega⟩
        change (eSel ⟨2 * N + bS + (k - thcOffNu N M aleph), _⟩).val = _ at hv
        rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; dsimp only [bS] at hlt_b ⊢; omega),
            ite_eq_left (by dsimp; dsimp only [bS] at hlt_b ⊢; omega)] at hv
        dsimp only at hv; omega
      have hnot_sig : k ≠ thcOffSig N M aleph := fun h ↦ hne_blk ⟨2 * N + (bS + bS), by omega⟩ (by
        have hv := thcEmbSel_val (N := N) (M := M) (aleph := aleph) ⟨2 * N + (bS + bS), by omega⟩
        change (eSel ⟨2 * N + (bS + bS), _⟩).val = _ at hv
        rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), ite_eq_left rfl] at hv
        exact hv.trans (by omega))
      have hnot_tau : k ≠ thcOffTau N M aleph := fun h ↦ hne_blk ⟨2 * N + (bS + bS) + 1, by omega⟩ (by
        have hv := thcEmbSel_val (N := N) (M := M) (aleph := aleph) ⟨2 * N + (bS + bS) + 1, by omega⟩
        change (eSel ⟨2 * N + (bS + bS) + 1, _⟩).val = _ at hv
        rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_left rfl] at hv
        exact hv.trans (by omega))
      have hnot_sw : k ≠ thcOffSw N M aleph := fun h ↦ hne_blk ⟨2 * N + (bS + bS) + 2, by omega⟩ (by
        have hv := thcEmbSel_val (N := N) (M := M) (aleph := aleph) ⟨2 * N + (bS + bS) + 2, by omega⟩
        change (eSel ⟨2 * N + (bS + bS) + 2, _⟩).val = _ at hv
        rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), ite_eq_left rfl] at hv
        exact hv.trans (by omega))
      have hk : k < thcOffMu N M aleph ∨ (thcOffRem N M aleph ≤ k ∧ k < thcOffSig N M aleph) := by
        have hq := q.isLt; dsimp only [m] at hq; unfold thcBlockAncillasDef thcWQ at hq
        simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffS0] at hnot_mu hnot_nu hnot_sig hnot_tau hnot_sw ⊢; omega
      let qBlk : Wire (thcBlockAncillasDef N M aleph) := ⟨k, by have hq := q.isLt; dsimp only [m] at hq; omega⟩
      change mkBlockState N M aleph good idx coin keep alt s0 s1 swAl sgn is2 mu nu rem sig tau swPair qBlk =
             mkBlockState N M aleph good idx coin keep alt s0 s1 swAl sgn is2 mu' nu' rem sig' tau' sw' qBlk
      rcases hk with hlo | ⟨hrm1, hrm2⟩
      · have hlt_is2 : k ≤ thcOffS0 N M aleph + 4 := by unfold thcOffMu at hlo; omega
        by_cases c0 : k = 0
        · rw [mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c0, mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c0]
        · by_cases c1 : k < 1 + thcNFlat N M
          · rw [mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - 1) (by dsimp [qBlk]; omega) (by omega),
                mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - 1) (by dsimp [qBlk]; omega) (by omega)]
          · by_cases c2 : k < 1 + thcNFlat N M + aleph
            · rw [mbs_coin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨k - (1 + thcNFlat N M), by omega⟩ (by dsimp [qBlk]; omega),
                  mbs_coin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨k - (1 + thcNFlat N M), by omega⟩ (by dsimp [qBlk]; omega)]
            · by_cases c3 : k < 1 + thcNFlat N M + aleph + aleph
              · rw [mbs_keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - (1 + thcNFlat N M + aleph)) (by dsimp [qBlk]; omega) (by omega),
                    mbs_keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - (1 + thcNFlat N M + aleph)) (by dsimp [qBlk]; omega) (by omega)]
              · by_cases c4 : k < thcOffS0 N M aleph
                · rw [mbs_alt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - (1 + thcNFlat N M + aleph + aleph)) (by dsimp [qBlk]; omega) (by unfold thcOffS0 at c4; omega),
                      mbs_alt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - (1 + thcNFlat N M + aleph + aleph)) (by dsimp [qBlk]; omega) (by unfold thcOffS0 at c4; omega)]
                · by_cases c5 : k = thcOffS0 N M aleph
                  · rw [mbs_s0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c5, mbs_s0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c5]
                  · by_cases c6 : k = thcOffS0 N M aleph + 1
                    · rw [mbs_s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c6, mbs_s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c6]
                    · by_cases c7 : k = thcOffS0 N M aleph + 2
                      · rw [mbs_swAl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c7, mbs_swAl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c7]
                      · by_cases c8 : k = thcOffS0 N M aleph + 3
                        · rw [mbs_sgn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c8, mbs_sgn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c8]
                        · have c9 : k = thcOffS0 N M aleph + 4 := by omega
                          rw [mbs_is2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c9, mbs_is2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c9]
      · rw [mbs_rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - thcOffRem N M aleph) (by dsimp only [qBlk]; omega) (by unfold thcOffSig at hrm2; omega),
            mbs_rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (k - thcOffRem N M aleph) (by dsimp only [qBlk]; omega) (by unfold thcOffSig at hrm2; omega)]
  let body0 := mkBodyBits N bS x mu nu sig tau swPair
  let mb := 2 * N + (bS + bS) + 2 + 1
  let fSel : BitAssignment 3 → Unitary (2 ^ mb) := fun s ↦
    if s 0 = 1 then 1
    else
      let ph := if s 1 = 1 then (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) else 1
      let op := if s 2 = 1 then
          orbitalReflectOnBody hN w bS K (thcAngFn k1 k2) * (thcSelectBodySwap N bS * orbitalReflectOnBody hN w bS K (thcAngFn k1 k2))
        else orbitalReflectOnBody hN w bS K (thcAngFn k1 k2)
      ph * op
  have hbd_ket : (blockDiagUnitary fSel).1 *ᵥ ket (Fin.addCases body0 ctrl3) =
      ∑ l : Fin (2 ^ mb), ((fSel ctrl3).1 *ᵥ ket body0) l • ket (Fin.addCases (basisBits mb l) ctrl3) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hc : (fun j : Fin 3 ↦ basisBits (mb + 3) ((basisBits (mb + 3)).symm (Fin.addCases body0 ctrl3)) (Fin.natAdd mb j)) = ctrl3 := by
      rw [Equiv.apply_symm_apply]; funext j; exact Fin.addCases_right ..
    have hb : (fun i : Fin mb ↦ basisBits (mb + 3) ((basisBits (mb + 3)).symm (Fin.addCases body0 ctrl3)) (Fin.castAdd 3 i)) = body0 := by
      rw [Equiv.apply_symm_apply]; funext i; exact Fin.addCases_left ..
    by_cases hrc : (fun j : Fin 3 ↦ basisBits (mb + 3) r (Fin.natAdd mb j)) = ctrl3
    · have hmat : (blockDiagUnitary fSel).1 r ((basisBits (mb + 3)).symm (Fin.addCases body0 ctrl3)) =
          (fSel ctrl3).1 ((basisBits mb).symm fun i ↦ basisBits (mb + 3) r (Fin.castAdd 3 i)) ((basisBits mb).symm body0) := by
        unfold blockDiagUnitary; unfold blockDiagMat; dsimp only
        rw [hc, ite_eq_left hrc, hb]
      set rLo : Fin (2 ^ mb) := (basisBits mb).symm fun i ↦ basisBits (mb + 3) r (Fin.castAdd 3 i)
      have hrLo_bits : basisBits mb rLo = fun i ↦ basisBits (mb + 3) r (Fin.castAdd 3 i) :=
        Equiv.apply_symm_apply _ _
      rw [hmat, Finset.sum_eq_single rLo]
      · have hreq : r = (basisBits (mb + 3)).symm (Fin.addCases (basisBits mb rLo) ctrl3) := by
          apply (basisBits (mb + 3)).injective; rw [Equiv.apply_symm_apply]; funext i
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · rw [Fin.addCases_left, hrLo_bits]
          · rw [Fin.addCases_right]; exact congrFun hrc b
        simp only [ket, basisState, Pi.single_apply, if_pos hreq, mul_one]
      · intro l _ hl
        have hne : r ≠ (basisBits (mb + 3)).symm (Fin.addCases (basisBits mb l) ctrl3) := fun heq ↦
          hl ((basisBits mb).injective (by
            rw [hrLo_bits]; funext a
            have ha := congrFun (congrArg (basisBits (mb + 3)) heq) (Fin.castAdd 3 a)
            rw [Equiv.apply_symm_apply, Fin.addCases_left] at ha; exact ha.symm))
        simp only [ket, basisState, Pi.single_apply, if_neg hne, mul_zero]
      · simp
    · have h0 : (blockDiagUnitary fSel).1 r ((basisBits (mb + 3)).symm (Fin.addCases body0 ctrl3)) = 0 := by
        unfold blockDiagUnitary; unfold blockDiagMat; dsimp only
        rw [hc, if_neg hrc]
      rw [h0]
      exact (Finset.sum_eq_zero fun l _ ↦ by
        have hne : r ≠ (basisBits (mb + 3)).symm (Fin.addCases (basisBits mb l) ctrl3) := fun heq ↦ hrc (by
          funext j; have := congrFun (congrArg (basisBits (mb + 3)) heq) (Fin.natAdd mb j)
          rw [Equiv.apply_symm_apply, Fin.addCases_right] at this; exact this)
        simp only [hne, ↓reduceIte, mul_zero]).symm
  have hsum_lift : ∀ (mu' nu' : ℕ) (sig' tau' sw' : ZMod 2) (F : BitAssignment (2 * N) → ℂ),
      ∑ l : Fin (2 ^ mb), (∑ x' : BitAssignment (2 * N), F x' • ket (mkBodyBits N bS x' mu' nu' sig' tau' sw')) l •
        ket (Fin.addCases (basisBits mb l) ctrl3) =
      ∑ x' : BitAssignment (2 * N), F x' • ket (Fin.addCases (mkBodyBits N bS x' mu' nu' sig' tau' sw') ctrl3) := by
    intro mu' nu' sig' tau' sw' F
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem ((basisBits mb).symm (mkBodyBits N bS x' mu' nu' sig' tau' sw')) (Finset.mem_univ _)]
    · dsimp only [mb]; simp only [ket, basisState, Pi.single_apply, ite_true, Equiv.apply_symm_apply, mul_one, one_smul]
    · intro l _ hl
      dsimp only [mb] at hl ⊢
      simp only [ket, basisState, Pi.single_apply, if_neg hl, mul_zero, zero_smul]
  have hloc_in : (fun i ↦ mkF x mu nu sig tau swPair (eSel i)) = Fin.addCases body0 ctrl3 :=
    funext (hread_sel x mu nu sig tau swPair)
  have hph_act : ∀ (v : Fin (2 ^ mb) → ℂ),
      (if sgn = 1 then (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) else 1).1 *ᵥ v =
      (if sgn = 1 then (-1 : ℂ) else 1) • v := fun v ↦ by
    by_cases hs : sgn = 1
    · rw [ite_eq_left hs, ite_eq_left hs]; ext r; simp [Matrix.neg_mulVec, Matrix.one_mulVec]
    · rw [ite_eq_right hs, ite_eq_right hs]; simp
  by_cases hg : good = 1
  · rw [ite_eq_left hg]
    have hbody_eq : (thcSelectUnitary hN w bS K (thcAngFn k1 k2)).1 *ᵥ ket (fun i ↦ mkF x mu nu sig tau swPair (eSel i)) =
        ∑ _ : Fin 1, (1 : ℂ) • ket (Fin.addCases body0 ctrl3) := by
      rw [hloc_in]; change (blockDiagUnitary fSel).1 *ᵥ ket (Fin.addCases body0 ctrl3) = _
      rw [hbd_ket]; dsimp only [fSel]
      have hc0 : ctrl3 0 = 1 := hg
      rw [ite_eq_left hc0, OneMemClass.coe_one, Matrix.one_mulVec, Fin.sum_univ_one, one_smul]
      rw [Finset.sum_eq_single_of_mem ((basisBits mb).symm body0) (Finset.mem_univ _)]
      · dsimp only [mb]; simp only [ket, basisState, Pi.single_apply, ite_true, Equiv.apply_symm_apply, one_smul]
      · intro l _ hl; dsimp only [mb] at hl ⊢; simp [ket, basisState, Pi.single_apply, hl, hl.symm]
    have hres := embed_apply_ket_of_sub eSel (thcSelectUnitary hN w bS K (thcAngFn k1 k2))
      (mkF x mu nu sig tau swPair) _ _ hbody_eq
    rw [Fin.sum_univ_one, one_smul] at hres
    have hfix : writeReg (mkF x mu nu sig tau swPair) eSel (Fin.addCases body0 ctrl3) = mkF x mu nu sig tau swPair := hwrite_sel x mu nu sig tau swPair
    rwa [hfix] at hres
  · rw [ite_eq_right hg]
    let ph : ℂ := if sgn = 1 then -1 else 1
    by_cases h2 : is2 = 0
    · rw [ite_eq_left h2]
      have hbody_eq : (thcSelectUnitary hN w bS K (thcAngFn k1 k2)).1 *ᵥ ket (fun i ↦ mkF x mu nu sig tau swPair (eSel i)) =
          ∑ x' : BitAssignment (2 * N),
            (ph * deintOrbReflMat hN beth k1 k2 mu sig ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x)) •
              ket (Fin.addCases (mkBodyBits N bS x' mu nu sig tau swPair) ctrl3) := by
        rw [hloc_in]; change (blockDiagUnitary fSel).1 *ᵥ ket (Fin.addCases body0 ctrl3) = _
        rw [hbd_ket]
        have hf_eq : fSel ctrl3 =
            (if sgn = 1 then (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) else 1) *
            orbitalReflectOnBody hN w bS K (thcAngFn k1 k2) := by
          dsimp only [fSel]
          rw [ite_eq_right (show ctrl3 0 ≠ 1 from hg), ite_eq_right (show ctrl3 2 ≠ 1 by change is2 ≠ 1; rw [h2]; decide)]; rfl
        rw [hf_eq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hph_act,
          orbitalReflectOnBody_apply_ket hN beth k1 k2 x mu nu hmu sig tau swPair, Finset.smul_sum]
        simp_rw [smul_smul]
        exact hsum_lift mu nu sig tau swPair _
      have hres := embed_apply_ket_of_sub eSel (thcSelectUnitary hN w bS K (thcAngFn k1 k2))
        (mkF x mu nu sig tau swPair) _ _ hbody_eq
      exact hres.trans (Finset.sum_congr rfl fun x' _ ↦ by rw [hwrite_sel])
    · have h21 : is2 = 1 := (bit_cases is2).resolve_left h2
      rw [ite_eq_right h2]
      have hsp_ket : ∀ (y : BitAssignment (2 * N)),
          (thcSelectBodySwap N bS).1 *ᵥ ket (mkBodyBits N bS y mu nu sig tau swPair) =
          ket (mkBodyBits N bS y nu mu tau sig (swPair + 1)) := fun y ↦ by
        unfold thcSelectBodySwap
        have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole mb)
          ⟨thcPairSwapFun N bS, thcPairSwapFun N bS, thcPairSwapFun_invol N bS, thcPairSwapFun_invol N bS⟩
          (mkBodyBits N bS y mu nu sig tau swPair)
        rw [QRegister.whole_embedUnitary] at h
        have hw : writeReg (mkBodyBits N bS y mu nu sig tau swPair) (QRegister.whole mb)
            (thcPairSwapFun N bS fun j ↦ mkBodyBits N bS y mu nu sig tau swPair (QRegister.whole mb j)) =
            thcPairSwapFun N bS (mkBodyBits N bS y mu nu sig tau swPair) := funext fun i ↦ writeReg_apply_reg ..
        change _ = ket (writeReg (mkBodyBits N bS y mu nu sig tau swPair) (QRegister.whole mb)
            (thcPairSwapFun N bS fun j ↦ mkBodyBits N bS y mu nu sig tau swPair (QRegister.whole mb j))) at h
        rw [hw, mkBodyBits_swap] at h; exact h
      have hbody_eq : (thcSelectUnitary hN w bS K (thcAngFn k1 k2)).1 *ᵥ ket (fun i ↦ mkF x mu nu sig tau swPair (eSel i)) =
          ∑ x' : BitAssignment (2 * N),
            (ph * (deintOrbReflMat hN beth k1 k2 nu tau * deintOrbReflMat hN beth k1 k2 mu sig)
              ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x)) •
              ket (Fin.addCases (mkBodyBits N bS x' nu mu tau sig (swPair + 1)) ctrl3) := by
        rw [hloc_in]; change (blockDiagUnitary fSel).1 *ᵥ ket (Fin.addCases body0 ctrl3) = _
        rw [hbd_ket]
        have hf_eq : fSel ctrl3 =
            (if sgn = 1 then (⟨-(1 : Operator _), by simp [Matrix.conjTranspose_neg]⟩ : Unitary _) else 1) *
            (orbitalReflectOnBody hN w bS K (thcAngFn k1 k2) *
              (thcSelectBodySwap N bS * orbitalReflectOnBody hN w bS K (thcAngFn k1 k2))) := by
          dsimp only [fSel]
          rw [ite_eq_right (show ctrl3 0 ≠ 1 from hg), ite_eq_left (show ctrl3 2 = 1 from h21)]; rfl
        rw [hf_eq]
        simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [hph_act, orbitalReflectOnBody_apply_ket hN beth k1 k2 x mu nu hmu sig tau swPair,
          Matrix.mulVec_sum, Matrix.mulVec_sum]
        have hinner : ∀ y : BitAssignment (2 * N),
            (orbitalReflectOnBody hN w bS K (thcAngFn k1 k2)).1 *ᵥ
              ((thcSelectBodySwap N bS).1 *ᵥ
                (deintOrbReflMat hN beth k1 k2 mu sig ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x) •
                  ket (mkBodyBits N bS y mu nu sig tau swPair))) =
            ∑ x' : BitAssignment (2 * N),
              (deintOrbReflMat hN beth k1 k2 mu sig ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x) *
                deintOrbReflMat hN beth k1 k2 nu tau ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm y)) •
                ket (mkBodyBits N bS x' nu mu tau sig (swPair + 1)) := fun y ↦ by
          rw [Matrix.mulVec_smul, hsp_ket, Matrix.mulVec_smul,
            orbitalReflectOnBody_apply_ket hN beth k1 k2 y nu mu (hnu h21) tau sig (swPair + 1),
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun x' _ ↦ by rw [smul_smul]
        rw [Finset.sum_congr rfl fun y _ ↦ hinner y, Finset.sum_comm]
        have hcomp : ∑ x' : BitAssignment (2 * N), ∑ y : BitAssignment (2 * N),
            (deintOrbReflMat hN beth k1 k2 mu sig ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x) *
              deintOrbReflMat hN beth k1 k2 nu tau ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm y)) •
              ket (mkBodyBits N bS x' nu mu tau sig (swPair + 1)) =
            ∑ x' : BitAssignment (2 * N),
              (deintOrbReflMat hN beth k1 k2 nu tau * deintOrbReflMat hN beth k1 k2 mu sig)
                ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x) •
                ket (mkBodyBits N bS x' nu mu tau sig (swPair + 1)) :=
          Finset.sum_congr rfl fun x' _ ↦ by
            rw [← Finset.sum_smul]; congr 1
            rw [Matrix.mul_apply, ← Equiv.sum_comp (basisBits (2 * N)).symm]
            exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
        rw [hcomp, Finset.smul_sum]
        simp_rw [smul_smul]
        exact hsum_lift nu mu tau sig (swPair + 1) _
      have hres := embed_apply_ket_of_sub eSel (thcSelectUnitary hN w bS K (thcAngFn k1 k2))
        (mkF x mu nu sig tau swPair) _ _ hbody_eq
      exact hres.trans (Finset.sum_congr rfl fun x' _ ↦ by rw [hwrite_sel])

/-- Clean helper: `X` on wire `0` flips `mkBlockState`'s `good` bit. -/
private theorem embed_X0_mkBlockState {N M aleph : ℕ} (g : ZMod 2) (i : ℕ) (c : BitAssignment aleph)
    (k a : ℕ) (s0 s1 swA sg i2 : ZMod 2) (mu nu rm : ℕ) (si ta swP : ZMod 2) :
    let m := thcBlockAncillasDef N M aleph
    let eG : QRegister 1 m := QRegister.singleton ⟨0, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; omega⟩
    (eG.embedUnitary (Circuit.X (0 : Wire 1)).eval).1 *ᵥ
      ket (mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP) =
    ket (mkBlockState N M aleph (g + 1) i c k a s0 s1 swA sg i2 mu nu rm si ta swP) := by
  intro m eG
  have h1 := embed_apply_ket_of_sub eG (Circuit.X (0 : Wire 1)).eval
    (mkBlockState N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP)
    (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ _ ↦ g + 1) (by
      rw [Fin.sum_univ_one, one_smul, ket_X]; congr 1; funext j; fin_cases j
      simp only [Function.update_self]; exact congrArg (· + 1) (mbs_good N M aleph g i c k a s0 s1 swA sg i2 mu nu rm si ta swP _ rfl))
  rw [Fin.sum_univ_one, one_smul] at h1; rw [h1]; congr 1; funext q
  by_cases hq0 : q.val = 0
  · have heq : q = eG 0 := Fin.ext (by simp [eG, hq0])
    rw [heq, writeReg_apply_reg]; exact (mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp [eG])).symm
  · rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨j, hj⟩ ↦ by
      fin_cases j; exact hq0 (by simpa [eG] using (congrArg Fin.val hj).symm))]
    unfold mkBlockState; rw [if_neg hq0, if_neg hq0]

/-- Exact helper: `Pg g` projects onto `γ 0 = basisBits 1 g 0`. -/
private theorem proj0_ket {m : ℕ} (hm : 0 < m) (g : Fin (2 ^ 1)) (γ : BitAssignment m) :
    (QRegister.singleton (⟨0, hm⟩ : Wire m)).basisOutcomeProjector g *ᵥ ket γ =
      if γ ⟨0, hm⟩ = basisBits 1 g 0 then ket γ else 0 := by
  rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
  have heq : (QRegister.singleton (⟨0, hm⟩ : Wire m)).extractIndex ((basisBits m).symm γ) = g ↔
      γ ⟨0, hm⟩ = basisBits 1 g 0 := by
    constructor
    · intro h; simpa [QRegister.extractIndex] using congrFun (congrArg (basisBits 1) h) 0
    · intro h; apply (basisBits 1).injective; funext j; fin_cases j
      simpa [QRegister.extractIndex] using h
  by_cases h : γ ⟨0, hm⟩ = basisBits 1 g 0 <;> simp [h, heq]

/-- Exact helper: coordinate read of `Pg g *ᵥ v`. -/
private theorem proj0_mulVec_apply {m : ℕ} (hm : 0 < m) (g : Fin (2 ^ 1)) (v : Fin (2 ^ m) → ℂ)
    (r : Fin (2 ^ m)) :
    ((QRegister.singleton (⟨0, hm⟩ : Wire m)).basisOutcomeProjector g *ᵥ v) r =
      if basisBits m r ⟨0, hm⟩ = basisBits 1 g 0 then v r else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
  · have hd := congrFun (proj0_ket hm g (basisBits m r)) r
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hd
    by_cases h : basisBits m r ⟨0, hm⟩ = basisBits 1 g 0
    · rw [ite_eq_left h] at hd ⊢; simp only [Pi.single_apply, ite_true] at hd; rw [hd, one_mul]
    · rw [ite_eq_right h] at hd ⊢; simp only [Pi.zero_apply] at hd; rw [hd, zero_mul]
  · intro c _ hcr
    have hd := congrFun (proj0_ket hm g (basisBits m c)) r
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hd
    by_cases h : basisBits m c ⟨0, hm⟩ = basisBits 1 g 0
    · rw [ite_eq_left h] at hd; simp only [Pi.single_apply, if_neg hcr.symm] at hd; rw [hd, zero_mul]
    · rw [ite_eq_right h] at hd; rw [Pi.zero_apply] at hd; rw [hd, zero_mul]
  · simp

set_option maxHeartbeats 800000 in
/-- Exact helper: `thcPrepareUnitary` commutes `Pg` through `uFlip * uTri * uAlias` and decomposes
`U_P |0^m⟩ = ψGood + ψBad` with exact `ψGood` sum and `‖ψBad‖² = 1 - pOk`! -/
private theorem thc_prepare_decomp {N M aleph beth : ℕ} (hd2 : 2 ≤ thcNumTerms N M)
    (keep : Fin (thcNumTerms N M) → ℕ) (alt : Fin (thcNumTerms N M) → Fin (thcNumTerms N M))
    (sgn : Fin (thcNumTerms N M) → Bool)
    (hkeep_lt : ∀ i, keep i < 2 ^ aleph) :
    let d := thcNumTerms N M
    let nF := thcNFlat N M
    let bS := thcBSel N M
    let bN := thcBNu M
    let nS := thcNS M
    let m := thcBlockAncillasDef N M aleph
    let keepN : ℕ → ℕ := fun j ↦ if h : j < d then keep ⟨j, h⟩ else 0
    let altN : ℕ → ℕ := fun j ↦ if h : j < d then (alt ⟨j, h⟩).val else 0
    let sgnN : ℕ → Bool := fun j ↦ if h : j < d then sgn ⟨j, h⟩ else false
    let tbl : ℕ → ℕ := fun j ↦ packAliasWord nF aleph (keepN j) (altN j) (sgnN j) (sgnN (altN j))
    let v0 : Fin (2 ^ m) → ℂ := (thcPrepareUnitary N M aleph beth tbl).1 *ᵥ ket (fun _ : Fin m ↦ (0 : ZMod 2))
    let hm0 : 0 < m := by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; omega
    let Pg (g : Fin (2 ^ 1)) := (QRegister.singleton (⟨0, hm0⟩ : Wire m)).basisOutcomeProjector g
    let ψGood := Pg 0 *ᵥ v0
    let ψBad := Pg 1 *ᵥ v0
    ∃ (cGood : ℂ) (nuOf remOf : ℕ → ℕ),
      (d : ℝ) * ‖cGood‖ ^ 2 = thcAAProb N M beth ∧
      v0 = ψGood + ψBad ∧
      (∀ b : BitAssignment m, (b ⟨0, hm0⟩ = 0 → ψBad ((basisBits m).symm b) = 0) ∧
        (b ⟨0, hm0⟩ = 1 → ψGood ((basisBits m).symm b) = 0)) ∧
      (star ψBad ⬝ᵥ ψBad) = ((1 - thcAAProb N M beth : ℝ) : ℂ) ∧
      ψGood = (cGood * (√(2 ^ aleph : ℝ) : ℂ)⁻¹ * (√(8 : ℝ) : ℂ)⁻¹) •
        ∑ i : Fin d, ∑ coin : BitAssignment aleph, ∑ σ : ZMod 2, ∑ τ : ZMod 2, ∑ swP : ZMod 2,
          let kept := bitsVal coin < keep i
          let iOut := if kept then i.val else (alt i).val
          let altOut := if kept then (alt i).val else i.val
          let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
          let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
          let swAl : ZMod 2 := ((decide (¬kept)).toNat : ZMod 2)
          ket (if iOut < N then
            mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0
              iOut (nuOf iOut) (remOf iOut) σ τ swP
          else
            let p := triDecode bN (iOut - N)
            mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 1
              (if swP = 0 then N + p.1 else N + p.2) (if swP = 0 then N + p.2 else N + p.1) p.1
              (if swP = 0 then σ else τ) (if swP = 0 then τ else σ) swP) := by
  intro d nF bS bN nS m keepN altN sgnN tbl v0 hm0 Pg ψGood ψBad
  have hd_le : d ≤ 2 ^ nF := Nat.le_pow_clog (by decide) d
  have hd_pos : 0 < d := by omega
  let rF := thcRFlat N M
  let ruF := thcRuFlat N M aleph
  let bPh := nF - rF - ruF
  have hnF_eq : rF + (ruF + bPh) = nF := thcRFlat_add_ru_add_bPh N M aleph
  obtain ⟨cGood, cBad, hamp, hcGood_sq, hcBad_sq⟩ := aaPrepExactOnFlag_zero_probs N M beth hd2
  have htri_nu_rem : ∀ (j : ℕ), j < N → j < d →
      ∃ nuJ remJ : ℕ,
        (triSymmUnitary N M).1 *ᵥ ket (mkTriState nF bS nS j 0 0 0 0 0 0 0) =
          (√(8 : ℝ) : ℂ)⁻¹ • ∑ sig : ZMod 2, ∑ tau : ZMod 2, ∑ swP : ZMod 2,
            ket (mkTriState nF bS nS j 0 j nuJ remJ sig tau swP) := fun j hj hd' ↦ by
    have h := triSymmUnitary_apply_good N M j hd'; dsimp only at h; rwa [ite_eq_left hj] at h
  let nuOf (j : ℕ) : ℕ :=
    if h : j < N ∧ j < d then Classical.choose (htri_nu_rem j h.1 h.2)
    else if j < d then N + (triDecode bN (j - N)).2 else 0
  let remOf (j : ℕ) : ℕ :=
    if h : j < N ∧ j < d then Classical.choose (Classical.choose_spec (htri_nu_rem j h.1 h.2))
    else if j < d then (triDecode bN (j - N)).1 else 0
  let eAA := thcEmbAA N M aleph
  let eAl := thcEmbAlias N M aleph
  let eTr := thcEmbTri N M aleph
  let eG : QRegister 1 m := QRegister.singleton ⟨0, hm0⟩
  let uAA := eAA.embedUnitary (aaPrepExactOnFlagUnitary nF (thcBCat beth) d
    (quantizeAngle (thcBCat beth) (aaExactAngle ((d : ℝ) / (2 ^ nF : ℝ)))))
  let uMark := if d < 2 ^ nF then eAA.embedUnitary (cmpLtConstUnitary nF d)
               else eG.embedUnitary (Circuit.X (0 : Wire 1)).eval
  let uAlias := eAl.embedUnitary (flatAliasUnitary rF ruF bPh aleph d tbl)
  let uTri := eTr.embedUnitary (triSymmUnitary N M)
  let uFlip := eG.embedUnitary (Circuit.X (0 : Wire 1)).eval
  have hwrite_aa : ∀ (i' : Fin (2 ^ nF)) (g : ZMod 2),
      writeReg (fun _ : Fin m ↦ (0 : ZMod 2)) eAA
        (fun q : Fin (nF + 1) ↦ if h : q.val < nF then basisBits nF i' ⟨q.val, h⟩ else g) =
      mkBlockState N M aleph g i'.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 := fun i' g ↦ by
    funext q
    by_cases hq0 : q.val = 0
    · have heq : q = eAA (Fin.natAdd nF 0) := Fin.ext (by
        rw [thcEmbAA_val, ite_eq_right (by simp only [Fin.val_natAdd]; omega)]; exact hq0)
      rw [heq, writeReg_apply_reg, dite_eq_right (by simp [Fin.val_natAdd])]
      exact (mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [thcEmbAA_val, ite_eq_right (by simp only [Fin.val_natAdd]; omega)])).symm
    · by_cases hqi : q.val < 1 + nF
      · have heq : q = eAA (Fin.castAdd 1 ⟨q.val - 1, by omega⟩) := Fin.ext (by
          rw [thcEmbAA_val, ite_eq_left (by simp [Fin.val_castAdd]; omega)]; simp [Fin.val_castAdd]; omega)
        rw [heq, writeReg_apply_reg, dite_eq_left (by simp [Fin.val_castAdd]; omega)]
        rw [mbs_idx N M aleph g i'.val _ 0 0 0 0 0 0 0 0 0 0 0 0 0 _ (q.val - 1)
          (by rw [thcEmbAA_val, ite_eq_left (by simp [Fin.val_castAdd]; omega)]; simp [Fin.val_castAdd]) (by omega)]
        exact (testBit_eq_basisBits i'.isLt ⟨q.val - 1, by omega⟩).symm
      · rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨a, ha⟩ ↦ by
          have hv := congrArg Fin.val ha; rw [thcEmbAA_val] at hv
          have := a.isLt; split_ifs at hv <;> omega)]
        have hq := q.isLt; dsimp only [m] at hq
        unfold thcBlockAncillasDef thcWQ at hq
        by_cases h1 : q.val < 1 + nF + aleph
        · rw [mbs_coin N M aleph g i'.val _ 0 0 0 0 0 0 0 0 0 0 0 0 0 q ⟨q.val - (1 + nF), by omega⟩ (by dsimp only; omega)]
        · by_cases h2 : q.val < 1 + nF + aleph + aleph
          · simpa using (mbs_keep N M aleph g i'.val _ 0 0 0 0 0 0 0 0 0 0 0 0 0 q (q.val - (1 + nF + aleph)) (by omega) (by omega)).symm
          · by_cases h3 : q.val < thcOffS0 N M aleph
            · simpa using (mbs_alt N M aleph g i'.val _ 0 0 0 0 0 0 0 0 0 0 0 0 0 q (q.val - (1 + nF + aleph + aleph)) (by omega) (by simp only [thcOffS0] at h3 ⊢; omega)).symm
            · by_cases h4 : q.val = thcOffS0 N M aleph
              · exact (mbs_s0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h4).symm
              · by_cases h5 : q.val = thcOffS0 N M aleph + 1
                · exact (mbs_s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h5).symm
                · by_cases h6 : q.val = thcOffS0 N M aleph + 2
                  · exact (mbs_swAl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h6).symm
                  · by_cases h7 : q.val = thcOffS0 N M aleph + 3
                    · exact (mbs_sgn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q h7).symm
                    · exact (mbs_zero_tail N M aleph g i'.val _ 0 0 0 0 0 0 q (by omega)).symm
  have hread_aa : ∀ (g : ZMod 2) (i' : ℕ) (q : Fin (nF + 1)),
      mkBlockState N M aleph g i' (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 (eAA q) =
        if q.val < nF then ((i'.testBit q.val).toNat : ZMod 2) else g := fun g i' q ↦ by
    have hv := thcEmbAA_val (N := N) (M := M) (aleph := aleph) q
    by_cases hq : q.val < nF
    · rw [ite_eq_left hq] at hv ⊢; exact mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q.val hv hq
    · rw [ite_eq_right hq] at hv ⊢; exact mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv
  have hmark_aa : (uMark * uAA).1 *ᵥ ket (fun _ : Fin m ↦ (0 : ZMod 2)) =
      (∑ i : Fin (2 ^ nF), (if i.val < d then cGood else 0) •
        ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) +
      (∑ i : Fin (2 ^ nF), (if d ≤ i.val then cBad else 0) •
        ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) := by
    have hAA_eq : uAA.1 *ᵥ ket (fun _ : Fin m ↦ (0 : ZMod 2)) =
        ∑ i : Fin (2 ^ nF), (if i.val < d then cGood else cBad) •
          ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) := by
      have h0 := aaPrepExactOnFlagUnitary_apply_zero nF (thcBCat beth) d
        (quantizeAngle (thcBCat beth) (aaExactAngle ((d : ℝ) / (2 ^ nF : ℝ)))) hd_le
      have hres := embed_apply_ket_of_sub eAA _ (fun _ : Fin m ↦ (0 : ZMod 2))
        (fun i : Fin (2 ^ nF) ↦ if i.val < d then cGood else cBad)
        (fun i : Fin (2 ^ nF) ↦ fun q : Fin (nF + 1) ↦ if h : q.val < nF then basisBits nF i ⟨q.val, h⟩ else 0)
        (by exact h0.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hamp i]))
      exact hres.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hwrite_aa i 0])
    have hM_ket : ∀ i : Fin (2 ^ nF),
        uMark.1 *ᵥ ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) =
        ket (mkBlockState N M aleph (if i.val < d then 1 else 0) i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) := fun i ↦ by
      dsimp only [uMark]
      by_cases hlt : d < 2 ^ nF
      · rw [ite_eq_left hlt]
        have hfn_eq : (fun q : Fin (nF + 1) ↦ mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 (eAA q)) =
            (fun q : Fin (nF + 1) ↦ if h : q.val < nF then basisBits nF i ⟨q.val, h⟩ else 0) :=
          funext fun q ↦ by
            rw [hread_aa]; by_cases hq : q.val < nF
            · rw [ite_eq_left hq, dite_eq_left hq]; exact testBit_eq_basisBits i.isLt ⟨q.val, hq⟩
            · rw [ite_eq_right hq, dite_eq_right hq]
        have hcmp : (cmpLtConstUnitary nF d).1 *ᵥ
            ket (fun q : Fin (nF + 1) ↦ if h : q.val < nF then basisBits nF i ⟨q.val, h⟩ else 0) =
            ket (fun q : Fin (nF + 1) ↦ if h : q.val < nF then basisBits nF i ⟨q.val, h⟩ else if i.val < d then 1 else 0) := by
          unfold cmpLtConstUnitary; dsimp only
          rw [← QRegister.whole_embedUnitary (bitPermUnitary _), embedUnitary_bitPermUnitary_mulVec_ket]
          congr 1; funext q
          rw [show q = QRegister.whole (nF + 1) q from rfl, writeReg_apply_reg]
          dsimp only [Equiv.coe_fn_mk]
          have hw : ∀ x : Wire (nF + 1), (QRegister.whole (nF + 1)).wires x = x := fun _ ↦ rfl
          simp_rw [hw]
          by_cases hq : q.val < nF
          · have hne : q ≠ Fin.natAdd nF 0 := fun heq ↦ by have := congrArg Fin.val heq; simp [Fin.val_natAdd] at this; omega
            rw [Function.update_of_ne hne, dite_eq_left hq, dite_eq_left hq]
          · have heq : q = Fin.natAdd nF 0 := Fin.ext (by simp [Fin.val_natAdd]; omega)
            rw [heq, Function.update_self, dite_eq_right (by simp [Fin.val_natAdd]),
              dite_eq_right (by simp [Fin.val_natAdd]), zero_add, Nat.mod_eq_of_lt hlt]
            have hbv : bitsVal (fun j : Fin nF ↦ if h : (Fin.castAdd 1 j).val < nF then basisBits nF i ⟨(Fin.castAdd 1 j).val, h⟩ else 0) = i.val := by
              have hf : (fun j : Fin nF ↦ if h : (Fin.castAdd 1 j).val < nF then basisBits nF i ⟨(Fin.castAdd 1 j).val, h⟩ else 0) = basisBits nF i :=
                funext fun j ↦ by simp [Fin.val_castAdd, j.isLt]
              rw [hf, bitsVal_basisBits]
            rw [hbv]
        have hres := embed_apply_ket_of_sub eAA (cmpLtConstUnitary nF d)
          (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)
          (fun _ : Fin 1 ↦ (1 : ℂ))
          (fun _ ↦ fun q : Fin (nF + 1) ↦ if h : q.val < nF then basisBits nF i ⟨q.val, h⟩ else if i.val < d then 1 else 0)
          (by rw [Fin.sum_univ_one, one_smul, hfn_eq, hcmp])
        rw [Fin.sum_univ_one, one_smul] at hres; rw [hres]; congr 1; funext q
        by_cases hq0 : q.val = 0
        · have heq : q = eAA (Fin.natAdd nF 0) := Fin.ext (by rw [thcEmbAA_val, ite_eq_right (by simp only [Fin.val_natAdd]; omega)]; exact hq0)
          rw [heq, writeReg_apply_reg, dite_eq_right (by simp [Fin.val_natAdd])]
          exact (mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [thcEmbAA_val, ite_eq_right (by simp only [Fin.val_natAdd]; omega)])).symm
        · by_cases hqi : q.val < 1 + nF
          · have heq : q = eAA (Fin.castAdd 1 ⟨q.val - 1, by omega⟩) := Fin.ext (by
              rw [thcEmbAA_val, ite_eq_left (by simp [Fin.val_castAdd]; omega)]; simp [Fin.val_castAdd]; omega)
            rw [heq, writeReg_apply_reg, dite_eq_left (by simp [Fin.val_castAdd]; omega)]
            rw [mbs_idx N M aleph _ i.val _ 0 0 0 0 0 0 0 0 0 0 0 0 0 _ (q.val - 1)
              (by rw [thcEmbAA_val, ite_eq_left (by simp [Fin.val_castAdd]; omega)]; simp [Fin.val_castAdd]) (by omega)]
            exact (testBit_eq_basisBits i.isLt ⟨q.val - 1, by omega⟩).symm
          · rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨a, ha⟩ ↦ by
              have hv := congrArg Fin.val ha; rw [thcEmbAA_val] at hv
              have := a.isLt; split_ifs at hv <;> omega)]
            unfold mkBlockState; rw [if_neg hq0, if_neg hq0]
      · rw [ite_eq_right hlt, embed_X0_mkBlockState, zero_add, ite_eq_left (by omega)]
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hAA_eq, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hM_ket]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < d
    · simp [hi, Nat.not_le.mpr hi]
    · simp [hi, Nat.le_of_not_lt hi]
  have hX_comm : ∀ (g : Fin (2 ^ 1)), Pg g * uFlip.1 = uFlip.1 * Pg (if g = 0 then 1 else 0) := fun g ↦ by
    apply matrix_ext_ket; intro γ
    have hXk : ∀ β : BitAssignment m, uFlip.1 *ᵥ ket β = ket (Function.update β ⟨0, hm0⟩ (β ⟨0, hm0⟩ + 1)) := fun β ↦ by
      have h1 := embed_apply_ket_of_sub eG (Circuit.X (0 : Wire 1)).eval β
        (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ _ ↦ β ⟨0, hm0⟩ + 1) (by
          rw [Fin.sum_univ_one, one_smul, ket_X]; congr 1; funext j; fin_cases j
          simp [eG, Function.update_self])
      rw [Fin.sum_univ_one, one_smul] at h1; rw [h1]; congr 1; funext q
      by_cases hq0 : q = ⟨0, hm0⟩
      · rw [hq0, Function.update_self, show (⟨0, hm0⟩ : Wire m) = eG 0 from rfl, writeReg_apply_reg]
      · rw [Function.update_of_ne hq0, writeReg_apply_of_not_mem _ _ _ _ (fun ⟨j, hj⟩ ↦ by fin_cases j; exact hq0 hj.symm)]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXk, proj0_ket, proj0_ket]
    fin_cases g <;> rcases bit_cases (γ ⟨0, hm0⟩) with hb | hb
    · simp only [Fin.zero_eta, ite_true, hb, basisBits1_zero, basisBits1_one,
        Function.update_self, zero_add, show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide,
        ite_false, Matrix.mulVec_zero]
    · simp only [Fin.zero_eta, ite_true, hb, basisBits1_zero, basisBits1_one,
        Function.update_self, show (1 : ZMod 2) + 1 = 0 by decide, ite_true, hXk]
    · simp only [Fin.mk_one, show (1 : Fin (2 ^ 1)) ≠ 0 by decide, ite_false, hb,
        basisBits1_zero, basisBits1_one, Function.update_self, zero_add, ite_true, hXk]
    · simp only [Fin.mk_one, show (1 : Fin (2 ^ 1)) ≠ 0 by decide, ite_false, hb,
        basisBits1_zero, basisBits1_one, Function.update_self, show (1 : ZMod 2) + 1 = 0 by decide,
        show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ite_false, Matrix.mulVec_zero]
  have hTr_comm : ∀ (g : Fin (2 ^ 1)), Pg g * uTri.1 = uTri.1 * Pg g := fun g ↦ by
    apply matrix_ext_ket; intro γ
    have hno0 : (⟨0, hm0⟩ : Wire m) ∉ Set.range eTr.wires := fun ⟨j, hj⟩ ↦ by
      have hv := congrArg Fin.val hj; rw [thcEmbTri_val] at hv
      simp only [thcOffIs2, thcOffS0] at hv; split_ifs at hv <;> omega
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj0_ket, QRegister.embedUnitary_val,
      embedMatrix_mulVec_ket, Matrix.mulVec_sum]
    by_cases hγ : γ ⟨0, hm0⟩ = basisBits 1 g 0
    · rw [ite_eq_left hγ, embedMatrix_mulVec_ket]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, proj0_ket, writeReg_apply_of_not_mem _ _ _ _ hno0, ite_eq_left hγ]
    · rw [ite_eq_right hγ, Matrix.mulVec_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, proj0_ket, writeReg_apply_of_not_mem _ _ _ _ hno0, ite_eq_right hγ, smul_zero]
  have hAl_comm : ∀ (g : Fin (2 ^ 1)), Pg g * uAlias.1 = uAlias.1 * Pg g := fun g ↦ by
    have hcomm := flatAliasUnitary_comm_proj_good rF ruF bPh aleph d tbl g
    dsimp only at hcomm
    apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj0_ket]
    have hloc_g : eAl (faIdxGood rF ruF bPh aleph) = ⟨0, hm0⟩ := Fin.ext (thcEmbAlias_val _)
    let Pf := (QRegister.singleton (faIdxGood rF ruF bPh aleph)).basisOutcomeProjector g
    have hPl_ket : ∀ α : BitAssignment (flatAliasWidth rF ruF bPh aleph),
        Pf *ᵥ ket α = if α (faIdxGood rF ruF bPh aleph) = basisBits 1 g 0 then ket α else 0 := fun α ↦ by
      rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
      have heq : (QRegister.singleton (faIdxGood rF ruF bPh aleph)).extractIndex ((basisBits _).symm α) = g ↔
          α (faIdxGood rF ruF bPh aleph) = basisBits 1 g 0 := by
        constructor
        · intro h; simpa [QRegister.extractIndex] using congrFun (congrArg (basisBits 1) h) 0
        · intro h; apply (basisBits 1).injective; funext j; fin_cases j; simpa [QRegister.extractIndex] using h
      by_cases h : α (faIdxGood rF ruF bPh aleph) = basisBits 1 g 0 <;> simp [h, heq]
    have hL : ∀ l, (Pf * (flatAliasUnitary rF ruF bPh aleph d tbl).1) l (localIdx eAl γ) =
        (if basisBits _ l (faIdxGood rF ruF bPh aleph) = basisBits 1 g 0 then 1 else 0) *
          (flatAliasUnitary rF ruF bPh aleph d tbl).1 l (localIdx eAl γ) := fun l ↦ by
      have h1 : (Pf *ᵥ ((flatAliasUnitary rF ruF bPh aleph d tbl).1 *ᵥ ket (basisBits _ (localIdx eAl γ)))) l =
          (Pf * (flatAliasUnitary rF ruF bPh aleph d tbl).1) l (localIdx eAl γ) := by
        rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
      rw [← h1]
      have hcol : (flatAliasUnitary rF ruF bPh aleph d tbl).1 *ᵥ ket (basisBits _ (localIdx eAl γ)) =
          ∑ l', (flatAliasUnitary rF ruF bPh aleph d tbl).1 l' (localIdx eAl γ) • ket (basisBits _ l') := by
        ext r; simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
      rw [hcol, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul, hPl_ket]
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · split_ifs <;> simp [ket, basisState, Pi.single_apply]
      · intro l' _ hl'; split_ifs <;> simp [ket, basisState, Pi.single_apply, hl'.symm]
      · simp
    have hR : ∀ l, ((flatAliasUnitary rF ruF bPh aleph d tbl).1 * Pf) l (localIdx eAl γ) =
        (if γ ⟨0, hm0⟩ = basisBits 1 g 0 then 1 else 0) *
          (flatAliasUnitary rF ruF bPh aleph d tbl).1 l (localIdx eAl γ) := fun l ↦ by
      have h1 : ((flatAliasUnitary rF ruF bPh aleph d tbl).1 *ᵥ (Pf *ᵥ ket (fun i ↦ γ (eAl i)))) l =
          ((flatAliasUnitary rF ruF bPh aleph d tbl).1 * Pf) l (localIdx eAl γ) := by
        rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
      rw [← h1, hPl_ket, hloc_g]
      split_ifs <;> simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
    dsimp only [uAlias]
    rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket, Matrix.mulVec_sum]
    by_cases hγ : γ ⟨0, hm0⟩ = basisBits 1 g 0
    · rw [ite_eq_left hγ, embedMatrix_mulVec_ket]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, proj0_ket, ← hloc_g, writeReg_apply_reg]
      have heq_l := (hL l).symm.trans ((congrFun (congrFun hcomm l) (localIdx eAl γ)).trans (hR l))
      rw [ite_eq_left hγ, one_mul] at heq_l
      by_cases hl : basisBits _ l (faIdxGood rF ruF bPh aleph) = basisBits 1 g 0
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, smul_zero]; rw [ite_eq_right hl, zero_mul] at heq_l; rw [← heq_l, zero_smul]
    · rw [ite_eq_right hγ, Matrix.mulVec_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, proj0_ket, ← hloc_g, writeReg_apply_reg]
      have heq_l := (hL l).symm.trans ((congrFun (congrFun hcomm l) (localIdx eAl γ)).trans (hR l))
      rw [ite_eq_right hγ, zero_mul] at heq_l
      by_cases hl : basisBits _ l (faIdxGood rF ruF bPh aleph) = basisBits 1 g 0
      · rw [ite_eq_left hl, one_mul] at heq_l; rw [heq_l, zero_smul]
      · rw [ite_eq_right hl, smul_zero]
  have hcomm_all : ∀ (g : Fin (2 ^ 1)) (w : Fin (2 ^ m) → ℂ),
      Pg g *ᵥ ((uFlip * (uTri * uAlias)).1 *ᵥ w) =
        (uFlip * (uTri * uAlias)).1 *ᵥ (Pg (if g = 0 then 1 else 0) *ᵥ w) := fun g w ↦ by
    calc Pg g *ᵥ ((uFlip * (uTri * uAlias)).1 *ᵥ w)
        = (Pg g * uFlip.1 * uTri.1 * uAlias.1) *ᵥ w := by simp only [Submonoid.coe_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (uFlip.1 * Pg (if g = 0 then 1 else 0) * uTri.1 * uAlias.1) *ᵥ w := by rw [hX_comm g]
      _ = (uFlip.1 * uTri.1 * Pg (if g = 0 then 1 else 0) * uAlias.1) *ᵥ w := by rw [Matrix.mul_assoc uFlip.1, hTr_comm, ← Matrix.mul_assoc]
      _ = (uFlip.1 * uTri.1 * uAlias.1 * Pg (if g = 0 then 1 else 0)) *ᵥ w := by rw [Matrix.mul_assoc (uFlip.1 * uTri.1), hAl_comm, ← Matrix.mul_assoc]
      _ = (uFlip * (uTri * uAlias)).1 *ᵥ (Pg (if g = 0 then 1 else 0) *ᵥ w) := by simp only [Submonoid.coe_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hv0_eq : v0 = (uFlip * (uTri * uAlias)).1 *ᵥ ((uMark * uAA).1 *ᵥ ket (fun _ : Fin m ↦ (0 : ZMod 2))) := by
    dsimp only [v0]; unfold thcPrepareUnitary; dsimp only
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    dsimp only [uFlip, uTri, uAlias, uMark, uAA, eG, eTr, eAl, eAA, nF, d, rF, ruF, bPh]
  refine ⟨cGood, nuOf, remOf, hcGood_sq, ?_, ?_, ?_, ?_⟩
  · -- `v0 = ψGood + ψBad`
    have hPsum : Pg 0 + Pg 1 = 1 := by
      apply matrix_ext_ket; intro γ
      rw [Matrix.add_mulVec, Matrix.one_mulVec, proj0_ket, proj0_ket, basisBits1_zero, basisBits1_one]
      rcases bit_cases (γ ⟨0, hm0⟩) with hb | hb
      · rw [hb, ite_eq_left rfl, ite_eq_right (by decide), add_zero]
      · rw [hb, ite_eq_right (by decide), ite_eq_left rfl, zero_add]
    calc v0 = (Pg 0 + Pg 1) *ᵥ v0 := by rw [hPsum, Matrix.one_mulVec]
      _ = ψGood + ψBad := Matrix.add_mulVec _ _ _
  · -- `ψ_support`
    intro b; constructor
    · intro hb0; dsimp only [ψBad]; rw [proj0_mulVec_apply, Equiv.apply_symm_apply, hb0, basisBits1_one, ite_eq_right (by decide)]
    · intro hb1; dsimp only [ψGood]; rw [proj0_mulVec_apply, Equiv.apply_symm_apply, hb1, basisBits1_zero, ite_eq_right (by decide)]
  · -- `star ψBad ⬝ᵥ ψBad = 1 - pOk`
    have hbad_eq : ψBad = (uFlip * (uTri * uAlias)).1 *ᵥ
        (∑ i : Fin (2 ^ nF), (if d ≤ i.val then cBad else 0) •
          ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) := by
      dsimp only [ψBad]; rw [hv0_eq, hcomm_all 1, ite_eq_right (by decide), hmark_aa,
        Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
      congr 1
      have h1 : ∀ i : Fin (2 ^ nF),
          Pg 0 *ᵥ ((if i.val < d then cGood else 0) •
            ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) = 0 := fun i ↦ by
        rw [Matrix.mulVec_smul, proj0_ket, mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl,
          basisBits1_zero, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), smul_zero]
      have h2 : ∀ i : Fin (2 ^ nF),
          Pg 0 *ᵥ ((if d ≤ i.val then cBad else 0) •
            ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
          (if d ≤ i.val then cBad else 0) •
            ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) := fun i ↦ by
        rw [Matrix.mulVec_smul, proj0_ket, mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl,
          basisBits1_zero, ite_eq_left rfl]
      rw [Finset.sum_congr rfl (fun i _ ↦ h1 i), Finset.sum_const_zero, zero_add,
          Finset.sum_congr rfl (fun i _ ↦ h2 i)]
    let wBad : Fin (2 ^ m) → ℂ := ∑ i : Fin (2 ^ nF), (if d ≤ i.val then cBad else 0) •
      ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)
    have huB : (uFlip * (uTri * uAlias)).1ᴴ * (uFlip * (uTri * uAlias)).1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (uFlip * (uTri * uAlias)).2.1
    rw [hbad_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, huB, Matrix.one_mulVec]
    have hmk_inj : ∀ i j : Fin (2 ^ nF),
        mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 =
        mkBlockState N M aleph 0 j.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 → i = j := fun i j hij ↦ by
      apply (basisBits nF).injective; funext q
      have hq := congrFun hij ⟨1 + q.val, by unfold thcBlockAncillasDef thcWQ; have := q.isLt; omega⟩
      rw [mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q.val rfl q.isLt, mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q.val rfl q.isLt] at hq
      rwa [← testBit_eq_basisBits i.isLt q, ← testBit_eq_basisBits j.isLt q]
    have hsum_w : star wBad ⬝ᵥ wBad = ∑ i : Fin (2 ^ nF),
        if d ≤ i.val then ((‖cBad‖ ^ 2 : ℝ) : ℂ) else 0 := by
      dsimp only [wBad]
      simp_rw [star_sum, sum_dotProduct, dotProduct_sum, star_smul, smul_dotProduct, dotProduct_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · have hk1 : star (ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) ⬝ᵥ
            ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) = 1 := by
          simp [dotProduct, ket, basisState, Pi.single_apply]
        rw [hk1]; by_cases hi : d ≤ i.val
        · simp [hi, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        · simp [hi]
      · intro j _ hji
        have hne : (basisBits m).symm (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) ≠
            (basisBits m).symm (mkBlockState N M aleph 0 j.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) :=
          fun h ↦ hji (hmk_inj i j ((basisBits m).symm.injective h)).symm
        have hk0 : star (ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) ⬝ᵥ
            ket (mkBlockState N M aleph 0 j.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) = 0 := by
          dsimp only [dotProduct, ket, basisState]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr : r = (basisBits (thcBlockAncillasDef N M aleph)).symm (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)
          · subst hr; dsimp only [m] at hne; simp [Pi.single_apply, hne, Ne.symm hne]
          · simp [Pi.single_apply, hr, Ne.symm hr]
        rw [hk0, smul_zero, smul_zero]
      · simp
    rw [hsum_w, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ d ≤ i.val).card = 2 ^ nF - d := by
      have hc1 : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ i.val < d).card = d := by
        have hbij : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ i.val < d).card = (Finset.range d).card :=
          Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hd_le⟩, by simp [Finset.mem_range.mp ha], rfl⟩)
        rw [hbij, Finset.card_range]
      have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ nF))))
        (p := fun i ↦ i.val < d)
      have hnot : (Finset.univ.filter fun i : Fin (2 ^ nF) ↦ ¬(i.val < d)) =
          Finset.univ.filter fun i : Fin (2 ^ nF) ↦ d ≤ i.val := by ext i; simp
      rw [hc1, hnot, Finset.card_fin] at ht; omega
    rw [hcard]; exact_mod_cast hcBad_sq
  · -- Explicit `ψGood` formula!
    have hψ_good_raw : ψGood = (uFlip * (uTri * uAlias)).1 *ᵥ
        (∑ i : Fin (2 ^ nF), (if i.val < d then cGood else 0) •
          ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) := by
      dsimp only [ψGood]; rw [hv0_eq, hcomm_all 0, ite_eq_left rfl, hmark_aa,
        Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
      congr 1
      have h1 : ∀ i : Fin (2 ^ nF),
          Pg 1 *ᵥ ((if i.val < d then cGood else 0) •
            ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
          (if i.val < d then cGood else 0) •
            ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) := fun i ↦ by
        rw [Matrix.mulVec_smul, proj0_ket, mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl,
          basisBits1_one, ite_eq_left rfl]
      have h2 : ∀ i : Fin (2 ^ nF),
          Pg 1 *ᵥ ((if d ≤ i.val then cBad else 0) •
            ket (mkBlockState N M aleph 0 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) = 0 := fun i ↦ by
        rw [Matrix.mulVec_smul, proj0_ket, mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl,
          basisBits1_one, ite_eq_right (by decide : (0 : ZMod 2) ≠ 1), smul_zero]
      rw [Finset.sum_congr rfl (fun i _ ↦ h1 i),
          Finset.sum_congr rfl (fun i _ ↦ h2 i), Finset.sum_const_zero, add_zero]
    have hread_al : ∀ (g : ZMod 2) (i' : ℕ) (c : BitAssignment aleph) (k' a' : ℕ)
        (s0' s1' swA' sg' i2' : ZMod 2) (mu' nu' rm' : ℕ) (si' ta' swP' : ZMod 2)
        (q : Fin (flatAliasWidth rF ruF bPh aleph)),
        mkBlockState N M aleph g i' c k' a' s0' s1' swA' sg' i2' mu' nu' rm' si' ta' swP' (eAl q) =
          mkFaState rF ruF bPh aleph g i' c k' a' s0' s1' swA' sg' q := by
      intro g i' c k' a' s0' s1' swA' sg' i2' mu' nu' rm' si' ta' swP' q
      have hq : (eAl q).val = q.val := thcEmbAlias_val (N := N) (M := M) (aleph := aleph) q
      have hql : q.val < 1 + nF + aleph + aleph + nF + 4 := by
        have h := q.isLt
        change q.val < 1 + (rF + (ruF + bPh)) + aleph + aleph + (rF + (ruF + bPh)) + 4 at h
        omega
      simp only [mkFaState, hnF_eq]
      by_cases h0 : q.val = 0
      · rw [ite_eq_left h0]; exact mbs_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
      · rw [ite_eq_right h0]
        by_cases h1 : q.val < 1 + nF
        · rw [dite_eq_left h1]; exact mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q.val - 1) (by omega) (by omega)
        · rw [dite_eq_right h1]
          by_cases h2 : q.val < 1 + nF + aleph
          · rw [dite_eq_left h2]; exact mbs_coin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨q.val - (1 + nF), by omega⟩ (by simp only [thcOffMu, thcOffNu, thcOffRem, thcOffSig, thcOffTau, thcOffSw, thcOffIs2, thcOffSign, thcOffGood, thcOffS0]; omega)
          · rw [dite_eq_right h2]
            by_cases h3 : q.val < 1 + nF + aleph + aleph
            · rw [ite_eq_left h3]; exact mbs_keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q.val - (1 + nF + aleph)) (by omega) (by omega)
            · rw [ite_eq_right h3]
              by_cases h4 : q.val < 1 + nF + aleph + aleph + nF
              · rw [ite_eq_left h4]; exact mbs_alt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q.val - (1 + nF + aleph + aleph)) (by omega) (by omega)
              · rw [ite_eq_right h4]
                by_cases h5 : q.val = 1 + nF + aleph + aleph + nF
                · rw [ite_eq_left h5]; exact mbs_s0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by unfold thcOffS0; omega)
                · rw [ite_eq_right h5]
                  by_cases h6 : q.val = 1 + nF + aleph + aleph + nF + 1
                  · rw [ite_eq_left h6]; exact mbs_s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by unfold thcOffS0; omega)
                  · rw [ite_eq_right h6]
                    by_cases h7 : q.val = 1 + nF + aleph + aleph + nF + 2
                    · rw [ite_eq_left h7]; exact mbs_swAl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by unfold thcOffS0; omega)
                    · rw [ite_eq_right h7]; exact mbs_sgn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by unfold thcOffS0; omega)
    have hwrite_al : ∀ (g : ZMod 2) (i' : ℕ) (c : BitAssignment aleph) (k' a' : ℕ)
        (s0' s1' swA' sg' : ZMod 2) (g2 : ZMod 2) (i2 : ℕ) (c2 : BitAssignment aleph) (k2 a2 : ℕ)
        (s02 s12 swA2 sg2 : ZMod 2),
        writeReg (mkBlockState N M aleph g i' c k' a' s0' s1' swA' sg' 0 0 0 0 0 0 0) eAl
          (mkFaState rF ruF bPh aleph g2 i2 c2 k2 a2 s02 s12 swA2 sg2) =
        mkBlockState N M aleph g2 i2 c2 k2 a2 s02 s12 swA2 sg2 0 0 0 0 0 0 0 := fun g i' c k' a' s0' s1' swA' sg' g2 i2 c2 k2 a2 s02 s12 swA2 sg2 ↦ by
      funext q
      by_cases hmem : q ∈ Set.range eAl.wires
      · rcases hmem with ⟨j, rfl⟩; rw [writeReg_apply_reg, hread_al]
      · rw [writeReg_apply_of_not_mem _ _ _ _ hmem]
        have hge : thcOffS0 N M aleph + 4 ≤ q.val := by
          by_contra hlt; push Not at hlt
          exact hmem ⟨⟨q.val, by
            change q.val < 1 + (rF + (ruF + bPh)) + aleph + aleph + (rF + (ruF + bPh)) + 4
            rw [hnF_eq]; unfold thcOffS0 at hlt; omega⟩,
            Fin.ext (thcEmbAlias_val _)⟩
        rw [mbs_zero_tail _ _ _ _ _ _ _ _ _ _ _ _ q hge, mbs_zero_tail _ _ _ _ _ _ _ _ _ _ _ _ q hge]
    have hread_tr : ∀ (g : ZMod 2) (i' : ℕ) (c : BitAssignment aleph) (k' a' : ℕ)
        (s0' s1' swA' sg' i2' : ZMod 2) (mu' nu' rm' : ℕ) (si' ta' swP' : ZMod 2)
        (q : Fin (triTargetWidth nF bS nS)),
        mkBlockState N M aleph g i' c k' a' s0' s1' swA' sg' i2' mu' nu' rm' si' ta' swP' (eTr q) =
          mkTriState nF bS nS i' i2' mu' nu' rm' si' ta' swP' q := fun g i' c k' a' s0' s1' swA' sg' i2' mu' nu' rm' si' ta' swP' q ↦ by
      have hv : (eTr q).val = if q.val < nF then 1 + q.val else thcOffIs2 N M aleph + (q.val - nF) :=
        thcEmbTri_val (N := N) (M := M) (aleph := aleph) q
      have hqt := q.isLt; unfold triTargetWidth at hqt
      unfold mkTriState
      by_cases h1 : q.val < nF
      · rw [ite_eq_left h1] at hv ⊢; exact mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q.val hv h1
      · rw [ite_eq_right h1] at hv ⊢
        by_cases h2 : q.val = nF
        · rw [ite_eq_left h2]; exact mbs_is2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [thcOffIs2] at hv ⊢; omega)
        · rw [ite_eq_right h2]
          by_cases h3 : q.val < nF + 1 + bS
          · rw [ite_eq_left h3]; exact mbs_mu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q.val - (nF + 1)) (by simp only [thcOffMu, thcOffIs2, thcOffS0] at hv ⊢; omega) (by omega)
          · rw [ite_eq_right h3]
            by_cases h4 : q.val < nF + 1 + bS + bS
            · rw [ite_eq_left h4]; exact mbs_nu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q.val - (nF + 1 + bS)) (by simp only [thcOffNu, thcOffMu, thcOffIs2, thcOffS0] at hv ⊢; omega) (by omega)
            · rw [ite_eq_right h4]
              by_cases h5 : q.val < nF + 1 + bS + bS + nS
              · rw [ite_eq_left h5]; exact mbs_rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q.val - (nF + 1 + bS + bS)) (by simp only [thcOffRem, thcOffNu, thcOffMu, thcOffIs2, thcOffS0] at hv ⊢; omega) (by omega)
              · rw [ite_eq_right h5]
                by_cases h6 : q.val = nF + 1 + bS + bS + nS
                · rw [ite_eq_left h6]; exact mbs_sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffIs2, thcOffS0] at hv ⊢; omega)
                · rw [ite_eq_right h6]
                  by_cases h7 : q.val = nF + 1 + bS + bS + nS + 1
                  · rw [ite_eq_left h7]; exact mbs_tau _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffIs2, thcOffS0] at hv ⊢; omega)
                  · rw [ite_eq_right h7]; exact mbs_swP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [thcOffSw, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffIs2, thcOffS0] at hv ⊢; omega)
    have hwrite_tr : ∀ (g : ZMod 2) (i' : ℕ) (c : BitAssignment aleph) (k' a' : ℕ)
        (s0' s1' swA' sg' i2' : ZMod 2) (mu' nu' rm' : ℕ) (si' ta' swP' : ZMod 2)
        (i22 : ZMod 2) (mu2 nu2 rm2 : ℕ) (si2 ta2 swP2 : ZMod 2),
        writeReg (mkBlockState N M aleph g i' c k' a' s0' s1' swA' sg' i2' mu' nu' rm' si' ta' swP') eTr
          (mkTriState nF bS nS i' i22 mu2 nu2 rm2 si2 ta2 swP2) =
        mkBlockState N M aleph g i' c k' a' s0' s1' swA' sg' i22 mu2 nu2 rm2 si2 ta2 swP2 := by
      intro g i' c k' a' s0' s1' swA' sg' i2' mu' nu' rm' si' ta' swP' i22 mu2 nu2 rm2 si2 ta2 swP2
      funext q
      by_cases hmem : q ∈ Set.range eTr.wires
      · rcases hmem with ⟨j, rfl⟩; rw [writeReg_apply_reg, hread_tr]
      · rw [writeReg_apply_of_not_mem _ _ _ _ hmem]
        have hnot2 : ¬(thcOffIs2 N M aleph ≤ q.val) := fun h1 ↦ by
          have hq := q.isLt
          have hlt_t : nF + (q.val - thcOffIs2 N M aleph) < triTargetWidth nF bS nS := by
            dsimp only [nF, bS, nS]
            unfold triTargetWidth thcBlockAncillasDef thcWQ thcOffIs2 thcOffS0 at *; omega
          have hv : (eTr ⟨nF + (q.val - thcOffIs2 N M aleph), hlt_t⟩).val =
              if (nF + (q.val - thcOffIs2 N M aleph)) < nF then 1 + (nF + (q.val - thcOffIs2 N M aleph))
              else thcOffIs2 N M aleph + ((nF + (q.val - thcOffIs2 N M aleph)) - nF) :=
            thcEmbTri_val (N := N) (M := M) (aleph := aleph) ⟨nF + (q.val - thcOffIs2 N M aleph), hlt_t⟩
          rw [ite_eq_right (by omega)] at hv
          exact hmem ⟨⟨nF + (q.val - thcOffIs2 N M aleph), hlt_t⟩, Fin.ext (by omega)⟩
        unfold mkBlockState
        have hlt_is2 : q.val < thcOffS0 N M aleph + 4 := by unfold thcOffIs2 at hnot2; omega
        by_cases c0 : q.val = 0
        · simp [c0]
        · by_cases c1 : q.val < 1 + thcNFlat N M
          · simp [c0, c1]
          · by_cases c2 : q.val < 1 + thcNFlat N M + aleph
            · simp [c0, c1, c2]
            · by_cases c3 : q.val < 1 + thcNFlat N M + aleph + aleph
              · simp [c0, c1, c2, c3]
              · by_cases c4 : q.val < thcOffS0 N M aleph
                · simp [c0, c1, c2, c3, c4]
                · by_cases c5 : q.val = thcOffS0 N M aleph
                  · simp [c0, c1, c2, c3, c4, c5]
                  · by_cases c6 : q.val = thcOffS0 N M aleph + 1
                    · simp [c0, c1, c2, c3, c4, c5, c6]
                    · by_cases c7 : q.val = thcOffS0 N M aleph + 2
                      · simp [c0, c1, c2, c3, c4, c5, c6, c7]
                      · simp [c0, c1, c2, c3, c4, c5, c6, c7, show q.val = thcOffS0 N M aleph + 3 by omega]
    have hterm : ∀ (i : Fin d),
        (uFlip * (uTri * uAlias)).1 *ᵥ
          ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) =
        ((√(2 ^ aleph : ℝ) : ℂ)⁻¹ * (√(8 : ℝ) : ℂ)⁻¹) •
          ∑ coin : BitAssignment aleph, ∑ σ : ZMod 2, ∑ τ : ZMod 2, ∑ swP : ZMod 2,
            let kept := bitsVal coin < keep i
            let iOut := if kept then i.val else (alt i).val
            let altOut := if kept then (alt i).val else i.val
            let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
            let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
            let swAl : ZMod 2 := ((decide (¬kept)).toNat : ZMod 2)
            ket (if iOut < N then
              mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0
                iOut (nuOf iOut) (remOf iOut) σ τ swP
            else
              let p := triDecode bN (iOut - N)
              mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 1
                (if swP = 0 then N + p.1 else N + p.2) (if swP = 0 then N + p.2 else N + p.1) p.1
                (if swP = 0 then σ else τ) (if swP = 0 then τ else σ) swP) := fun i ↦ by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hal := flatAliasUnitary_apply_good rF ruF bPh aleph d hd_pos keepN altN sgnN
        (fun j hj ↦ by dsimp [keepN]; rw [dite_eq_left hj]; exact hkeep_lt ⟨j, hj⟩)
        i.val i.isLt (by rw [hnF_eq]; exact hd_le)
      have hstep1 : uAlias.1 *ᵥ ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0) =
          (√(2 ^ aleph : ℝ) : ℂ)⁻¹ • ∑ coin : BitAssignment aleph,
            let kept := bitsVal coin < keep i
            let iOut := if kept then i.val else (alt i).val
            let altOut := if kept then (alt i).val else i.val
            let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
            let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
            ket (mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out
              ((decide (¬kept)).toNat : ZMod 2) s0Out 0 0 0 0 0 0 0) := by
        have hsub := embed_apply_ket_of_sub eAl (flatAliasUnitary rF ruF bPh aleph d tbl)
          (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)
          (fun _ : BitAssignment aleph ↦ (√(2 ^ aleph : ℝ) : ℂ)⁻¹)
          (fun coin ↦
            let kept := bitsVal coin < keepN i.val
            let iOut := if kept then i.val else altN i.val
            let altOut := if kept then altN i.val else i.val
            let s0Out := ((if kept then sgnN i.val else sgnN (altN i.val)).toNat : ZMod 2)
            let s1Out := ((if kept then sgnN (altN i.val) else sgnN i.val).toNat : ZMod 2)
            mkFaState rF ruF bPh aleph 1 iOut coin (keepN i.val) altOut
              s0Out s1Out ((decide (¬kept)).toNat : ZMod 2) s0Out)
          (by rw [show (fun q ↦ mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0 (eAl q)) =
              mkFaState rF ruF bPh aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 from
                funext (hread_al 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)]
              have htbl : tbl = fun j ↦ packAliasWord (rF + (ruF + bPh)) aleph (keepN j) (altN j) (sgnN j) (sgnN (altN j)) := by
                dsimp only [tbl]; rw [hnF_eq]
              dsimp only at hal
              rw [htbl, hal, Finset.smul_sum])
        rw [hsub, Finset.smul_sum]
        refine Finset.sum_congr rfl fun coin _ ↦ congrArg (fun x ↦ (√(2 ^ aleph : ℝ) : ℂ)⁻¹ • ket x) ?_
        rw [hwrite_al]; dsimp only [keepN, altN, sgnN]
        have hi_lt : i.val < d := i.isLt
        have hia_lt : (alt i).val < d := (alt i).isLt
        simp only [dite_eq_left hi_lt, Fin.eta, dite_eq_left hia_lt]
      have hstep23 : ∀ coin : BitAssignment aleph,
          uFlip.1 *ᵥ (uTri.1 *ᵥ ket (let kept := bitsVal coin < keep i
            let iOut := if kept then i.val else (alt i).val
            let altOut := if kept then (alt i).val else i.val
            let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
            let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
            mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out
              ((decide (¬kept)).toNat : ZMod 2) s0Out 0 0 0 0 0 0 0)) =
          (√(8 : ℝ) : ℂ)⁻¹ • ∑ σ : ZMod 2, ∑ τ : ZMod 2, ∑ swP : ZMod 2,
            let kept := bitsVal coin < keep i
            let iOut := if kept then i.val else (alt i).val
            let altOut := if kept then (alt i).val else i.val
            let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
            let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
            let swAl : ZMod 2 := ((decide (¬kept)).toNat : ZMod 2)
            ket (if iOut < N then
              mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0
                iOut (nuOf iOut) (remOf iOut) σ τ swP
            else
              let p := triDecode bN (iOut - N)
              mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 1
                (if swP = 0 then N + p.1 else N + p.2) (if swP = 0 then N + p.2 else N + p.1) p.1
                (if swP = 0 then σ else τ) (if swP = 0 then τ else σ) swP) := fun coin ↦ by
        set kept := bitsVal coin < keep i
        set iOut := if kept then i.val else (alt i).val
        set altOut := if kept then (alt i).val else i.val
        set s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
        set s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
        set swAl : ZMod 2 := ((decide (¬kept)).toNat : ZMod 2)
        have hiOut_lt : iOut < d := by dsimp only [iOut]; split_ifs <;> [exact i.isLt; exact (alt i).isLt]
        have hXk : ∀ (i2' : ZMod 2) (mu' nu' rm' : ℕ) (σ τ swP : ZMod 2),
            uFlip.1 *ᵥ ket (mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out i2' mu' nu' rm' σ τ swP) =
            ket (mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out i2' mu' nu' rm' σ τ swP) := by
          intro i2' mu' nu' rm' σ τ swP
          have h10 : (1 : ZMod 2) + 1 = 0 := by decide
          have h := embed_X0_mkBlockState (N := N) (M := M) (aleph := aleph) 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out i2' mu' nu' rm' σ τ swP
          rwa [h10] at h
        by_cases hN_i : iOut < N
        · have hnu_eq : nuOf iOut = Classical.choose (htri_nu_rem iOut hN_i hiOut_lt) := dite_eq_left ⟨hN_i, hiOut_lt⟩
          have hrem_eq : remOf iOut = Classical.choose (Classical.choose_spec (htri_nu_rem iOut hN_i hiOut_lt)) := dite_eq_left ⟨hN_i, hiOut_lt⟩
          have htr := Classical.choose_spec (Classical.choose_spec (htri_nu_rem iOut hN_i hiOut_lt))
          have hsub := embed_apply_ket_of_sub eTr (triSymmUnitary N M)
            (mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0 0 0 0 0 0 0)
            (fun _ : ZMod 2 × ZMod 2 × ZMod 2 ↦ (√(8 : ℝ) : ℂ)⁻¹)
            (fun p ↦ mkTriState nF bS nS iOut 0 iOut (nuOf iOut) (remOf iOut) p.1 p.2.1 p.2.2)
            (by rw [show (fun q ↦ mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0 0 0 0 0 0 0 (eTr q)) =
                mkTriState nF bS nS iOut 0 0 0 0 0 0 0 from funext (hread_tr 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0 0 0 0 0 0 0)]
                rw [htr, hnu_eq, hrem_eq, Finset.smul_sum]; simp_rw [Finset.smul_sum]
                rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl)
          rw [hsub, Matrix.mulVec_sum]
          simp_rw [Matrix.mulVec_smul, hwrite_tr, hXk]
          rw [← Finset.smul_sum, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_)
          rw [ite_eq_left hN_i]
        · have htr := triSymmUnitary_apply_good N M iOut hiOut_lt
          dsimp only at htr; rw [ite_eq_right hN_i] at htr
          let p := triDecode bN (iOut - N)
          have hsub := embed_apply_ket_of_sub eTr (triSymmUnitary N M)
            (mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0 0 0 0 0 0 0)
            (fun _ : ZMod 2 × ZMod 2 × ZMod 2 ↦ (√(8 : ℝ) : ℂ)⁻¹)
            (fun q ↦ mkTriState nF bS nS iOut 1 (if q.2.2 = 0 then N + p.1 else N + p.2)
              (if q.2.2 = 0 then N + p.2 else N + p.1) p.1
              (if q.2.2 = 0 then q.1 else q.2.1) (if q.2.2 = 0 then q.2.1 else q.1) q.2.2)
            (by rw [show (fun q ↦ mkBlockState N M aleph 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0 0 0 0 0 0 0 (eTr q)) =
                mkTriState nF bS nS iOut 0 0 0 0 0 0 0 from funext (hread_tr 1 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0 0 0 0 0 0 0)]
                rw [htr, Finset.smul_sum]; simp_rw [Finset.smul_sum]
                rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl)
          rw [hsub, Matrix.mulVec_sum]
          simp_rw [Matrix.mulVec_smul, hwrite_tr, hXk]
          rw [← Finset.smul_sum, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_)
          rw [ite_eq_right hN_i]
      rw [hstep1, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum]
      simp_rw [hstep23, ← Finset.smul_sum, smul_smul]
    rw [hψ_good_raw, Matrix.mulVec_sum, Finset.smul_sum]
    calc ∑ i : Fin (2 ^ nF), (uFlip * (uTri * uAlias)).1 *ᵥ ((if i.val < d then cGood else 0) •
            ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0))
        = ∑ i : Fin (2 ^ nF), if i.val < d then
            cGood • ((uFlip * (uTri * uAlias)).1 *ᵥ
              ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0))
          else 0 := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hlt : i.val < d
            · rw [ite_eq_left hlt, ite_eq_left hlt, Matrix.mulVec_smul]
            · rw [ite_eq_right hlt, ite_eq_right hlt, zero_smul, Matrix.mulVec_zero]
      _ = ∑ i : Fin d, cGood • ((uFlip * (uTri * uAlias)).1 *ᵥ
            ket (mkBlockState N M aleph 1 i.val (fun _ ↦ 0) 0 0 0 0 0 0 0 0 0 0 0 0 0)) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin d ↦ x.val) h))
              (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [hterm i, smul_smul, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- Exact zero-error (`εSynth = 0`) qubitized block-encoding theorem for
`U = W_sys† · U_P† · U_S · U_P · W_sys` on `2*N + thcBlockAncillasDef N M aleph` qubits! -/
theorem thc_block_encoding_eq {N M aleph beth : ℕ} (hN : 0 < N) (hbeth : 1 ≤ beth)
    (hd2 : 2 ≤ thcNumTerms N M) (thc : THCFactorization N M)
    (t : Fin N → ℝ) (k1 : Fin N → Fin N → ℤ) (k2 : Fin M → Fin N → ℤ)
    (hchi : ∀ μ, thc.chi μ = givensLeaf beth (k2 μ))
    (hT' : thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (givensLeaf beth (k1 ℓ)) (givensLeaf beth (k1 ℓ)))
    (hpos : 0 < ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|)
    (hj1 : ∀ ℓ, ∃ j : ℕ, |t ℓ| = j * ((∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|) /
      ((thcNumTerms N M : ℝ) * 2 ^ aleph)))
    (hj2 : ∀ μ ν, μ < ν → ∃ j : ℕ, |thc.zeta μ ν| = j * ((∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|) /
      ((thcNumTerms N M : ℝ) * 2 ^ aleph)))
    (hj3 : ∀ μ, ∃ j : ℕ, |thc.zeta μ μ| = 2 * j * ((∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|) /
      ((thcNumTerms N M : ℝ) * 2 ^ aleph))) :
    let d := thcNumTerms N M
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    let pOk := thcAAProb N M beth
    let c0 := (∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν
    let α := lamRep / pOk
    let c := c0 - lamRep * (1 - pOk) / pOk
    let m := thcBlockAncillasDef N M aleph
    let rSys : QRegister (2 * N) (2 * N + m) := QRegister.block 0 (2 * N) (by omega)
    let rBlock : QRegister m (2 * N + m) := QRegister.block (2 * N) m le_rfl
    let Wsys := rSys.embedUnitary (fDeinterleave N N le_rfl).eval
    let UP := rBlock.embedUnitary
    let US := (thcEmbSel N M aleph).embedUnitary
      (thcSelectUnitary hN (thcWAng beth) (thcBSel N M) (thcKSel N M) (thcAngFn k1 k2))
    ∃ tbl : ℕ → ℕ,
      let U := star Wsys * (star (UP (thcPrepareUnitary N M aleph beth tbl)) *
        (US * (UP (thcPrepareUnitary N M aleph beth tbl) * Wsys)))
      IsQubitizedBlockEncodingUnitary α
        (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) U := by
  intro d lamRep pOk c0 α c m rSys rBlock Wsys UP US
  let nF := thcNFlat N M
  let bN := thcBNu M
  let u := fun ℓ ↦ givensLeaf beth (k1 ℓ)
  obtain ⟨W, keep, alt, _, hkeep_lt, hkeep_exact, hlcu⟩ :=
    thc_flat_alias_lcu_exact thc t u hT' hpos hj1 hj2 hj3
  let keepN : ℕ → ℕ := fun j ↦ if h : j < d then keep ⟨j, h⟩ else 0
  let altN : ℕ → ℕ := fun j ↦ if h : j < d then (alt ⟨j, h⟩).val else 0
  let sgnN : ℕ → Bool := fun j ↦ if h : j < d then thcFlatSign thc t ⟨j, h⟩ else false
  let tbl : ℕ → ℕ := fun j ↦ packAliasWord nF aleph (keepN j) (altN j) (sgnN j) (sgnN (altN j))
  refine ⟨tbl, ?_⟩
  let U_P := thcPrepareUnitary N M aleph beth tbl
  let U := star Wsys * (star (UP U_P) * (US * (UP U_P * Wsys)))
  have hpOk_pos : 0 < pOk := thcAAProb_pos N M beth
  have hα_pos : 0 < α := div_pos hpos hpOk_pos
  have hS_h : US.1ᴴ = US.1 := by
    dsimp only [US]; rw [QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose,
      thcSelectUnitary_hermitian]
  have hU_herm : U.1ᴴ = U.1 := by
    change ((star Wsys * (star (UP U_P) * (US * (UP U_P * Wsys)))).1)ᴴ = _
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul,
      show ∀ X : Unitary (2 ^ (2 * N + m)), (star X).1 = X.1ᴴ from fun _ ↦ rfl,
      Matrix.conjTranspose_conjTranspose, hS_h, Matrix.mul_assoc]; rfl
  refine ⟨hα_pos, hU_herm, ?_⟩
  have hm0 : 0 < m := by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; omega
  have hd_le : d ≤ 2 ^ nF := Nat.le_pow_clog (by decide) d
  obtain ⟨cGood, nuOf, remOf, hcGood_sq, hv0_split, hψ_support, hψ_bad_norm, hψ_good_eq⟩ :=
    thc_prepare_decomp (N := N) (M := M) (aleph := aleph) (beth := beth) hd2 keep alt (thcFlatSign thc t) hkeep_lt
  let v0 : Fin (2 ^ m) → ℂ := U_P.1 *ᵥ ket (fun _ : Fin m ↦ (0 : ZMod 2))
  let Pg (g : Fin (2 ^ 1)) := (QRegister.singleton (⟨0, hm0⟩ : Wire m)).basisOutcomeProjector g
  let ψGood := Pg 0 *ᵥ v0
  let ψBad := Pg 1 *ᵥ v0
  let Wf := (fDeinterleave N N le_rfl).eval
  let mkGoodKet (i : Fin d) (coin : BitAssignment aleph) (σ τ swP : ZMod 2) : BitAssignment m :=
    let kept := bitsVal coin < keep i
    let iOut := if kept then i.val else (alt i).val
    let altOut := if kept then (alt i).val else i.val
    let s0Out := ((if kept then thcFlatSign thc t i else thcFlatSign thc t (alt i)).toNat : ZMod 2)
    let s1Out := ((if kept then thcFlatSign thc t (alt i) else thcFlatSign thc t i).toNat : ZMod 2)
    let swAl : ZMod 2 := ((decide (¬kept)).toNat : ZMod 2)
    if iOut < N then
      mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0
        iOut (nuOf iOut) (remOf iOut) σ τ swP
    else
      let p := triDecode bN (iOut - N)
      mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 1
        (if swP = 0 then N + p.1 else N + p.2) (if swP = 0 then N + p.2 else N + p.1) p.1
        (if swP = 0 then σ else τ) (if swP = 0 then τ else σ) swP
  have hmkGood_inj : ∀ (i i' : Fin d) (coin coin' : BitAssignment aleph) (σ τ swP σ' τ' swP' : ZMod 2),
      mkGoodKet i coin σ τ swP = mkGoodKet i' coin' σ' τ' swP' →
      i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP = swP' := by
    intro i i' coin coin' σ τ swP σ' τ' swP' heq
    have hrd_idx : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2),
        bitsVal (fun j : Fin nF ↦ mkGoodKet a c0 s t0 w ⟨1 + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩) =
          (if bitsVal c0 < keep a then a.val else (alt a).val) := fun a c0 s t0 w ↦ by
      have hf : (fun j : Fin nF ↦ mkGoodKet a c0 s t0 w ⟨1 + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩) =
          fun j : Fin nF ↦ (((if bitsVal c0 < keep a then a.val else (alt a).val).testBit j.val).toNat : ZMod 2) :=
        funext fun j ↦ by dsimp only [mkGoodKet]; split_ifs <;> exact mbs_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j.val rfl j.isLt
      rw [hf]; exact bitsVal_testBit_lt (lt_of_lt_of_le (by split_ifs <;> [exact a.isLt; exact (alt a).isLt]) hd_le)
    have hrd_alt : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2),
        bitsVal (fun j : Fin nF ↦ mkGoodKet a c0 s t0 w ⟨1 + nF + aleph + aleph + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩) =
          (if bitsVal c0 < keep a then (alt a).val else a.val) := fun a c0 s t0 w ↦ by
      have hf : (fun j : Fin nF ↦ mkGoodKet a c0 s t0 w ⟨1 + nF + aleph + aleph + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩) =
          fun j : Fin nF ↦ (((if bitsVal c0 < keep a then (alt a).val else a.val).testBit j.val).toNat : ZMod 2) :=
        funext fun j ↦ by dsimp only [mkGoodKet]; split_ifs <;> exact mbs_alt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j.val rfl j.isLt
      rw [hf]; exact bitsVal_testBit_lt (lt_of_lt_of_le (by split_ifs <;> [exact (alt a).isLt; exact a.isLt]) hd_le)
    have hrd_swAl : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2),
        mkGoodKet a c0 s t0 w ⟨thcOffS0 N M aleph + 2, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffS0; omega⟩ =
          ((decide (¬(bitsVal c0 < keep a))).toNat : ZMod 2) := fun a c0 s t0 w ↦ by
      dsimp only [mkGoodKet]; split_ifs <;> exact mbs_swAl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    have hrd_coin : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2) (j : Fin aleph),
        mkGoodKet a c0 s t0 w ⟨1 + nF + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩ = c0 j :=
      fun a c0 s t0 w j ↦ by dsimp only [mkGoodKet]; split_ifs <;> exact mbs_coin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j rfl
    have hrd_swP : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2),
        mkGoodKet a c0 s t0 w ⟨thcOffSw N M aleph, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffSw thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0; omega⟩ = w :=
      fun a c0 s t0 w ↦ by dsimp only [mkGoodKet]; split_ifs <;> exact mbs_swP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    have hrd_sig : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2),
        mkGoodKet a c0 s t0 w ⟨thcOffSig N M aleph, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0; omega⟩ =
          if (if bitsVal c0 < keep a then a.val else (alt a).val) < N then s else if w = 0 then s else t0 :=
      fun a c0 s t0 w ↦ by
        dsimp only [mkGoodKet]; by_cases hlt : (if bitsVal c0 < keep a then a.val else (alt a).val) < N
        · rw [ite_eq_left hlt, ite_eq_left hlt]; exact mbs_sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
        · rw [ite_eq_right hlt, ite_eq_right hlt]; exact mbs_sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    have hrd_tau : ∀ (a : Fin d) (c0 : BitAssignment aleph) (s t0 w : ZMod 2),
        mkGoodKet a c0 s t0 w ⟨thcOffTau N M aleph, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffTau thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0; omega⟩ =
          if (if bitsVal c0 < keep a then a.val else (alt a).val) < N then t0 else if w = 0 then t0 else s :=
      fun a c0 s t0 w ↦ by
        dsimp only [mkGoodKet]; by_cases hlt : (if bitsVal c0 < keep a then a.val else (alt a).val) < N
        · rw [ite_eq_left hlt, ite_eq_left hlt]; exact mbs_tau _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
        · rw [ite_eq_right hlt, ite_eq_right hlt]; exact mbs_tau _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    have h_idx := (hrd_idx i coin σ τ swP).symm.trans ((congrArg (fun b ↦ bitsVal (fun j : Fin nF ↦ b ⟨1 + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩)) heq).trans (hrd_idx i' coin' σ' τ' swP'))
    have h_alt := (hrd_alt i coin σ τ swP).symm.trans ((congrArg (fun b ↦ bitsVal (fun j : Fin nF ↦ b ⟨1 + nF + aleph + aleph + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩)) heq).trans (hrd_alt i' coin' σ' τ' swP'))
    have h_swA := (hrd_swAl i coin σ τ swP).symm.trans ((congrFun heq ⟨thcOffS0 N M aleph + 2, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffS0; omega⟩).trans (hrd_swAl i' coin' σ' τ' swP'))
    have h_coin : coin = coin' := funext fun j ↦
      (hrd_coin i coin σ τ swP j).symm.trans ((congrFun heq ⟨1 + nF + j.val, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ; have := j.isLt; omega⟩).trans (hrd_coin i' coin' σ' τ' swP' j))
    have h_swP : swP = swP' :=
      (hrd_swP i coin σ τ swP).symm.trans ((congrFun heq ⟨thcOffSw N M aleph, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffSw thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0; omega⟩).trans (hrd_swP i' coin' σ' τ' swP'))
    have h_kept : (bitsVal coin < keep i) ↔ (bitsVal coin' < keep i') := by
      by_cases h1 : bitsVal coin < keep i <;> by_cases h2 : bitsVal coin' < keep i' <;> simp [h1, h2] at h_swA ⊢
    have hi_eq : i = i' := Fin.ext (by
      by_cases h1 : bitsVal coin < keep i
      · have h2 := h_kept.mp h1; simpa [h1, h2] using h_idx
      · have h2 := mt h_kept.mpr h1; simpa [h1, h2] using h_alt)
    have h_sig := (hrd_sig i coin σ τ swP).symm.trans ((congrFun heq ⟨thcOffSig N M aleph, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0; omega⟩).trans (hrd_sig i' coin' σ' τ' swP'))
    have h_tau := (hrd_tau i coin σ τ swP).symm.trans ((congrFun heq ⟨thcOffTau N M aleph, by dsimp only [m]; unfold thcBlockAncillasDef thcWQ thcOffTau thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0; omega⟩).trans (hrd_tau i' coin' σ' τ' swP'))
    subst hi_eq; subst h_coin; subst h_swP
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩ <;> (split_ifs at h_sig h_tau <;> first | exact h_sig | exact h_tau)
  let mkF (y : BitAssignment (2 * N)) (b : BitAssignment m) : BitAssignment (2 * N + m) := Fin.addCases y b
  let P0 := rBlock.basisOutcomeProjector 0
  let sysA := rSys.embedMatrix (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N))))
  have hUS_good_mat : ∀ (y y' : BitAssignment (2 * N)),
      (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
        star (ψGood ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) *
        (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) =
      (pOk / lamRep : ℂ) * ((Wf.1 * (thcHamiltonian thc - (c0 : ℂ) • (1 : Operator (2 ^ (2 * N)))) * Wf.1ᴴ)
        ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) := by
    intro y y'
    let cTot : ℂ := cGood * (√(2 ^ aleph : ℝ) : ℂ)⁻¹ * (√(8 : ℝ) : ℂ)⁻¹
    let S5 := Fin d × BitAssignment aleph × ZMod 2 × ZMod 2 × ZMod 2
    let fG (p : S5) : BitAssignment m := mkGoodKet p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    have hψ_f : ∀ b : BitAssignment m, ψGood ((basisBits m).symm b) =
        cTot * ∑ p : S5, if b = fG p then 1 else 0 := fun b ↦ by
      rw [show ψGood = _ from hψ_good_eq, Pi.smul_apply, smul_eq_mul]; congr 1
      simp_rw [Finset.sum_apply, ket, basisState, Pi.single_apply]
      dsimp only [S5, fG, m]
      simp_rw [Fintype.sum_prod_type, (basisBits (thcBlockAncillasDef N M aleph)).symm.injective.eq_iff]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun coin _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun swP _ ↦ ?_
      rfl
    have hlin : (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
          star (ψGood ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) *
          (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) =
        star cTot * cTot * ∑ i : Fin d, ∑ coin : BitAssignment aleph, ∑ σ : ZMod 2, ∑ τ : ZMod 2, ∑ swP : ZMod 2,
          ∑ i' : Fin d, ∑ coin' : BitAssignment aleph, ∑ σ' : ZMod 2, ∑ τ' : ZMod 2, ∑ swP' : ZMod 2,
            (US.1 *ᵥ ket (mkF y (mkGoodKet i coin σ τ swP)))
              ((basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP'))) := by
      let F (b' b : BitAssignment m) := (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))
      have hpull : ∀ b' b : BitAssignment m,
          star (ψGood ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) * F b' b =
          star cTot * cTot * ∑ p : S5, ∑ p' : S5, (if b' = fG p' then 1 else 0) * (if b = fG p then 1 else 0) * F b' b := fun b' b ↦ by
        rw [hψ_f b', hψ_f b, star_mul', star_sum]
        simp_rw [show ∀ (P : Prop) [Decidable P], star (if P then (1 : ℂ) else 0) = if P then 1 else 0 by
          intro P _; split_ifs <;> simp]
        rw [show (star cTot * ∑ p' : S5, if b' = fG p' then (1 : ℂ) else 0) *
            (cTot * ∑ p : S5, if b = fG p then (1 : ℂ) else 0) * F b' b =
            star cTot * cTot * ((∑ p : S5, if b = fG p then (1 : ℂ) else 0) *
              (∑ p' : S5, if b' = fG p' then (1 : ℂ) else 0) * F b' b) by ring]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p' _ ↦ by ring
      change ∑ b', ∑ b, star (ψGood ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) * F b' b = _
      simp_rw [hpull, ← Finset.mul_sum]; congr 1
      calc ∑ b', ∑ b, ∑ p : S5, ∑ p' : S5, (if b' = fG p' then 1 else 0) * (if b = fG p then 1 else 0) * F b' b
          = ∑ b', ∑ p : S5, ∑ b : BitAssignment m, ∑ p' : S5,
              (if b' = fG p' then 1 else 0) * (if b = fG p then 1 else 0) * F b' b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : S5, ∑ b' : BitAssignment m, ∑ b : BitAssignment m, ∑ p' : S5,
              (if b' = fG p' then 1 else 0) * (if b = fG p then 1 else 0) * F b' b := Finset.sum_comm
        _ = ∑ p : S5, ∑ b' : BitAssignment m, ∑ p' : S5, ∑ b : BitAssignment m,
              (if b' = fG p' then 1 else 0) * (if b = fG p then 1 else 0) * F b' b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : S5, ∑ p' : S5, ∑ b' : BitAssignment m, ∑ b : BitAssignment m,
              (if b' = fG p' then 1 else 0) * (if b = fG p then 1 else 0) * F b' b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : S5, ∑ p' : S5, F (fG p') (fG p) :=
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ by
                rw [Finset.sum_eq_single_of_mem (fG p') (Finset.mem_univ _)]
                · rw [Finset.sum_eq_single_of_mem (fG p) (Finset.mem_univ _)]
                  · simp
                  · intro b _ hb; simp [hb]
                · intro b' _ hb'; simp [hb']
        _ = _ := by dsimp only [S5, fG, F]; simp_rw [Fintype.sum_prod_type]
    rw [hlin]
    have h_orb : ∀ (idx : ℕ) (hidx : idx < N + M) (σ : ZMod 2),
        deintOrbReflMat hN beth k1 k2 idx σ =
        Wf.1 * orbitalReflection N (if h1 : idx < N then u ⟨idx, h1⟩ else thc.chi ⟨idx - N, by omega⟩)
          (if σ = 1 then 1 else 0) * Wf.1ᴴ := fun idx hidx σ ↦ by
      have h := deintOrbReflMat_conj_eq_symm hN beth hbeth k1 k2 idx hidx σ
      dsimp only at h; rw [h]; congr 2
      by_cases h1 : idx < N
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1, hchi ⟨idx - N, by omega⟩]
    have hz : ∀ g : ZMod 2 → ℂ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ by
      change ∑ x ∈ Finset.univ, g x = g 0 + g 1
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    have hbranch : ∀ (i : Fin d) (coin : BitAssignment aleph),
        (∑ σ : ZMod 2, ∑ τ : ZMod 2, ∑ swP : ZMod 2,
          ∑ i' : Fin d, ∑ coin' : BitAssignment aleph, ∑ σ' : ZMod 2, ∑ τ' : ZMod 2, ∑ swP' : ZMod 2,
            (US.1 *ᵥ ket (mkF y (mkGoodKet i coin σ τ swP)))
              ((basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP')))) =
        (8 : ℂ) * ((if (if bitsVal coin < keep i then thcFlatSign thc t i else thcFlatSign thc t (alt i)) then (-1 : ℂ) else 1) *
          (Wf.1 * thcFlatOp thc u (if bitsVal coin < keep i then i else alt i) * Wf.1ᴴ)
            ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) := fun i coin ↦ by
      set kept := bitsVal coin < keep i
      set jFin : Fin d := if kept then i else alt i
      set iOut := jFin.val
      set altOut := if kept then (alt i).val else i.val
      set sgnB := if kept then thcFlatSign thc t i else thcFlatSign thc t (alt i)
      set s0Out : ZMod 2 := (sgnB.toNat : ZMod 2)
      set s1Out : ZMod 2 := ((if kept then thcFlatSign thc t (alt i) else thcFlatSign thc t i).toNat : ZMod 2)
      set swAl : ZMod 2 := ((decide (¬kept)).toNat : ZMod 2)
      have hph_eq : (if s0Out = 1 then (-1 : ℂ) else 1) = (if sgnB then -1 else 1) := by
        cases hs : sgnB <;> simp [s0Out, hs]
      have hval_j : (if kept then i.val else (alt i).val) = iOut := by dsimp only [iOut, jFin]; split_ifs <;> rfl
      by_cases hN_i : iOut < N
      · have hmu_lt : iOut < N + M := by omega
        have hsel : ∀ σ τ swP : ZMod 2,
            US.1 *ᵥ ket (mkF y (mkGoodKet i coin σ τ swP)) =
            ∑ x' : BitAssignment (2 * N),
              ((if sgnB then (-1 : ℂ) else 1) * deintOrbReflMat hN beth k1 k2 iOut σ
                ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm y)) •
                ket (mkF x' (mkGoodKet i coin σ τ swP)) := fun σ τ swP ↦ by
          have h := select_ket_mkFull hN beth hbeth k1 k2 y 0 s0Out 0 iOut coin (keep i) altOut s0Out s1Out swAl
            iOut (nuOf iOut) (remOf iOut) hmu_lt (fun h01 ↦ absurd h01 (by decide)) σ τ swP
          dsimp only at h
          simp only [show (0 : ZMod 2) ≠ 1 by decide, ite_true, ite_false, hph_eq] at h
          have hgk : mkGoodKet i coin σ τ swP =
              mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 0
                iOut (nuOf iOut) (remOf iOut) σ τ swP := by
            dsimp only [mkGoodKet, iOut, jFin, altOut, s0Out, s1Out, swAl, sgnB]
            dsimp only [iOut, jFin] at hN_i
            by_cases hk : bitsVal coin < keep i
            · simp only [kept, hk, ite_true] at hN_i ⊢; rw [ite_eq_left hN_i]
            · simp only [kept, hk, ite_false] at hN_i ⊢; rw [ite_eq_left hN_i]
          rw [hgk]; exact h
        have hhit : ∀ (σ τ swP : ZMod 2) (i' : Fin d) (coin' : BitAssignment aleph) (σ' τ' swP' : ZMod 2),
            (US.1 *ᵥ ket (mkF y (mkGoodKet i coin σ τ swP)))
              ((basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP'))) =
            if i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP = swP' then
              (if sgnB then (-1 : ℂ) else 1) * deintOrbReflMat hN beth k1 k2 iOut σ
                ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)
            else 0 := fun σ τ swP i' coin' σ' τ' swP' ↦ by
          rw [hsel σ τ swP, Finset.sum_apply]
          simp_rw [Pi.smul_apply, smul_eq_mul, ket, basisState, Pi.single_apply]
          rw [Finset.sum_eq_single_of_mem y' (Finset.mem_univ _)]
          · by_cases h5 : i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP = swP'
            · rcases h5 with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp
            · have hne : (basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP')) ≠
                  (basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i coin σ τ swP)) := fun heq ↦
                h5 (hmkGood_inj i i' coin coin' σ τ swP σ' τ' swP' (by
                  have h1 := (basisBits (2 * N + m)).symm.injective heq
                  funext j; simpa [mkF] using (congrFun h1 (Fin.natAdd (2 * N) j)).symm))
              rw [if_neg h5, if_neg hne, mul_zero]
          · intro x' _ hx'
            have hne : (basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP')) ≠
                (basisBits (2 * N + m)).symm (mkF x' (mkGoodKet i coin σ τ swP)) := fun h ↦
              hx' (funext fun q ↦ by simpa [mkF] using (congrFun ((basisBits (2 * N + m)).symm.injective h) (Fin.castAdd m q)).symm)
            rw [if_neg hne, mul_zero]
        simp_rw [hhit]
        have hcoll : ∀ σ τ swP : ZMod 2,
            (∑ i' : Fin d, ∑ coin' : BitAssignment aleph, ∑ σ' : ZMod 2, ∑ τ' : ZMod 2, ∑ swP' : ZMod 2,
              if i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP = swP' then
                (if sgnB then (-1 : ℂ) else 1) * deintOrbReflMat hN beth k1 k2 iOut σ
                  ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)
              else 0) =
            (if sgnB then (-1 : ℂ) else 1) * deintOrbReflMat hN beth k1 k2 iOut σ
              ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) := fun σ τ swP ↦ by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
          · rw [Finset.sum_eq_single_of_mem coin (Finset.mem_univ _)]
            · rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
              · rw [Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)]
                · rw [Finset.sum_eq_single_of_mem swP (Finset.mem_univ _)]
                  · simp
                  · intro _ _ h; simp [h.symm]
                · intro _ _ h; simp [h.symm]
              · intro _ _ h; simp [h.symm]
            · intro _ _ h; simp [h.symm]
          · intro _ _ h; simp [h.symm]
        simp_rw [hcoll, hz]
        have hσ_eq : deintOrbReflMat hN beth k1 k2 iOut 0 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) +
            deintOrbReflMat hN beth k1 k2 iOut 1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) =
            (Wf.1 * (∑ σ : Fin 2, orbitalReflection N (u ⟨iOut, hN_i⟩) σ) * Wf.1ᴴ)
              ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) := by
          rw [h_orb iOut hmu_lt 0, h_orb iOut hmu_lt 1, Fin.sum_univ_two,
            dite_eq_left hN_i, ite_eq_right (by decide : (0 : ZMod 2) ≠ 1), ite_eq_left rfl,
            Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        have h4 : ∀ a : ℂ, (a + a) + (a + a) = 4 * a := fun a ↦ by ring
        rw [h4, h4]
        calc 4 * ((if sgnB then (-1 : ℂ) else 1) * deintOrbReflMat hN beth k1 k2 iOut 0 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) +
              4 * ((if sgnB then (-1 : ℂ) else 1) * deintOrbReflMat hN beth k1 k2 iOut 1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y))
            = 4 * ((if sgnB then (-1 : ℂ) else 1) * (deintOrbReflMat hN beth k1 k2 iOut 0 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) +
                deintOrbReflMat hN beth k1 k2 iOut 1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y))) := by ring
          _ = _ := by
                rw [hσ_eq]; unfold thcFlatOp; rw [dite_eq_left hN_i, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
      · have hiOut_lt : iOut < d := jFin.isLt
        let p := triDecode bN (iOut - N)
        have htri := flatToTri_spec (M := M) (s := iOut - N) (by unfold d thcNumTerms at hiOut_lt; omega)
        have hp1_lt : N + p.1 < N + M := by have := htri.2.1; have := htri.2.2; exact Nat.add_lt_add_left (lt_of_le_of_lt htri.2.1 htri.2.2) N
        have hp2_lt : N + p.2 < N + M := by exact Nat.add_lt_add_left htri.2.2 N
        have hpair_eq : (triPairEquiv M).symm ⟨iOut - N, by unfold d thcNumTerms at hiOut_lt; omega⟩ =
            ⟨(⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩, ⟨p.2, htri.2.2⟩), htri.2.1⟩ := rfl
        have hsel : ∀ σ τ swP : ZMod 2,
            US.1 *ᵥ ket (mkF y (mkGoodKet i coin σ τ swP)) =
            ∑ x' : BitAssignment (2 * N),
              ((if sgnB then (-1 : ℂ) else 1) *
                (if swP = 0 then
                  deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ
                 else
                  deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ)
                ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm y)) •
                ket (mkF x' (mkGoodKet i coin σ τ (swP + 1))) := fun σ τ swP ↦ by
          have hgk_eq : ∀ w : ZMod 2, mkGoodKet i coin σ τ w =
              mkBlockState N M aleph 0 iOut coin (keep i) altOut s0Out s1Out swAl s0Out 1
                (if w = 0 then N + p.1 else N + p.2) (if w = 0 then N + p.2 else N + p.1) p.1
                (if w = 0 then σ else τ) (if w = 0 then τ else σ) w := fun w ↦ by
            dsimp only [mkGoodKet, iOut, jFin, altOut, s0Out, s1Out, swAl, sgnB, p]
            dsimp only [iOut, jFin] at hN_i
            by_cases hk : bitsVal coin < keep i
            · simp only [kept, hk, ite_true] at hN_i ⊢; rw [ite_eq_right hN_i]
            · simp only [kept, hk, ite_false] at hN_i ⊢; rw [ite_eq_right hN_i]
          rw [hgk_eq swP]
          have h := select_ket_mkFull hN beth hbeth k1 k2 y 0 s0Out 1 iOut coin (keep i) altOut s0Out s1Out swAl
            (if swP = 0 then N + p.1 else N + p.2) (if swP = 0 then N + p.2 else N + p.1) p.1
            (by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)
            (if swP = 0 then σ else τ) (if swP = 0 then τ else σ) swP
          dsimp only at h
          simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ite_false, hph_eq] at h
          refine h.trans (Finset.sum_congr rfl fun x' _ ↦ ?_)
          rw [hgk_eq (swP + 1)]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h01 : (0 : ZMod 2) + 1 = 1 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          rcases bit_cases swP with rfl | rfl
          · simp only [ite_true, h01, h10, ite_false]; rfl
          · simp only [h10, ite_false, h11, ite_true]; rfl
        have hhit : ∀ (σ τ swP : ZMod 2) (i' : Fin d) (coin' : BitAssignment aleph) (σ' τ' swP' : ZMod 2),
            (US.1 *ᵥ ket (mkF y (mkGoodKet i coin σ τ swP)))
              ((basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP'))) =
            if i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP + 1 = swP' then
              (if sgnB then (-1 : ℂ) else 1) *
                (if swP = 0 then
                  deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ
                 else
                  deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ)
                ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)
            else 0 := fun σ τ swP i' coin' σ' τ' swP' ↦ by
          rw [hsel σ τ swP, Finset.sum_apply]
          simp_rw [Pi.smul_apply, smul_eq_mul, ket, basisState, Pi.single_apply]
          rw [Finset.sum_eq_single_of_mem y' (Finset.mem_univ _)]
          · by_cases h5 : i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP + 1 = swP'
            · rcases h5 with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp
            · have hne : (basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP')) ≠
                  (basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i coin σ τ (swP + 1))) := fun heq ↦
                h5 (hmkGood_inj i i' coin coin' σ τ (swP + 1) σ' τ' swP' (by
                  have h1 := (basisBits (2 * N + m)).symm.injective heq
                  funext j; simpa [mkF] using (congrFun h1 (Fin.natAdd (2 * N) j)).symm))
              rw [if_neg h5, if_neg hne, mul_zero]
          · intro x' _ hx'
            have hne : (basisBits (2 * N + m)).symm (mkF y' (mkGoodKet i' coin' σ' τ' swP')) ≠
                (basisBits (2 * N + m)).symm (mkF x' (mkGoodKet i coin σ τ (swP + 1))) := fun h ↦
              hx' (funext fun q ↦ by simpa [mkF] using (congrFun ((basisBits (2 * N + m)).symm.injective h) (Fin.castAdd m q)).symm)
            rw [if_neg hne, mul_zero]
        simp_rw [hhit]
        have hcoll : ∀ σ τ swP : ZMod 2,
            (∑ i' : Fin d, ∑ coin' : BitAssignment aleph, ∑ σ' : ZMod 2, ∑ τ' : ZMod 2, ∑ swP' : ZMod 2,
              if i = i' ∧ coin = coin' ∧ σ = σ' ∧ τ = τ' ∧ swP + 1 = swP' then
                (if sgnB then (-1 : ℂ) else 1) *
                  (if swP = 0 then
                    deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ
                   else
                    deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ)
                  ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)
              else 0) =
            (if sgnB then (-1 : ℂ) else 1) *
              (if swP = 0 then
                deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ
               else
                deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ)
              ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) := fun σ τ swP ↦ by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
          · rw [Finset.sum_eq_single_of_mem coin (Finset.mem_univ _)]
            · rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
              · rw [Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)]
                · rw [Finset.sum_eq_single_of_mem (swP + 1) (Finset.mem_univ _)]
                  · simp
                  · intro _ _ h; simp [h.symm]
                · intro _ _ h; simp [h.symm]
              · intro _ _ h; simp [h.symm]
            · intro _ _ h; simp [h.symm]
          · intro _ _ h; simp [h.symm]
        simp_rw [hcoll]
        have hWW : Wf.1ᴴ * Wf.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Wf.2.1
        have hprod_eq : ∀ (σ τ : ZMod 2),
            deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ +
            deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ =
            Wf.1 * (orbitalReflection N (thc.chi ⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩) (if σ = 1 then 1 else 0) *
              orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) (if τ = 1 then 1 else 0) +
              orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) (if τ = 1 then 1 else 0) *
              orbitalReflection N (thc.chi ⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩) (if σ = 1 then 1 else 0)) * Wf.1ᴴ := fun σ τ ↦ by
          rw [h_orb (N + p.1) hp1_lt σ, h_orb (N + p.2) hp2_lt τ, dite_eq_right (by omega), dite_eq_right (by omega)]
          simp only [Nat.add_sub_cancel_left]
          have hconj_mul : ∀ A B : Operator (2 ^ (2 * N)),
              (Wf.1 * A * Wf.1ᴴ) * (Wf.1 * B * Wf.1ᴴ) = Wf.1 * (A * B) * Wf.1ᴴ := fun A B ↦ by
            calc (Wf.1 * A * Wf.1ᴴ) * (Wf.1 * B * Wf.1ᴴ)
                = Wf.1 * A * (Wf.1ᴴ * Wf.1) * B * Wf.1ᴴ := by simp only [Matrix.mul_assoc]
              _ = Wf.1 * (A * B) * Wf.1ᴴ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hconj_mul, hconj_mul, ← Matrix.add_mul, ← Matrix.mul_add]
        have hsum_st :
            (∑ σ : ZMod 2, ∑ τ : ZMod 2, ∑ swP : ZMod 2,
              (if sgnB then (-1 : ℂ) else 1) *
                (if swP = 0 then
                  deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ
                 else
                  deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ)
                ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) =
            (if sgnB then (-1 : ℂ) else 1) *
              (Wf.1 * (∑ σ : Fin 2, ∑ τ : Fin 2,
                (orbitalReflection N (thc.chi ⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩) σ *
                  orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) τ +
                 orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) τ *
                  orbitalReflection N (thc.chi ⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩) σ)) * Wf.1ᴴ)
                ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) := by
          have hsw_step : ∀ σ τ : ZMod 2,
              (∑ swP : ZMod 2, (if sgnB then (-1 : ℂ) else 1) *
                (if swP = 0 then deintOrbReflMat hN beth k1 k2 (N + p.2) τ * deintOrbReflMat hN beth k1 k2 (N + p.1) σ
                 else deintOrbReflMat hN beth k1 k2 (N + p.1) σ * deintOrbReflMat hN beth k1 k2 (N + p.2) τ)
                ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) =
              (if sgnB then (-1 : ℂ) else 1) *
                ((Wf.1 * (orbitalReflection N (thc.chi ⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩) (if σ = 1 then 1 else 0) *
                    orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) (if τ = 1 then 1 else 0) +
                  orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) (if τ = 1 then 1 else 0) *
                    orbitalReflection N (thc.chi ⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩) (if σ = 1 then 1 else 0)) * Wf.1ᴴ)
                ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) := fun σ τ ↦ by
            rw [hz, if_pos rfl, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), ← mul_add, ← Matrix.add_apply,
              add_comm (deintOrbReflMat hN beth k1 k2 (N + p.2) τ * _), hprod_eq]
          simp_rw [hsw_step, ← Finset.mul_sum]; congr 1
          rw [hz, hz, hz, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
            ite_eq_right (by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte]
        rw [hsum_st]; unfold thcFlatOp; rw [dite_eq_right hN_i]; dsimp only
        rw [show (⟨jFin.val - N, _⟩ : Fin (M * (M + 1) / 2)) = ⟨iOut - N, by unfold d thcNumTerms at hiOut_lt; omega⟩ from rfl, hpair_eq]
        dsimp only
        by_cases hμν : (⟨p.1, lt_of_le_of_lt htri.2.1 htri.2.2⟩ : Fin M) = ⟨p.2, htri.2.2⟩
        · rw [ite_eq_left hμν]; rw [hμν]
          have hdup : (∑ σ : Fin 2, ∑ τ : Fin 2,
              (orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) σ * orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) τ +
               orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) τ * orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) σ)) =
              (2 : ℂ) • ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) σ * orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) τ := by
            simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_comm (f := fun σ τ ↦ orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) τ * orbitalReflection N (thc.chi ⟨p.2, htri.2.2⟩) σ), two_smul]
          rw [hdup, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        · rw [ite_eq_right hμν, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hbranch, ← Finset.mul_sum]
    have hreidx : ∀ (F : Fin d → ℂ),
        (∑ i : Fin d, ∑ coin : BitAssignment aleph, F (if bitsVal coin < keep i then i else alt i)) =
        ∑ j : Fin d, (W j : ℂ) * F j := fun F ↦ by
      have hcount : ∀ (k : ℕ), k ≤ 2 ^ aleph →
          (Finset.univ.filter fun c0 : BitAssignment aleph ↦ bitsVal c0 < k).card = k ∧
          (Finset.univ.filter fun c0 : BitAssignment aleph ↦ ¬(bitsVal c0 < k)).card = 2 ^ aleph - k := fun k hk ↦ by
        have h1 : (Finset.univ.filter fun c0 : BitAssignment aleph ↦ bitsVal c0 < k).card = k := by
          have hbij : (Finset.univ.filter fun c0 : BitAssignment aleph ↦ bitsVal c0 < k).card = (Finset.range k).card :=
            Finset.card_bij (fun c0 _ ↦ bitsVal c0)
              (fun c0 hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
              (fun c1 _ c2 _ h ↦ by
                have := congrArg (basisBits aleph) (Fin.ext h : (basisBits aleph).symm c1 = (basisBits aleph).symm c2)
                simpa [Equiv.apply_symm_apply] using this)
              (fun a ha ↦ ⟨basisBits aleph ⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bitsVal_basisBits]; exact Finset.mem_range.mp ha⟩,
                bitsVal_basisBits _⟩)
          rw [hbij, Finset.card_range]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitAssignment aleph)))
          (p := fun c0 ↦ bitsVal c0 < k)
        have hcardA : Fintype.card (BitAssignment aleph) = 2 ^ aleph := by
          rw [Fintype.card_congr (basisBits aleph).symm, Fintype.card_fin]
        rw [h1, Finset.card_univ, hcardA] at htot; exact ⟨h1, by omega⟩
      have hper_i : ∀ i : Fin d, (∑ coin : BitAssignment aleph, F (if bitsVal coin < keep i then i else alt i)) =
          (keep i : ℂ) * F i + ((2 ^ aleph - keep i : ℕ) : ℂ) * F (alt i) := fun i ↦ by
        have hc := hcount (keep i) (le_of_lt (hkeep_lt i))
        have hsp : ∀ coin : BitAssignment aleph, F (if bitsVal coin < keep i then i else alt i) =
            (if bitsVal coin < keep i then F i else 0) + (if ¬(bitsVal coin < keep i) then F (alt i) else 0) :=
          fun coin ↦ by by_cases h : bitsVal coin < keep i <;> simp [h]
        simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, hc.1, hc.2]
      simp_rw [hper_i, Finset.sum_add_distrib]
      have hsw : (∑ i : Fin d, ((2 ^ aleph - keep i : ℕ) : ℂ) * F (alt i)) =
          ∑ j : Fin d, (∑ i ∈ Finset.univ.filter (fun i ↦ alt i = j), ((2 ^ aleph - keep i : ℕ) : ℂ)) * F j := by
        calc ∑ i : Fin d, ((2 ^ aleph - keep i : ℕ) : ℂ) * F (alt i)
            = ∑ i : Fin d, ∑ j : Fin d, if alt i = j then ((2 ^ aleph - keep i : ℕ) : ℂ) * F j else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by simp
          _ = ∑ j : Fin d, ∑ i : Fin d, if alt i = j then ((2 ^ aleph - keep i : ℕ) : ℂ) * F j else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_mul, Finset.sum_filter]
      rw [hsw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul]; congr 1; exact_mod_cast hkeep_exact j
    rw [show (∑ i : Fin d, ∑ coin : BitAssignment aleph,
        (if (if bitsVal coin < keep i then thcFlatSign thc t i else thcFlatSign thc t (alt i)) then (-1 : ℂ) else 1) *
        (Wf.1 * thcFlatOp thc u (if bitsVal coin < keep i then i else alt i) * Wf.1ᴴ)
          ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) =
        ∑ i : Fin d, ∑ coin : BitAssignment aleph,
          ((fun j : Fin d ↦ (if thcFlatSign thc t j then (-1 : ℂ) else 1) *
            (Wf.1 * thcFlatOp thc u j * Wf.1ᴴ) ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y))
            (if bitsVal coin < keep i then i else alt i)) from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun coin _ ↦ by by_cases h : bitsVal coin < keep i <;> simp [h]]
    rw [hreidx (fun j : Fin d ↦ (if thcFlatSign thc t j then (-1 : ℂ) else 1) *
      (Wf.1 * thcFlatOp thc u j * Wf.1ᴴ) ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y))]
    have hcTot_sq : star cTot * cTot * 8 = ((pOk / ((d : ℝ) * 2 ^ aleph) : ℝ) : ℂ) := by
      have hcs : star cTot * cTot = ((‖cTot‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      have hn : ‖cTot‖ ^ 2 = ‖cGood‖ ^ 2 * (2 ^ aleph : ℝ)⁻¹ * (8 : ℝ)⁻¹ := by
        dsimp only [cTot]
        rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold d; omega)
      have hcg : ‖cGood‖ ^ 2 = pOk / (d : ℝ) := by
        have : (d : ℝ) * ‖cGood‖ ^ 2 = pOk := hcGood_sq
        field_simp [hd_ne]; linarith
      rw [hcs, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]; congr 1; rw [hn, hcg]; field_simp [hd_ne]
    rw [← mul_assoc, hcTot_sq]
    calc ((pOk / ((d : ℝ) * 2 ^ aleph) : ℝ) : ℂ) *
            ∑ j : Fin d, (W j : ℂ) * ((if thcFlatSign thc t j then (-1 : ℂ) else 1) *
              (Wf.1 * thcFlatOp thc u j * Wf.1ᴴ) ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y))
        = (pOk : ℂ) *
            (Wf.1 * (∑ j : Fin d, (((W j : ℝ) / ((d : ℝ) * 2 ^ aleph) *
              if thcFlatSign thc t j then -1 else 1 : ℝ) : ℂ) • thcFlatOp thc u j) * Wf.1ᴴ)
              ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) := by
            simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            push_cast; by_cases hs : thcFlatSign thc t j <;> simp [hs] <;> ring
      _ = _ := by
            dsimp only [lamRep, c0]
            rw [hlcu, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
  have hbad_fix : ∀ (y : BitAssignment (2 * N)) (b : BitAssignment m),
      b ⟨0, hm0⟩ = 1 → US.1 *ᵥ ket (mkF y b) = ket (mkF y b) := fun y b hb1 ↦ by
    dsimp only [US]
    have hsel := embed_apply_ket_of_sub (thcEmbSel N M aleph)
      (thcSelectUnitary hN (thcWAng beth) (thcBSel N M) (thcKSel N M) (thcAngFn k1 k2))
      (mkF y b) (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ q ↦ mkF y b (thcEmbSel N M aleph q)) (by
        rw [Fin.sum_univ_one, one_smul]; unfold thcSelectUnitary
        set mb := 2 * N + (thcBSel N M + thcBSel N M) + 2 + 1
        have hloc_v := thcEmbSel_val (N := N) (M := M) (aleph := aleph) (Fin.natAdd mb 0)
        dsimp only at hloc_v
        have hg1 : mkF y b (thcEmbSel N M aleph (Fin.natAdd mb 0)) = 1 := by
          have hv : (thcEmbSel N M aleph (Fin.natAdd mb 0)).val = 2 * N := by
            rw [hloc_v]
            dsimp only [mb]
            split_ifs <;> simp only [Fin.val_natAdd, thcOffGood] at * <;> omega
          have hfin : thcEmbSel N M aleph (Fin.natAdd mb 0) = Fin.natAdd (2 * N) ⟨0, hm0⟩ := Fin.ext (by simp [hv, Fin.val_natAdd])
          rw [hfin]; dsimp only [mkF]; rw [Fin.addCases_right]; exact hb1
        ext r; unfold blockDiagUnitary; dsimp only; unfold blockDiagMat; dsimp only
        simp only [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hhi : (fun j : Fin 3 ↦ basisBits (mb + 3) r (Fin.natAdd mb j)) =
            (fun j : Fin 3 ↦ basisBits (mb + 3) ((basisBits (mb + 3)).symm fun i ↦ mkF y b (thcEmbSel N M aleph i)) (Fin.natAdd mb j))
        · rw [ite_eq_left hhi]
          dsimp only [mb] at hhi ⊢
          rw [Equiv.apply_symm_apply, hg1, if_pos rfl, OneMemClass.coe_one, Matrix.one_apply]
          by_cases hr : r = (basisBits (mb + 3)).symm fun i ↦ mkF y b (thcEmbSel N M aleph i)
          · dsimp only [mb] at hr; subst hr; simp only [Equiv.apply_symm_apply, ite_true]
          · dsimp only [mb] at hr
            rw [ite_eq_right hr, if_neg (fun heq ↦ hr ((basisBits (2 * N + (thcBSel N M + thcBSel N M) + 2 + 1 + 3)).injective (funext fun i ↦ by
              have hlo := congrArg (basisBits (2 * N + (thcBSel N M + thcBSel N M) + 2 + 1)) heq
              simp only [Equiv.apply_symm_apply] at hlo hhi ⊢
              exact Fin.addCases (fun a ↦ congrFun hlo a) (fun c ↦ congrFun hhi c) i)))]
        · rw [ite_eq_right hhi, if_neg (fun hr ↦ hhi (by rw [hr]))])
    rw [Fin.sum_univ_one, one_smul] at hsel; rw [hsel]; congr 1; funext q
    by_cases hm : q ∈ Set.range (thcEmbSel N M aleph).wires
    · rcases hm with ⟨a, rfl⟩; rw [writeReg_apply_reg]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hm]
  have hU_entry : ∀ x x' : BitAssignment (2 * N),
      (U.1 *ᵥ ket (mkF x (fun _ ↦ 0))) ((basisBits (2 * N + m)).symm (mkF x' (fun _ ↦ 0))) =
      (α : ℂ)⁻¹ * ((thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N))))
        ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x)) := fun x x' ↦ by
    have hW_UP : ∀ z : BitAssignment (2 * N),
        (UP U_P * Wsys).1 *ᵥ ket (mkF z (fun _ ↦ 0)) =
        ∑ y : BitAssignment (2 * N), ∑ b : BitAssignment m,
          (Wf.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm z) * v0 ((basisBits m).symm b)) • ket (mkF y b) := fun z ↦ by
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      have hW : Wsys.1 *ᵥ ket (mkF z (fun _ ↦ 0)) =
          ∑ y : BitAssignment (2 * N), Wf.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm z) • ket (mkF y (fun _ ↦ 0)) := by
        have hres := embed_apply_ket_of_sub rSys Wf (mkF z (fun _ ↦ 0))
          (fun y : BitAssignment (2 * N) ↦ Wf.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm z)) id (by
            have hx : (fun i ↦ mkF z (fun _ ↦ 0) (rSys i)) = z := funext fun i ↦ by
              rw [show rSys i = Fin.castAdd m i from Fin.ext (by simp [rSys, QRegister.block])]
              exact Fin.addCases_left i
            rw [hx]; ext l
            rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (basisBits (2 * N) l) (Finset.mem_univ _)]
            · simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
            · intro a _ ha
              have hne : l ≠ (basisBits (2 * N)).symm a := fun h ↦ ha (by rw [h, Equiv.apply_symm_apply])
              simp [ket, basisState, Pi.single_apply, hne])
        exact hres.trans (Finset.sum_congr rfl fun y _ ↦ congrArg _ (congrArg ket (funext fun q ↦
          Fin.addCases (fun i ↦ by
              have h2 : Fin.castAdd m i = rSys i := Fin.ext (by simp [rSys, QRegister.block])
              rw [h2, writeReg_apply_reg, ← h2]; dsimp only [mkF]; rw [Fin.addCases_left]; rfl)
            (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨i, hi⟩ ↦ by have := congrArg Fin.val hi; simp [rSys, QRegister.block, Fin.val_natAdd] at this; have := i.isLt; omega)]; simp [mkF]) q)))
      rw [hW, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mulVec_smul]
      have hP : (UP U_P).1 *ᵥ ket (mkF y (fun _ ↦ 0)) = ∑ b : BitAssignment m, v0 ((basisBits m).symm b) • ket (mkF y b) := by
        have hres := embed_apply_ket_of_sub rBlock U_P (mkF y (fun _ ↦ 0))
          (fun b : BitAssignment m ↦ v0 ((basisBits m).symm b)) id (by
            have hb : (fun j ↦ mkF y (fun _ ↦ 0) (rBlock j)) = (fun _ : Fin m ↦ 0) := funext fun j ↦ fin_addCases_of_ge _ _ _ (by simp [rBlock, QRegister.block])
            rw [hb]; ext l; dsimp only [v0]
            rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (basisBits m l) (Finset.mem_univ _)]
            · simp [ket, basisState, Pi.single_apply]; rfl
            · intro a _ ha
              have hne : l ≠ (basisBits m).symm a := fun h ↦ ha (by rw [h, Equiv.apply_symm_apply])
              simp [ket, basisState, Pi.single_apply, hne])
        exact hres.trans (Finset.sum_congr rfl fun b _ ↦ congrArg _ (congrArg ket (funext fun q ↦
          Fin.addCases (fun i ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨j, hj⟩ ↦ by have := congrArg Fin.val hj; simp [rBlock, QRegister.block, Fin.val_castAdd] at this; have := i.isLt; omega)]; simp [mkF])
            (fun j ↦ by
              have h2 : Fin.natAdd (2 * N) j = rBlock j := Fin.ext (by simp [rBlock, QRegister.block, Fin.val_natAdd])
              rw [h2, writeReg_apply_reg, ← h2]; dsimp only [mkF]; rw [Fin.addCases_right]; rfl) q)))
      rw [hP, Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ smul_smul ..
    have hdot_eq : (U.1 *ᵥ ket (mkF x (fun _ ↦ 0))) ((basisBits (2 * N + m)).symm (mkF x' (fun _ ↦ 0))) =
        star ((UP U_P * Wsys).1 *ᵥ ket (mkF x' (fun _ ↦ 0))) ⬝ᵥ
          (US.1 *ᵥ ((UP U_P * Wsys).1 *ᵥ ket (mkF x (fun _ ↦ 0)))) := by
      have hU_fac : U.1 = (UP U_P * Wsys).1ᴴ * (US.1 * (UP U_P * Wsys).1) := by
        dsimp only [U]
        simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul,
          show ∀ X : Unitary (2 ^ (2 * N + m)), (star X).1 = X.1ᴴ from fun _ ↦ rfl, Matrix.mul_assoc]
      rw [hU_fac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc ((UP U_P * Wsys).1ᴴ *ᵥ (US.1 *ᵥ ((UP U_P * Wsys).1 *ᵥ ket (mkF x (fun _ ↦ 0)))))
              ((basisBits (2 * N + m)).symm (mkF x' (fun _ ↦ 0)))
          = star (ket (mkF x' (fun _ ↦ 0))) ⬝ᵥ ((UP U_P * Wsys).1ᴴ *ᵥ (US.1 *ᵥ ((UP U_P * Wsys).1 *ᵥ ket (mkF x (fun _ ↦ 0))))) := by
              simp [dotProduct, ket, basisState, Pi.single_apply]
        _ = star ((UP U_P * Wsys).1 *ᵥ ket (mkF x' (fun _ ↦ 0))) ⬝ᵥ (US.1 *ᵥ ((UP U_P * Wsys).1 *ᵥ ket (mkF x (fun _ ↦ 0)))) := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hvv_inner : ∀ (y y' : BitAssignment (2 * N)),
        (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
          star (v0 ((basisBits m).symm b')) * v0 ((basisBits m).symm b) *
          (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) =
        (α : ℂ)⁻¹ * ((Wf.1 * (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) * Wf.1ᴴ)
          ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y)) := fun y y' ↦ by
      have hψ_sup : ∀ b : BitAssignment m,
          (b ⟨0, hm0⟩ = 0 → ψBad ((basisBits m).symm b) = 0) ∧
          (b ⟨0, hm0⟩ = 1 → ψGood ((basisBits m).symm b) = 0) := hψ_support
      have hbad_inner : (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
            star (ψBad ((basisBits m).symm b')) * ψBad ((basisBits m).symm b) *
            (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) =
          if y' = y then ((1 - pOk : ℝ) : ℂ) else 0 := by
        have ht : ∀ b' b : BitAssignment m,
            star (ψBad ((basisBits m).symm b')) * ψBad ((basisBits m).symm b) *
              (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b')) =
            if y' = y ∧ b' = b then star (ψBad ((basisBits m).symm b)) * ψBad ((basisBits m).symm b) else 0 := fun b' b ↦ by
          rcases bit_cases (b ⟨0, hm0⟩) with hb0 | hb1
          · rw [(hψ_sup b).1 hb0]; simp
          · rw [hbad_fix y b hb1]
            by_cases h : y' = y ∧ b' = b
            · rcases h with ⟨rfl, rfl⟩; simp [ket, basisState, Pi.single_apply]
            · have hne : (basisBits (2 * N + m)).symm (mkF y' b') ≠ (basisBits (2 * N + m)).symm (mkF y b) := fun he ↦
                h ⟨funext fun i ↦ by simpa [mkF] using congrFun ((basisBits (2 * N + m)).symm.injective he) (Fin.castAdd m i),
                   funext fun j ↦ by simpa [mkF] using congrFun ((basisBits (2 * N + m)).symm.injective he) (Fin.natAdd (2 * N) j)⟩
              simp [h, ket, basisState, Pi.single_apply, hne]
        simp_rw [ht]; by_cases hy : y' = y
        · rw [ite_eq_left hy]
          calc ∑ b', ∑ b, (if y' = y ∧ b' = b then star (ψBad ((basisBits m).symm b)) * ψBad ((basisBits m).symm b) else 0)
              = ∑ b : BitAssignment m, star (ψBad ((basisBits m).symm b)) * ψBad ((basisBits m).symm b) :=
                  Finset.sum_congr rfl fun b' _ ↦ by
                    rw [Finset.sum_eq_single_of_mem b' (Finset.mem_univ _)]
                    · simp [hy]
                    · intro b _ hb; simp [hy, hb.symm]
            _ = star ψBad ⬝ᵥ ψBad := by rw [dotProduct, ← Equiv.sum_comp (basisBits m).symm]; rfl
            _ = ((1 - pOk : ℝ) : ℂ) := hψ_bad_norm
        · rw [ite_eq_right hy]; simp [hy]
      have hcross_bg : (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
            star (ψBad ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) *
            (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) = 0 :=
        Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          rcases bit_cases (b' ⟨0, hm0⟩) with hb'0 | hb'1
          · rw [(hψ_sup b').1 hb'0]; simp
          · rcases bit_cases (b ⟨0, hm0⟩) with hb0 | hb1
            · have hme : (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b')) = 0 := by
                calc _ = star (ket (mkF y' b')) ⬝ᵥ (US.1 *ᵥ ket (mkF y b)) := by simp [dotProduct, ket, basisState, Pi.single_apply]
                  _ = star (US.1 *ᵥ ket (mkF y' b')) ⬝ᵥ ket (mkF y b) := by
                        conv_lhs => rw [← hS_h]
                        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
                  _ = star (ket (mkF y' b')) ⬝ᵥ ket (mkF y b) := by rw [hbad_fix y' b' hb'1]
                  _ = 0 := by
                        have hne : (basisBits (2 * N + m)).symm (mkF y' b') ≠ (basisBits (2 * N + m)).symm (mkF y b) := fun he ↦ by
                          have h1 := congrFun ((basisBits (2 * N + m)).symm.injective he) (Fin.natAdd (2 * N) ⟨0, hm0⟩)
                          dsimp only [mkF] at h1
                          rw [Fin.addCases_right, Fin.addCases_right, hb'1, hb0] at h1
                          exact absurd h1 (by decide)
                        have hne_mk : mkF y b ≠ mkF y' b' := fun h ↦ hne (congrArg (basisBits (2 * N + m)).symm h.symm)
                        simp [dotProduct, ket, basisState, Pi.single_apply, hne, hne_mk]
              rw [hme, mul_zero]
            · rw [(hψ_sup b).2 hb1]; simp
      have hcross_gb : (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
            star (ψGood ((basisBits m).symm b')) * ψBad ((basisBits m).symm b) *
            (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) = 0 :=
        Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          rcases bit_cases (b ⟨0, hm0⟩) with hb0 | hb1
          · rw [(hψ_sup b).1 hb0]; simp
          · rcases bit_cases (b' ⟨0, hm0⟩) with hb'0 | hb'1
            · rw [hbad_fix y b hb1]
              have hne : (basisBits (2 * N + m)).symm (mkF y' b') ≠ (basisBits (2 * N + m)).symm (mkF y b) := fun he ↦ by
                have h1 := congrFun ((basisBits (2 * N + m)).symm.injective he) (Fin.natAdd (2 * N) ⟨0, hm0⟩)
                dsimp only [mkF] at h1
                rw [Fin.addCases_right, Fin.addCases_right, hb'0, hb1] at h1
                exact absurd h1 (by decide)
              simp [ket, basisState, Pi.single_apply, hne]
            · rw [(hψ_sup b').2 hb'1]; simp
      have hsp : ∀ b' b, star (v0 ((basisBits m).symm b')) * v0 ((basisBits m).symm b) =
          star (ψGood ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) +
          star (ψGood ((basisBits m).symm b')) * ψBad ((basisBits m).symm b) +
          star (ψBad ((basisBits m).symm b')) * ψGood ((basisBits m).symm b) +
          star (ψBad ((basisBits m).symm b')) * ψBad ((basisBits m).symm b) := fun b' b ↦ by
        have hv0_eq : v0 = ψGood + ψBad := hv0_split
        rw [hv0_eq]; simp only [Pi.add_apply, star_add]; ring
      simp_rw [hsp, add_mul, Finset.sum_add_distrib]
      rw [hUS_good_mat y y', hcross_gb, hcross_bg, hbad_inner, add_zero, add_zero]
      have hWW : Wf.1 * Wf.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Wf.2.2
      have h1_mat : (if y' = y then ((1 - pOk : ℝ) : ℂ) else 0) =
          ((1 - pOk : ℝ) : ℂ) * (Wf.1 * (1 : Operator (2 ^ (2 * N))) * Wf.1ᴴ)
            ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) := by
        rw [Matrix.mul_one, hWW, Matrix.one_apply]
        by_cases hy : y' = y <;> simp [hy, (basisBits (2 * N)).symm.injective.eq_iff]
      rw [h1_mat]
      have hlin_c : (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) =
          (thcHamiltonian thc - (c0 : ℂ) • (1 : Operator (2 ^ (2 * N)))) +
          ((lamRep * (1 - pOk) / pOk : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) := by
        dsimp only [c]; push_cast; module
      rw [hlin_c, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hlam_ne : (lamRep : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      have hpOk_ne : (pOk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpOk_pos)
      have h1 : (pOk / lamRep : ℂ) = (α : ℂ)⁻¹ := by
        dsimp only [α]; push_cast; field_simp [hlam_ne, hpOk_ne]
      have h2 : ((1 - pOk : ℝ) : ℂ) = (α : ℂ)⁻¹ * ((lamRep * (1 - pOk) / pOk : ℝ) : ℂ) := by
        dsimp only [α]; push_cast; field_simp [hlam_ne, hpOk_ne]
      rw [h1, h2]; ring
    rw [hdot_eq, hW_UP x', hW_UP x, star_sum, sum_dotProduct, Matrix.mulVec_sum]
    simp_rw [dotProduct_sum]
    calc ∑ y' : BitAssignment (2 * N), ∑ y : BitAssignment (2 * N),
            star (∑ b', (Wf.1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm x') * v0 ((basisBits m).symm b')) • ket (mkF y' b')) ⬝ᵥ
            (US.1 *ᵥ ∑ b, (Wf.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x) * v0 ((basisBits m).symm b)) • ket (mkF y b))
        = ∑ y' : BitAssignment (2 * N), ∑ y : BitAssignment (2 * N),
            star (Wf.1 ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm x')) *
              Wf.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x) *
            (∑ b' : BitAssignment m, ∑ b : BitAssignment m,
              star (v0 ((basisBits m).symm b')) * v0 ((basisBits m).symm b) *
              (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b'))) :=
            Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              rw [star_sum, sum_dotProduct, Matrix.mulVec_sum]
              simp_rw [dotProduct_sum]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul]
              have hdk : star (ket (mkF y' b')) ⬝ᵥ (US.1 *ᵥ ket (mkF y b)) =
                  (US.1 *ᵥ ket (mkF y b)) ((basisBits (2 * N + m)).symm (mkF y' b')) := by
                simp [dotProduct, ket, basisState, Pi.single_apply]
              rw [hdk, smul_eq_mul, smul_eq_mul, star_mul']; ring
      _ = (α : ℂ)⁻¹ * ∑ y', ∑ y,
            Wf.1ᴴ ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm y') *
            (Wf.1 * (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) * Wf.1ᴴ)
              ((basisBits (2 * N)).symm y') ((basisBits (2 * N)).symm y) *
            Wf.1 ((basisBits (2 * N)).symm y) ((basisBits (2 * N)).symm x) := by
            simp_rw [hvv_inner, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              change _ = _ * (star (Wf.1 _ _) * _ * _); ring
      _ = (α : ℂ)⁻¹ * ((Wf.1ᴴ * (Wf.1 * (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) * Wf.1ᴴ) * Wf.1)
            ((basisBits (2 * N)).symm x') ((basisBits (2 * N)).symm x)) := by
            congr 1; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp (basisBits (2 * N)).symm]
            rw [Finset.sum_comm]
      _ = _ := by
            have hWW : Wf.1ᴴ * Wf.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Wf.2.1
            have hcancel : Wf.1ᴴ * (Wf.1 * (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) * Wf.1ᴴ) * Wf.1 =
                thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N))) := by
              calc _ = (Wf.1ᴴ * Wf.1) * (thcHamiltonian thc - (c : ℂ) • (1 : Operator (2 ^ (2 * N)))) * (Wf.1ᴴ * Wf.1) := by
                      simp only [Matrix.mul_assoc]
                _ = _ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
            rw [hcancel]
  have hP0_ket : ∀ (γ : BitAssignment (2 * N + m)),
      P0 *ᵥ ket γ = if (∀ j : Fin m, γ (Fin.natAdd (2 * N) j) = 0) then ket γ else 0 := fun γ ↦ by
    dsimp only [P0, rBlock]; rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
    have heq : (QRegister.block (2 * N) m le_rfl).extractIndex ((basisBits (2 * N + m)).symm γ) = 0 ↔
        ∀ j : Fin m, γ (Fin.natAdd (2 * N) j) = 0 := by
      constructor
      · intro h j; simpa [QRegister.extractIndex, QRegister.block, basisBits_zero] using congrFun (congrArg (basisBits m) h) j
      · intro h; apply (basisBits m).injective; funext j
        simpa [QRegister.extractIndex, QRegister.block, basisBits_zero] using h j
    by_cases hc : ∀ j : Fin m, γ (Fin.natAdd (2 * N) j) = 0 <;> simp [hc, heq]
  apply matrix_ext_ket; intro γ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0_ket]
  by_cases hγ0 : ∀ j : Fin m, γ (Fin.natAdd (2 * N) j) = 0
  · rw [ite_eq_left hγ0]
    let x : BitAssignment (2 * N) := fun i ↦ γ (Fin.castAdd m i)
    have hγ_eq : γ = mkF x (fun _ ↦ 0) := funext fun q ↦
      Fin.addCases (fun i ↦ by simp [mkF, x]) (fun j ↦ by simp [mkF, hγ0 j]) q
    rw [hγ_eq]
    calc P0 *ᵥ (U.1 *ᵥ ket (mkF x (fun _ ↦ 0)))
        = (α : ℂ)⁻¹ • (P0 *ᵥ (sysA *ᵥ ket (mkF x (fun _ ↦ 0)))) := by
            ext r
            let γ' := basisBits (2 * N + m) r
            have hr_eq : r = (basisBits (2 * N + m)).symm γ' := (Equiv.symm_apply_apply _ _).symm
            have hP_proj : ∀ (v : Fin (2 ^ (2 * N + m)) → ℂ),
                (P0 *ᵥ v) r = if (∀ j : Fin m, γ' (Fin.natAdd (2 * N) j) = 0) then v r else 0 := fun v ↦ by
              rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
              · have hd := congrFun (hP0_ket γ') r
                simp only [Matrix.mulVec, dotProduct, ket, basisState, ← hr_eq, Pi.single_apply,
                  mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hd
                by_cases h0 : ∀ j : Fin m, γ' (Fin.natAdd (2 * N) j) = 0
                · rw [ite_eq_left h0] at hd ⊢; simp only [Pi.single_apply, ite_true] at hd; rw [hd, one_mul]
                · rw [ite_eq_right h0] at hd ⊢; simp only [Pi.zero_apply] at hd; rw [hd, zero_mul]
              · intro c' _ hcr
                have hd := congrFun (hP0_ket (basisBits (2 * N + m) c')) r
                simp only [Matrix.mulVec, dotProduct, ket, basisState, Equiv.symm_apply_apply,
                  Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hd
                have hP0c : P0 r c' = 0 := by
                  split_ifs at hd
                  · simpa [hcr.symm] using hd
                  · exact hd
                rw [hP0c, zero_mul]
              · simp
            rw [Pi.smul_apply, smul_eq_mul, hP_proj, hP_proj]
            by_cases h0 : ∀ j : Fin m, γ' (Fin.natAdd (2 * N) j) = 0
            · rw [ite_eq_left h0, ite_eq_left h0]
              let x' : BitAssignment (2 * N) := fun i ↦ γ' (Fin.castAdd m i)
              have hγ'_eq : γ' = mkF x' (fun _ ↦ 0) := funext fun q ↦
                Fin.addCases (fun i ↦ by simp [mkF, x']) (fun j ↦ by simp [mkF, h0 j]) q
              rw [hr_eq, hγ'_eq, hU_entry x x']; congr 1
              dsimp only [sysA]
              have hrSys_eq : ∀ i : Fin (2 * N), rSys i = Fin.castAdd m i := fun i ↦
                Fin.ext (by simp [rSys, QRegister.block])
              rw [embedMatrix_mulVec_ket, Finset.sum_apply, Finset.sum_eq_single ((basisBits (2 * N)).symm x')]
              · have hloc : localIdx rSys (mkF x (fun _ ↦ 0)) = (basisBits (2 * N)).symm x := by
                  apply (basisBits (2 * N)).injective; funext i
                  dsimp only [localIdx]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hrSys_eq]
                  exact Fin.addCases_left i
                have hwr : writeReg (mkF x (fun _ ↦ 0)) rSys (basisBits (2 * N) ((basisBits (2 * N)).symm x')) =
                    mkF x' (fun _ ↦ 0) := funext fun q ↦
                  Fin.addCases (fun i ↦ by
                    rw [Equiv.apply_symm_apply, ← hrSys_eq, writeReg_apply_reg, hrSys_eq]
                    dsimp only [mkF]; rw [Fin.addCases_left])
                    (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (fun ⟨i, hi⟩ ↦ by have := congrArg Fin.val hi; simp [rSys, QRegister.block, Fin.val_natAdd] at this; have := i.isLt; omega)]; simp [mkF]) q
                rw [hloc, hwr]; simp [ket, basisState, Pi.single_apply]
              · intro l _ hl
                have hne : (basisBits (2 * N + m)).symm (mkF x' (fun _ ↦ 0)) ≠
                    (basisBits (2 * N + m)).symm (writeReg (mkF x (fun _ ↦ 0)) rSys (basisBits (2 * N) l)) := fun h ↦
                  hl ((basisBits (2 * N)).injective (by
                    rw [Equiv.apply_symm_apply]; funext i
                    have h1 := congrFun ((basisBits (2 * N + m)).symm.injective h) (rSys i)
                    rw [writeReg_apply_reg, hrSys_eq] at h1
                    have h2 : mkF x' (fun _ ↦ 0) (Fin.castAdd m i) = x' i := Fin.addCases_left i
                    rw [h2] at h1; exact h1.symm))
                simp [ket, basisState, Pi.single_apply, hne]
              · simp
            · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]
      _ = ((α : ℂ)⁻¹ • (P0 * sysA * P0)) *ᵥ ket (mkF x (fun _ ↦ 0)) := by
          rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hP0_ket, ite_eq_left (fun j ↦ by simp [mkF])]
  · rw [ite_eq_right hγ0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    change 0 = ((α : ℂ)⁻¹ • (P0 * sysA * P0)) *ᵥ ket γ
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hP0_ket, ite_eq_right hγ0, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

end QuantumComputation.THC
