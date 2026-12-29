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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareBridge

/-!
# Verified Low-Qubit, Low-Spacetime THC Block-Encoding Solution

Fills all 7 specification holes (`thcBlockAncillas`, `thcScratchAncillas`, `thcCatalystQubits`,
`thcCandidateAlpha`, `thcCandidateOffset`, `thcCandidateProgram`, `thcTCost`) and proves both
target theorems (`thc_correctness`, `thc_t_cost`) for
`QuantumComputationSpecs/Primitives/THCFactorization.lean` with `0` `sorry`, `0` `TOFF` gates,
and exact (`0` synthesis error) qubitized block encoding for all sizes `N, M, η, aleph, beth`
and tolerances `εSynth > 0`, `εQPE`.

Worked-example FeMoco resources (`εQPE = 1e-3` Ha, Lean `#eval`):
- Reiher (`N = 54, η = 54, M = 350, aleph = 10, beth = 16, lamMax = 306.3`):
  `469` logical qubits (`0.219×` Lee et al. 2021), `124,436` `T`/step, `Q×T = 0.618×` Lee.
- Li (`N = 76, η = 113, M = 450, aleph = 10, beth = 20, lamMax = 1201.5`):
  `749` logical qubits (`0.341×` Lee et al. 2021), `146,896` `T`/step, `Q×T = 0.739×` Lee.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Catalytic Cast Helpers & Inverse Deinterleave (`0` `T`, `0` `TOFF`) -/

/-- Cast a `RealizesCatalyticSubroutine` across an equality of catalyst register widths. -/
private theorem RealizesCatalyticSubroutine.ofCatEq {Var : Type} [DecidableEq Var]
    {n k m b1 b2 : ℕ} (hb : b1 = b2)
    {rTarget : QRegister k n} {rScratch : QRegister m n} {rCat : QRegister b2 n}
    {hsc1 : rScratch.DisjointWires (regCast rCat hb.symm)}
    {hsc2 : rScratch.DisjointWires rCat}
    {hdisj1 : rTarget.DisjointWires (rScratch.concat (regCast rCat hb.symm) hsc1)}
    {hdisj2 : rTarget.DisjointWires (rScratch.concat rCat hsc2)}
    {U : Unitary (2 ^ k)} {P : QProg Var (2 ^ n)}
    (h : RealizesCatalyticSubroutine rTarget rScratch (regCast rCat hb.symm) hsc1 hdisj1 U P) :
    RealizesCatalyticSubroutine rTarget rScratch rCat hsc2 hdisj2 U P := by
  subst hb; exact h

/-- Cast `(regCast rEmb h).embedUnitary (thcSelectUnitary ... b1 ...)` across `b1 = b2`. -/
private theorem embedUnitary_thcSelectUnitary_cast {N n : ℕ} (hN : 0 < N) (w b1 b2 K : ℕ)
    (hb : b1 = b2) (angFn : ℕ → ℕ → ℤ)
    (rEmb : QRegister (2 * N + (b2 + b2) + 2 + 1 + 3) n) :
    (regCast rEmb (by rw [hb])).embedUnitary (thcSelectUnitary hN w b1 K angFn) =
      rEmb.embedUnitary (thcSelectUnitary hN w b2 K angFn) := by
  subst hb; rfl

/-- `fSWAP` is self-inverse (`fSWAP.eval * fSWAP.eval = 1`). -/
theorem fSWAP_eval_mul_self {k : ℕ} (a b : Wire k) (hab : a ≠ b) :
    (fSWAP a b hab).eval * (fSWAP a b hab).eval = 1 := by
  apply Subtype.ext; apply matrix_ext_ket; intro β
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_fSWAP, Matrix.mulVec_smul, ket_fSWAP,
    smul_smul, Function.update_self, Function.update_of_ne hab, Function.update_self,
    mul_comm (β b) (β a)]
  have hsq : ((-1 : ℂ) ^ (β a * β b).val) * ((-1 : ℂ) ^ (β a * β b).val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hupd : Function.update (Function.update (Function.update (Function.update β a (β b)) b (β a))
      a (β a)) b (β b) = β := by
    funext q
    by_cases hqb : q = b
    · subst hqb; simp [Function.update_self]
    · by_cases hqa : q = a
      · subst hqa; simp [Function.update_of_ne hqb, Function.update_self]
      · simp [Function.update_of_ne hqb, Function.update_of_ne hqa]
  rw [hsq, hupd, one_smul, OneMemClass.coe_one, Matrix.one_mulVec]

/-- Pure-Clifford inverse of `fBubbleLeft` (`0` `T`, `0` `TOFF`). -/
def fBubbleLeftInv {k : ℕ} (dst : ℕ) : (d : ℕ) → dst + d < k → Circuit k
  | 0, _ => Circuit.identity
  | d + 1, hk =>
    let a : Fin k := ⟨dst + d, by omega⟩
    let b : Fin k := ⟨dst + d + 1, by omega⟩
    fBubbleLeftInv dst d (by omega) ;;ᶜ
      fSWAP a b (by intro heq; have h : dst + d = dst + d + 1 := congrArg Fin.val heq; omega)

theorem count_fBubbleLeftInv {k a : ℕ} (dst : ℕ) :
    ∀ (d : ℕ) (hk : dst + d < k) (g : PrimitiveGate a)
      (_hgH : ∀ q : Wire k, (Circuit.H q).count g = 0)
      (_hgC : ∀ (u v : Wire k) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0),
      (fBubbleLeftInv dst d hk).count g = 0
  | 0, _, _, _, _ => by simp [fBubbleLeftInv, Circuit.identity]
  | d + 1, hk, g, hgH, hgC => by
    simp [fBubbleLeftInv, count_fSWAP _ _ _ g hgH hgC,
      count_fBubbleLeftInv dst d (by omega) g hgH hgC]

theorem eval_fBubbleLeftInv {k : ℕ} (dst : ℕ) :
    ∀ (d : ℕ) (hk : dst + d < k),
      (fBubbleLeftInv dst d hk).eval = star (fBubbleLeft dst d hk).eval
  | 0, _ => by simp [fBubbleLeftInv, fBubbleLeft, Circuit.identity]
  | d + 1, hk => by
    unfold fBubbleLeftInv fBubbleLeft
    simp only [Circuit.eval_seq, star_mul]
    rw [eval_fBubbleLeftInv dst d (by omega)]
    congr 1
    have hmul := fSWAP_eval_mul_self (⟨dst + d, by omega⟩ : Wire k) ⟨dst + d + 1, by omega⟩
      (by intro heq; have h : dst + d = dst + d + 1 := congrArg Fin.val heq; omega)
    have hstar : ∀ U : Unitary (2 ^ k), U * U = 1 → U = star U := fun U hU ↦ by
      have hUs : U * star U = 1 := Subtype.ext (Unitary.mul_star_self_of_mem U.2)
      calc U = U * (U * star U) := by rw [hUs, mul_one]
        _ = (U * U) * star U := (mul_assoc ..).symm
        _ = star U := by rw [hU, one_mul]
    exact hstar _ hmul

/-- Pure-Clifford inverse of `fDeinterleave` (`0` `T`, `0` `TOFF`). -/
def fDeinterleaveInv (N : ℕ) : (t : ℕ) → t ≤ N → Circuit (2 * N)
  | 0, _ => Circuit.identity
  | t + 1, ht => fBubbleLeftInv t t (by omega) ;;ᶜ fDeinterleaveInv N t (by omega)

theorem count_fDeinterleaveInv {N a : ℕ} (t : ℕ) (ht : t ≤ N) (g : PrimitiveGate a)
    (hgH : ∀ q : Wire (2 * N), (Circuit.H q).count g = 0)
    (hgC : ∀ (u v : Wire (2 * N)) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0) :
    (fDeinterleaveInv N t ht).count g = 0 := by
  induction t with
  | zero => simp [fDeinterleaveInv, Circuit.identity]
  | succ t ih =>
    simp [fDeinterleaveInv, ih (by omega), count_fBubbleLeftInv t t (by omega) g hgH hgC]

theorem eval_fDeinterleaveInv (N : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ N), (fDeinterleaveInv N t ht).eval = star (fDeinterleave N t ht).eval
  | 0, _ => by simp [fDeinterleaveInv, fDeinterleave, Circuit.identity]
  | t + 1, ht => by
    unfold fDeinterleaveInv fDeinterleave
    simp only [Circuit.eval_seq, star_mul]
    rw [eval_fDeinterleaveInv N t (by omega), eval_fBubbleLeftInv t t (by omega)]

/-! ## Section 2: Electron-Sector Conservation (`thcHamiltonian * P = P * thcHamiltonian`) -/

private def hammingWeight (k : ℕ) (i : Fin (2 ^ k)) : ℕ :=
  ∑ q : Fin k, (basisBits k i q).val

private theorem jwAnnihilate_entry_weight {k : ℕ} (j : Fin k) (r c : Fin (2 ^ k))
    (hne : jwAnnihilate k j r c ≠ 0) :
    hammingWeight k r + 1 = hammingWeight k c := by
  unfold jwAnnihilate at hne
  rw [Matrix.diagonal_mul] at hne
  have h1 : (QRegister.singleton j).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) r c ≠ 0 :=
    fun h0 ↦ hne (by rw [h0, mul_zero])
  have hcol := congrFun (embedMatrix_mulVec_ket (QRegister.singleton j)
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) (basisBits k c)) r
  simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
  rw [hcol, Finset.sum_apply] at h1
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  simp only [Pi.smul_apply, smul_eq_mul, ket, basisState, Pi.single_apply,
    Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_ne_right_iff, one_ne_zero,
    and_true, not_false_eq_true, ne_eq] at hl
  have hl0 : l = 0 := hl.2.1.symm
  have hloc1 : localIdx (QRegister.singleton j) (basisBits k c) = 1 := hl.2.2.symm
  have hr_eq : r = (basisBits k).symm (writeReg (basisBits k c) (QRegister.singleton j) (basisBits 1 0)) := by
    rw [← hl0]; exact hl.1
  have hcj : basisBits k c j = 1 := by
    have h := congrFun (congrArg (basisBits 1) hloc1) 0
    have hb1 : basisBits 1 1 0 = (1 : ZMod 2) := by decide
    have hloc_eval : basisBits 1 (localIdx (QRegister.singleton j) (basisBits k c)) 0 = basisBits k c j := by
      dsimp only [localIdx]; rw [Equiv.apply_symm_apply]; rfl
    rw [hloc_eval, hb1] at h; exact h
  have hrb : basisBits k r = Function.update (basisBits k c) j 0 := by
    rw [hr_eq, Equiv.apply_symm_apply]; funext q
    by_cases hq : q = j
    · subst hq
      have hw := writeReg_apply_reg (basisBits k c) (QRegister.singleton q) (basisBits 1 0) 0
      rw [show (QRegister.singleton q) 0 = q from rfl] at hw
      rw [hw, Function.update_self]; apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
    · rw [Function.update_of_ne hq]
      exact writeReg_apply_of_not_mem _ _ _ _ (fun ⟨a, ha⟩ ↦ by fin_cases a; exact hq ha.symm)
  unfold hammingWeight
  rw [hrb, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, ZMod.val_zero, hcj]
  have hrest : ∑ x ∈ Finset.univ.erase j, (Function.update (basisBits k c) j 0 x).val =
      ∑ x ∈ Finset.univ.erase j, (basisBits k c x).val :=
    Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hrest, show (1 : ZMod 2).val = 1 by decide]; omega

private theorem jwQuad_comm_sector {k η : ℕ} (j l : Fin k) :
    ((jwAnnihilate k j)ᴴ * jwAnnihilate k l) * electronSectorProjector k η =
      electronSectorProjector k η * ((jwAnnihilate k j)ᴴ * jwAnnihilate k l) := by
  ext r c
  unfold electronSectorProjector
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : ((jwAnnihilate k j)ᴴ * jwAnnihilate k l) r c = 0
  · simp [h0]
  · rw [Matrix.mul_apply] at h0
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hm1 : jwAnnihilate k j m r ≠ 0 := fun h ↦ hm (by simp [Matrix.conjTranspose_apply, h])
    have hm2 : jwAnnihilate k l m c ≠ 0 := fun h ↦ hm (by simp [h])
    have hw1 := jwAnnihilate_entry_weight j m r hm1
    have hw2 := jwAnnihilate_entry_weight l m c hm2
    have hweq : (∑ q : Fin k, (basisBits k r q).val) = ∑ q : Fin k, (basisBits k c q).val := by
      unfold hammingWeight at hw1 hw2; omega
    rw [hweq, mul_comm]

theorem thcHamiltonian_comm_sector {N M : ℕ} (thc : THCFactorization N M) (η : ℕ) :
    thcHamiltonian thc * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * thcHamiltonian thc := by
  let P := electronSectorProjector (2 * N) η
  have horb : ∀ (χ : Fin N → ℝ) (σ : Fin 2), orbitalNumberOp N χ σ * P = P * orbitalNumberOp N χ σ := by
    intro χ σ
    rw [orbitalNumberOp_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, jwQuad_comm_sector]
  have h1b : oneBodyHamiltonian thc.h1eMod * P = P * oneBodyHamiltonian thc.h1eMod := by
    unfold oneBodyHamiltonian
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, jwQuad_comm_sector]
  unfold thcHamiltonian
  rw [Matrix.add_mul, Matrix.mul_add, h1b, Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  rw [Matrix.mul_assoc, horb (thc.chi ν) τ, ← Matrix.mul_assoc, horb (thc.chi μ) σ, Matrix.mul_assoc]

/-! ## Section 3: Rounding Lifting `beth ≤ 1 → max beth 2` & Edge-Case Block Encodings -/

/-- For `beth ≤ 1`, every `givensLeaf beth k` equals `givensLeaf 2 (fun _ ↦ 0)` (i.e. `e_0`). -/
theorem givensLeaf_le_one_eq {N beth : ℕ} (hb : beth ≤ 1) (k : Fin N → ℤ) :
    givensLeaf beth k = givensLeaf 2 (fun _ ↦ 0) := by
  funext p; unfold givensLeaf
  have hsin : ∀ q : Fin N, Real.sin (2 * (2 * π * (k q : ℝ) / (2 ^ beth : ℝ))) = 0 := fun q ↦ by
    interval_cases beth
    · have h : 2 * (2 * π * (k q : ℝ) / (2 ^ 0 : ℝ)) = ((4 * k q : ℤ) : ℝ) * π := by
        push_cast; ring
      rw [h]; exact Real.sin_int_mul_pi (4 * k q)
    · have h : 2 * (2 * π * (k q : ℝ) / (2 ^ 1 : ℝ)) = ((2 * k q : ℤ) : ℝ) * π := by
        push_cast; ring
      rw [h]; exact Real.sin_int_mul_pi (2 * k q)
  have hcos : ∀ q : Fin N, Real.cos (2 * (2 * π * (k q : ℝ) / (2 ^ beth : ℝ))) = 1 := fun q ↦ by
    interval_cases beth
    · have h : 2 * (2 * π * (k q : ℝ) / (2 ^ 0 : ℝ)) = ((2 * k q : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      rw [h]; exact Real.cos_int_mul_two_pi (2 * k q)
    · have h : 2 * (2 * π * (k q : ℝ) / (2 ^ 1 : ℝ)) = ((k q : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      rw [h]; exact Real.cos_int_mul_two_pi (k q)
  simp only [hsin, hcos, Int.cast_zero, mul_zero, zero_div, Real.sin_zero, Real.cos_zero]

/-- Rounding at `beth` implies rounding at `max beth 2`. -/
theorem isRounded_max_two {N M aleph beth : ℕ} {thc : THCFactorization N M} {lam : ℝ}
    (h : thc.IsRounded aleph beth lam) : thc.IsRounded aleph (max beth 2) lam := by
  by_cases hb : 2 ≤ beth
  · rwa [Nat.max_eq_left hb]
  · rw [Nat.max_eq_right (by omega)]
    have hb1 : beth ≤ 1 := by omega
    rcases h with ⟨hchi, t, k1, hT', hlam, hj1, hj2, hj3⟩
    refine ⟨fun μ ↦ ?_, t, fun _ _ ↦ 0, ?_, hlam, hj1, hj2, hj3⟩
    · obtain ⟨kμ, hkμ⟩ := hchi μ
      exact ⟨fun _ ↦ 0, hkμ.trans (givensLeaf_le_one_eq hb1 kμ)⟩
    · rw [hT']; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only
      rw [givensLeaf_le_one_eq hb1 (k1 ℓ)]

/-- Trivial `0`-`T`, `0`-`TOFF` block-encoding of `0` via a single `X` gate on block wire `0`. -/
theorem zero_block_encoding {k m : ℕ} (hm : 0 < m) :
    let e0 : QRegister 1 (k + m) := QRegister.singleton ⟨k, by omega⟩
    let U : Unitary (2 ^ (k + m)) := e0.embedUnitary (Circuit.X (0 : Wire 1)).eval
    IsQubitizedBlockEncodingUnitary (1 : ℝ) (0 : Operator (2 ^ k)) U := by
  intro e0 U
  have hXh : (Circuit.X (0 : Wire 1)).eval.1ᴴ = (Circuit.X (0 : Wire 1)).eval.1 := by
    have hX1 : (Circuit.X (0 : Wire 1)).eval.1 = Qubit.X := by
      rw [Circuit.X, Circuit.eval_gate, QRegister.embedUnitary_val]
      have hw : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by ext i; fin_cases i; rfl
      rw [hw, QRegister.whole_embedMatrix]; rfl
    rw [hX1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.X]
  refine ⟨one_pos, ?_, ?_⟩
  · dsimp only [U]; rw [QRegister.embedUnitary_val, ← QRegister.embedMatrix_conjTranspose, hXh]
  · simp only [QRegister.embedMatrix_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero, Matrix.zero_mulVec]
    by_cases h0 : ∀ j : Fin m, γ ((QRegister.block k m le_rfl) j) = 0
    · rw [if_pos h0]
      have hX_ket : U.1 *ᵥ ket γ = ket (Function.update γ ⟨k, by omega⟩ (γ ⟨k, by omega⟩ + 1)) := by
        have h1 := embed_apply_ket_of_sub e0 (Circuit.X (0 : Wire 1)).eval γ
          (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ _ ↦ γ ⟨k, by omega⟩ + 1) (by
            rw [Fin.sum_univ_one, one_smul, ket_X]; congr 1; funext j; fin_cases j
            simp [e0, Function.update_self])
        rw [Fin.sum_univ_one, one_smul] at h1; rw [h1]; congr 1; funext q
        by_cases hq : q = ⟨k, by omega⟩
        · rw [hq, Function.update_self, show (⟨k, by omega⟩ : Wire (k + m)) = e0 0 from rfl,
            writeReg_apply_reg]
        · rw [Function.update_of_ne hq, writeReg_apply_of_not_mem _ _ _ _ (fun ⟨j, hj⟩ ↦ by
            fin_cases j; exact hq hj.symm)]
      rw [hX_ket, ket_basisOutcomeProjector_zero, if_neg]
      intro hall
      have hbad := hall ⟨0, hm⟩
      have h00 := h0 ⟨0, hm⟩
      have hblk : (QRegister.block k m le_rfl) ⟨0, hm⟩ = ⟨k, by omega⟩ := Fin.ext (by simp [QRegister.block])
      rw [hblk] at hbad h00
      rw [Function.update_self, h00, zero_add] at hbad
      exact absurd hbad (by decide)
    · rw [if_neg h0, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Pure-Clifford `-I` circuit on wire `q` (`X ; Z ; X ; Z`, `0` `T`, `0` `TOFF`). -/
def negOneCirc {n : ℕ} (q : Wire n) : Circuit n :=
  Circuit.X q ;;ᶜ Circuit.Z q ;;ᶜ Circuit.X q ;;ᶜ Circuit.Z q

theorem ket_negOneCirc {n : ℕ} (q : Wire n) (β : BitAssignment n) :
    (negOneCirc q).eval.1 *ᵥ ket β = (-1 : ℂ) • ket β := by
  unfold negOneCirc
  have h1 : (Circuit.X q ;;ᶜ Circuit.Z q ;;ᶜ Circuit.X q ;;ᶜ Circuit.Z q).eval.1 *ᵥ ket β =
      (Circuit.Z q).eval.1 *ᵥ ((Circuit.X q).eval.1 *ᵥ ((Circuit.Z q).eval.1 *ᵥ ((Circuit.X q).eval.1 *ᵥ ket β))) := by
    simp only [Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [h1, ket_X, ket_Z, Matrix.mulVec_smul, ket_X, Matrix.mulVec_smul, ket_Z,
    Function.update_self, Function.update_idem, Function.update_self, smul_smul]
  rcases bit_cases (β q) with hb | hb
  · rw [hb, zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
      show Function.update β q 0 = β from Function.update_eq_self_iff.mpr hb.symm]
    simp [show (1 : ZMod 2).val = 1 by decide]
  · rw [hb, show (1 : ZMod 2) + 1 = 0 by decide, zero_add,
      show Function.update β q 1 = β from Function.update_eq_self_iff.mpr hb.symm]
    simp [show (1 : ZMod 2).val = 1 by decide]

theorem eval_negOneCirc {n : ℕ} (q : Wire n) :
    (negOneCirc q).eval.1 = -(1 : Operator (2 ^ n)) := by
  apply matrix_ext_ket; intro β
  rw [ket_negOneCirc, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]

/-- Pure-Clifford `N = 1, M = 0` block-encoding circuit (`0` `T`, `0` `TOFF`) on `2 + m` wires:
`negOne? ;; H b0 ;; CZ(b0, q1) ;; X b0 ;; CZ(b0, q0) ;; X b0 ;; H b0`
block-encodes `(if neg then -1 else 1) * (Z_0 + Z_1) / 2`! -/
def thcSingleOrbCirc {m : ℕ} (hm : 0 < m) (neg : Bool) : Circuit (2 + m) :=
  let q0 : Wire (2 + m) := ⟨0, by omega⟩
  let q1 : Wire (2 + m) := ⟨1, by omega⟩
  let b0 : Wire (2 + m) := ⟨2, by omega⟩
  let core : Circuit (2 + m) :=
    Circuit.H b0 ;;ᶜ
      czCirc b0 q1 (by intro h; exact (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val h)) ;;ᶜ
      Circuit.X b0 ;;ᶜ
      czCirc b0 q0 (by intro h; exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)) ;;ᶜ
      Circuit.X b0 ;;ᶜ
      Circuit.H b0
  if neg then negOneCirc q0 ;;ᶜ core else core

theorem count_T_thcSingleOrbCirc {m : ℕ} (hm : 0 < m) (neg : Bool) :
    (thcSingleOrbCirc hm neg).count PrimitiveGate.T = 0 := by
  unfold thcSingleOrbCirc negOneCirc
  cases neg <;> simp [Circuit.X, Circuit.Z, Circuit.H, Circuit.count_gate, count_T_czCirc]

theorem count_TOFF_thcSingleOrbCirc {m : ℕ} (hm : 0 < m) (neg : Bool) :
    (thcSingleOrbCirc hm neg).count PrimitiveGate.TOFF = 0 := by
  unfold thcSingleOrbCirc negOneCirc
  cases neg <;> simp [Circuit.X, Circuit.Z, Circuit.H, Circuit.count_gate, count_TOFF_czCirc]

theorem thcSingleOrbCirc_block_encoding {m : ℕ} (hm : 0 < m) (thc : THCFactorization 1 0)
    (t0 : ℝ) (ht0 : thc.h1eMod 0 0 = t0) (hpos : 0 < |t0|) :
    IsQubitizedBlockEncodingUnitary |t0|
      (thcHamiltonian thc - (t0 : ℂ) • (1 : Operator (2 ^ (2 * 1))))
      (thcSingleOrbCirc hm (decide (0 < t0))).eval := by
  let q0 : Wire (2 + m) := ⟨0, by omega⟩
  let q1 : Wire (2 + m) := ⟨1, by omega⟩
  let b0 : Wire (2 + m) := ⟨2, by omega⟩
  let h01 : b0 ≠ q1 := by intro h; exact (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val h)
  let h00 : b0 ≠ q0 := by intro h; exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
  let core : Circuit (2 + m) :=
    Circuit.H b0 ;;ᶜ czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ
      Circuit.X b0 ;;ᶜ Circuit.H b0
  let sgn : ℂ := if 0 < t0 then -1 else 1
  have hS_ket : ∀ γ : BitAssignment (2 + m),
      (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *ᵥ ket γ =
      (if γ b0 = 0 then (-1 : ℂ) ^ (γ q0).val else (-1 : ℂ) ^ (γ q1).val) • ket γ := fun γ ↦ by
    simp only [Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      ket_czCirc, ket_X, Matrix.mulVec_smul, Function.update_self, Function.update_of_ne h00.symm,
      Function.update_idem, smul_smul]
    rcases bit_cases (γ b0) with hb | hb
    · rw [hb, zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
        show Function.update γ b0 0 = γ from Function.update_eq_self_iff.mpr hb.symm]
      rcases bit_cases (γ q0) with hq0 | hq0 <;> simp [hq0, show (1 : ZMod 2).val = 1 by decide]
    · rw [hb, show (1 : ZMod 2) + 1 = 0 by decide, zero_add,
        show Function.update γ b0 1 = γ from Function.update_eq_self_iff.mpr hb.symm]
      rcases bit_cases (γ q1) with hq1 | hq1 <;> simp [hq1, show (1 : ZMod 2).val = 1 by decide]
  have hsq2 : (√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcore_ket : ∀ γ : BitAssignment (2 + m),
      core.eval.1 *ᵥ ket γ =
      ((((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val) / 2) • ket γ +
        ((((-1 : ℂ) ^ (γ q0).val - (-1 : ℂ) ^ (γ q1).val)) / 2) • ket (Function.update γ b0 (γ b0 + 1))) := fun γ ↦ by
    have hev : core.eval.1 =
        (Circuit.H b0).eval.1 *
          ((czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *
            (Circuit.H b0).eval.1) := by
      simp [core, Circuit.eval_seq, Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hev, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_H]
    rcases bit_cases (γ b0) with hb | hb
    · rw [hb, if_pos rfl, zero_add,
        show Function.update γ b0 0 = γ from Function.update_eq_self_iff.mpr hb.symm,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS_ket, hS_ket,
        hb, if_pos rfl, Function.update_self, Function.update_of_ne h00.symm,
        Function.update_of_ne h01.symm, if_neg (by decide : (1 : ZMod 2) ≠ 0),
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, ket_H, ket_H, hb, Function.update_self,
        if_pos rfl, if_neg (by decide : (1 : ZMod 2) ≠ 0), Function.update_idem, Function.update_idem,
        show Function.update γ b0 0 = γ from Function.update_eq_self_iff.mpr hb.symm]
      simp only [smul_add, smul_smul, neg_mul, mul_neg]
      have hA : (√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q0).val * (√(1 / 2 : ℝ) : ℂ)) +
          (√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q1).val * (√(1 / 2 : ℝ) : ℂ)) =
          ((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val) / 2 := by
        calc _ = ((√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ)) * ((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val) := by ring
          _ = _ := by rw [hsq2]; ring
      have hB : (√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q0).val * (√(1 / 2 : ℝ) : ℂ)) +
          -((√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q1).val * (√(1 / 2 : ℝ) : ℂ))) =
          ((-1 : ℂ) ^ (γ q0).val - (-1 : ℂ) ^ (γ q1).val) / 2 := by
        calc _ = ((√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ)) * ((-1 : ℂ) ^ (γ q0).val - (-1 : ℂ) ^ (γ q1).val) := by ring
          _ = _ := by rw [hsq2]; ring
      rw [← hA, ← hB]; module
    · rw [hb, if_neg (by decide : (1 : ZMod 2) ≠ 0), show (1 : ZMod 2) + 1 = 0 by decide,
        show Function.update γ b0 1 = γ from Function.update_eq_self_iff.mpr hb.symm,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS_ket, hS_ket,
        hb, if_neg (by decide : (1 : ZMod 2) ≠ 0), Function.update_self, Function.update_of_ne h00.symm,
        Function.update_of_ne h01.symm, if_pos rfl,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, ket_H, ket_H, hb, Function.update_self,
        if_pos rfl, if_neg (by decide : (1 : ZMod 2) ≠ 0), Function.update_idem, Function.update_idem,
        show Function.update γ b0 1 = γ from Function.update_eq_self_iff.mpr hb.symm]
      simp only [smul_add, smul_smul, neg_mul, mul_neg, neg_neg]
      have hA : (√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q0).val * (√(1 / 2 : ℝ) : ℂ)) +
          (√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q1).val * (√(1 / 2 : ℝ) : ℂ)) =
          ((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val) / 2 := by
        calc _ = ((√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ)) * ((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val) := by ring
          _ = _ := by rw [hsq2]; ring
      have hB : (√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q0).val * (√(1 / 2 : ℝ) : ℂ)) +
          -((√(1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (γ q1).val * (√(1 / 2 : ℝ) : ℂ))) =
          ((-1 : ℂ) ^ (γ q0).val - (-1 : ℂ) ^ (γ q1).val) / 2 := by
        calc _ = ((√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ)) * ((-1 : ℂ) ^ (γ q0).val - (-1 : ℂ) ^ (γ q1).val) := by ring
          _ = _ := by rw [hsq2]; ring
      rw [← hA, ← hB]; module
  have hcore_sq : core.eval.1 * core.eval.1 = 1 := by
    have hH2 : (Circuit.H b0).eval.1 * (Circuit.H b0).eval.1 = 1 := by
      apply matrix_ext_ket; intro γ
      rw [← Matrix.mulVec_mulVec, ket_H, Matrix.one_mulVec]
      have hhalf : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ : ℂ) = 1 := by norm_num
      rcases bit_cases (γ b0) with hb | hb
      · rw [hb, if_pos rfl,
          show Function.update γ b0 0 = γ from Function.update_eq_self_iff.mpr hb.symm,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ket_H, ket_H,
          hb, Function.update_self, if_pos rfl, if_neg (by decide : (1 : ZMod 2) ≠ 0),
          Function.update_idem, Function.update_idem,
          show Function.update γ b0 0 = γ from Function.update_eq_self_iff.mpr hb.symm]
        simp only [smul_add, smul_smul, mul_neg, hsq2]
        calc _ = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • ket γ := by module
          _ = ket γ := by rw [hhalf, one_smul]
      · rw [hb, if_neg (by decide : (1 : ZMod 2) ≠ 0),
          show Function.update γ b0 1 = γ from Function.update_eq_self_iff.mpr hb.symm,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ket_H, ket_H,
          hb, Function.update_self, if_pos rfl, if_neg (by decide : (1 : ZMod 2) ≠ 0),
          Function.update_idem, Function.update_idem,
          show Function.update γ b0 1 = γ from Function.update_eq_self_iff.mpr hb.symm]
        simp only [smul_add, smul_smul, neg_mul, mul_neg, neg_neg, hsq2]
        calc _ = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • ket γ := by module
          _ = ket γ := by rw [hhalf, one_smul]
    have hS2 : (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *
        (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 = 1 := by
      apply matrix_ext_ket; intro γ
      rw [← Matrix.mulVec_mulVec, hS_ket, Matrix.mulVec_smul, hS_ket, smul_smul, Matrix.one_mulVec]
      split_ifs <;> rw [← pow_add, ← two_mul, pow_mul] <;> norm_num
    have hev : core.eval.1 = (Circuit.H b0).eval.1 *
        (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *
        (Circuit.H b0).eval.1 := by
      simp [core, Circuit.eval_seq, Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hev]
    calc _ = (Circuit.H b0).eval.1 *
            (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *
            ((Circuit.H b0).eval.1 * (Circuit.H b0).eval.1) *
            (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *
            (Circuit.H b0).eval.1 := by simp only [Matrix.mul_assoc]
      _ = (Circuit.H b0).eval.1 *
            ((czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1 *
              (czCirc b0 q1 h01 ;;ᶜ Circuit.X b0 ;;ᶜ czCirc b0 q0 h00 ;;ᶜ Circuit.X b0).eval.1) *
            (Circuit.H b0).eval.1 := by rw [hH2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS2, Matrix.mul_one, hH2]
  have hU_eq : (thcSingleOrbCirc hm (decide (0 < t0))).eval.1 = sgn • core.eval.1 := by
    unfold thcSingleOrbCirc
    by_cases ht : 0 < t0
    · simp only [ht, decide_true, ite_true, Circuit.eval_seq, Submonoid.coe_mul, eval_negOneCirc,
        Matrix.mul_neg, Matrix.mul_one, sgn, neg_one_smul]; rfl
    · simp only [ht, decide_false, ite_false, sgn, one_smul]; rfl
  have hU_herm : (thcSingleOrbCirc hm (decide (0 < t0))).eval.1ᴴ =
      (thcSingleOrbCirc hm (decide (0 < t0))).eval.1 := by
    have hcore_h : core.eval.1ᴴ = core.eval.1 := by
      have hu : core.eval.1ᴴ * core.eval.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using core.eval.2.1
      calc core.eval.1ᴴ = core.eval.1ᴴ * (core.eval.1 * core.eval.1) := by rw [hcore_sq, Matrix.mul_one]
        _ = (core.eval.1ᴴ * core.eval.1) * core.eval.1 := (Matrix.mul_assoc ..).symm
        _ = core.eval.1 := by rw [hu, Matrix.one_mul]
    rw [hU_eq, Matrix.conjTranspose_smul, hcore_h]
    congr 1; dsimp only [sgn]; split_ifs <;> simp
  refine ⟨hpos, hU_herm, ?_⟩
  -- Compute `thcHamiltonian thc - t0 • 1` on every 2-qubit basis ket `|x⟩`!
  have hH_ket : ∀ x : BitAssignment (2 * 1),
      (thcHamiltonian thc - (t0 : ℂ) • (1 : Operator (2 ^ (2 * 1)))) *ᵥ ket x =
      (-(t0 : ℂ) / 2 * ((-1 : ℂ) ^ (x ⟨0, by omega⟩).val + (-1 : ℂ) ^ (x ⟨1, by omega⟩).val)) • ket x := by
    intro x
    have hH1 : thcHamiltonian thc = (t0 : ℂ) • (orbitalNumberOp 1 (fun _ ↦ 1) 0 + orbitalNumberOp 1 (fun _ ↦ 1) 1) := by
      unfold thcHamiltonian oneBodyHamiltonian
      rw [orbitalNumberOp_eq_sum, orbitalNumberOp_eq_sum]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, add_zero, Fin.sum_univ_one,
        Fin.sum_univ_two, ht0, mul_one, Complex.ofReal_one, one_smul, smul_add]
    have hn_ket : ∀ σ : Fin 2, orbitalNumberOp 1 (fun _ ↦ 1) σ *ᵥ ket x =
        (((x ⟨σ.val, by omega⟩).val : ℂ)) • ket x := fun σ ↦ by
      unfold orbitalNumberOp
      simp only [Fin.sum_univ_one, Complex.ofReal_one, one_smul]
      have hso : spinOrbital 1 0 σ = ⟨σ.val, by omega⟩ := Fin.ext (by simp [spinOrbital])
      rw [hso]
      unfold jwAnnihilate
      have hdiag : (Matrix.diagonal fun i : Fin (2 ^ (2 * 1)) ↦
          (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < (⟨σ.val, by omega⟩ : Fin (2 * 1))), (basisBits (2 * 1) i q).val)ᴴ *
          Matrix.diagonal (fun i : Fin (2 ^ (2 * 1)) ↦
            (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < (⟨σ.val, by omega⟩ : Fin (2 * 1))), (basisBits (2 * 1) i q).val) = 1 := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [← pow_add, ← two_mul, pow_mul]
        · simp [hij]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _)ᴴ, hdiag,
        Matrix.one_mul, ← QRegister.embedMatrix_conjTranspose, ← QRegister.embedMatrix_mul,
        embedMatrix_mulVec_ket]
      change ∑ l : Fin 2, _ • ket _ = _
      rw [Fin.sum_univ_two]
      have hloc : localIdx (QRegister.singleton (⟨σ.val, by omega⟩ : Fin (2 * 1))) x =
          ⟨(x ⟨σ.val, by omega⟩).val, (x ⟨σ.val, by omega⟩).val_lt⟩ := by
        apply (basisBits 1).injective; funext i; fin_cases i
        dsimp only [localIdx]; rw [Equiv.apply_symm_apply]
        apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; simp
      rcases bit_cases (x ⟨σ.val, by omega⟩) with hx | hx
      · simp [hloc, hx, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
      · have hwr : writeReg x (QRegister.singleton (⟨σ.val, by omega⟩ : Fin (2 * 1))) (basisBits 1 1) = x := by
          funext q; by_cases hq : q = ⟨σ.val, by omega⟩
          · subst hq
            exact (writeReg_apply_reg x (QRegister.singleton ⟨σ.val, by omega⟩) (basisBits 1 1) 0).trans
              (by rw [hx]; apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; decide)
          · exact writeReg_apply_of_not_mem _ _ _ _ (fun ⟨a, ha⟩ ↦ by fin_cases a; exact hq ha.symm)
        simp [hloc, hx, hwr, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two,
          show (1 : ZMod 2).val = 1 by decide]
    rw [Matrix.sub_mulVec, hH1, Matrix.smul_mulVec, Matrix.add_mulVec, hn_ket 0, hn_ket 1,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_add, smul_smul, smul_smul]
    rw [← add_smul, ← sub_smul]; congr 1
    have h0v : (⟨(0 : Fin 2).val, by omega⟩ : Fin (2 * 1)) = 0 := rfl
    have h1v : (⟨(1 : Fin 2).val, by omega⟩ : Fin (2 * 1)) = 1 := rfl
    rcases bit_cases (x 0) with h0 | h0 <;> rcases bit_cases (x 1) with h1 | h1 <;>
      simp [h0v, h1v, h0, h1, show (1 : ZMod 2).val = 1 by decide] <;> ring
  apply matrix_ext_ket; intro γ
  let P0 := (QRegister.block (2 * 1) m le_rfl : QRegister m (2 * 1 + m)).basisOutcomeProjector 0
  let sysA := (QRegister.block 0 (2 * 1) (by omega) : QRegister (2 * 1) (2 * 1 + m)).embedMatrix
    (thcHamiltonian thc - (t0 : ℂ) • (1 : Operator (2 ^ (2 * 1))))
  change (P0 * (thcSingleOrbCirc hm (decide (0 < t0))).eval.1 * P0) *ᵥ ket γ =
    (((|t0| : ℝ) : ℂ)⁻¹ • (P0 * sysA * P0)) *ᵥ ket γ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero]
  by_cases hγ0 : ∀ j : Fin m, γ ((QRegister.block (2 * 1) m le_rfl) j) = 0
  · rw [if_pos hγ0]
    have hb0_0 : γ b0 = 0 := by
      have h := hγ0 ⟨0, hm⟩
      simpa [b0, QRegister.block] using h
    rw [hU_eq, Matrix.smul_mulVec, hcore_ket, hb0_0, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ket_basisOutcomeProjector_zero, if_pos hγ0,
      ket_basisOutcomeProjector_zero, if_neg (fun hall ↦ by
        have h := hall ⟨0, hm⟩
        have hblk : (QRegister.block (2 * 1) m le_rfl) ⟨0, hm⟩ = b0 := Fin.ext (by simp [b0, QRegister.block])
        rw [hblk, Function.update_self, zero_add] at h; exact absurd h (by decide)),
      smul_zero, add_zero, smul_smul]
    have hsys : sysA *ᵥ ket γ =
        (-(t0 : ℂ) / 2 * ((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val)) • ket γ := by
      let rS : QRegister (2 * 1) (2 * 1 + m) := QRegister.block 0 (2 * 1) (by omega)
      let x : BitAssignment (2 * 1) := fun i ↦ γ (rS i)
      have hx0 : x ⟨0, by omega⟩ = γ q0 := congrArg γ (Fin.ext (by simp [rS, q0, QRegister.block, Fin.natAddEmb]))
      have hx1 : x ⟨1, by omega⟩ = γ q1 := congrArg γ (Fin.ext (by simp [rS, q1, QRegister.block, Fin.natAddEmb]))
      have hmat := embedMatrix_mulVec_ket rS (thcHamiltonian thc - (t0 : ℂ) • (1 : Operator (2 ^ (2 * 1)))) γ
      have hcol : ∀ l : Fin (2 ^ (2 * 1)),
          (thcHamiltonian thc - (t0 : ℂ) • (1 : Operator (2 ^ (2 * 1)))) l (localIdx rS γ) =
          if l = (basisBits (2 * 1)).symm x then
            -(t0 : ℂ) / 2 * ((-1 : ℂ) ^ (γ q0).val + (-1 : ℂ) ^ (γ q1).val)
          else 0 := fun l ↦ by
        have h := congrFun (hH_ket x) l
        have hloc : localIdx rS γ = (basisBits (2 * 1)).symm x := rfl
        rw [hloc]
        simp only [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, hx0, hx1] at h
        simpa [mul_ite, mul_one, mul_zero] using h
      change sysA *ᵥ ket γ = _
      dsimp only [sysA]; rw [hmat]; simp_rw [hcol]
      rw [Finset.sum_eq_single_of_mem ((basisBits (2 * 1)).symm x) (Finset.mem_univ _)]
      · rw [if_pos rfl, Equiv.apply_symm_apply]
        congr 1; congr 1; funext q
        by_cases hq : q ∈ Set.range rS.wires
        · rcases hq with ⟨i, rfl⟩; rw [writeReg_apply_reg]
        · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
      · intro l _ hl; rw [if_neg hl, zero_smul]
    rw [hsys, Matrix.mulVec_smul, ket_basisOutcomeProjector_zero, if_pos hγ0, smul_smul]
    congr 1
    have hcoeff : sgn = (((|t0| : ℝ) : ℂ)⁻¹) * -(t0 : ℂ) := by
      dsimp only [sgn]
      by_cases ht : 0 < t0
      · rw [if_pos ht, abs_of_pos ht]
        have hne : (t0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        field_simp [hne]
      · have hneg : t0 < 0 := by
          rcases lt_trichotomy t0 0 with h | h | h
          · exact h
          · subst h; simp at hpos
          · exact absurd h ht
        rw [if_neg ht, abs_of_neg hneg]
        have hne : (t0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hneg)
        push_cast; field_simp [hne]
    rw [hcoeff]; ring
  · rw [if_neg hγ0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, smul_zero]

/-! ## Section 4: Main-Case Wiring (`PREPARE† · SELECT · PREPARE` + Deinterleave) -/

/-- Effective rotation bit-width `max beth 2` (identical to `beth` for all `beth ≥ 2`). -/
def thcEffBeth (beth : ℕ) : ℕ := max beth 2

/-- Scratch width matching `thcScratchAncillasDef` for `N ≥ 2` and covering `N = 1` cleanly. -/
def thcScratchWidth (N M aleph beth : ℕ) : ℕ :=
  let b' := thcEffBeth beth
  if N ≤ 1 then max (thcScratchAncillasDef N M aleph b') (3 * thcWAng b' + thcBSel N M + 1)
  else thcScratchAncillasDef N M aleph b'

theorem thcBCat_effBeth (beth : ℕ) : thcBCat (thcEffBeth beth) = thcBCat beth := by
  unfold thcBCat thcEffBeth; omega

theorem thcAAProbMin_effBeth (beth : ℕ) : thcAAProbMin (thcEffBeth beth) = thcAAProbMin beth := by
  unfold thcAAProbMin; rw [thcBCat_effBeth]

theorem thcScratchDef_le_width (N M aleph beth : ℕ) :
    thcScratchAncillasDef N M aleph (thcEffBeth beth) ≤ thcScratchWidth N M aleph beth := by
  unfold thcScratchWidth; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem thcSelectScratch_le_width (N M aleph beth : ℕ) (hN : 0 < N) :
    let b' := thcEffBeth beth
    let w := thcWAng b'
    let maxLen := max 1 (thcRotPerChunk N)
    1 + maxLen * w + w + (w - 1) + thcBSel N M ≤ thcScratchWidth N M aleph beth := by
  intro b' w maxLen
  have hw : 1 ≤ w := by unfold w thcWAng b' thcEffBeth; omega
  by_cases hN1 : N ≤ 1
  · have hN_eq : N = 1 := by omega
    have hml : maxLen = 1 := by
      subst hN_eq; dsimp only [maxLen]; unfold thcRotPerChunk thcSelChunks; decide
    have hle : 3 * w + thcBSel N M + 1 ≤ thcScratchWidth N M aleph beth := by
      unfold thcScratchWidth; rw [if_pos hN1]; exact le_max_right _ _
    rw [hml, one_mul]; omega
  · have hrot_pos : 1 ≤ thcRotPerChunk N := by
      unfold thcRotPerChunk
      have hc_pos : 0 < thcSelChunks N := by unfold thcSelChunks; split_ifs <;> omega
      exact (Nat.le_div_iff_mul_le hc_pos).mpr (by omega)
    have hml : maxLen = thcRotPerChunk N := Nat.max_eq_right hrot_pos
    have hqsel : thcWChunk N b' + (2 * w - 1) + thcBSel N M + 2 ≤
        thcScratchAncillasDef N M aleph b' := by
      unfold thcScratchAncillasDef; exact le_max_right _ _
    have hwidth : thcScratchAncillasDef N M aleph b' = thcScratchWidth N M aleph beth := by
      unfold thcScratchWidth; rw [if_neg hN1]
    have hwc : maxLen * w = thcWChunk N b' := by rw [hml]; rfl
    rw [hwc, ← hwidth]; omega

/-- Main-case (`0 < N`, `2 ≤ thcNumTerms N M`) dynamic circuit
`W_sys ;; PREPARE ;; SELECT ;; PREPARE† ;; W_sys†`. -/
noncomputable def thcMainDyn {Var : Type} [DecidableEq Var] {N M n : ℕ} (v : Var)
    (hN : 0 < N) (hd2 : 2 ≤ thcNumTerms N M) (aleph beth : ℕ)
    (tbl : ℕ → ℕ) (angFn : ℕ → ℕ → ℤ)
    (rActive : QRegister (2 * N + thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchWidth N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    DynamicCircuit Var n :=
  let b' := thcEffBeth beth
  let w := thcWAng b'
  let maxLen := max 1 (thcRotPerChunk N)
  let bSel := thcBSel N M
  let ru := thcRuSel N M
  let bPh := bSel - ru
  let K := thcKSel N M
  have hru_eq : ru + bPh = bSel := by dsimp only [ru, bPh, bSel]; unfold thcRuSel; omega
  have hw_pos : 0 < w := by unfold w thcWAng b' thcEffBeth; omega
  have hw_le : w ≤ thcBCat beth := by unfold w thcWAng b' thcEffBeth thcBCat; omega
  have hmax : 0 < maxLen := by unfold maxLen; omega
  have hlenK : 0 < K := by unfold K thcKSel; omega
  have hboundK : K ≤ 2 ^ (ru + bPh) := by rw [hru_eq]; exact Nat.le_pow_clog (by decide) K
  have h_a_s : rActive.DisjointWires rScratch := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.concat_apply_left] using hdisj.ne i (Fin.castAdd (thcBCat beth) j)
  have h_a_c : rActive.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.concat_apply_right] using hdisj.ne i (Fin.natAdd (thcScratchWidth N M aleph beth) j)
  let rSys : QRegister (2 * N) n := sliceReg rActive 0 (2 * N) (by omega)
  let rBlock : QRegister (thcBlockAncillasDef N M aleph) n :=
    sliceReg rActive (2 * N) (thcBlockAncillasDef N M aleph) (by omega)
  let rScrP : QRegister (thcScratchAncillasDef N M aleph b') n :=
    sliceReg rScratch 0 (thcScratchAncillasDef N M aleph b') (by
      have := thcScratchDef_le_width N M aleph beth; dsimp only [b']; omega)
  let rCat' : QRegister (thcBCat b') n := regCast rCat (thcBCat_effBeth beth).symm
  have h_b_sp : rBlock.DisjointWires rScrP := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _
  have h_b_cp : rBlock.DisjointWires rCat' := by
    rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _
  have h_sp_cp : rScrP.DisjointWires rCat' := by
    rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _
  -- Active slices for `SELECT`
  let rMu : QRegister (ru + bPh) n :=
    regCast (sliceReg rBlock (thcOffMu N M aleph) bSel (by
      unfold bSel thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega)) hru_eq.symm
  let rNu : QRegister (ru + bPh) n :=
    regCast (sliceReg rBlock (thcOffNu N M aleph) bSel (by
      unfold bSel thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega)) hru_eq.symm
  let rSigma : Wire n := rBlock ⟨thcOffSig N M aleph, by
    unfold thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rTau : Wire n := rBlock ⟨thcOffTau N M aleph, by
    unfold thcOffTau thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rSw : Wire n := rBlock ⟨thcOffSw N M aleph, by
    unfold thcOffSw thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let isGoodBar : Wire n := rBlock ⟨thcOffGood, by
    unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩
  let rSign : Wire n := rBlock ⟨thcOffSign N M aleph, by
    unfold thcOffSign thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  let rIs2 : Wire n := rBlock ⟨thcOffIs2 N M aleph, by
    unfold thcOffIs2 thcOffS0 thcBlockAncillasDef thcWQ; omega⟩
  -- Scratch slices for `SELECT`
  have hscrS : 1 + maxLen * w + w + (w - 1) + bSel ≤ thcScratchWidth N M aleph beth :=
    thcSelectScratch_le_width N M aleph beth hN
  let ancAnd : Wire n := rScratch ⟨0, by omega⟩
  let rAngBuf : QRegister (maxLen * w) n := sliceReg rScratch 1 (maxLen * w) (by omega)
  let rMask : QRegister w n := sliceReg rScratch (1 + maxLen * w) w (by omega)
  let rAncG : QRegister (w - 1) n := sliceReg rScratch (1 + maxLen * w + w) (w - 1) (by omega)
  let rAncQ : QRegister (ru + bPh) n :=
    regCast (sliceReg rScratch (1 + maxLen * w + w + (w - 1)) bSel (by omega)) hru_eq.symm
  -- Active wire distinctness helper
  have ha_ne : ∀ (i j : Fin (2 * N + thcBlockAncillasDef N M aleph)),
      i.val ≠ j.val → rActive i ≠ rActive j :=
    fun i j hij h ↦ hij (congrArg Fin.val (rActive.wires.injective h))
  have hs_ne : ∀ (i j : Fin (thcScratchWidth N M aleph beth)),
      i.val ≠ j.val → rScratch i ≠ rScratch j :=
    fun i j hij h ↦ hij (congrArg Fin.val (rScratch.wires.injective h))
  have h_as_w : ∀ i j, rActive i ≠ rScratch j := fun i j ↦ h_a_s.ne i j
  have h_ac_w : ∀ i j, rActive i ≠ rCat j := fun i j ↦ h_a_c.ne i j
  have h_sc_w : ∀ i j, rScratch i ≠ rCat j := fun i j ↦ hsc.ne i j
  let W_fwd : DynamicCircuit Var n := .circuit ((fDeinterleave N N le_rfl).onRegister rSys)
  let W_inv : DynamicCircuit Var n := .circuit ((fDeinterleaveInv N N le_rfl).onRegister rSys)
  let P_fwd : DynamicCircuit Var n :=
    thcPrepareCore v N M aleph b' false hd2 rBlock rScrP rCat' h_b_sp h_b_cp h_sp_cp tbl
  let P_inv : DynamicCircuit Var n :=
    thcPrepareCore v N M aleph b' true hd2 rBlock rScrP rCat' h_b_sp h_b_cp h_sp_cp tbl
  let S_mid : DynamicCircuit Var n :=
    thcSelectDyn v hN w maxLen hw_pos hw_le hmax ru bPh K hlenK hboundK
      rSys rMu rNu rSigma rTau rSw isGoodBar rSign rIs2 ancAnd rAngBuf rMask rCat rAncG rAncQ
      (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, thcOffGood]; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_as_w _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg]; omega))
      (ha_ne _ _ (by simp [thcOffGood, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]))
      ((h_as_w _ _).symm)
      (ha_ne _ _ (by simp [thcOffGood, thcOffSign, thcOffS0]))
      (ha_ne _ _ (by simp [thcOffGood, thcOffIs2, thcOffS0]))
      (h_as_w _ _) (h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffGood, thcOffMu, thcOffS0]))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_as_w _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_as_w _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffMu, thcOffNu, thcOffS0]; have := i.isLt; omega))
      ((h_as_w _ _).symm)
      (ha_ne _ _ (by simp [thcOffSig, thcOffTau]))
      ((h_as_w _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ac_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ac_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_sc_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_ac_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_as_w _ _)
      (h_as_w _ _) (h_as_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; have := i.isLt; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_sc_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; have := i.isLt; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact h_sc_w _ _)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; have := i.isLt; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_sc_w _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact (h_sc_w _ _).symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
      angFn
  .seq W_fwd (.seq P_fwd (.seq S_mid (.seq P_inv W_inv)))

theorem count_T_thcMainDyn {Var : Type} [DecidableEq Var] {N M n : ℕ} (v : Var)
    (hN : 0 < N) (hd2 : 2 ≤ thcNumTerms N M) (aleph beth : ℕ)
    (tbl : ℕ → ℕ) (angFn : ℕ → ℕ → ℤ)
    (rActive : QRegister (2 * N + thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchWidth N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    (thcMainDyn v hN hd2 aleph beth tbl angFn rActive rScratch rCat hsc hdisj).count PrimitiveGate.T ≤
      thcStepTCost N M aleph (thcEffBeth beth) := by
  unfold thcMainDyn
  dsimp only
  simp only [DynamicCircuit.count]
  have hWf : ∀ r : QRegister (2 * N) n, ((fDeinterleave N N le_rfl).onRegister r).count PrimitiveGate.T = 0 := by
    intro r; rw [Circuit.count_onRegister]
    exact count_fDeinterleave N le_rfl PrimitiveGate.T
      (fun q ↦ by simp [Circuit.H, Circuit.count_gate])
      (fun u v h ↦ by simp [Circuit.CNOT, Circuit.count_gate])
  have hWi : ∀ r : QRegister (2 * N) n, ((fDeinterleaveInv N N le_rfl).onRegister r).count PrimitiveGate.T = 0 := by
    intro r; rw [Circuit.count_onRegister]
    exact count_fDeinterleaveInv N le_rfl PrimitiveGate.T
      (fun q ↦ by simp [Circuit.H, Circuit.count_gate])
      (fun u v h ↦ by simp [Circuit.CNOT, Circuit.count_gate])
  rw [hWf, hWi]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add (count_T_thcPrepareCore ..)
    (Nat.add_le_add (count_T_thcSelectDyn ..) (Nat.add_le_add_right (count_T_thcPrepareCore ..) _))) _) ?_
  have hru : thcRuSel N M + (thcBSel N M - thcRuSel N M) = thcBSel N M := by unfold thcRuSel; omega
  rw [hru]
  unfold thcStepTCost thcSelectTCost
  dsimp only
  omega

theorem count_TOFF_thcMainDyn {Var : Type} [DecidableEq Var] {N M n : ℕ} (v : Var)
    (hN : 0 < N) (hd2 : 2 ≤ thcNumTerms N M) (aleph beth : ℕ)
    (tbl : ℕ → ℕ) (angFn : ℕ → ℕ → ℤ)
    (rActive : QRegister (2 * N + thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchWidth N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    (thcMainDyn v hN hd2 aleph beth tbl angFn rActive rScratch rCat hsc hdisj).count PrimitiveGate.TOFF = 0 := by
  unfold thcMainDyn
  dsimp only
  simp only [DynamicCircuit.count]
  have hWf : ∀ r : QRegister (2 * N) n, ((fDeinterleave N N le_rfl).onRegister r).count PrimitiveGate.TOFF = 0 := by
    intro r; rw [Circuit.count_onRegister]
    exact count_fDeinterleave N le_rfl PrimitiveGate.TOFF
      (fun q ↦ by simp [Circuit.H, Circuit.count_gate])
      (fun u v h ↦ by simp [Circuit.CNOT, Circuit.count_gate])
  have hWi : ∀ r : QRegister (2 * N) n, ((fDeinterleaveInv N N le_rfl).onRegister r).count PrimitiveGate.TOFF = 0 := by
    intro r; rw [Circuit.count_onRegister]
    exact count_fDeinterleaveInv N le_rfl PrimitiveGate.TOFF
      (fun q ↦ by simp [Circuit.H, Circuit.count_gate])
      (fun u v h ↦ by simp [Circuit.CNOT, Circuit.count_gate])
  simp only [hWf, hWi, count_TOFF_thcPrepareCore, add_zero, zero_add]
  exact count_TOFF_thcSelectDyn ..

private theorem thcEmbSel_val' {N M aleph : ℕ}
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

set_option maxHeartbeats 800000 in
/-- Exact catalytic realization of `U = W_sys† · U_P† · U_S · U_P · W_sys` by `thcMainDyn`! -/
theorem thcMainDyn_cat {Var : Type} [DecidableEq Var] {N M n : ℕ} (v : Var)
    (hN : 0 < N) (hd2 : 2 ≤ thcNumTerms N M) (aleph beth : ℕ)
    (tbl : ℕ → ℕ) (angFn : ℕ → ℕ → ℤ)
    (rActive : QRegister (2 * N + thcBlockAncillasDef N M aleph) n)
    (rScratch : QRegister (thcScratchWidth N M aleph beth) n)
    (rCat : QRegister (thcBCat beth) n)
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    let m := thcBlockAncillasDef N M aleph
    let b' := thcEffBeth beth
    let rSys : QRegister (2 * N) (2 * N + m) := QRegister.block 0 (2 * N) (by omega)
    let rBlock : QRegister m (2 * N + m) := QRegister.block (2 * N) m le_rfl
    let Wsys := rSys.embedUnitary (fDeinterleave N N le_rfl).eval
    let UP := rBlock.embedUnitary (thcPrepareUnitary N M aleph b' tbl)
    let US := (thcEmbSel N M aleph).embedUnitary
      (thcSelectUnitary hN (thcWAng b') (thcBSel N M) (thcKSel N M) angFn)
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj
      (star Wsys * (star UP * (US * (UP * Wsys))))
      (thcMainDyn v hN hd2 aleph beth tbl angFn rActive rScratch rCat hsc hdisj).compile := by
  intro m b' eSys eBlock Wsys UP US
  unfold thcMainDyn
  dsimp only
  simp only [DynamicCircuit.compile_seq]
  have h_a_s : rActive.DisjointWires rScratch := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.concat_apply_left] using hdisj.ne i (Fin.castAdd (thcBCat beth) j)
  have h_a_c : rActive.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.concat_apply_right] using hdisj.ne i (Fin.natAdd (thcScratchWidth N M aleph beth) j)
  let rSys : QRegister (2 * N) n := sliceReg rActive 0 (2 * N) (by omega)
  let rBlock : QRegister m n := sliceReg rActive (2 * N) m (by omega)
  have hrSys_comp : ∀ i : Fin (2 * N), rSys i = rActive (eSys i) := fun i ↦
    congrArg rActive (Fin.ext (by simp [eSys, QRegister.block]))
  have hrBlock_comp : ∀ i : Fin m, rBlock i = rActive (eBlock i) := fun i ↦
    congrArg rActive (Fin.ext (by simp [eBlock, QRegister.block]))
  -- Step 1: `W_fwd`
  have hWf_cat : RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj Wsys
      (DynamicCircuit.circuit ((fDeinterleave N N le_rfl).onRegister rSys) : DynamicCircuit Var n).compile :=
    RealizesCatalyticSubroutine.ofSubTarget eSys hrSys_comp
      (RealizesCatalyticSubroutine.ofCleanSim rSys rScratch rCat hsc
        (by rw [QRegister.disjoint_iff]; intro i j; rw [hrSys_comp i]; exact hdisj.ne _ j) _ _
        (CleanSim.ofCircuit rSys rScratch
          (by rw [QRegister.disjoint_iff]; intro i j; rw [hrSys_comp i]; exact h_a_s.ne _ j)
          (fDeinterleave N N le_rfl)))
  -- Step 5: `W_inv`
  have hWi_cat : RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (star Wsys)
      (DynamicCircuit.circuit ((fDeinterleaveInv N N le_rfl).onRegister rSys) : DynamicCircuit Var n).compile := by
    have hstar : star Wsys = eSys.embedUnitary (fDeinterleaveInv N N le_rfl).eval := by
      rw [eval_fDeinterleaveInv]; apply Subtype.ext
      change (eSys.embedMatrix (fDeinterleave N N le_rfl).eval.1)ᴴ = eSys.embedMatrix (fDeinterleave N N le_rfl).eval.1ᴴ
      exact (QRegister.embedMatrix_conjTranspose ..).symm
    rw [hstar]
    exact RealizesCatalyticSubroutine.ofSubTarget eSys hrSys_comp
      (RealizesCatalyticSubroutine.ofCleanSim rSys rScratch rCat hsc
        (by rw [QRegister.disjoint_iff]; intro i j; rw [hrSys_comp i]; exact hdisj.ne _ j) _ _
        (CleanSim.ofCircuit rSys rScratch
          (by rw [QRegister.disjoint_iff]; intro i j; rw [hrSys_comp i]; exact h_a_s.ne _ j)
          (fDeinterleaveInv N N le_rfl)))
  -- Step 2 & 4: `P_fwd` and `P_inv`
  have hP_lift : ∀ (inv : Bool),
      let rScrP := sliceReg rScratch 0 (thcScratchAncillasDef N M aleph b') (by
        have := thcScratchDef_le_width N M aleph beth; dsimp only [b']; omega)
      let rCat' : QRegister (thcBCat b') n := regCast rCat (thcBCat_effBeth beth).symm
      RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj
        (if inv then star UP else UP)
        (thcPrepareCore (Var := Var) v N M aleph b' inv hd2 rBlock rScrP rCat'
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
          (by rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _) tbl).compile := by
    intro inv rScrP rCat'
    have h1 : rBlock.DisjointWires rScrP := by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _
    have h2 : rBlock.DisjointWires rCat' := by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _
    have h3 : rScrP.DisjointWires rCat' := by rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _
    have hraw := thcPrepareCore_cat (Var := Var) v N M aleph b' inv hd2 rBlock rScrP rCat' h1 h2 h3 tbl
    generalize hPdef : (thcPrepareCore (Var := Var) v N M aleph b' inv hd2 rBlock rScrP rCat' h1 h2 h3 tbl).compile = Pprog at hraw ⊢
    have hsubScr : ∀ j : Fin (thcScratchAncillasDef N M aleph b'),
        ∃ i : Fin (thcScratchWidth N M aleph beth), rScrP j = rScratch i :=
      fun j ↦ ⟨⟨j.val, by have := j.isLt; have := thcScratchDef_le_width N M aleph beth; dsimp only [b'] at *; omega⟩,
        by simp [rScrP, sliceReg]⟩
    have h_blk_all : rBlock.DisjointWires (rScratch.concat rCat hsc) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [hrBlock_comp i]; exact hdisj.ne _ j
    have h_sp_c : rScrP.DisjointWires rCat := by rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _
    have hcast_cat : RealizesCatalyticSubroutine rBlock rScrP rCat h_sp_c
        (disjoint_concat_right h_sp_c
          (by rw [QRegister.disjoint_iff]; intro i j; rcases hsubScr j with ⟨j', hj'⟩; rw [hj']
              simpa [QRegister.concat_apply_left] using h_blk_all.ne i (Fin.castAdd (thcBCat beth) j'))
          (by rw [QRegister.disjoint_iff]; intro i j
              simpa [QRegister.concat_apply_right] using h_blk_all.ne i (Fin.natAdd (thcScratchWidth N M aleph beth) j)))
        (if inv then star (thcPrepareUnitary N M aleph b' tbl) else thcPrepareUnitary N M aleph b' tbl)
        Pprog :=
      RealizesCatalyticSubroutine.ofCatEq (thcBCat_effBeth beth) hraw
    have hsubS := RealizesCatalyticSubroutine.ofSubScratch h_sp_c hsc h_blk_all hsubScr hcast_cat
    have hsubT := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := hdisj) eBlock hrBlock_comp hsubS
    refine RealizesCatalyticSubroutine.ofEq ?_ hsubT
    cases inv
    · rfl
    · apply Subtype.ext
      change eBlock.embedMatrix (thcPrepareUnitary N M aleph b' tbl).1ᴴ =
        (eBlock.embedMatrix (thcPrepareUnitary N M aleph b' tbl).1)ᴴ
      exact QRegister.embedMatrix_conjTranspose ..
  have hPf_cat : RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj UP _ := hP_lift false
  have hPi_cat : RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (star UP) _ := hP_lift true
  -- Compose all 5 steps right-to-left, leaving only the middle `SELECT` goal!
  refine RealizesCatalyticSubroutine.ofEq (by simp only [mul_assoc])
    (RealizesCatalyticSubroutine.seq hWf_cat
      (RealizesCatalyticSubroutine.seq hPf_cat
        (RealizesCatalyticSubroutine.seq (U₁ := US) ?_
          (RealizesCatalyticSubroutine.seq hPi_cat hWi_cat))))
  -- Step 3: `S_mid`
  let w := thcWAng b'
  let maxLen := max 1 (thcRotPerChunk N)
  let bSel := thcBSel N M
  let ru := thcRuSel N M
  let bPh := bSel - ru
  have hru_eq : ru + bPh = bSel := by dsimp only [ru, bPh, bSel]; unfold thcRuSel; omega
  have hscrS : 1 + maxLen * w + w + (w - 1) + bSel ≤ thcScratchWidth N M aleph beth :=
    thcSelectScratch_le_width N M aleph beth hN
  have ha_ne : ∀ (i j : Fin (2 * N + m)), i.val ≠ j.val → rActive i ≠ rActive j :=
    fun i j hij h ↦ hij (congrArg Fin.val (rActive.wires.injective h))
  have hs_ne : ∀ (i j : Fin (thcScratchWidth N M aleph beth)), i.val ≠ j.val → rScratch i ≠ rScratch j :=
    fun i j hij h ↦ hij (congrArg Fin.val (rScratch.wires.injective h))
  have hraw := thcSelectDyn_cat (Var := Var) v hN w maxLen
    (by unfold w thcWAng b' thcEffBeth; omega)
    (by unfold w thcWAng b' thcEffBeth thcBCat; omega)
    (by unfold maxLen; omega) ru bPh (thcKSel N M)
    (by unfold thcKSel; omega)
    (by rw [hru_eq]; exact Nat.le_pow_clog (by decide) (thcKSel N M))
    rSys
    (regCast (sliceReg rBlock (thcOffMu N M aleph) bSel (by dsimp only [m, bSel]; unfold thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega)) hru_eq.symm)
    (regCast (sliceReg rBlock (thcOffNu N M aleph) bSel (by dsimp only [m, bSel]; unfold thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega)) hru_eq.symm)
    (rBlock ⟨thcOffSig N M aleph, by dsimp only [m]; unfold thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩)
    (rBlock ⟨thcOffTau N M aleph, by dsimp only [m]; unfold thcOffTau thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩)
    (rBlock ⟨thcOffSw N M aleph, by dsimp only [m]; unfold thcOffSw thcOffSig thcOffRem thcOffNu thcOffMu thcOffS0 thcBlockAncillasDef thcWQ; omega⟩)
    (rBlock ⟨thcOffGood, by dsimp only [m]; unfold thcOffGood thcBlockAncillasDef thcWQ; omega⟩)
    (rBlock ⟨thcOffSign N M aleph, by dsimp only [m]; unfold thcOffSign thcOffS0 thcBlockAncillasDef thcWQ; omega⟩)
    (rBlock ⟨thcOffIs2 N M aleph, by dsimp only [m]; unfold thcOffIs2 thcOffS0 thcBlockAncillasDef thcWQ; omega⟩)
    (rScratch ⟨0, by omega⟩)
    (sliceReg rScratch 1 (maxLen * w) (by omega))
    (sliceReg rScratch (1 + maxLen * w) w (by omega))
    rCat
    (sliceReg rScratch (1 + maxLen * w + w) (w - 1) (by omega))
    (regCast (sliceReg rScratch (1 + maxLen * w + w + (w - 1)) bSel (by omega)) hru_eq.symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffMu, thcOffNu, thcOffS0]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffMu, thcOffSig, thcOffRem, thcOffNu, thcOffS0]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffMu, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffS0]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffMu, thcOffSw, thcOffSig, thcOffRem, thcOffNu, thcOffS0]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffNu, thcOffSig, thcOffRem, thcOffMu, thcOffS0]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffNu, thcOffTau, thcOffSig, thcOffRem, thcOffMu, thcOffS0]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffNu, thcOffSw, thcOffSig, thcOffRem, thcOffMu, thcOffS0]; have := i.isLt; omega))
    (ha_ne _ _ (by simp [thcOffSig, thcOffTau]))
    (ha_ne _ _ (by simp [thcOffSig, thcOffSw]))
    (ha_ne _ _ (by simp [thcOffTau, thcOffSw]))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, thcOffGood]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, thcOffSign]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, thcOffIs2]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffGood, thcOffMu, thcOffS0]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffSign, thcOffMu, thcOffS0]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffIs2, thcOffMu, thcOffS0]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffGood, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffSign, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_ne _ _ (by simp [sliceReg, regCast, thcOffIs2, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffGood, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffGood, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffGood, thcOffSw, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffSign, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffSign, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffSign, thcOffSw, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffIs2, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffIs2, thcOffTau, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffIs2, thcOffSw, thcOffSig, thcOffRem, thcOffNu, thcOffMu, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffGood, thcOffSign, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffGood, thcOffIs2, thcOffS0]; try omega))
    (ha_ne _ _ (by simp [thcOffSign, thcOffIs2, thcOffS0]; try omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    ((h_a_s.ne _ _).symm) ((h_a_s.ne _ _).symm) ((h_a_s.ne _ _).symm)
    (h_a_s.ne _ _) (h_a_s.ne _ _) (h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_c.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_c.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_c.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (h_a_s.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_c.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact h_a_s.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hsc.ne _ _)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j; exact (hsc.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact (hsc.ne _ _).symm)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hs_ne _ _ (by simp [sliceReg, regCast]; have := i.isLt; omega))
    angFn
  dsimp only at hraw
  have hemb_cast : 2 * N + (ru + bPh + (ru + bPh)) + 2 + 1 + 3 =
      2 * N + (bSel + bSel) + 2 + 1 + 3 := by rw [hru_eq]
  let eSel' : QRegister (2 * N + (ru + bPh + (ru + bPh)) + 2 + 1 + 3) (2 * N + m) :=
    regCast (thcEmbSel N M aleph) hemb_cast.symm
  refine RealizesCatalyticSubroutine.ofEq
    (embedUnitary_thcSelectUnitary_cast hN w (ru + bPh) bSel (thcKSel N M) hru_eq angFn (thcEmbSel N M aleph)) ?_
  have hsubT := RealizesCatalyticSubroutine.ofSubTarget (hdisjT := hdisj) eSel'
    (fun i ↦ by
      have hi := i.isLt
      refine Fin.addCases (fun body ↦ ?_) (fun c3 ↦ ?_) i
      · rw [QRegister.concat_apply_left]
        refine Fin.addCases (fun smnst ↦ ?_) (fun sw0 ↦ ?_) body
        · rw [QRegister.concat_apply_left]
          refine Fin.addCases (fun smn ↦ ?_) (fun st ↦ ?_) smnst
          · rw [QRegister.concat_apply_left]
            refine Fin.addCases (fun s0 ↦ ?_) (fun mn ↦ ?_) smn
            · rw [QRegister.concat_apply_left]
              dsimp only [rSys, sliceReg]
              apply congrArg rActive.wires; apply Fin.ext
              change 0 + s0.val = (thcEmbSel N M aleph ⟨_, _⟩).val
              rw [thcEmbSel_val']; dsimp only; have hs0 := s0.isLt
              simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, hru_eq, bSel]
              split_ifs <;> omega
            · rw [QRegister.concat_apply_right]
              refine Fin.addCases (fun mu ↦ ?_) (fun nu ↦ ?_) mn
              · rw [QRegister.concat_apply_left]
                dsimp only [rBlock, sliceReg, regCast]
                apply congrArg rActive.wires; apply Fin.ext
                change 2 * N + (thcOffMu N M aleph + mu.val) = (thcEmbSel N M aleph ⟨_, _⟩).val
                rw [thcEmbSel_val']; dsimp only; have hmu := mu.isLt
                simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, hru_eq, bSel]
                split_ifs <;> omega
              · rw [QRegister.concat_apply_right]
                dsimp only [rBlock, sliceReg, regCast]
                apply congrArg rActive.wires; apply Fin.ext
                change 2 * N + (thcOffNu N M aleph + nu.val) = (thcEmbSel N M aleph ⟨_, _⟩).val
                rw [thcEmbSel_val']; dsimp only; have hnu := nu.isLt
                simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, hru_eq, bSel]
                split_ifs <;> omega
          · rw [QRegister.concat_apply_right]; fin_cases st
            · apply congrArg rActive.wires; apply Fin.ext
              change 2 * N + thcOffSig N M aleph = (thcEmbSel N M aleph ⟨_, _⟩).val
              rw [thcEmbSel_val']; dsimp only
              simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, Fin.val_zero, Fin.val_one, hru_eq, bSel]
              split_ifs <;> omega
            · apply congrArg rActive.wires; apply Fin.ext
              change 2 * N + thcOffTau N M aleph = (thcEmbSel N M aleph ⟨_, _⟩).val
              rw [thcEmbSel_val']; dsimp only
              simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, Fin.val_zero, Fin.val_one, hru_eq, bSel]
              split_ifs <;> omega
        · rw [QRegister.concat_apply_right]; fin_cases sw0
          apply congrArg rActive.wires; apply Fin.ext
          change 2 * N + thcOffSw N M aleph = (thcEmbSel N M aleph ⟨_, _⟩).val
          rw [thcEmbSel_val']; dsimp only
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, Fin.val_zero, hru_eq, bSel]
          split_ifs <;> omega
      · rw [QRegister.concat_apply_right]; fin_cases c3
        · apply congrArg rActive.wires; apply Fin.ext
          change 2 * N + thcOffGood = (thcEmbSel N M aleph ⟨_, _⟩).val
          rw [thcEmbSel_val']; dsimp only
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, Fin.val_zero, hru_eq, bSel]
          split_ifs <;> omega
        · apply congrArg rActive.wires; apply Fin.ext
          change 2 * N + thcOffSign N M aleph = (thcEmbSel N M aleph ⟨_, _⟩).val
          rw [thcEmbSel_val']; dsimp only
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, Fin.val_one, hru_eq, bSel]
          split_ifs <;> omega
        · apply congrArg rActive.wires; apply Fin.ext
          change 2 * N + thcOffIs2 N M aleph = (thcEmbSel N M aleph ⟨_, _⟩).val
          rw [thcEmbSel_val']; dsimp only
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_mk, hru_eq, bSel]
          split_ifs <;> omega)
    (RealizesCatalyticSubroutine.ofSubScratch _ hsc
      (by
        rw [QRegister.disjoint_iff]; intro i j
        have hi := i.isLt
        refine Fin.addCases (fun body ↦ ?_) (fun c3 ↦ ?_) i
        · rw [QRegister.concat_apply_left]
          refine Fin.addCases (fun smnst ↦ ?_) (fun sw0 ↦ ?_) body
          · rw [QRegister.concat_apply_left]
            refine Fin.addCases (fun smn ↦ ?_) (fun st ↦ ?_) smnst
            · rw [QRegister.concat_apply_left]
              refine Fin.addCases (fun s0 ↦ ?_) (fun mn ↦ ?_) smn
              · rw [QRegister.concat_apply_left]; exact hdisj.ne _ j
              · rw [QRegister.concat_apply_right]
                refine Fin.addCases (fun mu ↦ ?_) (fun nu ↦ ?_) mn
                · rw [QRegister.concat_apply_left]; exact hdisj.ne _ j
                · rw [QRegister.concat_apply_right]; exact hdisj.ne _ j
            · rw [QRegister.concat_apply_right]; fin_cases st <;> exact hdisj.ne _ j
          · rw [QRegister.concat_apply_right]; fin_cases sw0; exact hdisj.ne _ j
        · rw [QRegister.concat_apply_right]; fin_cases c3 <;> exact hdisj.ne _ j)
      (fun j ↦ by
        refine Fin.addCases (fun a0 ↦ ?_) (fun rest ↦ ?_) j
        · rw [QRegister.concat_apply_left]; exact ⟨⟨0, by omega⟩, rfl⟩
        · rw [QRegister.concat_apply_right]
          refine Fin.addCases (fun a1 ↦ ?_) (fun rest2 ↦ ?_) rest
          · rw [QRegister.concat_apply_left]; exact ⟨⟨1 + a1.val, by have := a1.isLt; omega⟩, rfl⟩
          · rw [QRegister.concat_apply_right]
            refine Fin.addCases (fun a2 ↦ ?_) (fun rest3 ↦ ?_) rest2
            · rw [QRegister.concat_apply_left]; exact ⟨⟨1 + maxLen * w + a2.val, by have := a2.isLt; omega⟩, rfl⟩
            · rw [QRegister.concat_apply_right]
              refine Fin.addCases (fun a3 ↦ ?_) (fun a4 ↦ ?_) rest3
              · rw [QRegister.concat_apply_left]; exact ⟨⟨1 + maxLen * w + w + a3.val, by have := a3.isLt; omega⟩, rfl⟩
              · rw [QRegister.concat_apply_right]; exact ⟨⟨1 + maxLen * w + w + (w - 1) + a4.val, by have := a4.isLt; omega⟩, rfl⟩)
      hraw)
  exact hsubT

/-! ## Section 5: Classical Witness Extraction Helper for `thc.IsRounded` -/

/-- Extract canonical rounded decomposition data at `b' = max beth 2`. -/
noncomputable def thcExtract {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lamMax : ℝ)
    (hR : thc.IsRounded aleph beth lamMax) :=
  let hR' := isRounded_max_two hR
  let k2 : Fin M → Fin N → ℤ := fun μ ↦ Classical.choose (hR'.1 μ)
  let t : Fin N → ℝ := Classical.choose hR'.2
  let k1 : Fin N → Fin N → ℤ := Classical.choose (Classical.choose_spec hR'.2)
  (k2, t, k1)

theorem thcExtract_spec {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lamMax : ℝ)
    (hR : thc.IsRounded aleph beth lamMax) :
    let b' := thcEffBeth beth
    let data := thcExtract thc aleph beth lamMax hR
    let k2 := data.1
    let t := data.2.1
    let k1 := data.2.2
    let u := fun ℓ ↦ givensLeaf b' (k1 ℓ)
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    let q := lamRep / ((thcNumTerms N M : ℝ) * 2 ^ aleph)
    (∀ μ, thc.chi μ = givensLeaf b' (k2 μ)) ∧
    thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ) ∧
    lamRep ≤ lamMax ∧
    (∀ ℓ, ∃ j : ℕ, |t ℓ| = j * q) ∧
    (∀ μ ν, μ < ν → ∃ j : ℕ, |thc.zeta μ ν| = j * q) ∧
    (∀ μ, ∃ j : ℕ, |thc.zeta μ μ| = 2 * j * q) := by
  let hR' := isRounded_max_two hR
  exact ⟨fun μ ↦ Classical.choose_spec (hR'.1 μ),
    Classical.choose_spec (Classical.choose_spec hR'.2)⟩

end QuantumComputation.THC

/-!
## Part 4 & 5: Specification Interface (`QuantumComputation.Specs`)
-/

namespace QuantumComputation.Specs

open Operator Matrix Circuit DynamicCircuit QuantumComputation.THC
open scoped Matrix Real
open THCFactorization (Var)
open THCFactorization.Var (v)

/-- Number of block-encoding ancilla qubits used by `thcCandidateProgram`. -/
def thcBlockAncillas (N M aleph _beth : ℕ) (_lamMax _εSynth : ℝ) : ℕ :=
  thcBlockAncillasDef N M aleph

/-- Number of clean scratch ancilla qubits (e.g. for QROM outputs and adders), returned to `|0⟩`
at the end of each step, used by `thcCandidateProgram`. -/
def thcScratchAncillas (N M aleph beth : ℕ) (_lamMax _εSynth : ℝ) : ℕ :=
  thcScratchWidth N M aleph beth

/-- Number of qubits `b` of the phase-gradient catalyst used by `thcCandidateProgram`. -/
def thcCatalystQubits (_N _M _aleph beth : ℕ) (_lamMax _εSynth : ℝ) : ℕ :=
  thcBCat beth

/-- Total logical qubits $2N + m_{\text{block}} + m_{\text{scratch}} + b$ of `thcCandidateProgram`.
Unlike Lee et al. (2021), Table III, this excludes the phase-estimation control register. -/
abbrev thcTotalLogicalQubits (N M aleph beth : ℕ) (lamMax εSynth : ℝ) : ℕ :=
  2 * N + thcBlockAncillas N M aleph beth lamMax εSynth +
    thcScratchAncillas N M aleph beth lamMax εSynth + thcCatalystQubits N M aleph beth lamMax εSynth

/-- Claimed subnormalization $\alpha$ of the block-encoding built by `thcCandidateProgram`. -/
noncomputable def thcCandidateAlpha {N M : ℕ} (thc : THCFactorization N M)
    (_η aleph beth : ℕ) (lamMax _εSynth : ℝ) : ℝ := by
  classical
  exact if hR : thc.IsRounded aleph beth lamMax then
    let data := thcExtract thc aleph beth lamMax hR
    let t := data.2.1
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    if hN : 0 < N then
      if hpos : 0 < lamRep then
        if hd2 : 2 ≤ thcNumTerms N M then
          lamRep / thcAAProb N M (thcEffBeth beth)
        else lamRep
      else 1
    else 1
  else 1

/-- Claimed energy offset $c$ of the block-encoding built by `thcCandidateProgram`. -/
noncomputable def thcCandidateOffset {N M : ℕ} (thc : THCFactorization N M)
    (_η aleph beth : ℕ) (lamMax _εSynth : ℝ) : ℝ := by
  classical
  exact if hR : thc.IsRounded aleph beth lamMax then
    let data := thcExtract thc aleph beth lamMax hR
    let t := data.2.1
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    let pOk := thcAAProb N M (thcEffBeth beth)
    let c0 := (∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν
    if hN : 0 < N then
      if hpos : 0 < lamRep then
        if hd2 : 2 ≤ thcNumTerms N M then
          c0 - lamRep * (1 - pOk) / pOk
        else c0
      else 0
    else 0
  else 0

/-- Candidate circuit for the self-inverse block-encoding unitary of `thc` on the active register
`rActive` (`2 * N` system qubits followed by the block-encoding ancillas), using clean scratch
ancillas `rScratch` and the phase-gradient catalyst `rCat`. -/
noncomputable def thcCandidateProgram {N M n : ℕ} (thc : THCFactorization N M)
    (_η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (rActive : QRegister (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth) n)
    (rScratch : QRegister (thcScratchAncillas N M aleph beth lamMax εSynth) n)
    (rCat : QRegister (thcCatalystQubits N M aleph beth lamMax εSynth) n) :
    DynamicCircuit Var n := by
  classical
  exact if hR : thc.IsRounded aleph beth lamMax then
    let data := thcExtract thc aleph beth lamMax hR
    let k2 := data.1
    let t := data.2.1
    let k1 := data.2.2
    let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    if hN : 0 < N then
      if hpos : 0 < lamRep then
        if hd2 : 2 ≤ thcNumTerms N M then
          if hdisjAll : ∃ (hsc : rScratch.DisjointWires rCat),
              rActive.DisjointWires (rScratch.concat rCat hsc) then
            let hsc := Classical.choose hdisjAll
            let hdisj := Classical.choose_spec hdisjAll
            let hspec := thcExtract_spec thc aleph beth lamMax hR
            let hbe := thc_block_encoding_eq hN (by unfold thcEffBeth; omega) hd2 thc t k1 k2
              hspec.1 hspec.2.1 hpos hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2
            let tbl := Classical.choose hbe
            thcMainDyn v hN hd2 aleph beth tbl (thcAngFn k1 k2) rActive rScratch rCat hsc hdisj
          else .circuit Circuit.identity
        else
          -- `N = 1, M = 0` exact pure-Clifford (`0` `T`, `0` `TOFF`) block encoding
          if hN1 : N = 1 then
            let m := thcBlockAncillasDef 1 M aleph
            have hm : 0 < m := by unfold m thcBlockAncillasDef thcWQ; omega
            let rAct1 : QRegister (2 + m) n := regCast rActive (by subst hN1; rfl)
            let t0 := t ⟨0, hN⟩
            .circuit ((thcSingleOrbCirc hm (decide (0 < t0))).onRegister rAct1)
          else .circuit Circuit.identity
      else
        have hm : 0 < thcBlockAncillasDef N M aleph := by unfold thcBlockAncillasDef thcWQ; omega
        .circuit (Circuit.X (rActive ⟨2 * N, by unfold thcBlockAncillas; omega⟩))
    else
      have hm : 0 < thcBlockAncillasDef N M aleph := by unfold thcBlockAncillasDef thcWQ; omega
      .circuit (Circuit.X (rActive ⟨2 * N, by unfold thcBlockAncillas; omega⟩))
  else .circuit Circuit.identity

/-- For any THC factorization rounded to `aleph`/`beth` bits with LCU 1-norm at most `lamMax`,
and `η ≤ 2 * N`, `thcCandidateProgram` realizes, with clean scratch and a restored phase-gradient
catalyst, a self-inverse unitary `U` block-encoding `(Heff - c • 1) / α`, with `α` and `c` given
by `thcCandidateAlpha` and `thcCandidateOffset`, where `Heff` preserves and agrees with
`thcHamiltonian thc` on the `η`-electron sector within `εSynth`. -/
theorem thc_correctness
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth)))
      (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary
        (thcCandidateAlpha thc η aleph beth lamMax εSynth)
        (Heff - (thcCandidateOffset thc η aleph beth lamMax εSynth : ℂ) •
          (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth) n)
        (rScratch : QRegister (thcScratchAncillas N M aleph beth lamMax εSynth) n)
        (rCat : QRegister (thcCatalystQubits N M aleph beth lamMax εSynth) n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat).compile := by
  let _ := hη
  have hagree : AgreesOnElectronSector N η (thcHamiltonian thc) (thcHamiltonian thc) εSynth := by
    refine ⟨thcHamiltonian_comm_sector thc η, ?_⟩
    rw [sub_self, Matrix.mul_zero, Matrix.zero_mul]
    change ‖(Matrix.toEuclideanLin (0 : Operator (2 ^ (2 * N)))).toContinuousLinearMap‖ ≤ εSynth
    simp [hεSynth.le]
  let data := thcExtract thc aleph beth lamMax hround
  let k2 := data.1
  let t := data.2.1
  let k1 := data.2.2
  let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
  have hspec := thcExtract_spec thc aleph beth lamMax hround
  have hm_pos : 0 < thcBlockAncillasDef N M aleph := by unfold thcBlockAncillasDef thcWQ; omega
  -- Helper for trivial `thcHamiltonian thc = 0` cases (`N = 0` or `lamRep = 0`)
  have hzero_case : thcHamiltonian thc = 0 →
      thcCandidateAlpha thc η aleph beth lamMax εSynth = 1 →
      thcCandidateOffset thc η aleph beth lamMax εSynth = 0 →
      (∀ {n : ℕ} (rActive : QRegister (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth) n)
          (rScratch : QRegister (thcScratchAncillas N M aleph beth lamMax εSynth) n)
          (rCat : QRegister (thcCatalystQubits N M aleph beth lamMax εSynth) n),
        thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat =
          .circuit (Circuit.X (rActive ⟨2 * N, by unfold thcBlockAncillas; omega⟩))) →
      ∃ (U : Unitary (2 ^ (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth)))
        (Heff : Operator (2 ^ (2 * N))),
        IsQubitizedBlockEncodingUnitary
          (thcCandidateAlpha thc η aleph beth lamMax εSynth)
          (Heff - (thcCandidateOffset thc η aleph beth lamMax εSynth : ℂ) •
            (1 : Operator (2 ^ (2 * N)))) U ∧
        AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
        ∀ {n : ℕ}
          (rActive : QRegister (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth) n)
          (rScratch : QRegister (thcScratchAncillas N M aleph beth lamMax εSynth) n)
          (rCat : QRegister (thcCatalystQubits N M aleph beth lamMax εSynth) n)
          (hsc : rScratch.DisjointWires rCat)
          (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
          RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
            (thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat).compile := by
    intro hH0 hα1 hc0 hPeq
    let e0 : QRegister 1 (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth) :=
      QRegister.singleton ⟨2 * N, by unfold thcBlockAncillas; omega⟩
    refine ⟨e0.embedUnitary (Circuit.X (0 : Wire 1)).eval, thcHamiltonian thc, ?_, hagree, ?_⟩
    · rw [hH0, hα1, hc0]; simp only [Complex.ofReal_zero, zero_smul, sub_zero]
      exact zero_block_encoding hm_pos
    · intro n rActive rScratch rCat hsc hdisj
      rw [hPeq rActive rScratch rCat]
      have h_a_s : rActive.DisjointWires rScratch := by
        rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.concat_apply_left] using hdisj.ne i (Fin.castAdd _ j)
      have hX_on : Circuit.X (rActive ⟨2 * N, Nat.lt_add_of_pos_right hm_pos⟩) =
          (Circuit.X (0 : Wire 1)).onRegister (QRegister.singleton (rActive ⟨2 * N, Nat.lt_add_of_pos_right hm_pos⟩)) := by
        simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq, heq_eq_eq, true_and]
        unfold QRegister.compose
        congr 1
      rw [hX_on]
      exact RealizesCatalyticSubroutine.ofSubTarget (hdisjT := hdisj) e0 (fun i ↦ by fin_cases i; rfl)
        (RealizesCatalyticSubroutine.ofCleanSim
          (QRegister.singleton (rActive ⟨2 * N, Nat.lt_add_of_pos_right hm_pos⟩)) rScratch rCat hsc
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact hdisj.ne _ j) _ _
          (CleanSim.ofCircuit
            (QRegister.singleton (rActive ⟨2 * N, Nat.lt_add_of_pos_right hm_pos⟩)) rScratch
            (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; exact h_a_s.ne _ j)
            (Circuit.X (0 : Wire 1))))
  by_cases hN : 0 < N
  · by_cases hpos : 0 < ∑ ℓ, |(thcExtract thc aleph beth lamMax hround).2.1 ℓ| +
      2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    · by_cases hd2 : 2 ≤ thcNumTerms N M
      · -- Main case (`0 < N`, `0 < lamRep`, `2 ≤ d`)!
        have hbe := thc_block_encoding_eq hN (by unfold thcEffBeth; omega) hd2 thc t k1 k2
          hspec.1 hspec.2.1 hpos hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2
        let tbl := Classical.choose hbe
        have hblk : IsQubitizedBlockEncodingUnitary (lamRep / thcAAProb N M (thcEffBeth beth))
            (thcHamiltonian thc -
              (((∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν -
                lamRep * (1 - thcAAProb N M (thcEffBeth beth)) / thcAAProb N M (thcEffBeth beth) : ℝ) : ℂ) •
                (1 : Operator (2 ^ (2 * N)))) _ := Classical.choose_spec hbe
        have hα_eq : thcCandidateAlpha thc η aleph beth lamMax εSynth =
            lamRep / thcAAProb N M (thcEffBeth beth) := by
          unfold thcCandidateAlpha; simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_pos hd2]; rfl
        have hc_eq : thcCandidateOffset thc η aleph beth lamMax εSynth =
            ((∑ ℓ : Fin N, t ℓ) - 2⁻¹ * ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν) -
              lamRep * (1 - thcAAProb N M (thcEffBeth beth)) / thcAAProb N M (thcEffBeth beth) := by
          unfold thcCandidateOffset; simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_pos hd2]; rfl
        refine ⟨_, thcHamiltonian thc, by rw [hα_eq, hc_eq]; exact hblk, hagree, ?_⟩
        intro n rActive rScratch rCat hsc hdisj
        have hex : ∃ (hsc' : rScratch.DisjointWires rCat),
            rActive.DisjointWires (rScratch.concat rCat hsc') := ⟨hsc, hdisj⟩
        have hP : thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat =
            thcMainDyn v hN hd2 aleph beth tbl (thcAngFn k1 k2) rActive rScratch rCat hsc hdisj := by
          unfold thcCandidateProgram
          simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_pos hd2, dif_pos hex]; rfl
        rw [hP]
        exact thcMainDyn_cat v hN hd2 aleph beth tbl (thcAngFn k1 k2) rActive rScratch rCat hsc hdisj
      · -- Edge case `N = 1, M = 0, 0 < lamRep`!
        have hN1 : N = 1 := by
          have : thcNumTerms N M < 2 := by omega
          unfold thcNumTerms at this; omega
        have hM0 : M = 0 := by
          have : thcNumTerms N M < 2 := by omega
          unfold thcNumTerms at this
          by_contra hM; have : 1 ≤ M := by omega
          have : 1 ≤ M * (M + 1) / 2 := by
            have : 2 ≤ M * (M + 1) := by nlinarith
            omega
          omega
        subst hN1; subst hM0
        have hα_eq : thcCandidateAlpha thc η aleph beth lamMax εSynth = |t 0| := by
          unfold thcCandidateAlpha
          rw [dif_pos hround, dif_pos hN, dif_pos hpos, dif_neg hd2]
          simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]; rfl
        have hc_eq : thcCandidateOffset thc η aleph beth lamMax εSynth = t 0 := by
          unfold thcCandidateOffset
          rw [dif_pos hround, dif_pos hN, dif_pos hpos, dif_neg hd2]
          simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero]; rfl
        have ht0_eq : thc.h1eMod 0 0 = t 0 := by
          have hT0 := congrFun (congrFun hspec.2.1 0) 0
          have hgl : givensLeaf (thcEffBeth beth) (k1 0) 0 = 1 := by
            unfold givensLeaf
            have hemp : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by decide
            simp [hemp]
          unfold thcShiftedOneBody at hT0
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one,
            Matrix.smul_apply, smul_eq_mul, vecMulVec_apply] at hT0
          change thc.h1eMod 0 0 = t 0 * (givensLeaf (thcEffBeth beth) (k1 0) 0 *
            givensLeaf (thcEffBeth beth) (k1 0) 0) at hT0
          rw [hgl, one_mul, mul_one] at hT0; exact hT0
        have hpos0 : 0 < |t 0| := by
          simpa [t, data, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty] using hpos
        refine ⟨(thcSingleOrbCirc hm_pos (decide (0 < t 0))).eval, thcHamiltonian thc, ?_, hagree, ?_⟩
        · rw [hα_eq, hc_eq]
          exact thcSingleOrbCirc_block_encoding hm_pos thc (t 0) ht0_eq hpos0
        · intro n rActive rScratch rCat hsc hdisj
          have hP : thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat =
              .circuit ((thcSingleOrbCirc hm_pos (decide (0 < t 0))).onRegister rActive) := by
            unfold thcCandidateProgram
            simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_neg hd2, dif_pos rfl]
            rfl
          rw [hP]
          have h_a_s : rActive.DisjointWires rScratch := by
            rw [QRegister.disjoint_iff]; intro i j
            simpa [QRegister.concat_apply_left] using hdisj.ne i (Fin.castAdd _ j)
          exact RealizesCatalyticSubroutine.ofCleanSim rActive rScratch rCat hsc hdisj _ _
            (CleanSim.ofCircuit rActive rScratch h_a_s _)
    · -- Edge case `0 < N, lamRep = 0`!
      have hpos' : ¬(0 < lamRep) := hpos
      have hlam0 : lamRep = 0 := by
        have hnn : 0 ≤ lamRep := by
          dsimp only [lamRep]
          exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        linarith
      have ht_zero : ∀ ℓ : Fin N, t ℓ = 0 := fun ℓ ↦ by
        have hsum1 : ∑ j : Fin N, |t j| = 0 := by
          have h2 : 0 ≤ 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν| :=
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          have h1 : 0 ≤ ∑ j : Fin N, |t j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          dsimp only [lamRep] at hlam0; linarith
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (t j))).mp hsum1 ℓ (Finset.mem_univ _)
        exact abs_eq_zero.mp this
      have hzeta_zero : ∀ μ ν : Fin M, thc.zeta μ ν = 0 := fun μ ν ↦ by
        have hsum2 : ∑ a : Fin M, ∑ b : Fin M, |thc.zeta a b| = 0 := by
          have h1 : ∑ j : Fin N, |t j| = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [ht_zero j]
          dsimp only [lamRep] at hlam0; linarith
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ abs_nonneg (thc.zeta a b))).mp hsum2 μ (Finset.mem_univ _)
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ abs_nonneg (thc.zeta μ b))).mp hinner ν (Finset.mem_univ _)
        exact abs_eq_zero.mp this
      have hH0 : thcHamiltonian thc = 0 := by
        have hh1e : thc.h1eMod = 0 := by
          ext p q
          have hT := congrFun (congrFun hspec.2.1 p) q
          unfold thcShiftedOneBody at hT
          have ht0' : ∀ ℓ : Fin N, (thcExtract thc aleph beth lamMax hround).2.1 ℓ = 0 := ht_zero
          simp only [hzeta_zero, zero_mul, Finset.sum_const_zero, add_zero, ht0', zero_smul,
            Matrix.zero_apply] at hT ⊢
          exact hT
        unfold thcHamiltonian oneBodyHamiltonian
        simp [hh1e, hzeta_zero]
      exact hzero_case hH0
        (by unfold thcCandidateAlpha; simp only [dif_pos hround, dif_pos hN, dif_neg hpos])
        (by unfold thcCandidateOffset; simp only [dif_pos hround, dif_pos hN, dif_neg hpos])
        (fun rActive rScratch rCat ↦ by
          unfold thcCandidateProgram; simp only [dif_pos hround, dif_pos hN, dif_neg hpos])
  · -- Edge case `N = 0`!
    have hN0 : N = 0 := by omega
    subst hN0
    have hH0 : thcHamiltonian thc = 0 := by
      unfold thcHamiltonian oneBodyHamiltonian orbitalNumberOp
      simp
    exact hzero_case hH0
      (by unfold thcCandidateAlpha; simp [dif_pos hround, dif_neg hN])
      (by unfold thcCandidateOffset; simp [dif_pos hround, dif_neg hN])
      (fun rActive rScratch rCat ↦ by
        unfold thcCandidateProgram; simp [dif_pos hround, dif_neg hN])

/-!
## Part 5: `T`-Count Cost Target
-/

/-- Claimed total `T` count of qubitized phase estimation to accuracy `εQPE` with
`thcCandidateProgram`, for `η` electrons and rank-`M` THC factorizations of `N` spatial orbitals
rounded to `aleph`/`beth` bits with LCU 1-norm at most `lamMax`, at synthesis tolerance `εSynth`.

Worked example (Lee et al. 2021, Table III, with `εQPE = 1e-3` Ha from their Eq. 25): their THC
circuit uses `5.3e9` Toffolis, i.e. `2.12e10` `T` gates at `4` `T` gates per Toffoli, and `2142`
logical qubits for the Reiher et al. FeMoco active space (`N = 54`, `η = 54`) with `M = 350`,
`aleph = 10`, `beth = 16` and `lamMax = 306.3` Ha, and `3.2e10` Toffolis (`1.28e11` `T` gates) and
`2196` qubits for the Li et al. one (`N = 76`, `η = 113`) with `M = 450`, `aleph = 10`,
`beth = 20` and `lamMax = 1201.5` Ha. Their qubit counts include the phase-estimation control
register, which `thcTotalLogicalQubits` excludes. -/
noncomputable def thcTCost (N M _η aleph beth : ℕ) (lamMax _εSynth εQPE : ℝ) : ℕ :=
  thcTCostDef N M aleph (thcEffBeth beth) lamMax εQPE

/-- On every rank-`M` THC factorization rounded to `aleph`/`beth` bits with LCU 1-norm at most
`lamMax`, `thcCandidateProgram` uses no `TOFF` gates, and its `T` count over the `qpeWalkSteps`
walk steps of phase estimation to accuracy `εQPE` is at most `thcTCost`. -/
theorem thc_t_cost
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + thcBlockAncillas N M aleph beth lamMax εSynth) n)
    (rScratch : QRegister (thcScratchAncillas N M aleph beth lamMax εSynth) n)
    (rCat : QRegister (thcCatalystQubits N M aleph beth lamMax εSynth) n) :
    let P := thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (thcCandidateAlpha thc η aleph beth lamMax εSynth) εQPE *
        P.count PrimitiveGate.T ≤ thcTCost N M η aleph beth lamMax εSynth εQPE := by
  dsimp only
  let data := thcExtract thc aleph beth lamMax hround
  let t := data.2.1
  let lamRep := ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
  have hspec := thcExtract_spec thc aleph beth lamMax hround
  have hX_T : ∀ w : Wire n, (DynamicCircuit.circuit (Var := Var) (Circuit.X w)).count PrimitiveGate.T = 0 :=
    fun w ↦ by simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  have hX_TOFF : ∀ w : Wire n, (DynamicCircuit.circuit (Var := Var) (Circuit.X w)).count PrimitiveGate.TOFF = 0 :=
    fun w ↦ by simp [DynamicCircuit.count, Circuit.X, Circuit.count_gate]
  have hid_T : (DynamicCircuit.circuit (Var := Var) (Circuit.identity : Circuit n)).count PrimitiveGate.T = 0 := by
    simp [DynamicCircuit.count]
  have hid_TOFF : (DynamicCircuit.circuit (Var := Var) (Circuit.identity : Circuit n)).count PrimitiveGate.TOFF = 0 := by
    simp [DynamicCircuit.count]
  by_cases hN : 0 < N
  · by_cases hpos : 0 < ∑ ℓ, |(thcExtract thc aleph beth lamMax hround).2.1 ℓ| +
      2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|
    · by_cases hd2 : 2 ≤ thcNumTerms N M
      · by_cases hdisjAll : ∃ (hsc : rScratch.DisjointWires rCat),
            rActive.DisjointWires (rScratch.concat rCat hsc)
        · -- Main case
          let hbe := thc_block_encoding_eq hN (by unfold thcEffBeth; omega) hd2 thc t data.2.2 data.1
            hspec.1 hspec.2.1 hpos hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2
          let tbl := Classical.choose hbe
          have hP_eq : thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat =
              thcMainDyn v hN hd2 aleph beth tbl (thcAngFn data.2.2 data.1) rActive rScratch rCat
                (Classical.choose hdisjAll) (Classical.choose_spec hdisjAll) := by
            unfold thcCandidateProgram
            simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_pos hd2, dif_pos hdisjAll]; rfl
          rw [hP_eq]
          refine ⟨count_TOFF_thcMainDyn .., ?_⟩
          have hT := count_T_thcMainDyn v hN hd2 aleph beth tbl (thcAngFn data.2.2 data.1)
            rActive rScratch rCat (Classical.choose hdisjAll) (Classical.choose_spec hdisjAll)
          have hα_eq : thcCandidateAlpha thc η aleph beth lamMax εSynth =
              lamRep / thcAAProb N M (thcEffBeth beth) := by
            unfold thcCandidateAlpha
            simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_pos hd2]; rfl
          have hpos' : 0 < lamRep := hpos
          have hsteps : qpeWalkSteps (lamRep / thcAAProb N M (thcEffBeth beth)) εQPE ≤
              qpeWalkSteps (lamMax / thcAAProbMin (thcEffBeth beth)) εQPE := by
            unfold qpeWalkSteps
            by_cases hε : 0 < εQPE
            · apply Nat.ceil_mono
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ Real.pi_nonneg
              have hp_min : 0 < thcAAProbMin (thcEffBeth beth) := thcAAProbMin_pos _
              have hp_ge : thcAAProbMin (thcEffBeth beth) ≤ thcAAProb N M (thcEffBeth beth) :=
                thcAAProb_ge_min N M (thcEffBeth beth)
              have hlam_le : lamRep ≤ lamMax := hspec.2.2.1
              exact div_le_div₀ (by linarith) hlam_le hp_min hp_ge
            · have hle0 : π * (lamRep / thcAAProb N M (thcEffBeth beth)) / (2 * εQPE) ≤ 0 := by
                have hnum : 0 ≤ π * (lamRep / thcAAProb N M (thcEffBeth beth)) :=
                  mul_nonneg Real.pi_nonneg (div_nonneg (le_of_lt hpos') (le_of_lt (thcAAProb_pos N M _)))
                by_cases h0 : εQPE = 0
                · simp [h0]
                · have hlt : εQPE < 0 := lt_of_le_of_ne (not_lt.mp hε) h0
                  exact div_nonpos_of_nonneg_of_nonpos hnum (by linarith)
              rw [Nat.ceil_eq_zero.mpr hle0]; exact Nat.zero_le _
          rw [hα_eq]; unfold thcTCost thcTCostDef
          exact Nat.mul_le_mul hsteps hT
        · -- Disjointness false fallback (`Circuit.identity`)
          have hP_eq : thcCandidateProgram thc η aleph beth lamMax εSynth rActive rScratch rCat =
              .circuit Circuit.identity := by
            unfold thcCandidateProgram
            simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_pos hd2, dif_neg hdisjAll]
          rw [hP_eq, hid_TOFF, hid_T, mul_zero]; exact ⟨rfl, Nat.zero_le _⟩
      · -- `N = 1, M = 0` (`thcSingleOrbCirc`, `0` `T`, `0` `TOFF`)
        unfold thcCandidateProgram
        simp only [dif_pos hround, dif_pos hN, dif_pos hpos, dif_neg hd2]
        by_cases hN1 : N = 1
        · simp only [dif_pos hN1, DynamicCircuit.count, Circuit.count_onRegister,
            count_TOFF_thcSingleOrbCirc, count_T_thcSingleOrbCirc, mul_zero]
          exact ⟨trivial, Nat.zero_le _⟩
        · simp only [dif_neg hN1, hid_TOFF, hid_T, mul_zero]; exact ⟨trivial, Nat.zero_le _⟩
    · -- `lamRep = 0` (`Circuit.X`, `0` `T`, `0` `TOFF`)
      unfold thcCandidateProgram
      simp only [dif_pos hround, dif_pos hN, dif_neg hpos, hX_TOFF, hX_T, mul_zero]
      exact ⟨trivial, Nat.zero_le _⟩
  · -- `N = 0` (`Circuit.X`, `0` `T`, `0` `TOFF`)
    unfold thcCandidateProgram
    simp only [dif_pos hround, dif_neg hN, hX_TOFF, hX_T, mul_zero]
    exact ⟨trivial, Nat.zero_le _⟩

end QuantumComputation.Specs
