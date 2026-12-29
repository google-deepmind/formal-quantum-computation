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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.CatalystCombinators
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.FermionDeinterleave
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwapFinal

/-!
# Streamed, Strictly Hermitian Involutory `SELECT` for THC

Implements:
1. `spinSwapCondDyn` (`4 * N` `T`, `0` `TOFF`): controlled block swap between spin-up and
   spin-down orbitals in deinterleaved layout, matching `FermionSweep.spinSwapCirc`.
2. `selectTwoBodySwapDyn` (`4 * (bN + 1)` `T`, `0` `TOFF`): controlled swap of `(μ, σ) ↔ (ν, τ)`
   and flip of symmetrization wire `rSw`.
3. `givensChunkDyn` & `givensChunkInvDyn`: whole-rotation chunks of catalytic Givens gates
   (`8 * (beth - 1) - 4` `T` per rotation, `0` `TOFF`, `0` error).
4. `thcSelectDyn`: exact strictly Hermitian, involutory `SELECT`:
   `CZ(isGoodBar, rSign) · Z̃_1 · (SWAP_{1↔2} · X_{rSw}) · Z̃_2`!
   - On `isGoodBar = 0`: `I`.
   - On `isGoodBar = 1, is2 = 0`: `(-1)^{rSign} Z̃_{μ,σ}`.
   - On `isGoodBar = 1, is2 = 1`: `(-1)^{rSign} Z̃_{μ,σ} · (SWAP · X_{rSw}) · Z̃_{μ,σ}`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Pure-Clifford Controlled-Z and Embedded Circuit Helpers -/

/-- Pure-Clifford `CZ(a, b)` implemented as `H b ;; CNOT a b ;; H b` (`0` `T`, `0` `TOFF`). -/
def czCirc {n : ℕ} (a b : Wire n) (hab : a ≠ b) : Circuit n :=
  Circuit.H b ;;ᶜ Circuit.CNOT a b hab ;;ᶜ Circuit.H b

@[simp]
theorem count_T_czCirc {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (czCirc a b hab).count PrimitiveGate.T = 0 := by
  simp [czCirc]

@[simp]
theorem count_TOFF_czCirc {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (czCirc a b hab).count PrimitiveGate.TOFF = 0 := by
  simp [czCirc]

/-- Exact action of `czCirc a b hab`: flips phase by `-1` iff `β a = 1 ∧ β b = 1`. -/
theorem ket_czCirc {n : ℕ} (a b : Wire n) (hab : a ≠ b) (β : BitAssignment n) :
    (czCirc a b hab).eval.1 *ᵥ ket β =
      (if β a = 1 ∧ β b = 1 then (-1 : ℂ) else 1) • ket β := by
  have hsq : ((√(1 / 2 : ℝ) : ℂ)) * ((√(1 / 2 : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [show (√(1 / 2 : ℝ) : ℂ) * (√(1 / 2 : ℝ) : ℂ) = ((√(1 / 2 : ℝ) * √(1 / 2 : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hCNOT_b : ∀ s : ZMod 2,
      (Circuit.CNOT a b hab).eval.1 *ᵥ ket (Function.update β b s) =
        ket (Function.update β b (s + β a)) := fun s ↦ by
    rw [ket_CNOT, Function.update_of_ne hab, Function.update_self, Function.update_idem]
  have hH_b : ∀ s : ZMod 2,
      (Circuit.H b).eval.1 *ᵥ ket (Function.update β b s) =
        (√(1 / 2 : ℝ) : ℂ) • (ket (Function.update β b 0) +
          (if s = 0 then (1 : ℂ) else -1) • ket (Function.update β b 1)) := fun s ↦ by
    rw [ket_H, Function.update_self, Function.update_idem, Function.update_idem]
    split_ifs <;> (ext i; simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)
  rw [czCirc, eval_seq_mulVec, eval_seq_mulVec]
  have h1 : (Circuit.H b).eval.1 *ᵥ ket β =
      (√(1 / 2 : ℝ) : ℂ) • (ket (Function.update β b 0) +
        (if β b = 0 then (1 : ℂ) else -1) • ket (Function.update β b 1)) := by
    simpa [Function.update_eq_self] using hH_b (β b)
  rw [h1, Matrix.mulVec_smul, Matrix.mulVec_add, hCNOT_b 0,
    Matrix.mulVec_smul (Circuit.CNOT a b hab).eval.1, hCNOT_b 1,
    Matrix.mulVec_smul (Circuit.H b).eval.1, Matrix.mulVec_add,
    Matrix.mulVec_smul (Circuit.H b).eval.1, hH_b (0 + β a), hH_b (1 + β a)]
  have h0b : Function.update β b (β b) = β := Function.update_eq_self b β
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hne01 : ¬((0 : ZMod 2) = 1) := by decide
  have hsq2 : (√(1 / 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq]
  rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (β b) with hb | hb
  · have h0 : Function.update β b 0 = β := by rw [← hb]; exact h0b
    rw [ha, hb, zero_add, add_zero, h0]
    simp only [h10, hne01, false_and, ↓reduceIte, one_smul, neg_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring_nf; simp only [hsq2]; ring
  · have h1' : Function.update β b 1 = β := by rw [← hb]; exact h0b
    rw [ha, hb, zero_add, add_zero, h1']
    simp only [h10, hne01, false_and, ↓reduceIte, one_smul, neg_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring_nf; simp only [hsq2]; ring
  · have h0 : Function.update β b 0 = β := by rw [← hb]; exact h0b
    rw [ha, hb, zero_add, h11, h0]
    simp only [h10, hne01, and_false, ↓reduceIte, one_smul, neg_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring_nf; simp only [hsq2]; ring
  · have h1' : Function.update β b 1 = β := by rw [← hb]; exact h0b
    rw [ha, hb, zero_add, h11, h1']
    simp only [h10, hne01, and_self, ↓reduceIte, one_smul, neg_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring_nf; simp only [hsq2]; ring

/-- Embed a circuit on `k` wires onto a `k`-qubit register `r` inside `n` wires (exact gate counts!). -/
def embedCircuit {k n : ℕ} (r : QRegister k n) : Circuit k → Circuit n
  | .identity => .identity
  | .gate g r' => .gate g (regComp r r')
  | .seq c₁ c₂ => .seq (embedCircuit r c₁) (embedCircuit r c₂)

theorem count_embedCircuit {k n a : ℕ} (r : QRegister k n) (c : Circuit k) (g : PrimitiveGate a) :
    (embedCircuit r c).count g = c.count g := by
  induction c with
  | identity => simp [embedCircuit, Circuit.count]
  | gate g' r' => simp [embedCircuit, Circuit.count]
  | seq c₁ c₂ ih₁ ih₂ => simp [embedCircuit, Circuit.count, ih₁, ih₂]

theorem eval_embedCircuit {k n : ℕ} (r : QRegister k n) (c : Circuit k) :
    (embedCircuit r c).eval = r.embedUnitary c.eval := by
  induction c with
  | identity =>
    exact Subtype.ext (QRegister.embedMatrix_one r).symm
  | gate g r' =>
    simp only [embedCircuit, Circuit.eval, ← embedUnitary_regComp]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [embedCircuit, Circuit.eval, ih₁, ih₂, QRegister.embedUnitary_mul]

/-! ## Section 2: Controlled Register Swap (`4 * w` `T`, `0` `TOFF`) -/

/-- Controlled swap of two disjoint `w`-qubit registers `rA` and `rB` controlled on `ctrl`,
using a single clean ancilla `anc` (`4 * w` `T`, `0` `TOFF`). -/
def cswapRegDyn {Var : Type} {w n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rA rB : QRegister w n)
    (hca : (QRegister.singleton ctrl).DisjointWires rA)
    (hcb : (QRegister.singleton ctrl).DisjointWires rB)
    (hab : rA.DisjointWires rB)
    (hcan : ctrl ≠ anc)
    (haa : rA.DisjointWires (QRegister.singleton anc))
    (hba : rB.DisjointWires (QRegister.singleton anc)) : DynamicCircuit Var n :=
  dseq <| (List.finRange w).map fun i ↦
    jonesCSWAP v ctrl (rA i) (rB i) anc (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
      hcan (haa.ne i 0) (hba.ne i 0)

theorem count_T_cswapRegDyn {Var : Type} {w n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rA rB : QRegister w n)
    hca hcb hab hcan haa hba :
    (cswapRegDyn (Var := Var) v ctrl anc rA rB hca hcb hab hcan haa hba).count PrimitiveGate.T =
      4 * w := by
  unfold cswapRegDyn
  rw [count_dseq, List.map_map]
  have hf : ((fun p : DynamicCircuit Var n ↦ p.count PrimitiveGate.T) ∘ fun i : Fin w ↦
      jonesCSWAP v ctrl (rA i) (rB i) anc (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
        hcan (haa.ne i 0) (hba.ne i 0)) = fun _ ↦ 4 :=
    funext fun i ↦ count_T_jonesCSWAP v ctrl (rA i) (rB i) anc
      (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i) hcan (haa.ne i 0) (hba.ne i 0)
  rw [hf, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, mul_comm]

theorem count_TOFF_cswapRegDyn {Var : Type} {w n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rA rB : QRegister w n)
    hca hcb hab hcan haa hba :
    (cswapRegDyn (Var := Var) v ctrl anc rA rB hca hcb hab hcan haa hba).count PrimitiveGate.TOFF =
      0 := by
  unfold cswapRegDyn
  apply count_dseq_zero_of_forall
  intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  exact count_TOFF_jonesCSWAP ..

/-- Exact invertible permutation swapping `rA` and `rB` iff `ctrl = 1`. -/
def cswapRegPerm (w : ℕ) : Equiv.Perm (BitAssignment (1 + (w + w))) where
  toFun γ :=
    if γ 0 = 1 then
      Fin.addCases (fun i ↦ γ (Fin.castAdd (w + w) i))
        (Fin.addCases (fun a ↦ γ (Fin.natAdd 1 (Fin.natAdd w a)))
                      (fun b ↦ γ (Fin.natAdd 1 (Fin.castAdd w b))))
    else γ
  invFun γ :=
    if γ 0 = 1 then
      Fin.addCases (fun i ↦ γ (Fin.castAdd (w + w) i))
        (Fin.addCases (fun a ↦ γ (Fin.natAdd 1 (Fin.natAdd w a)))
                      (fun b ↦ γ (Fin.natAdd 1 (Fin.castAdd w b))))
    else γ
  left_inv γ := by
    funext idx; by_cases hc : γ 0 = 1
    · simp only [if_pos hc]
      have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i : Fin 1 ↦ γ (Fin.castAdd (w + w) i))
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun a ↦ γ (Fin.natAdd 1 (Fin.natAdd w a)))
            (fun b ↦ γ (Fin.natAdd 1 (Fin.castAdd w b)))) (0 : Fin (1 + (w + w))) = 1 := by
        change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd (w + w) 0) = 1
        rw [Fin.addCases_left]; exact hc
      rw [if_pos h0]
      exact Fin.addCases (fun i ↦ by rw [Fin.addCases_left, Fin.addCases_left])
        (Fin.addCases
          (fun a ↦ by rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right])
          (fun b ↦ by rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left])) idx
    · simp only [if_neg hc]
  right_inv γ := by
    funext idx; by_cases hc : γ 0 = 1
    · simp only [if_pos hc]
      have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i : Fin 1 ↦ γ (Fin.castAdd (w + w) i))
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun a ↦ γ (Fin.natAdd 1 (Fin.natAdd w a)))
            (fun b ↦ γ (Fin.natAdd 1 (Fin.castAdd w b)))) (0 : Fin (1 + (w + w))) = 1 := by
        change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd (w + w) 0) = 1
        rw [Fin.addCases_left]; exact hc
      rw [if_pos h0]
      exact Fin.addCases (fun i ↦ by rw [Fin.addCases_left, Fin.addCases_left])
        (Fin.addCases
          (fun a ↦ by rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right])
          (fun b ↦ by rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left])) idx
    · simp only [if_neg hc]

/-- Exact `CleanSim` for `cswapRegDyn` (`4 * w` `T`, `0` `TOFF`, `1` clean ancilla). -/
theorem cswapRegDyn_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rA rB : QRegister w n)
    (hca : (QRegister.singleton ctrl).DisjointWires rA)
    (hcb : (QRegister.singleton ctrl).DisjointWires rB)
    (hab : rA.DisjointWires rB)
    (hcan : ctrl ≠ anc)
    (haa : rA.DisjointWires (QRegister.singleton anc))
    (hba : rB.DisjointWires (QRegister.singleton anc)) :
    CleanSim
      ((QRegister.singleton ctrl).concat (rA.concat rB hab) (disjoint_concat_right hab hca hcb))
      (QRegister.singleton anc)
      (bitPermUnitary (cswapRegPerm w))
      (cswapRegDyn (Var := Var) v ctrl anc rA rB hca hcb hab hcan haa hba) := by
  let rT := (QRegister.singleton ctrl).concat (rA.concat rB hab) (disjoint_concat_right hab hca hcb)
  have hdisj : rT.DisjointWires (QRegister.singleton anc) :=
    disjoint_concat_left _
      (by rw [QRegister.disjoint_iff]; intro i j; simpa using hcan)
      (disjoint_concat_left hab haa hba)
  let swapI (i : Fin w) : Equiv.Perm (BitAssignment (1 + (w + w))) :=
    let iA : Fin (1 + (w + w)) := Fin.natAdd 1 (Fin.castAdd w i)
    let iB : Fin (1 + (w + w)) := Fin.natAdd 1 (Fin.natAdd w i)
    let fn (γ : BitAssignment (1 + (w + w))) : BitAssignment (1 + (w + w)) :=
      if γ 0 = 1 then
        Function.update (Function.update γ iA (γ iB)) iB (γ iA)
      else γ
    have hne : iA ≠ iB := by intro h; have hv := congrArg Fin.val h; dsimp [iA, iB] at hv; omega
    have h0A : (0 : Fin (1 + (w + w))) ≠ iA := by intro h; have hv := congrArg Fin.val h; dsimp [iA] at hv; omega
    have h0B : (0 : Fin (1 + (w + w))) ≠ iB := by intro h; have hv := congrArg Fin.val h; dsimp [iB] at hv; omega
    have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
      dsimp only [fn]; by_cases hc : γ 0 = 1
      · rw [if_pos hc, Function.update_of_ne h0B, Function.update_of_ne h0A, if_pos hc]
        funext q
        by_cases hqB : q = iB
        · subst hqB; simp [Function.update_of_ne hne, hne.symm]
        · by_cases hqA : q = iA
          · subst hqA; simp [Function.update_of_ne hne, hne.symm]
          · simp [Function.update_of_ne hqB, Function.update_of_ne hqA]
      · simp [hc]
    ⟨fn, fn, hinv, hinv⟩
  have hsingle : ∀ i : Fin w,
      CleanSim rT (QRegister.singleton anc) (bitPermUnitary (swapI i))
        (jonesCSWAP v ctrl (rA i) (rB i) anc (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i)
          hcan (haa.ne i 0) (hba.ne i 0)) := fun i ↦ by
    let i0 : Wire (1 + (w + w)) := 0
    let iA : Wire (1 + (w + w)) := Fin.natAdd 1 (Fin.castAdd w i)
    let iB : Wire (1 + (w + w)) := Fin.natAdd 1 (Fin.natAdd w i)
    have h0A : i0 ≠ iA := by intro h; have hv := congrArg Fin.val h; dsimp [i0, iA] at hv; omega
    have h0B : i0 ≠ iB := by intro h; have hv := congrArg Fin.val h; dsimp [i0, iB] at hv; omega
    have hAB : iA ≠ iB := by intro h; have hv := congrArg Fin.val h; dsimp [iA, iB] at hv; omega
    have hcs := CleanSim.ofJonesCSWAP (Var := Var) v rT (QRegister.singleton anc) hdisj
      i0 iA iB 0 h0A h0B hAB
    have hr0 : rT i0 = ctrl := by
      change rT (Fin.castAdd (w + w) 0) = ctrl; rw [QRegister.concat_apply_left]; rfl
    have hrA : rT iA = rA i := by
      change rT (Fin.natAdd 1 (Fin.castAdd w i)) = rA i
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hrB : rT iB = rB i := by
      change rT (Fin.natAdd 1 (Fin.natAdd w i)) = rB i
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hU : (cswapCircuit i0 iA iB h0A h0B hAB).eval = bitPermUnitary (swapI i) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [cswapCircuit, eval_seq_mulVec, eval_seq_mulVec, ket_CNOT, ket_TOFF, ket_CNOT]
      have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (1 + (w + w))) (swapI i) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      congr 1; funext q
      rw [show writeReg γ (QRegister.whole (1 + (w + w))) _ q = _ from writeReg_apply_reg γ _ _ q]
      have hsw : swapI i (fun j ↦ γ ((QRegister.whole (1 + (w + w))).wires j)) q =
          if γ i0 = 1 then Function.update (Function.update γ iA (γ iB)) iB (γ iA) q else γ q := by
        change (if γ 0 = 1 then Function.update (Function.update γ iA (γ iB)) iB (γ iA) else γ) q = _
        by_cases h : γ i0 = 1 <;> simp [h, i0]
      rw [hsw]
      have hne01 : ¬((0 : ZMod 2) = 1) := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases bit_cases (γ i0) with hc | hc
      · rw [if_neg (by rw [hc]; exact hne01)]
        by_cases hqA : q = iA
        · subst hqA
          simp only [Function.update_apply, hc, hAB, hAB.symm, h0A, h0A.symm, h0B, h0B.symm,
            ↓reduceIte, zero_mul, add_zero]
          rcases bit_cases (γ iA) with ha | ha <;> rcases bit_cases (γ iB) with hb | hb <;>
            simp [ha, hb, h11]
        · by_cases hqB : q = iB
          · subst hqB
            simp only [Function.update_apply, hc, hAB, hAB.symm, h0A, h0A.symm, h0B, h0B.symm,
              ↓reduceIte, zero_mul, add_zero]
          · simp only [Function.update_apply, hqA, hqB, ↓reduceIte]
      · rw [if_pos hc]
        by_cases hqB : q = iB
        · subst hqB
          simp only [Function.update_apply, hc, hAB, hAB.symm, h0A, h0A.symm, h0B, h0B.symm,
            ↓reduceIte, one_mul]
          rcases bit_cases (γ iA) with ha | ha <;> rcases bit_cases (γ iB) with hb | hb <;>
            simp [ha, hb, h11]
        · by_cases hqA : q = iA
          · subst hqA
            simp only [Function.update_apply, hc, hAB, hAB.symm, h0A, h0A.symm, h0B, h0B.symm,
              ↓reduceIte, one_mul]
            rcases bit_cases (γ iA) with ha | ha <;> rcases bit_cases (γ iB) with hb | hb <;>
              simp [ha, hb, h11]
          · simp only [Function.update_apply, hqA, hqB, ↓reduceIte]
    have hcs' : CleanSim rT (QRegister.singleton anc) (bitPermUnitary (swapI i))
        (jonesCSWAP v (rT i0) (rT iA) (rT iB) ((QRegister.singleton anc) 0)
          (rT.wires.injective.ne h0A) (rT.wires.injective.ne h0B) (rT.wires.injective.ne hAB)
          (hdisj.ne i0 0) (hdisj.ne iA 0) (hdisj.ne iB 0)) := by
      intro Θ hΘ; have h := hcs Θ hΘ; rwa [hU] at h
    have hj_eq : jonesCSWAP (Var := Var) v ctrl (rA i) (rB i) anc
        (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i) hcan (haa.ne i 0) (hba.ne i 0) =
      jonesCSWAP (Var := Var) v (rT i0) (rT iA) (rT iB) ((QRegister.singleton anc) 0)
        (rT.wires.injective.ne h0A) (rT.wires.injective.ne h0B) (rT.wires.injective.ne hAB)
        (hdisj.ne i0 0) (hdisj.ne iA 0) (hdisj.ne iB 0) := by
      simp only [hr0, hrA, hrB, QRegister.singleton_apply]
    rwa [hj_eq]
  -- Fold `l : List (Fin w)` of `swapI i`!
  have hbp_ket : ∀ (p : Equiv.Perm (BitAssignment (1 + (w + w)))) (γ : BitAssignment (1 + (w + w))),
      (bitPermUnitary p).1 *ᵥ ket γ = ket (p γ) := fun p γ ↦ by
    have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (1 + (w + w))) p γ
    rw [QRegister.whole_embedUnitary] at hR; rw [hR]
    congr 1; funext q; exact writeReg_apply_reg γ (QRegister.whole _) _ q
  have hbp_one : bitPermUnitary (1 : Equiv.Perm (BitAssignment (1 + (w + w)))) = 1 := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [hbp_ket, Submonoid.coe_one, Matrix.one_mulVec]; rfl
  have hbp_mul : ∀ (p₁ p₂ : Equiv.Perm (BitAssignment (1 + (w + w)))),
      bitPermUnitary (p₁ * p₂) = bitPermUnitary p₁ * bitPermUnitary p₂ := fun p₁ p₂ ↦ by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hbp_ket, hbp_ket, hbp_ket]; rfl
  have hfold : ∀ (l : List (Fin w)),
      CleanSim rT (QRegister.singleton anc)
        (bitPermUnitary (l.foldr (fun i acc ↦ acc * swapI i) 1))
        (dseq (l.map fun i ↦ jonesCSWAP v ctrl (rA i) (rB i) anc
          (hca.ne 0 i) (hcb.ne 0 i) (hab.ne i i) hcan (haa.ne i 0) (hba.ne i 0))) := by
    intro l; induction l with
    | nil =>
      simp only [List.foldr_nil, List.map_nil, dseq, hbp_one]
      exact CleanSim.ofCircuit_eq (Var := Var) rT (QRegister.singleton anc) hdisj
        Circuit.identity 1 (by simp)
    | cons i is ih =>
      simp only [List.foldr_cons, List.map_cons, dseq]
      have hseq := CleanSim.seq hdisj (hsingle i) ih
      intro Θ hΘ; have h := hseq Θ hΘ; rwa [← hbp_mul] at h
  have hfin := hfold (List.finRange w)
  have hperm_eq : (List.finRange w).foldr (fun i acc ↦ acc * swapI i) 1 = cswapRegPerm w := by
    have haux : ∀ (l : List (Fin w)), l.Nodup →
        ∀ γ : BitAssignment (1 + (w + w)),
          (l.foldr (fun i acc ↦ acc * swapI i) 1) γ =
          if γ 0 = 1 then
            Fin.addCases (fun i ↦ γ (Fin.castAdd (w + w) i))
              (Fin.addCases
                (fun a ↦ if a ∈ l then γ (Fin.natAdd 1 (Fin.natAdd w a)) else γ (Fin.natAdd 1 (Fin.castAdd w a)))
                (fun b ↦ if b ∈ l then γ (Fin.natAdd 1 (Fin.castAdd w b)) else γ (Fin.natAdd 1 (Fin.natAdd w b))))
          else γ := by
      intro l; induction l with
      | nil =>
        intro _ γ; simp only [List.foldr_nil, Equiv.Perm.one_apply, List.not_mem_nil, ↓reduceIte]
        by_cases hc : γ 0 = 1
        · rw [if_pos hc]; funext idx
          exact Fin.addCases (fun _ ↦ by rw [Fin.addCases_left])
            (Fin.addCases (fun _ ↦ by rw [Fin.addCases_right, Fin.addCases_left])
              (fun _ ↦ by rw [Fin.addCases_right, Fin.addCases_right])) idx
        · rw [if_neg hc]
      | cons i is ih =>
        intro hnd γ
        rw [List.nodup_cons] at hnd
        simp only [List.foldr_cons, Equiv.Perm.mul_apply]
        rw [ih hnd.2]
        have h0 : swapI i γ 0 = γ 0 := by
          dsimp only [swapI, Equiv.coe_fn_mk]; by_cases hc : γ 0 = 1
          · rw [if_pos hc,
              Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
              Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          · rw [if_neg hc]
        rw [h0]; by_cases hc : γ 0 = 1
        · simp only [if_pos hc]; funext idx
          refine Fin.addCases (fun k ↦ ?_) (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) idx
          · simp only [Fin.addCases_left, swapI, Equiv.coe_fn_mk, if_pos hc]
            rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
              Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          · simp only [Fin.addCases_right, Fin.addCases_left, List.mem_cons, swapI, Equiv.coe_fn_mk, if_pos hc]
            by_cases ha : a = i
            · subst ha; rw [if_neg hnd.1, if_pos (Or.inl rfl),
                Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                Function.update_self]
            · by_cases ham : a ∈ is
              · rw [if_pos ham, if_pos (Or.inr ham),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
              · rw [if_neg ham, if_neg (by rintro (rfl | h) <;> contradiction),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          · simp only [Fin.addCases_right, Fin.addCases_right, List.mem_cons, swapI, Equiv.coe_fn_mk, if_pos hc]
            by_cases hb : b = i
            · subst hb; rw [if_neg hnd.1, if_pos (Or.inl rfl), Function.update_self]
            · by_cases hbm : b ∈ is
              · rw [if_pos hbm, if_pos (Or.inr hbm),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
              · rw [if_neg hbm, if_neg (by rintro (rfl | h) <;> contradiction),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                  Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        · simp only [if_neg hc, swapI, Equiv.coe_fn_mk, if_neg hc]
    apply Equiv.ext; intro γ
    have h := haux (List.finRange w) (List.nodup_finRange w) γ
    simpa [cswapRegPerm, List.mem_finRange] using h
  rw [hperm_eq] at hfin
  exact hfin

/-! ## Section 3: Controlled Spin-Block Swap (`4 * N` `T`, `0` `TOFF`) -/

def spinSwapCondFun (N : ℕ) (γ : BitAssignment (1 + 2 * N)) : BitAssignment (1 + 2 * N) :=
  if γ 0 = 1 then
    fun q ↦
      if h0 : q.val = 0 then γ q
      else if h1 : q.val - 1 < N then γ ⟨1 + N + (q.val - 1), by omega⟩
      else γ ⟨1 + (q.val - 1 - N), by have := q.isLt; omega⟩
  else γ

theorem spinSwapCondFun_inv (N : ℕ) (γ : BitAssignment (1 + 2 * N)) :
    spinSwapCondFun N (spinSwapCondFun N γ) = γ := by
  funext q; unfold spinSwapCondFun
  by_cases hc : γ 0 = 1
  · rw [if_pos hc]
    have h0' : (fun q : Fin (1 + 2 * N) ↦
        if h0 : q.val = 0 then γ q
        else if h1 : q.val - 1 < N then γ ⟨1 + N + (q.val - 1), by omega⟩
        else γ ⟨1 + (q.val - 1 - N), by have := q.isLt; omega⟩) 0 = 1 := by
      simpa using hc
    rw [if_pos h0']
    dsimp only
    by_cases hq0 : q.val = 0
    · simp [hq0]
    · by_cases hq1 : q.val - 1 < N
      · rw [dif_neg hq0, dif_pos hq1,
          dif_neg (show 1 + N + (q.val - 1) ≠ 0 by omega),
          dif_neg (show ¬(1 + N + (q.val - 1) - 1 < N) by omega)]
        exact congrArg γ (Fin.ext (by dsimp; omega))
      · rw [dif_neg hq0, dif_neg hq1,
          dif_neg (show 1 + (q.val - 1 - N) ≠ 0 by omega),
          dif_pos (show 1 + (q.val - 1 - N) - 1 < N by have := q.isLt; omega)]
        exact congrArg γ (Fin.ext (by dsimp; omega))
  · rw [if_neg hc, if_neg hc]

/-- Exact unitary applying `spinSwapCirc N N le_rfl` on `rSys` iff `ctrl = 1`. -/
noncomputable def spinSwapCondUnitary (N : ℕ) : Unitary (2 ^ (1 + 2 * N)) :=
  bitPermUnitary ⟨spinSwapCondFun N, spinSwapCondFun N, spinSwapCondFun_inv N, spinSwapCondFun_inv N⟩

/-- Controlled spin-block swap on deinterleaved `rSys` (`4 * N` `T`, `0` `TOFF`, `1` clean ancilla). -/
def spinSwapCondDyn {Var : Type} {N n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rSys : QRegister (2 * N) n)
    (hcs : (QRegister.singleton ctrl).DisjointWires rSys)
    (hcan : ctrl ≠ anc)
    (hsa : rSys.DisjointWires (QRegister.singleton anc)) : DynamicCircuit Var n :=
  let rUp : QRegister N n := regComp rSys (QRegister.block 0 N (by omega))
  let rDn : QRegister N n := regComp rSys (QRegister.block N N (by omega))
  have hcu : (QRegister.singleton ctrl).DisjointWires rUp := by
    rw [QRegister.disjoint_iff]; intro i j; exact hcs.ne i ⟨0 + j.val, by omega⟩
  have hcd : (QRegister.singleton ctrl).DisjointWires rDn := by
    rw [QRegister.disjoint_iff]; intro i j; exact hcs.ne i ⟨N + j.val, by omega⟩
  have hud : rUp.DisjointWires rDn := by
    rw [QRegister.disjoint_iff]; intro i j
    exact rSys.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hua : rUp.DisjointWires (QRegister.singleton anc) := by
    rw [QRegister.disjoint_iff]; intro i j; exact hsa.ne ⟨0 + i.val, by omega⟩ j
  have hda : rDn.DisjointWires (QRegister.singleton anc) := by
    rw [QRegister.disjoint_iff]; intro i j; exact hsa.ne ⟨N + i.val, by omega⟩ j
  cswapRegDyn v ctrl anc rUp rDn hcu hcd hud hcan hua hda

theorem count_T_spinSwapCondDyn {Var : Type} {N n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rSys : QRegister (2 * N) n) hcs hcan hsa :
    (spinSwapCondDyn (Var := Var) v ctrl anc rSys hcs hcan hsa).count PrimitiveGate.T =
      4 * N := by
  unfold spinSwapCondDyn; exact count_T_cswapRegDyn ..

theorem count_TOFF_spinSwapCondDyn {Var : Type} {N n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rSys : QRegister (2 * N) n) hcs hcan hsa :
    (spinSwapCondDyn (Var := Var) v ctrl anc rSys hcs hcan hsa).count PrimitiveGate.TOFF = 0 := by
  unfold spinSwapCondDyn; exact count_TOFF_cswapRegDyn ..

theorem spinSwapCondDyn_cleanSim {Var : Type} [DecidableEq Var] {N n : ℕ} (v : Var)
    (ctrl anc : Wire n) (rSys : QRegister (2 * N) n)
    (hcs : (QRegister.singleton ctrl).DisjointWires rSys)
    (hcan : ctrl ≠ anc)
    (hsa : rSys.DisjointWires (QRegister.singleton anc)) :
    CleanSim ((QRegister.singleton ctrl).concat rSys hcs) (QRegister.singleton anc)
      (spinSwapCondUnitary N)
      (spinSwapCondDyn (Var := Var) v ctrl anc rSys hcs hcan hsa) := by
  let rUp : QRegister N n := regComp rSys (QRegister.block 0 N (by omega))
  let rDn : QRegister N n := regComp rSys (QRegister.block N N (by omega))
  have hcu : (QRegister.singleton ctrl).DisjointWires rUp := by
    rw [QRegister.disjoint_iff]; intro i j; exact hcs.ne i ⟨0 + j.val, by omega⟩
  have hcd : (QRegister.singleton ctrl).DisjointWires rDn := by
    rw [QRegister.disjoint_iff]; intro i j; exact hcs.ne i ⟨N + j.val, by omega⟩
  have hud : rUp.DisjointWires rDn := by
    rw [QRegister.disjoint_iff]; intro i j
    exact rSys.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hua : rUp.DisjointWires (QRegister.singleton anc) := by
    rw [QRegister.disjoint_iff]; intro i j; exact hsa.ne ⟨0 + i.val, by omega⟩ j
  have hda : rDn.DisjointWires (QRegister.singleton anc) := by
    rw [QRegister.disjoint_iff]; intro i j; exact hsa.ne ⟨N + i.val, by omega⟩ j
  have hraw := cswapRegDyn_cleanSim (Var := Var) v ctrl anc rUp rDn hcu hcd hud hcan hua hda
  let rEmb : QRegister (1 + (N + N)) (1 + 2 * N) :=
    { wires := ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ }
  have hcomp : ∀ i,
      ((QRegister.singleton ctrl).concat (rUp.concat rDn hud) (disjoint_concat_right hud hcu hcd)) i =
      ((QRegister.singleton ctrl).concat rSys hcs) (rEmb i) := fun i ↦ by
    refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) i
    · cases Subsingleton.elim i0 0
      rw [QRegister.concat_apply_left]
      have : rEmb (Fin.castAdd (N + N) 0) = Fin.castAdd (2 * N) 0 := Fin.ext rfl
      rw [this, QRegister.concat_apply_left]
    · rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
      have : rEmb (Fin.natAdd 1 (Fin.castAdd N a)) = Fin.natAdd 1 ⟨a.val, by omega⟩ :=
        Fin.ext (by change 1 + (a.val) = 1 + a.val; rfl)
      rw [this, QRegister.concat_apply_right]
      exact congrArg rSys.wires (Fin.ext (by change 0 + a.val = a.val; omega))
    · rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
      have : rEmb (Fin.natAdd 1 (Fin.natAdd N b)) = Fin.natAdd 1 ⟨N + b.val, by omega⟩ :=
        Fin.ext (by change 1 + (N + b.val) = 1 + (N + b.val); rfl)
      rw [this, QRegister.concat_apply_right]
      exact congrArg rSys.wires (Fin.ext (by change N + b.val = N + b.val; rfl))
  have hlift := CleanSim.ofSubTarget rEmb hcomp hraw
  have hU : rEmb.embedUnitary (bitPermUnitary (cswapRegPerm N)) = spinSwapCondUnitary N := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [embedUnitary_bitPermUnitary_mulVec_ket rEmb]
    let eS : Equiv.Perm (BitAssignment (1 + 2 * N)) :=
      ⟨spinSwapCondFun N, spinSwapCondFun N, spinSwapCondFun_inv N, spinSwapCondFun_inv N⟩
    have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (1 + 2 * N)) eS γ
    rw [QRegister.whole_embedUnitary] at hR
    change _ = (bitPermUnitary eS).1 *ᵥ ket γ; rw [hR]
    congr 1; funext q
    rw [show writeReg γ (QRegister.whole (1 + 2 * N)) _ q = _ from writeReg_apply_reg γ _ _ q]
    have hmem : ∃ x : Fin (1 + (N + N)), rEmb x = q :=
      ⟨⟨q.val, by have := q.isLt; omega⟩, Fin.ext rfl⟩
    rcases hmem with ⟨x, hx⟩; rw [← hx, writeReg_apply_reg]
    have h0_eq : (fun i ↦ γ (rEmb i)) 0 = γ 0 := congrArg γ (Fin.ext rfl)
    have h0_r : (fun i ↦ γ ((QRegister.whole (1 + 2 * N)).wires i)) 0 = γ 0 := rfl
    dsimp only [cswapRegPerm, eS, Equiv.coe_fn_mk, spinSwapCondFun]
    by_cases hc : γ 0 = 1
    · rw [if_pos (show γ (rEmb.wires 0) = 1 from hc),
        if_pos (show γ ((QRegister.whole (1 + 2 * N)).wires 0) = 1 from hc)]
      by_cases hq0 : x.val = 0
      · have hxe : x = Fin.castAdd (N + N) ⟨0, by omega⟩ := Fin.ext hq0
        rw [hxe, Fin.addCases_left]
        have hr0 : (rEmb.wires (Fin.castAdd (N + N) ⟨0, by omega⟩)).val = 0 := rfl
        rw [dif_pos hr0]; exact congrArg γ (Fin.ext rfl)
      · by_cases hq1 : x.val - 1 < N
        · have hxe : x = Fin.natAdd 1 (Fin.castAdd N ⟨x.val - 1, hq1⟩) :=
            Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
          rw [hxe, Fin.addCases_right, Fin.addCases_left]
          have hrv : (rEmb.wires (Fin.natAdd 1 (Fin.castAdd N ⟨x.val - 1, hq1⟩))).val = 1 + (x.val - 1) := rfl
          rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg γ (Fin.ext (by
            change (Fin.natAdd 1 (Fin.natAdd N ⟨x.val - 1, hq1⟩)).val =
              1 + N + ((rEmb.wires (Fin.natAdd 1 (Fin.castAdd N ⟨x.val - 1, hq1⟩))).val - 1)
            rw [hrv, Fin.val_natAdd, Fin.val_natAdd]; dsimp; omega))
        · have hxe : x = Fin.natAdd 1 (Fin.natAdd N ⟨x.val - 1 - N, by have := x.isLt; omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [hxe, Fin.addCases_right, Fin.addCases_right]
          have hrv : (rEmb.wires (Fin.natAdd 1 (Fin.natAdd N ⟨x.val - 1 - N, by have := x.isLt; omega⟩))).val =
              1 + (N + (x.val - 1 - N)) := rfl
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact congrArg γ (Fin.ext (by
            change (Fin.natAdd 1 (Fin.castAdd N ⟨x.val - 1 - N, by have := x.isLt; omega⟩)).val =
              1 + ((rEmb.wires (Fin.natAdd 1 (Fin.natAdd N ⟨x.val - 1 - N, by have := x.isLt; omega⟩))).val - 1 - N)
            rw [hrv, Fin.val_natAdd, Fin.val_castAdd]; dsimp; omega))
    · rw [if_neg (show ¬γ (rEmb.wires 0) = 1 from hc),
        if_neg (show ¬γ ((QRegister.whole (1 + 2 * N)).wires 0) = 1 from hc)]; rfl
  intro Θ hΘ; have h := hlift Θ hΘ; rwa [hU] at h

/-! ## Section 4: Angle Packing & Chunked Catalytic Givens Sweeps (`8 * w - 4` `T` / rot) -/

/-- Unsigned `w`-bit residue encoding of an integer Givens angle parameter `z : ℤ`. -/
def encAng (w : ℕ) (z : ℤ) : ℕ := (z % (2 ^ w : ℤ)).toNat

theorem encAng_lt (w : ℕ) (z : ℤ) : encAng w z < 2 ^ w := by
  have hpos : (0 : ℤ) < (2 ^ w : ℤ) := by positivity
  have h1 := Int.emod_nonneg z (ne_of_gt hpos)
  have h2 := Int.emod_lt_of_pos z hpos
  unfold encAng
  have hlt := (Int.toNat_lt h1).mpr h2
  exact_mod_cast hlt

theorem givens2Unitary_encAng (w : ℕ) (z : ℤ) :
    givens2Unitary (2 * π * (encAng w z : ℝ) / (2 ^ w : ℝ)) =
      givens2Unitary (2 * π * (z : ℝ) / (2 ^ w : ℝ)) := by
  have hpos : (0 : ℤ) < (2 ^ w : ℤ) := by positivity
  have hdm : z = (z / (2 ^ w : ℤ)) * (2 ^ w : ℤ) + (z % (2 ^ w : ℤ)) :=
    (Int.ediv_mul_add_emod z (2 ^ w : ℤ)).symm
  have hnn : 0 ≤ z % (2 ^ w : ℤ) := Int.emod_nonneg z (ne_of_gt hpos)
  have hdiff : 2 * π * (z : ℝ) / (2 ^ w : ℝ) =
      2 * π * (encAng w z : ℝ) / (2 ^ w : ℝ) + ((z / (2 ^ w : ℤ) : ℤ) : ℝ) * (2 * π) := by
    have hpow : (2 ^ w : ℝ) ≠ 0 := by positivity
    have hcast : (z : ℝ) = ((z / (2 ^ w : ℤ) : ℤ) : ℝ) * (2 ^ w : ℝ) + (encAng w z : ℝ) := by
      have he : (encAng w z : ℤ) = z % (2 ^ w : ℤ) := Int.toNat_of_nonneg hnn
      have := congrArg (fun x : ℤ ↦ (x : ℝ)) hdm
      push_cast at this
      linarith [show (encAng w z : ℝ) = ((z % (2 ^ w : ℤ) : ℤ) : ℝ) by exact_mod_cast he]
    rw [hcast]; field_simp [hpow]; ring
  apply Subtype.ext; ext i j
  rw [hdiff]
  fin_cases i <;> fin_cases j <;>
    simp [givens2Unitary, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Pack `len` consecutive `w`-bit Givens angles `[start, start + len)` of leaf `k` into one word. -/
def packAngChunk (w start len : ℕ) (k : ℕ → ℤ) : ℕ :=
  (List.finRange len).foldr (fun i acc ↦ encAng w (k (start + i.val)) + acc * 2 ^ w) 0

theorem testBit_packAngChunk (w start len : ℕ) (k : ℕ → ℤ)
    (i : Fin len) (b : Fin w) :
    (packAngChunk w start len k).testBit (i.val * w + b.val) =
      (encAng w (k (start + i.val))).testBit b.val := by
  have hfold : ∀ (m : ℕ) (s : ℕ) (q : ℕ) (r : ℕ), q < m → r < w →
      ((List.finRange m).foldr (fun j acc ↦ encAng w (k (s + j.val)) + acc * 2 ^ w) 0).testBit (q * w + r) =
      (encAng w (k (s + q))).testBit r := by
    intro m; induction m with
    | zero => intro _ _ _ hq; omega
    | succ m ih =>
      intro s q r hq hr
      rw [List.finRange_succ, List.foldr_cons]
      have hshift : ((List.finRange m).map Fin.succ).foldr
          (fun j acc ↦ encAng w (k (s + j.val)) + acc * 2 ^ w) 0 =
          (List.finRange m).foldr (fun j acc ↦ encAng w (k ((s + 1) + j.val)) + acc * 2 ^ w) 0 := by
        rw [List.foldr_map]
        congr 1; funext j acc
        simp [show s + (j.val + 1) = (s + 1) + j.val by omega]
      rw [hshift]
      set rest := (List.finRange m).foldr (fun j acc ↦ encAng w (k ((s + 1) + j.val)) + acc * 2 ^ w) 0
      have hlt : encAng w (k (s + 0)) < 2 ^ w := encAng_lt w _
      rw [show (0 : Fin (m + 1)).val = 0 from rfl]
      cases q with
      | zero =>
        simp only [Nat.zero_mul, zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ w = 2 ^ r * 2 ^ (w - r) by rw [← pow_add]; congr 1; omega,
          show rest * (2 ^ r * 2 ^ (w - r)) = 2 ^ r * (rest * 2 ^ (w - r)) by ring,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos r)]
        have h2 : 2 ∣ 2 ^ (w - r) := dvd_pow_self 2 (by omega)
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h2 rest), add_zero,
          Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq, add_zero]
      | succ q' =>
        have hpow : (q' + 1) * w + r = w + (q' * w + r) := by ring
        rw [hpow, Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, zero_add,
          ← Nat.testBit_eq_decide_div_mod_eq, ih (s + 1) q' r (by omega) hr,
          show s + 1 + q' = s + (q' + 1) by omega]
  exact hfold len start i.val b.val i.isLt b.isLt

/-- Exact list-indexed chunk of forward (`fwd = true`) or inverse (`fwd = false`) catalytic
Givens gates on adjacent deinterleaved wires `(rSys (start + i), rSys (start + i + 1))`. -/
def givensGateListDyn {Var : Type} {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (rSys : QRegister (2 * N) n) (rAngBuf : QRegister (len * w) n)
    (rMask : QRegister w n) (rCat : QRegister bCat n) (rAnc : QRegister (w - 1) n)
    (h_sb : rSys.DisjointWires rAngBuf) (h_sm : rSys.DisjointWires rMask)
    (h_sc : rSys.DisjointWires rCat) (h_sa : rSys.DisjointWires rAnc)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bc : rAngBuf.DisjointWires rCat)
    (h_ba : rAngBuf.DisjointWires rAnc) (h_mc : rMask.DisjointWires rCat)
    (h_ma : rMask.DisjointWires rAnc) (h_ca : rCat.DisjointWires rAnc)
    (fwd : Bool) (is : List (Fin len)) : DynamicCircuit Var n :=
  let rCatTop : QRegister w n := regComp rCat (QRegister.block (bCat - w) w (by omega))
  dseq <| is.map fun i ↦
    let q0 := rSys ⟨start + i.val, by omega⟩
    let q1 := rSys ⟨start + i.val + 1, by omega⟩
    let rAng : QRegister w n := regComp rAngBuf (QRegister.block (i.val * w) w (by
      have := i.isLt; calc i.val * w + w = (i.val + 1) * w := by ring
        _ ≤ len * w := Nat.mul_le_mul_right w this))
    have hq01 : q0 ≠ q1 := rSys.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
    have h0a : (QRegister.singleton q0).DisjointWires rAng := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _
    have h0m : (QRegister.singleton q0).DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _
    have h0c : (QRegister.singleton q0).DisjointWires rCatTop := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _
    have h0an : (QRegister.singleton q0).DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _
    have h1a : (QRegister.singleton q1).DisjointWires rAng := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _
    have h1m : (QRegister.singleton q1).DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _
    have h1c : (QRegister.singleton q1).DisjointWires rCatTop := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _
    have h1an : (QRegister.singleton q1).DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _
    have ham : rAng.DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_bm.ne _ _
    have hac : rAng.DisjointWires rCatTop := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_bc.ne _ _
    have haan : rAng.DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_ba.ne _ _
    have hmc' : rMask.DisjointWires rCatTop := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_mc.ne _ _
    have hcan' : rCatTop.DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_ca.ne _ _
    if fwd then
      givensGateDyn v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc' h_ma hcan'
    else
      givensGateInvDyn v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc' h_ma hcan'

theorem count_T_givensGateListDyn {Var : Type} {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (rSys : QRegister (2 * N) n) (rAngBuf : QRegister (len * w) n)
    (rMask : QRegister w n) (rCat : QRegister bCat n) (rAnc : QRegister (w - 1) n)
    (h_sb : rSys.DisjointWires rAngBuf) (h_sm : rSys.DisjointWires rMask)
    (h_sc : rSys.DisjointWires rCat) (h_sa : rSys.DisjointWires rAnc)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bc : rAngBuf.DisjointWires rCat)
    (h_ba : rAngBuf.DisjointWires rAnc) (h_mc : rMask.DisjointWires rCat)
    (h_ma : rMask.DisjointWires rAnc) (h_ca : rCat.DisjointWires rAnc)
    (fwd : Bool) (is : List (Fin len)) :
    (givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAnc
      h_sb h_sm h_sc h_sa h_bm h_bc h_ba h_mc h_ma h_ca fwd is).count PrimitiveGate.T =
      is.length * (8 * w - 4) := by
  unfold givensGateListDyn
  rw [count_dseq, List.map_map]
  rw [List.map_congr_left (g := fun _ ↦ 8 * w - 4) (fun i _ ↦ by
    dsimp only [Function.comp_apply]
    cases fwd
    · exact count_T_givensGateInvDyn ..
    · exact count_T_givensGateDyn ..),
    List.map_const', List.sum_replicate, smul_eq_mul]

theorem count_TOFF_givensGateListDyn {Var : Type} {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (rSys : QRegister (2 * N) n) (rAngBuf : QRegister (len * w) n)
    (rMask : QRegister w n) (rCat : QRegister bCat n) (rAnc : QRegister (w - 1) n)
    (h_sb : rSys.DisjointWires rAngBuf) (h_sm : rSys.DisjointWires rMask)
    (h_sc : rSys.DisjointWires rCat) (h_sa : rSys.DisjointWires rAnc)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bc : rAngBuf.DisjointWires rCat)
    (h_ba : rAngBuf.DisjointWires rAnc) (h_mc : rMask.DisjointWires rCat)
    (h_ma : rMask.DisjointWires rAnc) (h_ca : rCat.DisjointWires rAnc)
    (fwd : Bool) (is : List (Fin len)) :
    (givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAnc
      h_sb h_sm h_sc h_sa h_bm h_bc h_ba h_mc h_ma h_ca fwd is).count PrimitiveGate.TOFF = 0 := by
  unfold givensGateListDyn
  apply count_dseq_zero_of_forall
  intro c hc; rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  cases fwd <;> simp [count_TOFF_givensGateDyn, count_TOFF_givensGateInvDyn]

def givensGateEmbFn (N w start len : ℕ) (hbound : start + len ≤ N - 1) (i : Fin len)
    (idx : Fin ((1 + 1) + w)) : Fin (2 * N + len * w) :=
  if h0 : idx.val = 0 then Fin.castAdd (len * w) ⟨start + i.val, by omega⟩
  else if h1 : idx.val = 1 then Fin.castAdd (len * w) ⟨start + i.val + 1, by omega⟩
  else Fin.natAdd (2 * N) ⟨i.val * w + (idx.val - 2), by
    have hi := i.isLt; have hx := idx.isLt
    have : i.val * w + (idx.val - 2) < i.val * w + w := by omega
    calc i.val * w + (idx.val - 2) < i.val * w + w := this
      _ = (i.val + 1) * w := by ring
      _ ≤ len * w := Nat.mul_le_mul_right w hi⟩

/-- Register embedding `({q0, q1} ⊕ rAng) ↪ (rSys ⊕ rAngBuf)` for Givens rotation `i` in a chunk. -/
def givensGateEmb (N w start len : ℕ) (hbound : start + len ≤ N - 1) (i : Fin len) :
    QRegister ((1 + 1) + w) (2 * N + len * w) where
  wires := ⟨givensGateEmbFn N w start len hbound i,
    fun x y hxy ↦ by
      unfold givensGateEmbFn at hxy
      have hx := x.isLt; have hy := y.isLt
      by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
      · exact Fin.ext (hx0.trans hy0.symm)
      · simp only [dif_pos hx0, dif_neg hy0] at hxy; split_ifs at hxy <;>
          (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; try omega)
      · simp only [dif_neg hx0, dif_pos hy0] at hxy; split_ifs at hxy <;>
          (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; try omega)
      · by_cases hx1 : x.val = 1 <;> by_cases hy1 : y.val = 1
        · exact Fin.ext (hx1.trans hy1.symm)
        · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩

private theorem givensGateEmb_apply (N w start len : ℕ) (hbound : start + len ≤ N - 1) (i : Fin len)
    (idx : Fin ((1 + 1) + w)) :
    (givensGateEmb N w start len hbound i).wires idx = givensGateEmbFn N w start len hbound i idx := rfl

/-- Exact unitary of one Givens gate `i` (forward or inverse) on `rSys ⊕ rAngBuf`. -/
noncomputable def givensGateOneUnitary {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (i : Fin len) : Unitary (2 ^ (2 * N + len * w)) :=
  (givensGateEmb N w start len hbound i).embedUnitary
    (if fwd then givensCtrlUnitary w else (givensCtrlUnitary w)⁻¹)

/-- Exact unitary of a list of catalytic Givens gates on `rSys ⊕ rAngBuf`. -/
noncomputable def givensGateListUnitary {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (fwd : Bool) (is : List (Fin len)) : Unitary (2 ^ (2 * N + len * w)) :=
  is.foldr (fun i acc ↦ acc * givensGateOneUnitary w start len hbound fwd i) 1

/-- Exact `RealizesCatalyticSubroutine` for any chunk of forward or inverse catalytic Givens gates
(`8 * w - 4` `T` per rotation, `0` `TOFF`, `0` error, catalyst restored!). -/
theorem givensGateListDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (rSys : QRegister (2 * N) n) (rAngBuf : QRegister (len * w) n)
    (rMask : QRegister w n) (rCat : QRegister bCat n) (rAnc : QRegister (w - 1) n)
    (h_sb : rSys.DisjointWires rAngBuf) (h_sm : rSys.DisjointWires rMask)
    (h_sc : rSys.DisjointWires rCat) (h_sa : rSys.DisjointWires rAnc)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bc : rAngBuf.DisjointWires rCat)
    (h_ba : rAngBuf.DisjointWires rAnc) (h_mc : rMask.DisjointWires rCat)
    (h_ma : rMask.DisjointWires rAnc) (h_ca : rCat.DisjointWires rAnc)
    (fwd : Bool) (is : List (Fin len)) :
    let rTarget := rSys.concat rAngBuf h_sb
    let rScr := rMask.concat rAnc h_ma
    let hsc : rScr.DisjointWires rCat := disjoint_concat_left h_ma h_mc h_ca.symm
    let hdisj : rTarget.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_left h_sb
        (disjoint_concat_right hsc (disjoint_concat_right h_ma h_sm h_sa) h_sc)
        (disjoint_concat_right hsc (disjoint_concat_right h_ma h_bm h_ba) h_bc)
    RealizesCatalyticSubroutine rTarget rScr rCat hsc hdisj
      (givensGateListUnitary w start len hbound fwd is)
      (givensGateListDyn (Var := Var) v w hw start len hbound rSys rAngBuf rMask rCat rAnc
        h_sb h_sm h_sc h_sa h_bm h_bc h_ba h_mc h_ma h_ca fwd is).compile := by
  intro rTarget rScr hsc hdisj
  have hsingle : ∀ i : Fin len,
      let q0 := rSys ⟨start + i.val, by omega⟩
      let q1 := rSys ⟨start + i.val + 1, by omega⟩
      let rAng : QRegister w n := regComp rAngBuf (QRegister.block (i.val * w) w (by
        have := i.isLt; calc i.val * w + w = (i.val + 1) * w := by ring
          _ ≤ len * w := Nat.mul_le_mul_right w this))
      let rCatTop : QRegister w n := regComp rCat (QRegister.block (bCat - w) w (by omega))
      RealizesCatalyticSubroutine rTarget rScr rCat hsc hdisj
        (givensGateOneUnitary w start len hbound fwd i)
        (if fwd then
          givensGateDyn v w q0 q1 rAng rMask rCatTop rAnc
            (rSys.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega))
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_bm.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_bc.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_ba.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_mc.ne _ _)
            h_ma
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_ca.ne _ _)
        else
          givensGateInvDyn v w q0 q1 rAng rMask rCatTop rAnc
            (rSys.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega))
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_bm.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_bc.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_ba.ne _ _)
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_mc.ne _ _)
            h_ma
            (by rw [QRegister.disjoint_iff]; intro x y; exact h_ca.ne _ _)).compile := by
    intro i q0 q1 rAng rCatTop
    have hq01 : q0 ≠ q1 := rSys.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
    have h0a : (QRegister.singleton q0).DisjointWires rAng := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _
    have h0m : (QRegister.singleton q0).DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _
    have h0c : (QRegister.singleton q0).DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _
    have h0an : (QRegister.singleton q0).DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _
    have h1a : (QRegister.singleton q1).DisjointWires rAng := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sb.ne _ _
    have h1m : (QRegister.singleton q1).DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sm.ne _ _
    have h1c : (QRegister.singleton q1).DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sc.ne _ _
    have h1an : (QRegister.singleton q1).DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_sa.ne _ _
    have ham : rAng.DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_bm.ne _ _
    have hac : rAng.DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_bc.ne _ _
    have haan : rAng.DisjointWires rAnc := by
      rw [QRegister.disjoint_iff]; intro x y; exact h_ba.ne _ _
    have hcomp : ∀ idx,
        (((QRegister.singleton q0).concat (QRegister.singleton q1)
            (by rw [QRegister.disjoint_iff]; intro a b; simpa using hq01)).concat rAng
          (disjoint_concat_left _ h0a h1a)) idx =
        rTarget (givensGateEmb N w start len hbound i idx) := fun idx ↦ by
      by_cases hx0 : idx.val = 0
      · have hi : idx = Fin.castAdd w (Fin.castAdd 1 (0 : Fin 1)) := Fin.ext (by simp [hx0])
        rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_left]
        have he0 : (givensGateEmb N w start len hbound i).wires (Fin.castAdd w (Fin.castAdd 1 (0 : Fin 1))) =
            Fin.castAdd (len * w) ⟨start + i.val, by omega⟩ := by
          rw [givensGateEmb_apply, givensGateEmbFn, dite_eq_left (by simp [Fin.val_castAdd])]
        rw [he0, QRegister.concat_apply_left]; rfl
      · by_cases hx1 : idx.val = 1
        · have hi : idx = Fin.castAdd w (Fin.natAdd 1 (0 : Fin 1)) := Fin.ext (by simp [Fin.val_castAdd, hx1])
          rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_right]
          have he1 : (givensGateEmb N w start len hbound i).wires (Fin.castAdd w (Fin.natAdd 1 (0 : Fin 1))) =
              Fin.castAdd (len * w) ⟨start + i.val + 1, by omega⟩ := by
            rw [givensGateEmb_apply, givensGateEmbFn,
              dite_eq_right (by simp [Fin.val_castAdd, Fin.val_natAdd]),
              dite_eq_left (by simp [Fin.val_castAdd, Fin.val_natAdd])]
          rw [he1, QRegister.concat_apply_left]; rfl
        · have hi : idx = Fin.natAdd (1 + 1) ⟨idx.val - 2, by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [hi, QRegister.concat_apply_right]
          have he2 : (givensGateEmb N w start len hbound i).wires (Fin.natAdd (1 + 1) ⟨idx.val - 2, by have := idx.isLt; omega⟩) =
              Fin.natAdd (2 * N) ⟨i.val * w + (idx.val - 2), by
                have hi' := i.isLt; have hx' := idx.isLt
                calc i.val * w + (idx.val - 2) < i.val * w + w := by omega
                  _ = (i.val + 1) * w := by ring
                  _ ≤ len * w := Nat.mul_le_mul_right w hi'⟩ := by
            rw [givensGateEmb_apply, givensGateEmbFn,
              dite_eq_right (by simp [Fin.val_natAdd]), dite_eq_right (by simp [Fin.val_natAdd]; omega)]
            exact congrArg (Fin.natAdd (2 * N)) (Fin.ext (by simp [Fin.val_natAdd]))
          rw [he2, QRegister.concat_apply_right]
          exact congrArg rAngBuf.wires (Fin.ext (by change i.val * w + (idx.val - 2) = i.val * w + (idx.val - 2); rfl))
    cases fwd
    · exact RealizesCatalyticSubroutine.ofSubTarget (givensGateEmb N w start len hbound i) hcomp
        (givensGateInvDyn_cat (Var := Var) v w hw q0 q1 rAng rMask rCat rAnc
          hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan h_mc h_ma h_ca)
    · exact RealizesCatalyticSubroutine.ofSubTarget (givensGateEmb N w start len hbound i) hcomp
        (givensGateDyn_cat (Var := Var) v w hw q0 q1 rAng rMask rCat rAnc
          hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan h_mc h_ma h_ca)
  induction is with
  | nil =>
    simp only [givensGateListUnitary, givensGateListDyn, List.foldr_nil, List.map_nil, dseq]
    refine RealizesCatalyticSubroutine.ofCleanSim rTarget rScr rCat hsc hdisj 1 _ ?_
    exact CleanSim.ofCircuit_eq (Var := Var) rTarget rScr
      (disjoint_concat_left h_sb (disjoint_concat_right h_ma h_sm h_sa)
        (disjoint_concat_right h_ma h_bm h_ba)) Circuit.identity 1 (by simp)
  | cons i rest ih =>
    simp only [givensGateListUnitary, givensGateListDyn, List.foldr_cons, List.map_cons, dseq]
    exact RealizesCatalyticSubroutine.seq (hsingle i) ih

/-! ## Section 5a: Streamed Angle-QROM Catalytic Givens Chunk (`0` `TOFF`, Clean Scratch) -/

private theorem bit_add_mod2_eq (b0 : Bool) (x y : ZMod 2) :
    ((if b0 && (x + y) == 1 then 1 else 0) + (if b0 && y == 1 then 1 else 0)) % 2 =
    (if b0 && x == 1 then 1 else 0) % 2 := by
  cases b0 <;> rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide

private theorem dku_delta_ket_action {n k t : ℕ}
    (rKeep : QRegister k n) (rTrash : QRegister t n) (h_kt : rKeep.DisjointWires rTrash)
    (fTrash : BitAssignment k → BitAssignment t)
    (bs : List Bool) (hbs : bs.length = t) (β : BitAssignment n)
    (δ : BitAssignment t)
    (htrash : ∀ j : Fin t, β (rTrash j) = δ j + fTrash (fun i ↦ β (rKeep i)) j) :
    let D := (rKeep.embedUnitary (signDiagUnitary (fun γ ↦
        (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
        (fun _ ↦ neg_one_pow_eq_or ℂ _))).1
    let rst := (List.ofFn rTrash.wires).foldl (fun γ q ↦ Function.update γ q 0) β
    (D * xResetKrausList (List.ofFn rTrash.wires) bs) *ᵥ ket β =
      ((√(1 / 2 : ℝ) : ℂ) ^ t *
        (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && δ j == 1 then 1 else 0)) •
      ket rst := by
  intro D rst
  have hnd : (List.ofFn rTrash.wires).Nodup := List.nodup_ofFn.mpr rTrash.wires.injective
  have hlen' : bs.length = (List.ofFn rTrash.wires).length := by simp [hbs]
  rw [← Matrix.mulVec_mulVec, xResetKrausList_mulVec_ket _ bs hlen' hnd β,
    Matrix.mulVec_smul, ket_signDiagUnitary rKeep _ _ _, smul_smul]
  have hfold : ∀ (l : List (Wire n)) (γ : BitAssignment n) (w : Wire n),
      l.foldl (fun δ' q ↦ Function.update δ' q 0) γ w = if w ∈ l then 0 else γ w := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons q qs ih =>
      intro γ w; simp only [List.foldl_cons, List.mem_cons, ih]
      by_cases h1 : w ∈ qs
      · simp [h1]
      · by_cases h2 : w = q
        · subst h2; simp [h1]
        · simp [h1, h2, Function.update_of_ne h2]
  have hkeep : (fun i : Fin k ↦ rst (rKeep i)) = fun i : Fin k ↦ β (rKeep i) := by
    funext i; dsimp only [rst]; rw [hfold, if_neg]
    intro h; rcases List.mem_ofFn.mp h with ⟨j, hj⟩; exact h_kt.ne i j hj.symm
  have hzip : ((List.ofFn rTrash.wires).zip bs).foldl
      (fun acc p ↦ if p.2 && β p.1 == 1 then acc + 1 else acc) 0 =
      ∑ j : Fin t, if bs.getD j.val false && β (rTrash j) == 1 then 1 else 0 := by
    have hz : (List.ofFn rTrash.wires).zip bs = List.ofFn fun j : Fin t ↦ (rTrash j, bs.getD j.val false) := by
      apply List.ext_getElem
      · simp [hbs]
      · intro i _ h2
        have hi : i < t := by simpa using h2
        simp only [List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < bs.length), Option.getD_some]
    have hgen : ∀ (l : List (Fin t)) (init : ℕ),
        (l.map fun j ↦ (rTrash j, bs.getD j.val false)).foldl
          (fun acc p ↦ if p.2 && β p.1 == 1 then acc + 1 else acc) init =
        init + (l.map fun j ↦ if bs.getD j.val false && β (rTrash j) == 1 then 1 else 0).sum := by
      intro l init; induction l generalizing init with
      | nil => simp
      | cons j js ih => simp only [List.map_cons, List.foldl_cons, List.sum_cons]; rw [ih]; split_ifs <;> omega
    rw [hz, List.ofFn_eq_map, hgen (List.finRange t) 0, zero_add]
    simp only [Fin.sum_univ_def, Function.comp_def]
  congr 1
  have htrash_j : ∀ j : Fin t,
      β (rTrash j) = δ j + fTrash (fun i ↦ rst (rKeep i)) j := fun j ↦ by
    rw [htrash j, show (fun i ↦ rst (rKeep i)) = fun i ↦ β (rKeep i) from hkeep]
  simp only [List.length_ofFn, hzip]
  rw [mul_assoc, ← pow_add]
  congr 1
  rw [neg_one_pow_eq_iff_mod2, ← Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [htrash_j j]
  exact bit_add_mod2_eq (bs.getD j.val false) (δ j) (fTrash (fun i ↦ rst (rKeep i)) j)

private theorem finish_cat_mb {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (U_c : Unitary d) (P_prep P_mb : QProg Var d)
    (pre_eff mid_pre mid_post post_all : CQAssertion (Store Var) d)
    (Δ : CQState (Store Var) d)
    (hpre_le : pre_eff ≤ mid_pre)
    (hmid : expect Δ mid_pre ≤
      expect ((interp (.qSeq (.qAssign U_c) (.qSeq P_prep (.qAssign U_c⁻¹)))).toStateFun Δ) mid_post)
    (hmid_le : mid_post ≤
      wp (.qSeq (.qAssign U_c) (.qSeq P_mb (.qAssign U_c⁻¹))) post_all) :
    expect Δ pre_eff ≤
      expect ((interp (.qSeq (.qAssign U_c) (.qSeq (.qSeq P_prep P_mb) (.qAssign U_c⁻¹)))).toStateFun Δ)
        post_all := by
  let Q_p := QProg.qSeq (.qAssign U_c) (.qSeq P_prep (.qAssign U_c⁻¹))
  have hQ_eq :
      wp (.qSeq (.qAssign U_c) (.qSeq (.qSeq P_prep P_mb) (.qAssign U_c⁻¹))) post_all =
      wp Q_p (wp (.qSeq (.qAssign U_c) (.qSeq P_mb (.qAssign U_c⁻¹))) post_all) := by
    have hcancel : ∀ Θ : CQAssertion (Store Var) d, (Θ.qAssign U_c).qAssign U_c⁻¹ = Θ := fun Θ ↦ by
      rw [CQAssertion.qAssign_qAssign, mul_inv_cancel]
      funext σ; simp [CQAssertion.qAssign_apply]
    simp only [Q_p, wp_qSeq, wp_qAssign, hcancel]
  have h1 : expect Δ pre_eff ≤ expect Δ mid_pre := expect_mono le_rfl hpre_le
  have h2 : expect Δ mid_pre ≤ expect Δ (wp Q_p mid_post) :=
    hmid.trans_eq (expect_wp Q_p Δ mid_post).symm
  have h3 : expect Δ (wp Q_p mid_post) ≤
      expect Δ (wp (.qSeq (.qAssign U_c) (.qSeq (.qSeq P_prep P_mb) (.qAssign U_c⁻¹))) post_all) := by
    rw [hQ_eq]; exact expect_mono le_rfl (wp_mono Q_p hmid_le)
  exact (le_trans h1 (le_trans h2 h3)).trans_eq
    (expect_wp (.qSeq (.qAssign U_c) (.qSeq (.qSeq P_prep P_mb) (.qAssign U_c⁻¹))) Δ post_all)

/-- `xResetKrausList` commutes with any unitary embedded on disjoint wires. -/
private theorem xResetKrausList_comm_embedUnitary {n b : ℕ}
    (rCat : QRegister b n) (U : Unitary (2 ^ b)) :
    ∀ (qs : List (Wire n)) (xs : List Bool),
      (∀ q ∈ qs, ∀ r : Fin b, q ≠ rCat r) →
      xResetKrausList qs xs * (rCat.embedUnitary U).1 =
      (rCat.embedUnitary U).1 * xResetKrausList qs xs
  | [], xs, _ => by cases xs <;> simp [xResetKrausList]
  | _ :: _, [], _ => by simp [xResetKrausList]
  | q :: qs, x :: xs, hne => by
    simp only [xResetKrausList]
    let Mq : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a c ↦
      if a = 0 then (√(1 / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (if x then c.val else 0) else 0
    have hm : xResetKraus q (if x then 1 else 0) = (QRegister.singleton q).embedMatrix Mq := by
      apply matrix_ext_ket; intro γ
      rw [xResetKraus_mulVec_ket, embedMatrix_mulVec_ket]
      simp only [Mq, Matrix.of_apply]
      have hloc : (localIdx (QRegister.singleton q) γ).val = (γ q).val := by
        change ((basisBits 1).symm (fun i ↦ γ (QRegister.singleton q i))).val = (γ q).val
        have hq : (fun i : Fin 1 ↦ γ (QRegister.singleton q i)) = fun _ ↦ γ q := by
          funext i; simp [QRegister.singleton_apply]
        rw [hq]; rcases bit_cases (γ q) with h | h
        · have hb0 : basisBits 1 (0 : Fin (2 ^ 1)) = fun _ ↦ 0 := by
            funext i; apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; fin_cases i; decide
          have : (basisBits 1).symm (fun _ ↦ 0) = 0 := (basisBits 1).symm_apply_eq.mpr hb0.symm
          simp [h, this]
        · have hb1 : basisBits 1 (1 : Fin (2 ^ 1)) = fun _ ↦ 1 := by
            funext i; apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; fin_cases i; decide
          have : (basisBits 1).symm (fun _ ↦ 1) = 1 := (basisBits 1).symm_apply_eq.mpr hb1.symm
          rw [h, this]; simp [ZMod.val_one]
      have hupd : writeReg γ (QRegister.singleton q) (basisBits 1 0) = Function.update γ q 0 := by
        funext w; by_cases hw : w = q
        · subst hw; rw [Function.update_self]
          have hb0 : basisBits 1 (0 : Fin (2 ^ 1)) 0 = 0 := by
            apply ZMod.val_injective 2; rw [basisBits_eq_div_mod]; decide
          exact (show writeReg γ (QRegister.singleton w) (basisBits 1 0) ((QRegister.singleton w) 0) =
            basisBits 1 0 0 from writeReg_apply_reg ..).trans hb0
        · rw [Function.update_of_ne hw]
          exact writeReg_apply_of_not_mem γ (QRegister.singleton q) (basisBits 1 0) w
            (by rintro ⟨i, hi⟩; exact hw (by simpa [QRegister.singleton_apply] using hi.symm))
      have hsum_rhs : (∑ l : Fin (2 ^ 1),
          (if l = 0 then (√(1 / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (if x then (localIdx (QRegister.singleton q) γ).val else 0) else 0) •
            ket (writeReg γ (QRegister.singleton q) (basisBits 1 l))) =
          ((√(1 / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (if x then (localIdx (QRegister.singleton q) γ).val else 0)) •
            ket (writeReg γ (QRegister.singleton q) (basisBits 1 0)) := by
        rw [Finset.sum_eq_single (0 : Fin (2 ^ 1))]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_rhs, hupd, hloc]
      congr 1; cases x <;> rcases bit_cases (γ q) with h | h <;> simp [h, ZMod.val_one]
    have hq : xResetKraus q (if x then 1 else 0) * (rCat.embedUnitary U).1 =
        (rCat.embedUnitary U).1 * xResetKraus q (if x then 1 else 0) := by
      rw [hm]; exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton q) rCat
        (by rw [QRegister.disjoint_iff]; intro i j; exact hne q List.mem_cons_self j) Mq U.1
    rw [Matrix.mul_assoc, hq, ← Matrix.mul_assoc,
      xResetKrausList_comm_embedUnitary rCat U qs xs (fun a ha ↦ hne a (List.mem_cons_of_mem _ ha)),
      Matrix.mul_assoc]

/-- `xResetKrausList` commutes with `basisOutcomeProjector 0` on disjoint wires. -/
private theorem xResetKrausList_comm_proj0 {n m : ℕ} (rRest : QRegister m n) :
    ∀ (qs : List (Wire n)) (xs : List Bool),
      (∀ q ∈ qs, ∀ r : Fin m, q ≠ rRest r) →
      xResetKrausList qs xs * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * xResetKrausList qs xs
  | [], xs, _ => by cases xs <;> simp [xResetKrausList]
  | _ :: _, [], _ => by simp [xResetKrausList]
  | q :: qs, x :: xs, hne => by
    simp only [xResetKrausList]
    have hq : xResetKraus q (if x then 1 else 0) * rRest.basisOutcomeProjector 0 =
        rRest.basisOutcomeProjector 0 * xResetKraus q (if x then 1 else 0) := by
      apply matrix_ext_ket; intro β
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ket_basisOutcomeProjector_zero, xResetKraus_mulVec_ket]
      by_cases hr : ∀ r, β (rRest r) = 0
      · rw [show (if ∀ r, β (rRest r) = 0 then ket β else 0) = ket β from ite_eq_left hr,
          xResetKraus_mulVec_ket, Matrix.mulVec_smul, ket_basisOutcomeProjector_zero,
          show (if ∀ r, Function.update β q 0 (rRest r) = 0 then ket (Function.update β q 0) else 0) =
            ket (Function.update β q 0) from ite_eq_left fun r ↦ by
              rw [Function.update_of_ne (hne q List.mem_cons_self r).symm]; exact hr r]
      · rw [show (if ∀ r, β (rRest r) = 0 then ket β else 0) = 0 from ite_eq_right hr,
          Matrix.mulVec_zero, Matrix.mulVec_smul, ket_basisOutcomeProjector_zero,
          show (if ∀ r, Function.update β q 0 (rRest r) = 0 then ket (Function.update β q 0) else 0) = 0 from
            ite_eq_right fun h ↦ hr fun r ↦ by
              have := h r; rwa [Function.update_of_ne (hne q List.mem_cons_self r).symm] at this,
          smul_zero]
    rw [Matrix.mul_assoc, hq, ← Matrix.mul_assoc,
      xResetKrausList_comm_proj0 rRest qs xs (fun a ha ↦ hne a (List.mem_cons_of_mem _ ha)),
      Matrix.mul_assoc]

private theorem herm_list_sum_coe {N : ℕ} (ls : List (HermitianMat (Fin N) ℂ)) :
    ls.sum.1 = (ls.map fun x ↦ x.1).sum := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    change (a + as.sum).1 = a.1 + (as.map fun x ↦ x.1).sum
    exact congrArg (a.1 + ·) ih

private theorem proj_comm_kd {N : ℕ} (K D Pa Pr M : Matrix (Fin N) (Fin N) ℂ)
    (hKH : Pr * Kᴴ = Kᴴ * Pr) (hK : K * Pr = Pr * K)
    (hDH : Pr * Dᴴ = Dᴴ * Pr) (hD : Pr * D = D * Pr)
    (hPa1 : Pr * Pa = Pa) (hPa2 : Pa * Pr = Pa) :
    Pr * (Kᴴ * (Dᴴ * (Pa * M * Pa) * D) * K) * Pr =
      Kᴴ * (Dᴴ * (Pa * M * Pa) * D) * K := by
  calc Pr * (Kᴴ * (Dᴴ * (Pa * M * Pa) * D) * K) * Pr
      = (Pr * Kᴴ) * (Dᴴ * (Pa * M * Pa) * D) * (K * Pr) := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * ((Pr * Dᴴ) * (Pa * M * Pa) * (D * Pr)) * K := by
        rw [hKH, hK]; simp only [Matrix.mul_assoc]
    _ = Kᴴ * (Dᴴ * ((Pr * Pa) * M * (Pa * Pr)) * D) * K := by
        rw [hDH, ← hD]; simp only [Matrix.mul_assoc]
    _ = Kᴴ * (Dᴴ * (Pa * M * Pa) * D) * K := by rw [hPa1, hPa2]

private theorem comm_kdv_mat {N : ℕ} (K D U M : Matrix (Fin N) (Fin N) ℂ)
    (hDH : Dᴴ * Uᴴ = Uᴴ * Dᴴ) (hKH : Kᴴ * Uᴴ = Uᴴ * Kᴴ)
    (hD : D * U = U * D) (hK : K * U = U * K) :
    Kᴴ * (Dᴴ * (Uᴴ * M * U) * D) * K =
      Uᴴ * (Kᴴ * (Dᴴ * M * D) * K) * U := by
  calc Kᴴ * (Dᴴ * (Uᴴ * M * U) * D) * K
      = Kᴴ * ((Dᴴ * Uᴴ) * M * (U * D)) * K := by simp only [Matrix.mul_assoc]
    _ = (Kᴴ * Uᴴ) * (Dᴴ * M * D) * (U * K) := by rw [hDH, ← hD]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * (Kᴴ * (Dᴴ * M * D) * K) * U := by rw [hKH, ← hK]; simp only [Matrix.mul_assoc]

private theorem foldl_upd_zero_eq {n : ℕ} (l : List (Wire n)) (γ : BitAssignment n) (w : Wire n) :
    l.foldl (fun δ' q ↦ Function.update δ' q 0) γ w = if w ∈ l then 0 else γ w := by
  induction l generalizing γ with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih]
    by_cases h1 : w ∈ qs
    · simp [h1]
    · by_cases h2 : w = q
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem len_allBoolLists (k : ℕ) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => simp [allBoolLists]
  | succ k ih => simp [allBoolLists, ih]; ring

private theorem dku_mid_noV_def {Var : Type} [DecidableEq Var] {n k t m b : ℕ}
    (v : Var) (rKeep : QRegister k n) (rTrash : QRegister t n)
    (rScr : QRegister m n) (rCat : QRegister b n)
    (h_kt : rKeep.DisjointWires rTrash) (h_sc : rScr.DisjointWires rCat)
    (h_k_sc : rKeep.DisjointWires (rScr.concat rCat h_sc))
    (h_t_sc : rTrash.DisjointWires (rScr.concat rCat h_sc))
    (fTrash : BitAssignment k → BitAssignment t)
    (cont : List Bool → DynamicCircuit Var n)
    (hcont_si : ∀ bs : List Bool, bs.length = t → ∀ (Θ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep Θ → StoreIndep (wp (cont bs).compile Θ))
    (hcont : ∀ bs : List Bool, bs.length = t →
      CleanSim rKeep (rTrash.concat rScr
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)))
        (signDiagUnitary (fun γ ↦
          (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
          (fun _ ↦ neg_one_pow_eq_or ℂ _))
        (cont bs))
    (V : Unitary (2 ^ b)) (M : Observable (Fin (2 ^ n))) :
    let h_ts : rTrash.DisjointWires rScr := by
      rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)
    let h_tsc_c : (rTrash.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j)) h_sc
    let rRest := rScr.concat rCat h_sc
    let rAll := (rTrash.concat rScr h_ts).concat rCat h_tsc_c
    let D_op (bs : List Bool) : Unitary (2 ^ k) :=
      signDiagUnitary (fun γ ↦
        (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
        (fun _ ↦ neg_one_pow_eq_or ℂ _)
    let Θ' := CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M : CQAssertion (Store Var) (2 ^ n)) rAll
    let mb := measureBatch v (List.ofFn rTrash.wires) [] cont
    ∃ (M_mid : Observable (Fin (2 ^ n))),
      (M_mid.1 : HermitianMat (Fin (2 ^ n)) ℂ) =
        ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
          ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum ∧
      CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_mid : CQAssertion (Store Var) (2 ^ n)) rRest = (fun _ : Store Var ↦ M_mid) ∧
      CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_mid : CQAssertion (Store Var) (2 ^ n)) rRest ≤
        wp (.qSeq (.qAssign (rCat.embedUnitary V))
          (.qSeq mb.compile (.qAssign (rCat.embedUnitary V⁻¹))))
          (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M : CQAssertion (Store Var) (2 ^ n)) rAll) := by
  intro h_ts h_tsc_c rRest rAll D_op Θ' mb
  let M_cq : CQAssertion (Store Var) (2 ^ n) := fun _ ↦ M
  have hΘ' : StoreIndep Θ' := (show StoreIndep M_cq from fun _ _ ↦ rfl).restrictToZeroAncilla rAll
  have h_k_tsc : rKeep.DisjointWires (rTrash.concat rScr h_ts) :=
    disjoint_concat_right h_ts h_kt
      (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_k_sc.ne i (Fin.castAdd b j))
  let Ψ_noV_mat (σ : Store Var) : HermitianMat (Fin (2 ^ n)) ℂ :=
    ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
      ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
        (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum
  have hΨ_noV_nn : ∀ σ, 0 ≤ Ψ_noV_mat σ := fun σ ↦ by
    have hlist : ∀ ls : List (List Bool),
        0 ≤ (ls.map fun bs ↦ ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum := fun ls ↦ by
      induction ls with
      | nil => simp
      | cons bs _ ih =>
        have h0 := herm_conj_mono' (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ
          ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) σ).2.1
        rw [map_zero] at h0; exact add_nonneg h0 ih
    exact hlist _
  let post_mb := Θ'.qAssign (rCat.embedUnitary V⁻¹)
  have hpm_si : StoreIndep post_mb := hΘ'.qAssign (rCat.embedUnitary V⁻¹)
  let Ψ_mat (σ : Store Var) : HermitianMat (Fin (2 ^ n)) ℂ :=
    ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
      ((post_mb.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
        (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum
  have hK_comm_V : ∀ bs : List Bool,
      xResetKrausList (List.ofFn rTrash.wires) bs * (rCat.embedUnitary V⁻¹).1 =
      (rCat.embedUnitary V⁻¹).1 * xResetKrausList (List.ofFn rTrash.wires) bs := fun bs ↦
    xResetKrausList_comm_embedUnitary rCat V⁻¹ _ bs fun q hq r h ↦ by
      rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩
      exact h_t_sc.ne j (Fin.natAdd m r) (by simpa [QRegister.concat_apply_right] using h)
  have hD_comm_V : ∀ bs : List Bool,
      (rKeep.embedUnitary (D_op bs)).1 * (rCat.embedUnitary V⁻¹).1 =
      (rCat.embedUnitary V⁻¹).1 * (rKeep.embedUnitary (D_op bs)).1 := fun bs ↦
    QRegister.embedMatrix_comm_of_disjoint rKeep rCat
      (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_k_sc.ne i (Fin.natAdd m j)) _ _
  have hΨ_eq_conj : ∀ σ, Ψ_mat σ = (Ψ_noV_mat σ).conj (rCat.embedUnitary V⁻¹).1ᴴ := fun σ ↦ by
    apply Subtype.ext
    change (Ψ_mat σ).1 = (rCat.embedUnitary V⁻¹).1ᴴ * (Ψ_noV_mat σ).1 * ((rCat.embedUnitary V⁻¹).1ᴴ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose]
    dsimp only [Ψ_mat, Ψ_noV_mat]
    rw [herm_conj_sum (rCat.embedUnitary V⁻¹).1ᴴ (rCat.embedUnitary V⁻¹).1,
      herm_list_sum_coe, List.map_map]
    apply congrArg List.sum; rw [List.map_map]
    apply List.map_congr_left; intro bs _
    change (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
        ((rKeep.embedUnitary (D_op bs)).1ᴴ *
          ((rCat.embedUnitary V⁻¹).1ᴴ * (Θ' σ).1.1 * ((rCat.embedUnitary V⁻¹).1ᴴ)ᴴ) *
          ((rKeep.embedUnitary (D_op bs)).1ᴴ)ᴴ) *
        ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ =
      (rCat.embedUnitary V⁻¹).1ᴴ *
        ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
          ((rKeep.embedUnitary (D_op bs)).1ᴴ * (Θ' σ).1.1 * ((rKeep.embedUnitary (D_op bs)).1ᴴ)ᴴ) *
          ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ) *
        (rCat.embedUnitary V⁻¹).1
    simp only [Matrix.conjTranspose_conjTranspose]
    have hDH : (rKeep.embedUnitary (D_op bs)).1ᴴ * (rCat.embedUnitary V⁻¹).1ᴴ =
        (rCat.embedUnitary V⁻¹).1ᴴ * (rKeep.embedUnitary (D_op bs)).1ᴴ := by
      have := congrArg Matrix.conjTranspose (hD_comm_V bs); simpa [Matrix.conjTranspose_mul] using this.symm
    have hKH : (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ * (rCat.embedUnitary V⁻¹).1ᴴ =
        (rCat.embedUnitary V⁻¹).1ᴴ * (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ := by
      have := congrArg Matrix.conjTranspose (hK_comm_V bs); simpa [Matrix.conjTranspose_mul] using this.symm
    exact comm_kdv_mat _ _ _ (Θ' σ).1.1 hDH hKH (hD_comm_V bs) (hK_comm_V bs)
  have hΨ_le_wp : ∀ σ, Ψ_mat σ ≤ (wp mb.compile post_mb σ).1 := fun σ ↦ by
    rw [wp_measureBatch_apply v post_mb hpm_si (List.ofFn rTrash.wires) [] cont
      (fun bs hbs ↦ by
        simp only [List.length_nil, zero_add, List.length_ofFn] at hbs; exact hcont_si bs hbs post_mb hpm_si) σ]
    have hlist : ∀ (ls : List (List Bool)), (∀ bs ∈ ls, bs.length = t) →
        (ls.map fun bs ↦ ((post_mb.qAssign (rKeep.embedUnitary (D_op bs))) σ).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum ≤
        (ls.map fun bs ↦ (wp (cont bs).compile post_mb σ).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum := by
      intro ls hmem; induction ls with
      | nil => simp
      | cons bs rest ih =>
        have hc : ((post_mb.qAssign (rKeep.embedUnitary (D_op bs))) σ).1 ≤
            (wp (cont bs).compile post_mb σ).1 := by
          have h1 := hcont bs (hmem bs List.mem_cons_self) post_mb hpm_si σ
          have hpr : post_mb.restrictToZeroAncilla (rTrash.concat rScr h_ts) = post_mb := by
            funext σ'; apply Subtype.ext; apply Subtype.ext
            let Pts := (rTrash.concat rScr h_ts).basisOutcomeProjector 0
            have hPts_H : Ptsᴴ = Pts := QRegister.basisOutcomeProjector_conjTranspose _ 0
            have hPts_comm_V : Pts * (rCat.embedUnitary V⁻¹).1 = (rCat.embedUnitary V⁻¹).1 * Pts :=
              QRegister.embedMatrix_comm_of_disjoint (rTrash.concat rScr h_ts) rCat h_tsc_c (compProj 0) _
            have hPts_comm_VH : Pts * (rCat.embedUnitary V⁻¹).1ᴴ = (rCat.embedUnitary V⁻¹).1ᴴ * Pts := by
              have := congrArg Matrix.conjTranspose hPts_comm_V
              simpa [Matrix.conjTranspose_mul, hPts_H] using this.symm
            have hPts_all : Pts * rAll.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
              rw [basisOutcomeProjector_zero_concat (rTrash.concat rScr h_ts) rCat h_tsc_c,
                ← Matrix.mul_assoc, QRegister.basisOutcomeProjector_mul_self]
            have hall_Pts : rAll.basisOutcomeProjector 0 * Pts = rAll.basisOutcomeProjector 0 := by
              have := congrArg Matrix.conjTranspose hPts_all
              simpa [Matrix.conjTranspose_mul, hPts_H, QRegister.basisOutcomeProjector_conjTranspose] using this
            change Pts * ((rCat.embedUnitary V⁻¹).1ᴴ * (rAll.basisOutcomeProjector 0 * (M_cq σ').1.1 *
                (rAll.basisOutcomeProjector 0)ᴴ) * ((rCat.embedUnitary V⁻¹).1ᴴ)ᴴ) * Ptsᴴ =
              (rCat.embedUnitary V⁻¹).1ᴴ * (rAll.basisOutcomeProjector 0 * (M_cq σ').1.1 *
                (rAll.basisOutcomeProjector 0)ᴴ) * ((rCat.embedUnitary V⁻¹).1ᴴ)ᴴ
            rw [hPts_H, QRegister.basisOutcomeProjector_conjTranspose, Matrix.conjTranspose_conjTranspose]
            calc Pts * ((rCat.embedUnitary V⁻¹).1ᴴ * (rAll.basisOutcomeProjector 0 * (M_cq σ').1.1 *
                    rAll.basisOutcomeProjector 0) * (rCat.embedUnitary V⁻¹).1) * Pts
                = (Pts * (rCat.embedUnitary V⁻¹).1ᴴ) * (rAll.basisOutcomeProjector 0 * (M_cq σ').1.1 *
                    rAll.basisOutcomeProjector 0) * ((rCat.embedUnitary V⁻¹).1 * Pts) := by simp only [Matrix.mul_assoc]
              _ = (rCat.embedUnitary V⁻¹).1ᴴ * ((Pts * rAll.basisOutcomeProjector 0) * (M_cq σ').1.1 *
                    (rAll.basisOutcomeProjector 0 * Pts)) * (rCat.embedUnitary V⁻¹).1 := by
                  rw [hPts_comm_VH, ← hPts_comm_V]; simp only [Matrix.mul_assoc]
              _ = (rCat.embedUnitary V⁻¹).1ᴴ * (rAll.basisOutcomeProjector 0 * (M_cq σ').1.1 *
                    rAll.basisOutcomeProjector 0) * (rCat.embedUnitary V⁻¹).1 := by rw [hPts_all, hall_Pts]
          rw [restrictToZeroAncilla_qAssign_embedUnitary rKeep (rTrash.concat rScr h_ts) h_k_tsc, hpr] at h1
          exact h1
        exact add_le_add (herm_conj_mono' _ hc) (ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
    exact hlist _ fun bs hbs ↦ by simpa [List.length_ofFn] using length_mem_allBoolLists hbs
  have hΨ_noV_le1 : ∀ σ, Ψ_noV_mat σ ≤ 1 := fun σ ↦ by
    have hV_unit : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V⁻¹).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (rCat.embedUnitary V⁻¹).2.2
    have hle := herm_conj_mono' (rCat.embedUnitary V⁻¹).1
      (le_trans (hΨ_le_wp σ) (wp mb.compile post_mb σ).2.2)
    rw [hΨ_eq_conj σ] at hle
    have hL : ((Ψ_noV_mat σ).conj (rCat.embedUnitary V⁻¹).1ᴴ).conj (rCat.embedUnitary V⁻¹).1 =
        Ψ_noV_mat σ := by
      apply Subtype.ext
      change (rCat.embedUnitary V⁻¹).1 * ((rCat.embedUnitary V⁻¹).1ᴴ * (Ψ_noV_mat σ).1 *
        ((rCat.embedUnitary V⁻¹).1ᴴ)ᴴ) * (rCat.embedUnitary V⁻¹).1ᴴ = (Ψ_noV_mat σ).1
      rw [Matrix.conjTranspose_conjTranspose]
      calc (rCat.embedUnitary V⁻¹).1 * ((rCat.embedUnitary V⁻¹).1ᴴ * (Ψ_noV_mat σ).1 *
              (rCat.embedUnitary V⁻¹).1) * (rCat.embedUnitary V⁻¹).1ᴴ
          = ((rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V⁻¹).1ᴴ) * (Ψ_noV_mat σ).1 *
            ((rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V⁻¹).1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Ψ_noV_mat σ).1 := by rw [hV_unit, Matrix.one_mul, Matrix.mul_one]
    have hR : (1 : HermitianMat (Fin (2 ^ n)) ℂ).conj (rCat.embedUnitary V⁻¹).1 = 1 := by
      apply Subtype.ext
      change (rCat.embedUnitary V⁻¹).1 * 1 * (rCat.embedUnitary V⁻¹).1ᴴ = 1
      rw [Matrix.mul_one, hV_unit]
    rwa [hL, hR] at hle
  let M_mid : Observable (Fin (2 ^ n)) := ⟨Ψ_noV_mat default, hΨ_noV_nn default, hΨ_noV_le1 default⟩
  have hP_all : rAll.basisOutcomeProjector 0 =
      rTrash.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 := by
    rw [basisOutcomeProjector_zero_concat (rTrash.concat rScr h_ts) rCat h_tsc_c,
      basisOutcomeProjector_zero_concat rTrash rScr h_ts,
      basisOutcomeProjector_zero_concat rScr rCat h_sc, Matrix.mul_assoc]
  have hP_tr_comm_r : rTrash.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0 := by
    have hc1 : rTrash.basisOutcomeProjector 0 * rScr.basisOutcomeProjector 0 =
        rScr.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0 :=
      QRegister.embedMatrix_comm_of_disjoint rTrash rScr h_ts (compProj 0) (compProj 0)
    have hc2 : rTrash.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 =
        rCat.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0 :=
      QRegister.embedMatrix_comm_of_disjoint rTrash rCat
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j))
        (compProj 0) (compProj 0)
    rw [basisOutcomeProjector_zero_concat rScr rCat h_sc, ← Matrix.mul_assoc, hc1,
      Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
  have hrestr : CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_mid : CQAssertion (Store Var) (2 ^ n)) rRest = (fun _ : Store Var ↦ M_mid) := by
    funext σ; apply Subtype.ext; apply Subtype.ext
    let P_r := rRest.basisOutcomeProjector 0
    have hP_r_H : P_rᴴ = P_r := QRegister.basisOutcomeProjector_conjTranspose rRest 0
    have hP_r_idem : P_r * P_r = P_r := QRegister.basisOutcomeProjector_mul_self rRest 0
    have hP_r_all : P_r * rAll.basisOutcomeProjector 0 = rAll.basisOutcomeProjector 0 := by
      rw [hP_all, hP_tr_comm_r, ← Matrix.mul_assoc, hP_r_idem]
    have hall_P_r : rAll.basisOutcomeProjector 0 * P_r = rAll.basisOutcomeProjector 0 := by
      rw [hP_all, Matrix.mul_assoc, hP_r_idem]
    change P_r * (Ψ_noV_mat default).1 * P_rᴴ = (Ψ_noV_mat default).1
    rw [hP_r_H]; dsimp only [Ψ_noV_mat]; rw [herm_list_sum_coe, List.map_map]
    have hlist : ∀ (ls : List (List Bool)),
        (∀ bs ∈ ls, P_r * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * P_r =
          (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1) →
        P_r * (ls.map fun bs ↦ (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1).sum * P_r =
        (ls.map fun bs ↦ (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1).sum := by
      intro ls hls; induction ls with
      | nil => simp
      | cons bs rest ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
          hls bs List.mem_cons_self, ih fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)]
    refine hlist (allBoolLists (List.ofFn rTrash.wires).length) fun bs _ ↦ ?_
    have hK_r : xResetKrausList (List.ofFn rTrash.wires) bs * P_r =
        P_r * xResetKrausList (List.ofFn rTrash.wires) bs :=
      xResetKrausList_comm_proj0 rRest _ bs fun q hq r h ↦ by
        rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩; exact h_t_sc.ne j r h
    have hKH_r : P_r * (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ =
        (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ * P_r := by
      have := congrArg Matrix.conjTranspose hK_r; simpa [Matrix.conjTranspose_mul, hP_r_H] using this
    have hD_r : P_r * (rKeep.embedUnitary (D_op bs)).1 = (rKeep.embedUnitary (D_op bs)).1 * P_r :=
      QRegister.embedMatrix_comm_of_disjoint rRest rKeep h_k_sc.symm (compProj 0) (D_op bs).1
    have hDH_r : P_r * (rKeep.embedUnitary (D_op bs)).1ᴴ = (rKeep.embedUnitary (D_op bs)).1ᴴ * P_r := by
      have := congrArg Matrix.conjTranspose hD_r; simpa [Matrix.conjTranspose_mul, hP_r_H] using this.symm
    change P_r * ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
        ((rKeep.embedUnitary (D_op bs)).1ᴴ * (rAll.basisOutcomeProjector 0 * (M_cq default).1.1 *
          (rAll.basisOutcomeProjector 0)ᴴ) * ((rKeep.embedUnitary (D_op bs)).1ᴴ)ᴴ) *
        ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ) * P_r =
      (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
        ((rKeep.embedUnitary (D_op bs)).1ᴴ * (rAll.basisOutcomeProjector 0 * (M_cq default).1.1 *
          (rAll.basisOutcomeProjector 0)ᴴ) * ((rKeep.embedUnitary (D_op bs)).1ᴴ)ᴴ) *
        ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ
    rw [QRegister.basisOutcomeProjector_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact proj_comm_kd _ _ _ P_r (M_cq default).1.1 hKH_r hK_r hDH_r hD_r hP_r_all hall_P_r
  have hle : CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_mid : CQAssertion (Store Var) (2 ^ n)) rRest ≤
      wp (.qSeq (.qAssign (rCat.embedUnitary V))
        (.qSeq mb.compile (.qAssign (rCat.embedUnitary V⁻¹))))
        (M_cq.restrictToZeroAncilla rAll) := by
    rw [hrestr]; intro σ; rw [wp_qSeq, wp_qSeq]
    have hM_eq : Ψ_noV_mat σ = M_mid.1 := by
      apply congrArg List.sum; apply List.map_congr_left; intro bs _
      congr 1
    have h1 := hΨ_le_wp σ; rw [hΨ_eq_conj σ, hM_eq] at h1
    have h3 := herm_conj_mono' (rCat.embedUnitary V).1ᴴ h1
    have hL : (M_mid.1.conj (rCat.embedUnitary V⁻¹).1ᴴ).conj (rCat.embedUnitary V).1ᴴ = M_mid.1 := by
      apply Subtype.ext
      change (rCat.embedUnitary V).1ᴴ * ((rCat.embedUnitary V⁻¹).1ᴴ * M_mid.1.1 *
        ((rCat.embedUnitary V⁻¹).1ᴴ)ᴴ) * ((rCat.embedUnitary V).1ᴴ)ᴴ = M_mid.1.1
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have hVV' : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
        change (rCat.embedUnitary V⁻¹ * rCat.embedUnitary V).1 = 1
        rw [← QRegister.embedUnitary_mul, inv_mul_cancel]
        exact congrArg Subtype.val (show rCat.embedUnitary 1 = 1 from Subtype.ext (QRegister.embedMatrix_one _))
      have hVV : (rCat.embedUnitary V).1ᴴ * (rCat.embedUnitary V⁻¹).1ᴴ = 1 := by
        have := congrArg Matrix.conjTranspose hVV'; simpa [Matrix.conjTranspose_mul] using this
      calc (rCat.embedUnitary V).1ᴴ * ((rCat.embedUnitary V⁻¹).1ᴴ * M_mid.1.1 *
              (rCat.embedUnitary V⁻¹).1) * (rCat.embedUnitary V).1
          = ((rCat.embedUnitary V).1ᴴ * (rCat.embedUnitary V⁻¹).1ᴴ) * M_mid.1.1 *
            ((rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1) := by simp only [Matrix.mul_assoc]
        _ = M_mid.1.1 := by rw [hVV, hVV', Matrix.one_mul, Matrix.mul_one]
    rw [hL] at h3; exact h3
  exact ⟨M_mid, rfl, hrestr, hle⟩

private theorem dku_S_pre_le {Var : Type} [DecidableEq Var] {n k t m b : ℕ}
    (rKeep : QRegister k n) (rTrash : QRegister t n)
    (rScr : QRegister m n) (rCat : QRegister b n)
    (h_kt : rKeep.DisjointWires rTrash) (h_sc : rScr.DisjointWires rCat)
    (h_k_sc : rKeep.DisjointWires (rScr.concat rCat h_sc))
    (h_t_sc : rTrash.DisjointWires (rScr.concat rCat h_sc))
    (U_prep : Unitary (2 ^ (k + t))) (U_eff : Unitary (2 ^ k))
    (fTrash : BitAssignment k → BitAssignment t)
    (haction_delta : ∀ (γ : BitAssignment k) (δ : BitAssignment t),
      ∃ c : BitAssignment k → ℂ,
        (U_prep.1 *ᵥ ket (Fin.addCases γ δ)) =
          ∑ κ : BitAssignment k, c κ • ket (Fin.addCases κ (fun j ↦ δ j + fTrash κ j)))
    (haction_zero : ∀ (γ : BitAssignment k),
      (U_prep.1 *ᵥ ket (Fin.addCases γ 0)) =
        ∑ κ : BitAssignment k,
          (U_eff.1 ((basisBits k).symm κ) ((basisBits k).symm γ)) • ket (Fin.addCases κ (fTrash κ)))
    (M M_mid : Observable (Fin (2 ^ n)))
    (hM_mid :
      let h_ts : rTrash.DisjointWires rScr := by
        rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)
      let h_tsc_c : (rTrash.concat rScr h_ts).DisjointWires rCat :=
        disjoint_concat_left h_ts
          (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j)) h_sc
      let rAll := (rTrash.concat rScr h_ts).concat rCat h_tsc_c
      let D_op (bs : List Bool) : Unitary (2 ^ k) :=
        signDiagUnitary (fun γ ↦
          (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
          (fun _ ↦ neg_one_pow_eq_or ℂ _)
      let Θ' := CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M : CQAssertion (Store Var) (2 ^ n)) rAll
      (M_mid.1 : HermitianMat (Fin (2 ^ n)) ℂ) =
        ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
          ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum) :
    let h_ts : rTrash.DisjointWires rScr := by
      rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)
    let h_tsc_c : (rTrash.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j)) h_sc
    let rKT := rKeep.concat rTrash h_kt
    let rRest := rScr.concat rCat h_sc
    let rAll := (rTrash.concat rScr h_ts).concat rCat h_tsc_c
    let Θ' := CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M : CQAssertion (Store Var) (2 ^ n)) rAll
    (Θ'.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll ≤
      (CQAssertion.qAssign (rKT.embedUnitary U_prep) (fun _ : Store Var ↦ M_mid)).restrictToZeroAncilla rRest := by
  intro h_ts h_tsc_c rKT rRest rAll Θ'
  let D_op (bs : List Bool) : Unitary (2 ^ k) :=
    signDiagUnitary (fun γ ↦
      (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
      (fun _ ↦ neg_one_pow_eq_or ℂ _)
  let M_mid_cq : CQAssertion (Store Var) (2 ^ n) := fun _ ↦ M_mid
  let S : HermitianMat (Fin (2 ^ n)) ℂ := (M_mid_cq.qAssign (rKT.embedUnitary U_prep) default).1
  have hS_mat : S.1 = (rKT.embedUnitary U_prep).1ᴴ *
      ((allBoolLists (List.ofFn rTrash.wires).length).map fun bs ↦
        ((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).sum.1 *
      (rKT.embedUnitary U_prep).1 := by
    change (rKT.embedUnitary U_prep).1ᴴ * M_mid.1.1 * ((rKT.embedUnitary U_prep).1ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose, hM_mid]
  have hP_all : rAll.basisOutcomeProjector 0 =
      rTrash.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 := by
    rw [basisOutcomeProjector_zero_concat (rTrash.concat rScr h_ts) rCat h_tsc_c,
      basisOutcomeProjector_zero_concat rTrash rScr h_ts,
      basisOutcomeProjector_zero_concat rScr rCat h_sc, Matrix.mul_assoc]
  have hP_tr_comm_r : rTrash.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0 := by
    have hc1 : rTrash.basisOutcomeProjector 0 * rScr.basisOutcomeProjector 0 =
        rScr.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0 :=
      QRegister.embedMatrix_comm_of_disjoint rTrash rScr h_ts (compProj 0) (compProj 0)
    have hc2 : rTrash.basisOutcomeProjector 0 * rCat.basisOutcomeProjector 0 =
        rCat.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0 :=
      QRegister.embedMatrix_comm_of_disjoint rTrash rCat
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j))
        (compProj 0) (compProj 0)
    rw [basisOutcomeProjector_zero_concat rScr rCat h_sc, ← Matrix.mul_assoc, hc1,
      Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
  have hS_offdiag : ∀ (γ₁ γ₂ : BitAssignment n),
      (fun j : Fin t ↦ γ₁ (rTrash j)) ≠ (fun j : Fin t ↦ γ₂ (rTrash j)) →
      ket γ₁ ⬝ᵥ (S.1 *ᵥ ket γ₂) = 0 := fun γ₁ γ₂ hdiff ↦ by
    rw [hS_mat, herm_conj_sum _ _, dot_list_sum_mulVec, List.map_map, List.map_map]
    let δ₁ : BitAssignment t := fun j ↦ γ₁ (rTrash j)
    let δ₂ : BitAssignment t := fun j ↦ γ₂ (rTrash j)
    let vOf (γ : BitAssignment n) :=
      ∑ κ : BitAssignment k,
        U_prep.1 ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)))
          ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) •
        ket (writeReg (writeReg γ rTrash 0) rKeep κ)
    have hDK_c : ∀ (γ : BitAssignment n) (bs : List Bool), bs.length = t →
        ((rKeep.embedUnitary (D_op bs)).1 * xResetKrausList (List.ofFn rTrash.wires) bs *
          (rKT.embedUnitary U_prep).1) *ᵥ ket γ =
        ((√(1 / 2 : ℝ) : ℂ) ^ t *
          (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && γ (rTrash j) == 1 then 1 else 0)) •
        vOf γ := fun γ bs hbs ↦ by
      rcases haction_delta (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)) with ⟨c0, hc0⟩
      have hc_eq : ∀ κ, c0 κ =
          U_prep.1 ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)))
            ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) := fun κ ↦ by
        have h := congrFun hc0 ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)))
        have hL : (U_prep.1 *ᵥ ket (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j))))
            ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j))) =
            U_prep.1 ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)))
              ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) := by
          simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
        rw [← hL, h, Finset.sum_apply, Finset.sum_eq_single κ]
        · simp [ket, basisState, Pi.single_apply]
        · intro κ' _ hne
          have hne_f : Fin.addCases (motive := fun _ ↦ ZMod 2) κ (fun j ↦ γ (rTrash j) + fTrash κ j) ≠
              Fin.addCases (motive := fun _ ↦ ZMod 2) κ' (fun j ↦ γ (rTrash j) + fTrash κ' j) :=
            fun he ↦ hne (funext fun i ↦ by
              have hi := congrFun he (Fin.castAdd t i); simp only [Fin.addCases_left] at hi; exact hi.symm)
          simp [ket, basisState, Pi.single_apply, hne_f]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← Matrix.mulVec_mulVec, embedUnitary_mulVec_ket]
      have harg : (fun i : Fin (k + t) ↦ γ (rKT i)) =
          Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)) := by
        funext idx; refine Fin.addCases (fun i ↦ by simp [rKT, QRegister.concat_apply_left])
          (fun j ↦ by simp [rKT, QRegister.concat_apply_right]) idx
      have hsum_ket : (∑ a : Fin (2 ^ (k + t)), U_prep.1 a ((basisBits (k + t)).symm (fun i ↦ γ (rKT i))) •
            ket (writeReg γ rKT (basisBits (k + t) a))) =
          ∑ κ : BitAssignment k,
            U_prep.1 ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)))
              ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) •
            ket (writeReg γ rKT (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j))) := by
        rw [harg]
        have hval : ∀ a, U_prep.1 a ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) =
            ∑ κ : BitAssignment k,
              if basisBits (k + t) a = Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j) then c0 κ else 0 := fun a ↦ by
          have h := congrFun hc0 a
          have hL : (U_prep.1 *ᵥ ket (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) a =
              U_prep.1 a ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) (fun j ↦ γ (rTrash j)))) := by
            simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
          rw [← hL, h, Finset.sum_apply]
          exact Finset.sum_congr rfl fun κ _ ↦ by
            by_cases ha : basisBits (k + t) a = Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)
            · rw [ite_eq_left ha]; simp [ket, basisState, Pi.single_apply, Equiv.eq_symm_apply, ha]
            · rw [if_neg ha]; simp [ket, basisState, Pi.single_apply, Equiv.eq_symm_apply, ha]
        conv_lhs => arg 2; ext a; rw [hval a, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [Finset.sum_eq_single ((basisBits (k + t)).symm (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j)))]
        · simp [hc_eq κ]
        · intro a _ ha; rw [ite_eq_right (fun heq ↦ ha (by rw [← heq]; simp [])), zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_ket, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_comm]; congr 1
      let βκ := writeReg γ rKT (Fin.addCases κ (fun j ↦ γ (rTrash j) + fTrash κ j))
      have hκ_keep : (fun i : Fin k ↦ βκ (rKeep i)) = κ := by
        funext i; dsimp only [βκ]
        rw [show rKeep i = rKT (Fin.castAdd t i) from (QRegister.concat_apply_left ..).symm,
          writeReg_apply_reg, Fin.addCases_left]
      have hκ_trash : ∀ j : Fin t, βκ (rTrash j) = γ (rTrash j) + fTrash (fun i ↦ βκ (rKeep i)) j := fun j ↦ by
        rw [show (fun i : Fin k ↦ βκ (rKeep i)) = κ from hκ_keep]; dsimp only [βκ]
        conv_lhs => rw [show rTrash j = rKT (Fin.natAdd k j) from (QRegister.concat_apply_right ..).symm]
        rw [writeReg_apply_reg, Fin.addCases_right]
      rw [dku_delta_ket_action rKeep rTrash h_kt fTrash bs hbs βκ (fun j ↦ γ (rTrash j)) hκ_trash]
      congr 2; funext w; rw [foldl_upd_zero_eq]
      by_cases hwt : w ∈ Set.range rTrash.wires
      · rcases hwt with ⟨j, rfl⟩
        rw [ite_eq_left (List.mem_ofFn.mpr ⟨j, rfl⟩)]
        symm; rw [writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact h_kt.ne i j hi),
          writeReg_apply_reg]; rfl
      · rw [ite_eq_right (by intro h; rcases List.mem_ofFn.mp h with ⟨j, hj⟩; exact hwt ⟨j, hj⟩)]
        by_cases hwk : w ∈ Set.range rKeep.wires
        · rcases hwk with ⟨i, rfl⟩; dsimp only [βκ]
          rw [show rKeep i = rKT (Fin.castAdd t i) from (QRegister.concat_apply_left ..).symm,
            writeReg_apply_reg, Fin.addCases_left,
            show rKT (Fin.castAdd t i) = rKeep i from QRegister.concat_apply_left ..,
            writeReg_apply_reg]
        · dsimp only [βκ]
          rw [writeReg_apply_of_not_mem _ _ _ _ (by
              rintro ⟨idx, hidx⟩
              exact Fin.addCases (fun i h ↦ hwk ⟨i, (QRegister.concat_apply_left ..).symm.trans h⟩)
                (fun j h ↦ hwt ⟨j, (QRegister.concat_apply_right ..).symm.trans h⟩) idx hidx),
            writeReg_apply_of_not_mem _ _ _ _ hwk,
            writeReg_apply_of_not_mem _ _ _ _ hwt]
    have hterm : ∀ bs ∈ allBoolLists (List.ofFn rTrash.wires).length,
        ket γ₁ ⬝ᵥ (((rKT.embedUnitary U_prep).1ᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
            (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * (rKT.embedUnitary U_prep).1) *ᵥ ket γ₂) =
        ((√(1 / 2 : ℝ) : ℂ) ^ (2 * t) * (star (vOf γ₁) ⬝ᵥ ((Θ' default).1.1 *ᵥ vOf γ₂))) *
        (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && (δ₁ j + δ₂ j) == 1 then 1 else 0) := by
      intro bs hbs_mem
      have hbs : bs.length = t := by simpa [List.length_ofFn] using length_mem_allBoolLists hbs_mem
      let A := (rKeep.embedUnitary (D_op bs)).1 * xResetKrausList (List.ofFn rTrash.wires) bs *
        (rKT.embedUnitary U_prep).1
      have hmat : (rKT.embedUnitary U_prep).1ᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
          (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * (rKT.embedUnitary U_prep).1 =
          Aᴴ * (Θ' default).1.1 * A := by
        change (rKT.embedUnitary U_prep).1ᴴ *
            ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
              ((rKeep.embedUnitary (D_op bs)).1ᴴ * (Θ' default).1.1 * ((rKeep.embedUnitary (D_op bs)).1ᴴ)ᴴ) *
              ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ) *
            (rKT.embedUnitary U_prep).1 = Aᴴ * (Θ' default).1.1 * A
        simp only [Matrix.conjTranspose_conjTranspose, A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_conj_mulVec' A (Θ' default).1.1 (ket γ₁) (ket γ₂) (ket_dot_real' γ₁),
        hDK_c γ₁ bs hbs, hDK_c γ₂ bs hbs]
      simp only [star_smul, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul]
      set e₁ := ∑ j : Fin t, if bs.getD j.val false && δ₁ j == 1 then 1 else 0
      set e₂ := ∑ j : Fin t, if bs.getD j.val false && δ₂ j == 1 then 1 else 0
      have hstar_c : star ((√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₁) =
          (√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₁ := by simp [star_pow]
      rw [hstar_c]
      have hpow_eq : (-1 : ℂ) ^ e₁ * (-1 : ℂ) ^ e₂ =
          (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && (δ₁ j + δ₂ j) == 1 then 1 else 0) := by
        rw [← pow_add, neg_one_pow_eq_iff_mod2, ← Finset.sum_add_distrib, Finset.sum_nat_mod, Finset.sum_nat_mod]
        refine congrArg (· % 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
        cases bs.getD j.val false <;> rcases bit_cases (δ₁ j) with h1 | h1 <;>
          rcases bit_cases (δ₂ j) with h2 | h2 <;> simp [h1, h2, one_add_one_zmod2]
      calc ((√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₂) *
            (((√(1 / 2 : ℝ) : ℂ) ^ t * (-1 : ℂ) ^ e₁) * (star (vOf γ₁) ⬝ᵥ ((Θ' default).1.1 *ᵥ vOf γ₂)))
          = (((√(1 / 2 : ℝ) : ℂ) ^ t * (√(1 / 2 : ℝ) : ℂ) ^ t) *
              (star (vOf γ₁) ⬝ᵥ ((Θ' default).1.1 *ᵥ vOf γ₂))) *
            ((-1 : ℂ) ^ e₁ * (-1 : ℂ) ^ e₂) := by ring
        _ = _ := by
          rw [show (√(1 / 2 : ℝ) : ℂ) ^ t * (√(1 / 2 : ℝ) : ℂ) ^ t = (√(1 / 2 : ℝ) : ℂ) ^ (2 * t) by
            rw [← pow_add, ← two_mul], hpow_eq]
    simp only [Function.comp_def]
    rw [List.map_congr_left hterm, list_sum_const_mul, List.length_ofFn,
      sum_allBoolLists_sign_orth t (fun j ↦ δ₁ j + δ₂ j),
      ite_eq_right (fun h ↦ hdiff (funext fun j ↦ by
        have hj := congrFun h j; dsimp only [Pi.zero_apply] at hj
        rcases bit_cases (δ₁ j) with h1 | h1 <;> rcases bit_cases (δ₂ j) with h2 | h2 <;>
          rw [h1, h2] at hj <;> first | exact h1.trans h2.symm | (simp at hj))), mul_zero]
  have hS_block : S.conj (rTrash.basisOutcomeProjector 0) ≤ S :=
    blockDiag_le_self rTrash S (M_mid_cq.qAssign (rKT.embedUnitary U_prep) default).2.1 fun d₁ d₂ hne ↦ by
      apply matrix_ext_ket; intro γ₂
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, proj_mulVec_ket]
      by_cases h2 : (fun j : Fin t ↦ γ₂ (rTrash j)) = basisBits t d₂
      · rw [ite_eq_left h2]; funext α
        let γ₁ := basisBits n α
        have hα : (rTrash.basisOutcomeProjector d₁ *ᵥ (S.1 *ᵥ ket γ₂)) α =
            ket γ₁ ⬝ᵥ (rTrash.basisOutcomeProjector d₁ *ᵥ (S.1 *ᵥ ket γ₂)) := by
          simp [ket, basisState, γ₁]
        rw [hα, dot_symm_mulVec' _ (proj_symm rTrash d₁), proj_mulVec_ket]
        by_cases h1 : (fun j : Fin t ↦ γ₁ (rTrash j)) = basisBits t d₁
        · rw [ite_eq_left h1, hS_offdiag γ₁ γ₂ (by rw [h1, h2]; exact fun e ↦ hne ((basisBits t).injective e))]; simp
        · rw [ite_eq_right h1, zero_dotProduct]; simp
      · rw [ite_eq_right h2, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hLHS_eq : ((Θ'.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll default).1 =
      (S.conj (rTrash.basisOutcomeProjector 0)).conj (rRest.basisOutcomeProjector 0) := by
    apply Subtype.ext
    have hP_tr_H : (rTrash.basisOutcomeProjector 0)ᴴ = rTrash.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_conjTranspose _ 0
    have hP_r_H : (rRest.basisOutcomeProjector 0)ᴴ = rRest.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_conjTranspose _ 0
    have hL_mat : (((Θ'.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll default).1).1 =
        rAll.basisOutcomeProjector 0 * ((rKeep.embedUnitary U_eff).1ᴴ * (Θ' default).1.1 * (rKeep.embedUnitary U_eff).1) *
          rAll.basisOutcomeProjector 0 := by
      change rAll.basisOutcomeProjector 0 * ((rKeep.embedUnitary U_eff).1ᴴ * (Θ' default).1.1 *
        ((rKeep.embedUnitary U_eff).1ᴴ)ᴴ) * (rAll.basisOutcomeProjector 0)ᴴ = _
      rw [Matrix.conjTranspose_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose]
    have hR_mat : ((S.conj (rTrash.basisOutcomeProjector 0)).conj (rRest.basisOutcomeProjector 0)).1 =
        rAll.basisOutcomeProjector 0 * S.1 * rAll.basisOutcomeProjector 0 := by
      change rRest.basisOutcomeProjector 0 * (rTrash.basisOutcomeProjector 0 * S.1 *
          (rTrash.basisOutcomeProjector 0)ᴴ) * (rRest.basisOutcomeProjector 0)ᴴ = _
      rw [hP_tr_H, hP_r_H]
      calc rRest.basisOutcomeProjector 0 * (rTrash.basisOutcomeProjector 0 * S.1 * rTrash.basisOutcomeProjector 0) *
            rRest.basisOutcomeProjector 0
          = (rRest.basisOutcomeProjector 0 * rTrash.basisOutcomeProjector 0) * S.1 *
            (rTrash.basisOutcomeProjector 0 * rRest.basisOutcomeProjector 0) := by simp only [Matrix.mul_assoc]
        _ = rAll.basisOutcomeProjector 0 * S.1 * rAll.basisOutcomeProjector 0 := by rw [← hP_tr_comm_r, ← hP_all]
    rw [hL_mat, hR_mat]
    apply matrix_ext_ket; intro γ₂
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ket_basisOutcomeProjector_zero]
    by_cases h2 : ∀ idx, γ₂ (rAll idx) = 0
    · rw [ite_eq_left h2]; funext α
      let γ₁ := basisBits n α
      have hdot_proj : ∀ (w : Fin (2 ^ n) → ℂ),
          (rAll.basisOutcomeProjector 0 *ᵥ w) α = (rAll.basisOutcomeProjector 0 *ᵥ ket γ₁) ⬝ᵥ w := fun w ↦ by
        have hα : (rAll.basisOutcomeProjector 0 *ᵥ w) α = ket γ₁ ⬝ᵥ (rAll.basisOutcomeProjector 0 *ᵥ w) := by
          simp [ket, basisState, γ₁, dotProduct, Pi.single_apply, Equiv.symm_apply_apply]
        rw [hα, dot_symm_mulVec' _ (proj_symm rAll 0)]
      rw [hdot_proj, hdot_proj, ket_basisOutcomeProjector_zero]
      by_cases h1 : ∀ idx, γ₁ (rAll idx) = 0
      · rw [ite_eq_left h1]
        have h1t : ∀ j : Fin t, γ₁ (rTrash j) = 0 := fun j ↦ by
          simpa [rAll, QRegister.concat_apply_left] using h1 (Fin.castAdd b (Fin.castAdd m j))
        have h2t : ∀ j : Fin t, γ₂ (rTrash j) = 0 := fun j ↦ by
          simpa [rAll, QRegister.concat_apply_left] using h2 (Fin.castAdd b (Fin.castAdd m j))
        rw [hS_mat, herm_conj_sum _ _, dot_list_sum_mulVec, List.map_map, List.map_map]
        have hvec_eq : ∀ (γ : BitAssignment n), (∀ j : Fin t, γ (rTrash j) = 0) →
            ∀ (bs : List Bool), bs.length = t →
              ((rKeep.embedUnitary (D_op bs)).1 * xResetKrausList (List.ofFn rTrash.wires) bs *
                (rKT.embedUnitary U_prep).1) *ᵥ ket γ =
              (√(1 / 2 : ℝ) : ℂ) ^ t • ((rKeep.embedUnitary U_eff).1 *ᵥ ket γ) := fun γ hγz bs hbs ↦ by
          rw [← Matrix.mulVec_mulVec, embedUnitary_mulVec_ket, embedUnitary_mulVec_ket]
          have harg : (fun i : Fin (k + t) ↦ γ (rKT i)) = Fin.addCases (fun i ↦ γ (rKeep i)) 0 := by
            funext idx; refine Fin.addCases (fun i ↦ by simp [rKT, QRegister.concat_apply_left])
              (fun j ↦ by simp [rKT, QRegister.concat_apply_right, hγz j]) idx
          have hsum_ket : (∑ a : Fin (2 ^ (k + t)), U_prep.1 a ((basisBits (k + t)).symm (fun i ↦ γ (rKT i))) •
                ket (writeReg γ rKT (basisBits (k + t) a))) =
              ∑ κ : BitAssignment k,
                U_eff.1 ((basisBits k).symm κ) ((basisBits k).symm (fun i ↦ γ (rKeep i))) •
                ket (writeReg γ rKT (Fin.addCases κ (fTrash κ))) := by
            rw [harg]
            have hval : ∀ a, U_prep.1 a ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) 0)) =
                ∑ κ : BitAssignment k,
                  if basisBits (k + t) a = Fin.addCases κ (fTrash κ) then
                    U_eff.1 ((basisBits k).symm κ) ((basisBits k).symm (fun i ↦ γ (rKeep i)))
                  else 0 := fun a ↦ by
              have h := congrFun (haction_zero (fun i ↦ γ (rKeep i))) a
              have hL : (U_prep.1 *ᵥ ket (Fin.addCases (fun i ↦ γ (rKeep i)) 0)) a =
                  U_prep.1 a ((basisBits (k + t)).symm (Fin.addCases (fun i ↦ γ (rKeep i)) 0)) := by
                simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
              rw [← hL, h, Finset.sum_apply]
              exact Finset.sum_congr rfl fun κ _ ↦ by
                by_cases ha : basisBits (k + t) a = Fin.addCases κ (fTrash κ)
                · rw [ite_eq_left ha]; simp [ket, basisState, Pi.single_apply, Equiv.eq_symm_apply, ha]
                · rw [if_neg ha]; simp [ket, basisState, Pi.single_apply, Equiv.eq_symm_apply, ha]
            conv_lhs => arg 2; ext a; rw [hval a, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            rw [Finset.sum_eq_single ((basisBits (k + t)).symm (Fin.addCases κ (fTrash κ)))]
            · simp []
            · intro a _ ha; rw [ite_eq_right (fun heq ↦ ha (by rw [← heq]; simp [])), zero_smul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_ket, Matrix.mulVec_sum, Finset.smul_sum]
          have hsum_eff : (∑ a : Fin (2 ^ k), U_eff.1 a (localIdx rKeep γ) •
                ket (writeReg γ rKeep (basisBits k a))) =
              ∑ κ : BitAssignment k,
                U_eff.1 ((basisBits k).symm κ) ((basisBits k).symm (fun i ↦ γ (rKeep i))) •
                ket (writeReg γ rKeep κ) :=
            (Equiv.sum_comp ((basisBits k).symm) fun a ↦
              U_eff.1 a (localIdx rKeep γ) •
                ket (writeReg γ rKeep (basisBits k a))).symm.trans
              (Finset.sum_congr rfl fun κ _ ↦ by simp [localIdx])
          rw [← Finset.smul_sum, hsum_eff, Finset.smul_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          rw [Matrix.mulVec_smul, smul_comm]; congr 1
          let βκ := writeReg γ rKT (Fin.addCases κ (fTrash κ))
          have hκ_keep : (fun i : Fin k ↦ βκ (rKeep i)) = κ := by
            funext i; dsimp only [βκ]
            rw [show rKeep i = rKT (Fin.castAdd t i) from (QRegister.concat_apply_left ..).symm,
              writeReg_apply_reg, Fin.addCases_left]
          have hκ_trash : ∀ j : Fin t, βκ (rTrash j) = 0 + fTrash (fun i ↦ βκ (rKeep i)) j := fun j ↦ by
            rw [hκ_keep, zero_add]; dsimp only [βκ]
            rw [show rTrash j = rKT (Fin.natAdd k j) from (QRegister.concat_apply_right ..).symm,
              writeReg_apply_reg, Fin.addCases_right]
          rw [dku_delta_ket_action rKeep rTrash h_kt fTrash bs hbs βκ 0 hκ_trash]
          have he0 : (∑ j : Fin t, if bs.getD j.val false && (0 : BitAssignment t) j == 1 then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp
          rw [he0, pow_zero, mul_one]; congr 2; funext w; rw [foldl_upd_zero_eq]
          by_cases hwt : w ∈ Set.range rTrash.wires
          · rcases hwt with ⟨j, rfl⟩
            rw [ite_eq_left (List.mem_ofFn.mpr ⟨j, rfl⟩),
              writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact h_kt.ne i j hi), hγz j]
          · rw [ite_eq_right (by intro h; rcases List.mem_ofFn.mp h with ⟨j, hj⟩; exact hwt ⟨j, hj⟩)]
            by_cases hwk : w ∈ Set.range rKeep.wires
            · rcases hwk with ⟨i, rfl⟩; dsimp only [βκ]
              rw [show rKeep i = rKT (Fin.castAdd t i) from (QRegister.concat_apply_left ..).symm,
                writeReg_apply_reg, Fin.addCases_left,
                show rKT (Fin.castAdd t i) = rKeep i from QRegister.concat_apply_left ..,
                writeReg_apply_reg]
            · dsimp only [βκ]
              rw [writeReg_apply_of_not_mem _ _ _ _ (by
                  rintro ⟨idx, hidx⟩
                  exact Fin.addCases (fun i h ↦ hwk ⟨i, (QRegister.concat_apply_left ..).symm.trans h⟩)
                    (fun j h ↦ hwt ⟨j, (QRegister.concat_apply_right ..).symm.trans h⟩) idx hidx),
                writeReg_apply_of_not_mem _ _ _ _ hwk]
        have hterm : ∀ bs ∈ allBoolLists (List.ofFn rTrash.wires).length,
            ket γ₁ ⬝ᵥ (((rKT.embedUnitary U_prep).1ᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
              (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * (rKT.embedUnitary U_prep).1) *ᵥ ket γ₂) =
            (√(1 / 2 : ℝ) : ℂ) ^ (2 * t) *
              (ket γ₁ ⬝ᵥ (((rKeep.embedUnitary U_eff).1ᴴ * (Θ' default).1.1 * (rKeep.embedUnitary U_eff).1) *ᵥ ket γ₂)) := by
          intro bs hbs_mem
          have hbs : bs.length = t := by simpa [List.length_ofFn] using length_mem_allBoolLists hbs_mem
          let A := (rKeep.embedUnitary (D_op bs)).1 * xResetKrausList (List.ofFn rTrash.wires) bs *
            (rKT.embedUnitary U_prep).1
          have hmat : (rKT.embedUnitary U_prep).1ᴴ * (((Θ'.qAssign (rKeep.embedUnitary (D_op bs))) default).1.conj
              (xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ).1 * (rKT.embedUnitary U_prep).1 =
              Aᴴ * (Θ' default).1.1 * A := by
            change (rKT.embedUnitary U_prep).1ᴴ *
                ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ *
                  ((rKeep.embedUnitary (D_op bs)).1ᴴ * (Θ' default).1.1 * ((rKeep.embedUnitary (D_op bs)).1ᴴ)ᴴ) *
                  ((xResetKrausList (List.ofFn rTrash.wires) bs)ᴴ)ᴴ) *
                (rKT.embedUnitary U_prep).1 = Aᴴ * (Θ' default).1.1 * A
            simp only [Matrix.conjTranspose_conjTranspose, A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dot_conj_mulVec' A (Θ' default).1.1 (ket γ₁) (ket γ₂) (ket_dot_real' γ₁),
            hvec_eq γ₁ h1t bs hbs, hvec_eq γ₂ h2t bs hbs,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dot_conj_mulVec' (rKeep.embedUnitary U_eff).1 (Θ' default).1.1 (ket γ₁) (ket γ₂) (ket_dot_real' γ₁)]
          simp only [star_smul, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul,
            show star ((√(1 / 2 : ℝ) : ℂ) ^ t) = (√(1 / 2 : ℝ) : ℂ) ^ t by simp [star_pow]]
          rw [← mul_assoc, show (√(1 / 2 : ℝ) : ℂ) ^ t * (√(1 / 2 : ℝ) : ℂ) ^ t =
            (√(1 / 2 : ℝ) : ℂ) ^ (2 * t) by rw [← pow_add, ← two_mul]]
        simp only [Function.comp_def]
        rw [List.map_congr_left hterm, List.map_const', List.sum_replicate, nsmul_eq_mul,
          List.length_ofFn, show ((allBoolLists t).length : ℂ) = (2 ^ t : ℂ) by exact_mod_cast len_allBoolLists t,
          ← mul_assoc]
        have hcoeff : (2 ^ t : ℂ) * (√(1 / 2 : ℝ) : ℂ) ^ (2 * t) = 1 := by
          rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          push_cast; rw [← mul_pow]; norm_num
        rw [hcoeff, one_mul]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · rw [ite_eq_right h1, zero_dotProduct, zero_dotProduct]
    · rw [ite_eq_right h2, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  intro σ
  have hΘ'_si : StoreIndep Θ' :=
    (show StoreIndep (fun _ : Store Var ↦ M) from fun _ _ ↦ rfl).restrictToZeroAncilla rAll
  have hσ_eq : ((Θ'.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll σ).1 =
      ((Θ'.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll default).1 :=
    congrArg Subtype.val (((hΘ'_si.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll) σ default)
  have hσ_r : ((M_mid_cq.qAssign (rKT.embedUnitary U_prep)).restrictToZeroAncilla rRest σ).1 =
      S.conj (rRest.basisOutcomeProjector 0) := rfl
  change ((Θ'.qAssign (rKeep.embedUnitary U_eff)).restrictToZeroAncilla rAll σ).1 ≤
    ((M_mid_cq.qAssign (rKT.embedUnitary U_prep)).restrictToZeroAncilla rRest σ).1
  rw [hσ_eq, hLHS_eq, hσ_r]
  exact herm_conj_mono' (rRest.basisOutcomeProjector 0) hS_block

/-- Exact catalytic X-measurement uncomputation of `rTrash` after ANY catalytic subroutine
`U_prep` that maps `|γ, δ⟩ ↦ ∑_κ c(γ, δ, κ) |κ, δ ⊕ fTrash(κ)⟩` (with `c(γ, 0, κ) = U_eff_{κ,γ}`).
Works for non-permutation unitaries (e.g. streamed Angle-QROM + catalytic Givens rotations)! -/
theorem RealizesCatalyticSubroutine.ofMeasureBatchClean {Var : Type} [DecidableEq Var]
    {n k t m b : ℕ} (v : Var)
    (rKeep : QRegister k n) (rTrash : QRegister t n)
    (rScr : QRegister m n) (rCat : QRegister b n)
    (h_kt : rKeep.DisjointWires rTrash)
    (h_sc : rScr.DisjointWires rCat)
    (h_k_sc : rKeep.DisjointWires (rScr.concat rCat h_sc))
    (h_t_sc : rTrash.DisjointWires (rScr.concat rCat h_sc))
    (U_prep : Unitary (2 ^ (k + t)))
    (U_eff : Unitary (2 ^ k))
    (fTrash : BitAssignment k → BitAssignment t)
    (haction_delta : ∀ (γ : BitAssignment k) (δ : BitAssignment t),
      ∃ c : BitAssignment k → ℂ,
        (U_prep.1 *ᵥ ket (Fin.addCases γ δ)) =
          ∑ κ : BitAssignment k, c κ • ket (Fin.addCases κ (fun j ↦ δ j + fTrash κ j)))
    (haction_zero : ∀ (γ : BitAssignment k),
      (U_prep.1 *ᵥ ket (Fin.addCases γ 0)) =
        ∑ κ : BitAssignment k,
          (U_eff.1 ((basisBits k).symm κ) ((basisBits k).symm γ)) • ket (Fin.addCases κ (fTrash κ)))
    {P_prep : QProg Var (2 ^ n)}
    (hprep : RealizesCatalyticSubroutine (rKeep.concat rTrash h_kt) rScr rCat h_sc
      (disjoint_concat_left h_kt h_k_sc h_t_sc) U_prep P_prep)
    {cont : List Bool → DynamicCircuit Var n}
    (hcont_si : ∀ bs : List Bool, bs.length = t → ∀ (Θ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep Θ → StoreIndep (wp (cont bs).compile Θ))
    (hcont : ∀ bs : List Bool, bs.length = t →
      CleanSim rKeep (rTrash.concat rScr
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)))
        (signDiagUnitary (fun γ ↦
          (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && fTrash γ j == 1 then 1 else 0))
          (fun _ ↦ neg_one_pow_eq_or ℂ _))
        (cont bs)) :
    let h_ts : rTrash.DisjointWires rScr := by
      rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_t_sc.ne i (Fin.castAdd b j)
    let h_tsc_c : (rTrash.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_t_sc.ne i (Fin.natAdd m j)) h_sc
    let h_k_tsc : rKeep.DisjointWires (rTrash.concat rScr h_ts) :=
      disjoint_concat_right h_ts h_kt
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_left] using h_k_sc.ne i (Fin.castAdd b j))
    RealizesCatalyticSubroutine rKeep (rTrash.concat rScr h_ts) rCat h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (by rw [QRegister.disjoint_iff]; intro i j; simpa [QRegister.concat_apply_right] using h_k_sc.ne i (Fin.natAdd m j)))
      U_eff
      (.qSeq P_prep (measureBatch v (List.ofFn rTrash.wires) [] cont).compile) := by
  intro h_ts h_tsc_c h_k_tsc
  dsimp only [RealizesCatalyticSubroutine, RealizesCleanSubroutine, Triple]
  intro V hV M Δ
  rcases dku_mid_noV_def v rKeep rTrash rScr rCat h_kt h_sc h_k_sc h_t_sc fTrash cont hcont_si hcont V M
    with ⟨M_mid, hM_mid, _, hmid_le⟩
  have hpre_le := dku_S_pre_le rKeep rTrash rScr rCat h_kt h_sc h_k_sc h_t_sc
    U_prep U_eff fTrash haction_delta haction_zero M M_mid hM_mid
  have hmid := hprep V hV M_mid Δ
  have hinv_e : (rCat.embedUnitary V)⁻¹ = rCat.embedUnitary V⁻¹ := by
    apply Subtype.ext
    have h1 : (rCat.embedUnitary V).1 * (rCat.embedUnitary V⁻¹).1 = 1 := by
      change (rCat.embedUnitary V * rCat.embedUnitary V⁻¹).1 = 1
      rw [← QRegister.embedUnitary_mul, mul_inv_cancel]
      exact congrArg Subtype.val (show rCat.embedUnitary 1 = 1 from Subtype.ext (QRegister.embedMatrix_one _))
    have h2 : ((rCat.embedUnitary V)⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
      change ((rCat.embedUnitary V)⁻¹ * rCat.embedUnitary V).1 = 1; rw [inv_mul_cancel]; rfl
    calc ((rCat.embedUnitary V)⁻¹).1
        = ((rCat.embedUnitary V)⁻¹).1 * ((rCat.embedUnitary V).1 * (rCat.embedUnitary V⁻¹).1) := by rw [h1, Matrix.mul_one]
      _ = (((rCat.embedUnitary V)⁻¹).1 * (rCat.embedUnitary V).1) * (rCat.embedUnitary V⁻¹).1 := by rw [Matrix.mul_assoc]
      _ = (rCat.embedUnitary V⁻¹).1 := by rw [h2, Matrix.one_mul]
  rw [← hinv_e] at hmid hmid_le ⊢
  have hmid_eq :
      CQAssertion.restrictToZeroAncilla
        (CQAssertion.qAssign ((rKeep.concat rTrash h_kt).embedUnitary U_prep)
          (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_mid) (rScr.concat rCat h_sc)))
        (rScr.concat rCat h_sc) =
      CQAssertion.restrictToZeroAncilla
        (CQAssertion.qAssign ((rKeep.concat rTrash h_kt).embedUnitary U_prep)
          (fun _ : Store Var ↦ M_mid))
        (rScr.concat rCat h_sc) := by
    let rR := rScr.concat rCat h_sc
    let rKT := rKeep.concat rTrash h_kt
    have hcm : (rKT.embedUnitary U_prep).1 * rR.basisOutcomeProjector 0 =
        rR.basisOutcomeProjector 0 * (rKT.embedUnitary U_prep).1 :=
      QRegister.embedMatrix_comm_of_disjoint rKT rR (disjoint_concat_left h_kt h_k_sc h_t_sc) U_prep.1 (compProj 0)
    have hcmH : rR.basisOutcomeProjector 0 * (rKT.embedUnitary U_prep).1ᴴ =
        (rKT.embedUnitary U_prep).1ᴴ * rR.basisOutcomeProjector 0 := by
      have := congrArg Matrix.conjTranspose hcm
      simpa [Matrix.conjTranspose_mul, QRegister.basisOutcomeProjector_conjTranspose] using this
    have hsq : rR.basisOutcomeProjector 0 * rR.basisOutcomeProjector 0 = rR.basisOutcomeProjector 0 :=
      QRegister.basisOutcomeProjector_mul_self rR 0
    funext σ; apply Subtype.ext; apply Subtype.ext
    change rR.basisOutcomeProjector 0 * ((rKT.embedUnitary U_prep).1ᴴ *
        (rR.basisOutcomeProjector 0 * M_mid.1.1 * (rR.basisOutcomeProjector 0)ᴴ) *
        ((rKT.embedUnitary U_prep).1ᴴ)ᴴ) * (rR.basisOutcomeProjector 0)ᴴ =
      rR.basisOutcomeProjector 0 * ((rKT.embedUnitary U_prep).1ᴴ *
        M_mid.1.1 * ((rKT.embedUnitary U_prep).1ᴴ)ᴴ) * (rR.basisOutcomeProjector 0)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, QRegister.basisOutcomeProjector_conjTranspose]
    calc rR.basisOutcomeProjector 0 * ((rKT.embedUnitary U_prep).1ᴴ *
            (rR.basisOutcomeProjector 0 * M_mid.1.1 * rR.basisOutcomeProjector 0) *
            (rKT.embedUnitary U_prep).1) * rR.basisOutcomeProjector 0
        = (rR.basisOutcomeProjector 0 * (rKT.embedUnitary U_prep).1ᴴ) *
            (rR.basisOutcomeProjector 0 * M_mid.1.1 * rR.basisOutcomeProjector 0) *
            ((rKT.embedUnitary U_prep).1 * rR.basisOutcomeProjector 0) := by simp only [Matrix.mul_assoc]
      _ = (rKT.embedUnitary U_prep).1ᴴ *
            ((rR.basisOutcomeProjector 0 * rR.basisOutcomeProjector 0) * M_mid.1.1 *
              (rR.basisOutcomeProjector 0 * rR.basisOutcomeProjector 0)) *
            (rKT.embedUnitary U_prep).1 := by rw [hcmH, hcm]; simp only [Matrix.mul_assoc]
      _ = (rKT.embedUnitary U_prep).1ᴴ *
            (rR.basisOutcomeProjector 0 * M_mid.1.1 * rR.basisOutcomeProjector 0) *
            (rKT.embedUnitary U_prep).1 := by rw [hsq]
      _ = rR.basisOutcomeProjector 0 * ((rKT.embedUnitary U_prep).1ᴴ * M_mid.1.1 *
            (rKT.embedUnitary U_prep).1) * rR.basisOutcomeProjector 0 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (rKT.embedUnitary U_prep).1ᴴ (rR.basisOutcomeProjector 0),
            ← hcmH, hcm]
          simp only [Matrix.mul_assoc]
  rw [hmid_eq] at hmid
  exact finish_cat_mb (rCat.embedUnitary V) P_prep
    (measureBatch v (List.ofFn rTrash.wires) [] cont).compile
    (CQAssertion.restrictToZeroAncilla
      (CQAssertion.qAssign (rKeep.embedUnitary U_eff)
        (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M)
          ((rTrash.concat rScr h_ts).concat rCat h_tsc_c)))
      ((rTrash.concat rScr h_ts).concat rCat h_tsc_c))
    (CQAssertion.restrictToZeroAncilla
      (CQAssertion.qAssign ((rKeep.concat rTrash h_kt).embedUnitary U_prep)
        (fun _ : Store Var ↦ M_mid))
      (rScr.concat rCat h_sc))
    (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M_mid) (rScr.concat rCat h_sc))
    (CQAssertion.restrictToZeroAncilla (fun _ : Store Var ↦ M)
      ((rTrash.concat rScr h_ts).concat rCat h_tsc_c))
    Δ hpre_le hmid hmid_le

end QuantumComputation.THC
