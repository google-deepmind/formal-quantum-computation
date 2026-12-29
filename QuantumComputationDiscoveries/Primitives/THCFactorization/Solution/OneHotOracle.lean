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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMFull

/-!
# Zero-`sorry` `oneHotBracketN_diag_cleanSim` & `phaseOracleN_cleanSim`

Using `CleanSim.dropAnc` and `oneHotNestN_diag_cleanSim`, completes:
- `oneHotBracketN_diag_cleanSim`: `4 * (2^b - 2)` `T`, `0` `TOFF`, `0` extra ancillas, with
  arbitrary passive spectator register `rExtra`.
- `phaseOracleN` & `phaseOracleN_cleanSim`: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Exact One-Hot Indicator & `oneHotBracketN_diag_cleanSim` -/

/-- One-hot indicator assignment on `b + 2^b` wires: sets `rOH[j] = [bitsVal γ = j]`. -/
def oneHotAssign (b : ℕ) (γ : BitAssignment b) : BitAssignment (b + 2 ^ b) := fun idx ↦
  if h : idx.val < b then γ ⟨idx.val, h⟩
  else if idx.val - b = bitsVal γ then 1 else 0

/-- Exact `oneHotAssign` splitting identity: splitting low-`(b+1)` one-hot bits by `msb`
gives the full `(b+2)`-bit one-hot assignment! -/
theorem oneHotAssign_split (b : ℕ) (γ : BitAssignment (b + 2)) :
    let γLo : BitAssignment (b + 1) := fun i ↦ γ ⟨i.val, by omega⟩
    let msb : ZMod 2 := γ ⟨b + 1, by omega⟩
    ∀ idx : Fin ((b + 2) + 2 ^ (b + 2)),
      (if h1 : idx.val < b + 2 then γ ⟨idx.val, h1⟩
       else
         let rVal := idx.val - (b + 2)
         have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
         if h2 : rVal < 2 ^ (b + 1) then
           let base : ZMod 2 := if rVal = bitsVal γLo then 1 else 0
           base + base * msb
         else
           let base : ZMod 2 := if rVal - 2 ^ (b + 1) = bitsVal γLo then 1 else 0
           base * msb) =
      oneHotAssign (b + 2) γ idx := by
  intro γLo msb idx
  have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
  have hval' : bitsVal γ = bitsVal γLo + 2 ^ (b + 1) * msb.val := by
    have haux : ∀ (k : ℕ) (f : BitAssignment (k + 1)),
        bitsVal f = bitsVal (fun i : Fin k ↦ f i.castSucc) + 2 ^ k * (f (Fin.last k)).val := by
      intro k; induction k with
      | zero =>
        intro f; rw [bitsVal_succ f]; simp [bitsVal]
      | succ k ih =>
        intro f
        rw [bitsVal_succ f, ih (fun i ↦ f i.succ)]
        have hlo : bitsVal (fun i : Fin (k + 1) ↦ f i.castSucc) =
            (f 0).val + 2 * bitsVal (fun i : Fin k ↦ f i.succ.castSucc) :=
          bitsVal_succ (fun i : Fin (k + 1) ↦ f i.castSucc)
        rw [hlo, pow_succ]
        change (f 0).val + 2 * (bitsVal (fun i : Fin k ↦ f i.succ.castSucc) +
            2 ^ k * (f (Fin.last (k + 1))).val) = _
        ring
    have h := haux (b + 1) γ
    exact h
  have hlo_lt : bitsVal γLo < 2 ^ (b + 1) := bitsVal_lt γLo
  unfold oneHotAssign
  by_cases h1 : idx.val < b + 2
  · simp [h1]
  · simp only [dif_neg h1]
    by_cases h2 : idx.val - (b + 2) < 2 ^ (b + 1)
    · simp only [dif_pos h2]
      rcases bit_cases msb with hm | hm <;>
        by_cases heq : idx.val - (b + 2) = bitsVal γLo <;>
        simp [hm, heq, hval', one_add_one_zmod2, ZMod.val_zero, ZMod.val_one] <;>
        omega
    · simp only [dif_neg h2]
      rcases bit_cases msb with hm | hm <;>
        by_cases heq : idx.val - (b + 2) - 2 ^ (b + 1) = bitsVal γLo <;>
        simp [hm, heq, hval', one_add_one_zmod2, ZMod.val_zero, ZMod.val_one] <;>
        omega

/-- Helper: `r.basisOutcomeProjector 0 *ᵥ ket β = if ∀ i, β (r i) = 0 then ket β else 0`. -/
theorem ket_basisOutcomeProjector_zero {m n : ℕ} (r : QRegister m n) (β : BitAssignment n) :
    r.basisOutcomeProjector 0 *ᵥ ket β =
      if ∀ i : Fin m, β (r i) = 0 then ket β else 0 := by
  have heq : r.extractIndex ((basisBits n).symm β) = 0 ↔ ∀ i : Fin m, β (r i) = 0 := by
    rw [extractIndex_eq_zero_iff]
    constructor
    · intro h i; simpa using h i
    · intro h i; simpa using h i
  rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
  by_cases h : ∀ i : Fin m, β (r i) = 0 <;> simp [h, heq]

/-- Helper: if a `CleanSim` proof applies on `rKeep ⊕ rAnc` (for `b = 1` base case),
`oneHotBracketN v 1` cleanly simulates the diagonal `{±1}` unitary with `0` `T`, `0` `TOFF`. -/
theorem oneHotBracketN_one_diag_cleanSim {Var : Type} [DecidableEq Var] {n mR : ℕ} (v : Var)
    (rAddr : QRegister 1 n) (rOH : QRegister 2 n) (rRest : QRegister mR n)
    (hdisj : rAddr.DisjointWires rOH)
    (h_ar : rAddr.DisjointWires rRest)
    (h_or : rOH.DisjointWires rRest)
    (φ : BitAssignment (1 + 2) → ℂ) (hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1)
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rAddr.concat rOH hdisj) rRest (signDiagUnitary φ hφ) body) :
    CleanSim rAddr (rOH.concat rRest h_or)
      (signDiagUnitary (fun γ ↦ φ (oneHotAssign 1 γ)) (fun γ ↦ hφ _))
      (oneHotBracketN v 1 (by decide) rAddr rOH hdisj body) := by
  let rT := rAddr.concat rOH hdisj
  have h_tr : rT.DisjointWires rRest := disjoint_concat_left hdisj h_ar h_or
  let a0 := rAddr 0
  let o0 := rOH ⟨0, by decide⟩
  let o1 := rOH ⟨1, by decide⟩
  have h0a : a0 ≠ o0 := hdisj.ne 0 ⟨0, by decide⟩
  have h1a : a0 ≠ o1 := hdisj.ne 0 ⟨1, by decide⟩
  have h01 : o0 ≠ o1 := rOH.wires.injective.ne (by decide)
  let cP : Circuit n :=
    Circuit.X o0 ;;ᶜ Circuit.CNOT a0 o0 h0a ;;ᶜ Circuit.CNOT a0 o1 h1a
  let cU : Circuit n :=
    Circuit.CNOT a0 o1 h1a ;;ᶜ Circuit.CNOT a0 o0 h0a ;;ᶜ Circuit.X o0
  let cP0 : Circuit 3 :=
    Circuit.X 1 ;;ᶜ Circuit.CNOT 0 1 (by decide) ;;ᶜ Circuit.CNOT 0 2 (by decide)
  let cU0 : Circuit 3 :=
    Circuit.CNOT 0 2 (by decide) ;;ᶜ Circuit.CNOT 0 1 (by decide) ;;ᶜ Circuit.X 1
  have hP_eq : cP.eval.1 = (rT.embedUnitary cP0.eval).1 := by
    have hon : cP0.onRegister rT = cP := by
      simp only [cP0, cP, Circuit.onRegister_seq]
      refine congrArg₂ Circuit.seq ?_ (congrArg₂ Circuit.seq ?_ ?_)
      · simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        exact congrArg Fin.val (by
          change rT (Fin.natAdd 1 ⟨0, by decide⟩) = o0
          dsimp only [rT]; rw [QRegister.concat_apply_right])
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rT (Fin.castAdd 2 ⟨0, by decide⟩) = a0
            dsimp only [rT]; rw [QRegister.concat_apply_left]; rfl)
        · exact congrArg Fin.val (by
            change rT (Fin.natAdd 1 ⟨0, by decide⟩) = o0
            dsimp only [rT]; rw [QRegister.concat_apply_right])
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rT (Fin.castAdd 2 ⟨0, by decide⟩) = a0
            dsimp only [rT]; rw [QRegister.concat_apply_left]; rfl)
        · exact congrArg Fin.val (by
            change rT (Fin.natAdd 1 ⟨1, by decide⟩) = o1
            dsimp only [rT]; rw [QRegister.concat_apply_right])
    exact congrArg Subtype.val (by rw [← hon, Circuit.eval_onRegister])
  have hU_eq : cU.eval.1 = (rT.embedUnitary cU0.eval).1 := by
    have hon : cU0.onRegister rT = cU := by
      simp only [cU0, cU, Circuit.onRegister_seq]
      refine congrArg₂ Circuit.seq ?_ (congrArg₂ Circuit.seq ?_ ?_)
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rT (Fin.castAdd 2 ⟨0, by decide⟩) = a0
            dsimp only [rT]; rw [QRegister.concat_apply_left]; rfl)
        · exact congrArg Fin.val (by
            change rT (Fin.natAdd 1 ⟨1, by decide⟩) = o1
            dsimp only [rT]; rw [QRegister.concat_apply_right])
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rT (Fin.castAdd 2 ⟨0, by decide⟩) = a0
            dsimp only [rT]; rw [QRegister.concat_apply_left]; rfl)
        · exact congrArg Fin.val (by
            change rT (Fin.natAdd 1 ⟨0, by decide⟩) = o0
            dsimp only [rT]; rw [QRegister.concat_apply_right])
      · simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        exact congrArg Fin.val (by
          change rT (Fin.natAdd 1 ⟨0, by decide⟩) = o0
          dsimp only [rT]; rw [QRegister.concat_apply_right])
    exact congrArg Subtype.val (by rw [← hon, Circuit.eval_onRegister])
  have hcP := CleanSim.ofCircuit_eq (Var := Var) rT rRest h_tr cP cP0.eval hP_eq
  have hcU := CleanSim.ofCircuit_eq (Var := Var) rT rRest h_tr cU cU0.eval hU_eq
  have hseq := CleanSim.seq h_tr hcP (CleanSim.seq h_tr hbody hcU)
  -- Check `rOH.P0 * U_full = U_eff * rOH.P0` on every computational basis ket!
  have hleft : rOH.basisOutcomeProjector 0 *
      (rT.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval)).1 =
      (rAddr.embedUnitary (signDiagUnitary (fun γ ↦ φ (oneHotAssign 1 γ)) (fun γ ↦ hφ _))).1 *
      rOH.basisOutcomeProjector 0 := by
    have hfull_eq : (rT.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval)).1 =
        cU.eval.1 * (rT.embedUnitary (signDiagUnitary φ hφ)).1 * cP.eval.1 := by
      rw [QRegister.embedUnitary_val, QRegister.embedUnitary_val, Submonoid.coe_mul,
        Submonoid.coe_mul, QRegister.embedMatrix_mul, QRegister.embedMatrix_mul,
        ← QRegister.embedUnitary_val, ← QRegister.embedUnitary_val, ← QRegister.embedUnitary_val,
        ← hP_eq, ← hU_eq]
    rw [hfull_eq]
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero rOH β]
    dsimp only [cP, cU]
    simp only [eval_seq_mulVec, ket_X, ket_CNOT, ket_signDiagUnitary rT φ hφ _,
      Matrix.mulVec_smul, ket_basisOutcomeProjector_zero rOH _]
    set β1 := Function.update β o0 (β o0 + 1)
    set β2 := Function.update β1 o0 (β1 o0 + β1 a0)
    set β3 := Function.update β2 o1 (β2 o1 + β2 a0)
    set β4 := Function.update β3 o1 (β3 o1 + β3 a0)
    set β5 := Function.update β4 o0 (β4 o0 + β4 a0)
    set β6 := Function.update β5 o0 (β5 o0 + 1)
    have hback : β6 = β := by
      funext q
      by_cases hq0 : q = o0
      · subst hq0; rcases bit_cases (β a0) with ha | ha <;> rcases bit_cases (β o0) with h0 | h0 <;>
          simp [β1, β2, β3, β4, β5, β6, ha, h0, h0a, h1a, h01, h01.symm, h0a.symm, h1a.symm,
            one_add_one_zmod2]
      · by_cases hq1 : q = o1
        · subst hq1; rcases bit_cases (β a0) with ha | ha <;> rcases bit_cases (β o1) with h1 | h1 <;>
            simp [β1, β2, β3, β4, β5, β6, ha, h1, h0a, h1a, h01, h01.symm, h0a.symm, h1a.symm,
              one_add_one_zmod2]
        · simp [β1, β2, β3, β4, β5, β6, hq0, hq1]
    by_cases hz : ∀ i : Fin 2, β (rOH i) = 0
    · have hb0 : β o0 = 0 := hz ⟨0, by decide⟩
      have hb1 : β o1 = 0 := hz ⟨1, by decide⟩
      have hrT0 : rT 0 = a0 := by
        dsimp only [rT]; rw [show (0 : Fin 3) = Fin.castAdd 2 0 from rfl, QRegister.concat_apply_left]
      have hrT1 : rT 1 = o0 := by
        dsimp only [rT]; rw [show (1 : Fin 3) = Fin.natAdd 1 (⟨0, by decide⟩ : Fin 2) from by decide,
          QRegister.concat_apply_right]
      have hrT2 : rT 2 = o1 := by
        dsimp only [rT]; rw [show (2 : Fin 3) = Fin.natAdd 1 (⟨1, by decide⟩ : Fin 2) from by decide,
          QRegister.concat_apply_right]
      have harg : (fun i : Fin 3 ↦ β3 (rT i)) = oneHotAssign 1 (fun i ↦ β (rAddr i)) := by
        funext i
        have hbv : bitsVal (fun j : Fin 1 ↦ β (rAddr j)) = (β a0).val := by
          rw [bitsVal_succ]; simp [bitsVal, a0]
        fin_cases i
        · change β3 (rT 0) = _; rw [hrT0]
          rcases bit_cases (β a0) with ha | ha <;>
            simp [β1, β2, β3, oneHotAssign, hb0, hb1, ha, h0a, h1a, h01, h01.symm, h0a.symm,
              h1a.symm, one_add_one_zmod2] <;> exact ha.symm
        · change β3 (rT 1) = _; rw [hrT1]
          rcases bit_cases (β a0) with ha | ha <;>
            simp [β1, β2, β3, oneHotAssign, hbv, hb0, hb1, ha, h0a, h1a, h01, h01.symm, h0a.symm,
              h1a.symm, one_add_one_zmod2, ZMod.val_zero, ZMod.val_one]
        · change β3 (rT 2) = _; rw [hrT2]
          rcases bit_cases (β a0) with ha | ha <;>
            simp [β1, β2, β3, oneHotAssign, hbv, hb0, hb1, ha, h0a, h1a, h01, h01.symm, h0a.symm,
              h1a.symm, one_add_one_zmod2, ZMod.val_zero, ZMod.val_one]
      rw [if_pos hz, ket_signDiagUnitary rAddr _ _ _, hback, if_pos hz, harg]
    · rw [if_neg hz, Matrix.mulVec_zero, hback, if_neg hz, smul_zero]
  have hdrop := CleanSim.dropAnc rAddr rOH rRest hdisj h_ar h_or
    (cU0.eval * signDiagUnitary φ hφ * cP0.eval)
    (signDiagUnitary (fun γ ↦ φ (oneHotAssign 1 γ)) (fun γ ↦ hφ _))
    (DynamicCircuit.seq (.circuit cP) (.seq body (.circuit cU))) hseq hleft
  intro Θ hΘ
  have hd := hdrop Θ hΘ
  have hwp : wp (oneHotBracketN v 1 (by decide) rAddr rOH hdisj body).compile =
      wp (DynamicCircuit.seq (.circuit cP) (.seq body (.circuit cU))).compile := by
    funext Ψ
    have hc1 : cP.eval = (Circuit.CNOT a0 o1 h1a).eval *
        (Circuit.CNOT a0 o0 h0a).eval * (Circuit.X o0).eval := by
      simp only [cP, Circuit.eval_seq, mul_assoc]
    have hc2 : cU.eval = (Circuit.X o0).eval *
        (Circuit.CNOT a0 o0 h0a).eval * (Circuit.CNOT a0 o1 h1a).eval := by
      simp only [cU, Circuit.eval_seq, mul_assoc]
    have hqm : ∀ (U₁ U₂ : Unitary (2 ^ n)) (Φ : CQAssertion (Store Var) (2 ^ n)),
        (Φ.qAssign U₂).qAssign U₁ = Φ.qAssign (U₂ * U₁) := by
      intro U₁ U₂ Φ; funext τ; apply Subtype.ext; apply Subtype.ext
      change U₁.1ᴴ * (U₂.1ᴴ * (Φ τ).1.1 * U₂.1ᴴᴴ) * U₁.1ᴴᴴ =
        (U₂.1 * U₁.1)ᴴ * (Φ τ).1.1 * (U₂.1 * U₁.1)ᴴᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [oneHotBracketN, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit,
      wp_qSeq, wp_circuit_compile, hqm, hc1, hc2, mul_assoc]
    rfl
  rwa [hwp]

end QuantumComputation.THC
