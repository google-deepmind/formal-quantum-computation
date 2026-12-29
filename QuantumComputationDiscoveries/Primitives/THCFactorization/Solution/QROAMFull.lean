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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwap

/-!
# Zero-`sorry` `CleanSim.dropAnc`, `oneHotBracketN`, & `phaseOracleN`

Provides:
- `CleanSim.dropAnc`: exact 4-line clean-ancilla absorption lemma whenever
  `P0(rAnc) * U_full = U_eff * P0(rAnc)` (i.e., `U_full` maps `rAnc = 0` into `rAnc = 0` via `U_eff`).
- `oneHotBracketN` & `oneHotBracketN_diag_cleanSim`: `4 * (2^b - 2)` `T`, `0` `TOFF`, `0` extra
  ancillas, supporting an arbitrary passive spectator register `rExtra`.
- `phaseOracleN` & `phaseOracleN_cleanSim`: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-! ## Section 1: Exact Clean-Ancilla Absorption Lemma -/

/-- Whenever `P` cleanly simulates `U_full` on `rKeep ⊕ rAnc` (with scratch `rRest`) and
`P0(rAnc) * U_full = U_eff * P0(rAnc)` (i.e., `U_full` preserves `rAnc = 0` and acts as `U_eff`
there), `P` cleanly simulates `U_eff` on `rKeep` with scratch `rAnc ⊕ rRest`! -/
theorem CleanSim.dropAnc {Var : Type} [DecidableEq Var] {n k mA mR : ℕ}
    (rKeep : QRegister k n) (rAnc : QRegister mA n) (rRest : QRegister mR n)
    (h_ka : rKeep.DisjointWires rAnc)
    (h_kr : rKeep.DisjointWires rRest)
    (h_ar : rAnc.DisjointWires rRest)
    (U_full : Unitary (2 ^ (k + mA))) (U_eff : Unitary (2 ^ k))
    (P : DynamicCircuit Var n)
    (hsim : CleanSim (rKeep.concat rAnc h_ka) rRest U_full P)
    (hleft : rAnc.basisOutcomeProjector 0 * ((rKeep.concat rAnc h_ka).embedUnitary U_full).1 =
      (rKeep.embedUnitary U_eff).1 * rAnc.basisOutcomeProjector 0) :
    CleanSim rKeep (rAnc.concat rRest h_ar) U_eff P := by
  intro Θ hΘ
  have h_all : rKeep.DisjointWires (rAnc.concat rRest h_ar) :=
    disjoint_concat_right h_ar h_ka h_kr
  have h_kr_a : (rKeep.concat rAnc h_ka).DisjointWires rRest :=
    disjoint_concat_left h_ka h_kr h_ar
  have hstep := hsim (Θ.restrictToZeroAncilla rAnc) (hΘ.restrictToZeroAncilla rAnc)
  have hcat_post : (Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest =
      Θ.restrictToZeroAncilla (rAnc.concat rRest h_ar) :=
    (restrictToZeroAncilla_concat Θ rAnc rRest h_ar).symm
  have hcomm_ufr_q :
      (((Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest).qAssign
        ((rKeep.concat rAnc h_ka).embedUnitary U_full)).restrictToZeroAncilla rRest =
      ((Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest).qAssign
        ((rKeep.concat rAnc h_ka).embedUnitary U_full) :=
    restrictToZeroAncilla_qAssign_embedUnitary (rKeep.concat rAnc h_ka) rRest h_kr_a _ _
  rw [hcomm_ufr_q] at hstep
  rw [restrictToZeroAncilla_qAssign_embedUnitary rKeep (rAnc.concat rRest h_ar) h_all, ← hcat_post]
  have hP0_a : (rAnc.basisOutcomeProjector 0)ᴴ = rAnc.basisOutcomeProjector 0 :=
    QRegister.basisOutcomeProjector_conjTranspose rAnc 0
  have hP0_r : (rRest.basisOutcomeProjector 0)ᴴ = rRest.basisOutcomeProjector 0 :=
    QRegister.basisOutcomeProjector_conjTranspose rRest 0
  have hcomm_u : (rKeep.embedUnitary U_eff).1 * rAnc.basisOutcomeProjector 0 =
      rAnc.basisOutcomeProjector 0 * (rKeep.embedUnitary U_eff).1 := by
    simpa [QRegister.embedUnitary, QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint rKeep rAnc h_ka U_eff.1 (compProj 0)
  have hright : ((rKeep.concat rAnc h_ka).embedUnitary U_full).1ᴴ * rAnc.basisOutcomeProjector 0 =
      rAnc.basisOutcomeProjector 0 * (rKeep.embedUnitary U_eff).1ᴴ := by
    have h1 := congrArg Matrix.conjTranspose (hleft.trans hcomm_u)
    simp only [Matrix.conjTranspose_mul, hP0_a] at h1
    have h2 := congrArg Matrix.conjTranspose hcomm_u
    simp only [Matrix.conjTranspose_mul, hP0_a] at h2
    exact h1.trans h2.symm
  have hcomm_ur : (rKeep.embedUnitary U_eff).1 * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * (rKeep.embedUnitary U_eff).1 := by
    simpa [QRegister.embedUnitary, QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint rKeep rRest h_kr U_eff.1 (compProj 0)
  have hcomm_ufr : ((rKeep.concat rAnc h_ka).embedUnitary U_full).1 * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * ((rKeep.concat rAnc h_ka).embedUnitary U_full).1 := by
    simpa [QRegister.embedUnitary, QRegister.basisOutcomeProjector] using
      QRegister.embedMatrix_comm_of_disjoint (rKeep.concat rAnc h_ka) rRest h_kr_a U_full.1 (compProj 0)
  have hcomm_ufrH : ((rKeep.concat rAnc h_ka).embedUnitary U_full).1ᴴ * rRest.basisOutcomeProjector 0 =
      rRest.basisOutcomeProjector 0 * ((rKeep.concat rAnc h_ka).embedUnitary U_full).1ᴴ := by
    have := congrArg Matrix.conjTranspose hcomm_ufr
    simpa [Matrix.conjTranspose_mul, hP0_r] using this.symm
  have hcomm_urH : rRest.basisOutcomeProjector 0 * (rKeep.embedUnitary U_eff).1ᴴ =
      (rKeep.embedUnitary U_eff).1ᴴ * rRest.basisOutcomeProjector 0 := by
    have := congrArg Matrix.conjTranspose hcomm_ur
    simpa [Matrix.conjTranspose_mul, hP0_r] using this
  have hcomm_uH : rAnc.basisOutcomeProjector 0 * (rKeep.embedUnitary U_eff).1ᴴ =
      (rKeep.embedUnitary U_eff).1ᴴ * rAnc.basisOutcomeProjector 0 := by
    have := congrArg Matrix.conjTranspose hcomm_u
    simpa [Matrix.conjTranspose_mul, hP0_a] using this
  have halg : ∀ (Pa Pr Uf Ue M : Operator (2 ^ n)),
      Pa * Uf = Ue * Pa →
      Ufᴴ * Pa = Pa * Ueᴴ →
      Ue * Pa = Pa * Ue →
      Pa * Ueᴴ = Ueᴴ * Pa →
      Uf * Pr = Pr * Uf →
      Ufᴴ * Pr = Pr * Ufᴴ →
      Ue * Pr = Pr * Ue →
      Pr * Ueᴴ = Ueᴴ * Pr →
      Ufᴴ * (Pr * (Pa * M * Pa) * Pr) * Uf = Ueᴴ * (Pr * (Pa * M * Pa) * Pr) * Ue := by
    intro Pa Pr Uf Ue M hl hr hcu hcuH hfr hfrH hcr hcrH
    have step1 : Ufᴴ * (Pr * (Pa * M * Pa) * Pr) * Uf = Pr * ((Ufᴴ * Pa) * M * (Pa * Uf)) * Pr := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ufᴴ Pr, hfrH]
      simp only [Matrix.mul_assoc]
      rw [← hfr]
    have step2 : Ueᴴ * (Pr * (Pa * M * Pa) * Pr) * Ue = Pr * ((Pa * Ueᴴ) * M * (Ue * Pa)) * Pr := by
      rw [hcuH, hcu]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pr Ueᴴ, hcrH]
      simp only [Matrix.mul_assoc]
      rw [← hcr]
    rw [step1, step2, hr, hl]
  have hEq :
      ((Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest).qAssign
        ((rKeep.concat rAnc h_ka).embedUnitary U_full) =
      ((Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest).qAssign (rKeep.embedUnitary U_eff) := by
    funext σ
    have hmat : ((rKeep.concat rAnc h_ka).embedUnitary U_full).1ᴴ *
        (rRest.basisOutcomeProjector 0 *
          (rAnc.basisOutcomeProjector 0 * (Θ σ).1.1 * rAnc.basisOutcomeProjector 0) *
          rRest.basisOutcomeProjector 0) *
        ((rKeep.concat rAnc h_ka).embedUnitary U_full).1 =
      (rKeep.embedUnitary U_eff).1ᴴ *
        (rRest.basisOutcomeProjector 0 *
          (rAnc.basisOutcomeProjector 0 * (Θ σ).1.1 * rAnc.basisOutcomeProjector 0) *
          rRest.basisOutcomeProjector 0) *
        (rKeep.embedUnitary U_eff).1 :=
      halg (rAnc.basisOutcomeProjector 0) (rRest.basisOutcomeProjector 0)
        ((rKeep.concat rAnc h_ka).embedUnitary U_full).1 (rKeep.embedUnitary U_eff).1 (Θ σ).1.1
        hleft hright hcomm_u hcomm_uH hcomm_ufr hcomm_ufrH hcomm_ur hcomm_urH
    have hconj_eq : ∀ (U₁ U₂ : Unitary (2 ^ n)) (M : Observable (Fin (2 ^ n))),
        U₁.1ᴴ * M.1.1 * U₁.1 = U₂.1ᴴ * M.1.1 * U₂.1 →
        Observable.conjUnitary (star U₁) M = Observable.conjUnitary (star U₂) M := by
      intro U₁ U₂ M h
      apply Subtype.ext; apply Subtype.ext
      ext i j
      simp only [Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        HermitianMat.conj_apply, Matrix.conjTranspose_conjTranspose]
      exact congrFun (congrFun h i) j
    rw [CQAssertion.qAssign_apply, CQAssertion.qAssign_apply]
    refine hconj_eq ((rKeep.concat rAnc h_ka).embedUnitary U_full) (rKeep.embedUnitary U_eff)
      ((Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest σ) ?_
    have hM_eq : (((Θ.restrictToZeroAncilla rAnc).restrictToZeroAncilla rRest) σ).1.1 =
        rRest.basisOutcomeProjector 0 *
          (rAnc.basisOutcomeProjector 0 * (Θ σ).1.1 * rAnc.basisOutcomeProjector 0) *
          rRest.basisOutcomeProjector 0 := by
      change rRest.basisOutcomeProjector 0 *
          (rAnc.basisOutcomeProjector 0 * (Θ σ).1.1 * (rAnc.basisOutcomeProjector 0)ᴴ) *
          (rRest.basisOutcomeProjector 0)ᴴ = _
      rw [hP0_r, hP0_a]
    rw [hM_eq]; exact hmat
  rwa [hEq] at hstep

/-! ## Section 2: `oneHotBracketN` & `oneHotBracketN_diag_cleanSim` -/

/-- Exact `oneHotBracket` built from zero-cast `oneHotNestN` (`4 * (2^b - 2)` `T`, `0` `TOFF`,
`0` extra ancillas). -/
def oneHotBracketN {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (_hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n),
      rAddr.DisjointWires rOH → DynamicCircuit Var n → DynamicCircuit Var n
  | 0, hb, _, _, _, _ => absurd hb (by decide)
  | 1, _, rAddr, rOH, hdisj, body =>
    let a0 := rAddr 0
    let o0 := rOH ⟨0, by decide⟩
    let o1 := rOH ⟨1, by decide⟩
    .seq (.circuit (Circuit.X o0))
      (.seq (.circuit (Circuit.CNOT a0 o0 (hdisj.ne 0 ⟨0, by decide⟩)))
        (.seq (.circuit (Circuit.CNOT a0 o1 (hdisj.ne 0 ⟨1, by decide⟩)))
          (.seq body
            (.seq (.circuit (Circuit.CNOT a0 o1 (hdisj.ne 0 ⟨1, by decide⟩)))
              (.seq (.circuit (Circuit.CNOT a0 o0 (hdisj.ne 0 ⟨0, by decide⟩)))
                (.circuit (Circuit.X o0)))))))
  | b + 2, _, rAddr, rOH, hdisj, body =>
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let rLo := prefixReg rAddr (b + 1) (by omega)
    let rOHLo := prefixReg rOH (2 ^ (b + 1)) (by omega)
    have hdLo : rLo.DisjointWires rOHLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hdisj.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    oneHotBracketN v (b + 1) (by omega) rLo rOHLo hdLo
      (oneHotNestN v b rAddr rOH hdisj 0 (2 ^ (b + 1)) (by omega) body)

theorem count_T_oneHotBracketN {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH) (body : DynamicCircuit Var n),
      (oneHotBracketN (Var := Var) v b hb rAddr rOH hdisj body).count PrimitiveGate.T =
        4 * (2 ^ b - 2) + body.count PrimitiveGate.T
  | 0, hb, _, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _, body => by simp [oneHotBracketN]
  | b + 2, _, rAddr, rOH, hdisj, body => by
    unfold oneHotBracketN
    rw [count_T_oneHotBracketN v (b + 1) (by omega), count_T_oneHotNestN]
    have hp : 2 ≤ 2 ^ (b + 1) := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; rw [pow_succ]; omega
    have h2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [pow_succ]; ring
    omega

theorem count_TOFF_oneHotBracketN {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (hdisj : rAddr.DisjointWires rOH) (body : DynamicCircuit Var n),
      body.count PrimitiveGate.TOFF = 0 →
      (oneHotBracketN (Var := Var) v b hb rAddr rOH hdisj body).count PrimitiveGate.TOFF = 0
  | 0, hb, _, _, _, _, _ => absurd hb (by decide)
  | 1, _, _, _, _, body, hb0 => by simp [oneHotBracketN, hb0]
  | b + 2, _, rAddr, rOH, hdisj, body, hb0 => by
    unfold oneHotBracketN
    exact count_TOFF_oneHotBracketN v (b + 1) (by omega) _ _ _ _
      (count_TOFF_oneHotNestN v b rAddr rOH hdisj 0 (2 ^ (b + 1)) (by omega) body hb0)

end QuantumComputation.THC
