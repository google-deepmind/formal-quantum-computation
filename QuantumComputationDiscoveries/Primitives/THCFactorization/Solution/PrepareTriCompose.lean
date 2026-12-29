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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.OneHotOracle
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareTriAction
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMFull

/-!
# Composed Upper-Triangular Decode & Pair Symmetrization (`triSymmDyn` / `triSymmInvDyn`)

1. `dropAnc_perm`: clean `CleanSim.dropAnc` specialization for `bitPermUnitary`.
2. `triStep2_cleanSim` & `triStep56_cleanSim` (0 `sorry`, exact `bitPermUnitary`).
3. Full `triTargetWidth`, `triScratchWidth`, `triSymmUnitary`, `triSymmDyn`, `triSymmInvDyn`,
   `star_triSymmUnitary`, `count_T ≤ 4*nF + 8*nS + triDecodeTCost (thcBNu M) nS + 16*bS + 8`,
   `count_TOFF = 0`, `triSymmDyn_cleanSim`, and `triSymmInvDyn_cleanSim`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Permutation Helpers & `dropAnc_perm` -/

private theorem bpu_ket'' {k : ℕ} (p : Equiv.Perm (BitAssignment k)) (γ : BitAssignment k) :
    (bitPermUnitary p).1 *ᵥ ket γ = ket (p γ) := by
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) p γ
  rw [QRegister.whole_embedUnitary] at h
  exact h.trans (congrArg ket (funext fun i ↦ writeReg_apply_reg γ (QRegister.whole k) (p γ) i))

private theorem bpu_mul'' {k : ℕ} (p q : Equiv.Perm (BitAssignment k)) :
    bitPermUnitary p * bitPermUnitary q = bitPermUnitary (p * q) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, bpu_ket'', bpu_ket'', bpu_ket'']; rfl

private theorem bpu_one'' {k : ℕ} : bitPermUnitary (1 : Equiv.Perm (BitAssignment k)) = 1 := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [bpu_ket'', OneMemClass.coe_one, Matrix.one_mulVec]; rfl

private theorem bpu_star' {k : ℕ} (p : Equiv.Perm (BitAssignment k)) :
    star (bitPermUnitary p) = bitPermUnitary p.symm := by
  have hmul : bitPermUnitary p.symm * bitPermUnitary p = 1 := by
    rw [bpu_mul'']; convert bpu_one'' (k := k) using 1
    exact congrArg bitPermUnitary (Equiv.ext fun γ ↦ p.symm_apply_apply γ)
  have h1 : star (bitPermUnitary p) * bitPermUnitary p = 1 :=
    Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary p).2.1)
  have h2 : bitPermUnitary p * star (bitPermUnitary p) = 1 :=
    Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary p).2.2)
  calc star (bitPermUnitary p)
      = 1 * star (bitPermUnitary p) := (one_mul _).symm
    _ = (bitPermUnitary p.symm * bitPermUnitary p) * star (bitPermUnitary p) := by rw [hmul]
    _ = bitPermUnitary p.symm * (bitPermUnitary p * star (bitPermUnitary p)) := mul_assoc ..
    _ = bitPermUnitary p.symm := by rw [h2, mul_one]

private theorem embedUnitary_star'' {k n : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k)) :
    star (r.embedUnitary U) = r.embedUnitary (star U) := by
  apply Subtype.ext
  change (r.embedMatrix U.1)ᴴ = r.embedMatrix (U.1ᴴ)
  exact (QRegister.embedMatrix_conjTranspose r U.1).symm

/-- `CleanSim.dropAnc` specialized to permutations: if `pFull` fixes the `rAnc = 0` subspace
in both directions and acts as `pEff` on `rKeep`, then `dropAnc` applies directly. -/
theorem CleanSim.dropAnc_perm {Var : Type} [DecidableEq Var] {n k mA mR : ℕ}
    (rKeep : QRegister k n) (rAnc : QRegister mA n) (rRest : QRegister mR n)
    (h_ka : rKeep.DisjointWires rAnc)
    (h_kr : rKeep.DisjointWires rRest)
    (h_ar : rAnc.DisjointWires rRest)
    (pFull : Equiv.Perm (BitAssignment (k + mA))) (pEff : Equiv.Perm (BitAssignment k))
    (P : DynamicCircuit Var n)
    (hsim : CleanSim (rKeep.concat rAnc h_ka) rRest (bitPermUnitary pFull) P)
    (hanc : ∀ γ, (∀ j, pFull γ (Fin.natAdd k j) = 0) ↔ (∀ j, γ (Fin.natAdd k j) = 0))
    (hact : ∀ γ, (∀ j, γ (Fin.natAdd k j) = 0) →
      ∀ i, pFull γ (Fin.castAdd mA i) = pEff (fun x ↦ γ (Fin.castAdd mA x)) i) :
    CleanSim rKeep (rAnc.concat rRest h_ar) (bitPermUnitary pEff) P := by
  refine CleanSim.dropAnc rKeep rAnc rRest h_ka h_kr h_ar
    (bitPermUnitary pFull) (bitPermUnitary pEff) P hsim ?_
  apply matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    embedUnitary_bitPermUnitary_mulVec_ket, ket_basisOutcomeProjector_zero,
    ket_basisOutcomeProjector_zero]
  set γ : BitAssignment (k + mA) := fun idx ↦ β ((rKeep.concat rAnc h_ka) idx)
  have hiff : (∀ j : Fin mA, writeReg β (rKeep.concat rAnc h_ka) (pFull γ) (rAnc j) = 0) ↔
      (∀ j : Fin mA, β (rAnc j) = 0) := by
    have h1 : ∀ j, writeReg β (rKeep.concat rAnc h_ka) (pFull γ) (rAnc j) = pFull γ (Fin.natAdd k j) :=
      fun j ↦ by
        rw [show rAnc j = (rKeep.concat rAnc h_ka) (Fin.natAdd k j) from (QRegister.concat_apply_right ..).symm,
          writeReg_apply_reg]
    have h2 : ∀ j, β (rAnc j) = γ (Fin.natAdd k j) :=
      fun j ↦ by dsimp only [γ]; rw [QRegister.concat_apply_right]
    simp_rw [h1, h2]; exact hanc γ
  by_cases h0 : ∀ j : Fin mA, β (rAnc j) = 0
  · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0, embedUnitary_bitPermUnitary_mulVec_ket]
    congr 1; funext q
    by_cases hqk : q ∈ Set.range rKeep.wires
    · rcases hqk with ⟨i, rfl⟩
      rw [show rKeep i = (rKeep.concat rAnc h_ka) (Fin.castAdd mA i) from (QRegister.concat_apply_left ..).symm,
        writeReg_apply_reg,
        show (rKeep.concat rAnc h_ka) (Fin.castAdd mA i) = rKeep i from QRegister.concat_apply_left ..,
        writeReg_apply_reg]
      exact (hact γ (fun j ↦ by dsimp only [γ]; rw [QRegister.concat_apply_right]; exact h0 j) i).trans
        (congrArg (fun f ↦ pEff f i) (funext fun x ↦ by dsimp only [γ]; rw [QRegister.concat_apply_left]))
    · rw [writeReg_apply_of_not_mem _ _ _ _ hqk]
      by_cases hqa : q ∈ Set.range rAnc.wires
      · rcases hqa with ⟨j, rfl⟩
        rw [show rAnc j = (rKeep.concat rAnc h_ka) (Fin.natAdd k j) from (QRegister.concat_apply_right ..).symm,
          writeReg_apply_reg,
          show (rKeep.concat rAnc h_ka) (Fin.natAdd k j) = rAnc j from QRegister.concat_apply_right .., h0 j]
        exact ((hanc γ).mpr (fun x ↦ by dsimp only [γ]; rw [QRegister.concat_apply_right]; exact h0 x)) j
      · exact writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hidx⟩ ↦
          Fin.addCases (fun i hi ↦ hqk ⟨i, by rw [← QRegister.concat_apply_left rKeep rAnc h_ka i]; exact hi⟩)
            (fun j hj ↦ hqa ⟨j, by rw [← QRegister.concat_apply_right rKeep rAnc h_ka j]; exact hj⟩) idx hidx
  · rw [ite_eq_right (mt hiff.mp h0), ite_eq_right h0, Matrix.mulVec_zero]

theorem CleanSim.dropAnc_perm_symm {Var : Type} [DecidableEq Var] {n k mA mR : ℕ}
    (rKeep : QRegister k n) (rAnc : QRegister mA n) (rRest : QRegister mR n)
    (h_ka : rKeep.DisjointWires rAnc)
    (h_kr : rKeep.DisjointWires rRest)
    (h_ar : rAnc.DisjointWires rRest)
    (pFull : Equiv.Perm (BitAssignment (k + mA))) (pEff : Equiv.Perm (BitAssignment k))
    (P : DynamicCircuit Var n)
    (hsim : CleanSim (rKeep.concat rAnc h_ka) rRest (bitPermUnitary pFull.symm) P)
    (hanc : ∀ γ, (∀ j, pFull γ (Fin.natAdd k j) = 0) ↔ (∀ j, γ (Fin.natAdd k j) = 0))
    (hact : ∀ γ, (∀ j, γ (Fin.natAdd k j) = 0) →
      ∀ i, pFull γ (Fin.castAdd mA i) = pEff (fun x ↦ γ (Fin.castAdd mA x)) i) :
    CleanSim rKeep (rAnc.concat rRest h_ar) (bitPermUnitary pEff.symm) P := by
  refine CleanSim.dropAnc_perm rKeep rAnc rRest h_ka h_kr h_ar pFull.symm pEff.symm P hsim ?_ ?_
  · intro γ; have h := hanc (pFull.symm γ); rw [Equiv.apply_symm_apply] at h; exact h.symm
  · intro γ hγ0 i
    have hprev : ∀ j, pFull.symm γ (Fin.natAdd k j) = 0 := by
      have h := hanc (pFull.symm γ); rw [Equiv.apply_symm_apply] at h; exact h.mp hγ0
    have heq : pEff (fun x ↦ pFull.symm γ (Fin.castAdd mA x)) = fun x ↦ γ (Fin.castAdd mA x) :=
      funext fun x ↦ (hact (pFull.symm γ) hprev x).symm.trans (congrFun (pFull.apply_symm_apply γ) _)
    exact congrFun (pEff.injective (heq.trans (pEff.apply_symm_apply _).symm)) i

/-! ## Section 2: `addConstPerm`, `addRegPerm`, `triStep2Perm`, `triStep56Perm` -/

/-- `addConstPerm w c` adds `c` mod `2^w` to a `w`-bit register. -/
def addConstPerm (w c : ℕ) : Equiv.Perm (BitAssignment w) where
  toFun γ := basisBits w ⟨(bitsVal γ + c) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
  invFun γ := basisBits w ⟨(bitsVal γ + (2 ^ w - c % 2 ^ w)) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
  left_inv γ := by
    dsimp only
    have hlt := bitsVal_lt γ
    have hc : c % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hbv : bitsVal (basisBits w ⟨(bitsVal γ + c) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩) =
        (bitsVal γ + c) % 2 ^ w := by unfold bitsVal; rw [Equiv.symm_apply_apply]
    rw [hbv]
    have hmod : ((bitsVal γ + c) % 2 ^ w + (2 ^ w - c % 2 ^ w)) % 2 ^ w = bitsVal γ := by
      rw [show (bitsVal γ + c) % 2 ^ w = (bitsVal γ + c % 2 ^ w) % 2 ^ w by
        exact (Nat.add_mod_mod (bitsVal γ) c (2 ^ w)).symm, Nat.mod_add_mod,
        show bitsVal γ + c % 2 ^ w + (2 ^ w - c % 2 ^ w) = bitsVal γ + 1 * 2 ^ w by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [show (⟨_, _⟩ : Fin (2 ^ w)) = (basisBits w).symm γ from Fin.ext hmod, Equiv.apply_symm_apply]
  right_inv γ := by
    dsimp only
    have hlt := bitsVal_lt γ
    have hc : c % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hbv : bitsVal (basisBits w ⟨(bitsVal γ + (2 ^ w - c % 2 ^ w)) % 2 ^ w,
        Nat.mod_lt _ (Nat.two_pow_pos w)⟩) = (bitsVal γ + (2 ^ w - c % 2 ^ w)) % 2 ^ w := by
      unfold bitsVal; rw [Equiv.symm_apply_apply]
    rw [hbv]
    have hmod : ((bitsVal γ + (2 ^ w - c % 2 ^ w)) % 2 ^ w + c) % 2 ^ w = bitsVal γ := by
      rw [Nat.mod_add_mod, show (bitsVal γ + (2 ^ w - c % 2 ^ w) + c) % 2 ^ w =
          (bitsVal γ + (2 ^ w - c % 2 ^ w) + c % 2 ^ w) % 2 ^ w by
            rw [Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod],
        show bitsVal γ + (2 ^ w - c % 2 ^ w) + c % 2 ^ w = bitsVal γ + 1 * 2 ^ w by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [show (⟨_, _⟩ : Fin (2 ^ w)) = (basisBits w).symm γ from Fin.ext hmod, Equiv.apply_symm_apply]

theorem bitsVal_addConstPerm (w c : ℕ) (γ : BitAssignment w) :
    bitsVal (addConstPerm w c γ) = (bitsVal γ + c) % 2 ^ w := by
  change ((basisBits w).symm ((basisBits w) ⟨(bitsVal γ + c) % 2 ^ w,
    Nat.mod_lt _ (Nat.two_pow_pos w)⟩)).val = (bitsVal γ + c) % 2 ^ w
  rw [Equiv.symm_apply_apply]

theorem addConstPerm_zero (w : ℕ) : addConstPerm w 0 = 1 := by
  apply Equiv.ext; intro γ; unfold addConstPerm; dsimp only [Equiv.coe_fn_mk]
  simp only [add_zero, Nat.mod_eq_of_lt (bitsVal_lt γ)]
  exact (basisBits w).apply_symm_apply γ

theorem addConstPerm_symm_eq (w c : ℕ) :
    (addConstPerm w c).symm = addConstPerm w ((2 ^ w - c % 2 ^ w) % 2 ^ w) := by
  apply Equiv.ext; intro γ
  unfold addConstPerm; dsimp only [Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  congr 1; apply Fin.ext
  exact (Nat.add_mod_mod (bitsVal γ) (2 ^ w - c % 2 ^ w) (2 ^ w)).symm

/-- Register-to-register modular addition permutation on `src(w) ⊕ dst(w)`. -/
def addRegPerm (w : ℕ) : Equiv.Perm (BitAssignment (w + w)) where
  toFun γ := Fin.addCases (fun i ↦ γ (Fin.castAdd w i))
    (addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i)) (fun j ↦ γ (Fin.natAdd w j)))
  invFun γ := Fin.addCases (fun i ↦ γ (Fin.castAdd w i))
    ((addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i))).symm (fun j ↦ γ (Fin.natAdd w j)))
  left_inv γ := funext fun q ↦
    Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left, Fin.addCases_left])
      (fun j ↦ by
        dsimp only; rw [Fin.addCases_right]
        have hl : (fun i ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd w i))
            (addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i)) (fun j ↦ γ (Fin.natAdd w j)))
            (Fin.castAdd w i)) = fun i ↦ γ (Fin.castAdd w i) := funext fun i ↦ Fin.addCases_left ..
        have hr : (fun k ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd w i))
            (addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i)) (fun j ↦ γ (Fin.natAdd w j)))
            (Fin.natAdd w k)) =
            addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i)) (fun k ↦ γ (Fin.natAdd w k)) :=
          funext fun k ↦ Fin.addCases_right ..
        rw [hl, hr, Equiv.symm_apply_apply]) q
  right_inv γ := funext fun q ↦
    Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left, Fin.addCases_left])
      (fun j ↦ by
        dsimp only; rw [Fin.addCases_right]
        have hl : (fun i ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd w i))
            ((addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i))).symm (fun j ↦ γ (Fin.natAdd w j)))
            (Fin.castAdd w i)) = fun i ↦ γ (Fin.castAdd w i) := funext fun i ↦ Fin.addCases_left ..
        have hr : (fun k ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd w i))
            ((addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i))).symm (fun j ↦ γ (Fin.natAdd w j)))
            (Fin.natAdd w k)) =
            (addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i))).symm (fun k ↦ γ (Fin.natAdd w k)) :=
          funext fun k ↦ Fin.addCases_right ..
        rw [hl, hr, Equiv.apply_symm_apply]) q

private theorem addUnitary_eq_bpu (w : ℕ) : addUnitary w = bitPermUnitary (addRegPerm w) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [bpu_ket'']
  let rA : QRegister w (w + w) := QRegister.block 0 w (by omega)
  let rT : QRegister w (w + w) := QRegister.block w w le_rfl
  have hdisj : rA.DisjointWires rT := by
    rw [QRegister.disjoint_iff]; intro i j h
    have hv := congrArg Fin.val h; change 0 + i.val = w + j.val at hv
    have := i.isLt; omega
  have hreg : rA.concat rT hdisj = QRegister.whole (w + w) := by
    ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [QRegister.concat_apply_left]; simp [rA, QRegister.block, QRegister.whole]
    · rw [QRegister.concat_apply_right]; simp [rT, QRegister.block, QRegister.whole]
  have hket := ket_addUnitary rA rT hdisj γ
  rw [hreg, QRegister.whole_embedUnitary] at hket
  rw [hket]; congr 1; funext q; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
  · unfold addRegPerm; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left]
    exact writeNat_apply_of_not_mem γ rT _ (Fin.castAdd w i) fun ⟨j, hj⟩ ↦ by
      have hv := congrArg Fin.val hj; change w + j.val = i.val at hv
      have := i.isLt; omega
  · unfold addRegPerm; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_right]
    have hq : Fin.natAdd w j = rT j := Fin.ext (by simp [rT, QRegister.block])
    rw [hq]
    have hw : regVal rT (writeNat γ rT (regVal rT γ + regVal rA γ)) =
        (regVal rT γ + regVal rA γ) % 2 ^ w := regVal_writeNat γ rT (regVal rT γ + regVal rA γ)
    have hA_eq : regVal rA γ = bitsVal fun i ↦ γ (Fin.castAdd w i) := by
      unfold regVal; congr 1; funext i; congr 1; exact Fin.ext (by simp [rA, QRegister.block])
    have hT_eq : regVal rT γ = bitsVal fun k ↦ γ (Fin.natAdd w k) := by
      unfold regVal; congr 1
    have hbv : bitsVal (fun k ↦ writeNat γ rT (regVal rT γ + regVal rA γ) (rT k)) =
        bitsVal (addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i)) (fun k ↦ γ (Fin.natAdd w k))) := by
      rw [bitsVal_addConstPerm]
      change regVal rT (writeNat γ rT (regVal rT γ + regVal rA γ)) = _
      rw [hw, hA_eq, hT_eq]
    have hfn : (fun k ↦ writeNat γ rT (regVal rT γ + regVal rA γ) (rT k)) =
        addConstPerm w (bitsVal fun i ↦ γ (Fin.castAdd w i)) (fun k ↦ γ (Fin.natAdd w k)) := by
      apply (basisBits w).symm.injective; exact Fin.ext hbv
    exact congrFun hfn j

private theorem subUnitary_eq_bpu (w : ℕ) : subUnitary w = bitPermUnitary (addRegPerm w).symm := by
  have h1 : addUnitary w * subUnitary w = 1 := by
    apply Subtype.ext; apply matrix_ext_ket; intro α
    rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    let rA : QRegister w (w + w) := QRegister.block 0 w (by omega)
    let rT : QRegister w (w + w) := QRegister.block w w le_rfl
    have hdisj : rA.DisjointWires rT := by
      rw [QRegister.disjoint_iff]; intro i j h
      have hv := congrArg Fin.val h; change 0 + i.val = w + j.val at hv
      have := i.isLt; omega
    have hreg : rA.concat rT hdisj = QRegister.whole (w + w) := by
      ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [QRegister.concat_apply_left]; simp [rA, QRegister.block, QRegister.whole]
      · rw [QRegister.concat_apply_right]; simp [rT, QRegister.block, QRegister.whole]
    have hs := ket_subUnitary rA rT hdisj α
    have ha := ket_addUnitary rA rT hdisj (writeNat α rT (regVal rT α + (2 ^ w - regVal rA α)))
    rw [hreg, QRegister.whole_embedUnitary] at hs ha
    rw [hs, ha]; congr 1
    apply writeNat_eq_of_regVal_eq _ _ rT
    · rw [regVal_writeNat]
      have hA : regVal rA (writeNat α rT (regVal rT α + (2 ^ w - regVal rA α))) = regVal rA α := by
        unfold regVal; congr 1; funext i
        exact writeNat_apply_of_not_mem _ _ _ _ fun ⟨j, hj⟩ ↦ hdisj.ne i j hj.symm
      rw [hA, regVal_writeNat, Nat.mod_add_mod]
      have hltA : regVal rA α < 2 ^ w := bitsVal_lt (fun i ↦ α (rA i))
      have hltT : regVal rT α < 2 ^ w := bitsVal_lt (fun i ↦ α (rT i))
      have hmod_eq : (regVal rT α + (2 ^ w - regVal rA α) + regVal rA α) % 2 ^ w = regVal rT α := by
        rw [show regVal rT α + (2 ^ w - regVal rA α) + regVal rA α = regVal rT α + 1 * 2 ^ w by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltT]
      exact hmod_eq
    · intro q hq; rw [writeNat_apply_of_not_mem _ _ _ _ hq, writeNat_apply_of_not_mem _ _ _ _ hq]
  have hstar : star (addUnitary w) = subUnitary w := by
    have hu : star (addUnitary w) * addUnitary w = 1 :=
      Subtype.ext (by simp)
    calc star (addUnitary w) = star (addUnitary w) * (addUnitary w * subUnitary w) := by rw [h1, mul_one]
      _ = (star (addUnitary w) * addUnitary w) * subUnitary w := (mul_assoc ..).symm
      _ = subUnitary w := by rw [hu, one_mul]
  rw [← hstar, addUnitary_eq_bpu, bpu_star']

private theorem subUnitary_eq_star_add (w : ℕ) : subUnitary w = star (addUnitary w) := by
  rw [subUnitary_eq_bpu, addUnitary_eq_bpu, bpu_star']

private theorem bitsVal_xorConst_zero (w c : ℕ) :
    bitsVal (xorConstPerm w c (fun _ ↦ 0)) = c % 2 ^ w := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < w
  · rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod _ ⟨k, hk⟩]
    change decide ((xorConstPerm w c (fun _ ↦ 0) ⟨k, hk⟩).val = 1) = _
    have hx : xorConstPerm w c (fun _ ↦ 0) ⟨k, hk⟩ = ((c.testBit k).toNat : ZMod 2) := by
      unfold xorConstPerm; dsimp only [Equiv.coe_fn_mk]; exact zero_add _
    rw [hx, Nat.testBit_mod_two_pow]; simp [hk]; cases c.testBit k <;> simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem bitsVal_loadConstIf_zero (w c : ℕ) (ctrl : ZMod 2) :
    bitsVal (fun j : Fin w ↦ loadConstIfPerm w c (Fin.addCases (fun _ ↦ ctrl) (fun _ ↦ 0)) (Fin.natAdd 1 j)) =
      if ctrl = 1 then c % 2 ^ w else 0 := by
  have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2) (fun _ : Fin 1 ↦ ctrl) (fun _ : Fin w ↦ 0) 0 = ctrl := by
    change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd w (0 : Fin 1)) = ctrl
    rw [Fin.addCases_left]
  have hf : (fun j : Fin w ↦ loadConstIfPerm w c (Fin.addCases (fun _ ↦ ctrl) (fun _ ↦ 0)) (Fin.natAdd 1 j)) =
      if ctrl = 1 then xorConstPerm w c (fun _ ↦ 0) else fun _ ↦ 0 := by
    funext j; unfold loadConstIfPerm xorConstPerm; dsimp only [Equiv.coe_fn_mk]
    rw [Fin.addCases_right, Fin.addCases_right, h0]
    rcases bit_cases ctrl with rfl | rfl <;> simp
  rw [hf]
  by_cases hc : ctrl = 1
  · rw [ite_eq_left hc, ite_eq_left hc, bitsVal_xorConst_zero]
  · rw [ite_eq_right hc, ite_eq_right hc]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < w
    · rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod _ ⟨k, hk⟩]; simp
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.zero_testBit]

/-- Exact `triStep2` permutation on `rIdxS(nS) ⊕ rRem(nS)`. -/
def triStep2Perm (nS N : ℕ) : Equiv.Perm (BitAssignment (nS + nS)) :=
  let negN := (2 ^ nS - N % 2 ^ nS) % 2 ^ nS
  let addR : Equiv.Perm (BitAssignment (nS + nS)) :=
    { toFun := fun γ ↦ Fin.addCases (fun i ↦ γ (Fin.castAdd nS i))
        (addConstPerm nS negN fun j ↦ γ (Fin.natAdd nS j))
      invFun := fun γ ↦ Fin.addCases (fun i ↦ γ (Fin.castAdd nS i))
        ((addConstPerm nS negN).symm fun j ↦ γ (Fin.natAdd nS j))
      left_inv := fun γ ↦ funext fun q ↦
        Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left, Fin.addCases_left])
          (fun j ↦ by
            dsimp only; rw [Fin.addCases_right]
            have ht : (fun k ↦ Fin.addCases (motive := fun _ ↦ ZMod 2)
                (fun i ↦ γ (Fin.castAdd nS i))
                (addConstPerm nS negN fun j ↦ γ (Fin.natAdd nS j)) (Fin.natAdd nS k)) =
                addConstPerm nS negN fun j ↦ γ (Fin.natAdd nS j) := funext fun _ ↦ Fin.addCases_right ..
            rw [ht, Equiv.symm_apply_apply]) q
      right_inv := fun γ ↦ funext fun q ↦
        Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left, Fin.addCases_left])
          (fun j ↦ by
            dsimp only; rw [Fin.addCases_right]
            have ht : (fun k ↦ Fin.addCases (motive := fun _ ↦ ZMod 2)
                (fun i ↦ γ (Fin.castAdd nS i))
                ((addConstPerm nS negN).symm fun j ↦ γ (Fin.natAdd nS j)) (Fin.natAdd nS k)) =
                (addConstPerm nS negN).symm fun j ↦ γ (Fin.natAdd nS j) := funext fun _ ↦ Fin.addCases_right ..
            rw [ht, Equiv.apply_symm_apply]) q }
  if 0 < nS then addR * cnotCopyPerm nS else 1

/-- Exact `triStep56` permutation on `rIs2(1) ⊕ rMu(bS) ⊕ rNu(bS)`. -/
def triStep56Perm (bS N : ℕ) : Equiv.Perm (BitAssignment (1 + (bS + bS))) :=
  let fn (inv : Bool) (γ : BitAssignment (1 + (bS + bS))) : BitAssignment (1 + (bS + bS)) :=
    let amt := if γ 0 = 1 then (if inv then (2 ^ bS - N % 2 ^ bS) % 2 ^ bS else N) else 0
    Fin.addCases (fun i ↦ γ (Fin.castAdd (bS + bS) i))
      (Fin.addCases (addConstPerm bS amt fun j ↦ γ (Fin.natAdd 1 (Fin.castAdd bS j)))
        (addConstPerm bS amt fun j ↦ γ (Fin.natAdd 1 (Fin.natAdd bS j))))
  if 0 < bS then
    ⟨fn false, fn true,
      fun γ ↦ by
        have h0 : fn false γ 0 = γ 0 := by
          dsimp only [fn]
          have : (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) (0 : Fin 1) := rfl
          rw [this, Fin.addCases_left]
        have hsymm := (addConstPerm_symm_eq bS N).symm
        have h0p := addConstPerm_zero bS
        have ht_f_l : ∀ k, fn false γ (Fin.natAdd 1 (Fin.castAdd bS k)) =
            addConstPerm bS (if γ 0 = 1 then N else 0) (fun x ↦ γ (Fin.natAdd 1 (Fin.castAdd bS x))) k :=
          fun k ↦ by dsimp only [fn]; rw [Fin.addCases_right, Fin.addCases_left]; simp
        have ht_f_r : ∀ k, fn false γ (Fin.natAdd 1 (Fin.natAdd bS k)) =
            addConstPerm bS (if γ 0 = 1 then N else 0) (fun x ↦ γ (Fin.natAdd 1 (Fin.natAdd bS x))) k :=
          fun k ↦ by dsimp only [fn]; rw [Fin.addCases_right, Fin.addCases_right]; simp
        funext q; refine Fin.addCases
          (fun i ↦ by
            change fn true (fn false γ) (Fin.castAdd (bS + bS) i) = _
            dsimp only [fn]; rw [Fin.addCases_left, Fin.addCases_left])
          (Fin.addCases
            (fun m ↦ by
              change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.castAdd bS m)) = _
              rw [Fin.addCases_right, Fin.addCases_left, h0, funext ht_f_l]
              by_cases hc : γ 0 = 1 <;> simp [hc, hsymm, h0p])
            (fun u ↦ by
              change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.natAdd bS u)) = _
              rw [Fin.addCases_right, Fin.addCases_right, h0, funext ht_f_r]
              by_cases hc : γ 0 = 1 <;> simp [hc, hsymm, h0p])) q,
      fun γ ↦ by
        have h0 : fn true γ 0 = γ 0 := by
          dsimp only [fn]
          have : (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) (0 : Fin 1) := rfl
          rw [this, Fin.addCases_left]
        have hsymm := (addConstPerm_symm_eq bS N).symm
        have h0p := addConstPerm_zero bS
        have ht_t_l : ∀ k, fn true γ (Fin.natAdd 1 (Fin.castAdd bS k)) =
            addConstPerm bS (if γ 0 = 1 then (2 ^ bS - N % 2 ^ bS) % 2 ^ bS else 0)
              (fun x ↦ γ (Fin.natAdd 1 (Fin.castAdd bS x))) k :=
          fun k ↦ by dsimp only [fn]; rw [Fin.addCases_right, Fin.addCases_left]; simp
        have ht_t_r : ∀ k, fn true γ (Fin.natAdd 1 (Fin.natAdd bS k)) =
            addConstPerm bS (if γ 0 = 1 then (2 ^ bS - N % 2 ^ bS) % 2 ^ bS else 0)
              (fun x ↦ γ (Fin.natAdd 1 (Fin.natAdd bS x))) k :=
          fun k ↦ by dsimp only [fn]; rw [Fin.addCases_right, Fin.addCases_right]; simp
        funext q; refine Fin.addCases
          (fun i ↦ by
            change fn false (fn true γ) (Fin.castAdd (bS + bS) i) = _
            dsimp only [fn]; rw [Fin.addCases_left, Fin.addCases_left])
          (Fin.addCases
            (fun m ↦ by
              change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.castAdd bS m)) = _
              rw [Fin.addCases_right, Fin.addCases_left, h0, funext ht_t_l]
              by_cases hc : γ 0 = 1 <;> simp [hc, hsymm, h0p])
            (fun u ↦ by
              change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.natAdd bS u)) = _
              rw [Fin.addCases_right, Fin.addCases_right, h0, funext ht_t_r]
              by_cases hc : γ 0 = 1 <;> simp [hc, hsymm, h0p])) q⟩
  else 1

/-! ### Exact `CleanSim` for `triStep2` -/

private theorem embedUnitary_bpu_eq_bpu {k m : ℕ} (r : QRegister k m)
    (p : Equiv.Perm (BitAssignment k)) (q : Equiv.Perm (BitAssignment m))
    (h : ∀ γ i, writeReg γ r (p fun j ↦ γ (r j)) i = q γ i) :
    r.embedUnitary (bitPermUnitary p) = bitPermUnitary q := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [embedUnitary_bitPermUnitary_mulVec_ket, bpu_ket'']
  exact congrArg ket (funext fun i ↦ h γ i)

private theorem addConstPerm_cast {a b : ℕ} (h : a = b) (c : ℕ)
    (f : Fin a → ZMod 2) (g : Fin b → ZMod 2)
    (hfg : ∀ x : Fin a, f x = g ⟨x.val, h ▸ x.isLt⟩) (j : Fin b) :
    addConstPerm a c f ⟨j.val, h.symm ▸ j.isLt⟩ = addConstPerm b c g j := by
  subst h; rw [show f = g from funext hfg]

theorem triStep2_cleanSim {Var : Type} [DecidableEq Var] {nS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdxS rRem rTempS : QRegister nS n) (rAddAncS : QRegister (nS - 1) n)
    (hir : rIdxS.DisjointWires rRem) (hit : rIdxS.DisjointWires rTempS)
    (hia : rIdxS.DisjointWires rAddAncS) (hrt : rRem.DisjointWires rTempS)
    (hta : rTempS.DisjointWires rAddAncS) (hra : rRem.DisjointWires rAddAncS) :
    CleanSim (rIdxS.concat rRem hir)
      (rTempS.concat rAddAncS hta)
      (if inv then bitPermUnitary (triStep2Perm nS N).symm else bitPermUnitary (triStep2Perm nS N))
      (triStep2 (Var := Var) v N inv rIdxS rRem rTempS rAddAncS hir hrt hta hra) := by
  let rIR := rIdxS.concat rRem hir
  have h_ir_t : rIR.DisjointWires rTempS := disjoint_concat_left hir hit hrt
  have h_ir_a : rIR.DisjointWires rAddAncS := disjoint_concat_left hir hia hra
  have h_ir_s : rIR.DisjointWires (rTempS.concat rAddAncS hta) := disjoint_concat_right hta h_ir_t h_ir_a
  unfold triStep2
  by_cases hnS : 0 < nS
  · simp only [hnS, ↓reduceDIte]
    let negN := (2 ^ nS - N % 2 ^ nS) % 2 ^ nS
    let rT := regEqCast rTempS (by omega : nS = (nS - 1) + 1)
    let rR := regEqCast rRem (by omega : nS = (nS - 1) + 1)
    have htr : rT.DisjointWires rR := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hrt.ne ⟨j.val, by omega⟩ ⟨i.val, by omega⟩).symm
    have hta' : rT.DisjointWires rAddAncS := by
      rw [QRegister.disjoint_iff]; intro i j; exact hta.ne ⟨i.val, by omega⟩ j
    have hra' : rR.DisjointWires rAddAncS := by
      rw [QRegister.disjoint_iff]; intro i j; exact hra.ne ⟨i.val, by omega⟩ j
    let rFull := rIR.concat rTempS h_ir_t
    have h_f_a : rFull.DisjointWires rAddAncS := disjoint_concat_left h_ir_t h_ir_a hta
    -- Explicit lifted permutations on `(nS + nS) + nS`
    let pCP : Equiv.Perm (BitAssignment ((nS + nS) + nS)) :=
      { toFun := fun γ ↦ Fin.addCases (cnotCopyPerm nS fun i ↦ γ (Fin.castAdd nS i)) (fun j ↦ γ (Fin.natAdd (nS + nS) j))
        invFun := fun γ ↦ Fin.addCases (cnotCopyPerm nS fun i ↦ γ (Fin.castAdd nS i)) (fun j ↦ γ (Fin.natAdd (nS + nS) j))
        left_inv := fun γ ↦ funext fun q ↦
          Fin.addCases (fun i ↦ by
              dsimp only; rw [Fin.addCases_left]
              have h1 : (fun x ↦ Fin.addCases (motive := fun _ ↦ ZMod 2)
                  (cnotCopyPerm nS fun i ↦ γ (Fin.castAdd nS i))
                  (fun j ↦ γ (Fin.natAdd (nS + nS) j)) (Fin.castAdd nS x)) =
                  cnotCopyPerm nS fun x ↦ γ (Fin.castAdd nS x) := funext fun _ ↦ Fin.addCases_left ..
              rw [h1, cnotCopyPerm_invol]) (fun j ↦ by dsimp only; rw [Fin.addCases_right, Fin.addCases_right]) q
        right_inv := fun γ ↦ funext fun q ↦
          Fin.addCases (fun i ↦ by
              dsimp only; rw [Fin.addCases_left]
              have h1 : (fun x ↦ Fin.addCases (motive := fun _ ↦ ZMod 2)
                  (cnotCopyPerm nS fun i ↦ γ (Fin.castAdd nS i))
                  (fun j ↦ γ (Fin.natAdd (nS + nS) j)) (Fin.castAdd nS x)) =
                  cnotCopyPerm nS fun x ↦ γ (Fin.castAdd nS x) := funext fun _ ↦ Fin.addCases_left ..
              rw [h1, cnotCopyPerm_invol]) (fun j ↦ by dsimp only; rw [Fin.addCases_right, Fin.addCases_right]) q }
    let pXC : Equiv.Perm (BitAssignment ((nS + nS) + nS)) :=
      { toFun := fun γ ↦ Fin.addCases (fun i ↦ γ (Fin.castAdd nS i)) (xorConstPerm nS negN fun j ↦ γ (Fin.natAdd (nS + nS) j))
        invFun := fun γ ↦ Fin.addCases (fun i ↦ γ (Fin.castAdd nS i)) (xorConstPerm nS negN fun j ↦ γ (Fin.natAdd (nS + nS) j))
        left_inv := fun γ ↦ funext fun q ↦
          Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left, Fin.addCases_left])
            (fun j ↦ by
              dsimp only; rw [Fin.addCases_right]
              have h1 : (fun x ↦ Fin.addCases (motive := fun _ ↦ ZMod 2)
                  (fun i ↦ γ (Fin.castAdd nS i))
                  (xorConstPerm nS negN fun j ↦ γ (Fin.natAdd (nS + nS) j)) (Fin.natAdd (nS + nS) x)) =
                  xorConstPerm nS negN fun x ↦ γ (Fin.natAdd (nS + nS) x) := funext fun _ ↦ Fin.addCases_right ..
              rw [h1, xorConstPerm_invol]) q
        right_inv := fun γ ↦ funext fun q ↦
          Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left, Fin.addCases_left])
            (fun j ↦ by
              dsimp only; rw [Fin.addCases_right]
              have h1 : (fun x ↦ Fin.addCases (motive := fun _ ↦ ZMod 2)
                  (fun i ↦ γ (Fin.castAdd nS i))
                  (xorConstPerm nS negN fun j ↦ γ (Fin.natAdd (nS + nS) j)) (Fin.natAdd (nS + nS) x)) =
                  xorConstPerm nS negN fun x ↦ γ (Fin.natAdd (nS + nS) x) := funext fun _ ↦ Fin.addCases_right ..
              rw [h1, xorConstPerm_invol]) q }
    let pAD : Equiv.Perm (BitAssignment ((nS + nS) + nS)) :=
      { toFun := fun γ ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd nS (Fin.castAdd nS i)))
              (addConstPerm nS (bitsVal fun k ↦ γ (Fin.natAdd (nS + nS) k))
                (fun j ↦ γ (Fin.castAdd nS (Fin.natAdd nS j)))))
            (fun k ↦ γ (Fin.natAdd (nS + nS) k))
        invFun := fun γ ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd nS (Fin.castAdd nS i)))
              ((addConstPerm nS (bitsVal fun k ↦ γ (Fin.natAdd (nS + nS) k))).symm
                (fun j ↦ γ (Fin.castAdd nS (Fin.natAdd nS j)))))
            (fun k ↦ γ (Fin.natAdd (nS + nS) k))
        left_inv := fun γ ↦ funext fun q ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ by dsimp only; simp [Fin.addCases_left])
              (fun j ↦ by
                dsimp only; simp only [Fin.addCases_left, Fin.addCases_right]
                exact congrFun (Equiv.symm_apply_apply
                  (addConstPerm nS (bitsVal fun k ↦ γ (Fin.natAdd (nS + nS) k)))
                  (fun j ↦ γ (Fin.castAdd nS (Fin.natAdd nS j)))) j))
            (fun k ↦ by dsimp only; simp [Fin.addCases_right]) q
        right_inv := fun γ ↦ funext fun q ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ by dsimp only; simp [Fin.addCases_left])
              (fun j ↦ by
                dsimp only; simp only [Fin.addCases_left, Fin.addCases_right]
                exact congrFun (Equiv.apply_symm_apply
                  (addConstPerm nS (bitsVal fun k ↦ γ (Fin.natAdd (nS + nS) k)))
                  (fun j ↦ γ (Fin.castAdd nS (Fin.natAdd nS j)))) j))
            (fun k ↦ by dsimp only; simp [Fin.addCases_right]) q }
    let rEmbIR : QRegister (nS + nS) ((nS + nS) + nS) :=
      { wires := ⟨fun i ↦ Fin.castAdd nS i, fun _ _ h ↦ Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h)⟩ }
    let rEmbT : QRegister nS ((nS + nS) + nS) :=
      { wires := ⟨fun i ↦ Fin.natAdd (nS + nS) i, fun _ _ h ↦ Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val h)⟩ }
    let rEmbTR : QRegister (((nS - 1) + 1) + ((nS - 1) + 1)) ((nS + nS) + nS) :=
      { wires := ⟨fun idx ↦
          if h0 : idx.val < nS then Fin.natAdd (nS + nS) ⟨idx.val, h0⟩
          else Fin.castAdd nS (Fin.natAdd nS ⟨idx.val - nS, by omega⟩),
          fun x y hxy ↦ by
            have hx := x.isLt; have hy := y.isLt; have hv := congrArg Fin.val hxy
            dsimp only at hv
            by_cases h0x : x.val < nS <;> by_cases h0y : y.val < nS
            · rw [dite_eq_left h0x, dite_eq_left h0y] at hv; exact Fin.ext (by simp [Fin.val_natAdd] at hv; omega)
            · exfalso; rw [dite_eq_left h0x, dite_eq_right h0y] at hv; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
            · exfalso; rw [dite_eq_right h0x, dite_eq_left h0y] at hv; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
            · rw [dite_eq_right h0x, dite_eq_right h0y] at hv; exact Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)⟩ }
    have hcp := CleanSim.ofSubTarget rEmbIR (fun i ↦ (QRegister.concat_apply_left rIR rTempS h_ir_t i).symm)
      (cnotCopyCirc_cleanSim (Var := Var) rIdxS rRem rAddAncS hir h_ir_a)
    rw [embedUnitary_bpu_eq_bpu rEmbIR (cnotCopyPerm nS) pCP (fun γ q ↦
      Fin.addCases (fun i ↦ by
          change writeReg γ rEmbIR _ (rEmbIR i) = _
          rw [writeReg_apply_reg]; unfold pCP; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left]; rfl)
        (fun j ↦ by
          rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨i, hi⟩ ↦ by
            have hv : i.val = nS + nS + j.val := congrArg Fin.val hi
            have := i.isLt; omega]
          unfold pCP; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_right]) q)] at hcp
    have hxc := CleanSim.ofSubTarget rEmbT (fun i ↦ (QRegister.concat_apply_right rIR rTempS h_ir_t i).symm)
      (xorConstCirc_cleanSim (Var := Var) rTempS negN rAddAncS hta)
    rw [embedUnitary_bpu_eq_bpu rEmbT (xorConstPerm nS negN) pXC (fun γ q ↦
      Fin.addCases (fun i ↦ by
          rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨j, hj⟩ ↦ by
            have hv : nS + nS + j.val = i.val := congrArg Fin.val hj
            have := i.isLt; omega]
          unfold pXC; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left])
        (fun j ↦ by
          change writeReg γ rEmbT _ (rEmbT j) = _
          rw [writeReg_apply_reg]; unfold pXC; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_right]; rfl) q)] at hxc
    have h_tr_comp : ∀ idx, (rT.concat rR htr) idx = rFull (rEmbTR idx) := fun idx ↦ by
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · rw [QRegister.concat_apply_left]
        have ha : rEmbTR (Fin.castAdd ((nS - 1) + 1) a) = Fin.natAdd (nS + nS) ⟨a.val, by omega⟩ :=
          dite_eq_left (by simp [Fin.val_castAdd]; omega)
        rw [ha, QRegister.concat_apply_right]; rfl
      · rw [QRegister.concat_apply_right]
        have hb : rEmbTR (Fin.natAdd ((nS - 1) + 1) b) = Fin.castAdd nS (Fin.natAdd nS ⟨b.val, by omega⟩) := by
          change (if h : ((nS - 1) + 1 + b.val) < nS then _ else _) = _
          rw [dite_eq_right (by omega)]
          exact congrArg (fun k ↦ Fin.castAdd nS (Fin.natAdd nS k)) (Fin.ext (by dsimp; omega))
        rw [hb, QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
    have hcast_eq : (nS - 1) + 1 = nS := by omega
    have hbv_eq : ∀ (f : Fin ((nS - 1) + 1) → ZMod 2) (g : Fin nS → ZMod 2),
        (∀ x : Fin ((nS - 1) + 1), f x = g ⟨x.val, by omega⟩) → bitsVal f = bitsVal g := fun f g hfg ↦ by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < nS
      · rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod f ⟨k, by omega⟩,
          Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod g ⟨k, hk⟩, hfg ⟨k, by omega⟩]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt f) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt g) (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hrEmbTR_l : ∀ a : Fin ((nS - 1) + 1),
        rEmbTR (Fin.castAdd ((nS - 1) + 1) a) = Fin.natAdd (nS + nS) ⟨a.val, by omega⟩ :=
      fun a ↦ dite_eq_left (by simp [Fin.val_castAdd]; omega)
    have hrEmbTR_r : ∀ b : Fin ((nS - 1) + 1),
        rEmbTR (Fin.natAdd ((nS - 1) + 1) b) = Fin.castAdd nS (Fin.natAdd nS ⟨b.val, by omega⟩) :=
      fun b ↦ by
        change (if h : ((nS - 1) + 1 + b.val) < nS then _ else _) = _
        rw [dite_eq_right (by omega)]
        exact congrArg (fun k ↦ Fin.castAdd nS (Fin.natAdd nS k))
          (Fin.ext (show ((nS - 1) + 1 + b.val) - nS = b.val by omega))
    have h_add_emb : rEmbTR.embedUnitary (addUnitary ((nS - 1) + 1)) = bitPermUnitary pAD := by
      rw [addUnitary_eq_bpu]
      refine embedUnitary_bpu_eq_bpu rEmbTR (addRegPerm ((nS - 1) + 1)) pAD fun γ q ↦ ?_
      refine Fin.addCases
        (Fin.addCases
          (fun i ↦ by
            rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hi⟩ ↦ by
              have hlt := i.isLt
              by_cases h0 : idx.val < nS
              · have hidx : rEmbTR idx = Fin.natAdd (nS + nS) ⟨idx.val, h0⟩ := dite_eq_left h0
                rw [hidx] at hi; have hv := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
              · have hidx : rEmbTR idx = Fin.castAdd nS (Fin.natAdd nS ⟨idx.val - nS, by omega⟩) := dite_eq_right h0
                rw [hidx] at hi; have hv := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega]
            unfold pAD; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_left])
          (fun j ↦ by
            let j' : Fin ((nS - 1) + 1) := ⟨j.val, by omega⟩
            have hj : rEmbTR (Fin.natAdd ((nS - 1) + 1) j') = Fin.castAdd nS (Fin.natAdd nS j) :=
              hrEmbTR_r j'
            rw [← hj, writeReg_apply_reg]; unfold addRegPerm pAD; dsimp only [Equiv.coe_fn_mk]
            rw [hj, Fin.addCases_right, Fin.addCases_left, Fin.addCases_right]
            have ha_bv := hbv_eq (fun x ↦ γ (rEmbTR (Fin.castAdd ((nS - 1) + 1) x)))
              (fun k ↦ γ (Fin.natAdd (nS + nS) k)) fun x ↦ congrArg γ (hrEmbTR_l x)
            rw [ha_bv]
            exact addConstPerm_cast hcast_eq _
              (fun x ↦ γ (rEmbTR (Fin.natAdd ((nS - 1) + 1) x)))
              (fun x ↦ γ (Fin.castAdd nS (Fin.natAdd nS x)))
              (fun x ↦ congrArg γ (hrEmbTR_r x)) j) )
        (fun k ↦ by
          let k' : Fin ((nS - 1) + 1) := ⟨k.val, by omega⟩
          have hk : rEmbTR (Fin.castAdd ((nS - 1) + 1) k') = Fin.natAdd (nS + nS) k :=
            hrEmbTR_l k'
          rw [← hk, writeReg_apply_reg]; unfold addRegPerm pAD; dsimp only [Equiv.coe_fn_mk]
          rw [Fin.addCases_left, hk, Fin.addCases_right]) q
    have hadd_f := CleanSim.ofSubTarget rEmbTR h_tr_comp (gidneyAdd_cleanSim (Var := Var) v (nS - 1) rT rR rAddAncS htr hta' hra')
    rw [h_add_emb] at hadd_f
    have hsub_f := CleanSim.ofSubTarget rEmbTR h_tr_comp (gidneySub_cleanSim (Var := Var) v (nS - 1) rT rR rAddAncS htr hta' hra')
    rw [subUnitary_eq_star_add, ← embedUnitary_star'', h_add_emb, bpu_star'] at hsub_f
    have hpCP_r : ∀ γ j, pCP γ (Fin.natAdd (nS + nS) j) = γ (Fin.natAdd (nS + nS) j) := fun _ _ ↦ by
      unfold pCP; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
    have hpCP_l : ∀ γ i, pCP γ (Fin.castAdd nS i) = cnotCopyPerm nS (fun z ↦ γ (Fin.castAdd nS z)) i := fun _ _ ↦ by
      unfold pCP; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_left ..
    have hpXC_r : ∀ γ j, pXC γ (Fin.natAdd (nS + nS) j) = xorConstPerm nS negN (fun z ↦ γ (Fin.natAdd (nS + nS) z)) j := fun _ _ ↦ by
      unfold pXC; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
    have hpXC_l : ∀ γ i, pXC γ (Fin.castAdd nS i) = γ (Fin.castAdd nS i) := fun _ _ ↦ by
      unfold pXC; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_left ..
    have hpAD_r : ∀ γ j, pAD γ (Fin.natAdd (nS + nS) j) = γ (Fin.natAdd (nS + nS) j) := fun _ _ ↦ by
      unfold pAD; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
    have hpAD_ll : ∀ γ a, pAD γ (Fin.castAdd nS (Fin.castAdd nS a)) = γ (Fin.castAdd nS (Fin.castAdd nS a)) := fun _ _ ↦ by
      unfold pAD; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left, Fin.addCases_left]
    have hpAD_lr : ∀ γ b, pAD γ (Fin.castAdd nS (Fin.natAdd nS b)) =
        addConstPerm nS (bitsVal fun k ↦ γ (Fin.natAdd (nS + nS) k))
          (fun x ↦ γ (Fin.castAdd nS (Fin.natAdd nS x))) b := fun _ _ ↦ by
      unfold pAD; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left, Fin.addCases_right]
    have h_p2_anc : ∀ γ, (∀ j, (pXC * (pAD * (pXC * pCP))) γ (Fin.natAdd (nS + nS) j) = 0) ↔
        (∀ j, γ (Fin.natAdd (nS + nS) j) = 0) := fun γ ↦ by
      have hfix : ∀ j, (pXC * (pAD * (pXC * pCP))) γ (Fin.natAdd (nS + nS) j) = γ (Fin.natAdd (nS + nS) j) :=
        fun j ↦ by
          change pXC (pAD (pXC (pCP γ))) (Fin.natAdd (nS + nS) j) = _
          rw [hpXC_r, show (fun z ↦ pAD (pXC (pCP γ)) (Fin.natAdd (nS + nS) z)) =
              xorConstPerm nS negN (fun z ↦ γ (Fin.natAdd (nS + nS) z)) from
            funext fun z ↦ by rw [hpAD_r, hpXC_r, show (fun w ↦ pCP γ (Fin.natAdd (nS + nS) w)) =
              fun w ↦ γ (Fin.natAdd (nS + nS) w) from funext fun w ↦ hpCP_r γ w]]
          exact congrFun (xorConstPerm_invol nS negN _) j
      simp_rw [hfix]
    have h_fwd_act : ∀ γ, (∀ j, γ (Fin.natAdd (nS + nS) j) = 0) →
        ∀ i, (pXC * (pAD * (pXC * pCP))) γ (Fin.castAdd nS i) =
          triStep2Perm nS N (fun x ↦ γ (Fin.castAdd nS x)) i := by
      intro γ hγ0 i
      have ht_val : bitsVal (xorConstPerm nS negN fun k ↦ γ (Fin.natAdd (nS + nS) k)) = negN := by
        rw [show (fun k ↦ γ (Fin.natAdd (nS + nS) k)) = fun _ ↦ 0 from funext hγ0, bitsVal_xorConst_zero]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos nS))
      change pXC (pAD (pXC (pCP γ))) (Fin.castAdd nS i) = _
      rw [hpXC_l]; unfold triStep2Perm; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
      rw [ite_eq_left hnS]
      refine Fin.addCases
        (fun a ↦ by
          rw [hpAD_ll, hpXC_l, hpCP_l]
          rw [Equiv.Perm.mul_apply]; dsimp only [Equiv.coe_fn_mk]
          rw [Fin.addCases_left])
        (fun b ↦ by
          rw [hpAD_lr]
          rw [Equiv.Perm.mul_apply]; dsimp only [Equiv.coe_fn_mk]
          rw [Fin.addCases_right]
          have h1 : (fun k ↦ pXC (pCP γ) (Fin.natAdd (nS + nS) k)) =
              xorConstPerm nS negN fun k ↦ γ (Fin.natAdd (nS + nS) k) :=
            funext fun k ↦ by rw [hpXC_r, show (fun w ↦ pCP γ (Fin.natAdd (nS + nS) w)) =
              fun w ↦ γ (Fin.natAdd (nS + nS) w) from funext fun w ↦ hpCP_r γ w]
          have h2 : (fun x ↦ pXC (pCP γ) (Fin.castAdd nS (Fin.natAdd nS x))) =
              fun x ↦ cnotCopyPerm nS (fun z ↦ γ (Fin.castAdd nS z)) (Fin.natAdd nS x) :=
            funext fun x ↦ by rw [hpXC_l, hpCP_l]
          rw [h1, h2, ht_val]) i
    cases inv
    · have h12 := CleanSim.seq h_f_a hcp hxc
      have h13 := CleanSim.seq h_f_a h12 hadd_f
      have h14 := CleanSim.seq h_f_a h13 hxc
      simp only [bpu_mul''] at h14
      exact CleanSim.dropAnc_perm rIR rTempS rAddAncS h_ir_t h_ir_a hta _ _ _ h14 h_p2_anc h_fwd_act
    · have h12 := CleanSim.seq h_f_a hxc hsub_f
      have h13 := CleanSim.seq h_f_a h12 hxc
      have h14 := CleanSim.seq h_f_a h13 hcp
      simp only [bpu_mul''] at h14
      have heq_symm : pCP * (pXC * (pAD.symm * pXC)) = (pXC * (pAD * (pXC * pCP))).symm := by
        have hcp_s : pCP.symm = pCP := Equiv.ext fun x ↦ pCP.symm_apply_eq.mpr (pCP.left_inv x).symm
        have hxc_s : pXC.symm = pXC := Equiv.ext fun x ↦ pXC.symm_apply_eq.mpr (pXC.left_inv x).symm
        calc pCP * (pXC * (pAD.symm * pXC))
            = pCP⁻¹ * (pXC⁻¹ * (pAD⁻¹ * pXC⁻¹)) := by rw [← hcp_s, ← hxc_s]; rfl
          _ = (pXC * (pAD * (pXC * pCP)))⁻¹ := by
                simp only [_root_.mul_inv_rev, mul_assoc]
          _ = (pXC * (pAD * (pXC * pCP))).symm := rfl
      rw [heq_symm] at h14
      exact CleanSim.dropAnc_perm_symm rIR rTempS rAddAncS h_ir_t h_ir_a hta _ _ _ h14 h_p2_anc h_fwd_act
  · simp only [hnS, ↓reduceDIte, triStep2Perm, ite_eq_right hnS]
    cases inv
    · change CleanSim rIR (rTempS.concat rAddAncS hta) (bitPermUnitary (1 : Equiv.Perm (BitAssignment (nS + nS)))) .identity
      rw [bpu_one'']; exact CleanSim.identity rIR (rTempS.concat rAddAncS hta) h_ir_s
    · change CleanSim rIR (rTempS.concat rAddAncS hta) (bitPermUnitary (1 : Equiv.Perm (BitAssignment (nS + nS))).symm) .identity
      have h1s : (1 : Equiv.Perm (BitAssignment (nS + nS))).symm = 1 := rfl
      rw [h1s, bpu_one'']
      exact CleanSim.identity rIR (rTempS.concat rAddAncS hta) h_ir_s

/-! ### Exact `CleanSim` for `triStep56` -/

private theorem bitsVal_eq_of_cast {a b : ℕ} (h : a = b) (f : Fin a → ZMod 2) (g : Fin b → ZMod 2)
    (hfg : ∀ x : Fin a, f x = g ⟨x.val, h ▸ x.isLt⟩) : bitsVal f = bitsVal g := by
  subst h; rw [show f = g from funext hfg]

theorem triStep56_cleanSim {Var : Type} [DecidableEq Var] {bS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIs2 : Wire n) (rMu rNu rTempB : QRegister bS n) (rAddAncB : QRegister (bS - 1) n)
    (him : (QRegister.singleton rIs2).DisjointWires rMu)
    (hin : (QRegister.singleton rIs2).DisjointWires rNu)
    (hit : (QRegister.singleton rIs2).DisjointWires rTempB)
    (hia : (QRegister.singleton rIs2).DisjointWires rAddAncB)
    (hmn : rMu.DisjointWires rNu)
    (hmt : rMu.DisjointWires rTempB) (hnt : rNu.DisjointWires rTempB)
    (hta : rTempB.DisjointWires rAddAncB)
    (hma : rMu.DisjointWires rAddAncB) (hna : rNu.DisjointWires rAddAncB) :
    let h_i_mn := disjoint_concat_right hmn him hin
    let rIMN := (QRegister.singleton rIs2).concat (rMu.concat rNu hmn) h_i_mn
    CleanSim rIMN (rTempB.concat rAddAncB hta)
      (if inv then bitPermUnitary (triStep56Perm bS N).symm else bitPermUnitary (triStep56Perm bS N))
      (triStep56 (Var := Var) v N inv rIs2 rMu rNu rTempB rAddAncB hit hmt hnt hta hma hna) := by
  intro h_i_mn rIMN
  have h_imn_t : rIMN.DisjointWires rTempB :=
    disjoint_concat_left h_i_mn hit (disjoint_concat_left hmn hmt hnt)
  have h_imn_a : rIMN.DisjointWires rAddAncB :=
    disjoint_concat_left h_i_mn hia (disjoint_concat_left hmn hma hna)
  have h_imn_s : rIMN.DisjointWires (rTempB.concat rAddAncB hta) :=
    disjoint_concat_right hta h_imn_t h_imn_a
  unfold triStep56
  by_cases hbS : 0 < bS
  · simp only [hbS, ↓reduceDIte]
    have hcast_eq : (bS - 1) + 1 = bS := by omega
    let rT := regEqCast rTempB hcast_eq.symm
    let rM := regEqCast rMu hcast_eq.symm
    let rN := regEqCast rNu hcast_eq.symm
    have htm : rT.DisjointWires rM := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hmt.ne ⟨j.val, by omega⟩ ⟨i.val, by omega⟩).symm
    have htn : rT.DisjointWires rN := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hnt.ne ⟨j.val, by omega⟩ ⟨i.val, by omega⟩).symm
    have hta' : rT.DisjointWires rAddAncB := by
      rw [QRegister.disjoint_iff]; intro i j; exact hta.ne ⟨i.val, by omega⟩ j
    have hma' : rM.DisjointWires rAddAncB := by
      rw [QRegister.disjoint_iff]; intro i j; exact hma.ne ⟨i.val, by omega⟩ j
    have hna' : rN.DisjointWires rAddAncB := by
      rw [QRegister.disjoint_iff]; intro i j; exact hna.ne ⟨i.val, by omega⟩ j
    let rFull := rIMN.concat rTempB h_imn_t
    have h_f_a : rFull.DisjointWires rAddAncB := disjoint_concat_left h_imn_t h_imn_a hta
    -- Lifted permutations on `(1 + (bS + bS)) + bS`
    let W := 1 + (bS + bS)
    let pLD : Equiv.Perm (BitAssignment (W + bS)) :=
      let fn (γ : BitAssignment (W + bS)) : BitAssignment (W + bS) :=
        Fin.addCases (fun i ↦ γ (Fin.castAdd bS i))
          (fun j ↦ γ (Fin.natAdd W j) + γ 0 * ((N.testBit j.val).toNat : ZMod 2))
      have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
        have h0 : fn γ 0 = γ 0 := by
          dsimp only [fn]
          have : (0 : Fin (W + bS)) = Fin.castAdd bS (0 : Fin W) := rfl
          rw [this, Fin.addCases_left]
        funext q; refine Fin.addCases
          (fun i ↦ by dsimp only [fn]; rw [Fin.addCases_left, Fin.addCases_left])
          (fun j ↦ by
            have h0' : Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd bS i))
                (fun j ↦ γ (Fin.natAdd W j) + γ 0 * ((N.testBit j.val).toNat : ZMod 2))
                (0 : Fin (W + bS)) = γ 0 := h0
            dsimp only [fn]; rw [Fin.addCases_right, Fin.addCases_right, h0',
              add_assoc, CharTwo.add_self_eq_zero, add_zero]) q
      ⟨fn, fn, hinv, hinv⟩
    let pADM : Equiv.Perm (BitAssignment (W + bS)) :=
      { toFun := fun γ ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd bS (Fin.castAdd (bS + bS) i)))
              (Fin.addCases
                (addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))
                  (fun m ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m)))))
                (fun u ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u))))))
            (fun k ↦ γ (Fin.natAdd W k))
        invFun := fun γ ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd bS (Fin.castAdd (bS + bS) i)))
              (Fin.addCases
                ((addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))).symm
                  (fun m ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m)))))
                (fun u ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u))))))
            (fun k ↦ γ (Fin.natAdd W k))
        left_inv := fun γ ↦ funext fun q ↦
          Fin.addCases
            (Fin.addCases (fun _ ↦ by dsimp only; simp [Fin.addCases_left])
              (Fin.addCases
                (fun m ↦ by
                  dsimp only; simp only [Fin.addCases_left, Fin.addCases_right]
                  exact congrFun (Equiv.symm_apply_apply
                    (addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))) _) m)
                (fun u ↦ by
                  dsimp only
                  rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right,
                    Fin.addCases_left, Fin.addCases_right, Fin.addCases_right])))
            (fun _ ↦ by dsimp only; simp [Fin.addCases_right]) q
        right_inv := fun γ ↦ funext fun q ↦
          Fin.addCases
            (Fin.addCases (fun _ ↦ by dsimp only; simp [Fin.addCases_left])
              (Fin.addCases
                (fun m ↦ by
                  dsimp only; simp only [Fin.addCases_left, Fin.addCases_right]
                  exact congrFun (Equiv.apply_symm_apply
                    (addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))) _) m)
                (fun u ↦ by
                  dsimp only
                  rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right,
                    Fin.addCases_left, Fin.addCases_right, Fin.addCases_right])))
            (fun _ ↦ by dsimp only; simp [Fin.addCases_right]) q }
    let pADN : Equiv.Perm (BitAssignment (W + bS)) :=
      { toFun := fun γ ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd bS (Fin.castAdd (bS + bS) i)))
              (Fin.addCases
                (fun m ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m))))
                (addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))
                  (fun u ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u)))))))
            (fun k ↦ γ (Fin.natAdd W k))
        invFun := fun γ ↦
          Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd bS (Fin.castAdd (bS + bS) i)))
              (Fin.addCases
                (fun m ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m))))
                ((addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))).symm
                  (fun u ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u)))))))
            (fun k ↦ γ (Fin.natAdd W k))
        left_inv := fun γ ↦ funext fun q ↦
          Fin.addCases
            (Fin.addCases (fun _ ↦ by dsimp only; simp [Fin.addCases_left])
              (Fin.addCases
                (fun _ ↦ by dsimp only; simp [Fin.addCases_left, Fin.addCases_right])
                (fun u ↦ by
                  dsimp only; simp only [Fin.addCases_left, Fin.addCases_right]
                  exact congrFun (Equiv.symm_apply_apply
                    (addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))) _) u)))
            (fun _ ↦ by dsimp only; simp [Fin.addCases_right]) q
        right_inv := fun γ ↦ funext fun q ↦
          Fin.addCases
            (Fin.addCases (fun _ ↦ by dsimp only; simp [Fin.addCases_left])
              (Fin.addCases
                (fun _ ↦ by dsimp only; simp [Fin.addCases_left, Fin.addCases_right])
                (fun u ↦ by
                  dsimp only; simp only [Fin.addCases_left, Fin.addCases_right]
                  exact congrFun (Equiv.apply_symm_apply
                    (addConstPerm bS (bitsVal fun k ↦ γ (Fin.natAdd W k))) _) u)))
            (fun _ ↦ by dsimp only; simp [Fin.addCases_right]) q }
    -- Sub-register embeddings into `rFull`
    let rEmbIT : QRegister (1 + bS) (W + bS) :=
      { wires := ⟨fun idx ↦
          if h0 : idx.val = 0 then Fin.castAdd bS (Fin.castAdd (bS + bS) 0)
          else Fin.natAdd W ⟨idx.val - 1, by have := idx.isLt; omega⟩,
          fun x y hxy ↦ by
            have hx := x.isLt; have hy := y.isLt; have hv := congrArg Fin.val hxy
            dsimp only at hv
            by_cases h0x : x.val = 0 <;> by_cases h0y : y.val = 0
            · exact Fin.ext (by omega)
            · exfalso; rw [dite_eq_left h0x, dite_eq_right h0y] at hv
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · exfalso; rw [dite_eq_right h0x, dite_eq_left h0y] at hv
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · rw [dite_eq_right h0x, dite_eq_right h0y] at hv
              simp only [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hrEmbIT_0 : rEmbIT (Fin.castAdd bS (0 : Fin 1)) = 0 := by
      have h : rEmbIT (Fin.castAdd bS (0 : Fin 1)) = Fin.castAdd bS (Fin.castAdd (bS + bS) (0 : Fin 1)) := by
        change (if h0 : (0 : ℕ) = 0 then Fin.castAdd bS (Fin.castAdd (bS + bS) (0 : Fin 1))
                else Fin.natAdd W ⟨0, hbS⟩) = _
        rw [dite_eq_left rfl]
      exact h.trans (Fin.ext (by simp [Fin.val_castAdd]))
    have hrEmbIT_r : ∀ j : Fin bS, rEmbIT (Fin.natAdd 1 j) = Fin.natAdd W j := fun j ↦ by
      change (if h : (1 + j.val) = 0 then _ else _) = _
      rw [dite_eq_right (by omega)]
      exact congrArg (Fin.natAdd W) (Fin.ext (show (1 + j.val) - 1 = j.val by omega))
    have h_it_comp : ∀ idx, ((QRegister.singleton rIs2).concat rTempB hit) idx = rFull (rEmbIT idx) :=
      fun idx ↦ Fin.addCases
        (fun i ↦ by
          cases Subsingleton.elim i 0
          rw [QRegister.concat_apply_left, QRegister.singleton_apply, hrEmbIT_0]
          change rIs2 = (rIMN.concat rTempB h_imn_t) (Fin.castAdd bS (Fin.castAdd (bS + bS) (0 : Fin 1)))
          rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl)
        (fun j ↦ by
          rw [QRegister.concat_apply_right, hrEmbIT_r j, QRegister.concat_apply_right]) idx
    have hld := CleanSim.ofSubTarget rEmbIT h_it_comp
      (loadConstIfCirc_cleanSim (Var := Var) rIs2 N rTempB rAddAncB hit
        (disjoint_concat_left hit hia hta))
    rw [embedUnitary_bpu_eq_bpu rEmbIT (loadConstIfPerm bS N) pLD (fun γ q ↦
      Fin.addCases
        (fun i ↦ by
          by_cases hi0 : i.val = 0
          · have hie : i = (0 : Fin W) := Fin.ext hi0
            rw [hie]
            have h0 : rEmbIT (Fin.castAdd bS (0 : Fin 1)) = Fin.castAdd bS (0 : Fin W) := hrEmbIT_0
            rw [← h0, writeReg_apply_reg]; unfold loadConstIfPerm pLD
            dsimp only [Equiv.coe_fn_mk]; rw [h0, Fin.addCases_left, Fin.addCases_left]
            exact congrArg γ h0
          · rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hi⟩ ↦ by
              by_cases h0 : idx.val = 0
              · have he : rEmbIT idx = 0 := dite_eq_left h0
                rw [he] at hi; have hv2 := congrArg Fin.val hi
                simp only [Fin.val_zero, Fin.val_castAdd] at hv2; omega
              · have he : rEmbIT idx = Fin.natAdd W ⟨idx.val - 1, by have := idx.isLt; omega⟩ :=
                  dite_eq_right h0
                rw [he] at hi; have hv2 := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv2; have := i.isLt; omega]
            unfold pLD; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left])
        (fun j ↦ by
          rw [← hrEmbIT_r j, writeReg_apply_reg]; unfold loadConstIfPerm pLD
          dsimp only [Equiv.coe_fn_mk]; rw [hrEmbIT_r j, Fin.addCases_right, Fin.addCases_right]
          have h0 : rEmbIT 0 = (0 : Fin (W + bS)) := hrEmbIT_0
          rw [hrEmbIT_r j, h0]) q)] at hld
    -- `rEmbTM` & `rEmbTN`
    let mkEmb (isN : Bool) : QRegister (((bS - 1) + 1) + ((bS - 1) + 1)) (W + bS) :=
      { wires := ⟨fun idx ↦
          if h0 : idx.val < bS then Fin.natAdd W ⟨idx.val, h0⟩
          else Fin.castAdd bS (Fin.natAdd 1
            (if isN then Fin.natAdd bS ⟨idx.val - bS, by have := idx.isLt; omega⟩
             else Fin.castAdd bS ⟨idx.val - bS, by have := idx.isLt; omega⟩)),
          fun x y hxy ↦ by
            have hx := x.isLt; have hy := y.isLt; have hv := congrArg Fin.val hxy
            dsimp only at hv
            by_cases h0x : x.val < bS <;> by_cases h0y : y.val < bS
            · rw [dite_eq_left h0x, dite_eq_left h0y] at hv
              simp only [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
            · exfalso; rw [dite_eq_left h0x, dite_eq_right h0y] at hv
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
            · exfalso; rw [dite_eq_right h0x, dite_eq_left h0y] at hv
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
            · rw [dite_eq_right h0x, dite_eq_right h0y] at hv
              cases isN <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_castAdd, Fin.val_natAdd] at hv <;>
                exact Fin.ext (by omega)⟩ }
    let rEmbTM := mkEmb false
    let rEmbTN := mkEmb true
    have hTM_l : ∀ a : Fin ((bS - 1) + 1), rEmbTM (Fin.castAdd ((bS - 1) + 1) a) = Fin.natAdd W ⟨a.val, by omega⟩ :=
      fun a ↦ dite_eq_left (by simp [Fin.val_castAdd]; omega)
    have hTN_l : ∀ a : Fin ((bS - 1) + 1), rEmbTN (Fin.castAdd ((bS - 1) + 1) a) = Fin.natAdd W ⟨a.val, by omega⟩ :=
      fun a ↦ dite_eq_left (by simp [Fin.val_castAdd]; omega)
    have hTM_r : ∀ b : Fin ((bS - 1) + 1),
        rEmbTM (Fin.natAdd ((bS - 1) + 1) b) = Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS ⟨b.val, by omega⟩)) :=
      fun b ↦ by
        change (if h : ((bS - 1) + 1 + b.val) < bS then _ else _) = _
        rw [dite_eq_right (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun k ↦ Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS k)))
          (Fin.ext (show ((bS - 1) + 1 + b.val) - bS = b.val by omega))
    have hTN_r : ∀ b : Fin ((bS - 1) + 1),
        rEmbTN (Fin.natAdd ((bS - 1) + 1) b) = Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS ⟨b.val, by omega⟩)) :=
      fun b ↦ by
        change (if h : ((bS - 1) + 1 + b.val) < bS then _ else _) = _
        rw [dite_eq_right (by omega)]; simp only [↓reduceIte]
        exact congrArg (fun k ↦ Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS k)))
          (Fin.ext (show ((bS - 1) + 1 + b.val) - bS = b.val by omega))
    have h_tm_comp : ∀ idx, (rT.concat rM htm) idx = rFull (rEmbTM idx) := fun idx ↦
      Fin.addCases
        (fun a ↦ by rw [QRegister.concat_apply_left, hTM_l a, QRegister.concat_apply_right]; rfl)
        (fun b ↦ by
          rw [QRegister.concat_apply_right, hTM_r b, QRegister.concat_apply_left,
            QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl) idx
    have h_tn_comp : ∀ idx, (rT.concat rN htn) idx = rFull (rEmbTN idx) := fun idx ↦
      Fin.addCases
        (fun a ↦ by rw [QRegister.concat_apply_left, hTN_l a, QRegister.concat_apply_right]; rfl)
        (fun b ↦ by
          rw [QRegister.concat_apply_right, hTN_r b, QRegister.concat_apply_left,
            QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl) idx
    have h_adm_emb : rEmbTM.embedUnitary (addUnitary ((bS - 1) + 1)) = bitPermUnitary pADM := by
      rw [addUnitary_eq_bpu]
      refine embedUnitary_bpu_eq_bpu rEmbTM (addRegPerm ((bS - 1) + 1)) pADM fun γ q ↦ ?_
      refine Fin.addCases
        (Fin.addCases
          (fun i ↦ by
            rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hi⟩ ↦ by
              by_cases h0 : idx.val < bS
              · have he : rEmbTM idx = Fin.natAdd W ⟨idx.val, h0⟩ := dite_eq_left h0
                rw [he] at hi; have hv := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := i.isLt; omega
              · have he : rEmbTM idx = Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS ⟨idx.val - bS, by have := idx.isLt; omega⟩)) :=
                  by rw [show rEmbTM idx = _ from dite_eq_right h0]; simp
                rw [he] at hi; have hv := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := i.isLt; omega]
            unfold pADM; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_left])
          (Fin.addCases
            (fun m ↦ by
              let m' : Fin ((bS - 1) + 1) := ⟨m.val, by omega⟩
              have hm : rEmbTM (Fin.natAdd ((bS - 1) + 1) m') = Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m)) :=
                hTM_r m'
              rw [← hm, writeReg_apply_reg]; unfold addRegPerm pADM; dsimp only [Equiv.coe_fn_mk]
              rw [hm, Fin.addCases_right, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left]
              rw [bitsVal_eq_of_cast hcast_eq
                (fun x ↦ γ (rEmbTM (Fin.castAdd ((bS - 1) + 1) x)))
                (fun k ↦ γ (Fin.natAdd W k)) (fun x ↦ congrArg γ (hTM_l x))]
              exact addConstPerm_cast hcast_eq _
                (fun x ↦ γ (rEmbTM (Fin.natAdd ((bS - 1) + 1) x)))
                (fun x ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS x))))
                (fun x ↦ congrArg γ (hTM_r x)) m)
            (fun u ↦ by
              rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hi⟩ ↦ by
                by_cases h0 : idx.val < bS
                · have he : rEmbTM idx = Fin.natAdd W ⟨idx.val, h0⟩ := dite_eq_left h0
                  rw [he] at hi; have hv := congrArg Fin.val hi
                  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := u.isLt; omega
                · have he : rEmbTM idx = Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS ⟨idx.val - bS, by have := idx.isLt; omega⟩)) :=
                    by rw [show rEmbTM idx = _ from dite_eq_right h0]; simp
                  rw [he] at hi; have hv := congrArg Fin.val hi
                  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := idx.isLt; omega]
              unfold pADM; dsimp only [Equiv.coe_fn_mk]
              rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right])))
        (fun k ↦ by
          let k' : Fin ((bS - 1) + 1) := ⟨k.val, by omega⟩
          have hk : rEmbTM (Fin.castAdd ((bS - 1) + 1) k') = Fin.natAdd W k := hTM_l k'
          rw [← hk, writeReg_apply_reg]; unfold addRegPerm pADM; dsimp only [Equiv.coe_fn_mk]
          rw [Fin.addCases_left, hk, Fin.addCases_right]) q
    have h_adn_emb : rEmbTN.embedUnitary (addUnitary ((bS - 1) + 1)) = bitPermUnitary pADN := by
      rw [addUnitary_eq_bpu]
      refine embedUnitary_bpu_eq_bpu rEmbTN (addRegPerm ((bS - 1) + 1)) pADN fun γ q ↦ ?_
      refine Fin.addCases
        (Fin.addCases
          (fun i ↦ by
            rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hi⟩ ↦ by
              by_cases h0 : idx.val < bS
              · have he : rEmbTN idx = Fin.natAdd W ⟨idx.val, h0⟩ := dite_eq_left h0
                rw [he] at hi; have hv := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := i.isLt; omega
              · have he : rEmbTN idx = Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS ⟨idx.val - bS, by have := idx.isLt; omega⟩)) :=
                  by rw [show rEmbTN idx = _ from dite_eq_right h0]; simp
                rw [he] at hi; have hv := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := i.isLt; omega]
            unfold pADN; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_left])
          (Fin.addCases
            (fun m ↦ by
              rw [writeReg_apply_of_not_mem _ _ _ _ fun ⟨idx, hi⟩ ↦ by
                by_cases h0 : idx.val < bS
                · have he : rEmbTN idx = Fin.natAdd W ⟨idx.val, h0⟩ := dite_eq_left h0
                  rw [he] at hi; have hv := congrArg Fin.val hi
                  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := m.isLt; omega
                · have he : rEmbTN idx = Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS ⟨idx.val - bS, by have := idx.isLt; omega⟩)) :=
                    by rw [show rEmbTN idx = _ from dite_eq_right h0]; simp
                  rw [he] at hi; have hv := congrArg Fin.val hi
                  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := m.isLt; omega]
              unfold pADN; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_left, Fin.addCases_right])
            (fun u ↦ by
              let u' : Fin ((bS - 1) + 1) := ⟨u.val, by omega⟩
              have hu : rEmbTN (Fin.natAdd ((bS - 1) + 1) u') = Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u)) :=
                hTN_r u'
              rw [← hu, writeReg_apply_reg]; unfold addRegPerm pADN; dsimp only [Equiv.coe_fn_mk]
              rw [hu, Fin.addCases_right, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right]
              rw [bitsVal_eq_of_cast hcast_eq
                (fun x ↦ γ (rEmbTN (Fin.castAdd ((bS - 1) + 1) x)))
                (fun k ↦ γ (Fin.natAdd W k)) (fun x ↦ congrArg γ (hTN_l x))]
              exact addConstPerm_cast hcast_eq _
                (fun x ↦ γ (rEmbTN (Fin.natAdd ((bS - 1) + 1) x)))
                (fun x ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS x))))
                (fun x ↦ congrArg γ (hTN_r x)) u)))
        (fun k ↦ by
          let k' : Fin ((bS - 1) + 1) := ⟨k.val, by omega⟩
          have hk : rEmbTN (Fin.castAdd ((bS - 1) + 1) k') = Fin.natAdd W k := hTN_l k'
          rw [← hk, writeReg_apply_reg]; unfold addRegPerm pADN; dsimp only [Equiv.coe_fn_mk]
          rw [Fin.addCases_left, hk, Fin.addCases_right]) q
    have haddM := CleanSim.ofSubTarget rEmbTM h_tm_comp (gidneyAdd_cleanSim (Var := Var) v (bS - 1) rT rM rAddAncB htm hta' hma')
    rw [h_adm_emb] at haddM
    have haddN := CleanSim.ofSubTarget rEmbTN h_tn_comp (gidneyAdd_cleanSim (Var := Var) v (bS - 1) rT rN rAddAncB htn hta' hna')
    rw [h_adn_emb] at haddN
    have hsubM := CleanSim.ofSubTarget rEmbTM h_tm_comp (gidneySub_cleanSim (Var := Var) v (bS - 1) rT rM rAddAncB htm hta' hma')
    rw [subUnitary_eq_star_add, ← embedUnitary_star'', h_adm_emb, bpu_star'] at hsubM
    have hsubN := CleanSim.ofSubTarget rEmbTN h_tn_comp (gidneySub_cleanSim (Var := Var) v (bS - 1) rT rN rAddAncB htn hta' hna')
    rw [subUnitary_eq_star_add, ← embedUnitary_star'', h_adn_emb, bpu_star'] at hsubN
    have h_p56_anc : ∀ γ, (∀ j, (pLD * (pADN * (pADM * pLD))) γ (Fin.natAdd W j) = 0) ↔
        (∀ j, γ (Fin.natAdd W j) = 0) := fun γ ↦ by
      have hfix : ∀ j, (pLD * (pADN * (pADM * pLD))) γ (Fin.natAdd W j) = γ (Fin.natAdd W j) := fun j ↦ by
        have hpLD_r : ∀ α k, pLD α (Fin.natAdd W k) = α (Fin.natAdd W k) + α 0 * ((N.testBit k.val).toNat : ZMod 2) :=
          fun _ _ ↦ by unfold pLD; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
        have hpLD_0 : ∀ α, pLD α 0 = α 0 := fun α ↦ by
          unfold pLD; dsimp only [Equiv.coe_fn_mk]
          rw [show (0 : Fin (W + bS)) = Fin.castAdd bS (0 : Fin W) from rfl, Fin.addCases_left]
        have hpADM_r : ∀ α k, pADM α (Fin.natAdd W k) = α (Fin.natAdd W k) :=
          fun _ _ ↦ by unfold pADM; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
        have hpADM_0 : ∀ α, pADM α 0 = α 0 := fun α ↦ by
          unfold pADM; dsimp only [Equiv.coe_fn_mk]
          rw [show (0 : Fin (W + bS)) = Fin.castAdd bS (Fin.castAdd (bS + bS) (0 : Fin 1)) from rfl,
            Fin.addCases_left, Fin.addCases_left]
        have hpADN_r : ∀ α k, pADN α (Fin.natAdd W k) = α (Fin.natAdd W k) :=
          fun _ _ ↦ by unfold pADN; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
        have hpADN_0 : ∀ α, pADN α 0 = α 0 := fun α ↦ by
          unfold pADN; dsimp only [Equiv.coe_fn_mk]
          rw [show (0 : Fin (W + bS)) = Fin.castAdd bS (Fin.castAdd (bS + bS) (0 : Fin 1)) from rfl,
            Fin.addCases_left, Fin.addCases_left]
        change pLD (pADN (pADM (pLD γ))) (Fin.natAdd W j) = _
        rw [hpLD_r, hpADN_r, hpADM_r, hpLD_r, hpADN_0, hpADM_0, hpLD_0,
          add_assoc, CharTwo.add_self_eq_zero, add_zero]
      simp_rw [hfix]
    have h_mod_add : ∀ (c : ℕ) (f : Fin bS → ZMod 2),
        addConstPerm bS (c % 2 ^ bS) f = addConstPerm bS c f := fun c f ↦ by
      unfold addConstPerm; dsimp only [Equiv.coe_fn_mk]; congr 1; apply Fin.ext
      exact Nat.add_mod_mod (bitsVal f) c (2 ^ bS)
    have h_fwd_act : ∀ γ, (∀ j, γ (Fin.natAdd W j) = 0) →
        ∀ i, (pLD * (pADN * (pADM * pLD))) γ (Fin.castAdd bS i) =
          triStep56Perm bS N (fun x ↦ γ (Fin.castAdd bS x)) i := by
      intro γ hγ0 i
      have hld_t : ∀ j, pLD γ (Fin.natAdd W j) =
          loadConstIfPerm bS N (Fin.addCases (fun _ : Fin 1 ↦ γ 0) (fun _ : Fin bS ↦ 0)) (Fin.natAdd 1 j) := fun j ↦ by
        unfold pLD loadConstIfPerm; dsimp only [Equiv.coe_fn_mk]
        rw [Fin.addCases_right, Fin.addCases_right, hγ0 j,
          show (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun _ : Fin 1 ↦ γ 0) (fun _ : Fin bS ↦ 0)) 0 = γ 0 from by
            rw [show (0 : Fin (1 + bS)) = Fin.castAdd bS (0 : Fin 1) from rfl, Fin.addCases_left]]
        rw [Fin.addCases_right]
      have ht_val : bitsVal (fun j ↦ pLD γ (Fin.natAdd W j)) = if γ 0 = 1 then N % 2 ^ bS else 0 := by
        rw [funext hld_t, bitsVal_loadConstIf_zero]
      have h_t_adm : (fun k ↦ pADM (pLD γ) (Fin.natAdd W k)) = fun k ↦ pLD γ (Fin.natAdd W k) :=
        funext fun _ ↦ by unfold pADM; dsimp only [Equiv.coe_fn_mk]; exact Fin.addCases_right ..
      unfold triStep56Perm; dsimp only [Equiv.coe_fn_mk]
      rw [ite_eq_left hbS]
      refine Fin.addCases
        (fun a ↦ by
          change (pLD (pADN (pADM (pLD γ)))) (Fin.castAdd bS (Fin.castAdd (bS + bS) a)) = _
          unfold pLD pADN pADM; dsimp only [Equiv.coe_fn_mk]
          simp only [Fin.addCases_left])
        (Fin.addCases
          (fun m ↦ by
            change (pLD (pADN (pADM (pLD γ)))) (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m))) = _
            have h1 : pLD (pADN (pADM (pLD γ))) (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m))) =
                pADM (pLD γ) (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS m))) := by
              unfold pLD pADN; dsimp only [Equiv.coe_fn_mk]
              simp only [Fin.addCases_left, Fin.addCases_right]
            rw [h1]; unfold pADM; dsimp only [Equiv.coe_fn_mk]
            simp only [Fin.addCases_left, Fin.addCases_right]
            have hmv : (fun x ↦ pLD γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS x)))) =
                fun x ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.castAdd bS x))) :=
              funext fun _ ↦ by unfold pLD; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left]
            rw [hmv, ht_val]
            have h0eq : γ (Fin.castAdd bS (0 : Fin W)) = γ 0 := rfl
            by_cases hc : γ 0 = 1
            · rw [ite_eq_left hc, ite_eq_left (h0eq.symm ▸ hc), ite_eq_right Bool.false_ne_true, h_mod_add]
            · rw [ite_eq_right hc, ite_eq_right (h0eq.symm ▸ hc)])
          (fun u ↦ by
            change (pLD (pADN (pADM (pLD γ)))) (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u))) = _
            have h1 : pLD (pADN (pADM (pLD γ))) (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u))) =
                pADN (pADM (pLD γ)) (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS u))) := by
              unfold pLD; dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left]
            rw [h1]; unfold pADN; dsimp only [Equiv.coe_fn_mk]
            simp only [Fin.addCases_left, Fin.addCases_right]
            have huv : (fun x ↦ pADM (pLD γ) (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS x)))) =
                fun x ↦ γ (Fin.castAdd bS (Fin.natAdd 1 (Fin.natAdd bS x))) := funext fun _ ↦ by
              unfold pADM pLD; dsimp only [Equiv.coe_fn_mk]
              simp only [Fin.addCases_left, Fin.addCases_right]
            rw [huv, h_t_adm, ht_val]
            have h0eq : γ (Fin.castAdd bS (0 : Fin W)) = γ 0 := rfl
            by_cases hc : γ 0 = 1
            · rw [ite_eq_left hc, ite_eq_left (h0eq.symm ▸ hc), ite_eq_right Bool.false_ne_true, h_mod_add]
            · rw [ite_eq_right hc, ite_eq_right (h0eq.symm ▸ hc)])) i
    cases inv
    · have h12 := CleanSim.seq h_f_a hld haddM
      have h13 := CleanSim.seq h_f_a h12 haddN
      have h14 := CleanSim.seq h_f_a h13 hld
      simp only [bpu_mul''] at h14
      exact CleanSim.dropAnc_perm rIMN rTempB rAddAncB h_imn_t h_imn_a hta _ _ _ h14 h_p56_anc h_fwd_act
    · have h12 := CleanSim.seq h_f_a hld hsubN
      have h13 := CleanSim.seq h_f_a h12 hsubM
      have h14 := CleanSim.seq h_f_a h13 hld
      simp only [bpu_mul''] at h14
      have heq_symm : pLD * (pADM.symm * (pADN.symm * pLD)) = (pLD * (pADN * (pADM * pLD))).symm := by
        have hld_s : pLD.symm = pLD := Equiv.ext fun x ↦ pLD.symm_apply_eq.mpr (pLD.left_inv x).symm
        calc pLD * (pADM.symm * (pADN.symm * pLD))
            = pLD⁻¹ * (pADM⁻¹ * (pADN⁻¹ * pLD⁻¹)) := by rw [← hld_s]; rfl
          _ = (pLD * (pADN * (pADM * pLD)))⁻¹ := by
                simp only [_root_.mul_inv_rev, mul_assoc]
          _ = (pLD * (pADN * (pADM * pLD))).symm := rfl
      rw [heq_symm] at h14
      exact CleanSim.dropAnc_perm_symm rIMN rTempB rAddAncB h_imn_t h_imn_a hta _ _ _ h14 h_p56_anc h_fwd_act
  · simp only [hbS, ↓reduceDIte, triStep56Perm, ite_eq_right hbS]
    cases inv
    · change CleanSim rIMN (rTempB.concat rAddAncB hta) (bitPermUnitary (1 : Equiv.Perm (BitAssignment (1 + (bS + bS))))) .identity
      rw [bpu_one'']; exact CleanSim.identity rIMN (rTempB.concat rAddAncB hta) h_imn_s
    · change CleanSim rIMN (rTempB.concat rAddAncB hta) (bitPermUnitary (1 : Equiv.Perm (BitAssignment (1 + (bS + bS)))).symm) .identity
      have h1s : (1 : Equiv.Perm (BitAssignment (1 + (bS + bS)))).symm = 1 := rfl
      rw [h1s, bpu_one'']
      exact CleanSim.identity rIMN (rTempB.concat rAddAncB hta) h_imn_s

end QuantumComputation.THC
