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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.CleanCombinators
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareBuild
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareTriSymm

/-!
# Exact Unitaries, Gate Counts, and `CleanSim` for `triSymmDyn` / `triSymmInvDyn`

Composes the 7 factored steps from `PrepareTriSymm.lean` + `triDecodeDyn`/`triDecodeInvDyn`:
- Target width `triTargetWidth nF bS nS := nF + 1 + bS + bS + nS + 3`:
  `rIdx(nF) ⊕ rIs2(1) ⊕ rMu(bS) ⊕ rNu(bS) ⊕ rRem(nS) ⊕ rSig(1) ⊕ rTau(1) ⊕ rSw(1)`.
- Scratch width `triScratchWidth nF bS nS := max (3 * nS) (max (2 * nF) (2 * bS + 1))`.
- Proves exact `count_T ≤ 4*nF + 8*nS + triDecodeTCost (thcBNu M) nS + 16*bS + 8`,
  `count_TOFF = 0`, `star_triSymmUnitary`, `triSymmDyn_cleanSim`, and `triSymmInvDyn_cleanSim`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Small Permutation / `CleanSim` Helpers -/

theorem thcBNu_le_thcNS (M : ℕ) : thcBNu M ≤ thcNS M := by
  unfold thcBNu thcNS
  apply Nat.clog_mono_right
  cases M with
  | zero => simp
  | succ m =>
    rw [Nat.le_div_iff_mul_le (by decide)]
    have : 2 ≤ m + 2 := by omega
    calc (m + 1) * 2 ≤ (m + 1) * (m + 2) := Nat.mul_le_mul_left _ this
      _ = (m + 1) * (m + 1 + 1) := rfl

theorem thcTriLowZero_lt_thcNS (M j : ℕ) (hj : j < thcBNu M) :
    triLowZero j < thcNS M := by
  have := thcBNu_le_thcNS M
  unfold triLowZero; omega

theorem thcNS_le_thcNFlat (N M : ℕ) : thcNS M ≤ thcNFlat N M := by
  unfold thcNS thcNFlat thcNumTerms
  exact Nat.clog_mono_right 2 (Nat.le_add_left _ _)

private theorem bpu_ket' {k : ℕ} (p : Equiv.Perm (BitAssignment k)) (γ : BitAssignment k) :
    (bitPermUnitary p).1 *ᵥ ket γ = ket (p γ) := by
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) p γ
  rw [QRegister.whole_embedUnitary] at h
  rw [h]; congr 1; funext i
  exact writeReg_apply_reg γ (QRegister.whole k) (p γ) i

private theorem bpu_mul' {k : ℕ} (p q : Equiv.Perm (BitAssignment k)) :
    bitPermUnitary p * bitPermUnitary q = bitPermUnitary (p * q) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, bpu_ket', bpu_ket', bpu_ket']; rfl

private theorem bpu_eq_of_pointwise {k : ℕ} {p q : Equiv.Perm (BitAssignment k)}
    (h : ∀ γ x, p γ x = q γ x) : bitPermUnitary p = bitPermUnitary q :=
  congrArg bitPermUnitary (Equiv.ext fun γ ↦ funext fun x ↦ h γ x)

private theorem bpu_one' {k : ℕ} : bitPermUnitary (1 : Equiv.Perm (BitAssignment k)) = 1 := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [bpu_ket', OneMemClass.coe_one, Matrix.one_mulVec]; rfl

private theorem bpu_star {k : ℕ} (p : Equiv.Perm (BitAssignment k)) :
    star (bitPermUnitary p) = bitPermUnitary p.symm := by
  have hmul : bitPermUnitary p.symm * bitPermUnitary p = 1 := by
    rw [bpu_mul']
    have : p.symm * p = 1 := Equiv.ext fun γ ↦ p.symm_apply_apply γ
    rw [this, bpu_one']
  have h1 : star (bitPermUnitary p) * bitPermUnitary p = 1 :=
    Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary p).2.1)
  have h2 : bitPermUnitary p * star (bitPermUnitary p) = 1 :=
    Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary p).2.2)
  calc star (bitPermUnitary p)
      = 1 * star (bitPermUnitary p) := (one_mul _).symm
    _ = (bitPermUnitary p.symm * bitPermUnitary p) * star (bitPermUnitary p) := by rw [hmul]
    _ = bitPermUnitary p.symm * (bitPermUnitary p * star (bitPermUnitary p)) := mul_assoc ..
    _ = bitPermUnitary p.symm := by rw [h2, mul_one]

private theorem bpu_invol_star {k : ℕ} (p : Equiv.Perm (BitAssignment k))
    (hinv : ∀ γ, p (p γ) = γ) :
    star (bitPermUnitary p) = bitPermUnitary p := by
  rw [bpu_star]; congr 1
  exact Equiv.ext fun γ ↦ p.injective (by simp [hinv γ])

private theorem embedUnitary_star' {k n : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k)) :
    star (r.embedUnitary U) = r.embedUnitary (star U) := by
  apply Subtype.ext
  change (r.embedMatrix U.1)ᴴ = r.embedMatrix (U.1ᴴ)
  exact (QRegister.embedMatrix_conjTranspose r U.1).symm

private theorem embedUnitary_one' {k n : ℕ} (r : QRegister k n) :
    r.embedUnitary (1 : Unitary (2 ^ k)) = 1 := by
  apply Subtype.ext; simp [QRegister.embedUnitary_val]

private theorem embed_perm_ket_eq' {k n : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k))
    (f : BitAssignment k → BitAssignment k)
    (hU : ∀ α, U.1 *ᵥ ket α = ket (f α)) (γ : BitAssignment n) :
    (r.embedUnitary U).1 *ᵥ ket γ = ket (writeReg γ r (f fun j ↦ γ (r j))) := by
  rw [embedUnitary_mulVec_ket]
  have hterm : ∀ l : Fin (2 ^ k),
      U.1 l (localIdx r γ) = (U.1 *ᵥ ket (fun j ↦ γ (r j))) l := fun l ↦ by
    have : localIdx r γ = (basisBits k).symm (fun j ↦ γ (r j)) := rfl
    rw [this]; simp [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply]
  simp_rw [hterm, hU, ket, basisState]
  rw [Finset.sum_eq_single ((basisBits k).symm (f fun j ↦ γ (r j)))]
  · simp [Equiv.apply_symm_apply]
  · intro l _ hl; simp [hl]
  · simp

private theorem hadAll_eval_herm' {w : ℕ} (r : QRegister w w) (hnd : ∀ i j, r i = r j → i = j) :
    star (hadAll r).eval = (hadAll r).eval := by
  have _ := hnd
  apply Subtype.ext
  change (hadAll r).eval.1ᴴ = (hadAll r).eval.1
  have hsq : ∀ l : List (Fin w), l.Nodup →
      (l.foldr (fun q acc ↦ Circuit.H (r q) ;;ᶜ acc) .identity).eval.1ᴴ =
      (l.foldr (fun q acc ↦ Circuit.H (r q) ;;ᶜ acc) .identity).eval.1 := by
    intro l hndL; induction l with
    | nil => simp
    | cons q qs ih =>
      have hq_not : q ∉ qs := (List.nodup_cons.mp hndL).1
      have hH_h : (Circuit.H (r q)).eval.1ᴴ = (Circuit.H (r q)).eval.1 := by
        rw [Circuit.H, Circuit.eval_gate, QRegister.embedUnitary_val,
          ← QRegister.embedMatrix_conjTranspose]
        congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [PrimitiveGate.eval, Qubit.H]
      have hcomm : ∀ (rs : List (Fin w)), q ∉ rs →
          (Circuit.H (r q)).eval.1 *
            (rs.foldr (fun j acc ↦ Circuit.H (r j) ;;ᶜ acc) .identity).eval.1 =
          (rs.foldr (fun j acc ↦ Circuit.H (r j) ;;ᶜ acc) .identity).eval.1 *
            (Circuit.H (r q)).eval.1 := by
        intro rs hqr; induction rs with
        | nil => simp
        | cons s ss ihs =>
          simp only [List.mem_cons, not_or] at hqr
          have hne : r q ≠ r s := fun heq ↦ hqr.1 (r.wires.injective heq)
          have hcs : (Circuit.H (r q)).eval.1 * (Circuit.H (r s)).eval.1 =
              (Circuit.H (r s)).eval.1 * (Circuit.H (r q)).eval.1 := by
            rw [Circuit.H, Circuit.H, Circuit.eval_gate, Circuit.eval_gate,
              QRegister.embedUnitary_val, QRegister.embedUnitary_val]
            exact QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton (r q))
              (QRegister.singleton (r s)) (QRegister.singleton_disjoint hne) _ _
          simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul]
          change (Circuit.H (r q)).eval.1 * (_ * (Circuit.H (r s)).eval.1) =
            (_ * (Circuit.H (r s)).eval.1) * (Circuit.H (r q)).eval.1
          rw [← Matrix.mul_assoc, ihs hqr.2, Matrix.mul_assoc, hcs, ← Matrix.mul_assoc]
      simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul,
        Matrix.conjTranspose_mul, ih (List.nodup_cons.mp hndL).2]
      change (Circuit.H (r q)).eval.1ᴴ * _ = _ * (Circuit.H (r q)).eval.1
      rw [hH_h, hcomm qs hq_not]
  exact hsq (List.finRange w) (List.nodup_finRange w)

private theorem regEqCast_apply {a b n : ℕ} (r : QRegister a n) (h : a = b) (i : Fin b) :
    regEqCast r h i = r ⟨i.val, h ▸ i.isLt⟩ := rfl

theorem sliceReg_disjoint_left {a n m : ℕ} (r : QRegister a n) (s : QRegister m n)
    (h : r.DisjointWires s) (off w : ℕ) (hfit : off + w ≤ a) :
    (sliceReg r off w hfit).DisjointWires s := by
  rw [QRegister.disjoint_iff]; intro i j; exact h.ne ⟨off + i.val, by omega⟩ j

theorem sliceReg_disjoint_right {a n m : ℕ} (s : QRegister m n) (r : QRegister a n)
    (h : s.DisjointWires r) (off w : ℕ) (hfit : off + w ≤ a) :
    s.DisjointWires (sliceReg r off w hfit) :=
  (sliceReg_disjoint_left r s h.symm off w hfit).symm

theorem sliceReg_disjoint_slice {a n : ℕ} (r : QRegister a n)
    (o₁ w₁ o₂ w₂ : ℕ) (h₁ : o₁ + w₁ ≤ a) (h₂ : o₂ + w₂ ≤ a)
    (hsep : o₁ + w₁ ≤ o₂ ∨ o₂ + w₂ ≤ o₁) :
    (sliceReg r o₁ w₁ h₁).DisjointWires (sliceReg r o₂ w₂ h₂) := by
  rw [QRegister.disjoint_iff]; intro i j heq
  have hv := congrArg Fin.val (r.wires.injective heq)
  dsimp at hv; omega

/-! ### `cnotCopyCirc` Permutation, Eval Equality & `CleanSim` -/

def cnotCopyPerm (w : ℕ) : Equiv.Perm (BitAssignment (w + w)) :=
  let fn (γ : BitAssignment (w + w)) : BitAssignment (w + w) :=
    Fin.addCases (fun i ↦ γ (Fin.castAdd w i))
      (fun j ↦ γ (Fin.natAdd w j) + γ (Fin.castAdd w j))
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    funext q; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
    · dsimp only [fn]; rw [Fin.addCases_left, Fin.addCases_left]
    · dsimp only [fn]; rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_left,
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
  ⟨fn, fn, hinv, hinv⟩

theorem cnotCopyPerm_invol (w : ℕ) (γ : BitAssignment (w + w)) :
    cnotCopyPerm w (cnotCopyPerm w γ) = γ :=
  (cnotCopyPerm w).left_inv γ

theorem ket_cnotCopyCirc_list {w n : ℕ} (rSrc rDst : QRegister w n)
    (h : rSrc.DisjointWires rDst) :
    ∀ (l : List (Fin w)), l.Nodup → ∀ (β : BitAssignment n),
      (l.foldr (fun i acc ↦ Circuit.CNOT (rSrc i) (rDst i) (h.ne i i) ;;ᶜ acc) .identity).eval.1 *ᵥ
          ket β =
        ket (fun q ↦
          match l.find? (fun j ↦ decide (rDst j = q)) with
          | some j => β q + β (rSrc j)
          | none => β q)
  | [], _, β => by simp only [List.foldr_nil, Circuit.eval_identity, OneMemClass.coe_one, Matrix.one_mulVec, List.find?_nil]
  | i :: is, hnd, β => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons, Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    rw [ket_CNOT, ket_cnotCopyCirc_list rSrc rDst h is hnd.2 _]
    congr 1; funext q
    by_cases hqi : rDst i = q
    · subst hqi
      have hfind_none : is.find? (fun j ↦ decide (rDst j = rDst i)) = none := by
        rw [List.find?_eq_none]; intro j hj
        simp only [decide_eq_true_eq]
        exact fun heq ↦ hnd.1 (rDst.wires.injective heq ▸ hj)
      have hfi : is.find? (fun x ↦ decide (x = i)) = none := by
        rw [List.find?_eq_none]; intro j hj; simp [show j ≠ i from fun heq ↦ hnd.1 (heq ▸ hj)]
      have hsrc_ne : rSrc i ≠ rDst i := h.ne i i
      simp [List.find?_cons, hfind_none, hfi, Function.update_self, Function.update_of_ne hsrc_ne]
    · have hne : q ≠ rDst i := fun heq ↦ hqi heq.symm
      cases hf : is.find? (fun j ↦ decide (rDst j = q)) with
      | none => simp [List.find?_cons, decide_eq_false hqi, hf, Function.update_of_ne hne]
      | some j =>
        have hsrc_ne : rSrc j ≠ rDst i := h.ne j i
        simp [List.find?_cons, decide_eq_false hqi, hf, Function.update_of_ne hne,
          Function.update_of_ne hsrc_ne]

theorem cnotCopyCirc_eval_eq {w n : ℕ} (rSrc rDst : QRegister w n)
    (h : rSrc.DisjointWires rDst) :
    (cnotCopyCirc rSrc rDst h).eval.1 =
      ((rSrc.concat rDst h).embedUnitary (bitPermUnitary (cnotCopyPerm w))).1 := by
  apply matrix_ext_ket; intro β
  unfold cnotCopyCirc
  rw [ket_cnotCopyCirc_list rSrc rDst h (List.finRange w) (List.nodup_finRange w) β,
    embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1; funext q
  by_cases hqd : q ∈ Set.range rDst.wires
  · rcases hqd with ⟨j, rfl⟩
    have hj : rDst j = (rSrc.concat rDst h) (Fin.natAdd w j) := (QRegister.concat_apply_right ..).symm
    have hfind : (List.finRange w).find? (fun k ↦ decide (rDst k = rDst j)) = some j := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp, (List.finRange w).take j.val, (List.finRange w).drop (j.val + 1), ?_, ?_⟩
      · have hsplit := List.take_append_drop j.val (List.finRange w)
        have hdrop : (List.finRange w).drop j.val = j :: (List.finRange w).drop (j.val + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp)]
          congr 1; simp [List.getElem_finRange]
        rw [← hdrop]; exact hsplit.symm
      · intro k hk
        have hlt : k.val < j.val := by
          rcases List.mem_iff_getElem.mp hk with ⟨t, ht, rfl⟩
          simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
          have ht1 : t < j.val := ht.1
          simpa [List.getElem_take, List.getElem_finRange] using ht1
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro heq
        have := congrArg Fin.val (rDst.wires.injective heq)
        omega
    rw [hfind]; dsimp only
    rw [hj, writeReg_apply_reg]; unfold cnotCopyPerm; dsimp only [Equiv.coe_fn_mk]
    rw [Fin.addCases_right, QRegister.concat_apply_right, QRegister.concat_apply_left]
  · have hfind : (List.finRange w).find? (fun k ↦ decide (rDst k = q)) = none := by
      rw [List.find?_eq_none]; intro k _; simp only [decide_eq_true_eq]
      exact fun heq ↦ hqd ⟨k, heq⟩
    rw [hfind]; dsimp only
    by_cases hqs : q ∈ Set.range rSrc.wires
    · rcases hqs with ⟨i, rfl⟩
      have hi : rSrc i = (rSrc.concat rDst h) (Fin.castAdd w i) := (QRegister.concat_apply_left ..).symm
      rw [hi, writeReg_apply_reg]; unfold cnotCopyPerm; dsimp only [Equiv.coe_fn_mk]
      rw [Fin.addCases_left, QRegister.concat_apply_left]
    · have hnot : q ∉ Set.range (rSrc.concat rDst h).wires := fun ⟨idx, hidx⟩ ↦
        Fin.addCases
          (fun i hi ↦ hqs ⟨i, by rw [← QRegister.concat_apply_left rSrc rDst h i]; exact hi⟩)
          (fun j hj ↦ hqd ⟨j, by rw [← QRegister.concat_apply_right rSrc rDst h j]; exact hj⟩) idx hidx
      exact (writeReg_apply_of_not_mem _ _ _ _ hnot).symm

theorem cnotCopyCirc_cleanSim {Var : Type} [DecidableEq Var] {w n m : ℕ}
    (rSrc rDst : QRegister w n) (rScr : QRegister m n)
    (h : rSrc.DisjointWires rDst)
    (hdisj : (rSrc.concat rDst h).DisjointWires rScr) :
    CleanSim (rSrc.concat rDst h) rScr (bitPermUnitary (cnotCopyPerm w))
      (.circuit (Var := Var) (cnotCopyCirc rSrc rDst h)) :=
  CleanSim.ofCircuit_eq _ _ hdisj _ _ (cnotCopyCirc_eval_eq rSrc rDst h)

/-! ### `xorConstCirc` Permutation & `CleanSim` -/

def xorConstPerm (w c : ℕ) : Equiv.Perm (BitAssignment w) :=
  let fn (γ : BitAssignment w) : BitAssignment w :=
    fun i ↦ γ i + ((c.testBit i.val).toNat : ZMod 2)
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    funext i; dsimp only [fn]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  ⟨fn, fn, hinv, hinv⟩

theorem xorConstPerm_invol (w c : ℕ) (γ : BitAssignment w) :
    xorConstPerm w c (xorConstPerm w c γ) = γ :=
  (xorConstPerm w c).left_inv γ

theorem xorConstCirc_cleanSim {Var : Type} [DecidableEq Var] {w n m : ℕ}
    (r : QRegister w n) (c : ℕ) (rScr : QRegister m n) (hdisj : r.DisjointWires rScr) :
    CleanSim r rScr (bitPermUnitary (xorConstPerm w c))
      (.circuit (Var := Var) (xorConstCirc r c)) := by
  refine CleanSim.ofCircuit_eq _ _ hdisj _ _ (matrix_ext_ket fun β ↦ ?_)
  unfold xorConstCirc
  rw [ket_xorConstCirc_aux r c (List.finRange w) β (List.nodup_finRange w),
    embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1; funext q
  by_cases hq : q ∈ Set.range r.wires
  · rcases hq with ⟨i, rfl⟩
    rw [writeReg_apply_reg]; unfold xorConstPerm; dsimp only [Equiv.coe_fn_mk]
    by_cases ht : c.testBit i.val = true
    · rw [ite_eq_left ⟨i, List.mem_finRange i, rfl, ht⟩, ht]; simp [Bool.toNat_true]
    · have hno : ¬∃ j ∈ List.finRange w, r j = r i ∧ c.testBit j.val = true := by
        rintro ⟨j, _, hj, hjt⟩; exact ht ((r.wires.injective hj) ▸ hjt)
      rw [ite_eq_right hno, show c.testBit i.val = false by cases hb : c.testBit i.val <;> simp_all]
      simp [Bool.toNat_false]
  · have hno : ¬∃ j ∈ List.finRange w, r j = q ∧ c.testBit j.val = true := by
      rintro ⟨j, _, hj, _⟩; exact hq ⟨j, hj⟩
    rw [ite_eq_right hno, writeReg_apply_of_not_mem _ _ _ _ hq]

/-! ### `loadConstIfCirc` Permutation & `CleanSim` -/

def loadConstIfPerm (w c : ℕ) : Equiv.Perm (BitAssignment (1 + w)) :=
  let fn (γ : BitAssignment (1 + w)) : BitAssignment (1 + w) :=
    Fin.addCases (fun i ↦ γ (Fin.castAdd w i))
      (fun j ↦ γ (Fin.natAdd 1 j) + γ 0 * ((c.testBit j.val).toNat : ZMod 2))
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    have h0 : fn γ 0 = γ 0 := by
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd w 0) = γ 0
      rw [Fin.addCases_left]; rfl
    funext q; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
    · change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd w i) = _
      rw [Fin.addCases_left]
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd w i) = _
      rw [Fin.addCases_left]
    · change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 j) = _
      rw [Fin.addCases_right, h0]
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 j) + _ = _
      rw [Fin.addCases_right, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  ⟨fn, fn, hinv, hinv⟩

theorem loadConstIfPerm_invol (w c : ℕ) (γ : BitAssignment (1 + w)) :
    loadConstIfPerm w c (loadConstIfPerm w c γ) = γ :=
  (loadConstIfPerm w c).left_inv γ

theorem ket_loadConstIfCirc_list {w n : ℕ} (ctrl : Wire n) (c : ℕ) (r : QRegister w n)
    (h : (QRegister.singleton ctrl).DisjointWires r) :
    ∀ (l : List (Fin w)), l.Nodup → ∀ (β : BitAssignment n),
      (l.foldr
        (fun i acc ↦ if c.testBit i.val then
          Circuit.CNOT ctrl (r i) (by change ctrl ≠ r.wires i; exact h.ne 0 i) ;;ᶜ acc
         else acc) .identity).eval.1 *ᵥ ket β =
      ket (fun q ↦ if ∃ j ∈ l, r j = q ∧ c.testBit j.val = true then β q + β ctrl else β q)
  | [], _, β => by simp only [List.foldr_nil, Circuit.eval_identity, OneMemClass.coe_one, Matrix.one_mulVec, List.not_mem_nil, false_and, exists_false, ↓reduceIte]
  | i :: is, hnd, β => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases ht : c.testBit i.val = true
    · rw [ite_eq_left ht, Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        ket_CNOT, ket_loadConstIfCirc_list ctrl c r h is hnd.2 _]
      congr 1; funext q
      have hctrl_ne : ctrl ≠ r i := h.ne 0 i
      by_cases hqi : q = r i
      · subst hqi
        have hno : ¬∃ j ∈ is, r j = r i ∧ c.testBit j.val = true := by
          rintro ⟨j, hj, heq, _⟩; exact hnd.1 (r.wires.injective heq ▸ hj)
        have hni : i ∉ is := hnd.1
        simp [hni, Function.update_self, ht]
      · simp only [Function.update_of_ne hqi, Function.update_of_ne hctrl_ne, List.mem_cons]
        have hiff : (∃ j, (j = i ∨ j ∈ is) ∧ r j = q ∧ c.testBit j.val = true) ↔
            ∃ j ∈ is, r j = q ∧ c.testBit j.val = true := by
          constructor
          · rintro ⟨j, rfl | hj, heq, htj⟩
            · exact absurd heq.symm hqi
            · exact ⟨j, hj, heq, htj⟩
          · rintro ⟨j, hj, heq, htj⟩; exact ⟨j, Or.inr hj, heq, htj⟩
        rw [if_congr hiff rfl rfl]
    · rw [ite_eq_right ht, ket_loadConstIfCirc_list ctrl c r h is hnd.2 β]
      congr 1; funext q
      have hiff : (∃ j ∈ is, r j = q ∧ c.testBit j.val = true) ↔
          ∃ j ∈ i :: is, r j = q ∧ c.testBit j.val = true := by
        constructor
        · rintro ⟨j, hj, heq, htj⟩; exact ⟨j, List.mem_cons_of_mem i hj, heq, htj⟩
        · rintro ⟨j, hj, heq, htj⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact absurd htj ht
          · exact ⟨j, hj', heq, htj⟩
      rw [if_congr hiff rfl rfl]

theorem loadConstIfCirc_cleanSim {Var : Type} [DecidableEq Var] {w n m : ℕ}
    (ctrl : Wire n) (c : ℕ) (r : QRegister w n) (rScr : QRegister m n)
    (h : (QRegister.singleton ctrl).DisjointWires r)
    (hdisj : ((QRegister.singleton ctrl).concat r h).DisjointWires rScr) :
    CleanSim ((QRegister.singleton ctrl).concat r h) rScr (bitPermUnitary (loadConstIfPerm w c))
      (.circuit (Var := Var) (loadConstIfCirc ctrl c r h)) := by
  refine CleanSim.ofCircuit_eq _ _ hdisj _ _ (matrix_ext_ket fun β ↦ ?_)
  unfold loadConstIfCirc
  rw [ket_loadConstIfCirc_list ctrl c r h (List.finRange w) (List.nodup_finRange w) β,
    embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1; funext q
  by_cases hqr : q ∈ Set.range r.wires
  · rcases hqr with ⟨j, rfl⟩
    have hj : r j = ((QRegister.singleton ctrl).concat r h) (Fin.natAdd 1 j) :=
      (QRegister.concat_apply_right ..).symm
    have h0 : ctrl = ((QRegister.singleton ctrl).concat r h) 0 := by
      change ctrl = ((QRegister.singleton ctrl).concat r h) (Fin.castAdd w 0)
      rw [QRegister.concat_apply_left]; rfl
    rw [hj, writeReg_apply_reg]; unfold loadConstIfPerm; dsimp only [Equiv.coe_fn_mk]
    rw [Fin.addCases_right, ← hj, ← h0]
    by_cases ht : c.testBit j.val = true
    · rw [ite_eq_left ⟨j, List.mem_finRange j, rfl, ht⟩, ht]; simp [Bool.toNat_true]
    · have hno : ¬∃ k ∈ List.finRange w, r k = r j ∧ c.testBit k.val = true := by
        rintro ⟨k, _, hk, hkt⟩; exact ht ((r.wires.injective hk) ▸ hkt)
      rw [ite_eq_right hno, show c.testBit j.val = false by cases hb : c.testBit j.val with | true => exact absurd hb ht | false => rfl]
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero]
  · have hno : ¬∃ k ∈ List.finRange w, r k = q ∧ c.testBit k.val = true := by
      rintro ⟨k, _, hk, _⟩; exact hqr ⟨k, hk⟩
    rw [ite_eq_right hno]
    by_cases hqc : q = ctrl
    · have h0 : ((QRegister.singleton ctrl).concat r h) (Fin.castAdd w 0) = q := by
        rw [QRegister.concat_apply_left]; exact hqc.symm
      rw [← h0, writeReg_apply_reg]; unfold loadConstIfPerm; dsimp only [Equiv.coe_fn_mk]
      rw [Fin.addCases_left, h0]
    · have hnot : q ∉ Set.range ((QRegister.singleton ctrl).concat r h).wires := fun ⟨idx, hidx⟩ ↦
        Fin.addCases
          (fun i hi ↦ by
            cases Subsingleton.elim i 0
            rw [QRegister.concat_apply_left, QRegister.singleton_apply] at hi
            exact hqc hi.symm)
          (fun j hj ↦ hqr ⟨j, by rw [← QRegister.concat_apply_right _ _ h j]; exact hj⟩) idx hidx
      exact (writeReg_apply_of_not_mem _ _ _ _ hnot).symm

/-! ### `triCtrlCopy` Permutation & `CleanSim` -/

def triCtrlCopyPerm (w : ℕ) (negCtrl : Bool) : Equiv.Perm (BitAssignment (1 + (w + w))) :=
  let fn (γ : BitAssignment (1 + (w + w))) : BitAssignment (1 + (w + w)) :=
    Fin.addCases (fun i ↦ γ (Fin.castAdd (w + w) i))
      (Fin.addCases (fun s ↦ γ (Fin.natAdd 1 (Fin.castAdd w s)))
        (fun d ↦ γ (Fin.natAdd 1 (Fin.natAdd w d)) +
          (if negCtrl then γ 0 + 1 else γ 0) * γ (Fin.natAdd 1 (Fin.castAdd w d))))
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    have h0 : fn γ 0 = γ 0 := by
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd (w + w) 0) = γ 0
      rw [Fin.addCases_left]; rfl
    funext q; refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun s ↦ ?_) (fun d ↦ ?_)) q
    · change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd (w + w) i) = _
      rw [Fin.addCases_left]
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.castAdd (w + w) i) = _
      rw [Fin.addCases_left]
    · change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.castAdd w s)) = _
      rw [Fin.addCases_right, Fin.addCases_left]
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.castAdd w s)) = _
      rw [Fin.addCases_right, Fin.addCases_left]
    · change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.natAdd w d)) = _
      rw [Fin.addCases_right, Fin.addCases_right, h0]
      change Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.natAdd w d)) +
        (if negCtrl then γ 0 + 1 else γ 0) *
          Fin.addCases (motive := fun _ ↦ ZMod 2) _ _ (Fin.natAdd 1 (Fin.castAdd w d)) = _
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
      exact (add_assoc _ _ _).trans ((congrArg (_ + ·) (CharTwo.add_self_eq_zero _)).trans (add_zero _))
  ⟨fn, fn, hinv, hinv⟩

theorem triCtrlCopyPerm_invol (w : ℕ) (negCtrl : Bool) (γ : BitAssignment (1 + (w + w))) :
    triCtrlCopyPerm w negCtrl (triCtrlCopyPerm w negCtrl γ) = γ :=
  (triCtrlCopyPerm w negCtrl).left_inv γ

theorem triCtrlCopy_cleanSim {Var : Type} [DecidableEq Var] {w n m : ℕ} (v : Var)
    (negCtrl : Bool) (ctrl : Wire n) (rSrc rDst rMask : QRegister w n) (rWork : QRegister m n)
    (hcs : (QRegister.singleton ctrl).DisjointWires rSrc)
    (hcd : (QRegister.singleton ctrl).DisjointWires rDst)
    (hsd : rSrc.DisjointWires rDst)
    (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
    (hsm : rSrc.DisjointWires rMask)
    (hdm : rDst.DisjointWires rMask)
    (hcw : (QRegister.singleton ctrl).DisjointWires rWork)
    (hsw : rSrc.DisjointWires rWork)
    (hdw : rDst.DisjointWires rWork)
    (hmw : rMask.DisjointWires rWork) :
    let h_sd_c := disjoint_concat_right hsd hcs hcd
    let rBase := (QRegister.singleton ctrl).concat (rSrc.concat rDst hsd) h_sd_c
    let h_bm : rBase.DisjointWires rMask :=
      disjoint_concat_left h_sd_c hcm (disjoint_concat_left hsd hsm hdm)
    let h_bw : rBase.DisjointWires rWork :=
      disjoint_concat_left h_sd_c hcw (disjoint_concat_left hsd hsw hdw)
    CleanSim rBase (rMask.concat rWork hmw)
      (bitPermUnitary (triCtrlCopyPerm w negCtrl))
      (triCtrlCopy (Var := Var) v negCtrl ctrl rSrc rDst rMask hcs hcm hsm hdm.symm) := by
  intro h_sd_c rBase h_bm h_bw
  let rMD := rMask.concat rDst hdm.symm
  let πBody : Equiv.Perm (BitAssignment ((1 + (w + w)) + w)) :=
    let fn (γ : BitAssignment ((1 + (w + w)) + w)) : BitAssignment ((1 + (w + w)) + w) :=
      Fin.addCases
        (Fin.addCases (fun i ↦ γ (Fin.castAdd w (Fin.castAdd (w + w) i)))
          (Fin.addCases (fun s ↦ γ (Fin.castAdd w (Fin.natAdd 1 (Fin.castAdd w s))))
            (fun d ↦ γ (Fin.castAdd w (Fin.natAdd 1 (Fin.natAdd w d))) + γ (Fin.natAdd (1 + (w + w)) d))))
        (fun j ↦ γ (Fin.natAdd (1 + (w + w)) j))
    have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
      funext q
      refine Fin.addCases
        (Fin.addCases (fun i ↦ by dsimp only [fn]; simp only [Fin.addCases_left])
          (Fin.addCases (fun s ↦ by dsimp only [fn]; simp only [Fin.addCases_left, Fin.addCases_right])
            (fun d ↦ by
              dsimp only [fn]; simp only [Fin.addCases_left, Fin.addCases_right]
              exact (add_assoc _ _ _).trans ((congrArg (_ + ·) (CharTwo.add_self_eq_zero _)).trans (add_zero _)))))
        (fun j ↦ by dsimp only [fn]; simp only [Fin.addCases_right]) q
    ⟨fn, fn, hinv, hinv⟩
  have hbody_cs : CleanSim (rBase.concat rMask h_bm) rWork (bitPermUnitary πBody)
      (.circuit (Var := Var) (cnotCopyCirc rMask rDst hdm.symm)) := by
    have hU : (rBase.concat rMask h_bm).embedUnitary (bitPermUnitary πBody) =
        rMD.embedUnitary (bitPermUnitary (cnotCopyPerm w)) := by
      apply Subtype.ext; apply matrix_ext_ket; intro β
      rw [embedUnitary_bitPermUnitary_mulVec_ket, embedUnitary_bitPermUnitary_mulVec_ket]
      congr 1; funext q
      by_cases hqd : q ∈ Set.range rDst.wires
      · rcases hqd with ⟨d, rfl⟩
        have h1 : (rBase.concat rMask h_bm) (Fin.castAdd w (Fin.natAdd 1 (Fin.natAdd w d))) = rDst d := by
          rw [QRegister.concat_apply_left]; dsimp only [rBase]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        have h2 : rDst d = rMD (Fin.natAdd w d) := (QRegister.concat_apply_right ..).symm
        rw [← h1, writeReg_apply_reg, h1, h2, writeReg_apply_reg]
        unfold πBody cnotCopyPerm; dsimp only [Equiv.coe_fn_mk]
        simp only [Fin.addCases_left, Fin.addCases_right]
        congr 2
        · change (rBase.concat rMask h_bm).wires (Fin.castAdd w (Fin.natAdd 1 (Fin.natAdd w d))) =
            rMD.wires (Fin.natAdd w d)
          rw [h1, h2]
        · change (rBase.concat rMask h_bm).wires (Fin.natAdd (1 + (w + w)) d) =
            rMD.wires (Fin.castAdd w d)
          rw [QRegister.concat_apply_right]
          exact (QRegister.concat_apply_left rMask rDst hdm.symm d).symm
      · have hnot : writeReg β (rBase.concat rMask h_bm)
            (πBody (fun j ↦ β ((rBase.concat rMask h_bm) j))) q = β q := by
          by_cases hq : q ∈ Set.range (rBase.concat rMask h_bm).wires
          · rcases hq with ⟨idx, rfl⟩
            rw [writeReg_apply_reg]; unfold πBody; dsimp only [Equiv.coe_fn_mk]
            have hidx_eq : ∀ (x : Fin ((1 + (w + w)) + w)),
                (∀ d : Fin w, x ≠ Fin.castAdd w (Fin.natAdd 1 (Fin.natAdd w d))) →
                Fin.addCases (motive := fun _ ↦ ZMod 2)
                  (Fin.addCases (motive := fun _ ↦ ZMod 2)
                    (fun i ↦ β ((rBase.concat rMask h_bm) (Fin.castAdd w (Fin.castAdd (w + w) i))))
                    (Fin.addCases (motive := fun _ ↦ ZMod 2)
                      (fun s' ↦ β ((rBase.concat rMask h_bm) (Fin.castAdd w (Fin.natAdd 1 (Fin.castAdd w s')))))
                      (fun d ↦ β ((rBase.concat rMask h_bm) (Fin.castAdd w (Fin.natAdd 1 (Fin.natAdd w d)))) +
                        β ((rBase.concat rMask h_bm) (Fin.natAdd (1 + (w + w)) d)))))
                  (fun j ↦ β ((rBase.concat rMask h_bm) (Fin.natAdd (1 + (w + w)) j))) x =
                β ((rBase.concat rMask h_bm) x) := by
              refine Fin.addCases
                (Fin.addCases (fun i _ ↦ by simp [Fin.addCases_left])
                  (Fin.addCases (fun s' _ ↦ by simp [Fin.addCases_left, Fin.addCases_right])
                    (fun d hne ↦ absurd rfl (hne d))))
                (fun j _ ↦ by simp [Fin.addCases_right])
            exact hidx_eq idx fun d hxd ↦ hqd ⟨d, by
              rw [hxd, QRegister.concat_apply_left]; dsimp only [rBase]
              rw [QRegister.concat_apply_right, QRegister.concat_apply_right]⟩
          · exact writeReg_apply_of_not_mem _ _ _ _ hq
        rw [hnot]
        by_cases hqm : q ∈ Set.range rMask.wires
        · rcases hqm with ⟨a, rfl⟩
          have ha : rMask a = rMD (Fin.castAdd w a) := (QRegister.concat_apply_left ..).symm
          rw [ha, writeReg_apply_reg]; unfold cnotCopyPerm; dsimp only [Equiv.coe_fn_mk]
          rw [Fin.addCases_left, ← ha]
        · have hn2 : q ∉ Set.range rMD.wires := fun ⟨idx, hidx⟩ ↦
            Fin.addCases
              (fun a ha ↦ hqm ⟨a, by rw [← QRegister.concat_apply_left rMask rDst hdm.symm a]; exact ha⟩)
              (fun d hd ↦ hqd ⟨d, by rw [← QRegister.concat_apply_right rMask rDst hdm.symm d]; exact hd⟩) idx hidx
          exact (writeReg_apply_of_not_mem _ _ _ _ hn2).symm
    exact CleanSim.ofCircuit_eq _ _ (disjoint_concat_left h_bm h_bw hmw) _ _
      ((cnotCopyCirc_eval_eq rMask rDst hdm.symm).trans (congrArg Subtype.val hU).symm)
  let iCtrl : Fin (1 + (w + w)) := Fin.castAdd (w + w) 0
  let iIn : Fin w → Fin (1 + (w + w)) := fun s ↦ Fin.natAdd 1 (Fin.castAdd w s)
  have hcore := andMaskSub_perm_cleanSim (Var := Var) v ctrl rBase iCtrl
    (by dsimp only [rBase, iCtrl]; rw [QRegister.concat_apply_left]; rfl)
    w rSrc rMask rWork iIn
    (fun s ↦ by dsimp only [rBase, iIn]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left])
    hcs hcm hsm h_bm h_bw hmw πBody
    (fun γ ↦ by unfold πBody; dsimp only [Equiv.coe_fn_mk, iCtrl]; simp [Fin.addCases_left])
    (fun γ s ↦ by unfold πBody; dsimp only [Equiv.coe_fn_mk, iIn]; simp [Fin.addCases_left, Fin.addCases_right])
    (fun γ j ↦ by unfold πBody; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_right])
    hbody_cs
  have hpeq_f : ∀ γ q, πBody (Fin.addCases γ (fun i ↦ γ iCtrl * γ (iIn i))) (Fin.castAdd w q) =
      triCtrlCopyPerm w false γ q := fun γ q ↦ by
    refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun s ↦ ?_) (fun d ↦ ?_)) q
    · unfold triCtrlCopyPerm πBody; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_left]
    · unfold triCtrlCopyPerm πBody; dsimp only [Equiv.coe_fn_mk]; simp [Fin.addCases_left, Fin.addCases_right]
    · unfold triCtrlCopyPerm πBody; dsimp only [Equiv.coe_fn_mk, iCtrl, iIn]
      simp [Fin.addCases_left, Fin.addCases_right]; rfl
  cases negCtrl
  · rw [show triCtrlCopy v false ctrl rSrc rDst rMask hcs hcm hsm hdm.symm =
        andMaskSub v ctrl w rSrc rMask hcs hcm hsm (.circuit (cnotCopyCirc rMask rDst hdm.symm)) from rfl]
    dsimp only at hcore
    rw [bpu_eq_of_pointwise hpeq_f] at hcore
    exact hcore
  · have h_bm_w : rBase.DisjointWires (rMask.concat rWork hmw) := disjoint_concat_right hmw h_bm h_bw
    have hX := CleanSim.ofCircuit_eq (Var := Var) rBase (rMask.concat rWork hmw)
      h_bm_w
      (Circuit.X ctrl) (bitPermUnitary (xorConstPerm (1 + (w + w)) 1)) (by
        apply matrix_ext_ket; intro β
        rw [ket_X, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1; funext q
        by_cases hqc : q = ctrl
        · have h0 : ctrl = rBase (Fin.castAdd (w + w) 0) := by
            dsimp only [rBase]; rw [QRegister.concat_apply_left]; rfl
          rw [hqc, Function.update_self, h0, writeReg_apply_reg]; unfold xorConstPerm
          dsimp only [Equiv.coe_fn_mk]; simp [← h0]
        · rw [Function.update_of_ne hqc]
          by_cases hqb : q ∈ Set.range rBase.wires
          · rcases hqb with ⟨idx, rfl⟩
            have hne0 : idx.val ≠ 0 := fun h0 ↦ hqc (by
              have : idx = Fin.castAdd (w + w) 0 := Fin.ext h0
              rw [this]; dsimp only [rBase]; rw [QRegister.concat_apply_left]; rfl)
            rw [writeReg_apply_reg]; unfold xorConstPerm; dsimp only [Equiv.coe_fn_mk]
            have htb : (1 : ℕ).testBit idx.val = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_eq_of_lt (show 1 < 2 ^ idx.val by
                  have h1 : 1 ≤ idx.val := by omega
                  exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1))]
              simp
            simp [htb]
          · exact (writeReg_apply_of_not_mem _ _ _ _ hqb).symm)
    dsimp only at hcore
    rw [bpu_eq_of_pointwise hpeq_f] at hcore
    have hseq := CleanSim.seq h_bm_w hX (CleanSim.seq h_bm_w hcore hX)
    rw [bpu_mul', bpu_mul'] at hseq
    have htb_pos : ∀ m : ℕ, 1 ≤ m → (1 : ℕ).testBit m = false := fun m hm ↦ by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm))]
      simp
    have hpeq_t : xorConstPerm (1 + (w + w)) 1 * triCtrlCopyPerm w false * xorConstPerm (1 + (w + w)) 1 =
        triCtrlCopyPerm w true := by
      apply Equiv.ext; intro γ; funext q
      refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun s ↦ ?_) (fun d ↦ ?_)) q
      · unfold triCtrlCopyPerm xorConstPerm; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
        cases Subsingleton.elim i 0; simp [Fin.addCases_left, add_assoc, CharTwo.add_self_eq_zero]
      · unfold triCtrlCopyPerm xorConstPerm; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
        simp [Fin.addCases_left, Fin.addCases_right, htb_pos _ (by omega : 1 ≤ 1 + s.val)]
      · unfold triCtrlCopyPerm xorConstPerm; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
        simp only [Fin.addCases_right, Fin.val_natAdd, Fin.val_castAdd,
          Fin.val_zero, show (1 : ℕ).testBit 0 = true from rfl, Bool.toNat_true, Nat.cast_one,
          htb_pos _ (by omega : 1 ≤ 1 + d.val), htb_pos _ (by omega : 1 ≤ 1 + (w + d.val)),
          Bool.toNat_false, Nat.cast_zero, add_zero, ↓reduceIte, Bool.false_eq_true]
    rw [hpeq_t] at hseq
    exact hseq

/-! ### Step 7 Permutation & `CleanSim` (`triStep7`) -/

/-- Swap `(rMu, rSig) ↔ (rNu, rTau)` controlled on `ctrl = 1` on `ctrl(1) ⊕ rMu(bS) ⊕ rNu(bS) ⊕ rSig(1) ⊕ rTau(1)`. -/
def triPairSwapPerm (bS : ℕ) : Equiv.Perm (BitAssignment ((1 + (bS + bS)) + 2)) :=
  let fn (γ : BitAssignment ((1 + (bS + bS)) + 2)) : BitAssignment ((1 + (bS + bS)) + 2) :=
    if γ (Fin.castAdd 2 0) = 1 then
      Fin.addCases
        (Fin.addCases (fun i ↦ γ (Fin.castAdd 2 (Fin.castAdd (bS + bS) i)))
          (Fin.addCases (fun a ↦ γ (Fin.castAdd 2 (Fin.natAdd 1 (Fin.natAdd bS a))))
                        (fun b ↦ γ (Fin.castAdd 2 (Fin.natAdd 1 (Fin.castAdd bS b))))))
        (fun s ↦ if s.val = 0 then γ (Fin.natAdd (1 + (bS + bS)) 1)
                 else γ (Fin.natAdd (1 + (bS + bS)) 0))
    else γ
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    dsimp only [fn]; by_cases hc : γ (Fin.castAdd 2 0) = 1
    · have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2)
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun i ↦ γ (Fin.castAdd 2 (Fin.castAdd (bS + bS) i)))
            (Fin.addCases (motive := fun _ ↦ ZMod 2)
              (fun a ↦ γ (Fin.castAdd 2 (Fin.natAdd 1 (Fin.natAdd bS a))))
              (fun b ↦ γ (Fin.castAdd 2 (Fin.natAdd 1 (Fin.castAdd bS b))))))
          (fun s ↦ if s.val = 0 then γ (Fin.natAdd (1 + (bS + bS)) 1)
                   else γ (Fin.natAdd (1 + (bS + bS)) 0)) (Fin.castAdd 2 0) = 1 := by
        rw [Fin.addCases_left, show (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) 0 from rfl,
          Fin.addCases_left]; exact hc
      rw [ite_eq_left hc, ite_eq_left h0]
      funext q; refine Fin.addCases
        (Fin.addCases (fun i ↦ by simp only [Fin.addCases_left])
          (Fin.addCases (fun a ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
            (fun b ↦ by simp only [Fin.addCases_left, Fin.addCases_right])))
        (fun s ↦ by fin_cases s <;> dsimp only <;> simp [Fin.addCases_right]) q
    · rw [ite_eq_right hc, ite_eq_right hc]
  ⟨fn, fn, hinv, hinv⟩

/-- Same controlled swap with an extra control bit `is2 ∧ sw` (used by `triStep7`). -/
def triStep7SwapPerm (bS : ℕ) : Equiv.Perm (BitAssignment ((1 + (bS + bS)) + 3)) :=
  let fn (γ : BitAssignment ((1 + (bS + bS)) + 3)) : BitAssignment ((1 + (bS + bS)) + 3) :=
    if γ (Fin.castAdd 3 0) = 1 ∧ γ (Fin.natAdd (1 + (bS + bS)) 2) = 1 then
      Fin.addCases
        (Fin.addCases (fun i ↦ γ (Fin.castAdd 3 (Fin.castAdd (bS + bS) i)))
          (Fin.addCases (fun a ↦ γ (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a))))
                        (fun b ↦ γ (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b))))))
        (fun s : Fin 3 ↦
          if s.val = 0 then γ (Fin.natAdd (1 + (bS + bS)) 1)
          else if s.val = 1 then γ (Fin.natAdd (1 + (bS + bS)) 0)
          else γ (Fin.natAdd (1 + (bS + bS)) 2))
    else γ
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    dsimp only [fn]
    by_cases hc : γ (Fin.castAdd 3 0) = 1 ∧ γ (Fin.natAdd (1 + (bS + bS)) 2) = 1
    · rw [ite_eq_left hc]
      have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2)
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun i ↦ γ (Fin.castAdd 3 (Fin.castAdd (bS + bS) i)))
            (Fin.addCases (motive := fun _ ↦ ZMod 2)
              (fun a ↦ γ (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a))))
              (fun b ↦ γ (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b))))))
          (fun s : Fin 3 ↦
            if s.val = 0 then γ (Fin.natAdd (1 + (bS + bS)) 1)
            else if s.val = 1 then γ (Fin.natAdd (1 + (bS + bS)) 0)
            else γ (Fin.natAdd (1 + (bS + bS)) 2)) (Fin.castAdd 3 0) = 1 := by
        rw [Fin.addCases_left, show (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) 0 from rfl,
          Fin.addCases_left]; exact hc.1
      have h2 : Fin.addCases (motive := fun _ ↦ ZMod 2)
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun i ↦ γ (Fin.castAdd 3 (Fin.castAdd (bS + bS) i)))
            (Fin.addCases (motive := fun _ ↦ ZMod 2)
              (fun a ↦ γ (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a))))
              (fun b ↦ γ (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b))))))
          (fun s : Fin 3 ↦
            if s.val = 0 then γ (Fin.natAdd (1 + (bS + bS)) 1)
            else if s.val = 1 then γ (Fin.natAdd (1 + (bS + bS)) 0)
            else γ (Fin.natAdd (1 + (bS + bS)) 2)) (Fin.natAdd (1 + (bS + bS)) 2) = 1 := by
        rw [Fin.addCases_right]; exact hc.2
      rw [ite_eq_left ⟨h0, h2⟩]
      funext q; refine Fin.addCases
        (Fin.addCases (fun i ↦ by simp only [Fin.addCases_left])
          (Fin.addCases (fun a ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
            (fun b ↦ by simp only [Fin.addCases_left, Fin.addCases_right])))
        (fun s ↦ by fin_cases s <;> dsimp only <;> simp [Fin.addCases_right]) q
    · rw [ite_eq_right hc, ite_eq_right hc]
  ⟨fn, fn, hinv, hinv⟩

theorem triStep7SwapPerm_invol (bS : ℕ) (γ : BitAssignment ((1 + (bS + bS)) + 3)) :
    triStep7SwapPerm bS (triStep7SwapPerm bS γ) = γ :=
  (triStep7SwapPerm bS).left_inv γ

/-- Register of 3 Hadamard wires `(rSig, rTau, rSw)` inside `triStep7Target`. -/
def triStep7HadReg (bS : ℕ) : QRegister 3 ((1 + (bS + bS)) + 3) :=
  { wires := ⟨fun i ↦ Fin.natAdd (1 + (bS + bS)) i,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [Fin.val_natAdd] at this; exact this)⟩ }

/-- Exact unitary of `triStep7` on `rIs2(1) ⊕ rMu(bS) ⊕ rNu(bS) ⊕ rSig(1) ⊕ rTau(1) ⊕ rSw(1)`. -/
noncomputable def triStep7Unitary (bS : ℕ) (inv : Bool) :
    Unitary (2 ^ ((1 + (bS + bS)) + 3)) :=
  let hU : Unitary (2 ^ ((1 + (bS + bS)) + 3)) :=
    (triStep7HadReg bS).embedUnitary (hadAll (QRegister.whole 3)).eval
  let swU : Unitary (2 ^ ((1 + (bS + bS)) + 3)) := bitPermUnitary (triStep7SwapPerm bS)
  if inv then hU * swU else swU * hU

theorem star_triStep7Unitary (bS : ℕ) (inv : Bool) :
    star (triStep7Unitary bS inv) = triStep7Unitary bS (!inv) := by
  unfold triStep7Unitary
  have hh : star ((triStep7HadReg bS).embedUnitary (hadAll (QRegister.whole 3)).eval) =
      (triStep7HadReg bS).embedUnitary (hadAll (QRegister.whole 3)).eval := by
    rw [embedUnitary_star', hadAll_eval_herm' _ (fun _ _ h ↦ h)]
  have hs : star (bitPermUnitary (triStep7SwapPerm bS)) = bitPermUnitary (triStep7SwapPerm bS) :=
    bpu_invol_star _ (triStep7SwapPerm_invol bS)
  cases inv <;> simp [star_mul, hh, hs]

private theorem cswap3_mulVec_ket' (α : BitAssignment 3) :
    (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval.1 *ᵥ ket α =
      ket (fun i ↦
        if α 0 = 1 then
          match i.val with | 1 => α 2 | 2 => α 1 | _ => α i
        else α i) := by
  simp only [cswapCircuit, Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    ket_CNOT, ket_TOFF]
  congr 1; funext i
  rcases bit_cases (α 0) with e0 | e0 <;> rcases bit_cases (α 1) with e1 | e1 <;>
    rcases bit_cases (α 2) with e2 | e2 <;>
    fin_cases i <;> simp [e0, e1, e2, Function.update_apply] <;> decide

private theorem zmod2_mul_eq_one_iff (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> decide

theorem triStep7_cleanSim {Var : Type} [DecidableEq Var] {bS n : ℕ} (v : Var) (inv : Bool)
    (rMu rNu : QRegister bS n) (rIs2 rSigma rTau rSw ancAnd anc0 : Wire n)
    (h_is2_m : (QRegister.singleton rIs2).DisjointWires rMu)
    (h_is2_n : (QRegister.singleton rIs2).DisjointWires rNu)
    (h_m_n : rMu.DisjointWires rNu)
    (h_is2_sig : rIs2 ≠ rSigma) (h_is2_tau : rIs2 ≠ rTau) (h_is2_sw : rIs2 ≠ rSw)
    (h_m_sig : rMu.DisjointWires (QRegister.singleton rSigma))
    (h_m_tau : rMu.DisjointWires (QRegister.singleton rTau))
    (h_m_sw : rMu.DisjointWires (QRegister.singleton rSw))
    (h_n_sig : rNu.DisjointWires (QRegister.singleton rSigma))
    (h_n_tau : rNu.DisjointWires (QRegister.singleton rTau))
    (h_n_sw : rNu.DisjointWires (QRegister.singleton rSw))
    (h_sig_tau : rSigma ≠ rTau) (h_sig_sw : rSigma ≠ rSw) (h_tau_sw : rTau ≠ rSw)
    (h_is2_a : rIs2 ≠ ancAnd) (h_is2_a0 : rIs2 ≠ anc0)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_n : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_m_a0 : rMu.DisjointWires (QRegister.singleton anc0))
    (h_n_a0 : rNu.DisjointWires (QRegister.singleton anc0))
    (h_a_sig : ancAnd ≠ rSigma) (h_a_tau : ancAnd ≠ rTau) (h_a_sw : ancAnd ≠ rSw)
    (h_sig_a0 : rSigma ≠ anc0) (h_tau_a0 : rTau ≠ anc0) (h_sw_a0 : rSw ≠ anc0)
    (h_a_a0 : ancAnd ≠ anc0) :
    let h_imn := disjoint_concat_right h_m_n h_is2_m h_is2_n
    let rIMN := (QRegister.singleton rIs2).concat (rMu.concat rNu h_m_n) h_imn
    let h_st := QRegister.singleton_disjoint h_sig_tau
    let h_stw := disjoint_concat_right (QRegister.singleton_disjoint h_tau_sw)
      (QRegister.singleton_disjoint h_sig_tau) (QRegister.singleton_disjoint h_sig_sw)
    let rSTW := (QRegister.singleton rSigma).concat
      ((QRegister.singleton rTau).concat (QRegister.singleton rSw) (QRegister.singleton_disjoint h_tau_sw))
      h_stw
    let h_imn_stw : rIMN.DisjointWires rSTW :=
      disjoint_concat_left h_imn
        (disjoint_concat_right _ (QRegister.singleton_disjoint h_is2_sig)
          (disjoint_concat_right _ (QRegister.singleton_disjoint h_is2_tau)
            (QRegister.singleton_disjoint h_is2_sw)))
        (disjoint_concat_left h_m_n
          (disjoint_concat_right _ h_m_sig (disjoint_concat_right _ h_m_tau h_m_sw))
          (disjoint_concat_right _ h_n_sig (disjoint_concat_right _ h_n_tau h_n_sw)))
    let rT7 := rIMN.concat rSTW h_imn_stw
    let rS7 := (QRegister.singleton ancAnd).concat (QRegister.singleton anc0) (QRegister.singleton_disjoint h_a_a0)
    CleanSim rT7 rS7 (triStep7Unitary bS inv)
      (triStep7 (Var := Var) v inv rMu rNu rIs2 rSigma rTau rSw ancAnd anc0
        h_is2_sw h_is2_a h_a_sw.symm h_a_a0 h_m_n h_a_m h_a_n h_m_a0 h_n_a0
        h_a_sig h_a_tau h_sig_tau h_sig_a0 h_tau_a0) := by
  intro h_imn rIMN h_st h_stw rSTW h_imn_stw rT7 rS7
  have h_ta : rT7.DisjointWires (QRegister.singleton ancAnd) :=
    disjoint_concat_left h_imn_stw
      (disjoint_concat_left h_imn (QRegister.singleton_disjoint h_is2_a)
        (disjoint_concat_left h_m_n h_a_m.symm h_a_n.symm))
      (disjoint_concat_left _ (QRegister.singleton_disjoint h_a_sig.symm)
        (disjoint_concat_left _ (QRegister.singleton_disjoint h_a_tau.symm)
          (QRegister.singleton_disjoint h_a_sw.symm)))
  have h_t_a0 : rT7.DisjointWires (QRegister.singleton anc0) :=
    disjoint_concat_left h_imn_stw
      (disjoint_concat_left h_imn (QRegister.singleton_disjoint h_is2_a0)
        (disjoint_concat_left h_m_n h_m_a0 h_n_a0))
      (disjoint_concat_left _ (QRegister.singleton_disjoint h_sig_a0)
        (disjoint_concat_left _ (QRegister.singleton_disjoint h_tau_a0)
          (QRegister.singleton_disjoint h_sw_a0)))
  have h_t_s7 : rT7.DisjointWires rS7 := disjoint_concat_right _ h_ta h_t_a0
  -- 1. Hadamard triple
  have hH_cs : CleanSim rT7 rS7 ((triStep7HadReg bS).embedUnitary (hadAll (QRegister.whole 3)).eval)
      (.circuit (Var := Var) (Circuit.H rSigma ;;ᶜ Circuit.H rTau ;;ᶜ Circuit.H rSw)) := by
    refine CleanSim.ofSubTarget (triStep7HadReg bS) (fun i ↦ ?_)
      (CleanSim.ofCircuit_eq rSTW rS7
        (disjoint_concat_right (QRegister.singleton_disjoint h_a_a0)
          (disjoint_concat_left h_stw (QRegister.singleton_disjoint h_a_sig.symm)
            (disjoint_concat_left (QRegister.singleton_disjoint h_tau_sw)
              (QRegister.singleton_disjoint h_a_tau.symm)
              (QRegister.singleton_disjoint h_a_sw.symm)))
          (disjoint_concat_left h_stw (QRegister.singleton_disjoint h_sig_a0)
            (disjoint_concat_left (QRegister.singleton_disjoint h_tau_sw)
              (QRegister.singleton_disjoint h_tau_a0)
              (QRegister.singleton_disjoint h_sw_a0))))
        (Circuit.H rSigma ;;ᶜ Circuit.H rTau ;;ᶜ Circuit.H rSw)
        (hadAll (QRegister.whole 3)).eval ?_)
    · fin_cases i
      · change rSigma = rT7 (Fin.natAdd (1 + (bS + bS)) 0)
        rw [QRegister.concat_apply_right, show (0 : Fin 3) = Fin.castAdd 2 (0 : Fin 1) by decide,
          QRegister.concat_apply_left]; rfl
      · change rTau = rT7 (Fin.natAdd (1 + (bS + bS)) 1)
        rw [QRegister.concat_apply_right, show (1 : Fin 3) = Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1)) by decide,
          QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl
      · change rSw = rT7 (Fin.natAdd (1 + (bS + bS)) 2)
        rw [QRegister.concat_apply_right, show (2 : Fin 3) = Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1)) by decide,
          QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
    · have hreg : ((hadAll (QRegister.whole 3)).onRegister rSTW).eval =
          (Circuit.H rSigma ;;ᶜ Circuit.H rTau ;;ᶜ Circuit.H rSw).eval := by
        simp only [hadAll, List.ofFn_eq_map, show List.finRange 3 = [0, 1, 2] from rfl,
          List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Circuit.onRegister_seq, Circuit.onRegister_identity,
          Circuit.eval_seq, Circuit.eval_identity, one_mul]
        have hH : ∀ (j : Fin 3), (Circuit.H (QRegister.whole 3 j)).onRegister rSTW =
            Circuit.H (rSTW j) := fun j ↦ by
          simp only [Circuit.H, Circuit.onRegister_relocates_gate, Circuit.gate.injEq, heq_eq_eq, true_and]
          ext x; fin_cases x; rfl
        rw [hH, hH, hH]
        have h0 : rSTW 0 = rSigma := by
          change rSTW (Fin.castAdd 2 (0 : Fin 1)) = rSigma; rw [QRegister.concat_apply_left]; rfl
        have h1 : rSTW 1 = rTau := by
          change rSTW (Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1))) = rTau
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl
        have h2 : rSTW 2 = rSw := by
          change rSTW (Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1))) = rSw
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
        rw [h0, h1, h2]
      rw [← hreg, Circuit.eval_onRegister]
  -- 2. Body inside `andBracket`: `cswapRegDyn` and `jonesCSWAP`
  let rBody := rT7.concat (QRegister.singleton ancAnd) h_ta
  let rEmbMN : QRegister (1 + (bS + bS)) (((1 + (bS + bS)) + 3) + 1) :=
    { wires := ⟨fun idx ↦
        if h0 : idx.val = 0 then Fin.natAdd ((1 + (bS + bS)) + 3) 0
        else Fin.castAdd 1 (Fin.castAdd 3 idx),
        fun x y hxy ↦ by
          have hx := x.isLt; have hy := y.isLt
          have hv := congrArg Fin.val hxy; dsimp only at hv
          by_cases h0x : x.val = 0 <;> by_cases h0y : y.val = 0
          · exact Fin.ext (by omega)
          · exfalso; rw [dif_pos h0x, dif_neg h0y] at hv; simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv; omega
          · exfalso; rw [dif_neg h0x, dif_pos h0y] at hv; simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv; omega
          · rw [dif_neg h0x, dif_neg h0y] at hv; exact Fin.ext (by simpa only [Fin.val_castAdd] using hv)⟩ }
  let rAMN := (QRegister.singleton ancAnd).concat (rMu.concat rNu h_m_n) (disjoint_concat_right h_m_n h_a_m h_a_n)
  have hcsw_raw := cswapRegDyn_cleanSim (Var := Var) v ancAnd anc0 rMu rNu
    h_a_m h_a_n h_m_n h_a_a0 h_m_a0 h_n_a0
  have hcsw_body := CleanSim.ofSubTarget rEmbMN (fun idx ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · cases Subsingleton.elim i 0
      change rAMN (Fin.castAdd (bS + bS) (0 : Fin 1)) =
        rBody (if h0 : (0 : Fin (1 + (bS + bS))).val = 0 then Fin.natAdd ((1 + (bS + bS)) + 3) 0
               else Fin.castAdd 1 (Fin.castAdd 3 0))
      rw [dif_pos (show (0 : Fin (1 + (bS + bS))).val = 0 from rfl),
        QRegister.concat_apply_left, QRegister.concat_apply_right]
    · change rAMN (Fin.natAdd 1 j) = rBody (if h0 : (Fin.natAdd 1 j).val = 0 then _ else _)
      rw [dif_neg (by simp [Fin.val_natAdd]), QRegister.concat_apply_right,
        QRegister.concat_apply_left, QRegister.concat_apply_left]
      dsimp only [rIMN]; rw [QRegister.concat_apply_right]) hcsw_raw
  let rEmbST : QRegister 3 (((1 + (bS + bS)) + 3) + 1) :=
    { wires := ⟨fun j ↦
        match j.val with
        | 0 => Fin.natAdd ((1 + (bS + bS)) + 3) 0
        | 1 => Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 0)
        | _ => Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 1),
        fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] <;> omega⟩ }
  let rAST := (QRegister.singleton ancAnd).concat
    ((QRegister.singleton rSigma).concat (QRegister.singleton rTau) h_st)
    (disjoint_concat_right h_st (QRegister.singleton_disjoint h_a_sig) (QRegister.singleton_disjoint h_a_tau))
  have hjsp_raw := CleanSim.ofJonesCSWAP (Var := Var) v rAST (QRegister.singleton anc0)
    (disjoint_concat_left _ (QRegister.singleton_disjoint h_a_a0)
      (disjoint_concat_left h_st (QRegister.singleton_disjoint h_sig_a0) (QRegister.singleton_disjoint h_tau_a0)))
    0 1 2 0 (by decide) (by decide) (by decide)
  have hjsp_body := CleanSim.ofSubTarget rEmbST (fun j ↦ by
    fin_cases j
    · change rAST 0 = rBody (Fin.natAdd ((1 + (bS + bS)) + 3) 0)
      rw [QRegister.concat_apply_right]; change rAST (Fin.castAdd 2 0) = ancAnd
      rw [QRegister.concat_apply_left]; rfl
    · change rAST 1 = rBody (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 0))
      rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
      change rAST (Fin.natAdd 1 (Fin.castAdd 1 0)) = rSTW (Fin.castAdd 2 0)
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left, QRegister.concat_apply_left]
    · change rAST 2 = rBody (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 1))
      rw [QRegister.concat_apply_left, QRegister.concat_apply_right]
      change rAST (Fin.natAdd 1 (Fin.natAdd 1 0)) = rSTW (Fin.natAdd 1 (Fin.castAdd 1 0))
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right,
        QRegister.concat_apply_right, QRegister.concat_apply_left]) hjsp_raw
  have h_body_a0 : rBody.DisjointWires (QRegister.singleton anc0) :=
    disjoint_concat_left h_ta h_t_a0 (QRegister.singleton_disjoint h_a_a0)
  let pMN : Equiv.Perm (BitAssignment (((1 + (bS + bS)) + 3) + 1)) :=
    let fn (γ : BitAssignment (((1 + (bS + bS)) + 3) + 1)) :=
      if γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1 then
        Fin.addCases
          (Fin.addCases
            (Fin.addCases (fun i ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.castAdd (bS + bS) i))))
              (Fin.addCases (fun a ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a)))))
                            (fun b ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b)))))))
            (fun s ↦ γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) s))))
          (fun a ↦ γ (Fin.natAdd ((1 + (bS + bS)) + 3) a))
      else γ
    have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
      dsimp only [fn]; by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc]
        have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2)
            (Fin.addCases (motive := fun _ ↦ ZMod 2)
              (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.castAdd (bS + bS) i))))
                (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun a ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a)))))
                              (fun b ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b)))))))
              (fun s ↦ γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) s))))
            (fun a ↦ γ (Fin.natAdd ((1 + (bS + bS)) + 3) a)) (Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1)) = 1 := by
          rw [Fin.addCases_right]; exact hc
        rw [ite_eq_left h0]; funext q
        refine Fin.addCases
          (Fin.addCases
            (Fin.addCases (fun i ↦ by rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left])
              (Fin.addCases (fun a ↦ by rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right])
                (fun b ↦ by rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left])))
            (fun s ↦ by rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_left, Fin.addCases_right]))
          (fun a ↦ by rw [Fin.addCases_right, Fin.addCases_right]) q
      · rw [ite_eq_right hc, ite_eq_right hc]
    ⟨fn, fn, hinv, hinv⟩
  let pST : Equiv.Perm (BitAssignment (((1 + (bS + bS)) + 3) + 1)) :=
    let fn (γ : BitAssignment (((1 + (bS + bS)) + 3) + 1)) :=
      if γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1 then
        Fin.addCases
          (Fin.addCases (fun x ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 x)))
            (fun s : Fin 3 ↦
              if s.val = 0 then γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 1))
              else if s.val = 1 then γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 0))
              else γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 2))))
          (fun a ↦ γ (Fin.natAdd ((1 + (bS + bS)) + 3) a))
      else γ
    have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
      dsimp only [fn]; by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc]
        have h0 : Fin.addCases (motive := fun _ ↦ ZMod 2)
            (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun x ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 x)))
              (fun s : Fin 3 ↦
                if s.val = 0 then γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 1))
                else if s.val = 1 then γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 0))
                else γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 2))))
            (fun a ↦ γ (Fin.natAdd ((1 + (bS + bS)) + 3) a)) (Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1)) = 1 := by
          rw [Fin.addCases_right]; exact hc
        rw [ite_eq_left h0]; funext q
        refine Fin.addCases
          (Fin.addCases (fun x ↦ by simp [Fin.addCases_left])
            (fun s ↦ by fin_cases s <;> simp [Fin.addCases_left, Fin.addCases_right]))
          (fun a ↦ by simp [Fin.addCases_right]) q
      · rw [ite_eq_right hc, ite_eq_right hc]
    ⟨fn, fn, hinv, hinv⟩
  have hMN_eq : rEmbMN.embedUnitary (bitPermUnitary (cswapRegPerm bS)) = bitPermUnitary pMN := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [embedUnitary_bitPermUnitary_mulVec_ket, bpu_ket']; congr 1; funext q
    by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
    · have h_mn_val : ∀ (idx : Fin (1 + (bS + bS))), idx.val ≠ 0 →
          rEmbMN idx = Fin.castAdd 1 (Fin.castAdd 3 idx) := fun idx hne ↦ by
        change (if h : idx.val = 0 then _ else _) = _; exact dif_neg hne
      refine Fin.addCases
        (Fin.addCases
          (Fin.addCases (fun i ↦ by
              cases Subsingleton.elim i 0
              rw [writeReg_apply_of_not_mem _ _ _ _ (by
                rintro ⟨idx, hi⟩; have := congrArg Fin.val hi
                by_cases h0i : idx.val = 0
                · have hidx : rEmbMN idx = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := by
                    change (if h : idx.val = 0 then _ else _) = _; exact dif_pos h0i
                  rw [hidx] at hi; have := congrArg Fin.val hi
                  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this; omega
                · rw [h_mn_val idx h0i] at hi; have := congrArg Fin.val hi
                  simp only [Fin.val_castAdd, Fin.val_zero] at this; omega)]
              unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left hc]; simp [Fin.addCases_left])
            (Fin.addCases (fun a ↦ by
                have ha : Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS a))) = rEmbMN (Fin.natAdd 1 (Fin.castAdd bS a)) :=
                  (h_mn_val _ (by simp [Fin.val_natAdd])).symm
                have ha' : rEmbMN (Fin.natAdd 1 (Fin.natAdd bS a)) = Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a))) :=
                  h_mn_val _ (by simp [Fin.val_natAdd])
                rw [ha, writeReg_apply_reg]; unfold cswapRegPerm pMN; dsimp only [Equiv.coe_fn_mk]
                have h0 : rEmbMN 0 = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := rfl
                rw [ite_eq_left (by rw [h0]; exact hc), ite_eq_left hc]
                rw [Fin.addCases_right, Fin.addCases_left, ← ha, Fin.addCases_left, Fin.addCases_left,
                  Fin.addCases_right, Fin.addCases_left, ha'])
              (fun b ↦ by
                have hb : Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS b))) = rEmbMN (Fin.natAdd 1 (Fin.natAdd bS b)) :=
                  (h_mn_val _ (by simp [Fin.val_natAdd])).symm
                have hb' : rEmbMN (Fin.natAdd 1 (Fin.castAdd bS b)) = Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b))) :=
                  h_mn_val _ (by simp [Fin.val_natAdd])
                rw [hb, writeReg_apply_reg]; unfold cswapRegPerm pMN; dsimp only [Equiv.coe_fn_mk]
                have h0 : rEmbMN 0 = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := rfl
                rw [ite_eq_left (by rw [h0]; exact hc), ite_eq_left hc]
                rw [Fin.addCases_right, Fin.addCases_right, ← hb, Fin.addCases_left, Fin.addCases_left,
                  Fin.addCases_right, Fin.addCases_right, hb'])))
          (fun s ↦ by
            rw [writeReg_apply_of_not_mem _ _ _ _ (by
              rintro ⟨idx, hi⟩; have hi_lt := idx.isLt
              by_cases h0i : idx.val = 0
              · have hidx : rEmbMN idx = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := by
                  change (if h : idx.val = 0 then _ else _) = _; exact dite_eq_left h0i
                rw [hidx] at hi; have := congrArg Fin.val hi
                simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this; omega
              · rw [h_mn_val idx h0i] at hi; have := congrArg Fin.val hi
                simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega)]
            unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left hc]; simp [Fin.addCases_left, Fin.addCases_right]))
        (fun a ↦ by
          cases Subsingleton.elim a 0
          have h0 : Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1) = rEmbMN 0 := rfl
          rw [h0, writeReg_apply_reg]; unfold cswapRegPerm pMN; dsimp only [Equiv.coe_fn_mk]
          rw [ite_eq_left (by rw [← h0]; exact hc), ite_eq_left hc]
          have h0' : rEmbMN.wires (Fin.castAdd (bS + bS) (0 : Fin 1)) = Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1) := rfl
          rw [show (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) (0 : Fin 1) from rfl,
            Fin.addCases_left, h0', Fin.addCases_right]) q
    · unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hc]
      by_cases hq : q ∈ Set.range rEmbMN.wires
      · rcases hq with ⟨idx, rfl⟩; rw [writeReg_apply_reg]; unfold cswapRegPerm
        dsimp only [Equiv.coe_fn_mk]
        have h0 : rEmbMN 0 = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := rfl
        rw [ite_eq_right (by rw [h0]; exact hc)]
      · exact writeReg_apply_of_not_mem _ _ _ _ hq
  have hST_eq : rEmbST.embedUnitary (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval =
      bitPermUnitary pST := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [embed_perm_ket_eq' _ _ _ cswap3_mulVec_ket', bpu_ket']; congr 1; funext q
    have h_st_val : ∀ j : Fin 3, (rEmbST j).val =
        if j.val = 0 then (1 + (bS + bS)) + 3
        else if j.val = 1 then 1 + (bS + bS)
        else 1 + (bS + bS) + 1 := by
      intro ⟨j, hj⟩
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | j + 3 => omega
    by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
    · refine Fin.addCases
        (Fin.addCases (fun x ↦ by
            rw [writeReg_apply_of_not_mem _ _ _ _ (by
              rintro ⟨j, hj⟩; have hx := x.isLt
              have hv := (h_st_val j).symm.trans (congrArg Fin.val hj)
              simp only [Fin.val_castAdd] at hv; split_ifs at hv <;> omega)]
            unfold pST; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left hc]; simp [Fin.addCases_left])
          (fun s ↦ by
            fin_cases s
            · have h1 : Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) (0 : Fin 3)) = rEmbST 1 := rfl
              change writeReg γ rEmbST _ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) (0 : Fin 3))) = _
              rw [h1, writeReg_apply_reg]; unfold pST; dsimp only [Equiv.coe_fn_mk]
              have h0 : rEmbST 0 = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := rfl
              rw [ite_eq_left hc, ite_eq_left (by rw [h0]; exact hc)]; simp [Fin.addCases_left, Fin.addCases_right]; rfl
            · have h2 : Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) (1 : Fin 3)) = rEmbST 2 := rfl
              change writeReg γ rEmbST _ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) (1 : Fin 3))) = _
              rw [h2, writeReg_apply_reg]; unfold pST; dsimp only [Equiv.coe_fn_mk]
              have h0 : rEmbST 0 = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := rfl
              rw [ite_eq_left hc, ite_eq_left (by rw [h0]; exact hc)]; simp [Fin.addCases_left, Fin.addCases_right]; rfl
            · rw [writeReg_apply_of_not_mem _ _ _ _ (by
                rintro ⟨j, hj⟩
                have hv := (h_st_val j).symm.trans (congrArg Fin.val hj)
                simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; split_ifs at hv <;> omega)]
              unfold pST; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left hc]; simp [Fin.addCases_left, Fin.addCases_right]))
        (fun a ↦ by
          cases Subsingleton.elim a 0
          have h0 : Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1) = rEmbST 0 := rfl
          rw [h0, writeReg_apply_reg]; unfold pST; dsimp only [Equiv.coe_fn_mk]
          rw [ite_eq_left hc, ite_eq_left (by rw [← h0]; exact hc), ← h0, Fin.addCases_right]; rfl) q
    · unfold pST; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hc]
      by_cases hq : q ∈ Set.range rEmbST.wires
      · rcases hq with ⟨j, rfl⟩; rw [writeReg_apply_reg]
        have h0 : rEmbST 0 = Fin.natAdd ((1 + (bS + bS)) + 3) 0 := rfl
        rw [ite_eq_right (by rw [h0]; exact hc)]
      · exact writeReg_apply_of_not_mem _ _ _ _ hq
  rw [hMN_eq] at hcsw_body; rw [hST_eq] at hjsp_body
  have hbody_cs : CleanSim rBody (QRegister.singleton anc0) (bitPermUnitary (pST * pMN))
      (if inv then .seq
          (jonesCSWAP v ancAnd rSigma rTau anc0 h_a_sig h_a_tau h_sig_tau h_a_a0 h_sig_a0 h_tau_a0)
          (cswapRegDyn v ancAnd anc0 rMu rNu h_a_m h_a_n h_m_n h_a_a0 h_m_a0 h_n_a0)
       else .seq
          (cswapRegDyn v ancAnd anc0 rMu rNu h_a_m h_a_n h_m_n h_a_a0 h_m_a0 h_n_a0)
          (jonesCSWAP v ancAnd rSigma rTau anc0 h_a_sig h_a_tau h_sig_tau h_a_a0 h_sig_a0 h_tau_a0)) := by
    have hcomm : pMN * pST = pST * pMN := by
      ext γ q; unfold pMN pST; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
      by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc]
        have h1_st :
            Fin.addCases (motive := fun _ ↦ ZMod 2)
              (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun x ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 x)))
                (fun s : Fin 3 ↦
                  if s.val = 0 then γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 1))
                  else if s.val = 1 then γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 0))
                  else γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) 2))))
              (fun a ↦ γ (Fin.natAdd ((1 + (bS + bS)) + 3) a))
              (Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1)) = 1 := by
          rw [Fin.addCases_right]; exact hc
        rw [ite_eq_left h1_st, ite_eq_left hc]
        have h1_mn :
            Fin.addCases (motive := fun _ ↦ ZMod 2)
              (Fin.addCases (motive := fun _ ↦ ZMod 2)
                (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun i ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.castAdd (bS + bS) i))))
                  (Fin.addCases (motive := fun _ ↦ ZMod 2) (fun a ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS a)))))
                                (fun b ↦ γ (Fin.castAdd 1 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS b)))))))
                (fun s ↦ γ (Fin.castAdd 1 (Fin.natAdd (1 + (bS + bS)) s))))
              (fun a ↦ γ (Fin.natAdd ((1 + (bS + bS)) + 3) a))
              (Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1)) = 1 := by
          rw [Fin.addCases_right]; exact hc
        rw [ite_eq_left h1_mn]
        refine Fin.addCases
          (Fin.addCases
            (Fin.addCases (fun i ↦ by simp [Fin.addCases_left])
              (Fin.addCases (fun a ↦ by simp [Fin.addCases_left, Fin.addCases_right])
                (fun b ↦ by simp [Fin.addCases_left, Fin.addCases_right])))
            (fun s ↦ by fin_cases s <;> simp [Fin.addCases_left, Fin.addCases_right]))
          (fun a ↦ by simp [Fin.addCases_right]) q
      · simp only [ite_eq_right hc]
    cases inv
    · have hs := CleanSim.seq h_body_a0 hcsw_body hjsp_body
      rwa [bpu_mul'] at hs
    · have hs := CleanSim.seq h_body_a0 hjsp_body hcsw_body
      rwa [bpu_mul', hcomm] at hs
  let i₁ : Wire ((1 + (bS + bS)) + 3) := Fin.castAdd 3 0
  let i₂ : Wire ((1 + (bS + bS)) + 3) := Fin.natAdd (1 + (bS + bS)) 2
  have h12 : i₁ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  have hpMN_0 : ∀ γ, pMN γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) :=
    fun γ ↦ by unfold pMN; dsimp only [Equiv.coe_fn_mk]; by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1 <;> simp [hc, Fin.addCases_right]
  have hpST_0 : ∀ γ, pST γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) :=
    fun γ ↦ by unfold pST; dsimp only [Equiv.coe_fn_mk]; by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1 <;> simp [hc, Fin.addCases_right]
  have hpMN_i1 : ∀ γ, pMN γ (Fin.castAdd 1 i₁) = γ (Fin.castAdd 1 i₁) :=
    fun γ ↦ by
      unfold pMN; dsimp only [Equiv.coe_fn_mk, i₁]
      by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc, Fin.addCases_left, Fin.addCases_left,
          show (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) (0 : Fin 1) from rfl,
          Fin.addCases_left]
      · rw [ite_eq_right hc]
  have hpST_i1 : ∀ γ, pST γ (Fin.castAdd 1 i₁) = γ (Fin.castAdd 1 i₁) :=
    fun γ ↦ by
      unfold pST; dsimp only [Equiv.coe_fn_mk, i₁]
      by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc, Fin.addCases_left, Fin.addCases_left]
      · rw [ite_eq_right hc]
  have hpMN_i2 : ∀ γ, pMN γ (Fin.castAdd 1 i₂) = γ (Fin.castAdd 1 i₂) :=
    fun γ ↦ by
      unfold pMN; dsimp only [Equiv.coe_fn_mk, i₂]
      by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc, Fin.addCases_left, Fin.addCases_right]
      · rw [ite_eq_right hc]
  have hpST_i2 : ∀ γ, pST γ (Fin.castAdd 1 i₂) = γ (Fin.castAdd 1 i₂) :=
    fun γ ↦ by
      unfold pST; dsimp only [Equiv.coe_fn_mk, i₂]
      by_cases hc : γ (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1
      · rw [ite_eq_left hc, Fin.addCases_left, Fin.addCases_right]
        simp only [show (2 : Fin 3).val = 2 from rfl, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      · rw [ite_eq_right hc]
  have hbr_raw := CleanSim.andBracket_perm v rT7 ancAnd (QRegister.singleton anc0)
    h_ta h_t_a0 (QRegister.singleton_disjoint h_a_a0) i₁ i₂ h12 (pST * pMN)
    (fun γ ↦ (hpST_i1 (pMN γ)).trans (hpMN_i1 γ))
    (fun γ ↦ (hpST_i2 (pMN γ)).trans (hpMN_i2 γ))
    (fun γ ↦ (hpST_0 (pMN γ)).trans (hpMN_0 γ))
    hbody_cs
  have hbr_cs : CleanSim rT7 rS7 (bitPermUnitary (triStep7SwapPerm bS))
      (andBracket v rIs2 rSw ancAnd h_is2_sw h_is2_a h_a_sw.symm
        (if inv then .seq
            (jonesCSWAP v ancAnd rSigma rTau anc0 h_a_sig h_a_tau h_sig_tau h_a_a0 h_sig_a0 h_tau_a0)
            (cswapRegDyn v ancAnd anc0 rMu rNu h_a_m h_a_n h_m_n h_a_a0 h_m_a0 h_n_a0)
         else .seq
            (cswapRegDyn v ancAnd anc0 rMu rNu h_a_m h_a_n h_m_n h_a_a0 h_m_a0 h_n_a0)
            (jonesCSWAP v ancAnd rSigma rTau anc0 h_a_sig h_a_tau h_sig_tau h_a_a0 h_sig_a0 h_tau_a0))) := by
    have hsnoc_a : ∀ γ, Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂) (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = γ i₁ * γ i₂ := fun γ ↦ by
      rw [show Fin.natAdd ((1 + (bS + bS)) + 3) (0 : Fin 1) = Fin.last _ from rfl, Fin.snoc_last]
    have hpeq : ∀ γ q, (pST * pMN) (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂)) (Fin.castAdd 1 q) =
        triStep7SwapPerm bS γ q := fun γ q ↦ by
      unfold pST pMN triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
      by_cases hc : γ i₁ = 1 ∧ γ i₂ = 1
      · have hprod : γ i₁ * γ i₂ = 1 := (zmod2_mul_eq_one_iff _ _).mpr hc
        have h1 : Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂) (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1 :=
          (hsnoc_a γ).trans hprod
        have hsc : ∀ x, Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂) (Fin.castAdd 1 x) = γ x :=
          fun x ↦ Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) _ γ x
        have h1' : pMN (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂)) (Fin.natAdd ((1 + (bS + bS)) + 3) 0) = 1 :=
          (hpMN_0 _).trans h1
        change pST (pMN (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂))) (Fin.castAdd 1 q) = _
        unfold pST; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1', ite_eq_left hc]
        refine Fin.addCases
          (Fin.addCases (fun i ↦ by
              rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
              unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, hsc])
            (Fin.addCases (fun a ↦ by
                rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left]
                unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left, hsc])
              (fun b ↦ by
                rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right]
                unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, hsc])))
          (fun s ↦ by
            fin_cases s
            · rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right]
              unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1, Fin.addCases_left, Fin.addCases_right, hsc]; simp
            · rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right]
              simp only [show (1 : Fin 3).val = 1 from rfl, one_ne_zero, ↓reduceIte]
              unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1, Fin.addCases_left, Fin.addCases_right, hsc]
            · rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right]
              simp only [show (2 : Fin 3).val = 2 from rfl, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
              unfold pMN; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_left h1, Fin.addCases_left, Fin.addCases_right, hsc]) q
      · have hprod : γ i₁ * γ i₂ ≠ 1 := mt (zmod2_mul_eq_one_iff _ _).mp hc
        have h1 : Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i₁ * γ i₂) (Fin.natAdd ((1 + (bS + bS)) + 3) 0) ≠ 1 := by
          rwa [hsnoc_a γ]
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right hc]
        exact Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) _ γ q
    have hcongr_p : ∀ {p : Equiv.Perm (BitAssignment ((1 + (bS + bS)) + 3))} {P₁ P₂ : DynamicCircuit Var n},
        (∀ γ q, p γ q = triStep7SwapPerm bS γ q) → P₁ = P₂ →
        CleanSim rT7 rS7 (bitPermUnitary p) P₁ →
        CleanSim rT7 rS7 (bitPermUnitary (triStep7SwapPerm bS)) P₂ := fun hp hP hs ↦ by
      rw [← Equiv.ext fun γ ↦ funext fun q ↦ hp γ q, ← hP]; exact hs
    exact hcongr_p hpeq (by
      have hi1 : rT7 i₁ = rIs2 := by
        dsimp only [rT7, rIMN, i₁]
        rw [QRegister.concat_apply_left,
          show (0 : Fin (1 + (bS + bS))) = Fin.castAdd (bS + bS) (0 : Fin 1) from rfl,
          QRegister.concat_apply_left]; rfl
      have hi2 : rT7 i₂ = rSw := by
        dsimp only [rT7, rSTW, i₂]
        rw [QRegister.concat_apply_right, show (2 : Fin 3) = Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1)) by decide,
          QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
      simp only [hi1, hi2]) hbr_raw
  unfold triStep7 triStep7Unitary
  cases inv
  · exact CleanSim.seq h_t_s7 hH_cs hbr_cs
  · exact CleanSim.seq h_t_s7 hbr_cs hH_cs

end QuantumComputation.THC
