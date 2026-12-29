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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Catalyst
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeFull

/-!
# Exact Catalytic Givens Gate (`8 * w - 4` `T`, `0` `TOFF`, `0` Error)

Proves:
1. `givensGateDyn_cleanSim`: `givensGateDyn` cleanly implements `givensCatUnitary w` on
   `({q0, q1} ⊕ rAng) ⊕ rCatTop` using clean scratch `rMask ⊕ rAnc` (`8 * w - 4` `T`, `0` `TOFF`).
2. `givensGateDyn_cat`: exact bridge to `Specs.RealizesCatalyticSubroutine`, realizing
   `givensCtrlUnitary w` (controlled on `rAng`, applying `givens2Unitary (2π * k / 2^w)` on `(q0, q1)`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Controlled Givens Reference Unitary -/

/-- Prefix register `[0, k)` inside `k + b` wires. -/
@[simp] def prefixRegK (k b : ℕ) (h : k ≤ k + b) : QRegister k (k + b) :=
  QRegister.block 0 k (by omega)

/-- Composition of nested `QRegister` embeddings (`rBig ∘ rEmb`). -/
@[simp] def regComp {k m n : ℕ} (rBig : QRegister m n) (rEmb : QRegister k m) : QRegister k n :=
  ⟨rEmb.wires.trans rBig.wires⟩

@[simp] theorem regComp_apply {k m n : ℕ} (rBig : QRegister m n) (rEmb : QRegister k m) (i : Fin k) :
    regComp rBig rEmb i = rBig (rEmb i) := rfl

theorem embedUnitary_regComp {k m n : ℕ} (rBig : QRegister m n) (rEmb : QRegister k m)
    (U : Unitary (2 ^ k)) :
    (regComp rBig rEmb).embedUnitary U = rBig.embedUnitary (rEmb.embedUnitary U) :=
  embedUnitary_comp _ _ _ (fun _ ↦ rfl) U

theorem embedUnitary_mulVec_ket {n k : ℕ} (r : QRegister k n)
    (U : Unitary (2 ^ k)) (β : BitAssignment n) :
    (r.embedUnitary U).1 *ᵥ ket β =
      ∑ l : Fin (2 ^ k), U.1 l (localIdx r β) • ket (writeReg β r (basisBits k l)) :=
  embedMatrix_mulVec_ket r U.1 β

/-- Exact unitary on `({q0, q1} ⊕ rAng)` applying `givens2Unitary (2π * bitsVal rAng / 2^w)`
on `(q0, q1)` and leaving `rAng` unchanged. -/
noncomputable def givensCtrlUnitary (w : ℕ) : Unitary (2 ^ (2 + w)) :=
  let M : Operator (2 ^ (2 + w)) := fun i j ↦
    let γi := basisBits (2 + w) i
    let γj := basisBits (2 + w) j
    if (∀ a : Fin w, γi (Fin.natAdd 2 a) = γj (Fin.natAdd 2 a)) then
      let k := bitsVal (fun a : Fin w ↦ γj (Fin.natAdd 2 a))
      let α := 2 * π * (k : ℝ) / (2 ^ w : ℝ)
      let i2 := (basisBits 2).symm (fun a : Fin 2 ↦ γi (Fin.castAdd w a))
      let j2 := (basisBits 2).symm (fun a : Fin 2 ↦ γj (Fin.castAdd w a))
      (givens2Unitary α).1 i2 j2
    else 0
  ⟨M, by
    have hsplit : ∀ (γ : BitAssignment (2 + w)),
        γ = Fin.addCases (fun a : Fin 2 ↦ γ (Fin.castAdd w a)) (fun a : Fin w ↦ γ (Fin.natAdd 2 a)) :=
      fun γ ↦ funext fun idx ↦ Fin.addCases (fun a ↦ by simp) (fun a ↦ by simp) idx
    have hM_entry : ∀ (γ₁ γ₂ : BitAssignment 2) (ang₁ ang₂ : BitAssignment w),
        M ((basisBits (2 + w)).symm (Fin.addCases γ₁ ang₁))
          ((basisBits (2 + w)).symm (Fin.addCases γ₂ ang₂)) =
        if ang₁ = ang₂ then
          (givens2Unitary (2 * π * (bitsVal ang₂ : ℝ) / (2 ^ w : ℝ))).1
            ((basisBits 2).symm γ₁) ((basisBits 2).symm γ₂)
        else 0 := fun γ₁ γ₂ ang₁ ang₂ ↦ by
      dsimp only [M]; simp only [Equiv.apply_symm_apply, Fin.addCases_right, Fin.addCases_left]
      by_cases h : ang₁ = ang₂
      · subst h; simp
      · have : ¬(∀ a : Fin w, ang₁ a = ang₂ a) := fun hf ↦ h (funext hf)
        simp [h, this]
    constructor <;> (
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      set γi := basisBits (2 + w) i
      set γj := basisBits (2 + w) j
      set a₁ : BitAssignment w := fun a ↦ γi (Fin.natAdd 2 a)
      set a₂ : BitAssignment w := fun a ↦ γj (Fin.natAdd 2 a)
      set b₁ : BitAssignment 2 := fun a ↦ γi (Fin.castAdd w a)
      set b₂ : BitAssignment 2 := fun a ↦ γj (Fin.castAdd w a)
      have hi : i = (basisBits (2 + w)).symm (Fin.addCases b₁ a₁) := by
        rw [← hsplit γi, Equiv.symm_apply_apply]
      have hj : j = (basisBits (2 + w)).symm (Fin.addCases b₂ a₂) := by
        rw [← hsplit γj, Equiv.symm_apply_apply]
      let e : Fin (2 ^ 2) × Fin (2 ^ w) ≃ Fin (2 ^ (2 + w)) :=
        { toFun := fun p ↦ (basisBits (2 + w)).symm (Fin.addCases (basisBits 2 p.1) (basisBits w p.2))
          invFun := fun x ↦ ((basisBits 2).symm (fun a ↦ basisBits (2 + w) x (Fin.castAdd w a)),
                             (basisBits w).symm (fun a ↦ basisBits (2 + w) x (Fin.natAdd 2 a)))
          left_inv := fun ⟨p1, p2⟩ ↦ by simp [Equiv.symm_apply_apply]
          right_inv := fun x ↦ by simp [← hsplit (basisBits (2 + w) x)] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, e, Equiv.coe_fn_mk]
      rw [hi, hj]
      by_cases ha : a₁ = a₂
      · rw [ha]
        rw [Finset.sum_comm, Finset.sum_eq_single ((basisBits w).symm a₂)]
        · simp only [Equiv.apply_symm_apply, hM_entry, ↓reduceIte]
          let hU := givens2Unitary (2 * π * (bitsVal a₂ : ℝ) / (2 ^ w : ℝ))
          have hunit : (hU.1ᴴ * hU.1) = 1 ∧ (hU.1 * hU.1ᴴ) = 1 :=
            ⟨by simpa [Matrix.star_eq_conjTranspose] using hU.2.1,
             by simpa [Matrix.star_eq_conjTranspose] using hU.2.2⟩
          have hsum_eq :
              (∑ x : Fin (2 ^ 2),
                star (hU.1 ((basisBits 2).symm (basisBits 2 x)) ((basisBits 2).symm b₁)) *
                hU.1 ((basisBits 2).symm (basisBits 2 x)) ((basisBits 2).symm b₂)) =
              (hU.1ᴴ * hU.1) ((basisBits 2).symm b₁) ((basisBits 2).symm b₂) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Equiv.symm_apply_apply]
          have hsum_eq2 :
              (∑ x : Fin (2 ^ 2),
                hU.1 ((basisBits 2).symm b₁) ((basisBits 2).symm (basisBits 2 x)) *
                star (hU.1 ((basisBits 2).symm b₂) ((basisBits 2).symm (basisBits 2 x)))) =
              (hU.1 * hU.1ᴴ) ((basisBits 2).symm b₁) ((basisBits 2).symm b₂) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Equiv.symm_apply_apply]
          first | (rw [hsum_eq, hunit.1, Matrix.one_apply]) | (rw [hsum_eq2, hunit.2, Matrix.one_apply])
          have hiff : (basisBits 2).symm b₁ = (basisBits 2).symm b₂ ↔
              (basisBits (2 + w)).symm (Fin.addCases b₁ a₂) = (basisBits (2 + w)).symm (Fin.addCases b₂ a₂) := by
            constructor
            · intro hb; rw [show b₁ = b₂ from (basisBits 2).symm.injective hb]
            · intro he; have := (basisBits (2 + w)).symm.injective he
              exact congrArg (basisBits 2).symm (funext fun q ↦ by simpa using congrFun this (Fin.castAdd w q))
          by_cases hbb : (basisBits 2).symm b₁ = (basisBits 2).symm b₂
          · rw [if_pos hbb, if_pos (hiff.mp hbb)]
          · rw [if_neg hbb, if_neg (mt hiff.mpr hbb)]
        · intro x _ hx
          have hne : basisBits w x ≠ a₂ := fun h ↦ hx ((basisBits w).injective (by simpa using h))
          apply Finset.sum_eq_zero; intro y _; simp only [Equiv.apply_symm_apply, hM_entry, hne, Ne.symm hne, ↓reduceIte, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne_ij : (basisBits (2 + w)).symm (Fin.addCases b₁ a₁) ≠
            (basisBits (2 + w)).symm (Fin.addCases b₂ a₂) := fun h ↦ ha (by
          have := (basisBits (2 + w)).symm.injective h
          funext q; simpa using congrFun this (Fin.natAdd 2 q))
        rw [if_neg hne_ij]
        apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
        by_cases h1 : basisBits w y = a₁
        · have h2 : basisBits w y ≠ a₂ := by rw [h1]; exact ha
          have hM1 : M ((basisBits (2 + w)).symm fun i ↦ Fin.addCases b₁ a₂ i)
              ((basisBits (2 + w)).symm fun i ↦ Fin.addCases (basisBits 2 x) (basisBits w y) i) = 0 := by
            rw [hM_entry]; exact if_neg h2.symm
          have hM2 : M ((basisBits (2 + w)).symm fun i ↦ Fin.addCases b₂ a₂ i)
              ((basisBits (2 + w)).symm fun i ↦ Fin.addCases (basisBits 2 x) (basisBits w y) i) = 0 := by
            rw [hM_entry]; exact if_neg h2.symm
          have hM3 : M ((basisBits (2 + w)).symm fun i ↦ Fin.addCases (basisBits 2 x) (basisBits w y) i)
              ((basisBits (2 + w)).symm fun i ↦ Fin.addCases b₂ a₂ i) = 0 := by
            rw [hM_entry]; exact if_neg h2
          first | rw [hM3, mul_zero] | rw [hM2, star_zero, mul_zero]
        · have hM1 : M ((basisBits (2 + w)).symm fun i ↦ Fin.addCases (basisBits 2 x) (basisBits w y) i)
              ((basisBits (2 + w)).symm fun i ↦ Fin.addCases b₁ a₁ i) = 0 := by
            rw [hM_entry]; exact if_neg h1
          have hM2 : M ((basisBits (2 + w)).symm fun i ↦ Fin.addCases b₁ a₁ i)
              ((basisBits (2 + w)).symm fun i ↦ Fin.addCases (basisBits 2 x) (basisBits w y) i) = 0 := by
            rw [hM_entry]; exact if_neg (Ne.symm h1)
          first | rw [hM1, star_zero, zero_mul] | rw [hM2, zero_mul])⟩

/-- Exact diagonal phase-kickback permutation on `({q0, q1} ⊕ rAng) ⊕ rCatTop` realized by
`phaseCore` inside `givensGateDyn`: adds `(if q1=1 then (2^w-1)-m else m) + q1` mod `2^w`
into `rCatTop`, where `m = if q0=1 then bitsVal rAng else 0`. -/
noncomputable def givensPhaseCatPerm (w : ℕ) : Equiv.Perm (BitAssignment ((2 + w) + w)) :=
  let shiftOf (γ : BitAssignment ((2 + w) + w)) : ℕ :=
    let q0 := γ (Fin.castAdd w (Fin.castAdd w 0))
    let q1 := γ (Fin.castAdd w (Fin.castAdd w 1))
    let k := bitsVal (fun a : Fin w ↦ γ (Fin.castAdd w (Fin.natAdd 2 a)))
    let m := if q0 = 1 then k else 0
    (if q1 = 1 then (2 ^ w - 1) - m else m) + q1.val
  let patchTop (γ : BitAssignment ((2 + w) + w)) (val : ℕ) : BitAssignment ((2 + w) + w) :=
    fun idx ↦
      if h : 2 + w ≤ idx.val then
        basisBits w ⟨val % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ ⟨idx.val - (2 + w), by have := idx.isLt; omega⟩
      else γ idx
  let fn (s : Bool) (γ : BitAssignment ((2 + w) + w)) : BitAssignment ((2 + w) + w) :=
    let cVal := bitsVal (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i))
    let j := shiftOf γ
    patchTop γ (if s then cVal + j else cVal + (2 ^ w - j % 2 ^ w))
  have hsh_eq : ∀ s γ, shiftOf (fn s γ) = shiftOf γ := fun s γ ↦ by
    have hlt : ∀ i : Fin (2 + w), fn s γ (Fin.castAdd w i) = γ (Fin.castAdd w i) := fun i ↦ by
      dsimp only [fn, patchTop]; rw [dif_neg (by simp [Fin.val_castAdd])]
    dsimp only [shiftOf]; simp_rw [hlt]
  have htop_val : ∀ s γ,
      bitsVal (fun i : Fin w ↦ fn s γ (Fin.natAdd (2 + w) i)) =
      (if s then bitsVal (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i)) + shiftOf γ
       else bitsVal (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i)) + (2 ^ w - shiftOf γ % 2 ^ w)) % 2 ^ w := by
    intro s γ
    set val := if s then bitsVal (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i)) + shiftOf γ
               else bitsVal (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i)) + (2 ^ w - shiftOf γ % 2 ^ w)
    have heq : (fun i : Fin w ↦ fn s γ (Fin.natAdd (2 + w) i)) =
        basisBits w ⟨val % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ := funext fun i ↦ by
      dsimp only [fn, patchTop]; rw [dif_pos (by simp [Fin.val_natAdd])]
      exact congrArg (basisBits w ⟨val % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩)
        (Fin.ext (by simp [Fin.val_natAdd]))
    rw [heq]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits w) _)
  have hinv_lr : ∀ (s1 s2 : Bool), s1 ≠ s2 → ∀ γ, fn s2 (fn s1 γ) = γ := fun s1 s2 hne γ ↦ by
    funext idx; dsimp only [fn, patchTop]
    by_cases h : 2 + w ≤ idx.val
    · rw [dif_pos h, hsh_eq, htop_val]
      set cVal := bitsVal (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i))
      set j := shiftOf γ
      have hc_lt : cVal < 2 ^ w := bitsVal_lt _
      have hjm_lt : j % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      have hval : (if s2 then
            (if s1 then cVal + j else cVal + (2 ^ w - j % 2 ^ w)) % 2 ^ w + j
          else (if s1 then cVal + j else cVal + (2 ^ w - j % 2 ^ w)) % 2 ^ w + (2 ^ w - j % 2 ^ w)) % 2 ^ w =
          cVal := by
        have hdm := Nat.div_add_mod j (2 ^ w)
        cases s1 <;> cases s2
        · exact absurd rfl hne
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]
          rw [show cVal + (2 ^ w - j % 2 ^ w) + j =
              (cVal + 2 ^ w) + 2 ^ w * (j / 2 ^ w) by omega,
            Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]
          rw [show cVal + j + (2 ^ w - j % 2 ^ w) =
              (cVal + 2 ^ w) + 2 ^ w * (j / 2 ^ w) by omega,
            Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
        · exact absurd rfl hne
      rw [show (⟨_, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ : Fin (2 ^ w)) =
          (basisBits w).symm (fun i : Fin w ↦ γ (Fin.natAdd (2 + w) i)) from
        Fin.ext hval]
      rw [Equiv.apply_symm_apply]
      exact congrArg γ (Fin.ext (by simp; omega))
    · rw [dif_neg h, dif_neg h]
  { toFun := fn true, invFun := fn false,
    left_inv := hinv_lr true false (by decide),
    right_inv := hinv_lr false true (by decide) }

/-- Exact permutation realizing `cnotFanout ctrl rOut hco (2^w - 1)` on `rTarget`. -/
noncomputable def cnotFanoutAllPerm {k w : ℕ} (iCtrl : Fin k) (iOut : Fin w → Fin k)
    (hne : ∀ i : Fin w, iOut i ≠ iCtrl) : Equiv.Perm (BitAssignment k) :=
  let fn (γ : BitAssignment k) : BitAssignment k :=
    fun idx ↦ if h : ∃ i : Fin w, iOut i = idx then γ idx + γ iCtrl else γ idx
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    funext idx; dsimp only [fn]; by_cases h : ∃ i : Fin w, iOut i = idx
    · rw [dif_pos h, dif_pos h,
        dif_neg (show ¬∃ i : Fin w, iOut i = iCtrl from fun ⟨i, hi⟩ ↦ hne i hi),
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [dif_neg h, dif_neg h]
  ⟨fn, fn, hinv, hinv⟩

/-- Exact `CleanSim` for `cnotFanout` (pure Clifford bitwise NOT on `rOut` controlled by `ctrl`). -/
theorem cnotFanout_all_cleanSim {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (ctrl : Wire n) (w : ℕ) (rOut : QRegister w n) (rTarget : QRegister k n) (rRest : QRegister m n)
    (iCtrl : Fin k) (hc : rTarget iCtrl = ctrl)
    (iOut : Fin w → Fin k) (ho : ∀ i : Fin w, rTarget (iOut i) = rOut i)
    (hco : (QRegister.singleton ctrl).DisjointWires rOut)
    (h_tr : rTarget.DisjointWires rRest) :
    CleanSim rTarget rRest
      (bitPermUnitary (cnotFanoutAllPerm iCtrl iOut (fun i heq ↦
        hco.ne 0 i (by rw [QRegister.singleton_apply, ← hc, ← ho i, heq]))))
      (.circuit (Var := Var) (cnotFanout ctrl rOut hco (2 ^ w - 1))) := by
  refine CleanSim.ofCircuit_eq (Var := Var) rTarget rRest h_tr _ _ (matrix_ext_ket fun β ↦ ?_)
  rw [ket_cnotFanout, embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1; funext q
  have htb : ∀ i : Fin w, (2 ^ w - 1).testBit i.val = true := fun i ↦ by
    have : 2 ^ w - 1 = (1 <<< w) - 1 := by simp [Nat.shiftLeft_eq]
    rw [Nat.testBit_two_pow_sub_one]; simp [i.isLt]
  by_cases hqt : q ∈ Set.range rTarget.wires
  · rcases hqt with ⟨idx, rfl⟩; rw [writeReg_apply_reg]
    change (if β ctrl = 1 then xorMaskBit rOut (2 ^ w - 1) β else β) (rTarget idx) =
      cnotFanoutAllPerm iCtrl iOut _ (fun a ↦ β (rTarget a)) idx
    dsimp only [cnotFanoutAllPerm, Equiv.coe_fn_mk]
    by_cases h : ∃ i : Fin w, iOut i = idx
    · rcases h with ⟨i, hi⟩
      rw [dif_pos ⟨i, hi⟩, hc]
      have hoi : rOut i = rTarget idx := (ho i).symm.trans (congrArg rTarget.wires hi)
      by_cases hcb : β ctrl = 1
      · rw [if_pos hcb, hcb]; unfold xorMaskBit
        rw [dif_pos ⟨i, hoi⟩]
        have hch : Classical.choose (⟨i, hoi⟩ : ∃ j : Fin w, rOut j = rTarget idx) = i :=
          rOut.wires.injective ((Classical.choose_spec (⟨i, hoi⟩ : ∃ j : Fin w, rOut j = rTarget idx)).trans hoi.symm)
        simp only [hch, htb i, Bool.toNat_true, Nat.cast_one]
      · rw [if_neg hcb, show β ctrl = 0 by rcases bit_cases (β ctrl) with h0 | h1 <;> simp_all, add_zero]
    · rw [dif_neg h]
      by_cases hcb : β ctrl = 1
      · rw [if_pos hcb]; unfold xorMaskBit
        rw [dif_neg fun ⟨i, hi⟩ ↦ h ⟨i, rTarget.wires.injective ((ho i).trans hi)⟩]
      · rw [if_neg hcb]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hqt]
    have hnot : ¬∃ i : Fin w, rOut i = q := fun ⟨i, hi⟩ ↦ hqt ⟨iOut i, (ho i).trans hi⟩
    by_cases hcb : β ctrl = 1
    · rw [if_pos hcb]; unfold xorMaskBit; rw [dif_neg hnot]
    · rw [if_neg hcb]

/-- Exact `givensCat_phaseGradient` identity:
for ANY `bCat ≥ w` and ANY unitary `V` preparing `phaseGradientState bCat` from `|0⟩`,
`P0(rCat) · V⁻¹ · givensPhaseCatPerm · V = givens2Diag · P0(rCat)`! -/
theorem givensPhaseCat_apply_phaseGradient (bCat w : ℕ) (hw : w ≤ bCat)
    (V : Unitary (2 ^ bCat)) (hV : ∀ i, V.1 i 0 = phaseGradientState bCat i)
    (q0 q1 : ZMod 2) (k : ℕ) (hk : k < 2 ^ w) :
    let m := if q0 = 1 then k else 0
    let j := (if q1 = 1 then (2 ^ w - 1) - m else m) + q1.val
    let shift := bCat - w
    let P_top := (QRegister.block shift w (by omega) : QRegister w bCat).embedUnitary
      (bitPermUnitary (Equiv.ofBijective (fun γ ↦ basisBits w (modAddPerm w j ⟨bitsVal γ, bitsVal_lt γ⟩)) (by
        have hinj : Function.Injective (fun γ : BitAssignment w ↦ basisBits w (modAddPerm w j ⟨bitsVal γ, bitsVal_lt γ⟩)) := by
          intro a b h
          have hv : bitsVal a = bitsVal b := congrArg Fin.val ((modAddPerm w j).injective ((basisBits w).injective h))
          funext i; apply ZMod.val_injective 2
          rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
        exact ⟨hinj, Finite.surjective_of_injective hinj⟩)))
    P_top.1 *ᵥ phaseGradientState bCat =
      (let α := 2 * π * (k : ℝ) / (2 ^ w : ℝ)
       if q0 = 0 then 1
       else if q1 = 0 then Complex.exp (Complex.I * α)
       else Complex.exp (-(Complex.I * α))) • phaseGradientState bCat := by
  intro m j shift P_top
  rw [modAddTop_mulVec_phaseGradientState bCat w j hw]
  congr 1
  have hmod : Complex.exp ((2 * π * Complex.I * (j : ℂ)) / (2 ^ w : ℂ)) =
      Complex.exp ((2 * π * Complex.I * ((j % 2 ^ w : ℕ) : ℂ)) / (2 ^ w : ℂ)) := by
    have hne : (2 ^ w : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hdm := Nat.div_add_mod j (2 ^ w)
    have hj_c : (j : ℂ) = ((j % 2 ^ w : ℕ) : ℂ) + ((j / 2 ^ w : ℕ) : ℂ) * (2 ^ w : ℂ) := by
      have : j = j % 2 ^ w + j / 2 ^ w * 2 ^ w := by linarith
      exact_mod_cast this
    rw [hj_c, show (2 * π * Complex.I * (((j % 2 ^ w : ℕ) : ℂ) + ((j / 2 ^ w : ℕ) : ℂ) * (2 ^ w : ℂ))) / (2 ^ w : ℂ) =
        (2 * π * Complex.I * ((j % 2 ^ w : ℕ) : ℂ)) / (2 ^ w : ℂ) +
        (((j / 2 ^ w : ℕ) : ℤ) : ℂ) * (2 * π * Complex.I) by
      rw [Int.cast_natCast]; field_simp [hne],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hmod]
  exact givens_phase_eigen_eq w k hk q0 q1

private theorem embedUnitary_eval_CNOT {k n : ℕ} (r : QRegister k n) (a b : Wire k) (hab : a ≠ b) :
    r.embedUnitary (Circuit.CNOT a b hab).eval =
      (Circuit.CNOT (r a) (r b) (r.wires.injective.ne hab)).eval := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [embedUnitary_mulVec_ket, ket_CNOT]
  have hloc := ket_CNOT a b hab (fun i ↦ γ (r i))
  have hsum : ∑ j : Fin (2 ^ k), (Circuit.CNOT a b hab).eval.1 j (localIdx r γ) •
      ket (writeReg γ r (basisBits k j)) =
      ket (writeReg γ r (Function.update (fun i ↦ γ (r i)) b (γ (r b) + γ (r a)))) := by
    have hloc' : ∀ j : Fin (2 ^ k), (Circuit.CNOT a b hab).eval.1 j (localIdx r γ) =
        ket (Function.update (fun i ↦ γ (r i)) b (γ (r b) + γ (r a))) j := fun j ↦ by
      have := congrFun hloc j
      simp only [Matrix.mulVec, dotProduct, ket, basisState, localIdx, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
      simpa [ket, basisState, Pi.single_apply] using this
    rw [Finset.sum_eq_single ((basisBits k).symm (Function.update (fun i ↦ γ (r i)) b (γ (r b) + γ (r a))))]
    · rw [Equiv.apply_symm_apply, hloc', show ket _ _ = 1 from by simp [ket, basisState], one_smul]
    · intro j _ hj
      rw [hloc', show ket _ j = 0 from by simp [ket, basisState, Pi.single_eq_of_ne hj], zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]; congr 1; funext q
  by_cases hqb : q = r b
  · subst hqb; simp [writeReg_apply_reg]
  · rw [Function.update_of_ne hqb]
    by_cases hqr : q ∈ Set.range r.wires
    · rcases hqr with ⟨i, rfl⟩
      have hib : i ≠ b := fun h ↦ hqb (congrArg r.wires h)
      simp [writeReg_apply_reg, Function.update_of_ne hib]
    · exact writeReg_apply_of_not_mem _ _ _ _ hqr

private theorem embedUnitary_eval_H {k n : ℕ} (r : QRegister k n) (a : Wire k) :
    r.embedUnitary (Circuit.H a).eval = (Circuit.H (r a)).eval := by
  simp only [Circuit.H, Circuit.eval_single, ← embedUnitary_regComp]; rfl

private theorem embedUnitary_eval_S {k n : ℕ} (r : QRegister k n) (a : Wire k) :
    r.embedUnitary (Circuit.S a).eval = (Circuit.S (r a)).eval := by
  simp only [Circuit.S, Circuit.eval_single, ← embedUnitary_regComp]; rfl

private theorem embedUnitary_eval_Z {k n : ℕ} (r : QRegister k n) (a : Wire k) :
    r.embedUnitary (Circuit.Z a).eval = (Circuit.Z (r a)).eval := by
  simp only [Circuit.Z, Circuit.eval_single, ← embedUnitary_regComp]; rfl

private theorem embedUnitary_conjTranspose {k m : ℕ} (r : QRegister k m) (U : Unitary (2 ^ k)) :
    (r.embedUnitary U).1ᴴ = (r.embedUnitary U⁻¹).1 := by
  have hmul' : (r.embedUnitary U).1ᴴ * (r.embedUnitary U).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (r.embedUnitary U).2.1
  have hmulR : (r.embedUnitary U).1 * (r.embedUnitary U⁻¹).1 = 1 := by
    change r.embedMatrix U.1 * r.embedMatrix U.1ᴴ = 1
    rw [← QRegister.embedMatrix_mul,
      show U.1 * U.1ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using U.2.2,
      QRegister.embedMatrix_one]
  calc (r.embedUnitary U).1ᴴ
      = (r.embedUnitary U).1ᴴ * ((r.embedUnitary U).1 * (r.embedUnitary U⁻¹).1) := by
          rw [hmulR, Matrix.mul_one]
    _ = ((r.embedUnitary U).1ᴴ * (r.embedUnitary U).1) * (r.embedUnitary U⁻¹).1 := by
          rw [Matrix.mul_assoc]
    _ = (r.embedUnitary U⁻¹).1 := by rw [hmul', Matrix.one_mul]

private theorem bitPermUnitary_inv {k : ℕ} (perm : Equiv.Perm (BitAssignment k)) :
    (bitPermUnitary perm)⁻¹ = bitPermUnitary perm.symm := by
  refine inv_eq_of_mul_eq_one_right ?_
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, Submonoid.coe_one, Matrix.one_mulVec]
  have h1 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) perm.symm γ
  have h2 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) perm (perm.symm γ)
  rw [QRegister.whole_embedUnitary] at h1 h2
  rw [h1, show writeReg γ (QRegister.whole k) (perm.symm fun i ↦ γ ((QRegister.whole k).wires i)) = perm.symm γ from funext fun i ↦ writeReg_apply_reg γ _ _ i,
    h2, show writeReg (perm.symm γ) (QRegister.whole k) (perm fun i ↦ (perm.symm γ) ((QRegister.whole k).wires i)) = perm (perm.symm γ) from funext fun i ↦ writeReg_apply_reg _ _ _ i,
    Equiv.apply_symm_apply]

/-! ## Section 2: Exact `CleanSim` & Catalytic Bridge for `givensGateDyn` -/

/-- Exact `CleanSim` for `givensGateDyn`: realizes `givensCatUnitary w` on
`({q0, q1} ⊕ rAng) ⊕ rCatTop` with clean scratch `rMask ⊕ rAnc` (`8*w - 4` `T`, `0` `TOFF`). -/
theorem givensGateDyn_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (w : ℕ) (q0 q1 : Wire n) (rAng rMask rCatTop : QRegister w n) (rAnc : QRegister (w - 1) n)
    (hq01 : q0 ≠ q1)
    (h0a : (QRegister.singleton q0).DisjointWires rAng)
    (h0m : (QRegister.singleton q0).DisjointWires rMask)
    (h0c : (QRegister.singleton q0).DisjointWires rCatTop)
    (h0an : (QRegister.singleton q0).DisjointWires rAnc)
    (h1a : (QRegister.singleton q1).DisjointWires rAng)
    (h1m : (QRegister.singleton q1).DisjointWires rMask)
    (h1c : (QRegister.singleton q1).DisjointWires rCatTop)
    (h1an : (QRegister.singleton q1).DisjointWires rAnc)
    (ham : rAng.DisjointWires rMask)
    (hac : rAng.DisjointWires rCatTop)
    (haan : rAng.DisjointWires rAnc)
    (hmc : rMask.DisjointWires rCatTop)
    (hman : rMask.DisjointWires rAnc)
    (hcan : rCatTop.DisjointWires rAnc) :
    let h01 : (QRegister.singleton q0).DisjointWires (QRegister.singleton q1) := by
      rw [QRegister.disjoint_iff]; intro i j; simpa using hq01
    let rQ := (QRegister.singleton q0).concat (QRegister.singleton q1) h01
    let hqa : rQ.DisjointWires rAng := disjoint_concat_left h01 h0a h1a
    let rTarget := rQ.concat rAng hqa
    let htc : rTarget.DisjointWires rCatTop :=
      disjoint_concat_left hqa (disjoint_concat_left h01 h0c h1c) hac
    let rFull := rTarget.concat rCatTop htc
    let rScr := rMask.concat rAnc hman
    let h10 : (1 : Wire (2 + w)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h
      change (1 : Fin (2 + w)).val = (0 : Fin (2 + w)).val at hv
      have h1 : (1 : Fin (2 + w)).val = 1 :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w))
      rw [h1] at hv; exact Nat.one_ne_zero hv
    let cPre : Circuit (2 + w) := Circuit.CNOT (1 : Wire (2 + w)) 0 h10 ;;ᶜ
      Circuit.S 1 ;;ᶜ Circuit.H 1
    let cPost : Circuit (2 + w) := Circuit.H (1 : Wire (2 + w)) ;;ᶜ
      sDagCirc 1 ;;ᶜ Circuit.CNOT (1 : Wire (2 + w)) 0 h10
    let U_pre : Unitary (2 ^ ((2 + w) + w)) :=
      (prefixRegK (2 + w) w (by omega) : QRegister (2 + w) ((2 + w) + w)).embedUnitary cPre.eval
    let U_post : Unitary (2 ^ ((2 + w) + w)) :=
      (prefixRegK (2 + w) w (by omega) : QRegister (2 + w) ((2 + w) + w)).embedUnitary cPost.eval
    CleanSim rFull rScr
      (if w = 0 then 1 else U_post * bitPermUnitary (givensPhaseCatPerm w) * U_pre)
      (givensGateDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m h0c h0an h1a h1m h1c h1an ham hac haan hmc hman hcan) := by
  intro h01 rQ hqa rTarget htc rFull rScr h10 cPre cPost U_pre U_post
  have hdisj : rFull.DisjointWires rScr :=
    disjoint_concat_left htc
      (disjoint_concat_left hqa (disjoint_concat_left h01
        (disjoint_concat_right hman h0m h0an)
        (disjoint_concat_right hman h1m h1an))
        (disjoint_concat_right hman ham haan))
      (disjoint_concat_right hman hmc.symm hcan)
  cases w with
  | zero =>
    simp only [↓reduceIte, givensGateDyn]
    exact CleanSim.ofCircuit_eq rFull rScr hdisj Circuit.identity 1 (by simp)
  | succ b =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, givensGateDyn]
    have h_fm : rFull.DisjointWires rMask :=
      disjoint_concat_left htc
        (disjoint_concat_left hqa (disjoint_concat_left h01 h0m h1m) ham) hmc.symm
    have h_fan : rFull.DisjointWires rAnc :=
      disjoint_concat_left htc
        (disjoint_concat_left hqa (disjoint_concat_left h01 h0an h1an) haan) hcan
    let iQ0 : Fin ((2 + (b + 1)) + (b + 1)) := Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)
    let iQ1 : Fin ((2 + (b + 1)) + (b + 1)) := Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 1)
    let iAng : Fin (b + 1) → Fin ((2 + (b + 1)) + (b + 1)) :=
      fun i ↦ Fin.castAdd (b + 1) (Fin.natAdd 2 i)
    have hq0_eq : rFull iQ0 = q0 := by
      dsimp only [rFull, rTarget, rQ, iQ0]
      rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
      exact QRegister.concat_apply_left (QRegister.singleton q0) (QRegister.singleton q1) h01 0
    have hq1_eq : rFull iQ1 = q1 := by
      dsimp only [rFull, rTarget, rQ, iQ1]
      rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
      exact QRegister.concat_apply_right (QRegister.singleton q0) (QRegister.singleton q1) h01 0
    have hang_eq : ∀ i, rFull (iAng i) = rAng i := fun i ↦ by
      simp [rFull, rTarget, iAng, QRegister.concat_apply_left, QRegister.concat_apply_right]
    -- 1. `fan` on `rFull ⊕ rMask` with scratch `rAnc`
    let iQ1' : Fin (((2 + (b + 1)) + (b + 1)) + (b + 1)) := Fin.castAdd (b + 1) iQ1
    let iMask' : Fin (b + 1) → Fin (((2 + (b + 1)) + (b + 1)) + (b + 1)) :=
      fun i ↦ Fin.natAdd ((2 + (b + 1)) + (b + 1)) i
    have hfan_cs := cnotFanout_all_cleanSim (Var := Var) q1 (b + 1) rMask
      (rFull.concat rMask h_fm) rAnc iQ1'
      (by simp [iQ1', QRegister.concat_apply_left, hq1_eq])
      iMask' (fun i ↦ by simp [iMask', QRegister.concat_apply_right])
      h1m (disjoint_concat_left h_fm h_fan hman)
    -- 2. `gidneyAddWithCarry` lifted to `rFull ⊕ rMask` with scratch `rAnc`
    let rEmbAddFn : Fin (1 + ((b + 1) + (b + 1))) → Fin (((2 + (b + 1)) + (b + 1)) + (b + 1)) := fun idx ↦
      if h0 : idx.val = 0 then iQ1'
      else if h1 : idx.val < 1 + (b + 1) then
        Fin.natAdd ((2 + (b + 1)) + (b + 1)) ⟨idx.val - 1, by omega⟩
      else Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) ⟨idx.val - (1 + (b + 1)), by have := idx.isLt; omega⟩)
    let rEmbAdd : QRegister (1 + ((b + 1) + (b + 1))) (((2 + (b + 1)) + (b + 1)) + (b + 1)) :=
      { wires := ⟨rEmbAddFn,
          fun x y hxy ↦ by
            dsimp only [rEmbAddFn] at hxy
            by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
            · exact Fin.ext (hx0.trans hy0.symm)
            · simp only [dif_pos hx0, dif_neg hy0] at hxy; split_ifs at hxy <;>
                (have hv := congrArg Fin.val hxy; simp [iQ1', iQ1, Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
            · simp only [dif_neg hx0, dif_pos hy0] at hxy; split_ifs at hxy <;>
                (have hv := congrArg Fin.val hxy; simp [iQ1', iQ1, Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
            · by_cases hx1 : x.val < 1 + (b + 1) <;> by_cases hy1 : y.val < 1 + (b + 1)
              · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
              · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hcompAdd : ∀ idx,
        ((QRegister.singleton q1).concat (rMask.concat rCatTop hmc) (disjoint_concat_right hmc h1m h1c)) idx =
        (rFull.concat rMask h_fm) (rEmbAdd idx) := by
      intro idx; by_cases h0 : idx.val = 0
      · have hi : idx = Fin.castAdd ((b + 1) + (b + 1)) (0 : Fin 1) := Fin.ext (by simp [h0])
        rw [hi, QRegister.concat_apply_left]
        have hr : rEmbAdd (Fin.castAdd ((b + 1) + (b + 1)) (0 : Fin 1)) = iQ1' := by
          change rEmbAddFn (Fin.castAdd ((b + 1) + (b + 1)) (0 : Fin 1)) = iQ1'
          simp only [rEmbAddFn, Fin.val_castAdd, Fin.val_zero, ↓reduceDIte]
        rw [hr]; dsimp only [iQ1']; rw [QRegister.concat_apply_left, hq1_eq]; rfl
      · by_cases h1 : idx.val < 1 + (b + 1)
        · have hsub1 : idx.val - 1 < b + 1 := by omega
          have hi : idx = Fin.natAdd 1 (Fin.castAdd (b + 1) ⟨idx.val - 1, hsub1⟩) :=
            Fin.ext (by dsimp only [Fin.val_natAdd, Fin.val_castAdd]; omega)
          rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_left]
          have hr : rEmbAdd (Fin.natAdd 1 (Fin.castAdd (b + 1) ⟨idx.val - 1, hsub1⟩)) =
              Fin.natAdd ((2 + (b + 1)) + (b + 1)) ⟨idx.val - 1, hsub1⟩ := by
            change rEmbAddFn (Fin.natAdd 1 (Fin.castAdd (b + 1) ⟨idx.val - 1, hsub1⟩)) = _
            have h0' : (Fin.natAdd 1 (Fin.castAdd (b + 1) ⟨idx.val - 1, hsub1⟩)).val ≠ 0 := by
              dsimp only [Fin.val_natAdd]; omega
            have h1' : (Fin.natAdd 1 (Fin.castAdd (b + 1) ⟨idx.val - 1, hsub1⟩)).val < 1 + (b + 1) := by
              dsimp only [Fin.val_natAdd, Fin.val_castAdd]; omega
            simp only [rEmbAddFn, h0', h1', ↓reduceDIte]
            exact congrArg (Fin.natAdd ((2 + (b + 1)) + (b + 1))) (Fin.ext (by dsimp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
          rw [hr, QRegister.concat_apply_right]
        · have hsub2 : idx.val - (1 + (b + 1)) < b + 1 := by have := idx.isLt; omega
          have hi : idx = Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨idx.val - (1 + (b + 1)), hsub2⟩) :=
            Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
          rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_right]
          have hr : rEmbAdd (Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨idx.val - (1 + (b + 1)), hsub2⟩)) =
              Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) ⟨idx.val - (1 + (b + 1)), hsub2⟩) := by
            change rEmbAddFn (Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨idx.val - (1 + (b + 1)), hsub2⟩)) = _
            have h0' : (Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨idx.val - (1 + (b + 1)), hsub2⟩)).val ≠ 0 := by
              dsimp only [Fin.val_natAdd]; omega
            have h1' : ¬(Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨idx.val - (1 + (b + 1)), hsub2⟩)).val < 1 + (b + 1) := by
              dsimp only [Fin.val_natAdd]; omega
            simp only [rEmbAddFn, h0', h1', ↓reduceDIte]
            exact congrArg (Fin.castAdd (b + 1)) (congrArg (Fin.natAdd (2 + (b + 1)))
              (Fin.ext (by dsimp only [Fin.val_natAdd]; omega)))
          rw [hr, QRegister.concat_apply_left]
          exact (QRegister.concat_apply_right rTarget rCatTop htc _).symm
    have hadd_cs := CleanSim.ofSubTarget rEmbAdd hcompAdd
      (gidneyAddWithCarry_cleanSim (Var := Var) v b q1 rMask rCatTop rAnc h1m h1c h1an hmc hman hcan)
    -- Compose `fan ; add ; fan` and apply `CleanSim.andMask_perm`
    let rExt := rFull.concat rMask h_fm
    have hfan_add_fan := CleanSim.seq (disjoint_concat_left h_fm h_fan hman) hfan_cs
      (CleanSim.seq (disjoint_concat_left h_fm h_fan hman) hadd_cs hfan_cs)
    let πCore : Equiv.Perm (BitAssignment (((2 + (b + 1)) + (b + 1)) + (b + 1))) :=
      let patchTop (γ : BitAssignment (((2 + (b + 1)) + (b + 1)) + (b + 1))) (val : ℕ) :=
        fun idx ↦
          if h : 2 + (b + 1) ≤ idx.val ∧ idx.val < (2 + (b + 1)) + (b + 1) then
            basisBits (b + 1) ⟨val % 2 ^ (b + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
              ⟨idx.val - (2 + (b + 1)), by omega⟩
          else γ idx
      let fn (s : Bool) (γ : BitAssignment (((2 + (b + 1)) + (b + 1)) + (b + 1))) :=
        let q1 := γ iQ1'
        let mVal := bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))
        let cVal := bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i)))
        let eff := (if q1 = 1 then (2 ^ (b + 1) - 1) - mVal else mVal) + q1.val
        patchTop γ (if s then cVal + eff else cVal + (2 ^ (b + 1) - eff % 2 ^ (b + 1)))
      have hpres : ∀ s γ idx,
          ¬(2 + (b + 1) ≤ idx.val ∧ idx.val < (2 + (b + 1)) + (b + 1)) → fn s γ idx = γ idx :=
        fun _ _ _ hn ↦ by dsimp only [fn, patchTop]; rw [dif_neg hn]
      have htop_v : ∀ s γ,
          bitsVal (fun i : Fin (b + 1) ↦ fn s γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) =
          (if s then bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) +
              ((if γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))
                else bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))) + (γ iQ1').val)
           else bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) +
              (2 ^ (b + 1) - ((if γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))
                else bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))) + (γ iQ1').val) % 2 ^ (b + 1))) % 2 ^ (b + 1) :=
        fun s γ ↦ by
          set val := if s then bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) +
              ((if γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))
                else bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))) + (γ iQ1').val)
            else bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) +
              (2 ^ (b + 1) - ((if γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))
                else bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))) + (γ iQ1').val) % 2 ^ (b + 1))
          have he : (fun i : Fin (b + 1) ↦ fn s γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) =
              basisBits (b + 1) ⟨val % 2 ^ (b + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := funext fun i ↦ by
            dsimp only [fn, patchTop]; rw [dif_pos (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)]
            exact congrArg (basisBits (b + 1) ⟨val % 2 ^ (b + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
              (Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]))
          rw [he]; exact congrArg Fin.val (Equiv.symm_apply_apply (basisBits (b + 1)) _)
      have hinv_lr : ∀ (s1 s2 : Bool), s1 ≠ s2 → ∀ γ, fn s2 (fn s1 γ) = γ := fun s1 s2 hne γ ↦ by
        funext idx
        by_cases h : 2 + (b + 1) ≤ idx.val ∧ idx.val < (2 + (b + 1)) + (b + 1)
        · have hq1 : fn s1 γ iQ1' = γ iQ1' := hpres s1 γ iQ1' (by
            dsimp only [iQ1', iQ1, Fin.val_castAdd]; change ¬(2 + (b + 1) ≤ 1 ∧ _); omega)
          have hm : (fun i : Fin (b + 1) ↦ fn s1 γ (iMask' i)) = fun i ↦ γ (iMask' i) :=
            funext fun i ↦ hpres s1 γ (iMask' i) (by
              dsimp only [iMask', Fin.val_natAdd]; omega)
          have htop_eq := htop_v s1 γ
          have hstep : fn s2 (fn s1 γ) idx =
              basisBits (b + 1) ⟨(if s2 then
                bitsVal (fun i : Fin (b + 1) ↦ fn s1 γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) +
                  ((if fn s1 γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ fn s1 γ (iMask' i))
                    else bitsVal (fun i : Fin (b + 1) ↦ fn s1 γ (iMask' i))) + (fn s1 γ iQ1').val)
              else bitsVal (fun i : Fin (b + 1) ↦ fn s1 γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) +
                  (2 ^ (b + 1) - ((if fn s1 γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ fn s1 γ (iMask' i))
                    else bitsVal (fun i : Fin (b + 1) ↦ fn s1 γ (iMask' i))) + (fn s1 γ iQ1').val) % 2 ^ (b + 1))) % 2 ^ (b + 1),
                Nat.mod_lt _ (Nat.two_pow_pos _)⟩ ⟨idx.val - (2 + (b + 1)), by omega⟩ := by
            dsimp only [fn, patchTop]; exact dif_pos h
          rw [hstep, hq1, hm, htop_eq]
          set cVal := bitsVal (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i)))
          set j := (if γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))
            else bitsVal (fun i : Fin (b + 1) ↦ γ (iMask' i))) + (γ iQ1').val
          have hc_lt : cVal < 2 ^ (b + 1) := bitsVal_lt _
          have hj_lt : j % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hv : (if s2 then (if s1 then cVal + j else cVal + (2 ^ (b + 1) - j % 2 ^ (b + 1))) % 2 ^ (b + 1) + j
            else (if s1 then cVal + j else cVal + (2 ^ (b + 1) - j % 2 ^ (b + 1))) % 2 ^ (b + 1) +
              (2 ^ (b + 1) - j % 2 ^ (b + 1))) % 2 ^ (b + 1) = cVal := by
            have hdm := Nat.div_add_mod j (2 ^ (b + 1))
            cases s1 <;> cases s2
            · exact absurd rfl hne
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]
              rw [show cVal + (2 ^ (b + 1) - j % 2 ^ (b + 1)) + j =
                  (cVal + 2 ^ (b + 1)) + 2 ^ (b + 1) * (j / 2 ^ (b + 1)) by omega,
                Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod]
              rw [show cVal + j + (2 ^ (b + 1) - j % 2 ^ (b + 1)) =
                  (cVal + 2 ^ (b + 1)) + 2 ^ (b + 1) * (j / 2 ^ (b + 1)) by omega,
                Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
            · exact absurd rfl hne
          rw [show (⟨_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (b + 1))) =
              (basisBits (b + 1)).symm (fun i : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) from
            Fin.ext (by dsimp only; exact hv)]
          rw [Equiv.apply_symm_apply]
          exact congrArg γ (Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega))
        · rw [hpres s2 _ idx h, hpres s1 _ idx h]
      { toFun := fn true, invFun := fn false,
        left_inv := hinv_lr true false (by decide),
        right_inv := hinv_lr false true (by decide) }
    have hbit_comp : ∀ (mVal : ℕ) (hm : mVal < 2 ^ (b + 1)),
        bitsVal (fun i : Fin (b + 1) ↦
          basisBits (b + 1) ⟨mVal, hm⟩ i + (1 : ZMod 2)) = (2 ^ (b + 1) - 1) - mVal := by
      intro mVal hm
      have h1 : ∀ (k : ℕ) (f : Fin k → ZMod 2),
          bitsVal (fun i ↦ f i + 1) + bitsVal f = 2 ^ k - 1 := by
        intro k; induction k with
        | zero => intro f; simp [bitsVal]
        | succ k ih =>
          intro f; rw [bitsVal_succ (fun i ↦ f i + 1), bitsVal_succ f]
          have h0 : (f 0 + 1).val + (f 0).val = 1 := by
            rcases bit_cases (f 0) with h | h <;> rw [h] <;> decide
          have ih' := ih (fun i ↦ f i.succ)
          have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]; omega
      have hsum := h1 (b + 1) (basisBits (b + 1) ⟨mVal, hm⟩)
      have hbv : bitsVal (basisBits (b + 1) ⟨mVal, hm⟩) = mVal :=
        congrArg Fin.val (Equiv.symm_apply_apply (basisBits (b + 1)) ⟨mVal, hm⟩)
      omega
    have hr0 : rEmbAdd 0 = iQ1' := by
      change rEmbAddFn 0 = iQ1'; simp only [rEmbAddFn, Fin.val_zero, ↓reduceDIte]
    have hrM : ∀ i : Fin (b + 1), rEmbAdd (Fin.natAdd 1 (Fin.castAdd (b + 1) i)) = iMask' i := fun i ↦ by
      change rEmbAddFn _ = iMask' i
      have h0' : (Fin.natAdd 1 (Fin.castAdd (b + 1) i)).val ≠ 0 := by dsimp only [Fin.val_natAdd]; omega
      have h1' : (Fin.natAdd 1 (Fin.castAdd (b + 1) i)).val < 1 + (b + 1) := by dsimp only [Fin.val_natAdd, Fin.val_castAdd]; omega
      simp only [rEmbAddFn, h0', h1', ↓reduceDIte]
      exact Fin.ext (by dsimp only [iMask', Fin.val_natAdd, Fin.val_castAdd]; omega)
    have hrC : ∀ i : Fin (b + 1), rEmbAdd (Fin.natAdd 1 (Fin.natAdd (b + 1) i)) =
        Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i) := fun i ↦ by
      change rEmbAddFn _ = _
      have h0' : (Fin.natAdd 1 (Fin.natAdd (b + 1) i)).val ≠ 0 := by dsimp only [Fin.val_natAdd]; omega
      have h1' : ¬(Fin.natAdd 1 (Fin.natAdd (b + 1) i)).val < 1 + (b + 1) := by dsimp only [Fin.val_natAdd]; omega
      simp only [rEmbAddFn, h0', h1', ↓reduceDIte]
      exact congrArg (Fin.castAdd (b + 1)) (congrArg (Fin.natAdd (2 + (b + 1))) (Fin.ext (by dsimp only [Fin.val_natAdd]; omega)))
    have hcore_cs : CleanSim rExt rAnc (bitPermUnitary πCore)
        (.seq (.circuit (cnotFanout q1 rMask h1m (2 ^ (b + 1) - 1)))
          (.seq (gidneyAddWithCarry v b q1 rMask rCatTop rAnc h1m h1c h1an hmc hman hcan)
            (.circuit (cnotFanout q1 rMask h1m (2 ^ (b + 1) - 1))))) := by
      have hU_eq : ∀ γ : BitAssignment (((2 + (b + 1)) + (b + 1)) + (b + 1)),
          let fnF (δ : BitAssignment (((2 + (b + 1)) + (b + 1)) + (b + 1))) idx :=
            if h : ∃ i : Fin (b + 1), iMask' i = idx then δ idx + δ iQ1' else δ idx
          let γ1 := fnF γ
          let γ2 := writeReg γ1 rEmbAdd (addWithCarryFun (b + 1) fun i ↦ γ1 (rEmbAdd i))
          fnF γ2 = πCore γ := by
        intro γ fnF γ1 γ2
        have hq1_1 : γ1 iQ1' = γ iQ1' := dif_neg fun ⟨i, hi⟩ ↦ by
          have hv := congrArg Fin.val hi; dsimp only [iMask', iQ1', iQ1, Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        have hq1_2 : γ2 iQ1' = γ iQ1' := by
          dsimp only [γ2]
          rw [← hr0, writeReg_apply_reg, addWithCarryFun_0, hr0, hq1_1]
        have hm_1 : ∀ i : Fin (b + 1), γ1 (iMask' i) = γ (iMask' i) + γ iQ1' := fun i ↦ by
          dsimp only [γ1, fnF]; rw [dif_pos ⟨i, rfl⟩]
        have hm_2 : ∀ i : Fin (b + 1), γ2 (iMask' i) = γ1 (iMask' i) := fun i ↦ by
          dsimp only [γ2]
          rw [← hrM i, writeReg_apply_reg, addWithCarryFun_a, hrM i]
        have hc_1 : ∀ i : Fin (b + 1),
            γ1 (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i)) =
            γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i)) := fun i ↦
          dif_neg fun ⟨j, hj⟩ ↦ by
            have hv := congrArg Fin.val hj; dsimp only [iMask', Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        have hadd_m_aux : ∀ (f : BitAssignment (b + 1)) (c : ZMod 2),
            bitsVal (fun a : Fin (b + 1) ↦ f a + c) =
              if c = 1 then (2 ^ (b + 1) - 1) - bitsVal f else bitsVal f := by
          intro f c
          by_cases hq : c = 1
          · rw [if_pos hq]
            have heq_f : f = basisBits (b + 1) ⟨bitsVal f, bitsVal_lt f⟩ :=
              (Equiv.apply_symm_apply (basisBits (b + 1)) f).symm
            have harg' : (fun a : Fin (b + 1) ↦ f a + c) =
                fun a : Fin (b + 1) ↦ basisBits (b + 1) ⟨bitsVal f, bitsVal_lt f⟩ a + (1 : ZMod 2) :=
              funext fun a ↦ by rw [hq, congrFun heq_f a]
            rw [harg']; exact hbit_comp (bitsVal f) (bitsVal_lt f)
          · rw [if_neg hq]
            have hz : c = 0 := by rcases bit_cases c with h0 | h1; exact h0; exact absurd h1 hq
            exact congrArg bitsVal (funext fun a ↦ by rw [hz, add_zero])
        funext idx
        by_cases htop : 2 + (b + 1) ≤ idx.val ∧ idx.val < (2 + (b + 1)) + (b + 1)
        · let i : Fin (b + 1) := ⟨idx.val - (2 + (b + 1)), by omega⟩
          have hidx_eq : idx = Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i) :=
            Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, i]; omega)
          have hno_m : ¬∃ j : Fin (b + 1), iMask' j = idx := fun ⟨j, hj⟩ ↦ by
            have hv := congrArg Fin.val hj; dsimp only [iMask', Fin.val_natAdd] at hv; omega
          change fnF γ2 idx = πCore γ idx
          dsimp only [fnF, γ2]; rw [dif_neg hno_m]
          have hx : idx = rEmbAdd (Fin.natAdd 1 (Fin.natAdd (b + 1) i)) := hidx_eq.trans (hrC i).symm
          rw [hx, writeReg_apply_reg, addWithCarryFun_t]
          have hadd_m : bitsVal (fun a : Fin (b + 1) ↦ γ1 (rEmbAdd (Fin.natAdd 1 (Fin.castAdd (b + 1) a)))) =
              if γ iQ1' = 1 then (2 ^ (b + 1) - 1) - bitsVal (fun a : Fin (b + 1) ↦ γ (iMask' a))
              else bitsVal (fun a : Fin (b + 1) ↦ γ (iMask' a)) := by
            have harg : (fun a : Fin (b + 1) ↦ γ1 (rEmbAdd (Fin.natAdd 1 (Fin.castAdd (b + 1) a)))) =
                fun a : Fin (b + 1) ↦ γ (iMask' a) + γ iQ1' := funext fun a ↦ by
              rw [hrM a, hm_1 a]
            rw [harg]; exact hadd_m_aux (fun a ↦ γ (iMask' a)) (γ iQ1')
          have hadd_c : bitsVal (fun a : Fin (b + 1) ↦ γ1 (rEmbAdd (Fin.natAdd 1 (Fin.natAdd (b + 1) a)))) =
              bitsVal (fun a : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) a))) :=
            congrArg bitsVal (funext fun a ↦ by rw [hrC a, hc_1 a])
          have hadd_0 : γ1 (rEmbAdd 0) = γ iQ1' := by rw [hr0, hq1_1]
          rw [hadd_m, hadd_c, hadd_0]
          dsimp only [πCore, Equiv.coe_fn_mk]
          have htop' : 2 + (b + 1) ≤ (rEmbAdd.wires (Fin.natAdd 1 (Fin.natAdd (b + 1) i))).val ∧
              (rEmbAdd.wires (Fin.natAdd 1 (Fin.natAdd (b + 1) i))).val < 2 + (b + 1) + (b + 1) := by
            rw [← hx]; exact htop
          rw [dif_pos htop']
          have hi_val : (rEmbAdd.wires (Fin.natAdd 1 (Fin.natAdd (b + 1) i))).val - (2 + (b + 1)) = i.val := by
            rw [← hx]
          have hfin : (⟨(rEmbAdd.wires (Fin.natAdd 1 (Fin.natAdd (b + 1) i))).val - (2 + (b + 1)), by omega⟩ : Fin (b + 1)) = i :=
            Fin.ext hi_val
          rw [hfin]
          exact congrArg (fun v : ℕ ↦ basisBits (b + 1) ⟨v % 2 ^ (b + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i)
            (by simp only [↓reduceIte, add_assoc])
        · dsimp only [πCore, Equiv.coe_fn_mk]; rw [dif_neg htop]
          by_cases hm : ∃ i : Fin (b + 1), iMask' i = idx
          · rcases hm with ⟨i, rfl⟩
            change fnF γ2 (iMask' i) = γ (iMask' i)
            dsimp only [fnF]; rw [dif_pos ⟨i, rfl⟩, hq1_2, hm_2, hm_1,
              add_assoc, CharTwo.add_self_eq_zero, add_zero]
          · change fnF γ2 idx = γ idx
            dsimp only [fnF]; rw [dif_neg hm]
            by_cases hmem : idx ∈ Set.range rEmbAdd.wires
            · rcases hmem with ⟨x, hx⟩
              by_cases hx0 : x.val = 0
              · have : x = 0 := Fin.ext hx0; subst this
                have : idx = iQ1' := hx.symm.trans hr0
                rw [this, hq1_2]
              · by_cases hx1 : x.val < 1 + (b + 1)
                · exfalso; refine hm ⟨⟨x.val - 1, by omega⟩, ?_⟩
                  rw [← hrM ⟨x.val - 1, by omega⟩, ← hx]
                  exact congrArg rEmbAdd.wires (Fin.ext (by dsimp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
                · exfalso; refine htop ?_
                  have hxeq : x = Fin.natAdd 1 (Fin.natAdd (b + 1) ⟨x.val - (1 + (b + 1)), by have := x.isLt; omega⟩) :=
                    Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
                  have hx' : idx = Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) ⟨x.val - (1 + (b + 1)), by have := x.isLt; omega⟩) := by
                    rw [← hrC, ← hxeq, hx]
                  rw [hx']; dsimp only [Fin.val_castAdd, Fin.val_natAdd]; have := x.isLt; omega
            · dsimp only [γ2]; rw [writeReg_apply_of_not_mem _ _ _ _ hmem]
              exact dif_neg hm
      have hU_mul : bitPermUnitary (cnotFanoutAllPerm iQ1' iMask' (by
            intro i h; have hv := congrArg Fin.val h; dsimp only [iQ1', iQ1, iMask', Fin.val_castAdd, Fin.val_natAdd] at hv; omega)) *
          rEmbAdd.embedUnitary (addWithCarryUnitary (b + 1)) *
            bitPermUnitary (cnotFanoutAllPerm iQ1' iMask' (by
              intro i h; have hv := congrArg Fin.val h; dsimp only [iQ1', iQ1, iMask', Fin.val_castAdd, Fin.val_natAdd] at hv; omega)) =
          bitPermUnitary πCore := by
        apply Subtype.ext; apply matrix_ext_ket; intro γ
        have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole _) πCore γ
        rw [QRegister.whole_embedUnitary] at hR; rw [hR]
        simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [← QRegister.whole_embedUnitary (bitPermUnitary (cnotFanoutAllPerm iQ1' iMask' _))]
        rw [embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole _) _ γ,
          addWithCarryUnitary, embedUnitary_bitPermUnitary_mulVec_ket rEmbAdd _ _,
          embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole _) _ _]
        have hwr_w : ∀ (δ : BitAssignment ((2 + (b + 1)) + (b + 1) + (b + 1)))
            (p : Equiv.Perm (BitAssignment ((2 + (b + 1)) + (b + 1) + (b + 1)))),
            writeReg δ (QRegister.whole _) (p fun i ↦ δ ((QRegister.whole _).wires i)) = p δ :=
          fun δ p ↦ funext fun i ↦ writeReg_apply_reg δ (QRegister.whole _) _ i
        rw [hwr_w, hwr_w, hwr_w]
        congr 1; exact hU_eq γ
      intro Θ hΘ; have h := hfan_add_fan Θ hΘ; rwa [hU_mul] at h
    have hmask_cs := CleanSim.andMask_perm v q0 rFull iQ0 hq0_eq (b + 1) rAng rMask rAnc
      iAng hang_eq h0a h0m ham h_fm h_fan hman πCore
      (by intro γ; dsimp only [πCore, Equiv.coe_fn_mk]
          rw [dif_neg (by simp [iQ0, Fin.val_castAdd])])
      (by intro γ i; dsimp only [πCore, Equiv.coe_fn_mk]
          rw [dif_neg (by simp [iAng, Fin.val_castAdd, Fin.val_natAdd]; omega)])
      (by intro γ i; dsimp only [πCore, Equiv.coe_fn_mk]
          rw [dif_neg (by simp [Fin.val_natAdd])])
      hcore_cs
    have hmask_eq : ∀ γ,
        (fun idx ↦ πCore (Fin.addCases γ (fun i ↦ γ iQ0 * γ (iAng i))) (Fin.castAdd (b + 1) idx)) =
        givensPhaseCatPerm (b + 1) γ := fun γ ↦ by
      funext idx; dsimp only [πCore, givensPhaseCatPerm, Equiv.coe_fn_mk]
      have hq1_e : Fin.addCases γ (fun i ↦ γ iQ0 * γ (iAng i)) iQ1' = γ (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 1)) := by
        dsimp only [iQ1', iQ1]; exact Fin.addCases_left _
      have hm_e : bitsVal (fun i : Fin (b + 1) ↦ Fin.addCases γ (fun i ↦ γ iQ0 * γ (iAng i)) (iMask' i)) =
          if γ (Fin.castAdd (b + 1) (Fin.castAdd (b + 1) 0)) = 1 then
            bitsVal (fun a : Fin (b + 1) ↦ γ (Fin.castAdd (b + 1) (Fin.natAdd 2 a)))
          else 0 := by
        have harg : (fun i : Fin (b + 1) ↦ Fin.addCases γ (fun i ↦ γ iQ0 * γ (iAng i)) (iMask' i)) =
            fun i : Fin (b + 1) ↦ γ iQ0 * γ (iAng i) := funext fun i ↦ Fin.addCases_right _
        rw [harg]
        by_cases h0 : γ iQ0 = 1
        · rw [if_pos h0]; simp_rw [h0, one_mul]; rfl
        · have hz : γ iQ0 = 0 := by
            rcases bit_cases (γ iQ0) with h | h
            · exact h
            · exact absurd h h0
          rw [if_neg h0]; simp_rw [hz, zero_mul]
          have hbv0 : ∀ m : ℕ, bitsVal (fun _ : Fin m ↦ (0 : ZMod 2)) = 0 := fun m ↦ by
            induction m with
            | zero => simp [bitsVal]
            | succ m ih => rw [bitsVal_succ]; simp [ih]
          exact hbv0 (b + 1)
      have hc_e : (fun i : Fin (b + 1) ↦ Fin.addCases γ (fun i ↦ γ iQ0 * γ (iAng i))
          (Fin.castAdd (b + 1) (Fin.natAdd (2 + (b + 1)) i))) =
          fun i ↦ γ (Fin.natAdd (2 + (b + 1)) i) := funext fun i ↦ Fin.addCases_left _
      by_cases htop : 2 + (b + 1) ≤ idx.val
      · rw [dite_eq_left (by have := idx.isLt; simp [Fin.val_castAdd]; omega), dif_pos htop]
        simp only [hq1_e, hm_e, hc_e]
        rfl
      · rw [dif_neg (fun h ↦ htop h.1), dif_neg htop, Fin.addCases_left]
    have hphase_cs : CleanSim rFull rScr (bitPermUnitary (givensPhaseCatPerm (b + 1)))
        (.seq (andMaskCompute v q0 rAng rMask h0a h0m ham)
          (.seq (.circuit (cnotFanout q1 rMask h1m (2 ^ (b + 1) - 1)))
            (.seq (gidneyAddWithCarry v b q1 rMask rCatTop rAnc h1m h1c h1an hmc hman hcan)
              (.seq (.circuit (cnotFanout q1 rMask h1m (2 ^ (b + 1) - 1)))
                (andMaskUncompute v q0 rAng rMask h0a h0m ham))))) := by
      intro Θ hΘ
      have h := hmask_cs Θ hΘ
      refine le_trans ?_ h
      have hperm_eq : givensPhaseCatPerm (b + 1) =
          andMaskPerm iQ0 iAng πCore
            (by intro γ; dsimp only [πCore, Equiv.coe_fn_mk]
                rw [dif_neg (by simp [iQ0, Fin.val_castAdd])])
            (by intro γ i; dsimp only [πCore, Equiv.coe_fn_mk]
                rw [dif_neg (by simp [iAng, Fin.val_castAdd, Fin.val_natAdd]; omega)])
            (by intro γ i; dsimp only [πCore, Equiv.coe_fn_mk]
                rw [dif_neg (by simp [Fin.val_natAdd])]) :=
        Equiv.ext fun γ ↦ (hmask_eq γ).symm
      rw [hperm_eq]
    -- Wrap with Clifford `cPre` and `cPost`!
    let rQAng : QRegister (2 + (b + 1)) n := rTarget
    have hpre_cs : CleanSim (Var := Var) rFull rScr U_pre
        (.circuit (Circuit.CNOT q1 q0 hq01.symm ;;ᶜ Circuit.S q1 ;;ᶜ Circuit.H q1)) := by
      refine CleanSim.ofCircuit_eq (Var := Var) rFull rScr hdisj _ U_pre ?_
      have hr : regComp rFull (prefixRegK (2 + (b + 1)) (b + 1) (by omega)) = rTarget := by
        ext i; apply congrArg Fin.val
        have hi : (prefixRegK (2 + (b + 1)) (b + 1) (by omega) :
            QRegister (2 + (b + 1)) ((2 + (b + 1)) + (b + 1))) i = Fin.castAdd (b + 1) i :=
          Fin.ext (by change 0 + i.val = i.val; omega)
        change rFull.wires ((prefixRegK (2 + (b + 1)) (b + 1) (by omega)) i) = rTarget.wires i
        rw [hi, QRegister.concat_apply_left]
      have h0 : rTarget 0 = q0 := by
        change rTarget.wires (Fin.castAdd (b + 1) (Fin.castAdd 1 (0 : Fin 1))) = q0
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
      have h1 : rTarget 1 = q1 := by
        have h1eq : (1 : Fin (2 + (b + 1))) = Fin.castAdd (b + 1) (Fin.natAdd 1 (0 : Fin 1)) :=
          Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, Nat.mod_eq_of_lt (show 1 < 2 + (b + 1) by omega)])
        rw [h1eq, QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
      change _ = (rFull.embedUnitary ((prefixRegK (2 + (b + 1)) (b + 1) (by omega)).embedUnitary cPre.eval)).1
      rw [← embedUnitary_regComp, hr]
      have hU_mul_emb : ∀ {k m : ℕ} (r : QRegister k m) (A B : Unitary (2 ^ k)),
          (r.embedUnitary (A * B)).1 = (r.embedUnitary A).1 * (r.embedUnitary B).1 :=
        fun r A B ↦ QRegister.embedMatrix_mul r A.1 B.1
      simp only [cPre, Circuit.eval_seq, Submonoid.coe_mul, hU_mul_emb,
        embedUnitary_eval_CNOT, embedUnitary_eval_S, embedUnitary_eval_H, h0, h1]
    have hpost_cs : CleanSim (Var := Var) rFull rScr U_post
        (.circuit (Circuit.H q1 ;;ᶜ sDagCirc q1 ;;ᶜ Circuit.CNOT q1 q0 hq01.symm)) := by
      refine CleanSim.ofCircuit_eq (Var := Var) rFull rScr hdisj _ U_post ?_
      have hr : regComp rFull (prefixRegK (2 + (b + 1)) (b + 1) (by omega)) = rTarget := by
        ext i; apply congrArg Fin.val
        have hi : (prefixRegK (2 + (b + 1)) (b + 1) (by omega) :
            QRegister (2 + (b + 1)) ((2 + (b + 1)) + (b + 1))) i = Fin.castAdd (b + 1) i :=
          Fin.ext (by change 0 + i.val = i.val; omega)
        change rFull.wires ((prefixRegK (2 + (b + 1)) (b + 1) (by omega)) i) = rTarget.wires i
        rw [hi, QRegister.concat_apply_left]
      have h0 : rTarget 0 = q0 := by
        change rTarget.wires (Fin.castAdd (b + 1) (Fin.castAdd 1 (0 : Fin 1))) = q0
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
      have h1 : rTarget 1 = q1 := by
        have h1eq : (1 : Fin (2 + (b + 1))) = Fin.castAdd (b + 1) (Fin.natAdd 1 (0 : Fin 1)) :=
          Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, Nat.mod_eq_of_lt (show 1 < 2 + (b + 1) by omega)])
        rw [h1eq, QRegister.concat_apply_left, QRegister.concat_apply_right]; rfl
      change _ = (rFull.embedUnitary ((prefixRegK (2 + (b + 1)) (b + 1) (by omega)).embedUnitary cPost.eval)).1
      rw [← embedUnitary_regComp, hr]
      have hU_mul_emb : ∀ {k m : ℕ} (r : QRegister k m) (A B : Unitary (2 ^ k)),
          (r.embedUnitary (A * B)).1 = (r.embedUnitary A).1 * (r.embedUnitary B).1 :=
        fun r A B ↦ QRegister.embedMatrix_mul r A.1 B.1
      simp only [cPost, sDagCirc, Circuit.eval_seq, Submonoid.coe_mul, hU_mul_emb,
        embedUnitary_eval_CNOT, embedUnitary_eval_S, embedUnitary_eval_Z, embedUnitary_eval_H, h0, h1]
    exact CleanSim.seq hdisj hpre_cs (CleanSim.seq hdisj hphase_cs hpost_cs)

/-- Exact catalytic Givens gate realization (`RealizesCatalyticSubroutine`) using `8*w - 4` `T`
gates, `0` `TOFF` gates, and `0` approximation error! -/
theorem givensGateDyn_cat {Var : Type} [DecidableEq Var] {n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat)
    (q0 q1 : Wire n) (rAng rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAnc : QRegister (w - 1) n)
    (hq01 : q0 ≠ q1)
    (h0a : (QRegister.singleton q0).DisjointWires rAng)
    (h0m : (QRegister.singleton q0).DisjointWires rMask)
    (h0c : (QRegister.singleton q0).DisjointWires rCat)
    (h0an : (QRegister.singleton q0).DisjointWires rAnc)
    (h1a : (QRegister.singleton q1).DisjointWires rAng)
    (h1m : (QRegister.singleton q1).DisjointWires rMask)
    (h1c : (QRegister.singleton q1).DisjointWires rCat)
    (h1an : (QRegister.singleton q1).DisjointWires rAnc)
    (ham : rAng.DisjointWires rMask)
    (hac : rAng.DisjointWires rCat)
    (haan : rAng.DisjointWires rAnc)
    (hmc : rMask.DisjointWires rCat)
    (hman : rMask.DisjointWires rAnc)
    (hcan : rCat.DisjointWires rAnc) :
    let h01 : (QRegister.singleton q0).DisjointWires (QRegister.singleton q1) := by
      rw [QRegister.disjoint_iff]; intro i j; simpa using hq01
    let rQ := (QRegister.singleton q0).concat (QRegister.singleton q1) h01
    let hqa : rQ.DisjointWires rAng := disjoint_concat_left h01 h0a h1a
    let rTarget := rQ.concat rAng hqa
    let rCatTop : QRegister w n := regComp rCat (QRegister.block (bCat - w) w (by omega))
    let rScr := rMask.concat rAnc hman
    let hsc : rScr.DisjointWires rCat := disjoint_concat_left hman hmc hcan.symm
    let hdisj : rTarget.DisjointWires (rScr.concat rCat hsc) :=
      disjoint_concat_left hqa
        (disjoint_concat_left h01
          (disjoint_concat_right hsc (disjoint_concat_right hman h0m h0an) h0c)
          (disjoint_concat_right hsc (disjoint_concat_right hman h1m h1an) h1c))
        (disjoint_concat_right hsc (disjoint_concat_right hman ham haan) hac)
    RealizesCatalyticSubroutine rTarget rScr rCat hsc hdisj (givensCtrlUnitary w)
      (givensGateDyn (Var := Var) v w q0 q1 rAng rMask rCatTop rAnc
        hq01 h0a h0m
        (by rw [QRegister.disjoint_iff]; intro i j; exact h0c.ne i ⟨bCat - w + j.val, by omega⟩)
        h0an h1a h1m
        (by rw [QRegister.disjoint_iff]; intro i j; exact h1c.ne i ⟨bCat - w + j.val, by omega⟩)
        h1an ham
        (by rw [QRegister.disjoint_iff]; intro i j; exact hac.ne i ⟨bCat - w + j.val, by omega⟩)
        haan
        (by rw [QRegister.disjoint_iff]; intro i j; exact hmc.ne i ⟨bCat - w + j.val, by omega⟩)
        hman
        (by rw [QRegister.disjoint_iff]; intro i j; exact hcan.ne ⟨bCat - w + i.val, by omega⟩ j)).compile := by
  intro h01 rQ hqa rTarget rCatTop rScr hsc hdisj
  have h0ct : (QRegister.singleton q0).DisjointWires rCatTop := by
    rw [QRegister.disjoint_iff]; intro i j; exact h0c.ne i ⟨bCat - w + j.val, by omega⟩
  have h1ct : (QRegister.singleton q1).DisjointWires rCatTop := by
    rw [QRegister.disjoint_iff]; intro i j; exact h1c.ne i ⟨bCat - w + j.val, by omega⟩
  have hact : rAng.DisjointWires rCatTop := by
    rw [QRegister.disjoint_iff]; intro i j; exact hac.ne i ⟨bCat - w + j.val, by omega⟩
  have hmct : rMask.DisjointWires rCatTop := by
    rw [QRegister.disjoint_iff]; intro i j; exact hmc.ne i ⟨bCat - w + j.val, by omega⟩
  have hctan : rCatTop.DisjointWires rAnc := by
    rw [QRegister.disjoint_iff]; intro i j; exact hcan.ne ⟨bCat - w + i.val, by omega⟩ j
  have h_tc : rTarget.DisjointWires rCat :=
    disjoint_concat_left hqa (disjoint_concat_left h01 h0c h1c) hac
  have h_tct : rTarget.DisjointWires rCatTop :=
    disjoint_concat_left hqa (disjoint_concat_left h01 h0ct h1ct) hact
  have h_ts : rTarget.DisjointWires rScr :=
    disjoint_concat_left hqa
      (disjoint_concat_left h01 (disjoint_concat_right hman h0m h0an) (disjoint_concat_right hman h1m h1an))
      (disjoint_concat_right hman ham haan)
  have h_cts : rCatTop.DisjointWires rScr :=
    disjoint_concat_right hman hmct.symm hctan
  have hsim0 := givensGateDyn_cleanSim v w q0 q1 rAng rMask rCatTop rAnc
    hq01 h0a h0m h0ct h0an h1a h1m h1ct h1an ham hact haan hmct hman hctan
  let rEmb : QRegister ((2 + w) + w) ((2 + w) + bCat) :=
    { wires := ⟨fun idx ↦
        if h : idx.val < 2 + w then Fin.castAdd bCat ⟨idx.val, h⟩
        else Fin.natAdd (2 + w) ⟨bCat - w + (idx.val - (2 + w)), by have := idx.isLt; omega⟩,
        fun x y hxy ↦ by
          by_cases hx : x.val < 2 + w <;> by_cases hy : y.val < 2 + w
          · simp only [dif_pos hx, dif_pos hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext hv
          · simp only [dif_pos hx, dif_neg hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx, dif_pos hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx, dif_neg hy] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
  have hcomp : ∀ idx, (rTarget.concat rCatTop h_tct) idx = (rTarget.concat rCat h_tc) (rEmb idx) := fun idx ↦ by
    by_cases h : idx.val < 2 + w
    · have hi : idx = Fin.castAdd w ⟨idx.val, h⟩ := Fin.ext rfl
      rw [hi, QRegister.concat_apply_left]
      have hr : rEmb (Fin.castAdd w ⟨idx.val, h⟩) = Fin.castAdd bCat ⟨idx.val, h⟩ := by
        have hv : (Fin.castAdd w ⟨idx.val, h⟩).val < 2 + w := h
        exact dif_pos hv
      rw [hr, QRegister.concat_apply_left]
    · have hi : idx = Fin.natAdd (2 + w) ⟨idx.val - (2 + w), by have := idx.isLt; omega⟩ :=
        Fin.ext (by simp [Fin.val_natAdd]; omega)
      rw [hi, QRegister.concat_apply_right]
      have hr : rEmb (Fin.natAdd (2 + w) ⟨idx.val - (2 + w), by have := idx.isLt; omega⟩) =
          Fin.natAdd (2 + w) ⟨bCat - w + (idx.val - (2 + w)), by have := idx.isLt; omega⟩ := by
        change (if h' : (Fin.natAdd (2 + w) ⟨idx.val - (2 + w), by have := idx.isLt; omega⟩).val < 2 + w then _ else _) = _
        rw [dif_neg (by simp [Fin.val_natAdd])]
        exact congrArg (Fin.natAdd (2 + w)) (Fin.ext (by simp [Fin.val_natAdd]))
      rw [hr, QRegister.concat_apply_right]; rfl
  have h_alg : ∀ (V : Unitary (2 ^ bCat)), (∀ i, V.1 i 0 = phaseGradientState bCat i) →
      rCat.basisOutcomeProjector 0 *
        ((rCat.embedUnitary V⁻¹).1 *
          ((rTarget.concat rCat h_tc).embedUnitary
            (rEmb.embedUnitary (if w = 0 then 1 else
              (prefixRegK (2 + w) w (by omega) : QRegister (2 + w) ((2 + w) + w)).embedUnitary
                (Circuit.H (1 : Wire (2 + w)) ;;ᶜ sDagCirc 1 ;;ᶜ
                  Circuit.CNOT (1 : Wire (2 + w)) 0 (by
                    intro h; have hv := congrArg Fin.val h
                    have h1 : (1 : Fin (2 + w)).val = 1 :=
                      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w))
                    rw [h1] at hv; exact Nat.one_ne_zero hv)).eval *
              bitPermUnitary (givensPhaseCatPerm w) *
              (prefixRegK (2 + w) w (by omega) : QRegister (2 + w) ((2 + w) + w)).embedUnitary
                (Circuit.CNOT (1 : Wire (2 + w)) 0 (by
                    intro h; have hv := congrArg Fin.val h
                    have h1 : (1 : Fin (2 + w)).val = 1 :=
                      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w))
                    rw [h1] at hv; exact Nat.one_ne_zero hv) ;;ᶜ
                  Circuit.S 1 ;;ᶜ Circuit.H 1).eval))).1 *
          (rCat.embedUnitary V).1) =
        (rTarget.embedUnitary (givensCtrlUnitary w)).1 * rCat.basisOutcomeProjector 0 := by
    intro V hV
    apply matrix_ext_ket; intro β
    have hP0_mul := ket_basisOutcomeProjector_zero rCat β
    have h1_emb : ∀ {k m : ℕ} (r : QRegister k m), r.embedUnitary 1 = 1 := fun r ↦ by
      apply Subtype.ext; change r.embedMatrix 1 = 1; exact QRegister.embedMatrix_one r
    have hVV : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
      change rCat.embedMatrix (V.1ᴴ) * rCat.embedMatrix V.1 = 1
      rw [← QRegister.embedMatrix_mul,
        show V.1ᴴ * V.1 = 1 by simpa [Matrix.star_eq_conjTranspose] using V.2.1,
        QRegister.embedMatrix_one]
    by_cases hw0 : w = 0
    · subst hw0
      have h1_g : givensCtrlUnitary 0 = 1 := by
        apply Subtype.ext; ext i j
        change (if ∀ a : Fin 0, (basisBits 2 i) (Fin.natAdd 2 a) = (basisBits 2 j) (Fin.natAdd 2 a)
          then (givens2Unitary (2 * π * (bitsVal (fun a : Fin 0 ↦ (basisBits 2 j) (Fin.natAdd 2 a)) : ℝ) / 2 ^ 0)).1
            ((basisBits 2).symm (fun a : Fin 2 ↦ (basisBits 2 i) (Fin.castAdd 0 a)))
            ((basisBits 2).symm (fun a : Fin 2 ↦ (basisBits 2 j) (Fin.castAdd 0 a)))
          else 0) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
        have hb0 : bitsVal (fun a : Fin 0 ↦ (basisBits 2 j) (Fin.natAdd 2 a)) = 0 := by simp [bitsVal]
        simp only [IsEmpty.forall_iff, ↓reduceIte, hb0, Nat.cast_zero, mul_zero, zero_div]
        fin_cases i <;> fin_cases j <;> simp [givens2Unitary, basisBits_eq_div_mod, ZMod.val_zero, ZMod.val_one]
      rw [if_pos rfl]
      rw [h1_emb, h1_emb, h1_g, h1_emb, Submonoid.coe_one, Matrix.mul_one, Matrix.one_mul,
        hVV, Matrix.mul_one]
    · simp only [hw0, ↓reduceIte]
      let w' := w
      have h_tc_s : rTarget.DisjointWires rCat := h_tc
      let rExt := rTarget.concat rCat h_tc_s
      let rEmb_s := rEmb
      let rTarget_s := rTarget
      set cPre : Circuit (2 + w') := Circuit.CNOT (1 : Wire (2 + w')) 0 (by
          intro h; have hv := congrArg Fin.val h
          have h1 : (1 : Fin (2 + w')).val = 1 :=
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w'))
          rw [h1] at hv; exact Nat.one_ne_zero hv) ;;ᶜ
        Circuit.S 1 ;;ᶜ Circuit.H 1
      set cPost : Circuit (2 + w') := Circuit.H (1 : Wire (2 + w')) ;;ᶜ
        sDagCirc 1 ;;ᶜ Circuit.CNOT (1 : Wire (2 + w')) 0 (by
          intro h; have hv := congrArg Fin.val h
          have h1 : (1 : Fin (2 + w')).val = 1 :=
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w'))
          rw [h1] at hv; exact Nat.one_ne_zero hv)
      set cPre2 : Circuit 2 := Circuit.CNOT (1 : Wire 2) 0 (by decide) ;;ᶜ
        Circuit.S 1 ;;ᶜ Circuit.H 1
      set cPost2 : Circuit 2 := Circuit.H (1 : Wire 2) ;;ᶜ
        sDagCirc 1 ;;ᶜ Circuit.CNOT (1 : Wire 2) 0 (by decide)
      set U_pre : Unitary (2 ^ ((2 + w') + w')) :=
        (prefixRegK (2 + w') w' (by omega) : QRegister (2 + w') ((2 + w') + w')).embedUnitary cPre.eval
      set U_post : Unitary (2 ^ ((2 + w') + w')) :=
        (prefixRegK (2 + w') w' (by omega) : QRegister (2 + w') ((2 + w') + w')).embedUnitary cPost.eval
      set U_preT : Unitary (2 ^ (2 + w')) :=
        (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')).embedUnitary cPre2.eval
      set U_postT : Unitary (2 ^ (2 + w')) :=
        (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')).embedUnitary cPost2.eval
      have hU_mul_emb : ∀ {k m : ℕ} (r : QRegister k m) (A B : Unitary (2 ^ k)),
          (r.embedUnitary (A * B)).1 = (r.embedUnitary A).1 * (r.embedUnitary B).1 :=
        fun r A B ↦ QRegister.embedMatrix_mul r A.1 B.1
      have hpre_emb : rExt.embedUnitary (rEmb_s.embedUnitary U_pre) = rTarget_s.embedUnitary U_preT := by
        have hcpre : cPre.eval = U_preT := by
          apply Subtype.ext
          dsimp only [cPre, cPre2, U_preT]
          simp only [Circuit.eval_seq, Submonoid.coe_mul, hU_mul_emb,
            embedUnitary_eval_CNOT, embedUnitary_eval_S, embedUnitary_eval_H]
          have h0 : (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) 0 = 0 :=
            Fin.ext (by change 0 + (0 : Fin 2).val = (0 : Fin (2 + w')).val; simp)
          have h1 : (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) 1 = 1 :=
            Fin.ext (by
              change 0 + (1 : Fin 2).val = (1 : Fin (2 + w')).val
              rw [show (1 : Fin (2 + w')).val = 1 from Nat.mod_eq_of_lt
                (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w'))]; simp)
          simp only [h0, h1]
        have hreg : regComp (regComp rExt rEmb_s) (prefixRegK (2 + w') w' (by omega)) = rTarget_s := by
          ext i
          apply congrArg Fin.val
          dsimp only [regComp, prefixRegK, QRegister.block, rExt, rEmb_s, rTarget_s]
          simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.castLEEmb_apply]
          have hr : rEmb.wires (Fin.castLE (by omega) (Fin.natAdd 0 i)) = Fin.castAdd bCat i := by
            change (if h : (Fin.castLE (by omega) (Fin.natAdd 0 i)).val < 2 + w then _ else _) = _
            rw [dif_pos (by simp [Fin.val_natAdd]; omega)]
            exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
          rw [hr, QRegister.concat_apply_left]
        rw [← embedUnitary_regComp rExt rEmb_s U_pre, ← embedUnitary_regComp (regComp rExt rEmb_s) (prefixRegK (2 + w') w' (by omega)) cPre.eval,
          hcpre, hreg]
      have hpost_emb : rExt.embedUnitary (rEmb_s.embedUnitary U_post) = rTarget_s.embedUnitary U_postT := by
        have hcpost : cPost.eval = U_postT := by
          apply Subtype.ext
          dsimp only [cPost, cPost2, U_postT]
          simp only [sDagCirc, Circuit.eval_seq, Submonoid.coe_mul, hU_mul_emb,
            embedUnitary_eval_CNOT, embedUnitary_eval_S, embedUnitary_eval_Z, embedUnitary_eval_H]
          have h0 : (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) 0 = 0 :=
            Fin.ext (by change 0 + (0 : Fin 2).val = (0 : Fin (2 + w')).val; simp)
          have h1 : (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) 1 = 1 :=
            Fin.ext (by
              change 0 + (1 : Fin 2).val = (1 : Fin (2 + w')).val
              rw [show (1 : Fin (2 + w')).val = 1 from Nat.mod_eq_of_lt
                (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w'))]; simp)
          simp only [h0, h1]
        have hreg : regComp (regComp rExt rEmb_s) (prefixRegK (2 + w') w' (by omega)) = rTarget_s := by
          ext i
          apply congrArg Fin.val
          dsimp only [regComp, prefixRegK, QRegister.block, rExt, rEmb_s, rTarget_s]
          simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.castLEEmb_apply]
          have hr : rEmb.wires (Fin.castLE (by omega) (Fin.natAdd 0 i)) = Fin.castAdd bCat i := by
            change (if h : (Fin.castLE (by omega) (Fin.natAdd 0 i)).val < 2 + w then _ else _) = _
            rw [dif_pos (by simp [Fin.val_natAdd]; omega)]
            exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
          rw [hr, QRegister.concat_apply_left]
        rw [← embedUnitary_regComp rExt rEmb_s U_post, ← embedUnitary_regComp (regComp rExt rEmb_s) (prefixRegK (2 + w') w' (by omega)) cPost.eval,
          hcpost, hreg]
      -- Helper: `givensCtrlUnitary w' = U_postT * D * U_preT`
      let D : Unitary (2 ^ (2 + w')) :=
        ⟨Matrix.diagonal fun x ↦
            let γ := basisBits (2 + w') x
            let k := bitsVal (fun a : Fin w' ↦ γ (Fin.natAdd 2 a))
            let α := 2 * π * (k : ℝ) / (2 ^ w' : ℝ)
            if γ 0 = 0 then 1
            else if γ 1 = 0 then Complex.exp (Complex.I * α)
            else Complex.exp (-(Complex.I * α)),
          by
            have hu : ∀ ψ : ℝ, star (Complex.exp (Complex.I * ψ)) * Complex.exp (Complex.I * ψ) = 1 :=
              fun ψ ↦ by
                rw [show star (Complex.exp (Complex.I * ψ)) = Complex.exp (-(Complex.I * ψ)) by
                  simp [Complex.star_def, ← Complex.exp_conj], ← Complex.exp_add]; simp
            have hu_neg : ∀ ψ : ℝ, star (Complex.exp (-(Complex.I * ψ))) * Complex.exp (-(Complex.I * ψ)) = 1 :=
              fun ψ ↦ by
                rw [show -(Complex.I * (ψ : ℂ)) = Complex.I * ((-ψ : ℝ) : ℂ) by push_cast; ring]
                exact hu (-ψ)
            constructor <;> (
              rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
                Matrix.diagonal_mul_diagonal]
              ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
              split_ifs <;> try rfl
              all_goals (first | exact hu _ | exact hu_neg _ | (rw [mul_comm]; exact hu _) | (rw [mul_comm]; exact hu_neg _) | simp))⟩
      have hD_decomp : givensCtrlUnitary w' = U_postT * D * U_preT := by
        have hpre_ket : ∀ (γ : BitAssignment (2 + w')) (U2 : Unitary (2 ^ 2)),
            ((prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')).embedUnitary U2).1 *ᵥ ket γ =
              ∑ q2 : Fin (2 ^ 2),
                U2.1 q2 ((basisBits 2).symm (fun a : Fin 2 ↦ γ (Fin.castAdd w' a))) •
                  ket (Fin.addCases (basisBits 2 q2) (fun a : Fin w' ↦ γ (Fin.natAdd 2 a))) := by
          intro γ U2
          rw [embedUnitary_mulVec_ket]
          refine Finset.sum_congr rfl fun q2 _ ↦ ?_
          have hloc : localIdx (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) γ =
              (basisBits 2).symm (fun a : Fin 2 ↦ γ (Fin.castAdd w' a)) := by
            apply (basisBits 2).injective; funext a
            rw [Equiv.apply_symm_apply]; simp only [localIdx, Equiv.apply_symm_apply]
            exact congrArg γ (Fin.ext (by change 0 + a.val = a.val; omega))
          have hwr : writeReg γ (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) (basisBits 2 q2) =
              Fin.addCases (basisBits 2 q2) (fun a : Fin w' ↦ γ (Fin.natAdd 2 a)) := by
            funext idx; refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) idx
            · rw [Fin.addCases_left]
              have : (Fin.castAdd w' a : Fin (2 + w')) = (prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')) a :=
                Fin.ext (by change a.val = 0 + a.val; omega)
              rw [this, writeReg_apply_reg]
            · rw [Fin.addCases_right]
              exact writeReg_apply_of_not_mem _ _ _ _ (by
                rintro ⟨i, hi⟩; have := congrArg Fin.val hi
                simp [prefixRegK, Fin.val_natAdd] at this; omega)
          rw [hloc, hwr]
        have hD_ket : ∀ (γ : BitAssignment (2 + w')),
            D.1 *ᵥ ket γ =
              ((prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')).embedUnitary
                (givensDiagUnitary (2 * π * (bitsVal (fun a : Fin w' ↦ γ (Fin.natAdd 2 a)) : ℝ) / (2 ^ w' : ℝ)))).1 *ᵥ
                ket γ := by
          intro γ
          set α := 2 * π * (bitsVal (fun a : Fin w' ↦ γ (Fin.natAdd 2 a)) : ℝ) / (2 ^ w' : ℝ)
          have hdiag_lhs : D.1 *ᵥ ket γ =
              (if γ 0 = 0 then (1 : ℂ)
               else if γ 1 = 0 then Complex.exp (Complex.I * α)
               else Complex.exp (-(Complex.I * α))) • ket γ := by
            funext i; rw [show D.1 = Matrix.diagonal _ from rfl, Matrix.mulVec_diagonal]
            by_cases hi : i = (basisBits (2 + w')).symm γ
            · subst hi; simp [ket, basisState, Equiv.apply_symm_apply, α]
            · simp [ket, basisState, Pi.single_eq_of_ne hi]
          rw [hdiag_lhs, hpre_ket γ (givensDiagUnitary α)]
          rw [Finset.sum_eq_single ((basisBits 2).symm (fun a : Fin 2 ↦ γ (Fin.castAdd w' a)))]
          · have hsp : Fin.addCases (basisBits 2 ((basisBits 2).symm (fun a : Fin 2 ↦ γ (Fin.castAdd w' a))))
                (fun a : Fin w' ↦ γ (Fin.natAdd 2 a)) = γ := by
              funext idx; rw [Equiv.apply_symm_apply]
              exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) idx
            rw [hsp]; congr 1
            have hj2 : ∀ k2 : Fin 4,
                (basisBits 2).symm (fun a : Fin 2 ↦ γ (Fin.castAdd w' a)) = k2 →
                (givensDiagUnitary α).1 k2 k2 =
                  (if γ 0 = 0 then (1 : ℂ) else if γ 1 = 0 then Complex.exp (Complex.I * α)
                   else Complex.exp (-(Complex.I * α))) := fun k2 hk2 ↦ by
              have h0 : γ 0 = basisBits 2 k2 0 := by
                rw [← hk2, Equiv.apply_symm_apply]; exact congrArg γ (Fin.ext rfl)
              have h1 : γ 1 = basisBits 2 k2 1 := by
                rw [← hk2, Equiv.apply_symm_apply]
                exact congrArg γ (Fin.ext (by
                  have hlt : 1 < 2 + w' := Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 w')
                  simp [Fin.val_castAdd, Nat.mod_eq_of_lt hlt]))
              fin_cases k2 <;> simp only [givensDiagUnitary, Matrix.diagonal_apply_eq, h0, h1, basisBits_eq_div_mod] <;> norm_num
            exact (hj2 _ rfl).symm
          · intro q2 _ hne; simp [givensDiagUnitary, Matrix.diagonal_apply_ne _ hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        apply Subtype.ext; apply matrix_ext_ket; intro γ
        set ang : BitAssignment w' := fun a ↦ γ (Fin.natAdd 2 a)
        set α := 2 * π * (bitsVal ang : ℝ) / (2 ^ w' : ℝ)
        have hLHS : (givensCtrlUnitary w').1 *ᵥ ket γ =
            ((prefixRegK 2 w' (by omega) : QRegister 2 (2 + w')).embedUnitary
              (givens2Unitary α)).1 *ᵥ ket γ := by
          rw [hpre_ket γ (givens2Unitary α)]
          funext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket, basisState]
          rw [Finset.sum_eq_single ((basisBits (2 + w')).symm γ)]
          · simp only [Pi.single_eq_same, mul_one, givensCtrlUnitary]
            have hgi : (fun a : Fin w' ↦ basisBits (2 + w') ((basisBits (2 + w')).symm γ) (Fin.natAdd 2 a)) = ang :=
              funext fun a ↦ by simp only [Equiv.apply_symm_apply, ang]
            by_cases ha : (fun a : Fin w' ↦ basisBits (2 + w') i (Fin.natAdd 2 a)) = ang
            · have hfa : ∀ a : Fin w', basisBits (2 + w') i (Fin.natAdd 2 a) =
                  basisBits (2 + w') ((basisBits (2 + w')).symm γ) (Fin.natAdd 2 a) := fun a ↦ by
                rw [congrFun hgi a]; exact congrFun ha a
              rw [if_pos hfa]
              rw [Finset.sum_eq_single ((basisBits 2).symm (fun a : Fin 2 ↦ basisBits (2 + w') i (Fin.castAdd w' a)))]
              · have hi_eq : i = (basisBits (2 + w')).symm
                    (Fin.addCases (basisBits 2 ((basisBits 2).symm (fun a : Fin 2 ↦ basisBits (2 + w') i (Fin.castAdd w' a)))) ang) := by
                  apply (basisBits (2 + w')).injective; rw [Equiv.apply_symm_apply]
                  funext idx; refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) idx
                  · rw [Fin.addCases_left, Equiv.apply_symm_apply]
                  · rw [Fin.addCases_right]; exact congrFun ha a
                have hpi : Pi.single (M := fun _ : Fin (2 ^ (2 + w')) ↦ ℂ)
                    ((basisBits (2 + w')).symm (Fin.addCases (basisBits 2 ((basisBits 2).symm
                      (fun a : Fin 2 ↦ basisBits (2 + w') i (Fin.castAdd w' a)))) ang)) 1 i = 1 := by
                  have := Pi.single_eq_same (M := fun _ : Fin (2 ^ (2 + w')) ↦ ℂ) i (1 : ℂ)
                  rwa [← hi_eq]
                rw [hpi, mul_one]
                simp only [Equiv.apply_symm_apply, hgi, ang, α]
              · intro q2 _ hq2
                have hne : i ≠ (basisBits (2 + w')).symm (Fin.addCases (basisBits 2 q2) ang) := by
                  intro heq; apply hq2; apply (basisBits 2).injective
                  funext a; have := congrFun (congrArg (basisBits (2 + w')) heq) (Fin.castAdd w' a)
                  rw [Equiv.apply_symm_apply, Fin.addCases_left] at this
                  rw [Equiv.apply_symm_apply]; exact this.symm
                rw [Pi.single_eq_of_ne hne, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hfa : ¬∀ a : Fin w', basisBits (2 + w') i (Fin.natAdd 2 a) =
                  basisBits (2 + w') ((basisBits (2 + w')).symm γ) (Fin.natAdd 2 a) :=
                fun hf ↦ ha (funext fun a ↦ by have := hf a; rwa [Equiv.apply_symm_apply] at this)
              rw [if_neg hfa]; symm; apply Finset.sum_eq_zero; intro q2 _
              have hne : i ≠ (basisBits (2 + w')).symm (Fin.addCases (basisBits 2 q2) ang) := by
                intro heq; apply ha; funext a
                have := congrFun (congrArg (basisBits (2 + w')) heq) (Fin.natAdd 2 a)
                rw [Equiv.apply_symm_apply, Fin.addCases_right] at this; exact this
              rw [Pi.single_eq_of_ne hne, mul_zero]
          · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, ← givens2_decomp α]
        have hpre_eq : (Circuit.CNOT (1 : Wire 2) 0 (by decide) ;;ᶜ Circuit.S 1 ;;ᶜ Circuit.H 1).eval = cPre2.eval := rfl
        have hpost_eq : (Circuit.H (1 : Wire 2) ;;ᶜ sDagCirc 1 ;;ᶜ Circuit.CNOT (1 : Wire 2) 0 (by decide)).eval = cPost2.eval := rfl
        dsimp only [U_preT, U_postT]
        have hemul : ∀ (r : QRegister 2 (2 + w')) (A B : Unitary (2 ^ 2)),
            (r.embedUnitary (A * B)).1 = (r.embedUnitary A).1 * (r.embedUnitary B).1 :=
          fun r A B ↦ QRegister.embedMatrix_mul r A.1 B.1
        rw [hpre_eq, hpost_eq, hemul, hemul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        rw [hpre_ket γ cPre2.eval, Matrix.mulVec_sum, Matrix.mulVec_sum,
          Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun q2 _ ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hD_ket]
        congr 2; simp [ang, α]
      -- Show `V⁻¹ * P_ph * V` acts as `D` (and `V⁻¹ * P_phᴴ * V` as `Dᴴ`) on `|γ⟩ ⊗ |0⟩_cat`!
      set P_ph := rExt.embedUnitary (rEmb.embedUnitary (bitPermUnitary (givensPhaseCatPerm w')))
      have hV_ph_P0 : ∀ s : Bool,
          ((rCat.embedUnitary V⁻¹).1 * (if s then P_ph.1 else P_ph.1ᴴ) * (rCat.embedUnitary V).1) *
            rCat.basisOutcomeProjector 0 =
          (if s then (rTarget.embedUnitary D).1 else (rTarget.embedUnitary D).1ᴴ) *
            rCat.basisOutcomeProjector 0 := by
        intro s; apply matrix_ext_ket; intro β
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ket_basisOutcomeProjector_zero]
        by_cases hcat0 : ∀ i : Fin bCat, β (rCat i) = 0
        · rw [if_pos hcat0]
          set γ : BitAssignment (2 + w') := fun a ↦ β (rTarget a)
          set q0 := γ 0
          set q1 := γ 1
          set k := bitsVal (fun a : Fin w' ↦ γ (Fin.natAdd 2 a))
          set m := if q0 = 1 then k else 0
          set j := (if q1 = 1 then (2 ^ w' - 1) - m else m) + q1.val
          set α := 2 * π * (k : ℝ) / (2 ^ w' : ℝ)
          set lam : ℂ := if q0 = 0 then 1
            else if q1 = 0 then Complex.exp (Complex.I * α)
            else Complex.exp (-(Complex.I * α))
          have hV_ket : (rCat.embedUnitary V).1 *ᵥ ket β =
              ∑ l : Fin (2 ^ bCat), phaseGradientState bCat l • ket (writeReg β rCat (basisBits bCat l)) := by
            have hloc0 : localIdx rCat β = 0 := by
              apply (basisBits bCat).injective; funext i
              simp only [localIdx, Equiv.apply_symm_apply, hcat0 i]
              apply ZMod.val_injective 2
              rw [basisBits_eq_div_mod, ZMod.val_zero]; simp
            rw [embedUnitary_mulVec_ket]
            refine Finset.sum_congr rfl fun l _ ↦ by rw [hloc0, hV l]
          have hVinv_smul : ∀ (c : ℂ),
              (rCat.embedUnitary V⁻¹).1 *ᵥ (c • ((rCat.embedUnitary V).1 *ᵥ ket β)) = c • ket β := fun c ↦ by
            have hVV' : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
              change rCat.embedMatrix (V.1ᴴ) * rCat.embedMatrix V.1 = 1
              rw [← QRegister.embedMatrix_mul,
                show V.1ᴴ * V.1 = 1 by simpa [Matrix.star_eq_conjTranspose] using V.2.1,
                QRegister.embedMatrix_one]
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVV', Matrix.one_mulVec]
          let P_top := (QRegister.block (bCat - w') w' (by omega) : QRegister w' bCat).embedUnitary
            (bitPermUnitary (Equiv.ofBijective
              (fun δ ↦ basisBits w' (modAddPerm w' (if s then j else 2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
              (by
                have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                    basisBits w' (modAddPerm w' (if s then j else 2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                  intro a b h
                  have hv : bitsVal a = bitsVal b :=
                    congrArg Fin.val ((modAddPerm w' _).injective ((basisBits w').injective h))
                  funext i; apply ZMod.val_injective 2
                  rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                exact ⟨hinj, Finite.surjective_of_injective hinj⟩)))
          have hPph_eq : (if s then P_ph.1 else P_ph.1ᴴ) *ᵥ ((rCat.embedUnitary V).1 *ᵥ ket β) =
              (rCat.embedUnitary (if s then
                  (QRegister.block (bCat - w') w' (by omega) : QRegister w' bCat).embedUnitary
                    (bitPermUnitary (Equiv.ofBijective
                      (fun δ ↦ basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩))
                      (by
                        have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                            basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                          intro a b h
                          have hv : bitsVal a = bitsVal b :=
                            congrArg Fin.val ((modAddPerm w' j).injective ((basisBits w').injective h))
                          funext i; apply ZMod.val_injective 2
                          rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                        exact ⟨hinj, Finite.surjective_of_injective hinj⟩)))
                else
                  ((QRegister.block (bCat - w') w' (by omega) : QRegister w' bCat).embedUnitary
                    (bitPermUnitary (Equiv.ofBijective
                      (fun δ ↦ basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩))
                      (by
                        have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                            basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                          intro a b h
                          have hv : bitsVal a = bitsVal b :=
                            congrArg Fin.val ((modAddPerm w' j).injective ((basisBits w').injective h))
                          funext i; apply ZMod.val_injective 2
                          rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                        exact ⟨hinj, Finite.surjective_of_injective hinj⟩))))⁻¹)).1 *ᵥ
                ((rCat.embedUnitary V).1 *ᵥ ket β) := by
            rw [hV_ket, Matrix.mulVec_sum, Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul]; congr 1
            set βl := writeReg β rCat (basisBits bCat l)
            have hP_inv : P_ph.1ᴴ = (rExt.embedUnitary (rEmb.embedUnitary (bitPermUnitary (givensPhaseCatPerm w').symm))).1 := by
              have hinv_e : ∀ {k m : ℕ} (r : QRegister k m) (U : Unitary (2 ^ k)),
                  (r.embedUnitary U)⁻¹ = r.embedUnitary U⁻¹ := fun r U ↦ by
                refine inv_eq_of_mul_eq_one_right ?_; apply Subtype.ext
                change r.embedMatrix U.1 * r.embedMatrix U.1ᴴ = 1
                rw [← QRegister.embedMatrix_mul,
                  show U.1 * U.1ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using U.2.2,
                  QRegister.embedMatrix_one]
              dsimp only [P_ph]
              rw [embedUnitary_conjTranspose, hinv_e, bitPermUnitary_inv]
            let rCatTop' : QRegister w' n :=
              regComp rCat (QRegister.block (bCat - w') w' (by omega))
            have htop_eq : ∀ i : Fin w', (regComp rExt rEmb) (Fin.natAdd (2 + w') i) = rCatTop' i := fun i ↦ by
              change rExt.wires (if h : (Fin.natAdd (2 + w') i).val < 2 + w then _ else _) =
                rCat.wires (QRegister.block (bCat - w') w' (by omega) i)
              rw [dif_neg (by simp [Fin.val_natAdd]; dsimp only [w']; omega),
                QRegister.concat_apply_right]
              exact congrArg rCat.wires (Fin.ext (by
                change (bCat - w) + ((2 + w') + i.val - (2 + w)) = (bCat - w') + i.val
                dsimp only [w']; omega))
            have hlow_eq : ∀ i : Fin (2 + w'), (regComp rExt rEmb) (Fin.castAdd w' i) = rTarget i := fun i ↦ by
              change rExt.wires (if h : (Fin.castAdd w' i).val < 2 + w then _ else _) = rTarget.wires i
              rw [dif_pos (by simp [Fin.val_castAdd]; exact i.isLt), QRegister.concat_apply_left]; rfl
            have hperm_act : ∀ (dir : Bool),
                let perm := if dir then givensPhaseCatPerm w' else (givensPhaseCatPerm w').symm
                let permTop := Equiv.ofBijective
                  (fun δ ↦ basisBits w' (modAddPerm w' (if dir then j else 2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                  (by
                    have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                        basisBits w' (modAddPerm w' (if dir then j else 2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                      intro a b h
                      have hv : bitsVal a = bitsVal b :=
                        congrArg Fin.val ((modAddPerm w' _).injective ((basisBits w').injective h))
                      funext i; apply ZMod.val_injective 2
                      rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                    exact ⟨hinj, Finite.surjective_of_injective hinj⟩)
                ((regComp rExt rEmb).embedUnitary (bitPermUnitary perm)).1 *ᵥ ket βl =
                (rCatTop'.embedUnitary (bitPermUnitary permTop)).1 *ᵥ ket βl := fun dir ↦ by
              intro perm permTop
              rw [embedUnitary_bitPermUnitary_mulVec_ket, embedUnitary_bitPermUnitary_mulVec_ket]
              congr 1; funext q
              have hq0_l : βl ((regComp rExt rEmb) (Fin.castAdd w' (Fin.castAdd w' 0))) = q0 := by
                rw [hlow_eq]
                exact writeReg_apply_of_not_mem β rCat _ (rTarget.wires (Fin.castAdd w' 0))
                  (by rintro ⟨i, hi⟩; exact h_tc.ne _ i hi.symm)
              have hq1_l : βl ((regComp rExt rEmb) (Fin.castAdd w' (Fin.castAdd w' 1))) = q1 := by
                rw [hlow_eq]
                exact (writeReg_apply_of_not_mem β rCat _ (rTarget.wires (Fin.castAdd w' 1))
                  (by rintro ⟨i, hi⟩; exact h_tc.ne _ i hi.symm)).trans
                  (congrArg (fun x ↦ β (rTarget.wires x))
                    (Fin.ext (by change (Fin.castAdd w' (1 : Fin 2)).val = (1 : Fin (2 + w')).val
                                 simp [Fin.val_castAdd, Nat.mod_eq_of_lt (show 1 < 2 + w' by dsimp only [w']; omega)])))
              have hk_l : bitsVal (fun a : Fin w' ↦ βl ((regComp rExt rEmb) (Fin.castAdd w' (Fin.natAdd 2 a)))) = k := by
                congr 1; funext a; rw [hlow_eq]
                exact writeReg_apply_of_not_mem β rCat _ (rTarget.wires (Fin.natAdd 2 a))
                  (by rintro ⟨i, hi⟩; exact h_tc.ne _ i hi.symm)
              by_cases hqt : q ∈ Set.range rCatTop'.wires
              · rcases hqt with ⟨i, rfl⟩
                rw [writeReg_apply_reg, ← htop_eq i, writeReg_apply_reg]
                have hc_val : bitsVal (fun a : Fin w' ↦ βl ((regComp rExt rEmb) (Fin.natAdd (2 + w') a))) =
                    bitsVal (fun a : Fin w' ↦ βl (rCatTop' a)) := by
                  congr 1; funext a; rw [htop_eq]
                have hval_i : perm (fun x ↦ βl ((regComp rExt rEmb) x)) (Fin.natAdd (2 + w') i) =
                    basisBits w' ⟨(bitsVal (fun a : Fin w' ↦ βl (rCatTop' a)) +
                      (if dir then j else 2 ^ w' - j % 2 ^ w')) % 2 ^ w', Nat.mod_lt _ (Nat.two_pow_pos w')⟩ i := by
                  cases dir <;> (
                    dsimp only [perm]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    dsimp only [givensPhaseCatPerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
                    rw [dif_pos (by simp [Fin.val_natAdd])]
                    simp only [hq0_l, hq1_l, hk_l, hc_val, Bool.false_eq_true, ↓reduceIte,
                      show (Fin.natAdd (2 + w') i).val - (2 + w') = i.val from by simp [Fin.val_natAdd]]
                    exact congrArg (fun x : Fin (2 ^ w') ↦ basisBits w' x i)
                      (Fin.ext (by dsimp only [j, m])))
                rw [hval_i]; rfl
              · rw [writeReg_apply_of_not_mem _ _ _ _ hqt]
                by_cases hql : q ∈ Set.range (regComp rExt rEmb).wires
                · rcases hql with ⟨x, rfl⟩
                  rw [writeReg_apply_reg]
                  have hx_lt : x.val < 2 + w' := by
                    by_contra hge; apply hqt
                    refine ⟨⟨x.val - (2 + w'), by have := x.isLt; omega⟩, ?_⟩
                    rw [← htop_eq]; exact congrArg (regComp rExt rEmb).wires (Fin.ext (by simp [Fin.val_natAdd]; omega))
                  cases dir <;> (
                    dsimp only [perm]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    dsimp only [givensPhaseCatPerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
                    rw [dif_neg (by omega)])
                · exact writeReg_apply_of_not_mem _ _ _ _ hql
            cases s
            · simp only [Bool.false_eq_true, ↓reduceIte, hP_inv, ← embedUnitary_regComp]
              have hpa := hperm_act false
              simp only [Bool.false_eq_true, ↓reduceIte] at hpa
              rw [hpa]
              have hinv_top : (rCat.embedUnitary (((QRegister.block (bCat - w') w' (by omega) : QRegister w' bCat).embedUnitary
                  (bitPermUnitary (Equiv.ofBijective
                    (fun δ ↦ basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩))
                    (by
                      have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                          basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                        intro a b h
                        have hv : bitsVal a = bitsVal b :=
                          congrArg Fin.val ((modAddPerm w' j).injective ((basisBits w').injective h))
                        funext i; apply ZMod.val_injective 2
                        rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                      exact ⟨hinj, Finite.surjective_of_injective hinj⟩))))⁻¹)).1 =
                  (rCatTop'.embedUnitary (bitPermUnitary (Equiv.ofBijective
                    (fun δ ↦ basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                    (by
                      have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                          basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                        intro a b h
                        have hv : bitsVal a = bitsVal b :=
                          congrArg Fin.val ((modAddPerm w' _).injective ((basisBits w').injective h))
                        funext i; apply ZMod.val_injective 2
                        rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                      exact ⟨hinj, Finite.surjective_of_injective hinj⟩)))).1 := by
                have hinv_e : ∀ {k m : ℕ} (r : QRegister k m) (U : Unitary (2 ^ k)),
                    (r.embedUnitary U)⁻¹ = r.embedUnitary U⁻¹ := fun r U ↦ by
                  refine inv_eq_of_mul_eq_one_right ?_; apply Subtype.ext
                  change r.embedMatrix U.1 * r.embedMatrix U.1ᴴ = 1
                  rw [← QRegister.embedMatrix_mul,
                    show U.1 * U.1ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using U.2.2,
                    QRegister.embedMatrix_one]
                rw [hinv_e, ← embedUnitary_regComp]
                have hinj_j : Function.Injective (fun δ : BitAssignment w' ↦
                    basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                  intro a b h
                  have hv : bitsVal a = bitsVal b :=
                    congrArg Fin.val ((modAddPerm w' j).injective ((basisBits w').injective h))
                  funext i; apply ZMod.val_injective 2
                  rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                have hinj_nj : Function.Injective (fun δ : BitAssignment w' ↦
                    basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                  intro a b h
                  have hv : bitsVal a = bitsVal b :=
                    congrArg Fin.val ((modAddPerm w' _).injective ((basisBits w').injective h))
                  funext i; apply ZMod.val_injective 2
                  rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                have hinv_p : (bitPermUnitary (Equiv.ofBijective
                    (fun δ ↦ basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩))
                    ⟨hinj_j, Finite.surjective_of_injective hinj_j⟩) : Unitary (2 ^ w'))⁻¹ =
                    bitPermUnitary (Equiv.ofBijective
                    (fun δ ↦ basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                    ⟨hinj_nj, Finite.surjective_of_injective hinj_nj⟩) := by
                  refine inv_eq_of_mul_eq_one_right ?_
                  apply Subtype.ext; apply matrix_ext_ket; intro δ
                  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, Submonoid.coe_one, Matrix.one_mulVec]
                  have hm1 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole w')
                    (Equiv.ofBijective (fun δ ↦ basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                      ⟨hinj_nj, Finite.surjective_of_injective hinj_nj⟩) δ
                  have hm2 := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole w')
                    (Equiv.ofBijective (fun δ ↦ basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩))
                      ⟨hinj_j, Finite.surjective_of_injective hinj_j⟩)
                    (basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                  rw [QRegister.whole_embedUnitary] at hm1 hm2
                  rw [hm1, show writeReg δ (QRegister.whole w')
                        ((Equiv.ofBijective (fun δ ↦ basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                          ⟨hinj_nj, Finite.surjective_of_injective hinj_nj⟩)
                          fun i ↦ δ ((QRegister.whole w').wires i)) =
                        basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩) from
                      funext fun i ↦ writeReg_apply_reg δ _ _ i,
                    hm2, show writeReg (basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, bitsVal_lt δ⟩))
                        (QRegister.whole w') _ = _ from funext fun i ↦ writeReg_apply_reg _ _ _ i]
                  congr 1
                  have hv_lt : bitsVal δ < 2 ^ w' := bitsVal_lt δ
                  have hjm_lt : j % 2 ^ w' < 2 ^ w' := Nat.mod_lt _ (Nat.two_pow_pos w')
                  have hsum : ((bitsVal δ + (2 ^ w' - j % 2 ^ w')) % 2 ^ w' + j) % 2 ^ w' = bitsVal δ := by
                    have hdm := Nat.div_add_mod j (2 ^ w')
                    rw [Nat.mod_add_mod,
                      show bitsVal δ + (2 ^ w' - j % 2 ^ w') + j =
                        (bitsVal δ + 2 ^ w') + 2 ^ w' * (j / 2 ^ w') by omega,
                      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
                  have hbits_eq : basisBits w' (modAddPerm w' j ⟨bitsVal (basisBits w' (modAddPerm w' (2 ^ w' - j % 2 ^ w') ⟨bitsVal δ, hv_lt⟩)), bitsVal_lt _⟩) =
                      basisBits w' ⟨bitsVal δ, hv_lt⟩ := by
                    congr 1; apply Fin.ext; dsimp only [modAddPerm, Equiv.coe_fn_mk]
                    rw [bitsVal_basisBits]; exact hsum
                  exact hbits_eq.trans (funext fun i ↦ by
                    apply ZMod.val_injective 2
                    rw [basisBits_eq_div_mod, basisBits_val_eq_div_mod δ i]; simp [ZMod.val_natCast])
                exact congrArg (fun u ↦ (rCatTop'.embedUnitary u).1) hinv_p
              rw [hinv_top]
            · simp only [↓reduceIte]
              dsimp only [P_ph]
              rw [← embedUnitary_regComp]
              have hpa := hperm_act true
              simp only [↓reduceIte] at hpa
              rw [hpa, ← embedUnitary_regComp]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPph_eq]
          have hgrad := givensPhaseCat_apply_phaseGradient bCat w' hw V hV q0 q1 k (bitsVal_lt _)
          have hD_rhs : (if s then (rTarget.embedUnitary D).1 else (rTarget.embedUnitary D).1ᴴ) *ᵥ ket β =
              (if s then lam else star lam) • ket β := by
            have hD_inv : (rTarget.embedUnitary D).1ᴴ = (rTarget.embedUnitary D⁻¹).1 :=
              embedUnitary_conjTranspose rTarget D
            have hloc_γ : ∀ a : Fin (2 + w'), basisBits (2 + w') (localIdx rTarget β) a = γ a := fun a ↦ by
              simp [localIdx, γ]
            cases s
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hD_inv, embedUnitary_mulVec_ket, Finset.sum_eq_single (localIdx rTarget β)]
              · have hwr : writeReg β rTarget (basisBits (2 + w') (localIdx rTarget β)) = β := by
                  funext q; by_cases hq : q ∈ Set.range rTarget.wires
                  · rcases hq with ⟨i, rfl⟩; rw [writeReg_apply_reg]; simp [localIdx]
                  · exact writeReg_apply_of_not_mem _ _ _ _ hq
                rw [hwr]; congr 1
                change D.1ᴴ (localIdx rTarget β) (localIdx rTarget β) = star lam
                simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, hloc_γ, q0, q1, k, α, lam]
              · intro a _ ha
                change D.1ᴴ a (localIdx rTarget β) • _ = 0
                rw [Matrix.conjTranspose_apply, show D.1 = Matrix.diagonal _ from rfl,
                  Matrix.diagonal_apply_ne _ ha.symm, star_zero, zero_smul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [↓reduceIte]
              rw [embedUnitary_mulVec_ket, Finset.sum_eq_single (localIdx rTarget β)]
              · have hwr : writeReg β rTarget (basisBits (2 + w') (localIdx rTarget β)) = β := by
                  funext q; by_cases hq : q ∈ Set.range rTarget.wires
                  · rcases hq with ⟨i, rfl⟩; rw [writeReg_apply_reg]; simp [localIdx]
                  · exact writeReg_apply_of_not_mem _ _ _ _ hq
                rw [hwr]; congr 1
                change D.1 (localIdx rTarget β) (localIdx rTarget β) = lam
                simp only [D, Matrix.diagonal_apply_eq, hloc_γ, q0, q1, k, α, lam]
              · intro a _ ha
                change D.1 a (localIdx rTarget β) • _ = 0
                rw [show D.1 = Matrix.diagonal _ from rfl, Matrix.diagonal_apply_ne _ ha, zero_smul]
              · intro h; exact absurd (Finset.mem_univ _) h
          have hP0_rhs : (if s then (rTarget.embedUnitary D).1 else (rTarget.embedUnitary D).1ᴴ) *ᵥ
              (rCat.basisOutcomeProjector 0 *ᵥ ket β) = (if s then lam else star lam) • ket β := by
            rw [ket_basisOutcomeProjector_zero, if_pos hcat0, hD_rhs]
          conv_rhs => rw [hP0_rhs]
          have hmul_cat : ∀ (Ucat : Unitary (2 ^ bCat)) (c : ℂ),
              Ucat.1 *ᵥ phaseGradientState bCat = c • phaseGradientState bCat →
              (rCat.embedUnitary Ucat).1 *ᵥ ((rCat.embedUnitary V).1 *ᵥ ket β) =
                c • ((rCat.embedUnitary V).1 *ᵥ ket β) := fun Ucat c hU ↦ by
            have hloc0 : localIdx rCat β = 0 := by
              apply (basisBits bCat).injective; funext i
              simp only [localIdx, Equiv.apply_symm_apply, hcat0 i]
              apply ZMod.val_injective 2
              rw [basisBits_eq_div_mod, ZMod.val_zero]; simp
            have : (rCat.embedUnitary (Ucat * V)).1 *ᵥ ket β =
                c • ((rCat.embedUnitary V).1 *ᵥ ket β) := by
              rw [embedUnitary_mulVec_ket, hV_ket, Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [hloc0, smul_smul]; congr 1
              have := congrFun hU l
              simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hV] using this
            rwa [show (rCat.embedUnitary (Ucat * V)).1 = (rCat.embedUnitary Ucat).1 * (rCat.embedUnitary V).1 from
              QRegister.embedMatrix_mul rCat Ucat.1 V.1, ← Matrix.mulVec_mulVec] at this
          cases s
          · simp only [Bool.false_eq_true, ↓reduceIte]
            set Pj := (QRegister.block (bCat - w') w' (by omega) : QRegister w' bCat).embedUnitary
              (bitPermUnitary (Equiv.ofBijective
                (fun δ ↦ basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩))
                (by
                  have hinj : Function.Injective (fun δ : BitAssignment w' ↦
                      basisBits w' (modAddPerm w' j ⟨bitsVal δ, bitsVal_lt δ⟩)) := by
                    intro a b h
                    have hv : bitsVal a = bitsVal b :=
                      congrArg Fin.val ((modAddPerm w' j).injective ((basisBits w').injective h))
                    funext i; apply ZMod.val_injective 2
                    rw [basisBits_val_eq_div_mod a i, basisBits_val_eq_div_mod b i, hv]
                  exact ⟨hinj, Finite.surjective_of_injective hinj⟩)))
            have hinv_e : Pj⁻¹.1 *ᵥ phaseGradientState bCat = star lam • phaseGradientState bCat := by
              have hnorm_lam : star lam * lam = 1 := by
                have hu : ∀ ψ : ℝ, star (Complex.exp (Complex.I * ψ)) * Complex.exp (Complex.I * ψ) = 1 :=
                  fun ψ ↦ by
                    rw [show star (Complex.exp (Complex.I * ψ)) = Complex.exp (-(Complex.I * ψ)) by
                      simp [Complex.star_def, ← Complex.exp_conj], ← Complex.exp_add]; simp
                dsimp only [lam]; split_ifs
                · simp
                · exact hu α
                · simpa [neg_mul] using hu (-α)
              calc Pj⁻¹.1 *ᵥ phaseGradientState bCat
                  = Pj⁻¹.1 *ᵥ ((star lam * lam) • phaseGradientState bCat) := by rw [hnorm_lam, one_smul]
                _ = star lam • (Pj⁻¹.1 *ᵥ (lam • phaseGradientState bCat)) := by rw [mul_smul, Matrix.mulVec_smul]
                _ = star lam • (Pj⁻¹.1 *ᵥ (Pj.1 *ᵥ phaseGradientState bCat)) := by rw [← hgrad]
                _ = star lam • phaseGradientState bCat := by
                      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mulVec]
            rw [hmul_cat Pj⁻¹ (star lam) hinv_e, hVinv_smul]
          · simp only [↓reduceIte]
            rw [hmul_cat _ lam hgrad, hVinv_smul]
        · rw [if_neg hcat0, Matrix.mulVec_zero, Matrix.mulVec_zero]
          conv_rhs => rw [← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero, if_neg hcat0, Matrix.mulVec_zero]
      -- Conclude `P0 * W = U_eff * P0` by taking adjoint of `Wᴴ * P0 = U_effᴴ * P0`!
      set W := (rCat.embedUnitary V⁻¹).1 *
        (rExt.embedUnitary (rEmb.embedUnitary (U_post * bitPermUnitary (givensPhaseCatPerm w') * U_pre))).1 *
        (rCat.embedUnitary V).1
      have hW_eq : W = (rTarget.embedUnitary U_postT).1 *
          ((rCat.embedUnitary V⁻¹).1 * P_ph.1 * (rCat.embedUnitary V).1) *
          (rTarget.embedUnitary U_preT).1 := by
        have hU_mul_u : ∀ {k m : ℕ} (r : QRegister k m) (A B : Unitary (2 ^ k)),
            r.embedUnitary (A * B) = r.embedUnitary A * r.embedUnitary B :=
          fun r A B ↦ Subtype.ext (QRegister.embedMatrix_mul r A.1 B.1)
        have hcomm1 : (rTarget.embedUnitary U_postT).1 * (rCat.embedUnitary V⁻¹).1 =
            (rCat.embedUnitary V⁻¹).1 * (rTarget.embedUnitary U_postT).1 :=
          QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc U_postT.1 (V⁻¹).1
        have hcomm2 : (rTarget.embedUnitary U_preT).1 * (rCat.embedUnitary V).1 =
            (rCat.embedUnitary V).1 * (rTarget.embedUnitary U_preT).1 :=
          QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc U_preT.1 V.1
        dsimp only [W]
        rw [hU_mul_u rEmb, hU_mul_u rEmb, hU_mul_u rExt, hU_mul_u rExt,
          hpost_emb, hpre_emb]
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        calc (rCat.embedUnitary V⁻¹).1 * ((rTarget.embedUnitary U_postT).1 * (P_ph.1 * ((rTarget.embedUnitary U_preT).1 * (rCat.embedUnitary V).1)))
            = ((rCat.embedUnitary V⁻¹).1 * (rTarget.embedUnitary U_postT).1) * (P_ph.1 * ((rTarget.embedUnitary U_preT).1 * (rCat.embedUnitary V).1)) := by
                simp only [Matrix.mul_assoc]
          _ = ((rTarget.embedUnitary U_postT).1 * (rCat.embedUnitary V⁻¹).1) * (P_ph.1 * ((rCat.embedUnitary V).1 * (rTarget.embedUnitary U_preT).1)) := by
                rw [← hcomm1, hcomm2]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hWH_P0 : Wᴴ * rCat.basisOutcomeProjector 0 =
          (rTarget.embedUnitary (givensCtrlUnitary w')).1ᴴ * rCat.basisOutcomeProjector 0 := by
        have h1 : (rCat.embedUnitary V).1ᴴ = (rCat.embedUnitary V⁻¹).1 :=
          embedUnitary_conjTranspose rCat V
        have h2 : (rCat.embedUnitary V⁻¹).1ᴴ = (rCat.embedUnitary V).1 := by
          rw [embedUnitary_conjTranspose, inv_inv]
        have hcomm_post : (rTarget.embedUnitary U_postT).1ᴴ * rCat.basisOutcomeProjector 0 =
            rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary U_postT).1ᴴ := by
          rw [embedUnitary_conjTranspose]
          exact QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc (U_postT⁻¹).1 (compProj 0)
        have hphF := hV_ph_P0 false
        simp only [Bool.false_eq_true, ↓reduceIte] at hphF
        rw [hW_eq, hD_decomp, hU_mul_emb rTarget, hU_mul_emb rTarget]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, h2, hcomm_post,
          ← Matrix.mul_assoc (rCat.embedUnitary V⁻¹).1 _ _,
          ← Matrix.mul_assoc ((rCat.embedUnitary V⁻¹).1 * P_ph.1ᴴ) _ _,
          ← Matrix.mul_assoc ((rCat.embedUnitary V⁻¹).1 * P_ph.1ᴴ * (rCat.embedUnitary V).1)
            (rCat.basisOutcomeProjector 0) _,
          hphF, Matrix.mul_assoc, ← hcomm_post]
      have hcomm_eff : (rTarget.embedUnitary (givensCtrlUnitary w')).1 * rCat.basisOutcomeProjector 0 =
          rCat.basisOutcomeProjector 0 * (rTarget.embedUnitary (givensCtrlUnitary w')).1 :=
        QRegister.embedMatrix_comm_of_disjoint rTarget rCat h_tc (givensCtrlUnitary w').1 (compProj 0)
      have hP0H : (rCat.basisOutcomeProjector 0)ᴴ = rCat.basisOutcomeProjector 0 :=
        QRegister.basisOutcomeProjector_conjTranspose rCat 0
      have := congrArg Matrix.conjTranspose hWH_P0
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP0H] at this
      exact congrArg (· *ᵥ ket β) (this.trans hcomm_eff.symm)
  exact CleanSim.toCatalytic rTarget rScr rCat hsc hdisj
    (rEmb.embedUnitary _) (givensCtrlUnitary w) _ h_tc
    (CleanSim.ofSubTarget rEmb hcomp hsim0) h_alg

end QuantumComputation.THC
