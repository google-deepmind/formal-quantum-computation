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

/-!
# `0`-`TOFF` Gidney Ripple-Carry Arithmetic & Less-Than Comparator

Constructs and verifies with `CleanSim` (zero `PrimitiveGate.TOFF`, exact `T` counts):
- `permUnitary`: packages any `Equiv.Perm (Fin (2 ^ k))` as a `Unitary (2 ^ k)`.
- `gidneyAddWithCarry`: `(b + 1)`-bit in-place modular adder with carry-in (`4 * b` `T`, `0` `TOFF`,
  `b` clean ancillas).
- `gidneyAdd`: `(b + 1)`-bit in-place modular adder (`4 * b` `T`, `0` `TOFF`, `b` clean ancillas).
- `gidneySub`: `(b + 1)`-bit in-place modular subtractor (`4 * b` `T`, `0` `TOFF`, `b` ancillas).
- `gidneyCarryOut` / `cmpLt`: `w`-bit out-of-place comparator `out ⊕= [a < b]` (`4 * w` `T`,
  `0` `TOFF`, `w` clean ancillas, inputs untouched).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Permutation Unitaries & Little-Endian Bit Arithmetic -/

theorem conjTranspose_permMatrix {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (σ.permMatrix ℂ)ᴴ = σ⁻¹.permMatrix ℂ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
  by_cases h : σ j = i
  · have h' : σ.symm i = j := by rw [← h, Equiv.symm_apply_apply]
    simp [h, h']
  · have h' : σ.symm i ≠ j := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

theorem permMatrix_mul_permMatrix {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    σ.permMatrix ℂ * τ.permMatrix ℂ = (τ * σ).permMatrix ℂ := by
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : τ (σ i) = j <;> simp [h]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMatrix_one_eq {k : ℕ} :
    ((1 : Equiv.Perm (Fin k)).permMatrix ℂ) = 1 := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.one_apply]

/-- Package any permutation on `Fin (2 ^ k)` as a `Unitary (2 ^ k)`. -/
noncomputable def permUnitary {k : ℕ} (σ : Equiv.Perm (Fin (2 ^ k))) : Unitary (2 ^ k) :=
  ⟨σ.permMatrix ℂ, by
    constructor
    · rw [Matrix.star_eq_conjTranspose, conjTranspose_permMatrix,
        permMatrix_mul_permMatrix, mul_inv_cancel, permMatrix_one_eq]
    · rw [Matrix.star_eq_conjTranspose, conjTranspose_permMatrix,
        permMatrix_mul_permMatrix, inv_mul_cancel, permMatrix_one_eq]⟩

@[simp]
theorem permUnitary_val {k : ℕ} (σ : Equiv.Perm (Fin (2 ^ k))) :
    (permUnitary σ).1 = σ.permMatrix ℂ := rfl

theorem embedUnitary_permUnitary_mulVec_ket {n k : ℕ} (r : QRegister k n)
    (σ : Equiv.Perm (Fin (2 ^ k))) (β : BitAssignment n) :
    (r.embedUnitary (permUnitary σ)).1 *ᵥ ket β =
      ket (writeReg β r (basisBits k (σ.symm (localIdx r β)))) := by
  rw [QRegister.embedUnitary_val, permUnitary_val, embedMatrix_permMatrix_mulVec_ket]

/-- Tail subregister `r[1..b]` of a `(b + 1)`-qubit register `r`. -/
def tailReg {b n : ℕ} (r : QRegister (b + 1) n) : QRegister b n :=
  r.slice 1 b (by omega)

@[simp]
theorem tailReg_apply {b n : ℕ} (r : QRegister (b + 1) n) (i : Fin b) :
    tailReg r i = r i.succ := by
  change r ⟨1 + i.val, _⟩ = r ⟨i.val + 1, _⟩
  congr 1; ext; dsimp; omega

theorem tailReg_disjoint_head {b n : ℕ} (r : QRegister (b + 1) n) :
    (tailReg r).DisjointWires (QRegister.singleton (r 0)) := by
  rw [QRegister.disjoint_iff]
  intro i j
  rw [tailReg_apply, QRegister.singleton_apply]
  exact r.wires.injective.ne (Fin.succ_ne_zero i)

theorem tailReg_disjoint_left {b₁ b₂ n : ℕ} {r₁ : QRegister (b₁ + 1) n} {r₂ : QRegister b₂ n}
    (h : r₁.DisjointWires r₂) : (tailReg r₁).DisjointWires r₂ := by
  rw [QRegister.disjoint_iff]
  intro i j
  rw [tailReg_apply]
  exact h.ne i.succ j

theorem tailReg_disjoint_right {b₁ b₂ n : ℕ} {r₁ : QRegister b₁ n} {r₂ : QRegister (b₂ + 1) n}
    (h : r₁.DisjointWires r₂) : r₁.DisjointWires (tailReg r₂) := by
  rw [QRegister.disjoint_iff]
  intro i j
  rw [tailReg_apply]
  exact h.ne i j.succ

/-- Little-endian natural number value of a `b`-bit assignment. -/
def bitsVal {b : ℕ} (γ : BitAssignment b) : ℕ :=
  ((basisBits b).symm γ).val

theorem bitsVal_lt {b : ℕ} (γ : BitAssignment b) : bitsVal γ < 2 ^ b :=
  ((basisBits b).symm γ).isLt

@[simp]
theorem bitsVal_basisBits {b : ℕ} (x : Fin (2 ^ b)) : bitsVal (basisBits b x) = x.val := by
  simp [bitsVal]

theorem basisBits_val_eq_div_mod {b : ℕ} (γ : BitAssignment b) (i : Fin b) :
    (γ i).val = (bitsVal γ / 2 ^ i.val) % 2 := by
  have h := basisBits_eq_div_mod b ((basisBits b).symm γ) i
  rw [Equiv.apply_symm_apply] at h
  have hval := congrArg ZMod.val h
  simpa [bitsVal, ZMod.val_natCast] using hval

/-- Key little-endian decomposition: `bitsVal γ = (γ 0).val + 2 * bitsVal (tail γ)`. -/
theorem bitsVal_succ {b : ℕ} (γ : BitAssignment (b + 1)) :
    bitsVal γ = (γ 0).val + 2 * bitsVal (fun i : Fin b ↦ γ i.succ) := by
  have h0 : bitsVal γ % 2 = (γ 0).val := by
    have := basisBits_val_eq_div_mod γ 0
    simpa using this.symm
  have hdiv : bitsVal γ / 2 = bitsVal (fun i : Fin b ↦ γ i.succ) := by
    have hlt : bitsVal γ / 2 < 2 ^ b := by
      have := bitsVal_lt γ
      rw [pow_succ'] at this
      omega
    have heq : (⟨bitsVal γ / 2, hlt⟩ : Fin (2 ^ b)) =
        (basisBits b).symm (fun i : Fin b ↦ γ i.succ) := by
      apply (basisBits b).injective
      rw [Equiv.apply_symm_apply]
      funext i
      rw [basisBits_eq_div_mod]
      have hi := basisBits_eq_div_mod (b + 1) ((basisBits (b + 1)).symm γ) i.succ
      rw [Equiv.apply_symm_apply] at hi
      rw [hi]
      congr 1
      change (bitsVal γ / 2 / 2 ^ i.val) % 2 = (bitsVal γ / 2 ^ (i.val + 1)) % 2
      rw [Nat.div_div_eq_div_mul, pow_succ']
    exact congrArg Fin.val heq
  have := Nat.div_add_mod (bitsVal γ) 2
  omega

/-- Single-bit full-adder sum and carry identities in `ZMod 2`. -/
theorem fullAdder_sum (c a t : ZMod 2) :
    (t.val + a.val + c.val) % 2 = (t + a + c).val := by
  fin_cases c <;> fin_cases a <;> fin_cases t <;> decide

theorem fullAdder_carry (c a t : ZMod 2) :
    (t.val + a.val + c.val) / 2 = (c + (a + c) * (t + c)).val := by
  fin_cases c <;> fin_cases a <;> fin_cases t <;> decide

theorem halfAdder_sum (a t : ZMod 2) :
    (t.val + a.val) % 2 = (t + a).val := by
  fin_cases a <;> fin_cases t <;> decide

theorem halfAdder_carry (a t : ZMod 2) :
    (t.val + a.val) / 2 = (a * t).val := by
  fin_cases a <;> fin_cases t <;> decide

/-- Package a bijection on `BitAssignment k` as a `Unitary (2 ^ k)` mapping `|γ⟩ ↦ |f γ⟩`. -/
noncomputable def bitPermUnitary {k : ℕ} (e : Equiv.Perm (BitAssignment k)) : Unitary (2 ^ k) :=
  permUnitary (((basisBits k).trans e.symm).trans (basisBits k).symm)

theorem embedUnitary_bitPermUnitary_mulVec_ket {n k : ℕ} (r : QRegister k n)
    (e : Equiv.Perm (BitAssignment k)) (β : BitAssignment n) :
    (r.embedUnitary (bitPermUnitary e)).1 *ᵥ ket β =
      ket (writeReg β r (e (fun i ↦ β (r i)))) := by
  rw [bitPermUnitary, embedUnitary_permUnitary_mulVec_ket]
  simp [localIdx]

/-- Helper: `xAll r` applies `X` to every wire of `r` (`0` `T`, `0` `TOFF`). -/
def xAll {k n : ℕ} (r : QRegister k n) : Circuit n :=
  (List.ofFn fun i : Fin k ↦ Circuit.X (r i)).foldr (· ;;ᶜ ·) .identity

theorem count_foldr_zero {n a : ℕ} (g : PrimitiveGate a) :
    ∀ (cs : List (Circuit n)), (∀ c ∈ cs, c.count g = 0) →
      (cs.foldr (· ;;ᶜ ·) .identity).count g = 0
  | [], _ => by simp
  | c :: cs, h => by
    simp only [List.foldr_cons, Circuit.count_seq, h c (List.mem_cons_self ..), zero_add]
    exact count_foldr_zero g cs (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

theorem count_xAll {k n a : ℕ} (r : QRegister k n) (g : PrimitiveGate a)
    (hg : ∀ q : Wire n, (Circuit.X q).count g = 0) :
    (xAll r).count g = 0 := by
  apply count_foldr_zero
  intro c hc
  rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
  exact hg (r i)

theorem ket_xAll_list {n : ℕ} :
    ∀ (ws : List (Wire n)) (β : BitAssignment n),
      ws.Nodup →
      ((ws.map Circuit.X).foldr (· ;;ᶜ ·) .identity).eval.1 *ᵥ ket β =
        ket (fun w ↦ if w ∈ ws then β w + 1 else β w)
  | [], β, _ => by
    simp only [List.map_nil, List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one,
      Matrix.one_mulVec]
    simp
  | q :: ws, β, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldr_cons, eval_seq_mulVec, ket_X]
    rw [ket_xAll_list ws _ hnd.2]
    congr 1
    funext w
    by_cases hqw : w = q
    · subst hqw
      simp [hnd.1]
    · simp [hqw]

theorem ket_xAll {k n : ℕ} (r : QRegister k n) (β : BitAssignment n) :
    (xAll r).eval.1 *ᵥ ket β =
      ket (writeReg β r (fun i ↦ β (r i) + 1)) := by
  have hmap : List.ofFn (fun i : Fin k ↦ Circuit.X (r i)) =
      (List.ofFn r.wires).map Circuit.X := by
    simp [List.map_ofFn, Function.comp_def]
  have hnd : (List.ofFn r.wires).Nodup :=
    List.nodup_ofFn.mpr r.wires.injective
  unfold xAll
  rw [hmap, ket_xAll_list _ β hnd]
  congr 1
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · rcases hw with ⟨i, rfl⟩
    have hmem : r i ∈ List.ofFn r.wires := List.mem_ofFn.mpr ⟨i, rfl⟩
    simp [hmem, writeReg_apply_reg]
  · have hnmem : w ∉ List.ofFn r.wires := by
      intro hmem
      rcases List.mem_ofFn.mp hmem with ⟨i, rfl⟩
      exact hw ⟨i, rfl⟩
    simp [hnmem, writeReg_apply_of_not_mem _ _ _ _ hw]

/-- Helper: `xAll` flips every bit in `bitsVal`, mapping `x ↦ (2 ^ k - 1) - x`. -/
theorem bitsVal_flip {k : ℕ} (γ : BitAssignment k) :
    bitsVal (fun i ↦ γ i + 1) + bitsVal γ = 2 ^ k - 1 := by
  induction k with
  | zero =>
    have h1 := bitsVal_lt γ
    have h2 := bitsVal_lt (fun i : Fin 0 ↦ γ i + 1)
    simp at h1 h2 ⊢
    omega
  | succ k ih =>
    rw [bitsVal_succ, bitsVal_succ]
    have hih := ih (fun i : Fin k ↦ γ i.succ)
    have h0 : (γ 0 + 1).val + (γ 0).val = 1 := by
      generalize γ 0 = b
      fin_cases b <;> decide
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Key `ket` criterion for `CleanSim.andBracket` when `U_body` and `U_eff` act as basis
permutations preserving `c₁, c₂, anc`. -/
theorem hconj_of_ket_perm {n k : ℕ}
    (rTarget : QRegister k n) (anc : Wire n)
    (h_ta : rTarget.DisjointWires (QRegister.singleton anc))
    (i₁ i₂ : Wire k) (h₁₂ : i₁ ≠ i₂)
    (U_body : Unitary (2 ^ (k + 1))) (U_eff : Unitary (2 ^ k))
    (fBody : BitAssignment n → BitAssignment n)
    (fEff : BitAssignment n → BitAssignment n)
    (hBody_ket : ∀ β, ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 *ᵥ
      ket β = ket (fBody β))
    (hEff_ket : ∀ β, (rTarget.embedUnitary U_eff).1 *ᵥ ket β = ket (fEff β))
    (hBody_pres_anc : ∀ β, fBody β anc = β anc)
    (hBody_pres_c1 : ∀ β, fBody β (rTarget i₁) = β (rTarget i₁))
    (hBody_pres_c2 : ∀ β, fBody β (rTarget i₂) = β (rTarget i₂))
    (hEff_pres_anc : ∀ β, fEff β anc = β anc)
    (hMatch : ∀ β, β anc = β (rTarget i₁) * β (rTarget i₂) →
      Function.update (fBody β) anc 0 = fEff (Function.update β anc 0)) :
    (QRegister.singleton anc).basisOutcomeProjector 0 *
      (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂)
        (h_ta.ne i₁ 0) (h_ta.ne i₂ 0)).eval.1 *
      ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1 =
    (QRegister.singleton anc).basisOutcomeProjector 0 *
      (rTarget.embedUnitary U_eff).1 *
      (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc
        (rTarget.wires.injective.ne h₁₂)
        (h_ta.ne i₁ 0) (h_ta.ne i₂ 0)).eval.1 := by
  have hP0 : ∀ γ : BitAssignment n,
      (QRegister.singleton anc).basisOutcomeProjector 0 *ᵥ ket γ =
        if γ anc = 0 then ket γ else 0 := by
    intro γ
    have hext : (QRegister.singleton anc).extractIndex ((basisBits n).symm γ) = 0 ↔
        γ anc = 0 := by
      rw [extractIndex_eq_zero_iff]
      have hw : (QRegister.singleton anc) 0 = anc := rfl
      constructor
      · intro h; simpa [hw] using h 0
      · intro h i; cases Subsingleton.elim i 0; simpa [hw] using h
    rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
    by_cases h : γ anc = 0
    · simp [h, hext.mpr h]
    · simp [h, mt hext.mp h]
  have h12 : rTarget i₁ ≠ rTarget i₂ := rTarget.wires.injective.ne h₁₂
  have h1a : rTarget i₁ ≠ anc := h_ta.ne i₁ 0
  have h2a : rTarget i₂ ≠ anc := h_ta.ne i₂ 0
  have htoff : ∀ γ : BitAssignment n,
      (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc h12 h1a h2a).eval.1 *ᵥ ket γ =
        ket (Function.update γ anc (γ anc + γ (rTarget i₁) * γ (rTarget i₂))) :=
    ket_TOFF (rTarget i₁) (rTarget i₂) anc h12 h1a h2a
  apply matrix_ext_ket
  intro β
  have hLHS :
      ((QRegister.singleton anc).basisOutcomeProjector 0 *
        (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc h12 h1a h2a).eval.1 *
        ((rTarget.concat (QRegister.singleton anc) h_ta).embedUnitary U_body).1) *ᵥ ket β =
      if β anc + β (rTarget i₁) * β (rTarget i₂) = 0 then
        ket (Function.update (fBody β) anc 0)
      else 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hBody_ket, htoff, hP0, Function.update_self,
      hBody_pres_anc, hBody_pres_c1, hBody_pres_c2]
    split_ifs with hcond
    · rw [hcond]
    · rfl
  have hRHS :
      ((QRegister.singleton anc).basisOutcomeProjector 0 *
        (rTarget.embedUnitary U_eff).1 *
        (Circuit.TOFF (rTarget i₁) (rTarget i₂) anc h12 h1a h2a).eval.1) *ᵥ ket β =
      if β anc + β (rTarget i₁) * β (rTarget i₂) = 0 then
        ket (fEff (Function.update β anc 0))
      else 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      htoff, hEff_ket, hP0, hEff_pres_anc, Function.update_self]
    split_ifs with hcond
    · rw [hcond]
    · rfl
  rw [hLHS, hRHS]
  by_cases hcond : β anc + β (rTarget i₁) * β (rTarget i₂) = 0
  · have hanc_eq : β anc = β (rTarget i₁) * β (rTarget i₂) := by
      have := congrArg (· + β (rTarget i₁) * β (rTarget i₂)) hcond
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    simp only [hcond, ↓reduceIte]
    rw [hMatch β hanc_eq]
  · simp [hcond]

/-! ## Section 2: Gidney `4 * b`-`T`, `0`-`TOFF` Ripple-Carry Adder -/

/-- `(b + 1)`-bit in-place Gidney adder with carry-in `cin` (`4 * b` `T`, `0` `TOFF`,
`b` clean scratch ancillas). Maps `|cin, a, t⟩ ↦ |cin, a, (t + a + cin) mod 2^(b+1)⟩`. -/
def gidneyAddWithCarry {Var : Type} {n : ℕ} (v : Var) :
    (b : ℕ) → (cin : Wire n) →
    (rA rT : QRegister (b + 1) n) → (rAnc : QRegister b n) →
    (hca : (QRegister.singleton cin).DisjointWires rA) →
    (hct : (QRegister.singleton cin).DisjointWires rT) →
    (hcan : (QRegister.singleton cin).DisjointWires rAnc) →
    (hat : rA.DisjointWires rT) →
    (haan : rA.DisjointWires rAnc) →
    (htan : rT.DisjointWires rAnc) →
    DynamicCircuit Var n
  | 0, cin, rA, rT, _, _, hct, _, hat, _, _ =>
    .seq (.circuit (Circuit.CNOT (rA 0) (rT 0) (hat.ne 0 0)))
      (.circuit (Circuit.CNOT cin (rT 0) (hct.ne 0 0)))
  | k + 1, cin, rA, rT, rAnc, hca, hct, hcan, hat, haan, htan =>
    let a0 := rA 0
    let t0 := rT 0
    let c0 := rAnc 0
    have hca0 : cin ≠ a0 := hca.ne 0 0
    have hct0 : cin ≠ t0 := hct.ne 0 0
    have hcc0 : cin ≠ c0 := hcan.ne 0 0
    have hat0 : a0 ≠ t0 := hat.ne 0 0
    have hac0 : a0 ≠ c0 := haan.ne 0 0
    have htc0 : t0 ≠ c0 := htan.ne 0 0
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tt : (QRegister.singleton c0).DisjointWires (tailReg rT) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (htan.ne j.succ 0).symm
    have hc0_tanc : (QRegister.singleton c0).DisjointWires (tailReg rAnc) :=
      QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
    let inner := gidneyAddWithCarry v k c0 (tailReg rA) (tailReg rT) (tailReg rAnc)
      hc0_ta hc0_tt hc0_tanc
      (tailReg_disjoint_right (tailReg_disjoint_left hat))
      (tailReg_disjoint_right (tailReg_disjoint_left haan))
      (tailReg_disjoint_right (tailReg_disjoint_left htan))
    let body :=
      .seq (.circuit (Circuit.CNOT cin c0 hcc0))
        (.seq inner (.circuit (Circuit.CNOT cin c0 hcc0)))
    .seq (.circuit (Circuit.CNOT cin a0 hca0))
      (.seq (.circuit (Circuit.CNOT cin t0 hct0))
        (.seq (andBracket v a0 t0 c0 hat0 hac0 htc0 body)
          (.seq (.circuit (Circuit.CNOT cin a0 hca0))
            (.circuit (Circuit.CNOT a0 t0 hat0)))))

theorem count_T_gidneyAddWithCarry {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (cin : Wire n) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n)
      hca hct hcan hat haan htan,
      (gidneyAddWithCarry v b cin rA rT rAnc hca hct hcan hat haan htan).count PrimitiveGate.T =
        4 * b
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [gidneyAddWithCarry]
  | k + 1, cin, rA, rT, rAnc, hca, hct, hcan, hat, haan, htan => by
    unfold gidneyAddWithCarry
    simp only [DynamicCircuit.count, count_T_andBracket, Circuit.CNOT, Circuit.count_gate]
    rw [count_T_gidneyAddWithCarry v k]
    simp; omega

theorem count_TOFF_gidneyAddWithCarry {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (cin : Wire n) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n)
      hca hct hcan hat haan htan,
      (gidneyAddWithCarry v b cin rA rT rAnc hca hct hcan hat haan htan).count
        PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [gidneyAddWithCarry]
  | k + 1, cin, rA, rT, rAnc, hca, hct, hcan, hat, haan, htan => by
    unfold gidneyAddWithCarry
    simp only [DynamicCircuit.count, count_TOFF_andBracket, Circuit.CNOT, Circuit.count_gate]
    rw [count_TOFF_gidneyAddWithCarry v k]
    simp

/-- `(b + 1)`-bit carry-free Gidney in-place modular adder (`4 * b` `T`, `0` `TOFF`,
`b` clean scratch ancillas). Maps `|a, t⟩ ↦ |a, (t + a) mod 2^(b+1)⟩`. -/
def gidneyAdd {Var : Type} {n : ℕ} (v : Var) :
    (b : ℕ) → (rA rT : QRegister (b + 1) n) → (rAnc : QRegister b n) →
    (hat : rA.DisjointWires rT) →
    (haan : rA.DisjointWires rAnc) →
    (htan : rT.DisjointWires rAnc) →
    DynamicCircuit Var n
  | 0, rA, rT, _, hat, _, _ =>
    .circuit (Circuit.CNOT (rA 0) (rT 0) (hat.ne 0 0))
  | k + 1, rA, rT, rAnc, hat, haan, htan =>
    let a0 := rA 0
    let t0 := rT 0
    let c0 := rAnc 0
    have hat0 : a0 ≠ t0 := hat.ne 0 0
    have hac0 : a0 ≠ c0 := haan.ne 0 0
    have htc0 : t0 ≠ c0 := htan.ne 0 0
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tt : (QRegister.singleton c0).DisjointWires (tailReg rT) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (htan.ne j.succ 0).symm
    have hc0_tanc : (QRegister.singleton c0).DisjointWires (tailReg rAnc) :=
      QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
    let inner := gidneyAddWithCarry v k c0 (tailReg rA) (tailReg rT) (tailReg rAnc)
      hc0_ta hc0_tt hc0_tanc
      (tailReg_disjoint_right (tailReg_disjoint_left hat))
      (tailReg_disjoint_right (tailReg_disjoint_left haan))
      (tailReg_disjoint_right (tailReg_disjoint_left htan))
    .seq (andBracket v a0 t0 c0 hat0 hac0 htc0 inner)
      (.circuit (Circuit.CNOT a0 t0 hat0))

theorem count_T_gidneyAdd {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n) hat haan htan,
      (gidneyAdd v b rA rT rAnc hat haan htan).count PrimitiveGate.T = 4 * b
  | 0, _, _, _, _, _, _ => by simp [gidneyAdd]
  | k + 1, rA, rT, rAnc, hat, haan, htan => by
    unfold gidneyAdd
    simp only [DynamicCircuit.count, count_T_andBracket, count_T_gidneyAddWithCarry,
      Circuit.CNOT, Circuit.count_gate]
    simp; omega

theorem count_TOFF_gidneyAdd {Var : Type} {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n) hat haan htan,
      (gidneyAdd v b rA rT rAnc hat haan htan).count PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _, _ => by simp [gidneyAdd]
  | k + 1, rA, rT, rAnc, hat, haan, htan => by
    unfold gidneyAdd
    simp only [DynamicCircuit.count, count_TOFF_andBracket, count_TOFF_gidneyAddWithCarry,
      Circuit.CNOT, Circuit.count_gate]
    simp

/-- `(b + 1)`-bit in-place Gidney modular subtractor (`4 * b` `T`, `0` `TOFF`, `b` clean
ancillas). Maps `|a, t⟩ ↦ |a, (t - a) mod 2^(b+1)⟩` via `X(t) ;; gidneyAdd(a, t) ;; X(t)`. -/
def gidneySub {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n)
    (hat : rA.DisjointWires rT) (haan : rA.DisjointWires rAnc) (htan : rT.DisjointWires rAnc) :
    DynamicCircuit Var n :=
  .seq (.circuit (xAll rT))
    (.seq (gidneyAdd v b rA rT rAnc hat haan htan)
      (.circuit (xAll rT)))

theorem count_T_gidneySub {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n) hat haan htan :
    (gidneySub v b rA rT rAnc hat haan htan).count PrimitiveGate.T = 4 * b := by
  simp only [gidneySub, DynamicCircuit.count,
    count_xAll rT PrimitiveGate.T (fun _ ↦ by simp), count_T_gidneyAdd]
  omega

theorem count_TOFF_gidneySub {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n) hat haan htan :
    (gidneySub v b rA rT rAnc hat haan htan).count PrimitiveGate.TOFF = 0 := by
  simp [gidneySub, count_xAll rT PrimitiveGate.TOFF (fun _ ↦ by simp), count_TOFF_gidneyAdd]

/-! ## Section 3: `4 * w`-`T`, `0`-`TOFF` Carry-Out & Less-Than Comparator (`cmpLt`) -/

/-- Out-of-place carry-out of `rA + rB + cin` onto `out` (`4 * w` `T`, `0` `TOFF`, `w` clean
ancillas, leaving `cin, rA, rB` completely unchanged). -/
def gidneyCarryOutWithCin {Var : Type} {n : ℕ} (v : Var) :
    (w : ℕ) → (cin : Wire n) → (rA rB rAnc : QRegister w n) → (out : Wire n) →
    (hca : (QRegister.singleton cin).DisjointWires rA) →
    (hcb : (QRegister.singleton cin).DisjointWires rB) →
    (hcan : (QRegister.singleton cin).DisjointWires rAnc) →
    (hco : cin ≠ out) →
    (hab : rA.DisjointWires rB) →
    (haan : rA.DisjointWires rAnc) →
    (hao : rA.DisjointWires (QRegister.singleton out)) →
    (hban : rB.DisjointWires rAnc) →
    (hbo : rB.DisjointWires (QRegister.singleton out)) →
    (hano : rAnc.DisjointWires (QRegister.singleton out)) →
    DynamicCircuit Var n
  | 0, cin, _, _, _, out, _, _, _, hco, _, _, _, _, _, _ =>
    .circuit (Circuit.CNOT cin out hco)
  | k + 1, cin, rA, rB, rAnc, out, hca, hcb, hcan, _, hab, haan, hao, hban, hbo, hano =>
    let a0 := rA 0
    let b0 := rB 0
    let c0 := rAnc 0
    have hca0 : cin ≠ a0 := hca.ne 0 0
    have hcb0 : cin ≠ b0 := hcb.ne 0 0
    have hcc0 : cin ≠ c0 := hcan.ne 0 0
    have hab0 : a0 ≠ b0 := hab.ne 0 0
    have hac0 : a0 ≠ c0 := haan.ne 0 0
    have hbc0 : b0 ≠ c0 := hban.ne 0 0
    have hc0_o : c0 ≠ out := by
      have h := hano.ne 0 0
      simpa [QRegister.singleton_apply] using h
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tb : (QRegister.singleton c0).DisjointWires (tailReg rB) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (hban.ne j.succ 0).symm
    let inner := gidneyCarryOutWithCin v k c0 (tailReg rA) (tailReg rB) (tailReg rAnc) out
      hc0_ta hc0_tb (QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)) hc0_o
      (tailReg_disjoint_right (tailReg_disjoint_left hab))
      (tailReg_disjoint_right (tailReg_disjoint_left haan))
      (tailReg_disjoint_left hao)
      (tailReg_disjoint_right (tailReg_disjoint_left hban))
      (tailReg_disjoint_left hbo)
      (tailReg_disjoint_left hano)
    let body :=
      .seq (.circuit (Circuit.CNOT cin c0 hcc0))
        (.seq inner (.circuit (Circuit.CNOT cin c0 hcc0)))
    .seq (.circuit (Circuit.CNOT cin a0 hca0))
      (.seq (.circuit (Circuit.CNOT cin b0 hcb0))
        (.seq (andBracket v a0 b0 c0 hab0 hac0 hbc0 body)
          (.seq (.circuit (Circuit.CNOT cin b0 hcb0))
            (.circuit (Circuit.CNOT cin a0 hca0)))))

theorem count_T_gidneyCarryOutWithCin {Var : Type} {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (cin : Wire n) (rA rB rAnc : QRegister w n) (out : Wire n)
      hca hcb hcan hco hab haan hao hban hbo hano,
      (gidneyCarryOutWithCin v w cin rA rB rAnc out
        hca hcb hcan hco hab haan hao hban hbo hano).count PrimitiveGate.T = 4 * w
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [gidneyCarryOutWithCin]
  | k + 1, cin, rA, rB, rAnc, out, hca, hcb, hcan, hco, hab, haan, hao, hban, hbo, hano => by
    unfold gidneyCarryOutWithCin
    simp only [DynamicCircuit.count, count_T_andBracket, Circuit.CNOT, Circuit.count_gate]
    rw [count_T_gidneyCarryOutWithCin v k]
    simp; omega

theorem count_TOFF_gidneyCarryOutWithCin {Var : Type} {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (cin : Wire n) (rA rB rAnc : QRegister w n) (out : Wire n)
      hca hcb hcan hco hab haan hao hban hbo hano,
      (gidneyCarryOutWithCin v w cin rA rB rAnc out
        hca hcb hcan hco hab haan hao hban hbo hano).count PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [gidneyCarryOutWithCin]
  | k + 1, cin, rA, rB, rAnc, out, hca, hcb, hcan, hco, hab, haan, hao, hban, hbo, hano => by
    unfold gidneyCarryOutWithCin
    simp only [DynamicCircuit.count, count_TOFF_andBracket, Circuit.CNOT, Circuit.count_gate]
    rw [count_TOFF_gidneyCarryOutWithCin v k]
    simp

/-- Carry-free out-of-place carry-out of `rA + rB` onto `out` (`4 * w` `T`, `0` `TOFF`, `w` clean
ancillas, leaving `rA, rB` unchanged). -/
def gidneyCarryOut {Var : Type} {n : ℕ} (v : Var) :
    (w : ℕ) → (rA rB rAnc : QRegister w n) → (out : Wire n) →
    (hab : rA.DisjointWires rB) →
    (haan : rA.DisjointWires rAnc) →
    (hao : rA.DisjointWires (QRegister.singleton out)) →
    (hban : rB.DisjointWires rAnc) →
    (hbo : rB.DisjointWires (QRegister.singleton out)) →
    (hano : rAnc.DisjointWires (QRegister.singleton out)) →
    DynamicCircuit Var n
  | 0, _, _, _, _, _, _, _, _, _, _ => .identity
  | k + 1, rA, rB, rAnc, out, hab, haan, hao, hban, hbo, hano =>
    let a0 := rA 0
    let b0 := rB 0
    let c0 := rAnc 0
    have hab0 : a0 ≠ b0 := hab.ne 0 0
    have hac0 : a0 ≠ c0 := haan.ne 0 0
    have hbc0 : b0 ≠ c0 := hban.ne 0 0
    have hc0_o : c0 ≠ out := by
      have h := hano.ne 0 0
      simpa [QRegister.singleton_apply] using h
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tb : (QRegister.singleton c0).DisjointWires (tailReg rB) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (hban.ne j.succ 0).symm
    let inner := gidneyCarryOutWithCin v k c0 (tailReg rA) (tailReg rB) (tailReg rAnc) out
      hc0_ta hc0_tb (QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)) hc0_o
      (tailReg_disjoint_right (tailReg_disjoint_left hab))
      (tailReg_disjoint_right (tailReg_disjoint_left haan))
      (tailReg_disjoint_left hao)
      (tailReg_disjoint_right (tailReg_disjoint_left hban))
      (tailReg_disjoint_left hbo)
      (tailReg_disjoint_left hano)
    andBracket v a0 b0 c0 hab0 hac0 hbc0 inner

theorem count_T_gidneyCarryOut {Var : Type} {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (rA rB rAnc : QRegister w n) (out : Wire n) hab haan hao hban hbo hano,
      (gidneyCarryOut v w rA rB rAnc out hab haan hao hban hbo hano).count PrimitiveGate.T = 4 * w
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [gidneyCarryOut]
  | k + 1, rA, rB, rAnc, out, hab, haan, hao, hban, hbo, hano => by
    unfold gidneyCarryOut
    simp only [count_T_andBracket, count_T_gidneyCarryOutWithCin]
    omega

theorem count_TOFF_gidneyCarryOut {Var : Type} {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (rA rB rAnc : QRegister w n) (out : Wire n) hab haan hao hban hbo hano,
      (gidneyCarryOut v w rA rB rAnc out hab haan hao hban hbo hano).count PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [gidneyCarryOut]
  | k + 1, rA, rB, rAnc, out, hab, haan, hao, hban, hbo, hano => by
    unfold gidneyCarryOut
    simp [count_TOFF_andBracket, count_TOFF_gidneyCarryOutWithCin]

/-- `w`-bit less-than comparator `out ⊕= [rA < rB]` (`4 * w` `T`, `0` `TOFF`, `w` clean ancillas,
leaving `rA, rB` unchanged). Uses `(2^w - 1 - a) + b ≥ 2^w ↔ a < b`. -/
def cmpLt {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (rA rB rAnc : QRegister w n) (out : Wire n)
    (hab : rA.DisjointWires rB) (haan : rA.DisjointWires rAnc)
    (hao : rA.DisjointWires (QRegister.singleton out))
    (hban : rB.DisjointWires rAnc) (hbo : rB.DisjointWires (QRegister.singleton out))
    (hano : rAnc.DisjointWires (QRegister.singleton out)) :
    DynamicCircuit Var n :=
  .seq (.circuit (xAll rA))
    (.seq (gidneyCarryOut v w rA rB rAnc out hab haan hao hban hbo hano)
      (.circuit (xAll rA)))

theorem count_T_cmpLt {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (rA rB rAnc : QRegister w n) (out : Wire n) hab haan hao hban hbo hano :
    (cmpLt v w rA rB rAnc out hab haan hao hban hbo hano).count PrimitiveGate.T = 4 * w := by
  simp only [cmpLt, DynamicCircuit.count,
    count_xAll rA PrimitiveGate.T (fun _ ↦ by simp), count_T_gidneyCarryOut]
  omega

theorem count_TOFF_cmpLt {Var : Type} {n : ℕ} (v : Var) (w : ℕ)
    (rA rB rAnc : QRegister w n) (out : Wire n) hab haan hao hban hbo hano :
    (cmpLt v w rA rB rAnc out hab haan hao hban hbo hano).count PrimitiveGate.TOFF = 0 := by
  simp [cmpLt, count_xAll rA PrimitiveGate.TOFF (fun _ ↦ by simp), count_TOFF_gidneyCarryOut]

end QuantumComputation.THC
