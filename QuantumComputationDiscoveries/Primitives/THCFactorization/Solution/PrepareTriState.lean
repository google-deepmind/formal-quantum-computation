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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareTriCompose

/-!
# Full `triSymmDyn` / `triSymmInvDyn` & Exact Statevector Action

1. `liftPerm`: embeds any `Equiv.Perm (BitAssignment k)` along any `QRegister k m` with
   clean `@[simp]` read/write lemmas.
2. `triTargetWidth`, `triScratchWidth`, `mkTriState` + 8 `@[simp]` accessors + `triState_ext`.
3. `triStep1Perm` + `triStep1_cleanSim`.
4. Full 7-step `triSymmUnitary`, `triSymmDyn`, `triSymmInvDyn`, `star_triSymmUnitary`,
   `count_T` (`≤ 4*nF + 8*nS + triDecodeTCost (thcBNu M) nS + 16*bS + 8`), `count_TOFF = 0`,
   `triSymmDyn_cleanSim`, `triSymmInvDyn_cleanSim`.
5. `triSymmUnitary_apply_good`: exact superposition for both `i < N` and `N ≤ i < N + tri M`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: `liftPerm` & Clean Register Helpers -/

/-- Lift a permutation on `k` bits along an injective register `r : QRegister k m`. -/
noncomputable def liftPerm {k m : ℕ} (r : QRegister k m) (p : Equiv.Perm (BitAssignment k)) :
    Equiv.Perm (BitAssignment m) where
  toFun γ := writeReg γ r (p fun j ↦ γ (r j))
  invFun γ := writeReg γ r (p.symm fun j ↦ γ (r j))
  left_inv γ := funext fun q ↦ by
    dsimp only
    by_cases hq : q ∈ Set.range r.wires
    · rcases hq with ⟨i, rfl⟩
      rw [writeReg_apply_reg]
      have hfn : (fun j ↦ writeReg γ r (p fun x ↦ γ (r x)) (r j)) = p fun x ↦ γ (r x) :=
        funext fun j ↦ writeReg_apply_reg γ r _ j
      rw [hfn, Equiv.symm_apply_apply]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hq, writeReg_apply_of_not_mem _ _ _ _ hq]
  right_inv γ := funext fun q ↦ by
    dsimp only
    by_cases hq : q ∈ Set.range r.wires
    · rcases hq with ⟨i, rfl⟩
      rw [writeReg_apply_reg]
      have hfn : (fun j ↦ writeReg γ r (p.symm fun x ↦ γ (r x)) (r j)) = p.symm fun x ↦ γ (r x) :=
        funext fun j ↦ writeReg_apply_reg γ r _ j
      rw [hfn, Equiv.apply_symm_apply]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hq, writeReg_apply_of_not_mem _ _ _ _ hq]

@[simp] theorem liftPerm_apply_reg {k m : ℕ} (r : QRegister k m) (p : Equiv.Perm (BitAssignment k))
    (γ : BitAssignment m) (i : Fin k) :
    liftPerm r p γ (r i) = p (fun j ↦ γ (r j)) i :=
  writeReg_apply_reg γ r _ i

theorem liftPerm_apply_not_mem {k m : ℕ} (r : QRegister k m) (p : Equiv.Perm (BitAssignment k))
    (γ : BitAssignment m) (q : Wire m) (hq : q ∉ Set.range r.wires) :
    liftPerm r p γ q = γ q :=
  writeReg_apply_of_not_mem γ r _ q hq

theorem liftPerm_symm {k m : ℕ} (r : QRegister k m) (p : Equiv.Perm (BitAssignment k)) :
    (liftPerm r p).symm = liftPerm r p.symm := rfl

private theorem bpu_ket_ts {k : ℕ} (p : Equiv.Perm (BitAssignment k)) (γ : BitAssignment k) :
    (bitPermUnitary p).1 *ᵥ ket γ = ket (p γ) := by
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) p γ
  rw [QRegister.whole_embedUnitary] at h
  exact h.trans (congrArg ket (funext fun i ↦ writeReg_apply_reg γ (QRegister.whole k) (p γ) i))

private theorem bpu_mul_ts {k : ℕ} (p q : Equiv.Perm (BitAssignment k)) :
    bitPermUnitary p * bitPermUnitary q = bitPermUnitary (p * q) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, bpu_ket_ts, bpu_ket_ts, bpu_ket_ts]; rfl

private theorem bpu_one_ts {k : ℕ} : bitPermUnitary (1 : Equiv.Perm (BitAssignment k)) = 1 := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [bpu_ket_ts, OneMemClass.coe_one, Matrix.one_mulVec]; rfl

private theorem bpu_star_ts {k : ℕ} (p : Equiv.Perm (BitAssignment k)) :
    star (bitPermUnitary p) = bitPermUnitary p.symm := by
  have hmul : bitPermUnitary p.symm * bitPermUnitary p = 1 := by
    rw [bpu_mul_ts]; convert bpu_one_ts (k := k) using 1
    exact congrArg bitPermUnitary (Equiv.ext fun γ ↦ p.symm_apply_apply γ)
  have h2 : bitPermUnitary p * star (bitPermUnitary p) = 1 :=
    Subtype.ext (by simp [Matrix.star_eq_conjTranspose])
  calc star (bitPermUnitary p)
      = (bitPermUnitary p.symm * bitPermUnitary p) * star (bitPermUnitary p) := by rw [hmul, one_mul]
    _ = bitPermUnitary p.symm * (bitPermUnitary p * star (bitPermUnitary p)) := mul_assoc ..
    _ = bitPermUnitary p.symm := by rw [h2, mul_one]

theorem embedUnitary_bpu_eq_liftPerm {k m : ℕ} (r : QRegister k m)
    (p : Equiv.Perm (BitAssignment k)) :
    r.embedUnitary (bitPermUnitary p) = bitPermUnitary (liftPerm r p) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [embedUnitary_bitPermUnitary_mulVec_ket, bpu_ket_ts]; rfl

theorem bitsVal_nat_testBit {w x : ℕ} (hx : x < 2 ^ w) :
    bitsVal (fun i : Fin w ↦ ((x.testBit i.val).toNat : ZMod 2)) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < w
  · rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod _ ⟨k, hk⟩]
    cases h : x.testBit k <;> simp [h, ZMod.val_one]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem bitsVal_eq_zero_iff {w : ℕ} (f : Fin w → ZMod 2) :
    bitsVal f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    have ht : (bitsVal f).testBit i.val = false := by rw [h, Nat.zero_testBit]
    rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod f i] at ht
    rcases bit_cases (f i) with hf | hf
    · exact hf
    · rw [hf, ZMod.val_one] at ht; simp at ht
  · intro h; rw [show f = fun _ ↦ 0 from funext h]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < w
    · rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod _ ⟨k, hk⟩]; simp
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.zero_testBit]

theorem bitsVal_testBit_eq_nat {w : ℕ} (f : Fin w → ZMod 2) (i : Fin w) :
    (((bitsVal f).testBit i.val).toNat : ZMod 2) = f i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod f i]
  rcases bit_cases (f i) with h | h
  · rw [h]; simp
  · rw [h, ZMod.val_one]; simp

/-! ## Section 2: `triTargetWidth`, `triScratchWidth`, `mkTriState` -/

/-- Target width of `triSymmDyn`:
`rIdx(nF) ⊕ rIs2(1) ⊕ rMu(bS) ⊕ rNu(bS) ⊕ rRem(nS) ⊕ rSig(1) ⊕ rTau(1) ⊕ rSw(1)`. -/
def triTargetWidth (nF bS nS : ℕ) : ℕ := nF + 1 + bS + bS + nS + 3

/-- Scratch width of `triSymmDyn`: `max (3*nS) (max (2*nF) (2*bS + 1))`. -/
def triScratchWidth (nF bS nS : ℕ) : ℕ := max (3 * nS) (max (2 * nF) (2 * bS + 1))

def triRegIdx (nF bS nS : ℕ) : QRegister nF (triTargetWidth nF bS nS) :=
  QRegister.block 0 nF (by unfold triTargetWidth; omega)

def triIdxIs2 (nF bS nS : ℕ) : Wire (triTargetWidth nF bS nS) :=
  ⟨nF, by unfold triTargetWidth; omega⟩

def triRegMu (nF bS nS : ℕ) : QRegister bS (triTargetWidth nF bS nS) :=
  QRegister.block (nF + 1) bS (by unfold triTargetWidth; omega)

def triRegNu (nF bS nS : ℕ) : QRegister bS (triTargetWidth nF bS nS) :=
  QRegister.block (nF + 1 + bS) bS (by unfold triTargetWidth; omega)

def triRegRem (nF bS nS : ℕ) : QRegister nS (triTargetWidth nF bS nS) :=
  QRegister.block (nF + 1 + bS + bS) nS (by unfold triTargetWidth; omega)

def triIdxSig (nF bS nS : ℕ) : Wire (triTargetWidth nF bS nS) :=
  ⟨nF + 1 + bS + bS + nS, by unfold triTargetWidth; omega⟩

def triIdxTau (nF bS nS : ℕ) : Wire (triTargetWidth nF bS nS) :=
  ⟨nF + 1 + bS + bS + nS + 1, by unfold triTargetWidth; omega⟩

def triIdxSw (nF bS nS : ℕ) : Wire (triTargetWidth nF bS nS) :=
  ⟨nF + 1 + bS + bS + nS + 2, by unfold triTargetWidth; omega⟩

@[simp] theorem val_triRegIdx (nF bS nS : ℕ) (j : Fin nF) :
    (triRegIdx nF bS nS j).val = j.val := by simp [triRegIdx, QRegister.block]

@[simp] theorem val_triIdxIs2 (nF bS nS : ℕ) :
    (triIdxIs2 nF bS nS).val = nF := rfl

@[simp] theorem val_triRegMu (nF bS nS : ℕ) (j : Fin bS) :
    (triRegMu nF bS nS j).val = nF + 1 + j.val := by simp [triRegMu, QRegister.block]

@[simp] theorem val_triRegNu (nF bS nS : ℕ) (j : Fin bS) :
    (triRegNu nF bS nS j).val = nF + 1 + bS + j.val := by simp [triRegNu, QRegister.block]

@[simp] theorem val_triRegRem (nF bS nS : ℕ) (j : Fin nS) :
    (triRegRem nF bS nS j).val = nF + 1 + bS + bS + j.val := by simp [triRegRem, QRegister.block]

@[simp] theorem val_triIdxSig (nF bS nS : ℕ) :
    (triIdxSig nF bS nS).val = nF + 1 + bS + bS + nS := rfl

@[simp] theorem val_triIdxTau (nF bS nS : ℕ) :
    (triIdxTau nF bS nS).val = nF + 1 + bS + bS + nS + 1 := rfl

@[simp] theorem val_triIdxSw (nF bS nS : ℕ) :
    (triIdxSw nF bS nS).val = nF + 1 + bS + bS + nS + 2 := rfl

def mkTriState (nF bS nS : ℕ) (idx : ℕ) (is2 : ZMod 2) (mu nu rem : ℕ)
    (sig tau sw : ZMod 2) : BitAssignment (triTargetWidth nF bS nS) :=
  fun q ↦
    if q.val < nF then ((idx.testBit q.val).toNat : ZMod 2)
    else if q.val = nF then is2
    else if q.val < nF + 1 + bS then ((mu.testBit (q.val - (nF + 1))).toNat : ZMod 2)
    else if q.val < nF + 1 + bS + bS then ((nu.testBit (q.val - (nF + 1 + bS))).toNat : ZMod 2)
    else if q.val < nF + 1 + bS + bS + nS then ((rem.testBit (q.val - (nF + 1 + bS + bS))).toNat : ZMod 2)
    else if q.val = nF + 1 + bS + bS + nS then sig
    else if q.val = nF + 1 + bS + bS + nS + 1 then tau
    else sw

@[simp] theorem mkTriState_idx (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) (j : Fin nF) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triRegIdx nF bS nS j) =
      ((idx.testBit j.val).toNat : ZMod 2) := by
  have hv : (triRegIdx nF bS nS j).val = j.val := by simp [triRegIdx, QRegister.block]
  unfold mkTriState; rw [hv, ite_eq_left j.isLt]

@[simp] theorem mkTriState_is2 (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triIdxIs2 nF bS nS) = is2 := by
  unfold mkTriState triIdxIs2; dsimp only; simp

@[simp] theorem mkTriState_mu (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) (j : Fin bS) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triRegMu nF bS nS j) =
      ((mu.testBit j.val).toNat : ZMod 2) := by
  have hv : (triRegMu nF bS nS j).val = nF + 1 + j.val := by simp [triRegMu, QRegister.block]
  have hj := j.isLt
  unfold mkTriState; rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 3; omega

@[simp] theorem mkTriState_nu (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) (j : Fin bS) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triRegNu nF bS nS j) =
      ((nu.testBit j.val).toNat : ZMod 2) := by
  have hv : (triRegNu nF bS nS j).val = nF + 1 + bS + j.val := by simp [triRegNu, QRegister.block]
  have hj := j.isLt
  unfold mkTriState; rw [hv, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 3; omega

@[simp] theorem mkTriState_rem (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) (j : Fin nS) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triRegRem nF bS nS j) =
      ((rem.testBit j.val).toNat : ZMod 2) := by
  have hv : (triRegRem nF bS nS j).val = nF + 1 + bS + bS + j.val := by simp [triRegRem, QRegister.block]
  have hj := j.isLt
  unfold mkTriState; rw [hv, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 3; omega

@[simp] theorem mkTriState_sig (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triIdxSig nF bS nS) = sig := by
  unfold mkTriState triIdxSig; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

@[simp] theorem mkTriState_tau (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triIdxTau nF bS nS) = tau := by
  unfold mkTriState triIdxTau; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

@[simp] theorem mkTriState_sw (nF bS nS idx mu nu rem : ℕ) (is2 sig tau sw : ZMod 2) :
    mkTriState nF bS nS idx is2 mu nu rem sig tau sw (triIdxSw nF bS nS) = sw := by
  unfold mkTriState triIdxSw; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem triState_ext {nF bS nS : ℕ} {α β : BitAssignment (triTargetWidth nF bS nS)}
    (hidx : ∀ j, α (triRegIdx nF bS nS j) = β (triRegIdx nF bS nS j))
    (his2 : α (triIdxIs2 nF bS nS) = β (triIdxIs2 nF bS nS))
    (hmu : ∀ j, α (triRegMu nF bS nS j) = β (triRegMu nF bS nS j))
    (hnu : ∀ j, α (triRegNu nF bS nS j) = β (triRegNu nF bS nS j))
    (hrem : ∀ j, α (triRegRem nF bS nS j) = β (triRegRem nF bS nS j))
    (hsig : α (triIdxSig nF bS nS) = β (triIdxSig nF bS nS))
    (htau : α (triIdxTau nF bS nS) = β (triIdxTau nF bS nS))
    (hsw : α (triIdxSw nF bS nS) = β (triIdxSw nF bS nS)) : α = β := by
  funext q
  have hlt : q.val < nF + 1 + bS + bS + nS + 3 := q.isLt
  by_cases h1 : q.val < nF
  · exact hidx ⟨q.val, h1⟩ |> fun h ↦ by
      have : triRegIdx nF bS nS ⟨q.val, h1⟩ = q := Fin.ext (by simp [triRegIdx, QRegister.block])
      simpa [this] using h
  · by_cases h2 : q.val = nF
    · have : triIdxIs2 nF bS nS = q := Fin.ext h2.symm
      simpa [this] using his2
    · by_cases h3 : q.val < nF + 1 + bS
      · have h := hmu ⟨q.val - (nF + 1), by omega⟩
        have : triRegMu nF bS nS ⟨q.val - (nF + 1), by omega⟩ = q :=
          Fin.ext (by simp [triRegMu, QRegister.block]; omega)
        simpa [this] using h
      · by_cases h4 : q.val < nF + 1 + bS + bS
        · have h := hnu ⟨q.val - (nF + 1 + bS), by omega⟩
          have : triRegNu nF bS nS ⟨q.val - (nF + 1 + bS), by omega⟩ = q :=
            Fin.ext (by simp [triRegNu, QRegister.block]; omega)
          simpa [this] using h
        · by_cases h5 : q.val < nF + 1 + bS + bS + nS
          · have h := hrem ⟨q.val - (nF + 1 + bS + bS), by omega⟩
            have : triRegRem nF bS nS ⟨q.val - (nF + 1 + bS + bS), by omega⟩ = q :=
              Fin.ext (by simp [triRegRem, QRegister.block]; omega)
            simpa [this] using h
          · by_cases h6 : q.val = nF + 1 + bS + bS + nS
            · have : triIdxSig nF bS nS = q := Fin.ext h6.symm
              simpa [this] using hsig
            · by_cases h7 : q.val = nF + 1 + bS + bS + nS + 1
              · have : triIdxTau nF bS nS = q := Fin.ext h7.symm
                simpa [this] using htau
              · have h8 : q.val = nF + 1 + bS + bS + nS + 2 := by omega
                have : triIdxSw nF bS nS = q := Fin.ext h8.symm
                simpa [this] using hsw

/-! ## Section 3: `triStep1Perm` & `triStep1_cleanSim` -/

/-- Exact permutation for `triStep1`: flips `flag` iff `N ≤ bitsVal rIdx` (when `N < 2^nF`). -/
def triStep1Fn (nF N : ℕ) (γ : BitAssignment (nF + 1)) : BitAssignment (nF + 1) :=
  fun q ↦ if q.val = nF then γ q + if N ≤ bitsVal (fun i : Fin nF ↦ γ (Fin.castAdd 1 i)) then 1 else 0
          else γ q

theorem triStep1Fn_invol (nF N : ℕ) (γ : BitAssignment (nF + 1)) :
    triStep1Fn nF N (triStep1Fn nF N γ) = γ := by
  funext q
  have hl : (fun i : Fin nF ↦ triStep1Fn nF N γ (Fin.castAdd 1 i)) =
      fun i : Fin nF ↦ γ (Fin.castAdd 1 i) :=
    funext fun i ↦ by
      unfold triStep1Fn
      exact ite_eq_right (by simp [Fin.val_castAdd]; exact Nat.ne_of_lt i.isLt)
  change (if q.val = nF then triStep1Fn nF N γ q +
      if N ≤ bitsVal (fun i : Fin nF ↦ triStep1Fn nF N γ (Fin.castAdd 1 i)) then 1 else 0
    else triStep1Fn nF N γ q) = γ q
  rw [hl]
  by_cases hq : q.val = nF
  · rw [ite_eq_left hq]
    unfold triStep1Fn; rw [ite_eq_left hq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [ite_eq_right hq]
    unfold triStep1Fn; rw [ite_eq_right hq]

def triStep1Perm (nF N : ℕ) : Equiv.Perm (BitAssignment (nF + 1)) :=
  if N < 2 ^ nF then ⟨triStep1Fn nF N, triStep1Fn nF N, triStep1Fn_invol nF N, triStep1Fn_invol nF N⟩
  else 1

theorem triStep1Perm_apply_of_lt {nF N : ℕ} (hlt : N < 2 ^ nF) (γ : BitAssignment (nF + 1)) :
    triStep1Perm nF N γ = triStep1Fn nF N γ := by
  unfold triStep1Perm; rw [ite_eq_left hlt]; rfl

theorem triStep1Perm_invol (nF N : ℕ) (γ : BitAssignment (nF + 1)) :
    triStep1Perm nF N (triStep1Perm nF N γ) = γ := by
  by_cases h : N < 2 ^ nF
  · rw [triStep1Perm_apply_of_lt h, triStep1Perm_apply_of_lt h, triStep1Fn_invol]
  · unfold triStep1Perm; rw [ite_eq_right h]; rfl

theorem triStep1Perm_symm (nF N : ℕ) : (triStep1Perm nF N).symm = triStep1Perm nF N :=
  Equiv.ext fun γ ↦ (triStep1Perm nF N).symm_apply_eq.mpr (triStep1Perm_invol nF N γ).symm

theorem triStep1_cleanSim {Var : Type} [DecidableEq Var] {nF n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdx : QRegister nF n) (rIs2 : Wire n) (rConstF rAncF : QRegister nF n)
    (hic : rIdx.DisjointWires rConstF) (hia : rIdx.DisjointWires rAncF)
    (hii : rIdx.DisjointWires (QRegister.singleton rIs2))
    (hca : rConstF.DisjointWires rAncF)
    (hci : rConstF.DisjointWires (QRegister.singleton rIs2))
    (hai : rAncF.DisjointWires (QRegister.singleton rIs2)) :
    CleanSim (rIdx.concat (QRegister.singleton rIs2) hii)
      (rConstF.concat rAncF hca)
      (bitPermUnitary (triStep1Perm nF N))
      (triStep1 (Var := Var) v N inv rIdx rIs2 rConstF rAncF hic hia hii hca hci hai) := by
  let rAF := rIdx.concat (QRegister.singleton rIs2) hii
  have h_af_s : rAF.DisjointWires (rConstF.concat rAncF hca) :=
    disjoint_concat_right hca (disjoint_concat_left hii hic hci.symm)
      (disjoint_concat_left hii hia hai.symm)
  unfold triStep1
  by_cases hlt : N < 2 ^ nF
  · simp only [hlt, ↓reduceIte]
    let pXfn (γ : BitAssignment (nF + 1)) : BitAssignment (nF + 1) :=
      fun q ↦ if q.val = nF then γ q + 1 else γ q
    have hXinv : ∀ γ, pXfn (pXfn γ) = γ := fun γ ↦ funext fun q ↦ by
      dsimp only [pXfn]; by_cases hq : q.val = nF
      · rw [ite_eq_left hq, ite_eq_left hq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [ite_eq_right hq, ite_eq_right hq]
    let pX : Equiv.Perm (BitAssignment (nF + 1)) := ⟨pXfn, pXfn, hXinv, hXinv⟩
    let pCfn (γ : BitAssignment (nF + 1)) : BitAssignment (nF + 1) :=
      fun q ↦ if q.val = nF then γ q + if bitsVal (fun i : Fin nF ↦ γ (Fin.castAdd 1 i)) < N then 1 else 0
              else γ q
    have hCinv : ∀ γ, pCfn (pCfn γ) = γ := fun γ ↦ funext fun q ↦ by
      have hl : (fun i : Fin nF ↦ pCfn γ (Fin.castAdd 1 i)) = fun i : Fin nF ↦ γ (Fin.castAdd 1 i) :=
        funext fun i ↦ by
          dsimp only [pCfn]
          exact ite_eq_right (by simp [Fin.val_castAdd]; exact Nat.ne_of_lt i.isLt)
      dsimp only [pCfn]
      by_cases hq : q.val = nF
      · rw [ite_eq_left hq, ite_eq_left hq, hl, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [ite_eq_right hq, ite_eq_right hq]
    let pCmp : Equiv.Perm (BitAssignment (nF + 1)) := ⟨pCfn, pCfn, hCinv, hCinv⟩
    have hX_cs : CleanSim rAF (rConstF.concat rAncF hca) (bitPermUnitary pX)
        (.circuit (Var := Var) (Circuit.X rIs2)) := by
      refine CleanSim.ofCircuit_eq rAF (rConstF.concat rAncF hca) h_af_s _ _ (matrix_ext_ket fun β ↦ ?_)
      rw [ket_X, embedUnitary_bitPermUnitary_mulVec_ket]
      congr 1; funext q
      by_cases hq : q = rIs2
      · rw [hq]
        have hf : rIs2 = rAF (Fin.natAdd nF (0 : Fin 1)) :=
          (QRegister.concat_apply_right rIdx (QRegister.singleton rIs2) hii (0 : Fin 1)).symm
        rw [hf, writeReg_apply_reg]
        change Function.update β (rAF (Fin.natAdd nF (0 : Fin 1))) _ (rAF (Fin.natAdd nF (0 : Fin 1))) =
          pXfn (fun i ↦ β (rAF i)) (Fin.natAdd nF (0 : Fin 1))
        dsimp only [pXfn]; rw [ite_eq_left (by simp [Fin.val_natAdd]), Function.update_self]
      · rw [Function.update_of_ne hq]
        by_cases hr : q ∈ Set.range rAF.wires
        · rcases hr with ⟨idx, rfl⟩
          rw [writeReg_apply_reg]
          change β (rAF idx) = pXfn (fun i ↦ β (rAF i)) idx
          dsimp only [pXfn]
          have hne : idx.val ≠ nF := fun heq ↦ hq <| by
            have : idx = Fin.natAdd nF (0 : Fin 1) := Fin.ext (by simp [Fin.val_natAdd, heq])
            rw [this, QRegister.concat_apply_right]; rfl
          rw [ite_eq_right hne]
        · rw [writeReg_apply_of_not_mem _ _ _ _ hr]
    have hCmp_eq : cmpLtConstUnitary nF N = bitPermUnitary pCmp := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [bpu_ket_ts]
      unfold cmpLtConstUnitary; rw [bpu_ket_ts]; congr 1; funext q
      change Function.update γ (Fin.natAdd nF 0)
          (γ (Fin.natAdd nF 0) + if bitsVal (fun i : Fin nF ↦ γ (Fin.castAdd 1 i)) < N % 2 ^ nF then 1 else 0) q =
        pCfn γ q
      rw [Nat.mod_eq_of_lt hlt]; dsimp only [pCfn]
      by_cases hq : q.val = nF
      · have hqf : q = Fin.natAdd nF (0 : Fin 1) := Fin.ext (by simp [Fin.val_natAdd, hq])
        rw [hqf, Function.update_self]; simp [Fin.val_natAdd]
      · have hne : q ≠ Fin.natAdd nF (0 : Fin 1) := fun heq ↦ hq (by rw [heq]; simp [Fin.val_natAdd])
        rw [Function.update_of_ne hne, ite_eq_right hq]
    have hCmp_cs : CleanSim rAF (rConstF.concat rAncF hca) (bitPermUnitary pCmp)
        (cmpLtConstDyn (Var := Var) v N rIdx rConstF rAncF rIs2 hic hia hii hca hci hai) := by
      rw [← hCmp_eq]; exact cmpLtConstDyn_cleanSim v N rIdx rConstF rAncF rIs2 hic hia hii hca hci hai
    have h_eq1 : pCmp * pX = triStep1Perm nF N := Equiv.ext fun γ ↦ funext fun q ↦ by
      rw [Equiv.Perm.mul_apply, triStep1Perm_apply_of_lt hlt]
      change pCfn (pXfn γ) q = triStep1Fn nF N γ q
      have hl : (fun i : Fin nF ↦ pXfn γ (Fin.castAdd 1 i)) = fun i : Fin nF ↦ γ (Fin.castAdd 1 i) :=
        funext fun i ↦ by
          dsimp only [pXfn]
          exact ite_eq_right (by simp [Fin.val_castAdd]; exact Nat.ne_of_lt i.isLt)
      dsimp only [pCfn, pXfn, triStep1Fn]
      by_cases hq : q.val = nF
      · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq, hl]
        by_cases hb : N ≤ bitsVal (fun i : Fin nF ↦ γ (Fin.castAdd 1 i))
        · rw [ite_eq_right (by omega), ite_eq_left hb, add_zero]
        · rw [ite_eq_left (by omega), ite_eq_right hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq]
    have h_eq2 : pX * pCmp = triStep1Perm nF N := Equiv.ext fun γ ↦ funext fun q ↦ by
      rw [Equiv.Perm.mul_apply, triStep1Perm_apply_of_lt hlt]
      change pXfn (pCfn γ) q = triStep1Fn nF N γ q
      dsimp only [pXfn, pCfn, triStep1Fn]
      by_cases hq : q.val = nF
      · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq]
        by_cases hb : N ≤ bitsVal (fun i : Fin nF ↦ γ (Fin.castAdd 1 i))
        · rw [ite_eq_right (by omega), ite_eq_left hb, add_zero]
        · rw [ite_eq_left (by omega), ite_eq_right hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq]
    cases inv
    · have hs := CleanSim.seq h_af_s hX_cs hCmp_cs
      rwa [bpu_mul_ts, h_eq1] at hs
    · have hs := CleanSim.seq h_af_s hCmp_cs hX_cs
      rwa [bpu_mul_ts, h_eq2] at hs
  · simp only [hlt, ↓reduceIte, triStep1Perm]
    change CleanSim rAF (rConstF.concat rAncF hca) (bitPermUnitary (1 : Equiv.Perm (BitAssignment (nF + 1)))) .identity
    rw [bpu_one_ts]; exact CleanSim.identity rAF (rConstF.concat rAncF hca) h_af_s

/-! ## Section 4: Composed 7-Step `triSymmUnitary`, `triSymmDyn`, `triSymmInvDyn` -/

@[simp] private theorem sliceReg_apply {a n : ℕ} (r : QRegister a n) (off len : ℕ)
    (h : off + len ≤ a) (i : Fin len) :
    sliceReg r off len h i = r ⟨off + i.val, by omega⟩ := rfl

/-- Exact target embedding for Step 1 (`rIdx(nF) ⊕ rIs2(1)`). -/
def triEmb1 (nF bS nS : ℕ) : QRegister (nF + 1) (triTargetWidth nF bS nS) :=
  (triRegIdx nF bS nS).concat (QRegister.singleton (triIdxIs2 nF bS nS)) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val heq
    simp only [val_triRegIdx, QRegister.singleton_apply, val_triIdxIs2] at hv
    have := i.isLt; omega

/-- Exact target embedding for Step 2 (`rIdx[0..nS) ⊕ rRem(nS)`). -/
def triEmb2 (nF bS nS : ℕ) (hnS : nS ≤ nF) : QRegister (nS + nS) (triTargetWidth nF bS nS) :=
  (sliceReg (triRegIdx nF bS nS) 0 nS (by omega)).concat (triRegRem nF bS nS) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val heq
    simp only [sliceReg_apply, val_triRegIdx, val_triRegRem] at hv
    have := i.isLt; omega

/-- Exact target embedding for Step 3 (`rRem(nS) ⊕ rNu[0..bN)`). -/
def triEmb3 (nF bS nS bN : ℕ) (hbN : bN ≤ bS) : QRegister (nS + bN) (triTargetWidth nF bS nS) :=
  (triRegRem nF bS nS).concat (sliceReg (triRegNu nF bS nS) 0 bN (by omega)) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val heq
    simp only [sliceReg_apply, val_triRegRem, val_triRegNu] at hv
    have := j.isLt; omega

/-- Exact target embedding for Step 4a (`rIs2 ⊕ rRem[0..bN) ⊕ rMu[0..bN)`). -/
def triEmb4a (nF bS nS bN : ℕ) (hbN_S : bN ≤ nS) (hbN_B : bN ≤ bS) :
    QRegister (1 + (bN + bN)) (triTargetWidth nF bS nS) :=
  (QRegister.singleton (triIdxIs2 nF bS nS)).concat
    ((sliceReg (triRegRem nF bS nS) 0 bN (by omega)).concat
     (sliceReg (triRegMu nF bS nS) 0 bN (by omega)) <| by
       rw [QRegister.disjoint_iff]; intro i j heq
       have hv := congrArg Fin.val heq
       simp only [sliceReg_apply, val_triRegRem, val_triRegMu] at hv
       have := j.isLt; omega) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) j heq
    · have hv := congrArg Fin.val ha
      rw [QRegister.concat_apply_left, QRegister.singleton_apply] at hv
      simp only [val_triIdxIs2, sliceReg_apply, val_triRegRem] at hv; omega
    · have hv := congrArg Fin.val hb
      rw [QRegister.concat_apply_right, QRegister.singleton_apply] at hv
      simp only [val_triIdxIs2, sliceReg_apply, val_triRegMu] at hv; omega

/-- Exact target embedding for Step 4b (`rIs2 ⊕ rIdx[0..m) ⊕ rMu[0..m)`). -/
def triEmb4b (nF bS nS : ℕ) :
    let m := min nF bS
    QRegister (1 + (m + m)) (triTargetWidth nF bS nS) :=
  let m := min nF bS
  (QRegister.singleton (triIdxIs2 nF bS nS)).concat
    ((sliceReg (triRegIdx nF bS nS) 0 m (by omega)).concat
     (sliceReg (triRegMu nF bS nS) 0 m (by omega)) <| by
       rw [QRegister.disjoint_iff]; intro i j heq
       have hv := congrArg Fin.val heq
       simp only [sliceReg_apply, val_triRegIdx, val_triRegMu] at hv
       have := i.isLt; omega) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) j heq
    · have hv := congrArg Fin.val ha
      rw [QRegister.concat_apply_left, QRegister.singleton_apply] at hv
      simp only [val_triIdxIs2, sliceReg_apply, val_triRegIdx] at hv
      have := a.isLt; omega
    · have hv := congrArg Fin.val hb
      rw [QRegister.concat_apply_right, QRegister.singleton_apply] at hv
      simp only [val_triIdxIs2, sliceReg_apply, val_triRegMu] at hv; omega

/-- Exact target embedding for Step 5–6 (`rIs2 ⊕ rMu(bS) ⊕ rNu(bS)`). -/
def triEmb56 (nF bS nS : ℕ) : QRegister (1 + (bS + bS)) (triTargetWidth nF bS nS) :=
  (QRegister.singleton (triIdxIs2 nF bS nS)).concat
    ((triRegMu nF bS nS).concat (triRegNu nF bS nS) <| by
       rw [QRegister.disjoint_iff]; intro i j heq
       have hv := congrArg Fin.val heq
       simp only [val_triRegMu, val_triRegNu] at hv
       have := i.isLt; omega) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) j heq
    · have hv := congrArg Fin.val ha
      rw [QRegister.concat_apply_left, QRegister.singleton_apply] at hv
      simp only [val_triIdxIs2, val_triRegMu] at hv; omega
    · have hv := congrArg Fin.val hb
      rw [QRegister.concat_apply_right, QRegister.singleton_apply] at hv
      simp only [val_triIdxIs2, val_triRegNu] at hv; omega

/-- Helper: `thcBNu M ≤ thcBSel N M` (since `M ≤ N + M`). -/
theorem thcBNu_le_thcBSel (N M : ℕ) : thcBNu M ≤ thcBSel N M := by
  unfold thcBNu thcBSel thcKSel; exact Nat.clog_mono_right 2 (by omega)

/-- Exact target embedding for Step 7 (`(rIs2 ⊕ rMu ⊕ rNu) ⊕ (rSig ⊕ rTau ⊕ rSw)`). -/
def triEmb7 (nF bS nS : ℕ) : QRegister ((1 + (bS + bS)) + 3) (triTargetWidth nF bS nS) :=
  let rSTW : QRegister (1 + (1 + 1)) (triTargetWidth nF bS nS) :=
    (QRegister.singleton (triIdxSig nF bS nS)).concat
      ((QRegister.singleton (triIdxTau nF bS nS)).concat
       (QRegister.singleton (triIdxSw nF bS nS)) <| QRegister.singleton_disjoint (by
         intro h; have := congrArg Fin.val h; simp only [val_triIdxTau, val_triIdxSw] at this; omega)) <|
      disjoint_concat_right _
        (QRegister.singleton_disjoint fun h ↦ by have := congrArg Fin.val h; simp only [val_triIdxSig, val_triIdxTau] at this; omega)
        (QRegister.singleton_disjoint fun h ↦ by have := congrArg Fin.val h; simp only [val_triIdxSig, val_triIdxSw] at this; omega)
  (triEmb56 nF bS nS).concat (regEqCast rSTW (by omega)) <| by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hi_lt : (triEmb56 nF bS nS i).val < nF + 1 + bS + bS := by
      refine Fin.addCases (fun a ↦ ?_) (Fin.addCases (fun b ↦ ?_) (fun c ↦ ?_)) i
      · cases Subsingleton.elim a 0
        unfold triEmb56; rw [QRegister.concat_apply_left, QRegister.singleton_apply, val_triIdxIs2]; omega
      · unfold triEmb56; rw [QRegister.concat_apply_right, QRegister.concat_apply_left, val_triRegMu]; have := b.isLt; omega
      · unfold triEmb56; rw [QRegister.concat_apply_right, QRegister.concat_apply_right, val_triRegNu]; have := c.isLt; omega
    have hj_ge : nF + 1 + bS + bS + nS ≤ (regEqCast rSTW (by omega) j).val := by
      change nF + 1 + bS + bS + nS ≤ (rSTW ⟨j.val, by omega⟩).val
      fin_cases j
      · dsimp only [rSTW]
        rw [show (⟨0, _⟩ : Fin (1 + (1 + 1))) = Fin.castAdd (1 + 1) (0 : Fin 1) from rfl,
          QRegister.concat_apply_left, QRegister.singleton_apply, val_triIdxSig]
      · dsimp only [rSTW]
        rw [show (⟨1, _⟩ : Fin (1 + (1 + 1))) = Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1)) from rfl,
          QRegister.concat_apply_right, QRegister.concat_apply_left, QRegister.singleton_apply, val_triIdxTau]; omega
      · dsimp only [rSTW]
        rw [show (⟨2, _⟩ : Fin (1 + (1 + 1))) = Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1)) from rfl,
          QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.singleton_apply, val_triIdxSw]; omega
    have hv := congrArg Fin.val heq; omega

/-- Full classical permutation `Steps 1..6` of `triSymmDyn` on `triTargetWidth nF bS nS`. -/
noncomputable def triPerm16 (N M : ℕ) :
    let nF := thcNFlat N M
    let bS := thcBSel N M
    let nS := thcNS M
    Equiv.Perm (BitAssignment (triTargetWidth nF bS nS)) :=
  let nF := thcNFlat N M
  let bS := thcBSel N M
  let nS := thcNS M
  let bN := thcBNu M
  let p1 := liftPerm (triEmb1 nF bS nS) (triStep1Perm nF N)
  let p2 := liftPerm (triEmb2 nF bS nS (thcNS_le_thcNFlat N M)) (triStep2Perm nS N)
  let p3 := liftPerm (triEmb3 nF bS nS bN (thcBNu_le_thcBSel N M))
              (triDecodePerm nS bN (thcTriLowZero_lt_thcNS M))
  let p4a := liftPerm (triEmb4a nF bS nS bN (thcBNu_le_thcNS M) (thcBNu_le_thcBSel N M))
               (triCtrlCopyPerm bN false)
  let p4b := liftPerm (triEmb4b nF bS nS) (triCtrlCopyPerm (min nF bS) true)
  let p56 := liftPerm (triEmb56 nF bS nS) (triStep56Perm bS N)
  p56 * (p4b * (p4a * (p3 * (p2 * p1))))

private theorem triPerm16_apply (N M : ℕ)
    (γ : BitAssignment (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M))) :
    let nF := thcNFlat N M
    let bS := thcBSel N M
    let nS := thcNS M
    let bN := thcBNu M
    let p1 := liftPerm (triEmb1 nF bS nS) (triStep1Perm nF N)
    let p2 := liftPerm (triEmb2 nF bS nS (thcNS_le_thcNFlat N M)) (triStep2Perm nS N)
    let p3 := liftPerm (triEmb3 nF bS nS bN (thcBNu_le_thcBSel N M))
                (triDecodePerm nS bN (thcTriLowZero_lt_thcNS M))
    let p4a := liftPerm (triEmb4a nF bS nS bN (thcBNu_le_thcNS M) (thcBNu_le_thcBSel N M))
                 (triCtrlCopyPerm bN false)
    let p4b := liftPerm (triEmb4b nF bS nS) (triCtrlCopyPerm (min nF bS) true)
    let p56 := liftPerm (triEmb56 nF bS nS) (triStep56Perm bS N)
    triPerm16 N M γ = p56 (p4b (p4a (p3 (p2 (p1 γ))))) := by
  intro nF bS nS bN p1 p2 p3 p4a p4b p56
  change (p56 * (p4b * (p4a * (p3 * (p2 * p1))))) γ = _
  simp only [Equiv.Perm.mul_apply]

/-- Exact unitary of `triSymmDyn` on `triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M)`. -/
noncomputable def triSymmUnitary (N M : ℕ) :
    Unitary (2 ^ triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) :=
  (triEmb7 (thcNFlat N M) (thcBSel N M) (thcNS M)).embedUnitary (triStep7Unitary (thcBSel N M) false) *
    bitPermUnitary (triPerm16 N M)

theorem star_triSymmUnitary (N M : ℕ) :
    star (triSymmUnitary N M) =
      bitPermUnitary (triPerm16 N M).symm *
        (triEmb7 (thcNFlat N M) (thcBSel N M) (thcNS M)).embedUnitary
          (triStep7Unitary (thcBSel N M) true) := by
  unfold triSymmUnitary
  rw [star_mul, bpu_star_ts]
  congr 1
  apply Subtype.ext
  change ((triEmb7 _ _ _).embedMatrix (triStep7Unitary (thcBSel N M) false).1)ᴴ =
    (triEmb7 _ _ _).embedMatrix (triStep7Unitary (thcBSel N M) true).1
  rw [← QRegister.embedMatrix_conjTranspose]
  exact congrArg (triEmb7 _ _ _).embedMatrix
    (congrArg Subtype.val (star_triStep7Unitary (thcBSel N M) false))

/-! ### Complete `triSymmDyn` & `triSymmInvDyn` Dynamic Circuits -/

/-- Compose a register embedding `e : QRegister a b` into `r : QRegister b n`. -/
def compReg {a b n : ℕ} (r : QRegister b n) (e : QRegister a b) : QRegister a n :=
  { wires := e.wires.trans r.wires }

@[simp] theorem compReg_apply {a b n : ℕ} (r : QRegister b n) (e : QRegister a b) (i : Fin a) :
    compReg r e i = r (e i) := rfl

theorem disjoint_comp_reg {a b c n : ℕ} (r : QRegister b n)
    (e1 : QRegister a b) (e2 : QRegister c b) (h : e1.DisjointWires e2) :
    (compReg r e1).DisjointWires (compReg r e2) := by
  rw [QRegister.disjoint_iff]; intro i j heq
  exact h.ne i j (r.wires.injective heq)

theorem disjoint_slice_reg {b n : ℕ} (r : QRegister b n)
    (o1 l1 o2 l2 : ℕ) (h1 : o1 + l1 ≤ b) (h2 : o2 + l2 ≤ b) (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) :
    (sliceReg r o1 l1 h1).DisjointWires (sliceReg r o2 l2 h2) := by
  rw [QRegister.disjoint_iff]; intro i j heq
  have hv := congrArg Fin.val (r.wires.injective heq)
  change o1 + i.val = o2 + j.val at hv
  have := i.isLt; have := j.isLt; omega

theorem disjoint_slice_target_scratch {a b c n : ℕ}
    (rT : QRegister a n) (rS : QRegister b n) (h_t_s : rT.DisjointWires rS)
    (e : QRegister c a) (o l : ℕ) (ho : o + l ≤ b) :
    (compReg rT e).DisjointWires (sliceReg rS o l ho) := by
  rw [QRegister.disjoint_iff]; intro i j heq
  exact h_t_s.ne (e i) ⟨o + j.val, by omega⟩ heq

/-- Complete 7-step `triSymmDyn` (forward when `inv = false`, exact inverse when `inv = true`). -/
def triSymmCore {Var : Type} {n : ℕ} (v : Var) (N M : ℕ) (inv : Bool)
    (hbS : 0 < thcBSel N M)
    (rT : QRegister (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (rS : QRegister (triScratchWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (h_t_s : rT.DisjointWires rS) : DynamicCircuit Var n :=
  let nF := thcNFlat N M
  let bS := thcBSel N M
  let nS := thcNS M
  let bN := thcBNu M
  let mFB := min nF bS
  let qS := triScratchWidth nF bS nS
  let eIdx := triRegIdx nF bS nS
  let eIs2 := triIdxIs2 nF bS nS
  let eMu := triRegMu nF bS nS
  let eNu := triRegNu nF bS nS
  let eRem := triRegRem nF bS nS
  let eSig := triIdxSig nF bS nS
  let eTau := triIdxTau nF bS nS
  let eSw := triIdxSw nF bS nS
  -- Target registers (via `compReg rT`)
  let rIdx := compReg rT eIdx
  let rIs2 := rT eIs2
  let rMu := compReg rT eMu
  let rNu := compReg rT eNu
  let rRem := compReg rT eRem
  let rSig := rT eSig
  let rTau := rT eTau
  let rSw := rT eSw
  let rIdxS := sliceReg rIdx 0 nS (by have := thcNS_le_thcNFlat N M; omega)
  let rNuN := sliceReg rNu 0 bN (by have := thcBNu_le_thcBSel N M; omega)
  let rRemN := sliceReg rRem 0 bN (by have := thcBNu_le_thcNS M; omega)
  let rMuN := sliceReg rMu 0 bN (by have := thcBNu_le_thcBSel N M; omega)
  let rIdxM := sliceReg rIdx 0 mFB (by omega)
  let rMuM := sliceReg rMu 0 mFB (by omega)
  -- Scratch slices inside `rS` (`qS = max (3*nS) (max (2*nF) (2*bS + 1))`)
  let rConstF := sliceReg rS 0 nF (by unfold triScratchWidth; omega)
  let rAncF := sliceReg rS nF nF (by unfold triScratchWidth; omega)
  let rTempS := sliceReg rS 0 nS (by unfold triScratchWidth; omega)
  let rAddAncS := sliceReg rS nS (nS - 1) (by unfold triScratchWidth; omega)
  let rDelta := sliceReg rS 0 nS (by unfold triScratchWidth; omega)
  let rMaskS := sliceReg rS nS nS (by unfold triScratchWidth; omega)
  let rAncS := sliceReg rS (nS + nS) nS (by unfold triScratchWidth; omega)
  let rMaskN := sliceReg rS 0 bN (by have := thcBNu_le_thcNS M; unfold triScratchWidth; omega)
  let rMaskM := sliceReg rS 0 mFB (by unfold triScratchWidth; omega)
  let rTempB := sliceReg rS 0 bS (by unfold triScratchWidth; omega)
  let rAddAncB := sliceReg rS bS (bS - 1) (by unfold triScratchWidth; omega)
  let ancAnd := rS ⟨0, by unfold triScratchWidth; omega⟩
  let anc0 := rS ⟨1, by unfold triScratchWidth; omega⟩
  -- Disjointness helpers
  have hbN_S := thcBNu_le_thcNS M
  have hbN_B := thcBNu_le_thcBSel N M
  have hts_e : ∀ {a : ℕ} (ea : QRegister a (triTargetWidth nF bS nS)) (o l : ℕ)
      (ho : o + l ≤ qS),
      (compReg rT ea).DisjointWires (sliceReg rS o l ho) :=
    fun ea o l ho ↦ disjoint_slice_target_scratch rT rS h_t_s ea o l ho
  have hw_ts : ∀ (w : Wire (triTargetWidth nF bS nS)) (o l : ℕ)
      (ho : o + l ≤ qS),
      (QRegister.singleton (rT w)).DisjointWires (sliceReg rS o l ho) := fun w o l ho ↦ by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hlt : o + j.val < triScratchWidth nF bS nS := by have := j.isLt; omega
    exact h_t_s.ne w ⟨o + j.val, hlt⟩ (by simpa [QRegister.singleton_apply] using heq)
  have ht_ne : ∀ (a b : Wire (triTargetWidth nF bS nS)), a.val ≠ b.val → rT a ≠ rT b :=
    fun a b hab heq ↦ hab (congrArg Fin.val (rT.wires.injective heq))
  have hs_ne : ∀ (a b : Wire qS), a.val ≠ b.val → rS a ≠ rS b :=
    fun a b hab heq ↦ hab (congrArg Fin.val (rS.wires.injective heq))
  have h_w_s : ∀ (w : Wire (triTargetWidth nF bS nS)) (s : Wire qS), rT w ≠ rS s :=
    fun w s ↦ h_t_s.ne w s
  -- Step 1
  let s1 := triStep1 (Var := Var) v N inv rIdx rIs2 rConstF rAncF
    (hts_e eIdx 0 nF _) (hts_e eIdx nF nF _)
    (by rw [QRegister.disjoint_iff]; intro i j heq
        have hv := congrArg Fin.val (rT.wires.injective heq)
        simp only [compReg_apply, eIdx, eIs2, QRegister.singleton_apply, val_triRegIdx, val_triIdxIs2] at hv
        have := i.isLt; omega)
    (disjoint_slice_reg rS 0 nF nF nF _ _ (Or.inl (by omega)))
    (by rw [QRegister.disjoint_iff]; intro i j heq
        exact (hw_ts eIs2 0 nF _).ne j i heq.symm)
    (by rw [QRegister.disjoint_iff]; intro i j heq
        exact (hw_ts eIs2 nF nF _).ne j i heq.symm)
  -- Step 2
  have hnS_F := thcNS_le_thcNFlat N M
  let s2 := triStep2 (Var := Var) v N inv rIdxS rRem rTempS rAddAncS
    (by rw [QRegister.disjoint_iff]; intro i j heq
        have hv := congrArg Fin.val (rT.wires.injective heq)
        simp only [compReg_apply, eIdx, eRem, val_triRegIdx, val_triRegRem] at hv
        have := i.isLt; have := j.isLt; omega)
    (hts_e eRem 0 nS _)
    (disjoint_slice_reg rS 0 nS nS (nS - 1) _ _ (Or.inl (by omega)))
    (hts_e eRem nS (nS - 1) _)
  -- Step 3
  let h_rn_3 : rRem.DisjointWires rNuN := by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [sliceReg_apply, compReg_apply, eRem, eNu, val_triRegRem, val_triRegNu] at hv
    have := i.isLt; have := j.isLt; omega
  let h_nd_3 : rNuN.DisjointWires rDelta := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eNu ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  let h_nm_3 : rNuN.DisjointWires rMaskS := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eNu ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨nS + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  let h_na_3 : rNuN.DisjointWires rAncS := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eNu ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨nS + nS + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  let s3 :=
    if inv then
      triDecodeInvDyn (Var := Var) v (thcTriLowZero_lt_thcNS M) rRem rNuN rDelta rMaskS rAncS
        h_rn_3 (hts_e eRem 0 nS _) (hts_e eRem nS nS _) (hts_e eRem (nS + nS) nS _)
        h_nd_3 h_nm_3 h_na_3
        (disjoint_slice_reg rS 0 nS nS nS _ _ (Or.inl (by omega)))
        (disjoint_slice_reg rS 0 nS (nS + nS) nS _ _ (Or.inl (by omega)))
        (disjoint_slice_reg rS nS nS (nS + nS) nS _ _ (Or.inl (by omega)))
    else
      triDecodeDyn (Var := Var) v (thcTriLowZero_lt_thcNS M) rRem rNuN rDelta rMaskS rAncS
        h_rn_3 (hts_e eRem 0 nS _) (hts_e eRem nS nS _) (hts_e eRem (nS + nS) nS _)
        h_nd_3 h_nm_3 h_na_3
        (disjoint_slice_reg rS 0 nS nS nS _ _ (Or.inl (by omega)))
        (disjoint_slice_reg rS 0 nS (nS + nS) nS _ _ (Or.inl (by omega)))
        (disjoint_slice_reg rS nS nS (nS + nS) nS _ _ (Or.inl (by omega)))
  -- Step 4a
  let s4a := triCtrlCopy (Var := Var) v false rIs2 rRemN rMuN rMaskN
    (by rw [QRegister.disjoint_iff]; intro i j heq
        have hv := congrArg Fin.val (rT.wires.injective heq)
        simp only [QRegister.singleton_apply, sliceReg_apply, compReg_apply, eIs2, eRem,
          val_triIdxIs2, val_triRegRem] at hv; omega)
    (hw_ts eIs2 0 bN _)
    (by rw [QRegister.disjoint_iff]; intro i j heq
        exact h_t_s.ne (eRem ⟨0 + i.val, by have := i.isLt; omega⟩)
          ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq)
    (by rw [QRegister.disjoint_iff]; intro i j heq
        exact (h_t_s.ne (eMu ⟨0 + j.val, by have := j.isLt; omega⟩)
          ⟨0 + i.val, by have := i.isLt; unfold triScratchWidth; omega⟩ heq.symm).elim)
  -- Step 4b
  let s4b := triCtrlCopy (Var := Var) v true rIs2 rIdxM rMuM rMaskM
    (by rw [QRegister.disjoint_iff]; intro i j heq
        have hv := congrArg Fin.val (rT.wires.injective heq)
        simp only [QRegister.singleton_apply, sliceReg_apply, compReg_apply, eIs2, eIdx,
          val_triIdxIs2, val_triRegIdx] at hv; have := j.isLt; omega)
    (hw_ts eIs2 0 mFB _)
    (by rw [QRegister.disjoint_iff]; intro i j heq
        exact h_t_s.ne (eIdx ⟨0 + i.val, by have := i.isLt; omega⟩)
          ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq)
    (by rw [QRegister.disjoint_iff]; intro i j heq
        exact (h_t_s.ne (eMu ⟨0 + j.val, by have := j.isLt; omega⟩)
          ⟨0 + i.val, by have := i.isLt; unfold triScratchWidth; omega⟩ heq.symm).elim)
  -- Step 5–6
  let s56 := triStep56 (Var := Var) v N inv rIs2 rMu rNu rTempB rAddAncB
    (hw_ts eIs2 0 bS _)
    (hts_e eMu 0 bS _) (hts_e eNu 0 bS _)
    (disjoint_slice_reg rS 0 bS bS (bS - 1) _ _ (Or.inl (by omega)))
    (hts_e eMu bS (bS - 1) _) (hts_e eNu bS (bS - 1) _)
  -- Step 7
  let s7 := triStep7 (Var := Var) v inv rMu rNu rIs2 rSig rTau rSw ancAnd anc0
    (ht_ne eIs2 eSw (by simp only [eIs2, eSw, val_triIdxIs2, val_triIdxSw]; omega))
    (h_w_s eIs2 _) (h_w_s eSw _) (hs_ne _ _ (by simp))
    (disjoint_comp_reg rT eMu eNu (by
      rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val heq
      simp only [eMu, eNu, val_triRegMu, val_triRegNu] at hv; have := i.isLt; omega))
    (by rw [QRegister.disjoint_iff]; intro i j heq; exact (h_t_s.ne (eMu j) _ heq.symm).elim)
    (by rw [QRegister.disjoint_iff]; intro i j heq; exact (h_t_s.ne (eNu j) _ heq.symm).elim)
    (by rw [QRegister.disjoint_iff]; intro i j heq; exact h_t_s.ne (eMu i) _ heq)
    (by rw [QRegister.disjoint_iff]; intro i j heq; exact h_t_s.ne (eNu i) _ heq)
    (h_w_s eSig _).symm (h_w_s eTau _).symm
    (ht_ne eSig eTau (by simp only [eSig, eTau, val_triIdxSig, val_triIdxTau]; omega))
    (h_w_s eSig _) (h_w_s eTau _)
  if inv then
    .seq s7 (.seq s56 (.seq s4b (.seq s4a (.seq s3 (.seq s2 s1)))))
  else
    .seq s1 (.seq s2 (.seq s3 (.seq s4a (.seq s4b (.seq s56 s7)))))

theorem count_T_triSymmCore {Var : Type} {n : ℕ} (v : Var) (N M : ℕ) (inv : Bool)
    (hbS : 0 < thcBSel N M)
    (rT : QRegister (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (rS : QRegister (triScratchWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (h_t_s : rT.DisjointWires rS) :
    (triSymmCore (Var := Var) v N M inv hbS rT rS h_t_s).count PrimitiveGate.T ≤
      4 * thcNFlat N M + 8 * thcNS M + triDecodeTCost (thcBNu M) (thcNS M) +
        16 * thcBSel N M + 8 := by
  unfold triSymmCore; dsimp only
  have hbN_S := thcBNu_le_thcNS M
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count]
  · calc _ ≤ 4 * thcNFlat N M + (4 * thcNS M + (triDecodeTCost (thcBNu M) (thcNS M) +
              (4 * thcBNu M + (4 * min (thcNFlat N M) (thcBSel N M) +
                (8 * thcBSel N M + (4 * thcBSel N M + 8)))))) :=
            Nat.add_le_add (count_T_triStep1 ..) (Nat.add_le_add (count_T_triStep2 ..)
              (Nat.add_le_add (le_of_eq (count_T_triDecodeDyn ..))
                (Nat.add_le_add (le_of_eq (count_T_triCtrlCopy ..))
                  (Nat.add_le_add (le_of_eq (count_T_triCtrlCopy ..))
                    (Nat.add_le_add (count_T_triStep56 ..)
                      (le_of_eq (count_T_triStep7 ..)))))))
      _ ≤ _ := by omega
  · calc _ ≤ (4 * thcBSel N M + 8) + (8 * thcBSel N M +
              (4 * min (thcNFlat N M) (thcBSel N M) + (4 * thcBNu M +
                (triDecodeTCost (thcBNu M) (thcNS M) + (4 * thcNS M + 4 * thcNFlat N M))))) :=
            Nat.add_le_add (le_of_eq (count_T_triStep7 ..))
              (Nat.add_le_add (count_T_triStep56 ..)
                (Nat.add_le_add (le_of_eq (count_T_triCtrlCopy ..))
                  (Nat.add_le_add (le_of_eq (count_T_triCtrlCopy ..))
                    (Nat.add_le_add (le_of_eq (count_T_triDecodeInvDyn ..))
                      (Nat.add_le_add (count_T_triStep2 ..)
                        (count_T_triStep1 ..))))))
      _ ≤ _ := by omega

theorem count_TOFF_triSymmCore {Var : Type} {n : ℕ} (v : Var) (N M : ℕ) (inv : Bool)
    (hbS : 0 < thcBSel N M)
    (rT : QRegister (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (rS : QRegister (triScratchWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (h_t_s : rT.DisjointWires rS) :
    (triSymmCore (Var := Var) v N M inv hbS rT rS h_t_s).count PrimitiveGate.TOFF = 0 := by
  unfold triSymmCore; dsimp only
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count,
    count_TOFF_triStep1, count_TOFF_triStep2, count_TOFF_triDecodeDyn, count_TOFF_triDecodeInvDyn,
    count_TOFF_triCtrlCopy, count_TOFF_triStep56, count_TOFF_triStep7, add_zero]

/-! ### Exact `CleanSim` for `triSymmCore` (Forward & Inverse) -/

private theorem liftSub {Var : Type} [DecidableEq Var] {n k1 k2 m1 m2 : ℕ}
    {rT : QRegister k2 n} {rS : QRegister m2 n}
    {rT0 : QRegister k1 n} {rS0 : QRegister m1 n}
    (h_ts : rT.DisjointWires rS)
    (e : QRegister k1 k2)
    {U : Unitary (2 ^ k1)} {P : DynamicCircuit Var n}
    (h : CleanSim rT0 rS0 U P)
    (he : ∀ i, rT0 i = rT (e i))
    (hs : ∀ i, ∃ j, rS0 i = rS j) :
    CleanSim rT rS (e.embedUnitary U) P := by
  have h_t0_s : rT0.DisjointWires rS := by
    rw [QRegister.disjoint_iff]; intro i j; rw [he i]; exact h_ts.ne (e i) j
  exact CleanSim.ofSubTarget e he (CleanSim.ofSubScratch h_t0_s hs h)

private theorem perm_inv_6 {α : Type*} [Group α] (a b c d e f : α)
    (ha : a⁻¹ = a) (hd : d⁻¹ = d) (he : e⁻¹ = e) :
    a * (b⁻¹ * (c⁻¹ * (d * (e * f⁻¹)))) = (f * (e * (d * (c * (b * a)))))⁻¹ := by
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev,
    _root_.mul_inv_rev, _root_.mul_inv_rev, ha, hd, he]
  simp only [mul_assoc]

private theorem bpu_mul_6_fwd {k : ℕ} (a b c d e f : Equiv.Perm (BitAssignment k))
    (u : Unitary (2 ^ k)) :
    ((((((u * bitPermUnitary f) * bitPermUnitary e) * bitPermUnitary d) *
      bitPermUnitary c) * bitPermUnitary b) * bitPermUnitary a) =
    u * bitPermUnitary (f * (e * (d * (c * (b * a))))) := by
  simp only [mul_assoc, bpu_mul_ts]

private theorem bpu_mul_6_inv {k : ℕ} (a b c d e f : Equiv.Perm (BitAssignment k))
    (u : Unitary (2 ^ k)) :
    ((((((bitPermUnitary a * bitPermUnitary b) * bitPermUnitary c) *
      bitPermUnitary d) * bitPermUnitary e) * bitPermUnitary f) * u) =
    bitPermUnitary (a * (b * (c * (d * (e * f))))) * u := by
  simp only [mul_assoc, bpu_mul_ts]

/-- `triSymmCore` realizes `triSymmUnitary` (forward) or `star (triSymmUnitary)` (inverse)
with zero error and clean scratch `rS`! -/
theorem triSymmCore_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) (N M : ℕ)
    (inv : Bool) (hbS : 0 < thcBSel N M)
    (rT : QRegister (triTargetWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (rS : QRegister (triScratchWidth (thcNFlat N M) (thcBSel N M) (thcNS M)) n)
    (h_t_s : rT.DisjointWires rS) :
    CleanSim rT rS
      (if inv then star (triSymmUnitary N M) else triSymmUnitary N M)
      (triSymmCore (Var := Var) v N M inv hbS rT rS h_t_s) := by
  let nF := thcNFlat N M
  let bS := thcBSel N M
  let nS := thcNS M
  let bN := thcBNu M
  let mFB := min nF bS
  let qS := triScratchWidth nF bS nS
  let e1 := triEmb1 nF bS nS
  let e2 := triEmb2 nF bS nS (thcNS_le_thcNFlat N M)
  let e3 := triEmb3 nF bS nS bN (thcBNu_le_thcBSel N M)
  let e4a := triEmb4a nF bS nS bN (thcBNu_le_thcNS M) (thcBNu_le_thcBSel N M)
  let e4b := triEmb4b nF bS nS
  let e56 := triEmb56 nF bS nS
  let e7 := triEmb7 nF bS nS
  let p1 := liftPerm e1 (triStep1Perm nF N)
  let p2 := liftPerm e2 (triStep2Perm nS N)
  let p3 := liftPerm e3 (triDecodePerm nS bN (thcTriLowZero_lt_thcNS M))
  let p4a := liftPerm e4a (triCtrlCopyPerm bN false)
  let p4b := liftPerm e4b (triCtrlCopyPerm mFB true)
  let p56 := liftPerm e56 (triStep56Perm bS N)
  have hs_slice : ∀ {o l : ℕ} (ho : o + l ≤ qS) (i : Fin l), ∃ j : Fin qS, sliceReg rS o l ho i = rS j :=
    fun {_ _} ho i ↦ ⟨⟨_ + i.val, by have := i.isLt; omega⟩, rfl⟩
  have hs_cat : ∀ {a b : ℕ} {ra : QRegister a n} {rb : QRegister b n} {hab : ra.DisjointWires rb},
      (∀ i, ∃ j, ra i = rS j) → (∀ i, ∃ j, rb i = rS j) →
      ∀ i, ∃ j, ra.concat rb hab i = rS j := fun ha hb i ↦
    Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_left]; exact ha a)
      (fun b ↦ by rw [QRegister.concat_apply_right]; exact hb b) i
  have hs_sing : ∀ (i : Fin qS), ∀ x, ∃ j, QRegister.singleton (rS i) x = rS j :=
    fun i x ↦ ⟨i, by cases Subsingleton.elim x 0; rfl⟩
  -- Unfold `triSymmCore` with explicit sub-register bindings (zero metavars!)
  unfold triSymmCore
  dsimp only
  let rIdx := compReg rT (triRegIdx nF bS nS)
  let rIs2 := rT (triIdxIs2 nF bS nS)
  let rMu := compReg rT (triRegMu nF bS nS)
  let rNu := compReg rT (triRegNu nF bS nS)
  let rRem := compReg rT (triRegRem nF bS nS)
  let rSig := rT (triIdxSig nF bS nS)
  let rTau := rT (triIdxTau nF bS nS)
  let rSw := rT (triIdxSw nF bS nS)
  let rIdxS := sliceReg rIdx 0 nS (by have := thcNS_le_thcNFlat N M; omega)
  let rNuN := sliceReg rNu 0 bN (by have := thcBNu_le_thcBSel N M; omega)
  let rRemN := sliceReg rRem 0 bN (by have := thcBNu_le_thcNS M; omega)
  let rMuN := sliceReg rMu 0 bN (by have := thcBNu_le_thcBSel N M; omega)
  let rIdxM := sliceReg rIdx 0 mFB (by omega)
  let rMuM := sliceReg rMu 0 mFB (by omega)
  let rConstF := sliceReg rS 0 nF (by unfold triScratchWidth; omega)
  let rAncF := sliceReg rS nF nF (by unfold triScratchWidth; omega)
  let rTempS := sliceReg rS 0 nS (by unfold triScratchWidth; omega)
  let rAddAncS := sliceReg rS nS (nS - 1) (by unfold triScratchWidth; omega)
  let rDelta := sliceReg rS 0 nS (by unfold triScratchWidth; omega)
  let rMaskS := sliceReg rS nS nS (by unfold triScratchWidth; omega)
  let rAncS := sliceReg rS (nS + nS) nS (by unfold triScratchWidth; omega)
  let rMaskN := sliceReg rS 0 bN (by have := thcBNu_le_thcNS M; unfold triScratchWidth; omega)
  let rMaskM := sliceReg rS 0 mFB (by unfold triScratchWidth; omega)
  let rTempB := sliceReg rS 0 bS (by unfold triScratchWidth; omega)
  let rAddAncB := sliceReg rS bS (bS - 1) (by unfold triScratchWidth; omega)
  let ancAnd := rS ⟨0, by unfold triScratchWidth; omega⟩
  let anc0 := rS ⟨1, by unfold triScratchWidth; omega⟩
  have hbN_S := thcBNu_le_thcNS M
  have hbN_B := thcBNu_le_thcBSel N M
  have hnS_F := thcNS_le_thcNFlat N M
  let eIdx := triRegIdx nF bS nS
  let eIs2 := triIdxIs2 nF bS nS
  let eMu := triRegMu nF bS nS
  let eNu := triRegNu nF bS nS
  let eRem := triRegRem nF bS nS
  let eSig := triIdxSig nF bS nS
  let eTau := triIdxTau nF bS nS
  let eSw := triIdxSw nF bS nS
  have hts_e : ∀ {a : ℕ} (ea : QRegister a (triTargetWidth nF bS nS)) (o l : ℕ)
      (ho : o + l ≤ qS),
      (compReg rT ea).DisjointWires (sliceReg rS o l ho) :=
    fun ea o l ho ↦ disjoint_slice_target_scratch rT rS h_t_s ea o l ho
  have hw_ts : ∀ (w : Wire (triTargetWidth nF bS nS)) (o l : ℕ)
      (ho : o + l ≤ qS),
      (QRegister.singleton (rT w)).DisjointWires (sliceReg rS o l ho) := fun w o l ho ↦ by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hlt : o + j.val < triScratchWidth nF bS nS := by have := j.isLt; omega
    exact h_t_s.ne w ⟨o + j.val, hlt⟩ (by simpa [QRegister.singleton_apply] using heq)
  have ht_ne : ∀ (a b : Wire (triTargetWidth nF bS nS)), a.val ≠ b.val → rT a ≠ rT b :=
    fun a b hab heq ↦ hab (congrArg Fin.val (rT.wires.injective heq))
  have hs_ne : ∀ (a b : Wire qS), a.val ≠ b.val → rS a ≠ rS b :=
    fun a b hab heq ↦ hab (congrArg Fin.val (rS.wires.injective heq))
  have h_w_s : ∀ (w : Wire (triTargetWidth nF bS nS)) (s : Wire qS), rT w ≠ rS s :=
    fun w s ↦ h_t_s.ne w s
  have h_i_i2 : rIdx.DisjointWires (QRegister.singleton rIs2) := by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIdx, compReg_apply, eIdx, eIs2, QRegister.singleton_apply, val_triRegIdx, val_triIdxIs2] at hv
    have := i.isLt; omega
  have h_is_r : rIdxS.DisjointWires rRem := by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIdxS, rIdx, rRem, compReg_apply, eIdx, eRem, val_triRegIdx, val_triRegRem] at hv
    have := i.isLt; have := j.isLt; omega
  have h_rn_3 : rRem.DisjointWires rNuN := by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rNuN, rNu, rRem, sliceReg_apply, compReg_apply, eRem, eNu, val_triRegRem, val_triRegNu] at hv
    have := i.isLt; have := j.isLt; omega
  have h_nd_3 : rNuN.DisjointWires rDelta := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eNu ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_nm_3 : rNuN.DisjointWires rMaskS := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eNu ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨nS + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_na_3 : rNuN.DisjointWires rAncS := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eNu ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨nS + nS + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_i2_rn : (QRegister.singleton rIs2).DisjointWires rRemN := by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIs2, rRemN, rRem, QRegister.singleton_apply, sliceReg_apply, compReg_apply, eIs2, eRem,
      val_triIdxIs2, val_triRegRem] at hv; omega
  have h_rn_mn : rRemN.DisjointWires rMaskN := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eRem ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_mn_mun : rMaskN.DisjointWires rMuN := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact (h_t_s.ne (eMu ⟨0 + j.val, by have := j.isLt; omega⟩)
      ⟨0 + i.val, by have := i.isLt; unfold triScratchWidth; omega⟩ heq.symm).elim
  have h_i2_im : (QRegister.singleton rIs2).DisjointWires rIdxM := by
    rw [QRegister.disjoint_iff]; intro i j heq
    have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIs2, rIdxM, rIdx, QRegister.singleton_apply, sliceReg_apply, compReg_apply, eIs2, eIdx,
      val_triIdxIs2, val_triRegIdx] at hv; have := j.isLt; omega
  have h_im_mm : rIdxM.DisjointWires rMaskM := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eIdx ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_mm_mum : rMaskM.DisjointWires rMuM := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact (h_t_s.ne (eMu ⟨0 + j.val, by have := j.isLt; omega⟩)
      ⟨0 + i.val, by have := i.isLt; unfold triScratchWidth; omega⟩ heq.symm).elim
  have h_m_n : rMu.DisjointWires rNu := disjoint_comp_reg rT eMu eNu (by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val heq
    simp only [eMu, eNu, val_triRegMu, val_triRegNu] at hv; have := i.isLt; omega)
  have h_i2_m : (QRegister.singleton rIs2).DisjointWires rMu := by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIs2, rMu, QRegister.singleton_apply, compReg_apply, eIs2, eMu, val_triIdxIs2, val_triRegMu] at hv; omega
  have h_i2_n : (QRegister.singleton rIs2).DisjointWires rNu := by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIs2, rNu, QRegister.singleton_apply, compReg_apply, eIs2, eNu, val_triIdxIs2, val_triRegNu] at hv; omega
  have h_r_is : rIdxS.DisjointWires rTempS := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eIdx ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨0 + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_ia_is : rIdxS.DisjointWires rAddAncS := by
    rw [QRegister.disjoint_iff]; intro i j heq
    exact h_t_s.ne (eIdx ⟨0 + i.val, by have := i.isLt; omega⟩)
      ⟨nS + j.val, by have := j.isLt; unfold triScratchWidth; omega⟩ heq
  have h_rn_mn_d : rRemN.DisjointWires rMuN := by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rRemN, rMuN, rRem, rMu, sliceReg_apply, compReg_apply, eRem, eMu, val_triRegRem, val_triRegMu] at hv
    have := j.isLt; omega
  have h_im_mum_d : rIdxM.DisjointWires rMuM := by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIdxM, rMuM, rIdx, rMu, sliceReg_apply, compReg_apply, eIdx, eMu, val_triRegIdx, val_triRegMu] at hv
    have := i.isLt; omega
  have h_i2_mu_n : (QRegister.singleton rIs2).DisjointWires rMuN := by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIs2, rMuN, rMu, QRegister.singleton_apply, sliceReg_apply, compReg_apply, eIs2, eMu, val_triIdxIs2, val_triRegMu] at hv; omega
  have h_i2_mu_m : (QRegister.singleton rIs2).DisjointWires rMuM := by
    rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq)
    simp only [rIs2, rMuM, rMu, QRegister.singleton_apply, sliceReg_apply, compReg_apply, eIs2, eMu, val_triIdxIs2, val_triRegMu] at hv; omega
  -- Step 1
  have h1 := liftSub h_t_s e1
    (triStep1_cleanSim (Var := Var) v N inv rIdx rIs2 rConstF rAncF
      (hts_e eIdx 0 nF _) (hts_e eIdx nF nF _) h_i_i2
      (disjoint_slice_reg rS 0 nF nF nF _ _ (Or.inl (by omega)))
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact (hw_ts eIs2 0 nF _).ne j i heq.symm)
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact (hw_ts eIs2 nF nF _).ne j i heq.symm))
    (fun i ↦ Fin.addCases
      (fun a ↦ by rw [QRegister.concat_apply_left]; dsimp only [e1, triEmb1]; rw [QRegister.concat_apply_left]; rfl)
      (fun b ↦ by cases Subsingleton.elim b 0; rw [QRegister.concat_apply_right]; dsimp only [e1, triEmb1]; rw [QRegister.concat_apply_right]; rfl) i)
    (hs_cat (hs_slice _) (hs_slice _))
  rw [embedUnitary_bpu_eq_liftPerm] at h1
  -- Step 2
  have h2 := liftSub h_t_s e2
    (triStep2_cleanSim (Var := Var) v N inv rIdxS rRem rTempS rAddAncS
      h_is_r h_r_is h_ia_is (hts_e eRem 0 nS _)
      (disjoint_slice_reg rS 0 nS nS (nS - 1) _ _ (Or.inl (by omega))) (hts_e eRem nS (nS - 1) _))
    (fun i ↦ Fin.addCases
      (fun a ↦ by rw [QRegister.concat_apply_left]; dsimp only [e2, triEmb2]; rw [QRegister.concat_apply_left]; rfl)
      (fun b ↦ by rw [QRegister.concat_apply_right]; dsimp only [e2, triEmb2]; rw [QRegister.concat_apply_right]; rfl) i)
    (hs_cat (hs_slice _) (hs_slice _))
  rw [show (if inv then bitPermUnitary (triStep2Perm nS N).symm else bitPermUnitary (triStep2Perm nS N)) =
      bitPermUnitary (if inv then (triStep2Perm nS N).symm else triStep2Perm nS N) by cases inv <;> rfl,
    embedUnitary_bpu_eq_liftPerm] at h2
  -- Step 3
  have h3_fwd := liftSub h_t_s e3
    (triDecodeDyn_cleanSim (Var := Var) v (thcTriLowZero_lt_thcNS M) rRem rNuN rDelta rMaskS rAncS
      h_rn_3 (hts_e eRem 0 nS _) (hts_e eRem nS nS _) (hts_e eRem (nS + nS) nS _)
      h_nd_3 h_nm_3 h_na_3
      (disjoint_slice_reg rS 0 nS nS nS _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rS 0 nS (nS + nS) nS _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rS nS nS (nS + nS) nS _ _ (Or.inl (by omega))))
    (fun i ↦ Fin.addCases
      (fun a ↦ by rw [QRegister.concat_apply_left]; dsimp only [e3, triEmb3]; rw [QRegister.concat_apply_left]; rfl)
      (fun b ↦ by rw [QRegister.concat_apply_right]; dsimp only [e3, triEmb3]; rw [QRegister.concat_apply_right]; rfl) i)
    (hs_cat (hs_slice _) (hs_cat (hs_slice _) (hs_slice _)))
  rw [embedUnitary_bpu_eq_liftPerm] at h3_fwd
  have h3_inv := liftSub h_t_s e3
    (triDecodeInvDyn_cleanSim (Var := Var) v (thcTriLowZero_lt_thcNS M) rRem rNuN rDelta rMaskS rAncS
      h_rn_3 (hts_e eRem 0 nS _) (hts_e eRem nS nS _) (hts_e eRem (nS + nS) nS _)
      h_nd_3 h_nm_3 h_na_3
      (disjoint_slice_reg rS 0 nS nS nS _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rS 0 nS (nS + nS) nS _ _ (Or.inl (by omega)))
      (disjoint_slice_reg rS nS nS (nS + nS) nS _ _ (Or.inl (by omega))))
    (fun i ↦ Fin.addCases
      (fun a ↦ by rw [QRegister.concat_apply_left]; dsimp only [e3, triEmb3]; rw [QRegister.concat_apply_left]; rfl)
      (fun b ↦ by rw [QRegister.concat_apply_right]; dsimp only [e3, triEmb3]; rw [QRegister.concat_apply_right]; rfl) i)
    (hs_cat (hs_slice _) (hs_cat (hs_slice _) (hs_slice _)))
  rw [embedUnitary_bpu_eq_liftPerm] at h3_inv
  -- Step 4a
  have h4a := liftSub h_t_s e4a
    (triCtrlCopy_cleanSim (Var := Var) v false rIs2 rRemN rMuN rMaskN
      (QRegister.block 0 0 (Nat.zero_le _))
      h_i2_rn h_i2_mu_n h_rn_mn_d (hw_ts eIs2 0 bN _) h_rn_mn
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact h_mn_mun.ne j i heq.symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j))
    (fun i ↦ Fin.addCases
      (fun a ↦ by cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left]; dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_left]; rfl)
      (Fin.addCases
        (fun b ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl)
        (fun c ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl)) i)
    (hs_cat (hs_slice _) (fun x ↦ Fin.elim0 x))
  rw [embedUnitary_bpu_eq_liftPerm] at h4a
  -- Step 4b
  have h4b := liftSub h_t_s e4b
    (triCtrlCopy_cleanSim (Var := Var) v true rIs2 rIdxM rMuM rMaskM
      (QRegister.block 0 0 (Nat.zero_le _))
      h_i2_im h_i2_mu_m h_im_mum_d (hw_ts eIs2 0 mFB _) h_im_mm
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact h_mm_mum.ne j i heq.symm)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j)
      (by rw [QRegister.disjoint_iff]; intro i j; exact Fin.elim0 j))
    (fun i ↦ Fin.addCases
      (fun a ↦ by cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left]; dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_left]; rfl)
      (Fin.addCases
        (fun b ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl)
        (fun c ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl)) i)
    (hs_cat (hs_slice _) (fun x ↦ Fin.elim0 x))
  rw [embedUnitary_bpu_eq_liftPerm] at h4b
  -- Step 5–6
  have h56 := liftSub h_t_s e56
    (triStep56_cleanSim (Var := Var) v N inv rIs2 rMu rNu rTempB rAddAncB
      h_i2_m h_i2_n (hw_ts eIs2 0 bS _) (hw_ts eIs2 bS (bS - 1) _) h_m_n
      (hts_e eMu 0 bS _) (hts_e eNu 0 bS _)
      (disjoint_slice_reg rS 0 bS bS (bS - 1) _ _ (Or.inl (by omega)))
      (hts_e eMu bS (bS - 1) _) (hts_e eNu bS (bS - 1) _))
    (fun i ↦ Fin.addCases
      (fun a ↦ by cases Subsingleton.elim a 0; rw [QRegister.concat_apply_left]; dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_left]; rfl)
      (Fin.addCases
        (fun b ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl)
        (fun c ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl)) i)
    (hs_cat (hs_slice _) (hs_slice _))
  rw [show (if inv then bitPermUnitary (triStep56Perm bS N).symm else bitPermUnitary (triStep56Perm bS N)) =
      bitPermUnitary (if inv then (triStep56Perm bS N).symm else triStep56Perm bS N) by cases inv <;> rfl,
    embedUnitary_bpu_eq_liftPerm] at h56
  -- Step 7
  have h7 := liftSub h_t_s e7
    (triStep7_cleanSim (Var := Var) v inv rMu rNu rIs2 rSig rTau rSw ancAnd anc0
      h_i2_m h_i2_n h_m_n
      (ht_ne eIs2 eSig (by simp only [eIs2, eSig, val_triIdxIs2, val_triIdxSig]; omega))
      (ht_ne eIs2 eTau (by simp only [eIs2, eTau, val_triIdxIs2, val_triIdxTau]; omega))
      (ht_ne eIs2 eSw (by simp only [eIs2, eSw, val_triIdxIs2, val_triIdxSw]; omega))
      (by rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq); simp only [rMu, compReg_apply, eMu, eSig, QRegister.singleton_apply, val_triRegMu, val_triIdxSig] at hv; have := i.isLt; omega)
      (by rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq); simp only [rMu, compReg_apply, eMu, eTau, QRegister.singleton_apply, val_triRegMu, val_triIdxTau] at hv; have := i.isLt; omega)
      (by rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq); simp only [rMu, compReg_apply, eMu, eSw, QRegister.singleton_apply, val_triRegMu, val_triIdxSw] at hv; have := i.isLt; omega)
      (by rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq); simp only [rNu, compReg_apply, eNu, eSig, QRegister.singleton_apply, val_triRegNu, val_triIdxSig] at hv; have := i.isLt; omega)
      (by rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq); simp only [rNu, compReg_apply, eNu, eTau, QRegister.singleton_apply, val_triRegNu, val_triIdxTau] at hv; have := i.isLt; omega)
      (by rw [QRegister.disjoint_iff]; intro i j heq; have hv := congrArg Fin.val (rT.wires.injective heq); simp only [rNu, compReg_apply, eNu, eSw, QRegister.singleton_apply, val_triRegNu, val_triIdxSw] at hv; have := i.isLt; omega)
      (ht_ne eSig eTau (by simp only [eSig, eTau, val_triIdxSig, val_triIdxTau]; omega))
      (ht_ne eSig eSw (by simp only [eSig, eSw, val_triIdxSig, val_triIdxSw]; omega))
      (ht_ne eTau eSw (by simp only [eTau, eSw, val_triIdxTau, val_triIdxSw]; omega))
      (h_w_s eIs2 _) (h_w_s eIs2 _)
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact (h_t_s.ne (eMu j) _ heq.symm).elim)
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact (h_t_s.ne (eNu j) _ heq.symm).elim)
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact h_t_s.ne (eMu i) _ heq)
      (by rw [QRegister.disjoint_iff]; intro i j heq; exact h_t_s.ne (eNu i) _ heq)
      (h_w_s eSig _).symm (h_w_s eTau _).symm (h_w_s eSw _).symm
      (h_w_s eSig _) (h_w_s eTau _) (h_w_s eSw _)
      (hs_ne _ _ (by simp)))
    (fun i ↦ Fin.addCases
      (Fin.addCases
        (fun a ↦ by
          cases Subsingleton.elim a 0
          rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
          dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_left]
          dsimp only [triEmb56]; rw [QRegister.concat_apply_left]; rfl)
        (Fin.addCases
          (fun b ↦ by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]
            dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_left]
            dsimp only [triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl)
          (fun c ↦ by
            rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_right]
            dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_left]
            dsimp only [triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl)))
      (fun s ↦ by
        fin_cases s
        · rw [QRegister.concat_apply_right]; dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_right]; rfl
        · rw [QRegister.concat_apply_right]; dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_right]; rfl
        · rw [QRegister.concat_apply_right]; dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_right]; rfl) i)
    (hs_cat (hs_sing _) (hs_sing _))
  -- Compose!
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h56 h7 ⊢
    have c1 := CleanSim.seq h_t_s h56 h7
    have c2 := CleanSim.seq h_t_s h4b c1
    have c3 := CleanSim.seq h_t_s h4a c2
    have c4 := CleanSim.seq h_t_s h3_fwd c3
    have c5 := CleanSim.seq h_t_s h2 c4
    have c6 := CleanSim.seq h_t_s h1 c5
    rw [show triSymmUnitary N M =
        e7.embedUnitary (triStep7Unitary bS false) *
          bitPermUnitary (p56 * (p4b * (p4a * (p3 * (p2 * p1))))) from rfl,
      ← bpu_mul_6_fwd p1 p2 p3 p4a p4b p56 (e7.embedUnitary (triStep7Unitary bS false))]
    exact c6
  · simp only [↓reduceIte] at h1 h2 h56 h7 ⊢
    have c1 := CleanSim.seq h_t_s h2 h1
    have c2 := CleanSim.seq h_t_s h3_inv c1
    have c3 := CleanSim.seq h_t_s h4a c2
    have c4 := CleanSim.seq h_t_s h4b c3
    have c5 := CleanSim.seq h_t_s h56 c4
    have c6 := CleanSim.seq h_t_s h7 c5
    have hp1 : p1⁻¹ = p1 := by
      change p1.symm = p1; simp [p1, liftPerm_symm, triStep1Perm_symm]
    have hp4a : p4a⁻¹ = p4a := by
      change p4a.symm = p4a
      simp [p4a, liftPerm_symm, show (triCtrlCopyPerm bN false).symm = triCtrlCopyPerm bN false from
        Equiv.ext fun x ↦ (triCtrlCopyPerm bN false).symm_apply_eq.mpr (triCtrlCopyPerm_invol bN false x).symm]
    have hp4b : p4b⁻¹ = p4b := by
      change p4b.symm = p4b
      simp [p4b, liftPerm_symm, show (triCtrlCopyPerm mFB true).symm = triCtrlCopyPerm mFB true from
        Equiv.ext fun x ↦ (triCtrlCopyPerm mFB true).symm_apply_eq.mpr (triCtrlCopyPerm_invol mFB true x).symm]
    have hinv_p : p1 * (p2.symm * (p3.symm * (p4a * (p4b * p56.symm)))) = (triPerm16 N M).symm :=
      perm_inv_6 p1 p2 p3 p4a p4b p56 hp1 hp4a hp4b
    rw [star_triSymmUnitary, ← hinv_p,
      ← bpu_mul_6_inv p1 p2.symm p3.symm p4a p4b p56.symm (e7.embedUnitary (triStep7Unitary bS true))]
    exact c6

/-! ### Exact Statevector Action `triSymmUnitary_apply_good` -/

set_option maxHeartbeats 400000 in
theorem triSymmUnitary_apply_good (N M idx : ℕ) (hidx : idx < thcNumTerms N M) :
    let nF := thcNFlat N M
    let bS := thcBSel N M
    let nS := thcNS M
    let bN := thcBNu M
    let γ0 := mkTriState nF bS nS idx 0 0 0 0 0 0 0
    if idx < N then
      ∃ nuJ remJ : ℕ,
        (triSymmUnitary N M).1 *ᵥ ket γ0 =
          (√(8 : ℝ) : ℂ)⁻¹ •
            ∑ sig : ZMod 2, ∑ tau : ZMod 2, ∑ sw : ZMod 2,
              ket (mkTriState nF bS nS idx 0 idx nuJ remJ sig tau sw)
    else
      let p := triDecode bN (idx - N)
      (triSymmUnitary N M).1 *ᵥ ket γ0 =
        (√(8 : ℝ) : ℂ)⁻¹ •
          ∑ sig : ZMod 2, ∑ tau : ZMod 2, ∑ sw : ZMod 2,
            let muOut := if sw = 0 then N + p.1 else N + p.2
            let nuOut := if sw = 0 then N + p.2 else N + p.1
            let sigOut := if sw = 0 then sig else tau
            let tauOut := if sw = 0 then tau else sig
            ket (mkTriState nF bS nS idx 1 muOut nuOut p.1 sigOut tauOut sw) := by
  intro nF bS nS bN γ0
  have hd_le : thcNumTerms N M ≤ 2 ^ nF := Nat.le_pow_clog (by decide) _
  have hidx_lt : idx < 2 ^ nF := lt_of_lt_of_le hidx hd_le
  have hbN_S : bN ≤ nS := thcBNu_le_thcNS M
  have hbN_B : bN ≤ bS := thcBNu_le_thcBSel N M
  have hnS_F : nS ≤ nF := thcNS_le_thcNFlat N M
  have hK_le : N + M ≤ 2 ^ bS := Nat.le_pow_clog (by decide) _
  -- Helper: action of `triEmb7.embedUnitary (triStep7Unitary bS false)` on any `mkTriState` with `sig=tau=sw=0`
  have hstep7 : ∀ (i : ℕ) (is2 : ZMod 2) (mu nu rem : ℕ) (hmu : mu < 2 ^ bS) (hnu : nu < 2 ^ bS),
      ((triEmb7 nF bS nS).embedUnitary (triStep7Unitary bS false)).1 *ᵥ
        ket (mkTriState nF bS nS i is2 mu nu rem 0 0 0) =
      (√(8 : ℝ) : ℂ)⁻¹ •
        ∑ sig : ZMod 2, ∑ tau : ZMod 2, ∑ sw : ZMod 2,
          if is2 = 1 ∧ sw = 1 then
            ket (mkTriState nF bS nS i is2 nu mu rem tau sig sw)
          else
            ket (mkTriState nF bS nS i is2 mu nu rem sig tau sw) := by
    intro i is2 mu nu rem hmu hnu
    let e7 := triEmb7 nF bS nS
    let rSTW : QRegister 3 ((1 + (bS + bS)) + 3) := triStep7HadReg bS
    have he7_56 : ∀ x, e7 (Fin.castAdd 3 x) = triEmb56 nF bS nS x :=
      fun x ↦ by dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_left]
    have he7_sig : e7 (Fin.natAdd (1 + (bS + bS)) (0 : Fin 3)) = triIdxSig nF bS nS := by
      dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_right]; rfl
    have he7_tau : e7 (Fin.natAdd (1 + (bS + bS)) (1 : Fin 3)) = triIdxTau nF bS nS := by
      dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_right]; rfl
    have he7_sw : e7 (Fin.natAdd (1 + (bS + bS)) (2 : Fin 3)) = triIdxSw nF bS nS := by
      dsimp only [e7, triEmb7]; rw [QRegister.concat_apply_right]; rfl
    have he7_is2 : e7 (Fin.castAdd 3 (Fin.castAdd (bS + bS) (0 : Fin 1))) = triIdxIs2 nF bS nS := by
      rw [he7_56]; dsimp only [triEmb56]; rw [QRegister.concat_apply_left]; rfl
    have he7_mu : ∀ a : Fin bS, e7 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.castAdd bS a))) = triRegMu nF bS nS a :=
      fun a ↦ by rw [he7_56]; dsimp only [triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have he7_nu : ∀ b : Fin bS, e7 (Fin.castAdd 3 (Fin.natAdd 1 (Fin.natAdd bS b))) = triRegNu nF bS nS b :=
      fun b ↦ by rw [he7_56]; dsimp only [triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hH_step :
        (e7.embedUnitary (rSTW.embedUnitary (hadAll (QRegister.whole 3)).eval)).1 *ᵥ
          ket (mkTriState nF bS nS i is2 mu nu rem 0 0 0) =
        (√(8 : ℝ) : ℂ)⁻¹ •
          ∑ sig : ZMod 2, ∑ tau : ZMod 2, ∑ sw : ZMod 2,
            ket (mkTriState nF bS nS i is2 mu nu rem sig tau sw) := by
      have hr : compReg e7 rSTW =
          (QRegister.singleton (triIdxSig nF bS nS)).concat
            ((QRegister.singleton (triIdxTau nF bS nS)).concat
              (QRegister.singleton (triIdxSw nF bS nS)) (QRegister.singleton_disjoint fun h ↦ by
                have := congrArg Fin.val h; change nF + 1 + bS + bS + nS + 1 = nF + 1 + bS + bS + nS + 2 at this; omega))
            (disjoint_concat_right _
              (QRegister.singleton_disjoint fun h ↦ by have := congrArg Fin.val h; change nF + 1 + bS + bS + nS = nF + 1 + bS + bS + nS + 1 at this; omega)
              (QRegister.singleton_disjoint fun h ↦ by have := congrArg Fin.val h; change nF + 1 + bS + bS + nS = nF + 1 + bS + bS + nS + 2 at this; omega)) := by
        ext j; fin_cases j
        · exact congrArg Fin.val he7_sig
        · exact congrArg Fin.val he7_tau
        · exact congrArg Fin.val he7_sw
      rw [← embedUnitary_comp (compReg e7 rSTW) e7 rSTW (fun _ ↦ rfl), embedUnitary_mulVec_ket]
      have hloc : localIdx (compReg e7 rSTW) (mkTriState nF bS nS i is2 mu nu rem 0 0 0) =
          (basisBits 3).symm (fun _ ↦ 0) := by
        apply (basisBits 3).injective; rw [Equiv.apply_symm_apply]; funext j
        rw [Equiv.apply_symm_apply]
        change mkTriState nF bS nS i is2 mu nu rem 0 0 0 (compReg e7 rSTW j) = 0
        fin_cases j
        · exact (congrArg _ he7_sig).trans (mkTriState_sig ..)
        · exact (congrArg _ he7_tau).trans (mkTriState_tau ..)
        · exact (congrArg _ he7_sw).trans (mkTriState_sw ..)
      have hentry : ∀ l : Fin (2 ^ 3),
          (hadAll (QRegister.whole 3)).eval.1 l
            (localIdx (compReg e7 rSTW) (mkTriState nF bS nS i is2 mu nu rem 0 0 0)) =
          (√(8 : ℝ) : ℂ)⁻¹ := fun l ↦ by
        rw [hloc]
        have hH := congrFun (hadAll_eval_mulVec_ket_zero 3) l
        have h8 : (√(2 ^ 3 : ℝ) : ℂ) = (√(8 : ℝ) : ℂ) := by norm_num
        simpa [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply, h8] using hH
      simp_rw [hentry, ← Finset.smul_sum]; congr 1
      rw [← Equiv.sum_comp (basisBits 3).symm]
      let e3 : (ZMod 2 × ZMod 2 × ZMod 2) ≃ BitAssignment 3 :=
        { toFun := fun ⟨s, t, w⟩ j ↦ match j.val with | 0 => s | 1 => t | _ => w
          invFun := fun f ↦ (f 0, f 1, f 2)
          left_inv := fun ⟨s, t, w⟩ ↦ rfl
          right_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl }
      rw [← Equiv.sum_comp e3]; simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun sig _ ↦ Finset.sum_congr rfl fun tau _ ↦
        Finset.sum_congr rfl fun sw _ ↦ ?_
      rw [Equiv.apply_symm_apply]; congr 1
      have hne : ∀ q : Wire (triTargetWidth nF bS nS), q.val < nF + 1 + bS + bS + nS →
          q ∉ Set.range (compReg e7 rSTW).wires := fun q hq ⟨j, hj⟩ ↦ by
        fin_cases j
        · have hv := congrArg Fin.val hj; rw [show (compReg e7 rSTW).wires ((fun i ↦ i) ⟨0, by decide⟩) = triIdxSig nF bS nS from he7_sig, val_triIdxSig] at hv; omega
        · have hv := congrArg Fin.val hj; rw [show (compReg e7 rSTW).wires ((fun i ↦ i) ⟨1, by decide⟩) = triIdxTau nF bS nS from he7_tau, val_triIdxTau] at hv; omega
        · have hv := congrArg Fin.val hj; rw [show (compReg e7 rSTW).wires ((fun i ↦ i) ⟨2, by decide⟩) = triIdxSw nF bS nS from he7_sw, val_triIdxSw] at hv; omega
      exact triState_ext
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (by change 0 + j.val < _; have := j.isLt; omega)), mkTriState_idx, mkTriState_idx])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (by change nF < _; omega)), mkTriState_is2, mkTriState_is2])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (by change nF + 1 + j.val < _; have := j.isLt; omega)), mkTriState_mu, mkTriState_mu])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (by change nF + 1 + bS + j.val < _; have := j.isLt; omega)), mkTriState_nu, mkTriState_nu])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (by change nF + 1 + bS + bS + j.val < _; have := j.isLt; omega)), mkTriState_rem, mkTriState_rem])
        (by
          have h0 : (compReg e7 rSTW) 0 = triIdxSig nF bS nS := he7_sig
          rw [← h0, writeReg_apply_reg, h0, mkTriState_sig]; rfl)
        (by
          have h1 : (compReg e7 rSTW) 1 = triIdxTau nF bS nS := he7_tau
          rw [← h1, writeReg_apply_reg, h1, mkTriState_tau]; rfl)
        (by
          have h2 : (compReg e7 rSTW) 2 = triIdxSw nF bS nS := he7_sw
          rw [← h2, writeReg_apply_reg, h2, mkTriState_sw]; rfl)
    have hH_eq : (Circuit.H (0 : Wire 3) ;;ᶜ Circuit.H 1 ;;ᶜ Circuit.H 2).eval =
        (hadAll (QRegister.whole 3)).eval := by
      simp [hadAll, List.finRange_succ, List.finRange_zero, QRegister.whole,
        Circuit.eval_seq, Circuit.eval_identity]
    unfold triStep7Unitary
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show e7.embedUnitary (bitPermUnitary (triStep7SwapPerm bS) *
          (triStep7HadReg bS).embedUnitary (hadAll (QRegister.whole 3)).eval) =
        e7.embedUnitary (bitPermUnitary (triStep7SwapPerm bS)) *
          e7.embedUnitary ((triStep7HadReg bS).embedUnitary (hadAll (QRegister.whole 3)).eval) from
      Subtype.ext (QRegister.embedMatrix_mul e7 _ _),
      Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hH_step, Matrix.mulVec_smul,
      Matrix.mulVec_sum]
    congr 1; refine Finset.sum_congr rfl fun sig _ ↦ by
      rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun tau _ ↦ by
        rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun sw _ ↦ ?_
        rw [embedUnitary_bpu_eq_liftPerm, bpu_ket_ts]
        have hnot_e7 : ∀ q : Wire (triTargetWidth nF bS nS),
            q.val < nF ∨ (nF + 1 + bS + bS ≤ q.val ∧ q.val < nF + 1 + bS + bS + nS) →
            q ∉ Set.range e7.wires := fun q hq ⟨idx, hidx⟩ ↦ by
          revert hidx
          refine Fin.addCases
            (Fin.addCases
              (fun a hidx ↦ by
                cases Subsingleton.elim a 0
                have hv := congrArg Fin.val hidx
                rw [he7_is2, val_triIdxIs2] at hv; omega)
              (Fin.addCases
                (fun b hidx ↦ by
                  have hv := congrArg Fin.val hidx
                  rw [he7_mu b, val_triRegMu] at hv; have := b.isLt; omega)
                (fun c hidx ↦ by
                  have hv := congrArg Fin.val hidx
                  rw [he7_nu c, val_triRegNu] at hv; have := c.isLt; omega)))
            (fun s hidx ↦ by
              have hv := congrArg Fin.val hidx
              fin_cases s <;> dsimp only at hv
              · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, he7_sig, val_triIdxSig] at hv; omega
              · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, he7_tau, val_triIdxTau] at hv; omega
              · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, he7_sw, val_triIdxSw] at hv; omega) idx
        have h_i1 : (fun j ↦ mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 j))
            (Fin.castAdd 3 (Fin.castAdd (bS + bS) (0 : Fin 1))) = is2 := by
          dsimp only; rw [he7_is2, mkTriState_is2]
        have h_i2 : (fun j ↦ mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 j))
            (Fin.natAdd (1 + (bS + bS)) (2 : Fin 3)) = sw := by
          dsimp only; rw [he7_sw, mkTriState_sw]
        have h_i1' : mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 (Fin.castAdd 3 0)) = is2 := h_i1
        have h_i2' : mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 (Fin.natAdd (1 + (bS + bS)) 2)) = sw := h_i2
        by_cases hc : is2 = 1 ∧ sw = 1
        · have hc' : mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 (Fin.castAdd 3 0)) = 1 ∧
              mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 (Fin.natAdd (1 + (bS + bS)) 2)) = 1 :=
            ⟨h_i1'.trans hc.1, h_i2'.trans hc.2⟩
          rw [ite_eq_left hc]; congr 1
          exact triState_ext
            (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot_e7 _ (Or.inl (by change 0 + j.val < nF; rw [zero_add]; exact j.isLt))), mkTriState_idx, mkTriState_idx])
            (by rw [← he7_is2, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]
                rw [ite_eq_left hc', Fin.addCases_left, Fin.addCases_left, he7_is2, mkTriState_is2, mkTriState_is2])
            (fun j ↦ by rw [← he7_mu j, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]
                        rw [ite_eq_left hc', Fin.addCases_left, Fin.addCases_right, Fin.addCases_left, he7_nu j, mkTriState_nu, he7_mu j, mkTriState_mu])
            (fun j ↦ by rw [← he7_nu j, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]
                        rw [ite_eq_left hc', Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, he7_mu j, mkTriState_mu, he7_nu j, mkTriState_nu])
            (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot_e7 _ (Or.inr (by change _ ≤ _ + j.val ∧ _ + j.val < _; have := j.isLt; omega))), mkTriState_rem, mkTriState_rem])
            (by rw [← he7_sig, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]
                rw [ite_eq_left hc', Fin.addCases_right]
                simp only [Fin.val_zero, ↓reduceIte]
                exact ((congrArg (mkTriState nF bS nS i is2 mu nu rem sig tau sw) he7_tau).trans (mkTriState_tau ..)).trans
                  ((congrArg (mkTriState nF bS nS i is2 nu mu rem tau sig sw) he7_sig).trans (mkTriState_sig ..)).symm)
            (by rw [← he7_tau, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]
                rw [ite_eq_left hc', Fin.addCases_right]
                simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
                exact ((congrArg (mkTriState nF bS nS i is2 mu nu rem sig tau sw) he7_sig).trans (mkTriState_sig ..)).trans
                  ((congrArg (mkTriState nF bS nS i is2 nu mu rem tau sig sw) he7_tau).trans (mkTriState_tau ..)).symm)
            (by rw [← he7_sw, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]
                rw [ite_eq_left hc', Fin.addCases_right]
                simp only [show (2 : Fin 3).val = 2 from rfl, show (2 : ℕ) ≠ 0 by decide,
                  show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, he7_sw, mkTriState_sw])
        · rw [ite_eq_right hc]; congr 1
          have hnc : ¬(mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 (Fin.castAdd 3 0)) = 1 ∧
              mkTriState nF bS nS i is2 mu nu rem sig tau sw (e7 (Fin.natAdd (1 + (bS + bS)) 2)) = 1) := by
            rwa [h_i1', h_i2']
          exact triState_ext
            (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot_e7 _ (Or.inl (by change 0 + j.val < nF; rw [zero_add]; exact j.isLt)))])
            (by rw [← he7_is2, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hnc, he7_is2])
            (fun j ↦ by rw [← he7_mu j, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hnc, he7_mu j])
            (fun j ↦ by rw [← he7_nu j, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hnc, he7_nu j])
            (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot_e7 _ (Or.inr (by change _ ≤ _ + j.val ∧ _ + j.val < _; have := j.isLt; omega)))])
            (by rw [← he7_sig, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hnc, he7_sig])
            (by rw [← he7_tau, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hnc, he7_tau])
            (by rw [← he7_sw, liftPerm_apply_reg]; unfold triStep7SwapPerm; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hnc, he7_sw])
  -- Evaluate `triPerm16 N M γ0`
  have hp16 :
      if idx < N then
        ∃ nuJ remJ : ℕ, nuJ < 2 ^ bS ∧ remJ < 2 ^ nS ∧
          triPerm16 N M γ0 = mkTriState nF bS nS idx 0 idx nuJ remJ 0 0 0
      else
        let p := triDecode bN (idx - N)
        triPerm16 N M γ0 = mkTriState nF bS nS idx 1 (N + p.1) (N + p.2) p.1 0 0 0 := by
    let e1 := triEmb1 nF bS nS
    let e2 := triEmb2 nF bS nS hnS_F
    let e3 := triEmb3 nF bS nS bN hbN_B
    let e4a := triEmb4a nF bS nS bN hbN_S hbN_B
    let e4b := triEmb4b nF bS nS
    let e56 := triEmb56 nF bS nS
    let p1 := liftPerm e1 (triStep1Perm nF N)
    let p2 := liftPerm e2 (triStep2Perm nS N)
    let p3 := liftPerm e3 (triDecodePerm nS bN (thcTriLowZero_lt_thcNS M))
    let p4a := liftPerm e4a (triCtrlCopyPerm bN false)
    let p4b := liftPerm e4b (triCtrlCopyPerm (min nF bS) true)
    let p56 := liftPerm e56 (triStep56Perm bS N)
    -- Step 1: sets `is2 = (if N ≤ idx then 1 else 0)`
    let is2V : ZMod 2 := if N ≤ idx then 1 else 0
    let s1 := mkTriState nF bS nS idx is2V 0 0 0 0 0 0
    have hs1 : p1 γ0 = s1 := by
      have hbv : bitsVal (fun i : Fin nF ↦ γ0 (e1 (Fin.castAdd 1 i))) = idx := by
        have hfn : (fun i : Fin nF ↦ γ0 (e1 (Fin.castAdd 1 i))) =
            fun i : Fin nF ↦ ((idx.testBit i.val).toNat : ZMod 2) :=
          funext fun i ↦ by
            have he : e1 (Fin.castAdd 1 i) = triRegIdx nF bS nS i := by
              dsimp only [e1, triEmb1]; rw [QRegister.concat_apply_left]
            dsimp only [γ0]; rw [he, mkTriState_idx]
        rw [hfn, bitsVal_nat_testBit hidx_lt]
      have he1_l : ∀ i : Fin nF, e1 (Fin.castAdd 1 i) = triRegIdx nF bS nS i :=
        fun i ↦ by dsimp only [e1, triEmb1]; rw [QRegister.concat_apply_left]
      have he1_r : e1 (Fin.natAdd nF (0 : Fin 1)) = triIdxIs2 nF bS nS := by
        dsimp only [e1, triEmb1]; rw [QRegister.concat_apply_right]; rfl
      have hnot1 : ∀ q : Wire (triTargetWidth nF bS nS), nF + 1 ≤ q.val → q ∉ Set.range e1.wires :=
        fun q hq ⟨a, ha⟩ ↦ by
          revert ha
          refine Fin.addCases
            (fun i ha ↦ by
              have hv := congrArg Fin.val ha; rw [he1_l i, val_triRegIdx] at hv; have := i.isLt; omega)
            (fun j ha ↦ by
              cases Subsingleton.elim j 0
              have hv := congrArg Fin.val ha; rw [he1_r, val_triIdxIs2] at hv; omega) a
      exact triState_ext
        (fun j ↦ by
          rw [← he1_l j, liftPerm_apply_reg]
          by_cases hN : N < 2 ^ nF
          · rw [triStep1Perm_apply_of_lt hN]; unfold triStep1Fn
            rw [ite_eq_right (by simp [Fin.val_castAdd]; exact Nat.ne_of_lt j.isLt)]
            dsimp only [γ0, s1]; rw [he1_l j, mkTriState_idx, mkTriState_idx]
          · unfold triStep1Perm; rw [ite_eq_right hN]; dsimp only [Equiv.Perm.coe_one, id, γ0, s1]
            rw [he1_l j, mkTriState_idx, mkTriState_idx])
        (by
          rw [← he1_r, liftPerm_apply_reg]
          by_cases hN : N < 2 ^ nF
          · rw [triStep1Perm_apply_of_lt hN]; unfold triStep1Fn
            rw [ite_eq_left (by simp [Fin.val_natAdd])]
            rw [he1_r, hbv]
            have h0 : (fun j ↦ γ0 (e1.wires j)) (Fin.natAdd nF 0) = 0 := by
              change γ0 (e1 (Fin.natAdd nF 0)) = 0
              rw [he1_r]; dsimp only [γ0]; rw [mkTriState_is2]
            rw [h0, zero_add]
            dsimp only [s1]; rw [mkTriState_is2]
          · have hlt : idx < N := by omega
            unfold triStep1Perm; rw [ite_eq_right hN]; dsimp only [Equiv.Perm.coe_one, id, γ0, s1]
            rw [he1_r, mkTriState_is2, mkTriState_is2]; simp [is2V, Nat.not_le.mpr hlt])
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot1 _ (by change nF + 1 ≤ nF + 1 + j.val; omega))]; dsimp only [γ0, s1]; rw [mkTriState_mu, mkTriState_mu])
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot1 _ (by change nF + 1 ≤ nF + 1 + bS + j.val; omega))]; dsimp only [γ0, s1]; rw [mkTriState_nu, mkTriState_nu])
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot1 _ (by change nF + 1 ≤ nF + 1 + bS + bS + j.val; omega))]; dsimp only [γ0, s1]; rw [mkTriState_rem, mkTriState_rem])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot1 _ (by change nF + 1 ≤ nF + 1 + bS + bS + nS; omega))]; dsimp only [γ0, s1]; rw [mkTriState_sig, mkTriState_sig])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot1 _ (by change nF + 1 ≤ nF + 1 + bS + bS + nS + 1; omega))]; dsimp only [γ0, s1]; rw [mkTriState_tau, mkTriState_tau])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot1 _ (by change nF + 1 ≤ nF + 1 + bS + bS + nS + 2; omega))]; dsimp only [γ0, s1]; rw [mkTriState_sw, mkTriState_sw])
    -- Step 2: sets `rem = (idx + (2^nS - N % 2^nS)) % 2^nS`
    let rem2 := (idx % 2 ^ nS + (2 ^ nS - N % 2 ^ nS) % 2 ^ nS) % 2 ^ nS
    let s2 := mkTriState nF bS nS idx is2V 0 0 rem2 0 0 0
    have hs2 : p2 s1 = s2 := by
      have hnot2 : ∀ q : Wire (triTargetWidth nF bS nS),
          q.val < nF + 1 + bS + bS ∧ nS ≤ q.val → q ∉ Set.range e2.wires := fun q hq ⟨a, ha⟩ ↦ by
        revert ha
        refine Fin.addCases
          (fun i ha ↦ by
            have hv := congrArg Fin.val ha
            dsimp only [e2, triEmb2] at hv
            rw [QRegister.concat_apply_left, sliceReg_apply, val_triRegIdx] at hv
            have hi := i.isLt; dsimp only at hv; omega)
          (fun j ha ↦ by
            have hv := congrArg Fin.val ha
            dsimp only [e2, triEmb2] at hv
            rw [QRegister.concat_apply_right, val_triRegRem] at hv; omega) a
      have hnot2_hi : ∀ q : Wire (triTargetWidth nF bS nS),
          nF + 1 + bS + bS + nS ≤ q.val → q ∉ Set.range e2.wires := fun q hq ⟨a, ha⟩ ↦ by
        revert ha
        refine Fin.addCases
          (fun i ha ↦ by
            have hv := congrArg Fin.val ha
            dsimp only [e2, triEmb2] at hv
            rw [QRegister.concat_apply_left, sliceReg_apply, val_triRegIdx] at hv
            have hi := i.isLt; dsimp only at hv; omega)
          (fun j ha ↦ by
            have hv := congrArg Fin.val ha
            dsimp only [e2, triEmb2] at hv
            rw [QRegister.concat_apply_right, val_triRegRem] at hv
            have hj := j.isLt; omega) a
      have hbv_idx : bitsVal (fun i : Fin nS ↦ s1 (e2 (Fin.castAdd nS i))) = idx % 2 ^ nS := by
        have hfn : (fun i : Fin nS ↦ s1 (e2 (Fin.castAdd nS i))) =
            fun i : Fin nS ↦ (((idx % 2 ^ nS).testBit i.val).toNat : ZMod 2) := funext fun i ↦ by
          have he : e2 (Fin.castAdd nS i) = triRegIdx nF bS nS ⟨i.val, by omega⟩ := by
            dsimp only [e2, triEmb2]; rw [QRegister.concat_apply_left, sliceReg_apply]
            exact congrArg (triRegIdx nF bS nS) (Fin.ext (Nat.zero_add i.val))
          dsimp only [s1]; rw [he, mkTriState_idx, Nat.testBit_mod_two_pow]; simp [i.isLt]
        rw [hfn, bitsVal_nat_testBit (Nat.mod_lt _ (Nat.two_pow_pos nS))]
      exact triState_ext
        (fun j ↦ by
          by_cases hj : j.val < nS
          · have he : triRegIdx nF bS nS j = e2 (Fin.castAdd nS ⟨j.val, hj⟩) := by
              dsimp only [e2, triEmb2]; rw [QRegister.concat_apply_left, sliceReg_apply]
              exact congrArg (triRegIdx nF bS nS) (Fin.ext (Nat.zero_add j.val).symm)
            rw [he, liftPerm_apply_reg]; unfold triStep2Perm
            have hnS : 0 < nS := Nat.pos_of_ne_zero (fun h0 ↦ by omega)
            rw [ite_eq_left hnS]; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
            rw [Fin.addCases_left]; unfold cnotCopyPerm; dsimp only [Equiv.coe_fn_mk]
            rw [Fin.addCases_left, ← he]; dsimp only [s1, s2]; rw [mkTriState_idx, mkTriState_idx]
          · rw [liftPerm_apply_not_mem _ _ _ _ (hnot2 _ ⟨by change 0 + j.val < _; have := j.isLt; omega, by change nS ≤ 0 + j.val; omega⟩)]; dsimp only [s1, s2]; rw [mkTriState_idx, mkTriState_idx])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot2 _ ⟨by change nF < _; omega, by change nS ≤ nF; exact hnS_F⟩)]; dsimp only [s1, s2]; rw [mkTriState_is2, mkTriState_is2])
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot2 _ ⟨by change nF + 1 + j.val < _; have := j.isLt; omega, by change nS ≤ nF + 1 + j.val; omega⟩)]; dsimp only [s1, s2]; rw [mkTriState_mu, mkTriState_mu])
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot2 _ ⟨by change nF + 1 + bS + j.val < _; have := j.isLt; omega, by change nS ≤ nF + 1 + bS + j.val; omega⟩)]; dsimp only [s1, s2]; rw [mkTriState_nu, mkTriState_nu])
        (fun j ↦ by
          have he : triRegRem nF bS nS j = e2 (Fin.natAdd nS j) := (QRegister.concat_apply_right ..).symm
          rw [he, liftPerm_apply_reg]; unfold triStep2Perm
          have hnS : 0 < nS := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
          rw [ite_eq_left hnS]; dsimp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
          rw [Fin.addCases_right]
          have hcp_r : (fun k : Fin nS ↦ cnotCopyPerm nS (fun z ↦ s1 (e2 z)) (Fin.natAdd nS k)) =
              fun k : Fin nS ↦ s1 (e2 (Fin.castAdd nS k)) := funext fun k ↦ by
            unfold cnotCopyPerm; dsimp only [Equiv.coe_fn_mk]
            rw [Fin.addCases_right, show e2 (Fin.natAdd nS k) = triRegRem nF bS nS k from QRegister.concat_apply_right ..]
            dsimp only [s1]; rw [mkTriState_rem]; simp
          rw [hcp_r]
          have hres : bitsVal (addConstPerm nS ((2 ^ nS - N % 2 ^ nS) % 2 ^ nS)
              (fun k : Fin nS ↦ s1 (e2 (Fin.castAdd nS k)))) = rem2 := by
            rw [bitsVal_addConstPerm, hbv_idx]
          rw [← he]; dsimp only [s2]; rw [mkTriState_rem, ← hres, bitsVal_testBit_eq_nat])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot2_hi _ (by change _ ≤ nF + 1 + bS + bS + nS; omega))]; dsimp only [s1, s2]; rw [mkTriState_sig, mkTriState_sig])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot2_hi _ (by change _ ≤ nF + 1 + bS + bS + nS + 1; omega))]; dsimp only [s1, s2]; rw [mkTriState_tau, mkTriState_tau])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot2_hi _ (by change _ ≤ nF + 1 + bS + bS + nS + 2; omega))]; dsimp only [s1, s2]; rw [mkTriState_sw, mkTriState_sw])
    -- Step 3: `(rem, nu) ← triDecodePerm (rem2, 0)`
    let γ3in : BitAssignment (nS + bN) := fun x ↦ s2 (e3 x)
    let γ3out := triDecodePerm nS bN (thcTriLowZero_lt_thcNS M) γ3in
    let rem3 := bitsVal (fun i : Fin nS ↦ γ3out (Fin.castAdd bN i))
    let nu3 := bitsVal (fun j : Fin bN ↦ γ3out (Fin.natAdd nS j))
    let s3 := mkTriState nF bS nS idx is2V 0 nu3 rem3 0 0 0
    have hs3 : p3 s2 = s3 := by
      have hnot3 : ∀ q : Wire (triTargetWidth nF bS nS),
          q.val < nF + 1 + bS ∨ (nF + 1 + bS + bN ≤ q.val ∧ q.val < nF + 1 + bS + bS) ∨
            nF + 1 + bS + bS + nS ≤ q.val → q ∉ Set.range e3.wires := fun q hq ⟨a, ha⟩ ↦ by
        revert ha
        refine Fin.addCases
          (fun i ha ↦ by
            have hv := congrArg Fin.val ha
            dsimp only [e3, triEmb3] at hv
            rw [QRegister.concat_apply_left, val_triRegRem] at hv
            have hi := i.isLt; omega)
          (fun j ha ↦ by
            have hv := congrArg Fin.val ha
            dsimp only [e3, triEmb3] at hv
            rw [QRegister.concat_apply_right, sliceReg_apply, val_triRegNu] at hv
            have hj := j.isLt; dsimp only at hv; omega) a
      exact triState_ext
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inl (by change 0 + j.val < _; have := j.isLt; omega)))]; dsimp only [s2, s3]; rw [mkTriState_idx, mkTriState_idx])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inl (by change nF < _; omega)))]; dsimp only [s2, s3]; rw [mkTriState_is2, mkTriState_is2])
        (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inl (by change nF + 1 + j.val < _; have := j.isLt; omega)))]; dsimp only [s2, s3]; rw [mkTriState_mu, mkTriState_mu])
        (fun j ↦ by
          by_cases hj : j.val < bN
          · have he : triRegNu nF bS nS j = e3 (Fin.natAdd nS ⟨j.val, hj⟩) := by
              dsimp only [e3, triEmb3]; rw [QRegister.concat_apply_right, sliceReg_apply]
              exact congrArg (triRegNu nF bS nS) (Fin.ext (Nat.zero_add j.val).symm)
            rw [he, liftPerm_apply_reg, ← he]; dsimp only [s3]; rw [mkTriState_nu]
            exact (bitsVal_testBit_eq_nat (fun k : Fin bN ↦ γ3out (Fin.natAdd nS k)) ⟨j.val, hj⟩).symm
          · rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inr (Or.inl ⟨by change _ ≤ nF + 1 + bS + j.val; omega, by change nF + 1 + bS + j.val < _; have := j.isLt; omega⟩)))]; dsimp only [s2, s3]; rw [mkTriState_nu, mkTriState_nu]
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp)
        (fun j ↦ by
          have he : triRegRem nF bS nS j = e3 (Fin.castAdd bN j) := (QRegister.concat_apply_left ..).symm
          rw [he, liftPerm_apply_reg, ← he]; dsimp only [s3]; rw [mkTriState_rem]
          exact (bitsVal_testBit_eq_nat (fun k : Fin nS ↦ γ3out (Fin.castAdd bN k)) j).symm)
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS; omega))))]; dsimp only [s2, s3]; rw [mkTriState_sig, mkTriState_sig])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 1; omega))))]; dsimp only [s2, s3]; rw [mkTriState_tau, mkTriState_tau])
        (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot3 _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 2; omega))))]; dsimp only [s2, s3]; rw [mkTriState_sw, mkTriState_sw])
    -- Step 4a, 4b, 5–6 split cleanly on `idx < N` vs `N ≤ idx`!
    have hcomp : triPerm16 N M γ0 = p56 (p4b (p4a s3)) := by
      have h := triPerm16_apply N M γ0
      dsimp only at h
      rw [h, hs1, hs2, hs3]
    have he4a_0 : e4a 0 = triIdxIs2 nF bS nS := by
      change e4a (Fin.castAdd (bN + bN) 0) = _
      dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_left]; rfl
    have he4b_0 : e4b 0 = triIdxIs2 nF bS nS := by
      change e4b (Fin.castAdd (min nF bS + min nF bS) 0) = _
      dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_left]; rfl
    have he56_0 : e56 0 = triIdxIs2 nF bS nS := by
      change e56 (Fin.castAdd (bS + bS) 0) = _
      dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_left]; rfl
    rw [hcomp]
    by_cases hiN : idx < N
    · rw [ite_eq_left hiN]
      have his2 : is2V = 0 := ite_eq_right (Nat.not_le.mpr hiN)
      -- Step 4a fixes `s3` (since `is2 = 0`)
      have hs4a : p4a s3 = s3 := by
        apply funext; intro q
        by_cases hq : q ∈ Set.range e4a.wires
        · rcases hq with ⟨a, rfl⟩; rw [liftPerm_apply_reg]
          have h0 : s3 (e4a 0) = 0 := by rw [he4a_0]; dsimp only [s3]; rw [mkTriState_is2, his2]
          unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
          refine Fin.addCases (fun i ↦ by rw [Fin.addCases_left])
            (Fin.addCases (fun s ↦ by rw [Fin.addCases_right, Fin.addCases_left])
              (fun d ↦ by rw [Fin.addCases_right, Fin.addCases_right, h0]; simp)) a
        · exact liftPerm_apply_not_mem _ _ _ _ hq
      -- Step 4b sets `mu = idx` (since `is2 = 0`, `idx < N ≤ N+M ≤ 2^bS`, `idx < 2^nF`)
      have hidx_bS : idx < 2 ^ bS := by omega
      have hs4b : p4b s3 = mkTriState nF bS nS idx 0 idx nu3 rem3 0 0 0 := by
        have hnot4b : ∀ q : Wire (triTargetWidth nF bS nS),
            (min nF bS ≤ q.val ∧ q.val < nF) ∨ (nF + 1 + min nF bS ≤ q.val) → q ∉ Set.range e4b.wires :=
          fun q hq ⟨a, ha⟩ ↦ by
            revert ha
            refine Fin.addCases
              (fun i ha ↦ by
                cases Subsingleton.elim i 0
                have hv := congrArg Fin.val ha
                dsimp only [e4b, triEmb4b] at hv
                rw [QRegister.concat_apply_left, QRegister.singleton_apply, val_triIdxIs2] at hv; omega)
              (Fin.addCases
                (fun s ha ↦ by
                  have hv := congrArg Fin.val ha
                  dsimp only [e4b, triEmb4b] at hv
                  rw [QRegister.concat_apply_right, QRegister.concat_apply_left, sliceReg_apply, val_triRegIdx] at hv
                  have hs := s.isLt; dsimp only at hv; omega)
                (fun d ha ↦ by
                  have hv := congrArg Fin.val ha
                  dsimp only [e4b, triEmb4b] at hv
                  rw [QRegister.concat_apply_right, QRegister.concat_apply_right, sliceReg_apply, val_triRegMu] at hv
                  have hd := d.isLt; dsimp only at hv; omega)) a
        exact triState_ext
          (fun j ↦ by
            by_cases hj : j.val < min nF bS
            · have he : triRegIdx nF bS nS j = e4b (Fin.natAdd 1 (Fin.castAdd (min nF bS) ⟨j.val, hj⟩)) := by
                dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left, sliceReg_apply]
                exact congrArg (triRegIdx nF bS nS) (Fin.ext (Nat.zero_add j.val).symm)
              rw [he, liftPerm_apply_reg]; unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
              rw [Fin.addCases_right, Fin.addCases_left, ← he]; dsimp only [s3]; rw [mkTriState_idx, mkTriState_idx]
            · rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inl ⟨by change min nF bS ≤ 0 + j.val; omega, by change 0 + j.val < nF; rw [zero_add]; exact j.isLt⟩))]; dsimp only [s3]; rw [mkTriState_idx, mkTriState_idx])
          (by
            have he : triIdxIs2 nF bS nS = e4b (Fin.castAdd (min nF bS + min nF bS) 0) := he4b_0.symm
            rw [he, liftPerm_apply_reg]; unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
            rw [Fin.addCases_left, ← he]; dsimp only [s3]; rw [mkTriState_is2, mkTriState_is2, his2])
          (fun j ↦ by
            by_cases hj : j.val < min nF bS
            · have he : triRegMu nF bS nS j = e4b (Fin.natAdd 1 (Fin.natAdd (min nF bS) ⟨j.val, hj⟩)) := by
                dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right, sliceReg_apply]
                exact congrArg (triRegMu nF bS nS) (Fin.ext (Nat.zero_add j.val).symm)
              have hes : e4b (Fin.natAdd 1 (Fin.castAdd (min nF bS) ⟨j.val, hj⟩)) = triRegIdx nF bS nS ⟨j.val, by omega⟩ := by
                dsimp only [e4b, triEmb4b]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left, sliceReg_apply]
                exact congrArg (triRegIdx nF bS nS) (Fin.ext (Nat.zero_add j.val))
              have h0 : s3 (e4b 0) = 0 := by rw [he4b_0]; dsimp only [s3]; rw [mkTriState_is2, his2]
              rw [he, liftPerm_apply_reg]; unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
              rw [Fin.addCases_right, Fin.addCases_right, ← he, hes, h0]; dsimp only [s3]; rw [mkTriState_mu, mkTriState_idx, mkTriState_mu]; simp
            · rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inr (by change _ ≤ nF + 1 + j.val; omega)))]; dsimp only [s3]; rw [mkTriState_mu, mkTriState_mu]
              rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show idx < 2 ^ min nF bS by
                by_cases hle : nF ≤ bS
                · rw [min_eq_left hle]; exact hidx_lt
                · rw [min_eq_right (by omega)]; exact hidx_bS) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp)
          (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inr (by change _ ≤ nF + 1 + bS + j.val; omega)))]; dsimp only [s3]; rw [mkTriState_nu, mkTriState_nu])
          (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + j.val; omega)))]; dsimp only [s3]; rw [mkTriState_rem, mkTriState_rem])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS; omega)))]; dsimp only [s3]; rw [mkTriState_sig, mkTriState_sig])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 1; omega)))]; dsimp only [s3]; rw [mkTriState_tau, mkTriState_tau])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4b _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 2; omega)))]; dsimp only [s3]; rw [mkTriState_sw, mkTriState_sw])
      -- Step 5–6 fixes state (since `is2 = 0`)
      have hs56 : p56 (mkTriState nF bS nS idx 0 idx nu3 rem3 0 0 0) =
          mkTriState nF bS nS idx 0 idx nu3 rem3 0 0 0 := by
        apply funext; intro q
        by_cases hq : q ∈ Set.range e56.wires
        · rcases hq with ⟨a, rfl⟩; rw [liftPerm_apply_reg]
          have h0 : mkTriState nF bS nS idx 0 idx nu3 rem3 0 0 0 (e56 0) = 0 := by
            rw [he56_0, mkTriState_is2]
          unfold triStep56Perm; dsimp only
          by_cases hbS : 0 < bS
          · rw [ite_eq_left hbS]; dsimp only [Equiv.coe_fn_mk]
            refine Fin.addCases (fun i ↦ by rw [Fin.addCases_left])
              (Fin.addCases
                (fun m ↦ by
                  rw [Fin.addCases_right, Fin.addCases_left]
                  simp only [h0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, addConstPerm_zero]
                  rfl)
                (fun u ↦ by
                  rw [Fin.addCases_right, Fin.addCases_right]
                  simp only [h0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, addConstPerm_zero]
                  rfl)) a
          · rw [ite_eq_right hbS]; rfl
        · exact liftPerm_apply_not_mem _ _ _ _ hq
      rw [hs4a, hs4b, hs56]
      exact ⟨nu3, rem3, lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) hbN_B), bitsVal_lt _, rfl⟩
    · rw [ite_eq_right hiN]
      have hgeN : N ≤ idx := by omega
      have his2 : is2V = 1 := ite_eq_left hgeN
      have hs_lt : idx - N < M * (M + 1) / 2 := by unfold thcNumTerms at hidx; omega
      have htri_lt_nS : M * (M + 1) / 2 ≤ 2 ^ nS := Nat.le_pow_clog (by decide) _
      have hrem2_eq : rem2 = idx - N := by
        dsimp only [rem2]
        have h1 : (idx % 2 ^ nS + (2 ^ nS - N % 2 ^ nS) % 2 ^ nS) % 2 ^ nS =
            (idx + (2 ^ nS - N % 2 ^ nS)) % 2 ^ nS := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        have hN_lt : N < 2 ^ nF := lt_of_le_of_lt hgeN hidx_lt
        rw [h1]
        have : (idx + (2 ^ nS - N % 2 ^ nS)) % 2 ^ nS = (idx - N) % 2 ^ nS := by
          have hNmod : N % 2 ^ nS < 2 ^ nS := Nat.mod_lt _ (Nat.two_pow_pos nS)
          have hdiv : N = N % 2 ^ nS + 2 ^ nS * (N / 2 ^ nS) := (Nat.mod_add_div N (2 ^ nS)).symm
          have hidx_eq : idx + (2 ^ nS - N % 2 ^ nS) = (idx - N) + 2 ^ nS * (N / 2 ^ nS + 1) := by
            have := Nat.mul_add (2 ^ nS) (N / 2 ^ nS) 1; omega
          rw [hidx_eq, Nat.add_mul_mod_self_left]
        rw [this, Nat.mod_eq_of_lt (lt_of_lt_of_le hs_lt htri_lt_nS)]
      have hdec : (rem3, nu3) = triDecode bN (idx - N) := by
        have h0 : ∀ k : Fin bN, γ3in (Fin.natAdd nS k) = 0 := fun k ↦ by
          dsimp only [γ3in, e3, triEmb3]
          rw [QRegister.concat_apply_right, sliceReg_apply]
          dsimp only [s2]; rw [mkTriState_nu]; simp
        have hbv_r : bitsVal (fun i : Fin nS ↦ γ3in (Fin.castAdd bN i)) = idx - N := by
          have hfn : (fun i : Fin nS ↦ γ3in (Fin.castAdd bN i)) =
              fun i : Fin nS ↦ ((rem2.testBit i.val).toNat : ZMod 2) := funext fun i ↦ by
            dsimp only [γ3in, e3, triEmb3]
            rw [QRegister.concat_apply_left]
            dsimp only [s2]; rw [mkTriState_rem]
          rw [hfn, bitsVal_nat_testBit (by rw [hrem2_eq]; exact lt_of_lt_of_le hs_lt htri_lt_nS), hrem2_eq]
        have h := triDecodePerm_apply_zero_of_lt_triM M (thcTriLowZero_lt_thcNS M) γ3in h0 (by rwa [hbv_r])
        rw [hbv_r] at h; exact h
      have hmu_eq : rem3 = (triDecode bN (idx - N)).1 := congrArg Prod.fst hdec
      have hnu_eq : nu3 = (triDecode bN (idx - N)).2 := congrArg Prod.snd hdec
      have htri_spec := flatToTri_spec hs_lt; dsimp only at htri_spec
      have hmu_lt_bN : rem3 < 2 ^ bN := by rw [hmu_eq]; exact lt_of_lt_of_le (lt_of_le_of_lt htri_spec.2.1 htri_spec.2.2) (Nat.le_pow_clog (by decide) M)
      have hmu_lt_M : rem3 < M := by rw [hmu_eq]; exact lt_of_le_of_lt htri_spec.2.1 htri_spec.2.2
      have hnu_lt_M : nu3 < M := by rw [hnu_eq]; exact htri_spec.2.2
      -- Step 4a copies `rem3` into `mu` (since `is2 = 1`)
      have hs4a : p4a s3 = mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0 := by
        have hnot4a : ∀ q : Wire (triTargetWidth nF bS nS),
            q.val < nF ∨ (nF + 1 + bN ≤ q.val ∧ q.val < nF + 1 + bS + bS) ∨ (nF + 1 + bS + bS + bN ≤ q.val) →
            q ∉ Set.range e4a.wires := fun q hq ⟨a, ha⟩ ↦ by
          revert ha
          refine Fin.addCases
            (fun i ha ↦ by
              cases Subsingleton.elim i 0
              have hv := congrArg Fin.val ha
              dsimp only [e4a, triEmb4a] at hv
              rw [QRegister.concat_apply_left, QRegister.singleton_apply, val_triIdxIs2] at hv; omega)
            (Fin.addCases
              (fun s ha ↦ by
                have hv := congrArg Fin.val ha
                dsimp only [e4a, triEmb4a] at hv
                rw [QRegister.concat_apply_right, QRegister.concat_apply_left, sliceReg_apply, val_triRegRem] at hv
                have hs := s.isLt
                have : nF + 1 + bS + bS + s.val = q.val := by simpa using hv
                omega)
              (fun d ha ↦ by
                have hv := congrArg Fin.val ha
                dsimp only [e4a, triEmb4a] at hv
                rw [QRegister.concat_apply_right, QRegister.concat_apply_right, sliceReg_apply, val_triRegMu] at hv
                have hd := d.isLt
                have : nF + 1 + d.val = q.val := by simpa using hv
                omega)) a
        exact triState_ext
          (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inl (by change 0 + j.val < nF; rw [zero_add]; exact j.isLt)))]; dsimp only [s3]; rw [mkTriState_idx, mkTriState_idx])
          (by
            have he : triIdxIs2 nF bS nS = e4a (Fin.castAdd (bN + bN) 0) := he4a_0.symm
            rw [he, liftPerm_apply_reg]; unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
            rw [Fin.addCases_left, ← he]; dsimp only [s3]; rw [mkTriState_is2, mkTriState_is2, his2])
          (fun j ↦ by
            by_cases hj : j.val < bN
            · have he : triRegMu nF bS nS j = e4a (Fin.natAdd 1 (Fin.natAdd bN ⟨j.val, hj⟩)) := by
                dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right, sliceReg_apply]
                exact congrArg (triRegMu nF bS nS) (Fin.ext (Nat.zero_add j.val).symm)
              have hes : e4a (Fin.natAdd 1 (Fin.castAdd bN ⟨j.val, hj⟩)) = triRegRem nF bS nS ⟨j.val, by omega⟩ := by
                dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left, sliceReg_apply]
                exact congrArg (triRegRem nF bS nS) (Fin.ext (Nat.zero_add j.val))
              have h0 : s3 (e4a 0) = 1 := by rw [he4a_0]; dsimp only [s3]; rw [mkTriState_is2, his2]
              rw [he, liftPerm_apply_reg]; unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
              rw [Fin.addCases_right, Fin.addCases_right, ← he, hes, h0]; dsimp only [s3]; rw [mkTriState_mu, mkTriState_rem, mkTriState_mu]; simp
            · rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inr (Or.inl ⟨by change _ ≤ nF + 1 + j.val; omega, by change nF + 1 + j.val < _; have := j.isLt; omega⟩)))]; dsimp only [s3]; rw [mkTriState_mu, mkTriState_mu]
              rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hmu_lt_bN (Nat.pow_le_pow_right (by decide) (by omega)))]; simp)
          (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inr (Or.inl ⟨by change _ ≤ nF + 1 + bS + j.val; omega, by change nF + 1 + bS + j.val < _; have := j.isLt; omega⟩)))]; dsimp only [s3]; rw [mkTriState_nu, mkTriState_nu])
          (fun j ↦ by
            by_cases hj : j.val < bN
            · have he : triRegRem nF bS nS j = e4a (Fin.natAdd 1 (Fin.castAdd bN ⟨j.val, hj⟩)) := by
                dsimp only [e4a, triEmb4a]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left, sliceReg_apply]
                exact congrArg (triRegRem nF bS nS) (Fin.ext (Nat.zero_add j.val).symm)
              rw [he, liftPerm_apply_reg]; unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
              rw [Fin.addCases_right, Fin.addCases_left, ← he]; dsimp only [s3]; rw [mkTriState_rem, mkTriState_rem]
            · rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + j.val; omega))))]; dsimp only [s3]; rw [mkTriState_rem, mkTriState_rem])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS; omega))))]; dsimp only [s3]; rw [mkTriState_sig, mkTriState_sig])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 1; omega))))]; dsimp only [s3]; rw [mkTriState_tau, mkTriState_tau])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot4a _ (Or.inr (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 2; omega))))]; dsimp only [s3]; rw [mkTriState_sw, mkTriState_sw])
      -- Step 4b fixes state (since `is2 = 1`)
      have hs4b : p4b (mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0) =
          mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0 := by
        apply funext; intro q
        by_cases hq : q ∈ Set.range e4b.wires
        · rcases hq with ⟨a, rfl⟩; rw [liftPerm_apply_reg]
          have h0 : mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0 (e4b 0) = 1 := by
            rw [he4b_0, mkTriState_is2]
          unfold triCtrlCopyPerm; dsimp only [Equiv.coe_fn_mk]
          refine Fin.addCases (fun i ↦ by rw [Fin.addCases_left])
            (Fin.addCases (fun s ↦ by rw [Fin.addCases_right, Fin.addCases_left])
              (fun d ↦ by rw [Fin.addCases_right, Fin.addCases_right, h0]; simp [CharTwo.add_self_eq_zero])) a
        · exact liftPerm_apply_not_mem _ _ _ _ hq
      -- Step 5–6 adds `N` to both `rMu` and `rNu` (since `is2 = 1`)
      have hs56 : p56 (mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0) =
          mkTriState nF bS nS idx 1 (N + rem3) (N + nu3) rem3 0 0 0 := by
        by_cases hbS_pos : 0 < bS
        swap
        · have hbS0 : bS = 0 := by omega
          have hNM1 : N + M ≤ 1 := by have : N + M ≤ 2 ^ bS := hK_le; rw [hbS0] at this; simpa using this
          have hN0 : N = 0 := by
            by_contra hNne
            have : M = 0 := by omega
            subst this; simp at hs_lt
          have hr0 : rem3 = 0 := by omega
          have hn0 : nu3 = 0 := by omega
          rw [hN0, hr0, hn0, add_zero]
          apply funext; intro q
          by_cases hq : q ∈ Set.range e56.wires
          · rcases hq with ⟨a, rfl⟩; rw [liftPerm_apply_reg]; unfold triStep56Perm; rw [ite_eq_right hbS_pos]; rfl
          · exact liftPerm_apply_not_mem _ _ _ _ hq
        have hnot56 : ∀ q : Wire (triTargetWidth nF bS nS),
            q.val < nF ∨ nF + 1 + bS + bS ≤ q.val → q ∉ Set.range e56.wires := fun q hq ⟨a, ha⟩ ↦ by
          revert ha
          refine Fin.addCases
            (fun i ha ↦ by
              cases Subsingleton.elim i 0
              have hv := congrArg Fin.val ha
              dsimp only [e56, triEmb56] at hv
              rw [QRegister.concat_apply_left, QRegister.singleton_apply, val_triIdxIs2] at hv; omega)
            (Fin.addCases
              (fun m ha ↦ by
                have hv := congrArg Fin.val ha
                dsimp only [e56, triEmb56] at hv
                rw [QRegister.concat_apply_right, QRegister.concat_apply_left, val_triRegMu] at hv
                have hm := m.isLt; omega)
              (fun u ha ↦ by
                have hv := congrArg Fin.val ha
                dsimp only [e56, triEmb56] at hv
                rw [QRegister.concat_apply_right, QRegister.concat_apply_right, val_triRegNu] at hv
                have hu := u.isLt; omega)) a
        have h0 : mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0 (e56 0) = 1 := by
          rw [he56_0, mkTriState_is2]
        have hadd_bS : ∀ x : ℕ, x + N < 2 ^ bS →
            bitsVal (addConstPerm bS N fun k : Fin bS ↦ ((x.testBit k.val).toNat : ZMod 2)) = N + x := fun x hx ↦ by
          rw [bitsVal_addConstPerm, bitsVal_nat_testBit (by omega), Nat.mod_eq_of_lt hx, add_comm]
        exact triState_ext
          (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot56 _ (Or.inl (by change 0 + j.val < nF; rw [zero_add]; exact j.isLt))), mkTriState_idx, mkTriState_idx])
          (by
            have he : triIdxIs2 nF bS nS = e56 (Fin.castAdd (bS + bS) 0) := he56_0.symm
            rw [he, liftPerm_apply_reg]; unfold triStep56Perm; rw [ite_eq_left hbS_pos]
            dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_left, ← he, mkTriState_is2, mkTriState_is2])
          (fun j ↦ by
            have he : triRegMu nF bS nS j = e56 (Fin.natAdd 1 (Fin.castAdd bS j)) := by
              dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
            rw [he, liftPerm_apply_reg]; unfold triStep56Perm; rw [ite_eq_left hbS_pos]
            dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_right, Fin.addCases_left]
            simp only [h0, ↓reduceIte, Bool.false_eq_true]
            have hm_fn : (fun x : Fin bS ↦ mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0 (e56 (Fin.natAdd 1 (Fin.castAdd bS x)))) =
                fun x : Fin bS ↦ ((rem3.testBit x.val).toNat : ZMod 2) := funext fun x ↦ by
              rw [show e56 (Fin.natAdd 1 (Fin.castAdd bS x)) = triRegMu nF bS nS x from by
                dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left], mkTriState_mu]
            rw [hm_fn, ← he, mkTriState_mu, ← hadd_bS rem3 (by omega), bitsVal_testBit_eq_nat])
          (fun j ↦ by
            have he : triRegNu nF bS nS j = e56 (Fin.natAdd 1 (Fin.natAdd bS j)) := by
              dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
            rw [he, liftPerm_apply_reg]; unfold triStep56Perm; rw [ite_eq_left hbS_pos]
            dsimp only [Equiv.coe_fn_mk]; rw [Fin.addCases_right, Fin.addCases_right]
            simp only [h0, ↓reduceIte, Bool.false_eq_true]
            have hn_fn : (fun x : Fin bS ↦ mkTriState nF bS nS idx 1 rem3 nu3 rem3 0 0 0 (e56 (Fin.natAdd 1 (Fin.natAdd bS x)))) =
                fun x : Fin bS ↦ ((nu3.testBit x.val).toNat : ZMod 2) := funext fun x ↦ by
              rw [show e56 (Fin.natAdd 1 (Fin.natAdd bS x)) = triRegNu nF bS nS x from by
                dsimp only [e56, triEmb56]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right], mkTriState_nu]
            rw [hn_fn, ← he, mkTriState_nu, ← hadd_bS nu3 (by omega), bitsVal_testBit_eq_nat])
          (fun j ↦ by rw [liftPerm_apply_not_mem _ _ _ _ (hnot56 _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + j.val; omega))), mkTriState_rem, mkTriState_rem])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot56 _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS; omega))), mkTriState_sig, mkTriState_sig])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot56 _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 1; omega))), mkTriState_tau, mkTriState_tau])
          (by rw [liftPerm_apply_not_mem _ _ _ _ (hnot56 _ (Or.inr (by change _ ≤ nF + 1 + bS + bS + nS + 2; omega))), mkTriState_sw, mkTriState_sw])
      rw [hs4a, hs4b, hs56, hmu_eq, hnu_eq]
  -- Combine `hp16` and `hstep7`!
  unfold triSymmUnitary
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, bpu_ket_ts]
  by_cases hiN : idx < N
  · rw [ite_eq_left hiN] at hp16 ⊢
    rcases hp16 with ⟨nuJ, remJ, hnuJ, _, hstate⟩
    refine ⟨nuJ, remJ, ?_⟩
    rw [hstate, hstep7 idx 0 idx nuJ remJ (by omega) hnuJ]
    simp
  · rw [ite_eq_right hiN] at hp16 ⊢
    dsimp only at hp16 ⊢
    have htri := flatToTri_spec (M := M) (s := idx - N) (by unfold thcNumTerms at hidx; omega)
    have hle12 : (triDecode bN (idx - N)).1 ≤ (triDecode bN (idx - N)).2 := htri.2.1
    have hlt2M : (triDecode bN (idx - N)).2 < M := htri.2.2
    rw [hp16, hstep7 idx 1 (N + (triDecode bN (idx - N)).1) (N + (triDecode bN (idx - N)).2)
      (triDecode bN (idx - N)).1 (by omega) (by omega)]
    exact congrArg ((√(8 : ℝ) : ℂ)⁻¹ • ·)
      (Finset.sum_congr rfl fun sig _ ↦ Finset.sum_congr rfl fun tau _ ↦
        Finset.sum_congr rfl fun sw _ ↦ by rcases bit_cases sw with rfl | rfl <;> simp)

end QuantumComputation.THC
