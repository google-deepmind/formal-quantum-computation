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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareFlat

/-!
# Exact Statevector Action of `flatAliasUnitary`

1. `flatQroamUnitary_is_perm`: `flatQroamUnitary` is a pure bit permutation fixing wire `0`.
2. `flatAliasUnitary_comm_proj_good`: `flatAliasUnitary` commutes with measuring `faIdxGood`.
3. `mkFaState` + `flatAliasUnitary_apply_good`: exact alias-sampling superposition for
   `isGoodBar = 1, i < d`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit QuantumComputation.Specs
open scoped Matrix Real

/-! ## Section 1: `flatAliasUnitary` Commutes with Measuring `faIdxGood` -/

theorem flatQroamUnitary_is_perm (r ru bPh wQ d : ℕ) (tbl : ℕ → ℕ) :
    ∃ p : Equiv.Perm (BitAssignment (1 + ((r + (ru + bPh)) + wQ))),
      (∀ γ, p γ 0 = γ 0) ∧
      flatQroamUnitary r ru bPh wQ d tbl = bitPermUnitary p := by
  unfold flatQroamUnitary; dsimp only
  split_ifs with hcond
  · refine ⟨_, fun γ ↦ ?_, rfl⟩
    change (if γ 0 = 1 then _ else γ) 0 = γ 0
    split_ifs with hc
    · dsimp only
      rw [dite_eq_right (by rintro ⟨b, hb⟩; have := congrArg Fin.val hb; simp [Fin.val_natAdd] at this)]
    · rfl
  · refine ⟨_, fun γ ↦ ?_, rfl⟩
    change (if γ 0 = 1 then _ else γ) 0 = γ 0
    split_ifs with hc
    · dsimp only
      rw [dite_eq_right (by rintro ⟨b, hb⟩; have := congrArg Fin.val hb; simp [Fin.val_natAdd] at this)]
    · rfl

private theorem cswap3_mulVec_ket (α : BitAssignment 3) :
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

private theorem embed_perm_ket_eq {k n : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k))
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

private theorem ket_proj_singleton {n : ℕ} (q : Wire n) (outcome : Fin (2 ^ 1))
    (α : BitAssignment n) :
    (QRegister.singleton q).basisOutcomeProjector outcome *ᵥ ket α =
      if α q = basisBits 1 outcome 0 then ket α else 0 := by
  have heq : (QRegister.singleton q).extractIndex ((basisBits n).symm α) = outcome ↔
      α q = basisBits 1 outcome 0 := by
    constructor
    · intro h
      have h0 := congrArg (fun x ↦ basisBits 1 x 0) h
      simpa [QRegister.extractIndex, QRegister.singleton_apply] using h0
    · intro h
      apply (basisBits 1).injective; funext i; fin_cases i
      simpa [QRegister.extractIndex, QRegister.singleton_apply] using h
  rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
  by_cases h : α q = basisBits 1 outcome 0 <;> simp [h, heq]

private theorem comm_proj_embed_disjoint {k n : ℕ} (q : Wire n) (outcome : Fin (2 ^ 1))
    (reg : QRegister k n) (U : Unitary (2 ^ k)) (hne : ∀ j : Fin k, reg j ≠ q) :
    (QRegister.singleton q).basisOutcomeProjector outcome * (reg.embedUnitary U).1 =
      (reg.embedUnitary U).1 * (QRegister.singleton q).basisOutcomeProjector outcome := by
  have hmem : q ∉ Set.range reg.wires := by rintro ⟨j, hj⟩; exact hne j hj
  apply matrix_ext_ket; intro γ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_proj_singleton]
  rw [embedUnitary_mulVec_ket, Matrix.mulVec_sum]
  have hpres : ∀ l : Fin (2 ^ k), writeReg γ reg (basisBits k l) q = γ q :=
    fun l ↦ writeReg_apply_of_not_mem γ reg _ q hmem
  by_cases hγ : γ q = basisBits 1 outcome 0
  · rw [if_pos hγ, embedUnitary_mulVec_ket]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, ket_proj_singleton, hpres l, if_pos hγ]
  · rw [if_neg hγ, Matrix.mulVec_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, ket_proj_singleton, hpres l, if_neg hγ, smul_zero]

theorem flatAliasUnitary_comm_proj_good (r ru bPh aleph d : ℕ) (tbl : ℕ → ℕ)
    (outcome : Fin (2 ^ 1)) :
    let P := (QRegister.singleton (faIdxGood r ru bPh aleph)).basisOutcomeProjector outcome
    P * (flatAliasUnitary r ru bPh aleph d tbl).1 =
      (flatAliasUnitary r ru bPh aleph d tbl).1 * P := by
  intro P
  have hc1 := comm_proj_embed_disjoint (faIdxGood r ru bPh aleph) outcome
    (faRegCoin r ru bPh aleph) (hadAll (QRegister.whole aleph)).eval fun j h ↦ by
      have hv := congrArg Fin.val h
      change 1 + (r + (ru + bPh)) + j.val = 0 at hv; omega
  have hc2 : P * ((faRegQroam r ru bPh aleph).embedUnitary
        (flatQroamUnitary r ru bPh (aleph + (r + (ru + bPh)) + 1 + 1) d tbl)).1 =
      ((faRegQroam r ru bPh aleph).embedUnitary
        (flatQroamUnitary r ru bPh (aleph + (r + (ru + bPh)) + 1 + 1) d tbl)).1 * P := by
    obtain ⟨p, hp0, hpeq⟩ := flatQroamUnitary_is_perm r ru bPh (aleph + (r + (ru + bPh)) + 1 + 1) d tbl
    rw [hpeq]
    apply matrix_ext_ket; intro γ
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_proj_singleton,
        embedUnitary_bitPermUnitary_mulVec_ket]
    have h0 : faRegQroam r ru bPh aleph 0 = faIdxGood r ru bPh aleph :=
      Fin.ext (by rw [faRegQroam_val]; simp; rfl)
    have hpres : writeReg γ (faRegQroam r ru bPh aleph) (p fun j ↦ γ (faRegQroam r ru bPh aleph j))
        (faIdxGood r ru bPh aleph) = γ (faIdxGood r ru bPh aleph) := by
      rw [← h0, writeReg_apply_reg, hp0]
    by_cases hγ : γ (faIdxGood r ru bPh aleph) = basisBits 1 outcome 0
    · rw [if_pos hγ, embedUnitary_bitPermUnitary_mulVec_ket, ket_proj_singleton, hpres, if_pos hγ]
    · rw [if_neg hγ, Matrix.mulVec_zero, ket_proj_singleton, hpres, if_neg hγ]
  have hc3 := comm_proj_embed_disjoint (faIdxGood r ru bPh aleph) outcome
    (faRegCmp r ru bPh aleph) (cmpLtUnitary aleph) fun j h ↦ by
      have hv := congrArg Fin.val h; rw [faRegCmp_val] at hv
      change _ = 0 at hv; split_ifs at hv <;> omega
  have hc4 := comm_proj_embed_disjoint (faIdxGood r ru bPh aleph) outcome
    (QRegister.singleton (faIdxSw r ru bPh aleph)) (Circuit.X (0 : Wire 1)).eval fun j h ↦ by
      fin_cases j; have hv := congrArg Fin.val h; dsimp [faIdxSw, faIdxGood] at hv; omega
  have hc5 := comm_proj_embed_disjoint (faIdxGood r ru bPh aleph) outcome
    (faRegCswap r ru bPh aleph) (bitPermUnitary (cswapRegPerm (r + (ru + bPh)))) fun j h ↦ by
      have hv := congrArg Fin.val h; rw [faRegCswap_val] at hv
      change _ = 0 at hv; split_ifs at hv <;> omega
  have hc6 := comm_proj_embed_disjoint (faIdxGood r ru bPh aleph) outcome
    (faRegCSign r ru bPh aleph)
    (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval fun j h ↦ by
      have hv := congrArg Fin.val h
      fin_cases j <;> change _ = 0 at hv <;>
        dsimp only [faRegCSign, faIdxSw, faIdxS0, faIdxS1] at hv <;> simp at hv <;> omega
  have hc7 := comm_proj_embed_disjoint (faIdxGood r ru bPh aleph) outcome
    (faRegCnot r ru bPh aleph) (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval fun j h ↦ by
      have hv := congrArg Fin.val h
      fin_cases j
      · change 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) = 0 at hv; omega
      · change 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 3 = 0 at hv; omega
  have hmul : ∀ {M N : Operator (2 ^ flatAliasWidth r ru bPh aleph)},
      P * M = M * P → P * N = N * P → P * (M * N) = (M * N) * P := fun hM hN ↦ by
    rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, hN, ← Matrix.mul_assoc]
  unfold flatAliasUnitary; dsimp only
  simp only [Submonoid.coe_mul]
  exact hmul hc7 (hmul hc6 (hmul hc5 (hmul hc4 (hmul hc3 (hmul hc2 hc1)))))

/-! ## Section 2: Clean `mkFaState` Builder and Exact `flatAliasUnitary_apply_good` -/

/-- Construct a `flatAliasWidth` basis state from its 9 named fields. -/
def mkFaState (r ru bPh aleph : ℕ) (good : ZMod 2) (idxVal : ℕ) (coin : BitAssignment aleph)
    (keepVal altVal : ℕ) (s0 s1 sw sgn : ZMod 2) :
    BitAssignment (flatAliasWidth r ru bPh aleph) :=
  let nF := r + (ru + bPh)
  fun q ↦
    if q.val = 0 then good
    else if _ : q.val < 1 + nF then ((idxVal.testBit (q.val - 1)).toNat : ZMod 2)
    else if _ : q.val < 1 + nF + aleph then coin ⟨q.val - (1 + nF), by omega⟩
    else if q.val < 1 + nF + aleph + aleph then ((keepVal.testBit (q.val - (1 + nF + aleph))).toNat : ZMod 2)
    else if q.val < 1 + nF + aleph + aleph + nF then ((altVal.testBit (q.val - (1 + nF + aleph + aleph))).toNat : ZMod 2)
    else if q.val = 1 + nF + aleph + aleph + nF then s0
    else if q.val = 1 + nF + aleph + aleph + nF + 1 then s1
    else if q.val = 1 + nF + aleph + aleph + nF + 2 then sw
    else sgn

/-- Unfold `mkFaState` into a field check by coordinate `q.val`. -/
private theorem mkFaState_eval (r ru bPh aleph : ℕ) (good : ZMod 2) (idxVal : ℕ)
    (coin : BitAssignment aleph) (keepVal altVal : ℕ) (s0 s1 sw sgn : ZMod 2)
    (q : Wire (flatAliasWidth r ru bPh aleph)) :
    mkFaState r ru bPh aleph good idxVal coin keepVal altVal s0 s1 sw sgn q =
      if q.val = 0 then good
      else if _ : q.val < 1 + (r + (ru + bPh)) then ((idxVal.testBit (q.val - 1)).toNat : ZMod 2)
      else if _ : q.val < 1 + (r + (ru + bPh)) + aleph then coin ⟨q.val - (1 + (r + (ru + bPh))), by omega⟩
      else if q.val < 1 + (r + (ru + bPh)) + aleph + aleph then ((keepVal.testBit (q.val - (1 + (r + (ru + bPh)) + aleph))).toNat : ZMod 2)
      else if q.val < 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) then ((altVal.testBit (q.val - (1 + (r + (ru + bPh)) + aleph + aleph))).toNat : ZMod 2)
      else if q.val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) then s0
      else if q.val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 1 then s1
      else if q.val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 2 then sw
      else sgn := rfl

@[simp] private theorem mkFaState_good (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faIdxGood r ru bPh aleph) = g := by
  rw [mkFaState_eval]; change (if 0 = 0 then _ else _) = _; simp

@[simp] private theorem mkFaState_idx (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) (j : Fin (r + (ru + bPh))) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faRegIdx r ru bPh aleph j) =
      ((i.testBit j.val).toNat : ZMod 2) := by
  have hj := j.isLt
  have hv : (faRegIdx r ru bPh aleph j).val = 1 + j.val := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg (fun m ↦ ((i.testBit m).toNat : ZMod 2)) (by change 1 + j.val - 1 = j.val; omega)

@[simp] private theorem mkFaState_coin (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) (j : Fin aleph) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faRegCoin r ru bPh aleph j) = c j := by
  have hj := j.isLt
  have hv : (faRegCoin r ru bPh aleph j).val = 1 + (r + (ru + bPh)) + j.val := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

@[simp] private theorem mkFaState_keep (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) (j : Fin aleph) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faRegKeep r ru bPh aleph j) =
      ((k.testBit j.val).toNat : ZMod 2) := by
  have hj := j.isLt
  have hv : (faRegKeep r ru bPh aleph j).val = 1 + (r + (ru + bPh)) + aleph + j.val := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_left (by omega)]
  exact congrArg (fun m ↦ ((k.testBit m).toNat : ZMod 2))
    (by change 1 + (r + (ru + bPh)) + aleph + j.val - (1 + (r + (ru + bPh)) + aleph) = j.val; omega)

@[simp] private theorem mkFaState_alt (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) (j : Fin (r + (ru + bPh))) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faRegAlt r ru bPh aleph j) =
      ((a.testBit j.val).toNat : ZMod 2) := by
  have hj := j.isLt
  have hv : (faRegAlt r ru bPh aleph j).val = 1 + (r + (ru + bPh)) + aleph + aleph + j.val := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  exact congrArg (fun m ↦ ((a.testBit m).toNat : ZMod 2))
    (by change 1 + (r + (ru + bPh)) + aleph + aleph + j.val - (1 + (r + (ru + bPh)) + aleph + aleph) = j.val; omega)

@[simp] private theorem mkFaState_s0 (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faIdxS0 r ru bPh aleph) = s0 := by
  have hv : (faIdxS0 r ru bPh aleph).val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hv]

@[simp] private theorem mkFaState_s1 (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faIdxS1 r ru bPh aleph) = s1 := by
  have hv : (faIdxS1 r ru bPh aleph).val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 1 := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hv]

@[simp] private theorem mkFaState_sw (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faIdxSw r ru bPh aleph) = sw := by
  have hv : (faIdxSw r ru bPh aleph).val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 2 := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hv]

@[simp] private theorem mkFaState_sgn (r ru bPh aleph : ℕ) (g : ZMod 2) (i : ℕ)
    (c : BitAssignment aleph) (k a : ℕ) (s0 s1 sw sg : ZMod 2) :
    mkFaState r ru bPh aleph g i c k a s0 s1 sw sg (faIdxSgn r ru bPh aleph) = sg := by
  have hv : (faIdxSgn r ru bPh aleph).val = 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 3 := rfl
  rw [mkFaState_eval, ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Two `BitAssignment`s on `flatAliasWidth` are equal if they agree on all 9 named fields. -/
private theorem faState_ext {r ru bPh aleph : ℕ}
    {f g : BitAssignment (flatAliasWidth r ru bPh aleph)}
    (hg : f (faIdxGood r ru bPh aleph) = g (faIdxGood r ru bPh aleph))
    (hi : ∀ j, f (faRegIdx r ru bPh aleph j) = g (faRegIdx r ru bPh aleph j))
    (hc : ∀ j, f (faRegCoin r ru bPh aleph j) = g (faRegCoin r ru bPh aleph j))
    (hk : ∀ j, f (faRegKeep r ru bPh aleph j) = g (faRegKeep r ru bPh aleph j))
    (ha : ∀ j, f (faRegAlt r ru bPh aleph j) = g (faRegAlt r ru bPh aleph j))
    (hs0 : f (faIdxS0 r ru bPh aleph) = g (faIdxS0 r ru bPh aleph))
    (hs1 : f (faIdxS1 r ru bPh aleph) = g (faIdxS1 r ru bPh aleph))
    (hsw : f (faIdxSw r ru bPh aleph) = g (faIdxSw r ru bPh aleph))
    (hsg : f (faIdxSgn r ru bPh aleph) = g (faIdxSgn r ru bPh aleph)) : f = g := by
  set nF := r + (ru + bPh)
  funext q; have hq := q.isLt; unfold flatAliasWidth at hq
  by_cases h0 : q.val = 0
  · exact (show q = faIdxGood r ru bPh aleph from Fin.ext h0) ▸ hg
  · by_cases h1 : q.val < 1 + nF
    · exact (show q = faRegIdx r ru bPh aleph ⟨q.val - 1, by omega⟩ from
        Fin.ext (by change q.val = 1 + (q.val - 1); omega)) ▸ hi ⟨q.val - 1, by omega⟩
    · by_cases h2 : q.val < 1 + nF + aleph
      · exact (show q = faRegCoin r ru bPh aleph ⟨q.val - (1 + nF), by omega⟩ from
          Fin.ext (by change q.val = 1 + nF + (q.val - (1 + nF)); omega)) ▸
          hc ⟨q.val - (1 + nF), by omega⟩
      · by_cases h3 : q.val < 1 + nF + aleph + aleph
        · exact (show q = faRegKeep r ru bPh aleph ⟨q.val - (1 + nF + aleph), by omega⟩ from
            Fin.ext (by change q.val = 1 + nF + aleph + (q.val - (1 + nF + aleph)); omega)) ▸
            hk ⟨q.val - (1 + nF + aleph), by omega⟩
        · by_cases h4 : q.val < 1 + nF + aleph + aleph + nF
          · exact (show q = faRegAlt r ru bPh aleph ⟨q.val - (1 + nF + aleph + aleph), by omega⟩ from
              Fin.ext (by change q.val = 1 + nF + aleph + aleph + (q.val - (1 + nF + aleph + aleph)); omega)) ▸
              ha ⟨q.val - (1 + nF + aleph + aleph), by omega⟩
          · by_cases h5 : q.val = 1 + nF + aleph + aleph + nF
            · exact (show q = faIdxS0 r ru bPh aleph from Fin.ext h5) ▸ hs0
            · by_cases h6 : q.val = 1 + nF + aleph + aleph + nF + 1
              · exact (show q = faIdxS1 r ru bPh aleph from Fin.ext h6) ▸ hs1
              · by_cases h7 : q.val = 1 + nF + aleph + aleph + nF + 2
                · exact (show q = faIdxSw r ru bPh aleph from Fin.ext h7) ▸ hsw
                · exact (show q = faIdxSgn r ru bPh aleph from
                    Fin.ext (by change q.val = 1 + nF + aleph + aleph + nF + 3; omega)) ▸ hsg

private theorem bitsVal_testBit_eq_self {w x : ℕ} (hx : x < 2 ^ w) :
    bitsVal (fun j : Fin w ↦ ((x.testBit j.val).toNat : ZMod 2)) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < w
  · rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod _ ⟨k, hk⟩]
    cases x.testBit k <;> decide
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem bpu_apply_ket_eq {k : ℕ} (p : Equiv.Perm (BitAssignment k))
    (α β : BitAssignment k) (h : (bitPermUnitary p).1 *ᵥ ket α = ket β) : p α = β := by
  have hL : (bitPermUnitary p).1 *ᵥ ket α = ket (p α) := by
    have he := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) p α
    rw [QRegister.whole_embedUnitary] at he
    rw [he]; congr 1; funext j; exact writeReg_apply_reg α (QRegister.whole k) (p α) j
  rw [hL] at h
  by_contra hne
  have h1 := congrFun h ((basisBits k).symm (p α))
  simp only [ket, basisState, Pi.single_apply, if_pos rfl] at h1
  rw [if_neg (fun heq ↦ hne ((basisBits k).symm.injective heq))] at h1
  exact one_ne_zero h1

private theorem faStep1_had {r ru bPh aleph i : ℕ} :
    ((faRegCoin r ru bPh aleph).embedUnitary (hadAll (QRegister.whole aleph)).eval).1 *ᵥ
      ket (mkFaState r ru bPh aleph 1 i (fun _ ↦ 0) 0 0 0 0 0 0) =
    (√(2 ^ aleph : ℝ) : ℂ)⁻¹ •
      ∑ coin : BitAssignment aleph,
        ket (mkFaState r ru bPh aleph 1 i coin 0 0 0 0 0 0) := by
  rw [embedUnitary_mulVec_ket]
  have hloc : localIdx (faRegCoin r ru bPh aleph)
      (mkFaState r ru bPh aleph 1 i (fun _ ↦ 0) 0 0 0 0 0 0) =
      (basisBits aleph).symm (fun _ ↦ 0) := by
    apply (basisBits aleph).injective; rw [Equiv.apply_symm_apply]; funext j
    change mkFaState r ru bPh aleph 1 i (fun _ ↦ 0) 0 0 0 0 0 0 (faRegCoin r ru bPh aleph j) =
      (basisBits aleph) ((basisBits aleph).symm _) j
    rw [Equiv.apply_symm_apply, mkFaState_coin]
  have hentry : ∀ l : Fin (2 ^ aleph),
      (hadAll (QRegister.whole aleph)).eval.1 l
        (localIdx (faRegCoin r ru bPh aleph)
          (mkFaState r ru bPh aleph 1 i (fun _ ↦ 0) 0 0 0 0 0 0)) =
      (√(2 ^ aleph : ℝ) : ℂ)⁻¹ := fun l ↦ by
    rw [hloc]
    have hH := congrFun (hadAll_eval_mulVec_ket_zero aleph) l
    simpa [Matrix.mulVec, dotProduct, ket, basisState, Pi.single_apply] using hH
  simp_rw [hentry, ← Finset.smul_sum]; congr 1
  rw [← Equiv.sum_comp (basisBits aleph).symm]
  refine Finset.sum_congr rfl fun coin _ ↦ ?_
  rw [Equiv.apply_symm_apply]; congr 1
  have hne : ∀ (q : Wire (flatAliasWidth r ru bPh aleph)),
      q.val < 1 + (r + (ru + bPh)) ∨ 1 + (r + (ru + bPh)) + aleph ≤ q.val →
      q ∉ Set.range (faRegCoin r ru bPh aleph).wires := fun q hq ⟨j, hj⟩ ↦ by
    have hv : 1 + (r + (ru + bPh)) + j.val = q.val := congrArg Fin.val hj
    have := j.isLt; omega
  exact faState_ext
    (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inl (by change 0 < _; omega))),
            mkFaState_good, mkFaState_good])
    (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inl (by change 1 + j.val < _; omega))),
                    mkFaState_idx, mkFaState_idx])
    (fun j ↦ by rw [writeReg_apply_reg, mkFaState_coin])
    (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inr (by change _ ≤ 1 + _ + aleph + j.val; omega))),
                    mkFaState_keep, mkFaState_keep])
    (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inr (by change _ ≤ 1 + _ + aleph + aleph + j.val; omega))),
                    mkFaState_alt, mkFaState_alt])
    (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inr (by change _ ≤ 1 + _ + aleph + aleph + _; omega))),
            mkFaState_s0, mkFaState_s0])
    (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inr (by change _ ≤ 1 + _ + aleph + aleph + _ + 1; omega))),
            mkFaState_s1, mkFaState_s1])
    (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inr (by change _ ≤ 1 + _ + aleph + aleph + _ + 2; omega))),
            mkFaState_sw, mkFaState_sw])
    (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ (Or.inr (by change _ ≤ 1 + _ + aleph + aleph + _ + 3; omega))),
            mkFaState_sgn, mkFaState_sgn])

/-- Exact action of `flatAliasUnitary` on `|good=1, i, 0, 0, 0, 0, 0, 0, 0⟩` for `i < d`! -/
theorem flatAliasUnitary_apply_good (r ru bPh aleph d : ℕ) (hd : 0 < d)
    (keep alt : ℕ → ℕ) (sgn : ℕ → Bool)
    (hkeep : ∀ j < d, keep j < 2 ^ aleph)
    (i : ℕ) (hi : i < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh))) :
    let nF := r + (ru + bPh)
    let tbl := fun j ↦ packAliasWord nF aleph (keep j) (alt j) (sgn j) (sgn (alt j))
    (flatAliasUnitary r ru bPh aleph d tbl).1 *ᵥ
      ket (mkFaState r ru bPh aleph 1 i (fun _ ↦ 0) 0 0 0 0 0 0) =
    (√(2 ^ aleph : ℝ) : ℂ)⁻¹ •
      ∑ coin : BitAssignment aleph,
        let kept := bitsVal coin < keep i
        let iOut := if kept then i else alt i
        let altOut := if kept then alt i else i
        let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
        let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
        ket (mkFaState r ru bPh aleph 1 iOut coin (keep i) altOut
          s0Out s1Out ((decide (¬kept)).toNat : ZMod 2) s0Out) := by
  intro nF tbl
  have h27 : ∀ coin : BitAssignment aleph,
      let u2 := (faRegQroam r ru bPh aleph).embedUnitary (flatQroamUnitary r ru bPh (aleph + nF + 1 + 1) d tbl)
      let u3 := (faRegCmp r ru bPh aleph).embedUnitary (cmpLtUnitary aleph)
      let u4 := (QRegister.singleton (faIdxSw r ru bPh aleph)).embedUnitary (Circuit.X (0 : Wire 1)).eval
      let u5 := (faRegCswap r ru bPh aleph).embedUnitary (bitPermUnitary (cswapRegPerm nF))
      let u6 := (faRegCSign r ru bPh aleph).embedUnitary (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval
      let u7 := (faRegCnot r ru bPh aleph).embedUnitary (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval
      let kept := bitsVal coin < keep i
      let iOut := if kept then i else alt i
      let altOut := if kept then alt i else i
      let s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
      let s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
      (u7 * (u6 * (u5 * (u4 * (u3 * u2))))).1 *ᵥ
        ket (mkFaState r ru bPh aleph 1 i coin 0 0 0 0 0 0) =
      ket (mkFaState r ru bPh aleph 1 iOut coin (keep i) altOut
        s0Out s1Out ((decide (¬kept)).toNat : ZMod 2) s0Out) := fun coin ↦ by
    dsimp only; simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    let s1 := mkFaState r ru bPh aleph 1 i coin 0 0 0 0 0 0
    let s2 := mkFaState r ru bPh aleph 1 i coin (keep i) (alt i)
      ((sgn i).toNat : ZMod 2) ((sgn (alt i)).toNat : ZMod 2) 0 0
    let kept := bitsVal coin < keep i
    let s3 := mkFaState r ru bPh aleph 1 i coin (keep i) (alt i)
      ((sgn i).toNat : ZMod 2) ((sgn (alt i)).toNat : ZMod 2) ((decide kept).toNat : ZMod 2) 0
    let s4 := mkFaState r ru bPh aleph 1 i coin (keep i) (alt i)
      ((sgn i).toNat : ZMod 2) ((sgn (alt i)).toNat : ZMod 2) ((decide (¬kept)).toNat : ZMod 2) 0
    let iOut := if kept then i else alt i
    let altOut := if kept then alt i else i
    let s5 := mkFaState r ru bPh aleph 1 iOut coin (keep i) altOut
      ((sgn i).toNat : ZMod 2) ((sgn (alt i)).toNat : ZMod 2) ((decide (¬kept)).toNat : ZMod 2) 0
    set s0Out := ((if kept then sgn i else sgn (alt i)).toNat : ZMod 2)
    set s1Out := ((if kept then sgn (alt i) else sgn i).toNat : ZMod 2)
    let s6 := mkFaState r ru bPh aleph 1 iOut coin (keep i) altOut
      s0Out s1Out ((decide (¬kept)).toNat : ZMod 2) 0
    let s7 := mkFaState r ru bPh aleph 1 iOut coin (keep i) altOut
      s0Out s1Out ((decide (¬kept)).toNat : ZMod 2) s0Out
    -- Step 2: `flatQroam`
    have hs2 : ((faRegQroam r ru bPh aleph).embedUnitary
        (flatQroamUnitary r ru bPh (aleph + nF + 1 + 1) d tbl)).1 *ᵥ ket s1 = ket s2 := by
      obtain ⟨p, _, hpeq⟩ := flatQroamUnitary_is_perm r ru bPh (aleph + nF + 1 + 1) d tbl
      have h0 : faRegQroam r ru bPh aleph 0 = faIdxGood r ru bPh aleph :=
        Fin.ext (by rw [faRegQroam_val]; simp; rfl)
      have hidx_i : ∀ j : Fin nF,
          faRegQroam r ru bPh aleph (Fin.natAdd 1 (Fin.castAdd (aleph + nF + 1 + 1) j)) =
            faRegIdx r ru bPh aleph j := fun j ↦
        Fin.ext (by rw [faRegQroam_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]; rw [if_neg (by omega), if_pos (by omega)]; rfl)
      have hword_eq : ∀ b : Fin (aleph + nF + 1 + 1),
          faRegQroam r ru bPh aleph (Fin.natAdd 1 (Fin.natAdd nF b)) =
            faRegWord r ru bPh aleph b := fun b ↦
        Fin.ext (by
          rw [faRegQroam_val]; simp only [Fin.val_natAdd]
          rw [if_neg (by omega), if_neg (by omega)]
          change 1 + (nF + b.val) + aleph = 1 + nF + aleph + b.val; omega)
      have hidx_val : bitsVal (fun j : Fin nF ↦ s1 (faRegQroam r ru bPh aleph
          (Fin.natAdd 1 (Fin.castAdd (aleph + nF + 1 + 1) j)))) = i := by
        have hf : (fun j : Fin nF ↦ s1 (faRegQroam r ru bPh aleph
            (Fin.natAdd 1 (Fin.castAdd (aleph + nF + 1 + 1) j)))) =
            fun j : Fin nF ↦ ((i.testBit j.val).toNat : ZMod 2) := funext fun j ↦ by
          rw [hidx_i j]; simp [s1]
        rw [hf]; exact bitsVal_testBit_eq_self (lt_of_lt_of_le hi hd_le)
      have hgood1 : s1 (faRegQroam r ru bPh aleph 0) = 1 := by rw [h0]; simp [s1]
      have hk := flatQroamUnitary_ket_good r ru bPh (aleph + nF + 1 + 1) d hd tbl
        (fun idx ↦ s1 (faRegQroam r ru bPh aleph idx)) hgood1 (by rw [hidx_val]; exact hi)
      have hp_eq := bpu_apply_ket_eq p _ _ (hpeq ▸ hk)
      rw [hpeq, embedUnitary_bitPermUnitary_mulVec_ket, hp_eq, hidx_val]
      have hno_c : ∀ j : Fin aleph, faRegCoin r ru bPh aleph j ∉ Set.range (faRegQroam r ru bPh aleph).wires :=
        fun j ⟨idx, hidx⟩ ↦ by
          have hv := congrArg Fin.val hidx; rw [faRegQroam_val] at hv
          change _ = 1 + nF + j.val at hv; have := j.isLt; split_ifs at hv <;> omega
      have hno_sw : faIdxSw r ru bPh aleph ∉ Set.range (faRegQroam r ru bPh aleph).wires :=
        fun ⟨idx, hidx⟩ ↦ by
          have hv := congrArg Fin.val hidx; rw [faRegQroam_val] at hv; have := idx.isLt
          change _ = 1 + nF + aleph + aleph + nF + 2 at hv; split_ifs at hv <;> omega
      have hno_sg : faIdxSgn r ru bPh aleph ∉ Set.range (faRegQroam r ru bPh aleph).wires :=
        fun ⟨idx, hidx⟩ ↦ by
          have hv := congrArg Fin.val hidx; rw [faRegQroam_val] at hv; have := idx.isLt
          change _ = 1 + nF + aleph + aleph + nF + 3 at hv; split_ifs at hv <;> omega
      have hwb : ∀ (b : Fin (aleph + nF + 1 + 1)),
          writeReg s1 (faRegQroam r ru bPh aleph)
            (fun q ↦
              if hq : ∃ b' : Fin (aleph + nF + 1 + 1), Fin.natAdd 1 (Fin.natAdd nF b') = q then
                s1 (faRegQroam r ru bPh aleph q) + (((tbl i).testBit (Classical.choose hq).val).toNat : ZMod 2)
              else s1 (faRegQroam r ru bPh aleph q))
            (faRegWord r ru bPh aleph b) =
            s1 (faRegWord r ru bPh aleph b) + (((tbl i).testBit b.val).toNat : ZMod 2) := fun b ↦ by
        rw [← hword_eq b, writeReg_apply_reg]
        have hex : ∃ b', Fin.natAdd 1 (Fin.natAdd nF b') = Fin.natAdd 1 (Fin.natAdd nF b) := ⟨b, rfl⟩
        rw [dif_pos hex]
        have hb : Classical.choose hex = b := by
          have hsp := congrArg Fin.val (Classical.choose_spec hex)
          simp only [Fin.val_natAdd] at hsp; exact Fin.ext (by omega)
        rw [hb]
      congr 1; exact faState_ext
        (by rw [← h0, writeReg_apply_reg, dite_eq_right (by rintro ⟨b, hb⟩; have := congrArg Fin.val hb; simp [Fin.val_natAdd] at this),
                h0]; simp [s1, s2])
        (fun j ↦ by rw [← hidx_i j, writeReg_apply_reg, dite_eq_right (by rintro ⟨b, hb⟩; have := congrArg Fin.val hb; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega),
                        hidx_i j]; simp [s1, s2])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hno_c j)]; simp [s1, s2])
        (fun j ↦ by
          have hw := hwb ⟨j.val, by omega⟩
          have heq : faRegWord r ru bPh aleph ⟨j.val, by omega⟩ = faRegKeep r ru bPh aleph j := rfl
          rw [heq] at hw; rw [hw]
          simp [s1, s2, tbl, testBit_packAliasWord_keep nF aleph _ _ _ _ j.isLt])
        (fun j ↦ by
          have hw := hwb ⟨aleph + j.val, by omega⟩
          have heq : faRegWord r ru bPh aleph ⟨aleph + j.val, by omega⟩ = faRegAlt r ru bPh aleph j :=
            Fin.ext (by change 1 + nF + aleph + (aleph + j.val) = 1 + nF + aleph + aleph + j.val; omega)
          rw [heq] at hw; rw [hw]
          simp [s1, s2, tbl, testBit_packAliasWord_alt nF aleph _ _ _ _ j.isLt])
        (by
          have hw := hwb ⟨aleph + nF, by omega⟩
          have heq : faRegWord r ru bPh aleph ⟨aleph + nF, by omega⟩ = faIdxS0 r ru bPh aleph :=
            Fin.ext (by change 1 + nF + aleph + (aleph + nF) = 1 + nF + aleph + aleph + nF; omega)
          rw [heq] at hw; rw [hw]
          simp [s1, s2, tbl, testBit_packAliasWord_sign])
        (by
          have hw := hwb ⟨aleph + nF + 1, by omega⟩
          have heq : faRegWord r ru bPh aleph ⟨aleph + nF + 1, by omega⟩ = faIdxS1 r ru bPh aleph :=
            Fin.ext (by change 1 + nF + aleph + (aleph + nF + 1) = 1 + nF + aleph + aleph + nF + 1; omega)
          rw [heq] at hw; rw [hw]
          simp [s1, s2, tbl, testBit_packAliasWord_altSign])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ hno_sw]; simp [s1, s2])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ hno_sg]; simp [s1, s2])
    -- Step 3: `cmpLt`
    have hs3 : ((faRegCmp r ru bPh aleph).embedUnitary (cmpLtUnitary aleph)).1 *ᵥ ket s2 = ket s3 := by
      have hc_eq : ∀ j : Fin aleph, faRegCmp r ru bPh aleph (Fin.castAdd (aleph + 1) j) = faRegCoin r ru bPh aleph j :=
        fun j ↦ Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_castAdd]; rw [if_pos (by omega)]; rfl)
      have hk_eq : ∀ j : Fin aleph, faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.castAdd 1 j)) = faRegKeep r ru bPh aleph j :=
        fun j ↦ Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]; rw [if_pos (by omega)]; change 1 + nF + (aleph + j.val) = 1 + nF + aleph + j.val; omega)
      have hsw_eq : faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.natAdd aleph 0)) = faIdxSw r ru bPh aleph :=
        Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_natAdd, Fin.val_zero]; rw [if_neg (by omega)]; rfl)
      have hlt_iff : bitsVal (fun j : Fin aleph ↦ s2 (faRegCmp r ru bPh aleph (Fin.castAdd (aleph + 1) j))) <
          bitsVal (fun j : Fin aleph ↦ s2 (faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.castAdd 1 j)))) ↔ kept := by
        have hf1 : (fun j : Fin aleph ↦ s2 (faRegCmp r ru bPh aleph (Fin.castAdd (aleph + 1) j))) = coin :=
          funext fun j ↦ by rw [hc_eq j]; simp [s2]
        have hf2 : (fun j : Fin aleph ↦ s2 (faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.castAdd 1 j)))) =
            fun j : Fin aleph ↦ (((keep i).testBit j.val).toNat : ZMod 2) :=
          funext fun j ↦ by rw [hk_eq j]; simp [s2]
        rw [hf1, hf2, bitsVal_testBit_eq_self (hkeep i hi)]
      have hnot : ∀ q : Wire (flatAliasWidth r ru bPh aleph),
          q.val < 1 + nF ∨ (1 + nF + aleph + aleph ≤ q.val ∧ q.val ≠ 1 + nF + aleph + aleph + nF + 2) →
          q ∉ Set.range (faRegCmp r ru bPh aleph).wires := fun q hq ⟨idx, hidx⟩ ↦ by
        have hv := congrArg Fin.val hidx; rw [faRegCmp_val] at hv; split_ifs at hv <;> omega
      rw [cmpLtUnitary, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1
      exact faState_ext
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 0 < 1 + nF; omega)))]; simp [s2, s3])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 1 + j.val < 1 + nF; have := j.isLt; omega)))]; simp [s2, s3])
        (fun j ↦ by rw [← hc_eq j, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cmpLtFun]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega), hc_eq j]; simp [s2, s3])
        (fun j ↦ by rw [← hk_eq j, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cmpLtFun]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at this; omega), hk_eq j]; simp [s2, s3])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr ⟨by change 1 + nF + aleph + aleph ≤ 1 + nF + aleph + aleph + j.val; omega, by change 1 + nF + aleph + aleph + j.val ≠ 1 + nF + aleph + aleph + nF + 2; have := j.isLt; omega⟩))]; simp [s2, s3])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr ⟨by change 1 + nF + aleph + aleph ≤ 1 + nF + aleph + aleph + nF; omega, by change 1 + nF + aleph + aleph + nF ≠ 1 + nF + aleph + aleph + nF + 2; omega⟩))]; simp [s2, s3])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr ⟨by change 1 + nF + aleph + aleph ≤ 1 + nF + aleph + aleph + nF + 1; omega, by change 1 + nF + aleph + aleph + nF + 1 ≠ 1 + nF + aleph + aleph + nF + 2; omega⟩))]; simp [s2, s3])
        (by
          rw [← hsw_eq, writeReg_apply_reg]; dsimp only [Equiv.coe_fn_mk, cmpLtFun]
          rw [Function.update_self, hsw_eq]
          simp only [s2, s3, mkFaState_sw, zero_add]
          by_cases hk : kept
          · rw [ite_eq_left (hlt_iff.mpr hk)]; simp only [hk, decide_true, Bool.toNat_true, Nat.cast_one]
          · rw [ite_eq_right (mt hlt_iff.mp hk)]; simp only [hk, decide_false, Bool.toNat_false, Nat.cast_zero])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr ⟨by change 1 + nF + aleph + aleph ≤ 1 + nF + aleph + aleph + nF + 3; omega, by change 1 + nF + aleph + aleph + nF + 3 ≠ 1 + nF + aleph + aleph + nF + 2; omega⟩))]; simp [s2, s3])
    -- Step 4: `X faIdxSw`
    have hs4 : ((QRegister.singleton (faIdxSw r ru bPh aleph)).embedUnitary
        (Circuit.X (0 : Wire 1)).eval).1 *ᵥ ket s3 = ket s4 := by
      have hne : ∀ q : Wire (flatAliasWidth r ru bPh aleph), q ≠ faIdxSw r ru bPh aleph →
          q ∉ Set.range (QRegister.singleton (faIdxSw r ru bPh aleph)).wires :=
        fun q hq ⟨j, hj⟩ ↦ by fin_cases j; exact hq hj.symm
      rw [embed_perm_ket_eq _ _ _ (ket_X (0 : Wire 1))]; congr 1
      exact faState_ext
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have := congrArg Fin.val h; dsimp [faIdxGood, faIdxSw] at this; omega)]; simp [s3, s4])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have hv : 1 + j.val = 1 + nF + aleph + aleph + nF + 2 := congrArg Fin.val h; have := j.isLt; omega)]; simp [s3, s4])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have hv : 1 + nF + j.val = 1 + nF + aleph + aleph + nF + 2 := congrArg Fin.val h; have := j.isLt; omega)]; simp [s3, s4])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have hv : 1 + nF + aleph + j.val = 1 + nF + aleph + aleph + nF + 2 := congrArg Fin.val h; have := j.isLt; omega)]; simp [s3, s4])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have hv : 1 + nF + aleph + aleph + j.val = 1 + nF + aleph + aleph + nF + 2 := congrArg Fin.val h; have := j.isLt; omega)]; simp [s3, s4])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have := congrArg Fin.val h; dsimp [faIdxS0, faIdxSw] at this; omega)]; simp [s3, s4])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have := congrArg Fin.val h; dsimp [faIdxS1, faIdxSw] at this; omega)]; simp [s3, s4])
        (by
          refine (writeReg_apply_reg s3 (QRegister.singleton (faIdxSw r ru bPh aleph)) _ 0).trans ?_
          rw [Function.update_self]; dsimp only
          rw [QRegister.singleton_apply]; simp only [s3, s4, mkFaState_sw]
          by_cases hk : kept <;> simp [hk] <;> decide)
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hne _ fun h ↦ by have := congrArg Fin.val h; dsimp [faIdxSgn, faIdxSw] at this; omega)]; simp [s3, s4])
    -- Step 5: `cswapReg`
    have hs5 : ((faRegCswap r ru bPh aleph).embedUnitary
        (bitPermUnitary (cswapRegPerm nF))).1 *ᵥ ket s4 = ket s5 := by
      have h0 : faRegCswap r ru bPh aleph 0 = faIdxSw r ru bPh aleph :=
        Fin.ext (by rw [faRegCswap_val]; simp; rfl)
      have hi_eq : ∀ j : Fin nF, faRegCswap r ru bPh aleph (Fin.natAdd 1 (Fin.castAdd nF j)) = faRegIdx r ru bPh aleph j :=
        fun j ↦ Fin.ext (by rw [faRegCswap_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]; rw [if_neg (by omega), if_pos (by omega)]; rfl)
      have ha_eq : ∀ j : Fin nF, faRegCswap r ru bPh aleph (Fin.natAdd 1 (Fin.natAdd nF j)) = faRegAlt r ru bPh aleph j :=
        fun j ↦ Fin.ext (by rw [faRegCswap_val]; simp only [Fin.val_natAdd]; rw [if_neg (by omega), if_neg (by omega)]; change 1 + (nF + j.val) + aleph + aleph = 1 + nF + aleph + aleph + j.val; omega)
      have hnot : ∀ q : Wire (flatAliasWidth r ru bPh aleph),
          q.val = 0 ∨ (1 + nF ≤ q.val ∧ q.val < 1 + nF + aleph + aleph) ∨
          (1 + nF + aleph + aleph + nF ≤ q.val ∧ q.val ≠ 1 + nF + aleph + aleph + nF + 2) →
          q ∉ Set.range (faRegCswap r ru bPh aleph).wires := fun q hq ⟨idx, hidx⟩ ↦ by
        have hv := congrArg Fin.val hidx; rw [faRegCswap_val] at hv; have := idx.isLt; split_ifs at hv <;> omega
      have hsw4_pos : kept → s4 (faRegCswap r ru bPh aleph 0) = 0 := fun hk ↦ by rw [h0]; simp [s4, hk]
      have hsw4_neg : ¬kept → s4 (faRegCswap r ru bPh aleph 0) = 1 := fun hk ↦ by rw [h0]; simp [s4, hk]
      rw [embedUnitary_bitPermUnitary_mulVec_ket]; congr 1
      exact faState_ext
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl rfl))]; simp [s4, s5])
        (fun j ↦ by
          rw [← hi_eq j, writeReg_apply_reg]
          unfold cswapRegPerm; dsimp only [Equiv.coe_fn_mk]
          by_cases hk : kept
          · rw [ite_eq_right (by rw [hsw4_pos hk]; exact zero_ne_one), hi_eq j]
            simp only [s4, s5, iOut, hk, ↓reduceIte, mkFaState_idx]
          · rw [ite_eq_left (hsw4_neg hk), Fin.addCases_right, Fin.addCases_left, ha_eq j, hi_eq j]
            simp only [s4, s5, iOut, hk, ↓reduceIte, mkFaState_idx, mkFaState_alt])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr (Or.inl ⟨by change 1 + nF ≤ 1 + nF + j.val; omega, by change 1 + nF + j.val < 1 + nF + aleph + aleph; have := j.isLt; omega⟩)))]; simp [s4, s5])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr (Or.inl ⟨by change 1 + nF ≤ 1 + nF + aleph + j.val; omega, by change 1 + nF + aleph + j.val < 1 + nF + aleph + aleph; have := j.isLt; omega⟩)))]; simp [s4, s5])
        (fun j ↦ by
          rw [← ha_eq j, writeReg_apply_reg]
          unfold cswapRegPerm; dsimp only [Equiv.coe_fn_mk]
          by_cases hk : kept
          · rw [ite_eq_right (by rw [hsw4_pos hk]; exact zero_ne_one), ha_eq j]
            simp only [s4, s5, altOut, hk, ↓reduceIte, mkFaState_alt]
          · rw [ite_eq_left (hsw4_neg hk), Fin.addCases_right, Fin.addCases_right, hi_eq j, ha_eq j]
            simp only [s4, s5, altOut, hk, ↓reduceIte, mkFaState_idx, mkFaState_alt])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr (Or.inr ⟨by change 1 + nF + aleph + aleph + nF ≤ 1 + nF + aleph + aleph + nF; omega, by change 1 + nF + aleph + aleph + nF ≠ 1 + nF + aleph + aleph + nF + 2; omega⟩)))]; simp [s4, s5])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr (Or.inr ⟨by change 1 + nF + aleph + aleph + nF ≤ 1 + nF + aleph + aleph + nF + 1; omega, by change 1 + nF + aleph + aleph + nF + 1 ≠ 1 + nF + aleph + aleph + nF + 2; omega⟩)))]; simp [s4, s5])
        (by
          rw [← h0, writeReg_apply_reg]
          unfold cswapRegPerm; dsimp only [Equiv.coe_fn_mk]
          have h0c : (0 : Fin (1 + (nF + nF))) = Fin.castAdd (nF + nF) 0 := rfl
          by_cases hk : kept
          · rw [ite_eq_right (by rw [hsw4_pos hk]; exact zero_ne_one), h0]
            simp only [s4, s5, hk, mkFaState_sw]
          · rw [ite_eq_left (hsw4_neg hk), h0c, Fin.addCases_left, ← h0c, h0]
            simp only [s4, s5, hk, mkFaState_sw])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr (Or.inr ⟨by change 1 + nF + aleph + aleph + nF ≤ 1 + nF + aleph + aleph + nF + 3; omega, by change 1 + nF + aleph + aleph + nF + 3 ≠ 1 + nF + aleph + aleph + nF + 2; omega⟩)))]; simp [s4, s5])
    -- Step 6: `cswap (rSwapFlag, rS0, rS1)`
    have hs6 : ((faRegCSign r ru bPh aleph).embedUnitary
        (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval).1 *ᵥ ket s5 = ket s6 := by
      have hr0 : faRegCSign r ru bPh aleph 0 = faIdxSw r ru bPh aleph := rfl
      have hr1 : faRegCSign r ru bPh aleph 1 = faIdxS0 r ru bPh aleph := rfl
      have hr2 : faRegCSign r ru bPh aleph 2 = faIdxS1 r ru bPh aleph := rfl
      have hnot : ∀ q : Wire (flatAliasWidth r ru bPh aleph),
          q.val < 1 + nF + aleph + aleph + nF ∨ q.val = 1 + nF + aleph + aleph + nF + 3 →
          q ∉ Set.range (faRegCSign r ru bPh aleph).wires := fun q hq ⟨j, hj⟩ ↦ by
        fin_cases j
        · have hv : 1 + nF + aleph + aleph + nF + 2 = q.val := congrArg Fin.val hj; omega
        · have hv : 1 + nF + aleph + aleph + nF = q.val := congrArg Fin.val hj; omega
        · have hv : 1 + nF + aleph + aleph + nF + 1 = q.val := congrArg Fin.val hj; omega
      rw [embed_perm_ket_eq _ _ _ cswap3_mulVec_ket]; congr 1
      exact faState_ext
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 0 < 1 + nF + aleph + aleph + nF; omega)))]; simp [s5, s6])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 1 + j.val < 1 + nF + aleph + aleph + nF; have := j.isLt; omega)))]; simp [s5, s6])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 1 + nF + j.val < 1 + nF + aleph + aleph + nF; have := j.isLt; omega)))]; simp [s5, s6])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 1 + nF + aleph + j.val < 1 + nF + aleph + aleph + nF; have := j.isLt; omega)))]; simp [s5, s6])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inl (by change 1 + nF + aleph + aleph + j.val < 1 + nF + aleph + aleph + nF; have := j.isLt; omega)))]; simp [s5, s6])
        (by rw [← hr1, writeReg_apply_reg]; simp only [hr0, hr1, hr2, s5, s6, mkFaState_sw, mkFaState_s0, mkFaState_s1]; by_cases hk : kept <;> simp [hk, s0Out])
        (by rw [← hr2, writeReg_apply_reg]; simp only [hr0, hr1, hr2, s5, s6, mkFaState_sw, mkFaState_s0, mkFaState_s1]; by_cases hk : kept <;> simp [hk, s1Out])
        (by rw [← hr0, writeReg_apply_reg]; simp only [hr0, s5, s6, mkFaState_sw]; by_cases hk : kept <;> simp [hk])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ (Or.inr rfl))]; simp [s5, s6])
    -- Step 7: `CNOT (rS0, rSign)`
    have hs7 : ((faRegCnot r ru bPh aleph).embedUnitary
        (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval).1 *ᵥ ket s6 = ket s7 := by
      have hr0 : faRegCnot r ru bPh aleph 0 = faIdxS0 r ru bPh aleph := rfl
      have hr1 : faRegCnot r ru bPh aleph 1 = faIdxSgn r ru bPh aleph := rfl
      have hnot : ∀ q : Wire (flatAliasWidth r ru bPh aleph),
          q.val ≠ 1 + nF + aleph + aleph + nF ∧ q.val ≠ 1 + nF + aleph + aleph + nF + 3 →
          q ∉ Set.range (faRegCnot r ru bPh aleph).wires := fun q hq ⟨j, hj⟩ ↦ by
        fin_cases j
        · exact hq.1 (congrArg Fin.val hj).symm
        · exact hq.2 (congrArg Fin.val hj).symm
      rw [embed_perm_ket_eq _ _ _ (ket_CNOT (0 : Wire 2) 1 (by decide))]; congr 1
      exact faState_ext
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 0 ≠ 1 + nF + aleph + aleph + nF; omega, by change 0 ≠ 1 + nF + aleph + aleph + nF + 3; omega⟩)]; simp [s6, s7])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 1 + j.val ≠ 1 + nF + aleph + aleph + nF; have := j.isLt; omega, by change 1 + j.val ≠ 1 + nF + aleph + aleph + nF + 3; have := j.isLt; omega⟩)]; simp [s6, s7])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 1 + nF + j.val ≠ 1 + nF + aleph + aleph + nF; have := j.isLt; omega, by change 1 + nF + j.val ≠ 1 + nF + aleph + aleph + nF + 3; have := j.isLt; omega⟩)]; simp [s6, s7])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 1 + nF + aleph + j.val ≠ 1 + nF + aleph + aleph + nF; have := j.isLt; omega, by change 1 + nF + aleph + j.val ≠ 1 + nF + aleph + aleph + nF + 3; have := j.isLt; omega⟩)]; simp [s6, s7])
        (fun j ↦ by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 1 + nF + aleph + aleph + j.val ≠ 1 + nF + aleph + aleph + nF; have := j.isLt; omega, by change 1 + nF + aleph + aleph + j.val ≠ 1 + nF + aleph + aleph + nF + 3; have := j.isLt; omega⟩)]; simp [s6, s7])
        (by rw [← hr0, writeReg_apply_reg, Function.update_of_ne (by decide : (0 : Wire 2) ≠ 1), hr0]; simp [s6, s7])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 1 + nF + aleph + aleph + nF + 1 ≠ 1 + nF + aleph + aleph + nF; omega, by change 1 + nF + aleph + aleph + nF + 1 ≠ 1 + nF + aleph + aleph + nF + 3; omega⟩)]; simp [s6, s7])
        (by rw [writeReg_apply_of_not_mem _ _ _ _ (hnot _ ⟨by change 1 + nF + aleph + aleph + nF + 2 ≠ 1 + nF + aleph + aleph + nF; omega, by change 1 + nF + aleph + aleph + nF + 2 ≠ 1 + nF + aleph + aleph + nF + 3; omega⟩)]; simp [s6, s7])
        (by rw [← hr1, writeReg_apply_reg, Function.update_self]; dsimp only; rw [hr0, hr1]; simp [s6, s7])
    rw [hs2, hs3, hs4, hs5, hs6, hs7]
  unfold flatAliasUnitary; dsimp only
  simp only [Submonoid.coe_mul, ← Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, faStep1_had, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1; refine Finset.sum_congr rfl fun coin _ ↦ ?_
  have h := h27 coin
  dsimp only at h
  simp only [Submonoid.coe_mul, ← Matrix.mul_assoc] at h
  exact h

end QuantumComputation.THC
