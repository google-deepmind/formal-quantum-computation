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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.CarryCmp
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Prepare
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PrepareBuild
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwapFinal
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Select

/-!
# Flat Vose Alias Sampling (`flatAliasDyn` / `flatAliasInvDyn`)

Given `|isGoodBar, rIdx, rCoin=0, rWord=0, rSwapFlag=0, rSign=0⟩` (`wQ = nF + aleph + 2`,
`nF = r + (ru + bPh)`):
1. `hadAll rCoin` (`0` `T`).
2. `flatQroamDyn` (`qroamSelectSwap` when `1 ≤ ru ∧ 2^ru ≤ 2^r * wQ`, else `unaryIterQROM`)
   loading `aliasTbl` into `rWord` controlled on `isGoodBar` (`flatQroamTCost` `T`, `0` `TOFF`).
3. `cmpLt aleph rCoin rKeep rCmpAnc rSwapFlag ;; X rSwapFlag` (`4 * aleph` `T`, `0` `TOFF`).
4. `cswapRegDyn rSwapFlag anc0 rIdx rAlt` (`4 * nF` `T`, `0` `TOFF`).
5. `jonesCSWAP rSwapFlag rS0 rS1 anc0 ;; CNOT rS0 rSign` (`4` `T`, `0` `TOFF`).

Total `T`: `flatQroamTCost + 4 * aleph + 4 * nF + 4`, `0` `TOFF`, zero extra scratch beyond `qQroam`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: `flatQroamDyn` (`SelectSwap` + `unaryIterQROM` Fallback) -/

/-- Reindex a register along an equality of bit widths. -/
def regCast {a b n : ℕ} (r : QRegister a n) (h : a = b) : QRegister b n :=
  { wires := ⟨fun i ↦ r ⟨i.val, h ▸ i.isLt⟩,
      fun _ _ heq ↦ Fin.ext (by
        have h' := congrArg Fin.val (r.wires.injective heq)
        exact h')⟩ }

@[simp]
theorem regCast_apply {a b n : ℕ} (r : QRegister a n) (h : a = b) (i : Fin b) :
    regCast r h i = r ⟨i.val, h ▸ i.isLt⟩ := rfl

private theorem bpu_ket {k : ℕ} (p : Equiv.Perm (BitAssignment k)) (γ : BitAssignment k) :
    (bitPermUnitary p).1 *ᵥ ket γ = ket (p γ) := by
  have h := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole k) p γ
  rw [QRegister.whole_embedUnitary] at h
  rw [h]; congr 1; funext i
  exact writeReg_apply_reg γ (QRegister.whole k) (p γ) i

private theorem bpu_mul {k : ℕ} (p q : Equiv.Perm (BitAssignment k)) :
    bitPermUnitary p * bitPermUnitary q = bitPermUnitary (p * q) := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, bpu_ket, bpu_ket, bpu_ket]; rfl

private theorem bpu_one {k : ℕ} : bitPermUnitary (1 : Equiv.Perm (BitAssignment k)) = 1 := by
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  rw [bpu_ket, OneMemClass.coe_one, Matrix.one_mulVec]; rfl

/-- Exact unitary realized by `flatQroamDyn`. -/
noncomputable def flatQroamUnitary (r ru bPh wQ d : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ (1 + ((r + (ru + bPh)) + wQ))) :=
  let len := (d + 2 ^ r - 1) / 2 ^ r
  if 1 ≤ ru ∧ 2 ^ ru ≤ 2 ^ r * wQ then
    qroamSelectSwapUnitary r ru bPh wQ len tbl
  else
    qromEffUnitary (r + (ru + bPh)) wQ 0 d tbl

/-- Exact `T`-count formula for `flatQroamDyn`. -/
def flatQroamTCost (r ru wQ d : ℕ) : ℕ :=
  let B := 2 ^ r
  let len := (d + B - 1) / B
  let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
  if 1 ≤ ru ∧ 2 ^ ru ≤ B * wQ then
    4 * (len - 1) + 2 * (4 * (B - 1) * wQ) + (4 * (2 ^ ru - 2) + 4 * (lenPh - 1))
  else
    4 * (d - 1)

theorem flatQroamUnitary_invol (r ru bPh wQ d : ℕ) (tbl : ℕ → ℕ) :
    flatQroamUnitary r ru bPh wQ d tbl * flatQroamUnitary r ru bPh wQ d tbl = 1 := by
  unfold flatQroamUnitary; dsimp only
  split_ifs with h
  · apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    unfold qroamSelectSwapUnitary
    rw [bpu_ket, bpu_ket]
    simp only [Equiv.coe_fn_mk, OneMemClass.coe_one, Matrix.one_mulVec]
    exact congrArg ket (bitPermUnitary_mul_self_aux r ru bPh wQ ((d + 2 ^ r - 1) / 2 ^ r) tbl γ)
  · unfold qromEffUnitary
    rw [bpu_mul]
    have : (⟨qromEffFun (r + (ru + bPh)) wQ 0 d tbl, qromEffFun (r + (ru + bPh)) wQ 0 d tbl,
        qromEffFun_invol _ _ _ _ _, qromEffFun_invol _ _ _ _ _⟩ :
        Equiv.Perm (BitAssignment (1 + ((r + (ru + bPh)) + wQ)))) *
      ⟨qromEffFun (r + (ru + bPh)) wQ 0 d tbl, qromEffFun (r + (ru + bPh)) wQ 0 d tbl,
        qromEffFun_invol _ _ _ _ _, qromEffFun_invol _ _ _ _ _⟩ = 1 := by
      ext γ q; exact congrFun (qromEffFun_invol (r + (ru + bPh)) wQ 0 d tbl γ) q
    rw [this, bpu_one]
where
  bitPermUnitary_mul_self_aux (r ru bPh wQ len : ℕ) (tbl : ℕ → ℕ)
      (γ : BitAssignment (1 + ((r + (ru + bPh)) + wQ))) :
      let fn (α : BitAssignment (1 + ((r + (ru + bPh)) + wQ))) :
          BitAssignment (1 + ((r + (ru + bPh)) + wQ)) :=
        if α 0 = 1 then
          let sel := bitsVal (fun i : Fin r ↦ α (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val, by omega⟩)))
          let hi := fun i : Fin (ru + bPh) ↦ α (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))
          let word := tbl (unaryIterEffIdx (ru + bPh) 0 len hi * 2 ^ r + sel)
          fun q ↦
            if hq : ∃ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = q then
              α q + ((word.testBit (Classical.choose hq).val).toNat : ZMod 2)
            else α q
        else α
      fn (fn γ) = γ := by
    intro fn
    have h0 : ∀ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) ≠ 0 := by
      intro b h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this
    have hi_ne : ∀ (j : Fin (r + (ru + bPh))) (b : Fin wQ),
        Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) ≠ Fin.natAdd 1 (Fin.castAdd wQ j) := by
      intro j b h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    dsimp only [fn]; by_cases hc : γ 0 = 1
    · rw [ite_eq_left hc]
      have h0' : (if hq : ∃ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = 0 then
          γ 0 + ((tbl (unaryIterEffIdx (ru + bPh) 0 len
            (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) * 2 ^ r +
            bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val, by omega⟩))))).testBit
            (Classical.choose hq).val).toNat
          else γ 0) = γ 0 := dite_eq_right fun ⟨b, hb⟩ ↦ h0 b hb
      have hidx' : ∀ j : Fin (r + (ru + bPh)),
          (if hq : ∃ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = Fin.natAdd 1 (Fin.castAdd wQ j) then
            γ (Fin.natAdd 1 (Fin.castAdd wQ j)) + ((tbl (unaryIterEffIdx (ru + bPh) 0 len
              (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) * 2 ^ r +
              bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val, by omega⟩))))).testBit
              (Classical.choose hq).val).toNat
            else γ (Fin.natAdd 1 (Fin.castAdd wQ j))) = γ (Fin.natAdd 1 (Fin.castAdd wQ j)) :=
        fun j ↦ dite_eq_right fun ⟨b, hb⟩ ↦ hi_ne j b hb
      simp_rw [h0', hidx']; rw [ite_eq_left hc]
      funext q; by_cases hq : ∃ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = q
      · rw [dite_eq_left hq, dite_eq_left hq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [dite_eq_right hq, dite_eq_right hq]
    · rw [ite_eq_right hc, ite_eq_right hc]

theorem flatQroamUnitary_star (r ru bPh wQ d : ℕ) (tbl : ℕ → ℕ) :
    star (flatQroamUnitary r ru bPh wQ d tbl) = flatQroamUnitary r ru bPh wQ d tbl := by
  have hmul := flatQroamUnitary_invol r ru bPh wQ d tbl
  calc star (flatQroamUnitary r ru bPh wQ d tbl)
      = star (flatQroamUnitary r ru bPh wQ d tbl) * 1 := (mul_one _).symm
    _ = star (flatQroamUnitary r ru bPh wQ d tbl) *
          (flatQroamUnitary r ru bPh wQ d tbl * flatQroamUnitary r ru bPh wQ d tbl) := by rw [hmul]
    _ = (star (flatQroamUnitary r ru bPh wQ d tbl) * flatQroamUnitary r ru bPh wQ d tbl) *
          flatQroamUnitary r ru bPh wQ d tbl := (mul_assoc ..).symm
    _ = flatQroamUnitary r ru bPh wQ d tbl := by
          rw [show star (flatQroamUnitary r ru bPh wQ d tbl) * flatQroamUnitary r ru bPh wQ d tbl = 1 from
            Subtype.ext (by simp),
            one_mul]

/-- Exact action of `flatQroamUnitary` on any basis state with `ctrl = 1, idx < d` (or `ctrl = 0`). -/
theorem flatQroamUnitary_ket_good (r ru bPh wQ d : ℕ) (hd : 0 < d)
    (tbl : ℕ → ℕ) (γ : BitAssignment (1 + ((r + (ru + bPh)) + wQ)))
    (hc : γ 0 = 1)
    (hlt : bitsVal (fun i : Fin (r + (ru + bPh)) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ i))) < d) :
    let idx := bitsVal (fun i : Fin (r + (ru + bPh)) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ i)))
    (flatQroamUnitary r ru bPh wQ d tbl).1 *ᵥ ket γ =
      ket (fun q ↦
        if hq : ∃ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = q then
          γ q + (((tbl idx).testBit (Classical.choose hq).val).toNat : ZMod 2)
        else γ q) := by
  intro idx
  unfold flatQroamUnitary; dsimp only
  split_ifs with hcond
  · unfold qroamSelectSwapUnitary
    rw [bpu_ket]; dsimp only [Equiv.coe_fn_mk]
    rw [if_pos hc]
    congr 1; funext q; by_cases hq : ∃ b : Fin wQ, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = q
    · rw [dif_pos hq, dif_pos hq]
      have hsplit : idx =
          bitsVal (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) * 2 ^ r +
          bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val, by omega⟩))) := by
        set hi := bitsVal (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩)))
        set lo := bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val, by omega⟩)))
        apply Nat.eq_of_testBit_eq; intro k
        rw [mul_comm hi, Nat.testBit_two_pow_mul_add hi (bitsVal_lt _)]
        by_cases hk : k < r
        · simp only [hk, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          rw [← basisBits_val_eq_div_mod (fun i : Fin (r + (ru + bPh)) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ i))) ⟨k, by omega⟩]
          rw [← basisBits_val_eq_div_mod (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val, by omega⟩))) ⟨k, hk⟩]
        · simp only [hk, ↓reduceIte]
          by_cases hkb : k < r + (ru + bPh)
          · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            rw [← basisBits_val_eq_div_mod (fun i : Fin (r + (ru + bPh)) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ i))) ⟨k, hkb⟩]
            rw [← basisBits_val_eq_div_mod (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) ⟨k - r, by omega⟩]
            have hidx_eq : (⟨k, hkb⟩ : Fin (r + (ru + bPh))) = ⟨r + (k - r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx_eq]
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
      have hhi_lt : bitsVal (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) <
          (d + 2 ^ r - 1) / 2 ^ r := by
        have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
        have hmul : bitsVal (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) * 2 ^ r < d := by
          omega
        have hlt_mul : bitsVal (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd wQ ⟨r + i.val, by omega⟩))) * 2 ^ r <
            ((d + 2 ^ r - 1) / 2 ^ r) * 2 ^ r := by
          have hdm := Nat.div_add_mod (d + 2 ^ r - 1) (2 ^ r)
          have hmod := Nat.mod_lt (d + 2 ^ r - 1) hpos
          have h1 : 2 ^ r * ((d + 2 ^ r - 1) / 2 ^ r) = ((d + 2 ^ r - 1) / 2 ^ r) * 2 ^ r := mul_comm _ _
          omega
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      rw [unaryIterEffIdx_eq_of_lt _ 0 _ _ hhi_lt, zero_add, ← hsplit]
    · rw [dite_eq_right hq, dite_eq_right hq]
  · unfold qromEffUnitary
    rw [bpu_ket]; dsimp only [Equiv.coe_fn_mk]
    unfold qromEffFun; dsimp only
    rw [if_pos hc, unaryIterEffIdx_eq_of_lt _ 0 _ _ hlt, zero_add]

theorem flatQroamUnitary_ket_zero (r ru bPh wQ d : ℕ)
    (tbl : ℕ → ℕ) (γ : BitAssignment (1 + ((r + (ru + bPh)) + wQ))) (hc : γ 0 ≠ 1) :
    (flatQroamUnitary r ru bPh wQ d tbl).1 *ᵥ ket γ = ket γ := by
  unfold flatQroamUnitary; dsimp only
  split_ifs with hcond
  · unfold qroamSelectSwapUnitary
    rw [bpu_ket]; dsimp only [Equiv.coe_fn_mk]; rw [ite_eq_right hc]
  · unfold qromEffUnitary
    rw [bpu_ket]; dsimp only [Equiv.coe_fn_mk]
    unfold qromEffFun; dsimp only; rw [ite_eq_right hc]

open Classical in
/-- `flatQroamDyn` implementing `flatQroamUnitary` using `rBank ⊕ rAncHi` (`wQ ≥ r + (ru + bPh)`). -/
noncomputable def flatQroamDyn {Var : Type} {r ru bPh wQ n : ℕ} (v : Var)
    (hwQ_ge : r + (ru + bPh) ≤ wQ)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n) (rWord : QRegister wQ n)
    (rBank : QRegister (2 ^ r * wQ) n) (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rWord)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rWord)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rWord.DisjointWires rBank)
    (ho_anc : rWord.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n :=
  if hcond : 1 ≤ ru ∧ 2 ^ ru ≤ 2 ^ r * wQ then
    let len := (d + 2 ^ r - 1) / 2 ^ r
    have hlen : 0 < len := Nat.div_pos (by have := Nat.two_pow_pos r; omega) (Nat.two_pow_pos r)
    have hbound : len ≤ 2 ^ (ru + bPh) := by
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      have h1 : d + 2 ^ r - 1 < 2 ^ r * (2 ^ (ru + bPh) + 1) := by
        rw [mul_add, mul_one, ← pow_add]; omega
      have := Nat.div_lt_of_lt_mul h1; omega
    qroamSelectSwap v hcond.1 hcond.2 ctrl rIdx rWord rBank rAncHi len hlen hbound
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl
  else
    have hfit_idx : r + (ru + bPh) ≤ 2 ^ r * wQ :=
      le_trans hwQ_ge (Nat.le_mul_of_pos_left wQ (Nat.two_pow_pos r))
    let rAncQ : QRegister (r + (ru + bPh)) n := prefixReg rBank (r + (ru + bPh)) hfit_idx
    unaryIterCtrl (Var := Var) v (fun c val ↦
      if h : (QRegister.singleton c).DisjointWires rWord then cnotFanout c rWord h val
      else .identity) (r + (ru + bPh)) ctrl rIdx rAncQ 0 d hd hd_le hc_idx
      (by rw [QRegister.disjoint_iff]; intro i j; exact hc_bank.ne i ⟨j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne i ⟨j.val, by omega⟩)
      tbl

open Classical in
theorem count_T_flatQroamDyn {Var : Type} {r ru bPh wQ n : ℕ} (v : Var)
    (hwQ_ge : r + (ru + bPh) ≤ wQ)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n) (rWord : QRegister wQ n)
    (rBank : QRegister (2 ^ r * wQ) n) (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rWord)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rWord)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rWord.DisjointWires rBank)
    (ho_anc : rWord.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    (flatQroamDyn (Var := Var) v hwQ_ge ctrl rIdx rWord rBank rAncHi d hd hd_le
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl).count PrimitiveGate.T =
      flatQroamTCost r ru wQ d := by
  unfold flatQroamDyn flatQroamTCost; dsimp only
  split_ifs with hcond
  · exact count_T_qroamSelectSwap ..
  · rw [count_T_unaryIterCtrl v _ (fun c val ↦ by
      split_ifs with h
      · exact count_cnotFanout c rWord h val PrimitiveGate.T (fun _ _ _ ↦ by simp)
      · simp)]

open Classical in
theorem count_TOFF_flatQroamDyn {Var : Type} {r ru bPh wQ n : ℕ} (v : Var)
    (hwQ_ge : r + (ru + bPh) ≤ wQ)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n) (rWord : QRegister wQ n)
    (rBank : QRegister (2 ^ r * wQ) n) (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rWord)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rWord)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rWord.DisjointWires rBank)
    (ho_anc : rWord.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    (flatQroamDyn (Var := Var) v hwQ_ge ctrl rIdx rWord rBank rAncHi d hd hd_le
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl).count PrimitiveGate.TOFF = 0 := by
  unfold flatQroamDyn; dsimp only
  split_ifs with hcond
  · exact count_TOFF_qroamSelectSwap ..
  · rw [count_TOFF_unaryIterCtrl v _ (fun c val ↦ by
      split_ifs with h
      · exact count_cnotFanout c rWord h val PrimitiveGate.TOFF (fun _ _ _ ↦ by simp)
      · simp)]

open Classical in
theorem flatQroamDyn_cleanSim {Var : Type} [DecidableEq Var] {r ru bPh wQ n : ℕ} (v : Var)
    (hwQ_ge : r + (ru + bPh) ≤ wQ)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n) (rWord : QRegister wQ n)
    (rBank : QRegister (2 ^ r * wQ) n) (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rWord)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rWord)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rWord.DisjointWires rBank)
    (ho_anc : rWord.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    let rKeep := (QRegister.singleton ctrl).concat (rIdx.concat rWord hi_out)
      (disjoint_concat_right hi_out hc_idx hc_out)
    CleanSim rKeep (rBank.concat rAncHi hb_anc)
      (flatQroamUnitary r ru bPh wQ d tbl)
      (flatQroamDyn (Var := Var) v hwQ_ge ctrl rIdx rWord rBank rAncHi d hd hd_le
        hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl) := by
  intro rKeep
  unfold flatQroamDyn flatQroamUnitary; dsimp only
  split_ifs with hcond
  · exact qroamSelectSwap_cleanSim v hcond.1 hcond.2 ctrl rIdx rWord rBank rAncHi _ _ _
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl
  · have hfit_idx : r + (ru + bPh) ≤ 2 ^ r * wQ :=
      le_trans hwQ_ge (Nat.le_mul_of_pos_left wQ (Nat.two_pow_pos r))
    let rAncQ : QRegister (r + (ru + bPh)) n := prefixReg rBank (r + (ru + bPh)) hfit_idx
    have hraw := unaryIterQROM_cleanSim (Var := Var) v rWord (r + (ru + bPh)) ctrl rIdx rAncQ 0 d hd hd_le
      hc_idx
      (by rw [QRegister.disjoint_iff]; intro i j; exact hc_bank.ne i ⟨j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne i ⟨j.val, by omega⟩)
      hc_out hi_out
      (by rw [QRegister.disjoint_iff]; intro i j; exact (ho_bank.ne j ⟨i.val, by omega⟩).symm)
      tbl
    exact CleanSim.ofSubScratch
      (disjoint_concat_left _ hc_bank (disjoint_concat_left hi_out hi_bank ho_bank) |> fun hkb ↦
        disjoint_concat_right hb_anc hkb
          (disjoint_concat_left _ hc_anc (disjoint_concat_left hi_out hi_anc ho_anc)))
      (fun i ↦ ⟨Fin.castAdd (ru + bPh) ⟨i.val, by omega⟩,
        by rw [QRegister.concat_apply_left]; rfl⟩)
      hraw

/-! ## Section 2: `flatAliasDyn` & `flatAliasInvDyn` -/

/-- Exact alias-sampling dynamic circuit on
`rAlias = {isGoodBar} ⊕ rIdx(nF) ⊕ rCoin(aleph) ⊕ rKeep(aleph) ⊕ rAlt(nF) ⊕ rS0 ⊕ rS1 ⊕ rSwapFlag ⊕ rSign`
using clean scratch `rBank(2^r * (nF + aleph + 2)) ⊕ rAncHi(ru + bPh)`. -/
noncomputable def flatAliasDyn {Var : Type} {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    -- Disjointness among target registers
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    -- Disjointness with scratch `rBank` and `rAncHi`
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n :=
  let nF := r + (ru + bPh)
  let wQ := aleph + nF + 1 + 1
  have hka : rKeep.DisjointWires (rAlt.concat (QRegister.singleton rS0) ha_s0) :=
    disjoint_concat_right ha_s0 hk_a hk_s0
  have h_word_s1 : (rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).DisjointWires
      (QRegister.singleton rS1) :=
    disjoint_concat_left hka hk_s1
      (disjoint_concat_left ha_s0 ha_s1 (QRegister.singleton_disjoint hs0_s1))
  let rWord : QRegister wQ n :=
    regCast ((rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).concat
      (QRegister.singleton rS1) h_word_s1) (by omega)
  have hfit_a : aleph ≤ 2 ^ r * wQ :=
    le_trans (by omega) (Nat.le_mul_of_pos_left wQ (Nat.two_pow_pos r))
  have hfit_0 : 0 < 2 ^ r * wQ := Nat.mul_pos (Nat.two_pow_pos r) (by omega)
  let rCmpAnc : QRegister aleph n := prefixReg rBank aleph hfit_a
  let anc0 : Wire n := rBank ⟨0, hfit_0⟩
  have h_g_w : (QRegister.singleton isGoodBar).DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hg_k (disjoint_concat_right ha_s0 hg_a
        (QRegister.singleton_disjoint hg_s0)))
      (QRegister.singleton_disjoint hg_s1)
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_i_w : rIdx.DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hi_k (disjoint_concat_right ha_s0 hi_a hi_s0)) hi_s1
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_w_b : rWord.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_b (disjoint_concat_left ha_s0 ha_b hs0_b)) hs1_b
    exact hdis.ne ⟨i.val, by omega⟩ j
  have h_w_ah : rWord.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_ah (disjoint_concat_left ha_s0 ha_ah hs0_ah)) hs1_ah
    exact hdis.ne ⟨i.val, by omega⟩ j
  let s1 := DynamicCircuit.circuit (Var := Var) (hadAll rCoin)
  let s2 := flatQroamDyn v (by omega) isGoodBar rIdx rWord rBank rAncHi d hd hd_le
    hg_i h_g_w hg_b hg_ah h_i_w hi_b hi_ah h_w_b h_w_ah hb_ah tbl
  let s3 := cmpLt v aleph rCoin rKeep rCmpAnc rSwapFlag hc_k
    (by rw [QRegister.disjoint_iff]; intro i j; exact hc_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩)
    hc_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact hk_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩)
    hk_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact (hsw_b.ne j ⟨i.val, lt_of_lt_of_le i.isLt hfit_a⟩).symm)
  let s4 := DynamicCircuit.circuit (Var := Var) (Circuit.X rSwapFlag)
  let s5 := cswapRegDyn v rSwapFlag anc0 rIdx rAlt hi_sw ha_sw hi_a
    (by change rSwapFlag ≠ _; exact hsw_b.ne 0 ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hi_b.ne i ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_b.ne i ⟨0, hfit_0⟩)
  let s6 := jonesCSWAP v rSwapFlag rS0 rS1 anc0 hsw_s0 hsw_s1 hs0_s1
    (by change rSwapFlag ≠ _; exact hsw_b.ne 0 ⟨0, hfit_0⟩)
    (by change rS0 ≠ _; exact hs0_b.ne 0 ⟨0, hfit_0⟩)
    (by change rS1 ≠ _; exact hs1_b.ne 0 ⟨0, hfit_0⟩)
  let s7 := DynamicCircuit.circuit (Var := Var) (Circuit.CNOT rS0 rSign hs0_sgn)
  .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 s7)))))

/-- Exact reverse of `flatAliasDyn` (used in `PREPARE†`). -/
noncomputable def flatAliasInvDyn {Var : Type} {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n :=
  let nF := r + (ru + bPh)
  let wQ := aleph + nF + 1 + 1
  have hka : rKeep.DisjointWires (rAlt.concat (QRegister.singleton rS0) ha_s0) :=
    disjoint_concat_right ha_s0 hk_a hk_s0
  have h_word_s1 : (rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).DisjointWires
      (QRegister.singleton rS1) :=
    disjoint_concat_left hka hk_s1
      (disjoint_concat_left ha_s0 ha_s1 (QRegister.singleton_disjoint hs0_s1))
  let rWord : QRegister wQ n :=
    regCast ((rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).concat
      (QRegister.singleton rS1) h_word_s1) (by omega)
  have hfit_a : aleph ≤ 2 ^ r * wQ :=
    le_trans (by omega) (Nat.le_mul_of_pos_left wQ (Nat.two_pow_pos r))
  have hfit_0 : 0 < 2 ^ r * wQ := Nat.mul_pos (Nat.two_pow_pos r) (by omega)
  let rCmpAnc : QRegister aleph n := prefixReg rBank aleph hfit_a
  let anc0 : Wire n := rBank ⟨0, hfit_0⟩
  have h_g_w : (QRegister.singleton isGoodBar).DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hg_k (disjoint_concat_right ha_s0 hg_a
        (QRegister.singleton_disjoint hg_s0)))
      (QRegister.singleton_disjoint hg_s1)
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_i_w : rIdx.DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hi_k (disjoint_concat_right ha_s0 hi_a hi_s0)) hi_s1
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_w_b : rWord.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_b (disjoint_concat_left ha_s0 ha_b hs0_b)) hs1_b
    exact hdis.ne ⟨i.val, by omega⟩ j
  have h_w_ah : rWord.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_ah (disjoint_concat_left ha_s0 ha_ah hs0_ah)) hs1_ah
    exact hdis.ne ⟨i.val, by omega⟩ j
  let s1 := DynamicCircuit.circuit (Var := Var) (hadAll rCoin)
  let s2 := flatQroamDyn v (by omega) isGoodBar rIdx rWord rBank rAncHi d hd hd_le
    hg_i h_g_w hg_b hg_ah h_i_w hi_b hi_ah h_w_b h_w_ah hb_ah tbl
  let s3 := cmpLt v aleph rCoin rKeep rCmpAnc rSwapFlag hc_k
    (by rw [QRegister.disjoint_iff]; intro i j; exact hc_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩)
    hc_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact hk_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩)
    hk_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact (hsw_b.ne j ⟨i.val, lt_of_lt_of_le i.isLt hfit_a⟩).symm)
  let s4 := DynamicCircuit.circuit (Var := Var) (Circuit.X rSwapFlag)
  let s5 := cswapRegDyn v rSwapFlag anc0 rIdx rAlt hi_sw ha_sw hi_a
    (by change rSwapFlag ≠ _; exact hsw_b.ne 0 ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hi_b.ne i ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_b.ne i ⟨0, hfit_0⟩)
  let s6 := jonesCSWAP v rSwapFlag rS0 rS1 anc0 hsw_s0 hsw_s1 hs0_s1
    (by change rSwapFlag ≠ _; exact hsw_b.ne 0 ⟨0, hfit_0⟩)
    (by change rS0 ≠ _; exact hs0_b.ne 0 ⟨0, hfit_0⟩)
    (by change rS1 ≠ _; exact hs1_b.ne 0 ⟨0, hfit_0⟩)
  let s7 := DynamicCircuit.circuit (Var := Var) (Circuit.CNOT rS0 rSign hs0_sgn)
  .seq s7 (.seq s6 (.seq s5 (.seq s4 (.seq s3 (.seq s2 s1)))))

open Classical in
theorem count_T_flatAliasDyn {Var : Type} {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    (flatAliasDyn (Var := Var) (r := r) (ru := ru) (bPh := bPh) (aleph := aleph) v
      isGoodBar rS0 rS1 rSwapFlag rSign rIdx rAlt rCoin rKeep rBank rAncHi d hd hd_le
      hg_i hg_c hg_k hg_a hg_s0 hg_s1 hi_c hi_k hi_a hi_s0 hi_s1
      hc_k hc_sw hk_a hk_s0 hk_s1 hk_sw ha_s0 ha_s1 ha_sw hi_sw
      hs0_s1 hsw_s0 hsw_s1 hs0_sgn
      hg_b hg_ah hi_b hi_ah hc_b hk_b hk_ah ha_b ha_ah hs0_b hs0_ah hs1_b hs1_ah hsw_b hb_ah tbl).count
        PrimitiveGate.T ≤
      flatQroamTCost r ru (aleph + (r + (ru + bPh)) + 1 + 1) d +
        4 * aleph + 4 * (r + (ru + bPh)) + 4 := by
  unfold flatAliasDyn; dsimp only
  simp only [DynamicCircuit.count]
  rw [count_hadAll rCoin PrimitiveGate.T (by simp),
    count_T_flatQroamDyn, count_T_cmpLt, count_T_cswapRegDyn, count_T_jonesCSWAP]
  have hX0 : (Circuit.X rSwapFlag).count PrimitiveGate.T = 0 := by simp [Circuit.X, Circuit.count_gate]
  have hC0 : (Circuit.CNOT rS0 rSign hs0_sgn).count PrimitiveGate.T = 0 := by simp [Circuit.CNOT, Circuit.count_gate]
  rw [hX0, hC0]; omega

open Classical in
theorem count_TOFF_flatAliasDyn {Var : Type} {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    (flatAliasDyn (Var := Var) (r := r) (ru := ru) (bPh := bPh) (aleph := aleph) v
      isGoodBar rS0 rS1 rSwapFlag rSign rIdx rAlt rCoin rKeep rBank rAncHi d hd hd_le
      hg_i hg_c hg_k hg_a hg_s0 hg_s1 hi_c hi_k hi_a hi_s0 hi_s1
      hc_k hc_sw hk_a hk_s0 hk_s1 hk_sw ha_s0 ha_s1 ha_sw hi_sw
      hs0_s1 hsw_s0 hsw_s1 hs0_sgn
      hg_b hg_ah hi_b hi_ah hc_b hk_b hk_ah ha_b ha_ah hs0_b hs0_ah hs1_b hs1_ah hsw_b hb_ah tbl).count
        PrimitiveGate.TOFF = 0 := by
  unfold flatAliasDyn; dsimp only
  simp only [DynamicCircuit.count]
  rw [count_hadAll rCoin PrimitiveGate.TOFF (by simp),
    count_TOFF_flatQroamDyn, count_TOFF_cmpLt, count_TOFF_cswapRegDyn, count_TOFF_jonesCSWAP]
  have hX0 : (Circuit.X rSwapFlag).count PrimitiveGate.TOFF = 0 := by simp [Circuit.X, Circuit.count_gate]
  have hC0 : (Circuit.CNOT rS0 rSign hs0_sgn).count PrimitiveGate.TOFF = 0 := by simp [Circuit.CNOT, Circuit.count_gate]
  rw [hX0, hC0]

open Classical in
theorem count_T_flatAliasInvDyn {Var : Type} {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    (flatAliasInvDyn (Var := Var) (r := r) (ru := ru) (bPh := bPh) (aleph := aleph) v
      isGoodBar rS0 rS1 rSwapFlag rSign rIdx rAlt rCoin rKeep rBank rAncHi d hd hd_le
      hg_i hg_c hg_k hg_a hg_s0 hg_s1 hi_c hi_k hi_a hi_s0 hi_s1
      hc_k hc_sw hk_a hk_s0 hk_s1 hk_sw ha_s0 ha_s1 ha_sw hi_sw
      hs0_s1 hsw_s0 hsw_s1 hs0_sgn
      hg_b hg_ah hi_b hi_ah hc_b hk_b hk_ah ha_b ha_ah hs0_b hs0_ah hs1_b hs1_ah hsw_b hb_ah tbl).count
        PrimitiveGate.T ≤
      flatQroamTCost r ru (aleph + (r + (ru + bPh)) + 1 + 1) d +
        4 * aleph + 4 * (r + (ru + bPh)) + 4 := by
  unfold flatAliasInvDyn; dsimp only
  simp only [DynamicCircuit.count]
  rw [count_hadAll rCoin PrimitiveGate.T (by simp),
    count_T_flatQroamDyn, count_T_cmpLt, count_T_cswapRegDyn, count_T_jonesCSWAP]
  have hX0 : (Circuit.X rSwapFlag).count PrimitiveGate.T = 0 := by simp [Circuit.X, Circuit.count_gate]
  have hC0 : (Circuit.CNOT rS0 rSign hs0_sgn).count PrimitiveGate.T = 0 := by simp [Circuit.CNOT, Circuit.count_gate]
  rw [hX0, hC0]; omega

open Classical in
theorem count_TOFF_flatAliasInvDyn {Var : Type} {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    (flatAliasInvDyn (Var := Var) (r := r) (ru := ru) (bPh := bPh) (aleph := aleph) v
      isGoodBar rS0 rS1 rSwapFlag rSign rIdx rAlt rCoin rKeep rBank rAncHi d hd hd_le
      hg_i hg_c hg_k hg_a hg_s0 hg_s1 hi_c hi_k hi_a hi_s0 hi_s1
      hc_k hc_sw hk_a hk_s0 hk_s1 hk_sw ha_s0 ha_s1 ha_sw hi_sw
      hs0_s1 hsw_s0 hsw_s1 hs0_sgn
      hg_b hg_ah hi_b hi_ah hc_b hk_b hk_ah ha_b ha_ah hs0_b hs0_ah hs1_b hs1_ah hsw_b hb_ah tbl).count
        PrimitiveGate.TOFF = 0 := by
  unfold flatAliasInvDyn; dsimp only
  simp only [DynamicCircuit.count]
  rw [count_hadAll rCoin PrimitiveGate.TOFF (by simp),
    count_TOFF_flatQroamDyn, count_TOFF_cmpLt, count_TOFF_cswapRegDyn, count_TOFF_jonesCSWAP]
  have hX0 : (Circuit.X rSwapFlag).count PrimitiveGate.TOFF = 0 := by simp [Circuit.X, Circuit.count_gate]
  have hC0 : (Circuit.CNOT rS0 rSign hs0_sgn).count PrimitiveGate.TOFF = 0 := by simp [Circuit.CNOT, Circuit.count_gate]
  rw [hX0, hC0]

/-! ## Section 3: Exact `CleanSim` for `flatAliasDyn` & `flatAliasInvDyn` -/

/-- Exact coordinate embeddings of the 7 sub-registers inside the flat alias register of width
`1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 1 + 1 + 1 + 1`:
`[0] isGoodBar`, `[1..1+nF) rIdx`, `[1+nF..1+nF+aleph) rCoin`,
`[..+aleph) rKeep`, `[..+nF) rAlt`, `rS0`, `rS1`, `rSwapFlag`, `rSign`. -/
abbrev flatAliasWidth (r ru bPh aleph : ℕ) : ℕ :=
  1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 4

def faIdxGood (r ru bPh aleph : ℕ) : Wire (flatAliasWidth r ru bPh aleph) :=
  ⟨0, by unfold flatAliasWidth; omega⟩

def faRegIdx (r ru bPh aleph : ℕ) :
    QRegister (r + (ru + bPh)) (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦ ⟨1 + i.val, by unfold flatAliasWidth; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ }

def faRegCoin (r ru bPh aleph : ℕ) :
    QRegister aleph (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦ ⟨1 + (r + (ru + bPh)) + i.val, by unfold flatAliasWidth; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ }

def faRegKeep (r ru bPh aleph : ℕ) :
    QRegister aleph (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦ ⟨1 + (r + (ru + bPh)) + aleph + i.val, by unfold flatAliasWidth; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ }

def faRegAlt (r ru bPh aleph : ℕ) :
    QRegister (r + (ru + bPh)) (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦ ⟨1 + (r + (ru + bPh)) + aleph + aleph + i.val, by unfold flatAliasWidth; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ }

def faIdxS0 (r ru bPh aleph : ℕ) : Wire (flatAliasWidth r ru bPh aleph) :=
  ⟨1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)), by unfold flatAliasWidth; omega⟩

def faIdxS1 (r ru bPh aleph : ℕ) : Wire (flatAliasWidth r ru bPh aleph) :=
  ⟨1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 1, by unfold flatAliasWidth; omega⟩

def faIdxSw (r ru bPh aleph : ℕ) : Wire (flatAliasWidth r ru bPh aleph) :=
  ⟨1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 2, by unfold flatAliasWidth; omega⟩

def faIdxSgn (r ru bPh aleph : ℕ) : Wire (flatAliasWidth r ru bPh aleph) :=
  ⟨1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 3, by unfold flatAliasWidth; omega⟩

def faRegWord (r ru bPh aleph : ℕ) :
    QRegister (aleph + (r + (ru + bPh)) + 1 + 1) (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦ ⟨1 + (r + (ru + bPh)) + aleph + i.val, by unfold flatAliasWidth; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ }

def faRegQroam (r ru bPh aleph : ℕ) :
    QRegister (1 + ((r + (ru + bPh)) + (aleph + (r + (ru + bPh)) + 1 + 1)))
      (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦
      if i.val = 0 then ⟨0, by unfold flatAliasWidth; omega⟩
      else if i.val < 1 + (r + (ru + bPh)) then ⟨i.val, by unfold flatAliasWidth; omega⟩
      else ⟨i.val + aleph, by unfold flatAliasWidth; omega⟩,
    fun a b hab ↦ by
      have ha := a.isLt; have hb := b.isLt
      have hv := congrArg Fin.val hab; dsimp at hv
      split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))⟩ }

theorem faRegQroam_val (r ru bPh aleph : ℕ)
    (i : Fin (1 + ((r + (ru + bPh)) + (aleph + (r + (ru + bPh)) + 1 + 1)))) :
    (faRegQroam r ru bPh aleph i).val =
      if i.val = 0 then 0
      else if i.val < 1 + (r + (ru + bPh)) then i.val
      else i.val + aleph := by
  change (if i.val = 0 then (⟨0, _⟩ : Wire _) else if i.val < 1 + (r + (ru + bPh)) then ⟨i.val, _⟩ else ⟨i.val + aleph, _⟩).val = _
  split_ifs <;> rfl

def faRegCmp (r ru bPh aleph : ℕ) :
    QRegister (aleph + (aleph + 1)) (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦
      if i.val < aleph + aleph then ⟨1 + (r + (ru + bPh)) + i.val, by unfold flatAliasWidth; omega⟩
      else faIdxSw r ru bPh aleph,
    fun a b hab ↦ by
      have ha := a.isLt; have hb := b.isLt
      have hv := congrArg Fin.val hab; dsimp [faIdxSw] at hv
      split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))⟩ }

theorem faRegCmp_val (r ru bPh aleph : ℕ) (i : Fin (aleph + (aleph + 1))) :
    (faRegCmp r ru bPh aleph i).val =
      if i.val < aleph + aleph then 1 + (r + (ru + bPh)) + i.val
      else 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 2 := by
  change (if i.val < aleph + aleph then (⟨_, _⟩ : Wire _) else faIdxSw r ru bPh aleph).val = _
  split_ifs <;> rfl

def faRegCswap (r ru bPh aleph : ℕ) :
    QRegister (1 + ((r + (ru + bPh)) + (r + (ru + bPh)))) (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦
      if i.val = 0 then faIdxSw r ru bPh aleph
      else if i.val < 1 + (r + (ru + bPh)) then ⟨i.val, by unfold flatAliasWidth; omega⟩
      else ⟨i.val + aleph + aleph, by unfold flatAliasWidth; omega⟩,
    fun a b hab ↦ by
      have ha := a.isLt; have hb := b.isLt
      have hv := congrArg Fin.val hab; dsimp [faIdxSw] at hv
      split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))⟩ }

theorem faRegCswap_val (r ru bPh aleph : ℕ)
    (i : Fin (1 + ((r + (ru + bPh)) + (r + (ru + bPh))))) :
    (faRegCswap r ru bPh aleph i).val =
      if i.val = 0 then 1 + (r + (ru + bPh)) + aleph + aleph + (r + (ru + bPh)) + 2
      else if i.val < 1 + (r + (ru + bPh)) then i.val
      else i.val + aleph + aleph := by
  change (if i.val = 0 then faIdxSw r ru bPh aleph else if i.val < 1 + (r + (ru + bPh)) then ⟨_, _⟩ else ⟨_, _⟩).val = _
  split_ifs <;> rfl

def faRegCSign (r ru bPh aleph : ℕ) :
    QRegister 3 (flatAliasWidth r ru bPh aleph) :=
  { wires := ⟨fun i ↦
      if i.val = 0 then faIdxSw r ru bPh aleph
      else if i.val = 1 then faIdxS0 r ru bPh aleph
      else faIdxS1 r ru bPh aleph,
    fun a b hab ↦ by
      have hv := congrArg Fin.val hab
      fin_cases a <;> fin_cases b <;> dsimp [faIdxSw, faIdxS0, faIdxS1] at hv <;> omega⟩ }

def faRegCnot (r ru bPh aleph : ℕ) :
    QRegister 2 (flatAliasWidth r ru bPh aleph) :=
  QRegister.pair (faIdxS0 r ru bPh aleph) (faIdxSgn r ru bPh aleph)
    (by intro h; have := congrArg Fin.val h; dsimp [faIdxS0, faIdxSgn] at this; omega)

/-- Exact unitary realized by `flatAliasDyn` on `rAlias` of width `flatAliasWidth r ru bPh aleph`. -/
noncomputable def flatAliasUnitary (r ru bPh aleph d : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ flatAliasWidth r ru bPh aleph) :=
  let u1 := (faRegCoin r ru bPh aleph).embedUnitary (hadAll (QRegister.whole aleph)).eval
  let u2 := (faRegQroam r ru bPh aleph).embedUnitary
    (flatQroamUnitary r ru bPh (aleph + (r + (ru + bPh)) + 1 + 1) d tbl)
  let u3 := (faRegCmp r ru bPh aleph).embedUnitary (cmpLtUnitary aleph)
  let u4 := (QRegister.singleton (faIdxSw r ru bPh aleph)).embedUnitary (Circuit.X (0 : Wire 1)).eval
  let u5 := (faRegCswap r ru bPh aleph).embedUnitary (bitPermUnitary (cswapRegPerm (r + (ru + bPh))))
  let u6 := (faRegCSign r ru bPh aleph).embedUnitary (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval
  let u7 := (faRegCnot r ru bPh aleph).embedUnitary (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval
  u7 * (u6 * (u5 * (u4 * (u3 * (u2 * u1)))))

private theorem bitPermUnitary_invol_star {k : ℕ} (p : Equiv.Perm (BitAssignment k))
    (hinv : ∀ γ, p (p γ) = γ) :
    star (bitPermUnitary p) = bitPermUnitary p := by
  have hsq : bitPermUnitary p * bitPermUnitary p = 1 := by
    rw [bpu_mul]
    have : p * p = 1 := by ext γ q; exact congrFun (hinv γ) q
    rw [this, bpu_one]
  calc star (bitPermUnitary p)
      = star (bitPermUnitary p) * 1 := (mul_one _).symm
    _ = star (bitPermUnitary p) * (bitPermUnitary p * bitPermUnitary p) := by rw [hsq]
    _ = (star (bitPermUnitary p) * bitPermUnitary p) * bitPermUnitary p := (mul_assoc ..).symm
    _ = bitPermUnitary p := by
          rw [show star (bitPermUnitary p) * bitPermUnitary p = 1 from
            Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using (bitPermUnitary p).2.1),
            one_mul]

private theorem embedUnitary_star {k n : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k)) :
    star (r.embedUnitary U) = r.embedUnitary (star U) := by
  apply Subtype.ext
  change (r.embedMatrix U.1)ᴴ = r.embedMatrix U.1ᴴ
  exact (QRegister.embedMatrix_conjTranspose r U.1).symm

theorem star_flatAliasUnitary (r ru bPh aleph d : ℕ) (tbl : ℕ → ℕ) :
    star (flatAliasUnitary r ru bPh aleph d tbl) =
      let u1 := (faRegCoin r ru bPh aleph).embedUnitary (hadAll (QRegister.whole aleph)).eval
      let u2 := (faRegQroam r ru bPh aleph).embedUnitary
        (flatQroamUnitary r ru bPh (aleph + (r + (ru + bPh)) + 1 + 1) d tbl)
      let u3 := (faRegCmp r ru bPh aleph).embedUnitary (cmpLtUnitary aleph)
      let u4 := (QRegister.singleton (faIdxSw r ru bPh aleph)).embedUnitary (Circuit.X (0 : Wire 1)).eval
      let u5 := (faRegCswap r ru bPh aleph).embedUnitary (bitPermUnitary (cswapRegPerm (r + (ru + bPh))))
      let u6 := (faRegCSign r ru bPh aleph).embedUnitary (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval
      let u7 := (faRegCnot r ru bPh aleph).embedUnitary (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval
      u1 * (u2 * (u3 * (u4 * (u5 * (u6 * u7))))) := by
  have hs1 : star (hadAll (QRegister.whole aleph)).eval = (hadAll (QRegister.whole aleph)).eval :=
    hadAll_eval_herm
  have hs2 := flatQroamUnitary_star r ru bPh (aleph + (r + (ru + bPh)) + 1 + 1) d tbl
  have hs3 : star (cmpLtUnitary aleph) = cmpLtUnitary aleph :=
    bitPermUnitary_invol_star _ (cmpLtFun_invol aleph)
  have hs4 : star (Circuit.X (0 : Wire 1)).eval = (Circuit.X (0 : Wire 1)).eval := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    change (Circuit.X (0 : Wire 1)).eval.1ᴴ *ᵥ ket γ = _
    have hsq : (Circuit.X (0 : Wire 1)).eval.1 * (Circuit.X (0 : Wire 1)).eval.1 = 1 := by
      apply matrix_ext_ket; intro α; rw [← Matrix.mulVec_mulVec, ket_X, ket_X, Matrix.one_mulVec]
      congr 1; funext i; fin_cases i
      simp only [Fin.zero_eta, Function.update_self, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hu : (Circuit.X (0 : Wire 1)).eval.1ᴴ * (Circuit.X (0 : Wire 1)).eval.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Circuit.X (0 : Wire 1)).eval.2.1
    rw [show (Circuit.X (0 : Wire 1)).eval.1ᴴ = (Circuit.X (0 : Wire 1)).eval.1 by
      calc (Circuit.X (0 : Wire 1)).eval.1ᴴ
          = (Circuit.X (0 : Wire 1)).eval.1ᴴ *
              ((Circuit.X (0 : Wire 1)).eval.1 * (Circuit.X (0 : Wire 1)).eval.1) := by rw [hsq, Matrix.mul_one]
        _ = ((Circuit.X (0 : Wire 1)).eval.1ᴴ * (Circuit.X (0 : Wire 1)).eval.1) *
              (Circuit.X (0 : Wire 1)).eval.1 := (Matrix.mul_assoc ..).symm
        _ = (Circuit.X (0 : Wire 1)).eval.1 := by rw [hu, Matrix.one_mul]]
  have hs5 : star (bitPermUnitary (cswapRegPerm (r + (ru + bPh)))) =
      bitPermUnitary (cswapRegPerm (r + (ru + bPh))) :=
    bitPermUnitary_invol_star _ fun γ ↦ (cswapRegPerm (r + (ru + bPh))).left_inv γ
  have hs6 : star (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval =
      (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval := by
    have hcs_ket : ∀ α : BitAssignment 3,
        (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval.1 *ᵥ ket α =
          ket (fun i ↦
            if α 0 = 1 then
              match i.val with | 1 => α 2 | 2 => α 1 | _ => α i
            else α i) := fun α ↦ by
      simp only [cswapCircuit, Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        ket_CNOT, ket_TOFF]
      congr 1; funext i
      rcases bit_cases (α 0) with e0 | e0 <;> rcases bit_cases (α 1) with e1 | e1 <;>
        rcases bit_cases (α 2) with e2 | e2 <;>
        fin_cases i <;> simp [e0, e1, e2, Function.update_apply] <;> decide
    have hsq : (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval *
        (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval = 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, OneMemClass.coe_one, Matrix.one_mulVec,
        hcs_ket, hcs_ket]
      congr 1; funext i
      rcases bit_cases (γ 0) with e0 | e0 <;> fin_cases i <;> simp [e0]
    have hu : star (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval *
        (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval = 1 :=
      Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using
        (cswapCircuit (0 : Wire 3) 1 2 (by decide) (by decide) (by decide)).eval.2.1)
    calc _ = star _ * (_ * _) := by rw [hsq, mul_one]
      _ = (star _ * _) * _ := (mul_assoc ..).symm
      _ = _ := by rw [hu, one_mul]
  have hs7 : star (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval =
      (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval := by
    have hsq : (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval *
        (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval = 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT, ket_CNOT, OneMemClass.coe_one, Matrix.one_mulVec]
      congr 1; funext i; fin_cases i <;> simp [Function.update_apply, add_assoc, CharTwo.add_self_eq_zero]
    have hu : star (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval *
        (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval = 1 :=
      Subtype.ext (by simpa [Matrix.star_eq_conjTranspose] using
        (Circuit.CNOT (0 : Wire 2) 1 (by decide)).eval.2.1)
    calc _ = star _ * (_ * _) := by rw [hsq, mul_one]
      _ = (star _ * _) * _ := (mul_assoc ..).symm
      _ = _ := by rw [hu, one_mul]
  unfold flatAliasUnitary
  simp only [star_mul, embedUnitary_star, hs1, hs2, hs3, hs4, hs5, hs6, hs7, mul_assoc]

open Classical in
set_option maxHeartbeats 400000 in
/-- Exact `CleanSim` proof for `flatAliasDyn` realizing `flatAliasUnitary` on `rAlias`
using clean scratch `rBank ⊕ rAncHi`. -/
theorem flatAliasDyn_cleanSim {Var : Type} [DecidableEq Var] {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (rAlias : QRegister (flatAliasWidth r ru bPh aleph) n)
    (h_g_eq : rAlias (faIdxGood r ru bPh aleph) = isGoodBar)
    (h_i_eq : ∀ i, rAlias (faRegIdx r ru bPh aleph i) = rIdx i)
    (h_c_eq : ∀ i, rAlias (faRegCoin r ru bPh aleph i) = rCoin i)
    (h_k_eq : ∀ i, rAlias (faRegKeep r ru bPh aleph i) = rKeep i)
    (h_a_eq : ∀ i, rAlias (faRegAlt r ru bPh aleph i) = rAlt i)
    (h_s0_eq : rAlias (faIdxS0 r ru bPh aleph) = rS0)
    (h_s1_eq : rAlias (faIdxS1 r ru bPh aleph) = rS1)
    (h_sw_eq : rAlias (faIdxSw r ru bPh aleph) = rSwapFlag)
    (h_sgn_eq : rAlias (faIdxSgn r ru bPh aleph) = rSign)
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (h_al_scr : rAlias.DisjointWires (rBank.concat rAncHi hb_ah))
    (tbl : ℕ → ℕ) :
    CleanSim rAlias (rBank.concat rAncHi hb_ah)
      (flatAliasUnitary r ru bPh aleph d tbl)
      (flatAliasDyn (Var := Var) (r := r) (ru := ru) (bPh := bPh) (aleph := aleph) v
        isGoodBar rS0 rS1 rSwapFlag rSign rIdx rAlt rCoin rKeep rBank rAncHi d hd hd_le
        hg_i hg_c hg_k hg_a hg_s0 hg_s1 hi_c hi_k hi_a hi_s0 hi_s1
        hc_k hc_sw hk_a hk_s0 hk_s1 hk_sw ha_s0 ha_s1 ha_sw hi_sw
        hs0_s1 hsw_s0 hsw_s1 hs0_sgn
        hg_b hg_ah hi_b hi_ah hc_b hk_b hk_ah ha_b ha_ah hs0_b hs0_ah hs1_b hs1_ah hsw_b hb_ah tbl) := by
  let nF := r + (ru + bPh)
  let wQ := aleph + nF + 1 + 1
  have hka : rKeep.DisjointWires (rAlt.concat (QRegister.singleton rS0) ha_s0) :=
    disjoint_concat_right ha_s0 hk_a hk_s0
  have h_word_s1 : (rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).DisjointWires
      (QRegister.singleton rS1) :=
    disjoint_concat_left hka hk_s1
      (disjoint_concat_left ha_s0 ha_s1 (QRegister.singleton_disjoint hs0_s1))
  let rWord : QRegister wQ n :=
    regCast ((rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).concat
      (QRegister.singleton rS1) h_word_s1) (by omega)
  have hfit_a : aleph ≤ 2 ^ r * wQ :=
    le_trans (by omega) (Nat.le_mul_of_pos_left wQ (Nat.two_pow_pos r))
  have hfit_0 : 0 < 2 ^ r * wQ := Nat.mul_pos (Nat.two_pow_pos r) (by omega)
  let rCmpAnc : QRegister aleph n := prefixReg rBank aleph hfit_a
  let anc0 : Wire n := rBank ⟨0, hfit_0⟩
  have h_g_w : (QRegister.singleton isGoodBar).DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hg_k (disjoint_concat_right ha_s0 hg_a
        (QRegister.singleton_disjoint hg_s0)))
      (QRegister.singleton_disjoint hg_s1)
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_i_w : rIdx.DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hi_k (disjoint_concat_right ha_s0 hi_a hi_s0)) hi_s1
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_w_b : rWord.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_b (disjoint_concat_left ha_s0 ha_b hs0_b)) hs1_b
    exact hdis.ne ⟨i.val, by omega⟩ j
  have h_w_ah : rWord.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_ah (disjoint_concat_left ha_s0 ha_ah hs0_ah)) hs1_ah
    exact hdis.ne ⟨i.val, by omega⟩ j
  have h_w_eq : ∀ i : Fin wQ, rAlias (faRegWord r ru bPh aleph i) = rWord i := fun i ↦ by
    have hi := i.isLt
    by_cases h1 : i.val < aleph
    · have := h_k_eq ⟨i.val, h1⟩
      rw [show faRegWord r ru bPh aleph i = faRegKeep r ru bPh aleph ⟨i.val, h1⟩ from Fin.ext rfl, this]
      have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
          Fin.castAdd 1 (Fin.castAdd (nF + 1) ⟨i.val, h1⟩) := Fin.ext rfl
      dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_left, QRegister.concat_apply_left]
    · by_cases h2 : i.val < aleph + nF
      · have := h_a_eq ⟨i.val - aleph, by omega⟩
        rw [show faRegWord r ru bPh aleph i = faRegAlt r ru bPh aleph ⟨i.val - aleph, by omega⟩ from
          Fin.ext (by change 1 + nF + aleph + i.val = 1 + nF + aleph + aleph + (i.val - aleph); omega), this]
        have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
            Fin.castAdd 1 (Fin.natAdd aleph (Fin.castAdd 1 ⟨i.val - aleph, by omega⟩)) :=
          Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
        dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_left,
          QRegister.concat_apply_right, QRegister.concat_apply_left]
      · by_cases h3 : i.val = aleph + nF
        · rw [show faRegWord r ru bPh aleph i = faIdxS0 r ru bPh aleph from
            Fin.ext (by change 1 + nF + aleph + i.val = 1 + nF + aleph + aleph + nF; omega), h_s0_eq]
          have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
              Fin.castAdd 1 (Fin.natAdd aleph (Fin.natAdd nF (0 : Fin 1))) :=
            Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
          dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_left,
            QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
        · rw [show faRegWord r ru bPh aleph i = faIdxS1 r ru bPh aleph from
            Fin.ext (by change 1 + nF + aleph + i.val = 1 + nF + aleph + aleph + nF + 1; omega), h_s1_eq]
          have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
              Fin.natAdd (aleph + (nF + 1)) (0 : Fin 1) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_right]; rfl
  -- Step 1: `hadAll rCoin`
  have hs1_raw := CleanSim.ofCircuit (Var := Var) rCoin (rBank.concat rAncHi hb_ah)
    (by rw [QRegister.disjoint_iff]; intro i j; rw [← h_c_eq i]; exact h_al_scr.ne _ j)
    (hadAll (QRegister.whole aleph))
  rw [hadAll_onRegister] at hs1_raw
  have hs1 := CleanSim.ofSubTarget (faRegCoin r ru bPh aleph) (fun i ↦ (h_c_eq i).symm) hs1_raw
  -- Step 2: `flatQroamDyn`
  have hs2_raw := flatQroamDyn_cleanSim (Var := Var) v (by omega) isGoodBar rIdx rWord rBank rAncHi
    d hd hd_le hg_i h_g_w hg_b hg_ah h_i_w hi_b hi_ah h_w_b h_w_ah hb_ah tbl
  have hs2 := CleanSim.ofSubTarget (faRegQroam r ru bPh aleph) (fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0; rw [hi0]
      change isGoodBar = rAlias (faRegQroam r ru bPh aleph 0)
      rw [show faRegQroam r ru bPh aleph 0 = faIdxGood r ru bPh aleph from Fin.ext rfl, h_g_eq]
    · by_cases h1 : i.val < 1 + nF
      · have heq : i = Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [show faRegQroam r ru bPh aleph (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val - 1, by omega⟩)) =
          faRegIdx r ru bPh aleph ⟨i.val - 1, by omega⟩ from
          Fin.ext (by
            rw [faRegQroam_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
            rw [if_neg (by omega), if_pos (by omega)]
            change 1 + (i.val - 1) = 1 + (i.val - 1); rfl), h_i_eq]
      · have heq : i = Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [show faRegQroam r ru bPh aleph (Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩)) =
          faRegWord r ru bPh aleph ⟨i.val - 1 - nF, by omega⟩ from
          Fin.ext (by
            rw [faRegQroam_val]; simp only [Fin.val_natAdd]
            rw [if_neg (by omega), if_neg (by omega)]
            change 1 + (nF + (i.val - 1 - nF)) + aleph = 1 + nF + aleph + (i.val - 1 - nF); omega), h_w_eq]) hs2_raw
  -- Step 3: `cmpLt`
  have hs3_0 := cmpLt_cleanSim (Var := Var) v aleph rCoin rKeep rCmpAnc rSwapFlag hc_k
    (by rw [QRegister.disjoint_iff]; intro i j; exact hc_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩) hc_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact hk_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩) hk_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact (hsw_b.ne j ⟨i.val, lt_of_lt_of_le i.isLt hfit_a⟩).symm)
  have hs3_scr := CleanSim.ofSubScratch
    (by rw [QRegister.disjoint_iff]; intro i j
        refine Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_left, ← h_c_eq a]; exact h_al_scr.ne _ j)
          (fun b ↦ Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left, ← h_k_eq a]; exact h_al_scr.ne _ j)
            (fun o ↦ by cases Subsingleton.elim o 0; rw [QRegister.concat_apply_right, QRegister.concat_apply_right, ← h_sw_eq]; exact h_al_scr.ne _ j) b) i)
    (fun i ↦ ⟨Fin.castAdd (ru + bPh) ⟨i.val, lt_of_lt_of_le i.isLt hfit_a⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
    hs3_0
  have hs3 := CleanSim.ofSubTarget (faRegCmp r ru bPh aleph) (fun i ↦ by
    have hi := i.isLt
    by_cases h1 : i.val < aleph
    · have heq : i = Fin.castAdd (aleph + 1) ⟨i.val, h1⟩ := Fin.ext rfl
      rw [heq, QRegister.concat_apply_left]
      rw [show faRegCmp r ru bPh aleph (Fin.castAdd (aleph + 1) ⟨i.val, h1⟩) =
        faRegCoin r ru bPh aleph ⟨i.val, h1⟩ from
        Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_castAdd]; rw [if_pos (by omega)]; rfl), h_c_eq]
    · by_cases h2 : i.val < aleph + aleph
      · have heq : i = Fin.natAdd aleph (Fin.castAdd 1 ⟨i.val - aleph, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [show faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.castAdd 1 ⟨i.val - aleph, by omega⟩)) =
          faRegKeep r ru bPh aleph ⟨i.val - aleph, by omega⟩ from
          Fin.ext (by
            rw [faRegCmp_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
            rw [if_pos (by omega)]
            change 1 + nF + (aleph + (i.val - aleph)) = 1 + nF + aleph + (i.val - aleph); omega), h_k_eq]
      · have heq : i = Fin.natAdd aleph (Fin.natAdd aleph (0 : Fin 1)) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [show faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.natAdd aleph (0 : Fin 1))) =
          faIdxSw r ru bPh aleph from
          Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_natAdd, Fin.val_zero]; rw [if_neg (by omega)]; rfl), h_sw_eq]
        rfl) hs3_scr
  -- Step 4: `X rSwapFlag`
  have hs4_raw := CleanSim.ofCircuit (Var := Var) (QRegister.singleton rSwapFlag) (rBank.concat rAncHi hb_ah)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; rw [← h_sw_eq]; exact h_al_scr.ne _ j)
    (Circuit.X (0 : Wire 1))
  have hs4_on : (Circuit.X (0 : Wire 1)).onRegister (QRegister.singleton rSwapFlag) = Circuit.X rSwapFlag := by
    simp only [Circuit.X, Circuit.onRegister_relocates_gate]; congr 1
  rw [hs4_on] at hs4_raw
  have hs4 := CleanSim.ofSubTarget (QRegister.singleton (faIdxSw r ru bPh aleph))
    (fun j ↦ by fin_cases j; exact h_sw_eq.symm) hs4_raw
  -- Step 5: `cswapRegDyn`
  have hs5_0 := cswapRegDyn_cleanSim (Var := Var) v rSwapFlag anc0 rIdx rAlt hi_sw ha_sw hi_a
    (by change rSwapFlag ≠ _; exact hsw_b.ne 0 ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hi_b.ne i ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_b.ne i ⟨0, hfit_0⟩)
  have hs5_scr := CleanSim.ofSubScratch
    (by rw [QRegister.disjoint_iff]; intro i j
        refine Fin.addCases (fun o ↦ by cases Subsingleton.elim o 0; rw [QRegister.concat_apply_left, QRegister.singleton_apply, ← h_sw_eq]; exact h_al_scr.ne _ j)
          (fun b ↦ Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left, ← h_i_eq a]; exact h_al_scr.ne _ j)
            (fun a ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_right, ← h_a_eq a]; exact h_al_scr.ne _ j) b) i)
    (fun j ↦ by fin_cases j; exact ⟨Fin.castAdd (ru + bPh) ⟨0, hfit_0⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
    hs5_0
  have hs5 := CleanSim.ofSubTarget (faRegCswap r ru bPh aleph) (fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0; rw [hi0]
      change rSwapFlag = rAlias (faRegCswap r ru bPh aleph 0)
      rw [show faRegCswap r ru bPh aleph 0 = faIdxSw r ru bPh aleph from Fin.ext rfl, h_sw_eq]
    · by_cases h1 : i.val < 1 + nF
      · have heq : i = Fin.natAdd 1 (Fin.castAdd nF ⟨i.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [show faRegCswap r ru bPh aleph (Fin.natAdd 1 (Fin.castAdd nF ⟨i.val - 1, by omega⟩)) =
          faRegIdx r ru bPh aleph ⟨i.val - 1, by omega⟩ from
          Fin.ext (by
            rw [faRegCswap_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
            rw [if_neg (by omega), if_pos (by omega)]
            change 1 + (i.val - 1) = 1 + (i.val - 1); rfl), h_i_eq]
      · have heq : i = Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [show faRegCswap r ru bPh aleph (Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩)) =
          faRegAlt r ru bPh aleph ⟨i.val - 1 - nF, by omega⟩ from
          Fin.ext (by
            rw [faRegCswap_val]; simp only [Fin.val_natAdd]
            rw [if_neg (by omega), if_neg (by omega)]
            change 1 + (nF + (i.val - 1 - nF)) + aleph + aleph = 1 + nF + aleph + aleph + (i.val - 1 - nF); omega), h_a_eq]) hs5_scr
  -- Step 6: `jonesCSWAP`
  let rSign3 : QRegister 3 n :=
    { wires := ⟨fun i ↦ match i.val with | 0 => rSwapFlag | 1 => rS0 | _ => rS1,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | rfl | (simp_all [hsw_s0, hsw_s1, hs0_s1, hsw_s0.symm, hsw_s1.symm, hs0_s1.symm])⟩ }
  have hs6_0 := CleanSim.ofJonesCSWAP (Var := Var) v rSign3 (QRegister.singleton anc0)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;> fin_cases j <;>
        first | exact hsw_b.ne 0 ⟨0, hfit_0⟩ | exact hs0_b.ne 0 ⟨0, hfit_0⟩ | exact hs1_b.ne 0 ⟨0, hfit_0⟩)
    (0 : Wire 3) 1 2 0 (by decide) (by decide) (by decide)
  have hs6_scr := CleanSim.ofSubScratch
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;>
        first | (change rSwapFlag ≠ _; rw [← h_sw_eq]; exact h_al_scr.ne _ j)
              | (change rS0 ≠ _; rw [← h_s0_eq]; exact h_al_scr.ne _ j)
              | (change rS1 ≠ _; rw [← h_s1_eq]; exact h_al_scr.ne _ j))
    (fun j ↦ by fin_cases j; exact ⟨Fin.castAdd (ru + bPh) ⟨0, hfit_0⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
    hs6_0
  have hs6 := CleanSim.ofSubTarget (faRegCSign r ru bPh aleph)
    (fun j ↦ by fin_cases j <;> first | exact h_sw_eq.symm | exact h_s0_eq.symm | exact h_s1_eq.symm)
    hs6_scr
  -- Step 7: `CNOT rS0 rSign`
  have hs7_0 := CleanSim.ofCNOT (Var := Var) (QRegister.pair rS0 rSign hs0_sgn) (rBank.concat rAncHi hb_ah)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;>
        first | (change rS0 ≠ _; rw [← h_s0_eq]; exact h_al_scr.ne _ j)
              | (change rSign ≠ _; rw [← h_sgn_eq]; exact h_al_scr.ne _ j))
    (0 : Wire 2) 1 (by decide)
  have hs7 := CleanSim.ofSubTarget (faRegCnot r ru bPh aleph)
    (fun j ↦ by fin_cases j <;> first | exact h_s0_eq.symm | exact h_sgn_eq.symm)
    hs7_0
  have h12 := CleanSim.seq h_al_scr hs1 hs2
  have h13 := CleanSim.seq h_al_scr h12 hs3
  have h14 := CleanSim.seq h_al_scr h13 hs4
  have h15 := CleanSim.seq h_al_scr h14 hs5
  have h16 := CleanSim.seq h_al_scr h15 hs6
  have h17 := CleanSim.seq h_al_scr h16 hs7
  simp only [flatAliasUnitary, flatAliasDyn]
  simp only [← mul_assoc] at h17 ⊢
  exact h17

open Classical in
/-- Exact `CleanSim` proof for `flatAliasInvDyn` realizing `star (flatAliasUnitary ...)` on `rAlias`
using clean scratch `rBank ⊕ rAncHi`. -/
theorem flatAliasInvDyn_cleanSim {Var : Type} [DecidableEq Var] {r ru bPh aleph n : ℕ} (v : Var)
    (isGoodBar rS0 rS1 rSwapFlag rSign : Wire n)
    (rIdx rAlt : QRegister (r + (ru + bPh)) n)
    (rCoin rKeep : QRegister aleph n)
    (rBank : QRegister (2 ^ r * (aleph + (r + (ru + bPh)) + 1 + 1)) n)
    (rAncHi : QRegister (ru + bPh) n)
    (d : ℕ) (hd : 0 < d) (hd_le : d ≤ 2 ^ (r + (ru + bPh)))
    (rAlias : QRegister (flatAliasWidth r ru bPh aleph) n)
    (h_g_eq : rAlias (faIdxGood r ru bPh aleph) = isGoodBar)
    (h_i_eq : ∀ i, rAlias (faRegIdx r ru bPh aleph i) = rIdx i)
    (h_c_eq : ∀ i, rAlias (faRegCoin r ru bPh aleph i) = rCoin i)
    (h_k_eq : ∀ i, rAlias (faRegKeep r ru bPh aleph i) = rKeep i)
    (h_a_eq : ∀ i, rAlias (faRegAlt r ru bPh aleph i) = rAlt i)
    (h_s0_eq : rAlias (faIdxS0 r ru bPh aleph) = rS0)
    (h_s1_eq : rAlias (faIdxS1 r ru bPh aleph) = rS1)
    (h_sw_eq : rAlias (faIdxSw r ru bPh aleph) = rSwapFlag)
    (h_sgn_eq : rAlias (faIdxSgn r ru bPh aleph) = rSign)
    (hg_i : (QRegister.singleton isGoodBar).DisjointWires rIdx)
    (hg_c : (QRegister.singleton isGoodBar).DisjointWires rCoin)
    (hg_k : (QRegister.singleton isGoodBar).DisjointWires rKeep)
    (hg_a : (QRegister.singleton isGoodBar).DisjointWires rAlt)
    (hg_s0 : isGoodBar ≠ rS0) (hg_s1 : isGoodBar ≠ rS1)
    (hi_c : rIdx.DisjointWires rCoin) (hi_k : rIdx.DisjointWires rKeep)
    (hi_a : rIdx.DisjointWires rAlt)
    (hi_s0 : rIdx.DisjointWires (QRegister.singleton rS0))
    (hi_s1 : rIdx.DisjointWires (QRegister.singleton rS1))
    (hc_k : rCoin.DisjointWires rKeep) (hc_sw : rCoin.DisjointWires (QRegister.singleton rSwapFlag))
    (hk_a : rKeep.DisjointWires rAlt)
    (hk_s0 : rKeep.DisjointWires (QRegister.singleton rS0))
    (hk_s1 : rKeep.DisjointWires (QRegister.singleton rS1))
    (hk_sw : rKeep.DisjointWires (QRegister.singleton rSwapFlag))
    (ha_s0 : rAlt.DisjointWires (QRegister.singleton rS0))
    (ha_s1 : rAlt.DisjointWires (QRegister.singleton rS1))
    (ha_sw : (QRegister.singleton rSwapFlag).DisjointWires rAlt)
    (hi_sw : (QRegister.singleton rSwapFlag).DisjointWires rIdx)
    (hs0_s1 : rS0 ≠ rS1) (hsw_s0 : rSwapFlag ≠ rS0) (hsw_s1 : rSwapFlag ≠ rS1)
    (hs0_sgn : rS0 ≠ rSign)
    (hg_b : (QRegister.singleton isGoodBar).DisjointWires rBank)
    (hg_ah : (QRegister.singleton isGoodBar).DisjointWires rAncHi)
    (hi_b : rIdx.DisjointWires rBank) (hi_ah : rIdx.DisjointWires rAncHi)
    (hc_b : rCoin.DisjointWires rBank)
    (hk_b : rKeep.DisjointWires rBank) (hk_ah : rKeep.DisjointWires rAncHi)
    (ha_b : rAlt.DisjointWires rBank) (ha_ah : rAlt.DisjointWires rAncHi)
    (hs0_b : (QRegister.singleton rS0).DisjointWires rBank)
    (hs0_ah : (QRegister.singleton rS0).DisjointWires rAncHi)
    (hs1_b : (QRegister.singleton rS1).DisjointWires rBank)
    (hs1_ah : (QRegister.singleton rS1).DisjointWires rAncHi)
    (hsw_b : (QRegister.singleton rSwapFlag).DisjointWires rBank)
    (hb_ah : rBank.DisjointWires rAncHi)
    (h_al_scr : rAlias.DisjointWires (rBank.concat rAncHi hb_ah))
    (tbl : ℕ → ℕ) :
    CleanSim rAlias (rBank.concat rAncHi hb_ah)
      (star (flatAliasUnitary r ru bPh aleph d tbl))
      (flatAliasInvDyn (Var := Var) (r := r) (ru := ru) (bPh := bPh) (aleph := aleph) v
        isGoodBar rS0 rS1 rSwapFlag rSign rIdx rAlt rCoin rKeep rBank rAncHi d hd hd_le
        hg_i hg_c hg_k hg_a hg_s0 hg_s1 hi_c hi_k hi_a hi_s0 hi_s1
        hc_k hc_sw hk_a hk_s0 hk_s1 hk_sw ha_s0 ha_s1 ha_sw hi_sw
        hs0_s1 hsw_s0 hsw_s1 hs0_sgn
        hg_b hg_ah hi_b hi_ah hc_b hk_b hk_ah ha_b ha_ah hs0_b hs0_ah hs1_b hs1_ah hsw_b hb_ah tbl) := by
  let nF := r + (ru + bPh)
  let wQ := aleph + nF + 1 + 1
  have hka : rKeep.DisjointWires (rAlt.concat (QRegister.singleton rS0) ha_s0) :=
    disjoint_concat_right ha_s0 hk_a hk_s0
  have h_word_s1 : (rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).DisjointWires
      (QRegister.singleton rS1) :=
    disjoint_concat_left hka hk_s1
      (disjoint_concat_left ha_s0 ha_s1 (QRegister.singleton_disjoint hs0_s1))
  let rWord : QRegister wQ n :=
    regCast ((rKeep.concat (rAlt.concat (QRegister.singleton rS0) ha_s0) hka).concat
      (QRegister.singleton rS1) h_word_s1) (by omega)
  have hfit_a : aleph ≤ 2 ^ r * wQ :=
    le_trans (by omega) (Nat.le_mul_of_pos_left wQ (Nat.two_pow_pos r))
  have hfit_0 : 0 < 2 ^ r * wQ := Nat.mul_pos (Nat.two_pow_pos r) (by omega)
  let rCmpAnc : QRegister aleph n := prefixReg rBank aleph hfit_a
  let anc0 : Wire n := rBank ⟨0, hfit_0⟩
  have h_g_w : (QRegister.singleton isGoodBar).DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hg_k (disjoint_concat_right ha_s0 hg_a
        (QRegister.singleton_disjoint hg_s0)))
      (QRegister.singleton_disjoint hg_s1)
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_i_w : rIdx.DisjointWires rWord := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_right h_word_s1
      (disjoint_concat_right hka hi_k (disjoint_concat_right ha_s0 hi_a hi_s0)) hi_s1
    exact hdis.ne i ⟨j.val, by omega⟩
  have h_w_b : rWord.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_b (disjoint_concat_left ha_s0 ha_b hs0_b)) hs1_b
    exact hdis.ne ⟨i.val, by omega⟩ j
  have h_w_ah : rWord.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; dsimp only [rWord, regCast_apply]
    have hdis := disjoint_concat_left h_word_s1
      (disjoint_concat_left hka hk_ah (disjoint_concat_left ha_s0 ha_ah hs0_ah)) hs1_ah
    exact hdis.ne ⟨i.val, by omega⟩ j
  have h_w_eq : ∀ i : Fin wQ, rAlias (faRegWord r ru bPh aleph i) = rWord i := fun i ↦ by
    have hi := i.isLt
    by_cases h1 : i.val < aleph
    · have := h_k_eq ⟨i.val, h1⟩
      rw [show faRegWord r ru bPh aleph i = faRegKeep r ru bPh aleph ⟨i.val, h1⟩ from Fin.ext rfl, this]
      have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
          Fin.castAdd 1 (Fin.castAdd (nF + 1) ⟨i.val, h1⟩) := Fin.ext rfl
      dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_left, QRegister.concat_apply_left]
    · by_cases h2 : i.val < aleph + nF
      · have := h_a_eq ⟨i.val - aleph, by omega⟩
        rw [show faRegWord r ru bPh aleph i = faRegAlt r ru bPh aleph ⟨i.val - aleph, by omega⟩ from
          Fin.ext (by change 1 + nF + aleph + i.val = 1 + nF + aleph + aleph + (i.val - aleph); omega), this]
        have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
            Fin.castAdd 1 (Fin.natAdd aleph (Fin.castAdd 1 ⟨i.val - aleph, by omega⟩)) :=
          Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
        dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_left,
          QRegister.concat_apply_right, QRegister.concat_apply_left]
      · by_cases h3 : i.val = aleph + nF
        · rw [show faRegWord r ru bPh aleph i = faIdxS0 r ru bPh aleph from
            Fin.ext (by change 1 + nF + aleph + i.val = 1 + nF + aleph + aleph + nF; omega), h_s0_eq]
          have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
              Fin.castAdd 1 (Fin.natAdd aleph (Fin.natAdd nF (0 : Fin 1))) :=
            Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
          dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_left,
            QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
        · rw [show faRegWord r ru bPh aleph i = faIdxS1 r ru bPh aleph from
            Fin.ext (by change 1 + nF + aleph + i.val = 1 + nF + aleph + aleph + nF + 1; omega), h_s1_eq]
          have hj : (⟨i.val, by omega⟩ : Fin ((aleph + (nF + 1)) + 1)) =
              Fin.natAdd (aleph + (nF + 1)) (0 : Fin 1) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          dsimp only [rWord]; rw [regCast_apply, hj, QRegister.concat_apply_right]; rfl
  have hs1_raw := CleanSim.ofCircuit (Var := Var) rCoin (rBank.concat rAncHi hb_ah)
    (by rw [QRegister.disjoint_iff]; intro i j; rw [← h_c_eq i]; exact h_al_scr.ne _ j)
    (hadAll (QRegister.whole aleph))
  rw [hadAll_onRegister] at hs1_raw
  have hs1 := CleanSim.ofSubTarget (faRegCoin r ru bPh aleph) (fun i ↦ (h_c_eq i).symm) hs1_raw
  have hs2_raw := flatQroamDyn_cleanSim (Var := Var) v (by omega) isGoodBar rIdx rWord rBank rAncHi
    d hd hd_le hg_i h_g_w hg_b hg_ah h_i_w hi_b hi_ah h_w_b h_w_ah hb_ah tbl
  have hs2 := CleanSim.ofSubTarget (faRegQroam r ru bPh aleph) (fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0; rw [hi0]
      change isGoodBar = rAlias (faRegQroam r ru bPh aleph 0)
      rw [show faRegQroam r ru bPh aleph 0 = faIdxGood r ru bPh aleph from Fin.ext rfl, h_g_eq]
    · by_cases h1 : i.val < 1 + nF
      · have heq : i = Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [show faRegQroam r ru bPh aleph (Fin.natAdd 1 (Fin.castAdd wQ ⟨i.val - 1, by omega⟩)) =
          faRegIdx r ru bPh aleph ⟨i.val - 1, by omega⟩ from
          Fin.ext (by
            rw [faRegQroam_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
            rw [if_neg (by omega), if_pos (by omega)]
            change 1 + (i.val - 1) = 1 + (i.val - 1); rfl), h_i_eq]
      · have heq : i = Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [show faRegQroam r ru bPh aleph (Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩)) =
          faRegWord r ru bPh aleph ⟨i.val - 1 - nF, by omega⟩ from
          Fin.ext (by
            rw [faRegQroam_val]; simp only [Fin.val_natAdd]
            rw [if_neg (by omega), if_neg (by omega)]
            change 1 + (nF + (i.val - 1 - nF)) + aleph = 1 + nF + aleph + (i.val - 1 - nF); omega), h_w_eq]) hs2_raw
  have hs3_0 := cmpLt_cleanSim (Var := Var) v aleph rCoin rKeep rCmpAnc rSwapFlag hc_k
    (by rw [QRegister.disjoint_iff]; intro i j; exact hc_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩) hc_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact hk_b.ne i ⟨j.val, lt_of_lt_of_le j.isLt hfit_a⟩) hk_sw
    (by rw [QRegister.disjoint_iff]; intro i j; exact (hsw_b.ne j ⟨i.val, lt_of_lt_of_le i.isLt hfit_a⟩).symm)
  have hs3_scr := CleanSim.ofSubScratch
    (by rw [QRegister.disjoint_iff]; intro i j
        refine Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_left, ← h_c_eq a]; exact h_al_scr.ne _ j)
          (fun b ↦ Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left, ← h_k_eq a]; exact h_al_scr.ne _ j)
            (fun o ↦ by cases Subsingleton.elim o 0; rw [QRegister.concat_apply_right, QRegister.concat_apply_right, ← h_sw_eq]; exact h_al_scr.ne _ j) b) i)
    (fun i ↦ ⟨Fin.castAdd (ru + bPh) ⟨i.val, lt_of_lt_of_le i.isLt hfit_a⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
    hs3_0
  have hs3 := CleanSim.ofSubTarget (faRegCmp r ru bPh aleph) (fun i ↦ by
    have hi := i.isLt
    by_cases h1 : i.val < aleph
    · have heq : i = Fin.castAdd (aleph + 1) ⟨i.val, h1⟩ := Fin.ext rfl
      rw [heq, QRegister.concat_apply_left]
      rw [show faRegCmp r ru bPh aleph (Fin.castAdd (aleph + 1) ⟨i.val, h1⟩) =
        faRegCoin r ru bPh aleph ⟨i.val, h1⟩ from
        Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_castAdd]; rw [if_pos (by omega)]; rfl), h_c_eq]
    · by_cases h2 : i.val < aleph + aleph
      · have heq : i = Fin.natAdd aleph (Fin.castAdd 1 ⟨i.val - aleph, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [show faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.castAdd 1 ⟨i.val - aleph, by omega⟩)) =
          faRegKeep r ru bPh aleph ⟨i.val - aleph, by omega⟩ from
          Fin.ext (by
            rw [faRegCmp_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
            rw [if_pos (by omega)]
            change 1 + nF + (aleph + (i.val - aleph)) = 1 + nF + aleph + (i.val - aleph); omega), h_k_eq]
      · have heq : i = Fin.natAdd aleph (Fin.natAdd aleph (0 : Fin 1)) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [show faRegCmp r ru bPh aleph (Fin.natAdd aleph (Fin.natAdd aleph (0 : Fin 1))) =
          faIdxSw r ru bPh aleph from
          Fin.ext (by rw [faRegCmp_val]; simp only [Fin.val_natAdd, Fin.val_zero]; rw [if_neg (by omega)]; rfl), h_sw_eq]
        rfl) hs3_scr
  have hs4_raw := CleanSim.ofCircuit (Var := Var) (QRegister.singleton rSwapFlag) (rBank.concat rAncHi hb_ah)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i; rw [← h_sw_eq]; exact h_al_scr.ne _ j)
    (Circuit.X (0 : Wire 1))
  have hs4_on : (Circuit.X (0 : Wire 1)).onRegister (QRegister.singleton rSwapFlag) = Circuit.X rSwapFlag := by
    simp only [Circuit.X, Circuit.onRegister_relocates_gate]; congr 1
  rw [hs4_on] at hs4_raw
  have hs4 := CleanSim.ofSubTarget (QRegister.singleton (faIdxSw r ru bPh aleph))
    (fun j ↦ by fin_cases j; exact h_sw_eq.symm) hs4_raw
  have hs5_0 := cswapRegDyn_cleanSim (Var := Var) v rSwapFlag anc0 rIdx rAlt hi_sw ha_sw hi_a
    (by change rSwapFlag ≠ _; exact hsw_b.ne 0 ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact hi_b.ne i ⟨0, hfit_0⟩)
    (by rw [QRegister.disjoint_iff]; intro i j; exact ha_b.ne i ⟨0, hfit_0⟩)
  have hs5_scr := CleanSim.ofSubScratch
    (by rw [QRegister.disjoint_iff]; intro i j
        refine Fin.addCases (fun o ↦ by cases Subsingleton.elim o 0; rw [QRegister.concat_apply_left, QRegister.singleton_apply, ← h_sw_eq]; exact h_al_scr.ne _ j)
          (fun b ↦ Fin.addCases (fun a ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_left, ← h_i_eq a]; exact h_al_scr.ne _ j)
            (fun a ↦ by rw [QRegister.concat_apply_right, QRegister.concat_apply_right, ← h_a_eq a]; exact h_al_scr.ne _ j) b) i)
    (fun j ↦ by fin_cases j; exact ⟨Fin.castAdd (ru + bPh) ⟨0, hfit_0⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
    hs5_0
  have hs5 := CleanSim.ofSubTarget (faRegCswap r ru bPh aleph) (fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0; rw [hi0]
      change rSwapFlag = rAlias (faRegCswap r ru bPh aleph 0)
      rw [show faRegCswap r ru bPh aleph 0 = faIdxSw r ru bPh aleph from Fin.ext rfl, h_sw_eq]
    · by_cases h1 : i.val < 1 + nF
      · have heq : i = Fin.natAdd 1 (Fin.castAdd nF ⟨i.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [show faRegCswap r ru bPh aleph (Fin.natAdd 1 (Fin.castAdd nF ⟨i.val - 1, by omega⟩)) =
          faRegIdx r ru bPh aleph ⟨i.val - 1, by omega⟩ from
          Fin.ext (by
            rw [faRegCswap_val]; simp only [Fin.val_natAdd, Fin.val_castAdd]
            rw [if_neg (by omega), if_pos (by omega)]
            change 1 + (i.val - 1) = 1 + (i.val - 1); rfl), h_i_eq]
      · have heq : i = Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [heq, QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [show faRegCswap r ru bPh aleph (Fin.natAdd 1 (Fin.natAdd nF ⟨i.val - 1 - nF, by omega⟩)) =
          faRegAlt r ru bPh aleph ⟨i.val - 1 - nF, by omega⟩ from
          Fin.ext (by
            rw [faRegCswap_val]; simp only [Fin.val_natAdd]
            rw [if_neg (by omega), if_neg (by omega)]
            change 1 + (nF + (i.val - 1 - nF)) + aleph + aleph = 1 + nF + aleph + aleph + (i.val - 1 - nF); omega), h_a_eq]) hs5_scr
  let rSign3 : QRegister 3 n :=
    { wires := ⟨fun i ↦ match i.val with | 0 => rSwapFlag | 1 => rS0 | _ => rS1,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | rfl | (simp_all [hsw_s0, hsw_s1, hs0_s1, hsw_s0.symm, hsw_s1.symm, hs0_s1.symm])⟩ }
  have hs6_0 := CleanSim.ofJonesCSWAP (Var := Var) v rSign3 (QRegister.singleton anc0)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;> fin_cases j <;>
        first | exact hsw_b.ne 0 ⟨0, hfit_0⟩ | exact hs0_b.ne 0 ⟨0, hfit_0⟩ | exact hs1_b.ne 0 ⟨0, hfit_0⟩)
    (0 : Wire 3) 1 2 0 (by decide) (by decide) (by decide)
  have hs6_scr := CleanSim.ofSubScratch
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;>
        first | (change rSwapFlag ≠ _; rw [← h_sw_eq]; exact h_al_scr.ne _ j)
              | (change rS0 ≠ _; rw [← h_s0_eq]; exact h_al_scr.ne _ j)
              | (change rS1 ≠ _; rw [← h_s1_eq]; exact h_al_scr.ne _ j))
    (fun j ↦ by fin_cases j; exact ⟨Fin.castAdd (ru + bPh) ⟨0, hfit_0⟩, by rw [QRegister.concat_apply_left]; rfl⟩)
    hs6_0
  have hs6 := CleanSim.ofSubTarget (faRegCSign r ru bPh aleph)
    (fun j ↦ by fin_cases j <;> first | exact h_sw_eq.symm | exact h_s0_eq.symm | exact h_s1_eq.symm)
    hs6_scr
  have hs7_0 := CleanSim.ofCNOT (Var := Var) (QRegister.pair rS0 rSign hs0_sgn) (rBank.concat rAncHi hb_ah)
    (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i <;>
        first | (change rS0 ≠ _; rw [← h_s0_eq]; exact h_al_scr.ne _ j)
              | (change rSign ≠ _; rw [← h_sgn_eq]; exact h_al_scr.ne _ j))
    (0 : Wire 2) 1 (by decide)
  have hs7 := CleanSim.ofSubTarget (faRegCnot r ru bPh aleph)
    (fun j ↦ by fin_cases j <;> first | exact h_s0_eq.symm | exact h_sgn_eq.symm)
    hs7_0
  rw [star_flatAliasUnitary]
  have h76 := CleanSim.seq h_al_scr hs7 hs6
  have h75 := CleanSim.seq h_al_scr h76 hs5
  have h74 := CleanSim.seq h_al_scr h75 hs4
  have h73 := CleanSim.seq h_al_scr h74 hs3
  have h72 := CleanSim.seq h_al_scr h73 hs2
  have h71 := CleanSim.seq h_al_scr h72 hs1
  simp only [flatAliasInvDyn]
  simp only [← mul_assoc] at h71 ⊢
  exact h71

end QuantumComputation.THC
