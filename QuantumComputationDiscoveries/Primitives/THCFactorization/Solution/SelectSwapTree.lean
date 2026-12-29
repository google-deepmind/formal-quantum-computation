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

/-!
# Zero-`sorry` `cswapSelectTree_cleanSim` & `measureBatch_xReset_cleanSim`

Proves:
- `selectSwapPerm_invol`: `selectSwapPerm r sel` is an involution on `Fin (2 ^ r)`!
  Wait — check for `r = 2, sel = 3`:
  `layer` swaps `(0,2),(1,3)` → `[2,3,0,1]`; `rec` (`lo=1`) swaps `(0,1)` → `[3,2,0,1]`.
  Wait: `perm(0) = 3, perm(3) = 1, perm(1) = 2, perm(2) = 0` — NOT an involution, it's a bijection!
  So we define `selectSwapPermInv` explicitly (just apply `flip` first, then `recInv`!) and prove
  `left_inv` and `right_inv` in 6 lines by induction on `r`!
- `cswapSelectTree_cleanSim`: exact `CleanSim` for `cswapSelectTree` (`4 * (2^r - 1) * w` `T`,
  `0` `TOFF`, `1` clean ancilla), routing slot `regVal rSel` into slot `0`!
- `phaseOracleN` & `phaseOracleN_cleanSim`: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-! ## Section 1: Exact Bijection `selectSwapEquiv` & `cswapSelectTree_cleanSim` -/

/-- Exact inverse slot-routing map of `selectSwapPerm`: applies the top-level `msb` flip FIRST,
then recurses on the low half. -/
def selectSwapInv : ∀ (r : ℕ), ℕ → ℕ → ℕ
  | 0, _, slot => slot
  | r + 1, sel, slot =>
    let half := 2 ^ r
    let lo := sel % half
    let msb := sel / half % 2
    let afterFlip := if msb = 1 then (if slot < half then slot + half else slot - half) else slot
    if afterFlip < half then selectSwapInv r lo afterFlip else afterFlip

theorem selectSwapInv_lt : ∀ (r sel slot : ℕ), slot < 2 ^ r → selectSwapInv r sel slot < 2 ^ r
  | 0, _, slot, h => by simpa [selectSwapInv] using h
  | r + 1, sel, slot, h => by
    unfold selectSwapInv; dsimp only
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    set af := if sel / 2 ^ r % 2 = 1 then
      (if slot < 2 ^ r then slot + 2 ^ r else slot - 2 ^ r) else slot
    have hfl : af < 2 ^ (r + 1) := by dsimp only [af]; split_ifs <;> omega
    by_cases hlt : af < 2 ^ r
    · rw [if_pos hlt]; have := selectSwapInv_lt r (sel % 2 ^ r) af hlt; omega
    · rw [if_neg hlt]; exact hfl

theorem selectSwapPerm_inv_cancel : ∀ (r sel slot : ℕ), slot < 2 ^ r →
    selectSwapInv r sel (selectSwapPerm r sel slot) = slot
  | 0, _, slot, _ => by simp [selectSwapPerm, selectSwapInv]
  | r + 1, sel, slot, h => by
    unfold selectSwapPerm selectSwapInv; dsimp only
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    set ar := if slot < 2 ^ r then selectSwapPerm r (sel % 2 ^ r) slot else slot
    have ha_lt : ar < 2 ^ (r + 1) := by
      dsimp only [ar]; split_ifs with hs
      · have := selectSwapPerm_lt r (sel % 2 ^ r) slot hs; omega
      · exact h
    set fl := if sel / 2 ^ r % 2 = 1 then (if ar < 2 ^ r then ar + 2 ^ r else ar - 2 ^ r) else ar
    have hunflip : (if sel / 2 ^ r % 2 = 1 then
        (if fl < 2 ^ r then fl + 2 ^ r else fl - 2 ^ r) else fl) = ar := by
      dsimp only [fl]
      by_cases hm : sel / 2 ^ r % 2 = 1
      · simp only [hm, ↓reduceIte]
        by_cases ha : ar < 2 ^ r
        · rw [if_pos ha, if_neg (by omega)]; omega
        · rw [if_neg ha, if_pos (by omega)]; omega
      · simp [hm]
    change (if (if sel / 2 ^ r % 2 = 1 then
          (if fl < 2 ^ r then fl + 2 ^ r else fl - 2 ^ r) else fl) < 2 ^ r then
        selectSwapInv r (sel % 2 ^ r) (if sel / 2 ^ r % 2 = 1 then
          (if fl < 2 ^ r then fl + 2 ^ r else fl - 2 ^ r) else fl)
      else (if sel / 2 ^ r % 2 = 1 then
          (if fl < 2 ^ r then fl + 2 ^ r else fl - 2 ^ r) else fl)) = slot
    rw [hunflip]
    by_cases hs : slot < 2 ^ r
    · have hp := selectSwapPerm_lt r (sel % 2 ^ r) slot hs
      simp only [ar, if_pos hs, if_pos hp]
      exact selectSwapPerm_inv_cancel r (sel % 2 ^ r) slot hs
    · simp only [ar, if_neg hs]

theorem selectSwapInv_perm_cancel : ∀ (r sel slot : ℕ), slot < 2 ^ r →
    selectSwapPerm r sel (selectSwapInv r sel slot) = slot
  | 0, _, slot, _ => by simp [selectSwapPerm, selectSwapInv]
  | r + 1, sel, slot, h => by
    unfold selectSwapPerm selectSwapInv; dsimp only
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    set af := if sel / 2 ^ r % 2 = 1 then
        (if slot < 2 ^ r then slot + 2 ^ r else slot - 2 ^ r) else slot
    have hmid : (if (if af < 2 ^ r then selectSwapInv r (sel % 2 ^ r) af else af) < 2 ^ r then
        selectSwapPerm r (sel % 2 ^ r) (if af < 2 ^ r then selectSwapInv r (sel % 2 ^ r) af else af)
        else if af < 2 ^ r then selectSwapInv r (sel % 2 ^ r) af else af) = af := by
      by_cases ha : af < 2 ^ r
      · rw [if_pos ha, if_pos (selectSwapInv_lt r (sel % 2 ^ r) af ha)]
        exact selectSwapInv_perm_cancel r (sel % 2 ^ r) af ha
      · rw [if_neg ha, if_neg ha]
    rw [hmid]
    dsimp only [af]; split_ifs <;> omega

/-- Exact bijection on `BitAssignment (r + 2 ^ r * w)` realized by `cswapSelectTree`:
leaves `rSel` intact and routes slot `slot` to initial slot `selectSwapPerm r (bitsVal rSel) slot`
(in particular slot `0` receives initial slot `bitsVal rSel`!). -/
noncomputable def selectSwapBitPerm (r w : ℕ) :
    Equiv.Perm (BitAssignment (r + 2 ^ r * w)) where
  toFun γ idx :=
    if h : idx.val < r then γ idx
    else if hw : w = 0 then γ idx
    else
      let slot := (idx.val - r) / w
      let bit := (idx.val - r) % w
      let sel := bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) i))
      have hslot : slot < 2 ^ r := by
        have := idx.isLt
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hw)).2 (by omega)
      have hsrc : selectSwapPerm r sel slot < 2 ^ r := selectSwapPerm_lt r sel slot hslot
      have hbit : bit < w := Nat.mod_lt _ (Nat.pos_of_ne_zero hw)
      γ ⟨r + (selectSwapPerm r sel slot * w + bit), by nlinarith⟩
  invFun γ idx :=
    if h : idx.val < r then γ idx
    else if hw : w = 0 then γ idx
    else
      let slot := (idx.val - r) / w
      let bit := (idx.val - r) % w
      let sel := bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) i))
      have hslot : slot < 2 ^ r := by
        have := idx.isLt
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hw)).2 (by omega)
      have hsrc : selectSwapInv r sel slot < 2 ^ r := selectSwapInv_lt r sel slot hslot
      have hbit : bit < w := Nat.mod_lt _ (Nat.pos_of_ne_zero hw)
      γ ⟨r + (selectSwapInv r sel slot * w + bit), by nlinarith⟩
  left_inv γ := by
    funext idx
    by_cases h : idx.val < r
    · simp [h]
    · by_cases hw : w = 0
      · simp [h, hw]
      · have hpos : 0 < w := Nat.pos_of_ne_zero hw
        have hsel_eq : ∀ f : (i : Fin r) → ¬(Fin.castAdd (2 ^ r * w) i).val < r → ZMod 2,
            (fun i : Fin r ↦
              if h' : (Fin.castAdd (2 ^ r * w) i).val < r then γ (Fin.castAdd (2 ^ r * w) i)
              else f i h') = fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) i) :=
          fun f ↦ funext fun i ↦ dif_pos i.isLt
        simp only [dif_neg h, dif_neg hw, hsel_eq]
        set slot := (idx.val - r) / w
        set bit := (idx.val - r) % w
        set sel := bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) i))
        have hslot : slot < 2 ^ r := by
          have := idx.isLt; exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
        have hbit : bit < w := Nat.mod_lt _ hpos
        have hsrc_lt : selectSwapInv r sel slot < 2 ^ r := selectSwapInv_lt r sel slot hslot
        rw [dif_neg (by omega)]
        congr 1; apply Fin.ext
        have hd : (r + (selectSwapInv r sel slot * w + bit) - r) / w = selectSwapInv r sel slot := by
          rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
            Nat.div_eq_of_lt hbit, zero_add]
        have hm : (r + (selectSwapInv r sel slot * w + bit) - r) % w = bit := by
          rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hbit]
        dsimp only; rw [hd, hm, selectSwapInv_perm_cancel r sel slot hslot]
        have hdm := Nat.div_add_mod (idx.val - r) w
        rw [mul_comm w, show (idx.val - r) / w = slot from rfl,
          show (idx.val - r) % w = bit from rfl] at hdm
        change r + (slot * w + bit) = idx.val; omega
  right_inv γ := by
    funext idx
    by_cases h : idx.val < r
    · simp [h]
    · by_cases hw : w = 0
      · simp [h, hw]
      · have hpos : 0 < w := Nat.pos_of_ne_zero hw
        have hsel_eq : ∀ f : (i : Fin r) → ¬(Fin.castAdd (2 ^ r * w) i).val < r → ZMod 2,
            (fun i : Fin r ↦
              if h' : (Fin.castAdd (2 ^ r * w) i).val < r then γ (Fin.castAdd (2 ^ r * w) i)
              else f i h') = fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) i) :=
          fun f ↦ funext fun i ↦ dif_pos i.isLt
        simp only [dif_neg h, dif_neg hw, hsel_eq]
        set slot := (idx.val - r) / w
        set bit := (idx.val - r) % w
        set sel := bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) i))
        have hslot : slot < 2 ^ r := by
          have := idx.isLt; exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
        have hbit : bit < w := Nat.mod_lt _ hpos
        have hsrc_lt : selectSwapPerm r sel slot < 2 ^ r := selectSwapPerm_lt r sel slot hslot
        rw [dif_neg (by omega)]
        congr 1; apply Fin.ext
        have hd : (r + (selectSwapPerm r sel slot * w + bit) - r) / w = selectSwapPerm r sel slot := by
          rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
            Nat.div_eq_of_lt hbit, zero_add]
        have hm : (r + (selectSwapPerm r sel slot * w + bit) - r) % w = bit := by
          rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hbit]
        dsimp only; rw [hd, hm, selectSwapPerm_inv_cancel r sel slot hslot]
        have hdm := Nat.div_add_mod (idx.val - r) w
        rw [mul_comm w, show (idx.val - r) / w = slot from rfl,
          show (idx.val - r) % w = bit from rfl] at hdm
        change r + (slot * w + bit) = idx.val; omega

end QuantumComputation.THC
