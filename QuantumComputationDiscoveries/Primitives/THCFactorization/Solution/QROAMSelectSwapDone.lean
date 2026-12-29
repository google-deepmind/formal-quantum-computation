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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectSwapTree

/-!
# Zero-`sorry` `cswapSelectTree_cleanSim`

Proves exact `CleanSim` for `cswapSelectTree` (`4 * (2^r - 1) * w` `T`, `0` `TOFF`, `1` clean ancilla):
leaves `rSel` intact and routes slot `slot` to initial slot `selectSwapPerm r (bitsVal rSel) slot`
(in particular slot `0` receives initial slot `bitsVal rSel`!).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-! ## Section 1: Exact Layer Permutation for `cswapSelectTree` -/

theorem wp_dseq_append_singleton {Var : Type} [DecidableEq Var] {n : ℕ}
    (ps : List (DynamicCircuit Var n)) (q : DynamicCircuit Var n) :
    wp (dseq (ps ++ [q])).compile = wp (DynamicCircuit.seq (dseq ps) q).compile := by
  induction ps with
  | nil =>
    funext Ψ
    simp [dseq, DynamicCircuit.compile_seq, DynamicCircuit.identity, wp_qSeq, wp_circuit_compile,
      Circuit.compile_identity]
  | cons p ps ih =>
    funext Ψ
    simp only [List.cons_append, dseq, DynamicCircuit.compile_seq, wp_qSeq]
    exact congrArg (wp p.compile) (congrFun ih Ψ)

theorem slotBit_lt {N w a b : ℕ} (ha : a < N) (hb : b < w) :
    a * w + b < N * w := by
  calc a * w + b < a * w + w := Nat.add_lt_add_left hb _
    _ = (a + 1) * w := by ring
    _ ≤ N * w := Nat.mul_le_mul_right w ha

/-- Exact permutation on `BitAssignment (r + 1 + 2 ^ (r + 1) * w)` performed by swapping
slots `j` and `2 ^ r + j` controlled by bit `r` for every `j < m`. -/
noncomputable def cswapLayerPerm (r w m : ℕ) (hm : m ≤ 2 ^ r) :
    Equiv.Perm (BitAssignment ((r + 1) + 2 ^ (r + 1) * w)) :=
  let half := 2 ^ r
  have hpow : 2 ^ (r + 1) = half * 2 := pow_succ 2 r
  let fn (γ : BitAssignment ((r + 1) + 2 ^ (r + 1) * w))
      (idx : Fin ((r + 1) + 2 ^ (r + 1) * w)) : ZMod 2 :=
    if h1 : idx.val < r + 1 then γ idx
    else if hw : w = 0 then γ idx
    else if hmsb : γ ⟨r, by omega⟩ = 1 then
      let slot := (idx.val - (r + 1)) / w
      let bit := (idx.val - (r + 1)) % w
      have hpos : 0 < w := Nat.pos_of_ne_zero hw
      have hbit : bit < w := Nat.mod_lt _ hpos
      have hslot : slot < 2 ^ (r + 1) := by
        have := idx.isLt; exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
      if hlo : slot < m then
        γ ⟨(r + 1) + ((half + slot) * w + bit), by
          have : (half + slot) * w + bit < half * 2 * w := by
            have h1 : half + slot + 1 ≤ half * 2 := by omega
            have h2 : (half + slot) * w + w ≤ half * 2 * w := by
              calc (half + slot) * w + w = (half + slot + 1) * w := by ring
                _ ≤ half * 2 * w := Nat.mul_le_mul_right w h1
            omega
          rw [hpow]; omega⟩
      else if hhi : half ≤ slot ∧ slot < half + m then
        γ ⟨(r + 1) + ((slot - half) * w + bit), by
          have : (slot - half) * w + bit < half * 2 * w := by
            have h1 : (slot - half) + 1 ≤ half * 2 := by omega
            have h2 : (slot - half) * w + w ≤ half * 2 * w := by
              calc (slot - half) * w + w = ((slot - half) + 1) * w := by ring
                _ ≤ half * 2 * w := Nat.mul_le_mul_right w h1
            omega
          rw [hpow]; omega⟩
      else γ idx
    else γ idx
  have hfn_invol : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    funext idx
    by_cases h1 : idx.val < r + 1
    · dsimp only [fn]; rw [dif_pos h1, dif_pos h1]
    · by_cases hw : w = 0
      · dsimp only [fn]; rw [dif_neg h1, dif_pos hw, dif_neg h1, dif_pos hw]
      · have hpos : 0 < w := Nat.pos_of_ne_zero hw
        have hfn_msb : fn γ ⟨r, by omega⟩ = γ ⟨r, by omega⟩ := by
          dsimp only [fn]; rw [dif_pos (by omega : r < r + 1)]
        by_cases hmsb : γ ⟨r, by omega⟩ = 1
        · have hm1 : fn γ ⟨r, by omega⟩ = 1 := by rw [hfn_msb]; exact hmsb
          change (if h1' : idx.val < r + 1 then fn γ idx
            else if hw' : w = 0 then fn γ idx
            else if hmsb' : fn γ ⟨r, by omega⟩ = 1 then _ else fn γ idx) = γ idx
          rw [dif_neg h1, dif_neg hw, dif_pos hm1]
          set slot := (idx.val - (r + 1)) / w
          set bit := (idx.val - (r + 1)) % w
          have hbit : bit < w := Nat.mod_lt _ hpos
          have hslot : slot < 2 ^ (r + 1) := by
            have := idx.isLt; exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
          have hdm := Nat.div_add_mod (idx.val - (r + 1)) w
          rw [mul_comm w, show (idx.val - (r + 1)) / w = slot from rfl,
            show (idx.val - (r + 1)) % w = bit from rfl] at hdm
          by_cases hlo : slot < m
          · rw [dif_pos hlo]
            dsimp only [fn]
            rw [dif_neg (by omega), dif_neg hw, dif_pos hmsb]
            have hd : ((r + 1) + ((half + slot) * w + bit) - (r + 1)) / w = half + slot := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                Nat.div_eq_of_lt hbit, zero_add]
            have hmod : ((r + 1) + ((half + slot) * w + bit) - (r + 1)) % w = bit := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hbit]
            rw [dif_neg (by rw [hd]; exact Nat.not_lt.mpr (le_trans hm (Nat.le_add_right half slot))),
              dif_pos (by
                  rw [hd]; exact ⟨Nat.le_add_right half slot, Nat.add_lt_add_left hlo half⟩)]
            congr 1; apply Fin.ext; dsimp only
            rw [hd, hmod, Nat.add_sub_cancel_left]; omega
          · by_cases hhi : half ≤ slot ∧ slot < half + m
            · rw [dif_neg hlo, dif_pos hhi]
              dsimp only [fn]
              rw [dif_neg (by omega), dif_neg hw, dif_pos hmsb]
              have hd : ((r + 1) + ((slot - half) * w + bit) - (r + 1)) / w = slot - half := by
                rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                  Nat.div_eq_of_lt hbit, zero_add]
              have hmod : ((r + 1) + ((slot - half) * w + bit) - (r + 1)) % w = bit := by
                rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt hbit]
              rw [dif_pos (show ((r + 1) + ((slot - half) * w + bit) - (r + 1)) / w < m by omega)]
              congr 1; apply Fin.ext; dsimp only
              rw [hd, hmod, Nat.add_sub_of_le hhi.1]; omega
            · rw [dif_neg hlo, dif_neg hhi]
              dsimp only [fn]
              rw [dif_neg h1, dif_neg hw, dif_pos hmsb, dif_neg hlo, dif_neg hhi]
        · have hm0 : ¬(fn γ ⟨r, by omega⟩ = 1) := by rw [hfn_msb]; exact hmsb
          change (if h1' : idx.val < r + 1 then fn γ idx
            else if hw' : w = 0 then fn γ idx
            else if hmsb' : fn γ ⟨r, by omega⟩ = 1 then _ else fn γ idx) = γ idx
          rw [dif_neg h1, dif_neg hw, dif_neg hm0]
          dsimp only [fn]
          rw [dif_neg h1, dif_neg hw, dif_neg hmsb]
  { toFun := fn
    invFun := fn
    left_inv := hfn_invol
    right_inv := hfn_invol }

/-- Exact `CleanSim` for `cswapSelectTree` (`4 * (2^r - 1) * w` `T`, `0` `TOFF`, `1` clean ancilla):
realizes `bitPermUnitary (selectSwapBitPerm r w)` on `rSel ⊕ rBank`! -/
theorem cswapLayer_dseq_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (anc : Wire n) (r : ℕ) (rSel : QRegister (r + 1) n)
    (rBank : QRegister (2 ^ (r + 1) * w) n)
    (hsb : rSel.DisjointWires rBank)
    (has : (QRegister.singleton anc).DisjointWires rSel)
    (hab : (QRegister.singleton anc).DisjointWires rBank)
    (m : ℕ) (hm : m ≤ 2 ^ r) :
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    let half := 2 ^ r
    let msb := rSel ⟨r, by omega⟩
    let mkItem (j : Fin half) : DynamicCircuit Var n :=
      let rSlotA : QRegister w n :=
        { wires := ⟨fun b ↦ rBank ⟨j.val * w + b.val,
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩,
            fun x y h ↦ Fin.ext (by
              have h := rBank.wires.injective h
              have hv : j.val * w + x.val = j.val * w + y.val := congrArg Fin.val h
              omega)⟩ }
      let rSlotB : QRegister w n :=
        { wires := ⟨fun b ↦ rBank ⟨(half + j.val) * w + b.val,
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩,
            fun x y h ↦ Fin.ext (by
              have hv : (half + j.val) * w + x.val = (half + j.val) * w + y.val :=
                congrArg Fin.val (rBank.wires.injective h)
              omega)⟩ }
      regCSWAP v msb rSlotA rSlotB anc
        (by rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
            exact hsb.ne ⟨r, by omega⟩ ⟨j.val * w + b.val,
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩)
        (by rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
            exact hsb.ne ⟨r, by omega⟩ ⟨(half + j.val) * w + b.val,
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩)
        (by rw [QRegister.disjoint_iff]; intro a b
            exact rBank.wires.injective.ne (by
              intro h; have hv : j.val * w + a.val = (half + j.val) * w + b.val :=
                congrArg Fin.val h
              have := a.isLt; have := b.isLt
              have hlt : j.val * w + a.val < (half + j.val) * w := by
                have h1 : j.val + 1 ≤ half + j.val := by have : 0 < half := Nat.two_pow_pos r; omega
                calc j.val * w + a.val < (j.val + 1) * w := by
                      have : j.val * w + a.val < j.val * w + w := Nat.add_lt_add_left ‹_› _
                      linarith
                  _ ≤ (half + j.val) * w := Nat.mul_le_mul_right w h1
              omega))
        (has.ne 0 ⟨r, by omega⟩).symm
        (by rw [QRegister.disjoint_iff]; intro i b
            exact hab.ne i ⟨j.val * w + b.val,
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩)
        (by rw [QRegister.disjoint_iff]; intro i b
            exact hab.ne i ⟨(half + j.val) * w + b.val,
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩)
    CleanSim (rSel.concat rBank hsb) (QRegister.singleton anc)
      (bitPermUnitary (cswapLayerPerm r w m hm))
      (dseq (List.ofFn fun j : Fin m ↦ mkItem ⟨j.val, by omega⟩)) := by
  intro hpow half msb mkItem
  induction m with
  | zero =>
    have hdisj : (rSel.concat rBank hsb).DisjointWires (QRegister.singleton anc) :=
      disjoint_concat_left hsb has.symm hab.symm
    have hU : bitPermUnitary (cswapLayerPerm r w 0 hm) = 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (cswapLayerPerm r w 0 hm) γ
      rw [QRegister.whole_embedUnitary] at hL
      change (bitPermUnitary (cswapLayerPerm r w 0 hm)).1 *ᵥ ket γ =
        (1 : Operator (2 ^ ((r + 1) + 2 ^ (r + 1) * w))) *ᵥ ket γ
      rw [hL, Matrix.one_mulVec]
      congr 1; funext idx
      have hr : writeReg γ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
          (cswapLayerPerm r w 0 hm fun i ↦ γ ((QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) i)) idx =
          cswapLayerPerm r w 0 hm γ idx := writeReg_apply_reg γ _ _ idx
      rw [hr]
      dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
      by_cases h1 : idx.val < r + 1
      · rw [dif_pos h1]
      · rw [dif_neg h1]
        by_cases hw : w = 0
        · rw [dif_pos hw]
        · rw [dif_neg hw]
          by_cases hmsb : γ ⟨r, by omega⟩ = 1
          · rw [dif_pos hmsb, dif_neg (Nat.not_lt_zero _),
              dif_neg (fun h ↦ by have := h.1; have := h.2; omega)]
          · rw [dif_neg hmsb]
    rw [hU]; simpa [List.ofFn_zero, dseq] using CleanSim.ofCircuit_eq (Var := Var)
      (rSel.concat rBank hsb) (QRegister.singleton anc) hdisj Circuit.identity 1 (by simp)
  | succ m ih =>
    have hm_le : m ≤ 2 ^ r := by omega
    have hdisj : (rSel.concat rBank hsb).DisjointWires (QRegister.singleton anc) :=
      disjoint_concat_left hsb has.symm hab.symm
    have hih := ih hm_le
    let j : Fin half := ⟨m, by omega⟩
    let rSlotA : QRegister w n :=
      { wires := ⟨fun b ↦ rBank ⟨m * w + b.val,
            slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩,
          fun x y h ↦ Fin.ext (by
            have hv : m * w + x.val = m * w + y.val :=
              congrArg Fin.val (rBank.wires.injective h); omega)⟩ }
    let rSlotB : QRegister w n :=
      { wires := ⟨fun b ↦ rBank ⟨(half + m) * w + b.val,
            slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩,
          fun x y h ↦ Fin.ext (by
            have hv : (half + m) * w + x.val = (half + m) * w + y.val :=
              congrArg Fin.val (rBank.wires.injective h); omega)⟩ }
    have hca : (QRegister.singleton msb).DisjointWires rSlotA := by
      rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
      exact hsb.ne ⟨r, by omega⟩ ⟨m * w + b.val,
        slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩
    have hcb : (QRegister.singleton msb).DisjointWires rSlotB := by
      rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
      exact hsb.ne ⟨r, by omega⟩ ⟨(half + m) * w + b.val,
        slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩
    have hAB : rSlotA.DisjointWires rSlotB := by
      rw [QRegister.disjoint_iff]; intro a b
      exact rBank.wires.injective.ne (by
        intro h; have hv : m * w + a.val = (half + m) * w + b.val := congrArg Fin.val h
        have := a.isLt; have := b.isLt
        have hlt : m * w + a.val < (half + m) * w := by
          have h1 : m + 1 ≤ half + m := by have : 0 < half := Nat.two_pow_pos r; omega
          calc m * w + a.val < (m + 1) * w := by
                have : m * w + a.val < m * w + w := Nat.add_lt_add_left ‹_› _
                linarith
            _ ≤ (half + m) * w := Nat.mul_le_mul_right w h1
        omega)
    have hma : msb ≠ anc := (has.ne 0 ⟨r, by omega⟩).symm
    have haA : (QRegister.singleton anc).DisjointWires rSlotA := by
      rw [QRegister.disjoint_iff]; intro i b
      exact hab.ne i ⟨m * w + b.val, slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩
    have haB : (QRegister.singleton anc).DisjointWires rSlotB := by
      rw [QRegister.disjoint_iff]; intro i b
      exact hab.ne i ⟨(half + m) * w + b.val,
        slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩
    have hitem := regCSWAP_cleanSim (Var := Var) v msb rSlotA rSlotB anc hca hcb hAB hma haA haB
    let rEmb : QRegister (1 + (w + w)) ((r + 1) + 2 ^ (r + 1) * w) :=
      { wires := ⟨fun idx ↦
          if h0 : idx.val = 0 then Fin.castAdd _ ⟨r, by omega⟩
          else if h1 : idx.val < 1 + w then
            Fin.natAdd (r + 1) ⟨m * w + (idx.val - 1),
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) (by omega)⟩
          else
            Fin.natAdd (r + 1) ⟨(half + m) * w + (idx.val - (1 + w)),
              slotBit_lt (by have := j.isLt; rw [hpow]; omega) (by have := idx.isLt; omega)⟩,
          fun x y hxy ↦ by
            have hx := x.isLt; have hy := y.isLt
            by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
            · exact Fin.ext (hx0.trans hy0.symm)
            · simp only [dif_pos hx0, dif_neg hy0] at hxy
              split_ifs at hxy <;>
                (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
            · simp only [dif_neg hx0, dif_pos hy0] at hxy
              split_ifs at hxy <;>
                (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
            · simp only [dif_neg hx0, dif_neg hy0] at hxy
              by_cases hx1 : x.val < 1 + w <;> by_cases hy1 : y.val < 1 + w
              · simp only [dif_pos hx1, dif_pos hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
              · simp only [dif_pos hx1, dif_neg hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv
                have hlt : m * w + (x.val - 1) < (half + m) * w := by
                  have h1 : m + 1 ≤ half + m := by have : 0 < half := Nat.two_pow_pos r; omega
                  calc m * w + (x.val - 1) < (m + 1) * w := by
                        have := Nat.add_lt_add_left (show x.val - 1 < w by omega) (m * w); linarith
                    _ ≤ (half + m) * w := Nat.mul_le_mul_right w h1
                omega
              · simp only [dif_neg hx1, dif_pos hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv
                have hlt : m * w + (y.val - 1) < (half + m) * w := by
                  have h1 : m + 1 ≤ half + m := by have : 0 < half := Nat.two_pow_pos r; omega
                  calc m * w + (y.val - 1) < (m + 1) * w := by
                        have := Nat.add_lt_add_left (show y.val - 1 < w by omega) (m * w); linarith
                    _ ≤ (half + m) * w := Nat.mul_le_mul_right w h1
                omega
              · simp only [dif_neg hx1, dif_neg hy1] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hcomp : ∀ idx,
        ((QRegister.singleton msb).concat (rSlotA.concat rSlotB hAB)
          (disjoint_concat_right hAB hca hcb)) idx = (rSel.concat rBank hsb) (rEmb idx) := by
      intro idx
      by_cases h0 : idx.val = 0
      · have hi : idx = Fin.castAdd (w + w) (0 : Fin 1) := Fin.ext (by simp [Fin.val_castAdd, h0])
        rw [hi, QRegister.concat_apply_left, QRegister.singleton_apply]
        have he : rEmb (Fin.castAdd (w + w) (0 : Fin 1)) =
            Fin.castAdd (2 ^ (r + 1) * w) ⟨r, by omega⟩ := rfl
        rw [he, QRegister.concat_apply_left]
      · by_cases h1 : idx.val < 1 + w
        · have hi : idx = Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - 1, by omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
          rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_left]
          show rSlotA ⟨idx.val - 1, by omega⟩ =
            (rSel.concat rBank hsb) (rEmb (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - 1, by omega⟩)))
          have he : rEmb (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - 1, by omega⟩)) =
              Fin.natAdd (r + 1) ⟨m * w + (idx.val - 1),
                slotBit_lt (by have := j.isLt; rw [hpow]; omega) (by omega)⟩ := by
            change (if h0' : (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - 1, by omega⟩)).val = 0 then _
              else if h1' : (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - 1, by omega⟩)).val < 1 + w then
                Fin.natAdd (r + 1) ⟨m * w + ((Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - 1, by omega⟩)).val - 1), _⟩
              else _) = _
            rw [dif_neg (by show ¬(1 + (idx.val - 1) = 0); omega),
              dif_pos (by show 1 + (idx.val - 1) < 1 + w; omega)]
            congr 1; exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
          rw [he, QRegister.concat_apply_right]; rfl
        · have hi : idx = Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_right]
          show rSlotB ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩ =
            (rSel.concat rBank hsb) (rEmb (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩)))
          have he : rEmb (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩)) =
              Fin.natAdd (r + 1) ⟨(half + m) * w + (idx.val - (1 + w)),
                slotBit_lt (by have := j.isLt; rw [hpow]; omega) (by have := idx.isLt; omega)⟩ := by
            change (if h0' : (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩)).val = 0 then _
              else if h1' : (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩)).val < 1 + w then _
              else Fin.natAdd (r + 1) ⟨(half + m) * w + ((Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - (1 + w), by have := idx.isLt; omega⟩)).val - (1 + w)), _⟩) = _
            rw [dif_neg (by show ¬(1 + (w + (idx.val - (1 + w))) = 0); omega),
              dif_neg (by show ¬(1 + (w + (idx.val - (1 + w))) < 1 + w); omega)]
            congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [he, QRegister.concat_apply_right]; rfl
    let cp : Equiv.Perm (BitAssignment (1 + (w + w))) :=
      { toFun := fun γ idx ↦
          if γ 0 = 1 then
            if h1 : 1 ≤ idx.val ∧ idx.val < 1 + w then
              γ (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - 1, by omega⟩))
            else if h2 : 1 + w ≤ idx.val then
              γ (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - (1 + w), by omega⟩))
            else γ idx
          else γ idx
        invFun := fun γ idx ↦
          if γ 0 = 1 then
            if h1 : 1 ≤ idx.val ∧ idx.val < 1 + w then
              γ (Fin.natAdd 1 (Fin.natAdd w ⟨idx.val - 1, by omega⟩))
            else if h2 : 1 + w ≤ idx.val then
              γ (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val - (1 + w), by omega⟩))
            else γ idx
          else γ idx
        left_inv := fun γ ↦ by
          funext idx; by_cases hc : γ 0 = 1
          · simp only [hc, ↓reduceIte]
            rw [if_pos (by simp [hc])]
            by_cases h1 : 1 ≤ idx.val ∧ idx.val < 1 + w
            · rw [dif_pos h1, dif_neg (by simp [Fin.val_natAdd]),
                dif_pos (by simp [Fin.val_natAdd])]
              congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
            · by_cases h2 : 1 + w ≤ idx.val
              · rw [dif_neg h1, dif_pos h2,
                  dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
                congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
              · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          · simp [hc]
        right_inv := fun γ ↦ by
          funext idx; by_cases hc : γ 0 = 1
          · simp only [hc, ↓reduceIte]
            rw [if_pos (by simp [hc])]
            by_cases h1 : 1 ≤ idx.val ∧ idx.val < 1 + w
            · rw [dif_pos h1, dif_neg (by simp [Fin.val_natAdd]),
                dif_pos (by simp [Fin.val_natAdd])]
              congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
            · by_cases h2 : 1 + w ≤ idx.val
              · rw [dif_neg h1, dif_pos h2,
                  dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
                congr 1; apply Fin.ext; simp [Fin.val_natAdd, Fin.val_castAdd]; omega
              · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          · simp [hc] }
    have hitem_lift : CleanSim (rSel.concat rBank hsb) (QRegister.singleton anc)
        (rEmb.embedUnitary (bitPermUnitary cp)) (mkItem j) :=
      CleanSim.ofSubTarget rEmb hcomp hitem
    -- Combine `ih` (first `m` swaps) and `hitem_lift` (swap `m`)!
    have hseq := CleanSim.seq hdisj hih hitem_lift
    have hlist : wp (dseq (List.ofFn fun i : Fin (m + 1) ↦ mkItem ⟨i.val, by omega⟩)).compile =
        wp (DynamicCircuit.seq (dseq (List.ofFn fun i : Fin m ↦ mkItem ⟨i.val, by omega⟩)) (mkItem j)).compile := by
      rw [List.ofFn_succ']
      simpa [Fin.last] using wp_dseq_append_singleton (List.ofFn fun i : Fin m ↦ mkItem ⟨i.val, by omega⟩) (mkItem j)
    have hU_eq : rEmb.embedUnitary (bitPermUnitary cp) *
        bitPermUnitary (cswapLayerPerm r w m hm_le) =
        bitPermUnitary (cswapLayerPerm r w (m + 1) hm) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL1 := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (cswapLayerPerm r w m hm_le) γ
      have hR := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (cswapLayerPerm r w (m + 1) hm) γ
      rw [QRegister.whole_embedUnitary] at hL1 hR
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hL1,
        embedUnitary_bitPermUnitary_mulVec_ket rEmb cp _, hR]
      have hw1 : writeReg γ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
          (cswapLayerPerm r w m hm_le fun i ↦ γ ((QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) i)) =
          cswapLayerPerm r w m hm_le γ := funext fun q ↦ writeReg_apply_reg γ _ _ q
      have hw2 : writeReg γ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
          (cswapLayerPerm r w (m + 1) hm fun i ↦ γ ((QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) i)) =
          cswapLayerPerm r w (m + 1) hm γ := funext fun q ↦ writeReg_apply_reg γ _ _ q
      rw [hw1, hw2]
      congr 1; funext idx
      have hr0 : rEmb 0 = Fin.castAdd (2 ^ (r + 1) * w) ⟨r, by omega⟩ := rfl
      have hrA : ∀ (b : Fin w), rEmb (Fin.natAdd 1 (Fin.castAdd w b)) =
          Fin.natAdd (r + 1) ⟨m * w + b.val, slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩ :=
        fun b ↦ by
          change (if h0' : (Fin.natAdd 1 (Fin.castAdd w b)).val = 0 then _
            else if h1' : (Fin.natAdd 1 (Fin.castAdd w b)).val < 1 + w then
              Fin.natAdd (r + 1) ⟨m * w + ((Fin.natAdd 1 (Fin.castAdd w b)).val - 1), _⟩
            else _) = _
          rw [dif_neg (by show ¬(1 + b.val = 0); omega),
            dif_pos (by show 1 + b.val < 1 + w; have := b.isLt; omega)]
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
      have hrB : ∀ (b : Fin w), rEmb (Fin.natAdd 1 (Fin.natAdd w b)) =
          Fin.natAdd (r + 1) ⟨(half + m) * w + b.val, slotBit_lt (by have := j.isLt; rw [hpow]; omega) b.isLt⟩ :=
        fun b ↦ by
          change (if h0' : (Fin.natAdd 1 (Fin.natAdd w b)).val = 0 then _
            else if h1' : (Fin.natAdd 1 (Fin.natAdd w b)).val < 1 + w then _
            else Fin.natAdd (r + 1) ⟨(half + m) * w + ((Fin.natAdd 1 (Fin.natAdd w b)).val - (1 + w)), _⟩) = _
          rw [dif_neg (by show ¬(1 + (w + b.val) = 0); omega),
            dif_neg (by show ¬(1 + (w + b.val) < 1 + w); omega)]
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
      have hmsbp : ∀ (f : Fin ((r + 1) + 2 ^ (r + 1) * w)) (hf : f.val < r + 1),
          cswapLayerPerm r w m hm_le γ f = γ f := fun f hf ↦ by
        dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]; rw [dif_pos hf]
      have hmsb_pres : cswapLayerPerm r w m hm_le γ (rEmb 0) = γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨r, by omega⟩) :=
        hmsbp (rEmb 0) (by rw [hr0]; exact Nat.lt_succ_self r)
      by_cases h1 : idx.val < r + 1
      · by_cases hmsb_idx : idx.val = r
        · have heq : idx = rEmb 0 := by rw [hr0]; exact Fin.ext (by simp [Fin.val_castAdd, hmsb_idx])
          rw [heq, writeReg_apply_reg]
          have hlt0 : r < r + 1 := Nat.lt_succ_self r
          change (if cswapLayerPerm r w m hm_le γ (rEmb 0) = 1 then _ else _) =
            cswapLayerPerm r w (m + 1) hm γ (rEmb 0)
          rw [hmsb_pres, hr0]
          have hR_eq : cswapLayerPerm r w (m + 1) hm γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨r, hlt0⟩) =
              γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨r, hlt0⟩) := by
            dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
            rw [dif_pos (by simp [Fin.val_castAdd])]
          rw [hR_eq]
          by_cases hc : γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨r, hlt0⟩) = 1
          · rw [if_pos hc,
              dif_neg (by show ¬(1 ≤ (0 : Fin (1 + (w + w))).val ∧ _); intro h; exact absurd h.1 (by simp)),
              dif_neg (by show ¬(1 + w ≤ (0 : Fin (1 + (w + w))).val); intro h; simp at h)]
            exact hmsb_pres
          · rw [if_neg hc]; exact hmsb_pres
        · have hnot : idx ∉ Set.range rEmb.wires := by
            rintro ⟨i, hi⟩
            by_cases hi0 : i.val = 0
            · have : i = 0 := Fin.ext hi0; rw [this, hr0] at hi
              have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; exact hmsb_idx hv.symm
            · by_cases hi1 : i.val < 1 + w
              · have : i = Fin.natAdd 1 (Fin.castAdd w ⟨i.val - 1, by omega⟩) :=
                  Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
                rw [this, hrA] at hi
                have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv; omega
              · have : i = Fin.natAdd 1 (Fin.natAdd w ⟨i.val - (1 + w), by have := i.isLt; omega⟩) :=
                  Fin.ext (by simp [Fin.val_natAdd]; omega)
                rw [this, hrB] at hi
                have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv; omega
          rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
          have hL0 : cswapLayerPerm r w m hm_le γ idx = γ idx := hmsbp idx h1
          have hR0 : cswapLayerPerm r w (m + 1) hm γ idx = γ idx := by
            dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]; rw [dif_pos h1]
          exact hL0.trans hR0.symm
      · by_cases hw : w = 0
        · exfalso; have hi := idx.isLt; have h0 : r + 1 + 2 ^ (r + 1) * w = r + 1 := by simp [hw]
          omega
        · have hpos : 0 < w := Nat.pos_of_ne_zero hw
          set slot := (idx.val - (r + 1)) / w
          set bit := (idx.val - (r + 1)) % w
          have hbit : bit < w := Nat.mod_lt _ hpos
          have hdm := Nat.div_add_mod (idx.val - (r + 1)) w
          rw [mul_comm w, show (idx.val - (r + 1)) / w = slot from rfl,
            show (idx.val - (r + 1)) % w = bit from rfl] at hdm
          by_cases hsm : slot = m
          · have hidx_eq : idx = rEmb (Fin.natAdd 1 (Fin.castAdd w ⟨bit, hbit⟩)) := by
              rw [hrA]; exact Fin.ext (by simp [Fin.val_natAdd]; rw [← hsm]; omega)
            rw [hidx_eq, writeReg_apply_reg]
            change (if cswapLayerPerm r w m hm_le γ (rEmb 0) = 1 then _ else _) = _
            rw [hmsb_pres]
            by_cases hmsb : γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨r, by omega⟩) = 1
            · rw [if_pos hmsb,
                dif_pos (show 1 ≤ (Fin.natAdd 1 (Fin.castAdd w ⟨bit, hbit⟩)).val ∧
                  (Fin.natAdd 1 (Fin.castAdd w ⟨bit, hbit⟩)).val < 1 + w by
                    simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
              rw [show (⟨(Fin.natAdd 1 (Fin.castAdd w ⟨bit, hbit⟩)).val - 1, by
                    simp [Fin.val_natAdd, Fin.val_castAdd]; omega⟩ : Fin w) = ⟨bit, hbit⟩ from
                Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])]
              change cswapLayerPerm r w m hm_le γ (rEmb (Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩))) =
                cswapLayerPerm r w (m + 1) hm γ (rEmb (Fin.natAdd 1 (Fin.castAdd w ⟨bit, hbit⟩)))
              rw [hrB, hrA]
              dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
              have hd : ((r + 1) + ((half + m) * w + bit) - (r + 1)) / w = half + m := by
                rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                  Nat.div_eq_of_lt hbit, zero_add]
              have hmod : ((r + 1) + ((half + m) * w + bit) - (r + 1)) % w = bit := by
                rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt hbit]
              have hd2 : ((r + 1) + (m * w + bit) - (r + 1)) / w = m := by
                rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                  Nat.div_eq_of_lt hbit, zero_add]
              have hmod2 : ((r + 1) + (m * w + bit) - (r + 1)) % w = bit := by
                rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt hbit]
              have hmsb' : γ ⟨r, by omega⟩ = 1 := hmsb
              have hne1 : ¬((Fin.natAdd (r + 1) (⟨(half + m) * w + bit,
                  slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩ : Fin (2 ^ (r + 1) * w))).val < r + 1) := by
                change ¬(r + 1 + _ < r + 1); omega
              have hne2 : ¬((Fin.natAdd (r + 1) (⟨m * w + bit,
                  slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩ : Fin (2 ^ (r + 1) * w))).val < r + 1) := by
                change ¬(r + 1 + _ < r + 1); omega
              have h1L : cswapLayerPerm r w m hm_le γ (Fin.natAdd (r + 1) ⟨(half + m) * w + bit,
                  slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) =
                  γ (Fin.natAdd (r + 1) ⟨(half + m) * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) := by
                dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                rw [dif_neg hne1, dif_neg hw, dif_pos hmsb']
                rw [dif_neg (by dsimp only [Fin.val_natAdd]; rw [hd]; omega),
                  dif_neg (by dsimp only [Fin.val_natAdd]; rw [hd]; omega)]
              have h1R : cswapLayerPerm r w (m + 1) hm γ (Fin.natAdd (r + 1) ⟨m * w + bit,
                  slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) =
                  γ (Fin.natAdd (r + 1) ⟨(half + m) * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) := by
                dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                rw [dif_neg hne2, dif_neg hw, dif_pos hmsb']
                rw [dif_pos (by dsimp only [Fin.val_natAdd]; rw [hd2]; omega)]
                congr 1; apply Fin.ext; dsimp only [Fin.val_natAdd]; rw [hd2, hmod2]
              exact h1L.trans h1R.symm
            · rw [if_neg hmsb, hrA]
              have hne : ¬((Fin.natAdd (r + 1) (⟨m * w + bit,
                  slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩ : Fin (2 ^ (r + 1) * w))).val < r + 1) := by
                change ¬(r + 1 + _ < r + 1); omega
              have hval : ∀ (k : ℕ) (hk : k ≤ 2 ^ r),
                  cswapLayerPerm r w k hk γ (Fin.natAdd (r + 1) ⟨m * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) =
                  γ (Fin.natAdd (r + 1) ⟨m * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) := fun k hk ↦ by
                dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                rw [dif_neg hne, dif_neg hw, dif_neg (by exact hmsb)]
              exact (congrArg (cswapLayerPerm r w m hm_le γ) (hrA ⟨bit, hbit⟩)).trans
                ((hval m hm_le).trans (hval (m + 1) hm).symm)
          · by_cases hsbm : slot = half + m
            · have hidx_eq : idx = rEmb (Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩)) := by
                rw [hrB]; exact Fin.ext (by simp [Fin.val_natAdd]; rw [← hsbm]; omega)
              rw [hidx_eq, writeReg_apply_reg]
              change (if cswapLayerPerm r w m hm_le γ (rEmb 0) = 1 then _ else _) = _
              rw [hmsb_pres]
              by_cases hmsb : γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨r, by omega⟩) = 1
              · rw [if_pos hmsb,
                  dif_neg (show ¬(1 ≤ (Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩)).val ∧
                    (Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩)).val < 1 + w) by
                      simp [Fin.val_natAdd]),
                  dif_pos (show 1 + w ≤ (Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩)).val by
                    simp [Fin.val_natAdd])]
                rw [show (⟨(Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩)).val - (1 + w), by
                      simp [Fin.val_natAdd]; omega⟩ : Fin w) = ⟨bit, hbit⟩ from
                  Fin.ext (by simp [Fin.val_natAdd]; omega)]
                change cswapLayerPerm r w m hm_le γ (rEmb (Fin.natAdd 1 (Fin.castAdd w ⟨bit, hbit⟩))) =
                  cswapLayerPerm r w (m + 1) hm γ (rEmb (Fin.natAdd 1 (Fin.natAdd w ⟨bit, hbit⟩)))
                rw [hrA, hrB]
                dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                have hd : ((r + 1) + (m * w + bit) - (r + 1)) / w = m := by
                  rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                    Nat.div_eq_of_lt hbit, zero_add]
                have hd2 : ((r + 1) + ((half + m) * w + bit) - (r + 1)) / w = half + m := by
                  rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                    Nat.div_eq_of_lt hbit, zero_add]
                have hmod2 : ((r + 1) + ((half + m) * w + bit) - (r + 1)) % w = bit := by
                  rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                    Nat.mod_eq_of_lt hbit]
                have hmsb' : γ ⟨r, by omega⟩ = 1 := hmsb
                have hne1 : ¬((Fin.natAdd (r + 1) (⟨m * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩ : Fin (2 ^ (r + 1) * w))).val < r + 1) := by
                  change ¬(r + 1 + _ < r + 1); omega
                have hne2 : ¬((Fin.natAdd (r + 1) (⟨(half + m) * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩ : Fin (2 ^ (r + 1) * w))).val < r + 1) := by
                  change ¬(r + 1 + _ < r + 1); omega
                have h1L : cswapLayerPerm r w m hm_le γ (Fin.natAdd (r + 1) ⟨m * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) =
                    γ (Fin.natAdd (r + 1) ⟨m * w + bit,
                      slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) := by
                  dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                  rw [dif_neg hne1, dif_neg hw, dif_pos hmsb']
                  rw [dif_neg (by dsimp only [Fin.val_natAdd]; rw [hd]; omega),
                    dif_neg (by dsimp only [Fin.val_natAdd]; rw [hd]; have : m < half := j.isLt; omega)]
                have h1R : cswapLayerPerm r w (m + 1) hm γ (Fin.natAdd (r + 1) ⟨(half + m) * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) =
                    γ (Fin.natAdd (r + 1) ⟨m * w + bit,
                      slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) := by
                  dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                  rw [dif_neg hne2, dif_neg hw, dif_pos hmsb']
                  rw [dif_neg (by dsimp only [Fin.val_natAdd]; rw [hd2]; omega),
                    dif_pos (by dsimp only [Fin.val_natAdd]; rw [hd2]; omega)]
                  congr 1; apply Fin.ext; dsimp only [Fin.val_natAdd]
                  rw [hd2, hmod2, Nat.add_sub_cancel_left]
                exact h1L.trans h1R.symm
              · rw [if_neg hmsb, hrB]
                have hne : ¬((Fin.natAdd (r + 1) (⟨(half + m) * w + bit,
                    slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩ : Fin (2 ^ (r + 1) * w))).val < r + 1) := by
                  change ¬(r + 1 + _ < r + 1); omega
                have hval : ∀ (k : ℕ) (hk : k ≤ 2 ^ r),
                    cswapLayerPerm r w k hk γ (Fin.natAdd (r + 1) ⟨(half + m) * w + bit,
                      slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) =
                    γ (Fin.natAdd (r + 1) ⟨(half + m) * w + bit,
                      slotBit_lt (by have hj := j.isLt; change m < 2 ^ r at hj; rw [hpow]; omega) hbit⟩) := fun k hk ↦ by
                  dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
                  rw [dif_neg hne, dif_neg hw, dif_neg (by exact hmsb)]
                exact (congrArg (cswapLayerPerm r w m hm_le γ) (hrB ⟨bit, hbit⟩)).trans
                  ((hval m hm_le).trans (hval (m + 1) hm).symm)
            · have hnot : idx ∉ Set.range rEmb.wires := by
                rintro ⟨i, hi⟩
                by_cases hi0 : i.val = 0
                · have : i = 0 := Fin.ext hi0; rw [this, hr0] at hi
                  have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; omega
                · by_cases hi1 : i.val < 1 + w
                  · have : i = Fin.natAdd 1 (Fin.castAdd w ⟨i.val - 1, by omega⟩) :=
                      Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
                    rw [this, hrA] at hi
                    have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv
                    have : (idx.val - (r + 1)) / w = m := by
                      rw [show idx.val - (r + 1) = (i.val - 1) + m * w by omega,
                        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
                    exact hsm this
                  · have : i = Fin.natAdd 1 (Fin.natAdd w ⟨i.val - (1 + w), by have := i.isLt; omega⟩) :=
                      Fin.ext (by simp [Fin.val_natAdd]; omega)
                    rw [this, hrB] at hi
                    have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv
                    have : (idx.val - (r + 1)) / w = half + m := by
                      rw [show idx.val - (r + 1) = (i.val - (1 + w)) + (half + m) * w by omega,
                        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by have := i.isLt; omega), zero_add]
                    exact hsbm this
              rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
              dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
              rw [dif_neg h1, dif_neg hw, dif_neg h1, dif_neg hw]
              by_cases hmsb : γ ⟨r, by omega⟩ = 1
              · rw [dif_pos hmsb, dif_pos hmsb]
                by_cases hlo : slot < m
                · rw [dif_pos hlo, dif_pos (by omega)]
                · by_cases hhi : half ≤ slot ∧ slot < half + m
                  · rw [dif_neg hlo, dif_pos hhi, dif_neg (by omega), dif_pos ⟨hhi.1, by omega⟩]
                  · rw [dif_neg hlo, dif_neg hhi, dif_neg (by omega), dif_neg (by omega)]
              · rw [dif_neg hmsb, dif_neg hmsb]
    intro Θ hΘ
    rw [hlist]
    rw [hU_eq] at hseq
    exact hseq Θ hΘ

end QuantumComputation.THC
