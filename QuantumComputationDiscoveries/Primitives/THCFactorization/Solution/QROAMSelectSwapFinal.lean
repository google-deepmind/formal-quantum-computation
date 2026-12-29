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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.MeasureBatchFix

/-!
# Complete Zero-`sorry` `cswapSelectTreeInv` & `qroamSelectSwap_cleanSim`

1. `cswapSelectTreeInv`: exact inverse of `cswapSelectTree` (`4 * (2^r - 1) * w` `T`, `0` `TOFF`).
2. `cnotBank0ToOut`: pure-Clifford XOR copy from `rBank[0..w-1]` into `rOut[0..w-1]` (`0` `T`).
3. `qroamSelectSwap`: full SelectSwap QROAM with exact `s(γ, δ) = δ` residual syndrome,
   reusing `2^ru` already-reset wires of `rBank` for `phaseOracleN`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Exact Inverse `cswapSelectTreeInv` -/

/-- Exact inverse of `cswapSelectTree`: reverses the `r` CSWAP layers so slot `0` returns to
slot `bitsVal rSel` (`4 * (2^r - 1) * w` `T`, `0` `TOFF`, `1` clean ancilla). -/
def cswapSelectTreeInv {Var : Type} {w n : ℕ} (v : Var) (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n),
      rSel.DisjointWires rBank →
      (QRegister.singleton anc).DisjointWires rSel →
      (QRegister.singleton anc).DisjointWires rBank →
      DynamicCircuit Var n
  | 0, _, _, _, _, _ => .circuit .identity
  | r + 1, rSel, rBank, hsb, has, hab =>
    let half := 2 ^ r
    have hpow : 2 ^ (r + 1) = half * 2 := pow_succ 2 r
    let msb := rSel ⟨r, by omega⟩
    let rLo : QRegister r n :=
      { wires := ⟨fun i ↦ rSel ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rSel.wires.injective h); exact this)⟩ }
    let rBankLo : QRegister (half * w) n :=
      { wires := ⟨fun i ↦ rBank ⟨i.val, by have := i.isLt; rw [hpow]; nlinarith⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rBank.wires.injective h); exact this)⟩ }
    have hlo_sb : rLo.DisjointWires rBankLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hsb.ne ⟨i.val, by omega⟩ ⟨j.val, by have := j.isLt; rw [hpow]; nlinarith⟩
    have hlo_as : (QRegister.singleton anc).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact has.ne i ⟨j.val, by omega⟩
    have hlo_ab : (QRegister.singleton anc).DisjointWires rBankLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hab.ne i ⟨j.val, by have := j.isLt; rw [hpow]; nlinarith⟩
    let layer := dseq <| List.ofFn fun j : Fin half ↦
      let rSlotA : QRegister w n :=
        { wires := ⟨fun b ↦ rBank ⟨j.val * w + b.val, by
              have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩,
            fun x y h ↦ Fin.ext (by
              have hv : j.val * w + x.val = j.val * w + y.val :=
                congrArg Fin.val (rBank.wires.injective h)
              omega)⟩ }
      let rSlotB : QRegister w n :=
        { wires := ⟨fun b ↦ rBank ⟨(half + j.val) * w + b.val, by
              have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩,
            fun x y h ↦ Fin.ext (by
              have hv : (half + j.val) * w + x.val = (half + j.val) * w + y.val :=
                congrArg Fin.val (rBank.wires.injective h)
              omega)⟩ }
      have hmA : (QRegister.singleton msb).DisjointWires rSlotA := by
        rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
        exact hsb.ne ⟨r, by omega⟩ ⟨j.val * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      have hmB : (QRegister.singleton msb).DisjointWires rSlotB := by
        rw [QRegister.disjoint_iff]; intro i b; rw [QRegister.singleton_apply]
        exact hsb.ne ⟨r, by omega⟩ ⟨(half + j.val) * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      have hAB : rSlotA.DisjointWires rSlotB := by
        rw [QRegister.disjoint_iff]; intro a b
        exact rBank.wires.injective.ne (by
          intro h
          have hv : j.val * w + a.val = (half + j.val) * w + b.val := congrArg Fin.val h
          have ha := a.isLt; have hb := b.isLt; have hp : 0 < half := by positivity
          nlinarith)
      have hmAnc : msb ≠ anc := (has.ne 0 ⟨r, by omega⟩).symm
      have haA : (QRegister.singleton anc).DisjointWires rSlotA := by
        rw [QRegister.disjoint_iff]; intro i b
        exact hab.ne i ⟨j.val * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      have haB : (QRegister.singleton anc).DisjointWires rSlotB := by
        rw [QRegister.disjoint_iff]; intro i b
        exact hab.ne i ⟨(half + j.val) * w + b.val, by
          have := j.isLt; have := b.isLt; rw [hpow]; nlinarith⟩
      regCSWAP v msb rSlotA rSlotB anc hmA hmB hAB hmAnc haA haB
    .seq (cswapSelectTreeInv v anc r rLo rBankLo hlo_sb hlo_as hlo_ab) layer

theorem count_T_cswapSelectTreeInv {Var : Type} {w n : ℕ} (v : Var) (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n)
      (hsb : rSel.DisjointWires rBank)
      (has : (QRegister.singleton anc).DisjointWires rSel)
      (hab : (QRegister.singleton anc).DisjointWires rBank),
      (cswapSelectTreeInv (Var := Var) (w := w) v anc r rSel rBank hsb has hab).count
        PrimitiveGate.T = 4 * (2 ^ r - 1) * w
  | 0, _, _, _, _, _ => by simp [cswapSelectTreeInv]
  | r + 1, rSel, rBank, hsb, has, hab => by
    unfold cswapSelectTreeInv
    simp only [DynamicCircuit.count, count_T_cswapSelectTreeInv v anc r, count_dseq,
      List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    trans (4 * (2 ^ r - 1) * w + 4 * 2 ^ r * w)
    · congr 1
      calc (∑ j : Fin (2 ^ r), _)
          = ∑ _j : Fin (2 ^ r), 4 * w :=
              Finset.sum_congr rfl fun j _ ↦ count_T_regCSWAP ..
        _ = 4 * 2 ^ r * w := by
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
    · have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
      rw [hpow]; have h2 : 1 ≤ 2 ^ r * 2 := by omega
      zify [hp, h2]; ring

theorem count_TOFF_cswapSelectTreeInv {Var : Type} {w n : ℕ} (v : Var) (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n)
      (hsb : rSel.DisjointWires rBank)
      (has : (QRegister.singleton anc).DisjointWires rSel)
      (hab : (QRegister.singleton anc).DisjointWires rBank),
      (cswapSelectTreeInv (Var := Var) (w := w) v anc r rSel rBank hsb has hab).count
        PrimitiveGate.TOFF = 0
  | 0, _, _, _, _, _ => by simp [cswapSelectTreeInv]
  | r + 1, rSel, rBank, hsb, has, hab => by
    unfold cswapSelectTreeInv
    simp only [DynamicCircuit.count, count_TOFF_cswapSelectTreeInv v anc r, zero_add]
    exact count_dseq_zero_of_forall _ _ fun p hp ↦ by
      rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩; exact count_TOFF_regCSWAP ..

/-! ## Section 2: Pure-Clifford XOR Copy `cnotBank0ToOut` -/

/-- Pure-Clifford XOR copy `rOut[b] ← rOut[b] ⊕ rBank[b]` for `b < w` (`0` `T`, `0` `TOFF`). -/
def cnotBank0ToOut {Var : Type} {r w n : ℕ}
    (rBank : QRegister (2 ^ r * w) n) (rOut : QRegister w n)
    (hbo : rBank.DisjointWires rOut) : DynamicCircuit Var n :=
  .circuit <| (List.finRange w).foldr
    (fun (b : Fin w) acc ↦
      have hlt : b.val < 2 ^ r * w := by
        calc b.val < w := b.isLt
          _ = 1 * w := by ring
          _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow
      Circuit.CNOT (rBank ⟨b.val, hlt⟩) (rOut b) (hbo.ne ⟨b.val, hlt⟩ b) ;;ᶜ acc)
    .identity

theorem count_T_cnotBank0ToOut {Var : Type} {r w n : ℕ}
    (rBank : QRegister (2 ^ r * w) n) (rOut : QRegister w n)
    (hbo : rBank.DisjointWires rOut) :
    (cnotBank0ToOut (Var := Var) rBank rOut hbo).count PrimitiveGate.T = 0 := by
  unfold cnotBank0ToOut; simp only [DynamicCircuit.count]
  induction (List.finRange w) with
  | nil => simp [Circuit.identity]
  | cons b bs ih => simp [ih]

theorem count_TOFF_cnotBank0ToOut {Var : Type} {r w n : ℕ}
    (rBank : QRegister (2 ^ r * w) n) (rOut : QRegister w n)
    (hbo : rBank.DisjointWires rOut) :
    (cnotBank0ToOut (Var := Var) rBank rOut hbo).count PrimitiveGate.TOFF = 0 := by
  unfold cnotBank0ToOut; simp only [DynamicCircuit.count]
  induction (List.finRange w) with
  | nil => simp [Circuit.identity]
  | cons b bs ih => simp [ih]

theorem ket_cnotBank0ToOut_aux {r w n : ℕ}
    (rBank : QRegister (2 ^ r * w) n) (rOut : QRegister w n)
    (hbo : rBank.DisjointWires rOut) :
    ∀ (l : List (Fin w)) (_hnd : l.Nodup) (β : BitAssignment n),
      ((l.foldr
        (fun (b : Fin w) acc ↦
          have hlt : b.val < 2 ^ r * w := by
            calc b.val < w := b.isLt
              _ = 1 * w := by ring
              _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow
          Circuit.CNOT (rBank ⟨b.val, hlt⟩) (rOut b) (hbo.ne ⟨b.val, hlt⟩ b) ;;ᶜ acc)
        .identity).eval.1) *ᵥ ket β =
      ket (writeReg β rOut fun b : Fin w ↦
        if b ∈ l then
          β (rOut b) + β (rBank ⟨b.val, by
            calc b.val < w := b.isLt
              _ = 1 * w := by ring
              _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow⟩)
        else β (rOut b))
  | [], _, β => by
    simp only [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.not_mem_nil, ↓reduceIte]
    congr 1; funext q
    by_cases hq : q ∈ Set.range rOut.wires
    · rcases hq with ⟨a, rfl⟩; exact (writeReg_apply_reg β rOut (fun b ↦ β (rOut.wires b)) a).symm
    · exact (writeReg_apply_of_not_mem β rOut (fun b ↦ β (rOut.wires b)) q hq).symm
  | b :: bs, hnd, β => by
    have hb_not : b ∉ bs := (List.nodup_cons.mp hnd).1
    have hnd_bs : bs.Nodup := (List.nodup_cons.mp hnd).2
    have hlt_b : b.val < 2 ^ r * w := by
      calc b.val < w := b.isLt
        _ = 1 * w := by ring
        _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow
    change ((Circuit.CNOT (rBank ⟨b.val, hlt_b⟩) (rOut b) (hbo.ne ⟨b.val, hlt_b⟩ b) ;;ᶜ
      bs.foldr (fun (b : Fin w) acc ↦
        have hlt : b.val < 2 ^ r * w := by
          calc b.val < w := b.isLt
            _ = 1 * w := by ring
            _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow
        Circuit.CNOT (rBank ⟨b.val, hlt⟩) (rOut b) (hbo.ne ⟨b.val, hlt⟩ b) ;;ᶜ acc)
      .identity).eval.1) *ᵥ ket β = _
    rw [eval_seq_mulVec, ket_CNOT]
    rw [ket_cnotBank0ToOut_aux rBank rOut hbo bs hnd_bs]
    congr 1; funext q
    have hbank_pres : ∀ (f : Fin w → ZMod 2), writeReg β rOut f (rBank ⟨b.val, hlt_b⟩) =
        β (rBank ⟨b.val, hlt_b⟩) := fun f ↦
      writeReg_apply_of_not_mem _ _ _ _ fun ⟨i, hi⟩ ↦ hbo.ne ⟨b.val, hlt_b⟩ i hi.symm
    have hne_bank : rBank ⟨b.val, hlt_b⟩ ≠ rOut b := hbo.ne ⟨b.val, hlt_b⟩ b
    by_cases hq : q = rOut b
    · subst hq
      rw [writeReg_apply_reg, writeReg_apply_reg, if_neg hb_not, if_pos List.mem_cons_self,
        Function.update_self]
    · by_cases hqo : q ∈ Set.range rOut.wires
      · rcases hqo with ⟨a, rfl⟩
        rw [writeReg_apply_reg, writeReg_apply_reg]
        have hab : a ≠ b := fun h ↦ hq (congrArg rOut.wires h)
        have ha_ne : rOut a ≠ rOut b := rOut.wires.injective.ne hab
        simp only [List.mem_cons, hab, false_or, Function.update_of_ne ha_ne]
        by_cases hmem : a ∈ bs
        · rw [if_pos hmem, if_pos hmem]
          have hbk : rBank ⟨a.val, by
              calc a.val < w := a.isLt
                _ = 1 * w := by ring
                _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow⟩ ≠ rOut b :=
            hbo.ne _ b
          rw [Function.update_of_ne hbk]
        · rw [if_neg hmem, if_neg hmem]
      · rw [writeReg_apply_of_not_mem _ _ _ _ hqo, writeReg_apply_of_not_mem _ _ _ _ hqo,
          Function.update_of_ne hq]

theorem ket_cnotBank0ToOut {Var : Type} {r w n : ℕ}
    (rBank : QRegister (2 ^ r * w) n) (rOut : QRegister w n)
    (hbo : rBank.DisjointWires rOut) (β : BitAssignment n) :
    ((cnotBank0ToOut (Var := Var) rBank rOut hbo).compile |> fun _ ↦
      ((List.finRange w).foldr
        (fun (b : Fin w) acc ↦
          have hlt : b.val < 2 ^ r * w := by
            calc b.val < w := b.isLt
              _ = 1 * w := by ring
              _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow
          Circuit.CNOT (rBank ⟨b.val, hlt⟩) (rOut b) (hbo.ne ⟨b.val, hlt⟩ b) ;;ᶜ acc)
        .identity).eval.1) *ᵥ ket β =
    ket (writeReg β rOut fun b : Fin w ↦
      β (rOut b) + β (rBank ⟨b.val, by
        calc b.val < w := b.isLt
          _ = 1 * w := by ring
          _ ≤ 2 ^ r * w := Nat.mul_le_mul_right w Nat.one_le_two_pow⟩)) := by
  have h := ket_cnotBank0ToOut_aux rBank rOut hbo (List.finRange w) (List.nodup_finRange w) β
  simpa [List.mem_finRange] using h

/-! ## Section 3: Exact `CleanSim` for `cswapSelectTreeInv` -/

/-- Exact `CleanSim` for `cswapSelectTreeInv`: realizes `bitPermUnitary (selectSwapBitPerm r w).symm`
on `rSel ⊕ rBank` with `1` clean ancilla (`4 * (2^r - 1) * w` `T`, `0` `TOFF`). -/
theorem cswapSelectTreeInv_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n)
      (hsb : rSel.DisjointWires rBank)
      (has : (QRegister.singleton anc).DisjointWires rSel)
      (hab : (QRegister.singleton anc).DisjointWires rBank),
      CleanSim (rSel.concat rBank hsb) (QRegister.singleton anc)
        (bitPermUnitary (selectSwapBitPerm r w).symm)
        (cswapSelectTreeInv (Var := Var) (w := w) v anc r rSel rBank hsb has hab)
  | 0, rSel, rBank, hsb, has, hab => by
    have hdisj : (rSel.concat rBank hsb).DisjointWires (QRegister.singleton anc) :=
      disjoint_concat_left hsb has.symm hab.symm
    have hU : bitPermUnitary (selectSwapBitPerm 0 w).symm = 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (0 + 2 ^ 0 * w))
        (selectSwapBitPerm 0 w).symm γ
      rw [QRegister.whole_embedUnitary] at hL
      change (bitPermUnitary (selectSwapBitPerm 0 w).symm).1 *ᵥ ket γ =
        (1 : Operator (2 ^ (0 + 2 ^ 0 * w))) *ᵥ ket γ
      rw [hL, Matrix.one_mulVec]
      congr 1; funext idx
      rw [show writeReg γ (QRegister.whole (0 + 2 ^ 0 * w))
            ((selectSwapBitPerm 0 w).symm fun i ↦ γ ((QRegister.whole (0 + 2 ^ 0 * w)) i)) idx =
          (selectSwapBitPerm 0 w).symm γ idx from writeReg_apply_reg γ _ _ idx]
      simp only [selectSwapBitPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
      rw [dif_neg (Nat.not_lt_zero _)]
      by_cases hw : w = 0
      · rw [dif_pos hw]
      · rw [dif_neg hw]
        have hpos : 0 < w := Nat.pos_of_ne_zero hw
        have hlt : idx.val < w := by have := idx.isLt; simp at this; exact this
        have hdiv : (idx.val - 0) / w = 0 := by simp [Nat.div_eq_of_lt hlt]
        have hmod : (idx.val - 0) % w = idx.val := by simp [Nat.mod_eq_of_lt hlt]
        show γ ⟨0 + (selectSwapInv 0 _ ((idx.val - 0) / w) * w + (idx.val - 0) % w), _⟩ = γ idx
        congr 1; apply Fin.ext; dsimp only; rw [hdiv, hmod]; simp [selectSwapInv]
    rw [hU]
    simpa [cswapSelectTreeInv] using CleanSim.ofCircuit_eq (Var := Var)
      (rSel.concat rBank hsb) (QRegister.singleton anc) hdisj Circuit.identity 1 (by simp)
  | r + 1, rSel, rBank, hsb, has, hab => by
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    let half := 2 ^ r
    have hdisj : (rSel.concat rBank hsb).DisjointWires (QRegister.singleton anc) :=
      disjoint_concat_left hsb has.symm hab.symm
    let rLo : QRegister r n :=
      { wires := ⟨fun i ↦ rSel ⟨i.val, by omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rSel.wires.injective h); exact this)⟩ }
    have hhalf_le : half * w ≤ 2 ^ (r + 1) * w := by
      rw [hpow]; exact Nat.mul_le_mul_right w (by omega)
    let rBankLo : QRegister (half * w) n :=
      { wires := ⟨fun i ↦ rBank ⟨i.val, Nat.lt_of_lt_of_le i.isLt hhalf_le⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val (rBank.wires.injective h); exact this)⟩ }
    have hlo_sb : rLo.DisjointWires rBankLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hsb.ne ⟨i.val, by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hhalf_le⟩
    have hlo_as : (QRegister.singleton anc).DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact has.ne i ⟨j.val, by omega⟩
    have hlo_ab : (QRegister.singleton anc).DisjointWires rBankLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact hab.ne i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hhalf_le⟩
    have hlayer := cswapLayer_dseq_cleanSim (Var := Var) v anc r rSel rBank hsb has hab half le_rfl
    have hrec := cswapSelectTreeInv_cleanSim (Var := Var) v anc r rLo rBankLo hlo_sb hlo_as hlo_ab
    let rEmbLo : QRegister (r + half * w) ((r + 1) + 2 ^ (r + 1) * w) :=
      { wires := ⟨fun idx ↦
          if h1 : idx.val < r then Fin.castAdd _ ⟨idx.val, by omega⟩
          else Fin.natAdd (r + 1) ⟨idx.val - r, Nat.lt_of_lt_of_le (by have := idx.isLt; omega) hhalf_le⟩,
          fun x y hxy ↦ by
            by_cases hx : x.val < r <;> by_cases hy : y.val < r
            · simp only [dif_pos hx, dif_pos hy] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext hv
            · simp only [dif_pos hx, dif_neg hy] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx, dif_pos hy] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx, dif_neg hy] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hcompLo : ∀ idx, (rLo.concat rBankLo hlo_sb) idx = (rSel.concat rBank hsb) (rEmbLo idx) := by
      intro idx; by_cases h1 : idx.val < r
      · have hi : idx = Fin.castAdd (half * w) ⟨idx.val, h1⟩ := Fin.ext rfl
        have he : rEmbLo idx = Fin.castAdd (2 ^ (r + 1) * w) ⟨idx.val, by omega⟩ := by
          change (if h' : idx.val < r then _ else _) = _; rw [dif_pos h1]
        calc (rLo.concat rBankLo hlo_sb) idx
            = (rLo.concat rBankLo hlo_sb) (Fin.castAdd (half * w) ⟨idx.val, h1⟩) := congrArg _ hi
          _ = rLo ⟨idx.val, h1⟩ := QRegister.concat_apply_left ..
          _ = rSel ⟨idx.val, by omega⟩ := rfl
          _ = (rSel.concat rBank hsb) (Fin.castAdd (2 ^ (r + 1) * w) ⟨idx.val, by omega⟩) :=
                (QRegister.concat_apply_left ..).symm
          _ = (rSel.concat rBank hsb) (rEmbLo idx) := congrArg _ he.symm
      · have hi : idx = Fin.natAdd r ⟨idx.val - r, by have := idx.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        have he : rEmbLo idx = Fin.natAdd (r + 1) ⟨idx.val - r,
            Nat.lt_of_lt_of_le (by have := idx.isLt; omega) hhalf_le⟩ := by
          change (if h' : idx.val < r then _ else _) = _; rw [dif_neg h1]
        calc (rLo.concat rBankLo hlo_sb) idx
            = (rLo.concat rBankLo hlo_sb) (Fin.natAdd r ⟨idx.val - r, by have := idx.isLt; omega⟩) := congrArg _ hi
          _ = rBankLo ⟨idx.val - r, by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
          _ = rBank ⟨idx.val - r, Nat.lt_of_lt_of_le (by have := idx.isLt; omega) hhalf_le⟩ := rfl
          _ = (rSel.concat rBank hsb) (Fin.natAdd (r + 1) ⟨idx.val - r,
                Nat.lt_of_lt_of_le (by have := idx.isLt; omega) hhalf_le⟩) :=
                (QRegister.concat_apply_right ..).symm
          _ = (rSel.concat rBank hsb) (rEmbLo idx) := congrArg _ he.symm
    have hrec_lift := CleanSim.ofSubTarget rEmbLo hcompLo hrec
    have hseq := CleanSim.seq hdisj hrec_lift hlayer
    -- Exact inverse of `selectSwapBitPerm (r + 1) w = rEmbLo.embed (selectSwapBitPerm r w) * cswapLayer`
    -- is `cswapLayer * rEmbLo.embed (selectSwapBitPerm r w).symm`!
    have hU_eq : bitPermUnitary (cswapLayerPerm r w half le_rfl) *
        rEmbLo.embedUnitary (bitPermUnitary (selectSwapBitPerm r w).symm) =
        bitPermUnitary (selectSwapBitPerm (r + 1) w).symm := by
      have hstep : ∀ (γ : BitAssignment ((r + 1) + 2 ^ (r + 1) * w)),
          cswapLayerPerm r w half le_rfl
            (writeReg γ rEmbLo ((selectSwapBitPerm r w).symm (fun i ↦ γ (rEmbLo i)))) =
          (selectSwapBitPerm (r + 1) w).symm γ := by
        intro γ
        have heLo : ∀ i : Fin r, rEmbLo (Fin.castAdd (half * w) i) =
            Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩ := fun i ↦ by
          change (if h' : i.val < r then _ else _) = _; rw [dif_pos i.isLt]; exact Fin.ext rfl
        have heB : ∀ (k : ℕ) (hk : k < half * w), rEmbLo (Fin.natAdd r ⟨k, hk⟩) =
            Fin.natAdd (r + 1) ⟨k, Nat.lt_of_lt_of_le hk hhalf_le⟩ := fun k hk ↦ by
          change (if h' : r + k < r then _ else _) = _; rw [dif_neg (by omega)]
          congr 1; exact Fin.ext (by simp [Fin.val_natAdd])
        have haux : ∀ (k : ℕ) (f : BitAssignment (k + 1)),
            bitsVal f = bitsVal (fun i : Fin k ↦ f i.castSucc) + 2 ^ k * (f (Fin.last k)).val := by
          intro k; induction k with
          | zero => intro f; rw [bitsVal_succ f]; simp [bitsVal, Fin.last]
          | succ k ih =>
            intro f; rw [bitsVal_succ f, ih (fun i ↦ f i.succ)]
            rw [bitsVal_succ (fun i : Fin (k + 1) ↦ f i.castSucc), pow_succ]
            change (f 0).val + 2 * (bitsVal (fun i : Fin k ↦ f i.succ.castSucc) +
              2 ^ k * (f (Fin.last (k + 1))).val) =
              (f 0).val + 2 * bitsVal (fun i : Fin k ↦ f i.succ.castSucc) +
              2 ^ k * 2 * (f (Fin.last (k + 1))).val
            ring
        have hbv_lo : bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)) =
            bitsVal (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i)) % half := by
          rw [haux r (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i))]
          have hlt : bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i.castSucc)) < half :=
            bitsVal_lt _
          have hmod : (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i.castSucc)) +
              half * (γ (Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r))).val) % half =
              bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i.castSucc)) := by
            rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          exact hmod.symm
        have hmsb_val : (bitsVal (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i)) / half % 2 = 1) ↔
            γ (Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r)) = 1 := by
          rw [haux r (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i))]
          have hlt : bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i.castSucc)) < half :=
            bitsVal_lt _
          have hdiv : (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i.castSucc)) +
              half * (γ (Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r))).val) / half =
              (γ (Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r))).val := by
            rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hlt, add_zero]
          change (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i.castSucc)) +
            half * (γ (Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r))).val) / half % 2 = 1 ↔ _
          rw [hdiv]
          rcases bit_cases (γ (Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r))) with hb | hb <;>
            simp [hb, ZMod.val_zero, ZMod.val_one]
        funext idx
        change (if h1 : idx.val < r + 1 then _ else if hw : w = 0 then _ else if hmsb : _ = 1 then _ else _) =
          (if h1 : idx.val < r + 1 then γ idx else if hw : w = 0 then γ idx else _)
        by_cases h1 : idx.val < r + 1
        · rw [dif_pos h1, dif_pos h1]
          by_cases hlt_r : idx.val < r
          · have hx : idx = rEmbLo (Fin.castAdd (half * w) ⟨idx.val, hlt_r⟩) := by rw [heLo]; rfl
            rw [hx, writeReg_apply_reg]
            dsimp only [selectSwapBitPerm, Equiv.coe_fn_symm_mk]
            rw [dif_pos (by simp [Fin.val_castAdd]; exact hlt_r), heLo]
          · have hnot : idx ∉ Set.range rEmbLo.wires := by
              rintro ⟨i, hi⟩; by_cases hi1 : i.val < r
              · have : i = Fin.castAdd (half * w) ⟨i.val, hi1⟩ := Fin.ext rfl
                rw [this, heLo] at hi; have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; omega
              · have : i = Fin.natAdd r ⟨i.val - r, by have := i.isLt; omega⟩ :=
                  Fin.ext (by simp [Fin.val_natAdd]; omega)
                rw [this, heB] at hi; have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv; omega
            rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
        · rw [dif_neg h1, dif_neg h1]
          by_cases hw : w = 0
          · exfalso; have := idx.isLt; simp [hw] at this; omega
          · rw [dif_neg hw, dif_neg hw]
            have hpos : 0 < w := Nat.pos_of_ne_zero hw
            set slot := (idx.val - (r + 1)) / w
            set bit := (idx.val - (r + 1)) % w
            have hbit : bit < w := Nat.mod_lt _ hpos
            have hslot_lt : slot < 2 ^ (r + 1) := by
              have := idx.isLt; exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
            have hdm := Nat.div_add_mod (idx.val - (r + 1)) w
            rw [mul_comm w, show (idx.val - (r + 1)) / w = slot from rfl,
              show (idx.val - (r + 1)) % w = bit from rfl] at hdm
            set selFull := bitsVal (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i))
            have hnot : (⟨r, by omega⟩ : Fin ((r + 1) + 2 ^ (r + 1) * w)) ∉ Set.range rEmbLo.wires := by
                rintro ⟨i, hi⟩; by_cases hi1 : i.val < r
                · have : i = Fin.castAdd (half * w) ⟨i.val, hi1⟩ := Fin.ext rfl
                  rw [this, heLo] at hi; have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; omega
                · have : i = Fin.natAdd r ⟨i.val - r, by have := i.isLt; omega⟩ :=
                    Fin.ext (by simp [Fin.val_natAdd]; omega)
                  rw [this, heB] at hi; have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv; omega
            have hmsbw : writeReg γ rEmbLo ((selectSwapBitPerm r w).symm fun i ↦ γ (rEmbLo i)) ⟨r, by omega⟩ =
                γ ⟨r, by omega⟩ := writeReg_apply_of_not_mem _ _ _ _ hnot
            rw [hmsbw]
            have hfinish : ∀ (af : ℕ) (haf : af < 2 ^ (r + 1)),
                (af = if selFull / half % 2 = 1 then
                  (if slot < half then slot + half else slot - half) else slot) →
                writeReg γ rEmbLo ((selectSwapBitPerm r w).symm fun i ↦ γ (rEmbLo i))
                  ⟨r + 1 + (af * w + bit), by rw [hpow]; nlinarith⟩ =
                γ ⟨r + 1 + ((if af < half then selectSwapInv r (selFull % half) af else af) * w + bit), by
                  have : (if af < half then selectSwapInv r (selFull % half) af else af) < 2 ^ (r + 1) := by
                    split_ifs with hlt
                    · have := selectSwapInv_lt r (selFull % half) af hlt; omega
                    · exact haf
                  rw [hpow]; nlinarith⟩ := by
              intro af haf _
              by_cases ha_lo : af < half
              · simp only [ha_lo, ↓reduceIte]
                have hk : af * w + bit < half * w := slotBit_lt ha_lo hbit
                have hx : (⟨r + 1 + (af * w + bit), by rw [hpow]; nlinarith⟩ :
                    Fin ((r + 1) + 2 ^ (r + 1) * w)) = rEmbLo (Fin.natAdd r ⟨af * w + bit, hk⟩) := by
                  rw [heB]; exact Fin.ext (by simp [Fin.val_natAdd])
                rw [hx, writeReg_apply_reg]
                dsimp only [selectSwapBitPerm, Equiv.coe_fn_symm_mk]
                rw [dif_neg (by simp [Fin.val_natAdd]), dif_neg hw]
                have hd : ((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) / w = af := by
                  rw [show (Fin.natAdd r ⟨af * w + bit, hk⟩).val - r = af * w + bit by simp [Fin.val_natAdd],
                    add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]
                have hm : ((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) % w = bit := by
                  rw [show (Fin.natAdd r ⟨af * w + bit, hk⟩).val - r = af * w + bit by simp [Fin.val_natAdd],
                    add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbit]
                have hsel_eq : bitsVal (fun i : Fin r ↦ γ (rEmbLo (Fin.castAdd (half * w) i))) = selFull % half := by
                  have h1' : (fun i : Fin r ↦ γ (rEmbLo (Fin.castAdd (half * w) i))) =
                      fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩) :=
                    funext fun i ↦ congrArg γ (heLo i)
                  rw [h1', hbv_lo]
                have hsrc_lt := selectSwapInv_lt r (selFull % half) af ha_lo
                have hdst := heB (selectSwapInv r (selFull % half) af * w + bit) (slotBit_lt hsrc_lt hbit)
                have heq_dst : (⟨r + (selectSwapInv r (bitsVal fun i : Fin r ↦ γ (rEmbLo (Fin.castAdd (half * w) i)))
                    (((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) / w) * w +
                    ((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) % w),
                    by
                      have h1'' : selectSwapInv r (bitsVal fun i : Fin r ↦ γ (rEmbLo (Fin.castAdd (half * w) i)))
                          (((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) / w) < half := by
                        rw [hsel_eq, hd]; exact hsrc_lt
                      have h2'' : ((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) % w < w := by
                        rw [hm]; exact hbit
                      have := slotBit_lt h1'' h2''; omega⟩ : Fin (r + half * w)) =
                  Fin.natAdd r ⟨selectSwapInv r (selFull % half) af * w + bit, slotBit_lt hsrc_lt hbit⟩ := by
                  apply Fin.ext
                  change r + (selectSwapInv r (bitsVal fun i : Fin r ↦ γ (rEmbLo (Fin.castAdd (half * w) i)))
                    (((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) / w) * w +
                    ((Fin.natAdd r ⟨af * w + bit, hk⟩).val - r) % w) =
                    r + (selectSwapInv r (selFull % half) af * w + bit)
                  rw [hd, hm, hsel_eq]
                rw [heq_dst, hdst]
                rfl
              · simp only [ha_lo, ↓reduceIte]
                have hnot : (⟨r + 1 + (af * w + bit), by rw [hpow]; nlinarith⟩ :
                    Fin ((r + 1) + 2 ^ (r + 1) * w)) ∉ Set.range rEmbLo.wires := by
                  rintro ⟨i, hi⟩; by_cases hi1 : i.val < r
                  · have : i = Fin.castAdd (half * w) ⟨i.val, hi1⟩ := Fin.ext rfl
                    rw [this, heLo] at hi; have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; omega
                  · have : i = Fin.natAdd r ⟨i.val - r, by have := i.isLt; omega⟩ :=
                      Fin.ext (by simp [Fin.val_natAdd]; omega)
                    rw [this, heB] at hi; have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv
                    have : i.val - r < half * w := by have := i.isLt; omega
                    have : af < half := by
                      have : (af * w + bit) / w = af := by
                        rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]
                      rw [← this, show af * w + bit = i.val - r by omega]
                      exact (Nat.div_lt_iff_lt_mul hpos).2 ‹_›
                    exact ha_lo this
                exact writeReg_apply_of_not_mem _ _ _ _ hnot
            have hfin_r : (⟨r, by omega⟩ : Fin ((r + 1) + 2 ^ (r + 1) * w)) =
                Fin.castAdd (2 ^ (r + 1) * w) (Fin.last r) := Fin.ext (by simp [Fin.last])
            have hsi_succ : ∀ sl, selectSwapInv (r + 1) selFull sl =
                if (if selFull / half % 2 = 1 then
                  (if sl < half then sl + half else sl - half) else sl) < half
                then selectSwapInv r (selFull % half)
                  (if selFull / half % 2 = 1 then
                    (if sl < half then sl + half else sl - half) else sl)
                else (if selFull / half % 2 = 1 then
                  (if sl < half then sl + half else sl - half) else sl) := fun _ ↦ rfl
            by_cases hm_bit : selFull / half % 2 = 1
            · rw [dif_pos (hfin_r ▸ hmsb_val.mp hm_bit)]
              by_cases hs_lo : slot < half
              · rw [dif_pos hs_lo]
                have := hfinish (half + slot) (by rw [hpow]; omega)
                  (by rw [if_pos hm_bit, if_pos hs_lo]; exact add_comm half slot)
                rw [this]; congr 1; apply Fin.ext; dsimp only
                rw [hsi_succ, if_pos hm_bit, if_pos hs_lo,
                  if_neg (Nat.not_lt.mpr (Nat.le_add_right half slot)),
                  if_neg (Nat.not_lt.mpr (Nat.le_add_left half slot))]
                ring
              · rw [dif_neg hs_lo, dif_pos ⟨by omega, by rw [hpow] at hslot_lt; omega⟩]
                have := hfinish (slot - half) (by rw [hpow]; omega)
                  (by rw [if_pos hm_bit, if_neg hs_lo])
                rw [this]; congr 1; apply Fin.ext; dsimp only
                have hsh : slot - half < half := by rw [hpow] at hslot_lt; omega
                rw [hsi_succ, if_pos hm_bit, if_neg hs_lo, if_pos hsh]
            · rw [dif_neg (hfin_r ▸ mt hmsb_val.mpr hm_bit)]
              have := hfinish slot hslot_lt (by rw [if_neg hm_bit])
              have hidx_eq : idx = ⟨r + 1 + (slot * w + bit), by rw [hpow]; nlinarith⟩ :=
                Fin.ext (by dsimp only; omega)
              conv_lhs => rw [hidx_eq]
              rw [this]; congr 1; apply Fin.ext; dsimp only
              rw [hsi_succ, if_neg hm_bit]
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hR := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (selectSwapBitPerm (r + 1) w).symm γ
      have hL2 := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (cswapLayerPerm r w half le_rfl)
        (writeReg γ rEmbLo ((selectSwapBitPerm r w).symm fun i ↦ γ (rEmbLo i)))
      rw [QRegister.whole_embedUnitary] at hR hL2
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        embedUnitary_bitPermUnitary_mulVec_ket rEmbLo (selectSwapBitPerm r w).symm γ, hL2, hR]
      congr 1
      have hw1 : ∀ δ : BitAssignment ((r + 1) + 2 ^ (r + 1) * w),
          writeReg δ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
            (cswapLayerPerm r w half le_rfl fun i ↦ δ ((QRegister.whole _) i)) =
          cswapLayerPerm r w half le_rfl δ := fun δ ↦ funext fun q ↦ writeReg_apply_reg δ _ _ q
      have hw2 : writeReg γ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
          ((selectSwapBitPerm (r + 1) w).symm fun i ↦ γ ((QRegister.whole _) i)) =
          (selectSwapBitPerm (r + 1) w).symm γ := funext fun q ↦ writeReg_apply_reg γ _ _ q
      rw [hw1, hw2, hstep γ]
    intro Θ hΘ; rw [hU_eq] at hseq; exact hseq Θ hΘ

/-! ## Section 4: Zero-Padding `unaryIterEffIdx` Split & Packed Bank QROAM -/

/-- Pack `2^r` words of width `w` starting at `idxHi * 2^r` into a single `(2^r * w)`-bit integer. -/
def packBankTbl (r w : ℕ) (tbl : ℕ → ℕ) (idxHi : ℕ) : ℕ :=
  (List.finRange (2 ^ r)).foldl
    (fun acc s ↦ acc + (tbl (idxHi * 2 ^ r + s.val) % 2 ^ w) * 2 ^ (s.val * w)) 0

private theorem nat_or_eq_add_of_and_eq_zero : ∀ a b : ℕ, a &&& b = 0 → a ||| b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have ha_div : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have h0 := congrArg (·.testBit 0) h
      simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero] at h0
      have hd : (a / 2) &&& (b / 2) = 0 := Nat.eq_of_testBit_eq fun i ↦ by
        have hi := congrArg (·.testBit (i + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hi
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hi
      have hrec := ih (a / 2) ha_div (b / 2) hd
      have hpair : a % 2 = 0 ∨ b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with h1 | h1
        · exact Or.inl h1
        · rcases Nat.mod_two_eq_zero_or_one b with h2 | h2
          · exact Or.inr h2
          · simp [h1, h2] at h0
      apply Nat.eq_of_testBit_eq; intro i; cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases hpair with h1 | h2
        · simp [h1, Nat.add_mod]
        · simp [h2, Nat.add_mod]
      | succ i =>
        have hcarry : (a + b) / 2 = a / 2 + b / 2 := by
          have hd1 := Nat.div_add_mod a 2
          have hd2 := Nat.div_add_mod b 2
          rcases hpair with h1 | h2 <;> omega
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hcarry, ← hrec,
          Nat.testBit_or]

def qSliceReg {k n : ℕ} (r : QRegister k n) (off m : ℕ) (h : off + m ≤ k) : QRegister m n :=
  { wires := ⟨fun i ↦ r ⟨off + i.val, by omega⟩,
      fun _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val (r.wires.injective heq); dsimp at hv; omega)⟩ }

theorem testBit_packBankTbl (r w : ℕ) (tbl : ℕ → ℕ) (idxHi s b : ℕ)
    (hs : s < 2 ^ r) (hb : b < w) :
    (packBankTbl r w tbl idxHi).testBit (s * w + b) =
      (tbl (idxHi * 2 ^ r + s)).testBit b := by
  have hfold : ∀ (l : List (Fin (2 ^ r))) (init : ℕ),
      l.Nodup →
      (∀ t ∈ l, ∀ k, k < w → init.testBit (t.val * w + k) = false) →
      (l.foldl (fun acc t ↦ acc + (tbl (idxHi * 2 ^ r + t.val) % 2 ^ w) * 2 ^ (t.val * w)) init).testBit
        (s * w + b) =
      if (⟨s, hs⟩ : Fin (2 ^ r)) ∈ l then (tbl (idxHi * 2 ^ r + s)).testBit b
      else init.testBit (s * w + b) := by
    intro l; induction l with
    | nil => intro init _ _; simp
    | cons t ts ih =>
      intro init hnd hzero
      have ht_not : t ∉ ts := (List.nodup_cons.mp hnd).1
      have hnd_ts : ts.Nodup := (List.nodup_cons.mp hnd).2
      have hdisj_or : init ||| ((tbl (idxHi * 2 ^ r + t.val) % 2 ^ w) * 2 ^ (t.val * w)) =
          init + ((tbl (idxHi * 2 ^ r + t.val) % 2 ^ w) * 2 ^ (t.val * w)) := by
        refine nat_or_eq_add_of_and_eq_zero _ _ (Nat.eq_of_testBit_eq fun k ↦ ?_)
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : t.val * w ≤ k ∧ k < t.val * w + w
        · have hz := hzero t List.mem_cons_self (k - t.val * w) (by omega)
          rw [show t.val * w + (k - t.val * w) = k by omega] at hz
          rw [hz, Bool.false_and]
        · rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          by_cases h1 : k ≥ t.val * w
          · have hlt : tbl (idxHi * 2 ^ r + t.val) % 2 ^ w < 2 ^ (k - t.val * w) :=
              lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow hlt, Bool.and_false, Bool.and_false]
          · simp [show ¬(t.val * w ≤ k) from h1]
      have hzero_ts : ∀ u ∈ ts, ∀ k, k < w →
          (init + (tbl (idxHi * 2 ^ r + t.val) % 2 ^ w) * 2 ^ (t.val * w)).testBit (u.val * w + k) = false := by
        intro u hu k hk
        rw [← hdisj_or, Nat.testBit_or, hzero u (List.mem_cons_of_mem _ hu) k hk, Bool.false_or]
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        have hne : u.val ≠ t.val := fun h ↦ ht_not (Fin.ext h ▸ hu)
        by_cases h1 : u.val < t.val
        · simp [show ¬(t.val * w ≤ u.val * w + k) by nlinarith]
        · have hge : t.val + 1 ≤ u.val := by omega
          have hsub : w ≤ u.val * w + k - t.val * w := by
            have hmul : (t.val + 1) * w ≤ u.val * w := Nat.mul_le_mul_right w hge
            rw [add_mul, one_mul] at hmul; omega
          have hlt : tbl (idxHi * 2 ^ r + t.val) % 2 ^ w < 2 ^ (u.val * w + k - t.val * w) :=
            lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) hsub)
          rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
      simp only [List.foldl_cons]
      rw [ih _ hnd_ts hzero_ts]
      by_cases hst : (⟨s, hs⟩ : Fin (2 ^ r)) ∈ ts
      · rw [if_pos hst, if_pos (List.mem_cons_of_mem _ hst)]
      · rw [if_neg hst, ← hdisj_or, Nat.testBit_or]
        by_cases heq : (⟨s, hs⟩ : Fin (2 ^ r)) = t
        · rw [if_pos (by simp [heq])]
          have hs_val : s = t.val := congrArg Fin.val heq
          rw [hs_val, hzero t List.mem_cons_self b hb, Bool.false_or]
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp [Nat.testBit_mod_two_pow, hb]
        · rw [if_neg (by simp [heq, hst])]
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          have hne : s ≠ t.val := fun h ↦ heq (Fin.ext h)
          by_cases h1 : s < t.val
          · simp [show ¬(t.val * w ≤ s * w + b) by nlinarith]
          · have hge : t.val + 1 ≤ s := by omega
            have hsub : w ≤ s * w + b - t.val * w := by
              have hmul : (t.val + 1) * w ≤ s * w := Nat.mul_le_mul_right w hge
              rw [add_mul, one_mul] at hmul; omega
            have hlt : tbl (idxHi * 2 ^ r + t.val) % 2 ^ w < 2 ^ (s * w + b - t.val * w) :=
              lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) hsub)
            rw [Nat.testBit_lt_two_pow hlt, Bool.and_false, Bool.or_false]
  have h := hfold (List.finRange (2 ^ r)) 0 (List.nodup_finRange _) (fun _ _ _ _ ↦ Nat.zero_testBit _)
  simpa [packBankTbl, List.mem_finRange] using h

/-- Exact zero-padding split of `unaryIterEffIdx`: splits a `(ru + bPh)`-bit address into
low `ru` bits `loBits` and high `bPh` bits `hiBits` with NO padding overhead! -/
theorem unaryIterEffIdx_split_low (ru : ℕ) :
    ∀ (bPh lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
      (addr : Fin (ru + bPh) → ZMod 2),
      let loBits : Fin ru → ZMod 2 := fun i ↦ addr ⟨i.val, by omega⟩
      let hiBits : Fin bPh → ZMod 2 := fun i ↦ addr ⟨ru + i.val, by omega⟩
      let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
      let loPh := lo / 2 ^ ru
      lo % 2 ^ ru = 0 →
      let q := unaryIterEffIdx bPh loPh lenPh hiBits
      unaryIterEffIdx (ru + bPh) lo len addr =
        q * 2 ^ ru +
          if q + 1 = loPh + lenPh then
            unaryIterEffIdx ru 0 (len - (lenPh - 1) * 2 ^ ru) loBits
          else bitsVal loBits
  | 0, lo, len, hlen, hbound, addr, hmod => by
    dsimp only
    let loBits : Fin ru → ZMod 2 := fun i ↦ addr ⟨i.val, by omega⟩
    let hiBits : Fin 0 → ZMod 2 := fun i ↦ addr ⟨ru + i.val, by omega⟩
    let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
    let loPh := lo / 2 ^ ru
    let q := unaryIterEffIdx 0 loPh lenPh hiBits
    have hq : q = loPh := rfl
    have hlo_eq : lo = loPh * 2 ^ ru := by
      have := Nat.div_add_mod lo (2 ^ ru)
      rw [hmod, add_zero, mul_comm] at this; exact this.symm
    have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
    have hlenPh_pos : 1 ≤ lenPh := by
      dsimp only [lenPh]; exact Nat.div_pos (by omega) hpos
    have hshift : ∀ (b l0 m : ℕ) (f : Fin b → ZMod 2) (c : ℕ),
        unaryIterEffIdx b (c + l0) m f = c + unaryIterEffIdx b l0 m f := by
      intro b; induction b with
      | zero => intro _ _ _ _; rfl
      | succ b ih =>
        intro l0 m f c; unfold unaryIterEffIdx; dsimp only
        split_ifs
        · exact ih l0 m _ c
        · exact ih l0 (2 ^ b) _ c
        · rw [show c + l0 + 2 ^ b = c + (l0 + 2 ^ b) by omega]; exact ih (l0 + 2 ^ b) (m - 2 ^ b) _ c
    have hle : len ≤ 2 ^ ru := by simpa using hbound
    have hl1 : lenPh = 1 := by
      have h1 : len + 2 ^ ru - 1 < 2 ^ ru * 2 := by omega
      have h2 : (len + 2 ^ ru - 1) / 2 ^ ru < 2 := Nat.div_lt_of_lt_mul h1
      dsimp only [lenPh]; omega
    have hq_eq : q + 1 = loPh + lenPh := by
      change unaryIterEffIdx 0 loPh ((len + 2 ^ ru - 1) / 2 ^ ru) hiBits + 1 = loPh + (len + 2 ^ ru - 1) / 2 ^ ru
      rw [show (len + 2 ^ ru - 1) / 2 ^ ru = 1 from hl1]; rfl
    rw [if_pos hq_eq, show (len + 2 ^ ru - 1) / 2 ^ ru = 1 from hl1]
    simp only [Nat.sub_self, zero_mul, Nat.sub_zero, hq, ← hlo_eq]
    have haddr_eq : (fun i : Fin ru ↦ addr ⟨i.val, by omega⟩) = addr :=
      funext fun i ↦ congrArg addr (Fin.ext rfl)
    calc unaryIterEffIdx (ru + 0) lo len addr
        = unaryIterEffIdx ru (lo + 0) len loBits := rfl
      _ = lo + unaryIterEffIdx ru 0 len loBits := hshift ru 0 len loBits lo
      _ = loPh * 2 ^ ru + unaryIterEffIdx ru 0 len loBits := by rw [hlo_eq]
      _ = _ := rfl
  | bPh + 1, lo, len, hlen, hbound, addr, hmod => by
    dsimp only
    let loBits : Fin ru → ZMod 2 := fun i ↦ addr ⟨i.val, by omega⟩
    let hiBits : Fin (bPh + 1) → ZMod 2 := fun i ↦ addr ⟨ru + i.val, by omega⟩
    let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
    let loPh := lo / 2 ^ ru
    let q := unaryIterEffIdx (bPh + 1) loPh lenPh hiBits
    have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
    have hpow : 2 ^ (ru + bPh) = 2 ^ bPh * 2 ^ ru := by rw [pow_add, mul_comm]
    have hpow_hi : 2 ^ (ru + (bPh + 1)) = 2 ^ (ru + bPh) + 2 ^ (ru + bPh) := by
      rw [show ru + (bPh + 1) = (ru + bPh) + 1 by omega, pow_succ]; ring
    have hceil_le : len ≤ 2 ^ (ru + bPh) ↔ lenPh ≤ 2 ^ bPh := by
      dsimp only [lenPh]
      constructor
      · intro h
        have h1 : len + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
          rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
        have h2 := Nat.div_lt_of_lt_mul h1; omega
      · intro h
        have h1 : (len + 2 ^ ru - 1) / 2 ^ ru * 2 ^ ru ≤ 2 ^ bPh * 2 ^ ru := Nat.mul_le_mul_right _ h
        have h2 := Nat.div_add_mod (len + 2 ^ ru - 1) (2 ^ ru)
        have h3 := Nat.mod_lt (len + 2 ^ ru - 1) hpos
        rw [hpow] at *; rw [mul_comm (2 ^ ru)] at h2; omega
    conv_lhs => unfold unaryIterEffIdx
    dsimp only
    let lo' : Fin (ru + bPh) → ZMod 2 := fun i ↦ addr ⟨i.val, by omega⟩
    let msb : ZMod 2 := addr ⟨ru + bPh, by omega⟩
    change (if len ≤ 2 ^ (ru + bPh) then unaryIterEffIdx (ru + bPh) lo len lo'
      else if msb = 0 then unaryIterEffIdx (ru + bPh) lo (2 ^ (ru + bPh)) lo'
      else unaryIterEffIdx (ru + bPh) (lo + 2 ^ (ru + bPh)) (len - 2 ^ (ru + bPh)) lo') = _
    have hq_unfold : q =
        (if lenPh ≤ 2 ^ bPh then unaryIterEffIdx bPh loPh lenPh (fun i ↦ hiBits ⟨i.val, by omega⟩)
         else if msb = 0 then unaryIterEffIdx bPh loPh (2 ^ bPh) (fun i ↦ hiBits ⟨i.val, by omega⟩)
         else unaryIterEffIdx bPh (loPh + 2 ^ bPh) (lenPh - 2 ^ bPh) (fun i ↦ hiBits ⟨i.val, by omega⟩)) := by
      dsimp only [q]; conv_lhs => unfold unaryIterEffIdx
    by_cases hle : len ≤ 2 ^ (ru + bPh)
    · have hlePh : lenPh ≤ 2 ^ bPh := hceil_le.mp hle
      rw [if_pos hle]
      have hq' : unaryIterEffIdx (bPh + 1) loPh lenPh hiBits =
          unaryIterEffIdx bPh loPh lenPh (fun i ↦ hiBits ⟨i.val, by omega⟩) := by
        show q = _; rw [hq_unfold, if_pos hlePh]
      rw [hq']
      exact unaryIterEffIdx_split_low ru bPh lo len hlen hle lo' hmod
    · have hgtPh : ¬(lenPh ≤ 2 ^ bPh) := mt hceil_le.mpr hle
      have hlenPh_gt : 2 ^ bPh < lenPh := Nat.lt_of_not_ge hgtPh
      rw [if_neg hle]
      by_cases hm : msb = 0
      · rw [if_pos hm]
        have hq' : q = unaryIterEffIdx bPh loPh (2 ^ bPh) (fun i ↦ hiBits ⟨i.val, by omega⟩) := by
          rw [hq_unfold, if_neg hgtPh, if_pos hm]
        have hq_lt : q < loPh + 2 ^ bPh := by
          rw [hq']; exact (unaryIterEffIdx_lt bPh loPh (2 ^ bPh) _ (Nat.two_pow_pos bPh)).2
        rw [if_neg (show ¬(unaryIterEffIdx (bPh + 1) loPh lenPh hiBits + 1 = loPh + lenPh) by
          change ¬(q + 1 = loPh + lenPh); omega)]
        have ih := unaryIterEffIdx_split_low ru bPh lo (2 ^ (ru + bPh)) (Nat.two_pow_pos _) le_rfl lo' hmod
        have hce : (2 ^ (ru + bPh) + 2 ^ ru - 1) / 2 ^ ru = 2 ^ bPh := by
          rw [hpow]
          have h1 : 2 ^ bPh * 2 ^ ru + 2 ^ ru - 1 = (2 ^ ru - 1) + 2 ^ bPh * 2 ^ ru := by omega
          rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega : 2 ^ ru - 1 < 2 ^ ru), zero_add]
        dsimp only at ih; rw [hce] at ih
        rw [ih]
        change _ = q * 2 ^ ru + bitsVal loBits
        rw [← hq']
        by_cases hlast : q + 1 = loPh + 2 ^ bPh
        · rw [if_pos hlast]
          have hrem : 2 ^ (ru + bPh) - (2 ^ bPh - 1) * 2 ^ ru = 2 ^ ru := by
            rw [hpow]; have : 1 ≤ 2 ^ bPh := Nat.one_le_two_pow
            calc 2 ^ bPh * 2 ^ ru - (2 ^ bPh - 1) * 2 ^ ru = (2 ^ bPh - (2 ^ bPh - 1)) * 2 ^ ru := (Nat.sub_mul ..).symm
              _ = 1 * 2 ^ ru := by congr 1; omega
              _ = 2 ^ ru := one_mul _
          rw [hrem, unaryIterEffIdx_eq_of_lt ru 0 (2 ^ ru) loBits (bitsVal_lt loBits), zero_add]
        · rw [if_neg hlast]
      · rw [if_neg hm]
        have hq' : q = unaryIterEffIdx bPh (loPh + 2 ^ bPh) (lenPh - 2 ^ bPh) (fun i ↦ hiBits ⟨i.val, by omega⟩) := by
          rw [hq_unfold, if_neg hgtPh, if_neg hm]
        have hmod' : (lo + 2 ^ (ru + bPh)) % 2 ^ ru = 0 := by
          rw [hpow, Nat.add_mul_mod_self_right, hmod]
        have hdiv' : (lo + 2 ^ (ru + bPh)) / 2 ^ ru = loPh + 2 ^ bPh := by
          rw [hpow, Nat.add_mul_div_right _ _ hpos]
        have hce' : ((len - 2 ^ (ru + bPh)) + 2 ^ ru - 1) / 2 ^ ru = lenPh - 2 ^ bPh := by
          dsimp only [lenPh]
          have hgt : 2 ^ (ru + bPh) < len := Nat.lt_of_not_ge hle
          have hsub_eq : (len - 2 ^ (ru + bPh)) + 2 ^ ru - 1 = (len + 2 ^ ru - 1) - 2 ^ ru * 2 ^ bPh := by
            rw [hpow, mul_comm (2 ^ bPh)] at hgt ⊢
            omega
          rw [hsub_eq]
          exact Nat.sub_mul_div _ _ _
        have hgt : 2 ^ (ru + bPh) < len := Nat.lt_of_not_ge hle
        have ih := unaryIterEffIdx_split_low ru bPh (lo + 2 ^ (ru + bPh)) (len - 2 ^ (ru + bPh))
          (by omega) (by omega) lo' hmod'
        dsimp only at ih; rw [hdiv', hce'] at ih
        rw [ih]
        change _ = q * 2 ^ ru + if q + 1 = loPh + lenPh then _ else _
        rw [← hq']
        have hsum_eq : (loPh + 2 ^ bPh) + (lenPh - 2 ^ bPh) = loPh + lenPh := by omega
        have hrem_eq : (len - 2 ^ (ru + bPh)) - ((lenPh - 2 ^ bPh) - 1) * 2 ^ ru =
            len - (lenPh - 1) * 2 ^ ru := by
          have h1 : (lenPh - 2 ^ bPh) - 1 + 2 ^ bPh = lenPh - 1 := by
            have hge : 1 ≤ lenPh - 2 ^ bPh := Nat.sub_pos_of_lt hlenPh_gt
            have hle' : 2 ^ bPh ≤ lenPh := le_of_lt hlenPh_gt
            calc (lenPh - 2 ^ bPh) - 1 + 2 ^ bPh
                = 2 ^ bPh + (lenPh - 2 ^ bPh - 1) := add_comm _ _
              _ = 2 ^ bPh + (lenPh - 2 ^ bPh) - 1 := (Nat.add_sub_assoc hge _).symm
              _ = lenPh - 1 := by rw [Nat.add_sub_cancel' hle']
          rw [hpow, Nat.sub_sub, ← Nat.add_mul, add_comm (2 ^ bPh), h1]
        rw [hsum_eq, hrem_eq]

/-- Parity inner product `∑_{b < t} m[b] * val.testBit b` mod 2, packed into a `2^ru`-bit table
for `phaseOracleN` matching `unaryIterEffIdx (ru + bPh) 0 len` with ZERO padding! -/
noncomputable def qroamPhaseTbl (r w ru len : ℕ) (tbl : ℕ → ℕ) (m : List Bool) (q : ℕ) : ℕ :=
  let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
  (List.finRange (2 ^ ru)).foldl (fun acc j ↦
    let effIdx := q * 2 ^ ru +
      if q + 1 = lenPh then unaryIterEffIdx ru 0 (len - (lenPh - 1) * 2 ^ ru) (basisBits ru ⟨j.val, j.isLt⟩)
      else j.val
    let val := packBankTbl r w tbl effIdx
    let parity := ((List.finRange (2 ^ r * w)).foldl
      (fun p b ↦ if m.getD b.val false && val.testBit b.val then p + 1 else p) 0) % 2
    acc + parity * 2 ^ j.val) 0

theorem testBit_qroamPhaseTbl (r w ru len : ℕ) (tbl : ℕ → ℕ) (m : List Bool) (q j : ℕ)
    (hj : j < 2 ^ ru) :
    let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
    let effIdx := q * 2 ^ ru +
      if q + 1 = lenPh then unaryIterEffIdx ru 0 (len - (lenPh - 1) * 2 ^ ru) (basisBits ru ⟨j, hj⟩)
      else j
    let val := packBankTbl r w tbl effIdx
    (qroamPhaseTbl r w ru len tbl m q).testBit j =
      decide (((List.finRange (2 ^ r * w)).foldl
        (fun p b ↦ if m.getD b.val false && val.testBit b.val then p + 1 else p) 0) % 2 = 1) := by
  intro lenPh effIdx val
  let bitFn (t : Fin (2 ^ ru)) : ℕ :=
    let e := q * 2 ^ ru +
      if q + 1 = lenPh then unaryIterEffIdx ru 0 (len - (lenPh - 1) * 2 ^ ru) (basisBits ru t)
      else t.val
    let v := packBankTbl r w tbl e
    ((List.finRange (2 ^ r * w)).foldl
      (fun p b ↦ if m.getD b.val false && v.testBit b.val then p + 1 else p) 0) % 2
  have hbit_lt : ∀ t, bitFn t < 2 := fun _ ↦ Nat.mod_lt _ (by decide)
  have hfold : ∀ (l : List (Fin (2 ^ ru))) (init : ℕ),
      l.Nodup → (∀ t ∈ l, init.testBit t.val = false) →
      (l.foldl (fun acc t ↦ acc + bitFn t * 2 ^ t.val) init).testBit j =
        if (⟨j, hj⟩ : Fin (2 ^ ru)) ∈ l then decide (bitFn ⟨j, hj⟩ = 1)
        else init.testBit j := by
    intro l; induction l with
    | nil => intro init _ _; simp
    | cons t ts ih =>
      intro init hnd hzero
      have ht_not : t ∉ ts := (List.nodup_cons.mp hnd).1
      have hnd_ts : ts.Nodup := (List.nodup_cons.mp hnd).2
      have hdisj_or : init ||| (bitFn t * 2 ^ t.val) = init + bitFn t * 2 ^ t.val := by
        refine nat_or_eq_add_of_and_eq_zero _ _ (Nat.eq_of_testBit_eq fun k ↦ ?_)
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k = t.val
        · subst hk; rw [hzero t List.mem_cons_self, Bool.false_and]
        · rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          by_cases h1 : t.val ≤ k
          · have hlt : bitFn t < 2 ^ (k - t.val) :=
              lt_of_lt_of_le (hbit_lt t) (by
                have : 1 ≤ k - t.val := by omega
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (k - t.val) := Nat.pow_le_pow_right (by decide) this)
            rw [Nat.testBit_lt_two_pow hlt, Bool.and_false, Bool.and_false]
          · simp [h1]
      have hzero_ts : ∀ u ∈ ts, (init + bitFn t * 2 ^ t.val).testBit u.val = false := by
        intro u hu; rw [← hdisj_or, Nat.testBit_or, hzero u (List.mem_cons_of_mem _ hu), Bool.false_or]
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        have hne : u.val ≠ t.val := fun h ↦ ht_not (Fin.ext h ▸ hu)
        by_cases h1 : t.val ≤ u.val
        · have hlt : bitFn t < 2 ^ (u.val - t.val) :=
            lt_of_lt_of_le (hbit_lt t) (by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (u.val - t.val) := Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
        · simp [h1]
      simp only [List.foldl_cons]
      rw [ih _ hnd_ts hzero_ts]
      by_cases hst : (⟨j, hj⟩ : Fin (2 ^ ru)) ∈ ts
      · rw [if_pos hst, if_pos (List.mem_cons_of_mem _ hst)]
      · rw [if_neg hst, ← hdisj_or, Nat.testBit_or]
        by_cases heq : (⟨j, hj⟩ : Fin (2 ^ ru)) = t
        · rw [if_pos (by simp [heq])]
          have hj_eq : j = t.val := congrArg Fin.val heq
          have hzt : init.testBit j = false := by rw [hj_eq]; exact hzero t List.mem_cons_self
          rw [hzt, Bool.false_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp only [hj_eq, le_refl, decide_true, Nat.sub_self, Nat.testBit_zero, Bool.true_and]
          have : bitFn t = 0 ∨ bitFn t = 1 := by have := hbit_lt t; omega
          rcases this with h' | h' <;> simp [h', heq]
        · rw [if_neg (by simp [heq, hst])]
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          have hne : j ≠ t.val := fun h ↦ heq (Fin.ext h)
          by_cases h1 : t.val ≤ j
          · have hlt : bitFn t < 2 ^ (j - t.val) :=
              lt_of_lt_of_le (hbit_lt t) (by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (j - t.val) := Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow hlt, Bool.and_false, Bool.or_false]
          · simp [h1]
  have h := hfold (List.finRange (2 ^ ru)) 0 (List.nodup_finRange _) (fun _ _ ↦ Nat.zero_testBit _)
  simpa [qroamPhaseTbl, bitFn, effIdx, val, List.mem_finRange] using h

open Classical in
/-- Full Option-B SelectSwap QROAM:
1. Stage 1: `unaryIterCtrl` loading `2^r` packed words into `rBank` (`4*(len-1)` `T`).
2. Stage 2: `cswapSelectTree` routing slot `rSel` into `rBank[0..w-1]` (`4*(2^r-1)*w` `T`).
3. Clifford `cnotBank0ToOut`: `rOut ← rOut ⊕ rBank[0..w-1]` (`0` `T`).
4. Stage 2†: `cswapSelectTreeInv` restoring `rBank` (`4*(2^r-1)*w` `T`).
5. `measureBatch` X-reset of ALL `2^r * w` wires of `rBank` + `phaseOracleN` reusing `2^ru`
   already-reset wires of `rBank` (`4*(2^ru - 2 + (lenPh - 1))` `T`, `0` `TOFF`, zero padding!). -/
noncomputable def qroamSelectSwap {Var : Type} {r ru bPh w n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ 2 ^ r * w)
    (ctrl : Wire n)
    (rIdx : QRegister (r + (ru + bPh)) n)
    (rOut : QRegister w n)
    (rBank : QRegister (2 ^ r * w) n)
    (rAncHi : QRegister (ru + bPh) n)
    (len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rOut)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rOut)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rOut.DisjointWires rBank)
    (ho_anc : rOut.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n :=
  let rSel := qSliceReg rIdx 0 r (by omega)
  let rIdxHi := qSliceReg rIdx r (ru + bPh) (by omega)
  let rPhLo := qSliceReg rIdx r ru (by omega)
  let rPhHi := qSliceReg rIdx (r + ru) bPh (by omega)
  let rOH := prefixReg rBank (2 ^ ru) hfit
  let rAncPh := suffixReg rAncHi ru bPh (by omega)
  let anc0 := rAncHi ⟨0, by omega⟩
  let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
  have hboundPh : lenPh ≤ 2 ^ bPh := by
    have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
    have h1 : len + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
      rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
    have := Nat.div_lt_of_lt_mul h1; omega
  have hlenPh : 0 < lenPh := Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru)
  have hc_ih : (QRegister.singleton ctrl).DisjointWires rIdxHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + j.val, by omega⟩
  have hih_b : rIdxHi.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ j
  have hih_a : rIdxHi.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + i.val, by omega⟩ j
  have hs_b : rSel.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨0 + i.val, by omega⟩ j
  have ha0_s : (QRegister.singleton anc0).DisjointWires rSel := by
    rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
    exact (hi_anc.ne ⟨0 + j.val, by omega⟩ ⟨0, by omega⟩).symm
  have ha0_b : (QRegister.singleton anc0).DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
    exact (hb_anc.ne j ⟨0, by omega⟩).symm
  have hpl_oh : rPhLo.DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ ⟨j.val, by omega⟩
  have hc_ph : (QRegister.singleton ctrl).DisjointWires rPhHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + ru + j.val, by omega⟩
  have hc_ap : (QRegister.singleton ctrl).DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact hc_anc.ne i ⟨ru + j.val, by omega⟩
  have hph_ap : rPhHi.DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩
  let stage1 := unaryIterCtrl (Var := Var) v (fun c val ↦
    if h : (QRegister.singleton c).DisjointWires rBank then cnotFanout c rBank h val
    else .identity) (ru + bPh) ctrl rIdxHi rAncHi 0 len hlen hbound hc_ih hc_anc hih_a (packBankTbl r w tbl)
  let stage2 := cswapSelectTree (Var := Var) v anc0 r rSel rBank hs_b ha0_s ha0_b
  let copy0 := cnotBank0ToOut (Var := Var) rBank rOut ho_bank.symm
  let stage2Inv := cswapSelectTreeInv (Var := Var) v anc0 r rSel rBank hs_b ha0_s ha0_b
  let prep : DynamicCircuit Var n := .seq stage1 (.seq stage2 (.seq copy0 stage2Inv))
  .seq prep (measureBatch v (List.ofFn rBank.wires) [] fun m ↦
    phaseOracleN v hru ctrl rPhLo rOH rPhHi rAncPh 0 lenPh hlenPh hboundPh
      hpl_oh hc_ph hc_ap hph_ap (qroamPhaseTbl r w ru len tbl m))

open Classical in
private theorem count_measureBatch_eq_const {Var : Type} {n a : ℕ} (v : Var)
    (qs : List (Wire n)) (acc : List Bool) (g : PrimitiveGate a)
    (hgH : ∀ q : Wire n, (Circuit.H q).count g = 0)
    (hgX : ∀ q : Wire n, (Circuit.X q).count g = 0)
    (cont : List Bool → DynamicCircuit Var n) (c : ℕ)
    (hc : ∀ m, m.length = acc.length + qs.length → (cont m).count g = c) :
    (measureBatch v qs acc cont).count g = c := by
  induction qs generalizing acc with
  | nil => unfold measureBatch; exact hc acc.reverse (by simp)
  | cons q qs ih =>
    unfold measureBatch
    have hf := ih (false :: acc) (fun m hm ↦ hc m (by simp at hm ⊢; omega))
    have ht := ih (true :: acc) (fun m hm ↦ hc m (by simp at hm ⊢; omega))
    simp only [DynamicCircuit.count, hgH, hgX, zero_add, hf, ht, max_self]

open Classical in
theorem count_T_qroamSelectSwap {Var : Type} {r ru bPh w n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ 2 ^ r * w)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n)
    (rOut : QRegister w n) (rBank : QRegister (2 ^ r * w) n) (rAncHi : QRegister (ru + bPh) n)
    (len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
    hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl :
    let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
    (qroamSelectSwap (Var := Var) v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl).count PrimitiveGate.T =
      4 * (len - 1) + 2 * (4 * (2 ^ r - 1) * w) + (4 * (2 ^ ru - 2) + 4 * (lenPh - 1)) := by
  intro lenPh
  unfold qroamSelectSwap; dsimp only
  simp only [DynamicCircuit.count]
  rw [count_T_unaryIterCtrl v _ (fun c val ↦ by
    split_ifs with h
    · exact count_cnotFanout c rBank h val PrimitiveGate.T (fun _ _ _ ↦ by simp)
    · simp)]
  rw [count_T_cswapSelectTree, count_T_cswapSelectTreeInv]
  have hcopy0 : (cnotBank0ToOut (Var := Var) rBank rOut (QRegister.disjoint_comm.mp ho_bank)).count
      PrimitiveGate.T = 0 := count_T_cnotBank0ToOut ..
  rw [hcopy0]
  rw [count_measureBatch_eq_const (v := v) (qs := List.ofFn rBank.wires) (acc := [])
    (g := PrimitiveGate.T) (hgH := by simp) (hgX := by simp)
    (c := 4 * (2 ^ ru - 2) + 4 * (lenPh - 1))
    (hc := fun _ _ ↦ count_T_phaseOracleN ..)]
  omega

open Classical in
theorem count_TOFF_qroamSelectSwap {Var : Type} {r ru bPh w n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ 2 ^ r * w)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n)
    (rOut : QRegister w n) (rBank : QRegister (2 ^ r * w) n) (rAncHi : QRegister (ru + bPh) n)
    (len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
    hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl :
    (qroamSelectSwap (Var := Var) v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl).count PrimitiveGate.TOFF = 0 := by
  unfold qroamSelectSwap; dsimp only
  simp only [DynamicCircuit.count]
  rw [count_TOFF_unaryIterCtrl v _ (fun c val ↦ by
    split_ifs with h
    · exact count_cnotFanout c rBank h val PrimitiveGate.TOFF (fun _ _ _ ↦ by simp)
    · simp)]
  rw [count_TOFF_cswapSelectTree, count_TOFF_cswapSelectTreeInv]
  have hcopy0 : (cnotBank0ToOut (Var := Var) rBank rOut (QRegister.disjoint_comm.mp ho_bank)).count
      PrimitiveGate.TOFF = 0 := count_TOFF_cnotBank0ToOut ..
  rw [hcopy0]
  rw [count_measureBatch_eq_const (v := v) (qs := List.ofFn rBank.wires) (acc := [])
    (g := PrimitiveGate.TOFF) (hgH := by simp) (hgX := by simp)
    (c := 0)
    (hc := fun _ _ ↦ count_TOFF_phaseOracleN ..)]

/-- Exact target unitary realized by `qroamSelectSwap`: when `ctrl = 1`, XORs
`tbl (unaryIterEffIdx (ru + bPh) 0 len rIdxHi * 2^r + bitsVal rSel)` into `rOut`. -/
noncomputable def qroamSelectSwapUnitary (r ru bPh w len : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ (1 + ((r + (ru + bPh)) + w))) :=
  let fn (γ : BitAssignment (1 + ((r + (ru + bPh)) + w))) :
      BitAssignment (1 + ((r + (ru + bPh)) + w)) :=
    if γ 0 = 1 then
      let sel := bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩)))
      let hi := fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))
      let word := tbl (unaryIterEffIdx (ru + bPh) 0 len hi * 2 ^ r + sel)
      fun q ↦
        if hq : ∃ b : Fin w, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = q then
          γ q + ((word.testBit (Classical.choose hq).val).toNat : ZMod 2)
        else γ q
    else γ
  have hinv : ∀ γ, fn (fn γ) = γ := fun γ ↦ by
    have h0 : ∀ b : Fin w, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) ≠ 0 := by
      intro b h; have := congrArg Fin.val h; simp [Fin.val_natAdd] at this
    have hi_ne : ∀ (j : Fin (r + (ru + bPh))) (b : Fin w),
        Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) ≠ Fin.natAdd 1 (Fin.castAdd w j) := by
      intro j b h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    dsimp only [fn]; by_cases hc : γ 0 = 1
    · rw [if_pos hc]
      have h0' : (if hq : ∃ b : Fin w, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = 0 then
          γ 0 + (((tbl (unaryIterEffIdx (ru + bPh) 0 len
            (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))) * 2 ^ r +
            bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩))))).testBit
              (Classical.choose hq).val).toNat : ZMod 2) else γ 0) = γ 0 :=
        dif_neg fun ⟨b, hb⟩ ↦ h0 b hb
      have hidx' : ∀ j : Fin (r + (ru + bPh)),
          (if hq : ∃ b : Fin w, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = Fin.natAdd 1 (Fin.castAdd w j) then
            γ (Fin.natAdd 1 (Fin.castAdd w j)) + (((tbl (unaryIterEffIdx (ru + bPh) 0 len
              (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))) * 2 ^ r +
              bitsVal (fun i : Fin r ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩))))).testBit
                (Classical.choose hq).val).toNat : ZMod 2)
          else γ (Fin.natAdd 1 (Fin.castAdd w j))) = γ (Fin.natAdd 1 (Fin.castAdd w j)) :=
        fun j ↦ dif_neg fun ⟨b, hb⟩ ↦ hi_ne j b hb
      simp_rw [h0', hidx']; rw [if_pos hc]
      funext q; by_cases hq : ∃ b : Fin w, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = q
      · simp only [hq, ↓reduceDIte, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · simp only [hq, ↓reduceDIte]
    · simp [hc]
  bitPermUnitary ⟨fn, fn, hinv, hinv⟩

/-- Store-independence preservation for `phaseOracleN` (contains only unitaries and `andBracket`
measurements, all of which preserve `StoreIndep`). -/
theorem phaseOracleN_storeIndep {Var : Type} [DecidableEq Var] {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ)
    (Θ : CQAssertion (Store Var) (2 ^ n)) (hΘ : StoreIndep Θ) :
    StoreIndep (wp (phaseOracleN v hru ctrl rSel rOH rIdx rAnc lo len hlen hbound
      hs_oh hc_idx hc_anc hi_anc tbl).compile Θ) := by
  have hsi_c : ∀ (c : Circuit n) (Ψ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep Ψ → StoreIndep (wp (DynamicCircuit.circuit c).compile Ψ) := by
    intro c Ψ hΨ σ₁ σ₂
    change (wp c.compile Ψ σ₁) = (wp c.compile Ψ σ₂)
    rw [wp_circuit_compile, CQAssertion.qAssign_apply, CQAssertion.qAssign_apply]
    exact congrArg _ (hΨ σ₁ σ₂)
  have hsi_seq : ∀ (A B : DynamicCircuit Var n) (Ψ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep (wp B.compile Ψ) →
      (∀ Ψ', StoreIndep Ψ' → StoreIndep (wp A.compile Ψ')) →
      StoreIndep (wp (DynamicCircuit.seq A B).compile Ψ) := by
    intro A B Ψ hB hA; rw [DynamicCircuit.compile_seq, show wp (QProg.qSeq A.compile B.compile) Ψ =
      wp A.compile (wp B.compile Ψ) from rfl]; exact hA _ hB
  have hsi_au : ∀ (a b' c : Wire n) (h12 : a ≠ b') (Ψ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep Ψ → StoreIndep (wp (DynamicCircuit.andUncompute v a b' c h12).compile Ψ) := by
    intro a b' c h12 Ψ hΨ σ₁ σ₂
    have hmeas_eq : ∀ (σ : Store Var),
        (wp (QProg.measureRegister v (QRegister.singleton c))
          (wp (QProg.qIf (fun τ ↦ τ v = 1) (Circuit.andUncomputeFixup a b' c h12).compile
            Circuit.identity.compile) Ψ) σ).1 =
        ((wp Circuit.identity.compile Ψ σ).1).conj
          ((QRegister.singleton c).basisOutcomeProjector 0)ᴴ +
        ((wp (Circuit.andUncomputeFixup a b' c h12).compile Ψ σ).1).conj
          ((QRegister.singleton c).basisOutcomeProjector 1)ᴴ := fun σ ↦ by
      have h0 : σ.subst v 0 = Function.update σ v 0 := by funext y; simp [Store.subst, Function.update]
      have h1 : σ.subst v 1 = Function.update σ v 1 := by funext y; simp [Store.subst, Function.update]
      simp only [wp, QProg.measureRegister, CQAssertion.qMeasure_coe]
      change ∑ o : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        h0, h1, Function.update_self, zero_ne_one, ↓reduceIte,
        wp_circuit_compile, CQAssertion.qAssign_apply, Observable.conj_coe,
        Unitary.coe_star, Matrix.star_eq_conjTranspose,
        hΨ (Function.update σ v 0) σ, hΨ (Function.update σ v 1) σ,
        QRegister.computationalBasisMeasurement, QRegister.embedCompleteMeasurement,
        HermitianMat.conj_apply, Matrix.conjTranspose_conjTranspose,
        QRegister.basisOutcomeProjector]
      congr 1
    apply Subtype.ext
    unfold DynamicCircuit.andUncompute
    simp only [DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit,
      DynamicCircuit.compile_measure, DynamicCircuit.compile_qIf,
      show ∀ (P Q : QProg Var (2 ^ n)) Θ, wp (QProg.qSeq P Q) Θ = wp P (wp Q Θ) from fun _ _ _ ↦ rfl,
      wp_circuit_compile, CQAssertion.qAssign_apply, Observable.conj_coe]
    rw [hmeas_eq σ₁, hmeas_eq σ₂]
    simp only [wp_circuit_compile, CQAssertion.qAssign_apply, Observable.conj_coe, hΨ σ₁ σ₂]
  have hsi_ab : ∀ (a b' c : Wire n) (h1 h2 h3) (body : DynamicCircuit Var n),
      (∀ Ψ, StoreIndep Ψ → StoreIndep (wp body.compile Ψ)) →
      ∀ Ψ, StoreIndep Ψ → StoreIndep (wp (andBracket v a b' c h1 h2 h3 body).compile Ψ) := by
    intro a b' c h1 h2 h3 body hb Ψ hΨ
    unfold andBracket
    exact hsi_seq _ _ _ (hsi_seq _ _ _ (hsi_au a b' c h1 Ψ hΨ) hb)
      (fun Ψ' hΨ' ↦ hsi_c _ Ψ' hΨ')
  have hsi_ui : ∀ (b' : ℕ) (c : Wire n) (ri ra : QRegister b' n)
      (lo' len' : ℕ) (hl' : 0 < len') (hbd' : len' ≤ 2 ^ b') (hci hca hia)
      (leaf : Wire n → ℕ → Circuit n) (Ψ : CQAssertion (Store Var) (2 ^ n)),
      StoreIndep Ψ →
      StoreIndep (wp (unaryIterCtrl v leaf b' c ri ra lo' len' hl' hbd' hci hca hia tbl).compile Ψ) := by
    intro b'; induction b' with
    | zero =>
      intro c ri ra lo' len' hl' hbd' hci hca hia leaf Ψ hΨ
      unfold unaryIterCtrl; exact hsi_c _ Ψ hΨ
    | succ b' ih =>
      intro c ri ra lo' len' hl' hbd' hci hca hia leaf Ψ hΨ
      unfold unaryIterCtrl; dsimp only; split_ifs
      · exact ih c _ _ lo' len' hl' _ _ _ _ leaf Ψ hΨ
      · refine hsi_seq _ _ _ ?_ (fun Ψ' hΨ' ↦ hsi_c _ Ψ' hΨ')
        refine hsi_seq _ _ _ ?_ (fun Ψ' hΨ' ↦ hsi_c _ Ψ' hΨ')
        refine hsi_seq _ _ _ ?_ (fun Ψ' hΨ' ↦ ih _ _ _ _ _ _ _ _ _ _ leaf Ψ' hΨ')
        refine hsi_seq _ _ _ ?_ (fun Ψ' hΨ' ↦ hsi_c _ Ψ' hΨ')
        refine hsi_seq _ _ _ ?_ (fun Ψ' hΨ' ↦ ih _ _ _ _ _ _ _ _ _ _ leaf Ψ' hΨ')
        refine hsi_seq _ _ _ ?_ (fun Ψ' hΨ' ↦ hsi_c _ Ψ' hΨ')
        exact hsi_seq _ _ _ (hsi_c _ Ψ hΨ) (fun Ψ' hΨ' ↦ hsi_au _ _ _ _ Ψ' hΨ')
  have hsi_nest : ∀ (b' : ℕ) (ri : QRegister (b' + 2) n) (ro : QRegister (2 ^ (b' + 2)) n)
      (hd : ri.DisjointWires ro) (m d : ℕ) (hmd : m + d = 2 ^ (b' + 1))
      (body : DynamicCircuit Var n),
      (∀ Ψ, StoreIndep Ψ → StoreIndep (wp body.compile Ψ)) →
      ∀ Ψ, StoreIndep Ψ → StoreIndep (wp (oneHotNestN v b' ri ro hd m d hmd body).compile Ψ) := by
    intro b' ri ro hd m d hmd body hb
    induction d generalizing m with
    | zero => intro Ψ hΨ; unfold oneHotNestN; exact hb Ψ hΨ
    | succ d ih =>
      intro Ψ hΨ; unfold oneHotNestN; dsimp only
      refine hsi_ab _ _ _ _ _ _ _ (fun Ψ' hΨ' ↦ ?_) Ψ hΨ
      refine hsi_seq _ _ _ ?_ (fun Ψ1 hΨ1 ↦ hsi_c _ Ψ1 hΨ1)
      exact hsi_seq _ _ _ (hsi_c _ Ψ' hΨ') (fun Ψ1 hΨ1 ↦ ih (m + 1) (by omega) Ψ1 hΨ1)
  have hsi_br : ∀ (b' : ℕ) (hb' : 1 ≤ b') (rs : QRegister b' n) (ro : QRegister (2 ^ b') n)
      (hd : rs.DisjointWires ro) (body : DynamicCircuit Var n),
      (∀ Ψ, StoreIndep Ψ → StoreIndep (wp body.compile Ψ)) →
      ∀ Ψ, StoreIndep Ψ → StoreIndep (wp (oneHotBracketN v b' hb' rs ro hd body).compile Ψ) := by
    intro b'; induction b' with
    | zero => intro hb'; exact absurd hb' (by decide)
    | succ b' ih =>
      cases b' with
      | zero =>
        intro _ rs ro hd body hb Ψ hΨ
        unfold oneHotBracketN; simp only [DynamicCircuit.compile_seq, wp_qSeq]
        exact hsi_c _ _ (hsi_c _ _ (hsi_c _ _
          (hb _ (hsi_c _ _ (hsi_c _ _ (hsi_c _ _ hΨ))))))
      | succ b' =>
        intro _ rs ro hd body hb Ψ hΨ
        unfold oneHotBracketN
        exact ih (by omega) _ _ _ _ (fun Ψ' hΨ' ↦ hsi_nest b' rs ro hd 0 _ (by omega) body hb Ψ' hΨ') Ψ hΨ
  unfold phaseOracleN
  exact hsi_br ru hru rSel rOH hs_oh _ (fun Ψ hΨ ↦ hsi_ui b ctrl rIdx rAnc lo len hlen hbound
    hc_idx hc_anc hi_anc _ Ψ hΨ) Θ hΘ

/-- Clean forward/inverse permutation for `qroamSelectSwap` (outside `qroamSelectSwap_cleanSim`
to keep kernel elaboration instantaneous). -/
private noncomputable def qroamSelectSwapPermFn (r ru bPh w len : ℕ) (bankTbl : ℕ → ℕ)
    (fwd : Bool) (γ : BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w)) :
    BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w) :=
  let k := 1 + ((r + (ru + bPh)) + w)
  let t := 2 ^ r * w
  let c := γ (Fin.castAdd t 0)
  let sel := bitsVal (fun i : Fin r ↦ γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩))))
  let hi := fun i : Fin (ru + bPh) ↦ γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))
  let eff := unaryIterEffIdx (ru + bPh) 0 len hi
  let bank' (j : Fin t) : ZMod 2 :=
    γ (Fin.natAdd k j) + if c = 1 then (((bankTbl eff).testBit j.val).toNat : ZMod 2) else 0
  Fin.addCases
    (fun i ↦
      if h0 : i.val = 0 then γ (Fin.castAdd t i)
      else if h1 : i.val < 1 + (r + (ru + bPh)) then γ (Fin.castAdd t i)
      else
        let b := i.val - (1 + (r + (ru + bPh)))
        if hb : b < w then
          γ (Fin.castAdd t i) +
            (if fwd then bank' ⟨sel * w + b, slotBit_lt (bitsVal_lt _) hb⟩
             else γ (Fin.natAdd k ⟨sel * w + b, slotBit_lt (bitsVal_lt _) hb⟩))
        else γ (Fin.castAdd t i))
    bank'

private theorem qroamSelectSwapPermFn_right (r ru bPh w len : ℕ) (bankTbl : ℕ → ℕ)
    (fwd : Bool) (γ : BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w))
    (j : Fin (2 ^ r * w)) :
    qroamSelectSwapPermFn r ru bPh w len bankTbl fwd γ
      (Fin.natAdd (1 + ((r + (ru + bPh)) + w)) j) =
    γ (Fin.natAdd (1 + ((r + (ru + bPh)) + w)) j) +
      if γ (Fin.castAdd (2 ^ r * w) 0) = 1 then
        (((bankTbl (unaryIterEffIdx (ru + bPh) 0 len
          (fun i : Fin (ru + bPh) ↦
            γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))))).testBit
          j.val).toNat : ZMod 2)
      else 0 := by
  unfold qroamSelectSwapPermFn; rw [Fin.addCases_right]

private theorem qroamSelectSwapPermFn_out (r ru bPh w len : ℕ) (bankTbl : ℕ → ℕ)
    (fwd : Bool) (γ : BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w))
    (i : Fin (1 + ((r + (ru + bPh)) + w)))
    (h0 : i.val ≠ 0) (h1 : ¬i.val < 1 + (r + (ru + bPh)))
    (hb : i.val - (1 + (r + (ru + bPh))) < w) :
    let k := 1 + ((r + (ru + bPh)) + w)
    let t := 2 ^ r * w
    let j : Fin t := ⟨bitsVal (fun a : Fin r ↦
      γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
      (i.val - (1 + (r + (ru + bPh)))), slotBit_lt (bitsVal_lt _) hb⟩
    let x : ZMod 2 := if γ (Fin.castAdd t 0) = 1 then
      (((bankTbl (unaryIterEffIdx (ru + bPh) 0 len
        (fun a : Fin (ru + bPh) ↦
          γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨r + a.val, by omega⟩)))))).testBit
        j.val).toNat : ZMod 2)
    else 0
    qroamSelectSwapPermFn r ru bPh w len bankTbl fwd γ (Fin.castAdd t i) =
      γ (Fin.castAdd t i) + (if fwd then γ (Fin.natAdd k j) + x else γ (Fin.natAdd k j)) := by
  intro k t j x
  unfold qroamSelectSwapPermFn; rw [Fin.addCases_left, dif_neg h0, dif_neg h1, dif_pos hb]

private theorem qroamSelectSwapPermFn_inv (r ru bPh w len : ℕ) (bankTbl : ℕ → ℕ)
    (d1 d2 : Bool) (hne : d1 ≠ d2)
    (γ : BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w)) :
    qroamSelectSwapPermFn r ru bPh w len bankTbl d2
      (qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ) = γ := by
  have hc_eq : qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ (Fin.castAdd (2 ^ r * w) 0) =
      γ (Fin.castAdd (2 ^ r * w) 0) := by
    unfold qroamSelectSwapPermFn; rw [Fin.addCases_left, dif_pos (Fin.val_zero _)]
  have hs_eq : ∀ i : Fin r,
      qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ
        (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩))) =
      γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩))) := fun i ↦ by
    unfold qroamSelectSwapPermFn; rw [Fin.addCases_left]
    rw [dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]),
      dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; have := i.isLt; omega)]
  have hh_eq : ∀ i : Fin (ru + bPh),
      qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ
        (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))) =
      γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))) := fun i ↦ by
    unfold qroamSelectSwapPermFn; rw [Fin.addCases_left]
    rw [dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]),
      dif_pos (by simp [Fin.val_castAdd])]
  have hsel_eq :
      (fun i : Fin r ↦ qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ
        (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩)))) =
      (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩)))) :=
    funext hs_eq
  have hhi_eq :
      (fun i : Fin (ru + bPh) ↦ qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ
        (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))) =
      (fun i : Fin (ru + bPh) ↦ γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))) :=
    funext hh_eq
  funext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · by_cases h0 : i.val = 0
    · unfold qroamSelectSwapPermFn; rw [Fin.addCases_left, dif_pos h0, Fin.addCases_left, dif_pos h0]
    · by_cases h1 : i.val < 1 + (r + (ru + bPh))
      · unfold qroamSelectSwapPermFn
        rw [Fin.addCases_left, dif_neg h0, dif_pos h1, Fin.addCases_left, dif_neg h0, dif_pos h1]
      · by_cases hb : i.val - (1 + (r + (ru + bPh))) < w
        · set j : Fin (2 ^ r * w) := ⟨bitsVal (fun a : Fin r ↦
            γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
            (i.val - (1 + (r + (ru + bPh)))), slotBit_lt (bitsVal_lt _) hb⟩
          have h1' := qroamSelectSwapPermFn_out r ru bPh w len bankTbl d1 γ i h0 h1 hb
          have h2' := qroamSelectSwapPermFn_out r ru bPh w len bankTbl d2
            (qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ) i h0 h1 hb
          dsimp only at h1' h2'
          have hidx_eq : ∀ (h' : bitsVal (fun a : Fin r ↦
                qroamSelectSwapPermFn r ru bPh w len bankTbl d1 γ
                  (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
                (i.val - (1 + (r + (ru + bPh)))) < 2 ^ r * w),
              (⟨_, h'⟩ : Fin (2 ^ r * w)) = j := fun _ ↦
            Fin.ext (by dsimp only [j]; congr 2; exact congrArg bitsVal hsel_eq)
          rw [h2']
          rw [show (⟨_, _⟩ : Fin (2 ^ r * w)) = j from hidx_eq _, hc_eq, hhi_eq]
          rw [h1', qroamSelectSwapPermFn_right r ru bPh w len bankTbl d1 γ j]
          have h2 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
          cases d1 <;> cases d2
          · exact absurd rfl hne
          · simp only [↓reduceIte, Bool.false_eq_true]
            have hsimp : ∀ (a u1 u2 v1 v2 : ZMod 2), u1 = u2 → v1 = v2 → a + u1 + (u2 + v1 + v2) = a := by
              rintro a u _ v _ rfl rfl; rw [add_assoc u v v, h2 v, add_zero, add_assoc, h2 u, add_zero]
            refine hsimp _ _ _ _ _ rfl ?_
            have hjl : j.val = bitsVal (fun a : Fin r ↦
                qroamSelectSwapPermFn r ru bPh w len bankTbl false γ
                  (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
                (i.val - (1 + (r + (ru + bPh)))) := by
              dsimp only [j]; congr 2; exact (congrArg bitsVal hsel_eq).symm
            by_cases hc : γ (Fin.castAdd (2 ^ r * w) 0) = 1
            · simp only [hc, ↓reduceIte]
              exact congrArg (fun b : Bool ↦ (b.toNat : ZMod 2))
                (congrArg₂ Nat.testBit rfl hjl)
            · simp only [hc, ↓reduceIte]
          · simp only [↓reduceIte, Bool.false_eq_true]
            have hsimp : ∀ (a u1 u2 v1 v2 : ZMod 2), u1 = u2 → v1 = v2 → a + (u1 + v1) + (u2 + v2) = a := by
              rintro a u _ v _ rfl rfl; rw [add_assoc, h2 (u + v), add_zero]
            exact hsimp _ _ _ _ _ rfl rfl
          · exact absurd rfl hne
        · unfold qroamSelectSwapPermFn
          rw [Fin.addCases_left, dif_neg h0, dif_neg h1, dif_neg hb,
            Fin.addCases_left, dif_neg h0, dif_neg h1, dif_neg hb]
  · rw [qroamSelectSwapPermFn_right, hc_eq, hhi_eq, qroamSelectSwapPermFn_right,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]

private noncomputable def qroamSelectSwapPerm (r ru bPh w len : ℕ) (bankTbl : ℕ → ℕ) :
    Equiv.Perm (BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w)) :=
  { toFun := qroamSelectSwapPermFn r ru bPh w len bankTbl true
    invFun := qroamSelectSwapPermFn r ru bPh w len bankTbl false
    left_inv := qroamSelectSwapPermFn_inv r ru bPh w len bankTbl true false (by decide)
    right_inv := qroamSelectSwapPermFn_inv r ru bPh w len bankTbl false true (by decide) }

private def qroamSelectSwapCopyFn (r ru bPh w : ℕ)
    (γ : BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w)) :
    BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w) :=
  let k := 1 + ((r + (ru + bPh)) + w)
  let t := 2 ^ r * w
  Fin.addCases (motive := fun _ ↦ ZMod 2)
    (fun i ↦
      if h0 : 1 + (r + (ru + bPh)) ≤ i.val then
        if hb : i.val - (1 + (r + (ru + bPh))) < w then
          γ (Fin.castAdd t i) + γ (Fin.natAdd k ⟨i.val - (1 + (r + (ru + bPh))),
            lt_of_lt_of_le hb (Nat.le_mul_of_pos_left w (Nat.two_pow_pos r))⟩)
        else γ (Fin.castAdd t i)
      else γ (Fin.castAdd t i))
    (fun j ↦ γ (Fin.natAdd k j))

private def qroamSelectSwapCopyPerm (r ru bPh w : ℕ) :
    Equiv.Perm (BitAssignment ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w)) where
  toFun := qroamSelectSwapCopyFn r ru bPh w
  invFun := qroamSelectSwapCopyFn r ru bPh w
  left_inv γ := by
    funext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · unfold qroamSelectSwapCopyFn; rw [Fin.addCases_left]
      by_cases h0 : 1 + (r + (ru + bPh)) ≤ i.val
      · rw [dif_pos h0]
        by_cases hb : i.val - (1 + (r + (ru + bPh))) < w
        · rw [dif_pos hb, Fin.addCases_left, dif_pos h0, dif_pos hb, Fin.addCases_right,
            add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [dif_neg hb, Fin.addCases_left, dif_pos h0, dif_neg hb]
      · rw [dif_neg h0, Fin.addCases_left, dif_neg h0]
    · unfold qroamSelectSwapCopyFn; rw [Fin.addCases_right, Fin.addCases_right]
  right_inv γ := by
    funext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · unfold qroamSelectSwapCopyFn; rw [Fin.addCases_left]
      by_cases h0 : 1 + (r + (ru + bPh)) ≤ i.val
      · rw [dif_pos h0]
        by_cases hb : i.val - (1 + (r + (ru + bPh))) < w
        · rw [dif_pos hb, Fin.addCases_left, dif_pos h0, dif_pos hb, Fin.addCases_right,
            add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [dif_neg hb, Fin.addCases_left, dif_pos h0, dif_neg hb]
      · rw [dif_neg h0, Fin.addCases_left, dif_neg h0]
    · unfold qroamSelectSwapCopyFn; rw [Fin.addCases_right, Fin.addCases_right]

private theorem qroamSelectSwap_hslot0 (r' sel : ℕ) (hs : sel < 2 ^ r') :
    selectSwapPerm r' sel 0 = sel := by
  induction r' generalizing sel with
  | zero => unfold selectSwapPerm; omega
  | succ r' ih =>
    unfold selectSwapPerm; dsimp only
    have hpos : 0 < 2 ^ r' := Nat.two_pow_pos r'
    rw [if_pos hpos, ih (sel % 2 ^ r') (Nat.mod_lt _ hpos)]
    have hmod : sel % 2 ^ r' < 2 ^ r' := Nat.mod_lt _ hpos
    rw [if_pos hmod]
    have hdiv : sel / 2 ^ r' < 2 := by
      have : 2 ^ (r' + 1) = 2 ^ r' * 2 := pow_succ 2 r'
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hdm := Nat.div_add_mod sel (2 ^ r')
    rcases (show sel / 2 ^ r' = 0 ∨ sel / 2 ^ r' = 1 from Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv)) with hm0 | hm1
    · rw [if_neg (by simp [hm0])]; rw [hm0, mul_zero, zero_add] at hdm; exact hdm
    · rw [if_pos (by simp [hm1])]; rw [hm1, mul_one] at hdm; omega

private theorem qroamSelectSwap_prep_unitary (r ru bPh w len : ℕ) (bankTbl : ℕ → ℕ)
    (rEmb1 : QRegister (1 + ((ru + bPh) + 2 ^ r * w)) ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w))
    (hEmb1_0 : rEmb1 0 = Fin.castAdd (2 ^ r * w) 0)
    (hEmb1_mid : ∀ (i : Fin (ru + bPh)),
      rEmb1 (Fin.natAdd 1 (Fin.castAdd (2 ^ r * w) i)) =
      Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))
    (hEmb1_ge : ∀ (j : Fin (2 ^ r * w)),
      rEmb1 (Fin.natAdd 1 (Fin.natAdd (ru + bPh) j)) =
      Fin.natAdd (1 + ((r + (ru + bPh)) + w)) j)
    (rEmb2 : QRegister (r + 2 ^ r * w) ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w))
    (hEmb2_lt : ∀ (i : Fin r),
      rEmb2 (Fin.castAdd (2 ^ r * w) i) =
      Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩)))
    (hEmb2_ge : ∀ (j : Fin (2 ^ r * w)),
      rEmb2 (Fin.natAdd r j) = Fin.natAdd (1 + ((r + (ru + bPh)) + w)) j) :
    rEmb2.embedUnitary (bitPermUnitary (selectSwapBitPerm r w).symm) *
    (bitPermUnitary (qroamSelectSwapCopyPerm r ru bPh w) *
      (rEmb2.embedUnitary (bitPermUnitary (selectSwapBitPerm r w)) *
        rEmb1.embedUnitary (qromEffUnitary (ru + bPh) (2 ^ r * w) 0 len bankTbl))) =
    bitPermUnitary (qroamSelectSwapPerm r ru bPh w len bankTbl) := by
  let k := 1 + ((r + (ru + bPh)) + w)
  let t := 2 ^ r * w
  let πCopy := qroamSelectSwapCopyPerm r ru bPh w
  let π_full := qroamSelectSwapPerm r ru bPh w len bankTbl
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  have hR := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (k + t)) π_full γ
  rw [QRegister.whole_embedUnitary] at hR; rw [hR]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [qromEffUnitary, embedUnitary_bitPermUnitary_mulVec_ket rEmb1 _ γ,
    embedUnitary_bitPermUnitary_mulVec_ket rEmb2 _ _,
    ← QRegister.whole_embedUnitary (bitPermUnitary πCopy),
    embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (k + t)) πCopy _,
    embedUnitary_bitPermUnitary_mulVec_ket rEmb2 _ _]
  congr 1
  set γ1 := writeReg γ rEmb1 (qromEffFun (ru + bPh) t 0 len bankTbl fun i ↦ γ (rEmb1 i))
  set γ2 := writeReg γ1 rEmb2 (selectSwapBitPerm r w fun i ↦ γ1 (rEmb2 i))
  set γ3 := writeReg γ2 (QRegister.whole (k + t)) (πCopy fun i ↦ γ2 ((QRegister.whole (k + t)) i))
  set γ4 := writeReg γ3 rEmb2 ((selectSwapBitPerm r w).symm fun i ↦ γ3 (rEmb2 i))
  set c := γ (Fin.castAdd t 0)
  set sel := bitsVal (fun i : Fin r ↦ γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨i.val, by omega⟩))))
  set hi := fun i : Fin (ru + bPh) ↦ γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))
  set eff := unaryIterEffIdx (ru + bPh) 0 len hi
  set bank' : Fin t → ZMod 2 := fun j ↦
    γ (Fin.natAdd k j) + if c = 1 then (((bankTbl eff).testBit j.val).toNat : ZMod 2) else 0
  have hγ1_k : ∀ i : Fin k, γ1 (Fin.castAdd t i) = γ (Fin.castAdd t i) := fun i ↦ by
    dsimp only [γ1]
    by_cases hmem : Fin.castAdd t i ∈ Set.range rEmb1.wires
    · rcases hmem with ⟨x, hx⟩; rw [← hx, writeReg_apply_reg]
      unfold qromEffFun; dsimp only; by_cases hc : γ (rEmb1 0) = 1
      · rw [if_pos hc]
        have hno : ¬∃ j : Fin t, Fin.natAdd 1 (Fin.natAdd (ru + bPh) j) = x := by
          rintro ⟨j, rfl⟩
          rw [hEmb1_ge j] at hx
          have hv := congrArg Fin.val hx; simp [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := i.isLt; omega
        rw [dif_neg hno]
      · rw [if_neg hc]
    · exact writeReg_apply_of_not_mem _ _ _ _ hmem
  have hγ1_b : ∀ j : Fin t, γ1 (Fin.natAdd k j) = bank' j := fun j ↦ by
    dsimp only [γ1]
    have hx : Fin.natAdd k j = rEmb1 (Fin.natAdd 1 (Fin.natAdd (ru + bPh) j)) := (hEmb1_ge j).symm
    rw [hx, writeReg_apply_reg]; unfold qromEffFun; dsimp only
    have hrh : (fun i : Fin (ru + bPh) ↦ γ (rEmb1 (Fin.natAdd 1 (Fin.castAdd t i)))) = hi :=
      funext fun i ↦ congrArg γ (hEmb1_mid i)
    simp_rw [hEmb1_0, hrh]; by_cases hc : c = 1
    · rw [if_pos hc]
      have hex : ∃ a : Fin t, Fin.natAdd 1 (Fin.natAdd (ru + bPh) a) =
          Fin.natAdd 1 (Fin.natAdd (ru + bPh) j) := ⟨j, rfl⟩
      rw [dif_pos hex]
      have hch : Classical.choose hex = j := by
        apply Fin.ext
        simpa [Fin.val_natAdd] using congrArg Fin.val (Classical.choose_spec hex)
      rw [hch, ← hx]; simp [bank', hc, eff]
    · rw [if_neg hc, ← hx]; simp [bank', hc]
  have hγ2_k : ∀ i : Fin k, γ2 (Fin.castAdd t i) = γ (Fin.castAdd t i) := fun i ↦ by
    dsimp only [γ2]
    by_cases hmem : Fin.castAdd t i ∈ Set.range rEmb2.wires
    · rcases hmem with ⟨x, hx⟩; rw [← hx, writeReg_apply_reg]
      by_cases hxl : x.val < r
      · dsimp only [selectSwapBitPerm, Equiv.coe_fn_mk]; rw [dif_pos hxl, hx, hγ1_k]
      · exfalso
        have hxeq : x = Fin.natAdd r ⟨x.val - r, by have := x.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [hxeq, hEmb2_ge] at hx
        have hv := congrArg Fin.val hx; simp [Fin.val_natAdd, Fin.val_castAdd] at hv
        have := i.isLt; omega
    · rw [writeReg_apply_of_not_mem _ _ _ _ hmem, hγ1_k]
  have hγ2_b : ∀ j : Fin t, γ2 (Fin.natAdd k j) =
      if hw : w = 0 then bank' j
      else
        have hpos : 0 < w := Nat.pos_of_ne_zero hw
        have hs_lt : j.val / w < 2 ^ r := (Nat.div_lt_iff_lt_mul hpos).2 j.isLt
        bank' ⟨selectSwapPerm r sel (j.val / w) * w + j.val % w,
          slotBit_lt (selectSwapPerm_lt r sel _ hs_lt) (Nat.mod_lt _ hpos)⟩ := fun j ↦ by
    dsimp only [γ2]
    have hx : Fin.natAdd k j = rEmb2 (Fin.natAdd r j) := (hEmb2_ge j).symm
    rw [hx, writeReg_apply_reg]
    dsimp only [selectSwapBitPerm, Equiv.coe_fn_mk]
    rw [dif_neg (by simp [Fin.val_natAdd])]
    by_cases hw : w = 0
    · rw [dif_pos hw, dif_pos hw, ← hx, hγ1_b]
    · rw [dif_neg hw, dif_neg hw]
      have hsel_eq : bitsVal (fun i : Fin r ↦ γ1 (rEmb2 (Fin.castAdd t i))) = sel := by
        congr 1; funext i; rw [hEmb2_lt i, hγ1_k]
      have hpos : 0 < w := Nat.pos_of_ne_zero hw
      have hsub : (Fin.natAdd r j).val - r = j.val := by simp [Fin.val_natAdd]
      have hslot_lt := slotBit_lt (selectSwapPerm_lt r sel (j.val / w) ((Nat.div_lt_iff_lt_mul hpos).2 j.isLt)) (Nat.mod_lt j.val hpos)
      have hidx : rEmb2 ⟨r + (selectSwapPerm r (bitsVal fun i : Fin r ↦ γ1 (rEmb2 (Fin.castAdd t i)))
            (((Fin.natAdd r j).val - r) / w) * w + ((Fin.natAdd r j).val - r) % w),
            Nat.add_lt_add_left
              (slotBit_lt
                (selectSwapPerm_lt r (bitsVal fun i : Fin r ↦ γ1 (rEmb2 (Fin.castAdd t i)))
                  (((Fin.natAdd r j).val - r) / w)
                  (by rw [hsub]; exact (Nat.div_lt_iff_lt_mul hpos).2 j.isLt))
                (by rw [hsub]; exact Nat.mod_lt j.val hpos)) r⟩ =
          Fin.natAdd k ⟨selectSwapPerm r sel (j.val / w) * w + j.val % w, hslot_lt⟩ := by
        rw [show (⟨r + _, _⟩ : Fin (r + t)) = Fin.natAdd r ⟨selectSwapPerm r sel (j.val / w) * w + j.val % w, hslot_lt⟩ from
          Fin.ext (by simp [Fin.val_natAdd, hsel_eq, hsub]), hEmb2_ge]
      rw [hidx, hγ1_b]
  have hγ3_eq : ∀ q, γ3 q = πCopy γ2 q := fun q ↦ by
    dsimp only [γ3]; exact writeReg_apply_reg γ2 _ _ q
  have hγ3_b : ∀ j : Fin t, γ3 (Fin.natAdd k j) = γ2 (Fin.natAdd k j) := fun j ↦ by
    rw [hγ3_eq]; dsimp only [πCopy, qroamSelectSwapCopyPerm, Equiv.coe_fn_mk, qroamSelectSwapCopyFn]
    rw [Fin.addCases_right]
  have hγ3_sel : ∀ i : Fin r, γ3 (rEmb2 (Fin.castAdd t i)) = γ (rEmb2 (Fin.castAdd t i)) := fun i ↦ by
    rw [hEmb2_lt i, hγ3_eq]
    dsimp only [πCopy, qroamSelectSwapCopyPerm, Equiv.coe_fn_mk, qroamSelectSwapCopyFn]
    rw [Fin.addCases_left, dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega), hγ2_k]
  have hwr_whole : ∀ (f : BitAssignment (k + t)) (q : Fin (k + t)),
      writeReg γ (QRegister.whole (k + t)) f q = f q :=
    fun f q ↦ writeReg_apply_reg γ (QRegister.whole (k + t)) f q
  funext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · have h4k : γ4 (Fin.castAdd t i) = γ3 (Fin.castAdd t i) := by
      dsimp only [γ4]
      by_cases hmem : Fin.castAdd t i ∈ Set.range rEmb2.wires
      · rcases hmem with ⟨x, hx⟩; rw [← hx, writeReg_apply_reg]
        by_cases hxl : x.val < r
        · dsimp only [selectSwapBitPerm, Equiv.coe_fn_symm_mk]; rw [dif_pos hxl]
        · exfalso
          have hxeq : x = Fin.natAdd r ⟨x.val - r, by have := x.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [hxeq, hEmb2_ge] at hx
          have hv := congrArg Fin.val hx; simp [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := i.isLt; omega
      · exact writeReg_apply_of_not_mem _ _ _ _ hmem
    change γ4 (Fin.castAdd t i) = _
    rw [h4k, hγ3_eq, hwr_whole]
    dsimp only [πCopy, qroamSelectSwapCopyPerm, π_full, qroamSelectSwapPerm, Equiv.coe_fn_mk]
    unfold qroamSelectSwapCopyFn qroamSelectSwapPermFn
    rw [Fin.addCases_left, Fin.addCases_left]
    by_cases h0 : i.val = 0
    · simp only [dif_pos h0, dif_neg (by omega : ¬(1 + (r + (ru + bPh)) ≤ i.val)),
        QRegister.whole_apply]
      exact hγ2_k i
    · by_cases h1 : i.val < 1 + (r + (ru + bPh))
      · simp only [dif_neg h0, dif_pos h1, dif_neg (by omega : ¬(1 + (r + (ru + bPh)) ≤ i.val)),
          QRegister.whole_apply]
        exact hγ2_k i
      · rw [dif_neg h0, dif_neg h1, dif_pos (by omega)]
        by_cases hb : i.val - (1 + (r + (ru + bPh))) < w
        · rw [dif_pos hb, dif_pos hb, hγ2_k, hγ2_b, dif_neg (by omega : w ≠ 0)]
          have hd : (i.val - (1 + (r + (ru + bPh)))) / w = 0 := Nat.div_eq_of_lt hb
          have hm : (i.val - (1 + (r + (ru + bPh)))) % w = i.val - (1 + (r + (ru + bPh))) := Nat.mod_eq_of_lt hb
          have hfin : (⟨selectSwapPerm r sel ((i.val - (1 + (r + (ru + bPh)))) / w) * w +
                (i.val - (1 + (r + (ru + bPh)))) % w,
              slotBit_lt (selectSwapPerm_lt r sel _ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by omega))).2
                (Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_left w (Nat.two_pow_pos r)))))
                (Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega)))⟩ : Fin t) =
            ⟨bitsVal (fun a : Fin r ↦ γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
              (i.val - (1 + (r + (ru + bPh)))),
              slotBit_lt (bitsVal_lt _) hb⟩ :=
            Fin.ext (by dsimp only; rw [hd, hm, qroamSelectSwap_hslot0 r sel (bitsVal_lt _)])
          dsimp only [Fin.val_natAdd, Fin.val_castAdd]
          rw [hfin]
          simp only [bank', c, eff, hi, QRegister.whole_apply, Fin.addCases_left]
          have hidx_eq : (⟨(bitsVal fun a : Fin r ↦ γ (Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
                (i.val - (1 + (r + (ru + bPh)))),
                slotBit_lt (bitsVal_lt _) hb⟩ : Fin t) =
              ⟨(bitsVal fun a : Fin r ↦ γ (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.castAdd w ⟨a.val, by omega⟩)))) * w +
                (i.val - (1 + (r + (ru + bPh)))),
                slotBit_lt (bitsVal_lt _) hb⟩ := rfl
          by_cases hc : γ (Fin.castAdd t 0) = 1
          · exact congrArg (γ (Fin.castAdd t i) + ·) (by simp only [hc, ↓reduceIte, t, k, if_true])
          · simp only [hc, ↓reduceIte, t, k, if_true, add_zero]
        · simp only [dif_neg hb, QRegister.whole_apply]; exact hγ2_k i
  · have hx : Fin.natAdd k j = rEmb2 (Fin.natAdd r j) := (hEmb2_ge j).symm
    change γ4 (Fin.natAdd k j) = _
    dsimp only [γ4]
    rw [hx, writeReg_apply_reg, hwr_whole]
    dsimp only [selectSwapBitPerm, Equiv.coe_fn_symm_mk, π_full, qroamSelectSwapPerm,
      qroamSelectSwapPermFn, Equiv.coe_fn_mk, Fin.addCases_right]
    rw [dif_neg (by simp [Fin.val_natAdd])]
    by_cases hw : w = 0
    · rw [dif_pos hw, ← hx, hγ3_b, hγ2_b, dif_pos hw]
      change bank' j = _
      rw [Fin.addCases_right]
      simp only [bank', c, eff, hi, QRegister.whole_apply, Fin.addCases_right, Fin.addCases_left]
      by_cases hc : γ (Fin.castAdd (2 ^ r * w) 0) = 1
      · simp only [hc, ↓reduceIte, t, k]
      · simp only [hc, ↓reduceIte, t, k, add_zero]
    · rw [dif_neg hw]
      have hpos : 0 < w := Nat.pos_of_ne_zero hw
      have hsel_eq : bitsVal (fun i : Fin r ↦ γ3 (rEmb2 (Fin.castAdd t i))) = sel := by
        congr 1; funext i; rw [hγ3_sel, hEmb2_lt i]
      have hsub : (Fin.natAdd r j).val - r = j.val := by simp [Fin.val_natAdd]
      have hsrc_lt := selectSwapInv_lt r sel (j.val / w) ((Nat.div_lt_iff_lt_mul hpos).2 j.isLt)
      have hslot_lt := slotBit_lt hsrc_lt (Nat.mod_lt j.val hpos)
      have hidx : rEmb2 ⟨r + (selectSwapInv r (bitsVal fun i : Fin r ↦ γ3 (rEmb2 (Fin.castAdd t i)))
            (((Fin.natAdd r j).val - r) / w) * w + ((Fin.natAdd r j).val - r) % w),
            Nat.add_lt_add_left
              (slotBit_lt
                (selectSwapInv_lt r (bitsVal fun i : Fin r ↦ γ3 (rEmb2 (Fin.castAdd t i)))
                  (((Fin.natAdd r j).val - r) / w)
                  (by rw [hsub]; exact (Nat.div_lt_iff_lt_mul hpos).2 j.isLt))
                (by rw [hsub]; exact Nat.mod_lt j.val hpos)) r⟩ =
          Fin.natAdd k ⟨selectSwapInv r sel (j.val / w) * w + j.val % w, hslot_lt⟩ := by
        rw [show (⟨r + _, _⟩ : Fin (r + t)) = Fin.natAdd r ⟨selectSwapInv r sel (j.val / w) * w + j.val % w, hslot_lt⟩ from
          Fin.ext (by simp [Fin.val_natAdd, hsel_eq, hsub]), hEmb2_ge]
      rw [hidx, hγ3_b, hγ2_b, dif_neg hw]
      have hd : (selectSwapInv r sel (j.val / w) * w + j.val % w) / w = selectSwapInv r sel (j.val / w) := by
        rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), zero_add]
      have hm : (selectSwapInv r sel (j.val / w) * w + j.val % w) % w = j.val % w := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hpos)]
      have hfin_j : (⟨selectSwapPerm r sel ((selectSwapInv r sel (j.val / w) * w + j.val % w) / w) * w +
            (selectSwapInv r sel (j.val / w) * w + j.val % w) % w,
          slotBit_lt (selectSwapPerm_lt r sel _ ((Nat.div_lt_iff_lt_mul hpos).2 hslot_lt))
            (Nat.mod_lt _ hpos)⟩ : Fin t) = j :=
        Fin.ext (by
          dsimp only
          rw [hd, hm, selectSwapInv_perm_cancel r sel (j.val / w) ((Nat.div_lt_iff_lt_mul hpos).2 j.isLt)]
          have hdm := Nat.div_add_mod j.val w; linarith)
      dsimp only
      rw [hfin_j, hEmb2_ge j, Fin.addCases_right]
      simp only [bank', c, eff, hi, QRegister.whole_apply, Fin.addCases_left, t, k]
      by_cases hc : γ (Fin.castAdd (2 ^ r * w) 0) = 1 <;> simp only [hc, ↓reduceIte, add_zero]

private theorem qroamSelectSwap_phase_eq (r ru bPh w len : ℕ) (tbl : ℕ → ℕ) (m : List Bool)
    (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
    (rEmbP : QRegister ((1 + bPh) + ru) (1 + ((r + (ru + bPh)) + w)))
    (hctrl_e : rEmbP (Fin.castAdd ru (Fin.castAdd bPh 0)) = 0)
    (hhi_e : ∀ i : Fin bPh,
      rEmbP (Fin.castAdd ru (Fin.natAdd 1 i)) =
      Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + i.val, by omega⟩))
    (hlo_e : ∀ i : Fin ru,
      rEmbP (Fin.natAdd (1 + bPh) i) =
      Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)) :
    let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
    let bankTbl := packBankTbl r w tbl
    let fTrash (γ : BitAssignment (1 + ((r + (ru + bPh)) + w))) : BitAssignment (2 ^ r * w) :=
      if γ 0 = 1 then
        let hi := fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))
        let word := bankTbl (unaryIterEffIdx (ru + bPh) 0 len hi)
        fun j ↦ ((word.testBit j.val).toNat : ZMod 2)
      else 0
    rEmbP.embedUnitary (phaseOracleUnitary bPh ru 0 lenPh (qroamPhaseTbl r w ru len tbl m)) =
    signDiagUnitary (fun γ ↦
      (-1 : ℂ) ^ (∑ j : Fin (2 ^ r * w), if m.getD j.val false && fTrash γ j == 1 then 1 else 0))
      (fun _ ↦ neg_one_pow_eq_or ℂ _) := by
  intro lenPh bankTbl fTrash
  apply Subtype.ext; apply matrix_ext_ket; intro γ
  unfold phaseOracleUnitary
  rw [ket_signDiagUnitary rEmbP _ _ γ]
  have hR := ket_signDiagUnitary (QRegister.whole (1 + ((r + (ru + bPh)) + w)))
    (fun γ ↦ (-1 : ℂ) ^ (∑ j : Fin (2 ^ r * w), if m.getD j.val false && fTrash γ j == 1 then 1 else 0))
    (fun _ ↦ neg_one_pow_eq_or ℂ _) γ
  rw [QRegister.whole_embedUnitary] at hR; rw [hR]
  congr 1
  simp only [hctrl_e, hhi_e, hlo_e]
  by_cases hc : γ 0 = 1
  · simp only [hc, true_and]
    have hsplit := unaryIterEffIdx_split_low ru bPh 0 len hlen hbound
      (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))
      (Nat.zero_mod _)
    dsimp only at hsplit
    set selLo := bitsVal (fun i : Fin ru ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)))
    set q := unaryIterEffIdx bPh 0 lenPh (fun i : Fin bPh ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + i.val, by omega⟩)))
    have htb := testBit_qroamPhaseTbl r w ru len tbl m q selLo (bitsVal_lt _)
    dsimp only at htb
    have heff_eq : unaryIterEffIdx (ru + bPh) 0 len
        (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))) =
        q * 2 ^ ru + if q + 1 = lenPh then
          unaryIterEffIdx ru 0 (len - (lenPh - 1) * 2 ^ ru) (basisBits ru ⟨selLo, bitsVal_lt _⟩)
        else selLo := by
      have hbb : basisBits ru ⟨selLo, bitsVal_lt _⟩ =
          fun i : Fin ru ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩)) := by
        change basisBits ru ((basisBits ru).symm _) = _; exact Equiv.apply_symm_apply _ _
      have hhi_assoc : (fun i : Fin bPh ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + (ru + i.val), by omega⟩))) =
          (fun i : Fin bPh ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + i.val, by omega⟩))) :=
        funext fun i ↦ congrArg γ (congrArg (Fin.natAdd 1) (congrArg (Fin.castAdd w)
          (Fin.ext (show r + (ru + i.val) = r + ru + i.val by omega))))
      rw [hbb]
      rw [Nat.zero_div, zero_add, hhi_assoc] at hsplit
      exact hsplit
    have hsum_fold : (∑ j : Fin (2 ^ r * w), if m.getD j.val false && fTrash γ j == 1 then 1 else 0) =
        (List.finRange (2 ^ r * w)).foldl (fun p b ↦
          if m.getD b.val false && (bankTbl (unaryIterEffIdx (ru + bPh) 0 len
            (fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))))).testBit b.val
          then p + 1 else p) 0 := by
      have hg : ∀ (word : ℕ) (l : List (Fin (2 ^ r * w))) (init : ℕ),
          l.foldl (fun p b ↦ if m.getD b.val false && word.testBit b.val then p + 1 else p) init =
          init + (l.map fun b ↦ if m.getD b.val false && word.testBit b.val then 1 else 0).sum := by
        intro word l; induction l with
        | nil => intro init; simp
        | cons a as ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; split_ifs <;> omega
      rw [hg, zero_add, Fin.sum_univ_def]
      refine congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)
      simp only [fTrash, hc, ↓reduceIte]
      cases m.getD j.val false <;> cases (bankTbl _).testBit j.val <;> decide
    have hneg_par : ∀ s : ℕ, (-1 : ℂ) ^ s = if decide (s % 2 = 1) = true then -1 else 1 := by
      intro s
      by_cases h1 : s % 2 = 1
      · rw [if_pos (by simp [h1])]
        have : s = 2 * (s / 2) + 1 := by omega
        rw [this, pow_add, pow_mul]; norm_num
      · rw [if_neg (by simp [h1])]
        have : s = 2 * (s / 2) := by omega
        rw [this, pow_mul]; norm_num
    change (if (qroamPhaseTbl r w ru len tbl m q).testBit selLo = true then -1 else 1) =
      (-1 : ℂ) ^ (∑ j : Fin (2 ^ r * w), if m.getD j.val false && fTrash γ j == 1 then 1 else 0)
    rw [hsum_fold, hneg_par, heff_eq, htb]
  · rw [if_neg (fun h ↦ hc h.1)]
    have hz : (∑ j : Fin (2 ^ r * w), if m.getD j.val false && fTrash γ j == 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [fTrash, hc]
    exact (pow_zero (-1 : ℂ)).symm.trans (congrArg ((-1 : ℂ) ^ ·) hz.symm)

private theorem qroamSelectSwap_copy0_cs {Var : Type} [DecidableEq Var] {r ru bPh w n : ℕ}
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n) (rOut : QRegister w n)
    (rBank : QRegister (2 ^ r * w) n) (rAncHi : QRegister (ru + bPh) n)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rOut)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rOut)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rOut.DisjointWires rBank)
    (ho_anc : rOut.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi) :
    let rKeep := (QRegister.singleton ctrl).concat (rIdx.concat rOut hi_out)
      (disjoint_concat_right hi_out hc_idx hc_out)
    have h_kb : rKeep.DisjointWires rBank :=
      disjoint_concat_left _ hc_bank (disjoint_concat_left hi_out hi_bank ho_bank)
    CleanSim (rKeep.concat rBank h_kb) rAncHi
      (bitPermUnitary (qroamSelectSwapCopyPerm r ru bPh w))
      (cnotBank0ToOut (Var := Var) rBank rOut ho_bank.symm) := by
  intro rKeep h_kb
  have h_ka : rKeep.DisjointWires rAncHi :=
    disjoint_concat_left _ hc_anc (disjoint_concat_left hi_out hi_anc ho_anc)
  have h_ka_b : (rKeep.concat rBank h_kb).DisjointWires rAncHi :=
    disjoint_concat_left h_kb h_ka hb_anc
  refine CleanSim.ofCircuit_eq _ _ h_ka_b _ _ (matrix_ext_ket fun β ↦ ?_)
  have hck := ket_cnotBank0ToOut (Var := Var) rBank rOut ho_bank.symm β
  change _ *ᵥ ket β = _
  rw [embedUnitary_bitPermUnitary_mulVec_ket]
  refine hck.trans (congrArg ket (funext fun q ↦ ?_))
  by_cases hqo : q ∈ Set.range rOut.wires
  · rcases hqo with ⟨b, rfl⟩
    have hb_eq : rOut b = (rKeep.concat rBank h_kb) (Fin.castAdd (2 ^ r * w) (Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b))) := by
      rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_right]
    rw [writeReg_apply_reg, hb_eq, writeReg_apply_reg]
    dsimp only [qroamSelectSwapCopyPerm, Equiv.coe_fn_mk, qroamSelectSwapCopyFn]
    rw [Fin.addCases_left, dif_pos (by simp [Fin.val_natAdd]),
      dif_pos (by simp [Fin.val_natAdd, show 1 + (r + (ru + bPh) + b.val) - (1 + (r + (ru + bPh))) = b.val by omega, b.isLt])]
    congr 1
    rw [QRegister.concat_apply_right]
    exact congrArg (fun x ↦ β (rBank.wires x)) (Fin.ext (by
      show b.val = 1 + (r + (ru + bPh) + b.val) - (1 + (r + (ru + bPh))); omega))
  · rw [writeReg_apply_of_not_mem _ _ _ _ hqo]
    by_cases hqt : q ∈ Set.range (rKeep.concat rBank h_kb).wires
    · rcases hqt with ⟨idx, rfl⟩; rw [writeReg_apply_reg]
      revert hqo; refine Fin.addCases (fun i hqo ↦ ?_) (fun j _ ↦ ?_) idx
      · dsimp only [qroamSelectSwapCopyPerm, Equiv.coe_fn_mk, qroamSelectSwapCopyFn]
        rw [Fin.addCases_left]
        by_cases h0 : 1 + (r + (ru + bPh)) ≤ i.val
        · exfalso; have hi : i = Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) ⟨i.val - (1 + (r + (ru + bPh))), by have := i.isLt; omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          refine hqo ⟨⟨i.val - (1 + (r + (ru + bPh))), by have := i.isLt; omega⟩, ?_⟩
          have hr : (rKeep.concat rBank h_kb).wires (Fin.castAdd (2 ^ r * w) i) =
              rOut.wires ⟨i.val - (1 + (r + (ru + bPh))), by have := i.isLt; omega⟩ := by
            rw [QRegister.concat_apply_left]
            conv_lhs => rw [hi]
            rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
          exact hr.symm
        · rw [dif_neg h0]
      · dsimp only [qroamSelectSwapCopyPerm, Equiv.coe_fn_mk, qroamSelectSwapCopyFn]
        rw [Fin.addCases_right]
    · exact (writeReg_apply_of_not_mem _ _ _ _ hqt).symm

private def qroamEmb1 (r ru bPh w : ℕ) :
    QRegister (1 + ((ru + bPh) + 2 ^ r * w)) ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w) :=
  let k := 1 + ((r + (ru + bPh)) + w)
  let t := 2 ^ r * w
  { wires := ⟨fun idx ↦
      if h0 : idx.val = 0 then Fin.castAdd t 0
      else if h1 : idx.val < 1 + (ru + bPh) then
        Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨r + (idx.val - 1), by omega⟩))
      else Fin.natAdd k ⟨idx.val - (1 + (ru + bPh)), by have := idx.isLt; omega⟩,
      fun x y hxy ↦ by
        have hx := x.isLt; have hy := y.isLt
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
        · exact Fin.ext (hx0.trans hy0.symm)
        · simp only [dif_pos hx0, dif_neg hy0] at hxy; split_ifs at hxy <;>
            (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; first | done | omega)
        · simp only [dif_neg hx0, dif_pos hy0] at hxy; split_ifs at hxy <;>
            (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; first | done | omega)
        · by_cases hx1 : x.val < 1 + (ru + bPh) <;> by_cases hy1 : y.val < 1 + (ru + bPh)
          · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact Fin.ext (by omega)
          · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }

private def qroamEmb2 (r ru bPh w : ℕ) :
    QRegister (r + 2 ^ r * w) ((1 + ((r + (ru + bPh)) + w)) + 2 ^ r * w) :=
  let k := 1 + ((r + (ru + bPh)) + w)
  let t := 2 ^ r * w
  { wires := ⟨fun idx ↦
      if h : idx.val < r then Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨idx.val, by omega⟩))
      else Fin.natAdd k ⟨idx.val - r, by have := idx.isLt; omega⟩,
      fun x y hxy ↦ by
        by_cases hx : x.val < r <;> by_cases hy : y.val < r
        · simp only [dif_pos hx, dif_pos hy] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact Fin.ext (by omega)
        · simp only [dif_pos hx, dif_neg hy] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · simp only [dif_neg hx, dif_pos hy] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · simp only [dif_neg hx, dif_neg hy] at hxy
          have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }

private def qroamEmbP (r ru bPh w : ℕ) :
    QRegister ((1 + bPh) + ru) (1 + ((r + (ru + bPh)) + w)) :=
  { wires := ⟨fun idx ↦
      if h0 : idx.val = 0 then 0
      else if h1 : idx.val < 1 + bPh then
        Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + (idx.val - 1), by omega⟩)
      else Fin.natAdd 1 (Fin.castAdd w ⟨r + (idx.val - (1 + bPh)), by omega⟩),
      fun x y hxy ↦ by
        have hx := x.isLt; have hy := y.isLt
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
        · exact Fin.ext (hx0.trans hy0.symm)
        · simp only [dif_pos hx0, dif_neg hy0] at hxy; split_ifs at hxy <;>
            (have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega)
        · simp only [dif_neg hx0, dif_pos hy0] at hxy; split_ifs at hxy <;>
            (have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; first | done | omega)
        · by_cases hx1 : x.val < 1 + bPh <;> by_cases hy1 : y.val < 1 + bPh
          · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; exact Fin.ext (by omega)
          · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; exact Fin.ext (by omega)⟩ }

private theorem qroamSelectSwap_unify_cleanSim {Var : Type} [DecidableEq Var] {r ru bPh w n : ℕ}
    (v : Var) (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ 2 ^ r * w)
    (ctrl : Wire n) (rIdx : QRegister (r + (ru + bPh)) n)
    (rOut : QRegister w n) (rBank : QRegister (2 ^ r * w) n)
    (rAncHi : QRegister (ru + bPh) n)
    (len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rOut)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rOut)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rOut.DisjointWires rBank)
    (ho_anc : rOut.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ)
    (prep : DynamicCircuit Var n)
    (ph : List Bool → DynamicCircuit Var n)
    (hdef : qroamSelectSwap v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl =
      .seq prep (measureBatch v (List.ofFn rBank.wires) [] ph))
    (hprep :
      let rKeep := (QRegister.singleton ctrl).concat (rIdx.concat rOut hi_out)
        (disjoint_concat_right hi_out hc_idx hc_out)
      have h_kb : rKeep.DisjointWires rBank :=
        disjoint_concat_left _ hc_bank (disjoint_concat_left hi_out hi_bank ho_bank)
      CleanSim (rKeep.concat rBank h_kb) rAncHi
        (bitPermUnitary (qroamSelectSwapPerm r ru bPh w len (packBankTbl r w tbl))) prep)
    (hsi : ∀ m, m.length = 2 ^ r * w → ∀ Θ, StoreIndep Θ → StoreIndep (wp (ph m).compile Θ))
    (hph : ∀ m, m.length = 2 ^ r * w →
      let rKeep := (QRegister.singleton ctrl).concat (rIdx.concat rOut hi_out)
        (disjoint_concat_right hi_out hc_idx hc_out)
      let fTrash (γ : BitAssignment (1 + ((r + (ru + bPh)) + w))) : BitAssignment (2 ^ r * w) :=
        if γ 0 = 1 then
          let hi := fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))
          let word := packBankTbl r w tbl (unaryIterEffIdx (ru + bPh) 0 len hi)
          fun j ↦ ((word.testBit j.val).toNat : ZMod 2)
        else 0
      CleanSim rKeep (rBank.concat rAncHi hb_anc)
        (signDiagUnitary (fun γ ↦
          (-1 : ℂ) ^ (∑ j : Fin (2 ^ r * w), if m.getD j.val false && fTrash γ j == 1 then 1 else 0))
          (fun _ ↦ neg_one_pow_eq_or ℂ _))
        (ph m)) :
    let rKeep := (QRegister.singleton ctrl).concat (rIdx.concat rOut hi_out)
      (disjoint_concat_right hi_out hc_idx hc_out)
    CleanSim rKeep (rBank.concat rAncHi hb_anc)
      (qroamSelectSwapUnitary r ru bPh w len tbl)
      (qroamSelectSwap v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
        hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl) := by
  intro rKeep
  have h_kb : rKeep.DisjointWires rBank :=
    disjoint_concat_left _ hc_bank (disjoint_concat_left hi_out hi_bank ho_bank)
  have h_ka : rKeep.DisjointWires rAncHi :=
    disjoint_concat_left _ hc_anc (disjoint_concat_left hi_out hi_anc ho_anc)
  rw [hdef]
  let k := 1 + ((r + (ru + bPh)) + w)
  let t := 2 ^ r * w
  let bankTbl := packBankTbl r w tbl
  let π_full := qroamSelectSwapPerm r ru bPh w len bankTbl
  let fTrash (γ : BitAssignment k) : BitAssignment t :=
    if γ 0 = 1 then
      let hi := fun i : Fin (ru + bPh) ↦ γ (Fin.natAdd 1 (Fin.castAdd w ⟨r + i.val, by omega⟩))
      let word := bankTbl (unaryIterEffIdx (ru + bPh) 0 len hi)
      fun j ↦ ((word.testBit j.val).toNat : ZMod 2)
    else 0
  refine CleanSim.measureBatch_phaseFix_xor v rKeep rBank rAncHi h_kb h_ka hb_anc
    π_full _ fTrash ?_ ?_ hprep hsi hph
  · intro γ i; simp only [π_full, qroamSelectSwapPerm, qroamSelectSwapPermFn, Equiv.coe_fn_mk,
      Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zero_add]
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]; change γ i = (if γ 0 = 1 then _ else γ) i
      by_cases hc : γ 0 = 1
      · rw [if_pos hc, dif_neg fun ⟨b, hb⟩ ↦ by
          have hv := congrArg Fin.val hb; simp [Fin.val_natAdd] at hv; omega]
      · rw [if_neg hc]
    · by_cases h1 : i.val < 1 + (r + (ru + bPh))
      · rw [dif_neg h0, dif_pos h1]; change γ i = (if γ 0 = 1 then _ else γ) i
        by_cases hc : γ 0 = 1
        · rw [if_pos hc, dif_neg fun ⟨b, hb⟩ ↦ by
            have hv := congrArg Fin.val hb; simp [Fin.val_natAdd] at hv; omega]
        · rw [if_neg hc]
      · rw [dif_neg h0, dif_neg h1]
        have hb : i.val - (1 + (r + (ru + bPh))) < w := by have := i.isLt; omega
        rw [dif_pos hb]; change γ i + (if γ 0 = 1 then _ else 0) = (if γ 0 = 1 then _ else γ) i
        by_cases hc : γ 0 = 1
        · rw [if_pos hc, if_pos hc]
          have hex : ∃ b : Fin w, Fin.natAdd 1 (Fin.natAdd (r + (ru + bPh)) b) = i :=
            ⟨⟨i.val - (1 + (r + (ru + bPh))), hb⟩, Fin.ext (by simp [Fin.val_natAdd]; omega)⟩
          rw [dif_pos hex]
          have hch : (Classical.choose hex).val = i.val - (1 + (r + (ru + bPh))) := by
            have := congrArg Fin.val (Classical.choose_spec hex); simp [Fin.val_natAdd] at this; omega
          rw [hch, testBit_packBankTbl r w tbl _ _ _ (bitsVal_lt _) hb]
        · rw [if_neg hc, if_neg hc, add_zero]
  · intro γ δ j; simp only [π_full, qroamSelectSwapPerm, qroamSelectSwapPermFn, Equiv.coe_fn_mk,
      Fin.addCases_right, Fin.addCases_left, fTrash]
    simp only [Fin.val_zero, dite_true, Fin.val_natAdd, Fin.val_castAdd]
    by_cases hc : γ 0 = 1 <;> simp [hc]

open Classical in
/-- **Main Option-B SelectSwap QROAM `CleanSim` Theorem** (`0` `sorry`, `0` `TOFF`):
realizes `qroamSelectSwapUnitary r ru bPh w len tbl` on `{ctrl} ⊕ rIdx ⊕ rOut` using clean
scratch `rBank ⊕ rAncHi` (`4*(len-1) + 2*4*(2^r-1)*w + 4*(2^ru - 2 + lenPh - 1)` `T`). -/
theorem qroamSelectSwap_cleanSim {Var : Type} [DecidableEq Var] {r ru bPh w n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (hfit : 2 ^ ru ≤ 2 ^ r * w)
    (ctrl : Wire n)
    (rIdx : QRegister (r + (ru + bPh)) n)
    (rOut : QRegister w n)
    (rBank : QRegister (2 ^ r * w) n)
    (rAncHi : QRegister (ru + bPh) n)
    (len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ (ru + bPh))
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_out : (QRegister.singleton ctrl).DisjointWires rOut)
    (hc_bank : (QRegister.singleton ctrl).DisjointWires rBank)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAncHi)
    (hi_out : rIdx.DisjointWires rOut)
    (hi_bank : rIdx.DisjointWires rBank)
    (hi_anc : rIdx.DisjointWires rAncHi)
    (ho_bank : rOut.DisjointWires rBank)
    (ho_anc : rOut.DisjointWires rAncHi)
    (hb_anc : rBank.DisjointWires rAncHi)
    (tbl : ℕ → ℕ) :
    let rKeep := (QRegister.singleton ctrl).concat (rIdx.concat rOut hi_out)
      (disjoint_concat_right hi_out hc_idx hc_out)
    have h_kb : rKeep.DisjointWires rBank :=
      disjoint_concat_left _ hc_bank (disjoint_concat_left hi_out hi_bank ho_bank)
    have h_ka : rKeep.DisjointWires rAncHi :=
      disjoint_concat_left _ hc_anc (disjoint_concat_left hi_out hi_anc ho_anc)
    CleanSim rKeep (rBank.concat rAncHi hb_anc)
      (qroamSelectSwapUnitary r ru bPh w len tbl)
      (qroamSelectSwap v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
        hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl) := by
  intro rKeep h_kb h_ka
  let rSel := qSliceReg rIdx 0 r (by omega)
  let rIdxHi := qSliceReg rIdx r (ru + bPh) (by omega)
  let rPhLo := qSliceReg rIdx r ru (by omega)
  let rPhHi := qSliceReg rIdx (r + ru) bPh (by omega)
  let rOH := prefixReg rBank (2 ^ ru) hfit
  let rAncPh := suffixReg rAncHi ru bPh (by omega)
  let anc0 := rAncHi ⟨0, by omega⟩
  let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
  have hboundPh : lenPh ≤ 2 ^ bPh := by
    have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
    have h1 : len + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
      rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
    have := Nat.div_lt_of_lt_mul h1; omega
  have hlenPh : 0 < lenPh := Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru)
  have hc_ih : (QRegister.singleton ctrl).DisjointWires rIdxHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + j.val, by omega⟩
  have hih_b : rIdxHi.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ j
  have hih_a : rIdxHi.DisjointWires rAncHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + i.val, by omega⟩ j
  have hs_b : rSel.DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨0 + i.val, by omega⟩ j
  have ha0_s : (QRegister.singleton anc0).DisjointWires rSel := by
    rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
    exact (hi_anc.ne ⟨0 + j.val, by omega⟩ ⟨0, by omega⟩).symm
  have ha0_b : (QRegister.singleton anc0).DisjointWires rBank := by
    rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
    exact (hb_anc.ne j ⟨0, by omega⟩).symm
  have hpl_oh : rPhLo.DisjointWires rOH := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ ⟨j.val, by omega⟩
  have hc_ph : (QRegister.singleton ctrl).DisjointWires rPhHi := by
    rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + ru + j.val, by omega⟩
  have hc_ap : (QRegister.singleton ctrl).DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact hc_anc.ne i ⟨ru + j.val, by omega⟩
  have hph_ap : rPhHi.DisjointWires rAncPh := by
    rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩
  let stage1 := unaryIterCtrl (Var := Var) v (fun c val ↦
    if h : (QRegister.singleton c).DisjointWires rBank then cnotFanout c rBank h val
    else .identity) (ru + bPh) ctrl rIdxHi rAncHi 0 len hlen hbound hc_ih hc_anc hih_a (packBankTbl r w tbl)
  let stage2 := cswapSelectTree (Var := Var) v anc0 r rSel rBank hs_b ha0_s ha0_b
  let copy0 := cnotBank0ToOut (Var := Var) rBank rOut ho_bank.symm
  let stage2Inv := cswapSelectTreeInv (Var := Var) v anc0 r rSel rBank hs_b ha0_s ha0_b
  let prep : DynamicCircuit Var n := .seq stage1 (.seq stage2 (.seq copy0 stage2Inv))
  let ph : List Bool → DynamicCircuit Var n := fun m ↦
    phaseOracleN v hru ctrl rPhLo rOH rPhHi rAncPh 0 lenPh hlenPh hboundPh
      hpl_oh hc_ph hc_ap hph_ap (qroamPhaseTbl r w ru len tbl m)
  have hdef : qroamSelectSwap v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl =
      .seq prep (measureBatch v (List.ofFn rBank.wires) [] ph) := by
    unfold qroamSelectSwap
    dsimp only [prep, ph, stage1, stage2, copy0, stage2Inv, rSel, rIdxHi, rPhLo, rPhHi, rOH, rAncPh, anc0, lenPh]
    congr 1; congr 1
    exact Subsingleton.elim _ _
  refine qroamSelectSwap_unify_cleanSim v hru hfit ctrl rIdx rOut rBank rAncHi len hlen hbound
    hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc tbl prep ph hdef
    ?_ ?_ ?_
  · let rSel := qSliceReg rIdx 0 r (by omega)
    let rIdxHi := qSliceReg rIdx r (ru + bPh) (by omega)
    let anc0 := rAncHi ⟨0, by omega⟩
    let k := 1 + ((r + (ru + bPh)) + w)
    let t := 2 ^ r * w
    let bankTbl := packBankTbl r w tbl
    have hc_ih : (QRegister.singleton ctrl).DisjointWires rIdxHi := by
      rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + j.val, by omega⟩
    have hih_b : rIdxHi.DisjointWires rBank := by
      rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ j
    have hih_a : rIdxHi.DisjointWires rAncHi := by
      rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + i.val, by omega⟩ j
    have hs_b : rSel.DisjointWires rBank := by
      rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨0 + i.val, by omega⟩ j
    have ha0_s : (QRegister.singleton anc0).DisjointWires rSel := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact (hi_anc.ne ⟨0 + j.val, by omega⟩ ⟨0, by omega⟩).symm
    have ha0_b : (QRegister.singleton anc0).DisjointWires rBank := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact (hb_anc.ne j ⟨0, by omega⟩).symm
    have h_ka_b : (rKeep.concat rBank h_kb).DisjointWires rAncHi :=
      disjoint_concat_left h_kb h_ka hb_anc
    let rEmb1 := qroamEmb1 r ru bPh w
    have hEmb1_0 : rEmb1 (Fin.castAdd ((ru + bPh) + t) (0 : Fin 1)) = Fin.castAdd t 0 := by
      show (if h0 : (Fin.castAdd ((ru + bPh) + t) (0 : Fin 1)).val = 0 then Fin.castAdd t (0 : Fin k)
        else if h1 : (Fin.castAdd ((ru + bPh) + t) (0 : Fin 1)).val < 1 + (ru + bPh) then
          Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨r + ((Fin.castAdd ((ru + bPh) + t) (0 : Fin 1)).val - 1), by omega⟩))
        else Fin.natAdd k ⟨(Fin.castAdd ((ru + bPh) + t) (0 : Fin 1)).val - (1 + (ru + bPh)), by omega⟩) = Fin.castAdd t 0
      rw [dif_pos (by simp [Fin.val_castAdd])]
    have hEmb1_mid : ∀ (x : Fin (1 + ((ru + bPh) + t))) (h0 : x.val ≠ 0) (h1 : x.val < 1 + (ru + bPh)),
        rEmb1 x = Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨r + (x.val - 1), by omega⟩)) :=
      fun x h0 h1 ↦ by
        change (if h0' : x.val = 0 then _ else if h1' : x.val < 1 + (ru + bPh) then _ else _) = _
        rw [dif_neg h0, dif_pos h1]
    have hEmb1_ge : ∀ (x : Fin (1 + ((ru + bPh) + t))) (h0 : x.val ≠ 0) (h1 : ¬x.val < 1 + (ru + bPh)),
        rEmb1 x = Fin.natAdd k ⟨x.val - (1 + (ru + bPh)), by have := x.isLt; omega⟩ :=
      fun x h0 h1 ↦ by
        change (if h0' : x.val = 0 then _ else if h1' : x.val < 1 + (ru + bPh) then _ else _) = _
        rw [dif_neg h0, dif_neg h1]
    have hcomp1 : ∀ idx,
        ((QRegister.singleton ctrl).concat (rIdxHi.concat rBank hih_b)
          (disjoint_concat_right hih_b hc_ih hc_bank)) idx =
        (rKeep.concat rBank h_kb) (rEmb1 idx) := fun idx ↦ by
      by_cases h0 : idx.val = 0
      · have hi : idx = Fin.castAdd ((ru + bPh) + t) (0 : Fin 1) := Fin.ext (by simp [h0])
        conv_lhs => rw [hi]
        conv_rhs => rw [hi, hEmb1_0]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left,
          show (0 : Fin k) = Fin.castAdd _ (0 : Fin 1) from rfl, QRegister.concat_apply_left]
      · by_cases h1 : idx.val < 1 + (ru + bPh)
        · have hi : idx = Fin.natAdd 1 (Fin.castAdd t ⟨idx.val - 1, by omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
          conv_rhs => rw [hEmb1_mid idx h0 h1]
          conv_lhs => rw [hi]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left,
            QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]
          exact congrArg rIdx.wires (Fin.ext (by dsimp only))
        · have hi : idx = Fin.natAdd 1 (Fin.natAdd (ru + bPh) ⟨idx.val - (1 + (ru + bPh)), by have := idx.isLt; omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          conv_rhs => rw [hEmb1_ge idx h0 h1]
          conv_lhs => rw [hi]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hs1 := CleanSim.ofSubTarget rEmb1 hcomp1
      (unaryIterQROM_cleanSim (Var := Var) v rBank (ru + bPh) ctrl rIdxHi rAncHi 0 len hlen hbound
        hc_ih hc_anc hih_a hc_bank hih_b hb_anc.symm bankTbl)
    let rEmb2 := qroamEmb2 r ru bPh w
    have hEmb2_lt : ∀ (x : Fin (r + t)) (hx : x.val < r),
        rEmb2 x = Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨x.val, by omega⟩)) := fun x hx ↦ by
      change (if h : x.val < r then Fin.castAdd t (Fin.natAdd 1 (Fin.castAdd w ⟨x.val, by omega⟩)) else _) = _
      rw [dif_pos hx]
    have hEmb2_ge : ∀ (x : Fin (r + t)) (hx : ¬x.val < r),
        rEmb2 x = Fin.natAdd k ⟨x.val - r, by have := x.isLt; omega⟩ := fun x hx ↦ by
      change (if h : x.val < r then _ else Fin.natAdd k ⟨x.val - r, by have := x.isLt; omega⟩) = _
      rw [dif_neg hx]
    have hcomp2 : ∀ idx, (rSel.concat rBank hs_b) idx = (rKeep.concat rBank h_kb) (rEmb2 idx) := fun idx ↦ by
      by_cases h : idx.val < r
      · have hi : idx = Fin.castAdd t ⟨idx.val, h⟩ := Fin.ext rfl
        conv_rhs => rw [hEmb2_lt idx h]
        conv_lhs => rw [hi]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_left, QRegister.concat_apply_right,
          QRegister.concat_apply_left]
        exact congrArg rIdx.wires (Fin.ext (by dsimp only; omega))
      · have hi : idx = Fin.natAdd r ⟨idx.val - r, by have := idx.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        conv_rhs => rw [hEmb2_ge idx h]
        conv_lhs => rw [hi]
        rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hs2 := CleanSim.ofSubTarget rEmb2 hcomp2
      (CleanSim.ofSubScratch (rTarget := rSel.concat rBank hs_b)
        (rSmall := QRegister.singleton anc0) (rPool := rAncHi)
        (disjoint_concat_left hs_b (by rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨0 + i.val, by omega⟩ j) hb_anc)
        (fun i ↦ ⟨⟨0, by omega⟩, by cases Subsingleton.elim i 0; rfl⟩)
        (cswapSelectTree_cleanSim (Var := Var) v anc0 r rSel rBank hs_b ha0_s ha0_b))
    have hs2Inv := CleanSim.ofSubTarget rEmb2 hcomp2
      (CleanSim.ofSubScratch (rTarget := rSel.concat rBank hs_b)
        (rSmall := QRegister.singleton anc0) (rPool := rAncHi)
        (disjoint_concat_left hs_b (by rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨0 + i.val, by omega⟩ j) hb_anc)
        (fun i ↦ ⟨⟨0, by omega⟩, by cases Subsingleton.elim i 0; rfl⟩)
        (cswapSelectTreeInv_cleanSim (Var := Var) v anc0 r rSel rBank hs_b ha0_s ha0_b))
    have hcopy_cs := qroamSelectSwap_copy0_cs (Var := Var) ctrl rIdx rOut rBank rAncHi
      hc_idx hc_out hc_bank hc_anc hi_out hi_bank hi_anc ho_bank ho_anc hb_anc
    have hprep_seq := CleanSim.seq h_ka_b hs1
      (CleanSim.seq h_ka_b hs2 (CleanSim.seq h_ka_b hcopy_cs hs2Inv))
    have hU_prep := qroamSelectSwap_prep_unitary r ru bPh w len bankTbl rEmb1
      hEmb1_0
      (fun i ↦ (hEmb1_mid _ (by simp [Fin.val_natAdd]) (by simp [Fin.val_natAdd, Fin.val_castAdd])).trans
        (congrArg (Fin.castAdd t) (congrArg (Fin.natAdd 1) (congrArg (Fin.castAdd w)
          (Fin.ext (by dsimp only [Fin.val_natAdd, Fin.val_castAdd]; omega))))))
      (fun j ↦ (hEmb1_ge _ (by simp [Fin.val_natAdd]) (by simp [Fin.val_natAdd])).trans
        (congrArg (Fin.natAdd k) (Fin.ext (by dsimp only [Fin.val_natAdd]; omega))))
      rEmb2
      (fun i ↦ hEmb2_lt _ i.isLt)
      (fun j ↦ (hEmb2_ge _ (by simp [Fin.val_natAdd])).trans
        (congrArg (Fin.natAdd k) (Fin.ext (by dsimp only [Fin.val_natAdd]; omega))))
    intro rKeep' h_kb' Θ hΘ; have h := hprep_seq Θ hΘ
    rw [mul_assoc, mul_assoc] at h
    rwa [hU_prep] at h
  · intro m _ Θ hΘ
    exact phaseOracleN_storeIndep v hru ctrl _ _ _ _ 0 _ _ _ _ _ _ _ _ Θ hΘ
  · intro m _
    let rPhLo := qSliceReg rIdx r ru (by omega)
    let rPhHi := qSliceReg rIdx (r + ru) bPh (by omega)
    let rOH := prefixReg rBank (2 ^ ru) hfit
    let rAncPh := suffixReg rAncHi ru bPh (by omega)
    let lenPh := (len + 2 ^ ru - 1) / 2 ^ ru
    let k := 1 + ((r + (ru + bPh)) + w)
    let t := 2 ^ r * w
    have hboundPh : lenPh ≤ 2 ^ bPh := by
      have hpos : 0 < 2 ^ ru := Nat.two_pow_pos ru
      have h1 : len + 2 ^ ru - 1 < 2 ^ ru * (2 ^ bPh + 1) := by
        rw [mul_add, mul_one, mul_comm (2 ^ ru), ← pow_add, add_comm bPh ru]; omega
      have := Nat.div_lt_of_lt_mul h1; omega
    have hlenPh : 0 < lenPh := Nat.div_pos (by have := Nat.two_pow_pos ru; omega) (Nat.two_pow_pos ru)
    have hpl_oh : rPhLo.DisjointWires rOH := by
      rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ ⟨j.val, by omega⟩
    have hc_ph : (QRegister.singleton ctrl).DisjointWires rPhHi := by
      rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + ru + j.val, by omega⟩
    have hc_ap : (QRegister.singleton ctrl).DisjointWires rAncPh := by
      rw [QRegister.disjoint_iff]; intro i j; exact hc_anc.ne i ⟨ru + j.val, by omega⟩
    have hph_ap : rPhHi.DisjointWires rAncPh := by
      rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + ru + i.val, by omega⟩ ⟨ru + j.val, by omega⟩
    have hi_sel : rPhHi.DisjointWires rPhLo := by
      rw [QRegister.disjoint_iff]; intro i j
      exact rIdx.wires.injective.ne (by intro h; have hv := congrArg Fin.val h; have := j.isLt; dsimp at hv; omega)
    have hi_oh : rPhHi.DisjointWires rOH := by
      rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + ru + i.val, by omega⟩ ⟨j.val, by omega⟩
    have ha_sel : rAncPh.DisjointWires rPhLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hi_anc.ne ⟨r + j.val, by omega⟩ ⟨ru + i.val, by omega⟩).symm
    have ha_oh : rAncPh.DisjointWires rOH := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hb_anc.ne ⟨j.val, by omega⟩ ⟨ru + i.val, by omega⟩).symm
    have hpo := phaseOracleN_cleanSim (Var := Var) v hru ctrl rPhLo rOH rPhHi rAncPh 0 lenPh hlenPh hboundPh
      hpl_oh hc_ph hc_ap hph_ap
      (by rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + j.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro i j; exact hc_bank.ne i ⟨j.val, by omega⟩)
      hi_sel hi_oh ha_sel ha_oh
      (qroamPhaseTbl r w ru len tbl m)
    let rEmbP := qroamEmbP r ru bPh w
    have hcompP : ∀ idx,
        (((QRegister.singleton ctrl).concat rPhHi hc_ph).concat rPhLo
          (disjoint_concat_left hc_ph (by rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + j.val, by omega⟩) hi_sel)) idx =
        rKeep (rEmbP idx) := fun idx ↦ by
      by_cases h0 : idx.val = 0
      · have hi : idx = Fin.castAdd ru (Fin.castAdd bPh (0 : Fin 1)) := Fin.ext (by simp [h0])
        rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_left]
        change ctrl = rKeep 0; rw [show (0 : Fin k) = Fin.castAdd _ (0 : Fin 1) from rfl, QRegister.concat_apply_left]; rfl
      · by_cases h1 : idx.val < 1 + bPh
        · have hi : idx = Fin.castAdd ru (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩) :=
            Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
          rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_right]
          have hval : rEmbP (Fin.castAdd ru (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩)) =
              Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + (idx.val - 1), by omega⟩) := by
            dsimp only [rEmbP, qroamEmbP]
            change (if h0' : (Fin.castAdd ru (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩)).val = 0 then _
              else if h1' : (Fin.castAdd ru (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩)).val < 1 + bPh then _
              else _) = _
            rw [dif_neg (by dsimp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
              dif_pos (by dsimp only [Fin.val_castAdd, Fin.val_natAdd]; omega)]
            exact congrArg (Fin.natAdd 1) (congrArg (Fin.castAdd w)
              (Fin.ext (by dsimp only [Fin.val_castAdd, Fin.val_natAdd]; omega)))
          rw [hval, QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl
        · have hi : idx = Fin.natAdd (1 + bPh) ⟨idx.val - (1 + bPh), by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          rw [hi, QRegister.concat_apply_right]
          have hval : rEmbP (Fin.natAdd (1 + bPh) ⟨idx.val - (1 + bPh), by have := idx.isLt; omega⟩) =
              Fin.natAdd 1 (Fin.castAdd w ⟨r + (idx.val - (1 + bPh)), by omega⟩) := by
            dsimp only [rEmbP, qroamEmbP]
            change (if h0' : (Fin.natAdd (1 + bPh) ⟨idx.val - (1 + bPh), by have := idx.isLt; omega⟩).val = 0 then _
              else if h1' : (Fin.natAdd (1 + bPh) ⟨idx.val - (1 + bPh), by have := idx.isLt; omega⟩).val < 1 + bPh then _
              else _) = _
            rw [dif_neg (by dsimp only [Fin.val_natAdd]; omega),
              dif_neg (by dsimp only [Fin.val_natAdd]; omega)]
            exact congrArg (Fin.natAdd 1) (congrArg (Fin.castAdd w)
              (Fin.ext (by dsimp only [Fin.val_natAdd]; omega)))
          rw [hval, QRegister.concat_apply_right, QRegister.concat_apply_left]; rfl
    let rTargP := ((QRegister.singleton ctrl).concat rPhHi hc_ph).concat rPhLo
      (disjoint_concat_left hc_ph (by rw [QRegister.disjoint_iff]; intro i j; exact hc_idx.ne i ⟨r + j.val, by omega⟩) hi_sel)
    have htp_pool : rTargP.DisjointWires (rBank.concat rAncHi hb_anc) :=
      disjoint_concat_right hb_anc
        (disjoint_concat_left _
          (disjoint_concat_left hc_ph hc_bank (by rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + ru + i.val, by omega⟩ j))
          (by rw [QRegister.disjoint_iff]; intro i j; exact hi_bank.ne ⟨r + i.val, by omega⟩ j))
        (disjoint_concat_left _
          (disjoint_concat_left hc_ph hc_anc (by rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + ru + i.val, by omega⟩ j))
          (by rw [QRegister.disjoint_iff]; intro i j; exact hi_anc.ne ⟨r + i.val, by omega⟩ j))
    have hpo_lift := CleanSim.ofSubTarget rEmbP hcompP
      (CleanSim.ofSubScratch (rTarget := rTargP) (rSmall := rOH.concat rAncPh ha_oh.symm)
        (rPool := rBank.concat rAncHi hb_anc) htp_pool
        (fun idx ↦ by
          by_cases h : idx.val < 2 ^ ru
          · refine ⟨Fin.castAdd (ru + bPh) ⟨idx.val, by omega⟩, ?_⟩
            have hi : idx = Fin.castAdd bPh ⟨idx.val, h⟩ := Fin.ext rfl
            calc (rOH.concat rAncPh ha_oh.symm) idx
                = (rOH.concat rAncPh ha_oh.symm) (Fin.castAdd bPh ⟨idx.val, h⟩) := congrArg _ hi
              _ = rOH ⟨idx.val, h⟩ := QRegister.concat_apply_left ..
              _ = rBank ⟨idx.val, by omega⟩ := rfl
              _ = (rBank.concat rAncHi hb_anc) (Fin.castAdd (ru + bPh) ⟨idx.val, by omega⟩) :=
                  (QRegister.concat_apply_left rBank rAncHi hb_anc ⟨idx.val, by omega⟩).symm
          · refine ⟨Fin.natAdd t ⟨ru + (idx.val - 2 ^ ru), by have := idx.isLt; omega⟩, ?_⟩
            have hi : idx = Fin.natAdd (2 ^ ru) ⟨idx.val - 2 ^ ru, by have := idx.isLt; omega⟩ :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            calc (rOH.concat rAncPh ha_oh.symm) idx
                = (rOH.concat rAncPh ha_oh.symm) (Fin.natAdd (2 ^ ru) ⟨idx.val - 2 ^ ru, by have := idx.isLt; omega⟩) := congrArg _ hi
              _ = rAncPh ⟨idx.val - 2 ^ ru, by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
              _ = rAncHi ⟨ru + (idx.val - 2 ^ ru), by have := idx.isLt; omega⟩ := rfl
              _ = (rBank.concat rAncHi hb_anc) (Fin.natAdd t ⟨ru + (idx.val - 2 ^ ru), by have := idx.isLt; omega⟩) :=
                  (QRegister.concat_apply_right rBank rAncHi hb_anc ⟨ru + (idx.val - 2 ^ ru), by have := idx.isLt; omega⟩).symm)
        hpo)
    have hpo_U := qroamSelectSwap_phase_eq r ru bPh w len tbl m hlen hbound rEmbP
      (by
        dsimp only [rEmbP, qroamEmbP]
        change (if h0 : (Fin.castAdd ru (Fin.castAdd bPh (0 : Fin 1))).val = 0 then (0 : Fin (1 + (r + (ru + bPh) + w)))
          else if h1 : (Fin.castAdd ru (Fin.castAdd bPh (0 : Fin 1))).val < 1 + bPh then
            Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + ((Fin.castAdd ru (Fin.castAdd bPh (0 : Fin 1))).val - 1), by omega⟩)
          else Fin.natAdd 1 (Fin.castAdd w ⟨r + ((Fin.castAdd ru (Fin.castAdd bPh (0 : Fin 1))).val - (1 + bPh)), by omega⟩)) = 0
        rw [dif_pos (by simp [Fin.val_castAdd])])
      (fun i ↦ by
        dsimp only [rEmbP, qroamEmbP]
        change (if h0 : (Fin.castAdd ru (Fin.natAdd 1 i)).val = 0 then (0 : Fin (1 + (r + (ru + bPh) + w)))
          else if h1 : (Fin.castAdd ru (Fin.natAdd 1 i)).val < 1 + bPh then
            Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + ((Fin.castAdd ru (Fin.natAdd 1 i)).val - 1), by omega⟩)
          else Fin.natAdd 1 (Fin.castAdd w ⟨r + ((Fin.castAdd ru (Fin.natAdd 1 i)).val - (1 + bPh)), by omega⟩)) = _
        rw [dif_neg (by simp [Fin.val_castAdd, Fin.val_natAdd]),
          dif_pos (by simp [Fin.val_castAdd, Fin.val_natAdd])]
        exact congrArg (Fin.natAdd 1) (congrArg (Fin.castAdd w)
          (Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd]))))
      (fun i ↦ by
        dsimp only [rEmbP, qroamEmbP]
        change (if h0 : (Fin.natAdd (1 + bPh) i).val = 0 then (0 : Fin (1 + (r + (ru + bPh) + w)))
          else if h1 : (Fin.natAdd (1 + bPh) i).val < 1 + bPh then
            Fin.natAdd 1 (Fin.castAdd w ⟨r + ru + ((Fin.natAdd (1 + bPh) i).val - 1), by omega⟩)
          else Fin.natAdd 1 (Fin.castAdd w ⟨r + ((Fin.natAdd (1 + bPh) i).val - (1 + bPh)), by omega⟩)) = _
        rw [dif_neg (by simp [Fin.val_natAdd]), dif_neg (by simp [Fin.val_natAdd])]
        exact congrArg (Fin.natAdd 1) (congrArg (Fin.castAdd w)
          (Fin.ext (by simp [Fin.val_natAdd]))))
    intro rKeep' fTrash' Θ hΘ; have hs := hpo_lift Θ hΘ; rwa [hpo_U] at hs

end QuantumComputation.THC
