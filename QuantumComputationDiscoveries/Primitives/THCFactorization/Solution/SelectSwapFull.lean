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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSelectSwapDone

/-!
# Zero-`sorry` `cswapSelectTree_cleanSim`

Completes the exact `CleanSim` proof for `cswapSelectTree` (`4 * (2^r - 1) * w` `T`,
`0` `TOFF`, `1` clean ancilla): realizes `bitPermUnitary (selectSwapBitPerm r w)` on
`rSel ⊕ rBank`, leaving `rSel` intact and routing slot `bitsVal rSel` into slot `0`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-- Exact `CleanSim` for `cswapSelectTree`: realizes `bitPermUnitary (selectSwapBitPerm r w)`
on `rSel ⊕ rBank` with `1` clean ancilla (`4 * (2^r - 1) * w` `T`, `0` `TOFF`). -/
theorem cswapSelectTree_cleanSim {Var : Type} [DecidableEq Var] {w n : ℕ} (v : Var)
    (anc : Wire n) :
    ∀ (r : ℕ) (rSel : QRegister r n) (rBank : QRegister (2 ^ r * w) n)
      (hsb : rSel.DisjointWires rBank)
      (has : (QRegister.singleton anc).DisjointWires rSel)
      (hab : (QRegister.singleton anc).DisjointWires rBank),
      CleanSim (rSel.concat rBank hsb) (QRegister.singleton anc)
        (bitPermUnitary (selectSwapBitPerm r w))
        (cswapSelectTree (Var := Var) (w := w) v anc r rSel rBank hsb has hab)
  | 0, rSel, rBank, hsb, has, hab => by
    have hdisj : (rSel.concat rBank hsb).DisjointWires (QRegister.singleton anc) :=
      disjoint_concat_left hsb has.symm hab.symm
    have hU : bitPermUnitary (selectSwapBitPerm 0 w) = 1 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL := embedUnitary_bitPermUnitary_mulVec_ket (QRegister.whole (0 + 2 ^ 0 * w))
        (selectSwapBitPerm 0 w) γ
      rw [QRegister.whole_embedUnitary] at hL
      change (bitPermUnitary (selectSwapBitPerm 0 w)).1 *ᵥ ket γ =
        (1 : Operator (2 ^ (0 + 2 ^ 0 * w))) *ᵥ ket γ
      rw [hL, Matrix.one_mulVec]
      congr 1; funext idx
      have hr : writeReg γ (QRegister.whole (0 + 2 ^ 0 * w))
          (selectSwapBitPerm 0 w fun i ↦ γ ((QRegister.whole (0 + 2 ^ 0 * w)) i)) idx =
          selectSwapBitPerm 0 w γ idx := writeReg_apply_reg γ _ _ idx
      rw [hr]; dsimp only [selectSwapBitPerm, Equiv.coe_fn_mk]
      have h0 : ¬(idx.val < 0) := Nat.not_lt_zero _
      rw [dif_neg h0]
      by_cases hw : w = 0
      · rw [dif_pos hw]
      · rw [dif_neg hw]
        have hpos : 0 < w := Nat.pos_of_ne_zero hw
        have hlt : idx.val < w := by have := idx.isLt; simp at this; exact this
        have hdiv : (idx.val - 0) / w = 0 := by simp [Nat.div_eq_of_lt hlt]
        have hmod : (idx.val - 0) % w = idx.val := by simp [Nat.mod_eq_of_lt hlt]
        show γ ⟨0 + (selectSwapPerm 0 _ ((idx.val - 0) / w) * w + (idx.val - 0) % w), _⟩ = γ idx
        congr 1; apply Fin.ext; dsimp only; rw [hdiv, hmod]; simp [selectSwapPerm]
    rw [hU]
    simpa [cswapSelectTree] using CleanSim.ofCircuit_eq (Var := Var)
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
    have hrec := cswapSelectTree_cleanSim (Var := Var) v anc r rLo rBankLo hlo_sb hlo_as hlo_ab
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
      intro idx
      by_cases h1 : idx.val < r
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
        rw [he, QRegister.concat_apply_right]
        exact (congrArg (rLo.concat rBankLo hlo_sb).wires hi).trans (QRegister.concat_apply_right ..)
    have hrec_lift := CleanSim.ofSubTarget rEmbLo hcompLo hrec
    have hseq := CleanSim.seq hdisj hlayer hrec_lift
    have hU_eq : rEmbLo.embedUnitary (bitPermUnitary (selectSwapBitPerm r w)) *
        bitPermUnitary (cswapLayerPerm r w half le_rfl) =
        bitPermUnitary (selectSwapBitPerm (r + 1) w) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL1 := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (cswapLayerPerm r w half le_rfl) γ
      have hR := embedUnitary_bitPermUnitary_mulVec_ket
        (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) (selectSwapBitPerm (r + 1) w) γ
      rw [QRegister.whole_embedUnitary] at hL1 hR
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hL1,
        embedUnitary_bitPermUnitary_mulVec_ket rEmbLo (selectSwapBitPerm r w) _, hR]
      have hw1 : writeReg γ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
          (cswapLayerPerm r w half le_rfl fun i ↦ γ ((QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) i)) =
          cswapLayerPerm r w half le_rfl γ := funext fun q ↦ writeReg_apply_reg γ _ _ q
      have hw2 : writeReg γ (QRegister.whole ((r + 1) + 2 ^ (r + 1) * w))
          (selectSwapBitPerm (r + 1) w fun i ↦ γ ((QRegister.whole ((r + 1) + 2 ^ (r + 1) * w)) i)) =
          selectSwapBitPerm (r + 1) w γ := funext fun q ↦ writeReg_apply_reg γ _ _ q
      rw [hw1, hw2]
      have heLo : ∀ i : Fin r, rEmbLo (Fin.castAdd (half * w) i) =
          Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩ := fun i ↦ by
        change (if h' : i.val < r then _ else _) = _; rw [dif_pos i.isLt]
        exact Fin.ext rfl
      have heB : ∀ (k : ℕ) (hk : k < half * w), rEmbLo (Fin.natAdd r ⟨k, hk⟩) =
          Fin.natAdd (r + 1) ⟨k, Nat.lt_of_lt_of_le hk hhalf_le⟩ := fun k hk ↦ by
        change (if h' : r + k < r then _ else _) = _; rw [dif_neg (by omega)]
        congr 1; exact Fin.ext (by simp [Fin.val_natAdd])
      have hsel_pres : ∀ i : Fin r,
          cswapLayerPerm r w half le_rfl γ (rEmbLo (Fin.castAdd (half * w) i)) =
          γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩) := fun i ↦ by
        rw [heLo i]; dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
        rw [dif_pos (by show i.val < r + 1; omega)]
      have haux : ∀ (k : ℕ) (f : BitAssignment (k + 1)),
          bitsVal f = bitsVal (fun i : Fin k ↦ f i.castSucc) + 2 ^ k * (f (Fin.last k)).val := by
        intro k; induction k with
        | zero => intro f; rw [bitsVal_succ f]; simp [bitsVal, Fin.last]
        | succ k ih =>
          intro f; rw [bitsVal_succ f, ih (fun i ↦ f i.succ)]
          have hlo := bitsVal_succ (fun i : Fin (k + 1) ↦ f i.castSucc)
          rw [hlo, pow_succ]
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
      congr 1; funext idx
      by_cases h1 : idx.val < r + 1
      · by_cases hlt_r : idx.val < r
        · have hidx : idx = rEmbLo (Fin.castAdd (half * w) ⟨idx.val, hlt_r⟩) := by
            rw [heLo]; rfl
          rw [hidx, writeReg_apply_reg]
          change (selectSwapBitPerm r w _ (Fin.castAdd (half * w) ⟨idx.val, hlt_r⟩)) = _
          dsimp only [selectSwapBitPerm, Equiv.coe_fn_mk]
          rw [dif_pos (by simp [Fin.val_castAdd]; exact hlt_r),
            dif_pos (by rw [heLo]; simp [Fin.val_castAdd]; omega)]
          exact (hsel_pres ⟨idx.val, hlt_r⟩).trans (congrArg γ (heLo ⟨idx.val, hlt_r⟩).symm)
        · have hnot : idx ∉ Set.range rEmbLo.wires := by
            rintro ⟨i, hi⟩
            by_cases hi1 : i.val < r
            · have : i = Fin.castAdd (half * w) ⟨i.val, hi1⟩ := Fin.ext rfl
              rw [this, heLo] at hi
              have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; omega
            · have : i = Fin.natAdd r ⟨i.val - r, by have := i.isLt; omega⟩ :=
                Fin.ext (by simp [Fin.val_natAdd]; omega)
              rw [this, heB] at hi
              have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv; omega
          rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
          dsimp only [cswapLayerPerm, selectSwapBitPerm, Equiv.coe_fn_mk]
          rw [dif_pos h1, dif_pos h1]
      · by_cases hw : w = 0
        · exfalso; have hi := idx.isLt; have : r + 1 + 2 ^ (r + 1) * w = r + 1 := by simp [hw]
          omega
        · have hpos : 0 < w := Nat.pos_of_ne_zero hw
          set slot := (idx.val - (r + 1)) / w
          set bit := (idx.val - (r + 1)) % w
          have hbit : bit < w := Nat.mod_lt _ hpos
          have hslot_lt : slot < 2 ^ (r + 1) := by
            have := idx.isLt; exact (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
          have hdm := Nat.div_add_mod (idx.val - (r + 1)) w
          rw [mul_comm w, show (idx.val - (r + 1)) / w = slot from rfl,
            show (idx.val - (r + 1)) % w = bit from rfl] at hdm
          by_cases hslot_lo : slot < half
          · have hk : slot * w + bit < half * w := slotBit_lt hslot_lo hbit
            have hidx : idx = rEmbLo (Fin.natAdd r ⟨slot * w + bit, hk⟩) := by
              rw [heB]; exact Fin.ext (by simp [Fin.val_natAdd]; omega)
            rw [hidx, writeReg_apply_reg]
            dsimp only [selectSwapBitPerm, Equiv.coe_fn_mk]
            rw [dif_neg (by simp [Fin.val_natAdd]), dif_neg hw,
              dif_neg (by rw [heB]; simp [Fin.val_natAdd]; omega), dif_neg hw]
            have hbv_eq : bitsVal (fun i : Fin r ↦
                cswapLayerPerm r w half le_rfl γ (rEmbLo (Fin.castAdd (half * w) i))) =
                bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)) :=
              congrArg bitsVal (funext hsel_pres)
            have hstep_bv : cswapLayerPerm r w half le_rfl γ
                (rEmbLo ⟨r + (selectSwapPerm r
                  (bitsVal (fun i : Fin r ↦ cswapLayerPerm r w half le_rfl γ
                    (rEmbLo (Fin.castAdd (half * w) i))))
                  (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w) * w +
                  ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w), by
                    have hlt_s := selectSwapPerm_lt r
                      (bitsVal (fun i : Fin r ↦ cswapLayerPerm r w half le_rfl γ
                        (rEmbLo (Fin.castAdd (half * w) i))))
                      (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w)
                      (by
                        rw [show (Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r = slot * w + bit by
                          simp [Fin.val_natAdd],
                          show (slot * w + bit) / w = slot by
                            rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]]
                        exact hslot_lo)
                    have hlt_b : ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w < w :=
                      Nat.mod_lt _ hpos
                    exact Nat.add_lt_add_left (slotBit_lt hlt_s hlt_b) r⟩) =
                cswapLayerPerm r w half le_rfl γ
                (rEmbLo ⟨r + (selectSwapPerm r
                  (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)))
                  (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w) * w +
                  ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w), by
                    have hlt_s := selectSwapPerm_lt r
                      (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)))
                      (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w)
                      (by
                        rw [show (Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r = slot * w + bit by
                          simp [Fin.val_natAdd],
                          show (slot * w + bit) / w = slot by
                            rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]]
                        exact hslot_lo)
                    have hlt_b : ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w < w :=
                      Nat.mod_lt _ hpos
                    exact Nat.add_lt_add_left (slotBit_lt hlt_s hlt_b) r⟩) := by
              congr 1; congr 1; apply Fin.ext; dsimp only; rw [hbv_eq]
            refine hstep_bv.trans ?_
            have hd_in : (r + (slot * w + bit) - r) / w = slot := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                Nat.div_eq_of_lt hbit, zero_add]
            have hm_in : (r + (slot * w + bit) - r) % w = bit := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hbit]
            have hd_out : (r + 1 + (slot * w + bit) - (r + 1)) / w = slot := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                Nat.div_eq_of_lt hbit, zero_add]
            have hm_out : (r + 1 + (slot * w + bit) - (r + 1)) % w = bit := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hbit]
            set selFull := bitsVal (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i))
            have hsrc_lt : selectSwapPerm r (selFull % half) slot < half :=
              selectSwapPerm_lt r (selFull % half) slot hslot_lo
            have harg_eq :
                cswapLayerPerm r w half le_rfl γ
                  (rEmbLo ⟨r + (selectSwapPerm r
                    (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)))
                    (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w) * w +
                    ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w), by
                      have hlt_s := selectSwapPerm_lt r
                        (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)))
                        (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w)
                        (by
                          rw [show (Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r = slot * w + bit by
                            simp [Fin.val_natAdd],
                            show (slot * w + bit) / w = slot by
                              rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]]
                          exact hslot_lo)
                      have hlt_b : ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w < w :=
                        Nat.mod_lt _ hpos
                      exact Nat.add_lt_add_left (slotBit_lt hlt_s hlt_b) r⟩) =
                cswapLayerPerm r w half le_rfl γ
                  (rEmbLo (Fin.natAdd r ⟨selectSwapPerm r (selFull % half) slot * w + bit,
                    slotBit_lt hsrc_lt hbit⟩)) := by
              have hfin : (⟨r + (selectSwapPerm r
                  (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)))
                  (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w) * w +
                  ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w), by
                    have hlt_s := selectSwapPerm_lt r
                      (bitsVal (fun i : Fin r ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) ⟨i.val, by omega⟩)))
                      (((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w)
                      (by
                        rw [show (Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r = slot * w + bit by
                          simp [Fin.val_natAdd],
                          show (slot * w + bit) / w = slot by
                            rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]]
                        exact hslot_lo)
                    have hlt_b : ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w < w :=
                      Nat.mod_lt _ hpos
                    exact Nat.add_lt_add_left (slotBit_lt hlt_s hlt_b) r⟩ : Fin (r + half * w)) =
                Fin.natAdd r ⟨selectSwapPerm r (selFull % half) slot * w + bit, slotBit_lt hsrc_lt hbit⟩ := by
                apply Fin.ext
                have hdiv_r : ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) / w = slot := by
                  rw [show (Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r = slot * w + bit by
                    simp [Fin.val_natAdd], add_comm, Nat.add_mul_div_right _ _ hpos,
                    Nat.div_eq_of_lt hbit, zero_add]
                have hmod_r : ((Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r) % w = bit := by
                  rw [show (Fin.natAdd r (⟨slot * w + bit, hk⟩ : Fin (half * w))).val - r = slot * w + bit by
                    simp [Fin.val_natAdd], add_comm, Nat.add_mul_mod_self_right,
                    Nat.mod_eq_of_lt hbit]
                show r + (selectSwapPerm r _ _ * w + _) = r + (selectSwapPerm r (selFull % half) slot * w + bit)
                rw [hdiv_r, hmod_r, hbv_lo]
              rw [hfin]
            refine harg_eq.trans ?_
            rw [heB (selectSwapPerm r (selFull % half) slot * w + bit) (slotBit_lt hsrc_lt hbit)]
            dsimp only [cswapLayerPerm, Equiv.coe_fn_mk]
            rw [dif_neg (by simp [Fin.val_natAdd]; omega), dif_neg hw]
            have hd_s : (r + 1 + (selectSwapPerm r (selFull % half) slot * w + bit) - (r + 1)) / w =
                selectSwapPerm r (selFull % half) slot := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_div_right _ _ hpos,
                Nat.div_eq_of_lt hbit, zero_add]
            have hm_s : (r + 1 + (selectSwapPerm r (selFull % half) slot * w + bit) - (r + 1)) % w = bit := by
              rw [Nat.add_sub_cancel_left, add_comm, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hbit]
            have hidx_div : (idx.val - (r + 1)) / w = slot := rfl
            have hidx_mod : (idx.val - (r + 1)) % w = bit := rfl
            by_cases hm_bit : selFull / half % 2 = 1
            · rw [dif_pos (by show γ ⟨r, by omega⟩ = 1; exact hmsb_val.mp hm_bit),
                dif_pos (by simp only [Fin.val_natAdd, hd_s]; exact hsrc_lt)]
              congr 1; apply Fin.ext
              simp only [Fin.val_natAdd, hd_s, hm_s]
              have hd_emb : (rEmbLo.wires (Fin.natAdd r ⟨slot * w + bit, hk⟩)).val - (r + 1) = slot * w + bit := by
                rw [heB (slot * w + bit) hk]; simp [Fin.val_natAdd]
              have hs_eq : selectSwapPerm (r + 1) selFull slot = half + selectSwapPerm r (selFull % half) slot := by
                have hdef : selectSwapPerm (r + 1) selFull slot =
                    let afterRec := if slot < half then selectSwapPerm r (selFull % half) slot else slot
                    if selFull / half % 2 = 1 then
                      (if afterRec < half then afterRec + half else afterRec - half)
                    else afterRec := rfl
                rw [hdef]; dsimp only
                rw [if_pos hslot_lo, if_pos hm_bit, if_pos hsrc_lt, Nat.add_comm]
              have hd_slot : (slot * w + bit) / w = slot := by
                rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]
              have hm_bit_eq : (slot * w + bit) % w = bit := by
                rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbit]
              congr 1
              rw [show (bitsVal fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i)) = selFull from rfl]
              rw [hd_emb, hd_slot, hm_bit_eq, hs_eq]
            · rw [dif_neg (by show ¬(γ ⟨r, by omega⟩ = 1); exact mt hmsb_val.mpr hm_bit)]
              congr 1; apply Fin.ext
              simp only [Fin.val_natAdd]
              have hd_emb : (rEmbLo.wires (Fin.natAdd r ⟨slot * w + bit, hk⟩)).val - (r + 1) = slot * w + bit := by
                rw [heB (slot * w + bit) hk]; simp [Fin.val_natAdd]
              have hs_eq : selectSwapPerm (r + 1) selFull slot = selectSwapPerm r (selFull % half) slot := by
                have hdef : selectSwapPerm (r + 1) selFull slot =
                    let afterRec := if slot < half then selectSwapPerm r (selFull % half) slot else slot
                    if selFull / half % 2 = 1 then
                      (if afterRec < half then afterRec + half else afterRec - half)
                    else afterRec := rfl
                rw [hdef]; dsimp only
                rw [if_pos hslot_lo, if_neg hm_bit]
              have hd_slot : (slot * w + bit) / w = slot := by
                rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbit, zero_add]
              have hm_bit_eq : (slot * w + bit) % w = bit := by
                rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbit]
              congr 1
              rw [show (bitsVal fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i)) = selFull from rfl]
              rw [hd_emb, hd_slot, hm_bit_eq, hs_eq]
          · have hnot : idx ∉ Set.range rEmbLo.wires := by
              rintro ⟨i, hi⟩
              by_cases hi1 : i.val < r
              · have : i = Fin.castAdd (half * w) ⟨i.val, hi1⟩ := Fin.ext rfl
                rw [this, heLo] at hi
                have hv := congrArg Fin.val hi; simp [Fin.val_castAdd] at hv; omega
              · have : i = Fin.natAdd r ⟨i.val - r, by have := i.isLt; omega⟩ :=
                  Fin.ext (by simp [Fin.val_natAdd]; omega)
                rw [this, heB] at hi
                have hv := congrArg Fin.val hi; simp [Fin.val_natAdd] at hv
                have hlt_i : i.val - r < half * w := by have := i.isLt; omega
                have : (idx.val - (r + 1)) / w < half := by
                  rw [show idx.val - (r + 1) = i.val - r by omega]
                  exact (Nat.div_lt_iff_lt_mul hpos).2 hlt_i
                exact hslot_lo this
            rw [writeReg_apply_of_not_mem _ _ _ _ hnot]
            dsimp only [cswapLayerPerm, selectSwapBitPerm, Equiv.coe_fn_mk]
            rw [dif_neg h1, dif_neg hw, dif_neg h1, dif_neg hw]
            set selFull := bitsVal (fun i : Fin (r + 1) ↦ γ (Fin.castAdd (2 ^ (r + 1) * w) i))
            by_cases hm_bit : selFull / half % 2 = 1
            · rw [dif_pos (by show γ ⟨r, by omega⟩ = 1; exact hmsb_val.mp hm_bit), dif_neg hslot_lo,
                dif_pos ⟨by omega, by rw [hpow] at hslot_lt; omega⟩]
              congr 1; apply Fin.ext
              unfold selectSwapPerm; dsimp only
              rw [if_neg hslot_lo, if_pos hm_bit]
              change _ = r + 1 + ((if slot < half then slot + half else slot - half) * w + bit)
              rw [if_neg hslot_lo]
            · rw [dif_neg (by show ¬(γ ⟨r, by omega⟩ = 1); exact mt hmsb_val.mpr hm_bit)]
              congr 1; apply Fin.ext
              unfold selectSwapPerm; dsimp only
              rw [if_neg hslot_lo, if_neg hm_bit]
              change idx.val = r + 1 + (slot * w + bit)
              omega
    intro Θ hΘ
    rw [hU_eq] at hseq
    exact hseq Θ hΘ

end QuantumComputation.THC
