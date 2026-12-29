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
# Zero-`sorry` `oneHotBracketN_extra_diag_cleanSim` & `phaseOracleN_cleanSim`

Completes the exact QROAM Phase-Oracle stack with **`0` `sorry`**, **`0` `TOFF`**, and exact
`4 * (2^ru - 2 + (len - 1))` `T` count matching `Params.thcQROAMTCost`:
- `oneHotNestN_extra_diag_cleanSim`: diagonal `CleanSim` for `oneHotNestN` carrying an arbitrary
  passive spectator register `rExtra` on the left (`rExtra ⊕ rAddr ⊕ rOH`).
- `oneHotBracketN_extra_diag_cleanSim`: full induction on `b ≥ 1`, using `oneHotAssign_split`
  and `CleanSim.dropAnc`.
- `phaseOracleN` & `phaseOracleN_cleanSim`: composes `oneHotBracketN` directly with
  `QROAMSim.unaryIterCZ_cleanSim` targeting `rOH` (`ctrl` and `rHi` passed as `rExtra`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: `oneHotNestN_extra_diag_cleanSim` (with Left Spectator `rExtra`) -/

/-- Exact diagonal `CleanSim` for `oneHotNestN` carrying an arbitrary passive spectator register
`rExtra` on the left (`rExtra ⊕ rAddr ⊕ rOH`). -/
theorem oneHotNestN_extra_diag_cleanSim {Var : Type} [DecidableEq Var] {n mE mR : ℕ} (v : Var)
    (b : ℕ) (rExtra : QRegister mE n)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n) (rRest : QRegister mR n)
    (hdisj : rAddr.DisjointWires rOH)
    (h_ea : rExtra.DisjointWires rAddr)
    (h_eo : rExtra.DisjointWires rOH)
    (h_er : rExtra.DisjointWires rRest)
    (h_ar : rAddr.DisjointWires rRest)
    (h_or : rOH.DisjointWires rRest)
    (φ : BitAssignment (mE + ((b + 2) + 2 ^ (b + 2))) → ℂ)
    (hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1)
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rExtra.concat (rAddr.concat rOH hdisj) (disjoint_concat_right hdisj h_ea h_eo))
      rRest (signDiagUnitary φ hφ) body) :
    ∀ (m d : ℕ) (hmd : m + d = 2 ^ (b + 1)),
      have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
      let rOHPre := prefixReg rOH (2 ^ (b + 1) + m) (by omega)
      let rOHSuf := suffixReg rOH (2 ^ (b + 1) + m) d (by omega)
      let h_ap : rAddr.DisjointWires rOHPre := by
        rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
      let h_ep : rExtra.DisjointWires rOHPre := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨j.val, by omega⟩
      let h_sr : rOHSuf.DisjointWires rRest := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + m + i.val, by omega⟩ j
      let extFun (γ : BitAssignment (mE + ((b + 2) + (2 ^ (b + 1) + m)))) :
          BitAssignment (mE + ((b + 2) + 2 ^ (b + 2))) := fun idx ↦
        if h0 : idx.val < mE then γ (Fin.castAdd _ ⟨idx.val, h0⟩)
        else
          let tail := idx.val - mE
          if h1 : tail < b + 2 then γ (Fin.natAdd mE (Fin.castAdd _ ⟨tail, h1⟩))
          else
            let rVal := tail - (b + 2)
            let msb := γ (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩))
            if h2 : rVal < 2 ^ (b + 1) then
              let base := γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
              if m ≤ rVal then base + base * msb else base
            else if h3 : rVal < 2 ^ (b + 1) + m then
              γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, h3⟩))
            else
              γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msb
      CleanSim (rExtra.concat (rAddr.concat rOHPre h_ap) (disjoint_concat_right h_ap h_ea h_ep))
        (rOHSuf.concat rRest h_sr)
        (signDiagUnitary (fun γ ↦ φ (extFun γ)) (fun γ ↦ hφ _))
        (oneHotNestN v b rAddr rOH hdisj m d hmd body)
  | m, 0, hmd => by
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let rOHPre := prefixReg rOH (2 ^ (b + 1) + m) (by omega)
    let rOHSuf := suffixReg rOH (2 ^ (b + 1) + m) 0 (by omega)
    have h_ap : rAddr.DisjointWires rOHPre := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
    have h_ep : rExtra.DisjointWires rOHPre := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨j.val, by omega⟩
    have h_sr : rOHSuf.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + m + i.val, by omega⟩ j
    let rT := rExtra.concat (rAddr.concat rOHPre h_ap) (disjoint_concat_right h_ap h_ea h_ep)
    let rFull := rExtra.concat (rAddr.concat rOH hdisj) (disjoint_concat_right hdisj h_ea h_eo)
    have h_t_s : rT.DisjointWires rOHSuf :=
      disjoint_concat_left _
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨2 ^ (b + 1) + m + j.val, by omega⟩)
        (disjoint_concat_left h_ap
          (by rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨2 ^ (b + 1) + m + j.val, by omega⟩)
          (by rw [QRegister.disjoint_iff]; intro i j; exact rOH.wires.injective.ne (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)))
    have h_t_r : rT.DisjointWires rRest :=
      disjoint_concat_left _ h_er
        (disjoint_concat_left h_ap h_ar
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j))
    let rEmb : QRegister (mE + ((b + 2) + 2 ^ (b + 2))) (mE + ((b + 2) + (2 ^ (b + 1) + m))) :=
      { wires := ⟨fun idx ↦ ⟨idx.val, by have := idx.isLt; omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩ }
    have hcomp : ∀ idx, rFull idx = rT (rEmb idx) := by
      intro idx
      by_cases h0 : idx.val < mE
      · have hi : idx = Fin.castAdd ((b + 2) + 2 ^ (b + 2)) ⟨idx.val, h0⟩ := Fin.ext rfl
        have hi' : rEmb idx = Fin.castAdd ((b + 2) + (2 ^ (b + 1) + m)) ⟨idx.val, h0⟩ :=
          Fin.ext (by change idx.val = _; simp [Fin.val_castAdd])
        exact (congrArg rFull.wires hi).trans
          ((QRegister.concat_apply_left ..).trans
            ((QRegister.concat_apply_left ..).symm.trans (congrArg rT.wires hi'.symm)))
      · by_cases h1 : idx.val - mE < b + 2
        · have hi : idx = Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) ⟨idx.val - mE, h1⟩) :=
            Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
          have hi' : rEmb idx = Fin.natAdd mE (Fin.castAdd (2 ^ (b + 1) + m) ⟨idx.val - mE, h1⟩) :=
            Fin.ext (by change idx.val = _; simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
          exact (congrArg rFull.wires hi).trans
            ((QRegister.concat_apply_right ..).trans ((QRegister.concat_apply_left ..).trans
              ((QRegister.concat_apply_left ..).symm.trans
                ((QRegister.concat_apply_right ..).symm.trans (congrArg rT.wires hi'.symm)))))
        · have hi : idx = Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          have hi' : rEmb idx = Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
            Fin.ext (by change idx.val = _; simp [Fin.val_natAdd]; omega)
          calc rFull idx
              = rFull (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩)) :=
                  congrArg rFull.wires hi
            _ = (rAddr.concat rOH hdisj) (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
                  QRegister.concat_apply_right ..
            _ = rOH ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩ :=
                  QRegister.concat_apply_right ..
            _ = rOHPre ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩ := rfl
            _ = (rAddr.concat rOHPre h_ap) (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
                  (QRegister.concat_apply_right ..).symm
            _ = rT (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩)) :=
                  (QRegister.concat_apply_right ..).symm
            _ = rT (rEmb idx) := congrArg rT.wires hi'.symm
    have hsub := CleanSim.ofSubTarget rEmb hcomp hbody
    have hscr := CleanSim.ofSubScratch (rPool := rOHSuf.concat rRest h_sr)
      (disjoint_concat_right h_sr h_t_s h_t_r)
      (fun j ↦ ⟨Fin.natAdd 0 j, (QRegister.concat_apply_right rOHSuf rRest h_sr j).symm⟩) hsub
    have hU : rEmb.embedUnitary (signDiagUnitary φ hφ) =
        signDiagUnitary (fun γ ↦ φ (fun idx ↦
          if h0 : idx.val < mE then γ (Fin.castAdd _ ⟨idx.val, h0⟩)
          else
            let tail := idx.val - mE
            if h1 : tail < b + 2 then γ (Fin.natAdd mE (Fin.castAdd _ ⟨tail, h1⟩))
            else
              let rVal := tail - (b + 2)
              let msb := γ (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩))
              if h2 : rVal < 2 ^ (b + 1) then
                let base := γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
                if m ≤ rVal then base + base * msb else base
              else if h3 : rVal < 2 ^ (b + 1) + m then
                γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, h3⟩))
              else
                γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msb))
          (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [ket_signDiagUnitary rEmb φ hφ γ]
      have hR := ket_signDiagUnitary (QRegister.whole (mE + ((b + 2) + (2 ^ (b + 1) + m))))
        (fun γ ↦ φ (fun idx ↦
          if h0 : idx.val < mE then γ (Fin.castAdd _ ⟨idx.val, h0⟩)
          else
            let tail := idx.val - mE
            if h1 : tail < b + 2 then γ (Fin.natAdd mE (Fin.castAdd _ ⟨tail, h1⟩))
            else
              let rVal := tail - (b + 2)
              let msb := γ (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩))
              if h2 : rVal < 2 ^ (b + 1) then
                let base := γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
                if m ≤ rVal then base + base * msb else base
              else if h3 : rVal < 2 ^ (b + 1) + m then
                γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, h3⟩))
              else
                γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msb))
        (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      congr 1; apply congrArg φ; funext idx
      by_cases h0 : idx.val < mE
      · simp only [dif_pos h0]; exact congrArg γ (Fin.ext rfl)
      · simp only [dif_neg h0]
        by_cases h1 : idx.val - mE < b + 2
        · simp only [dif_pos h1]
          exact congrArg γ (Fin.ext (by change idx.val = mE + (idx.val - mE); omega))
        · simp only [dif_neg h1]
          by_cases h2 : idx.val - mE - (b + 2) < 2 ^ (b + 1)
          · simp only [dif_pos h2, show ¬(m ≤ idx.val - mE - (b + 2)) by omega, ↓reduceIte]
            exact congrArg γ (Fin.ext (by change idx.val = mE + ((b + 2) + (idx.val - mE - (b + 2))); omega))
          · simp only [dif_neg h2, show idx.val - mE - (b + 2) < 2 ^ (b + 1) + m by
              have := idx.isLt; omega, ↓reduceDIte]
            exact congrArg γ (Fin.ext (by change idx.val = mE + ((b + 2) + (idx.val - mE - (b + 2))); omega))
    rwa [hU] at hscr
  | m, d + 1, hmd => by
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let rOHPre := prefixReg rOH (2 ^ (b + 1) + m) (by omega)
    let rOHPre' := prefixReg rOH (2 ^ (b + 1) + (m + 1)) (by omega)
    let rOHSuf := suffixReg rOH (2 ^ (b + 1) + m) (d + 1) (by omega)
    let rOHSuf' := suffixReg rOH (2 ^ (b + 1) + (m + 1)) d (by omega)
    let ohj : Wire n := rOH ⟨2 ^ (b + 1) + m, by omega⟩
    let oj : Wire n := rOH ⟨m, by omega⟩
    let msb : Wire n := rAddr ⟨b + 1, by omega⟩
    have h_ap : rAddr.DisjointWires rOHPre := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
    have h_ap' : rAddr.DisjointWires rOHPre' := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
    have h_ep : rExtra.DisjointWires rOHPre := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨j.val, by omega⟩
    have h_ep' : rExtra.DisjointWires rOHPre' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨j.val, by omega⟩
    have h_sr : rOHSuf.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + m + i.val, by omega⟩ j
    have h_sr' : rOHSuf'.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j
      exact h_or.ne ⟨2 ^ (b + 1) + (m + 1) + i.val, by omega⟩ j
    let rT := rExtra.concat (rAddr.concat rOHPre h_ap) (disjoint_concat_right h_ap h_ea h_ep)
    let rT' := rExtra.concat (rAddr.concat rOHPre' h_ap') (disjoint_concat_right h_ap' h_ea h_ep')
    have h_t_ohj : rT.DisjointWires (QRegister.singleton ohj) :=
      disjoint_concat_left _
        (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact h_eo.ne i ⟨2 ^ (b + 1) + m, by omega⟩)
        (disjoint_concat_left h_ap
          (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
              exact hdisj.ne i ⟨2 ^ (b + 1) + m, by omega⟩)
          (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
              exact rOH.wires.injective.ne (by
                intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this)))
    have h_t_rest' : rT.DisjointWires (rOHSuf'.concat rRest h_sr') :=
      disjoint_concat_right h_sr'
        (disjoint_concat_left _
          (by rw [QRegister.disjoint_iff]; intro i j
              exact h_eo.ne i ⟨2 ^ (b + 1) + (m + 1) + j.val, by omega⟩)
          (disjoint_concat_left h_ap
            (by rw [QRegister.disjoint_iff]; intro i j
                exact hdisj.ne i ⟨2 ^ (b + 1) + (m + 1) + j.val, by omega⟩)
            (by rw [QRegister.disjoint_iff]; intro i j
                exact rOH.wires.injective.ne (by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega))))
        (disjoint_concat_left _ h_er
          (disjoint_concat_left h_ap h_ar
            (by rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j)))
    have h_ohj_rest' : (QRegister.singleton ohj).DisjointWires (rOHSuf'.concat rRest h_sr') :=
      disjoint_concat_right h_sr'
        (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact rOH.wires.injective.ne (by
              intro h; have := congrArg Fin.val h; dsimp at this; omega))
        (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact h_or.ne ⟨2 ^ (b + 1) + m, by omega⟩ j)
    let rExt := rT.concat (QRegister.singleton ohj) h_t_ohj
    have h_ext_rest' : rExt.DisjointWires (rOHSuf'.concat rRest h_sr') :=
      disjoint_concat_left h_t_ohj h_t_rest' h_ohj_rest'
    have hExt_eq : ∀ idx : Fin (mE + ((b + 2) + (2 ^ (b + 1) + m)) + 1),
        rExt idx = rT' ⟨idx.val, by have := idx.isLt; omega⟩ := by
      intro idx
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · dsimp only [rExt]
        rw [show Fin.last _ = Fin.natAdd _ (0 : Fin 1) from rfl,
          QRegister.concat_apply_right, QRegister.singleton_apply]
        have hi : (⟨(Fin.natAdd (mE + ((b + 2) + (2 ^ (b + 1) + m))) (0 : Fin 1)).val, by omega⟩ :
            Fin (mE + ((b + 2) + (2 ^ (b + 1) + (m + 1))))) =
            Fin.natAdd mE (Fin.natAdd (b + 2) ⟨2 ^ (b + 1) + m, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd])
        dsimp only [rT']
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
      · dsimp only [rExt]
        rw [show i.castSucc = Fin.castAdd 1 i from rfl, QRegister.concat_apply_left]
        by_cases h0 : i.val < mE
        · have hi1 : i = Fin.castAdd _ ⟨i.val, h0⟩ := Fin.ext rfl
          have hi2 : (⟨i.val, by have := i.isLt; omega⟩ : Fin (mE + ((b + 2) + (2 ^ (b + 1) + (m + 1))))) =
              Fin.castAdd _ ⟨i.val, h0⟩ := Fin.ext rfl
          calc rT i
              = rT (Fin.castAdd _ ⟨i.val, h0⟩) := congrArg rT.wires hi1
            _ = rExtra ⟨i.val, h0⟩ := QRegister.concat_apply_left ..
            _ = rT' (Fin.castAdd _ ⟨i.val, h0⟩) := (QRegister.concat_apply_left ..).symm
            _ = rT' ⟨i.val, by have := i.isLt; omega⟩ := congrArg rT'.wires hi2.symm
        · by_cases h1 : i.val - mE < b + 2
          · have hi1 : i = Fin.natAdd mE (Fin.castAdd _ ⟨i.val - mE, h1⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            have hi2 : (⟨i.val, by have := i.isLt; omega⟩ : Fin (mE + ((b + 2) + (2 ^ (b + 1) + (m + 1))))) =
                Fin.natAdd mE (Fin.castAdd _ ⟨i.val - mE, h1⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            calc rT i
                = rT (Fin.natAdd mE (Fin.castAdd _ ⟨i.val - mE, h1⟩)) := congrArg rT.wires hi1
              _ = (rAddr.concat rOHPre h_ap) (Fin.castAdd _ ⟨i.val - mE, h1⟩) := QRegister.concat_apply_right ..
              _ = rAddr ⟨i.val - mE, h1⟩ := QRegister.concat_apply_left ..
              _ = (rAddr.concat rOHPre' h_ap') (Fin.castAdd _ ⟨i.val - mE, h1⟩) := (QRegister.concat_apply_left ..).symm
              _ = rT' (Fin.natAdd mE (Fin.castAdd _ ⟨i.val - mE, h1⟩)) := (QRegister.concat_apply_right ..).symm
              _ = rT' ⟨i.val, by have := i.isLt; omega⟩ := congrArg rT'.wires hi2.symm
          · have hi1 : i = Fin.natAdd mE (Fin.natAdd (b + 2) ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            have hi2 : (⟨i.val, by have := i.isLt; omega⟩ : Fin (mE + ((b + 2) + (2 ^ (b + 1) + (m + 1))))) =
                Fin.natAdd mE (Fin.natAdd (b + 2) ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            calc rT i
                = rT (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩)) :=
                    congrArg rT.wires hi1
              _ = (rAddr.concat rOHPre h_ap) (Fin.natAdd (b + 2) ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩) :=
                    QRegister.concat_apply_right ..
              _ = rOHPre ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩ := QRegister.concat_apply_right ..
              _ = rOHPre' ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩ := rfl
              _ = (rAddr.concat rOHPre' h_ap') (Fin.natAdd (b + 2) ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩) :=
                    (QRegister.concat_apply_right ..).symm
              _ = rT' (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨i.val - mE - (b + 2), by have := i.isLt; omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = rT' ⟨i.val, by have := i.isLt; omega⟩ := congrArg rT'.wires hi2.symm
    let extFunNext (γ : BitAssignment (mE + ((b + 2) + (2 ^ (b + 1) + (m + 1))))) :
        BitAssignment (mE + ((b + 2) + 2 ^ (b + 2))) := fun idx ↦
      if h0 : idx.val < mE then γ (Fin.castAdd _ ⟨idx.val, h0⟩)
      else
        let tail := idx.val - mE
        if h1 : tail < b + 2 then γ (Fin.natAdd mE (Fin.castAdd _ ⟨tail, h1⟩))
        else
          let rVal := tail - (b + 2)
          let msb := γ (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩))
          if h2 : rVal < 2 ^ (b + 1) then
            let base := γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
            if m + 1 ≤ rVal then base + base * msb else base
          else if h3 : rVal < 2 ^ (b + 1) + (m + 1) then
            γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, h3⟩))
          else
            γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msb
    let extFunCur (γ : BitAssignment (mE + ((b + 2) + (2 ^ (b + 1) + m)))) :
        BitAssignment (mE + ((b + 2) + 2 ^ (b + 2))) := fun idx ↦
      if h0 : idx.val < mE then γ (Fin.castAdd _ ⟨idx.val, h0⟩)
      else
        let tail := idx.val - mE
        if h1 : tail < b + 2 then γ (Fin.natAdd mE (Fin.castAdd _ ⟨tail, h1⟩))
        else
          let rVal := tail - (b + 2)
          let msb := γ (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩))
          if h2 : rVal < 2 ^ (b + 1) then
            let base := γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
            if m ≤ rVal then base + base * msb else base
          else if h3 : rVal < 2 ^ (b + 1) + m then
            γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, h3⟩))
          else
            γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msb
    have hih := oneHotNestN_extra_diag_cleanSim v b rExtra rAddr rOH rRest hdisj h_ea h_eo h_er h_ar h_or
      φ hφ hbody (m + 1) d (by omega)
    let rCast : QRegister (mE + ((b + 2) + (2 ^ (b + 1) + (m + 1))))
        (mE + ((b + 2) + (2 ^ (b + 1) + m)) + 1) :=
      { wires := ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩ }
    have hih_ext := CleanSim.ofSubTarget rCast (fun i ↦ (hExt_eq ⟨i.val, by have := i.isLt; omega⟩).symm) hih
    let i_oj : Fin (mE + ((b + 2) + (2 ^ (b + 1) + m))) :=
      Fin.natAdd mE (Fin.natAdd (b + 2) ⟨m, by omega⟩)
    let i_msb : Fin (mE + ((b + 2) + (2 ^ (b + 1) + m))) :=
      Fin.natAdd mE (Fin.castAdd (2 ^ (b + 1) + m) ⟨b + 1, by omega⟩)
    have h_oj_eq : rT i_oj = oj := by
      dsimp only [rT, i_oj]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
    have h_msb_eq : rT i_msb = msb := by
      dsimp only [rT, i_msb]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hi_ne : i_oj ≠ i_msb := fun h ↦ by
      have hv := congrArg Fin.val h; simp [i_oj, i_msb, Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    have hne_oh : ohj ≠ oj := rOH.wires.injective.ne (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)
    let i_ext_ohj : Fin (mE + ((b + 2) + (2 ^ (b + 1) + m)) + 1) := Fin.natAdd _ 0
    let i_ext_oj : Fin (mE + ((b + 2) + (2 ^ (b + 1) + m)) + 1) := Fin.castAdd 1 i_oj
    have h_cnot_eq : (Circuit.CNOT ohj oj hne_oh).eval.1 =
        (rExt.embedUnitary (Circuit.CNOT i_ext_ohj i_ext_oj (by
          intro h; have hv := congrArg Fin.val h; simp [i_ext_ohj, i_ext_oj, Fin.val_natAdd, Fin.val_castAdd] at hv; omega)).eval).1 := by
      have hon : (Circuit.CNOT i_ext_ohj i_ext_oj (by
          intro h; have hv := congrArg Fin.val h; simp [i_ext_ohj, i_ext_oj, Fin.val_natAdd, Fin.val_castAdd] at hv; omega)).onRegister rExt =
          Circuit.CNOT ohj oj hne_oh := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq, heq_eq_eq, true_and]
        ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rExt i_ext_ohj = ohj
            dsimp only [rExt, i_ext_ohj]; rw [QRegister.concat_apply_right, QRegister.singleton_apply])
        · exact congrArg Fin.val (by
            change rExt i_ext_oj = oj
            dsimp only [rExt, i_ext_oj]; rw [QRegister.concat_apply_left, h_oj_eq])
      exact congrArg Subtype.val (by rw [← hon, Circuit.eval_onRegister])
    have hcnot := CleanSim.ofCircuit_eq (Var := Var) rExt (rOHSuf'.concat rRest h_sr') h_ext_rest'
      (Circuit.CNOT ohj oj hne_oh) _ h_cnot_eq
    have hseq := CleanSim.seq h_ext_rest' hcnot (CleanSim.seq h_ext_rest' hih_ext hcnot)
    let extFunMid (γ : BitAssignment (mE + ((b + 2) + (2 ^ (b + 1) + m)) + 1)) :
        BitAssignment (mE + ((b + 2) + 2 ^ (b + 2))) :=
      extFunNext (fun i ↦ Function.update γ i_ext_oj (γ i_ext_oj + γ i_ext_ohj) (rCast i))
    have hseq_eq :
        (Circuit.CNOT i_ext_ohj i_ext_oj (by
          intro h; have hv := congrArg Fin.val h; simp [i_ext_ohj, i_ext_oj, Fin.val_natAdd, Fin.val_castAdd] at hv; omega)).eval *
        rCast.embedUnitary (signDiagUnitary (fun γ ↦ φ (extFunNext γ)) (fun γ ↦ hφ _)) *
        (Circuit.CNOT i_ext_ohj i_ext_oj (by
          intro h; have hv := congrArg Fin.val h; simp [i_ext_ohj, i_ext_oj, Fin.val_natAdd, Fin.val_castAdd] at hv; omega)).eval =
        signDiagUnitary (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hCN := ket_CNOT i_ext_ohj i_ext_oj (by
        intro h; have hv := congrArg Fin.val h; simp [i_ext_ohj, i_ext_oj, Fin.val_natAdd, Fin.val_castAdd] at hv; omega)
      rw [hCN γ, ket_signDiagUnitary rCast _ _ _, Matrix.mulVec_smul, hCN _]
      have hR := ket_signDiagUnitary (QRegister.whole (mE + ((b + 2) + (2 ^ (b + 1) + m)) + 1))
        (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      have hback : Function.update
          (Function.update γ i_ext_oj (γ i_ext_oj + γ i_ext_ohj)) i_ext_oj
          (Function.update γ i_ext_oj (γ i_ext_oj + γ i_ext_ohj) i_ext_oj +
           Function.update γ i_ext_oj (γ i_ext_oj + γ i_ext_ohj) i_ext_ohj) = γ := by
        funext q
        by_cases hq : q = i_ext_oj
        · subst hq
          have hne : i_ext_ohj ≠ i_ext_oj := by
            intro h; have hv := congrArg Fin.val h; simp [i_ext_ohj, i_ext_oj, Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          simp [Function.update_self, Function.update_of_ne hne, add_assoc, CharTwo.add_self_eq_zero]
        · simp [Function.update_of_ne hq]
      rw [hback]
      rfl
    have hseq' : CleanSim rExt (rOHSuf'.concat rRest h_sr')
        (signDiagUnitary (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _))
        (.seq (.circuit (Circuit.CNOT ohj oj hne_oh))
          (.seq (oneHotNestN v b rAddr rOH hdisj (m + 1) d (by omega) body)
            (.circuit (Circuit.CNOT ohj oj hne_oh)))) := fun Θ hΘ ↦ by
      have hs := hseq Θ hΘ; rwa [hseq_eq] at hs
    have hbr := CleanSim.andBracket_diag v rT ohj (rOHSuf'.concat rRest h_sr')
      h_t_ohj h_t_rest' h_ohj_rest' i_oj i_msb hi_ne
      (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _) hseq'
    have h_t_r : rT.DisjointWires rRest :=
      disjoint_concat_left _ h_er
        (disjoint_concat_left h_ap h_ar
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j))
    have hscr := CleanSim.ofSubScratch (rPool := rOHSuf.concat rRest h_sr)
      (disjoint_concat_right h_sr
        (disjoint_concat_left _
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨2 ^ (b + 1) + m + j.val, by omega⟩)
          (disjoint_concat_left h_ap
            (by rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨2 ^ (b + 1) + m + j.val, by omega⟩)
            (by rw [QRegister.disjoint_iff]; intro i j; exact rOH.wires.injective.ne (by
              intro h; have := congrArg Fin.val h; dsimp at this; omega))))
        h_t_r)
      (fun idx ↦ by
        by_cases h0 : idx.val = 0
        · refine ⟨Fin.castAdd mR ⟨0, by omega⟩, ?_⟩
          have hi : idx = Fin.castAdd (d + mR) (0 : Fin 1) := Fin.ext (by simp [Fin.val_castAdd, h0])
          calc ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest') idx
              = ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest')
                  (Fin.castAdd (d + mR) (0 : Fin 1)) := congrArg _ hi
            _ = ohj := QRegister.concat_apply_left ..
            _ = rOHSuf ⟨0, by omega⟩ := rfl
            _ = (rOHSuf.concat rRest h_sr) (Fin.castAdd mR ⟨0, by omega⟩) :=
                  (QRegister.concat_apply_left ..).symm
        · by_cases h1 : idx.val - 1 < d
          · refine ⟨Fin.castAdd mR ⟨idx.val, by omega⟩, ?_⟩
            have hi : idx = Fin.natAdd 1 (Fin.castAdd mR ⟨idx.val - 1, h1⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            symm
            calc (rOHSuf.concat rRest h_sr) (Fin.castAdd mR ⟨idx.val, by omega⟩)
                = rOHSuf ⟨idx.val, by omega⟩ := QRegister.concat_apply_left ..
              _ = rOH ⟨2 ^ (b + 1) + m + idx.val, by omega⟩ := rfl
              _ = rOH ⟨2 ^ (b + 1) + (m + 1) + (idx.val - 1), by omega⟩ :=
                    congrArg rOH.wires (Fin.ext (by dsimp; omega))
              _ = rOHSuf' ⟨idx.val - 1, h1⟩ := rfl
              _ = (rOHSuf'.concat rRest h_sr') (Fin.castAdd mR ⟨idx.val - 1, h1⟩) :=
                    (QRegister.concat_apply_left ..).symm
              _ = ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest')
                    (Fin.natAdd 1 (Fin.castAdd mR ⟨idx.val - 1, h1⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest') idx :=
                    congrArg _ hi.symm
          · refine ⟨Fin.natAdd (d + 1) ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩, ?_⟩
            have hi : idx = Fin.natAdd 1 (Fin.natAdd d ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            symm
            calc (rOHSuf.concat rRest h_sr) (Fin.natAdd (d + 1) ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩)
                = rRest ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
              _ = (rOHSuf'.concat rRest h_sr') (Fin.natAdd d ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest')
                    (Fin.natAdd 1 (Fin.natAdd d ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest') idx :=
                    congrArg _ hi.symm) hbr
    have hcast_br : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Wire n} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
        {h1 h2 h3 h1' h2' h3'} (p : DynamicCircuit Var n),
        andBracket v a₁ b₁ c₁ h1 h2 h3 p = andBracket v a₂ b₂ c₂ h1' h2' h3' p := by
      intro _ _ _ _ _ _ ha hb hc _ _ _ _ _ _ _; subst ha; subst hb; subst hc; rfl
    have hU_eq : signDiagUnitary (fun γ ↦ φ (extFunMid (Fin.snoc γ (γ i_oj * γ i_msb)))) (fun γ ↦ hφ _) =
        signDiagUnitary (fun γ ↦ φ (extFunCur γ)) (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL := ket_signDiagUnitary (QRegister.whole (mE + ((b + 2) + (2 ^ (b + 1) + m))))
        (fun γ ↦ φ (extFunMid (Fin.snoc γ (γ i_oj * γ i_msb)))) (fun γ ↦ hφ _) γ
      have hR := ket_signDiagUnitary (QRegister.whole (mE + ((b + 2) + (2 ^ (b + 1) + m))))
        (fun γ ↦ φ (extFunCur γ)) (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hL hR; rw [hL, hR]
      congr 1; apply congrArg φ; funext idx
      dsimp only [extFunMid, extFunNext, extFunCur]
      have hsnoc_c : ∀ j : Fin (mE + ((b + 2) + (2 ^ (b + 1) + m))),
          Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) (Fin.castAdd 1 j) = γ j :=
        fun j ↦ Fin.snoc_castSucc ..
      have hsnoc_l : Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) i_ext_ohj =
          γ i_oj * γ i_msb := Fin.snoc_last ..
      have hwhole : ∀ j, γ ((QRegister.whole _).wires j) = γ j := fun _ ↦ rfl
      simp_rw [hwhole]
      have hne_m : Fin.castAdd 1 i_msb ≠ i_ext_oj := fun h ↦
        hi_ne (Fin.castAdd_injective _ _ h).symm
      by_cases h0 : idx.val < mE
      · simp only [dif_pos h0]
        have hne_i : Fin.castAdd 1 (Fin.castAdd _ (⟨idx.val, h0⟩ : Fin mE)) ≠ i_ext_oj := by
          intro h; have hv := congrArg Fin.val h
          simp [i_ext_oj, i_oj, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        exact (congrArg (fun x ↦ x) (by
          change Function.update _ i_ext_oj _ (Fin.castAdd 1 (Fin.castAdd _ ⟨idx.val, h0⟩)) = _
          rw [Function.update_of_ne hne_i, hsnoc_c]))
      · simp only [dif_neg h0]
        have hmsb_eq : Function.update (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb))
            i_ext_oj
            (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) i_ext_oj +
              Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) i_ext_ohj)
            (Fin.castAdd 1 i_msb) = γ i_msb := by
          rw [Function.update_of_ne hne_m, hsnoc_c]
        by_cases h1 : idx.val - mE < b + 2
        · simp only [dif_pos h1]
          have hne_i : Fin.castAdd 1 (Fin.natAdd mE (Fin.castAdd _ (⟨idx.val - mE, h1⟩ : Fin (b + 2)))) ≠ i_ext_oj := by
            intro h; have hv := congrArg Fin.val h
            simp [i_ext_oj, i_oj, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          change Function.update _ i_ext_oj _ (Fin.castAdd 1 (Fin.natAdd mE (Fin.castAdd _ ⟨idx.val - mE, h1⟩))) = _
          rw [Function.update_of_ne hne_i, hsnoc_c]
        · simp only [dif_neg h1]
          by_cases h2 : idx.val - mE - (b + 2) < 2 ^ (b + 1)
          · simp only [dif_pos h2]
            by_cases hm_eq : idx.val - mE - (b + 2) = m
            · simp only [show m ≤ idx.val - mE - (b + 2) by omega,
                show ¬(m + 1 ≤ idx.val - mE - (b + 2)) by omega, ↓reduceIte]
              have hidx_eq : rCast (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) =
                  i_ext_oj := Fin.ext (by simp [rCast, i_ext_oj, i_oj, Fin.val_castAdd, Fin.val_natAdd, hm_eq])
              rw [hidx_eq, Function.update_self, hsnoc_c, hsnoc_l]
              congr 1
              · exact congrArg γ (Fin.ext (by simp [i_oj, Fin.val_natAdd, hm_eq]))
              · congr 1; exact congrArg γ (Fin.ext (by simp [i_oj, Fin.val_natAdd, hm_eq]))
            · have hidx_ne : rCast (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) ≠
                  i_ext_oj := by
                intro h; have hv := congrArg Fin.val h
                simp [rCast, i_ext_oj, i_oj, Fin.val_castAdd, Fin.val_natAdd] at hv; exact hm_eq hv
              have hrc : rCast (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) =
                  Fin.castAdd 1 (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) :=
                Fin.ext rfl
              rw [hrc] at hidx_ne ⊢
              rw [Function.update_of_ne hidx_ne, hsnoc_c]
              by_cases hm_lt : m ≤ idx.val - mE - (b + 2)
              · simp only [if_pos hm_lt, if_pos (show m + 1 ≤ idx.val - mE - (b + 2) by omega)]
                change _ = _ + _ * γ i_msb
                have hrm : rCast (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩)) = Fin.castAdd 1 i_msb :=
                  Fin.ext rfl
                rw [hrm, hmsb_eq]
              · simp only [if_neg hm_lt, if_neg (show ¬(m + 1 ≤ idx.val - mE - (b + 2)) by omega)]
          · simp only [dif_neg h2]
            by_cases h3 : idx.val - mE - (b + 2) < 2 ^ (b + 1) + m
            · simp only [dif_pos h3, dif_pos (show idx.val - mE - (b + 2) < 2 ^ (b + 1) + (m + 1) by omega)]
              have hidx_ne : rCast (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) ≠
                  i_ext_oj := by
                intro h; have hv := congrArg Fin.val h
                simp [rCast, i_ext_oj, i_oj, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
              have hrc : rCast (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) =
                  Fin.castAdd 1 (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), h3⟩)) :=
                Fin.ext rfl
              rw [hrc] at hidx_ne ⊢; rw [Function.update_of_ne hidx_ne, hsnoc_c]
            · by_cases h3eq : idx.val - mE - (b + 2) = 2 ^ (b + 1) + m
              · simp only [dif_neg h3, dif_pos (show idx.val - mE - (b + 2) < 2 ^ (b + 1) + (m + 1) by omega)]
                have hidx_eq : rCast (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by omega⟩)) =
                    i_ext_ohj := Fin.ext (by simp [rCast, i_ext_ohj, Fin.val_natAdd, h3eq])
                have hne_last : i_ext_ohj ≠ i_ext_oj := by
                  intro h; have hv := congrArg Fin.val h
                  simp [i_ext_ohj, i_ext_oj, i_oj, Fin.val_natAdd, Fin.val_castAdd] at hv
                rw [hidx_eq, Function.update_of_ne hne_last, hsnoc_l]
                congr 1; exact congrArg γ (Fin.ext (by simp [i_oj, Fin.val_natAdd, h3eq]))
              · simp only [dif_neg h3, dif_neg (show ¬(idx.val - mE - (b + 2) < 2 ^ (b + 1) + (m + 1)) by omega)]
                have hidx_ne : rCast (Fin.natAdd mE (Fin.natAdd (b + 2)
                    ⟨idx.val - mE - (b + 2) - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) ≠
                    i_ext_oj := by
                  intro h; have hv := congrArg Fin.val h
                  simp [rCast, i_ext_oj, i_oj, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
                have hrc : rCast (Fin.natAdd mE (Fin.natAdd (b + 2)
                    ⟨idx.val - mE - (b + 2) - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) =
                    Fin.castAdd 1 (Fin.natAdd mE (Fin.natAdd (b + 2)
                    ⟨idx.val - mE - (b + 2) - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) := Fin.ext rfl
                have hrm : rCast (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩)) = Fin.castAdd 1 i_msb :=
                  Fin.ext rfl
                rw [hrc] at hidx_ne ⊢; rw [Function.update_of_ne hidx_ne, hsnoc_c, hrm, hmsb_eq]
    unfold oneHotNestN; dsimp only
    intro Θ hΘ; rw [hU_eq] at hscr
    have hbr_eq := hcast_br (a₁ := rT i_oj) (a₂ := oj) (b₁ := rT i_msb) (b₂ := msb)
      (c₁ := ohj) (c₂ := ohj) h_oj_eq h_msb_eq rfl
      (h1 := rT.wires.injective.ne hi_ne) (h2 := h_t_ohj.ne i_oj 0) (h3 := h_t_ohj.ne i_msb 0)
      (h1' := (hdisj.ne ⟨b + 1, by omega⟩ ⟨m, by omega⟩).symm)
      (h2' := rOH.wires.injective.ne (by intro h; have hv : m = 2 ^ (b + 1) + m := congrArg Fin.val h; omega))
      (h3' := hdisj.ne ⟨b + 1, by omega⟩ ⟨2 ^ (b + 1) + m, by omega⟩)
      (.seq (.circuit (Circuit.CNOT ohj oj hne_oh))
        (.seq (oneHotNestN v b rAddr rOH hdisj (m + 1) d (by omega) body)
          (.circuit (Circuit.CNOT ohj oj hne_oh))))
    exact (congrArg (fun p : DynamicCircuit Var n ↦ wp p.compile) hbr_eq) ▸ (hscr Θ hΘ)

/-! ## Section 2: `oneHotBracketN_extra_diag_cleanSim` (Full Induction on `b ≥ 1`) -/

/-- `b = 1` base case of `oneHotBracketN_extra_diag_cleanSim`, carrying arbitrary left spectator
`rExtra : QRegister mE n`. -/
theorem oneHotBracketN_one_extra_diag_cleanSim {Var : Type} [DecidableEq Var] {n mE mR : ℕ}
    (v : Var) (rExtra : QRegister mE n)
    (rAddr : QRegister 1 n) (rOH : QRegister 2 n) (rRest : QRegister mR n)
    (hdisj : rAddr.DisjointWires rOH)
    (h_ea : rExtra.DisjointWires rAddr)
    (h_eo : rExtra.DisjointWires rOH)
    (h_er : rExtra.DisjointWires rRest)
    (h_ar : rAddr.DisjointWires rRest)
    (h_or : rOH.DisjointWires rRest)
    (φ : BitAssignment (mE + (1 + 2)) → ℂ) (hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1)
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rExtra.concat (rAddr.concat rOH hdisj) (disjoint_concat_right hdisj h_ea h_eo))
      rRest (signDiagUnitary φ hφ) body) :
    CleanSim (rExtra.concat rAddr h_ea) (rOH.concat rRest h_or)
      (signDiagUnitary (fun γ ↦ φ (Fin.addCases (fun i ↦ γ (Fin.castAdd 1 i))
        (oneHotAssign 1 (fun i ↦ γ (Fin.natAdd mE i))))) (fun γ ↦ hφ _))
      (oneHotBracketN v 1 (by decide) rAddr rOH hdisj body) := by
  let rT := rExtra.concat (rAddr.concat rOH hdisj) (disjoint_concat_right hdisj h_ea h_eo)
  let rKeep := rExtra.concat rAddr h_ea
  have h_ka : rKeep.DisjointWires rOH := disjoint_concat_left h_ea h_eo hdisj
  have h_kr : rKeep.DisjointWires rRest := disjoint_concat_left h_ea h_er h_ar
  have h_tr : rT.DisjointWires rRest :=
    disjoint_concat_left _ h_er (disjoint_concat_left hdisj h_ar h_or)
  let a0 := rAddr 0
  let o0 := rOH ⟨0, by decide⟩
  let o1 := rOH ⟨1, by decide⟩
  have h0a : a0 ≠ o0 := hdisj.ne 0 ⟨0, by decide⟩
  have h1a : a0 ≠ o1 := hdisj.ne 0 ⟨1, by decide⟩
  have h01 : o0 ≠ o1 := rOH.wires.injective.ne (by decide)
  let cP : Circuit n :=
    Circuit.X o0 ;;ᶜ Circuit.CNOT a0 o0 h0a ;;ᶜ Circuit.CNOT a0 o1 h1a
  let cU : Circuit n :=
    Circuit.CNOT a0 o1 h1a ;;ᶜ Circuit.CNOT a0 o0 h0a ;;ᶜ Circuit.X o0
  let ia0 : Fin (mE + (1 + 2)) := Fin.natAdd mE (Fin.castAdd 2 0)
  let io0 : Fin (mE + (1 + 2)) := Fin.natAdd mE (Fin.natAdd 1 ⟨0, by decide⟩)
  let io1 : Fin (mE + (1 + 2)) := Fin.natAdd mE (Fin.natAdd 1 ⟨1, by decide⟩)
  have h_ia0_o0 : ia0 ≠ io0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [ia0, io0, Fin.val_natAdd, Fin.val_castAdd] at hv
  have h_ia0_o1 : ia0 ≠ io1 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [ia0, io1, Fin.val_natAdd, Fin.val_castAdd] at hv
  have h_ia0_eq : rT ia0 = a0 := by
    dsimp only [rT, ia0]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have h_io0_eq : rT io0 = o0 := by
    dsimp only [rT, io0]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
  have h_io1_eq : rT io1 = o1 := by
    dsimp only [rT, io1]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
  let cP0 : Circuit (mE + (1 + 2)) :=
    Circuit.X io0 ;;ᶜ Circuit.CNOT ia0 io0 h_ia0_o0 ;;ᶜ Circuit.CNOT ia0 io1 h_ia0_o1
  let cU0 : Circuit (mE + (1 + 2)) :=
    Circuit.CNOT ia0 io1 h_ia0_o1 ;;ᶜ Circuit.CNOT ia0 io0 h_ia0_o0 ;;ᶜ Circuit.X io0
  have hP_eq : cP.eval.1 = (rT.embedUnitary cP0.eval).1 := by
    have hon : cP0.onRegister rT = cP := by
      simp only [cP0, cP, Circuit.onRegister_seq]
      refine congrArg₂ Circuit.seq ?_ (congrArg₂ Circuit.seq ?_ ?_)
      · simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j; exact congrArg Fin.val h_io0_eq
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val h_ia0_eq
        · exact congrArg Fin.val h_io0_eq
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val h_ia0_eq
        · exact congrArg Fin.val h_io1_eq
    exact congrArg Subtype.val (by rw [← hon, Circuit.eval_onRegister])
  have hU_eq : cU.eval.1 = (rT.embedUnitary cU0.eval).1 := by
    have hon : cU0.onRegister rT = cU := by
      simp only [cU0, cU, Circuit.onRegister_seq]
      refine congrArg₂ Circuit.seq ?_ (congrArg₂ Circuit.seq ?_ ?_)
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val h_ia0_eq
        · exact congrArg Fin.val h_io1_eq
      · simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val h_ia0_eq
        · exact congrArg Fin.val h_io0_eq
      · simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j; exact congrArg Fin.val h_io0_eq
    exact congrArg Subtype.val (by rw [← hon, Circuit.eval_onRegister])
  have hcP := CleanSim.ofCircuit_eq (Var := Var) rT rRest h_tr cP cP0.eval hP_eq
  have hcU := CleanSim.ofCircuit_eq (Var := Var) rT rRest h_tr cU cU0.eval hU_eq
  have hseq := CleanSim.seq h_tr hcP (CleanSim.seq h_tr hbody hcU)
  let ψ : BitAssignment (mE + 1) → ℂ := fun γ ↦
    φ (Fin.addCases (fun i ↦ γ (Fin.castAdd 1 i)) (oneHotAssign 1 (fun i ↦ γ (Fin.natAdd mE i))))
  have hT_eq_cat : ∀ idx : Fin (mE + 1 + 2),
      (rKeep.concat rOH h_ka) idx = rT ⟨idx.val, by omega⟩ := by
    intro idx
    by_cases h0 : idx.val < mE
    · have hi : idx = Fin.castAdd 2 (Fin.castAdd 1 ⟨idx.val, h0⟩) := Fin.ext rfl
      have hi' : (⟨idx.val, by omega⟩ : Fin (mE + (1 + 2))) = Fin.castAdd (1 + 2) ⟨idx.val, h0⟩ := Fin.ext rfl
      calc (rKeep.concat rOH h_ka) idx
          = (rKeep.concat rOH h_ka) (Fin.castAdd 2 (Fin.castAdd 1 ⟨idx.val, h0⟩)) := congrArg _ hi
        _ = rKeep (Fin.castAdd 1 ⟨idx.val, h0⟩) := QRegister.concat_apply_left ..
        _ = rExtra ⟨idx.val, h0⟩ := QRegister.concat_apply_left ..
        _ = rT (Fin.castAdd (1 + 2) ⟨idx.val, h0⟩) := (QRegister.concat_apply_left ..).symm
        _ = rT ⟨idx.val, by omega⟩ := congrArg _ hi'.symm
    · by_cases h1 : idx.val = mE
      · have hi : idx = Fin.castAdd 2 (Fin.natAdd mE (0 : Fin 1)) := Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, h1])
        have hi' : (⟨idx.val, by omega⟩ : Fin (mE + (1 + 2))) = Fin.natAdd mE (Fin.castAdd 2 (0 : Fin 1)) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd, h1])
        calc (rKeep.concat rOH h_ka) idx
            = (rKeep.concat rOH h_ka) (Fin.castAdd 2 (Fin.natAdd mE 0)) := congrArg _ hi
          _ = rKeep (Fin.natAdd mE 0) := QRegister.concat_apply_left ..
          _ = a0 := QRegister.concat_apply_right ..
          _ = rT (Fin.natAdd mE (Fin.castAdd 2 0)) := h_ia0_eq.symm
          _ = rT ⟨idx.val, by omega⟩ := congrArg _ hi'.symm
      · have hi : idx = Fin.natAdd (mE + 1) ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        have hi' : (⟨idx.val, by omega⟩ : Fin (mE + (1 + 2))) =
            Fin.natAdd mE (Fin.natAdd 1 ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        calc (rKeep.concat rOH h_ka) idx
            = (rKeep.concat rOH h_ka) (Fin.natAdd (mE + 1) ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩) :=
                congrArg _ hi
          _ = rOH ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
          _ = (rAddr.concat rOH hdisj) (Fin.natAdd 1 ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩) :=
                (QRegister.concat_apply_right ..).symm
          _ = rT (Fin.natAdd mE (Fin.natAdd 1 ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩)) :=
                (QRegister.concat_apply_right ..).symm
          _ = rT ⟨idx.val, by omega⟩ := congrArg _ hi'.symm
  let rAssoc : QRegister (mE + (1 + 2)) (mE + 1 + 2) :=
    { wires := ⟨fun j ↦ ⟨j.val, by have := j.isLt; omega⟩,
        fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩ }
  have hseq_cat := CleanSim.ofSubTarget rAssoc (fun j ↦ (hT_eq_cat (rAssoc j)).symm) hseq
  have hleft : rOH.basisOutcomeProjector 0 *
      ((rKeep.concat rOH h_ka).embedUnitary (rAssoc.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval))).1 =
      (rKeep.embedUnitary (signDiagUnitary ψ (fun γ ↦ hφ _))).1 * rOH.basisOutcomeProjector 0 := by
    have hfull_eq : ((rKeep.concat rOH h_ka).embedUnitary
        (rAssoc.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval))).1 =
        cU.eval.1 * (rT.embedUnitary (signDiagUnitary φ hφ)).1 * cP.eval.1 := by
      have hcomp_eq : (rKeep.concat rOH h_ka).embedUnitary (rAssoc.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval)) =
          rT.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval) :=
        (embedUnitary_comp rT (rKeep.concat rOH h_ka) rAssoc (fun j ↦ (hT_eq_cat (rAssoc j)).symm) _).symm
      rw [hcomp_eq, QRegister.embedUnitary_val, Submonoid.coe_mul, Submonoid.coe_mul,
        QRegister.embedMatrix_mul, QRegister.embedMatrix_mul,
        ← QRegister.embedUnitary_val, ← QRegister.embedUnitary_val, ← QRegister.embedUnitary_val,
        ← hP_eq, ← hU_eq]
    rw [hfull_eq]
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ket_basisOutcomeProjector_zero rOH β]
    dsimp only [cP, cU]
    simp only [eval_seq_mulVec, ket_X, ket_CNOT, ket_signDiagUnitary rT φ hφ _,
      Matrix.mulVec_smul, ket_basisOutcomeProjector_zero rOH _]
    set β1 := Function.update β o0 (β o0 + 1)
    set β2 := Function.update β1 o0 (β1 o0 + β1 a0)
    set β3 := Function.update β2 o1 (β2 o1 + β2 a0)
    set β4 := Function.update β3 o1 (β3 o1 + β3 a0)
    set β5 := Function.update β4 o0 (β4 o0 + β4 a0)
    set β6 := Function.update β5 o0 (β5 o0 + 1)
    have hback : β6 = β := by
      funext q
      by_cases hq0 : q = o0
      · subst hq0; rcases bit_cases (β a0) with ha | ha <;> rcases bit_cases (β o0) with h0 | h0 <;>
          simp [β1, β2, β3, β4, β5, β6, h0a, h1a, h01, h01.symm, h0a.symm, h1a.symm, ha, h0,
            one_add_one_zmod2]
      · by_cases hq1 : q = o1
        · subst hq1; rcases bit_cases (β a0) with ha | ha <;> rcases bit_cases (β o1) with h1 | h1 <;>
            simp [β1, β2, β3, β4, β5, β6, h0a, h1a, h01, h01.symm, h0a.symm, h1a.symm, ha, h1,
              one_add_one_zmod2]
        · simp only [β1, β2, β3, β4, β5, β6, Function.update_of_ne hq0, Function.update_of_ne hq1]
    by_cases hz : ∀ i : Fin 2, β (rOH i) = 0
    · have hb0 : β o0 = 0 := hz ⟨0, by decide⟩
      have hb1 : β o1 = 0 := hz ⟨1, by decide⟩
      have harg : (fun i : Fin (mE + (1 + 2)) ↦ β3 (rT i)) =
          Fin.addCases (fun i ↦ β (rKeep (Fin.castAdd 1 i)))
            (oneHotAssign 1 (fun i ↦ β (rKeep (Fin.natAdd mE i)))) := by
        funext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · rw [Fin.addCases_left]
          have hL : rT (Fin.castAdd (1 + 2) i) = rExtra i := QRegister.concat_apply_left ..
          have hR : rKeep (Fin.castAdd 1 i) = rExtra i := QRegister.concat_apply_left ..
          rw [hL, hR]
          have hne0 : rExtra i ≠ o0 := h_eo.ne i ⟨0, by decide⟩
          have hne1 : rExtra i ≠ o1 := h_eo.ne i ⟨1, by decide⟩
          simp only [β1, β2, β3, Function.update_of_ne hne0, Function.update_of_ne hne1]
        · rw [Fin.addCases_right]
          have hbv : bitsVal (fun k : Fin 1 ↦ β (rKeep (Fin.natAdd mE k))) = (β a0).val := by
            rw [bitsVal_succ]; simp only [bitsVal, mul_zero, add_zero]
            have : rKeep (Fin.natAdd mE 0) = a0 := QRegister.concat_apply_right ..
            exact congrArg (fun w ↦ (β w).val) this
          fin_cases j
          · change β3 (rT ia0) = _; rw [h_ia0_eq]
            have hka : rKeep (Fin.natAdd mE ⟨0, by decide⟩) = a0 := QRegister.concat_apply_right ..
            rcases bit_cases (β a0) with ha | ha <;>
              simp only [β1, β2, β3, oneHotAssign, Function.update_of_ne h0a, Function.update_of_ne h1a,
                Function.update_self, hb0, hb1, hka, ha, one_add_one_zmod2, add_zero, zero_add,
                Nat.lt_succ_self, ↓reduceDIte]
          · change β3 (rT io0) = _; rw [h_io0_eq]
            rcases bit_cases (β a0) with ha | ha <;>
              simp only [β1, β2, β3, oneHotAssign, hbv, Function.update_of_ne h0a,
                Function.update_of_ne h1a, Function.update_of_ne h01, Function.update_of_ne h01.symm,
                Function.update_self, hb0, hb1, ha, one_add_one_zmod2, add_zero, zero_add,
                ZMod.val_zero, ZMod.val_one] <;> simp
          · change β3 (rT io1) = _; rw [h_io1_eq]
            rcases bit_cases (β a0) with ha | ha <;>
              simp only [β1, β2, β3, oneHotAssign, hbv, Function.update_of_ne h0a,
                Function.update_of_ne h1a, Function.update_of_ne h01, Function.update_of_ne h01.symm,
                Function.update_self, hb0, hb1, ha, one_add_one_zmod2, add_zero, zero_add,
                ZMod.val_zero, ZMod.val_one] <;> simp
      rw [if_pos hz, ket_signDiagUnitary rKeep ψ _ _, hback, if_pos hz, harg]
    · rw [if_neg hz, Matrix.mulVec_zero, hback, if_neg hz, smul_zero]
  have hdrop := CleanSim.dropAnc rKeep rOH rRest h_ka h_kr h_or
    (rAssoc.embedUnitary (cU0.eval * signDiagUnitary φ hφ * cP0.eval))
    (signDiagUnitary ψ (fun γ ↦ hφ _))
    (DynamicCircuit.seq (.circuit cP) (.seq body (.circuit cU))) hseq_cat hleft
  intro Θ hΘ
  have hd := hdrop Θ hΘ
  have hwp : wp (oneHotBracketN v 1 (by decide) rAddr rOH hdisj body).compile =
      wp (DynamicCircuit.seq (.circuit cP) (.seq body (.circuit cU))).compile := by
    funext Ψ
    have hc1 : cP.eval = (Circuit.CNOT a0 o1 h1a).eval *
        (Circuit.CNOT a0 o0 h0a).eval * (Circuit.X o0).eval := by
      simp only [cP, Circuit.eval_seq, mul_assoc]
    have hc2 : cU.eval = (Circuit.X o0).eval *
        (Circuit.CNOT a0 o0 h0a).eval * (Circuit.CNOT a0 o1 h1a).eval := by
      simp only [cU, Circuit.eval_seq, mul_assoc]
    have hqm : ∀ (U₁ U₂ : Unitary (2 ^ n)) (Φ : CQAssertion (Store Var) (2 ^ n)),
        (Φ.qAssign U₂).qAssign U₁ = Φ.qAssign (U₂ * U₁) := by
      intro U₁ U₂ Φ; funext τ; apply Subtype.ext; apply Subtype.ext
      change U₁.1ᴴ * (U₂.1ᴴ * (Φ τ).1.1 * U₂.1ᴴᴴ) * U₁.1ᴴᴴ =
        (U₂.1 * U₁.1)ᴴ * (Φ τ).1.1 * (U₂.1 * U₁.1)ᴴᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [oneHotBracketN, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit,
      wp_qSeq, wp_circuit_compile, hqm, hc1, hc2, mul_assoc]
    rfl
  rwa [hwp]

/-- Full `oneHotBracketN` diagonal `CleanSim` with arbitrary left spectator `rExtra`
(`4 * (2^b - 2)` `T`, `0` `TOFF`, `0` extra ancillas, `0`-`T` uncompute). -/
theorem oneHotBracketN_extra_diag_cleanSim {Var : Type} [DecidableEq Var] {n mE mR : ℕ}
    (v : Var) (rExtra : QRegister mE n) :
    ∀ (b : ℕ) (hb : 1 ≤ b) (rAddr : QRegister b n) (rOH : QRegister (2 ^ b) n)
      (rRest : QRegister mR n)
      (hdisj : rAddr.DisjointWires rOH)
      (h_ea : rExtra.DisjointWires rAddr)
      (h_eo : rExtra.DisjointWires rOH)
      (h_er : rExtra.DisjointWires rRest)
      (h_ar : rAddr.DisjointWires rRest)
      (h_or : rOH.DisjointWires rRest)
      (φ : BitAssignment (mE + (b + 2 ^ b)) → ℂ) (hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1)
      {body : DynamicCircuit Var n}
      (hbody : CleanSim (rExtra.concat (rAddr.concat rOH hdisj) (disjoint_concat_right hdisj h_ea h_eo))
        rRest (signDiagUnitary φ hφ) body),
      CleanSim (rExtra.concat rAddr h_ea) (rOH.concat rRest h_or)
        (signDiagUnitary (fun γ ↦ φ (Fin.addCases (fun i ↦ γ (Fin.castAdd b i))
          (oneHotAssign b (fun i ↦ γ (Fin.natAdd mE i))))) (fun γ ↦ hφ _))
        (oneHotBracketN v b hb rAddr rOH hdisj body)
  | 0, hb, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hb (by decide)
  | 1, _, rAddr, rOH, rRest, hdisj, h_ea, h_eo, h_er, h_ar, h_or, φ, hφ, _, hbody =>
    oneHotBracketN_one_extra_diag_cleanSim v rExtra rAddr rOH rRest hdisj h_ea h_eo h_er h_ar h_or φ hφ hbody
  | b + 2, _, rAddr, rOH, rRest, hdisj, h_ea, h_eo, h_er, h_ar, h_or, φ, hφ, body, hbody => by
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let rLo := prefixReg rAddr (b + 1) (by omega)
    let rOHLo := prefixReg rOH (2 ^ (b + 1)) (by omega)
    let rOHHi := suffixReg rOH (2 ^ (b + 1)) (2 ^ (b + 1)) (by omega)
    let msb : Wire n := rAddr ⟨b + 1, by omega⟩
    have hdLo : rLo.DisjointWires rOHLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have h_e_lo : rExtra.DisjointWires rLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ea.ne i ⟨j.val, by omega⟩
    have h_e_ohlo : rExtra.DisjointWires rOHLo := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨j.val, by omega⟩
    have h_e_ohhi : rExtra.DisjointWires rOHHi := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨2 ^ (b + 1) + j.val, by omega⟩
    have h_e_msb : rExtra.DisjointWires (QRegister.singleton msb) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact h_ea.ne i ⟨b + 1, by omega⟩
    have h_lo_msb : rLo.DisjointWires (QRegister.singleton msb) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact rAddr.wires.injective.ne (by intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this)
    have h_ohlo_msb : rOHLo.DisjointWires (QRegister.singleton msb) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact (hdisj.ne ⟨b + 1, by omega⟩ ⟨i.val, by omega⟩).symm
    have h_ohhi_r : rOHHi.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + i.val, by omega⟩ j
    have h_ohlo_r : rOHLo.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j
    have h_lo_r : rLo.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ar.ne ⟨i.val, by omega⟩ j
    have h_msb_r : (QRegister.singleton msb).DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact h_ar.ne ⟨b + 1, by omega⟩ j
    have h_lo_ohhi : rLo.DisjointWires rOHHi := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne ⟨i.val, by omega⟩ ⟨2 ^ (b + 1) + j.val, by omega⟩
    have h_ohlo_ohhi : rOHLo.DisjointWires rOHHi := by
      rw [QRegister.disjoint_iff]; intro i j; exact rOH.wires.injective.ne (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have h_msb_ohhi : (QRegister.singleton msb).DisjointWires rOHHi := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
      exact hdisj.ne ⟨b + 1, by omega⟩ ⟨2 ^ (b + 1) + j.val, by omega⟩
    have hnest := oneHotNestN_extra_diag_cleanSim v b rExtra rAddr rOH rRest hdisj
      h_ea h_eo h_er h_ar h_or φ hφ hbody 0 (2 ^ (b + 1)) (by omega)
    -- Reorder `rExtra ⊕ (rAddr ⊕ rOHLo)` → `(rExtra ⊕ {msb}) ⊕ (rLo ⊕ rOHLo)`!
    let rExtra' := rExtra.concat (QRegister.singleton msb) h_e_msb
    let rNestT := rExtra.concat (rAddr.concat (prefixReg rOH (2 ^ (b + 1) + 0) (by omega))
      (by rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩))
      (disjoint_concat_right _ h_ea (by rw [QRegister.disjoint_iff]; intro i j; exact h_eo.ne i ⟨j.val, by omega⟩))
    let rRecT := rExtra'.concat (rLo.concat rOHLo hdLo)
      (disjoint_concat_right hdLo (disjoint_concat_left h_e_msb h_e_lo h_lo_msb.symm)
        (disjoint_concat_left h_e_msb h_e_ohlo h_ohlo_msb.symm))
    let rSwapFn (idx : Fin (mE + ((b + 2) + (2 ^ (b + 1) + 0)))) : Fin ((mE + 1) + ((b + 1) + 2 ^ (b + 1))) :=
      if h0 : idx.val < mE then Fin.castAdd _ (Fin.castAdd 1 ⟨idx.val, h0⟩)
      else if h1 : idx.val = mE + (b + 1) then Fin.castAdd _ (Fin.natAdd mE 0)
      else if h2 : idx.val < mE + (b + 1) then Fin.natAdd (mE + 1) (Fin.castAdd _ ⟨idx.val - mE, by omega⟩)
      else Fin.natAdd (mE + 1) (Fin.natAdd (b + 1) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩)
    let rSwap : QRegister (mE + ((b + 2) + (2 ^ (b + 1) + 0))) ((mE + 1) + ((b + 1) + 2 ^ (b + 1))) :=
      { wires := ⟨rSwapFn, fun x y hxy ↦ by
          dsimp only [rSwapFn] at hxy
          by_cases hx0 : x.val < mE <;> by_cases hy0 : y.val < mE
          · simp only [dif_pos hx0, dif_pos hy0] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext hv
          · split_ifs at hxy <;> (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
          · split_ifs at hxy <;> (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
          · by_cases hx1 : x.val = mE + (b + 1) <;> by_cases hy1 : y.val = mE + (b + 1)
            · exact Fin.ext (hx1.trans hy1.symm)
            · split_ifs at hxy <;> (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
            · split_ifs at hxy <;> (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)
            · by_cases hx2 : x.val < mE + (b + 1) <;> by_cases hy2 : y.val < mE + (b + 1)
              · simp only [dif_neg hx0, dif_neg hx1, dif_pos hx2, dif_neg hy0, dif_neg hy1, dif_pos hy2] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; exact Fin.ext (by omega)
              · simp only [dif_neg hx0, dif_neg hx1, dif_pos hx2, dif_neg hy0, dif_neg hy1, dif_neg hy2] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
              · simp only [dif_neg hx0, dif_neg hx1, dif_neg hx2, dif_neg hy0, dif_neg hy1, dif_pos hy2] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
              · simp only [dif_neg hx0, dif_neg hx1, dif_neg hx2, dif_neg hy0, dif_neg hy1, dif_neg hy2] at hxy
                have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hcomp : ∀ idx, rNestT idx = rRecT (rSwap idx) := by
      intro idx; change _ = rRecT (rSwapFn idx); dsimp only [rSwapFn]
      by_cases h0 : idx.val < mE
      · rw [dif_pos h0]
        have hi : idx = Fin.castAdd _ ⟨idx.val, h0⟩ := Fin.ext rfl
        calc rNestT idx = rExtra ⟨idx.val, h0⟩ := (congrArg _ hi).trans (QRegister.concat_apply_left ..)
          _ = rExtra' (Fin.castAdd 1 ⟨idx.val, h0⟩) := (QRegister.concat_apply_left ..).symm
          _ = rRecT _ := (QRegister.concat_apply_left ..).symm
      · by_cases h1 : idx.val = mE + (b + 1)
        · rw [dif_neg h0, dif_pos h1]
          have hi : idx = Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩) :=
            Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd, h1])
          calc rNestT idx
              = (rAddr.concat (prefixReg rOH (2 ^ (b + 1) + 0) (by omega)) _)
                  (Fin.castAdd _ ⟨b + 1, by omega⟩) :=
                    (congrArg _ hi).trans (QRegister.concat_apply_right ..)
            _ = msb := QRegister.concat_apply_left ..
            _ = (QRegister.singleton msb) 0 := rfl
            _ = rExtra' (Fin.natAdd mE 0) := (QRegister.concat_apply_right ..).symm
            _ = rRecT _ := (QRegister.concat_apply_left ..).symm
        · by_cases h2 : idx.val < mE + (b + 1)
          · rw [dif_neg h0, dif_neg h1, dif_pos h2]
            have hi : idx = Fin.natAdd mE (Fin.castAdd _ ⟨idx.val - mE, by omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            calc rNestT idx
                = (rAddr.concat (prefixReg rOH (2 ^ (b + 1) + 0) (by omega)) _)
                    (Fin.castAdd _ ⟨idx.val - mE, by omega⟩) :=
                      (congrArg _ hi).trans (QRegister.concat_apply_right ..)
              _ = rLo ⟨idx.val - mE, by omega⟩ := QRegister.concat_apply_left ..
              _ = (rLo.concat rOHLo hdLo) (Fin.castAdd _ ⟨idx.val - mE, by omega⟩) :=
                    (QRegister.concat_apply_left ..).symm
              _ = rRecT _ := (QRegister.concat_apply_right ..).symm
          · rw [dif_neg h0, dif_neg h1, dif_neg h2]
            have hi : idx = Fin.natAdd mE (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            calc rNestT idx
                = (rAddr.concat (prefixReg rOH (2 ^ (b + 1) + 0) (by omega)) _)
                    (Fin.natAdd (b + 2) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
                      (congrArg _ hi).trans (QRegister.concat_apply_right ..)
              _ = rOHLo ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
              _ = (rLo.concat rOHLo hdLo) (Fin.natAdd (b + 1) ⟨idx.val - mE - (b + 2), by have := idx.isLt; omega⟩) :=
                    (QRegister.concat_apply_right ..).symm
              _ = rRecT _ := (QRegister.concat_apply_right ..).symm
    have hnest_swap := CleanSim.ofSubTarget rSwap hcomp hnest
    let φ' : BitAssignment ((mE + 1) + ((b + 1) + 2 ^ (b + 1))) → ℂ := fun γ ↦
      φ (fun idx ↦
        if h0 : idx.val < mE then γ (Fin.castAdd _ (Fin.castAdd 1 ⟨idx.val, h0⟩))
        else
          let tail := idx.val - mE
          let msbB := γ (Fin.castAdd _ (Fin.natAdd mE 0))
          if h1 : tail < b + 2 then
            if ht : tail < b + 1 then γ (Fin.natAdd (mE + 1) (Fin.castAdd _ ⟨tail, ht⟩))
            else msbB
          else
            let rVal := tail - (b + 2)
            if h2 : rVal < 2 ^ (b + 1) then
              let base := γ (Fin.natAdd (mE + 1) (Fin.natAdd (b + 1) ⟨rVal, h2⟩))
              base + base * msbB
            else
              γ (Fin.natAdd (mE + 1) (Fin.natAdd (b + 1) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msbB)
    let φ_nest : BitAssignment (mE + ((b + 2) + (2 ^ (b + 1) + 0))) → ℂ := fun γ ↦
      φ (fun idx ↦
        if h0 : idx.val < mE then γ (Fin.castAdd _ ⟨idx.val, h0⟩)
        else
          let tail := idx.val - mE
          if h1 : tail < b + 2 then γ (Fin.natAdd mE (Fin.castAdd _ ⟨tail, h1⟩))
          else
            let rVal := tail - (b + 2)
            let msbB := γ (Fin.natAdd mE (Fin.castAdd _ ⟨b + 1, by omega⟩))
            if h2 : rVal < 2 ^ (b + 1) then
              let base := γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
              if 0 ≤ rVal then base + base * msbB else base
            else if h3 : rVal < 2 ^ (b + 1) + 0 then
              γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal, h3⟩))
            else
              γ (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩)) * msbB)
    have hφ'_eq : rSwap.embedUnitary (signDiagUnitary φ_nest (fun γ ↦ hφ _)) =
        signDiagUnitary φ' (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [ket_signDiagUnitary rSwap φ_nest (fun γ ↦ hφ _) γ]
      have hR := ket_signDiagUnitary (QRegister.whole ((mE + 1) + ((b + 1) + 2 ^ (b + 1))))
        φ' (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      congr 1; apply congrArg φ; funext idx
      dsimp only [φ', rSwap]
      have hswap_0 : ∀ (j : ℕ) (hj : j < mE),
          rSwapFn (Fin.castAdd ((b + 2) + (2 ^ (b + 1) + 0)) ⟨j, hj⟩) =
          Fin.castAdd ((b + 1) + 2 ^ (b + 1)) (Fin.castAdd 1 ⟨j, hj⟩) := fun j hj ↦ by
        dsimp only [rSwapFn]
        rw [dif_pos (by simp only [Fin.val_castAdd]; exact hj)]
        exact Fin.ext (by simp only [Fin.val_castAdd])
      have hswap_m : rSwapFn (Fin.natAdd mE (Fin.castAdd (2 ^ (b + 1) + 0) ⟨b + 1, by omega⟩)) =
          Fin.castAdd ((b + 1) + 2 ^ (b + 1)) (Fin.natAdd mE 0) := by
        dsimp only [rSwapFn]
        rw [dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]),
          dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd])]
      have hswap_l : ∀ (j : ℕ) (hj : j < b + 1),
          rSwapFn (Fin.natAdd mE (Fin.castAdd (2 ^ (b + 1) + 0) ⟨j, by omega⟩)) =
          Fin.natAdd (mE + 1) (Fin.castAdd (2 ^ (b + 1)) ⟨j, hj⟩) := fun j hj ↦ by
        dsimp only [rSwapFn]
        rw [dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]),
          dif_neg (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega),
          dif_pos (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
        exact Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
      have hswap_o : ∀ (j : ℕ) (hj : j < 2 ^ (b + 1)),
          rSwapFn (Fin.natAdd mE (Fin.natAdd (b + 2) ⟨j, by omega⟩)) =
          Fin.natAdd (mE + 1) (Fin.natAdd (b + 1) ⟨j, hj⟩) := fun j hj ↦ by
        dsimp only [rSwapFn]
        rw [dif_neg (by simp [Fin.val_natAdd]),
          dif_neg (by simp [Fin.val_natAdd]; omega),
          dif_neg (by simp [Fin.val_natAdd]; omega)]
        exact Fin.ext (by simp [Fin.val_natAdd])
      have hrw_s : rSwap.wires = ⟨rSwapFn, rSwap.wires.injective⟩ := rfl
      by_cases h0 : idx.val < mE
      · simp only [dif_pos h0]
        exact congrArg γ (hswap_0 idx.val h0)
      · simp only [dif_neg h0]
        by_cases h1 : idx.val - mE < b + 2
        · simp only [dif_pos h1]
          by_cases ht : idx.val - mE < b + 1
          · simp only [dif_pos ht]
            exact congrArg γ (hswap_l (idx.val - mE) ht)
          · have hidx_eq : (⟨idx.val - mE, h1⟩ : Fin (b + 2)) = ⟨b + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simp only [dif_neg ht, hidx_eq]
            exact congrArg γ hswap_m
        · simp only [dif_neg h1]
          by_cases h2 : idx.val - mE - (b + 2) < 2 ^ (b + 1)
          · simp only [dif_pos h2, Nat.zero_le, ↓reduceIte]
            exact congrArg₂ (fun x y ↦ x + x * y)
              (congrArg γ (hswap_o (idx.val - mE - (b + 2)) h2)) (congrArg γ hswap_m)
          · simp only [dif_neg h2, show ¬(idx.val - mE - (b + 2) < 2 ^ (b + 1) + 0) by omega, ↓reduceDIte]
            exact congrArg₂ (· * ·)
              (congrArg γ (hswap_o (idx.val - mE - (b + 2) - 2 ^ (b + 1)) (by have := idx.isLt; omega)))
              (congrArg γ hswap_m)
    have hnest' : CleanSim rRecT (rOHHi.concat rRest h_ohhi_r) (signDiagUnitary φ' (fun γ ↦ hφ _))
        (oneHotNestN v b rAddr rOH hdisj 0 (2 ^ (b + 1)) (by omega) body) := fun Θ hΘ ↦ by
      have hs := hnest_swap Θ hΘ; rwa [hφ'_eq] at hs
    have hrec := oneHotBracketN_extra_diag_cleanSim v rExtra' (b + 1) (by omega)
      rLo rOHLo (rOHHi.concat rRest h_ohhi_r) hdLo
      (disjoint_concat_left h_e_msb h_e_lo h_lo_msb.symm)
      (disjoint_concat_left h_e_msb h_e_ohlo h_ohlo_msb.symm)
      (disjoint_concat_right h_ohhi_r (disjoint_concat_left h_e_msb h_e_ohhi h_msb_ohhi)
        (disjoint_concat_left h_e_msb h_er h_msb_r))
      (disjoint_concat_right h_ohhi_r h_lo_ohhi h_lo_r)
      (disjoint_concat_right h_ohhi_r h_ohlo_ohhi h_ohlo_r)
      φ' (fun γ ↦ hφ _) hnest'
    -- Reorder `(rExtra ⊕ {msb}) ⊕ rLo` → `rExtra ⊕ rAddr` and `rOHLo ⊕ (rOHHi ⊕ rRest)` → `rOH ⊕ rRest`!
    let rKeepSrc := rExtra'.concat rLo (disjoint_concat_left h_e_msb h_e_lo h_lo_msb.symm)
    let rKeepDst := rExtra.concat rAddr h_ea
    let rScrSrc := rOHLo.concat (rOHHi.concat rRest h_ohhi_r)
      (disjoint_concat_right h_ohhi_r h_ohlo_ohhi h_ohlo_r)
    let rScrDst := rOH.concat rRest h_or
    let rReord : QRegister ((mE + 1) + (b + 1)) (mE + (b + 2)) :=
      { wires := ⟨fun idx ↦
          if h0 : idx.val < mE then Fin.castAdd (b + 2) ⟨idx.val, h0⟩
          else if h1 : idx.val = mE then Fin.natAdd mE ⟨b + 1, by omega⟩
          else Fin.natAdd mE ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩,
        fun x y hxy ↦ by
          by_cases hx0 : x.val < mE <;> by_cases hy0 : y.val < mE
          · simp only [dif_pos hx0, dif_pos hy0] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext hv
          · by_cases hy1 : y.val = mE
            · simp only [dif_pos hx0, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_pos hx0, dif_neg hy0, dif_neg hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · by_cases hx1 : x.val = mE
            · simp only [dif_neg hx0, dif_pos hx1, dif_pos hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hx1, dif_pos hy0] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · by_cases hx1 : x.val = mE <;> by_cases hy1 : y.val = mE
            · exact Fin.ext (hx1.trans hy1.symm)
            · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; omega
            · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
              have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
    have hcompK : ∀ idx, rKeepSrc idx = rKeepDst (rReord idx) := by
      intro idx
      by_cases h0 : idx.val < mE
      · change _ = rKeepDst (if h : idx.val < mE then _ else _); rw [dif_pos h0]
        have hi : idx = Fin.castAdd (b + 1) (Fin.castAdd 1 ⟨idx.val, h0⟩) := Fin.ext rfl
        calc rKeepSrc idx = rExtra ⟨idx.val, h0⟩ :=
              ((congrArg _ hi).trans (QRegister.concat_apply_left ..)).trans (QRegister.concat_apply_left ..)
          _ = rKeepDst (Fin.castAdd (b + 2) ⟨idx.val, h0⟩) := (QRegister.concat_apply_left ..).symm
      · by_cases h1 : idx.val = mE
        · change _ = rKeepDst (if h : idx.val < mE then _ else if h' : idx.val = mE then _ else _)
          rw [dif_neg h0, dif_pos h1]
          have hi : idx = Fin.castAdd (b + 1) (Fin.natAdd mE (0 : Fin 1)) :=
            Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, h1])
          calc rKeepSrc idx = msb :=
                ((congrArg _ hi).trans (QRegister.concat_apply_left ..)).trans (QRegister.concat_apply_right ..)
            _ = rKeepDst (Fin.natAdd mE ⟨b + 1, by omega⟩) := (QRegister.concat_apply_right ..).symm
        · change _ = rKeepDst (if h : idx.val < mE then _ else if h' : idx.val = mE then _ else _)
          rw [dif_neg h0, dif_neg h1]
          have hi : idx = Fin.natAdd (mE + 1) ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          calc rKeepSrc idx = rLo ⟨idx.val - (mE + 1), by have := idx.isLt; omega⟩ :=
                (congrArg _ hi).trans (QRegister.concat_apply_right ..)
            _ = rAddr ⟨idx.val - (mE + 1), by omega⟩ := rfl
            _ = rKeepDst (Fin.natAdd mE ⟨idx.val - (mE + 1), by omega⟩) := (QRegister.concat_apply_right ..).symm
    have hrec_K := CleanSim.ofSubTarget rReord hcompK hrec
    have hscr := CleanSim.ofSubScratch (rPool := rScrDst)
      (disjoint_concat_right h_or (disjoint_concat_left h_ea h_eo hdisj) (disjoint_concat_left h_ea h_er h_ar))
      (fun idx ↦ by
        by_cases h0 : idx.val < 2 ^ (b + 1)
        · refine ⟨Fin.castAdd mR ⟨idx.val, by omega⟩, ?_⟩
          have hi : idx = Fin.castAdd (2 ^ (b + 1) + mR) ⟨idx.val, h0⟩ := Fin.ext rfl
          symm
          calc rScrDst (Fin.castAdd mR ⟨idx.val, by omega⟩)
              = rOH ⟨idx.val, by omega⟩ := QRegister.concat_apply_left ..
            _ = rOHLo ⟨idx.val, h0⟩ := rfl
            _ = rScrSrc (Fin.castAdd _ ⟨idx.val, h0⟩) := (QRegister.concat_apply_left ..).symm
            _ = rScrSrc idx := congrArg _ hi.symm
        · by_cases h1 : idx.val < 2 ^ (b + 2)
          · refine ⟨Fin.castAdd mR ⟨idx.val, h1⟩, ?_⟩
            have hi : idx = Fin.natAdd (2 ^ (b + 1)) (Fin.castAdd mR ⟨idx.val - 2 ^ (b + 1), by omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            symm
            calc rScrDst (Fin.castAdd mR ⟨idx.val, h1⟩)
                = rOH ⟨idx.val, h1⟩ := QRegister.concat_apply_left ..
              _ = rOH ⟨2 ^ (b + 1) + (idx.val - 2 ^ (b + 1)), by omega⟩ :=
                    congrArg rOH.wires (Fin.ext (by dsimp; omega))
              _ = rOHHi ⟨idx.val - 2 ^ (b + 1), by omega⟩ := rfl
              _ = (rOHHi.concat rRest h_ohhi_r) (Fin.castAdd mR ⟨idx.val - 2 ^ (b + 1), by omega⟩) :=
                    (QRegister.concat_apply_left ..).symm
              _ = rScrSrc (Fin.natAdd (2 ^ (b + 1)) (Fin.castAdd mR ⟨idx.val - 2 ^ (b + 1), by omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = rScrSrc idx := congrArg _ hi.symm
          · refine ⟨Fin.natAdd (2 ^ (b + 2)) ⟨idx.val - 2 ^ (b + 2), by have := idx.isLt; omega⟩, ?_⟩
            have hi : idx = Fin.natAdd (2 ^ (b + 1)) (Fin.natAdd (2 ^ (b + 1))
                ⟨idx.val - 2 ^ (b + 2), by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            symm
            calc rScrDst (Fin.natAdd (2 ^ (b + 2)) ⟨idx.val - 2 ^ (b + 2), by have := idx.isLt; omega⟩)
                = rRest ⟨idx.val - 2 ^ (b + 2), by have := idx.isLt; omega⟩ := QRegister.concat_apply_right ..
              _ = (rOHHi.concat rRest h_ohhi_r) (Fin.natAdd (2 ^ (b + 1)) ⟨idx.val - 2 ^ (b + 2), by have := idx.isLt; omega⟩) :=
                    (QRegister.concat_apply_right ..).symm
              _ = rScrSrc (Fin.natAdd (2 ^ (b + 1)) (Fin.natAdd (2 ^ (b + 1))
                    ⟨idx.val - 2 ^ (b + 2), by have := idx.isLt; omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = rScrSrc idx := congrArg _ hi.symm) hrec_K
    let φ_rec : BitAssignment ((mE + 1) + (b + 1)) → ℂ := fun γ ↦
      φ' (Fin.addCases (fun i ↦ γ (Fin.castAdd (b + 1) i))
        (oneHotAssign (b + 1) (fun i ↦ γ (Fin.natAdd (mE + 1) i))))
    have hU_final : rReord.embedUnitary (signDiagUnitary φ_rec (fun γ ↦ hφ _)) =
        signDiagUnitary (fun γ ↦ φ (Fin.addCases (fun i ↦ γ (Fin.castAdd (b + 2) i))
          (oneHotAssign (b + 2) (fun i ↦ γ (Fin.natAdd mE i))))) (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [ket_signDiagUnitary rReord φ_rec (fun γ ↦ hφ _) γ]
      have hR := ket_signDiagUnitary (QRegister.whole (mE + (b + 2)))
        (fun γ ↦ φ (Fin.addCases (fun i ↦ γ (Fin.castAdd (b + 2) i))
          (oneHotAssign (b + 2) (fun i ↦ γ (Fin.natAdd mE i))))) (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      congr 1; apply congrArg φ; funext idx
      have hsplit := oneHotAssign_split b (fun i : Fin (b + 2) ↦ γ (Fin.natAdd mE i))
      have hwhole : ∀ x, γ ((QRegister.whole (mE + (b + 2))).wires x) = γ x := fun _ ↦ rfl
      simp_rw [hwhole]
      refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_)) idx
      · rw [Fin.addCases_left]
        dsimp only [φ', rReord]
        have hi : (Fin.castAdd ((b + 2) + 2 ^ (b + 2)) i).val < mE := i.isLt
        simp only [dif_pos hi, Fin.addCases_left]
        exact congrArg γ (Fin.ext (by simp [Fin.val_castAdd]))
      · rw [Fin.addCases_right]
        conv_rhs => rw [← hsplit (Fin.castAdd (2 ^ (b + 2)) a)]
        simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte]
        have hnot_mE : ¬((Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val < mE) := by
          simp [Fin.val_natAdd]
        have hlt_a : (Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val - mE < b + 2 := by
          simp [Fin.val_natAdd, Fin.val_castAdd]
        dsimp only [φ', rReord]
        simp only [dif_neg hnot_mE, dif_pos hlt_a]
        by_cases ha : a.val < b + 1
        · have ha_le : a.val ≤ b := Nat.lt_succ_iff.mp ha
          simp only [show (Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val - mE < b + 1 by
            simp [Fin.val_natAdd, Fin.val_castAdd]; exact ha_le, ↓reduceDIte, Fin.addCases_right]
          unfold oneHotAssign
          have hlo : (Fin.castAdd (2 ^ (b + 1)) ⟨(Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val - mE, by
              simp only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_sub_cancel_left]; exact ha⟩).val < b + 1 := by
            simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]; exact ha
          simp only [dif_pos hlo]
          apply congrArg γ; apply Fin.ext
          have hre_nat : ∀ (k : Fin (b + 1)), (rReord.wires (Fin.natAdd (mE + 1) k)).val = mE + k.val := fun k ↦ by
            change (if h0 : mE + 1 + k.val < mE then _ else if h1 : mE + 1 + k.val = mE then _
              else Fin.natAdd mE ⟨mE + 1 + k.val - (mE + 1), _⟩).val = mE + k.val
            rw [dif_neg (by omega), dif_neg (by omega)]
            change mE + (mE + 1 + k.val - (mE + 1)) = mE + k.val; omega
          change (rReord.wires (Fin.natAdd (mE + 1) ⟨(Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val - mE, by
            simp only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_sub_cancel_left]; exact ha⟩)).val =
            (Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val
          rw [hre_nat]
          simp only [Fin.val_natAdd, Fin.val_castAdd]; omega
        · have ha_eq : a.val = b + 1 := by have := a.isLt; omega
          simp only [show ¬((Fin.natAdd mE (Fin.castAdd (2 ^ (b + 2)) a)).val - mE < b + 1) by
            simp [Fin.val_natAdd, Fin.val_castAdd]; omega, ↓reduceDIte, Fin.addCases_left]
          apply congrArg γ; apply Fin.ext
          change (if h0 : mE + 0 < mE then _ else if h1 : mE + 0 = mE then
            Fin.natAdd mE ⟨b + 1, by omega⟩ else _).val = mE + a.val
          rw [dif_neg (by omega), dif_pos (by omega)]
          change mE + (b + 1) = mE + a.val; omega
      · rw [Fin.addCases_right]
        conv_rhs => rw [← hsplit (Fin.natAdd (b + 2) j)]
        have hmsb_eq : γ (rReord (Fin.castAdd (b + 1) (Fin.natAdd mE 0))) = γ (Fin.natAdd mE ⟨b + 1, by omega⟩) := by
          apply congrArg γ; apply Fin.ext
          change (if h0 : mE + 0 < mE then _ else if h1 : mE + 0 = mE then Fin.natAdd mE ⟨b + 1, by omega⟩ else _).val = _
          rw [dif_neg (by omega), dif_pos (by omega)]
        have htail_ge : ¬((Fin.natAdd (b + 2) j).val < b + 2) := by simp [Fin.val_natAdd]
        dsimp only [φ']
        simp only [show ¬((Fin.natAdd mE (Fin.natAdd (b + 2) j)).val < mE) by simp [Fin.val_natAdd],
          show ¬((Fin.natAdd mE (Fin.natAdd (b + 2) j)).val - mE < b + 2) by simp [Fin.val_natAdd],
          ↓reduceDIte, htail_ge, Fin.addCases_left, Fin.addCases_right]
        have hrval : (Fin.natAdd mE (Fin.natAdd (b + 2) j)).val - mE - (b + 2) = j.val := by
          simp [Fin.val_natAdd]
        have hrval2 : (Fin.natAdd (b + 2) j).val - (b + 2) = j.val := by simp [Fin.val_natAdd]
        by_cases h2 : j.val < 2 ^ (b + 1)
        · simp only [hrval, hrval2, dif_pos h2, hmsb_eq]
          have ho : oneHotAssign (b + 1) (fun k : Fin (b + 1) ↦ γ (rReord (Fin.natAdd (mE + 1) k)))
              (Fin.natAdd (b + 1) ⟨j.val, h2⟩) =
              if j.val = bitsVal (fun k : Fin (b + 1) ↦ γ (Fin.natAdd mE ⟨k.val, by omega⟩)) then 1 else 0 := by
            unfold oneHotAssign; simp only [Fin.val_natAdd, show ¬(b + 1 + j.val < b + 1) by omega,
              ↓reduceDIte, Nat.add_sub_cancel_left]
            congr 3; funext k; apply congrArg γ; apply Fin.ext
            change (if h0 : mE + 1 + k.val < mE then _ else if h1 : mE + 1 + k.val = mE then _
              else Fin.natAdd mE ⟨mE + 1 + k.val - (mE + 1), _⟩).val = mE + k.val
            rw [dif_neg (by omega), dif_neg (by omega)]
            change mE + (mE + 1 + k.val - (mE + 1)) = mE + k.val; omega
          rw [ho]
        · simp only [hrval, hrval2, dif_neg h2, hmsb_eq]
          have ho : oneHotAssign (b + 1) (fun k : Fin (b + 1) ↦ γ (rReord (Fin.natAdd (mE + 1) k)))
              (Fin.natAdd (b + 1) ⟨j.val - 2 ^ (b + 1), by have := j.isLt; omega⟩) =
              if j.val - 2 ^ (b + 1) = bitsVal (fun k : Fin (b + 1) ↦ γ (Fin.natAdd mE ⟨k.val, by omega⟩)) then 1 else 0 := by
            unfold oneHotAssign; simp only [Fin.val_natAdd,
              show ¬(b + 1 + (j.val - 2 ^ (b + 1)) < b + 1) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
            congr 3; funext k; apply congrArg γ; apply Fin.ext
            change (if h0 : mE + 1 + k.val < mE then _ else if h1 : mE + 1 + k.val = mE then _
              else Fin.natAdd mE ⟨mE + 1 + k.val - (mE + 1), _⟩).val = mE + k.val
            rw [dif_neg (by omega), dif_neg (by omega)]
            change mE + (mE + 1 + k.val - (mE + 1)) = mE + k.val; omega
          rw [ho]
    unfold oneHotBracketN; intro Θ hΘ; rw [hU_final] at hscr; exact hscr Θ hΘ

/-! ## Section 3: Zero-`sorry` `phaseOracleN` & `phaseOracleN_cleanSim` -/

/-- Exact zero-cast SelectSwap phase oracle: encodes `rSel` (`ru ≥ 1` bits) one-hot into `rOH`
(`2^ru` wires, reusing already-reset trash!) via `oneHotBracketN`, then runs `unaryIterCtrl`
with `czFanout` targeting `rOH` over `rIdx` (`len` entries).
Total: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`, `0` extra ancillas! -/
noncomputable def phaseOracleN {Var : Type} {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ) : DynamicCircuit Var n := by
  classical
  exact oneHotBracketN v ru hru rSel rOH hs_oh
    (unaryIterCtrl (Var := Var) v (fun c val ↦
      if h : (QRegister.singleton c).DisjointWires rOH then czFanout c rOH h val
      else .identity) b ctrl rIdx rAnc lo len hlen hbound hc_idx hc_anc hi_anc tbl)

theorem count_T_phaseOracleN {Var : Type} {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ) :
    (phaseOracleN (Var := Var) v hru ctrl rSel rOH rIdx rAnc lo len hlen hbound
      hs_oh hc_idx hc_anc hi_anc tbl).count PrimitiveGate.T =
      4 * (2 ^ ru - 2) + 4 * (len - 1) := by
  unfold phaseOracleN
  rw [count_T_oneHotBracketN, count_T_unaryIterCtrl v _ (fun c val ↦ by
    split_ifs with h
    · exact count_czFanout c rOH h val PrimitiveGate.T (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    · simp)]

theorem count_TOFF_phaseOracleN {Var : Type} {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (tbl : ℕ → ℕ) :
    (phaseOracleN (Var := Var) v hru ctrl rSel rOH rIdx rAnc lo len hlen hbound
      hs_oh hc_idx hc_anc hi_anc tbl).count PrimitiveGate.TOFF = 0 := by
  unfold phaseOracleN
  apply count_TOFF_oneHotBracketN
  exact count_TOFF_unaryIterCtrl v _ (fun c val ↦ by
    split_ifs with h
    · exact count_czFanout c rOH h val PrimitiveGate.TOFF (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    · simp) ..

/-- Exact diagonal `{±1}` unitary realized by `phaseOracleN` on `({ctrl} ⊕ rIdx) ⊕ rSel`:
if `ctrl = 1`, multiplies by `(-1) ^ (tbl (unaryIterEffIdx b lo len rIdx)).testBit (bitsVal rSel)`! -/
noncomputable def phaseOracleUnitary (b ru lo len : ℕ) (tbl : ℕ → ℕ) :
    Unitary (2 ^ ((1 + b) + ru)) :=
  signDiagUnitary (fun γ ↦
    let ctrl := γ (Fin.castAdd ru (Fin.castAdd b 0))
    let idx := unaryIterEffIdx b lo len (fun i ↦ γ (Fin.castAdd ru (Fin.natAdd 1 i)))
    let sel := bitsVal (fun i ↦ γ (Fin.natAdd (1 + b) i))
    if ctrl = 1 ∧ (tbl idx).testBit sel then -1 else 1)
    (fun _ ↦ by dsimp only; split_ifs <;> simp)

open Classical in
/-- Exact `CleanSim` for `phaseOracleN`: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`,
clean scratch `rOH ⊕ rAnc` (reusing already-reset trash wires for `rOH`!). -/
theorem phaseOracleN_cleanSim {Var : Type} [DecidableEq Var] {ru b n : ℕ} (v : Var)
    (hru : 1 ≤ ru) (ctrl : Wire n)
    (rSel : QRegister ru n) (rOH : QRegister (2 ^ ru) n)
    (rIdx rAnc : QRegister b n)
    (lo len : ℕ) (hlen : 0 < len) (hbound : len ≤ 2 ^ b)
    (hs_oh : rSel.DisjointWires rOH)
    (hc_idx : (QRegister.singleton ctrl).DisjointWires rIdx)
    (hc_anc : (QRegister.singleton ctrl).DisjointWires rAnc)
    (hi_anc : rIdx.DisjointWires rAnc)
    (hc_sel : (QRegister.singleton ctrl).DisjointWires rSel)
    (hc_oh : (QRegister.singleton ctrl).DisjointWires rOH)
    (hi_sel : rIdx.DisjointWires rSel)
    (hi_oh : rIdx.DisjointWires rOH)
    (ha_sel : rAnc.DisjointWires rSel)
    (ha_oh : rAnc.DisjointWires rOH)
    (tbl : ℕ → ℕ) :
    let rExtra := (QRegister.singleton ctrl).concat rIdx hc_idx
    have h_ea : rExtra.DisjointWires rSel := disjoint_concat_left hc_idx hc_sel hi_sel
    have h_or : rOH.DisjointWires rAnc := ha_oh.symm
    CleanSim (rExtra.concat rSel h_ea) (rOH.concat rAnc h_or)
      (phaseOracleUnitary b ru lo len tbl)
      (phaseOracleN v hru ctrl rSel rOH rIdx rAnc lo len hlen hbound
        hs_oh hc_idx hc_anc hi_anc tbl) := by
  intro rExtra h_ea h_or
  have h_eo : rExtra.DisjointWires rOH := disjoint_concat_left hc_idx hc_oh hi_oh
  have h_er : rExtra.DisjointWires rAnc := disjoint_concat_left hc_idx hc_anc hi_anc
  have hcz := unaryIterCZ_cleanSim (Var := Var) v rOH b ctrl rIdx rAnc lo len hlen hbound
    hc_idx hc_anc hi_anc hc_oh hi_oh ha_oh tbl
  -- Rewrite `phaseEffUnitary` as `signDiagUnitary` on `rExtra ⊕ (rSel ⊕ rOH)` (ignoring `rSel`)!
  let rBodySrc := (QRegister.singleton ctrl).concat (rIdx.concat rOH hi_oh)
    (disjoint_concat_right hi_oh hc_idx hc_oh)
  let rBodyDst := rExtra.concat (rSel.concat rOH hs_oh) (disjoint_concat_right hs_oh h_ea h_eo)
  let rEmb : QRegister (1 + (b + 2 ^ ru)) ((1 + b) + (ru + 2 ^ ru)) :=
    { wires := ⟨fun idx ↦
        if h0 : idx.val < 1 then Fin.castAdd _ (Fin.castAdd b ⟨idx.val, h0⟩)
        else if h1 : idx.val < 1 + b then Fin.castAdd _ (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩)
        else Fin.natAdd (1 + b) (Fin.natAdd ru ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩),
      fun x y hxy ↦ by
        by_cases hx0 : x.val < 1 <;> by_cases hy0 : y.val < 1
        · exact Fin.ext (by omega)
        · by_cases hy1 : y.val < 1 + b
          · simp only [dif_pos hx0, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_pos hx0, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · by_cases hx1 : x.val < 1 + b
          · simp only [dif_neg hx0, dif_pos hx1, dif_pos hy0] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_pos hy0] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · by_cases hx1 : x.val < 1 + b <;> by_cases hy1 : y.val < 1 + b
          · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact Fin.ext (by omega)
          · simp only [dif_neg hx0, dif_pos hx1, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_pos hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [dif_neg hx0, dif_neg hx1, dif_neg hy0, dif_neg hy1] at hxy
            have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩ }
  have hcomp : ∀ idx, rBodySrc idx = rBodyDst (rEmb idx) := by
    intro idx
    by_cases h0 : idx.val < 1
    · change _ = rBodyDst (if h : idx.val < 1 then _ else _); rw [dif_pos h0]
      have hi : idx = Fin.castAdd (b + 2 ^ ru) ⟨idx.val, h0⟩ := Fin.ext rfl
      calc rBodySrc idx = (QRegister.singleton ctrl) ⟨idx.val, h0⟩ :=
            (congrArg _ hi).trans (QRegister.concat_apply_left ..)
        _ = rExtra (Fin.castAdd b ⟨idx.val, h0⟩) := (QRegister.concat_apply_left ..).symm
        _ = rBodyDst _ := (QRegister.concat_apply_left ..).symm
    · by_cases h1 : idx.val < 1 + b
      · change _ = rBodyDst (if h : idx.val < 1 then _ else if h' : idx.val < 1 + b then _ else _)
        rw [dif_neg h0, dif_pos h1]
        have hi : idx = Fin.natAdd 1 (Fin.castAdd (2 ^ ru) ⟨idx.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
        calc rBodySrc idx = rIdx ⟨idx.val - 1, by omega⟩ :=
              ((congrArg _ hi).trans (QRegister.concat_apply_right ..)).trans (QRegister.concat_apply_left ..)
          _ = rExtra (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩) := (QRegister.concat_apply_right ..).symm
          _ = rBodyDst _ := (QRegister.concat_apply_left ..).symm
      · change _ = rBodyDst (if h : idx.val < 1 then _ else if h' : idx.val < 1 + b then _ else _)
        rw [dif_neg h0, dif_neg h1]
        have hi : idx = Fin.natAdd 1 (Fin.natAdd b ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        calc rBodySrc idx = rOH ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩ :=
              ((congrArg _ hi).trans (QRegister.concat_apply_right ..)).trans (QRegister.concat_apply_right ..)
          _ = (rSel.concat rOH hs_oh) (Fin.natAdd ru ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩) :=
                (QRegister.concat_apply_right ..).symm
          _ = rBodyDst _ := (QRegister.concat_apply_right ..).symm
  have hcz_lift := CleanSim.ofSubTarget rEmb hcomp hcz
  let φ : BitAssignment ((1 + b) + (ru + 2 ^ ru)) → ℂ := fun γ ↦
    let idx := unaryIterEffIdx b lo len (fun i ↦ γ (Fin.castAdd (ru + 2 ^ ru) (Fin.natAdd 1 i)))
    if γ (Fin.castAdd (ru + 2 ^ ru) (Fin.castAdd b 0)) = 1 then
      (-1 : ℂ) ^ (∑ j : Fin (2 ^ ru),
        if (tbl idx).testBit j.val then (γ (Fin.natAdd (1 + b) (Fin.natAdd ru j))).val else 0)
    else 1
  have hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1 := fun _ ↦ by
    dsimp only [φ]; split_ifs
    · exact neg_one_pow_eq_or ℂ _
    · exact Or.inl rfl
  have hφ_eq : rEmb.embedUnitary (phaseEffUnitary b (2 ^ ru) lo len tbl) = signDiagUnitary φ hφ := by
    let iCtrl : Wire ((1 + b) + (ru + 2 ^ ru)) := Fin.castAdd (ru + 2 ^ ru) (Fin.castAdd b 0)
    let rI : QRegister b ((1 + b) + (ru + 2 ^ ru)) :=
      { wires := ⟨fun i ↦ Fin.castAdd (ru + 2 ^ ru) (Fin.natAdd 1 i),
          fun x y h ↦ Fin.ext (by
            have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; exact hv)⟩ }
    let rO : QRegister (2 ^ ru) ((1 + b) + (ru + 2 ^ ru)) :=
      { wires := ⟨fun j ↦ Fin.natAdd (1 + b) (Fin.natAdd ru j),
          fun x y h ↦ Fin.ext (by
            have hv := congrArg Fin.val h; simp [Fin.val_natAdd] at hv; exact hv)⟩ }
    have hci_e : (QRegister.singleton iCtrl).DisjointWires rI := by
      rw [QRegister.disjoint_iff]; intro a c; rw [QRegister.singleton_apply]
      intro h; have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 + c.val at hv; omega
    have hco_e : (QRegister.singleton iCtrl).DisjointWires rO := by
      rw [QRegister.disjoint_iff]; intro a c; rw [QRegister.singleton_apply]
      intro h; have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 + b + (ru + c.val) at hv; omega
    have hio_e : rI.DisjointWires rO := by
      rw [QRegister.disjoint_iff]; intro a c
      intro h; have hv := congrArg Fin.val h
      change 1 + a.val = 1 + b + (ru + c.val) at hv
      have ha := a.isLt; omega
    have hrEmb_eq : rEmb = (QRegister.singleton iCtrl).concat (rI.concat rO hio_e)
        (disjoint_concat_right hio_e hci_e hco_e) := by
      have hw_eq : ∀ idx, rEmb idx = ((QRegister.singleton iCtrl).concat (rI.concat rO hio_e)
          (disjoint_concat_right hio_e hci_e hco_e)) idx := fun idx ↦ by
        by_cases h0 : idx.val < 1
        · have hi : idx = Fin.castAdd (b + 2 ^ ru) ⟨idx.val, h0⟩ := Fin.ext rfl
          have : idx.val = 0 := by omega
          calc rEmb idx = Fin.castAdd (ru + 2 ^ ru) (Fin.castAdd b ⟨idx.val, h0⟩) := by
                  change (if h : idx.val < 1 then _ else _) = _; rw [dif_pos h0]
            _ = iCtrl := Fin.ext (by simp [iCtrl, Fin.val_castAdd, this])
            _ = (QRegister.singleton iCtrl) ⟨idx.val, h0⟩ := rfl
            _ = ((QRegister.singleton iCtrl).concat _ _) (Fin.castAdd (b + 2 ^ ru) ⟨idx.val, h0⟩) :=
                  (QRegister.concat_apply_left ..).symm
            _ = ((QRegister.singleton iCtrl).concat _ _) idx := congrArg _ hi.symm
        · by_cases h1 : idx.val < 1 + b
          · have hi : idx = Fin.natAdd 1 (Fin.castAdd (2 ^ ru) ⟨idx.val - 1, by omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            calc rEmb idx = Fin.castAdd (ru + 2 ^ ru) (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩) := by
                    change (if h : idx.val < 1 then _ else if h' : idx.val < 1 + b then _ else _) = _
                    rw [dif_neg h0, dif_pos h1]
              _ = rI ⟨idx.val - 1, by omega⟩ := rfl
              _ = (rI.concat rO hio_e) (Fin.castAdd (2 ^ ru) ⟨idx.val - 1, by omega⟩) :=
                    (QRegister.concat_apply_left ..).symm
              _ = ((QRegister.singleton iCtrl).concat _ _) (Fin.natAdd 1 (Fin.castAdd (2 ^ ru) ⟨idx.val - 1, by omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton iCtrl).concat _ _) idx := congrArg _ hi.symm
          · have hi : idx = Fin.natAdd 1 (Fin.natAdd b ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            calc rEmb idx = Fin.natAdd (1 + b) (Fin.natAdd ru ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩) := by
                    change (if h : idx.val < 1 then _ else if h' : idx.val < 1 + b then _ else _) = _
                    rw [dif_neg h0, dif_neg h1]
              _ = rO ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩ := rfl
              _ = (rI.concat rO hio_e) (Fin.natAdd b ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton iCtrl).concat _ _) (Fin.natAdd 1 (Fin.natAdd b ⟨idx.val - (1 + b), by have := idx.isLt; omega⟩)) :=
                    (QRegister.concat_apply_right ..).symm
              _ = ((QRegister.singleton iCtrl).concat _ _) idx := congrArg _ hi.symm
      exact congrArg QRegister.mk (Function.Embedding.ext hw_eq)
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [hrEmb_eq, ket_phaseEffUnitary iCtrl rI rO hci_e hco_e hio_e lo len tbl γ]
    have hR := ket_signDiagUnitary (QRegister.whole ((1 + b) + (ru + 2 ^ ru))) φ hφ γ
    rw [QRegister.whole_embedUnitary] at hR; rw [hR]
    rfl
  have hbr := oneHotBracketN_extra_diag_cleanSim v rExtra ru hru rSel rOH rAnc
    hs_oh h_ea h_eo h_er ha_sel.symm ha_oh.symm φ hφ (fun Θ hΘ ↦ by
      have hs := hcz_lift Θ hΘ; rwa [hφ_eq] at hs)
  have hfinal_U : signDiagUnitary (fun γ ↦ φ (Fin.addCases (fun i ↦ γ (Fin.castAdd ru i))
      (oneHotAssign ru (fun i ↦ γ (Fin.natAdd (1 + b) i))))) (fun γ ↦ hφ _) =
      phaseOracleUnitary b ru lo len tbl := by
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    have hL := ket_signDiagUnitary (QRegister.whole ((1 + b) + ru))
      (fun γ ↦ φ (Fin.addCases (fun i ↦ γ (Fin.castAdd ru i))
        (oneHotAssign ru (fun i ↦ γ (Fin.natAdd (1 + b) i)))))
      (fun γ ↦ hφ _) γ
    have hR := ket_signDiagUnitary (QRegister.whole ((1 + b) + ru))
      (fun γ ↦
        let ctrl := γ (Fin.castAdd ru (Fin.castAdd b 0))
        let idx := unaryIterEffIdx b lo len (fun i ↦ γ (Fin.castAdd ru (Fin.natAdd 1 i)))
        let sel := bitsVal (fun i ↦ γ (Fin.natAdd (1 + b) i))
        if ctrl = 1 ∧ (tbl idx).testBit sel then -1 else 1)
      (fun _ ↦ by dsimp only; split_ifs <;> simp) γ
    unfold phaseOracleUnitary
    rw [QRegister.whole_embedUnitary] at hL hR; rw [hL, hR]
    congr 1; dsimp only [φ]
    simp only [Fin.addCases_left, Fin.addCases_right]
    set sel := bitsVal (fun i : Fin ru ↦ γ (Fin.natAdd (1 + b) i))
    have hsel_lt : sel < 2 ^ ru := bitsVal_lt _
    have hsum : (∑ j : Fin (2 ^ ru),
        if (tbl (unaryIterEffIdx b lo len (fun i ↦ γ (Fin.castAdd ru (Fin.natAdd 1 i))))).testBit j.val then
          (oneHotAssign ru (fun i ↦ γ (Fin.natAdd (1 + b) i)) (Fin.natAdd ru j)).val else 0) =
        if (tbl (unaryIterEffIdx b lo len (fun i ↦ γ (Fin.castAdd ru (Fin.natAdd 1 i))))).testBit sel then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨sel, hsel_lt⟩]
      · unfold oneHotAssign; simp [Fin.val_natAdd, ZMod.val_one, sel]
      · intro j _ hne
        have hjne : j.val ≠ sel := fun h ↦ hne (Fin.ext h)
        unfold oneHotAssign; simp [Fin.val_natAdd, hjne, ZMod.val_zero, sel]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hwhole_eq : ∀ x, γ ((QRegister.whole ((1 + b) + ru)).wires x) = γ x := fun _ ↦ rfl
    simp_rw [hwhole_eq]
    by_cases hc : γ (Fin.castAdd ru (Fin.castAdd b 0)) = 1
    · rw [if_pos hc, hsum]
      by_cases ht : (tbl (unaryIterEffIdx b lo len (fun i ↦ γ (Fin.castAdd ru (Fin.natAdd 1 i))))).testBit sel = true
      · rw [if_pos ht, if_pos ⟨hc, ht⟩]; norm_num
      · rw [if_neg ht, if_neg (fun h ↦ ht h.2)]; norm_num
    · rw [if_neg hc, if_neg (fun h ↦ hc h.1)]
  unfold phaseOracleN; intro Θ hΘ; rw [hfinal_U] at hbr; exact hbr Θ hΘ

end QuantumComputation.THC
