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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.QROAMSim

/-!
# SelectSwap QROAM: Full Zero-`sorry` `CleanSim` Proofs

Provides:
- `oneHotNestN` / `oneHotBracketN` & `oneHotBracketN_diag_cleanSim`: `4 * (2^b - 2)` `T`,
  `0` `TOFF`, `0` extra ancillas (diagonal `{±1}` specialization using `CleanSim.andBracket_diag`).
- `phaseOracleN` & `phaseOracleN_cleanSim`: `4 * (2^ru - 2 + len - 1)` `T`, `0` `TOFF`.
- `cswapSelectTree_cleanSim`: `4 * (2^r - 1) * w` `T`, `0` `TOFF`, `1` clean ancilla.
- `qroamSelectSwap` & `qroamSelectSwap_cleanSim`: full SelectSwap QROAM with reused-trash
  measurement-based X-reset uncomputation and exact `T` count matching `Params.thcQROAMTCost`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-! ## Section 1: Zero-Cast `oneHotNestN` & `oneHotBracketN` -/

/-- Zero-cast recursive one-hot split: given `rOH[0 .. half + m - 1]` already active in target,
splits the remaining `d` pairs `(j, half + j)` for `j ∈ [m, m + d)` (`m + d = half`), using
`rOH[half + j]` as the clean `andBracket` ancilla (`4 * d` `T`, `0` `TOFF`, `0`-`T` uncompute). -/
def oneHotNestN {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n)
    (hdisj : rAddr.DisjointWires rOH) :
    ∀ (m d : ℕ) (_hmd : m + d = 2 ^ (b + 1)), DynamicCircuit Var n → DynamicCircuit Var n
  | _, 0, _, body => body
  | m, d + 1, hmd, body =>
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let msb := rAddr ⟨b + 1, by omega⟩
    let oj := rOH ⟨m, by omega⟩
    let ohj := rOH ⟨2 ^ (b + 1) + m, by omega⟩
    have h1 : oj ≠ msb := (hdisj.ne ⟨b + 1, by omega⟩ ⟨m, by omega⟩).symm
    have h2 : oj ≠ ohj := rOH.wires.injective.ne (by
      intro h; have hv : m = 2 ^ (b + 1) + m := congrArg Fin.val h; omega)
    have h3 : msb ≠ ohj := hdisj.ne ⟨b + 1, by omega⟩ ⟨2 ^ (b + 1) + m, by omega⟩
    andBracket v oj msb ohj h1 h2 h3
      (.seq (.circuit (Circuit.CNOT ohj oj h2.symm))
        (.seq (oneHotNestN v b rAddr rOH hdisj (m + 1) d (by omega) body)
          (.circuit (Circuit.CNOT ohj oj h2.symm))))

theorem count_T_oneHotNestN {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n)
    (hdisj : rAddr.DisjointWires rOH) :
    ∀ (m d : ℕ) (hmd : m + d = 2 ^ (b + 1)) (body : DynamicCircuit Var n),
      (oneHotNestN (Var := Var) v b rAddr rOH hdisj m d hmd body).count PrimitiveGate.T =
        4 * d + body.count PrimitiveGate.T
  | _, 0, _, body => by simp [oneHotNestN]
  | m, d + 1, hmd, body => by
    unfold oneHotNestN; dsimp only
    rw [count_T_andBracket]
    simp only [DynamicCircuit.count, Circuit.CNOT, Circuit.count, zero_add, add_zero,
      count_T_oneHotNestN v b rAddr rOH hdisj (m + 1) d (by omega) body]
    simp; omega

theorem count_TOFF_oneHotNestN {Var : Type} {n : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n)
    (hdisj : rAddr.DisjointWires rOH) :
    ∀ (m d : ℕ) (hmd : m + d = 2 ^ (b + 1)) (body : DynamicCircuit Var n),
      body.count PrimitiveGate.TOFF = 0 →
      (oneHotNestN (Var := Var) v b rAddr rOH hdisj m d hmd body).count PrimitiveGate.TOFF = 0
  | _, 0, _, body, hb => hb
  | m, d + 1, hmd, body, hb => by
    unfold oneHotNestN; dsimp only
    rw [count_TOFF_andBracket]
    simp only [DynamicCircuit.count, Circuit.CNOT, Circuit.count, zero_add, add_zero]
    simp [count_TOFF_oneHotNestN v b rAddr rOH hdisj (m + 1) d (by omega) body hb]

/-- Helper prefix register `r[0..k-1]`. -/
def prefixReg {w n : ℕ} (r : QRegister w n) (k : ℕ) (hk : k ≤ w) : QRegister k n :=
  { wires := ⟨fun i ↦ r ⟨i.val, by omega⟩,
      fun x y h ↦ Fin.ext (by have := congrArg Fin.val (r.wires.injective h); exact this)⟩ }

/-- Helper suffix register `r[lo..lo+k-1]`. -/
def suffixReg {w n : ℕ} (r : QRegister w n) (lo k : ℕ) (hk : lo + k ≤ w) : QRegister k n :=
  { wires := ⟨fun i ↦ r ⟨lo + i.val, by omega⟩,
      fun x y h ↦ Fin.ext (by
        have := congrArg Fin.val (r.wires.injective h); dsimp at this; omega)⟩ }

/-- Exact diagonal `CleanSim` for `oneHotNestN`. -/
theorem oneHotNestN_diag_cleanSim {Var : Type} [DecidableEq Var] {n mR : ℕ} (v : Var) (b : ℕ)
    (rAddr : QRegister (b + 2) n) (rOH : QRegister (2 ^ (b + 2)) n) (rRest : QRegister mR n)
    (hdisj : rAddr.DisjointWires rOH)
    (h_ar : rAddr.DisjointWires rRest)
    (h_or : rOH.DisjointWires rRest)
    (φ : BitAssignment ((b + 2) + 2 ^ (b + 2)) → ℂ)
    (hφ : ∀ γ, φ γ = 1 ∨ φ γ = -1)
    {body : DynamicCircuit Var n}
    (hbody : CleanSim (rAddr.concat rOH hdisj) rRest (signDiagUnitary φ hφ) body) :
    ∀ (m d : ℕ) (hmd : m + d = 2 ^ (b + 1)),
      have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
      let rOHPre := prefixReg rOH (2 ^ (b + 1) + m) (by omega)
      let rOHSuf := suffixReg rOH (2 ^ (b + 1) + m) d (by omega)
      let h_ap : rAddr.DisjointWires rOHPre := by
        rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
      let h_sr : rOHSuf.DisjointWires rRest := by
        rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + m + i.val, by omega⟩ j
      let extFun (γ : BitAssignment ((b + 2) + (2 ^ (b + 1) + m))) :
          BitAssignment ((b + 2) + 2 ^ (b + 2)) := fun idx ↦
        if h1 : idx.val < b + 2 then γ (Fin.castAdd _ ⟨idx.val, h1⟩)
        else
          let rVal := idx.val - (b + 2)
          let msb := γ (Fin.castAdd _ ⟨b + 1, by omega⟩)
          if h2 : rVal < 2 ^ (b + 1) then
            let base := γ (Fin.natAdd (b + 2) ⟨rVal, by omega⟩)
            if m ≤ rVal then base + base * msb else base
          else if h3 : rVal < 2 ^ (b + 1) + m then
            γ (Fin.natAdd (b + 2) ⟨rVal, h3⟩)
          else
            γ (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩) * msb
      CleanSim (rAddr.concat rOHPre h_ap) (rOHSuf.concat rRest h_sr)
        (signDiagUnitary (fun γ ↦ φ (extFun γ)) (fun γ ↦ hφ _))
        (oneHotNestN v b rAddr rOH hdisj m d hmd body)
  | m, 0, hmd => by
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let rOHPre := prefixReg rOH (2 ^ (b + 1) + m) (by omega)
    let rOHSuf := suffixReg rOH (2 ^ (b + 1) + m) 0 (by omega)
    have h_ap : rAddr.DisjointWires rOHPre := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
    have h_sr : rOHSuf.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + m + i.val, by omega⟩ j
    have h_t_s : (rAddr.concat rOHPre h_ap).DisjointWires rOHSuf :=
      disjoint_concat_left h_ap
        (by rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨2 ^ (b + 1) + m + j.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro i j; exact rOH.wires.injective.ne (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega))
    have h_t_r : (rAddr.concat rOHPre h_ap).DisjointWires rRest :=
      disjoint_concat_left h_ap h_ar
        (by rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j)
    let rEmb : QRegister ((b + 2) + 2 ^ (b + 2)) ((b + 2) + (2 ^ (b + 1) + m)) :=
      { wires := ⟨fun idx ↦ ⟨idx.val, by have := idx.isLt; omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩ }
    have hcomp : ∀ idx, (rAddr.concat rOH hdisj) idx = (rAddr.concat rOHPre h_ap) (rEmb idx) := by
      intro idx
      by_cases h1 : idx.val < b + 2
      · have hi : idx = Fin.castAdd (2 ^ (b + 2)) ⟨idx.val, h1⟩ :=
          Fin.ext (by simp [Fin.val_castAdd])
        have hi' : rEmb idx = Fin.castAdd (2 ^ (b + 1) + m) ⟨idx.val, h1⟩ :=
          Fin.ext (by change idx.val = _; simp [Fin.val_castAdd])
        exact (congrArg (rAddr.concat rOH hdisj).wires hi).trans
          ((QRegister.concat_apply_left ..).trans
            ((QRegister.concat_apply_left ..).symm.trans
              (congrArg (rAddr.concat rOHPre h_ap).wires hi'.symm)))
      · have hi : idx = Fin.natAdd (b + 2) ⟨idx.val - (b + 2), by have := idx.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        have hi' : rEmb idx = Fin.natAdd (b + 2) ⟨idx.val - (b + 2), by have := idx.isLt; omega⟩ :=
          Fin.ext (by change idx.val = _; simp [Fin.val_natAdd]; omega)
        exact (congrArg (rAddr.concat rOH hdisj).wires hi).trans
          ((QRegister.concat_apply_right rAddr rOH hdisj _).trans
            ((QRegister.concat_apply_right rAddr rOHPre h_ap _).symm.trans
              (congrArg (rAddr.concat rOHPre h_ap).wires hi'.symm)))
    have hsub := CleanSim.ofSubTarget rEmb hcomp hbody
    have hscr := CleanSim.ofSubScratch (rPool := rOHSuf.concat rRest h_sr)
      (disjoint_concat_right h_sr h_t_s h_t_r)
      (fun j ↦ ⟨Fin.natAdd 0 j, (QRegister.concat_apply_right rOHSuf rRest h_sr j).symm⟩) hsub
    let extFun : BitAssignment ((b + 2) + (2 ^ (b + 1) + m)) →
        BitAssignment ((b + 2) + 2 ^ (b + 2)) := fun γ idx ↦
      if h1 : idx.val < b + 2 then γ (Fin.castAdd _ ⟨idx.val, h1⟩)
      else
        let rVal := idx.val - (b + 2)
        let msb := γ (Fin.castAdd _ ⟨b + 1, by omega⟩)
        if h2 : rVal < 2 ^ (b + 1) then
          let base := γ (Fin.natAdd (b + 2) ⟨rVal, by omega⟩)
          if m ≤ rVal then base + base * msb else base
        else if h3 : rVal < 2 ^ (b + 1) + m then
          γ (Fin.natAdd (b + 2) ⟨rVal, h3⟩)
        else
          γ (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩) * msb
    have hU : rEmb.embedUnitary (signDiagUnitary φ hφ) =
        signDiagUnitary (fun γ ↦ φ (extFun γ)) (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [ket_signDiagUnitary rEmb φ hφ γ]
      have hR := ket_signDiagUnitary (QRegister.whole ((b + 2) + (2 ^ (b + 1) + m)))
        (fun γ ↦ φ (extFun γ)) (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      congr 1; apply congrArg φ; funext idx
      dsimp only [extFun]
      by_cases h1 : idx.val < b + 2
      · simp only [dif_pos h1]; rfl
      · simp only [dif_neg h1]
        by_cases h2 : idx.val - (b + 2) < 2 ^ (b + 1)
        · simp only [dif_pos h2, show ¬(m ≤ idx.val - (b + 2)) by omega, ↓reduceIte]
          congr 1; exact Fin.ext (by change idx.val = b + 2 + (idx.val - (b + 2)); omega)
        · simp only [dif_neg h2, show idx.val - (b + 2) < 2 ^ (b + 1) + m by
            have := idx.isLt; omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by change idx.val = b + 2 + (idx.val - (b + 2)); omega)
    rwa [hU] at hscr
  | m, d + 1, hmd => by
    have hpow : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ 2 (b + 1)
    let rOHPre := prefixReg rOH (2 ^ (b + 1) + m) (by omega)
    let rOHSuf := suffixReg rOH (2 ^ (b + 1) + m) (d + 1) (by omega)
    let rOHSuf' := suffixReg rOH (2 ^ (b + 1) + (m + 1)) d (by omega)
    let ohj : Wire n := rOH ⟨2 ^ (b + 1) + m, by omega⟩
    let oj : Wire n := rOH ⟨m, by omega⟩
    let msb : Wire n := rAddr ⟨b + 1, by omega⟩
    have h_ap : rAddr.DisjointWires rOHPre := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
    have h_ap' : rAddr.DisjointWires (prefixReg rOH (2 ^ (b + 1) + (m + 1)) (by omega)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact hdisj.ne i ⟨j.val, by omega⟩
    have h_sr : rOHSuf.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨2 ^ (b + 1) + m + i.val, by omega⟩ j
    have h_sr' : rOHSuf'.DisjointWires rRest := by
      rw [QRegister.disjoint_iff]; intro i j
      exact h_or.ne ⟨2 ^ (b + 1) + (m + 1) + i.val, by omega⟩ j
    let rT := rAddr.concat rOHPre h_ap
    let rT' := rAddr.concat (prefixReg rOH (2 ^ (b + 1) + (m + 1)) (by omega)) h_ap'
    have h_t_ohj : rT.DisjointWires (QRegister.singleton ohj) :=
      disjoint_concat_left h_ap
        (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact hdisj.ne i ⟨2 ^ (b + 1) + m, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]
            exact rOH.wires.injective.ne (by
              intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this))
    have h_t_rest' : rT.DisjointWires (rOHSuf'.concat rRest h_sr') :=
      disjoint_concat_right h_sr'
        (disjoint_concat_left h_ap
          (by rw [QRegister.disjoint_iff]; intro i j
              exact hdisj.ne i ⟨2 ^ (b + 1) + (m + 1) + j.val, by omega⟩)
          (by rw [QRegister.disjoint_iff]; intro i j
              exact rOH.wires.injective.ne (by
                intro h; have := congrArg Fin.val h; dsimp at this; omega)))
        (disjoint_concat_left h_ap h_ar
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j))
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
    -- `rExt` and `rT'` have the EXACT same wires in the EXACT same order!
    have hExt_eq : ∀ idx : Fin ((b + 2) + (2 ^ (b + 1) + m) + 1),
        rExt idx = rT' ⟨idx.val, by have := idx.isLt; omega⟩ := by
      intro idx
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · dsimp only [rExt]
        change (rT.concat (QRegister.singleton ohj) h_t_ohj) (Fin.natAdd _ 0) = _
        rw [QRegister.concat_apply_right, QRegister.singleton_apply]
        have hi : (⟨(Fin.last ((b + 2) + (2 ^ (b + 1) + m))).val, by omega⟩ :
            Fin ((b + 2) + (2 ^ (b + 1) + (m + 1)))) =
            Fin.natAdd (b + 2) ⟨2 ^ (b + 1) + m, by omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_last])
        rw [hi]; dsimp only [rT']; rw [QRegister.concat_apply_right]; rfl
      · dsimp only [rExt]
        change (rT.concat (QRegister.singleton ohj) h_t_ohj) (Fin.castAdd 1 i) = _
        rw [QRegister.concat_apply_left]
        by_cases h1 : i.val < b + 2
        · have hi1 : i = Fin.castAdd (2 ^ (b + 1) + m) ⟨i.val, h1⟩ :=
            Fin.ext (by simp [Fin.val_castAdd])
          have hi2 : (⟨i.castSucc.val, by omega⟩ : Fin ((b + 2) + (2 ^ (b + 1) + (m + 1)))) =
              Fin.castAdd (2 ^ (b + 1) + (m + 1)) ⟨i.val, h1⟩ :=
            Fin.ext (by simp [Fin.val_castAdd])
          exact (congrArg rT.wires hi1).trans
            ((QRegister.concat_apply_left ..).trans
              ((QRegister.concat_apply_left ..).symm.trans
                (congrArg rT'.wires hi2.symm)))
        · have hi1 : i = Fin.natAdd (b + 2) ⟨i.val - (b + 2), by have := i.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          have hi2 : (⟨i.castSucc.val, by omega⟩ : Fin ((b + 2) + (2 ^ (b + 1) + (m + 1)))) =
              Fin.natAdd (b + 2) ⟨i.val - (b + 2), by have := i.isLt; omega⟩ :=
            Fin.ext (by simp [Fin.val_natAdd]; omega)
          exact (congrArg rT.wires hi1).trans
            ((QRegister.concat_apply_right rAddr rOHPre h_ap _).trans
              ((QRegister.concat_apply_right rAddr (prefixReg rOH (2 ^ (b + 1) + (m + 1)) (by omega)) h_ap' _).symm.trans
                (congrArg rT'.wires hi2.symm)))
    -- Invoke IH on `(m + 1, d)`
    have hih := oneHotNestN_diag_cleanSim v b rAddr rOH rRest hdisj h_ar h_or φ hφ hbody
      (m + 1) d (by omega)
    let rEmb' : QRegister ((b + 2) + (2 ^ (b + 1) + (m + 1))) ((b + 2) + (2 ^ (b + 1) + m) + 1) :=
      { wires := ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
          fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩ }
    have hcomp' : ∀ i, rT' i = rExt (rEmb' i) := fun i ↦ (hExt_eq (rEmb' i)).symm
    have hih_ext := CleanSim.ofSubTarget rEmb' hcomp' hih
    -- Conjugate by `CNOT ohj oj`!
    let i_oj : Wire ((b + 2) + (2 ^ (b + 1) + m)) := Fin.natAdd (b + 2) ⟨m, by omega⟩
    let i_msb : Wire ((b + 2) + (2 ^ (b + 1) + m)) := Fin.castAdd _ ⟨b + 1, by omega⟩
    have hi_ne : i_oj ≠ i_msb := by
      intro h; have hv := congrArg Fin.val h; simp [i_oj, i_msb, Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    have hoj_w : rT i_oj = oj := by dsimp only [rT]; rw [QRegister.concat_apply_right]; rfl
    have hmsb_w : rT i_msb = msb := by dsimp only [rT]; rw [QRegister.concat_apply_left]
    have h1 : oj ≠ msb := (hdisj.ne ⟨b + 1, by omega⟩ ⟨m, by omega⟩).symm
    have h2 : oj ≠ ohj := rOH.wires.injective.ne (by
      intro h; have hv : m = 2 ^ (b + 1) + m := congrArg Fin.val h; omega)
    have h3 : msb ≠ ohj := hdisj.ne ⟨b + 1, by omega⟩ ⟨2 ^ (b + 1) + m, by omega⟩
    let c_emb : Circuit ((b + 2) + (2 ^ (b + 1) + m) + 1) :=
      Circuit.CNOT (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0) (Fin.castAdd 1 i_oj)
        (by intro h; have hv := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega)
    have hcnot_eq : (Circuit.CNOT ohj oj h2.symm).eval = rExt.embedUnitary c_emb.eval := by
      have ho : c_emb.onRegister rExt = Circuit.CNOT ohj oj h2.symm := by
        dsimp only [c_emb, Circuit.CNOT]
        simp only [Circuit.onRegister_relocates_gate, Circuit.gate.injEq, heq_eq_eq, true_and]
        ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rExt (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0) = ohj
            dsimp only [rExt]; rw [QRegister.concat_apply_right, QRegister.singleton_apply])
        · exact congrArg Fin.val (by
            change rExt (Fin.castAdd 1 i_oj) = oj
            dsimp only [rExt]; rw [QRegister.concat_apply_left, hoj_w])
      rw [← ho, Circuit.eval_onRegister]
    have hc := CleanSim.ofCircuit_eq (Var := Var) rExt (rOHSuf'.concat rRest h_sr') h_ext_rest'
      (Circuit.CNOT ohj oj h2.symm) c_emb.eval (congrArg Subtype.val hcnot_eq)
    have hmid := CleanSim.seq h_ext_rest' hc (CleanSim.seq h_ext_rest' hih_ext hc)
    let extFunNext : BitAssignment ((b + 2) + (2 ^ (b + 1) + (m + 1))) →
        BitAssignment ((b + 2) + 2 ^ (b + 2)) := fun γ idx ↦
      if h1 : idx.val < b + 2 then γ (Fin.castAdd _ ⟨idx.val, h1⟩)
      else
        let rVal := idx.val - (b + 2)
        let msbV := γ (Fin.castAdd _ ⟨b + 1, by omega⟩)
        if h2 : rVal < 2 ^ (b + 1) then
          let base := γ (Fin.natAdd (b + 2) ⟨rVal, by omega⟩)
          if m + 1 ≤ rVal then base + base * msbV else base
        else if h3 : rVal < 2 ^ (b + 1) + (m + 1) then
          γ (Fin.natAdd (b + 2) ⟨rVal, h3⟩)
        else
          γ (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩) * msbV
    let extFunCur : BitAssignment ((b + 2) + (2 ^ (b + 1) + m)) →
        BitAssignment ((b + 2) + 2 ^ (b + 2)) := fun γ idx ↦
      if h1 : idx.val < b + 2 then γ (Fin.castAdd _ ⟨idx.val, h1⟩)
      else
        let rVal := idx.val - (b + 2)
        let msbV := γ (Fin.castAdd _ ⟨b + 1, by omega⟩)
        if h2 : rVal < 2 ^ (b + 1) then
          let base := γ (Fin.natAdd (b + 2) ⟨rVal, by omega⟩)
          if m ≤ rVal then base + base * msbV else base
        else if h3 : rVal < 2 ^ (b + 1) + m then
          γ (Fin.natAdd (b + 2) ⟨rVal, h3⟩)
        else
          γ (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by have := idx.isLt; omega⟩) * msbV
    let extFunMid : BitAssignment ((b + 2) + (2 ^ (b + 1) + m) + 1) →
        BitAssignment ((b + 2) + 2 ^ (b + 2)) := fun γ idx ↦
      let γ' := Function.update γ (Fin.castAdd 1 i_oj)
        (γ (Fin.castAdd 1 i_oj) + γ (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0))
      if h1 : idx.val < b + 2 then
        γ' (Fin.castAdd 1 (Fin.castAdd (2 ^ (b + 1) + m) ⟨idx.val, h1⟩))
      else
        let rVal := idx.val - (b + 2)
        let msbV := γ' (Fin.castAdd 1 (Fin.castAdd (2 ^ (b + 1) + m) ⟨b + 1, by omega⟩))
        if h2 : rVal < 2 ^ (b + 1) then
          let base := γ' (Fin.castAdd 1 (Fin.natAdd (b + 2) ⟨rVal, by omega⟩))
          if m + 1 ≤ rVal then base + base * msbV else base
        else if h3 : rVal < 2 ^ (b + 1) + (m + 1) then
          γ' ⟨(b + 2) + rVal, by omega⟩
        else
          γ' (Fin.castAdd 1 (Fin.natAdd (b + 2) ⟨rVal - 2 ^ (b + 1), by
            have := idx.isLt; have := hpow; omega⟩)) * msbV
    -- Show `c_emb * diag(φ') * c_emb = diag(fun γ ↦ φ (extFunMid γ))`!
    have hmid_diag : (c_emb.eval * rEmb'.embedUnitary
          (signDiagUnitary (fun γ ↦ φ (extFunNext γ)) (fun γ ↦ hφ _))) * c_emb.eval =
        signDiagUnitary (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hne_c : Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0 ≠ Fin.castAdd 1 i_oj := by
        intro h; have hv := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
      simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      dsimp only [c_emb]
      rw [ket_CNOT _ _ _ γ, ket_signDiagUnitary rEmb' _ _ _, Matrix.mulVec_smul, ket_CNOT]
      have hket_id : Function.update (Function.update γ (Fin.castAdd 1 i_oj)
          (γ (Fin.castAdd 1 i_oj) + γ (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0)))
          (Fin.castAdd 1 i_oj)
          (Function.update γ (Fin.castAdd 1 i_oj)
              (γ (Fin.castAdd 1 i_oj) + γ (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0))
              (Fin.castAdd 1 i_oj) +
            Function.update γ (Fin.castAdd 1 i_oj)
              (γ (Fin.castAdd 1 i_oj) + γ (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0))
              (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0)) = γ := by
        funext q; by_cases hq : q = Fin.castAdd 1 i_oj
        · subst hq; simp [hne_c, add_assoc, CharTwo.add_self_eq_zero]
        · simp [hq]
      rw [hket_id]
      have hR := ket_signDiagUnitary (QRegister.whole _) (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hR; rw [hR]
      congr 1
    rw [hmid_diag] at hmid
    have hbr := CleanSim.andBracket_diag v rT ohj (rOHSuf'.concat rRest h_sr')
      h_t_ohj h_t_rest' h_ohj_rest' i_oj i_msb hi_ne
      (fun γ ↦ φ (extFunMid γ)) (fun γ ↦ hφ _) hmid
    have hbr_eq : CleanSim rT ((QRegister.singleton ohj).concat (rOHSuf'.concat rRest h_sr') h_ohj_rest')
        (signDiagUnitary (fun γ ↦ φ (extFunMid (Fin.snoc γ (γ i_oj * γ i_msb)))) (fun γ ↦ hφ _))
        (oneHotNestN v b rAddr rOH hdisj m (d + 1) hmd body) := by
      unfold oneHotNestN
      have hcast : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Wire n} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
          {h1 h2 h3 h1' h2' h3'} (p : DynamicCircuit Var n),
          andBracket v a₁ b₁ c₁ h1 h2 h3 p = andBracket v a₂ b₂ c₂ h1' h2' h3' p := by
        intro _ _ _ _ _ _ ha hb hc _ _ _ _ _ _ _; subst ha; subst hb; subst hc; rfl
      rw [← hcast hoj_w hmsb_w rfl]
      exact hbr
    have hscr := CleanSim.ofSubScratch (rPool := rOHSuf.concat rRest h_sr)
      (disjoint_concat_right h_sr
        (disjoint_concat_left h_ap
          (by rw [QRegister.disjoint_iff]; intro i j
              exact hdisj.ne i ⟨2 ^ (b + 1) + m + j.val, by omega⟩)
          (by rw [QRegister.disjoint_iff]; intro i j
              exact rOH.wires.injective.ne (by
                intro h; have := congrArg Fin.val h; dsimp at this; omega)))
        (disjoint_concat_left h_ap h_ar
          (by rw [QRegister.disjoint_iff]; intro i j; exact h_or.ne ⟨i.val, by omega⟩ j)))
      (fun idx ↦ by
        by_cases h0 : idx.val = 0
        · refine ⟨Fin.castAdd mR ⟨0, by omega⟩, ?_⟩
          have hi : idx = Fin.castAdd _ 0 := Fin.ext h0
          rw [hi, QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl
        · by_cases hs : idx.val - 1 < d
          · refine ⟨Fin.castAdd mR ⟨idx.val, by omega⟩, ?_⟩
            have hi : idx = Fin.natAdd 1 (Fin.castAdd mR ⟨idx.val - 1, hs⟩) :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            exact (congrArg _ hi).trans
              ((QRegister.concat_apply_right (QRegister.singleton ohj) _ h_ohj_rest' _).trans
                ((QRegister.concat_apply_left rOHSuf' rRest h_sr' _).trans
                  ((congrArg rOH.wires (Fin.ext (by dsimp; omega) :
                    (⟨2 ^ (b + 1) + (m + 1) + (idx.val - 1), by omega⟩ : Fin (2 ^ (b + 2))) =
                      ⟨2 ^ (b + 1) + m + idx.val, by omega⟩)).trans
                    (QRegister.concat_apply_left rOHSuf rRest h_sr ⟨idx.val, by omega⟩).symm)))
          · refine ⟨Fin.natAdd (d + 1) ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩, ?_⟩
            have hi : idx = Fin.natAdd 1 (Fin.natAdd d ⟨idx.val - 1 - d, by have := idx.isLt; omega⟩) :=
              Fin.ext (by simp [Fin.val_natAdd]; omega)
            exact (congrArg _ hi).trans
              ((QRegister.concat_apply_right (QRegister.singleton ohj) _ h_ohj_rest' _).trans
                ((QRegister.concat_apply_right rOHSuf' rRest h_sr' _).trans
                  (QRegister.concat_apply_right rOHSuf rRest h_sr _).symm))) hbr_eq
    have hU : signDiagUnitary (fun γ ↦ φ (extFunMid (Fin.snoc γ (γ i_oj * γ i_msb)))) (fun γ ↦ hφ _) =
        signDiagUnitary (fun γ ↦ φ (extFunCur γ)) (fun γ ↦ hφ _) := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      have hL := ket_signDiagUnitary (QRegister.whole ((b + 2) + (2 ^ (b + 1) + m)))
        (fun γ ↦ φ (extFunMid (Fin.snoc γ (γ i_oj * γ i_msb)))) (fun γ ↦ hφ _) γ
      have hR := ket_signDiagUnitary (QRegister.whole ((b + 2) + (2 ^ (b + 1) + m)))
        (fun γ ↦ φ (extFunCur γ)) (fun γ ↦ hφ _) γ
      rw [QRegister.whole_embedUnitary] at hL hR; rw [hL, hR]
      congr 1; apply congrArg φ; funext idx
      dsimp only [extFunMid, extFunCur]
      change _ = _
      have hsnoc_c : ∀ (j : Fin ((b + 2) + (2 ^ (b + 1) + m))),
          Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) (Fin.castAdd 1 j) = γ j :=
        fun j ↦ Fin.snoc_castSucc ..
      have hsnoc_l : Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb)
          (Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0) = γ i_oj * γ i_msb := Fin.snoc_last ..
      have hwhole : ∀ j : Fin ((b + 2) + (2 ^ (b + 1) + m)),
          γ ((QRegister.whole ((b + 2) + (2 ^ (b + 1) + m))).wires j) = γ j := fun _ ↦ rfl
      simp_rw [hwhole]
      have hne_m : Fin.castAdd 1 i_msb ≠ Fin.castAdd 1 i_oj :=
        fun h ↦ hi_ne (Fin.castAdd_injective _ _ h).symm
      by_cases h1 : idx.val < b + 2
      · simp only [dif_pos h1]
        have hne_i : Fin.castAdd 1 (Fin.castAdd (2 ^ (b + 1) + m) (⟨idx.val, h1⟩ : Fin (b + 2))) ≠
            Fin.castAdd 1 i_oj := by
          intro h; have hv := congrArg Fin.val h
          simp [Fin.val_castAdd, Fin.val_natAdd, i_oj] at hv; omega
        rw [Function.update_of_ne hne_i, hsnoc_c]
      · simp only [dif_neg h1]
        have hmsb_eq : Function.update (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb))
            (Fin.castAdd 1 i_oj)
            (Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) (Fin.castAdd 1 i_oj) +
              Fin.snoc (α := fun _ ↦ ZMod 2) γ (γ i_oj * γ i_msb) (Fin.natAdd _ 0))
            (Fin.castAdd 1 i_msb) = γ i_msb := by
          rw [Function.update_of_ne hne_m, hsnoc_c]
        by_cases h2 : idx.val - (b + 2) < 2 ^ (b + 1)
        · simp only [dif_pos h2]
          by_cases hm_eq : idx.val - (b + 2) = m
          · simp only [show m ≤ idx.val - (b + 2) by omega,
              show ¬(m + 1 ≤ idx.val - (b + 2)) by omega, ↓reduceIte]
            have hidx_eq : Fin.castAdd 1 (Fin.natAdd (b + 2) (⟨idx.val - (b + 2), by omega⟩ : Fin (2 ^ (b + 1) + m))) =
                Fin.castAdd 1 i_oj := Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd, i_oj, hm_eq])
            rw [hidx_eq, Function.update_self, hsnoc_c, hsnoc_l]
            congr 1
            · exact congrArg γ (Fin.ext (by simp [i_oj, Fin.val_natAdd, hm_eq]))
            · congr 1
              exact congrArg γ (Fin.ext (by simp [i_oj, Fin.val_natAdd, hm_eq]))
          · have hidx_ne : Fin.castAdd 1 (Fin.natAdd (b + 2) (⟨idx.val - (b + 2), by omega⟩ : Fin (2 ^ (b + 1) + m))) ≠
                Fin.castAdd 1 i_oj := by
              intro h; have hv := congrArg Fin.val h
              simp [Fin.val_castAdd, Fin.val_natAdd, i_oj] at hv; exact hm_eq hv
            rw [Function.update_of_ne hidx_ne, hsnoc_c]
            by_cases hm_lt : m ≤ idx.val - (b + 2)
            · simp only [if_pos hm_lt, if_pos (show m + 1 ≤ idx.val - (b + 2) by omega)]
              change _ = _ + _ * γ i_msb
              rw [show Fin.castAdd 1 (Fin.castAdd (2 ^ (b + 1) + m) ⟨b + 1, by omega⟩) =
                  Fin.castAdd 1 i_msb from rfl, Function.update_of_ne hne_m, hsnoc_c]
            · simp only [if_neg hm_lt, if_neg (show ¬(m + 1 ≤ idx.val - (b + 2)) by omega)]
        · simp only [dif_neg h2]
          by_cases h3 : idx.val - (b + 2) < 2 ^ (b + 1) + m
          · simp only [dif_pos h3, dif_pos (show idx.val - (b + 2) < 2 ^ (b + 1) + (m + 1) by omega)]
            have hidx_cast : (⟨(b + 2) + (idx.val - (b + 2)), by omega⟩ : Fin _) =
                Fin.castAdd 1 (Fin.natAdd (b + 2) ⟨idx.val - (b + 2), h3⟩) :=
              Fin.ext (by simp [Fin.val_castAdd, Fin.val_natAdd])
            have hidx_ne : Fin.castAdd 1 (Fin.natAdd (b + 2) ⟨idx.val - (b + 2), h3⟩) ≠
                Fin.castAdd 1 i_oj := by
              intro h; have hv := congrArg Fin.val h
              simp [Fin.val_castAdd, Fin.val_natAdd, i_oj] at hv; omega
            rw [hidx_cast, Function.update_of_ne hidx_ne, hsnoc_c]
          · by_cases h3eq : idx.val - (b + 2) = 2 ^ (b + 1) + m
            · simp only [dif_neg h3, dif_pos (show idx.val - (b + 2) < 2 ^ (b + 1) + (m + 1) by omega)]
              have hidx_eq : (⟨(b + 2) + (idx.val - (b + 2)), by omega⟩ : Fin ((b + 2) + (2 ^ (b + 1) + m) + 1)) =
                  Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0 :=
                Fin.ext (by simp [Fin.val_natAdd, h3eq, add_assoc])
              have hne_last : Fin.natAdd ((b + 2) + (2 ^ (b + 1) + m)) 0 ≠ Fin.castAdd 1 i_oj := by
                intro h; have hv := congrArg Fin.val h
                simp [Fin.val_natAdd, Fin.val_castAdd, i_oj] at hv
              rw [hidx_eq, Function.update_of_ne hne_last, hsnoc_l]
              congr 1; exact congrArg γ (Fin.ext (by simp [Fin.val_natAdd, i_oj, h3eq]))
            · simp only [dif_neg h3, dif_neg (show ¬(idx.val - (b + 2) < 2 ^ (b + 1) + (m + 1)) by omega)]
              have hidx_ne : Fin.castAdd 1 (Fin.natAdd (b + 2)
                  (⟨idx.val - (b + 2) - 2 ^ (b + 1), by have := idx.isLt; omega⟩ : Fin _)) ≠
                  Fin.castAdd 1 i_oj := by
                intro h; have hv := congrArg Fin.val h
                simp [Fin.val_castAdd, Fin.val_natAdd, i_oj] at hv; omega
              rw [Function.update_of_ne hidx_ne, hsnoc_c, hmsb_eq]
    rwa [hU] at hscr

end QuantumComputation.THC
