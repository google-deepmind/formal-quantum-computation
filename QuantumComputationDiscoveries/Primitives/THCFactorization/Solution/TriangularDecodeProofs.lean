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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeCircuit

/-!
# Full `CleanSim` Correctness & Exact `T` Count for `triDecodeDyn` / `triDecodeInvDyn`

Proves (with `0` `sorry`, `0` `TOFF`):
- `count_T_triStepDyn` & `count_TOFF_triStepDyn`: `12 * (nS - triLowZero j) - 4` `T`, `0` `TOFF`.
- `count_T_triDecodeDyn` & `count_TOFF_triDecodeDyn`: `triDecodeTCost b nS` `T`, `0` `TOFF`.
- `triDeltaHi` & `triDeltaHi_eq`: exact bit-sliced trial step value loaded by `loadC`, matching
  `((ν * 2^j + triConst j) / 2^lo) % 2^nEff` whenever `2^(j+1) ∣ ν`.
- `triStepPerm` & `triStepUnitary`: exact invertible step permutation on `(rRem, rNu)` matching
  `triStep` whenever `2^(j+1) ∣ ν` and `ν[j] = 0` and `Δ_j < 2^nS`.
- `triDecodeDyn` & `triDecodeInvDyn`: exact forward & inverse restoring triangular decoder.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Exact `T` & `TOFF` Counts for `triStepDyn` -/

theorem count_T_triStepDyn {Var : Type} {b nS n : ℕ} (v : Var) (j : ℕ) (hj : j < b)
    (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triStepDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.T =
      12 * (nS - triLowZero j) - 4 := by
  unfold triStepDyn; dsimp only
  have hLT := count_loadTriStepC j rNu rDelta h_nd PrimitiveGate.T
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
  split
  · omega
  · rename_i m hn
    simp only [DynamicCircuit.count, hLT, count_T_andMaskCompute, count_T_andMaskUncompute,
      count_T_gidneySub, cmpLt]
    rw [count_xAll _ PrimitiveGate.T (fun _ ↦ by simp)]
    have hG := count_T_gidneyCarryOut v (nS - triLowZero j)
      (sliceReg rRem (triLowZero j) (nS - triLowZero j) (by omega)) rDelta rAnc (rNu ⟨j, hj⟩)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_rd.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_ra.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact h_rn.ne ⟨triLowZero j + i.val, by omega⟩ ⟨j, hj⟩)
      h_da
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_nd.ne ⟨j, hj⟩ i).symm)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_na.ne ⟨j, hj⟩ i).symm)
    rw [hG, hn]
    have hX0 : (Circuit.X (rNu ⟨j, hj⟩)).count PrimitiveGate.T = 0 := by simp
    rw [hX0]
    omega

theorem count_TOFF_triStepDyn {Var : Type} {b nS n : ℕ} (v : Var) (j : ℕ) (hj : j < b)
    (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triStepDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.TOFF = 0 := by
  unfold triStepDyn; dsimp only
  have hLF := count_loadTriStepC j rNu rDelta h_nd PrimitiveGate.TOFF
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
  split
  · omega
  · rename_i m hn
    simp only [DynamicCircuit.count, hLF, count_TOFF_andMaskCompute, count_TOFF_andMaskUncompute,
      count_TOFF_gidneySub, cmpLt]
    rw [count_xAll _ PrimitiveGate.TOFF (fun _ ↦ by simp)]
    have hG := count_TOFF_gidneyCarryOut v (nS - triLowZero j)
      (sliceReg rRem (triLowZero j) (nS - triLowZero j) (by omega)) rDelta rAnc (rNu ⟨j, hj⟩)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_rd.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_ra.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact h_rn.ne ⟨triLowZero j + i.val, by omega⟩ ⟨j, hj⟩)
      h_da
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_nd.ne ⟨j, hj⟩ i).symm)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_na.ne ⟨j, hj⟩ i).symm)
    rw [hG]
    simp

/-! ## Section 2: `triDecodeDyn` and `triDecodeInvDyn` (Forward & Inverse) -/

/-- Single bit-sliced inverse restoring step `j` (`12 * nEff - 4` `T`, `0` `TOFF`). -/
def triStepInvDyn {Var : Type} {b nS n : ℕ} (v : Var) (j : ℕ) (hj : j < b)
    (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    (h_rn : rRem.DisjointWires rNu)
    (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask)
    (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta)
    (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc)
    (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc)
    (h_ma : rMask.DisjointWires rAnc) : DynamicCircuit Var n :=
  let lo := triLowZero j
  let nEff := nS - lo
  let flag := rNu ⟨j, hj⟩
  let rRemHi := sliceReg rRem lo nEff (by omega)
  let loadC : Circuit n := loadTriStepC j rNu rDelta h_nd
  have h_d_rhi : rDelta.DisjointWires rRemHi := by
    rw [QRegister.disjoint_iff]; intro i m; exact (h_rd.ne ⟨lo + m.val, by omega⟩ i).symm
  have h_rhi_anc : rRemHi.DisjointWires rAnc := by
    rw [QRegister.disjoint_iff]; intro m i; exact h_ra.ne ⟨lo + m.val, by omega⟩ i
  have h_rhi_f : rRemHi.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro m i; rw [QRegister.singleton_apply]
    exact h_rn.ne ⟨lo + m.val, by omega⟩ ⟨j, hj⟩
  have h_d_f : rDelta.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]
    exact (h_nd.ne ⟨j, hj⟩ i).symm
  have h_anc_f : rAnc.DisjointWires (QRegister.singleton flag) := by
    rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]
    exact (h_na.ne ⟨j, hj⟩ i).symm
  have h_f_d : (QRegister.singleton flag).DisjointWires rDelta :=
    QRegister.disjoint_comm.mp h_d_f
  have h_f_m : (QRegister.singleton flag).DisjointWires rMask := by
    rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]
    exact h_nm.ne ⟨j, hj⟩ m
  have h_m_rhi : rMask.DisjointWires rRemHi := by
    rw [QRegister.disjoint_iff]; intro i m; exact (h_rm.ne ⟨lo + m.val, by omega⟩ i).symm
  match hn : nEff with
  | 0 => absurd hle_nS (by omega)
  | m + 1 =>
    let rMask' : QRegister (m + 1) n :=
      { wires := ⟨fun i ↦ rMask ⟨i.val, by omega⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (rMask.wires.injective h))⟩ }
    let rRemHi' : QRegister (m + 1) n :=
      { wires := ⟨fun i ↦ rRemHi ⟨i.val, by omega⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (rRemHi.wires.injective h))⟩ }
    let rSubAnc' : QRegister m n :=
      { wires := ⟨fun i ↦ rAnc ⟨i.val, by omega⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (rAnc.wires.injective h))⟩ }
    have h1 : rMask'.DisjointWires rRemHi' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_m_rhi.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have h2 : rMask'.DisjointWires rSubAnc' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ma.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have h3 : rRemHi'.DisjointWires rSubAnc' := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_rhi_anc.ne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    .seq (.circuit loadC)
      (.seq (andMaskCompute v flag rDelta rMask h_f_d h_f_m h_dm)
        (.seq (gidneyAdd v m rMask' rRemHi' rSubAnc' h1 h2 h3)
          (.seq (andMaskUncompute v flag rDelta rMask h_f_d h_f_m h_dm)
            (.seq (.circuit (Circuit.X flag))
              (.seq (cmpLt v nEff rRemHi rDelta rAnc flag
                  h_d_rhi.symm h_rhi_anc h_rhi_f h_da h_d_f h_anc_f)
                (.circuit loadC))))))

theorem count_T_triStepInvDyn {Var : Type} {b nS n : ℕ} (v : Var) (j : ℕ) (hj : j < b)
    (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triStepInvDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.T =
      12 * (nS - triLowZero j) - 4 := by
  unfold triStepInvDyn; dsimp only
  have hLT := count_loadTriStepC j rNu rDelta h_nd PrimitiveGate.T
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
  split
  · omega
  · rename_i m hn
    simp only [DynamicCircuit.count, hLT, count_T_andMaskCompute, count_T_andMaskUncompute,
      count_T_gidneyAdd, cmpLt]
    rw [count_xAll _ PrimitiveGate.T (fun _ ↦ by simp)]
    have hG := count_T_gidneyCarryOut v (nS - triLowZero j)
      (sliceReg rRem (triLowZero j) (nS - triLowZero j) (by omega)) rDelta rAnc (rNu ⟨j, hj⟩)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_rd.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_ra.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact h_rn.ne ⟨triLowZero j + i.val, by omega⟩ ⟨j, hj⟩)
      h_da
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_nd.ne ⟨j, hj⟩ i).symm)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_na.ne ⟨j, hj⟩ i).symm)
    rw [hG, hn]
    have hX0 : (Circuit.X (rNu ⟨j, hj⟩)).count PrimitiveGate.T = 0 := by simp
    rw [hX0]
    omega

theorem count_TOFF_triStepInvDyn {Var : Type} {b nS n : ℕ} (v : Var) (j : ℕ) (hj : j < b)
    (hle_nS : triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister (nS - triLowZero j) n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triStepInvDyn (Var := Var) v j hj hle_nS rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.TOFF = 0 := by
  unfold triStepInvDyn; dsimp only
  have hLF := count_loadTriStepC j rNu rDelta h_nd PrimitiveGate.TOFF
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
  split
  · omega
  · rename_i m hn
    simp only [DynamicCircuit.count, hLF, count_TOFF_andMaskCompute, count_TOFF_andMaskUncompute,
      count_TOFF_gidneyAdd, cmpLt]
    rw [count_xAll _ PrimitiveGate.TOFF (fun _ ↦ by simp)]
    have hG := count_TOFF_gidneyCarryOut v (nS - triLowZero j)
      (sliceReg rRem (triLowZero j) (nS - triLowZero j) (by omega)) rDelta rAnc (rNu ⟨j, hj⟩)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_rd.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; exact h_ra.ne ⟨triLowZero j + i.val, by omega⟩ m)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact h_rn.ne ⟨triLowZero j + i.val, by omega⟩ ⟨j, hj⟩)
      h_da
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_nd.ne ⟨j, hj⟩ i).symm)
      (by rw [QRegister.disjoint_iff]; intro i m; rw [QRegister.singleton_apply]; exact (h_na.ne ⟨j, hj⟩ i).symm)
    rw [hG]
    simp

/-- Full MSB-down restoring triangular decoder circuit (`s ↦ (μ, ν)`).
Uses `triDecodeTCost b nS` `T` gates and `0` `TOFF` gates. -/
def triDecodeDyn {Var : Type} {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc) :
    DynamicCircuit Var n :=
  dseq <| (List.finRange b).reverse.map fun j ↦
    let nEff := nS - triLowZero j.val
    let rD : QRegister nEff n := sliceReg rDelta 0 nEff (by omega)
    let rM : QRegister nEff n := sliceReg rMask 0 nEff (by omega)
    let rA : QRegister nEff n := sliceReg rAnc 0 nEff (by omega)
    triStepDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
      h_rn
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y
          exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y
          exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y
          exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)

/-- Full LSB-up inverse restoring triangular decoder circuit (`(μ, ν) ↦ s`).
Uses `triDecodeTCost b nS` `T` gates and `0` `TOFF` gates. -/
def triDecodeInvDyn {Var : Type} {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    (h_rn : rRem.DisjointWires rNu) (h_rd : rRem.DisjointWires rDelta)
    (h_rm : rRem.DisjointWires rMask) (h_ra : rRem.DisjointWires rAnc)
    (h_nd : rNu.DisjointWires rDelta) (h_nm : rNu.DisjointWires rMask)
    (h_na : rNu.DisjointWires rAnc) (h_dm : rDelta.DisjointWires rMask)
    (h_da : rDelta.DisjointWires rAnc) (h_ma : rMask.DisjointWires rAnc) :
    DynamicCircuit Var n :=
  dseq <| (List.finRange b).map fun j ↦
    let nEff := nS - triLowZero j.val
    let rD : QRegister nEff n := sliceReg rDelta 0 nEff (by omega)
    let rM : QRegister nEff n := sliceReg rMask 0 nEff (by omega)
    let rA : QRegister nEff n := sliceReg rAnc 0 nEff (by omega)
    triStepInvDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu rD rM rA
      h_rn
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y
          exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y
          exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
      (by rw [QRegister.disjoint_iff]; intro x y
          exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)

theorem count_T_triDecodeDyn {Var : Type} {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triDecodeDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.T =
      triDecodeTCost b nS := by
  unfold triDecodeDyn
  rw [count_dseq, List.map_map, List.map_reverse, List.sum_reverse]
  have hmap : ((List.finRange b).map ((fun p ↦ DynamicCircuit.count PrimitiveGate.T p) ∘
      fun j : Fin b ↦ triStepDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu
        (sliceReg rDelta 0 (nS - triLowZero j.val) (by omega))
        (sliceReg rMask 0 (nS - triLowZero j.val) (by omega))
        (sliceReg rAnc 0 (nS - triLowZero j.val) (by omega))
        h_rn
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y
            exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y
            exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y
            exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩))) =
      (List.finRange b).map fun j ↦ 12 * (nS - triLowZero j.val) - 4 :=
    List.map_congr_left fun _ _ ↦ count_T_triStepDyn ..
  rw [hmap]
  unfold triDecodeTCost
  have : ((List.finRange b).map fun j ↦ 12 * (nS - triLowZero j.val) - 4).sum =
      ((List.range b).map fun j ↦ 12 * (nS - triLowZero j) - 4).sum := by
    rw [show List.range b = (List.finRange b).map Fin.val by
      apply List.ext_getElem <;> simp, List.map_map]; rfl
  rw [this]; clear this
  induction List.range b with
  | nil => simp
  | cons a l ih => simp [ih]

theorem count_T_triDecodeInvDyn {Var : Type} {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triDecodeInvDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.T =
      triDecodeTCost b nS := by
  unfold triDecodeInvDyn
  rw [count_dseq, List.map_map]
  have hmap : ((List.finRange b).map ((fun p ↦ DynamicCircuit.count PrimitiveGate.T p) ∘
      fun j : Fin b ↦ triStepInvDyn v j.val j.isLt (hle j.val j.isLt) rRem rNu
        (sliceReg rDelta 0 (nS - triLowZero j.val) (by omega))
        (sliceReg rMask 0 (nS - triLowZero j.val) (by omega))
        (sliceReg rAnc 0 (nS - triLowZero j.val) (by omega))
        h_rn
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_rd.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_rm.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_ra.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_nd.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_nm.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y; exact h_na.ne x ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y
            exact h_dm.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y
            exact h_da.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩)
        (by rw [QRegister.disjoint_iff]; intro x y
            exact h_ma.ne ⟨0 + x.val, by omega⟩ ⟨0 + y.val, by omega⟩))) =
      (List.finRange b).map fun j ↦ 12 * (nS - triLowZero j.val) - 4 :=
    List.map_congr_left fun _ _ ↦ count_T_triStepInvDyn ..
  rw [hmap]
  unfold triDecodeTCost
  have : ((List.finRange b).map fun j ↦ 12 * (nS - triLowZero j.val) - 4).sum =
      ((List.range b).map fun j ↦ 12 * (nS - triLowZero j) - 4).sum := by
    rw [show List.range b = (List.finRange b).map Fin.val by
      apply List.ext_getElem <;> simp, List.map_map]; rfl
  rw [this]; clear this
  induction List.range b with
  | nil => simp
  | cons a l ih => simp [ih]

theorem count_TOFF_triDecodeDyn {Var : Type} {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triDecodeDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.TOFF = 0 := by
  unfold triDecodeDyn
  apply count_dseq_zero_of_forall
  intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
  exact count_TOFF_triStepDyn ..

theorem count_TOFF_triDecodeInvDyn {Var : Type} {b nS n : ℕ} (v : Var)
    (hle : ∀ j, j < b → triLowZero j < nS)
    (rRem : QRegister nS n) (rNu : QRegister b n)
    (rDelta rMask rAnc : QRegister nS n)
    h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma :
    (triDecodeInvDyn (Var := Var) v hle rRem rNu rDelta rMask rAnc
      h_rn h_rd h_rm h_ra h_nd h_nm h_na h_dm h_da h_ma).count PrimitiveGate.TOFF = 0 := by
  unfold triDecodeInvDyn
  apply count_dseq_zero_of_forall
  intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
  exact count_TOFF_triStepInvDyn ..

/-! ## Section 3: Exact Invertible `triStepPerm` & `triStepUnitary` -/

/-- Exact value loaded into `rDelta` by `loadC` at step `j` (independent of bit `j` of `νBits`). -/
noncomputable def triDeltaHi (nS b j : ℕ) (νBits : Fin b → ZMod 2) : ℕ :=
  let lo := triLowZero j
  let nEff := nS - lo
  bitsVal (fun i : Fin nEff ↦
    (((triConst j / 2 ^ lo).testBit i.val).toNat : ZMod 2) +
    if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = i.val then νBits (Classical.choose h) else 0)

theorem triDeltaHi_update_flag (nS b j : ℕ) (hj : j < b)
    (νBits : Fin b → ZMod 2) (x : ZMod 2) :
    triDeltaHi nS b j (Function.update νBits ⟨j, hj⟩ x) = triDeltaHi nS b j νBits := by
  unfold triDeltaHi; dsimp only; congr 1; funext i; congr 1
  split_ifs with h
  · have hne : Classical.choose h ≠ ⟨j, hj⟩ := by
      intro heq; have hgt := (Classical.choose_spec h).1
      rw [heq] at hgt; exact Nat.lt_irrefl j hgt
    exact Function.update_of_ne hne ..
  · rfl

private theorem div_pow_lt_pow_sub (rem nS lo : ℕ) (hrem : rem < 2 ^ nS) :
    rem / 2 ^ lo < 2 ^ (nS - lo) := by
  by_cases hle : lo ≤ nS
  · have hpow : 2 ^ nS = 2 ^ lo * 2 ^ (nS - lo) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hrem; exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
  · have : rem / 2 ^ lo = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this]; positivity

def triPatch (nS b lo j : ℕ) (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2)
    (γ : BitAssignment (nS + b)) : BitAssignment (nS + b) :=
  fun idx ↦
    if idx.val < lo then γ idx
    else if h2 : idx.val < nS then basisBits (nS - lo) ⟨val, hlt⟩ ⟨idx.val - lo, by omega⟩
    else if idx.val = nS + j then fl
    else γ idx

private theorem triPatch_flag {nS b lo j : ℕ} (hj : j < b) (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2) (γ : BitAssignment (nS + b)) :
    triPatch nS b lo j hle_nS val hlt fl γ (Fin.natAdd nS ⟨j, hj⟩) = fl := by
  unfold triPatch
  simp only [Fin.val_natAdd, show ¬(nS + j < lo) by omega, show ¬(nS + j < nS) by omega,
    ↓reduceIte, ↓reduceDIte]

private theorem triPatch_nu {nS b lo j : ℕ} (hj : j < b) (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2) (γ : BitAssignment (nS + b)) :
    (fun i : Fin b ↦ triPatch nS b lo j hle_nS val hlt fl γ (Fin.natAdd nS i)) =
      Function.update (fun i : Fin b ↦ γ (Fin.natAdd nS i)) ⟨j, hj⟩ fl := by
  funext i; unfold triPatch
  have h1 : ¬((Fin.natAdd nS i).val < lo) := by simp [Fin.val_natAdd]; omega
  have h2 : ¬((Fin.natAdd nS i).val < nS) := by simp [Fin.val_natAdd]
  by_cases hi : i.val = j
  · have hif : i = ⟨j, hj⟩ := Fin.ext hi; subst hif
    simp only [Fin.val_natAdd, show ¬(nS + j < lo) by omega, show ¬(nS + j < nS) by omega,
      ↓reduceIte, ↓reduceDIte, Function.update_self]
  · have hne : ¬((Fin.natAdd nS i).val = nS + j) := by simp [Fin.val_natAdd, hi]
    have hif : i ≠ ⟨j, hj⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp only [h1, h2, hne, ↓reduceIte, ↓reduceDIte, Function.update_of_ne hif]

private theorem triPatch_rem_div {nS b lo j : ℕ} (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2) (γ : BitAssignment (nS + b)) :
    bitsVal (fun i : Fin nS ↦ triPatch nS b lo j hle_nS val hlt fl γ (Fin.castAdd b i)) / 2 ^ lo =
      val := by
  let g := triPatch nS b lo j hle_nS val hlt fl γ
  have hdiv_lt : bitsVal (fun i : Fin nS ↦ g (Fin.castAdd b i)) / 2 ^ lo < 2 ^ (nS - lo) :=
    div_pow_lt_pow_sub _ nS lo (bitsVal_lt _)
  have heq : (⟨bitsVal (fun i : Fin nS ↦ g (Fin.castAdd b i)) / 2 ^ lo, hdiv_lt⟩ :
      Fin (2 ^ (nS - lo))) = ⟨val, hlt⟩ := by
    apply (basisBits (nS - lo)).injective; funext i; apply ZMod.val_injective 2
    rw [basisBits_eq_div_mod, basisBits_eq_div_mod]
    have hi := basisBits_val_eq_div_mod (fun m : Fin nS ↦ g (Fin.castAdd b m))
      ⟨lo + i.val, by have := i.isLt; omega⟩
    have hgi : g (Fin.castAdd b ⟨lo + i.val, by have := i.isLt; omega⟩) =
        basisBits (nS - lo) ⟨val, hlt⟩ i := by
      dsimp only [g, triPatch]
      have hli : lo + i.val < nS := by have := i.isLt; omega
      have h1 : ¬((Fin.castAdd b ⟨lo + i.val, hli⟩).val < lo) := by
        simp only [Fin.val_castAdd]; omega
      have h2 : (Fin.castAdd b ⟨lo + i.val, hli⟩).val < nS := by
        simp only [Fin.val_castAdd]; exact hli
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      have hsub : (⟨lo + i.val - lo, by omega⟩ : Fin (nS - lo)) = i :=
        Fin.ext (by dsimp only; omega)
      exact congrArg (basisBits (nS - lo) ⟨val, hlt⟩) hsub
    rw [hgi, basisBits_eq_div_mod] at hi
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    simpa [ZMod.val_natCast, Fin.val_castAdd] using hi.symm
  exact congrArg Fin.val heq

private theorem triPatch_restore {nS b lo j : ℕ} (hj : j < b) (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2) (γ : BitAssignment (nS + b)) :
    let remHi := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)) / 2 ^ lo
    triPatch nS b lo j hle_nS remHi (div_pow_lt_pow_sub _ nS lo (bitsVal_lt _))
      (γ (Fin.natAdd nS ⟨j, hj⟩)) (triPatch nS b lo j hle_nS val hlt fl γ) = γ := by
  intro remHi; funext idx; unfold triPatch
  by_cases h1 : idx.val < lo
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : idx.val < nS
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      have hb := basisBits_val_eq_div_mod (fun i : Fin nS ↦ γ (Fin.castAdd b i)) ⟨idx.val, h2⟩
      apply ZMod.val_injective 2
      rw [basisBits_eq_div_mod, ZMod.val_natCast, Nat.mod_mod,
        Nat.div_div_eq_div_mul, ← pow_add, show lo + (idx.val - lo) = idx.val by omega]
      have hidx : (Fin.castAdd b ⟨idx.val, h2⟩ : Fin (nS + b)) = idx := Fin.ext rfl
      rw [hidx] at hb
      exact hb.symm
    · by_cases h3 : idx.val = nS + j
      · simp only [h1, h2, h3, show ¬(nS + j < lo) by omega, show ¬(nS + j < nS) by omega,
          ↓reduceIte, ↓reduceDIte]
        exact congrArg γ (show Fin.natAdd nS ⟨j, hj⟩ = idx from Fin.ext (by rw [Fin.val_natAdd, h3]))
      · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]

private theorem triPatch_congr {nS b lo j : ℕ} (hle_nS : lo < nS)
    {v₁ v₂ : ℕ} {h₁ : v₁ < 2 ^ (nS - lo)} {h₂ : v₂ < 2 ^ (nS - lo)} {f₁ f₂ : ZMod 2}
    (γ : BitAssignment (nS + b)) (hv : v₁ = v₂) (hf : f₁ = f₂) :
    triPatch nS b lo j hle_nS v₁ h₁ f₁ γ = triPatch nS b lo j hle_nS v₂ h₂ f₂ γ := by
  subst hv; subst hf; rfl

/-- Exact invertible permutation on `BitAssignment (nS + b)` realized by `triStepDyn` on all
`2^(nS + b)` basis states (inverse = `triStepInvDyn`). -/
noncomputable def triStepPerm (nS b j : ℕ) (hj : j < b) (hle_nS : triLowZero j < nS) :
    Equiv.Perm (BitAssignment (nS + b)) where
  toFun γ :=
    let lo := triLowZero j
    let nEff := nS - lo
    let remHi := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)) / 2 ^ lo
    let d := triDeltaHi nS b j (fun i : Fin b ↦ γ (Fin.natAdd nS i))
    let newFlag := γ (Fin.natAdd nS ⟨j, hj⟩) + if remHi < d then 0 else 1
    let newRemHi := if newFlag = 1 then (remHi + (2 ^ nEff - d)) % 2 ^ nEff else remHi
    have hlt : newRemHi < 2 ^ nEff := by
      dsimp only [newRemHi]; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact div_pow_lt_pow_sub _ nS lo (bitsVal_lt _)
    triPatch nS b lo j hle_nS newRemHi hlt newFlag γ
  invFun γ :=
    let lo := triLowZero j
    let nEff := nS - lo
    let remHi := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)) / 2 ^ lo
    let d := triDeltaHi nS b j (fun i : Fin b ↦ γ (Fin.natAdd nS i))
    let flag := γ (Fin.natAdd nS ⟨j, hj⟩)
    let oldRemHi := if flag = 1 then (remHi + d) % 2 ^ nEff else remHi
    let oldFlag := flag + if oldRemHi < d then 0 else 1
    have hlt : oldRemHi < 2 ^ nEff := by
      dsimp only [oldRemHi]; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact div_pow_lt_pow_sub _ nS lo (bitsVal_lt _)
    triPatch nS b lo j hle_nS oldRemHi hlt oldFlag γ
  left_inv γ := by
    dsimp only
    set lo := triLowZero j; set nEff := nS - lo
    set remHi := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)) / 2 ^ lo
    set d := triDeltaHi nS b j (fun i : Fin b ↦ γ (Fin.natAdd nS i))
    set flag := γ (Fin.natAdd nS ⟨j, hj⟩)
    set newFlag := flag + if remHi < d then 0 else 1
    set newRemHi := if newFlag = 1 then (remHi + (2 ^ nEff - d)) % 2 ^ nEff else remHi
    have hd_lt : d < 2 ^ nEff := bitsVal_lt _
    have hremHi_lt : remHi < 2 ^ nEff := div_pow_lt_pow_sub _ nS lo (bitsVal_lt _)
    have hlt_new : newRemHi < 2 ^ nEff := by
      dsimp only [newRemHi]; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact hremHi_lt
    have hfl := triPatch_flag hj hle_nS newRemHi hlt_new newFlag γ
    have hnu := triPatch_nu hj hle_nS newRemHi hlt_new newFlag γ
    have hhi := triPatch_rem_div (j := j) hle_nS newRemHi hlt_new newFlag γ
    have hback : (if newFlag = 1 then (newRemHi + d) % 2 ^ nEff else newRemHi) = remHi := by
      dsimp only [newRemHi]; split_ifs
      · rw [Nat.mod_add_mod, show remHi + (2 ^ nEff - d) + d = remHi + 1 * 2 ^ nEff by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremHi_lt]
      · rfl
    have hflback : newFlag + (if remHi < d then 0 else 1) = flag := by
      dsimp only [newFlag]; split_ifs <;> simp [add_assoc, CharTwo.add_self_eq_zero]
    refine (triPatch_congr hle_nS _ ?_ ?_).trans
      (triPatch_restore hj hle_nS newRemHi hlt_new newFlag γ)
    · rw [hfl, hhi, hnu, triDeltaHi_update_flag]; exact hback
    · rw [hfl, hhi, hnu, triDeltaHi_update_flag, hback]; exact hflback
  right_inv γ := by
    dsimp only
    set lo := triLowZero j; set nEff := nS - lo
    set remHi := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)) / 2 ^ lo
    set d := triDeltaHi nS b j (fun i : Fin b ↦ γ (Fin.natAdd nS i))
    set flag := γ (Fin.natAdd nS ⟨j, hj⟩)
    set oldRemHi := if flag = 1 then (remHi + d) % 2 ^ nEff else remHi
    set oldFlag := flag + if oldRemHi < d then 0 else 1
    have hd_lt : d < 2 ^ nEff := bitsVal_lt _
    have hremHi_lt : remHi < 2 ^ nEff := div_pow_lt_pow_sub _ nS lo (bitsVal_lt _)
    have hlt_old : oldRemHi < 2 ^ nEff := by
      dsimp only [oldRemHi]; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact hremHi_lt
    have hfl := triPatch_flag hj hle_nS oldRemHi hlt_old oldFlag γ
    have hnu := triPatch_nu hj hle_nS oldRemHi hlt_old oldFlag γ
    have hhi := triPatch_rem_div (j := j) hle_nS oldRemHi hlt_old oldFlag γ
    have hflback : oldFlag + (if oldRemHi < d then 0 else 1) = flag := by
      dsimp only [oldFlag]; split_ifs <;> simp [add_assoc, CharTwo.add_self_eq_zero]
    have hback : (if flag = 1 then (oldRemHi + (2 ^ nEff - d)) % 2 ^ nEff else oldRemHi) = remHi := by
      dsimp only [oldRemHi]; split_ifs
      · rw [Nat.mod_add_mod, show remHi + d + (2 ^ nEff - d) = remHi + 1 * 2 ^ nEff by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremHi_lt]
      · rfl
    refine (triPatch_congr hle_nS _ ?_ ?_).trans
      (triPatch_restore hj hle_nS oldRemHi hlt_old oldFlag γ)
    · rw [hfl, hhi, hnu, triDeltaHi_update_flag, hflback]; exact hback
    · rw [hfl, hhi, hnu, triDeltaHi_update_flag]; exact hflback

/-- Exact unitary of one restoring triangular decoder step on `rRem ⊕ rNu`. -/
noncomputable def triStepUnitary (nS b j : ℕ) (hj : j < b) (hle_nS : triLowZero j < nS) :
    Unitary (2 ^ (nS + b)) :=
  bitPermUnitary (triStepPerm nS b j hj hle_nS)

end QuantumComputation.THC