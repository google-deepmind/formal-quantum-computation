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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectFull

/-!
# Catalytic Correctness of Streamed Angle-QROM Givens Chunks & Complete THC `SELECT`

Proves:
1. `qromGivensPrep_action_delta` / `qromGivensPrep_action_zero`: exact ket action of
   `QROM` followed by `givensGateListUnitary`.
2. `streamedGivensChunkDyn_cat`: exact `RealizesCatalyticSubroutine` for `streamedGivensChunkDyn`
   (reusing `Select.RealizesCatalyticSubroutine.ofMeasureBatchClean` + `phaseOracleN_cleanSim` +
   `testBit_qroamPhaseTbl 0`).
3. `fallbackGivensChunkDyn_cat`: exact `RealizesCatalyticSubroutine` for `fallbackGivensChunkDyn`
   (edge cases `ru = 0 ∨ len * w < 2 ^ ru`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Exact Action of `QROM ;; givensGateList` on `rKeep ⊕ rAngBuf` -/

def qromInChunkEmbFn (N bAddr bufW : ℕ)
    (idx : Fin (1 + (bAddr + bufW))) : Fin ((2 * N + (1 + bAddr)) + bufW) :=
  if h0 : idx.val = 0 then Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0))
  else if h1 : idx.val < 1 + bAddr then
    Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩))
  else Fin.natAdd (2 * N + (1 + bAddr)) ⟨idx.val - (1 + bAddr), by have := idx.isLt; omega⟩

/-- Exact embedding of `({ctrl} ⊕ rAddr) ⊕ rAngBuf` inside `(rSys ⊕ ({ctrl} ⊕ rAddr)) ⊕ rAngBuf`. -/
def qromInChunkEmb (N bAddr bufW : ℕ) :
    QRegister (1 + (bAddr + bufW)) ((2 * N + (1 + bAddr)) + bufW) where
  wires := ⟨qromInChunkEmbFn N bAddr bufW,
  fun x y hxy ↦ by
    unfold qromInChunkEmbFn at hxy
    have hx := x.isLt; have hy := y.isLt
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (hx0.trans hy0.symm)
    · simp only [dite_eq_left hx0, dite_eq_right hy0] at hxy
      split_ifs at hxy <;>
        (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; try omega)
    · simp only [dite_eq_right hx0, dite_eq_left hy0] at hxy
      split_ifs at hxy <;>
        (have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; try omega)
    · by_cases hx1 : x.val < 1 + bAddr <;> by_cases hy1 : y.val < 1 + bAddr
      · simp only [dite_eq_right hx0, dite_eq_left hx1, dite_eq_right hy0, dite_eq_left hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv
        exact Fin.ext (by omega)
      · simp only [dite_eq_right hx0, dite_eq_left hx1, dite_eq_right hy0, dite_eq_right hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right hy0, dite_eq_left hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right hy0, dite_eq_right hy1] at hxy
        have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩

theorem qromInChunkEmb_apply (N bAddr bufW : ℕ) (idx : Fin (1 + (bAddr + bufW))) :
    (qromInChunkEmb N bAddr bufW).wires idx = qromInChunkEmbFn N bAddr bufW idx := rfl

def givInChunkEmbFn (N bAddr bufW : ℕ)
    (idx : Fin (2 * N + bufW)) : Fin ((2 * N + (1 + bAddr)) + bufW) :=
  if h0 : idx.val < 2 * N then Fin.castAdd bufW (Fin.castAdd (1 + bAddr) ⟨idx.val, h0⟩)
  else Fin.natAdd (2 * N + (1 + bAddr)) ⟨idx.val - 2 * N, by have := idx.isLt; omega⟩

/-- Exact embedding of `rSys ⊕ rAngBuf` inside `(rSys ⊕ ({ctrl} ⊕ rAddr)) ⊕ rAngBuf`. -/
def givInChunkEmb (N bAddr bufW : ℕ) :
    QRegister (2 * N + bufW) ((2 * N + (1 + bAddr)) + bufW) where
  wires := ⟨givInChunkEmbFn N bAddr bufW,
  fun x y hxy ↦ by
    unfold givInChunkEmbFn at hxy
    have hx := x.isLt; have hy := y.isLt
    by_cases hx0 : x.val < 2 * N <;> by_cases hy0 : y.val < 2 * N
    · simp only [dite_eq_left hx0, dite_eq_left hy0] at hxy
      have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd] at hv; exact Fin.ext hv
    · simp only [dite_eq_left hx0, dite_eq_right hy0] at hxy
      have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    · simp only [dite_eq_right hx0, dite_eq_left hy0] at hxy
      have hv := congrArg Fin.val hxy; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    · simp only [dite_eq_right hx0, dite_eq_right hy0] at hxy
      have hv := congrArg Fin.val hxy; simp [Fin.val_natAdd] at hv; exact Fin.ext (by omega)⟩

theorem givInChunkEmb_apply (N bAddr bufW : ℕ) (idx : Fin (2 * N + bufW)) :
    (givInChunkEmb N bAddr bufW).wires idx = givInChunkEmbFn N bAddr bufW idx := rfl

/-- Exact trash bit-vector XORed onto `rAngBuf` by `qromEffUnitary`:
`tbl (unaryIterEffIdx bAddr 0 K addr)` when `ctrl = 1`, else `0`. -/
noncomputable def chunkTrashFn {N : ℕ} (bAddr bufW K : ℕ) (tbl : ℕ → ℕ)
    (γ : BitAssignment (2 * N + (1 + bAddr))) : BitAssignment bufW :=
  if γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) = 1 then
    let idx := unaryIterEffIdx bAddr 0 K (fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))
    basisBits bufW ⟨tbl idx % 2 ^ bufW, Nat.mod_lt _ (Nat.two_pow_pos bufW)⟩
  else 0

theorem ket_qromInChunkEmb {N : ℕ} (bAddr bufW K : ℕ) (tbl : ℕ → ℕ)
    (γ : BitAssignment (2 * N + (1 + bAddr))) (δ : BitAssignment bufW) :
    ((qromInChunkEmb N bAddr bufW).embedUnitary (qromEffUnitary bAddr bufW 0 K tbl)).1 *ᵥ
      ket (Fin.addCases γ δ) =
    ket (Fin.addCases γ (fun j ↦ δ j + chunkTrashFn (N := N) bAddr bufW K tbl γ j)) := by
  let rE := qromInChunkEmb N bAddr bufW
  let rC : QRegister 1 ((2 * N + (1 + bAddr)) + bufW) :=
    regComp rE (QRegister.block 0 1 (by omega))
  let rA : QRegister bAddr ((2 * N + (1 + bAddr)) + bufW) :=
    regComp rE (QRegister.block 1 bAddr (by omega))
  let rO : QRegister bufW ((2 * N + (1 + bAddr)) + bufW) :=
    regComp rE (QRegister.block (1 + bAddr) bufW (by omega))
  have hc_val : rC 0 = Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) := by
    change (qromInChunkEmb N bAddr bufW).wires ⟨0, by omega⟩ = _
    rw [qromInChunkEmb_apply, qromInChunkEmbFn, dite_eq_left rfl]
  have ha_val : ∀ j : Fin bAddr,
      rA j = Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.natAdd 1 j)) := fun j ↦ by
    change (qromInChunkEmb N bAddr bufW).wires ⟨1 + j.val, by omega⟩ = _
    rw [qromInChunkEmb_apply, qromInChunkEmbFn,
      dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
    exact congrArg (fun x ↦ Fin.castAdd bufW (Fin.natAdd (2 * N) (Fin.natAdd 1 x))) (Fin.ext (by dsimp; omega))
  have ho_val : ∀ j : Fin bufW,
      rO j = Fin.natAdd (2 * N + (1 + bAddr)) j := fun j ↦ by
    change (qromInChunkEmb N bAddr bufW).wires ⟨1 + bAddr + j.val, by omega⟩ = _
    rw [qromInChunkEmb_apply, qromInChunkEmbFn,
      dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
    exact congrArg (Fin.natAdd (2 * N + (1 + bAddr))) (Fin.ext (by dsimp; omega))
  have hca : (QRegister.singleton (rC 0)).DisjointWires rA := by
    rw [QRegister.disjoint_iff]; intro i j
    rw [QRegister.singleton_apply, hc_val, ha_val j]
    intro h; have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv
  have hco : (QRegister.singleton (rC 0)).DisjointWires rO := by
    rw [QRegister.disjoint_iff]; intro i j
    rw [QRegister.singleton_apply, hc_val, ho_val j]
    intro h; have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  have hao : rA.DisjointWires rO := by
    rw [QRegister.disjoint_iff]; intro i j
    rw [ha_val i, ho_val j]
    intro h; have hv := congrArg Fin.val h; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  have hreg : ((QRegister.singleton (rC 0)).concat (rA.concat rO hao)
      (disjoint_concat_right hao hca hco)) = rE := by
    refine congrArg QRegister.mk (Function.Embedding.ext fun idx ↦ ?_)
    change ((QRegister.singleton (rC 0)).concat (rA.concat rO hao)
      (disjoint_concat_right hao hca hco)).wires idx = rE.wires idx
    by_cases h0 : idx.val = 0
    · have hi : idx = Fin.castAdd (bAddr + bufW) 0 := Fin.ext h0
      rw [hi, QRegister.concat_apply_left]; rfl
    · by_cases h1 : idx.val < 1 + bAddr
      · have hi : idx = Fin.natAdd 1 (Fin.castAdd bufW ⟨idx.val - 1, by omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_left]
        exact congrArg rE.wires (Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]))
      · have hi : idx = Fin.natAdd 1 (Fin.natAdd bAddr ⟨idx.val - (1 + bAddr), by have := idx.isLt; omega⟩) :=
          Fin.ext (by simp [Fin.val_natAdd]; omega)
        rw [hi, QRegister.concat_apply_right, QRegister.concat_apply_right]
        exact congrArg rE.wires (Fin.ext (by simp [Fin.val_natAdd]; omega))
  rw [show qromInChunkEmb N bAddr bufW =
      ((QRegister.singleton (rC 0)).concat (rA.concat rO hao)
        (disjoint_concat_right hao hca hco)) from hreg.symm]
  rw [ket_qromEffUnitary (rC 0) rA rO hca hco hao 0 K tbl (Fin.addCases γ δ)]
  congr 1; funext q
  have hc_bit : Fin.addCases (motive := fun _ ↦ ZMod 2) γ δ (rC 0) =
      γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) := by rw [hc_val, Fin.addCases_left]
  have ha_bits : (fun j : Fin bAddr ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) γ δ (rA j)) =
      (fun j : Fin bAddr ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) :=
    funext fun j ↦ by rw [ha_val j, Fin.addCases_left]
  rw [hc_bit, ha_bits]
  refine Fin.addCases (fun qk ↦ ?_) (fun qt ↦ ?_) q
  · by_cases hc : γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) = 1
    · rw [ite_eq_left hc, Fin.addCases_left]
      unfold xorMaskBit
      rw [dite_eq_right (by
        rintro ⟨j, hj⟩; rw [ho_val j] at hj
        have hv := congrArg Fin.val hj; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega)]
      exact Fin.addCases_left ..
    · rw [ite_eq_right hc, Fin.addCases_left, Fin.addCases_left]
  · rw [Fin.addCases_right]
    unfold chunkTrashFn
    by_cases hc : γ (Fin.natAdd (2 * N) (Fin.castAdd bAddr 0)) = 1
    · rw [ite_eq_left hc, ite_eq_left hc]
      unfold xorMaskBit
      rw [dite_eq_left (⟨qt, ho_val qt⟩ : ∃ i, rO.wires i = Fin.natAdd (2 * N + (1 + bAddr)) qt)]
      dsimp only; rw [Fin.addCases_right]
      have hch : Classical.choose (⟨qt, ho_val qt⟩ : ∃ j : Fin bufW, rO j = Fin.natAdd _ qt) = qt := by
        have hspec := Classical.choose_spec (⟨qt, ho_val qt⟩ : ∃ j : Fin bufW, rO j = Fin.natAdd _ qt)
        rw [ho_val] at hspec; exact Fin.natAdd_injective _ _ hspec
      rw [hch]
      congr 1; apply ZMod.val_injective 2
      rw [basisBits_eq_div_mod, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
      have ht := (Nat.testBit_eq_decide_div_mod_eq
        (x := tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j))) % 2 ^ bufW)
        (i := qt.val)).symm
      rw [Nat.testBit_mod_two_pow] at ht
      simp only [qt.isLt, decide_true, Bool.true_and] at ht
      cases hb : (tbl (unaryIterEffIdx bAddr 0 K fun j ↦ γ (Fin.natAdd (2 * N) (Fin.natAdd 1 j)))).testBit qt.val
      · rw [hb] at ht; have h0 := of_decide_eq_false ht; simp; omega
      · rw [hb] at ht; have h1 := of_decide_eq_true ht; simp [h1]
    · rw [ite_eq_right hc, ite_eq_right hc, Fin.addCases_right]; simp

theorem ket_givInChunkEmb {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr : ℕ) (fwd : Bool) (is : List (Fin len))
    (γ : BitAssignment (2 * N + (1 + bAddr))) (δ : BitAssignment (len * w)) :
    let γs : BitAssignment (2 * N) := fun j ↦ γ (Fin.castAdd (1 + bAddr) j)
    let γca : BitAssignment (1 + bAddr) := fun j ↦ γ (Fin.natAdd (2 * N) j)
    ((givInChunkEmb N bAddr (len * w)).embedUnitary
      (givensGateListUnitary (N := N) w start len hbound fwd is)).1 *ᵥ
      ket (Fin.addCases γ δ) =
    ∑ κs : BitAssignment (2 * N),
      ((givensListOnSys (N := N) w start len hbound fwd is (bitsVal δ)).1
        ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs)) •
      ket (Fin.addCases (Fin.addCases κs γca) δ) := by
  intro γs γca
  let rE := givInChunkEmb N bAddr (len * w)
  rw [embedUnitary_mulVec_ket rE]
  have hloc : (fun i : Fin (2 * N + len * w) ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) γ δ (rE i)) =
      Fin.addCases γs δ := funext fun i ↦
    Fin.addCases (fun is' ↦ by
      have : rE (Fin.castAdd (len * w) is') = Fin.castAdd (len * w) (Fin.castAdd (1 + bAddr) is') := by
        change (givInChunkEmb N bAddr (len * w)).wires (Fin.castAdd (len * w) is') = _
        rw [givInChunkEmb_apply, givInChunkEmbFn, dite_eq_left (by simp [Fin.val_castAdd, is'.isLt])]
        rfl
      rw [this, Fin.addCases_left, Fin.addCases_left])
    (fun ib ↦ by
      have : rE (Fin.natAdd (2 * N) ib) = Fin.natAdd (2 * N + (1 + bAddr)) ib := by
        change (givInChunkEmb N bAddr (len * w)).wires (Fin.natAdd (2 * N) ib) = _
        rw [givInChunkEmb_apply, givInChunkEmbFn, dite_eq_right (by simp [Fin.val_natAdd])]
        exact congrArg (Fin.natAdd _) (Fin.ext (by simp [Fin.val_natAdd]))
      rw [this, Fin.addCases_right, Fin.addCases_right]) i
  have hsum_eq : (givensGateListUnitary (N := N) w start len hbound fwd is).1 *ᵥ
      ket (Fin.addCases γs δ) =
      ∑ l : Fin (2 ^ (2 * N + len * w)),
        ((givensGateListUnitary (N := N) w start len hbound fwd is).1 l
          ((basisBits (2 * N + len * w)).symm (Fin.addCases γs δ))) •
        ket (basisBits (2 * N + len * w) l) := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ((basisBits (2 * N + len * w)).symm (Fin.addCases γs δ))]
    · rw [Finset.sum_eq_single idx]
      · simp [ket]
      · intro l _ hl; simp [ket, hl.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; simp [ket, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwr : ∀ (κs : BitAssignment (2 * N)) (κb : BitAssignment (len * w)),
      writeReg (Fin.addCases γ δ) rE (Fin.addCases κs κb) =
        Fin.addCases (Fin.addCases κs γca) κb := fun κs κb ↦ by
    funext q; refine Fin.addCases (fun qk ↦ ?_) (fun qb ↦ ?_) q
    · rw [Fin.addCases_left]
      refine Fin.addCases (fun qs ↦ ?_) (fun qca ↦ ?_) qk
      · have hre : rE (Fin.castAdd (len * w) qs) = Fin.castAdd (len * w) (Fin.castAdd (1 + bAddr) qs) := by
          change (givInChunkEmb N bAddr (len * w)).wires (Fin.castAdd (len * w) qs) = _
          rw [givInChunkEmb_apply, givInChunkEmbFn, dite_eq_left (by simp [Fin.val_castAdd, qs.isLt])]
          rfl
        rw [← hre, writeReg_apply_reg, Fin.addCases_left, Fin.addCases_left]
      · rw [writeReg_apply_of_not_mem _ _ _ _ (by
          rintro ⟨x, hx⟩
          change (givInChunkEmb N bAddr (len * w)).wires x = _ at hx
          rw [givInChunkEmb_apply, givInChunkEmbFn] at hx
          by_cases hx0 : x.val < 2 * N
          · rw [dite_eq_left hx0] at hx
            have hv := congrArg Fin.val hx; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · rw [dite_eq_right hx0] at hx
            have hv := congrArg Fin.val hx; simp [Fin.val_castAdd, Fin.val_natAdd] at hv; omega),
          Fin.addCases_left, Fin.addCases_right]
    · have hre : rE (Fin.natAdd (2 * N) qb) = Fin.natAdd (2 * N + (1 + bAddr)) qb := by
        change (givInChunkEmb N bAddr (len * w)).wires (Fin.natAdd (2 * N) qb) = _
        rw [givInChunkEmb_apply, givInChunkEmbFn, dite_eq_right (by simp [Fin.val_natAdd])]
        exact congrArg (Fin.natAdd _) (Fin.ext (by simp [Fin.val_natAdd]))
      rw [← hre, writeReg_apply_reg, Fin.addCases_right, hre]
      exact (Fin.addCases_right (motive := fun _ ↦ ZMod 2) qb).symm
  have hM := givensGateListUnitary_mulVec_ket (N := N) w start len hbound fwd is γs δ
  have hentry : ∀ (κs : BitAssignment (2 * N)) (κb : BitAssignment (len * w)),
      (givensGateListUnitary (N := N) w start len hbound fwd is).1
        ((basisBits (2 * N + len * w)).symm (Fin.addCases κs κb))
        ((basisBits (2 * N + len * w)).symm (Fin.addCases γs δ)) =
      if κb = δ then
        (givensListOnSys (N := N) w start len hbound fwd is (bitsVal δ)).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs)
      else 0 := fun κs κb ↦ by
    have hL : (givensGateListUnitary (N := N) w start len hbound fwd is).1
        ((basisBits (2 * N + len * w)).symm (Fin.addCases κs κb))
        ((basisBits (2 * N + len * w)).symm (Fin.addCases γs δ)) =
      ((givensGateListUnitary (N := N) w start len hbound fwd is).1 *ᵥ ket (Fin.addCases γs δ))
        ((basisBits (2 * N + len * w)).symm (Fin.addCases κs κb)) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((basisBits (2 * N + len * w)).symm (Fin.addCases γs δ))]
      · simp [ket]
      · intro x _ hx; simp [ket, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hM]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hkb : κb = δ
    · subst hkb; rw [ite_eq_left rfl, Finset.sum_eq_single κs]
      · simp [ket]
      · intro x _ hx
        have hne : (basisBits (2 * N + len * w)).symm (Fin.addCases κs κb) ≠
            (basisBits (2 * N + len * w)).symm (Fin.addCases x κb) := by
          intro h; have := (basisBits (2 * N + len * w)).symm.injective h
          exact hx (funext fun j ↦ by simpa using (congrFun this (Fin.castAdd _ j)).symm)
        simp [ket, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hkb]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : (basisBits (2 * N + len * w)).symm (Fin.addCases κs κb) ≠
          (basisBits (2 * N + len * w)).symm (Fin.addCases x δ) := by
        intro h; have := (basisBits (2 * N + len * w)).symm.injective h
        exact hkb (funext fun j ↦ by simpa using congrFun this (Fin.natAdd (2 * N) j))
      simp [ket, hne]
  let e : BitAssignment (2 * N) × BitAssignment (len * w) ≃ Fin (2 ^ (2 * N + len * w)) :=
    { toFun := fun p ↦ (basisBits (2 * N + len * w)).symm (Fin.addCases p.1 p.2)
      invFun := fun l ↦ (fun j ↦ basisBits (2 * N + len * w) l (Fin.castAdd _ j),
                         fun j ↦ basisBits (2 * N + len * w) l (Fin.natAdd (2 * N) j))
      left_inv := fun ⟨p1, p2⟩ ↦ by simp [Equiv.symm_apply_apply]
      right_inv := fun l ↦ by
        apply (basisBits (2 * N + len * w)).injective; rw [Equiv.apply_symm_apply]
        funext x; exact Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) x }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun κs _ ↦ ?_
  rw [Finset.sum_eq_single δ]
  · simp only [e, Equiv.coe_fn_mk, localIdx, hloc, Equiv.apply_symm_apply, hentry, ite_true, hwr]
  · intro κb _ hne
    simp only [e, Equiv.coe_fn_mk, localIdx, hloc, Equiv.apply_symm_apply, hentry, ite_eq_right hne, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Combined exact `haction_delta` + `haction_zero` for `givInChunkEmb * qromInChunkEmb`! -/
theorem chunkPrepUnitary_mulVec_ket {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (bAddr K : ℕ) (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len))
    (γ : BitAssignment (2 * N + (1 + bAddr))) (δ : BitAssignment (len * w)) :
    let U_prep := (givInChunkEmb N bAddr (len * w)).embedUnitary
        (givensGateListUnitary (N := N) w start len hbound fwd is) *
      (qromInChunkEmb N bAddr (len * w)).embedUnitary
        (qromEffUnitary bAddr (len * w) 0 K tbl)
    let fT := chunkTrashFn (N := N) bAddr (len * w) K tbl
    let γs : BitAssignment (2 * N) := fun j ↦ γ (Fin.castAdd (1 + bAddr) j)
    let γca : BitAssignment (1 + bAddr) := fun j ↦ γ (Fin.natAdd (2 * N) j)
    let val := bitsVal (fun j ↦ δ j + fT γ j)
    U_prep.1 *ᵥ ket (Fin.addCases γ δ) =
      ∑ κs : BitAssignment (2 * N),
        ((givensListOnSys (N := N) w start len hbound fwd is val).1
          ((basisBits (2 * N)).symm κs) ((basisBits (2 * N)).symm γs)) •
        ket (Fin.addCases (Fin.addCases κs γca) (fun j ↦ δ j + fT (Fin.addCases κs γca) j)) := by
  intro U_prep fT γs γca val
  have hf_eq : ∀ κs : BitAssignment (2 * N), fT (Fin.addCases κs γca) = fT γ := fun κs ↦ by
    unfold fT chunkTrashFn
    simp only [Fin.addCases_right]
    rfl
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_qromInChunkEmb, ket_givInChunkEmb]
  exact Finset.sum_congr rfl fun κs _ ↦ by rw [hf_eq κs]

end QuantumComputation.THC
