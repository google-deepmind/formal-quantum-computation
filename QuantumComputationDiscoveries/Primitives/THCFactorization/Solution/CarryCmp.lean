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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.ArithmeticExtras

/-!
# `CleanSim` Proofs for `gidneyCarryOutWithCin`, `gidneyCarryOut`, & `cmpLt`

Proves exact `4 * w`-`T`, `0`-`TOFF` simulation for out-of-place carry-out and less-than
comparison (`out ⊕= [rA < rB]`, leaving `rA, rB` untouched).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit
open scoped Matrix Circuit.Notation

/-! ## Section 1: Reference Unitary for Carry-Out and Less-Than -/

/-- Exact carry-out bit `(t + a + c) / 2^w` in `ZMod 2`. -/
def carryBit (w a b c : ℕ) : ZMod 2 := ((a + b + c) / 2 ^ w : ℕ)

theorem carryBit_succ (k a0 b0 c0 aHi bHi : ℕ) :
    carryBit (k + 1) (a0 + 2 * aHi) (b0 + 2 * bHi) c0 =
      carryBit k aHi bHi ((a0 + b0 + c0) / 2) := by
  unfold carryBit
  have hdiv : ((a0 + 2 * aHi) + (b0 + 2 * bHi) + c0) / 2 ^ (k + 1) =
      (aHi + bHi + (a0 + b0 + c0) / 2) / 2 ^ k := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    have hsum : (a0 + 2 * aHi) + (b0 + 2 * bHi) + c0 =
        (a0 + b0 + c0) + 2 * (aHi + bHi) := by omega
    rw [hsum, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]
  rw [hdiv]

theorem carryBit_lt_eq (w a b : ℕ) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    carryBit w (2 ^ w - 1 - a) b 0 = if a < b then 1 else 0 := by
  unfold carryBit
  rw [add_zero]
  split_ifs with hlt
  · have hge : 2 ^ w ≤ (2 ^ w - 1 - a) + b := by omega
    have hlt2 : (2 ^ w - 1 - a) + b < 2 * 2 ^ w := by omega
    have hd : ((2 ^ w - 1 - a) + b) / 2 ^ w = 1 := by
      have hpos : 0 < 2 ^ w := by positivity
      have hdm := Nat.div_add_mod ((2 ^ w - 1 - a) + b) (2 ^ w)
      have hml := Nat.mod_lt ((2 ^ w - 1 - a) + b) hpos
      set q := ((2 ^ w - 1 - a) + b) / 2 ^ w
      by_contra hne
      rcases lt_or_gt_of_ne hne with hq0 | hq2
      · have hq_eq : q = 0 := Nat.lt_one_iff.mp hq0
        change 2 ^ w * q + ((2 ^ w - 1 - a) + b) % 2 ^ w = (2 ^ w - 1 - a) + b at hdm
        rw [hq_eq, mul_zero, zero_add] at hdm; omega
      · have h2 : 2 * 2 ^ w ≤ 2 ^ w * q := by nlinarith
        change 2 ^ w * q + ((2 ^ w - 1 - a) + b) % 2 ^ w = (2 ^ w - 1 - a) + b at hdm
        omega
    rw [hd]; rfl
  · have hlt1 : (2 ^ w - 1 - a) + b < 2 ^ w := by omega
    rw [Nat.div_eq_of_lt hlt1]; rfl

/-- Exact involution on `(cin, rA, rB, out)` flipping `out` by `carryBit w a b c`. -/
def carryOutWithCinFun (w : ℕ) (γ : BitAssignment (1 + (w + (w + 1)))) :
    BitAssignment (1 + (w + (w + 1))) :=
  let oIdx : Fin (1 + (w + (w + 1))) := Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w 0))
  let aVal := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd (w + 1) j)))
  let bVal := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd 1 j))))
  Function.update γ oIdx (γ oIdx + carryBit w aVal bVal (γ 0).val)

theorem carryOutWithCinFun_invol (w : ℕ) (γ) :
    carryOutWithCinFun w (carryOutWithCinFun w γ) = γ := by
  let oIdx : Fin (1 + (w + (w + 1))) := Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w (0 : Fin 1)))
  have ho0 : (0 : Fin (1 + (w + (w + 1)))) ≠ oIdx := by
    intro h; have := congrArg Fin.val h; simp [oIdx, Fin.val_natAdd] at this; omega
  have hoa : ∀ j : Fin w, Fin.natAdd 1 (Fin.castAdd (w + 1) j) ≠ oIdx := by
    intro j h; have := congrArg Fin.val h
    simp [oIdx, Fin.val_natAdd, Fin.val_castAdd] at this; omega
  have hob : ∀ j : Fin w, Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd 1 j)) ≠ oIdx := by
    intro j h; have := congrArg Fin.val h
    simp [oIdx, Fin.val_natAdd, Fin.val_castAdd] at this; omega
  unfold carryOutWithCinFun
  dsimp only
  rw [Function.update_of_ne ho0,
    show (fun j : Fin w ↦ Function.update γ _ _ (Fin.natAdd 1 (Fin.castAdd (w + 1) j))) =
      (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd (w + 1) j))) from
      funext fun j ↦ Function.update_of_ne (hoa j) ..,
    show (fun j : Fin w ↦ Function.update γ _ _ (Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd 1 j)))) =
      (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd 1 j)))) from
      funext fun j ↦ Function.update_of_ne (hob j) ..,
    Function.update_self, Function.update_idem, add_assoc, CharTwo.add_self_eq_zero,
    add_zero, Function.update_eq_self]

/-- Package `carryOutWithCinFun` as a `Unitary`. -/
noncomputable def carryOutWithCinUnitary (w : ℕ) : Unitary (2 ^ (1 + (w + (w + 1)))) :=
  bitPermUnitary ⟨carryOutWithCinFun w, carryOutWithCinFun w,
    carryOutWithCinFun_invol w, carryOutWithCinFun_invol w⟩

theorem ket_carryOutWithCinUnitary {w n : ℕ} (cin : Wire n) (rA rB : QRegister w n)
    (out : Wire n)
    (hca : (QRegister.singleton cin).DisjointWires rA)
    (hcb : (QRegister.singleton cin).DisjointWires rB)
    (hco : cin ≠ out)
    (hab : rA.DisjointWires rB)
    (hao : rA.DisjointWires (QRegister.singleton out))
    (hbo : rB.DisjointWires (QRegister.singleton out))
    (β : BitAssignment n) :
    let hbo' : rB.DisjointWires (QRegister.singleton out) := hbo
    let h_ab_o : rA.DisjointWires (rB.concat (QRegister.singleton out) hbo') :=
      disjoint_concat_right hbo' hab hao
    let h_c_abo : (QRegister.singleton cin).DisjointWires
        (rA.concat (rB.concat (QRegister.singleton out) hbo') h_ab_o) :=
      disjoint_concat_right h_ab_o hca (disjoint_concat_right hbo' hcb
        (QRegister.singleton_disjoint hco))
    (((QRegister.singleton cin).concat
        (rA.concat (rB.concat (QRegister.singleton out) hbo') h_ab_o) h_c_abo).embedUnitary
      (carryOutWithCinUnitary w)).1 *ᵥ ket β =
    ket (Function.update β out (β out + carryBit w (regVal rA β) (regVal rB β) (β cin).val)) := by
  intro hbo' h_ab_o h_c_abo
  let rR := (QRegister.singleton cin).concat
    (rA.concat (rB.concat (QRegister.singleton out) hbo') h_ab_o) h_c_abo
  rw [carryOutWithCinUnitary, embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1
  have hcin : rR 0 = cin := by
    change ((QRegister.singleton cin).concat _ _) (Fin.castAdd _ 0) = cin
    rw [QRegister.concat_apply_left]; rfl
  have hrA : ∀ i : Fin w, rR (Fin.natAdd 1 (Fin.castAdd (w + 1) i)) = rA i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hrB : ∀ i : Fin w, rR (Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd 1 i))) = rB i := fun i ↦ by
    dsimp only [rR]
    rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hout : rR (Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w 0))) = out := by
    dsimp only [rR]
    rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_right]
    rfl
  funext q
  by_cases hq : q ∈ Set.range rR.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    change carryOutWithCinFun w (fun i ↦ β (rR i)) idx = _
    unfold carryOutWithCinFun; dsimp only
    by_cases hidx : idx = Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w 0))
    · subst hidx
      rw [Function.update_self]
      have ho_val : β (rR (Fin.natAdd 1 (Fin.natAdd w (Fin.natAdd w 0)))) = β out :=
        congrArg β hout
      have ha_fn : (fun j : Fin w ↦ β (rR (Fin.natAdd 1 (Fin.castAdd (w + 1) j)))) =
          (fun j : Fin w ↦ β (rA j)) := funext fun j ↦ congrArg β (hrA j)
      have hb_fn : (fun j : Fin w ↦ β (rR (Fin.natAdd 1 (Fin.natAdd w (Fin.castAdd 1 j))))) =
          (fun j : Fin w ↦ β (rB j)) := funext fun j ↦ congrArg β (hrB j)
      have hc_val : (β (rR 0)).val = (β cin).val := congrArg (fun x ↦ (β x).val) hcin
      dsimp only [regVal]
      rw [ho_val, ha_fn, hb_fn, hc_val, hout, Function.update_self]
    · rw [Function.update_of_ne hidx]
      have hne : rR idx ≠ out := by
        rw [← hout]; exact rR.wires.injective.ne hidx
      rw [Function.update_of_ne hne]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
    have hne : q ≠ out := fun h ↦ hq ⟨_, h ▸ hout⟩
    rw [Function.update_of_ne hne]

/-- Exact carry-free involution on `(rA, rB, out)` flipping `out` by `carryBit w a b 0`. -/
def carryOutFun (w : ℕ) (γ : BitAssignment (w + (w + 1))) : BitAssignment (w + (w + 1)) :=
  let oIdx : Fin (w + (w + 1)) := Fin.natAdd w (Fin.natAdd w 0)
  let aVal := bitsVal (fun j : Fin w ↦ γ (Fin.castAdd (w + 1) j))
  let bVal := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w (Fin.castAdd 1 j)))
  Function.update γ oIdx (γ oIdx + carryBit w aVal bVal 0)

theorem carryOutFun_invol (w : ℕ) (γ) : carryOutFun w (carryOutFun w γ) = γ := by
  have hoa : ∀ j : Fin w, Fin.castAdd (w + 1) j ≠ Fin.natAdd w (Fin.natAdd w 0) := by
    intro j h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  have hob : ∀ j : Fin w, Fin.natAdd w (Fin.castAdd 1 j) ≠ Fin.natAdd w (Fin.natAdd w 0) := by
    intro j h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  unfold carryOutFun; dsimp only
  rw [show (fun j : Fin w ↦ Function.update γ _ _ (Fin.castAdd (w + 1) j)) =
      (fun j : Fin w ↦ γ (Fin.castAdd (w + 1) j)) from
      funext fun j ↦ Function.update_of_ne (hoa j) ..,
    show (fun j : Fin w ↦ Function.update γ _ _ (Fin.natAdd w (Fin.castAdd 1 j))) =
      (fun j : Fin w ↦ γ (Fin.natAdd w (Fin.castAdd 1 j))) from
      funext fun j ↦ Function.update_of_ne (hob j) ..,
    Function.update_self, Function.update_idem, add_assoc, CharTwo.add_self_eq_zero,
    add_zero, Function.update_eq_self]

noncomputable def carryOutUnitary (w : ℕ) : Unitary (2 ^ (w + (w + 1))) :=
  bitPermUnitary ⟨carryOutFun w, carryOutFun w, carryOutFun_invol w, carryOutFun_invol w⟩

theorem ket_carryOutUnitary {w n : ℕ} (rA rB : QRegister w n) (out : Wire n)
    (hab : rA.DisjointWires rB) (hao : rA.DisjointWires (QRegister.singleton out))
    (hbo : rB.DisjointWires (QRegister.singleton out)) (β : BitAssignment n) :
    let h_ab_o : rA.DisjointWires (rB.concat (QRegister.singleton out) hbo) :=
      disjoint_concat_right hbo hab hao
    ((rA.concat (rB.concat (QRegister.singleton out) hbo) h_ab_o).embedUnitary
      (carryOutUnitary w)).1 *ᵥ ket β =
    ket (Function.update β out (β out + carryBit w (regVal rA β) (regVal rB β) 0)) := by
  intro h_ab_o
  let rR := rA.concat (rB.concat (QRegister.singleton out) hbo) h_ab_o
  rw [carryOutUnitary, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1
  have hrA : ∀ i : Fin w, rR (Fin.castAdd (w + 1) i) = rA i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_left]
  have hrB : ∀ i : Fin w, rR (Fin.natAdd w (Fin.castAdd 1 i)) = rB i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hout : rR (Fin.natAdd w (Fin.natAdd w 0)) = out := by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
  funext q
  by_cases hq : q ∈ Set.range rR.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    change carryOutFun w (fun i ↦ β (rR i)) idx = _
    unfold carryOutFun; dsimp only
    by_cases hidx : idx = Fin.natAdd w (Fin.natAdd w 0)
    · subst hidx; rw [Function.update_self, hout, Function.update_self]
      have ha_fn : bitsVal (fun j : Fin w ↦ β (rR (Fin.castAdd (w + 1) j))) = regVal rA β := by
        dsimp only [regVal]; congr 1; funext j; exact congrArg β (hrA j)
      have hb_fn : bitsVal (fun j : Fin w ↦ β (rR (Fin.natAdd w (Fin.castAdd 1 j)))) =
          regVal rB β := by
        dsimp only [regVal]; congr 1; funext j; exact congrArg β (hrB j)
      have ho_val : β (rR (Fin.natAdd w (Fin.natAdd w 0))) = β out := congrArg β hout
      exact congrArg₂ (· + ·) rfl (by rw [ha_fn, hb_fn])
    · rw [Function.update_of_ne hidx,
        Function.update_of_ne (by rw [← hout]; exact rR.wires.injective.ne hidx)]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq, Function.update_of_ne (fun h ↦ hq ⟨_, h ▸ hout⟩)]

/-- Exact involution on `(rA, rB, out)` flipping `out` by `[rA < rB]`. -/
def cmpLtFun (w : ℕ) (γ : BitAssignment (w + (w + 1))) : BitAssignment (w + (w + 1)) :=
  let oIdx : Fin (w + (w + 1)) := Fin.natAdd w (Fin.natAdd w 0)
  let aVal := bitsVal (fun j : Fin w ↦ γ (Fin.castAdd (w + 1) j))
  let bVal := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w (Fin.castAdd 1 j)))
  Function.update γ oIdx (γ oIdx + if aVal < bVal then 1 else 0)

theorem cmpLtFun_invol (w : ℕ) (γ) : cmpLtFun w (cmpLtFun w γ) = γ := by
  have hoa : ∀ j : Fin w, Fin.castAdd (w + 1) j ≠ Fin.natAdd w (Fin.natAdd w 0) := by
    intro j h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  have hob : ∀ j : Fin w, Fin.natAdd w (Fin.castAdd 1 j) ≠ Fin.natAdd w (Fin.natAdd w 0) := by
    intro j h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  unfold cmpLtFun; dsimp only
  rw [show (fun j : Fin w ↦ Function.update γ _ _ (Fin.castAdd (w + 1) j)) =
      (fun j : Fin w ↦ γ (Fin.castAdd (w + 1) j)) from
      funext fun j ↦ Function.update_of_ne (hoa j) ..,
    show (fun j : Fin w ↦ Function.update γ _ _ (Fin.natAdd w (Fin.castAdd 1 j))) =
      (fun j : Fin w ↦ γ (Fin.natAdd w (Fin.castAdd 1 j))) from
      funext fun j ↦ Function.update_of_ne (hob j) ..,
    Function.update_self, Function.update_idem, add_assoc, CharTwo.add_self_eq_zero,
    add_zero, Function.update_eq_self]

noncomputable def cmpLtUnitary (w : ℕ) : Unitary (2 ^ (w + (w + 1))) :=
  bitPermUnitary ⟨cmpLtFun w, cmpLtFun w, cmpLtFun_invol w, cmpLtFun_invol w⟩

theorem ket_cmpLtUnitary {w n : ℕ} (rA rB : QRegister w n) (out : Wire n)
    (hab : rA.DisjointWires rB) (hao : rA.DisjointWires (QRegister.singleton out))
    (hbo : rB.DisjointWires (QRegister.singleton out)) (β : BitAssignment n) :
    let h_ab_o : rA.DisjointWires (rB.concat (QRegister.singleton out) hbo) :=
      disjoint_concat_right hbo hab hao
    ((rA.concat (rB.concat (QRegister.singleton out) hbo) h_ab_o).embedUnitary
      (cmpLtUnitary w)).1 *ᵥ ket β =
    ket (Function.update β out (β out + if regVal rA β < regVal rB β then 1 else 0)) := by
  intro h_ab_o
  let rR := rA.concat (rB.concat (QRegister.singleton out) hbo) h_ab_o
  rw [cmpLtUnitary, embedUnitary_bitPermUnitary_mulVec_ket]; congr 1
  have hrA : ∀ i : Fin w, rR (Fin.castAdd (w + 1) i) = rA i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_left]
  have hrB : ∀ i : Fin w, rR (Fin.natAdd w (Fin.castAdd 1 i)) = rB i := fun i ↦ by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hout : rR (Fin.natAdd w (Fin.natAdd w 0)) = out := by
    dsimp only [rR]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl
  funext q
  by_cases hq : q ∈ Set.range rR.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    change cmpLtFun w (fun i ↦ β (rR i)) idx = _
    unfold cmpLtFun; dsimp only
    by_cases hidx : idx = Fin.natAdd w (Fin.natAdd w 0)
    · subst hidx; rw [Function.update_self, hout, Function.update_self]
      have ha_fn : bitsVal (fun j : Fin w ↦ β (rR (Fin.castAdd (w + 1) j))) = regVal rA β := by
        dsimp only [regVal]; congr 1; funext j; exact congrArg β (hrA j)
      have hb_fn : bitsVal (fun j : Fin w ↦ β (rR (Fin.natAdd w (Fin.castAdd 1 j)))) =
          regVal rB β := by
        dsimp only [regVal]; congr 1; funext j; exact congrArg β (hrB j)
      have ho_val : β (rR (Fin.natAdd w (Fin.natAdd w 0))) = β out := congrArg β hout
      exact congrArg₂ (· + ·) rfl (if_congr (by rw [ha_fn, hb_fn]) rfl rfl)
    · rw [Function.update_of_ne hidx,
        Function.update_of_ne (by rw [← hout]; exact rR.wires.injective.ne hidx)]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq, Function.update_of_ne (fun h ↦ hq ⟨_, h ▸ hout⟩)]

/-! ## Section 2: `CleanSim` Proofs for `gidneyCarryOutWithCin`, `gidneyCarryOut`, & `cmpLt` -/

/-- Exact `CleanSim` proof for `gidneyCarryOutWithCin` (`4 * w` `T`, `0` `TOFF`, `w` clean
ancillas). -/
theorem gidneyCarryOutWithCin_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (cin : Wire n) (rA rB rAnc : QRegister w n) (out : Wire n)
      (hca : (QRegister.singleton cin).DisjointWires rA)
      (hcb : (QRegister.singleton cin).DisjointWires rB)
      (hcan : (QRegister.singleton cin).DisjointWires rAnc)
      (hco : cin ≠ out)
      (hab : rA.DisjointWires rB)
      (haan : rA.DisjointWires rAnc)
      (hao : rA.DisjointWires (QRegister.singleton out))
      (hban : rB.DisjointWires rAnc)
      (hbo : rB.DisjointWires (QRegister.singleton out))
      (hano : rAnc.DisjointWires (QRegister.singleton out)),
      CleanSim
        ((QRegister.singleton cin).concat
          (rA.concat (rB.concat (QRegister.singleton out) hbo)
            (disjoint_concat_right hbo hab hao))
          (disjoint_concat_right (disjoint_concat_right hbo hab hao) hca
            (disjoint_concat_right hbo hcb (QRegister.singleton_disjoint hco))))
        rAnc (carryOutWithCinUnitary w)
        (gidneyCarryOutWithCin v w cin rA rB rAnc out
          hca hcb hcan hco hab haan hao hban hbo hano)
  | 0, cin, rA, rB, rAnc, out, hca, hcb, hcan, hco, hab, haan, hao, hban, hbo, hano => by
    let rR := (QRegister.singleton cin).concat
      (rA.concat (rB.concat (QRegister.singleton out) hbo)
        (disjoint_concat_right hbo hab hao))
      (disjoint_concat_right (disjoint_concat_right hbo hab hao) hca
        (disjoint_concat_right hbo hcb (QRegister.singleton_disjoint hco)))
    have hdisj : rR.DisjointWires rAnc :=
      disjoint_concat_left _ hcan (disjoint_concat_left _ haan
        (disjoint_concat_left hbo hban hano.symm))
    have h1 := CleanSim.ofCNOT (Var := Var) rR rAnc hdisj (0 : Wire 2) (1 : Wire 2) (by decide)
    have hU : (Circuit.CNOT (0 : Wire 2) (1 : Wire 2) (by decide)).eval =
        carryOutWithCinUnitary 0 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [ket_CNOT]
      let emptyReg : QRegister 0 2 := { wires := ⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩ }
      have hket := ket_carryOutWithCinUnitary (w := 0) (n := 2) 0
        emptyReg emptyReg 1
        (by rw [QRegister.disjoint_iff]; intro _ j; exact Fin.elim0 j)
        (by rw [QRegister.disjoint_iff]; intro _ j; exact Fin.elim0 j)
        (by decide)
        (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i)
        (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i)
        (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i) γ
      have hreg : (QRegister.singleton (0 : Wire 2)).concat
          (emptyReg.concat (emptyReg.concat (QRegister.singleton 1)
            (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i))
            (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i))
          (by rw [QRegister.disjoint_iff]; intro i j; fin_cases i
              refine Fin.addCases (fun a ↦ Fin.elim0 a)
                (Fin.addCases (fun b ↦ Fin.elim0 b) (fun c ↦ ?_)) j
              fin_cases c; decide) =
          QRegister.whole 2 := by
        ext i; fin_cases i <;> rfl
      dsimp only at hket
      rw [hreg, QRegister.whole_embedUnitary] at hket
      rw [hket]; congr 1
      have hval0 : ∀ r : QRegister 0 2, regVal r γ = 0 := fun r ↦ by
        have := regVal_lt r γ; simp at this; exact this
      simp [hval0, carryBit]
    have hw0 : rR (0 : Wire 2) = cin := by
      change ((QRegister.singleton cin).concat _ _) (Fin.castAdd _ 0) = cin
      rw [QRegister.concat_apply_left]; rfl
    have hw1 : rR (1 : Wire 2) = out := by
      change ((QRegister.singleton cin).concat _ _) (Fin.natAdd 1 (Fin.natAdd 0 (Fin.natAdd 0 0))) = out
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_right]
      rfl
    rw [hU] at h1
    simpa only [gidneyCarryOutWithCin, hw0, hw1] using h1
  | k + 1, cin, rA, rB, rAnc, out, hca, hcb, hcan, hco, hab, haan, hao, hban, hbo, hano => by
    let hbo' := hbo
    let h_ab_o := disjoint_concat_right hbo' hab hao
    let h_c_abo := disjoint_concat_right h_ab_o hca
      (disjoint_concat_right hbo' hcb (QRegister.singleton_disjoint hco))
    let rR := (QRegister.singleton cin).concat
      (rA.concat (rB.concat (QRegister.singleton out) hbo') h_ab_o) h_c_abo
    let a0 := rA 0; let b0 := rB 0; let c0 := rAnc 0
    have hdisj : rR.DisjointWires rAnc :=
      disjoint_concat_left h_c_abo hcan (disjoint_concat_left h_ab_o haan
        (disjoint_concat_left hbo' hban hano.symm))
    have hta : rR.DisjointWires (QRegister.singleton c0) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]; exact hdisj.ne i 0
    have htr : rR.DisjointWires (tailReg rAnc) := tailReg_disjoint_right hdisj
    have har : (QRegister.singleton c0).DisjointWires (tailReg rAnc) :=
      QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tb : (QRegister.singleton c0).DisjointWires (tailReg rB) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply, tailReg_apply]
      exact (hban.ne j.succ 0).symm
    have hc0_o : c0 ≠ out := by simpa [QRegister.singleton_apply] using hano.ne 0 0
    have hta_tb := tailReg_disjoint_right (tailReg_disjoint_left hab)
    have hta_tanc := tailReg_disjoint_right (tailReg_disjoint_left haan)
    have hta_o := tailReg_disjoint_left hao
    have htb_tanc := tailReg_disjoint_right (tailReg_disjoint_left hban)
    have htb_o := tailReg_disjoint_left hbo
    have htanc_o := tailReg_disjoint_left hano
    have hIH := gidneyCarryOutWithCin_cleanSim v k c0 (tailReg rA) (tailReg rB) (tailReg rAnc) out
      hc0_ta hc0_tb har hc0_o hta_tb hta_tanc hta_o htb_tanc htb_o htanc_o
    let rExt := rR.concat (QRegister.singleton c0) hta
    have hdisj_ext : rExt.DisjointWires (tailReg rAnc) := disjoint_concat_left hta htr har
    let rEmb : QRegister (1 + (k + (k + 1))) ((1 + (k + 1 + (k + 1 + 1))) + 1) :=
      { wires :=
          { toFun := fun i ↦
              if h0 : i.val = 0 then
                Fin.natAdd (1 + (k + 1 + (k + 1 + 1))) 0
              else if ha : i.val < 1 + k then
                Fin.castAdd 1 ⟨1 + i.val, by omega⟩
              else if hb : i.val < 1 + k + k then
                Fin.castAdd 1 ⟨2 + i.val, by omega⟩
              else
                Fin.castAdd 1 ⟨1 + (k + 1) + (k + 1), by omega⟩
            inj' := by
              intro x y hxy
              have hv := congrArg Fin.val hxy
              have hxlt := x.isLt; have hylt := y.isLt
              by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
              · ext; omega
              · simp only [hx0, hy0, ↓reduceDIte] at hv
                split_ifs at hv <;> simp only [Fin.val_natAdd, Fin.val_castAdd] at hv <;> omega
              · simp only [hx0, hy0, ↓reduceDIte] at hv
                split_ifs at hv <;> simp only [Fin.val_natAdd, Fin.val_castAdd] at hv <;> omega
              · simp only [hx0, hy0, ↓reduceDIte] at hv
                split_ifs at hv <;> simp only [Fin.val_castAdd] at hv <;>
                  ext <;> omega } }
    have hcomp : ∀ i,
        ((QRegister.singleton c0).concat
          ((tailReg rA).concat ((tailReg rB).concat (QRegister.singleton out) htb_o)
            (disjoint_concat_right htb_o hta_tb hta_o))
          (disjoint_concat_right _ hc0_ta
            (disjoint_concat_right htb_o hc0_tb (QRegister.singleton_disjoint hc0_o)))) i =
        rExt (rEmb i) := by
      intro idx
      refine Fin.addCases (fun i0 ↦ ?_)
        (Fin.addCases (fun ia ↦ ?_) (Fin.addCases (fun ib ↦ ?_) (fun io ↦ ?_))) idx
      · cases Subsingleton.elim i0 0
        have h : rEmb (Fin.castAdd _ 0) = Fin.natAdd (1 + (k + 1 + (k + 1 + 1))) 0 := by
          apply Fin.ext; change (Fin.natAdd (1 + (k + 1 + (k + 1 + 1))) 0 : Fin _).val = _; rfl
        rw [h, QRegister.concat_apply_left, QRegister.singleton_apply]
        dsimp only [rExt]; rw [QRegister.concat_apply_right, QRegister.singleton_apply]
      · have h : rEmb (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)) =
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd (k + 2) ia.succ)) := by
          apply Fin.ext; dsimp only [rEmb]
          change Fin.val (if h0 : _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd])]
          simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_left, tailReg_apply]
        dsimp only [rExt, rR]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]
      · have h : rEmb (Fin.natAdd 1 (Fin.natAdd k (Fin.castAdd 1 ib))) =
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (k + 1) (Fin.castAdd 1 ib.succ))) := by
          apply Fin.ext; dsimp only [rEmb]
          change Fin.val (if h0 : _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
          simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right,
          QRegister.concat_apply_left, tailReg_apply]
        dsimp only [rExt, rR]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
          QRegister.concat_apply_right, QRegister.concat_apply_left]
      · cases Subsingleton.elim io 0
        have h : rEmb (Fin.natAdd 1 (Fin.natAdd k (Fin.natAdd k 0))) =
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (k + 1) (Fin.natAdd (k + 1) 0))) := by
          apply Fin.ext; dsimp only [rEmb]
          change Fin.val (if h0 : _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_natAdd]),
            dite_eq_right (by simp [Fin.val_natAdd]),
            dite_eq_right (by simp [Fin.val_natAdd]; omega)]
          simp [Fin.val_natAdd]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right,
          QRegister.concat_apply_right]
        dsimp only [rExt, rR]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right,
          QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hInnerExt := CleanSim.ofSubTarget rEmb hcomp hIH
    let idxCinE : Wire ((1 + (k + 1 + (k + 1 + 1))) + 1) := Fin.castAdd 1 0
    let idxC0E : Wire ((1 + (k + 1 + (k + 1 + 1))) + 1) := Fin.natAdd (1 + (k + 1 + (k + 1 + 1))) 0
    have hCE_ne : idxCinE ≠ idxC0E := by simp [idxCinE, idxC0E, Fin.ext_iff]
    have hCC := CleanSim.ofCNOT (Var := Var) rExt (tailReg rAnc) hdisj_ext idxCinE idxC0E hCE_ne
    have hBodyExt := CleanSim.seq hdisj_ext hCC (CleanSim.seq hdisj_ext hInnerExt hCC)
    let U_body := (Circuit.CNOT idxCinE idxC0E hCE_ne).eval *
      rEmb.embedUnitary (carryOutWithCinUnitary k) * (Circuit.CNOT idxCinE idxC0E hCE_ne).eval
    let idxCin : Wire (1 + (k + 1 + (k + 1 + 1))) := 0
    let idxA0 : Wire (1 + (k + 1 + (k + 1 + 1))) := Fin.natAdd 1 (Fin.castAdd (k + 2) 0)
    let idxB0 : Wire (1 + (k + 1 + (k + 1 + 1))) := Fin.natAdd 1 (Fin.natAdd (k + 1) (Fin.castAdd 1 0))
    have hCA0 : idxCin ≠ idxA0 := by simp [idxCin, idxA0, Fin.ext_iff]
    have hCB0 : idxCin ≠ idxB0 := by simp [idxCin, idxB0, Fin.ext_iff]
    have hAB0 : idxA0 ≠ idxB0 := by simp [idxA0, idxB0, Fin.ext_iff]
    have hca0 : cin ≠ a0 := hca.ne 0 0
    have hcb0 : cin ≠ b0 := hcb.ne 0 0
    have hab0 : a0 ≠ b0 := hab.ne 0 0
    have hw_cin : rR idxCin = cin := by
      change ((QRegister.singleton cin).concat _ _) (Fin.castAdd _ 0) = cin
      rw [QRegister.concat_apply_left]; rfl
    have hw_a0 : rR idxA0 = a0 := by
      dsimp only [rR, idxA0, a0]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hw_b0 : rR idxB0 = b0 := by
      dsimp only [rR, idxB0, b0]
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hw_cinE : rExt idxCinE = cin := by
      dsimp only [rExt, idxCinE]; rw [QRegister.concat_apply_left]; exact hw_cin
    have hw_c0E : rExt idxC0E = c0 := by
      dsimp only [rExt, idxC0E]; rw [QRegister.concat_apply_right]; rfl
    let C_ca := (Circuit.CNOT idxCin idxA0 hCA0).eval
    let C_cb := (Circuit.CNOT idxCin idxB0 hCB0).eval
    let U_mid := C_cb * C_ca * carryOutWithCinUnitary (k + 1) * C_cb * C_ca
    have hcc_on : (Circuit.CNOT idxCinE idxC0E hCE_ne).onRegister rExt =
        Circuit.CNOT cin c0 (hcan.ne 0 0) := by
      simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
        heq_eq_eq, true_and]
      ext j; fin_cases j
      · exact congrArg Fin.val hw_cinE
      · exact congrArg Fin.val hw_c0E
    have hBody_ket : ∀ β : BitAssignment n,
        (rExt.embedUnitary U_body).1 *ᵥ ket β =
          ket (Function.update β out (β out +
            carryBit k (regVal (tailReg rA) β) (regVal (tailReg rB) β) (β c0 + β cin).val)) := by
      intro β
      have hEmb_eq := (embedUnitary_comp _ rExt rEmb hcomp (carryOutWithCinUnitary k)).symm
      have hcc_ev : rExt.embedUnitary (Circuit.CNOT idxCinE idxC0E hCE_ne).eval =
          (Circuit.CNOT cin c0 (hcan.ne 0 0)).eval := by rw [← hcc_on, Circuit.eval_onRegister]
      simp only [U_body, QRegister.embedUnitary_mul, hcc_ev, hEmb_eq, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec]
      rw [ket_CNOT cin c0 (hcan.ne 0 0),
        ket_carryOutWithCinUnitary c0 (tailReg rA) (tailReg rB) out hc0_ta hc0_tb hc0_o
          hta_tb hta_o htb_o,
        ket_CNOT cin c0 (hcan.ne 0 0)]
      congr 1; funext q
      have hc0_cin : c0 ≠ cin := by
        intro h; exact hcan.ne 0 0 (by simpa [c0, QRegister.singleton_apply] using h.symm)
      rw [regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_ta),
        regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_tb),
        Function.update_self]
      by_cases hq1 : q = c0
      · subst hq1; simp [hc0_o, add_assoc, Function.update_of_ne hco,
          CharTwo.add_self_eq_zero, Function.update_of_ne hc0_cin.symm]
      · by_cases hq2 : q = out
        · subst hq2; simp [hq1, hc0_o.symm]
        · simp [hq1, hq2]
    have hEff_ket : ∀ β : BitAssignment n,
        (rR.embedUnitary U_mid).1 *ᵥ ket β =
          ket (Function.update β out (β out +
            carryBit k (regVal (tailReg rA) β) (regVal (tailReg rB) β)
              (β cin + β a0 * β b0).val)) := by
      intro β
      have hca_on : (Circuit.CNOT idxCin idxA0 hCA0).onRegister rR = Circuit.CNOT cin a0 hca0 := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val hw_cin
        · exact congrArg Fin.val hw_a0
      have hcb_on : (Circuit.CNOT idxCin idxB0 hCB0).onRegister rR = Circuit.CNOT cin b0 hcb0 := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]; ext j; fin_cases j
        · exact congrArg Fin.val hw_cin
        · exact congrArg Fin.val hw_b0
      have hca_ev : rR.embedUnitary C_ca = (Circuit.CNOT cin a0 hca0).eval := by
        rw [← hca_on, Circuit.eval_onRegister]
      have hcb_ev : rR.embedUnitary C_cb = (Circuit.CNOT cin b0 hcb0).eval := by
        rw [← hcb_on, Circuit.eval_onRegister]
      simp only [U_mid, QRegister.embedUnitary_mul, hca_ev, hcb_ev, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec]
      rw [ket_CNOT cin a0 hca0, ket_CNOT cin b0 hcb0,
        ket_carryOutWithCinUnitary cin rA rB out hca hcb hco hab hao hbo,
        ket_CNOT cin a0 hca0, ket_CNOT cin b0 hcb0]
      congr 1
      have ha0_o : a0 ≠ out := hao.ne 0 0
      have hb0_o : b0 ≠ out := hbo.ne 0 0
      have h1a : regVal (tailReg rA)
          (Function.update (Function.update β a0 (β a0 + β cin)) b0 (β b0 + β cin)) =
          regVal (tailReg rA) β := by
        rw [regVal_update_disjoint _ _ (by
            rw [QRegister.disjoint_iff]; intro i j
            rw [tailReg_apply, QRegister.singleton_apply]; exact hab.ne i.succ 0),
          regVal_update_disjoint _ _ (tailReg_disjoint_head rA)]
      have h1b : regVal (tailReg rB)
          (Function.update (Function.update β a0 (β a0 + β cin)) b0 (β b0 + β cin)) =
          regVal (tailReg rB) β := by
        rw [regVal_update_disjoint _ _ (tailReg_disjoint_head rB),
          regVal_update_disjoint _ _ (by
            rw [QRegister.disjoint_iff]; intro i j
            rw [tailReg_apply, QRegister.singleton_apply]; exact (hab.ne 0 i.succ).symm)]
      have hcar : ((β a0 + β cin).val + (β b0 + β cin).val + (β cin).val) / 2 =
          (β cin + β a0 * β b0).val := by
        generalize β a0 = x; generalize β b0 = y; generalize β cin = z
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      have hbit' :
          carryBit (k + 1)
            (regVal rA (Function.update (Function.update β a0 (β a0 + β cin)) b0 (β b0 + β cin)))
            (regVal rB (Function.update (Function.update β a0 (β a0 + β cin)) b0 (β b0 + β cin)))
            (β cin).val =
          carryBit k (regVal (tailReg rA) β) (regVal (tailReg rB) β)
            (β cin + β a0 * β b0).val := by
        rw [regVal_succ rA, regVal_succ rB, h1a, h1b,
          Function.update_of_ne hab0, Function.update_self, Function.update_self,
          carryBit_succ, hcar]
      simp only [Function.update_of_ne hab0.symm, Function.update_of_ne hca0,
        Function.update_of_ne hcb0, Function.update_of_ne hb0_o,
        Function.update_of_ne ha0_o,
        Function.update_of_ne hca0.symm, Function.update_of_ne hcb0.symm,
        Function.update_of_ne hb0_o.symm, Function.update_of_ne ha0_o.symm]
      rw [hbit']
      funext q
      by_cases hq1 : q = b0
      · subst hq1
        simp only [Function.update_self, Function.update_of_ne hb0_o.symm,
          Function.update_of_ne hcb0.symm, Function.update_of_ne hca0.symm,
          Function.update_of_ne hca0, Function.update_of_ne hcb0,
          Function.update_of_ne hab0, Function.update_of_ne hab0.symm,
          Function.update_of_ne hco]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact (Function.update_of_ne hb0_o ..).symm
      · by_cases hq2 : q = a0
        · subst hq2
          simp only [Function.update_of_ne hq1, Function.update_self,
            Function.update_of_ne ha0_o.symm, Function.update_of_ne hca0.symm,
            Function.update_of_ne hcb0.symm, Function.update_of_ne hca0,
            Function.update_of_ne hcb0, Function.update_of_ne hab0,
            Function.update_of_ne hab0.symm, Function.update_of_ne hco]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          exact (Function.update_of_ne ha0_o ..).symm
        · by_cases hq3 : q = out
          · subst hq3; simp [hq1, hq2]
          · simp [hq1, hq2, hq3]
    have hconj := hconj_of_ket_perm rR c0 hta idxA0 idxB0 hAB0 U_body U_mid _ _
      hBody_ket hEff_ket
      (fun β ↦ Function.update_of_ne hc0_o ..)
      (fun β ↦ by rw [hw_a0]; exact Function.update_of_ne (hao.ne 0 0) ..)
      (fun β ↦ by rw [hw_b0]; exact Function.update_of_ne (hbo.ne 0 0) ..)
      (fun β ↦ Function.update_of_ne hc0_o ..)
      (fun β hanc ↦ by
        rw [hw_a0, hw_b0] at hanc
        have hc0_cin : cin ≠ c0 := by simpa [c0, QRegister.singleton_apply] using hcan.ne 0 0
        rw [hanc,
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_ta),
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_tb),
          Function.update_of_ne hc0_cin]
        funext q
        by_cases h1 : q = out
        · subst h1
          simp only [Function.update_self, Function.update_of_ne hc0_o.symm]
          exact congrArg (fun z : ZMod 2 ↦ β q +
            carryBit k (regVal (tailReg rA) β) (regVal (tailReg rB) β) z.val)
            (by
              rw [Function.update_of_ne (haan.ne 0 0), Function.update_of_ne (hban.ne 0 0),
                mul_comm, add_comm])
        · by_cases h2 : q = c0
          · subst h2; simp [h1]
          · simp [h1, h2])
    have hBr := CleanSim.andBracket v rR c0 (tailReg rAnc) hta htr har idxA0 idxB0 hAB0
      hBodyExt hconj
    have hsub : ∀ i : Fin (1 + k), ∃ j : Fin (k + 1),
        ((QRegister.singleton c0).concat (tailReg rAnc) har) i = rAnc j := by
      intro i
      refine Fin.addCases
        (fun i0 ↦ ⟨0, by cases Subsingleton.elim i0 0
                         simp [c0, QRegister.concat_apply_left, QRegister.singleton_apply]⟩)
        (fun i1 ↦ ⟨i1.succ, by simp [QRegister.concat_apply_right, tailReg_apply]⟩) i
    have hBrAnc := CleanSim.ofSubScratch hdisj hsub hBr
    have hCA := CleanSim.ofCNOT (Var := Var) rR rAnc hdisj idxCin idxA0 hCA0
    have hCB := CleanSim.ofCNOT (Var := Var) rR rAnc hdisj idxCin idxB0 hCB0
    have hFull := CleanSim.seq hdisj hCA
      (CleanSim.seq hdisj hCB (CleanSim.seq hdisj hBrAnc (CleanSim.seq hdisj hCB hCA)))
    have hC_inv : ∀ (x y : Wire (1 + (k + 1 + (k + 1 + 1)))) (hxy : x ≠ y),
        (Circuit.CNOT x y hxy).eval * (Circuit.CNOT x y hxy).eval = 1 := by
      intro x y hxy; apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT, ket_CNOT]
      simp only [Function.update_self, Function.update_of_ne hxy, Function.update_idem,
        add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
      change ket γ = (1 : Matrix _ _ ℂ) *ᵥ ket γ; rw [Matrix.one_mulVec]
    have hcomm : C_ca * C_cb = C_cb * C_ca := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      simp only [C_ca, C_cb, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT,
        Function.update_of_ne hAB0, Function.update_of_ne hAB0.symm]
      congr 1; exact Function.update_comm hAB0.symm _ _ γ
    have hU_eq : ((C_ca * C_cb) * U_mid) * (C_cb * C_ca) = carryOutWithCinUnitary (k + 1) := by
      have h1 := hC_inv idxCin idxA0 hCA0
      have h2 := hC_inv idxCin idxB0 hCB0
      dsimp only [U_mid]
      calc ((C_ca * C_cb) * (C_cb * C_ca * carryOutWithCinUnitary (k + 1) * C_cb * C_ca)) *
              (C_cb * C_ca)
          = C_ca * (C_cb * C_cb) * C_ca * carryOutWithCinUnitary (k + 1) *
              C_cb * (C_ca * C_cb) * C_ca := by simp [mul_assoc]
        _ = (C_ca * C_ca) * carryOutWithCinUnitary (k + 1) *
              ((C_cb * C_cb) * (C_ca * C_ca)) := by
              rw [h2, mul_one, hcomm]; simp only [mul_assoc]
              rw [← mul_assoc C_cb C_cb, h2, one_mul]
        _ = carryOutWithCinUnitary (k + 1) := by rw [h1, h2, one_mul, mul_one, mul_one]
    have hU_eq_full :
        ((Circuit.CNOT idxCin idxA0 hCA0).eval * (Circuit.CNOT idxCin idxB0 hCB0).eval * U_mid *
          (Circuit.CNOT idxCin idxB0 hCB0).eval * (Circuit.CNOT idxCin idxA0 hCA0).eval) =
        carryOutWithCinUnitary (k + 1) := by
      simpa [C_ca, C_cb, mul_assoc] using hU_eq
    rw [hU_eq_full] at hFull
    have hP_eq :
        ((DynamicCircuit.circuit (Var := Var)
            (Circuit.CNOT (rR idxCin) (rR idxA0) (rR.wires.injective.ne hCA0))).seq
          ((DynamicCircuit.circuit
              (Circuit.CNOT (rR idxCin) (rR idxB0) (rR.wires.injective.ne hCB0))).seq
            ((andBracket v (rR idxA0) (rR idxB0) c0
                (rR.wires.injective.ne hAB0) (hta.ne idxA0 0) (hta.ne idxB0 0)
                ((DynamicCircuit.circuit
                    (Circuit.CNOT (rExt idxCinE) (rExt idxC0E) (rExt.wires.injective.ne hCE_ne))).seq
                  ((gidneyCarryOutWithCin v k c0 (tailReg rA) (tailReg rB) (tailReg rAnc) out
                      hc0_ta hc0_tb har hc0_o hta_tb hta_tanc hta_o htb_tanc htb_o htanc_o).seq
                    (DynamicCircuit.circuit
                      (Circuit.CNOT (rExt idxCinE) (rExt idxC0E)
                        (rExt.wires.injective.ne hCE_ne)))))).seq
              ((DynamicCircuit.circuit
                  (Circuit.CNOT (rR idxCin) (rR idxB0) (rR.wires.injective.ne hCB0))).seq
                (DynamicCircuit.circuit
                  (Circuit.CNOT (rR idxCin) (rR idxA0) (rR.wires.injective.ne hCA0))))))) =
        gidneyCarryOutWithCin v (k + 1) cin rA rB rAnc out
          hca hcb hcan hco hab haan hao hban hbo hano := by
      simp only [gidneyCarryOutWithCin, andBracket, hw_cin, hw_a0, hw_b0, hw_cinE, hw_c0E,
        a0, b0, c0]
    rwa [hP_eq] at hFull

/-- Exact `CleanSim` proof for `gidneyCarryOut` (`4 * w` `T`, `0` `TOFF`, `w` clean ancillas). -/
theorem gidneyCarryOut_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) :
    ∀ (w : ℕ) (rA rB rAnc : QRegister w n) (out : Wire n)
      (hab : rA.DisjointWires rB) (haan : rA.DisjointWires rAnc)
      (hao : rA.DisjointWires (QRegister.singleton out))
      (hban : rB.DisjointWires rAnc) (hbo : rB.DisjointWires (QRegister.singleton out))
      (hano : rAnc.DisjointWires (QRegister.singleton out)),
      CleanSim
        (rA.concat (rB.concat (QRegister.singleton out) hbo) (disjoint_concat_right hbo hab hao))
        rAnc (carryOutUnitary w)
        (gidneyCarryOut v w rA rB rAnc out hab haan hao hban hbo hano)
  | 0, rA, rB, rAnc, out, hab, haan, hao, hban, hbo, hano => by
    let rR := rA.concat (rB.concat (QRegister.singleton out) hbo) (disjoint_concat_right hbo hab hao)
    have hdisj : rR.DisjointWires rAnc :=
      disjoint_concat_left _ haan (disjoint_concat_left hbo hban hano.symm)
    have hU : (1 : Unitary (2 ^ (0 + (0 + 1)))) = carryOutUnitary 0 := by
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      let emptyReg : QRegister 0 1 := { wires := ⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩ }
      have hket := ket_carryOutUnitary (w := 0) (n := 1) emptyReg emptyReg 0
        (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i)
        (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i)
        (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i) γ
      have hreg : emptyReg.concat (emptyReg.concat (QRegister.singleton 0)
          (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i))
          (by rw [QRegister.disjoint_iff]; intro i; exact Fin.elim0 i) =
          QRegister.whole 1 := by ext i; fin_cases i; rfl
      dsimp only at hket
      rw [hreg, QRegister.whole_embedUnitary] at hket
      rw [hket, Submonoid.coe_one, Matrix.one_mulVec]
      have h0 : ∀ r : QRegister 0 1, regVal r γ = 0 := fun r ↦ by
        have := regVal_lt r γ; simp at this; exact this
      simp [h0, carryBit]
    rw [← hU]; exact CleanSim.identity rR rAnc hdisj
  | k + 1, rA, rB, rAnc, out, hab, haan, hao, hban, hbo, hano => by
    let h_ab_o := disjoint_concat_right hbo hab hao
    let rR := rA.concat (rB.concat (QRegister.singleton out) hbo) h_ab_o
    let a0 := rA 0; let b0 := rB 0; let c0 := rAnc 0
    have hdisj : rR.DisjointWires rAnc :=
      disjoint_concat_left h_ab_o haan (disjoint_concat_left hbo hban hano.symm)
    have hta : rR.DisjointWires (QRegister.singleton c0) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply]; exact hdisj.ne i 0
    have htr : rR.DisjointWires (tailReg rAnc) := tailReg_disjoint_right hdisj
    have har : (QRegister.singleton c0).DisjointWires (tailReg rAnc) :=
      QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tb : (QRegister.singleton c0).DisjointWires (tailReg rB) := by
      rw [QRegister.disjoint_iff]; intro i j; rw [QRegister.singleton_apply, tailReg_apply]
      exact (hban.ne j.succ 0).symm
    have hc0_o : c0 ≠ out := by simpa [QRegister.singleton_apply] using hano.ne 0 0
    have hta_tb := tailReg_disjoint_right (tailReg_disjoint_left hab)
    have hta_tanc := tailReg_disjoint_right (tailReg_disjoint_left haan)
    have hta_o := tailReg_disjoint_left hao
    have htb_tanc := tailReg_disjoint_right (tailReg_disjoint_left hban)
    have htb_o := tailReg_disjoint_left hbo
    have htanc_o := tailReg_disjoint_left hano
    have hIH := gidneyCarryOutWithCin_cleanSim v k c0 (tailReg rA) (tailReg rB) (tailReg rAnc) out
      hc0_ta hc0_tb har hc0_o hta_tb hta_tanc hta_o htb_tanc htb_o htanc_o
    let rExt := rR.concat (QRegister.singleton c0) hta
    let rEmb : QRegister (1 + (k + (k + 1))) ((k + 1 + (k + 1 + 1)) + 1) :=
      { wires :=
          { toFun := fun i ↦
              if h0 : i.val = 0 then
                Fin.natAdd (k + 1 + (k + 1 + 1)) 0
              else if ha : i.val < 1 + k then
                Fin.castAdd 1 ⟨i.val, by omega⟩
              else if hb : i.val < 1 + k + k then
                Fin.castAdd 1 ⟨1 + i.val, by omega⟩
              else
                Fin.castAdd 1 ⟨(k + 1) + (k + 1), by omega⟩
            inj' := by
              intro x y hxy; have hv := congrArg Fin.val hxy
              have hxlt := x.isLt; have hylt := y.isLt
              by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
              · ext; omega
              · simp only [hx0, hy0, ↓reduceDIte] at hv
                split_ifs at hv <;> simp only [Fin.val_natAdd, Fin.val_castAdd] at hv <;> omega
              · simp only [hx0, hy0, ↓reduceDIte] at hv
                split_ifs at hv <;> simp only [Fin.val_natAdd, Fin.val_castAdd] at hv <;> omega
              · simp only [hx0, hy0, ↓reduceDIte] at hv
                split_ifs at hv <;> simp only [Fin.val_castAdd] at hv <;>
                  ext <;> omega } }
    have hcomp : ∀ i,
        ((QRegister.singleton c0).concat
          ((tailReg rA).concat ((tailReg rB).concat (QRegister.singleton out) htb_o)
            (disjoint_concat_right htb_o hta_tb hta_o))
          (disjoint_concat_right _ hc0_ta
            (disjoint_concat_right htb_o hc0_tb (QRegister.singleton_disjoint hc0_o)))) i =
        rExt (rEmb i) := by
      intro idx
      refine Fin.addCases (fun i0 ↦ ?_)
        (Fin.addCases (fun ia ↦ ?_) (Fin.addCases (fun ib ↦ ?_) (fun io ↦ ?_))) idx
      · cases Subsingleton.elim i0 0
        have h : rEmb (Fin.castAdd _ 0) = Fin.natAdd (k + 1 + (k + 1 + 1)) 0 := by
          apply Fin.ext; change (Fin.natAdd (k + 1 + (k + 1 + 1)) 0 : Fin _).val = _; rfl
        rw [h, QRegister.concat_apply_left, QRegister.singleton_apply]
        dsimp only [rExt]; rw [QRegister.concat_apply_right, QRegister.singleton_apply]
      · have h : rEmb (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)) =
            Fin.castAdd 1 (Fin.castAdd (k + 2) ia.succ) := by
          apply Fin.ext; dsimp only [rEmb]
          change Fin.val (if h0 : _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd])]
          simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_left, tailReg_apply]
        dsimp only [rExt, rR]; rw [QRegister.concat_apply_left, QRegister.concat_apply_left]
      · have h : rEmb (Fin.natAdd 1 (Fin.natAdd k (Fin.castAdd 1 ib))) =
            Fin.castAdd 1 (Fin.natAdd (k + 1) (Fin.castAdd 1 ib.succ)) := by
          apply Fin.ext; dsimp only [rEmb]
          change Fin.val (if h0 : _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_right (by simp [Fin.val_natAdd, Fin.val_castAdd]),
            dite_eq_left (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)]
          simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right,
          QRegister.concat_apply_left, tailReg_apply]
        dsimp only [rExt, rR]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]
      · cases Subsingleton.elim io 0
        have h : rEmb (Fin.natAdd 1 (Fin.natAdd k (Fin.natAdd k 0))) =
            Fin.castAdd 1 (Fin.natAdd (k + 1) (Fin.natAdd (k + 1) 0)) := by
          apply Fin.ext; dsimp only [rEmb]
          change Fin.val (if h0 : _ then _ else _) = _
          rw [dite_eq_right (by simp [Fin.val_natAdd]),
            dite_eq_right (by simp [Fin.val_natAdd]),
            dite_eq_right (by simp [Fin.val_natAdd]; omega)]
          simp [Fin.val_natAdd]
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right,
          QRegister.concat_apply_right]
        dsimp only [rExt, rR]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hInnerExt := CleanSim.ofSubTarget rEmb hcomp hIH
    let idxA0 : Wire (k + 1 + (k + 1 + 1)) := Fin.castAdd (k + 2) 0
    let idxB0 : Wire (k + 1 + (k + 1 + 1)) := Fin.natAdd (k + 1) (Fin.castAdd 1 0)
    have hAB0 : idxA0 ≠ idxB0 := by simp [idxA0, idxB0, Fin.ext_iff]
    have hw_a0 : rR idxA0 = a0 := by dsimp only [rR, idxA0, a0]; rw [QRegister.concat_apply_left]
    have hw_b0 : rR idxB0 = b0 := by
      dsimp only [rR, idxB0, b0]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hBody_ket : ∀ β : BitAssignment n,
        (rExt.embedUnitary (rEmb.embedUnitary (carryOutWithCinUnitary k))).1 *ᵥ ket β =
          ket (Function.update β out (β out +
            carryBit k (regVal (tailReg rA) β) (regVal (tailReg rB) β) (β c0).val)) := by
      intro β
      rw [(embedUnitary_comp _ rExt rEmb hcomp _).symm]
      exact ket_carryOutWithCinUnitary c0 (tailReg rA) (tailReg rB) out hc0_ta hc0_tb hc0_o
        hta_tb hta_o htb_o β
    have hEff_ket : ∀ β : BitAssignment n,
        (rR.embedUnitary (carryOutUnitary (k + 1))).1 *ᵥ ket β =
          ket (Function.update β out (β out +
            carryBit k (regVal (tailReg rA) β) (regVal (tailReg rB) β) (β a0 * β b0).val)) := by
      intro β
      rw [ket_carryOutUnitary rA rB out hab hao hbo]
      congr 2
      rw [regVal_succ rA, regVal_succ rB, carryBit_succ, add_zero, halfAdder_carry, mul_comm]
    have hconj := hconj_of_ket_perm rR c0 hta idxA0 idxB0 hAB0 _ (carryOutUnitary (k + 1)) _ _
      hBody_ket hEff_ket
      (fun β ↦ Function.update_of_ne hc0_o ..)
      (fun β ↦ by rw [hw_a0]; exact Function.update_of_ne (hao.ne 0 0) ..)
      (fun β ↦ by rw [hw_b0]; exact Function.update_of_ne (hbo.ne 0 0) ..)
      (fun β ↦ Function.update_of_ne hc0_o ..)
      (fun β hanc ↦ by
        rw [hw_a0, hw_b0] at hanc
        rw [hanc,
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_ta),
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_tb),
          Function.update_of_ne (haan.ne 0 0), Function.update_of_ne (hban.ne 0 0)]
        funext q
        by_cases h1 : q = out
        · subst h1; simp [hc0_o.symm, a0, b0]
        · by_cases h2 : q = c0
          · subst h2; simp [h1]
          · simp [h1, h2])
    have hBr := CleanSim.andBracket v rR c0 (tailReg rAnc) hta htr har idxA0 idxB0 hAB0
      hInnerExt hconj
    have hsub : ∀ i : Fin (1 + k), ∃ j : Fin (k + 1),
        ((QRegister.singleton c0).concat (tailReg rAnc) har) i = rAnc j := by
      intro i
      refine Fin.addCases
        (fun i0 ↦ ⟨0, by cases Subsingleton.elim i0 0
                         simp [c0, QRegister.concat_apply_left, QRegister.singleton_apply]⟩)
        (fun i1 ↦ ⟨i1.succ, by simp [QRegister.concat_apply_right, tailReg_apply]⟩) i
    have hBrAnc := CleanSim.ofSubScratch hdisj hsub hBr
    have hP_eq :
        andBracket v (rR idxA0) (rR idxB0) c0
          (rR.wires.injective.ne hAB0) (hta.ne idxA0 0) (hta.ne idxB0 0)
          (gidneyCarryOutWithCin v k c0 (tailReg rA) (tailReg rB) (tailReg rAnc) out
            hc0_ta hc0_tb har hc0_o hta_tb hta_tanc hta_o htb_tanc htb_o htanc_o) =
        gidneyCarryOut v (k + 1) rA rB rAnc out hab haan hao hban hbo hano := by
      simp only [gidneyCarryOut, andBracket, hw_a0, hw_b0, a0, b0, c0]
    rwa [hP_eq] at hBrAnc

/-- Exact `CleanSim` proof for `cmpLt` (`4 * w` `T`, `0` `TOFF`, `w` clean ancillas).
Maps `|a, b, o⟩ ↦ |a, b, o ⊕ [a < b]⟩`, leaving `rA, rB` unchanged. -/
theorem cmpLt_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) (w : ℕ)
    (rA rB rAnc : QRegister w n) (out : Wire n)
    (hab : rA.DisjointWires rB) (haan : rA.DisjointWires rAnc)
    (hao : rA.DisjointWires (QRegister.singleton out))
    (hban : rB.DisjointWires rAnc) (hbo : rB.DisjointWires (QRegister.singleton out))
    (hano : rAnc.DisjointWires (QRegister.singleton out)) :
    CleanSim
      (rA.concat (rB.concat (QRegister.singleton out) hbo) (disjoint_concat_right hbo hab hao))
      rAnc (cmpLtUnitary w)
      (cmpLt v w rA rB rAnc out hab haan hao hban hbo hano) := by
  let h_ab_o := disjoint_concat_right hbo hab hao
  let rR := rA.concat (rB.concat (QRegister.singleton out) hbo) h_ab_o
  have hdisj : rR.DisjointWires rAnc :=
    disjoint_concat_left h_ab_o haan (disjoint_concat_left hbo hban hano.symm)
  let rA_emb : QRegister w (w + (w + 1)) :=
    { wires := ⟨fun i ↦ Fin.castAdd (w + 1) i, fun i j h ↦ by
        ext; have := congrArg Fin.val h; exact this⟩ }
  have hxA_eq : (xAll rA).eval = rR.embedUnitary (xAll rA_emb).eval := by
    have hcomp : (xAll rA_emb).onRegister rR = xAll rA := by
      have hlist : ∀ (l : List (Fin w)),
          ((l.map fun i ↦ Circuit.X (rA_emb i)).foldr (· ;;ᶜ ·) .identity).onRegister rR =
            (l.map fun i ↦ Circuit.X (rA i)).foldr (· ;;ᶜ ·) .identity := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.foldr_cons, Circuit.onRegister_seq, ih]; congr 1
          simp only [Circuit.X, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
            heq_eq_eq, true_and]; ext j; fin_cases j
          exact congrArg Fin.val (by
            change rR (Fin.castAdd (w + 1) a) = rA a
            dsimp only [rR]; rw [QRegister.concat_apply_left])
      have h := hlist (List.finRange w)
      unfold xAll; rw [List.ofFn_eq_map, List.ofFn_eq_map]; exact h
    rw [← hcomp, Circuit.eval_onRegister]
  have hx := CleanSim.ofCircuit_eq (Var := Var) rR rAnc hdisj (xAll rA) _
    (congrArg Subtype.val hxA_eq)
  have hc := gidneyCarryOut_cleanSim v w rA rB rAnc out hab haan hao hban hbo hano
  have hseq := CleanSim.seq hdisj hx (CleanSim.seq hdisj hc hx)
  have hU : ((xAll rA_emb).eval * carryOutUnitary w) * (xAll rA_emb).eval = cmpLtUnitary w := by
    let rA0 : QRegister w (w + (w + 1)) := QRegister.block 0 w (by omega)
    let rB0 : QRegister w (w + (w + 1)) := QRegister.block w w (by omega)
    let o0 : Wire (w + (w + 1)) := Fin.natAdd w (Fin.natAdd w 0)
    have hab0 : rA0.DisjointWires rB0 := by
      rw [QRegister.disjoint_iff]; intro i j h; have := congrArg Fin.val h
      change 0 + i.val = w + j.val at this; omega
    have hao0 : rA0.DisjointWires (QRegister.singleton o0) := by
      rw [QRegister.disjoint_iff]; intro i j h; have := congrArg Fin.val h
      change 0 + i.val = w + (w + 0) at this; omega
    have hbo0 : rB0.DisjointWires (QRegister.singleton o0) := by
      rw [QRegister.disjoint_iff]; intro i j h; have := congrArg Fin.val h
      change w + i.val = w + (w + 0) at this; omega
    have hrw : rA0.concat (rB0.concat (QRegister.singleton o0) hbo0)
        (disjoint_concat_right hbo0 hab0 hao0) = QRegister.whole (w + (w + 1)) := by
      ext i
      refine Fin.addCases (fun i1 ↦ ?_) (Fin.addCases (fun i2 ↦ ?_) (fun i3 ↦ ?_)) i
      · exact congrArg Fin.val (by
          rw [QRegister.concat_apply_left]; ext; change 0 + i1.val = i1.val; omega)
      · exact congrArg Fin.val (by
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
          ext; change w + i2.val = w + i2.val; rfl)
      · cases Subsingleton.elim i3 0
        exact congrArg Fin.val (by
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right]; rfl)
    have hx0 : (xAll rA0).eval = (xAll rA_emb).eval := by
      have hlist : ∀ (l : List (Fin w)),
          (l.map fun i ↦ Circuit.X (rA0 i)).foldr (· ;;ᶜ ·) .identity =
            (l.map fun i ↦ Circuit.X (rA_emb i)).foldr (· ;;ᶜ ·) .identity := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.map_cons, List.foldr_cons, ih]
          have : rA0 a = rA_emb a := by ext; change 0 + a.val = a.val; omega
          rw [this]
      exact congrArg Circuit.eval (by
        unfold xAll; rw [List.ofFn_eq_map, List.ofFn_eq_map]; exact hlist (List.finRange w))
    apply Subtype.ext; apply matrix_ext_ket; intro γ
    rw [← hx0, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hc0 := ket_carryOutUnitary rA0 rB0 o0 hab0 hao0 hbo0
    have hl0 := ket_cmpLtUnitary rA0 rB0 o0 hab0 hao0 hbo0
    dsimp only at hc0 hl0
    rw [hrw, QRegister.whole_embedUnitary] at hc0 hl0
    rw [ket_xAll_writeNat, hc0, ket_xAll_writeNat, hl0]; congr 1
    have hvalA1 : regVal rA0 (writeNat γ rA0 (2 ^ w - 1 - regVal rA0 γ)) =
        2 ^ w - 1 - regVal rA0 γ := by
      rw [regVal_writeNat, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := w); omega)]
    have hvalB1 : regVal rB0 (writeNat γ rA0 (2 ^ w - 1 - regVal rA0 γ)) = regVal rB0 γ :=
      regVal_writeNat_of_disjoint γ rA0 rB0 hab0 _
    have hvalA2 : ∀ x : ZMod 2,
        regVal rA0 (Function.update (writeNat γ rA0 (2 ^ w - 1 - regVal rA0 γ)) o0 x) =
        2 ^ w - 1 - regVal rA0 γ := fun x ↦ by
      rw [regVal_update_disjoint _ _ hao0, hvalA1]
    rw [hvalA1, hvalB1, hvalA2, carryBit_lt_eq w _ _ (regVal_lt rA0 γ) (regVal_lt rB0 γ)]
    funext q
    by_cases hqo : q = o0
    · subst hqo
      have ho_not : o0 ∉ Set.range rA0.wires := by
        rintro ⟨j, hj⟩; exact hao0.ne j 0 (by simpa [QRegister.singleton_apply] using hj)
      rw [writeNat_apply_of_not_mem _ _ _ _ ho_not, Function.update_self,
        writeNat_apply_of_not_mem _ _ _ _ ho_not, Function.update_self]
    · rw [Function.update_of_ne hqo]
      by_cases hqa : q ∈ Set.range rA0.wires
      · rcases hqa with ⟨j, rfl⟩
        have hlt1 : 2 ^ w - 1 - (2 ^ w - 1 - regVal rA0 γ) = regVal rA0 γ := by
          have := regVal_lt rA0 γ; omega
        set γ1 := Function.update (writeNat γ rA0 (2 ^ w - 1 - regVal rA0 γ)) o0
          (writeNat γ rA0 (2 ^ w - 1 - regVal rA0 γ) o0 +
            if regVal rA0 γ < regVal rB0 γ then 1 else 0)
        have h : regVal rA0 (writeNat γ1 rA0 (2 ^ w - 1 - (2 ^ w - 1 - regVal rA0 γ))) =
            regVal rA0 γ := by
          rw [regVal_writeNat, hlt1, Nat.mod_eq_of_lt (regVal_lt rA0 γ)]
        apply ZMod.val_injective 2
        rw [basisBits_val_eq_div_mod (fun i ↦ writeNat γ1 rA0 _ (rA0 i)) j,
          basisBits_val_eq_div_mod (fun i ↦ γ (rA0 i)) j]
        exact congrArg (fun v ↦ (v / 2 ^ j.val) % 2) h
      · rw [writeNat_apply_of_not_mem _ _ _ _ hqa, Function.update_of_ne hqo,
          writeNat_apply_of_not_mem _ _ _ _ hqa]
  have hseq' : CleanSim rR rAnc ((xAll rA_emb).eval * carryOutUnitary w * (xAll rA_emb).eval)
      (cmpLt v w rA rB rAnc out hab haan hao hban hbo hano) := by
    simpa [cmpLt, mul_assoc] using hseq
  rwa [hU] at hseq'

end QuantumComputation.THC
