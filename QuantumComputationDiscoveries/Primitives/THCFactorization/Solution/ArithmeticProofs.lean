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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Arithmetic

/-!
# `CleanSim` Correctness Proofs for Gidney Arithmetic & Phase-Gradient Kickback

Proves exact `CleanSim` simulation theorems for:
- `gidneyAddWithCarry_cleanSim` (`|cin, a, t⟩ ↦ |cin, a, (t + a + cin) mod 2^(b+1)⟩`)
- `gidneyAdd_cleanSim` (`|a, t⟩ ↦ |a, (t + a) mod 2^(b+1)⟩`)
- `gidneySub_cleanSim` (`|a, t⟩ ↦ |a, (t - a) mod 2^(b+1)⟩`)
- `gidneyCarryOutWithCin_cleanSim` / `gidneyCarryOut_cleanSim` / `cmpLt_cleanSim`
- `phaseGradAdd_cat`: exact catalytic phase kickback `e^{2πi a / 2^w}` on `phaseGradientState w`
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix QProg DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Circuit-to-`CleanSim` Lifting & Bit-Update Helpers -/

/-- Lift any pure `Circuit n` whose evaluation agrees with `rTarget.embedUnitary U` into
`CleanSim`. -/
theorem CleanSim.ofCircuit_eq {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch)
    (c : Circuit n) (U : Unitary (2 ^ k))
    (heq : c.eval.1 = (rTarget.embedUnitary U).1) :
    CleanSim rTarget rScratch U (DynamicCircuit.circuit (Var := Var) c) := by
  intro Θ _
  rw [restrictToZeroAncilla_qAssign_embedUnitary rTarget rScratch hdisj]
  have hU : c.eval = rTarget.embedUnitary U := Subtype.ext heq
  rw [DynamicCircuit.compile_circuit, wp_circuit_compile, hU]

/-- Lift a single `CNOT` on two wires of `rTarget` into `CleanSim`. -/
theorem CleanSim.ofCNOT {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rTarget : QRegister k n) (rScratch : QRegister m n)
    (hdisj : rTarget.DisjointWires rScratch)
    (ic it : Wire k) (hct : ic ≠ it) :
    CleanSim rTarget rScratch (Circuit.CNOT ic it hct).eval
      (DynamicCircuit.circuit (Var := Var)
        (Circuit.CNOT (rTarget ic) (rTarget it) (rTarget.wires.injective.ne hct))) := by
  apply CleanSim.ofCircuit_eq rTarget rScratch hdisj
  have hon : (Circuit.CNOT ic it hct).onRegister rTarget =
      Circuit.CNOT (rTarget ic) (rTarget it) (rTarget.wires.injective.ne hct) := by
    simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
      heq_eq_eq, true_and]
    ext j
    fin_cases j <;> rfl
  rw [← hon, Circuit.eval_onRegister]

/-- Little-endian natural number value stored on register `r` inside global bit assignment `β`. -/
def regVal {w n : ℕ} (r : QRegister w n) (β : BitAssignment n) : ℕ :=
  bitsVal (fun i ↦ β (r i))

theorem regVal_lt {w n : ℕ} (r : QRegister w n) (β : BitAssignment n) :
    regVal r β < 2 ^ w :=
  bitsVal_lt _

theorem regVal_succ {b n : ℕ} (r : QRegister (b + 1) n) (β : BitAssignment n) :
    regVal r β = (β (r 0)).val + 2 * regVal (tailReg r) β := by
  simpa [regVal, tailReg_apply] using bitsVal_succ (fun i : Fin (b + 1) ↦ β (r i))

/-- Write a natural number `x` modulo `2 ^ w` onto register `r` inside `β`. -/
noncomputable def writeNat {w n : ℕ} (β : BitAssignment n) (r : QRegister w n) (x : ℕ) :
    BitAssignment n :=
  writeReg β r (basisBits w ⟨x % 2 ^ w, Nat.mod_lt x (by positivity)⟩)

theorem regVal_writeNat {w n : ℕ} (β : BitAssignment n) (r : QRegister w n) (x : ℕ) :
    regVal r (writeNat β r x) = x % 2 ^ w := by
  unfold regVal writeNat
  have hfun : (fun i ↦ writeReg β r (basisBits w ⟨x % 2 ^ w, Nat.mod_lt x (by positivity)⟩) (r i)) =
      basisBits w ⟨x % 2 ^ w, Nat.mod_lt x (by positivity)⟩ := by
    funext i; exact writeReg_apply_reg ..
  rw [hfun, bitsVal_basisBits]

theorem writeNat_apply_of_not_mem {w n : ℕ} (β : BitAssignment n) (r : QRegister w n) (x : ℕ)
    (q : Wire n) (hq : q ∉ Set.range r.wires) :
    writeNat β r x q = β q :=
  writeReg_apply_of_not_mem _ _ _ _ hq

theorem writeNat_apply_of_disjoint {w₁ w₂ n : ℕ} (β : BitAssignment n)
    (r₁ : QRegister w₁ n) (r₂ : QRegister w₂ n) (h : r₁.DisjointWires r₂) (x : ℕ) (i : Fin w₂) :
    writeNat β r₁ x (r₂ i) = β (r₂ i) := by
  apply writeNat_apply_of_not_mem
  rintro ⟨j, hj⟩
  exact h.ne j i hj

theorem regVal_writeNat_of_disjoint {w₁ w₂ n : ℕ} (β : BitAssignment n)
    (r₁ : QRegister w₁ n) (r₂ : QRegister w₂ n) (h : r₁.DisjointWires r₂) (x : ℕ) :
    regVal r₂ (writeNat β r₁ x) = regVal r₂ β := by
  unfold regVal
  congr 1
  funext i
  exact writeNat_apply_of_disjoint β r₁ r₂ h x i

theorem writeNat_eq_of_regVal_eq {w n : ℕ} (β₁ β₂ : BitAssignment n) (r : QRegister w n)
    (hval : regVal r β₁ = regVal r β₂)
    (hout : ∀ q, q ∉ Set.range r.wires → β₁ q = β₂ q) :
    β₁ = β₂ := by
  funext q
  by_cases hq : q ∈ Set.range r.wires
  · rcases hq with ⟨i, rfl⟩
    apply ZMod.val_injective 2
    rw [basisBits_val_eq_div_mod (fun j ↦ β₁ (r j)) i,
      basisBits_val_eq_div_mod (fun j ↦ β₂ (r j)) i]
    exact congrArg (fun v ↦ (v / 2 ^ i.val) % 2) hval
  · exact hout q hq

theorem regVal_update_head {b n : ℕ} (r : QRegister (b + 1) n) (β : BitAssignment n) (v : ZMod 2) :
    regVal r (Function.update β (r 0) v) = v.val + 2 * regVal (tailReg r) β := by
  rw [regVal_succ, Function.update_self]
  congr 2
  unfold regVal
  congr 1
  funext i
  rw [tailReg_apply, Function.update_of_ne (r.wires.injective.ne (Fin.succ_ne_zero i))]

theorem regVal_update_disjoint {w n : ℕ} (r : QRegister w n) (q : Wire n)
    (h : r.DisjointWires (QRegister.singleton q)) (β : BitAssignment n) (v : ZMod 2) :
    regVal r (Function.update β q v) = regVal r β := by
  unfold regVal
  congr 1
  funext i
  rw [Function.update_of_ne (by simpa [QRegister.singleton_apply] using h.ne i 0)]

/-- Little-endian modular addition identity: splitting `(t + a + c) mod 2^(k+2)` into LSB and
upper `(k + 1)` bits with carry `(t0 + a0 + c) / 2`. -/
theorem mod_pow_succ_add_split (k t0 a0 c0 tHi aHi : ℕ) :
    ((t0 + 2 * tHi) + (a0 + 2 * aHi) + c0) % 2 ^ (k + 1) =
      (t0 + a0 + c0) % 2 + 2 * ((tHi + aHi + (t0 + a0 + c0) / 2) % 2 ^ k) := by
  have hdiv := Nat.div_add_mod (t0 + a0 + c0) 2
  have hmod2 : (t0 + a0 + c0) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsum : (t0 + 2 * tHi) + (a0 + 2 * aHi) + c0 =
      (t0 + a0 + c0) % 2 + 2 * (tHi + aHi + (t0 + a0 + c0) / 2) := by omega
  rw [hsum, pow_succ']
  set r := (t0 + a0 + c0) % 2
  set q := tHi + aHi + (t0 + a0 + c0) / 2
  have hq : q = (q / 2 ^ k) * 2 ^ k + q % 2 ^ k := (Nat.div_add_mod' q (2 ^ k)).symm
  have hlt : r + 2 * (q % 2 ^ k) < 2 * 2 ^ k := by
    have := Nat.mod_lt q (show 0 < 2 ^ k by positivity)
    omega
  calc
    (r + 2 * q) % (2 * 2 ^ k)
      = (r + 2 * ((q / 2 ^ k) * 2 ^ k + q % 2 ^ k)) % (2 * 2 ^ k) := by rw [← hq]
    _ = (r + 2 * (q % 2 ^ k) + (q / 2 ^ k) * (2 * 2 ^ k)) % (2 * 2 ^ k) := by congr 1; ring
    _ = (r + 2 * (q % 2 ^ k)) % (2 * 2 ^ k) := Nat.add_mul_mod_self_right ..
    _ = r + 2 * (q % 2 ^ k) := Nat.mod_eq_of_lt hlt

/-! ## Section 2: Reference Permutation Unitaries for Add / Sub / Carry / Cmp -/

def addWithCarryFun (w : ℕ) (γ : BitAssignment (1 + (w + w))) : BitAssignment (1 + (w + w)) :=
  fun i ↦
    if i.val = 0 then γ 0
    else if h : i.val < 1 + w then γ i
    else
      let av := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd w j)))
      let tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j)))
      basisBits w ⟨(tv + av + (γ 0).val) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩
        ⟨i.val - (1 + w), by omega⟩

def subWithCarryFun (w : ℕ) (γ : BitAssignment (1 + (w + w))) : BitAssignment (1 + (w + w)) :=
  fun i ↦
    if i.val = 0 then γ 0
    else if h : i.val < 1 + w then γ i
    else
      let av := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd w j)))
      let tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j)))
      basisBits w ⟨(tv + (2 ^ w - (av + (γ 0).val) % 2 ^ w)) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩
        ⟨i.val - (1 + w), by omega⟩

@[simp] theorem addWithCarryFun_0 (w : ℕ) (γ) : addWithCarryFun w γ 0 = γ 0 := by
  simp [addWithCarryFun]

@[simp] theorem addWithCarryFun_a (w : ℕ) (γ) (i : Fin w) :
    addWithCarryFun w γ (Fin.natAdd 1 (Fin.castAdd w i)) = γ (Fin.natAdd 1 (Fin.castAdd w i)) := by
  unfold addWithCarryFun; dsimp only
  split_ifs with h0 ha
  · simp [Fin.val_natAdd, Fin.val_castAdd] at h0
  · rfl
  · simp [Fin.val_natAdd, Fin.val_castAdd] at ha

@[simp] theorem addWithCarryFun_t (w : ℕ) (γ) (i : Fin w) :
    addWithCarryFun w γ (Fin.natAdd 1 (Fin.natAdd w i)) =
      basisBits w ⟨(bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j))) +
        bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd w j))) + (γ 0).val) % 2 ^ w,
        Nat.mod_lt _ (by positivity)⟩ i := by
  unfold addWithCarryFun; dsimp only
  split_ifs with h0 ha
  · simp [Fin.val_natAdd] at h0
  · simp [Fin.val_natAdd] at ha
  · apply congrArg (basisBits w _); apply Fin.ext; simp [Fin.val_natAdd]; omega

@[simp] theorem subWithCarryFun_0 (w : ℕ) (γ) : subWithCarryFun w γ 0 = γ 0 := by
  simp [subWithCarryFun]

@[simp] theorem subWithCarryFun_a (w : ℕ) (γ) (i : Fin w) :
    subWithCarryFun w γ (Fin.natAdd 1 (Fin.castAdd w i)) = γ (Fin.natAdd 1 (Fin.castAdd w i)) := by
  unfold subWithCarryFun; dsimp only
  split_ifs with h0 ha
  · simp [Fin.val_natAdd, Fin.val_castAdd] at h0
  · rfl
  · simp [Fin.val_natAdd, Fin.val_castAdd] at ha

@[simp] theorem subWithCarryFun_t (w : ℕ) (γ) (i : Fin w) :
    subWithCarryFun w γ (Fin.natAdd 1 (Fin.natAdd w i)) =
      basisBits w ⟨(bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j))) +
        (2 ^ w - (bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd w j))) + (γ 0).val) %
          2 ^ w)) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ i := by
  unfold subWithCarryFun; dsimp only
  split_ifs with h0 ha
  · simp [Fin.val_natAdd] at h0
  · simp [Fin.val_natAdd] at ha
  · apply congrArg (basisBits w _); apply Fin.ext; simp [Fin.val_natAdd]; omega

/-- Exact permutation unitary on `(cin, rA, rT)` (`1 + (w + w)` qubits) mapping
`|c, a, t⟩ ↦ |c, a, (t + a + c) mod 2^w⟩`. -/
noncomputable def addWithCarryEquiv (w : ℕ) : Equiv.Perm (BitAssignment (1 + (w + w))) where
  toFun := addWithCarryFun w
  invFun := subWithCarryFun w
  left_inv γ := by
    have hpow : 0 < 2 ^ w := by positivity
    funext idx
    refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_)) idx
    · cases Subsingleton.elim i0 0
      change subWithCarryFun w (addWithCarryFun w γ) 0 = γ 0
      simp
    · simp
    · simp only [subWithCarryFun_t, addWithCarryFun_0, addWithCarryFun_a, addWithCarryFun_t,
        bitsVal_basisBits]
      set tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j)))
      set av := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd w j)))
      set cv := (γ 0).val
      have htv_lt : tv < 2 ^ w := bitsVal_lt _
      have hmod :
          ((tv + av + cv) % 2 ^ w + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w = tv := by
        have hlt : (av + cv) % 2 ^ w < 2 ^ w := Nat.mod_lt _ hpow
        calc
          ((tv + av + cv) % 2 ^ w + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w
            = (tv + (av + cv) + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w := by
                rw [Nat.mod_add_mod, add_assoc tv av cv]
          _ = (tv + ((av + cv) / 2 ^ w * 2 ^ w + (av + cv) % 2 ^ w) +
                (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w := by
                rw [Nat.div_add_mod' (av + cv) (2 ^ w)]
          _ = (tv + ((av + cv) / 2 ^ w + 1) * 2 ^ w) % 2 ^ w := by
                congr 1; rw [Nat.add_mul, one_mul]; omega
          _ = tv % 2 ^ w := Nat.add_mul_mod_self_right ..
          _ = tv := Nat.mod_eq_of_lt htv_lt
      have hfin : (⟨((tv + av + cv) % 2 ^ w + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w,
          Nat.mod_lt _ hpow⟩ : Fin (2 ^ w)) =
          (basisBits w).symm (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j))) := by
        ext; exact hmod
      exact congrFun (congrArg (basisBits w) hfin |>.trans (Equiv.apply_symm_apply _ _)) it
  right_inv γ := by
    have hpow : 0 < 2 ^ w := by positivity
    funext idx
    refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_)) idx
    · cases Subsingleton.elim i0 0
      change addWithCarryFun w (subWithCarryFun w γ) 0 = γ 0
      simp
    · simp
    · simp only [addWithCarryFun_t, subWithCarryFun_0, subWithCarryFun_a, subWithCarryFun_t,
        bitsVal_basisBits]
      set tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j)))
      set av := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.castAdd w j)))
      set cv := (γ 0).val
      have htv_lt : tv < 2 ^ w := bitsVal_lt _
      have hmod :
          ((tv + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w + av + cv) % 2 ^ w = tv := by
        have hlt : (av + cv) % 2 ^ w < 2 ^ w := Nat.mod_lt _ hpow
        calc
          ((tv + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w + av + cv) % 2 ^ w
            = ((tv + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w + (av + cv)) % 2 ^ w := by
                rw [add_assoc]
          _ = (tv + (2 ^ w - (av + cv) % 2 ^ w) + (av + cv)) % 2 ^ w := Nat.mod_add_mod ..
          _ = (tv + (2 ^ w - (av + cv) % 2 ^ w) +
                ((av + cv) / 2 ^ w * 2 ^ w + (av + cv) % 2 ^ w)) % 2 ^ w := by
                rw [Nat.div_add_mod' (av + cv) (2 ^ w)]
          _ = (tv + ((av + cv) / 2 ^ w + 1) * 2 ^ w) % 2 ^ w := by
                congr 1; rw [Nat.add_mul, one_mul]; omega
          _ = tv % 2 ^ w := Nat.add_mul_mod_self_right ..
          _ = tv := Nat.mod_eq_of_lt htv_lt
      have hfin : (⟨((tv + (2 ^ w - (av + cv) % 2 ^ w)) % 2 ^ w + av + cv) % 2 ^ w,
          Nat.mod_lt _ hpow⟩ : Fin (2 ^ w)) =
          (basisBits w).symm (fun j : Fin w ↦ γ (Fin.natAdd 1 (Fin.natAdd w j))) := by
        ext; exact hmod
      exact congrFun (congrArg (basisBits w) hfin |>.trans (Equiv.apply_symm_apply _ _)) it

noncomputable def addWithCarryUnitary (w : ℕ) : Unitary (2 ^ (1 + (w + w))) :=
  bitPermUnitary (addWithCarryEquiv w)

/-- Exact `ket` action of `addWithCarryUnitary` on `(cin, rA, rT)`. -/
theorem ket_addWithCarryUnitary {w n : ℕ} (cin : Wire n) (rA rT : QRegister w n)
    (hat : rA.DisjointWires rT)
    (_hca : (QRegister.singleton cin).DisjointWires rA)
    (hct : (QRegister.singleton cin).DisjointWires rT)
    (hcat : (QRegister.singleton cin).DisjointWires (rA.concat rT hat))
    (β : BitAssignment n) :
    (((QRegister.singleton cin).concat (rA.concat rT hat) hcat).embedUnitary
      (addWithCarryUnitary w)).1 *ᵥ ket β =
    ket (writeNat β rT (regVal rT β + regVal rA β + (β cin).val)) := by
  let rCAT := (QRegister.singleton cin).concat (rA.concat rT hat) hcat
  rw [addWithCarryUnitary, embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1
  funext q
  have hcin : rCAT 0 = cin := by
    change ((QRegister.singleton cin).concat (rA.concat rT hat) hcat) (Fin.castAdd (w + w) 0) = cin
    rw [QRegister.concat_apply_left]; rfl
  have hrA : ∀ i : Fin w, rCAT (Fin.natAdd 1 (Fin.castAdd w i)) = rA i := fun i ↦ by
    dsimp only [rCAT]; rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
  have hrT : ∀ i : Fin w, rCAT (Fin.natAdd 1 (Fin.natAdd w i)) = rT i := fun i ↦ by
    dsimp only [rCAT]; rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
  by_cases hq : q ∈ Set.range rCAT.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_)) idx
    · cases Subsingleton.elim i0 0
      have h0 : rCAT (Fin.castAdd (w + w) 0) = cin := hcin
      rw [h0]
      have hnot : cin ∉ Set.range rT.wires := by
        rintro ⟨j, hj⟩; exact (hct.ne 0 j) (by simpa [QRegister.singleton_apply] using hj.symm)
      rw [writeNat_apply_of_not_mem _ _ _ _ hnot]
      change β (rCAT 0) = β cin
      rw [hcin]
    · rw [hrA ia, writeNat_apply_of_disjoint β rT rA hat.symm]
      dsimp only [addWithCarryEquiv, Equiv.coe_fn_mk]
      rw [addWithCarryFun_a, hrA]
    · rw [hrT it, writeNat, writeReg_apply_reg]
      dsimp only [addWithCarryEquiv, Equiv.coe_fn_mk]
      rw [addWithCarryFun_t]
      exact congrFun (congrArg (basisBits w)
        (Fin.ext (by
          dsimp only [regVal]
          rw [show (fun j : Fin w ↦ β (rCAT (Fin.natAdd 1 (Fin.natAdd w j)))) =
                (fun j : Fin w ↦ β (rT j)) from funext fun j ↦ congrArg β (hrT j),
              show (fun j : Fin w ↦ β (rCAT (Fin.natAdd 1 (Fin.castAdd w j)))) =
                (fun j : Fin w ↦ β (rA j)) from funext fun j ↦ congrArg β (hrA j),
              hcin]))) it
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
    have hnotT : q ∉ Set.range rT.wires := by
      rintro ⟨j, rfl⟩
      exact hq ⟨Fin.natAdd 1 (Fin.natAdd w j), hrT j⟩
    rw [writeNat_apply_of_not_mem _ _ _ _ hnotT]

def addFun (w : ℕ) (γ : BitAssignment (w + w)) : BitAssignment (w + w) :=
  fun i ↦
    if h : i.val < w then γ i
    else
      let av := bitsVal (fun j : Fin w ↦ γ (Fin.castAdd w j))
      let tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w j))
      basisBits w ⟨(tv + av) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ ⟨i.val - w, by omega⟩

def subFun (w : ℕ) (γ : BitAssignment (w + w)) : BitAssignment (w + w) :=
  fun i ↦
    if h : i.val < w then γ i
    else
      let av := bitsVal (fun j : Fin w ↦ γ (Fin.castAdd w j))
      let tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w j))
      basisBits w ⟨(tv + (2 ^ w - av)) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ ⟨i.val - w, by omega⟩

@[simp] theorem addFun_a (w : ℕ) (γ) (i : Fin w) :
    addFun w γ (Fin.castAdd w i) = γ (Fin.castAdd w i) := by
  unfold addFun; dsimp only
  split_ifs with h
  · rfl
  · exfalso; apply h; simp [Fin.val_castAdd]

@[simp] theorem addFun_t (w : ℕ) (γ) (i : Fin w) :
    addFun w γ (Fin.natAdd w i) =
      basisBits w ⟨(bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w j)) +
        bitsVal (fun j : Fin w ↦ γ (Fin.castAdd w j))) % 2 ^ w,
        Nat.mod_lt _ (by positivity)⟩ i := by
  unfold addFun; dsimp only
  split_ifs with h
  · simp at h
  · apply congrArg (basisBits w _); apply Fin.ext; simp

@[simp] theorem subFun_a (w : ℕ) (γ) (i : Fin w) :
    subFun w γ (Fin.castAdd w i) = γ (Fin.castAdd w i) := by
  unfold subFun; dsimp only
  split_ifs with h
  · rfl
  · exfalso; apply h; simp [Fin.val_castAdd]

@[simp] theorem subFun_t (w : ℕ) (γ) (i : Fin w) :
    subFun w γ (Fin.natAdd w i) =
      basisBits w ⟨(bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w j)) +
        (2 ^ w - bitsVal (fun j : Fin w ↦ γ (Fin.castAdd w j)))) % 2 ^ w,
        Nat.mod_lt _ (by positivity)⟩ i := by
  unfold subFun; dsimp only
  split_ifs with h
  · simp at h
  · apply congrArg (basisBits w _); apply Fin.ext; simp

/-- Exact permutation unitary on `(rA, rT)` (`w + w` qubits) mapping
`|a, t⟩ ↦ |a, (t + a) mod 2^w⟩`. -/
noncomputable def addEquiv (w : ℕ) : Equiv.Perm (BitAssignment (w + w)) where
  toFun := addFun w
  invFun := subFun w
  left_inv γ := by
    have hpow : 0 < 2 ^ w := by positivity
    funext idx
    refine Fin.addCases (fun ia ↦ by simp) (fun it ↦ ?_) idx
    simp only [subFun_t, addFun_a, addFun_t, bitsVal_basisBits]
    set tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w j))
    set av := bitsVal (fun j : Fin w ↦ γ (Fin.castAdd w j))
    have htv_lt : tv < 2 ^ w := bitsVal_lt _
    have hav_lt : av < 2 ^ w := bitsVal_lt _
    have hmod : ((tv + av) % 2 ^ w + (2 ^ w - av)) % 2 ^ w = tv := by
      calc
        ((tv + av) % 2 ^ w + (2 ^ w - av)) % 2 ^ w
          = (tv + av + (2 ^ w - av)) % 2 ^ w := Nat.mod_add_mod ..
        _ = (tv + 1 * 2 ^ w) % 2 ^ w := by congr 1; omega
        _ = tv % 2 ^ w := Nat.add_mul_mod_self_right ..
        _ = tv := Nat.mod_eq_of_lt htv_lt
    have hfin : (⟨((tv + av) % 2 ^ w + (2 ^ w - av)) % 2 ^ w, Nat.mod_lt _ hpow⟩ : Fin (2 ^ w)) =
        (basisBits w).symm (fun j : Fin w ↦ γ (Fin.natAdd w j)) := by ext; exact hmod
    exact congrFun (congrArg (basisBits w) hfin |>.trans (Equiv.apply_symm_apply _ _)) it
  right_inv γ := by
    have hpow : 0 < 2 ^ w := by positivity
    funext idx
    refine Fin.addCases (fun ia ↦ by simp) (fun it ↦ ?_) idx
    simp only [addFun_t, subFun_a, subFun_t, bitsVal_basisBits]
    set tv := bitsVal (fun j : Fin w ↦ γ (Fin.natAdd w j))
    set av := bitsVal (fun j : Fin w ↦ γ (Fin.castAdd w j))
    have htv_lt : tv < 2 ^ w := bitsVal_lt _
    have hav_lt : av < 2 ^ w := bitsVal_lt _
    have hmod : ((tv + (2 ^ w - av)) % 2 ^ w + av) % 2 ^ w = tv := by
      calc
        ((tv + (2 ^ w - av)) % 2 ^ w + av) % 2 ^ w
          = (tv + (2 ^ w - av) + av) % 2 ^ w := Nat.mod_add_mod ..
        _ = (tv + 1 * 2 ^ w) % 2 ^ w := by congr 1; omega
        _ = tv % 2 ^ w := Nat.add_mul_mod_self_right ..
        _ = tv := Nat.mod_eq_of_lt htv_lt
    have hfin : (⟨((tv + (2 ^ w - av)) % 2 ^ w + av) % 2 ^ w, Nat.mod_lt _ hpow⟩ : Fin (2 ^ w)) =
        (basisBits w).symm (fun j : Fin w ↦ γ (Fin.natAdd w j)) := by ext; exact hmod
    exact congrFun (congrArg (basisBits w) hfin |>.trans (Equiv.apply_symm_apply _ _)) it

noncomputable def addUnitary (w : ℕ) : Unitary (2 ^ (w + w)) :=
  bitPermUnitary (addEquiv w)

theorem ket_addUnitary {w n : ℕ} (rA rT : QRegister w n) (hat : rA.DisjointWires rT)
    (β : BitAssignment n) :
    ((rA.concat rT hat).embedUnitary (addUnitary w)).1 *ᵥ ket β =
      ket (writeNat β rT (regVal rT β + regVal rA β)) := by
  let rAT := rA.concat rT hat
  rw [addUnitary, embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1
  funext q
  have hrA : ∀ i : Fin w, rAT (Fin.castAdd w i) = rA i := fun i ↦ by
    dsimp only [rAT]; rw [QRegister.concat_apply_left]
  have hrT : ∀ i : Fin w, rAT (Fin.natAdd w i) = rT i := fun i ↦ by
    dsimp only [rAT]; rw [QRegister.concat_apply_right]
  by_cases hq : q ∈ Set.range rAT.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    refine Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_) idx
    · rw [hrA ia, writeNat_apply_of_disjoint β rT rA hat.symm]
      dsimp only [addEquiv, Equiv.coe_fn_mk]
      rw [addFun_a, hrA]
    · rw [hrT it, writeNat, writeReg_apply_reg]
      dsimp only [addEquiv, Equiv.coe_fn_mk]
      rw [addFun_t]
      exact congrFun (congrArg (basisBits w)
        (Fin.ext (by
          dsimp only [regVal]
          rw [show (fun j : Fin w ↦ β (rAT (Fin.natAdd w j))) =
                (fun j : Fin w ↦ β (rT j)) from funext fun j ↦ congrArg β (hrT j),
              show (fun j : Fin w ↦ β (rAT (Fin.castAdd w j))) =
                (fun j : Fin w ↦ β (rA j)) from funext fun j ↦ congrArg β (hrA j)]))) it
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
    have hnotT : q ∉ Set.range rT.wires := by
      rintro ⟨j, rfl⟩; exact hq ⟨Fin.natAdd w j, hrT j⟩
    rw [writeNat_apply_of_not_mem _ _ _ _ hnotT]

noncomputable def subUnitary (w : ℕ) : Unitary (2 ^ (w + w)) :=
  bitPermUnitary (addEquiv w).symm

theorem ket_subUnitary {w n : ℕ} (rA rT : QRegister w n) (hat : rA.DisjointWires rT)
    (β : BitAssignment n) :
    ((rA.concat rT hat).embedUnitary (subUnitary w)).1 *ᵥ ket β =
      ket (writeNat β rT (regVal rT β + (2 ^ w - regVal rA β))) := by
  let rAT := rA.concat rT hat
  rw [subUnitary, embedUnitary_bitPermUnitary_mulVec_ket]
  congr 1
  funext q
  have hrA : ∀ i : Fin w, rAT (Fin.castAdd w i) = rA i := fun i ↦ by
    dsimp only [rAT]; rw [QRegister.concat_apply_left]
  have hrT : ∀ i : Fin w, rAT (Fin.natAdd w i) = rT i := fun i ↦ by
    dsimp only [rAT]; rw [QRegister.concat_apply_right]
  by_cases hq : q ∈ Set.range rAT.wires
  · rcases hq with ⟨idx, rfl⟩
    rw [writeReg_apply_reg]
    refine Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_) idx
    · rw [hrA ia, writeNat_apply_of_disjoint β rT rA hat.symm]
      dsimp only [addEquiv, Equiv.coe_fn_symm_mk]
      rw [subFun_a, hrA]
    · rw [hrT it, writeNat, writeReg_apply_reg]
      dsimp only [addEquiv, Equiv.coe_fn_symm_mk]
      rw [subFun_t]
      exact congrFun (congrArg (basisBits w)
        (Fin.ext (by
          dsimp only [regVal]
          rw [show (fun j : Fin w ↦ β (rAT (Fin.natAdd w j))) =
                (fun j : Fin w ↦ β (rT j)) from funext fun j ↦ congrArg β (hrT j),
              show (fun j : Fin w ↦ β (rAT (Fin.castAdd w j))) =
                (fun j : Fin w ↦ β (rA j)) from funext fun j ↦ congrArg β (hrA j)]))) it
  · rw [writeReg_apply_of_not_mem _ _ _ _ hq]
    have hnotT : q ∉ Set.range rT.wires := by
      rintro ⟨j, rfl⟩; exact hq ⟨Fin.natAdd w j, hrT j⟩
    rw [writeNat_apply_of_not_mem _ _ _ _ hnotT]

/-! ## Section 3: Exact `CleanSim` Proofs for `gidneyAddWithCarry`, `gidneyAdd`, `gidneySub` -/

theorem disjoint_concat_right {n k₁ k₂ k₃ : ℕ}
    {r₁ : QRegister k₁ n} {r₂ : QRegister k₂ n} {r₃ : QRegister k₃ n}
    (h23 : r₂.DisjointWires r₃) (h12 : r₁.DisjointWires r₂) (h13 : r₁.DisjointWires r₃) :
    r₁.DisjointWires (r₂.concat r₃ h23) := by
  rw [QRegister.disjoint_iff]
  intro i j
  refine Fin.addCases (fun j₂ ↦ ?_) (fun j₃ ↦ ?_) j
  · simpa [QRegister.concat_apply_left] using h12.ne i j₂
  · simpa [QRegister.concat_apply_right] using h13.ne i j₃

theorem disjoint_concat_left {n k₁ k₂ k₃ : ℕ}
    {r₁ : QRegister k₁ n} {r₂ : QRegister k₂ n} {r₃ : QRegister k₃ n}
    (h12 : r₁.DisjointWires r₂) (h13 : r₁.DisjointWires r₃) (h23 : r₂.DisjointWires r₃) :
    (r₁.concat r₂ h12).DisjointWires r₃ :=
  QRegister.disjoint_comm.mp
    (disjoint_concat_right h12 (QRegister.disjoint_comm.mp h13) (QRegister.disjoint_comm.mp h23))

/-- Exact `CleanSim` proof for `gidneyAddWithCarry` by induction on `b` (`4 * b` `T`, `0` `TOFF`). -/
theorem gidneyAddWithCarry_cleanSim {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var) :
    ∀ (b : ℕ) (cin : Wire n) (rA rT : QRegister (b + 1) n) (rAnc : QRegister b n)
      (hca : (QRegister.singleton cin).DisjointWires rA)
      (hct : (QRegister.singleton cin).DisjointWires rT)
      (hcan : (QRegister.singleton cin).DisjointWires rAnc)
      (hat : rA.DisjointWires rT)
      (haan : rA.DisjointWires rAnc)
      (htan : rT.DisjointWires rAnc),
      CleanSim
        ((QRegister.singleton cin).concat (rA.concat rT hat) (disjoint_concat_right hat hca hct))
        rAnc
        (addWithCarryUnitary (b + 1))
        (gidneyAddWithCarry v b cin rA rT rAnc hca hct hcan hat haan htan)
  | 0, cin, rA, rT, rAnc, hca, hct, hcan, hat, haan, htan => by
    let rAT := rA.concat rT hat
    let hcat := disjoint_concat_right hat hca hct
    let rCAT := (QRegister.singleton cin).concat rAT hcat
    have hdisj : rCAT.DisjointWires rAnc :=
      disjoint_concat_left hcat hcan (disjoint_concat_left hat haan htan)
    -- Base case: CNOT(rA 0, rT 0) ;; CNOT(cin, rT 0)
    have h1 := CleanSim.ofCNOT (Var := Var) rCAT rAnc hdisj
      (1 : Wire 3) (2 : Wire 3) (by decide)
    have h2 := CleanSim.ofCNOT (Var := Var) rCAT rAnc hdisj
      (0 : Wire 3) (2 : Wire 3) (by decide)
    have hseq := CleanSim.seq hdisj h1 h2
    have hU :
        (Circuit.CNOT (0 : Wire 3) (2 : Wire 3) (by decide)).eval *
          (Circuit.CNOT (1 : Wire 3) (2 : Wire 3) (by decide)).eval =
        addWithCarryUnitary 1 := by
      apply Subtype.ext
      apply matrix_ext_ket
      intro γ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT, ket_CNOT]
      have hket := ket_addWithCarryUnitary (n := 3) 0
        (QRegister.singleton (1 : Wire 3)) (QRegister.singleton (2 : Wire 3))
        (QRegister.singleton_disjoint (by decide))
        (QRegister.singleton_disjoint (by decide))
        (QRegister.singleton_disjoint (by decide))
        (disjoint_concat_right _ (QRegister.singleton_disjoint (by decide))
          (QRegister.singleton_disjoint (by decide))) γ
      have hreg : (QRegister.singleton (0 : Wire 3)).concat
          ((QRegister.singleton (1 : Wire 3)).concat (QRegister.singleton (2 : Wire 3))
            (QRegister.singleton_disjoint (by decide)))
          (disjoint_concat_right _ (QRegister.singleton_disjoint (by decide))
            (QRegister.singleton_disjoint (by decide))) = QRegister.whole 3 := by
        ext i; fin_cases i <;> rfl
      rw [hreg, QRegister.whole_embedUnitary] at hket
      rw [hket]
      congr 1
      apply writeNat_eq_of_regVal_eq _ _ (QRegister.singleton (2 : Wire 3))
      · rw [regVal_writeNat]
        have h2v : regVal (QRegister.singleton (2 : Wire 3))
            (Function.update (Function.update γ 2 (γ 2 + γ 1)) 2
              (Function.update γ 2 (γ 2 + γ 1) 2 + Function.update γ 2 (γ 2 + γ 1) 0)) =
            (γ 2 + γ 1 + γ 0).val := by
          have : ∀ b : ZMod 2, bitsVal (fun _ : Fin 1 ↦ b) = b.val := by decide
          simpa [regVal, QRegister.singleton_apply] using this (γ 2 + γ 1 + γ 0)
        have h1v : regVal (QRegister.singleton (1 : Wire 3)) γ = (γ 1).val := by
          have : ∀ b : ZMod 2, bitsVal (fun _ : Fin 1 ↦ b) = b.val := by decide
          simpa [regVal, QRegister.singleton_apply] using this (γ 1)
        have h2v0 : regVal (QRegister.singleton (2 : Wire 3)) γ = (γ 2).val := by
          have : ∀ b : ZMod 2, bitsVal (fun _ : Fin 1 ↦ b) = b.val := by decide
          simpa [regVal, QRegister.singleton_apply] using this (γ 2)
        rw [h2v, h1v, h2v0, pow_one, fullAdder_sum]
      · intro q hq
        have hq2 : q ≠ 2 := fun h ↦ hq ⟨0, by simpa [QRegister.singleton_apply] using h.symm⟩
        rw [writeNat_apply_of_not_mem _ _ _ _ hq, Function.update_of_ne hq2,
          Function.update_of_ne hq2]
    have h0w : rCAT 0 = cin := by
      change ((QRegister.singleton cin).concat rAT hcat) (Fin.castAdd (1 + 1) 0) = cin
      rw [QRegister.concat_apply_left]; rfl
    have h1w : rCAT 1 = rA 0 := by
      change ((QRegister.singleton cin).concat rAT hcat) (Fin.natAdd 1 (Fin.castAdd 1 0)) = rA 0
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have h2w : rCAT 2 = rT 0 := by
      change ((QRegister.singleton cin).concat rAT hcat) (Fin.natAdd 1 (Fin.natAdd 1 0)) = rT 0
      rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
    rw [hU] at hseq
    simpa only [gidneyAddWithCarry, h0w, h1w, h2w] using hseq
  | k + 1, cin, rA, rT, rAnc, hca, hct, hcan, hat, haan, htan => by
    let rAT := rA.concat rT hat
    let hcat := disjoint_concat_right hat hca hct
    let rCAT := (QRegister.singleton cin).concat rAT hcat
    let a0 := rA 0
    let t0 := rT 0
    let c0 := rAnc 0
    have hdisj : rCAT.DisjointWires rAnc :=
      disjoint_concat_left hcat hcan (disjoint_concat_left hat haan htan)
    have hta : rCAT.DisjointWires (QRegister.singleton c0) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply]
      exact hdisj.ne i 0
    have htr : rCAT.DisjointWires (tailReg rAnc) := tailReg_disjoint_right hdisj
    have har : (QRegister.singleton c0).DisjointWires (tailReg rAnc) :=
      QRegister.disjoint_comm.mp (tailReg_disjoint_head rAnc)
    have hc0_ta : (QRegister.singleton c0).DisjointWires (tailReg rA) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (haan.ne j.succ 0).symm
    have hc0_tt : (QRegister.singleton c0).DisjointWires (tailReg rT) := by
      rw [QRegister.disjoint_iff]; intro i j
      rw [QRegister.singleton_apply, tailReg_apply]
      exact (htan.ne j.succ 0).symm
    have hta_tt := tailReg_disjoint_right (tailReg_disjoint_left hat)
    have hta_tanc := tailReg_disjoint_right (tailReg_disjoint_left haan)
    have htt_tanc := tailReg_disjoint_right (tailReg_disjoint_left htan)
    -- Step 0: IH gives CleanSim of `inner` on `rInner` with scratch `tailReg rAnc`
    have hIH := gidneyAddWithCarry_cleanSim v k c0 (tailReg rA) (tailReg rT) (tailReg rAnc)
      hc0_ta hc0_tt har hta_tt hta_tanc htt_tanc
    -- Lift `inner` to `rExt = rCAT ⊕ {c0}` via `ofSubTarget`!
    let rExt := rCAT.concat (QRegister.singleton c0) hta
    have hdisj_ext : rExt.DisjointWires (tailReg rAnc) := disjoint_concat_left hta htr har
    let rEmbInner : QRegister (1 + (k + 1 + (k + 1))) ((1 + (k + 2 + (k + 2))) + 1) :=
      { wires :=
          { toFun := fun i ↦
              if h0 : i.val = 0 then
                Fin.natAdd (1 + (k + 2 + (k + 2))) 0
              else if ha : i.val < 1 + (k + 1) then
                ⟨1 + i.val, by omega⟩
              else
                ⟨1 + (k + 2) + (i.val - (k + 1)), by omega⟩
            inj' := by
              intro x y hxy
              have hv := congrArg Fin.val hxy
              by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
              · ext; omega
              · by_cases hya : y.val < 1 + (k + 1)
                · simp [hx0, hy0, hya] at hv; omega
                · simp [hx0, hy0, hya] at hv; omega
              · by_cases hxa : x.val < 1 + (k + 1)
                · simp [hx0, hy0, hxa] at hv; omega
                · simp [hx0, hy0, hxa] at hv; omega
              · by_cases hxa : x.val < 1 + (k + 1) <;> by_cases hya : y.val < 1 + (k + 1)
                · simp [hx0, hy0, hxa, hya] at hv; ext; omega
                · simp [hx0, hy0, hxa, hya] at hv; omega
                · simp [hx0, hy0, hxa, hya] at hv; omega
                · simp [hx0, hy0, hxa, hya] at hv; ext; omega } }
    have hcompInner : ∀ i,
        ((QRegister.singleton c0).concat ((tailReg rA).concat (tailReg rT) hta_tt)
          (disjoint_concat_right hta_tt hc0_ta hc0_tt)) i = rExt (rEmbInner i) := by
      intro idx
      refine Fin.addCases (fun i0 ↦ ?_) (Fin.addCases (fun ia ↦ ?_) (fun it ↦ ?_)) idx
      · cases Subsingleton.elim i0 0
        have h : rEmbInner (Fin.castAdd (k + 1 + (k + 1)) 0) =
            Fin.natAdd (1 + (k + 2 + (k + 2))) 0 := by
          apply Fin.ext
          change (Fin.natAdd (1 + (k + 2 + (k + 2))) 0 : Fin ((1 + (k + 2 + (k + 2))) + 1)).val = _
          rfl
        rw [h, QRegister.concat_apply_left, QRegister.singleton_apply]
        dsimp only [rExt]; rw [QRegister.concat_apply_right, QRegister.singleton_apply]
      · have h : rEmbInner (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)) =
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd (k + 2) ia.succ)) := by
          apply Fin.ext
          change (if h0 : (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val = 0 then
              (Fin.natAdd (1 + (k + 2 + (k + 2))) 0 : Fin ((1 + (k + 2 + (k + 2))) + 1))
            else if ha : (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val < 1 + (k + 1) then
              ⟨1 + (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val, by omega⟩
            else
              ⟨1 + (k + 2) + ((Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val - (k + 1)), by omega⟩).val = _
          have hne0 : (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val ≠ 0 := by
            simp [Fin.val_natAdd, Fin.val_castAdd]
          have hlt : (Fin.natAdd 1 (Fin.castAdd (k + 1) ia)).val < 1 + (k + 1) := by
            simp [Fin.val_natAdd, Fin.val_castAdd]; omega
          rw [dite_eq_right hne0, dite_eq_left hlt]
          simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_left, tailReg_apply]
        dsimp only [rExt, rCAT, rAT]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_left]
      · have h : rEmbInner (Fin.natAdd 1 (Fin.natAdd (k + 1) it)) =
            Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (k + 2) it.succ)) := by
          apply Fin.ext
          change (if h0 : (Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val = 0 then
              (Fin.natAdd (1 + (k + 2 + (k + 2))) 0 : Fin ((1 + (k + 2 + (k + 2))) + 1))
            else if ha : (Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val < 1 + (k + 1) then
              ⟨1 + (Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val, by omega⟩
            else
              ⟨1 + (k + 2) + ((Fin.natAdd 1 (Fin.natAdd (k + 1) it)).val - (k + 1)), by omega⟩).val = _
          rw [dite_eq_right (by simp [Fin.val_natAdd]),
            dite_eq_right (by simp [Fin.val_natAdd]; omega)]
          simp [Fin.val_natAdd, Fin.val_succ]; omega
        rw [h, QRegister.concat_apply_right, QRegister.concat_apply_right, tailReg_apply]
        dsimp only [rExt, rCAT, rAT]
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.concat_apply_right]
    have hInnerExt := CleanSim.ofSubTarget rEmbInner hcompInner hIH
    -- Bracket `inner` by `CNOT cin c0` on `rExt`
    let idxCinExt : Wire ((1 + (k + 2 + (k + 2))) + 1) := Fin.castAdd 1 0
    let idxC0Ext : Wire ((1 + (k + 2 + (k + 2))) + 1) := Fin.natAdd (1 + (k + 2 + (k + 2))) 0
    have hCC := CleanSim.ofCNOT (Var := Var) rExt (tailReg rAnc) hdisj_ext
      idxCinExt idxC0Ext (by simp [idxCinExt, idxC0Ext, Fin.ext_iff])
    have hBodyExt := CleanSim.seq hdisj_ext hCC (CleanSim.seq hdisj_ext hInnerExt hCC)
    -- Apply `andBracket` on `rCAT` with ancilla `c0`, producing effective unitary `U_mid` on `rCAT`:
    -- Given (cin, a, t), leaves cin, a, t0 unchanged and adds `tailA + (cin ⊕ a0*t0)` into `tailT`!
    let U_body := (Circuit.CNOT idxCinExt idxC0Ext (by simp [idxCinExt, idxC0Ext, Fin.ext_iff])).eval *
      (rEmbInner.embedUnitary (addWithCarryUnitary (k + 1))) *
      (Circuit.CNOT idxCinExt idxC0Ext (by simp [idxCinExt, idxC0Ext, Fin.ext_iff])).eval
    -- Define `U_mid` directly via conjugation of `addWithCarryUnitary (k + 2)` by the outer 4 CNOTs!
    let idxCin : Wire (1 + (k + 2 + (k + 2))) := 0
    let idxA0 : Wire (1 + (k + 2 + (k + 2))) := Fin.natAdd 1 (Fin.castAdd (k + 2) 0)
    let idxT0 : Wire (1 + (k + 2 + (k + 2))) := Fin.natAdd 1 (Fin.natAdd (k + 2) 0)
    have hCA0 : idxCin ≠ idxA0 := by simp [idxCin, idxA0, Fin.ext_iff]
    have hCT0 : idxCin ≠ idxT0 := by simp [idxCin, idxT0, Fin.ext_iff]
    have hAT0 : idxA0 ≠ idxT0 := by simp [idxA0, idxT0, Fin.ext_iff]
    let C_ca := (Circuit.CNOT idxCin idxA0 hCA0).eval
    let C_ct := (Circuit.CNOT idxCin idxT0 hCT0).eval
    let C_at := (Circuit.CNOT idxA0 idxT0 hAT0).eval
    let U_mid : Unitary (2 ^ (1 + (k + 2 + (k + 2)))) :=
      C_ca * C_at * addWithCarryUnitary (k + 2) * C_ct * C_ca
    -- Prove `hconj` between `U_body` on `rExt` and `U_mid` on `rCAT` via `hconj_of_ket_perm`!
    have hBody_ket : ∀ β : BitAssignment n,
        (rExt.embedUnitary U_body).1 *ᵥ ket β =
          ket (writeNat β (tailReg rT)
            (regVal (tailReg rT) β + regVal (tailReg rA) β + (β c0 + β cin).val)) := by
      intro β
      have hc0_ne_cin : c0 ≠ cin := (hcan.ne 0 0).symm
      have hcc_on : (Circuit.CNOT idxCinExt idxC0Ext (by simp [idxCinExt, idxC0Ext, Fin.ext_iff])).onRegister rExt =
          Circuit.CNOT cin c0 (hcan.ne 0 0) := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]
        ext j; fin_cases j
        · exact congrArg Fin.val (by
            change rExt idxCinExt = cin
            dsimp only [rExt, rCAT, idxCinExt]
            rw [QRegister.concat_apply_left]
            change ((QRegister.singleton cin).concat rAT hcat) (Fin.castAdd _ 0) = cin
            rw [QRegister.concat_apply_left]; rfl)
        · exact congrArg Fin.val (by
            change rExt idxC0Ext = c0
            dsimp only [rExt, idxC0Ext]
            rw [QRegister.concat_apply_right]; rfl)
      have hEmb_eq : rExt.embedUnitary (rEmbInner.embedUnitary (addWithCarryUnitary (k + 1))) =
          ((QRegister.singleton c0).concat ((tailReg rA).concat (tailReg rT) hta_tt)
            (disjoint_concat_right hta_tt hc0_ta hc0_tt)).embedUnitary
              (addWithCarryUnitary (k + 1)) :=
        (embedUnitary_comp _ rExt rEmbInner hcompInner _).symm
      have hcc_eval : rExt.embedUnitary
          (Circuit.CNOT idxCinExt idxC0Ext (by simp [idxCinExt, idxC0Ext, Fin.ext_iff])).eval =
          (Circuit.CNOT cin c0 (hcan.ne 0 0)).eval := by
        rw [← hcc_on, Circuit.eval_onRegister]
      simp only [U_body, QRegister.embedUnitary_mul, hcc_eval, hEmb_eq, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec]
      rw [ket_CNOT cin c0 (hcan.ne 0 0),
        ket_addWithCarryUnitary c0 (tailReg rA) (tailReg rT) hta_tt hc0_ta hc0_tt
          (disjoint_concat_right hta_tt hc0_ta hc0_tt),
        ket_CNOT cin c0 (hcan.ne 0 0)]
      congr 1
      have hcin_not : cin ∉ Set.range (tailReg rT).wires := by
        rintro ⟨j, hj⟩; exact (hct.ne 0 j.succ) (by simpa [QRegister.singleton_apply, tailReg_apply] using hj.symm)
      have hc0_not : c0 ∉ Set.range (tailReg rT).wires := by
        rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)
      have hvalA : regVal (tailReg rA) (Function.update β c0 (β c0 + β cin)) =
          regVal (tailReg rA) β :=
        regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_ta) _ _
      have hvalT : regVal (tailReg rT) (Function.update β c0 (β c0 + β cin)) =
          regVal (tailReg rT) β :=
        regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_tt) _ _
      rw [hvalA, hvalT, Function.update_self]
      funext w
      by_cases hw : w = c0
      · subst hw
        rw [Function.update_self, writeNat_apply_of_not_mem _ _ _ _ hc0_not,
          writeNat_apply_of_not_mem _ _ _ _ hcin_not, Function.update_self,
          Function.update_of_ne hc0_ne_cin.symm, add_assoc, CharTwo.add_self_eq_zero, add_zero,
          writeNat_apply_of_not_mem _ _ _ _ hc0_not]
      · rw [Function.update_of_ne hw]
        by_cases hwt : w ∈ Set.range (tailReg rT).wires
        · rcases hwt with ⟨j, rfl⟩
          simp only [writeNat, writeReg_apply_reg, add_assoc]
        · rw [writeNat_apply_of_not_mem _ _ _ _ hwt, Function.update_of_ne hw,
            writeNat_apply_of_not_mem _ _ _ _ hwt]
    have hEff_ket : ∀ β : BitAssignment n,
        (rCAT.embedUnitary U_mid).1 *ᵥ ket β =
          ket (writeNat β (tailReg rT)
            (regVal (tailReg rT) β + regVal (tailReg rA) β +
              (β cin + β a0 * β t0).val)) := by
      intro β
      have hca0 : cin ≠ a0 := hca.ne 0 0
      have hct0 : cin ≠ t0 := hct.ne 0 0
      have hat0 : a0 ≠ t0 := hat.ne 0 0
      have hca_on : (Circuit.CNOT idxCin idxA0 hCA0).onRegister rCAT =
          Circuit.CNOT cin a0 hca0 := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]
        ext j; fin_cases j
        · exact congrArg Fin.val (by
            change ((QRegister.singleton cin).concat rAT hcat) (Fin.castAdd _ 0) = cin
            rw [QRegister.concat_apply_left]; rfl)
        · simp [rCAT, rAT, idxA0, QRegister.concat_apply_right, QRegister.concat_apply_left, a0]
      have hct_on : (Circuit.CNOT idxCin idxT0 hCT0).onRegister rCAT =
          Circuit.CNOT cin t0 hct0 := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]
        ext j; fin_cases j
        · exact congrArg Fin.val (by
            change ((QRegister.singleton cin).concat rAT hcat) (Fin.castAdd _ 0) = cin
            rw [QRegister.concat_apply_left]; rfl)
        · exact congrArg Fin.val (by
            change rCAT idxT0 = t0
            dsimp only [rCAT, rAT, idxT0, t0]
            rw [QRegister.concat_apply_right]
            change (rA.concat rT hat) (Fin.natAdd (k + 2) 0) = rT 0
            rw [QRegister.concat_apply_right])
      have hat_on : (Circuit.CNOT idxA0 idxT0 hAT0).onRegister rCAT =
          Circuit.CNOT a0 t0 hat0 := by
        simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate, Circuit.gate.injEq,
          heq_eq_eq, true_and]
        ext j; fin_cases j
        · simp [rCAT, rAT, idxA0, QRegister.concat_apply_right, QRegister.concat_apply_left, a0]
        · exact congrArg Fin.val (by
            change rCAT idxT0 = t0
            dsimp only [rCAT, rAT, idxT0, t0]
            rw [QRegister.concat_apply_right]
            change (rA.concat rT hat) (Fin.natAdd (k + 2) 0) = rT 0
            rw [QRegister.concat_apply_right])
      have hca_ev : rCAT.embedUnitary C_ca = (Circuit.CNOT cin a0 hca0).eval := by
        rw [← hca_on, Circuit.eval_onRegister]
      have hct_ev : rCAT.embedUnitary C_ct = (Circuit.CNOT cin t0 hct0).eval := by
        rw [← hct_on, Circuit.eval_onRegister]
      have hat_ev : rCAT.embedUnitary C_at = (Circuit.CNOT a0 t0 hat0).eval := by
        rw [← hat_on, Circuit.eval_onRegister]
      simp only [U_mid, QRegister.embedUnitary_mul, hca_ev, hct_ev, hat_ev, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec]
      rw [ket_CNOT cin a0 hca0, ket_CNOT cin t0 hct0,
        ket_addWithCarryUnitary cin rA rT hat hca hct hcat,
        ket_CNOT a0 t0 hat0, ket_CNOT cin a0 hca0]
      congr 1
      -- After CNOT(cin, a0) and CNOT(cin, t0): β₁ has a0' = β a0 + β cin, t0' = β t0 + β cin
      -- After addWithCarry: rT holds (rT' + rA' + β cin) mod 2^(k+2)
      -- Notice (t0' + a0' + cin) % 2 = t0 + a0 + cin, and carry = cin + a0 * t0!
      -- Then CNOT(a0', t0'') cancels a0' = a0 + cin, leaving t0'' = t0!
      -- Then CNOT(cin, a0') restores a0!
      set β1 := Function.update (Function.update β a0 (β a0 + β cin)) t0 (β t0 + β cin)
      have ha0_ne_cin : a0 ≠ cin := (hca.ne 0 0).symm
      have ht0_ne_cin : t0 ≠ cin := (hct.ne 0 0).symm
      have ha0_ne_t0 : a0 ≠ t0 := hat.ne 0 0
      rw [Function.update_of_ne ha0_ne_t0.symm, Function.update_of_ne ha0_ne_cin.symm]
      have hβ1_cin : β1 cin = β cin := by
        simp [β1, Function.update_of_ne ht0_ne_cin.symm, Function.update_of_ne ha0_ne_cin.symm]
      have hβ1_a0 : β1 a0 = β a0 + β cin := by
        simp [β1, Function.update_of_ne ha0_ne_t0, Function.update_self]
      have hβ1_t0 : β1 t0 = β t0 + β cin := by simp [β1, Function.update_self]
      have hβ1_tA : regVal (tailReg rA) β1 = regVal (tailReg rA) β := by
        rw [regVal_update_disjoint _ _ (by
            rw [QRegister.disjoint_iff]; intro i j
            rw [tailReg_apply, QRegister.singleton_apply]
            exact hat.ne i.succ 0),
          regVal_update_disjoint _ _ (tailReg_disjoint_head rA)]
      have hβ1_tT : regVal (tailReg rT) β1 = regVal (tailReg rT) β := by
        rw [regVal_update_disjoint _ _ (tailReg_disjoint_head rT),
          regVal_update_disjoint _ _ (by
            rw [QRegister.disjoint_iff]; intro i j
            rw [tailReg_apply, QRegister.singleton_apply]
            exact (hat.ne 0 i.succ).symm)]
      have hβ1_A : regVal rA β1 = (β a0 + β cin).val + 2 * regVal (tailReg rA) β := by
        rw [regVal_succ, hβ1_a0, hβ1_tA]
      have hβ1_T : regVal rT β1 = (β t0 + β cin).val + 2 * regVal (tailReg rT) β := by
        rw [regVal_succ, hβ1_t0, hβ1_tT]
      have hsum_split :
          (regVal rT β1 + regVal rA β1 + (β1 cin).val) % 2 ^ (k + 2) =
            (β t0 + β a0 + β cin).val +
              2 * ((regVal (tailReg rT) β + regVal (tailReg rA) β +
                (β cin + β a0 * β t0).val) % 2 ^ (k + 1)) := by
        rw [hβ1_T, hβ1_A, hβ1_cin,
          mod_pow_succ_add_split (k + 1) _ _ _ _ _]
        have hlsb :
            ((β t0 + β cin).val + (β a0 + β cin).val + (β cin).val) % 2 =
              (β t0 + β a0 + β cin).val := by
          generalize β t0 = x; generalize β a0 = y; generalize β cin = z
          fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
        have hcar :
            ((β t0 + β cin).val + (β a0 + β cin).val + (β cin).val) / 2 =
              (β cin + β a0 * β t0).val := by
          generalize β t0 = x; generalize β a0 = y; generalize β cin = z
          fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
        rw [hlsb, hcar]
      set β2 := writeNat β1 rT (regVal rT β1 + regVal rA β1 + (β1 cin).val)
      have hβ2_rT : regVal rT β2 =
          (β t0 + β a0 + β cin).val +
            2 * ((regVal (tailReg rT) β + regVal (tailReg rA) β +
              (β cin + β a0 * β t0).val) % 2 ^ (k + 1)) := by
        rw [regVal_writeNat, hsum_split]
      have hβ2_t0 : β2 t0 = β t0 + β a0 + β cin := by
        apply ZMod.val_injective 2
        have hsucc := (regVal_succ rT β2).symm.trans hβ2_rT
        have h := congrArg (· % 2) hsucc
        have hlt : (β t0 + β a0 + β cin).val < 2 := ZMod.val_lt _
        have hlt2 : (β2 t0).val < 2 := ZMod.val_lt _
        simpa [t0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2] using h
      have hβ2_tT : regVal (tailReg rT) β2 =
          (regVal (tailReg rT) β + regVal (tailReg rA) β +
            (β cin + β a0 * β t0).val) % 2 ^ (k + 1) := by
        have hsucc := (regVal_succ rT β2).symm.trans hβ2_rT
        have hlt : (β t0 + β a0 + β cin).val < 2 := ZMod.val_lt _
        have hlt2 : (β2 t0).val < 2 := ZMod.val_lt _
        dsimp only [t0] at hlt2
        omega
      have hβ2_a0 : β2 a0 = β a0 + β cin := by
        dsimp only [β2, a0]
        rw [writeNat_apply_of_disjoint β1 rT rA hat.symm _ 0, hβ1_a0]
      have hβ2_cin : β2 cin = β cin := by
        have hnot : cin ∉ Set.range rT.wires := by
          rintro ⟨j, hj⟩; exact (hct.ne 0 j) (by simpa [QRegister.singleton_apply] using hj.symm)
        dsimp only [β2]
        rw [writeNat_apply_of_not_mem _ _ _ _ hnot, hβ1_cin]
      -- Verify final bit assignment matches `writeNat β (tailReg rT) ...`
      apply writeNat_eq_of_regVal_eq _ _ (tailReg rT)
      · rw [regVal_writeNat,
          regVal_update_disjoint _ _ (by
            rw [QRegister.disjoint_iff]; intro i j
            rw [tailReg_apply, QRegister.singleton_apply]
            exact (hat.ne 0 i.succ).symm),
          regVal_update_disjoint _ _ (tailReg_disjoint_head rT),
          hβ2_tT]
      · intro q hq
        rw [writeNat_apply_of_not_mem _ _ _ _ hq]
        by_cases hqa : q = a0
        · subst hqa
          rw [Function.update_self, Function.update_of_ne ha0_ne_t0,
            Function.update_of_ne ht0_ne_cin.symm, hβ2_a0, hβ2_cin, add_assoc,
            CharTwo.add_self_eq_zero, add_zero]
        · rw [Function.update_of_ne hqa]
          by_cases hqt : q = t0
          · subst hqt
            rw [Function.update_self, hβ2_t0, hβ2_a0]
            have : β t0 + β a0 + β cin + (β a0 + β cin) = β t0 := by
              have h := CharTwo.add_self_eq_zero (β a0 + β cin)
              calc β t0 + β a0 + β cin + (β a0 + β cin)
                  = β t0 + ((β a0 + β cin) + (β a0 + β cin)) := by ring
                _ = β t0 := by rw [h, add_zero]
            exact this
          · rw [Function.update_of_ne hqt]
            have hqnotT : q ∉ Set.range rT.wires := by
              rintro ⟨j, rfl⟩
              cases j using Fin.cases with
              | zero => exact hqt rfl
              | succ j' => exact hq ⟨j', tailReg_apply rT j'⟩
            dsimp only [β2]
            rw [writeNat_apply_of_not_mem _ _ _ _ hqnotT]
            simp [β1, Function.update_of_ne hqt, Function.update_of_ne hqa]
    -- Apply `CleanSim.andBracket`!
    have hconj := hconj_of_ket_perm rCAT c0 hta idxA0 idxT0 hAT0 U_body U_mid _ _
      hBody_ket hEff_ket
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)))
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        have h1 : rCAT idxA0 = a0 := by
          dsimp only [rCAT, rAT, idxA0, a0]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
        rw [h1]
        rintro ⟨j, hj⟩; exact (hat.ne 0 j.succ) (by simpa [tailReg_apply] using hj.symm)))
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        have h2 : rCAT idxT0 = t0 := by
          dsimp only [rCAT, rAT, idxT0, t0]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [h2]
        rintro ⟨j, hj⟩; exact rT.wires.injective.ne (Fin.succ_ne_zero j) (by simp [tailReg_apply, t0] at hj)))
      (fun β ↦ writeNat_apply_of_not_mem _ _ _ _ (by
        rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)))
      (fun β hanc ↦ by
        have h1 : rCAT idxA0 = a0 := by
          dsimp only [rCAT, rAT, idxA0, a0]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
        have h2 : rCAT idxT0 = t0 := by
          dsimp only [rCAT, rAT, idxT0, t0]
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right]
        rw [h1, h2] at hanc
        have hcin_ne_c0 : cin ≠ c0 := hcan.ne 0 0
        have ha0_ne_c0 : a0 ≠ c0 := haan.ne 0 0
        have ht0_ne_c0 : t0 ≠ c0 := htan.ne 0 0
        rw [hanc, add_comm (β a0 * β t0) (β cin),
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_tt),
          regVal_update_disjoint _ _ (QRegister.disjoint_comm.mp hc0_ta),
          Function.update_of_ne hcin_ne_c0, Function.update_of_ne ha0_ne_c0,
          Function.update_of_ne ht0_ne_c0]
        funext w
        by_cases hwc : w = c0
        · subst hwc
          have hc0_not : c0 ∉ Set.range (tailReg rT).wires := by
            rintro ⟨j, hj⟩; exact (htan.ne j.succ 0) (by simpa [tailReg_apply] using hj)
          rw [Function.update_self, writeNat_apply_of_not_mem _ _ _ _ hc0_not, Function.update_self]
        · rw [Function.update_of_ne hwc]
          by_cases hwt : w ∈ Set.range (tailReg rT).wires
          · rcases hwt with ⟨j, rfl⟩
            simp only [writeNat, writeReg_apply_reg]
          · rw [writeNat_apply_of_not_mem _ _ _ _ hwt, writeNat_apply_of_not_mem _ _ _ _ hwt,
              Function.update_of_ne hwc])
    have hBr := CleanSim.andBracket v rCAT c0 (tailReg rAnc) hta htr har idxA0 idxT0 hAT0
      (by simpa [U_body, hBodyExt, mul_assoc] using hBodyExt) hconj
    -- Lift from `{c0} ⊕ tailReg rAnc` to `rAnc` via `ofSubScratch`!
    have hsub : ∀ i : Fin (1 + k), ∃ j : Fin (k + 1),
        ((QRegister.singleton c0).concat (tailReg rAnc) har) i = rAnc j := by
      intro i
      refine Fin.addCases (fun i0 ↦ ⟨0, by cases Subsingleton.elim i0 0; simp [c0, QRegister.concat_apply_left, QRegister.singleton_apply]⟩)
        (fun i1 ↦ ⟨i1.succ, by simp [QRegister.concat_apply_right, tailReg_apply]⟩) i
    have hBrAnc := CleanSim.ofSubScratch hdisj hsub hBr
    -- Wrap with the 4 outer CNOTs on `rCAT`!
    have hCA := CleanSim.ofCNOT (Var := Var) rCAT rAnc hdisj idxCin idxA0 hCA0
    have hCT := CleanSim.ofCNOT (Var := Var) rCAT rAnc hdisj idxCin idxT0 hCT0
    have hAT := CleanSim.ofCNOT (Var := Var) rCAT rAnc hdisj idxA0 idxT0 hAT0
    have hFull := CleanSim.seq hdisj hCA
      (CleanSim.seq hdisj hCT (CleanSim.seq hdisj hBrAnc (CleanSim.seq hdisj hCA hAT)))
    have hC_inv : ∀ (x y : Wire (1 + (k + 2 + (k + 2)))) (hxy : x ≠ y),
        (Circuit.CNOT x y hxy).eval * (Circuit.CNOT x y hxy).eval = 1 := by
      intro x y hxy
      apply Subtype.ext; apply matrix_ext_ket; intro γ
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT, ket_CNOT]
      simp only [Function.update_self, Function.update_of_ne hxy, Function.update_idem,
        add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
      change ket γ = (1 : Matrix _ _ ℂ) *ᵥ ket γ
      rw [Matrix.one_mulVec]
    have hU_eq :
        ((C_at * C_ca) * U_mid) * C_ct * C_ca = addWithCarryUnitary (k + 2) := by
      have h1 := hC_inv idxCin idxA0 hCA0
      have h2 := hC_inv idxCin idxT0 hCT0
      have h3 := hC_inv idxA0 idxT0 hAT0
      have hcomm : C_ca * C_ct = C_ct * C_ca := by
        apply Subtype.ext; apply matrix_ext_ket; intro γ
        simp only [C_ca, C_ct, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_CNOT,
          Function.update_of_ne hAT0, Function.update_of_ne hAT0.symm]
        congr 1; exact Function.update_comm hAT0.symm _ _ γ
      dsimp only [U_mid] at *
      calc
        ((C_at * C_ca) * (C_ca * C_at * addWithCarryUnitary (k + 2) * C_ct * C_ca)) * C_ct * C_ca
          = C_at * (C_ca * C_ca) * C_at * addWithCarryUnitary (k + 2) *
              C_ct * (C_ca * C_ct) * C_ca := by simp [mul_assoc]
        _ = C_at * (C_ca * C_ca) * C_at * addWithCarryUnitary (k + 2) *
              (C_ct * C_ct) * (C_ca * C_ca) := by rw [hcomm]; simp [mul_assoc]
        _ = addWithCarryUnitary (k + 2) := by rw [h1, h2, mul_one, mul_one, mul_one, h3, one_mul]
    have hU_eq' :
        (((C_at * C_ca) * U_mid) * C_ct) * C_ca = addWithCarryUnitary (k + 2) := hU_eq
    have hU_eq_full :
        ((Circuit.CNOT idxA0 idxT0 hAT0).eval * (Circuit.CNOT idxCin idxA0 hCA0).eval * U_mid *
          (Circuit.CNOT idxCin idxT0 hCT0).eval * (Circuit.CNOT idxCin idxA0 hCA0).eval) =
        addWithCarryUnitary (k + 2) := by
      simpa [C_ca, C_ct, C_at, mul_assoc] using hU_eq'
    have hw_cin : rCAT idxCin = cin := by
      change ((QRegister.singleton cin).concat rAT hcat) (Fin.castAdd _ 0) = cin
      rw [QRegister.concat_apply_left]; rfl
    have hw_a0 : rCAT idxA0 = a0 := by
      dsimp only [rCAT, rAT, idxA0, a0]
      rw [QRegister.concat_apply_right, QRegister.concat_apply_left]
    have hw_t0 : rCAT idxT0 = t0 := by
      dsimp only [rCAT, rAT, idxT0, t0]
      rw [QRegister.concat_apply_right]
      change (rA.concat rT hat) (Fin.natAdd (k + 2) 0) = rT 0
      rw [QRegister.concat_apply_right]
    have hw_cinE : rExt idxCinExt = cin := by
      dsimp only [rExt, rCAT, idxCinExt]
      rw [QRegister.concat_apply_left]
      exact hw_cin
    have hw_c0E : rExt idxC0Ext = c0 := by
      dsimp only [rExt, idxC0Ext]
      rw [QRegister.concat_apply_right]; rfl
    rw [hU_eq_full] at hFull
    have hP_eq :
        ((DynamicCircuit.circuit (Var := Var)
            (Circuit.CNOT (rCAT idxCin) (rCAT idxA0) (rCAT.wires.injective.ne hCA0))).seq
          ((DynamicCircuit.circuit
              (Circuit.CNOT (rCAT idxCin) (rCAT idxT0) (rCAT.wires.injective.ne hCT0))).seq
            ((andBracket v (rCAT idxA0) (rCAT idxT0) c0
                (rCAT.wires.injective.ne hAT0) (hta.ne idxA0 0) (hta.ne idxT0 0)
                ((DynamicCircuit.circuit
                    (Circuit.CNOT (rExt idxCinExt) (rExt idxC0Ext)
                      (rExt.wires.injective.ne (by simp [idxCinExt, idxC0Ext, Fin.ext_iff])))).seq
                  ((gidneyAddWithCarry v k c0 (tailReg rA) (tailReg rT) (tailReg rAnc)
                      hc0_ta hc0_tt har hta_tt hta_tanc htt_tanc).seq
                    (DynamicCircuit.circuit
                      (Circuit.CNOT (rExt idxCinExt) (rExt idxC0Ext)
                        (rExt.wires.injective.ne (by simp [idxCinExt, idxC0Ext, Fin.ext_iff]))))))).seq
              ((DynamicCircuit.circuit
                  (Circuit.CNOT (rCAT idxCin) (rCAT idxA0) (rCAT.wires.injective.ne hCA0))).seq
                (DynamicCircuit.circuit
                  (Circuit.CNOT (rCAT idxA0) (rCAT idxT0) (rCAT.wires.injective.ne hAT0))))))) =
        gidneyAddWithCarry v (k + 1) cin rA rT rAnc hca hct hcan hat haan htan := by
      simp only [gidneyAddWithCarry, andBracket, hw_cin, hw_a0, hw_t0, hw_cinE, hw_c0E, a0, t0, c0]
    rwa [hP_eq] at hFull

end QuantumComputation.THC
