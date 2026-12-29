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
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.ArithmeticExtras
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Params
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Prepare
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Select
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriDecodeComplete
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriDecodeExact
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeFull

/-!
# Upper-Triangular Index Decode & Pair Symmetrization (`triSymmDyn` / `triSymmInvDyn`)

1. `tri_step_fits_thcNS` + `triDecodePerm_apply_zero_of_lt_triM`: exact correctness for ALL `M : ℕ`
   and ALL `s < M * (M + 1) / 2` with NO `tri (2 ^ b) ≤ 2 ^ nS` assumption!
2. Clean factored 7-step `triSymmDyn` & `triSymmInvDyn` with `count_T ≤ tTri` and `count_TOFF = 0`.
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Exact `triDecodePerm` Correctness for ALL `M : ℕ` and ALL `s < tri M` -/

theorem tri_step_fits_thcNS (M m ν : ℕ) (hm : m < thcBNu M)
    (hν_lt : ν < M) (hdvd : 2 ^ (m + 1) ∣ ν) :
    ν * 2 ^ m + triConst m < 2 ^ thcNS M := by
  set b := thcBNu M
  set nS := thcNS M
  have hM2 : 2 ≤ M := by
    by_contra hlt; push Not at hlt
    have : b = 0 := Nat.clog_of_right_le_one (by omega) 2
    omega
  have hb_pos : 0 < b := Nat.clog_pos (by decide) (by omega)
  have hM_le : M ≤ 2 ^ b := Nat.le_pow_clog (by decide) M
  have hM_gt : 2 ^ (b - 1) < M :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (Nat.sub_lt hb_pos Nat.one_pos)
  have htri_le : tri M ≤ 2 ^ nS := Nat.le_pow_clog (by decide) (M * (M + 1) / 2)
  have htc := two_mul_triConst m
  by_cases hm_top : m = b - 1
  · have hbm : m + 1 = b := by omega
    rw [hbm] at hdvd
    have hν0 : ν = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_lt_of_le hν_lt hM_le)
    subst hν0; rw [zero_mul, zero_add, hm_top]
    have h1 : triConst (b - 1) = tri (2 ^ (b - 1)) := by
      have := two_mul_tri (2 ^ (b - 1))
      have hsq : 2 ^ (b - 1) * 2 ^ (b - 1) = 2 ^ (2 * (b - 1)) := by rw [← pow_add, two_mul]
      have h2 := two_mul_triConst (b - 1)
      nlinarith
    rw [h1]
    exact lt_of_lt_of_le (tri_strictMono hM_gt) htri_le
  · have hb2 : 2 ≤ b := by omega
    set q := 2 ^ (b - 2)
    have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
    have h2b1 : 2 ^ (b - 1) = 2 * q := by
      have : b - 1 = (b - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have h2b : 2 ^ b = 4 * q := by
      have : b = (b - 1) + 1 := by omega
      rw [this, pow_succ, mul_comm, h2b1]; ring
    have h2m_le : 2 ^ m ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
    have h22m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add, two_mul]
    by_cases hM_big : 3 * q < M
    · have htri_gt : 4 * q * q < tri M := by
        have htm := two_mul_tri M
        have hmul : (3 * q + 1) * (3 * q + 2) ≤ M * (M + 1) := Nat.mul_le_mul hM_big (by omega)
        nlinarith
      have hnS_ge : 8 * q * q ≤ 2 ^ nS := by
        have hq2 : 2 ^ (2 * (b - 2) + 2) = 4 * q * q := by
          rw [pow_add, show 2 ^ (2 * (b - 2)) = q * q by rw [two_mul, pow_add]]; ring
        have hlt_pow : 2 ^ (2 * (b - 2) + 2) < 2 ^ nS :=
          calc 2 ^ (2 * (b - 2) + 2) = 4 * q * q := hq2
            _ < tri M := htri_gt
            _ ≤ 2 ^ nS := htri_le
        have hle_exp : 2 * (b - 2) + 3 ≤ nS := by
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow; omega
        calc 8 * q * q = 2 ^ (2 * (b - 2) + 3) := by
              rw [pow_add, show 2 ^ (2 * (b - 2)) = q * q by rw [two_mul, pow_add]]; ring
          _ ≤ 2 ^ nS := Nat.pow_le_pow_right (by decide) hle_exp
      have h2m_sq : 2 ^ (2 * m) ≤ q * q := by
        rw [h22m]; exact Nat.mul_le_mul h2m_le h2m_le
      have hν_m : ν * 2 ^ m ≤ 4 * q * q := by
        calc ν * 2 ^ m ≤ (4 * q) * q := Nat.mul_le_mul (by omega) h2m_le
          _ = 4 * q * q := by ring
      have hq_sq : q ≤ q * q := Nat.le_mul_self q
      have hq_sq_pos : 0 < q * q := Nat.mul_pos hq_pos hq_pos
      have h8q : 8 * q * q = 8 * (q * q) := by ring
      have h4q : 4 * q * q = 4 * (q * q) := by ring
      have h2 : 2 * (ν * 2 ^ m + triConst m) < 2 * 2 ^ nS := by
        calc 2 * (ν * 2 ^ m + triConst m)
            = 2 * (ν * 2 ^ m) + (2 ^ (2 * m) + 2 ^ m) := by rw [mul_add, htc]
          _ ≤ 2 * (4 * (q * q)) + (q * q + q) := by rw [← h4q]; omega
          _ ≤ 10 * (q * q) := by omega
          _ < 16 * (q * q) := by omega
          _ = 2 * (8 * (q * q)) := by ring
          _ ≤ 2 * 2 ^ nS := by rw [← h8q]; omega
      omega
    · have htri_gt : 2 * q * q < tri M := by
        have htm := two_mul_tri M
        have hmul : (2 * q + 1) * (2 * q + 2) ≤ M * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hnS_ge : 4 * q * q ≤ 2 ^ nS := by
        have hq2 : 2 ^ (2 * (b - 2) + 1) = 2 * q * q := by
          rw [pow_add, show 2 ^ (2 * (b - 2)) = q * q by rw [two_mul, pow_add]]; ring
        have hlt_pow : 2 ^ (2 * (b - 2) + 1) < 2 ^ nS :=
          calc 2 ^ (2 * (b - 2) + 1) = 2 * q * q := hq2
            _ < tri M := htri_gt
            _ ≤ 2 ^ nS := htri_le
        have hle_exp : 2 * (b - 2) + 2 ≤ nS := by
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow; omega
        calc 4 * q * q = 2 ^ (2 * (b - 2) + 2) := by
              rw [pow_add, show 2 ^ (2 * (b - 2)) = q * q by rw [two_mul, pow_add]]; ring
          _ ≤ 2 ^ nS := Nat.pow_le_pow_right (by decide) hle_exp
      have hq_sq : q ≤ q * q := Nat.le_mul_self q
      have hq_sq_pos : 0 < q * q := Nat.mul_pos hq_pos hq_pos
      have h4q : 4 * q * q = 4 * (q * q) := by ring
      by_cases hm_eq : m = b - 2
      · have h2q_dvd : 2 * q ∣ ν := by
          rw [show 2 * q = 2 ^ (m + 1) by rw [hm_eq, ← h2b1]; congr 1; omega]
          exact hdvd
        have hν_le : ν ≤ 2 * q := by
          rcases h2q_dvd with ⟨t, rfl⟩
          have : t ≤ 1 := by
            by_contra ht; have : 2 ≤ t := by omega
            have := Nat.mul_le_mul_left (2 * q) this
            omega
          calc 2 * q * t ≤ 2 * q * 1 := Nat.mul_le_mul_left _ this
            _ = 2 * q := mul_one _
        have h2m_eq : 2 ^ m = q := by rw [hm_eq]
        have hνq : ν * q ≤ 2 * (q * q) := by
          have h1 := Nat.mul_le_mul_right q hν_le
          have h2eq : 2 * q * q = 2 * (q * q) := by ring
          omega
        have h2 : 2 * (ν * 2 ^ m + triConst m) < 2 * 2 ^ nS := by
          calc 2 * (ν * 2 ^ m + triConst m)
              = 2 * (ν * q) + (q * q + q) := by rw [mul_add, htc, h22m, h2m_eq]
            _ ≤ 2 * (2 * (q * q)) + (q * q + q) := by omega
            _ ≤ 6 * (q * q) := by omega
            _ < 8 * (q * q) := by omega
            _ = 2 * (4 * (q * q)) := by ring
            _ ≤ 2 * 2 ^ nS := by rw [← h4q]; omega
        omega
      · have hq2 : 2 ≤ q := by
          have : 1 ≤ b - 2 := by omega
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) this
        have h2m_half : 2 * 2 ^ m ≤ q := by
          calc 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2m_sq : 4 * 2 ^ (2 * m) ≤ q * q := by
          rw [h22m]
          calc 4 * (2 ^ m * 2 ^ m) = (2 * 2 ^ m) * (2 * 2 ^ m) := by ring
            _ ≤ q * q := Nat.mul_le_mul h2m_half h2m_half
        have hν_m : 2 * (ν * 2 ^ m) ≤ 3 * (q * q) := by
          calc 2 * (ν * 2 ^ m) = ν * (2 * 2 ^ m) := by ring
            _ ≤ (3 * q) * q := Nat.mul_le_mul (by omega) h2m_half
            _ = 3 * (q * q) := by ring
        have h8 : 8 * (ν * 2 ^ m + triConst m) < 8 * 2 ^ nS := by
          calc 8 * (ν * 2 ^ m + triConst m)
              = 4 * (2 * (ν * 2 ^ m)) + (4 * 2 ^ (2 * m) + 2 * (2 * 2 ^ m)) := by
                  rw [mul_add, show 8 * triConst m = 4 * (2 * triConst m) by ring, htc]; ring
            _ ≤ 4 * (3 * (q * q)) + (q * q + 2 * q) := by omega
            _ ≤ 15 * (q * q) := by omega
            _ < 32 * (q * q) := by omega
            _ = 8 * (4 * (q * q)) := by ring
            _ ≤ 8 * 2 ^ nS := by rw [← h4q]; omega
        omega

private theorem triDecodePerm_fold_lt_triM (M : ℕ) (hle : ∀ j, j < thcBNu M → triLowZero j < thcNS M) :
    let b := thcBNu M
    let nS := thcNS M
    ∀ (m : ℕ) (hm : m ≤ b) (γ : BitAssignment (nS + b)),
      (∀ k : Fin b, k.val < m → γ (Fin.natAdd nS k) = 0) →
      bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)) +
        tri (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i))) < tri M →
      let p := ((List.finRange m).reverse.map fun j : Fin m ↦
        triStepPerm nS b j.val (lt_of_lt_of_le j.isLt hm)
          (hle j.val (lt_of_lt_of_le j.isLt hm))).foldr (fun q acc ↦ acc * q) 1
      let γ' := p γ
      (bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)),
       bitsVal (fun i : Fin b ↦ γ' (Fin.natAdd nS i))) =
      triDecodeAux m
        (bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)),
         bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i))) := by
  intro b nS m
  induction m with
  | zero => intro _ γ _ _; simp [triDecodeAux]
  | succ m ih =>
    intro hm γ hlow hinv
    have hrev : (List.finRange (m + 1)).reverse =
        Fin.last m :: (List.finRange m).reverse.map Fin.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_reverse]
    simp only [hrev, List.map_cons, List.foldr_cons, List.map_map, Equiv.Perm.mul_apply,
      Fin.val_last]
    set ν := bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i))
    set rem := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i))
    have hν_lt : ν < M := by
      by_contra hge; push Not at hge
      have := tri_mono hge; omega
    have hdvd_nu : 2 ^ (m + 1) ∣ ν := by
      refine Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_of_testBit_eq fun k ↦ ?_)
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hk : k < m + 1
      · simp only [hk, decide_true, Bool.true_and]
        by_cases hkb : k < b
        · have h := basisBits_val_eq_div_mod (fun i : Fin b ↦ γ (Fin.natAdd nS i)) ⟨k, hkb⟩
          rw [Nat.testBit_eq_decide_div_mod_eq, ← h, hlow ⟨k, hkb⟩ hk]; simp
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp [hk]
    have hfit_j : ν * 2 ^ m + triConst m < 2 ^ nS :=
      tri_step_fits_thcNS M m ν (by omega) hν_lt hdvd_nu
    have hstep := triStepPerm_apply_step nS b m (by omega) (hle m (by omega)) γ hlow hfit_j
    set γ₁ := triStepPerm nS b m (by omega) (hle m (by omega)) γ
    have hinv₁ : bitsVal (fun i : Fin nS ↦ γ₁ (Fin.castAdd b i)) +
        tri (bitsVal (fun i : Fin b ↦ γ₁ (Fin.natAdd nS i))) < tri M := by
      rw [hstep.1, hstep.2.1]
      split_ifs with hle_step
      · rw [tri_add_pow_two]
        change rem - (ν * 2 ^ m + triConst m) + (tri ν + (ν * 2 ^ m + triConst m)) < tri M
        have hle' : ν * 2 ^ m + triConst m ≤ rem := hle_step
        have hinv' : rem + tri ν < tri M := hinv
        omega
      · exact hinv
    have ih' := ih (by omega) γ₁ hstep.2.2 hinv₁
    have hfold_eq :
        ((List.finRange m).reverse.map
          (((fun j : Fin (m + 1) ↦ triStepPerm nS b j.val (lt_of_lt_of_le j.isLt hm)
            (hle j.val (lt_of_lt_of_le j.isLt hm))) ∘ Fin.castSucc))).foldr (fun q acc ↦ acc * q) 1 =
        ((List.finRange m).reverse.map fun j : Fin m ↦
          triStepPerm nS b j.val (lt_of_lt_of_le j.isLt (by omega))
            (hle j.val (lt_of_lt_of_le j.isLt (by omega)))).foldr (fun q acc ↦ acc * q) 1 := rfl
    rw [hfold_eq]
    dsimp only at ih'
    rw [ih', hstep.1, hstep.2.1]
    simp only [triDecodeAux, triStep]
    split_ifs <;> rfl

theorem triDecodePerm_apply_zero_of_lt_triM (M : ℕ)
    (hle : ∀ j, j < thcBNu M → triLowZero j < thcNS M)
    (γ : BitAssignment (thcNS M + thcBNu M))
    (hzero : ∀ k : Fin (thcBNu M), γ (Fin.natAdd (thcNS M) k) = 0)
    (hs : bitsVal (fun i : Fin (thcNS M) ↦ γ (Fin.castAdd (thcBNu M) i)) < M * (M + 1) / 2) :
    let γ' := triDecodePerm (thcNS M) (thcBNu M) hle γ
    (bitsVal (fun i : Fin (thcNS M) ↦ γ' (Fin.castAdd (thcBNu M) i)),
     bitsVal (fun i : Fin (thcBNu M) ↦ γ' (Fin.natAdd (thcNS M) i))) =
    triDecode (thcBNu M) (bitsVal (fun i : Fin (thcNS M) ↦ γ (Fin.castAdd (thcBNu M) i))) := by
  have hν0 : bitsVal (fun i : Fin (thcBNu M) ↦ γ (Fin.natAdd (thcNS M) i)) = 0 := by
    have : (fun i : Fin (thcBNu M) ↦ γ (Fin.natAdd (thcNS M) i)) = fun _ ↦ 0 := funext hzero
    rw [this]; unfold bitsVal
    have heq : (basisBits (thcBNu M)).symm (fun _ ↦ 0) = 0 :=
      (basisBits (thcBNu M)).injective (by
        rw [Equiv.apply_symm_apply]; funext i; simp [basisBits_eq_div_mod])
    exact congrArg Fin.val heq
  have hinv : bitsVal (fun i : Fin (thcNS M) ↦ γ (Fin.castAdd (thcBNu M) i)) +
      tri (bitsVal (fun i : Fin (thcBNu M) ↦ γ (Fin.natAdd (thcNS M) i))) < tri M := by
    rw [hν0, show tri 0 = 0 from rfl, add_zero]; exact hs
  have h := triDecodePerm_fold_lt_triM M hle (thcBNu M) le_rfl γ (fun k _ ↦ hzero k) hinv
  rw [hν0] at h
  exact h

/-! ## Section 2: Clifford Helpers (`cnotCopyCirc`, `loadConstIfCirc`) -/

def cnotCopyCirc {w n : ℕ} (rSrc rDst : QRegister w n) (h : rSrc.DisjointWires rDst) : Circuit n :=
  (List.finRange w).foldr (fun i acc ↦ Circuit.CNOT (rSrc i) (rDst i) (h.ne i i) ;;ᶜ acc) .identity

theorem count_cnotCopyCirc {w n a : ℕ} (rSrc rDst : QRegister w n) (h : rSrc.DisjointWires rDst)
    (g : PrimitiveGate a)
    (hg : ∀ (x y : Wire n) (hxy : x ≠ y), (Circuit.CNOT x y hxy).count g = 0) :
    (cnotCopyCirc rSrc rDst h).count g = 0 := by
  unfold cnotCopyCirc
  induction List.finRange w with
  | nil => simp
  | cons i is ih => simp [hg, ih]

def loadConstIfCirc {w n : ℕ} (ctrl : Wire n) (c : ℕ) (r : QRegister w n)
    (h : (QRegister.singleton ctrl).DisjointWires r) : Circuit n :=
  (List.finRange w).foldr
    (fun i acc ↦ if c.testBit i.val then Circuit.CNOT ctrl (r i) (by change ctrl ≠ r.wires i; exact h.ne 0 i) ;;ᶜ acc else acc)
    .identity

theorem count_loadConstIfCirc {w n a : ℕ} (ctrl : Wire n) (c : ℕ) (r : QRegister w n)
    (h : (QRegister.singleton ctrl).DisjointWires r)
    (g : PrimitiveGate a)
    (hg : ∀ (x y : Wire n) (hxy : x ≠ y), (Circuit.CNOT x y hxy).count g = 0) :
    (loadConstIfCirc ctrl c r h).count g = 0 := by
  unfold loadConstIfCirc
  induction List.finRange w with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldr_cons]
    split_ifs
    · rw [Circuit.count_seq, hg ctrl (r.wires i) _, zero_add, ih]
    · exact ih

/-! ## Section 3: Small Factored Steps of `triSymmDyn` & `triSymmInvDyn` -/

def regEqCast {a b n : ℕ} (r : QRegister a n) (h : a = b) : QRegister b n :=
  { wires := ⟨fun i ↦ r ⟨i.val, h ▸ i.isLt⟩,
      fun _ _ heq ↦ Fin.ext (by have := congrArg Fin.val (r.wires.injective heq); exact this)⟩ }

/-- Step 1: set `rIs2 = 1` iff `N ≤ rIdx` (`≤ 4 * nF` `T`, `0` `TOFF`). -/
def triStep1 {Var : Type} {nF n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdx : QRegister nF n) (rIs2 : Wire n) (rConstF rAncF : QRegister nF n)
    (hic : rIdx.DisjointWires rConstF) (hia : rIdx.DisjointWires rAncF)
    (hii : rIdx.DisjointWires (QRegister.singleton rIs2))
    (hca : rConstF.DisjointWires rAncF)
    (hci : rConstF.DisjointWires (QRegister.singleton rIs2))
    (hai : rAncF.DisjointWires (QRegister.singleton rIs2)) : DynamicCircuit Var n :=
  if N < 2 ^ nF then
    let c := cmpLtConstDyn v N rIdx rConstF rAncF rIs2 hic hia hii hca hci hai
    if inv then .seq c (.circuit (Circuit.X rIs2))
    else .seq (.circuit (Circuit.X rIs2)) c
  else .identity

theorem count_T_triStep1 {Var : Type} {nF n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdx : QRegister nF n) (rIs2 : Wire n) (rConstF rAncF : QRegister nF n)
    (hic : rIdx.DisjointWires rConstF) (hia : rIdx.DisjointWires rAncF)
    (hii : rIdx.DisjointWires (QRegister.singleton rIs2))
    (hca : rConstF.DisjointWires rAncF)
    (hci : rConstF.DisjointWires (QRegister.singleton rIs2))
    (hai : rAncF.DisjointWires (QRegister.singleton rIs2)) :
    (triStep1 (Var := Var) v N inv rIdx rIs2 rConstF rAncF hic hia hii hca hci hai).count
      PrimitiveGate.T ≤ 4 * nF := by
  unfold triStep1
  split_ifs <;> simp [count_T_cmpLtConstDyn, Circuit.X, Circuit.count_gate]

theorem count_TOFF_triStep1 {Var : Type} {nF n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdx : QRegister nF n) (rIs2 : Wire n) (rConstF rAncF : QRegister nF n)
    (hic : rIdx.DisjointWires rConstF) (hia : rIdx.DisjointWires rAncF)
    (hii : rIdx.DisjointWires (QRegister.singleton rIs2))
    (hca : rConstF.DisjointWires rAncF)
    (hci : rConstF.DisjointWires (QRegister.singleton rIs2))
    (hai : rAncF.DisjointWires (QRegister.singleton rIs2)) :
    (triStep1 (Var := Var) v N inv rIdx rIs2 rConstF rAncF hic hia hii hca hci hai).count
      PrimitiveGate.TOFF = 0 := by
  unfold triStep1
  split_ifs <;> simp [count_TOFF_cmpLtConstDyn, Circuit.X, Circuit.count_gate]

/-- Step 2: `rRem ← (rIdx[0..nS) - N) mod 2^nS` (`≤ 4 * nS` `T`, `0` `TOFF`). -/
def triStep2 {Var : Type} {nS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdxS rRem rTempS : QRegister nS n) (rAddAncS : QRegister (nS - 1) n)
    (hir : rIdxS.DisjointWires rRem) (hrt : rRem.DisjointWires rTempS)
    (hta : rTempS.DisjointWires rAddAncS) (hra : rRem.DisjointWires rAddAncS) :
    DynamicCircuit Var n :=
  if hnS : 0 < nS then
    let negN := (2 ^ nS - N % 2 ^ nS) % 2 ^ nS
    let rT := regEqCast rTempS (by omega : nS = (nS - 1) + 1)
    let rR := regEqCast rRem (by omega : nS = (nS - 1) + 1)
    have htr : rT.DisjointWires rR := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hrt.ne ⟨j.val, by omega⟩ ⟨i.val, by omega⟩).symm
    have hta' : rT.DisjointWires rAddAncS := by
      rw [QRegister.disjoint_iff]; intro i j; exact hta.ne ⟨i.val, by omega⟩ j
    have hra' : rR.DisjointWires rAddAncS := by
      rw [QRegister.disjoint_iff]; intro i j; exact hra.ne ⟨i.val, by omega⟩ j
    let cp := DynamicCircuit.circuit (Var := Var) (cnotCopyCirc rIdxS rRem hir)
    let xc := DynamicCircuit.circuit (Var := Var) (xorConstCirc rTempS negN)
    if inv then
      .seq xc (.seq (gidneySub v (nS - 1) rT rR rAddAncS htr hta' hra') (.seq xc cp))
    else
      .seq cp (.seq xc (.seq (gidneyAdd v (nS - 1) rT rR rAddAncS htr hta' hra') xc))
  else .identity

theorem count_T_triStep2 {Var : Type} {nS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdxS rRem rTempS : QRegister nS n) (rAddAncS : QRegister (nS - 1) n)
    (hir : rIdxS.DisjointWires rRem) (hrt : rRem.DisjointWires rTempS)
    (hta : rTempS.DisjointWires rAddAncS) (hra : rRem.DisjointWires rAddAncS) :
    (triStep2 (Var := Var) v N inv rIdxS rRem rTempS rAddAncS hir hrt hta hra).count
      PrimitiveGate.T ≤ 4 * nS := by
  unfold triStep2
  by_cases hnS : 0 < nS
  · simp only [hnS, ↓reduceDIte]
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count,
      count_cnotCopyCirc _ _ _ PrimitiveGate.T (by simp),
      count_xorConstCirc _ _ PrimitiveGate.T (by simp), count_T_gidneySub, count_T_gidneyAdd] <;> omega
  · simp only [hnS, ↓reduceDIte, DynamicCircuit.count]; exact Nat.zero_le _

theorem count_TOFF_triStep2 {Var : Type} {nS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIdxS rRem rTempS : QRegister nS n) (rAddAncS : QRegister (nS - 1) n)
    (hir : rIdxS.DisjointWires rRem) (hrt : rRem.DisjointWires rTempS)
    (hta : rTempS.DisjointWires rAddAncS) (hra : rRem.DisjointWires rAddAncS) :
    (triStep2 (Var := Var) v N inv rIdxS rRem rTempS rAddAncS hir hrt hta hra).count
      PrimitiveGate.TOFF = 0 := by
  unfold triStep2
  by_cases hnS : 0 < nS
  · simp only [hnS, ↓reduceDIte]
    cases inv <;> simp [count_cnotCopyCirc _ _ _ PrimitiveGate.TOFF (by simp),
      count_xorConstCirc _ _ PrimitiveGate.TOFF (by simp), count_TOFF_gidneySub, count_TOFF_gidneyAdd]
  · simp [hnS]

/-- Step 4: controlled copy `if rIs2 then rDst[0..w) ⊕= rSrc[0..w)` (`4 * w` `T`, `0` `TOFF`). -/
def triCtrlCopy {Var : Type} {w n : ℕ} (v : Var) (negCtrl : Bool)
    (ctrl : Wire n) (rSrc rDst rMask : QRegister w n)
    (hcs : (QRegister.singleton ctrl).DisjointWires rSrc)
    (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
    (hsm : rSrc.DisjointWires rMask) (hmd : rMask.DisjointWires rDst) : DynamicCircuit Var n :=
  let core : DynamicCircuit Var n :=
    andMaskSub v ctrl w rSrc rMask hcs hcm hsm (.circuit (cnotCopyCirc rMask rDst hmd))
  if negCtrl then .seq (.circuit (Circuit.X ctrl)) (.seq core (.circuit (Circuit.X ctrl)))
  else core

theorem count_T_triCtrlCopy {Var : Type} {w n : ℕ} (v : Var) (negCtrl : Bool)
    (ctrl : Wire n) (rSrc rDst rMask : QRegister w n)
    (hcs : (QRegister.singleton ctrl).DisjointWires rSrc)
    (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
    (hsm : rSrc.DisjointWires rMask) (hmd : rMask.DisjointWires rDst) :
    (triCtrlCopy (Var := Var) v negCtrl ctrl rSrc rDst rMask hcs hcm hsm hmd).count
      PrimitiveGate.T = 4 * w := by
  unfold triCtrlCopy
  cases negCtrl <;> simp [count_T_andMaskSub,
    count_cnotCopyCirc _ _ _ PrimitiveGate.T (by simp), Circuit.X, Circuit.count_gate]

theorem count_TOFF_triCtrlCopy {Var : Type} {w n : ℕ} (v : Var) (negCtrl : Bool)
    (ctrl : Wire n) (rSrc rDst rMask : QRegister w n)
    (hcs : (QRegister.singleton ctrl).DisjointWires rSrc)
    (hcm : (QRegister.singleton ctrl).DisjointWires rMask)
    (hsm : rSrc.DisjointWires rMask) (hmd : rMask.DisjointWires rDst) :
    (triCtrlCopy (Var := Var) v negCtrl ctrl rSrc rDst rMask hcs hcm hsm hmd).count
      PrimitiveGate.TOFF = 0 := by
  unfold triCtrlCopy
  cases negCtrl <;> simp [count_TOFF_andMaskSub,
    count_cnotCopyCirc _ _ _ PrimitiveGate.TOFF (by simp), Circuit.X, Circuit.count_gate]

/-- Steps 5 & 6: load `rTemp = if rIs2 then N else 0`, add/sub into `rMu` & `rNu`, unload `rTemp`
(`≤ 8 * bS` `T`, `0` `TOFF`). -/
def triStep56 {Var : Type} {bS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIs2 : Wire n) (rMu rNu rTempB : QRegister bS n) (rAddAncB : QRegister (bS - 1) n)
    (hit : (QRegister.singleton rIs2).DisjointWires rTempB)
    (hmt : rMu.DisjointWires rTempB) (hnt : rNu.DisjointWires rTempB)
    (hta : rTempB.DisjointWires rAddAncB)
    (hma : rMu.DisjointWires rAddAncB) (hna : rNu.DisjointWires rAddAncB) : DynamicCircuit Var n :=
  if hbS : 0 < bS then
    let rT := regEqCast rTempB (by omega : bS = (bS - 1) + 1)
    let rM := regEqCast rMu (by omega : bS = (bS - 1) + 1)
    let rN := regEqCast rNu (by omega : bS = (bS - 1) + 1)
    have htm : rT.DisjointWires rM := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hmt.ne ⟨j.val, by omega⟩ ⟨i.val, by omega⟩).symm
    have htn : rT.DisjointWires rN := by
      rw [QRegister.disjoint_iff]; intro i j; exact (hnt.ne ⟨j.val, by omega⟩ ⟨i.val, by omega⟩).symm
    have hta' : rT.DisjointWires rAddAncB := by
      rw [QRegister.disjoint_iff]; intro i j; exact hta.ne ⟨i.val, by omega⟩ j
    have hma' : rM.DisjointWires rAddAncB := by
      rw [QRegister.disjoint_iff]; intro i j; exact hma.ne ⟨i.val, by omega⟩ j
    have hna' : rN.DisjointWires rAddAncB := by
      rw [QRegister.disjoint_iff]; intro i j; exact hna.ne ⟨i.val, by omega⟩ j
    let ld := DynamicCircuit.circuit (Var := Var) (loadConstIfCirc rIs2 N rTempB hit)
    if inv then
      .seq ld (.seq (gidneySub v (bS - 1) rT rN rAddAncB htn hta' hna')
        (.seq (gidneySub v (bS - 1) rT rM rAddAncB htm hta' hma') ld))
    else
      .seq ld (.seq (gidneyAdd v (bS - 1) rT rM rAddAncB htm hta' hma')
        (.seq (gidneyAdd v (bS - 1) rT rN rAddAncB htn hta' hna') ld))
  else .identity

theorem count_T_triStep56 {Var : Type} {bS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIs2 : Wire n) (rMu rNu rTempB : QRegister bS n) (rAddAncB : QRegister (bS - 1) n)
    (hit : (QRegister.singleton rIs2).DisjointWires rTempB)
    (hmt : rMu.DisjointWires rTempB) (hnt : rNu.DisjointWires rTempB)
    (hta : rTempB.DisjointWires rAddAncB)
    (hma : rMu.DisjointWires rAddAncB) (hna : rNu.DisjointWires rAddAncB) :
    (triStep56 (Var := Var) v N inv rIs2 rMu rNu rTempB rAddAncB hit hmt hnt hta hma hna).count
      PrimitiveGate.T ≤ 8 * bS := by
  unfold triStep56
  by_cases hbS : 0 < bS
  · simp only [hbS, ↓reduceDIte]
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count,
      count_loadConstIfCirc _ _ _ _ PrimitiveGate.T (by simp),
      count_T_gidneySub, count_T_gidneyAdd] <;> omega
  · simp only [hbS, ↓reduceDIte, DynamicCircuit.count]; exact Nat.zero_le _

theorem count_TOFF_triStep56 {Var : Type} {bS n : ℕ} (v : Var) (N : ℕ) (inv : Bool)
    (rIs2 : Wire n) (rMu rNu rTempB : QRegister bS n) (rAddAncB : QRegister (bS - 1) n)
    (hit : (QRegister.singleton rIs2).DisjointWires rTempB)
    (hmt : rMu.DisjointWires rTempB) (hnt : rNu.DisjointWires rTempB)
    (hta : rTempB.DisjointWires rAddAncB)
    (hma : rMu.DisjointWires rAddAncB) (hna : rNu.DisjointWires rAddAncB) :
    (triStep56 (Var := Var) v N inv rIs2 rMu rNu rTempB rAddAncB hit hmt hnt hta hma hna).count
      PrimitiveGate.TOFF = 0 := by
  unfold triStep56
  by_cases hbS : 0 < bS
  · simp only [hbS, ↓reduceDIte]
    cases inv <;> simp [count_loadConstIfCirc _ _ _ _ PrimitiveGate.TOFF (by simp),
      count_TOFF_gidneySub, count_TOFF_gidneyAdd]
  · simp [hbS]

/-- Step 7: pair symmetrization (`4 * bS + 8` `T`, `0` `TOFF`). -/
def triStep7 {Var : Type} {bS n : ℕ} (v : Var) (inv : Bool)
    (rMu rNu : QRegister bS n) (rIs2 rSigma rTau rSw ancAnd anc0 : Wire n)
    (h_is2_sw : rIs2 ≠ rSw) (h_is2_a : rIs2 ≠ ancAnd) (h_sw_a : rSw ≠ ancAnd) (h_a_a0 : ancAnd ≠ anc0)
    (h_m_n : rMu.DisjointWires rNu)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_n : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_m_a0 : rMu.DisjointWires (QRegister.singleton anc0))
    (h_n_a0 : rNu.DisjointWires (QRegister.singleton anc0))
    (h_a_sig : ancAnd ≠ rSigma) (h_a_tau : ancAnd ≠ rTau) (h_sig_tau : rSigma ≠ rTau)
    (h_sig_a0 : rSigma ≠ anc0) (h_tau_a0 : rTau ≠ anc0) : DynamicCircuit Var n :=
  let hcirc := DynamicCircuit.circuit (Var := Var)
    (Circuit.H rSigma ;;ᶜ Circuit.H rTau ;;ᶜ Circuit.H rSw)
  let csw := cswapRegDyn v ancAnd anc0 rMu rNu h_a_m h_a_n h_m_n h_a_a0 h_m_a0 h_n_a0
  let jsp := jonesCSWAP v ancAnd rSigma rTau anc0 h_a_sig h_a_tau h_sig_tau h_a_a0 h_sig_a0 h_tau_a0
  let br := andBracket v rIs2 rSw ancAnd h_is2_sw h_is2_a h_sw_a
    (if inv then .seq jsp csw else .seq csw jsp)
  if inv then .seq br hcirc else .seq hcirc br

theorem count_T_triStep7 {Var : Type} {bS n : ℕ} (v : Var) (inv : Bool)
    (rMu rNu : QRegister bS n) (rIs2 rSigma rTau rSw ancAnd anc0 : Wire n)
    (h_is2_sw : rIs2 ≠ rSw) (h_is2_a : rIs2 ≠ ancAnd) (h_sw_a : rSw ≠ ancAnd) (h_a_a0 : ancAnd ≠ anc0)
    (h_m_n : rMu.DisjointWires rNu)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_n : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_m_a0 : rMu.DisjointWires (QRegister.singleton anc0))
    (h_n_a0 : rNu.DisjointWires (QRegister.singleton anc0))
    (h_a_sig : ancAnd ≠ rSigma) (h_a_tau : ancAnd ≠ rTau) (h_sig_tau : rSigma ≠ rTau)
    (h_sig_a0 : rSigma ≠ anc0) (h_tau_a0 : rTau ≠ anc0) :
    (triStep7 (Var := Var) v inv rMu rNu rIs2 rSigma rTau rSw ancAnd anc0
      h_is2_sw h_is2_a h_sw_a h_a_a0 h_m_n h_a_m h_a_n h_m_a0 h_n_a0
      h_a_sig h_a_tau h_sig_tau h_sig_a0 h_tau_a0).count PrimitiveGate.T = 4 * bS + 8 := by
  unfold triStep7
  cases inv <;> simp [count_T_andBracket, count_T_cswapRegDyn, count_T_jonesCSWAP,
    Circuit.H, Circuit.count_gate] <;> omega

theorem count_TOFF_triStep7 {Var : Type} {bS n : ℕ} (v : Var) (inv : Bool)
    (rMu rNu : QRegister bS n) (rIs2 rSigma rTau rSw ancAnd anc0 : Wire n)
    (h_is2_sw : rIs2 ≠ rSw) (h_is2_a : rIs2 ≠ ancAnd) (h_sw_a : rSw ≠ ancAnd) (h_a_a0 : ancAnd ≠ anc0)
    (h_m_n : rMu.DisjointWires rNu)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_n : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_m_a0 : rMu.DisjointWires (QRegister.singleton anc0))
    (h_n_a0 : rNu.DisjointWires (QRegister.singleton anc0))
    (h_a_sig : ancAnd ≠ rSigma) (h_a_tau : ancAnd ≠ rTau) (h_sig_tau : rSigma ≠ rTau)
    (h_sig_a0 : rSigma ≠ anc0) (h_tau_a0 : rTau ≠ anc0) :
    (triStep7 (Var := Var) v inv rMu rNu rIs2 rSigma rTau rSw ancAnd anc0
      h_is2_sw h_is2_a h_sw_a h_a_a0 h_m_n h_a_m h_a_n h_m_a0 h_n_a0
      h_a_sig h_a_tau h_sig_tau h_sig_a0 h_tau_a0).count PrimitiveGate.TOFF = 0 := by
  unfold triStep7
  cases inv <;> simp [count_TOFF_andBracket, count_TOFF_cswapRegDyn, count_TOFF_jonesCSWAP,
    Circuit.H, Circuit.count_gate]

end QuantumComputation.THC
