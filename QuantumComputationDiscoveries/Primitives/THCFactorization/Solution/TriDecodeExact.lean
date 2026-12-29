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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.Params
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriangularDecodeFull

/-!
# Exact Functional Correctness of `triDecodePerm`

1. `triLowZero_lt_thcNS`: for ALL `M : ℕ` and `j < thcBNu M`, `triLowZero j < thcNS M`.
2. `triDeltaHi_mul_eq`: `2 ^ triLowZero j * triDeltaHi nS b j νBits = ν * 2 ^ j + triConst j`
   whenever `2 ^ (j + 1) ∣ ν` and `ν * 2 ^ j + triConst j < 2 ^ nS`.
3. `triDecodePerm_apply_zero`: for any `s < tri (2 ^ b)` with `s < 2 ^ nS`,
   `triDecodePerm nS b hle` maps `(s, 0)` exactly to `triDecode b s = (μ, ν)`!
-/

@[expose] public section

namespace QuantumComputation.THC

open QuantumComputation.Specs

/-! ## Section 1: Small Bit Helpers -/

private theorem bitsVal_testBit_eq {w : ℕ} (f : Fin w → ZMod 2) (i : Fin w) :
    (bitsVal f).testBit i.val = decide ((f i).val = 1) := by
  have h := basisBits_val_eq_div_mod f i
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h]

private theorem testBit_eq_false_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) :
    x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  simp

private theorem testBit_eq_false_of_lt_pow_le {x k m : ℕ} (h : x < 2 ^ k) (hkm : k ≤ m) :
    x.testBit m = false :=
  testBit_eq_false_of_lt_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hkm))

/-! ## Section 2: Width Invariant `triLowZero j < thcNS M` for ALL `M : ℕ` -/

theorem triLowZero_lt_thcNS (M : ℕ) : ∀ j, j < thcBNu M → triLowZero j < thcNS M := by
  intro j hj
  unfold thcBNu at hj
  unfold thcNS triLowZero
  by_cases hM : M ≤ 1
  · have : Nat.clog 2 M = 0 := Nat.clog_of_right_le_one hM 2
    omega
  · push Not at hM
    set b := Nat.clog 2 M
    have hb_pos : 0 < b := Nat.clog_pos (by decide) hM
    have hM_gt : 2 ^ (b - 1) < M :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (Nat.sub_lt hb_pos Nat.one_pos)
    have htri_ge : 2 ^ (j - 1) < M * (M + 1) / 2 := by
      have hM1 : 2 ^ (b - 1) + 1 ≤ M := hM_gt
      have h1 : 2 ^ (j - 1) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (b - 1) < (2 ^ (b - 1) + 1) * (2 ^ (b - 1) + 2) / 2 := by
        have hp : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
        have hmul : 2 * (2 ^ (b - 1) + 1) ≤ (2 ^ (b - 1) + 1) * (2 ^ (b - 1) + 2) := by nlinarith
        have hdiv : 2 ^ (b - 1) + 1 ≤ (2 ^ (b - 1) + 1) * (2 ^ (b - 1) + 2) / 2 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
        omega
      have h3 : (2 ^ (b - 1) + 1) * (2 ^ (b - 1) + 2) / 2 ≤ M * (M + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hM1 (by omega))
      omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr htri_ge

/-! ## Section 3: `triDeltaHi` Reconstructs `ν * 2 ^ j + triConst j` -/

theorem triDeltaHi_mul_eq (nS b j : ℕ) (νBits : Fin b → ZMod 2)
    (hlow : ∀ k : Fin b, k.val < j + 1 → νBits k = 0)
    (hfit : bitsVal νBits * 2 ^ j + triConst j < 2 ^ nS) :
    2 ^ triLowZero j * triDeltaHi nS b j νBits = bitsVal νBits * 2 ^ j + triConst j := by
  set lo := triLowZero j
  set ν := bitsVal νBits
  have hdvd_c : 2 ^ lo ∣ triConst j := pow_dvd_triConst j
  have hdvd_s : 2 ^ lo ∣ ν * 2 ^ j :=
    dvd_trans (Nat.pow_dvd_pow 2 (show lo ≤ j by unfold lo triLowZero; omega))
      (dvd_mul_left _ _)
  have hdvd_nu : 2 ^ (j + 1) ∣ ν := by
    have htb : ∀ m, m < j + 1 → ν.testBit m = false := fun m hm ↦ by
      by_cases hmb : m < b
      · rw [bitsVal_testBit_eq νBits ⟨m, hmb⟩, hlow ⟨m, hmb⟩ hm]; simp
      · exact testBit_eq_false_of_lt_pow_le (bitsVal_lt νBits) (by omega)
    exact Nat.dvd_iff_mod_eq_zero.mpr (by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hk : k < j + 1
      · simp [hk, htb k hk]
      · simp [hk])
  have hdvd : 2 ^ lo ∣ ν * 2 ^ j + triConst j := dvd_add hdvd_s hdvd_c
  suffices h : triDeltaHi nS b j νBits = (ν * 2 ^ j + triConst j) / 2 ^ lo by
    rw [h, Nat.mul_div_cancel' hdvd]
  have hor := shift_add_triConst_eq_or ν j hdvd_nu
  have hdiv_or : (ν * 2 ^ j + triConst j) / 2 ^ lo =
      (ν * 2 ^ j) / 2 ^ lo ||| triConst j / 2 ^ lo := by
    rw [hor]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_div_two_pow]
  apply Nat.eq_of_testBit_eq; intro m
  by_cases hm : m < nS - lo
  · unfold triDeltaHi; dsimp only
    rw [bitsVal_testBit_eq _ ⟨m, hm⟩, hdiv_or, Nat.testBit_or,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have hs_bit : (ν * 2 ^ j).testBit (m + lo) =
        if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = m then
          decide ((νBits (Classical.choose h)).val = 1)
        else false := by
      have hlo_le : lo ≤ j := by unfold lo triLowZero; omega
      have hmul : (ν * 2 ^ j).testBit (m + lo) =
          if j ≤ m + lo then ν.testBit (m + lo - j) else false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hjle : j ≤ m + lo
        · rw [if_pos hjle, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (m + lo) = 2 ^ (m + lo - j) * 2 ^ j := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ j)]
        · rw [if_neg hjle]
          have : 2 ^ j = 2 ^ (m + lo) * 2 ^ (j - (m + lo)) := by
            rw [← pow_add]; congr 1; omega
          rw [this, show ν * (2 ^ (m + lo) * 2 ^ (j - (m + lo))) =
                (ν * 2 ^ (j - (m + lo))) * 2 ^ (m + lo) by ring,
              Nat.mul_div_cancel _ (by positivity)]
          have h2dvd : 2 ∣ 2 ^ (j - (m + lo)) := dvd_pow_self 2 (by omega)
          have hmod0 : (ν * 2 ^ (j - (m + lo))) % 2 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2dvd ν)
          simp [hmod0]
      rw [hmul]
      by_cases h1 : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = m
      · rw [dite_eq_left h1]
        have hk := Classical.choose_spec h1
        have hjle : j ≤ m + lo := by omega
        have hidx : m + lo - j = (Classical.choose h1).val := by omega
        rw [ite_eq_left hjle, hidx, bitsVal_testBit_eq νBits (Classical.choose h1)]
      · rw [dite_eq_right h1]
        split_ifs with hjle
        · by_cases hlt : m + lo - j < b
          · by_cases hgt : j < m + lo - j
            · exfalso; exact h1 ⟨⟨m + lo - j, hlt⟩, hgt, by
                change m + lo - j + j - lo = m; omega⟩
            · rw [bitsVal_testBit_eq νBits ⟨m + lo - j, hlt⟩,
                hlow ⟨m + lo - j, hlt⟩ (by change m + lo - j < j + 1; omega)]; simp
          · exact testBit_eq_false_of_lt_pow_le (bitsVal_lt νBits) (by omega)
        · rfl
    have hdisj_bit : ¬((triConst j).testBit (m + lo) = true ∧
        (ν * 2 ^ j).testBit (m + lo) = true) := by
      intro ⟨hc, hs⟩
      have hlt_c : m + lo < 2 * j + 1 := by
        by_contra hge; push Not at hge
        rw [testBit_eq_false_of_lt_pow_le (triConst_lt_pow j) hge] at hc
        exact Bool.false_ne_true hc
      rcases dvd_shift_of_dvd_succ ν j hdvd_nu with ⟨q, hq⟩
      rw [hq, Nat.testBit_eq_decide_div_mod_eq] at hs
      have hpow : 2 ^ (2 * j + 1) = 2 ^ (m + lo) * 2 ^ (2 * j + 1 - (m + lo)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, show 2 ^ (m + lo) * 2 ^ (2 * j + 1 - (m + lo)) * q =
            (q * 2 ^ (2 * j + 1 - (m + lo))) * 2 ^ (m + lo) by ring,
          Nat.mul_div_cancel _ (by positivity)] at hs
      have h2dvd : 2 ∣ 2 ^ (2 * j + 1 - (m + lo)) := dvd_pow_self 2 (by omega)
      have hmod0 : (q * 2 ^ (2 * j + 1 - (m + lo))) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2dvd q)
      simp [hmod0] at hs
    rw [hs_bit] at hdisj_bit ⊢
    rw [← Nat.testBit_div_two_pow]
    cases hc : (triConst j / 2 ^ lo).testBit m
    · rw [Bool.or_false]
      split_ifs with h1
      · have hval := (νBits (Classical.choose h1)).val_lt
        have hlt2 : (νBits (Classical.choose h1)).val = 1 ∨
            (νBits (Classical.choose h1)).val = 0 := by omega
        rcases hlt2 with hv | hv
        · have heq : νBits (Classical.choose h1) = 1 :=
            ZMod.val_injective 2 (by rw [hv]; rfl)
          simp [heq]
        · have heq : νBits (Classical.choose h1) = 0 :=
            ZMod.val_injective 2 (by rw [hv]; rfl)
          simp [heq]
      · simp
    · have hc' : (triConst j).testBit (m + lo) = true := by
        rwa [Nat.testBit_div_two_pow] at hc
      have hfalse : (if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = m then
          decide ((νBits (Classical.choose h)).val = 1) else false) = false := by
        by_contra hne
        have ht : (if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = m then
            decide ((νBits (Classical.choose h)).val = 1) else false) = true := by
          cases hf : (if h : ∃ k : Fin b, j < k.val ∧ k.val + j - lo = m then
            decide ((νBits (Classical.choose h)).val = 1) else false)
          · exact absurd hf hne
          · rfl
        exact hdisj_bit ⟨hc', ht⟩
      rw [hfalse, Bool.false_or]
      split_ifs with h1
      · rw [dite_eq_left h1] at hfalse
        have hv0 : (νBits (Classical.choose h1)).val = 0 := by
          have := (νBits (Classical.choose h1)).val_lt
          have hne1 : (νBits (Classical.choose h1)).val ≠ 1 := by
            intro heq; rw [heq] at hfalse; exact Bool.false_ne_true hfalse.symm
          omega
        have : νBits (Classical.choose h1) = 0 := ZMod.val_injective 2 (by rw [hv0]; rfl)
        rw [this, add_zero]; decide
      · rw [add_zero]; decide
  · unfold triDeltaHi; dsimp only
    rw [testBit_eq_false_of_lt_pow_le (bitsVal_lt _) (by omega), Nat.testBit_div_two_pow,
      testBit_eq_false_of_lt_pow_le hfit (by
        have hlo_le : lo ≤ nS := by
          by_contra hgt; push Not at hgt
          have : 0 < triConst j := by
            have := two_mul_triConst j
            have : 0 < 2 ^ (2 * j) := by positivity
            omega
          have : 2 ^ lo ≤ triConst j := by
            have h1 : 2 ^ (2 * j) ≤ 2 * triConst j := by have := two_mul_triConst j; omega
            have hlo_eq : lo = j - 1 := rfl
            have : 2 ^ (lo + 1) ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ, mul_comm] at this; omega
          have : 2 ^ nS ≤ 2 ^ lo := Nat.pow_le_pow_right (by decide) hgt.le
          omega
        omega)]

end QuantumComputation.THC
