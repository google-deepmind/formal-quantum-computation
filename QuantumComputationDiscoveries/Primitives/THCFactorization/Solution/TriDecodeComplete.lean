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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.TriDecodeExact

/-!
# Full Equivalence: `triDecodePerm` = `triDecode`

Proves `triDecodePerm_apply_zero`: for every `s < tri (2 ^ b)` with `s < 2 ^ nS`,
applying `triDecodePerm nS b hle` to `(s, 0)` yields `(μ, ν) = triDecode b s`!
-/

@[expose] public section

namespace QuantumComputation.THC

open QuantumComputation.Specs

private theorem bitsVal_testBit_zmod {w : ℕ} (f : Fin w → ZMod 2) (i : Fin w) :
    (bitsVal f).testBit i.val = decide ((f i).val = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← basisBits_val_eq_div_mod f i]

private theorem testBit_lt_pow' {x k m : ℕ} (h : x < 2 ^ k) (hkm : k ≤ m) :
    x.testBit m = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hkm))]
  simp

private theorem bitsVal_zero' (w : ℕ) : bitsVal (fun _ : Fin w ↦ (0 : ZMod 2)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro m
  by_cases hm : m < w
  · rw [bitsVal_testBit_zmod _ ⟨m, hm⟩]; simp
  · rw [testBit_lt_pow' (bitsVal_lt _) (by omega)]; simp

private theorem bitsVal_update_zero_to_one' {w : ℕ} (f : Fin w → ZMod 2) (i : Fin w)
    (hi : f i = 0) :
    bitsVal (Function.update f i 1) = bitsVal f + 2 ^ i.val := by
  have h1 : ∀ k : Fin w,
      (Function.update f i 1 k).val * 2 ^ k.val =
        (f k).val * 2 ^ k.val + if k = i then 2 ^ i.val else 0 := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [Function.update_self, hi, ZMod.val_one]
    · simp [Function.update_of_ne hk, hk]
  change ∑ k : Fin w, (Function.update f i 1 k).val * 2 ^ k.val =
    (∑ k : Fin w, (f k).val * 2 ^ k.val) + 2 ^ i.val
  simp_rw [h1, Finset.sum_add_distrib]
  simp

private theorem triPatch_nu_ext {nS b lo j : ℕ} (hj : j < b) (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2) (γ : BitAssignment (nS + b)) :
    (fun i : Fin b ↦ triPatch nS b lo j hle_nS val hlt fl γ (Fin.natAdd nS i)) =
      Function.update (fun i : Fin b ↦ γ (Fin.natAdd nS i)) ⟨j, hj⟩ fl := by
  funext i; unfold triPatch
  have h1 : ¬((Fin.natAdd nS i).val < lo) := by simp [Fin.val_natAdd]; omega
  have h2 : ¬((Fin.natAdd nS i).val < nS) := by simp [Fin.val_natAdd]
  by_cases hi : i.val = j
  · have hif : i = ⟨j, hj⟩ := Fin.ext hi; subst hif
    simp [show ¬(nS + j < lo) by omega, show ¬(nS + j < nS) by omega]
  · have hne : ¬((Fin.natAdd nS i).val = nS + j) := by simp [Fin.val_natAdd, hi]
    have hif : i ≠ ⟨j, hj⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [Fin.val_natAdd, show ¬(nS + i.val < lo) by omega, hi, hif]

private theorem triPatch_rem_div_ext {nS b lo j : ℕ} (hle_nS : lo < nS)
    (val : ℕ) (hlt : val < 2 ^ (nS - lo)) (fl : ZMod 2) (γ : BitAssignment (nS + b)) :
    bitsVal (fun i : Fin nS ↦ triPatch nS b lo j hle_nS val hlt fl γ (Fin.castAdd b i)) / 2 ^ lo =
      val := by
  let g := triPatch nS b lo j hle_nS val hlt fl γ
  have hdiv_lt : bitsVal (fun i : Fin nS ↦ g (Fin.castAdd b i)) / 2 ^ lo < 2 ^ (nS - lo) := by
    have hrem := bitsVal_lt (fun i : Fin nS ↦ g (Fin.castAdd b i))
    have hpow : 2 ^ nS = 2 ^ lo * 2 ^ (nS - lo) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hrem; exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
  apply Nat.eq_of_testBit_eq; intro m
  by_cases hm : m < nS - lo
  · rw [Nat.testBit_div_two_pow, Nat.add_comm m lo,
      bitsVal_testBit_zmod (fun i : Fin nS ↦ g (Fin.castAdd b i)) ⟨lo + m, by omega⟩]
    have hgm : g (Fin.castAdd b ⟨lo + m, by omega⟩) =
        basisBits (nS - lo) ⟨val, hlt⟩ ⟨m, hm⟩ := by
      dsimp only [g, triPatch]
      have h1 : ¬(lo + m < lo) := by omega
      have h2 : lo + m < nS := by omega
      simp only [Fin.val_castAdd, h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hgm, basisBits_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
    have hmod_val : (val / 2 ^ m % 2 : ℕ) < 2 := Nat.mod_lt _ (by decide)
    simp [Nat.cast_eq_one, hmod_val]
  · rw [testBit_lt_pow' hdiv_lt (by omega), testBit_lt_pow' hlt (by omega)]

/-- One bit-step of `triStepPerm` matches `triStep` **exactly** when bits `≤ j` of `ν` are `0`. -/
theorem triStepPerm_apply_step (nS b j : ℕ) (hj : j < b) (hle_nS : triLowZero j < nS)
    (γ : BitAssignment (nS + b))
    (hlow : ∀ k : Fin b, k.val < j + 1 → γ (Fin.natAdd nS k) = 0)
    (hfit : bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) * 2 ^ j + triConst j < 2 ^ nS) :
    let rem := bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i))
    let ν := bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i))
    let γ' := triStepPerm nS b j hj hle_nS γ
    let dFull := ν * 2 ^ j + triConst j
    bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)) =
      (if dFull ≤ rem then rem - dFull else rem) ∧
    bitsVal (fun i : Fin b ↦ γ' (Fin.natAdd nS i)) =
      (if dFull ≤ rem then ν + 2 ^ j else ν) ∧
    (∀ k : Fin b, k.val < j → γ' (Fin.natAdd nS k) = 0) := by
  intro rem ν γ' dFull
  set lo := triLowZero j
  set nEff := nS - lo
  set νBits : Fin b → ZMod 2 := fun i ↦ γ (Fin.natAdd nS i)
  have hd_mul : 2 ^ lo * triDeltaHi nS b j νBits = dFull :=
    triDeltaHi_mul_eq nS b j νBits hlow hfit
  have hfl0 : γ (Fin.natAdd nS ⟨j, hj⟩) = 0 := hlow ⟨j, hj⟩ (Nat.lt_succ_self j)
  have hcmp : (rem / 2 ^ lo < triDeltaHi nS b j νBits) ↔ rem < dFull := by
    rw [← hd_mul, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ lo), mul_comm]
  have hfl_eq : (γ (Fin.natAdd nS ⟨j, hj⟩) +
      if rem / 2 ^ lo < triDeltaHi nS b j νBits then (0 : ZMod 2) else 1) =
      if dFull ≤ rem then 1 else 0 := by
    rw [hfl0, zero_add]
    by_cases hle : dFull ≤ rem
    · rw [ite_eq_right (mt hcmp.mp (not_lt.mpr hle)), ite_eq_left hle]
    · rw [ite_eq_left (hcmp.mpr (lt_of_not_ge hle)), ite_eq_right hle]
  have hrem_lt : rem < 2 ^ nS := bitsVal_lt _
  have hremHi_lt : rem / 2 ^ lo < 2 ^ nEff := by
    have hpow : 2 ^ nS = 2 ^ lo * 2 ^ nEff := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hrem_lt; exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
  have hd_lt : triDeltaHi nS b j νBits < 2 ^ nEff := by
    have hpow : 2 ^ nS = 2 ^ lo * 2 ^ nEff := by rw [← pow_add]; congr 1; omega
    have hlt_mul : 2 ^ lo * triDeltaHi nS b j νBits < 2 ^ lo * 2 ^ nEff := by
      rw [hd_mul, ← hpow]; exact hfit
    exact lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
  have hnu_vec := triPatch_nu_ext hj hle_nS
    (if (γ (Fin.natAdd nS ⟨j, hj⟩) + if rem / 2 ^ lo < triDeltaHi nS b j νBits then (0 : ZMod 2) else 1) = 1
      then (rem / 2 ^ lo + (2 ^ nEff - triDeltaHi nS b j νBits)) % 2 ^ nEff
      else rem / 2 ^ lo)
    (by
      by_cases h1 : (γ (Fin.natAdd nS ⟨j, hj⟩) +
          if rem / 2 ^ lo < triDeltaHi nS b j νBits then (0 : ZMod 2) else 1) = 1
      · rw [ite_eq_left h1]; exact Nat.mod_lt _ (by positivity)
      · rw [ite_eq_right h1]; exact hremHi_lt)
    (γ (Fin.natAdd nS ⟨j, hj⟩) + if rem / 2 ^ lo < triDeltaHi nS b j νBits then 0 else 1) γ
  have hν_eq : bitsVal (fun i : Fin b ↦ γ' (Fin.natAdd nS i)) =
      if dFull ≤ rem then ν + 2 ^ j else ν := by
    change bitsVal (fun i : Fin b ↦ triPatch nS b lo j hle_nS _ _ _ γ (Fin.natAdd nS i)) = _
    rw [triPatch_nu_ext, hfl_eq]
    split_ifs with hle
    · exact bitsVal_update_zero_to_one' νBits ⟨j, hj⟩ hfl0
    · rw [Function.update_eq_self_iff.mpr hfl0.symm]
  have hrem_eq : bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)) =
      if dFull ≤ rem then rem - dFull else rem := by
    change bitsVal (fun i : Fin nS ↦ triPatch nS b lo j hle_nS _ _ _ γ (Fin.castAdd b i)) = _
    have hlo_eq : bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)) % 2 ^ lo = rem % 2 ^ lo := by
      have hlo_bit : ∀ i : Fin nS, i.val < lo → γ' (Fin.castAdd b i) = γ (Fin.castAdd b i) := by
        intro i hi
        change triPatch nS b lo j hle_nS _ _ _ γ (Fin.castAdd b i) = γ (Fin.castAdd b i)
        unfold triPatch; simp [Fin.val_castAdd, hi]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hk : k < lo
      · have hkb : k < nS := by omega
        simp only [hk, decide_true, Bool.true_and]
        rw [bitsVal_testBit_zmod _ ⟨k, hkb⟩, bitsVal_testBit_zmod _ ⟨k, hkb⟩,
          hlo_bit ⟨k, hkb⟩ hk]
      · simp [hk]
    have hhi_eq : bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)) / 2 ^ lo =
        if dFull ≤ rem then rem / 2 ^ lo - triDeltaHi nS b j νBits else rem / 2 ^ lo := by
      have hdiv := triPatch_rem_div_ext (j := j) hle_nS
        (if (γ (Fin.natAdd nS ⟨j, hj⟩) + if rem / 2 ^ lo < triDeltaHi nS b j νBits then (0 : ZMod 2) else 1) = 1
          then (rem / 2 ^ lo + (2 ^ nEff - triDeltaHi nS b j νBits)) % 2 ^ nEff
          else rem / 2 ^ lo)
        (by
          by_cases h1 : (γ (Fin.natAdd nS ⟨j, hj⟩) +
              if rem / 2 ^ lo < triDeltaHi nS b j νBits then (0 : ZMod 2) else 1) = 1
          · rw [ite_eq_left h1]; exact Nat.mod_lt _ (by positivity)
          · rw [ite_eq_right h1]; exact hremHi_lt)
        (γ (Fin.natAdd nS ⟨j, hj⟩) + if rem / 2 ^ lo < triDeltaHi nS b j νBits then 0 else 1) γ
      rw [show bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)) / 2 ^ lo = _ from hdiv, hfl_eq]
      by_cases hle : dFull ≤ rem
      · simp only [hle, ↓reduceIte]
        have hdle : triDeltaHi nS b j νBits ≤ rem / 2 ^ lo := by
          by_contra hlt; push Not at hlt; exact not_lt.mpr hle (hcmp.mp hlt)
        rw [show rem / 2 ^ lo + (2 ^ nEff - triDeltaHi nS b j νBits) =
              (rem / 2 ^ lo - triDeltaHi nS b j νBits) + 1 * 2 ^ nEff by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hle, ↓reduceIte, zero_ne_one]
    have hdm := Nat.div_add_mod (bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i))) (2 ^ lo)
    rw [hhi_eq, hlo_eq] at hdm
    have hrem_eq' : bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)) =
        if dFull ≤ rem then rem - dFull else rem := by
      have hdm_r := Nat.div_add_mod rem (2 ^ lo)
      by_cases hle : dFull ≤ rem
      · rw [ite_eq_left hle] at hdm ⊢
        have hdle : triDeltaHi nS b j νBits ≤ rem / 2 ^ lo := by
          by_contra hlt; push Not at hlt; exact not_lt.mpr hle (hcmp.mp hlt)
        have hmul_sub : 2 ^ lo * (rem / 2 ^ lo - triDeltaHi nS b j νBits) =
            2 ^ lo * (rem / 2 ^ lo) - dFull := by
          rw [Nat.mul_sub, hd_mul]
        have hle_mul : dFull ≤ 2 ^ lo * (rem / 2 ^ lo) := by
          rw [← hd_mul]; exact Nat.mul_le_mul_left _ hdle
        rw [← hdm, hmul_sub]
        have hrem_split : rem = 2 ^ lo * (rem / 2 ^ lo) + rem % 2 ^ lo := hdm_r.symm
        calc 2 ^ lo * (rem / 2 ^ lo) - dFull + rem % 2 ^ lo
            = 2 ^ lo * (rem / 2 ^ lo) + rem % 2 ^ lo - dFull := (Nat.sub_add_comm hle_mul).symm
          _ = rem - dFull := by rw [← hrem_split]
      · rw [ite_eq_right hle] at hdm ⊢
        rw [← hdm, hdm_r]
    exact hrem_eq'
  have hlow' : ∀ k : Fin b, k.val < j → γ' (Fin.natAdd nS k) = 0 := by
    intro k hk
    have hne : k ≠ ⟨j, hj⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hpatch := congrFun hnu_vec k
    rw [Function.update_of_ne hne] at hpatch
    exact hpatch.trans (hlow k (by omega))
  exact ⟨hrem_eq, hν_eq, hlow'⟩

/-- Complete MSB-down induction: `triDecodePerm nS b hle` agrees **exactly** with `triDecodeAux`. -/
theorem triDecodePerm_fold_eq_aux (nS b : ℕ) (hle : ∀ j, j < b → triLowZero j < nS) :
    ∀ (m : ℕ) (hm : m ≤ b) (γ : BitAssignment (nS + b)),
      (∀ k : Fin b, k.val < m → γ (Fin.natAdd nS k) = 0) →
      (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ m) * 2 ^ m ≤ 2 ^ (nS + 1) →
      let p := ((List.finRange m).reverse.map fun j : Fin m ↦
        triStepPerm nS b j.val (lt_of_lt_of_le j.isLt hm)
          (hle j.val (lt_of_lt_of_le j.isLt hm))).foldr (fun q acc ↦ acc * q) 1
      let γ' := p γ
      (bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)),
       bitsVal (fun i : Fin b ↦ γ' (Fin.natAdd nS i))) =
      triDecodeAux m
        (bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i)),
         bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)))
  | 0, _, γ, _, _ => by
    simp [triDecodeAux]
  | m + 1, hm, γ, hlow, hfit => by
    have hrev : (List.finRange (m + 1)).reverse =
        Fin.last m :: (List.finRange m).reverse.map Fin.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_reverse]
    simp only [hrev, List.map_cons, List.foldr_cons, List.map_map, Equiv.Perm.mul_apply,
      Fin.val_last]
    have hfit_j : bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) * 2 ^ m + triConst m < 2 ^ nS := by
      have h1 := two_mul_triConst m
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have h3 : (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ (m + 1)) * 2 ^ (m + 1) =
          2 * (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) * 2 ^ m) + 4 * 2 ^ (2 * m) := by
        rw [h2, show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add, two_mul]]; ring
      have h4 : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 0 < 2 ^ (2 * m) := by positivity
      have h6 : 2 ^ (nS + 1) = 2 * 2 ^ nS := by rw [pow_succ, mul_comm]
      omega
    have hstep := triStepPerm_apply_step nS b m (by omega) (hle m (by omega)) γ hlow hfit_j
    set γ₁ := triStepPerm nS b m (by omega) (hle m (by omega)) γ
    have hfit₁ : (bitsVal (fun i : Fin b ↦ γ₁ (Fin.natAdd nS i)) + 2 ^ m) * 2 ^ m ≤
        2 ^ (nS + 1) := by
      rw [hstep.2.1]
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have hp : 0 ≤ 2 ^ m := Nat.zero_le _
      have hnu : 0 ≤ bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) := Nat.zero_le _
      split_ifs
      · calc (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ m + 2 ^ m) * 2 ^ m
            = (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ (m + 1)) * 2 ^ m := by
                rw [h2]; ring
          _ ≤ (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ (m + 1)) * 2 ^ (m + 1) := by
                apply Nat.mul_le_mul_left; rw [h2]; omega
          _ ≤ 2 ^ (nS + 1) := hfit
      · calc (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ m) * 2 ^ m
            ≤ (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ (m + 1)) * 2 ^ (m + 1) := by
                apply Nat.mul_le_mul
                · rw [h2]; omega
                · rw [h2]; omega
          _ ≤ 2 ^ (nS + 1) := hfit
    have ih := triDecodePerm_fold_eq_aux nS b hle m (by omega) γ₁ hstep.2.2 hfit₁
    have hfold_eq :
        ((List.finRange m).reverse.map
          (((fun j : Fin (m + 1) ↦ triStepPerm nS b j.val (lt_of_lt_of_le j.isLt hm)
            (hle j.val (lt_of_lt_of_le j.isLt hm))) ∘ Fin.castSucc))).foldr (fun q acc ↦ acc * q) 1 =
        ((List.finRange m).reverse.map fun j : Fin m ↦
          triStepPerm nS b j.val (lt_of_lt_of_le j.isLt (by omega))
            (hle j.val (lt_of_lt_of_le j.isLt (by omega)))).foldr (fun q acc ↦ acc * q) 1 := by
      rfl
    rw [hfold_eq]
    have hstep_eq := ih
    dsimp only at hstep_eq
    rw [hstep_eq, hstep.1, hstep.2.1]
    simp only [triDecodeAux, triStep]
    split_ifs <;> rfl

/-- Exact correctness of `triDecodePerm` on any clean input `(s, 0)` with `tri (2 ^ b) ≤ 2 ^ nS`. -/
theorem triDecodePerm_apply_zero (nS b : ℕ) (hle : ∀ j, j < b → triLowZero j < nS)
    (hcap : tri (2 ^ b) ≤ 2 ^ nS)
    (γ : BitAssignment (nS + b))
    (hzero : ∀ k : Fin b, γ (Fin.natAdd nS k) = 0) :
    let γ' := triDecodePerm nS b hle γ
    (bitsVal (fun i : Fin nS ↦ γ' (Fin.castAdd b i)),
     bitsVal (fun i : Fin b ↦ γ' (Fin.natAdd nS i))) =
    triDecode b (bitsVal (fun i : Fin nS ↦ γ (Fin.castAdd b i))) := by
  have hν0 : bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) = 0 := by
    have : (fun i : Fin b ↦ γ (Fin.natAdd nS i)) = fun _ ↦ 0 := funext hzero
    rw [this]; exact bitsVal_zero' b
  have hfit : (bitsVal (fun i : Fin b ↦ γ (Fin.natAdd nS i)) + 2 ^ b) * 2 ^ b ≤ 2 ^ (nS + 1) := by
    rw [hν0, zero_add]
    have h1 := two_mul_tri (2 ^ b)
    have h2 : 2 ^ (nS + 1) = 2 * 2 ^ nS := by rw [pow_succ, mul_comm]
    calc 2 ^ b * 2 ^ b ≤ 2 ^ b * (2 ^ b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = 2 * tri (2 ^ b) := h1.symm
      _ ≤ 2 * 2 ^ nS := Nat.mul_le_mul_left 2 hcap
      _ = 2 ^ (nS + 1) := h2.symm
  have h := triDecodePerm_fold_eq_aux nS b hle b le_rfl γ (fun k _ ↦ hzero k) hfit
  rw [hν0] at h
  exact h

end QuantumComputation.THC
