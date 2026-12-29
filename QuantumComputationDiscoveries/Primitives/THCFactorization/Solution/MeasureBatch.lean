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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectSwapFull
public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.PhaseOracleDone

/-!
# Fast Modular `measureBatch` WP & `CleanSim.measureBatch_phaseFix_xor`

Clean, fast, zero-`sorry`, zero-`maxHeartbeats` proof of X-basis measurement-based uncomputation
with diagonal `{±1}` phase fixup for ANY permutation `π_full` whose trash output satisfies
`π_trash(γ, δ) = δ ⊕ fTrash(π_keep(γ, δ))` (residual syndrome `s(γ, δ) = δ`).
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit
open scoped Matrix

/-! ## Section 1: Small Matrix / Hermitian / Character Helpers -/

theorem herm_sum_coe {d : ℕ} : ∀ (ls : List (HermitianMat (Fin d) ℂ)),
    (ls.sum).1 = (ls.map Subtype.val).sum
  | [] => rfl
  | M :: Ms => by
    have h1 : ((M :: Ms).sum).1 = M.1 + (Ms.sum).1 := rfl
    have h2 : ((M :: Ms).map Subtype.val).sum = M.1 + (Ms.map Subtype.val).sum := rfl
    rw [h1, h2, herm_sum_coe Ms]

theorem herm_conj_sum {d : ℕ} (L R : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (ls : List (HermitianMat (Fin d) ℂ)),
      L * (ls.sum).1 * R = (ls.map fun M ↦ L * M.1 * R).sum
  | [] => by simp
  | M :: Ms => by
    have h1 : ((M :: Ms).sum).1 = M.1 + (Ms.sum).1 := rfl
    rw [h1, Matrix.mul_add, Matrix.add_mul, List.map_cons, List.sum_cons, herm_conj_sum L R Ms]

theorem dot_list_sum_mulVec {d : ℕ} (x y : Fin d → ℂ) :
    ∀ (ls : List (Matrix (Fin d) (Fin d) ℂ)),
      x ⬝ᵥ (ls.sum *ᵥ y) = (ls.map fun M ↦ x ⬝ᵥ (M *ᵥ y)).sum
  | [] => by simp
  | M :: Ms => by
    rw [List.sum_cons, Matrix.add_mulVec, dotProduct_add, List.map_cons, List.sum_cons,
      dot_list_sum_mulVec x y Ms]

theorem dot_conj_mulVec' {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ)
    (hxr : star x = x) :
    x ⬝ᵥ (Aᴴ *ᵥ (M *ᵥ (A *ᵥ y))) = star (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ y)) := by
  have hx : ∀ i, star (x i) = x i := fun i ↦ congrFun hxr i
  calc x ⬝ᵥ (Aᴴ *ᵥ (M *ᵥ (A *ᵥ y)))
      = ∑ i, x i * (∑ j, star (A j i) * (M *ᵥ (A *ᵥ y)) j) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply]
    _ = ∑ i, ∑ j, (star (A j i) * star (x i)) * (M *ᵥ (A *ᵥ y)) j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hx i]; ring
    _ = ∑ j, (∑ i, star (A j i) * star (x i)) * (M *ᵥ (A *ᵥ y)) j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
    _ = star (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ y)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']

theorem dot_symm_mulVec' {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hsym : ∀ i j, P i j = P j i) (x y : Fin d → ℂ) :
    x ⬝ᵥ (P *ᵥ y) = (P *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsym i j]; ring

theorem ket_dot_real' {n : ℕ} (γ : BitAssignment n) : star (ket γ) = ket γ := by
  funext i; simp only [ket, basisState, Pi.star_apply, Pi.single_apply]; split_ifs <;> simp

theorem herm_conj_mono' {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ)
    {M₁ M₂ : HermitianMat (Fin d) ℂ} (h : M₁ ≤ M₂) :
    M₁.conj K ≤ M₂.conj K :=
  HermitianMat.conj_mono' (M := K) h

theorem neg_one_pow_eq_iff_mod2 (a b : ℕ) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b ↔ a % 2 = b % 2 := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] <;> norm_num

theorem proj_mulVec_ket {m n : ℕ} (r : QRegister m n) (d : Fin (2 ^ m))
    (γ : BitAssignment n) :
    r.basisOutcomeProjector d *ᵥ ket γ =
      if (fun j : Fin m ↦ γ (r j)) = basisBits m d then ket γ else 0 := by
  let g : Fin (2 ^ n) := (basisBits n).symm γ
  have hket_g : ket γ = Pi.single g 1 := by simp [ket, basisState, g]
  rw [hket_g, QRegister.basisOutcomeProjector_mulVec_single]
  have hγg : basisBits n g = γ := (basisBits n).apply_symm_apply γ
  have hLHS : r.extractIndex g = (basisBits m).symm (fun j : Fin m ↦ γ (r j)) := by
    apply (basisBits m).injective; funext j; simp [QRegister.extractIndex, hγg]
  by_cases h : (fun j : Fin m ↦ γ (r j)) = basisBits m d
  · rw [if_pos h, if_pos (by rw [hLHS, h, Equiv.symm_apply_apply])]
  · rw [if_neg h, if_neg (fun he ↦ h (by
      have := congrArg (basisBits m) he; rwa [hLHS, Equiv.apply_symm_apply] at this))]

theorem proj_symm {m n : ℕ} (r : QRegister m n) (d : Fin (2 ^ m))
    (i j : Fin (2 ^ n)) : r.basisOutcomeProjector d i j = r.basisOutcomeProjector d j i := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

theorem blockDiag_le_self {m n : ℕ} (r : QRegister m n)
    (S : HermitianMat (Fin (2 ^ n)) ℂ) (hS_nn : 0 ≤ S)
    (hcross : ∀ d₁ d₂ : Fin (2 ^ m), d₁ ≠ d₂ →
      r.basisOutcomeProjector d₁ * S.1 * r.basisOutcomeProjector d₂ = 0) :
    S.conj (r.basisOutcomeProjector 0) ≤ S := by
  have hdecomp : S.1 = ∑ d : Fin (2 ^ m), r.basisOutcomeProjector d * S.1 * r.basisOutcomeProjector d := by
    calc S.1 = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * S.1 * 1 := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = (∑ d₁, r.basisOutcomeProjector d₁) * S.1 * (∑ d₂, r.basisOutcomeProjector d₂) := by
          rw [QRegister.sum_basisOutcomeProjector]
      _ = ∑ d₁ : Fin (2 ^ m), ∑ d₂ : Fin (2 ^ m),
            r.basisOutcomeProjector d₁ * S.1 * r.basisOutcomeProjector d₂ := by
          have h1 : (∑ d₁ : Fin (2 ^ m), r.basisOutcomeProjector d₁) * S.1 =
              ∑ d₁ : Fin (2 ^ m), r.basisOutcomeProjector d₁ * S.1 := Matrix.sum_mul ..
          rw [h1, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ ↦ Matrix.mul_sum ..
      _ = ∑ d : Fin (2 ^ m), r.basisOutcomeProjector d * S.1 * r.basisOutcomeProjector d := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.sum_eq_single d₁
            (fun d₂ _ hne ↦ hcross d₁ d₂ hne.symm)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hdiff : S - S.conj (r.basisOutcomeProjector 0) =
      ∑ d ∈ Finset.univ.erase (0 : Fin (2 ^ m)), S.conj (r.basisOutcomeProjector d) := by
    apply Subtype.ext
    have hL : (S - S.conj (r.basisOutcomeProjector 0)).1 =
        S.1 - r.basisOutcomeProjector 0 * S.1 * r.basisOutcomeProjector 0 := by
      have hsub : (S - S.conj (r.basisOutcomeProjector 0)).1 =
          S.1 - (S.conj (r.basisOutcomeProjector 0)).1 := rfl
      rw [hsub]
      change S.1 - r.basisOutcomeProjector 0 * S.1 * (r.basisOutcomeProjector 0)ᴴ = _
      rw [QRegister.basisOutcomeProjector_conjTranspose]
    have hR : (∑ d ∈ Finset.univ.erase (0 : Fin (2 ^ m)), S.conj (r.basisOutcomeProjector d)).1 =
        ∑ d ∈ Finset.univ.erase (0 : Fin (2 ^ m)),
          r.basisOutcomeProjector d * S.1 * r.basisOutcomeProjector d := by
      have hf : ∀ (s : Finset (Fin (2 ^ m))),
          (∑ d ∈ s, S.conj (r.basisOutcomeProjector d)).1 =
          ∑ d ∈ s, (S.conj (r.basisOutcomeProjector d)).1 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd : (S.conj (r.basisOutcomeProjector a) + ∑ d ∈ s, S.conj (r.basisOutcomeProjector d)).1 =
              (S.conj (r.basisOutcomeProjector a)).1 + (∑ d ∈ s, S.conj (r.basisOutcomeProjector d)).1 := rfl
          rw [hadd, ih]
      rw [hf]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      change r.basisOutcomeProjector d * S.1 * (r.basisOutcomeProjector d)ᴴ = _
      rw [QRegister.basisOutcomeProjector_conjTranspose]
    rw [hL, hR]
    conv_lhs => arg 1; rw [hdecomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 ^ m)))]
    exact add_sub_cancel_left _ _
  refine sub_nonneg.mp ?_
  rw [hdiff]
  refine Finset.sum_nonneg fun d _ ↦ HermitianMat.conj_nonneg' (r.basisOutcomeProjector d) hS_nn

/-! ## Section 2: `xResetKrausList` & `measureBatch` Exact WP -/

/-- Product of X-basis reset Kraus operators `K_{b_k}(q_k) * ... * K_{b_0}(q_0)`. -/
noncomputable def xResetKrausList {n : ℕ} : List (Wire n) → List Bool → Operator (2 ^ n)
  | [], _ => 1
  | q :: qs, b :: bs => xResetKrausList qs bs * xResetKraus q (if b then 1 else 0)
  | _ :: _, [] => 1

private theorem foldl_count_add {α : Type} (p : α → Bool) :
    ∀ (l : List α) (init : ℕ),
      l.foldl (fun acc x ↦ if p x then 1 + acc else acc) init =
      init + l.foldl (fun acc x ↦ if p x then 1 + acc else acc) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons]
    rw [foldl_count_add p xs, foldl_count_add p xs (if p x then 1 else 0)]
    split_ifs <;> omega

theorem xResetKrausList_mulVec_ket {n : ℕ} :
    ∀ (qs : List (Wire n)) (bs : List Bool) (_hlen : bs.length = qs.length)
      (_hnd : qs.Nodup) (β : BitAssignment n),
      xResetKrausList qs bs *ᵥ ket β =
        ((√(1 / 2 : ℝ) : ℂ) ^ qs.length *
          (-1 : ℂ) ^ ((qs.zip bs).foldl (fun acc p ↦ if p.2 && β p.1 == 1 then acc + 1 else acc) 0)) •
        ket (qs.foldl (fun γ q ↦ Function.update γ q 0) β)
  | [], [], _, _, β => by
    simp only [xResetKrausList, List.length_nil, pow_zero, List.zip_nil_left, List.foldl_nil,
      mul_one, one_smul]
    exact Matrix.one_mulVec (ket β)
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | q :: qs, b :: bs, hlen, hnd, β => by
    have hq_not : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hnd_qs : qs.Nodup := (List.nodup_cons.mp hnd).2
    have hlen' : bs.length = qs.length := by simpa using hlen
    unfold xResetKrausList
    rw [← Matrix.mulVec_mulVec, xResetKraus_mulVec_ket, Matrix.mulVec_smul,
      xResetKrausList_mulVec_ket qs bs hlen' hnd_qs (Function.update β q 0), smul_smul]
    have hfold_upd : ∀ (l : List (Wire n × Bool)) (init : ℕ),
        (∀ p ∈ l, p.1 ≠ q) →
        l.foldl (fun acc p ↦ if p.2 && Function.update β q 0 p.1 == 1 then acc + 1 else acc) init =
        l.foldl (fun acc p ↦ if p.2 && β p.1 == 1 then acc + 1 else acc) init := by
      intro l init hne; induction l generalizing init with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.foldl_cons, Function.update_of_ne (hne p List.mem_cons_self)]
        exact ih _ fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)
    have hne_zip : ∀ p ∈ qs.zip bs, p.1 ≠ q := fun p hp h ↦
      hq_not (h ▸ (List.of_mem_zip hp).1)
    have hbit_sign :
        (if (if b then (1 : Fin 2) else 0) = 1 ∧ β q = 1 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (if b && β q == 1 then 1 else 0) := by
      cases b <;> rcases bit_cases (β q) with h | h <;> simp [h]
    have hsc :
        ((√(1 / 2 : ℝ) : ℂ) * if (if b then (1 : Fin 2) else 0) = 1 ∧ β q = 1 then -1 else 1) *
          ((√(1 / 2 : ℝ) : ℂ) ^ qs.length *
            (-1 : ℂ) ^ ((qs.zip bs).foldl (fun acc p ↦ if p.2 && Function.update β q 0 p.1 == 1 then acc + 1 else acc) 0)) =
        (√(1 / 2 : ℝ) : ℂ) ^ (q :: qs).length *
          (-1 : ℂ) ^ (((q :: qs).zip (b :: bs)).foldl (fun acc p ↦ if p.2 && β p.1 == 1 then acc + 1 else acc) 0) := by
      have hcomm : (fun (acc : ℕ) (p : Wire n × Bool) ↦ if (p.2 && β p.1 == 1) = true then acc + 1 else acc) =
          (fun acc p ↦ if (p.2 && β p.1 == 1) = true then 1 + acc else acc) := by
        funext acc p; split_ifs <;> omega
      rw [hfold_upd _ _ hne_zip, hbit_sign, List.zip_cons_cons, List.foldl_cons,
        hcomm, List.length_cons, pow_succ]
      by_cases hc : b && β q == 1
      · simp only [hc, ↓reduceIte, add_zero, pow_one]
        rw [foldl_count_add (fun p : Wire n × Bool ↦ p.2 && β p.1 == 1) (qs.zip bs) 1, pow_add, pow_one]
        ring
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
        ring
    rw [hsc]; rfl

/-- Enumerate all `2 ^ k` boolean lists of length `k`. -/
def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem length_mem_allBoolLists : ∀ {k : ℕ} {bs : List Bool},
    bs ∈ allBoolLists k → bs.length = k
  | 0, bs, h => by simp [allBoolLists] at h; simp [h]
  | k + 1, bs, h => by
    simp only [allBoolLists, List.mem_append, List.mem_map] at h
    rcases h with ⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩ <;> simp [length_mem_allBoolLists hxs]

theorem list_sum_const_mul {α : Type} (c : ℂ) (f : α → ℂ) :
    ∀ (ls : List α), (ls.map fun x ↦ c * f x).sum = c * (ls.map f).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_sum_const_mul c f xs, mul_add]

theorem sum_allBoolLists_sign_orth : ∀ (t : ℕ) (d : Fin t → ZMod 2),
    ((allBoolLists t).map fun bs ↦
      (-1 : ℂ) ^ (∑ j : Fin t, if bs.getD j.val false && d j == 1 then 1 else 0)).sum =
    if d = 0 then (2 ^ t : ℂ) else 0
  | 0, d => by
    have hd : d = 0 := funext fun i ↦ Fin.elim0 i
    simp [allBoolLists, hd]
  | t + 1, d => by
    let dTail : Fin t → ZMod 2 := fun j ↦ d j.succ
    have hsplit : ∀ (b : Bool) (xs : List Bool),
        (∑ j : Fin (t + 1), if (b :: xs).getD j.val false && d j == 1 then 1 else 0) =
        (if b && d 0 == 1 then 1 else 0) +
        (∑ j : Fin t, if xs.getD j.val false && dTail j == 1 then 1 else 0) := fun b xs ↦ by
      rw [Fin.sum_univ_succ]; rfl
    have hF : ((allBoolLists t).map fun xs ↦
        (-1 : ℂ) ^ (∑ j : Fin (t + 1), if (false :: xs).getD j.val false && d j == 1 then 1 else 0)).sum =
      ((allBoolLists t).map fun xs ↦
        (-1 : ℂ) ^ (∑ j : Fin t, if xs.getD j.val false && dTail j == 1 then 1 else 0)).sum :=
      congrArg List.sum (List.map_congr_left fun xs _ ↦ by rw [hsplit false xs]; simp)
    have hT : ((allBoolLists t).map fun xs ↦
        (-1 : ℂ) ^ (∑ j : Fin (t + 1), if (true :: xs).getD j.val false && d j == 1 then 1 else 0)).sum =
      (-1 : ℂ) ^ (if d 0 == 1 then 1 else 0) *
      ((allBoolLists t).map fun xs ↦
        (-1 : ℂ) ^ (∑ j : Fin t, if xs.getD j.val false && dTail j == 1 then 1 else 0)).sum := by
      rw [← list_sum_const_mul]
      exact congrArg List.sum (List.map_congr_left fun xs _ ↦ by rw [hsplit true xs, pow_add]; simp)
    rw [show allBoolLists (t + 1) = (allBoolLists t).map (false :: ·) ++ (allBoolLists t).map (true :: ·) from rfl,
      List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [hF, hT, sum_allBoolLists_sign_orth t dTail]
    rcases bit_cases (d 0) with h0 | h1
    · have hiff : d = 0 ↔ dTail = 0 :=
        ⟨fun hd ↦ funext fun j ↦ congrFun hd j.succ,
         fun ht ↦ funext fun j ↦ Fin.cases h0 (fun k ↦ congrFun ht k) j⟩
      have hbeq : ((0 : ZMod 2) == (1 : ZMod 2)) = false := rfl
      rw [h0, hbeq]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
      by_cases ht : dTail = 0
      · rw [if_pos ht, if_pos (hiff.mpr ht), pow_succ]; ring
      · rw [if_neg ht, if_neg (mt hiff.mp ht), add_zero]
    · have hne : d ≠ 0 := fun hd ↦ by
        have := congrFun hd 0; rw [h1] at this; exact absurd this one_ne_zero
      have hbeq : ((1 : ZMod 2) == (1 : ZMod 2)) = true := rfl
      rw [h1, hbeq, if_pos rfl, pow_one, if_neg hne]
      by_cases ht : dTail = 0
      · rw [if_pos ht]; ring
      · rw [if_neg ht]; ring

theorem StoreIndep_measureBatch {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (Θ : CQAssertion (Store Var) (2 ^ n)) (hΘ : StoreIndep Θ) :
    ∀ (qs : List (Wire n)) (acc : List Bool) (cont : List Bool → DynamicCircuit Var n),
      (∀ m, m.length = acc.length + qs.length → StoreIndep (wp (cont m).compile Θ)) →
      StoreIndep (wp (measureBatch v qs acc cont).compile Θ)
  | [], acc, cont, hcont => hcont acc.reverse (by simp)
  | q :: qs, acc, cont, hcont => by
    have hf := StoreIndep_measureBatch v Θ hΘ qs (false :: acc) cont
      (fun m hm ↦ hcont m (by simp at hm ⊢; omega))
    have ht := StoreIndep_measureBatch v Θ hΘ qs (true :: acc) cont
      (fun m hm ↦ hcont m (by simp at hm ⊢; omega))
    intro σ τ; apply Subtype.ext
    have hL := wp_xMeasReset_apply v q
      (measureBatch v qs (true :: acc) cont) (measureBatch v qs (false :: acc) cont) Θ hΘ ht hf σ
    have hR := wp_xMeasReset_apply v q
      (measureBatch v qs (true :: acc) cont) (measureBatch v qs (false :: acc) cont) Θ hΘ ht hf τ
    change (wp (DynamicCircuit.seq (.circuit (Circuit.H q))
        (.seq (.measure v (QRegister.singleton q))
          (.qIf (fun ρ ↦ ρ v = 1)
            (.seq (.circuit (Circuit.X q)) (measureBatch v qs (true :: acc) cont))
            (measureBatch v qs (false :: acc) cont)))).compile Θ σ).1 =
      (wp (DynamicCircuit.seq (.circuit (Circuit.H q))
        (.seq (.measure v (QRegister.singleton q))
          (.qIf (fun ρ ↦ ρ v = 1)
            (.seq (.circuit (Circuit.X q)) (measureBatch v qs (true :: acc) cont))
            (measureBatch v qs (false :: acc) cont)))).compile Θ τ).1
    rw [hL, hR, congrArg Subtype.val (hf σ τ), congrArg Subtype.val (ht σ τ)]

theorem wp_measureBatch_apply {Var : Type} [DecidableEq Var] {n : ℕ} (v : Var)
    (Θ : CQAssertion (Store Var) (2 ^ n)) (hΘ : StoreIndep Θ) :
    ∀ (qs : List (Wire n)) (acc : List Bool) (cont : List Bool → DynamicCircuit Var n)
      (_hcont : ∀ m, m.length = acc.length + qs.length → StoreIndep (wp (cont m).compile Θ))
      (σ : Store Var),
      (wp (measureBatch v qs acc cont).compile Θ σ).1 =
        ((allBoolLists qs.length).map fun bs ↦
          (wp (cont (acc.reverse ++ bs)).compile Θ σ).1.conj (xResetKrausList qs bs)ᴴ).sum
  | [], acc, cont, _, σ => by simp [measureBatch, allBoolLists, xResetKrausList]
  | q :: qs, acc, cont, hcont, σ => by
    have hf := StoreIndep_measureBatch v Θ hΘ qs (false :: acc) cont
      (fun m hm ↦ hcont m (by simp at hm ⊢; omega))
    have ht := StoreIndep_measureBatch v Θ hΘ qs (true :: acc) cont
      (fun m hm ↦ hcont m (by simp at hm ⊢; omega))
    have hstep := wp_xMeasReset_apply v q
      (measureBatch v qs (true :: acc) cont) (measureBatch v qs (false :: acc) cont) Θ hΘ ht hf σ
    have ihF := wp_measureBatch_apply v Θ hΘ qs (false :: acc) cont
      (fun m hm ↦ hcont m (by simp at hm ⊢; omega)) σ
    have ihT := wp_measureBatch_apply v Θ hΘ qs (true :: acc) cont
      (fun m hm ↦ hcont m (by simp at hm ⊢; omega)) σ
    have hcs : ∀ (K : Operator (2 ^ n)) (ls : List (HermitianMat (Fin (2 ^ n)) ℂ)),
        ls.sum.conj K = (ls.map fun M ↦ M.conj K).sum := fun K ls ↦ by
      induction ls with
      | nil => simp
      | cons M Ms ih => simp [map_add, ih]
    change (wp (DynamicCircuit.seq (.circuit (Circuit.H q))
        (.seq (.measure v (QRegister.singleton q))
          (.qIf (fun ρ ↦ ρ v = 1)
            (.seq (.circuit (Circuit.X q)) (measureBatch v qs (true :: acc) cont))
            (measureBatch v qs (false :: acc) cont)))).compile Θ σ).1 = _
    rw [hstep, ihF, ihT, hcs, hcs]
    simp only [List.length_cons, allBoolLists, List.map_append, List.sum_append, List.map_map]
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun bs _ ↦ by
        simp only [Function.comp_apply, List.reverse_cons, List.append_assoc, List.singleton_append,
          xResetKrausList, ↓reduceIte, Bool.false_eq_true, HermitianMat.conj_conj,
          Matrix.conjTranspose_mul])
    · exact congrArg List.sum (List.map_congr_left fun bs _ ↦ by
        simp only [Function.comp_apply, List.reverse_cons, List.append_assoc, List.singleton_append,
          xResetKrausList, ↓reduceIte, HermitianMat.conj_conj, Matrix.conjTranspose_mul])

end QuantumComputation.THC
