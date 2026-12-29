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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.FermionSweep

/-!
# Zero-`sorry` Pure-Clifford Fermionic Deinterleave Network (`0` `T`, `0` `TOFF`)

Maps interleaved spin-orbital wires `[α_0, β_0, α_1, β_1, ..., α_{N-1}, β_{N-1}]`
to spin-blocked wires `[α_0, ..., α_{N-1}, β_0, ..., β_{N-1}]` using ONLY adjacent `fSWAP`s:
- `W * a_{2p} * Wᴴ = a_p`
- `W * a_{2p+1} * Wᴴ = a_{N+p}`
- Composing with `givensSweepUnitary` and `spinSwapCirc`:
  - `Wᴴ * V * Z_0 * Vᴴ * W = orbitalReflection N (givensLeaf b k) 0` (spin-up!)
  - `Wᴴ * S * V * Z_0 * Vᴴ * Sᴴ * W = orbitalReflection N (givensLeaf b k) 1` (spin-down!)
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Adjacent `fSWAP` Bubble Permuting Wire `dst + d` Left to `dst` -/

/-- Pure-Clifford sequence of `d` adjacent `fSWAP`s moving wire `dst + d` left down to `dst`. -/
def fBubbleLeft {k : ℕ} (dst : ℕ) : (d : ℕ) → dst + d < k → Circuit k
  | 0, _ => Circuit.identity
  | d + 1, hk =>
    let a : Fin k := ⟨dst + d, by omega⟩
    let b : Fin k := ⟨dst + d + 1, by omega⟩
    fSWAP a b (by intro heq; have h : dst + d = dst + d + 1 := congrArg Fin.val heq; omega) ;;ᶜ
      fBubbleLeft dst d (by omega)

theorem count_fBubbleLeft {k a : ℕ} (dst : ℕ) :
    ∀ (d : ℕ) (hk : dst + d < k) (g : PrimitiveGate a)
      (_hgH : ∀ q : Wire k, (Circuit.H q).count g = 0)
      (_hgC : ∀ (u v : Wire k) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0),
      (fBubbleLeft dst d hk).count g = 0
  | 0, _, _, _, _ => by simp [fBubbleLeft, Circuit.identity]
  | d + 1, hk, g, hgH, hgC => by
    simp [fBubbleLeft, count_fSWAP _ _ _ g hgH hgC, count_fBubbleLeft dst d (by omega) g hgH hgC]

/-- Exact Jordan–Wigner action of `fBubbleLeft dst d`:
- `m < dst` or `m > dst + d` → fixed (`a_m`)
- `m = dst + d` → `a_{dst}`
- `dst ≤ m < dst + d` → `a_{m + 1}`! -/
theorem fBubbleLeft_conj_jw {k : ℕ} (dst : ℕ) :
    ∀ (d : ℕ) (hk : dst + d < k) (m : Fin k),
      let W := (fBubbleLeft dst d hk).eval.1
      W * jwAnnihilate k m * Wᴴ =
        jwAnnihilate k
          (if h1 : m.val = dst + d then ⟨dst, by omega⟩
           else if h2 : dst ≤ m.val ∧ m.val < dst + d then ⟨m.val + 1, by omega⟩
           else m)
  | 0, hk, m => by
    have hidx : (if h1 : m.val = dst + 0 then (⟨dst, by omega⟩ : Fin k)
        else if h2 : dst ≤ m.val ∧ m.val < dst + 0 then ⟨m.val + 1, by omega⟩
        else m) = m := by
      by_cases hm : m.val = dst
      · rw [dif_pos (by omega)]; exact Fin.ext hm.symm
      · rw [dif_neg (by omega), dif_neg (by omega)]
    rw [hidx]
    change (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) * jwAnnihilate k m * 1ᴴ = _
    simp
  | d + 1, hk, m => by
    unfold fBubbleLeft
    have hjk : (dst + d) + 1 < k := by omega
    have hdk : dst + d < k := by omega
    set S := (fSWAP (⟨dst + d, hdk⟩ : Fin k) ⟨dst + d + 1, hjk⟩
      (by intro heq; have h : dst + d = dst + d + 1 := congrArg Fin.val heq; omega)).eval.1
    set B := (fBubbleLeft dst d hdk).eval.1
    have heval : (fSWAP (⟨dst + d, hdk⟩ : Fin k) ⟨dst + d + 1, hjk⟩
        (by intro heq; have h : dst + d = dst + d + 1 := congrArg Fin.val heq; omega) ;;ᶜ
        fBubbleLeft dst d hdk).eval.1 = B * S := by
      simp [Circuit.eval_seq, S, B]
    simp only [heval]
    have hconj : (B * S) * jwAnnihilate k m * (B * S)ᴴ = B * (S * jwAnnihilate k m * Sᴴ) * Bᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hconj]
    by_cases hmp : m.val = dst + (d + 1)
    · have hm_eq : m = ⟨dst + d + 1, hjk⟩ := Fin.ext (by omega)
      rw [hm_eq, fSWAP_conj_jw_right (dst + d) hjk,
        fBubbleLeft_conj_jw dst d (by omega) ⟨dst + d, by omega⟩]
      congr 1; apply Fin.ext; simp [show dst + d + 1 = dst + (d + 1) by omega]
    · by_cases hmj : m.val = dst + d
      · have hm_eq : m = ⟨dst + d, by omega⟩ := Fin.ext hmj
        rw [hm_eq, fSWAP_conj_jw_left (dst + d) hjk,
          fBubbleLeft_conj_jw dst d (by omega) ⟨dst + d + 1, hjk⟩]
        congr 1; apply Fin.ext
        rw [dif_neg (by show dst + d + 1 ≠ dst + d; omega),
          dif_neg (by show ¬(dst ≤ dst + d + 1 ∧ dst + d + 1 < dst + d); omega),
          dif_neg (by show dst + d ≠ dst + (d + 1); omega),
          dif_pos (by show dst ≤ dst + d ∧ dst + d < dst + (d + 1); omega)]
      · rw [fSWAP_conj_jw_other (dst + d) hjk m hmj (by omega),
          fBubbleLeft_conj_jw dst d (by omega) m]
        congr 1; apply Fin.ext
        by_cases hlt : dst ≤ m.val ∧ m.val < dst + d
        · simp [hmp, show m.val ≠ dst + d by omega, hlt,
            show dst ≤ m.val ∧ m.val < dst + (d + 1) by omega]
        · simp [hmp, show m.val ≠ dst + d by omega, hlt,
            show ¬(dst ≤ m.val ∧ m.val < dst + (d + 1)) by omega]

/-! ## Section 2: Complete Fermionic Deinterleave Network (`2 * p ↦ p`, `2 * p + 1 ↦ N + p`) -/

/-- Pure-Clifford deinterleave circuit on `2 * N` wires: step `t` bubbles wire `2 * t = t + t`
(spin-up orbital `t`) left into slot `t`, leaving all spin-down wires `0..t-1` shifted to
`t..2*t-1` in exact order! -/
def fDeinterleave (N : ℕ) : (t : ℕ) → t ≤ N → Circuit (2 * N)
  | 0, _ => Circuit.identity
  | t + 1, ht =>
    fDeinterleave N t (by omega) ;;ᶜ
      fBubbleLeft t t (by omega)

theorem count_fDeinterleave {N a : ℕ} (t : ℕ) (ht : t ≤ N) (g : PrimitiveGate a)
    (hgH : ∀ q : Wire (2 * N), (Circuit.H q).count g = 0)
    (hgC : ∀ (u v : Wire (2 * N)) (h : u ≠ v), (Circuit.CNOT u v h).count g = 0) :
    (fDeinterleave N t ht).count g = 0 := by
  induction t with
  | zero => simp [fDeinterleave, Circuit.identity]
  | succ t ih =>
    simp [fDeinterleave, ih (by omega), count_fBubbleLeft t t (by omega) g hgH hgC]

/-- Exact Jordan–Wigner action of `fDeinterleave N t` on every spin-orbital wire `m`:
- for `p < t`: `2 * p ↦ p`, `2 * p + 1 ↦ t + p`
- for `m ≥ 2 * t`: fixed! -/
theorem fDeinterleave_conj_jw (N : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ N) (m : Fin (2 * N)),
      let W := (fDeinterleave N t ht).eval.1
      W * jwAnnihilate (2 * N) m * Wᴴ =
        jwAnnihilate (2 * N)
          (if h : m.val < 2 * t then
            if m.val % 2 = 0 then ⟨m.val / 2, by omega⟩
            else ⟨t + m.val / 2, by omega⟩
           else m)
  | 0, _, m => by
    change (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) * jwAnnihilate (2 * N) m * 1ᴴ = _
    simp
  | t + 1, ht, m => by
    set D := (fDeinterleave N t (by omega)).eval.1
    set B := (fBubbleLeft (k := 2 * N) t t (by omega)).eval.1
    have heval : (fDeinterleave N (t + 1) ht).eval.1 = B * D := by
      simp [fDeinterleave, Circuit.eval_seq, D, B]
    simp only [heval]
    have hconj : (B * D) * jwAnnihilate (2 * N) m * (B * D)ᴴ =
        B * (D * jwAnnihilate (2 * N) m * Dᴴ) * Bᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have hih := fDeinterleave_conj_jw N t (by omega) m
    change D * jwAnnihilate (2 * N) m * Dᴴ = _ at hih
    rw [hconj, hih]
    dsimp only [B]
    rw [fBubbleLeft_conj_jw (k := 2 * N) t t (by omega)]
    congr 1; apply Fin.ext
    by_cases h1 : m.val < 2 * t
    · by_cases hev : m.val % 2 = 0
      · rw [dif_pos h1, if_pos hev, dif_neg (show ¬(m.val / 2 = t + t) by omega),
          dif_neg (show ¬(t ≤ m.val / 2 ∧ m.val / 2 < t + t) by omega),
          dif_pos (show m.val < 2 * (t + 1) by omega), if_pos hev]
      · rw [dif_pos h1, if_neg hev, dif_neg (show ¬(t + m.val / 2 = t + t) by omega),
          dif_pos (show t ≤ t + m.val / 2 ∧ t + m.val / 2 < t + t by omega),
          dif_pos (show m.val < 2 * (t + 1) by omega), if_neg hev]
        show t + m.val / 2 + 1 = t + 1 + m.val / 2; omega
    · by_cases h2 : m.val = 2 * t
      · rw [dif_neg h1, dif_pos (show m.val = t + t by omega),
          dif_pos (show m.val < 2 * (t + 1) by omega), if_pos (show m.val % 2 = 0 by omega)]
        show t = m.val / 2; omega
      · by_cases h3 : m.val = 2 * t + 1
        · rw [dif_neg h1, dif_neg (show ¬(m.val = t + t) by omega),
            dif_neg (show ¬(t ≤ m.val ∧ m.val < t + t) by omega),
            dif_pos (show m.val < 2 * (t + 1) by omega), if_neg (show ¬(m.val % 2 = 0) by omega)]
          show m.val = t + 1 + m.val / 2; omega
        · rw [dif_neg h1, dif_neg (show ¬(m.val = t + t) by omega),
            dif_neg (show ¬(t ≤ m.val ∧ m.val < t + t) by omega),
            dif_neg (show ¬(m.val < 2 * (t + 1)) by omega)]

/-- Exact spin-up orbital reflection theorem:
`Wᴴ · V · Z_0 · Vᴴ · W = orbitalReflection N (givensLeaf b k) 0`! -/
theorem deinterleaved_givensSweep_conj_Z0_up {N : ℕ} [NeZero N] (b : ℕ) (k : Fin N → ℤ) :
    let W := (fDeinterleave N N le_rfl).eval
    let α : ℕ → ℝ := fun q ↦ if h : q < N then 2 * (2 * π * k ⟨q, h⟩ / 2 ^ b) else 0
    let V := givensSweepUnitary (k := 2 * N) α (N - 1) (by have := NeZero.pos N; omega)
    let a0 := jwAnnihilate (2 * N) ⟨0, by have := NeZero.pos N; omega⟩
    (W.1ᴴ * V.1) * (1 - (2 : ℂ) • (a0ᴴ * a0)) * (W.1ᴴ * V.1)ᴴ =
      orbitalReflection N (givensLeaf b k) 0 := by
  intro W α V a0
  have hWW : W.1ᴴ * W.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using W.2.1
  have hWa : ∀ p : Fin N,
      W.1ᴴ * jwAnnihilate (2 * N) ⟨p.val, by omega⟩ * W.1 =
        jwAnnihilate (2 * N) (spinOrbital N p 0) := fun p ↦ by
    have h := fDeinterleave_conj_jw N N le_rfl (spinOrbital N p 0)
    have hsp : (spinOrbital N p 0).val = 2 * p.val := by simp [spinOrbital]
    have hidx : (if h' : (spinOrbital N p 0).val < 2 * N then
        if (spinOrbital N p 0).val % 2 = 0 then (⟨(spinOrbital N p 0).val / 2, by omega⟩ : Fin (2 * N))
        else ⟨N + (spinOrbital N p 0).val / 2, by omega⟩
      else spinOrbital N p 0) = ⟨p.val, by omega⟩ := by
      apply Fin.ext; simp [hsp, show 2 * p.val < 2 * N by have := p.is_lt; omega]
    rw [hidx] at h
    calc W.1ᴴ * jwAnnihilate (2 * N) ⟨p.val, by omega⟩ * W.1
        = W.1ᴴ * (W.1 * jwAnnihilate (2 * N) (spinOrbital N p 0) * W.1ᴴ) * W.1 := by rw [← h]
      _ = (W.1ᴴ * W.1) * jwAnnihilate (2 * N) (spinOrbital N p 0) * (W.1ᴴ * W.1) := by
            simp only [Matrix.mul_assoc]
      _ = jwAnnihilate (2 * N) (spinOrbital N p 0) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have hstep1 := givensSweep_conj_Z0_leaf b k
  change V.1 * (1 - (2 : ℂ) • (a0ᴴ * a0)) * V.1ᴴ = _ at hstep1
  have hconj : (W.1ᴴ * V.1) * (1 - (2 : ℂ) • (a0ᴴ * a0)) * (W.1ᴴ * V.1)ᴴ =
      W.1ᴴ * (V.1 * (1 - (2 : ℂ) • (a0ᴴ * a0)) * V.1ᴴ) * W.1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hconj, hstep1]
  set bLeaf := ∑ p : Fin N, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) ⟨p.val, by omega⟩
  set bUp := ∑ p : Fin N, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p 0)
  have hWb : W.1ᴴ * bLeaf * W.1 = bUp := by
    dsimp only [bLeaf, bUp]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hWa]
  have hWbh : W.1ᴴ * bLeafᴴ * W.1 = bUpᴴ := by
    rw [← hWb, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc W.1ᴴ * (1 - (2 : ℂ) • (bLeafᴴ * bLeaf)) * W.1
      = W.1ᴴ * W.1 - (2 : ℂ) • (W.1ᴴ * (bLeafᴴ * bLeaf) * W.1) := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 - (2 : ℂ) • ((W.1ᴴ * bLeafᴴ * W.1) * (W.1ᴴ * bLeaf * W.1)) := by
          rw [hWW]; congr 2
          calc W.1ᴴ * (bLeafᴴ * bLeaf) * W.1
              = W.1ᴴ * bLeafᴴ * 1 * bLeaf * W.1 := by simp only [Matrix.mul_assoc, Matrix.mul_one]
            _ = W.1ᴴ * bLeafᴴ * (W.1 * W.1ᴴ) * bLeaf * W.1 := by
                  rw [show W.1 * W.1ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using W.2.2]
            _ = (W.1ᴴ * bLeafᴴ * W.1) * (W.1ᴴ * bLeaf * W.1) := by simp only [Matrix.mul_assoc]
    _ = 1 - (2 : ℂ) • (bUpᴴ * bUp) := by rw [hWbh, hWb]
    _ = orbitalReflection N (givensLeaf b k) 0 := rfl

/-- Exact spin-down orbital reflection theorem:
`Wᴴ · S · V · Z_0 · Vᴴ · Sᴴ · W = orbitalReflection N (givensLeaf b k) 1`! -/
theorem deinterleaved_givensSweep_conj_Z0_down {N : ℕ} [NeZero N] (b : ℕ) (k : Fin N → ℤ) :
    let W := (fDeinterleave N N le_rfl).eval
    let S := (spinSwapCirc N N le_rfl).eval
    let α : ℕ → ℝ := fun q ↦ if h : q < N then 2 * (2 * π * k ⟨q, h⟩ / 2 ^ b) else 0
    let V := givensSweepUnitary (k := 2 * N) α (N - 1) (by have := NeZero.pos N; omega)
    let a0 := jwAnnihilate (2 * N) ⟨0, by have := NeZero.pos N; omega⟩
    (W.1ᴴ * S.1 * V.1) * (1 - (2 : ℂ) • (a0ᴴ * a0)) * (W.1ᴴ * S.1 * V.1)ᴴ =
      orbitalReflection N (givensLeaf b k) 1 := by
  intro W S α V a0
  have hWW : W.1ᴴ * W.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using W.2.1
  have hWa_dn : ∀ p : Fin N,
      W.1ᴴ * jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩ * W.1 =
        jwAnnihilate (2 * N) (spinOrbital N p 1) := fun p ↦ by
    have h := fDeinterleave_conj_jw N N le_rfl (spinOrbital N p 1)
    have hsp : (spinOrbital N p 1).val = 2 * p.val + 1 := by simp [spinOrbital]
    have hidx : (if h' : (spinOrbital N p 1).val < 2 * N then
        if (spinOrbital N p 1).val % 2 = 0 then (⟨(spinOrbital N p 1).val / 2, by omega⟩ : Fin (2 * N))
        else ⟨N + (spinOrbital N p 1).val / 2, by omega⟩
      else spinOrbital N p 1) = ⟨N + p.val, by omega⟩ := by
      apply Fin.ext; simp [hsp, show 2 * p.val + 1 < 2 * N by have := p.is_lt; omega]
      omega
    rw [hidx] at h
    calc W.1ᴴ * jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩ * W.1
        = W.1ᴴ * (W.1 * jwAnnihilate (2 * N) (spinOrbital N p 1) * W.1ᴴ) * W.1 := by rw [← h]
      _ = (W.1ᴴ * W.1) * jwAnnihilate (2 * N) (spinOrbital N p 1) * (W.1ᴴ * W.1) := by
            simp only [Matrix.mul_assoc]
      _ = jwAnnihilate (2 * N) (spinOrbital N p 1) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have hstep1 := givensSweep_conj_Z0_leaf b k
  change V.1 * (1 - (2 : ℂ) • (a0ᴴ * a0)) * V.1ᴴ = _ at hstep1
  have hconj : (W.1ᴴ * S.1 * V.1) * (1 - (2 : ℂ) • (a0ᴴ * a0)) * (W.1ᴴ * S.1 * V.1)ᴴ =
      W.1ᴴ * (S.1 * (V.1 * (1 - (2 : ℂ) • (a0ᴴ * a0)) * V.1ᴴ) * S.1ᴴ) * W.1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hconj, hstep1]
  set bLeaf := ∑ p : Fin N, (givensLeaf b k p : ℂ) • jwAnnihilate (2 * N) ⟨p.val, by omega⟩
  have hSS : S.1 * S.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using S.2.2
  have hS_pair : ∀ p q : Fin N,
      S.1 * ((jwAnnihilate (2 * N) ⟨p.val, by omega⟩)ᴴ *
        jwAnnihilate (2 * N) ⟨q.val, by omega⟩) * S.1ᴴ =
      (jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩)ᴴ *
        jwAnnihilate (2 * N) ⟨N + q.val, by omega⟩ := fun p q ↦ spinSwap_conj_jw_pair p q
  have hWS_pair : ∀ p q : Fin N,
      W.1ᴴ * (S.1 * ((jwAnnihilate (2 * N) ⟨p.val, by omega⟩)ᴴ *
        jwAnnihilate (2 * N) ⟨q.val, by omega⟩) * S.1ᴴ) * W.1 =
      (jwAnnihilate (2 * N) (spinOrbital N p 1))ᴴ *
        jwAnnihilate (2 * N) (spinOrbital N q 1) := fun p q ↦ by
    rw [hS_pair p q]
    have h1 := hWa_dn q
    have h2 : W.1ᴴ * (jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩)ᴴ * W.1 =
        (jwAnnihilate (2 * N) (spinOrbital N p 1))ᴴ := by
      rw [← hWa_dn p, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc W.1ᴴ * ((jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩)ᴴ *
            jwAnnihilate (2 * N) ⟨N + q.val, by omega⟩) * W.1
        = W.1ᴴ * (jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩)ᴴ * (W.1 * W.1ᴴ) *
            jwAnnihilate (2 * N) ⟨N + q.val, by omega⟩ * W.1 := by
              rw [show W.1 * W.1ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using W.2.2]
              simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (W.1ᴴ * (jwAnnihilate (2 * N) ⟨N + p.val, by omega⟩)ᴴ * W.1) *
            (W.1ᴴ * jwAnnihilate (2 * N) ⟨N + q.val, by omega⟩ * W.1) := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, h1]
  have hexp : bLeafᴴ * bLeaf = ∑ p : Fin N, ∑ q : Fin N,
      ((givensLeaf b k p * givensLeaf b k q : ℝ) : ℂ) •
        ((jwAnnihilate (2 * N) ⟨p.val, by omega⟩)ᴴ *
          jwAnnihilate (2 * N) ⟨q.val, by omega⟩) := by
    dsimp only [bLeaf]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm (givensLeaf b k q : ℂ) (givensLeaf b k p : ℂ)]
  have hS_lin : W.1ᴴ * (S.1 * (1 - (2 : ℂ) • (bLeafᴴ * bLeaf)) * S.1ᴴ) * W.1 =
      1 - (2 : ℂ) • (W.1ᴴ * (S.1 * (bLeafᴴ * bLeaf) * S.1ᴴ) * W.1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS, hWW,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hS_lin, hexp]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hWS_pair]
  rw [orbitalReflection, orbitalNumberOp_eq_sum]

end QuantumComputation.THC
