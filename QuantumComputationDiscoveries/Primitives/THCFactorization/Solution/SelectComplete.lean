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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectStreamed

/-!
# Complete Strictly Hermitian Involutory `SELECT` (`thcSelectDyn`)

1. `givensChunkDyn` + `givensChunkDyn_cat`: dispatches between `streamedGivensChunkDyn` (when
   `1 ≤ ru ∧ 2 ^ ru ≤ len * w`) and `fallbackGivensChunkDyn` (small edge cases).
2. `streamedGivensSweepDyn` + `streamedGivensSweepDyn_cat`: sequences chunked sweeps over
   `[0, N - 1)` forward (`V`) and backward (`Vᴴ`), realizing `givensSweepUnitary` / its adjoint.
3. `orbitalReflectDeintDyn` + `orbitalReflectDeintDyn_cat`: exact deinterleaved controlled orbital
   reflection `S^{rSigma} · V(rMu) · CZ(ctrl, rSys 0) · V(rMu)ᴴ · S^{rSigma}` (exact `2 * (4*N + tSweep)` `T`, `0` `TOFF`).
4. `thcSelectDyn` + `thcSelectUnitary` + `thcSelectDyn_cat`:
   `U = (-1)^{ctrl1 * rSign} · Z̃_1^{ctrl2} · S^{ctrl2} · Z̃_1^{ctrl1}` where
   `ctrl1 = ¬isGoodBar`, `ctrl2 = ctrl1 ∧ rIs2`, `S = SWAP(rMu↔rNu, rSigma↔rTau) · X(rSw)`.
   Strictly Hermitian AND involutory for **all** leaf vectors `χ^μ, χ^ν` (even non-commuting)!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-! ## Section 1: Dispatched Givens Chunk (`streamed` vs `fallback`) -/

/-- Exact `Givens` chunk dispatching to `streamedGivensChunkDyn` when `1 ≤ ru ∧ 2 ^ ru ≤ len * w`
and `fallbackGivensChunkDyn` on small edge cases (`N ≤ 4` or `beth ≤ 2`). -/
noncomputable def givensChunkDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) : DynamicCircuit Var n :=
  if h : 1 ≤ ru ∧ 2 ^ ru ≤ len * w then
    streamedGivensChunkDyn v w hw start len hbound ru bPh K h.1 h.2 hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
      tbl fwd is
  else
    fallbackGivensChunkDyn v w hw start len hbound (ru + bPh) K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is

/-- Upper bound on the `T` count of a single Givens chunk (streamed or fallback). -/
def givensChunkTCost (w len ru K numGates : ℕ) : ℕ :=
  let lenPh := (K + 2 ^ ru - 1) / 2 ^ ru
  (if 1 ≤ ru ∧ 2 ^ ru ≤ len * w then
    4 * (K - 1) + 4 * (2 ^ ru - 2 + (lenPh - 1))
   else
    2 * 4 * (K - 1)) + numGates * (8 * w - 4)

theorem count_T_givensChunkDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    (givensChunkDyn (Var := Var) v w hw start len hbound ru bPh K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is).count PrimitiveGate.T ≤
    givensChunkTCost w len ru K is.length := by
  unfold givensChunkDyn givensChunkTCost
  split_ifs with h
  · have hst := count_T_streamedGivensChunkDyn v w hw start len hbound ru bPh K h.1 h.2 hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_sb h_sm h_scat h_sag h_ab h_aaq h_bm h_bcat h_bag h_baq h_mcat h_mag h_catag
      tbl fwd is
    simpa [add_assoc, add_comm, add_left_comm] using hst
  · have hfb := count_T_fallbackGivensChunkDyn v w hw start len hbound (ru + bPh) K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is
    omega

theorem count_TOFF_givensChunkDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    (givensChunkDyn (Var := Var) v w hw start len hbound ru bPh K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is).count PrimitiveGate.TOFF = 0 := by
  unfold givensChunkDyn
  split_ifs with h
  · exact count_TOFF_streamedGivensChunkDyn ..
  · exact count_TOFF_fallbackGivensChunkDyn ..

theorem givensChunkDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w : ℕ) (hw : w ≤ bCat) (start len : ℕ) (hbound : start + len ≤ N - 1)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (len * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (tbl : ℕ → ℕ) (fwd : Bool) (is : List (Fin len)) :
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let rScr := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let h_ts : rAngBuf.DisjointWires rScr :=
      disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)
    let h_tsc_c : (rAngBuf.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts h_bcat
        (disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm))
    let h_k_tsc : rKeep.DisjointWires (rAngBuf.concat rScr h_ts) :=
      disjoint_concat_right h_ts
        (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
        (disjoint_concat_left _
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
          (disjoint_concat_left h_ca
            (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
            (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
    RealizesCatalyticSubroutine rKeep (rAngBuf.concat rScr h_ts) rCat h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)))
      (streamedGivensChunkUnitary w start len hbound (ru + bPh) K tbl fwd is)
      (givensChunkDyn (Var := Var) v w hw start len hbound ru bPh K hlenK hboundK
        rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
        h_sc h_sa h_sb h_sm h_scat h_sag h_saq
        h_ca h_cb h_cm h_ccat h_cag h_caq
        h_ab h_am h_acat h_aag h_aaq
        h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
        tbl fwd is).compile := by
  intro rCA rKeep rScr h_ts h_tsc_c h_k_tsc
  unfold givensChunkDyn
  split_ifs with h
  · exact streamedGivensChunkDyn_cat (Var := Var) v w hw start len hbound ru bPh K h.1 h.2 hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is
  · exact fallbackGivensChunkDyn_cat (Var := Var) v w hw start len hbound (ru + bPh) K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is

/-! ## Section 2: Unitary Identities for Chunked Givens Sweeps -/

theorem givens2Unitary_neg (θ : ℝ) : givens2Unitary (-θ) = star (givens2Unitary θ) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [givens2Unitary, Matrix.conjTranspose_apply, Real.cos_neg, Real.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]

theorem givensGateOneOnSys_inv {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (i : Fin len) (val : ℕ) :
    givensGateOneOnSys (N := N) w start len hbound false i val =
      star (givensGateOneOnSys (N := N) w start len hbound true i val) := by
  unfold givensGateOneOnSys
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [givens2Unitary_neg]
  apply Subtype.ext
  have h := QRegister.embedMatrix_conjTranspose
    (QRegister.pair (⟨start + i.val, by omega⟩ : Fin (2 * N)) ⟨start + i.val + 1, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
    (givens2Unitary (2 * π * (decodeAngVal w i.val val : ℝ) / (2 ^ w : ℝ))).1
  exact h

private theorem foldr_mul_rev_star {α : Type*} {G : Type*} [Monoid G] [StarMul G]
    (f : α → G) (xs : List α) :
    xs.reverse.foldr (fun x acc ↦ acc * star (f x)) 1 =
      star (xs.foldr (fun x acc ↦ acc * f x) 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, one_mul,
      star_mul]
    rw [← ih]
    have hinit : ∀ (l : List α) (g : α → G) (init : G),
        l.foldr (fun a acc ↦ acc * g a) init = init * l.foldr (fun a acc ↦ acc * g a) 1 := by
      intro l g init; induction l generalizing init with
      | nil => simp
      | cons a l ihl => simp only [List.foldr_cons]; rw [ihl init, mul_assoc]
    rw [hinit xs.reverse (fun a ↦ star (f a)) (star (f x))]

theorem givensListOnSys_inv {N : ℕ} (w start len : ℕ) (hbound : start + len ≤ N - 1)
    (is : List (Fin len)) (val : ℕ) :
    givensListOnSys (N := N) w start len hbound false is.reverse val =
      star (givensListOnSys (N := N) w start len hbound true is val) := by
  unfold givensListOnSys
  have h1 : is.reverse.foldr
        (fun i acc ↦ acc * givensGateOneOnSys w start len hbound false i val) 1 =
      is.reverse.foldr
        (fun i acc ↦ acc * star (givensGateOneOnSys w start len hbound true i val)) 1 := by
    refine congrArg (is.reverse.foldr · 1) (funext fun i ↦ funext fun acc ↦ ?_)
    rw [givensGateOneOnSys_inv]
  rw [h1]
  exact foldr_mul_rev_star (fun i ↦ givensGateOneOnSys w start len hbound true i val) is

/-- Exact range-product `givensSweepRange α start len`:
`G(start + len - 1) * ... * G(start)`. -/
noncomputable def givensSweepRange {k : ℕ} (α : ℕ → ℝ) (start : ℕ) :
    (len : ℕ) → start + len < k → Unitary (2 ^ k)
  | 0, _ => 1
  | m + 1, hm =>
    let a : Fin k := ⟨start + m, by omega⟩
    let b : Fin k := ⟨start + m + 1, hm⟩
    let G := (QRegister.pair a b (by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega)).embedUnitary
      (givens2Unitary (α (start + m)))
    G * givensSweepRange α start m (by omega)

theorem givensSweepRange_zero_eq {k : ℕ} (α : ℕ → ℝ) (len : ℕ) (h : len < k) :
    givensSweepRange α 0 len (by omega) = givensSweepUnitary α len h := by
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [givensSweepRange, givensSweepUnitary, Nat.zero_add]
    rw [ih (by omega)]

theorem givensSweepRange_add {k : ℕ} (α : ℕ → ℝ) (start l₁ : ℕ) :
    ∀ (l₂ : ℕ) (h : start + (l₁ + l₂) < k),
      givensSweepRange α (start + l₁) l₂ (by omega) * givensSweepRange α start l₁ (by omega) =
        givensSweepRange α start (l₁ + l₂) h
  | 0, _ => by simp [givensSweepRange]
  | m + 1, h => by
    simp only [givensSweepRange, Nat.add_assoc]
    rw [mul_assoc, givensSweepRange_add α start l₁ m (by omega)]
    rfl

theorem givensListOnSys_eq_range {N : ℕ} (hN : 0 < N) (w start : ℕ) :
    ∀ (len : ℕ) (hbound : start + len ≤ N - 1) (k : ℕ → ℤ),
    let α : ℕ → ℝ := fun q ↦ 2 * π * (k q : ℝ) / (2 ^ w : ℝ)
    givensListOnSys (N := N) w start len hbound true (List.finRange len)
      (packAngChunk w start len k) =
    givensSweepRange (k := 2 * N) α start len (by omega)
  | 0, _, _ => by simp [givensListOnSys, givensSweepRange]
  | m + 1, hbound, k => by
    dsimp only
    let α : ℕ → ℝ := fun q ↦ 2 * π * (k q : ℝ) / (2 ^ w : ℝ)
    have hstep : ∀ (is : List (Fin (m + 1))) (val : ℕ),
        givensListOnSys (N := N) w start (m + 1) hbound true is val =
          is.foldr (fun i acc ↦ acc * givensGateOneOnSys w start (m + 1) hbound true i val) 1 :=
      fun _ _ ↦ rfl
    rw [hstep, List.finRange_succ_last, List.foldr_append, List.foldr_cons, List.foldr_nil, one_mul]
    have hlast : givensGateOneOnSys (N := N) w start (m + 1) hbound true (Fin.last m)
        (packAngChunk w start (m + 1) k) =
        (QRegister.pair (⟨start + m, by omega⟩ : Fin (2 * N)) ⟨start + m + 1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).embedUnitary
          (givens2Unitary (α (start + m))) := by
      unfold givensGateOneOnSys
      rw [decodeAngVal_packAngChunk w start (m + 1) k (Fin.last m)]
      simp only [Fin.val_last, ite_true]
      congr 1
      exact givens2Unitary_encAng w (k (start + m))
    have hpref : (List.map Fin.castSucc (List.finRange m)).foldr
          (fun i acc ↦ acc * givensGateOneOnSys (N := N) w start (m + 1) hbound true i
            (packAngChunk w start (m + 1) k)) 1 =
        givensListOnSys (N := N) w start m (by omega) true (List.finRange m)
          (packAngChunk w start m k) := by
      rw [List.foldr_map]
      unfold givensListOnSys
      refine congrArg (List.foldr · 1 (List.finRange m)) (funext fun i ↦ funext fun acc ↦ ?_)
      congr 1
      unfold givensGateOneOnSys
      rw [decodeAngVal_packAngChunk w start (m + 1) k i.castSucc,
        decodeAngVal_packAngChunk w start m k i]
      rfl
    have hfold_last : ∀ (xs : List (Fin (m + 1))) (f : Fin (m + 1) → Unitary (2 ^ (2 * N)))
        (init : Unitary (2 ^ (2 * N))),
        xs.foldr (fun i acc ↦ acc * f i) init = init * xs.foldr (fun i acc ↦ acc * f i) 1 := by
      intro xs f init; induction xs generalizing init with
      | nil => simp
      | cons x xs ihx => simp only [List.foldr_cons]; rw [ihx init, mul_assoc]
    have hrew := hfold_last (List.map Fin.castSucc (List.finRange m))
      (fun i ↦ givensGateOneOnSys (N := N) w start (m + 1) hbound true i
        (packAngChunk w start (m + 1) k))
      (givensGateOneOnSys (N := N) w start (m + 1) hbound true (Fin.last m)
        (packAngChunk w start (m + 1) k))
    change (List.map Fin.castSucc (List.finRange m)).foldr _ _ = _
    rw [hrew, hlast, hpref, givensListOnSys_eq_range hN w start m (by omega) k]
    rfl

/-! ## Section 3: Chunked Givens Sweep (`streamedGivensSweepDyn`) -/

/-- Specification of a single angle chunk `[start, start + len)` fitting inside `maxLen`. -/
structure GivensChunkSpec (N maxLen : ℕ) where
  start : ℕ
  len : ℕ
  hlen_le : len ≤ maxLen
  hbound : start + len ≤ N - 1

/-- Partition `[start, start + rem)` into chunks of size at most `maxLen`. -/
def makeGivensChunks (N maxLen : ℕ) (hmax : 0 < maxLen) :
    (start rem : ℕ) → start + rem ≤ N - 1 → List (GivensChunkSpec N maxLen)
  | _, 0, _ => []
  | start, rem + 1, hb =>
    let len := min (rem + 1) maxLen
    have hlen_pos : 0 < len := Nat.lt_min.mpr ⟨by omega, hmax⟩
    have hlen_le : len ≤ maxLen := Nat.min_le_right _ _
    have hbound : start + len ≤ N - 1 := by
      have : len ≤ rem + 1 := Nat.min_le_left _ _; omega
    ⟨start, len, hlen_le, hbound⟩ ::
      makeGivensChunks N maxLen hmax (start + len) (rem + 1 - len) (by
        have : len ≤ rem + 1 := Nat.min_le_left _ _; omega)
termination_by _ rem _ => rem

/-- Exact unitary of a list of chunks executed left-to-right (`c₁ ;; c₂` applies `U₂ * U₁`). -/
noncomputable def givensChunksUnitary {N maxLen : ℕ} (w bAddr K : ℕ)
    (angFn : ℕ → ℕ → ℤ) (fwd : Bool) (chunks : List (GivensChunkSpec N maxLen)) :
    Unitary (2 ^ (2 * N + (1 + bAddr))) :=
  chunks.foldl (fun acc c ↦
    let tbl := fun a ↦ packAngChunk w c.start c.len (fun q ↦ angFn a q)
    let is := if fwd then List.finRange c.len else (List.finRange c.len).reverse
    streamedGivensChunkUnitary w c.start c.len c.hbound bAddr K tbl fwd is * acc) 1

/-- Exact `Givens` sweep circuit across a chunk list `chunks` (forward if `fwd = true`,
reversed inverse if `fwd = false`), sharing a single `rAngBuf` of width `maxLen * w`. -/
noncomputable def givensSweepChunksDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w maxLen : ℕ) (hw : w ≤ bCat) (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) (fwd : Bool) :
    List (GivensChunkSpec N maxLen) → DynamicCircuit Var n
  | [] => .identity
  | c :: cs =>
    let rBuf : QRegister (c.len * w) n := prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)
    let tbl := fun a ↦ packAngChunk w c.start c.len (fun q ↦ angFn a q)
    let is := if fwd then List.finRange c.len else (List.finRange c.len).reverse
    have h_sb' : rSys.DisjointWires rBuf := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_sb.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_cb' : (QRegister.singleton ctrl).DisjointWires rBuf := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_cb.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_ab' : rAddr.DisjointWires rBuf := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_bm' : rBuf.DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bm.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_bcat' : rBuf.DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bcat.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_bag' : rBuf.DisjointWires rAncG := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bag.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_baq' : rBuf.DisjointWires rAncQ := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_baq.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    let head := givensChunkDyn v w hw c.start c.len c.hbound ru bPh K hlenK hboundK
      rSys ctrl rAddr rBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb' h_sm h_scat h_sag h_saq
      h_ca h_cb' h_cm h_ccat h_cag h_caq
      h_ab' h_am h_acat h_aag h_aaq
      h_bm' h_bcat' h_bag' h_baq' h_mcat h_mag h_maq h_catag h_cataq h_agaq
      tbl fwd is
    .seq head (givensSweepChunksDyn v w maxLen hw ru bPh K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      angFn fwd cs)

theorem count_T_givensSweepChunksDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w maxLen : ℕ) (hw : w ≤ bCat) (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) (fwd : Bool) (chunks : List (GivensChunkSpec N maxLen)) :
    (givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      angFn fwd chunks).count PrimitiveGate.T ≤
    (chunks.map fun c ↦ givensChunkTCost w c.len ru K c.len).sum := by
  induction chunks with
  | nil => simp [givensSweepChunksDyn, DynamicCircuit.identity]
  | cons c cs ih =>
    simp only [givensSweepChunksDyn, DynamicCircuit.count, List.map_cons, List.sum_cons]
    have h_sb' : rSys.DisjointWires (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_sb.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_cb' : (QRegister.singleton ctrl).DisjointWires (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_cb.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_ab' : rAddr.DisjointWires (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_bm' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bm.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_bcat' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bcat.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_bag' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rAncG := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bag.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_baq' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rAncQ := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_baq.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have hh := count_T_givensChunkDyn v w hw c.start c.len c.hbound ru bPh K hlenK hboundK
      rSys ctrl rAddr (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le))
      rMask rCat rAncG rAncQ
      h_sc h_sa h_sb' h_sm h_scat h_sag h_saq
      h_ca h_cb' h_cm h_ccat h_cag h_caq
      h_ab' h_am h_acat h_aag h_aaq
      h_bm' h_bcat' h_bag' h_baq' h_mcat h_mag h_maq h_catag h_cataq h_agaq
      (fun a ↦ packAngChunk w c.start c.len (fun q ↦ angFn a q)) fwd
      (if fwd then List.finRange c.len else (List.finRange c.len).reverse)
    have hlen_is : (if fwd then List.finRange c.len else (List.finRange c.len).reverse).length = c.len := by
      cases fwd <;> simp
    rw [hlen_is] at hh
    omega

theorem count_TOFF_givensSweepChunksDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w maxLen : ℕ) (hw : w ≤ bCat) (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) (fwd : Bool) (chunks : List (GivensChunkSpec N maxLen)) :
    (givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
      rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
      h_sc h_sa h_sb h_sm h_scat h_sag h_saq
      h_ca h_cb h_cm h_ccat h_cag h_caq
      h_ab h_am h_acat h_aag h_aaq
      h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
      angFn fwd chunks).count PrimitiveGate.TOFF = 0 := by
  induction chunks with
  | nil => simp [givensSweepChunksDyn, DynamicCircuit.identity]
  | cons c cs ih =>
    simp only [givensSweepChunksDyn, DynamicCircuit.count, count_TOFF_givensChunkDyn, ih, add_zero]

private theorem foldl_mul_init {α : Type*} {G : Type*} [Monoid G]
    (l : List α) (f : α → G) (init : G) :
    l.foldl (fun acc x ↦ f x * acc) init = l.foldl (fun acc x ↦ f x * acc) 1 * init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (f x * init), ih (f x), mul_assoc]

theorem givensSweepChunksDyn_cat {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (w maxLen : ℕ) (hw : w ≤ bCat) (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (ctrl : Wire n) (rAddr : QRegister (ru + bPh) n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_sc : (QRegister.singleton ctrl).DisjointWires rSys)
    (h_sa : rSys.DisjointWires rAddr) (h_sb : rSys.DisjointWires rAngBuf)
    (h_sm : rSys.DisjointWires rMask) (h_scat : rSys.DisjointWires rCat)
    (h_sag : rSys.DisjointWires rAncG) (h_saq : rSys.DisjointWires rAncQ)
    (h_ca : (QRegister.singleton ctrl).DisjointWires rAddr)
    (h_cb : (QRegister.singleton ctrl).DisjointWires rAngBuf)
    (h_cm : (QRegister.singleton ctrl).DisjointWires rMask)
    (h_ccat : (QRegister.singleton ctrl).DisjointWires rCat)
    (h_cag : (QRegister.singleton ctrl).DisjointWires rAncG)
    (h_caq : (QRegister.singleton ctrl).DisjointWires rAncQ)
    (h_ab : rAddr.DisjointWires rAngBuf) (h_am : rAddr.DisjointWires rMask)
    (h_acat : rAddr.DisjointWires rCat) (h_aag : rAddr.DisjointWires rAncG)
    (h_aaq : rAddr.DisjointWires rAncQ)
    (h_bm : rAngBuf.DisjointWires rMask) (h_bcat : rAngBuf.DisjointWires rCat)
    (h_bag : rAngBuf.DisjointWires rAncG) (h_baq : rAngBuf.DisjointWires rAncQ)
    (h_mcat : rMask.DisjointWires rCat) (h_mag : rMask.DisjointWires rAncG)
    (h_maq : rMask.DisjointWires rAncQ) (h_catag : rCat.DisjointWires rAncG)
    (h_cataq : rCat.DisjointWires rAncQ) (h_agaq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) (fwd : Bool) (chunks : List (GivensChunkSpec N maxLen)) :
    let rCA := (QRegister.singleton ctrl).concat rAddr h_ca
    let rKeep := rSys.concat rCA (disjoint_concat_right h_ca h_sc.symm h_sa)
    let rScr := rMask.concat (rAncG.concat rAncQ h_agaq) (disjoint_concat_right h_agaq h_mag h_maq)
    let h_ts : rAngBuf.DisjointWires rScr :=
      disjoint_concat_right _ h_bm (disjoint_concat_right h_agaq h_bag h_baq)
    let h_tsc_c : (rAngBuf.concat rScr h_ts).DisjointWires rCat :=
      disjoint_concat_left h_ts h_bcat
        (disjoint_concat_left _ h_mcat (disjoint_concat_left h_agaq h_catag.symm h_cataq.symm))
    let h_k_tsc : rKeep.DisjointWires (rAngBuf.concat rScr h_ts) :=
      disjoint_concat_right h_ts
        (disjoint_concat_left _ h_sb (disjoint_concat_left h_ca h_cb h_ab))
        (disjoint_concat_left _
          (disjoint_concat_right _ h_sm (disjoint_concat_right h_agaq h_sag h_saq))
          (disjoint_concat_left h_ca
            (disjoint_concat_right _ h_cm (disjoint_concat_right h_agaq h_cag h_caq))
            (disjoint_concat_right _ h_am (disjoint_concat_right h_agaq h_aag h_aaq))))
    RealizesCatalyticSubroutine rKeep (rAngBuf.concat rScr h_ts) rCat h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)))
      (givensChunksUnitary w (ru + bPh) K angFn fwd chunks)
      (givensSweepChunksDyn (Var := Var) v w maxLen hw ru bPh K hlenK hboundK
        rSys ctrl rAddr rAngBuf rMask rCat rAncG rAncQ
        h_sc h_sa h_sb h_sm h_scat h_sag h_saq
        h_ca h_cb h_cm h_ccat h_cag h_caq
        h_ab h_am h_acat h_aag h_aaq
        h_bm h_bcat h_bag h_baq h_mcat h_mag h_maq h_catag h_cataq h_agaq
        angFn fwd chunks).compile := by
  intro rCA rKeep rScr h_ts h_tsc_c h_k_tsc
  induction chunks with
  | nil =>
    simp only [givensSweepChunksDyn, givensChunksUnitary, List.foldl_nil]
    exact RealizesCatalyticSubroutine.ofCleanSim rKeep (rAngBuf.concat rScr h_ts) rCat h_tsc_c _
      1 .identity (CleanSim.identity rKeep (rAngBuf.concat rScr h_ts) h_k_tsc)
  | cons c cs ih =>
    simp only [givensSweepChunksDyn]
    have h_sb' : rSys.DisjointWires (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_sb.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_cb' : (QRegister.singleton ctrl).DisjointWires (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_cb.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_ab' : rAddr.DisjointWires (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)) := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_ab.ne i ⟨j.val, by have := j.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩
    have h_bm' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rMask := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bm.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_bcat' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rCat := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bcat.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_bag' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rAncG := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_bag.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have h_baq' : (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le)).DisjointWires rAncQ := by
      rw [QRegister.disjoint_iff]; intro i j; exact h_baq.ne ⟨i.val, by have := i.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩ j
    have hhead_raw := givensChunkDyn_cat v w hw c.start c.len c.hbound ru bPh K hlenK hboundK
      rSys ctrl rAddr (prefixReg rAngBuf (c.len * w) (Nat.mul_le_mul_right w c.hlen_le))
      rMask rCat rAncG rAncQ
      h_sc h_sa h_sb' h_sm h_scat h_sag h_saq
      h_ca h_cb' h_cm h_ccat h_cag h_caq
      h_ab' h_am h_acat h_aag h_aaq
      h_bm' h_bcat' h_bag' h_baq' h_mcat h_mag h_maq h_catag h_cataq h_agaq
      (fun a ↦ packAngChunk w c.start c.len (fun q ↦ angFn a q)) fwd
      (if fwd then List.finRange c.len else (List.finRange c.len).reverse)
    have hhead := RealizesCatalyticSubroutine.ofSubScratch _ h_tsc_c
      (disjoint_concat_right h_tsc_c h_k_tsc
        (disjoint_concat_left _ h_scat (disjoint_concat_left h_ca h_ccat h_acat)))
      (fun i ↦ Fin.addCases
        (fun a ↦ ⟨Fin.castAdd _ ⟨a.val, by have := a.isLt; have := Nat.mul_le_mul_right w c.hlen_le; omega⟩, by
          rw [QRegister.concat_apply_left, QRegister.concat_apply_left]; rfl⟩)
        (fun b ↦ ⟨Fin.natAdd _ b, by
          rw [QRegister.concat_apply_right, QRegister.concat_apply_right]⟩) i)
      hhead_raw
    have hseq := RealizesCatalyticSubroutine.seq hhead ih
    have hU : givensChunksUnitary w (ru + bPh) K angFn fwd cs *
        streamedGivensChunkUnitary w c.start c.len c.hbound (ru + bPh) K
          (fun a ↦ packAngChunk w c.start c.len (fun q ↦ angFn a q)) fwd
          (if fwd then List.finRange c.len else (List.finRange c.len).reverse) =
        givensChunksUnitary w (ru + bPh) K angFn fwd (c :: cs) := by
      unfold givensChunksUnitary
      simp only [List.foldl_cons, mul_one]
      exact (foldl_mul_init cs _ _).symm
    rwa [hU] at hseq

/-- Exact unitary product for `makeGivensChunks`: forward equals `givensSweepRange`! -/
theorem givensChunksUnitary_make_fwd {N maxLen : ℕ} (hN : 0 < N) (hmax : 0 < maxLen)
    (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    ∀ (rem start : ℕ) (hb : start + rem ≤ N - 1),
      givensChunksUnitary w bAddr K angFn true (makeGivensChunks N maxLen hmax start rem hb) =
      blockDiagUnitary (fun ca : BitAssignment (1 + bAddr) ↦
        if ca 0 = 1 then
          let idx := unaryIterEffIdx bAddr 0 K fun j ↦ ca (Fin.natAdd 1 j)
          givensSweepRange (k := 2 * N) (fun q ↦ 2 * π * (angFn idx q : ℝ) / (2 ^ w : ℝ))
            start rem (by omega)
        else 1)
  | 0, start, _ => by
    simp only [makeGivensChunks, givensChunksUnitary, List.foldl_nil]
    apply Subtype.ext
    rw [show (fun ca : BitAssignment (1 + bAddr) ↦
          if ca 0 = 1 then givensSweepRange (k := 2 * N) _ start 0 _ else 1) =
        fun _ ↦ (1 : Unitary (2 ^ (2 * N))) from funext fun ca ↦ by
          split_ifs <;> rfl]
    exact (blockDiagMat_one (k := 2 * N) (m := 1 + bAddr)).symm
  | rem + 1, start, hb => by
    unfold makeGivensChunks
    set len := min (rem + 1) maxLen
    have hlen_le_rem : len ≤ rem + 1 := Nat.min_le_left _ _
    have hrem_lt : rem + 1 - len < rem + 1 := by
      have : 0 < len := Nat.lt_min.mpr ⟨by omega, hmax⟩; omega
    unfold givensChunksUnitary
    simp only [List.foldl_cons, mul_one, ↓reduceIte]
    rw [foldl_mul_init]
    change givensChunksUnitary w bAddr K angFn true
        (makeGivensChunks N maxLen hmax (start + len) (rem + 1 - len) _) *
      streamedGivensChunkUnitary w start len _ bAddr K _ true (List.finRange len) = _
    rw [givensChunksUnitary_make_fwd hN hmax w bAddr K angFn (rem + 1 - len) (start + len) _]
    unfold streamedGivensChunkUnitary
    rw [blockDiagUnitary_mul]
    congr 1; funext ca
    split_ifs with hc
    · rw [givensListOnSys_eq_range hN w start len _]
      have hadd := givensSweepRange_add (k := 2 * N)
        (fun q ↦
          let idx := unaryIterEffIdx bAddr 0 K fun j ↦ ca (Fin.natAdd 1 j)
          2 * π * (angFn idx q : ℝ) / (2 ^ w : ℝ))
        start len (rem + 1 - len) (by omega)
      convert hadd using 2 <;> omega
    · simp
termination_by rem _ _ => rem

/-- Exact unitary product for reversed `makeGivensChunks`: inverse equals `star givensSweepRange`! -/
theorem givensChunksUnitary_rev_inv {N maxLen : ℕ} (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ)
    (chunks : List (GivensChunkSpec N maxLen)) :
    givensChunksUnitary w bAddr K angFn false chunks.reverse =
      star (givensChunksUnitary w bAddr K angFn true chunks) := by
  induction chunks with
  | nil => simp [givensChunksUnitary]
  | cons c cs ih =>
    unfold givensChunksUnitary
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, mul_one, Bool.false_eq_true, ↓reduceIte]
    change streamedGivensChunkUnitary w c.start c.len c.hbound bAddr K _ false (List.finRange c.len).reverse *
        givensChunksUnitary w bAddr K angFn false cs.reverse =
      star (cs.foldl _ (streamedGivensChunkUnitary w c.start c.len c.hbound bAddr K _ true (List.finRange c.len)))
    rw [ih, foldl_mul_init, star_mul]
    congr 1
    apply Subtype.ext
    rw [show (star (streamedGivensChunkUnitary w c.start c.len c.hbound bAddr K _ true (List.finRange c.len))).1 =
        (streamedGivensChunkUnitary w c.start c.len c.hbound bAddr K _ true (List.finRange c.len)).1ᴴ from rfl]
    unfold streamedGivensChunkUnitary
    rw [blockDiagUnitary_conjTranspose]
    refine congrArg (Subtype.val ∘ blockDiagUnitary) (funext fun ca ↦ ?_)
    split_ifs with hc
    · exact givensListOnSys_inv ..
    · simp

/-- Full forward Givens sweep unitary controlled by `ctrl`, indexed by `rAddr`. -/
noncomputable def ctrlGivensSweepUnitary {N : ℕ} (hN : 0 < N) (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    Unitary (2 ^ (2 * N + (1 + bAddr))) :=
  blockDiagUnitary fun ca ↦
    if ca 0 = 1 then
      let idx := unaryIterEffIdx bAddr 0 K fun j ↦ ca (Fin.natAdd 1 j)
      givensSweepUnitary (k := 2 * N)
        (fun q ↦ 2 * π * (angFn idx q : ℝ) / (2 ^ w : ℝ)) (N - 1) (by omega)
    else 1

theorem givensChunksUnitary_make_eq_sweep {N maxLen : ℕ} (hN : 0 < N) (hmax : 0 < maxLen)
    (w bAddr K : ℕ) (angFn : ℕ → ℕ → ℤ) :
    givensChunksUnitary w bAddr K angFn true (makeGivensChunks N maxLen hmax 0 (N - 1) (by omega)) =
      ctrlGivensSweepUnitary hN w bAddr K angFn := by
  rw [givensChunksUnitary_make_fwd hN hmax w bAddr K angFn (N - 1) 0 (by omega)]
  unfold ctrlGivensSweepUnitary
  refine congrArg blockDiagUnitary (funext fun ca ↦ ?_)
  split_ifs with hc
  · exact givensSweepRange_zero_eq _ (N - 1) (by omega)
  · rfl

end QuantumComputation.THC
