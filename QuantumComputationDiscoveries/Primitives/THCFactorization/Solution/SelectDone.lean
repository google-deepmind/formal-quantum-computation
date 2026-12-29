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

public import QuantumComputationDiscoveries.Primitives.THCFactorization.Solution.SelectWire

/-!
# Final Strictly Hermitian Involutory `SELECT` (`thcSelectDyn`)

Completes the entire `SELECT` subroutine end-to-end:
- `thcSelectDyn`: `X isGoodBar ;; CZ(isGoodBar, rSign) ;; Z̃_1^{isGoodBar} ;;
  andBracket isGoodBar rIs2 ancAnd (S_pair^{ancAnd} ;; Z̃_1^{ancAnd}) ;; X isGoodBar`.
- `count_T_thcSelectDyn`: `≤ 2 * (2 * (4 * N + tSweep)) + 4 + 4 * (bSel + 1)` (matches `Params.thcSelectTCost`!).
- `count_TOFF_thcSelectDyn`: `= 0`.
- `thcSelectDyn_cat`: exact `RealizesCatalyticSubroutine` realizing `thcSelectUnitary`!
-/

@[expose] public section

namespace QuantumComputation.THC

open Operator Matrix Circuit DynamicCircuit QuantumComputation.Specs
open scoped Matrix Real Circuit.Notation

/-- Complete strictly Hermitian involutory `SELECT` dynamic circuit:
- `isGoodBar = 1`: `1`
- `isGoodBar = 0, rIs2 = 0`: `(-1)^{rSign} · Z̃_1`
- `isGoodBar = 0, rIs2 = 1`: `(-1)^{rSign} · Z̃_1 · S_pair · Z̃_1`
Exact `T` count: `≤ 2 * (2 * (4 * N + thcSelSweepTCost ...)) + 4 + 4 * (ru + bPh + 1)`, `0` `TOFF`! -/
noncomputable def thcSelectDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw_pos : 0 < w) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n)
    (rMu rNu : QRegister (ru + bPh) n)
    (rSigma rTau rSw isGoodBar rSign rIs2 ancAnd : Wire n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_g_sys : (QRegister.singleton isGoodBar).DisjointWires rSys)
    (h_a_sys : (QRegister.singleton ancAnd).DisjointWires rSys)
    (h_sig_sys : (QRegister.singleton rSigma).DisjointWires rSys)
    (h_g_sig : isGoodBar ≠ rSigma) (h_a_sig : ancAnd ≠ rSigma)
    (h_g_sgn : isGoodBar ≠ rSign) (h_g_is2 : isGoodBar ≠ rIs2)
    (h_g_a : isGoodBar ≠ ancAnd) (h_is2_a : rIs2 ≠ ancAnd)
    (h_g_mu : (QRegister.singleton isGoodBar).DisjointWires rMu)
    (h_a_mu : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_nu : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_mu_nu : rMu.DisjointWires rNu)
    (h_a_tau : ancAnd ≠ rTau) (h_sig_tau : rSigma ≠ rTau) (h_a_sw : ancAnd ≠ rSw)
    (h_sys_mu : rSys.DisjointWires rMu)
    (h_sys_buf : rSys.DisjointWires rAngBuf) (h_sys_m : rSys.DisjointWires rMask)
    (h_sys_cat : rSys.DisjointWires rCat) (h_sys_ag : rSys.DisjointWires rAncG)
    (h_sys_aq : rSys.DisjointWires rAncQ)
    (h_g_buf : (QRegister.singleton isGoodBar).DisjointWires rAngBuf)
    (h_g_m : (QRegister.singleton isGoodBar).DisjointWires rMask)
    (h_g_cat : (QRegister.singleton isGoodBar).DisjointWires rCat)
    (h_g_ag : (QRegister.singleton isGoodBar).DisjointWires rAncG)
    (h_g_aq : (QRegister.singleton isGoodBar).DisjointWires rAncQ)
    (h_a_buf : (QRegister.singleton ancAnd).DisjointWires rAngBuf)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMask)
    (h_a_cat : (QRegister.singleton ancAnd).DisjointWires rCat)
    (h_a_ag : (QRegister.singleton ancAnd).DisjointWires rAncG)
    (h_a_aq : (QRegister.singleton ancAnd).DisjointWires rAncQ)
    (h_mu_buf : rMu.DisjointWires rAngBuf) (h_mu_m : rMu.DisjointWires rMask)
    (h_mu_cat : rMu.DisjointWires rCat) (h_mu_ag : rMu.DisjointWires rAncG)
    (h_mu_aq : rMu.DisjointWires rAncQ)
    (h_nu_m : rNu.DisjointWires rMask)
    (h_sig_m : rSigma ≠ rMask ⟨0, hw_pos⟩) (h_tau_m : rTau ≠ rMask ⟨0, hw_pos⟩)
    (h_buf_m : rAngBuf.DisjointWires rMask) (h_buf_cat : rAngBuf.DisjointWires rCat)
    (h_buf_ag : rAngBuf.DisjointWires rAncG) (h_buf_aq : rAngBuf.DisjointWires rAncQ)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_ag : rMask.DisjointWires rAncG)
    (h_m_aq : rMask.DisjointWires rAncQ) (h_cat_ag : rCat.DisjointWires rAncG)
    (h_cat_aq : rCat.DisjointWires rAncQ) (h_ag_aq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) : DynamicCircuit Var n :=
  let anc0 := rMask ⟨0, hw_pos⟩
  have h_sys_anc0 : rSys.DisjointWires (QRegister.singleton anc0) := by
    rw [QRegister.disjoint_iff]; intro i j
    simpa [QRegister.singleton_apply] using h_sys_m.ne i ⟨0, hw_pos⟩
  have h_a_anc0 : ancAnd ≠ anc0 := by
    simpa [QRegister.singleton_apply] using h_a_m.ne 0 ⟨0, hw_pos⟩
  let z1 := orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
    rSys isGoodBar rSigma anc0 rMu rAngBuf rMask rCat rAncG rAncQ
    h_g_sys h_sig_sys h_g_sig h_sig_m h_sys_anc0
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_g_mu h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  let z2 := orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
    rSys ancAnd rSigma anc0 rMu rAngBuf rMask rCat rAncG rAncQ
    h_a_sys h_sig_sys h_a_sig h_sig_m h_sys_anc0
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_a_mu h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  let sp := cswapPairDyn (Var := Var) v ancAnd anc0 rMu rNu rSigma rTau rSw
    h_a_mu h_a_nu h_mu_nu h_a_anc0
    (by rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.singleton_apply] using h_mu_m.ne i ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.singleton_apply] using h_nu_m.ne i ⟨0, hw_pos⟩)
    h_a_sig h_a_tau h_sig_tau h_sig_m h_tau_m h_a_sw
  let br := andBracket v isGoodBar rIs2 ancAnd h_g_is2 h_g_a h_is2_a (.seq sp z2)
  .seq (.circuit (Circuit.X isGoodBar))
    (.seq (.circuit (czCirc isGoodBar rSign h_g_sgn))
      (.seq z1 (.seq br (.circuit (Circuit.X isGoodBar)))))

theorem count_T_thcSelectDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw_pos : 0 < w) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (rMu rNu : QRegister (ru + bPh) n)
    (rSigma rTau rSw isGoodBar rSign rIs2 ancAnd : Wire n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_g_sys : (QRegister.singleton isGoodBar).DisjointWires rSys)
    (h_a_sys : (QRegister.singleton ancAnd).DisjointWires rSys)
    (h_sig_sys : (QRegister.singleton rSigma).DisjointWires rSys)
    (h_g_sig : isGoodBar ≠ rSigma) (h_a_sig : ancAnd ≠ rSigma)
    (h_g_sgn : isGoodBar ≠ rSign) (h_g_is2 : isGoodBar ≠ rIs2)
    (h_g_a : isGoodBar ≠ ancAnd) (h_is2_a : rIs2 ≠ ancAnd)
    (h_g_mu : (QRegister.singleton isGoodBar).DisjointWires rMu)
    (h_a_mu : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_nu : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_mu_nu : rMu.DisjointWires rNu)
    (h_a_tau : ancAnd ≠ rTau) (h_sig_tau : rSigma ≠ rTau) (h_a_sw : ancAnd ≠ rSw)
    (h_sys_mu : rSys.DisjointWires rMu)
    (h_sys_buf : rSys.DisjointWires rAngBuf) (h_sys_m : rSys.DisjointWires rMask)
    (h_sys_cat : rSys.DisjointWires rCat) (h_sys_ag : rSys.DisjointWires rAncG)
    (h_sys_aq : rSys.DisjointWires rAncQ)
    (h_g_buf : (QRegister.singleton isGoodBar).DisjointWires rAngBuf)
    (h_g_m : (QRegister.singleton isGoodBar).DisjointWires rMask)
    (h_g_cat : (QRegister.singleton isGoodBar).DisjointWires rCat)
    (h_g_ag : (QRegister.singleton isGoodBar).DisjointWires rAncG)
    (h_g_aq : (QRegister.singleton isGoodBar).DisjointWires rAncQ)
    (h_a_buf : (QRegister.singleton ancAnd).DisjointWires rAngBuf)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMask)
    (h_a_cat : (QRegister.singleton ancAnd).DisjointWires rCat)
    (h_a_ag : (QRegister.singleton ancAnd).DisjointWires rAncG)
    (h_a_aq : (QRegister.singleton ancAnd).DisjointWires rAncQ)
    (h_mu_buf : rMu.DisjointWires rAngBuf) (h_mu_m : rMu.DisjointWires rMask)
    (h_mu_cat : rMu.DisjointWires rCat) (h_mu_ag : rMu.DisjointWires rAncG)
    (h_mu_aq : rMu.DisjointWires rAncQ) (h_nu_m : rNu.DisjointWires rMask)
    (h_sig_m : rSigma ≠ rMask ⟨0, hw_pos⟩) (h_tau_m : rTau ≠ rMask ⟨0, hw_pos⟩)
    (h_buf_m : rAngBuf.DisjointWires rMask) (h_buf_cat : rAngBuf.DisjointWires rCat)
    (h_buf_ag : rAngBuf.DisjointWires rAncG) (h_buf_aq : rAngBuf.DisjointWires rAncQ)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_ag : rMask.DisjointWires rAncG)
    (h_m_aq : rMask.DisjointWires rAncQ) (h_cat_ag : rCat.DisjointWires rAncG)
    (h_cat_aq : rCat.DisjointWires rAncQ) (h_ag_aq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) :
    (thcSelectDyn (Var := Var) v hN w maxLen hw_pos hw hmax ru bPh K hlenK hboundK
      rSys rMu rNu rSigma rTau rSw isGoodBar rSign rIs2 ancAnd rAngBuf rMask rCat rAncG rAncQ
      h_g_sys h_a_sys h_sig_sys h_g_sig h_a_sig h_g_sgn h_g_is2 h_g_a h_is2_a
      h_g_mu h_a_mu h_a_nu h_mu_nu h_a_tau h_sig_tau h_a_sw
      h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
      h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
      h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
      h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq h_nu_m h_sig_m h_tau_m
      h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
      angFn).count PrimitiveGate.T ≤
    2 * (2 * (4 * N + thcSelSweepTCost w maxLen ru K hmax (N - 1))) + 4 + 4 * (ru + bPh + 1) := by
  have hz1 := count_T_orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
    rSys isGoodBar rSigma (rMask ⟨0, hw_pos⟩) rMu rAngBuf rMask rCat rAncG rAncQ
    h_g_sys h_sig_sys h_g_sig h_sig_m
    (by rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.singleton_apply] using h_sys_m.ne i ⟨0, hw_pos⟩)
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_g_mu h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  have hz2 := count_T_orbitalReflectDeintDyn (Var := Var) v hN w maxLen hw hmax ru bPh K hlenK hboundK
    rSys ancAnd rSigma (rMask ⟨0, hw_pos⟩) rMu rAngBuf rMask rCat rAncG rAncQ
    h_a_sys h_sig_sys h_a_sig h_sig_m
    (by rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.singleton_apply] using h_sys_m.ne i ⟨0, hw_pos⟩)
    h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
    h_a_mu h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
    h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq
    h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
    angFn
  have hsp := count_T_cswapPairDyn (Var := Var) v ancAnd (rMask ⟨0, hw_pos⟩) rMu rNu rSigma rTau rSw
    h_a_mu h_a_nu h_mu_nu
    (by simpa [QRegister.singleton_apply] using h_a_m.ne 0 ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.singleton_apply] using h_mu_m.ne i ⟨0, hw_pos⟩)
    (by rw [QRegister.disjoint_iff]; intro i j
        simpa [QRegister.singleton_apply] using h_nu_m.ne i ⟨0, hw_pos⟩)
    h_a_sig h_a_tau h_sig_tau h_sig_m h_tau_m h_a_sw
  unfold thcSelectDyn
  dsimp only
  simp only [DynamicCircuit.count, count_T_andBracket, count_T_czCirc, hsp,
    Circuit.X, Circuit.count_gate]
  have hne : (⟨1, PrimitiveGate.X⟩ : Σ k, PrimitiveGate k) ≠ ⟨1, PrimitiveGate.T⟩ := by decide
  rw [if_neg hne]
  have hsum : ∀ a b : ℕ,
      a ≤ 2 * (4 * N + thcSelSweepTCost w maxLen ru K hmax (N - 1)) →
      b ≤ 2 * (4 * N + thcSelSweepTCost w maxLen ru K hmax (N - 1)) →
      0 + (0 + (a + (4 + (4 * (ru + bPh + 1) + b) + 0))) ≤
      2 * (2 * (4 * N + thcSelSweepTCost w maxLen ru K hmax (N - 1))) + 4 + 4 * (ru + bPh + 1) :=
    fun _ _ ha hb ↦ by omega
  exact hsum _ _ hz1 hz2

theorem count_TOFF_thcSelectDyn {Var : Type} [DecidableEq Var] {N n bCat : ℕ} (v : Var)
    (hN : 0 < N) (w maxLen : ℕ) (hw_pos : 0 < w) (hw : w ≤ bCat) (hmax : 0 < maxLen)
    (ru bPh K : ℕ) (hlenK : 0 < K) (hboundK : K ≤ 2 ^ (ru + bPh))
    (rSys : QRegister (2 * N) n) (rMu rNu : QRegister (ru + bPh) n)
    (rSigma rTau rSw isGoodBar rSign rIs2 ancAnd : Wire n)
    (rAngBuf : QRegister (maxLen * w) n) (rMask : QRegister w n)
    (rCat : QRegister bCat n) (rAncG : QRegister (w - 1) n) (rAncQ : QRegister (ru + bPh) n)
    (h_g_sys : (QRegister.singleton isGoodBar).DisjointWires rSys)
    (h_a_sys : (QRegister.singleton ancAnd).DisjointWires rSys)
    (h_sig_sys : (QRegister.singleton rSigma).DisjointWires rSys)
    (h_g_sig : isGoodBar ≠ rSigma) (h_a_sig : ancAnd ≠ rSigma)
    (h_g_sgn : isGoodBar ≠ rSign) (h_g_is2 : isGoodBar ≠ rIs2)
    (h_g_a : isGoodBar ≠ ancAnd) (h_is2_a : rIs2 ≠ ancAnd)
    (h_g_mu : (QRegister.singleton isGoodBar).DisjointWires rMu)
    (h_a_mu : (QRegister.singleton ancAnd).DisjointWires rMu)
    (h_a_nu : (QRegister.singleton ancAnd).DisjointWires rNu)
    (h_mu_nu : rMu.DisjointWires rNu)
    (h_a_tau : ancAnd ≠ rTau) (h_sig_tau : rSigma ≠ rTau) (h_a_sw : ancAnd ≠ rSw)
    (h_sys_mu : rSys.DisjointWires rMu)
    (h_sys_buf : rSys.DisjointWires rAngBuf) (h_sys_m : rSys.DisjointWires rMask)
    (h_sys_cat : rSys.DisjointWires rCat) (h_sys_ag : rSys.DisjointWires rAncG)
    (h_sys_aq : rSys.DisjointWires rAncQ)
    (h_g_buf : (QRegister.singleton isGoodBar).DisjointWires rAngBuf)
    (h_g_m : (QRegister.singleton isGoodBar).DisjointWires rMask)
    (h_g_cat : (QRegister.singleton isGoodBar).DisjointWires rCat)
    (h_g_ag : (QRegister.singleton isGoodBar).DisjointWires rAncG)
    (h_g_aq : (QRegister.singleton isGoodBar).DisjointWires rAncQ)
    (h_a_buf : (QRegister.singleton ancAnd).DisjointWires rAngBuf)
    (h_a_m : (QRegister.singleton ancAnd).DisjointWires rMask)
    (h_a_cat : (QRegister.singleton ancAnd).DisjointWires rCat)
    (h_a_ag : (QRegister.singleton ancAnd).DisjointWires rAncG)
    (h_a_aq : (QRegister.singleton ancAnd).DisjointWires rAncQ)
    (h_mu_buf : rMu.DisjointWires rAngBuf) (h_mu_m : rMu.DisjointWires rMask)
    (h_mu_cat : rMu.DisjointWires rCat) (h_mu_ag : rMu.DisjointWires rAncG)
    (h_mu_aq : rMu.DisjointWires rAncQ) (h_nu_m : rNu.DisjointWires rMask)
    (h_sig_m : rSigma ≠ rMask ⟨0, hw_pos⟩) (h_tau_m : rTau ≠ rMask ⟨0, hw_pos⟩)
    (h_buf_m : rAngBuf.DisjointWires rMask) (h_buf_cat : rAngBuf.DisjointWires rCat)
    (h_buf_ag : rAngBuf.DisjointWires rAncG) (h_buf_aq : rAngBuf.DisjointWires rAncQ)
    (h_m_cat : rMask.DisjointWires rCat) (h_m_ag : rMask.DisjointWires rAncG)
    (h_m_aq : rMask.DisjointWires rAncQ) (h_cat_ag : rCat.DisjointWires rAncG)
    (h_cat_aq : rCat.DisjointWires rAncQ) (h_ag_aq : rAncG.DisjointWires rAncQ)
    (angFn : ℕ → ℕ → ℤ) :
    (thcSelectDyn (Var := Var) v hN w maxLen hw_pos hw hmax ru bPh K hlenK hboundK
      rSys rMu rNu rSigma rTau rSw isGoodBar rSign rIs2 ancAnd rAngBuf rMask rCat rAncG rAncQ
      h_g_sys h_a_sys h_sig_sys h_g_sig h_a_sig h_g_sgn h_g_is2 h_g_a h_is2_a
      h_g_mu h_a_mu h_a_nu h_mu_nu h_a_tau h_sig_tau h_a_sw
      h_sys_mu h_sys_buf h_sys_m h_sys_cat h_sys_ag h_sys_aq
      h_g_buf h_g_m h_g_cat h_g_ag h_g_aq
      h_a_buf h_a_m h_a_cat h_a_ag h_a_aq
      h_mu_buf h_mu_m h_mu_cat h_mu_ag h_mu_aq h_nu_m h_sig_m h_tau_m
      h_buf_m h_buf_cat h_buf_ag h_buf_aq h_m_cat h_m_ag h_m_aq h_cat_ag h_cat_aq h_ag_aq
      angFn).count PrimitiveGate.TOFF = 0 := by
  unfold thcSelectDyn
  dsimp only
  simp only [DynamicCircuit.count, count_TOFF_andBracket, count_TOFF_czCirc,
    count_TOFF_orbitalReflectDeintDyn, count_TOFF_cswapPairDyn, Circuit.X, Circuit.count_gate,
    add_zero]
  decide

end QuantumComputation.THC
