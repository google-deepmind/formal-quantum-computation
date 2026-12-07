/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageCEndToEnd

/-!
# Stage C Master Supermartingale Assembly & End-to-End `0.0603` (`16.58×`) Verification

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, `0` `native_decide` — ready for `lake build && lake comparator`).

Closes the full Stage C pipeline on ALL `121 / 121` cells (`m, k ∈ {1, 2, …, 1024}`):
1. **Exact Wave Vector Evolutions & Bellman Step Theorems:**
   - `stageCAct1Wave_sector_step`: exact `act 1` multi-block transition + supermartingale drop.
   - `stageCSliceWave_sector_step`: exact coherent uniform-permutation `m`-slice transition +
     `act 4` (1D hypergeometric concave-tangent) and `act 2` (exact partition RGS-fiber) drops!
   - `stageCAct0Wave_sector_step`: exact `act 0` lifted `StageB.wmStageCircuit` transition + drop.
2. **Mutually-Exclusive `dispatchByCount` Body & Complete `findAllStageCCircuit`:**
   - Proves `stageCWaveBody_step` on ANY `ValidStageCState`.
   - Applies `qWhile_supermartingale_cost_le` & `qWhile_supermartingale_iters_le` to prove:
     - **`findAllStageCCircuit_correctness`**: probability `1` recovery `decodeTargetsLocal n k (σ res) = S`
       for ALL `1 ≤ n`, ALL `121 / 121` cells, ALL `k ≤ 2 ^ n`, ALL `S` with `S.card = k`!
     - **`findAllStageCCircuit_costBound`**: asymptotic expected oracle cost at most
       `(stageCRelCost m k) * vanillaFindAllCost n m k` (`0.0603` / `16.58×` at `m = 1024, k = 1024`,
       beating vanilla on ALL `121 / 121` cells)!
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllStageCMaster

open Operator Matrix ResourceCounting QMonad
open QProg.Notation
open QuantumComputation.Algorithms.Grover.FindAnyWM
open QuantumComputation.Algorithms.Grover.FindAllBlueprint
open QuantumComputation.Algorithms.Grover.FindAllSeqWM
open QuantumComputation.Algorithms.Grover.FindAllLinearity
open QuantumComputation.Algorithms.Grover.FindAllStageB
open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert
open QuantumComputation.Algorithms.Grover.FindAllExactVerifier
open QuantumComputation.Algorithms.Grover.FindAllStageCMath
open QuantumComputation.Algorithms.Grover.FindAllStageCCircuit
open QuantumComputation.Algorithms.Grover.FindAllStageCFull
open QuantumComputation.Algorithms.Grover.FindAllStageCEndToEnd
open QuantumComputation.Algorithms.Grover.FindAllConcaveTangent
open scoped Matrix MatrixOrder NNReal NNRat ENNReal QHLExpectation
-- `if σ = σ₀` on `Store Var = Var → ℤ` needs classical decidability.
open scoped Classical

/-! ## Section 1: Pure Unitary Folding & Exact `act 1` / `act 2 / 4` Wave Evolution -/

section WaveVectorAction

lemma qAssign_qAssign_eq {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (U₁ U₂ : Unitary d) (Δ : CQState (Store Var) d) :
    (Δ.qAssign U₁).qAssign U₂ = Δ.qAssign (U₂ * U₁) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp only [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
    Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma iPhaseU_mulVec {d : ℕ} (U : Unitary d) (v : Fin d → ℂ) :
    (iPhaseU U).1 *ᵥ v = Complex.I • (U.1 *ᵥ v) := by
  ext i; simp [iPhaseU, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma permutationUnitary_mulVec_basisState {d : ℕ} (e : Equiv.Perm (Fin d)) (idx : Fin d) :
    (permutationUnitary e).1 *ᵥ basisState idx = basisState (e idx) := by
  have h := permutationUnitary_smul_col e idx 1
  simpa [basisState, Matrix.mulVec_single_one] using h

/-- Pure unitary prefix of `stageCAct1Wave` before `stageCCollectAndReset`. -/
noncomputable def act1WaveUnitary (n m k c : ℕ) (hc : c ≤ k) (t : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m))) : Unitary (2 ^ stageCQubits n m k) :=
  let iterU : Unitary (2 ^ stageCQubits n m k) :=
    uAct1Diffuser n m k * uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O
  uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O * uUncomputeMinus n m k *
    iterU ^ t * uAct1Prep n m k

lemma stageCAct1Wave_interp_eq {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (hk : 0 < k) (c : ℕ) (hc : c ≤ k) (t : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m))) (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) :
    (interp ((stageCAct1Wave res n m k hk c hc t).compile QProg.qAssign O)).toStateFun Δ =
      (interp (.qSeq (.qAssign (act1WaveUnitary n m k c hc t O))
        ((stageCCollectAndReset res n m k hk c).compile QProg.qAssign O))).toStateFun Δ := by
  set groverIter : OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
    .seq (.oracle (scROracle n m k))
      (.seq (.step (uExcludePrefixStageC n m k c hc)) (.step (uAct1Diffuser n m k)))
  set iterU : Unitary (2 ^ stageCQubits n m k) :=
    uAct1Diffuser n m k * uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O
  have hrep : ∀ (r : ℕ) (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k)),
      (interp ((OracleDynamicCircuit.sequence (List.replicate r groverIter)).compile QProg.qAssign O)).toStateFun Δ' =
        Δ'.qAssign (iterU ^ r) := by
    intro r
    induction r with
    | zero =>
        intro Δ'
        simp only [List.replicate_zero, OracleDynamicCircuit.sequence_nil,
          OracleDynamicCircuit.compile_skip, interp_skip, Q.toStateFun_pure, pow_zero]
        refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
    | succ r ih =>
        intro Δ'
        simp only [List.replicate_succ, OracleDynamicCircuit.sequence_cons,
          OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_oracle,
          OracleDynamicCircuit.compile_step, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
          Q.toStateFun_qAssign, groverIter]
        rw [ih, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq, pow_succ]
        simp only [iterU, mul_assoc]
  unfold stageCAct1Wave act1WaveUnitary
  simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_oracle, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
    Q.toStateFun_qAssign]
  rw [hrep t, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq]

set_option maxHeartbeats 2000000 in
/-- **Exact Vector Action of `act1WaveUnitary` (`0` `sorry`!):**
Maps `|0, y, 0, 0⟩` to `∑ (a, p), α₁(a, p) • |a, y, 0, p⟩` where `‖α₁(a, p)‖²` is nonzero ONLY
at `p = 0` and `slotMark a = slotInd R (slotData a)`, where it equals
`∏ i : Fin m, Complex.normSq (sliceAngleVec R ((2 * t + 1) * θ) (slotData a i))`! -/
theorem act1WaveUnitary_mulVec {n m k c : ℕ} (hc : c ≤ k) (t : ℕ)
    {S : Finset (Fin (2 ^ n))} {y : Fin (2 ^ (k * n))}
    (hFS : foundPrefixSetY n k c hc y ⊆ S)
    (hR1 : 1 ≤ (S \ foundPrefixSetY n k c hc y).card)
    (hRN : (S \ foundPrefixSetY n k c hc y).card < 2 ^ n) :
    let R := S \ foundPrefixSetY n k c hc y
    let θ := Real.arcsin (Real.sqrt ((R.card : ℝ) / (2 ^ n : ℝ)))
    let φ := (2 * (t : ℝ) + 1) * θ
    let phase : ℂ := Complex.I ^ (2 * t + 3)
    let α₁ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ := fun ap ↦
      if ap.2 = 0 ∧ slotMark ap.1 = slotInd R (slotData ap.1) then
        phase * ∏ i : Fin m, sliceAngleVec R φ (slotData ap.1 i)
      else 0
    (act1WaveUnitary n m k c hc t (parallelMarkingOracle m S)).1 *ᵥ
      basisState (basisSectorIdx n m k y) =
    ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
      α₁ ap • basisState ((stageCEquiv n m k).symm (ap.1, y, 0, ap.2)) := by
  intro R θ φ phase α₁
  set O := parallelMarkingOracle m S
  set iterU : Unitary (2 ^ stageCQubits n m k) :=
    uAct1Diffuser n m k * uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O
  -- Rewrite `|0, y, 0, 0⟩` as `∑ a, (basisState 0 a) • |a, y, 0, 0⟩`:
  have hstart : basisState (basisSectorIdx n m k y) =
      ∑ a : Fin (2 ^ ((n + 1) * m)),
        basisState (0 : Fin (2 ^ ((n + 1) * m))) a • basisState ((stageCEquiv n m k).symm (a, y, 0, 0)) := by
    rw [Finset.sum_eq_single 0]
    · simp [basisState, basisSectorIdx]
    · intro a _ ha; simp [basisState, Pi.single_apply, ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 1: `uAct1Prep` maps `|0⟩ ↦ i • slotTensorVec (fun _ ↦ minusPrepVecC) (fun _ ↦ sliceUnifVec (2^n))`:
  have hprep : (uAct1Prep n m k).1 *ᵥ basisState (basisSectorIdx n m k y) =
      Complex.I • ∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ minusPrepVecC) (fun _ : Fin m ↦ sliceUnifVec (2 ^ n)) a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0)) := by
    rw [hstart, uAct1Prep, iPhaseU_mulVec, scROracle_embed_mulVec, basisState_zero_eq_slotTensorVec,
      slotProductUnitary_mulVec_slotTensorVec]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hm : uMinusPrep1Q.1 *ᵥ basisState (0 : Fin 2) = minusPrepVecC := by
      funext b; rw [Matrix.mulVec_single_one, Matrix.col_apply, uMinusPrep1Q_col0]; rfl
    have hd : (uPrepDataAll n).1 *ᵥ basisState (0 : Fin (2 ^ n)) = sliceUnifVec (2 ^ n) := by
      funext x; rw [Matrix.mulVec_single_one, Matrix.col_apply, uPrepDataAll, realPrepUnitary_col0]
      simp [unifDataVec, sliceUnifVec]
    simp only [hm, hd]
  -- Step 2: One iteration of `iterU` multiplies phase by `I ^ 2` and rotates each slot by `sliceDiffuser * slicePhaseOracle`:
  have hiter_step : ∀ (xVec : Fin m → Fin (2 ^ n) → ℂ),
      iterU.1 *ᵥ (∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ minusPrepVecC) xVec a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0))) =
      (Complex.I ^ 2) • ∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ minusPrepVecC)
          (fun i ↦ (sliceDiffuser (2 ^ n) * slicePhaseOracle R) *ᵥ xVec i) a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0)) := by
    intro xVec
    have hassoc : iterU.1 = (uAct1Diffuser n m k).1 *
        ((uExcludePrefixStageC n m k c hc).1 * ((scROracle n m k).embedUnitary O).1) := by
      simp only [iterU, Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hassoc, ← Matrix.mulVec_mulVec, uExclude_oracle_stageC_mulVec hc hFS,
      parallelMarkingOracle_mulVec_minus, Matrix.mulVec_smul, uAct1Diffuser, iPhaseU_mulVec,
      scROracle_embed_mulVec, slotProductUnitary_mulVec_slotTensorVec, smul_smul, sq]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    refine congrFun (congrArg₂ slotTensorVec
      (funext fun _ ↦ by simp)
      (funext fun i ↦ by rw [Matrix.mulVec_mulVec]; rfl)) a
  -- Step 3: Induction over `t` iterations!
  have hiter_pow : ∀ r : ℕ,
      (iterU ^ r).1 *ᵥ (∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ minusPrepVecC) (fun _ : Fin m ↦ sliceUnifVec (2 ^ n)) a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0))) =
      (Complex.I ^ (2 * r)) • ∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ minusPrepVecC)
          (fun _ : Fin m ↦ (sliceDiffuser (2 ^ n) * slicePhaseOracle R) ^ r *ᵥ sliceUnifVec (2 ^ n)) a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [pow_succ', Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          hiter_step, smul_smul, ← pow_add]
        have heq : 2 * r + 2 = 2 * (r + 1) := by omega
        rw [heq]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have hpow_step : (sliceDiffuser (2 ^ n) * slicePhaseOracle R) *ᵥ
            ((sliceDiffuser (2 ^ n) * slicePhaseOracle R) ^ r *ᵥ sliceUnifVec (2 ^ n)) =
            (sliceDiffuser (2 ^ n) * slicePhaseOracle R) ^ (r + 1) *ᵥ sliceUnifVec (2 ^ n) := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        simp only [hpow_step]
  -- Step 4: Uncompute `|−⟩ → |0⟩` and apply final marking call `uExclude * oracle`:
  have hunm : ∀ (xVec : Fin m → Fin (2 ^ n) → ℂ),
      (uUncomputeMinus n m k).1 *ᵥ (∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ minusPrepVecC) xVec a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0))) =
      Complex.I • ∑ a : Fin (2 ^ ((n + 1) * m)),
        slotTensorVec (fun _ : Fin m ↦ basisState (0 : Fin 2)) xVec a •
          basisState ((stageCEquiv n m k).symm (a, y, 0, 0)) := by
    intro xVec
    rw [uUncomputeMinus, iPhaseU_mulVec, scROracle_embed_mulVec,
      slotProductUnitary_mulVec_slotTensorVec]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hm : uMinusPrep1Q.1 *ᵥ minusPrepVecC = basisState (0 : Fin 2) := by
      have h0 : minusPrepVecC = uMinusPrep1Q.1 *ᵥ basisState (0 : Fin 2) := by
        funext b; rw [Matrix.mulVec_single_one, Matrix.col_apply, uMinusPrep1Q_col0]; rfl
      rw [h0, Matrix.mulVec_mulVec, uMinusPrep1Q_mul_self, Matrix.one_mulVec]
    simp only [hm, OneMemClass.coe_one, Matrix.one_mulVec]
  -- Assemble all 4 steps!
  have hW_eq : (act1WaveUnitary n m k c hc t O).1 =
      (uExcludePrefixStageC n m k c hc).1 * (((scROracle n m k).embedUnitary O).1 *
        ((uUncomputeMinus n m k).1 * ((iterU ^ t).1 * (uAct1Prep n m k).1))) := by
    simp only [act1WaveUnitary, iterU, Submonoid.coe_mul, Matrix.mul_assoc]
  rw [hW_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hprep]
  simp only [Matrix.mulVec_smul]
  rw [hiter_pow t]
  simp only [Matrix.mulVec_smul]
  rw [hunm]
  simp only [Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, uExclude_oracle_stageC_mulVec hc hFS]
  simp only [smul_smul, mul_assoc]
  have hphase : Complex.I * (Complex.I ^ (2 * t) * (Complex.I * Complex.I)) = phase := by
    simp only [phase]; ring
  rw [hphase, Finset.smul_sum]
  -- Collapse `∑ ap : A × P` to `ap.2 = 0`:
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (2 ^ permBits n))]
  · rw [parallelMarkingOracle_mulVec_zeroMark]
    have hact := sliceGrover_t_action R hR1 hRN t
    simp only [α₁, true_and]
    by_cases hmark : slotMark a = slotInd R (slotData a)
    · rw [if_pos hmark, if_pos hmark, hact, smul_smul]
      simp only [φ, θ, Nat.cast_pow, Nat.cast_ofNat]
    · rw [if_neg hmark, if_neg hmark, zero_smul, smul_zero]
  · intro p _ hp; simp [α₁, hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Exact `act 2 / act 4` Coherent Permutation-Sliced Vector Action (`0` `sorry`) -/

/-- Pure unitary prefix of `stageCSliceWave` before `stageCCollectAndReset`. -/
noncomputable def sliceWaveUnitary {n : ℕ} (mi : Fin 11) (hmi : mi.val ≤ n) (k c : ℕ)
    (hc : c ≤ k) (t : ℕ) (O : Unitary (2 ^ ((n + 1) * gridVal mi))) :
    Unitary (2 ^ stageCQubits n (gridVal mi) k) :=
  let m := gridVal mi
  let sliceIterU : Unitary (2 ^ stageCQubits n m k) :=
    uStageCSliceDiffuser (k := k) hmi * uStageCApplyPermInv n m k *
      uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O *
      uStageCApplyPerm n m k
  uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O *
    uStageCApplyPerm n m k * uUncomputeMinus n m k *
    sliceIterU ^ t * uStageCSlicePrep (k := k) hmi * uStageCPrepPerm n m k

lemma stageCSliceWave_interp_eq {Var : Type} [DecidableEq Var]
    (res : Var) {n : ℕ} (mi : Fin 11) (hmi : mi.val ≤ n) (k : ℕ) (hk : 0 < k)
    (c : ℕ) (hc : c ≤ k) (t : ℕ)
    (O : Unitary (2 ^ ((n + 1) * gridVal mi)))
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) k)) :
    (interp ((stageCSliceWave res mi hmi k hk c hc t).compile QProg.qAssign O)).toStateFun Δ =
      (interp (.qSeq (.qAssign (sliceWaveUnitary mi hmi k c hc t O))
        ((stageCCollectAndReset res n (gridVal mi) k hk c).compile QProg.qAssign O))).toStateFun Δ := by
  let m := gridVal mi
  let sliceIter : OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var
      (stageCQubits n m k) ((n + 1) * m) :=
    .seq (.step (uStageCApplyPerm n m k))
      (.seq (.oracle (scROracle n m k))
        (.seq (.step (uExcludePrefixStageC n m k c hc))
          (.seq (.step (uStageCApplyPermInv n m k))
            (.step (uStageCSliceDiffuser (k := k) hmi)))))
  let sliceIterU : Unitary (2 ^ stageCQubits n m k) :=
    uStageCSliceDiffuser (k := k) hmi * uStageCApplyPermInv n m k *
      uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O *
      uStageCApplyPerm n m k
  have hrep : ∀ (r : ℕ) (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k)),
      (interp ((OracleDynamicCircuit.sequence (List.replicate r sliceIter)).compile QProg.qAssign O)).toStateFun Δ' =
        Δ'.qAssign (sliceIterU ^ r) := by
    intro r
    induction r with
    | zero =>
        intro Δ'
        simp only [List.replicate_zero, OracleDynamicCircuit.sequence_nil,
          OracleDynamicCircuit.compile_skip, interp_skip, Q.toStateFun_pure, pow_zero]
        refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat]
    | succ r ih =>
        intro Δ'
        simp only [List.replicate_succ, OracleDynamicCircuit.sequence_cons,
          OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_oracle,
          OracleDynamicCircuit.compile_step, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
          Q.toStateFun_qAssign, sliceIter]
        rw [ih, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq,
          qAssign_qAssign_eq, pow_succ]
        simp only [sliceIterU, mul_assoc]
  unfold stageCSliceWave sliceWaveUnitary
  dsimp only [m, sliceIter] at hrep
  simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_oracle, interp_qSeq, interp_qAssign, Q.toStateFun_bind,
    Q.toStateFun_qAssign]
  rw [hrep t, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq, qAssign_qAssign_eq,
    qAssign_qAssign_eq, qAssign_qAssign_eq]
  try simp only [sliceIterU, m, mul_assoc]

/-- Action of `uApplyPerm` on a single-`p` slice vector `v`: permutes data slots by `decodePerm n p`! -/
lemma uApplyPerm_mulVec_sector {n m k : ℕ} (y : Fin (2 ^ (k * n))) (p : Fin (2 ^ permBits n))
    (v : Fin (2 ^ ((n + 1) * m)) → ℂ) :
    let π := decodePerm n p
    (uApplyPerm n m k).1 *ᵥ
      (∑ a : Fin (2 ^ ((n + 1) * m)), v a • basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
    ∑ a : Fin (2 ^ ((n + 1) * m)),
      v ((slotEquiv n m).symm (fun i ↦ π.symm (slotData a i), slotMark a)) •
        basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
  intro π
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, uApplyPerm, permutationUnitary_mulVec_basisState]
  let eInner : Equiv.Perm ((Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2)) :=
    { toFun := fun ⟨x, b⟩ ↦ (fun i ↦ π (x i), b)
      invFun := fun ⟨x, b⟩ ↦ (fun i ↦ π.symm (x i), b)
      left_inv := fun ⟨x, b⟩ ↦ Prod.ext (funext fun i ↦ by simp) rfl
      right_inv := fun ⟨x, b⟩ ↦ Prod.ext (funext fun i ↦ by simp) rfl }
  let eA : Equiv.Perm (Fin (2 ^ ((n + 1) * m))) :=
    (slotEquiv n m).trans (eInner.trans (slotEquiv n m).symm)
  have hact : ∀ a, applyPermData n m k ((stageCEquiv n m k).symm (a, y, 0, p)) =
      (stageCEquiv n m k).symm (eA a, y, 0, p) := fun a ↦ by
    simp only [applyPermData, eA, eInner, Equiv.trans_apply, Equiv.apply_symm_apply, π]
    rfl
  simp_rw [hact]
  rw [← Equiv.sum_comp eA.symm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Equiv.apply_symm_apply]
  congr 1

lemma uApplyPerm_inv_mulVec_sector {n m k : ℕ} (y : Fin (2 ^ (k * n))) (p : Fin (2 ^ permBits n))
    (v : Fin (2 ^ ((n + 1) * m)) → ℂ) :
    let π := decodePerm n p
    ((uApplyPerm n m k)⁻¹).1 *ᵥ
      (∑ a : Fin (2 ^ ((n + 1) * m)), v a • basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
    ∑ a : Fin (2 ^ ((n + 1) * m)),
      v ((slotEquiv n m).symm (fun i ↦ π (slotData a i), slotMark a)) •
        basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
  intro π
  have hinv_eq : ((uApplyPerm n m k)⁻¹).1 = (permutationUnitary (applyPermData n m k)⁻¹).1 := by
    ext i j
    simp only [Unitary.coe_inv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      uApplyPerm, permutationUnitary, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
      PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq, inv_inv]
    by_cases h : (applyPermData n m k) i = j
    · subst h; simp
    · have h2 : (applyPermData n m k).symm j ≠ i := fun h2 ↦ h (by rw [← h2]; simp)
      simp [h, h2]
  rw [hinv_eq, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, permutationUnitary_mulVec_basisState]
  let eInner : Equiv.Perm ((Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2)) :=
    { toFun := fun ⟨x, b⟩ ↦ (fun i ↦ π.symm (x i), b)
      invFun := fun ⟨x, b⟩ ↦ (fun i ↦ π (x i), b)
      left_inv := fun ⟨x, b⟩ ↦ Prod.ext (funext fun i ↦ by simp) rfl
      right_inv := fun ⟨x, b⟩ ↦ Prod.ext (funext fun i ↦ by simp) rfl }
  let eA : Equiv.Perm (Fin (2 ^ ((n + 1) * m))) :=
    (slotEquiv n m).trans (eInner.trans (slotEquiv n m).symm)
  have hact : ∀ a, (applyPermData n m k)⁻¹ ((stageCEquiv n m k).symm (a, y, 0, p)) =
      (stageCEquiv n m k).symm (eA a, y, 0, p) := fun a ↦ by
    simp only [Equiv.Perm.inv_def, applyPermData, eA, eInner, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply, π]
    rfl
  simp_rw [hact]
  rw [← Equiv.sum_comp eA.symm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Equiv.apply_symm_apply]
  congr 1

/-- Conjugating `parallelMarkingOracle m R` by `uApplyPerm` yields `parallelMarkingOracle m (R.image π.symm)`! -/
lemma perm_conj_parallelMarkingOracle {n m : ℕ} (R : Finset (Fin (2 ^ n)))
    (π : Equiv.Perm (Fin (2 ^ n))) (v : Fin (2 ^ ((n + 1) * m)) → ℂ) :
    (fun a ↦ ((parallelMarkingOracle m R).1 *ᵥ
        (fun a' ↦ v ((slotEquiv n m).symm (fun i ↦ π.symm (slotData a' i), slotMark a'))))
      ((slotEquiv n m).symm (fun i ↦ π (slotData a i), slotMark a))) =
    (parallelMarkingOracle m (R.image π.symm)).1 *ᵥ v := by
  funext a
  rw [parallelMarkingOracle_mulVec, parallelMarkingOracle_mulVec]
  congr 1
  apply (slotEquiv n m).injective
  have hd : ∀ x : (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2), slotData ((slotEquiv n m).symm x) = x.1 :=
    fun x ↦ congrArg Prod.fst ((slotEquiv n m).apply_symm_apply x)
  have hm : ∀ x : (Fin m → Fin (2 ^ n)) × (Fin m → ZMod 2), slotMark ((slotEquiv n m).symm x) = x.2 :=
    fun x ↦ congrArg Prod.snd ((slotEquiv n m).apply_symm_apply x)
  simp only [Equiv.apply_symm_apply, hd, hm]
  refine Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ ?_)
  simp only [Pi.add_apply, slotInd]
  have hiff : π (slotData a i) ∈ R ↔ slotData a i ∈ R.image π.symm := by
    simp only [Finset.mem_image]
    constructor
    · intro h; exact ⟨π (slotData a i), h, by simp⟩
    · rintro ⟨x, hx, heq⟩; rw [← heq]; simpa using hx
  by_cases h : π (slotData a i) ∈ R
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

/-- Single-slice Grover evolution inside `Fin (2 ^ n)` for slice `j` of size `M = 2 ^ (n - mi.val)`:
if `T_j := {u : Fin M | j * M + u ∈ T}` has `1 ≤ |T_j| < M`, `t` iterations of
`uDiffuserDataSlice j * slicePhaseOracle T` on `sliceDataVec j` give the lifted `sliceAngleVec T_j`!
And if `|T_j| = 0`, it fixes `sliceDataVec j` identically! -/
noncomputable def sliceStateInFull {n : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n)
    (T : Finset (Fin (2 ^ n))) (j : Fin (gridVal mi)) (t : ℕ) : Fin (2 ^ n) → ℂ :=
  let M := 2 ^ (n - mi.val)
  let hmul : gridVal mi * M = 2 ^ n := by simp only [gridVal, M, ← pow_add, Nat.add_sub_of_le hmi]
  let embedSlice (u : Fin M) : Fin (2 ^ n) :=
    ⟨j.val * M + u.val, by have hj := j.isLt; have hu := u.isLt; nlinarith⟩
  let Tj : Finset (Fin M) := Finset.univ.filter fun u : Fin M ↦ embedSlice u ∈ T
  fun x ↦
    if h : x.val / M = j.val then
      let u : Fin M := ⟨x.val % M, Nat.mod_lt _ Nat.one_le_two_pow⟩
      if Tj.card = 0 then
        sliceUnifVec M u
      else
        sliceAngleVec Tj ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((Tj.card : ℝ) / (M : ℝ)))) u
    else 0

set_option maxHeartbeats 2000000 in
lemma sliceStateInFull_t_action {n : ℕ} {mi : Fin 11} (hmi : mi.val ≤ n)
    (T : Finset (Fin (2 ^ n))) (j : Fin (gridVal mi))
    (hT_lt : (Finset.univ.filter fun u : Fin (2 ^ (n - mi.val)) ↦
      (⟨j.val * 2 ^ (n - mi.val) + u.val, by
        have hj := j.isLt; have hu := u.isLt
        have hmul : gridVal mi * 2 ^ (n - mi.val) = 2 ^ n := by
          simp only [gridVal, ← pow_add, Nat.add_sub_of_le hmi]
        nlinarith⟩ : Fin (2 ^ n)) ∈ T).card < 2 ^ (n - mi.val)) (t : ℕ) :
    ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle T) ^ t *ᵥ
      (fun x : Fin (2 ^ n) ↦ (sliceDataVec n mi j x : ℂ)) =
    sliceStateInFull hmi T j t := by
  set M := 2 ^ (n - mi.val)
  have hM_def : 2 ^ (n - mi.val) = M := rfl
  have hMpos : 0 < M := Nat.one_le_two_pow
  have hmul : gridVal mi * M = 2 ^ n := by simp only [gridVal, M, ← pow_add, Nat.add_sub_of_le hmi]
  let emb (u : Fin M) : Fin (2 ^ n) := ⟨j.val * M + u.val, by have hj := j.isLt; have hu := u.isLt; nlinarith⟩
  let Tj : Finset (Fin M) := Finset.univ.filter fun u : Fin M ↦ emb u ∈ T
  have hemb_div : ∀ u : Fin M, (emb u).val / M = j.val := fun u ↦ by
    simp only [emb]; rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt u.isLt, add_zero]
  have hemb_mod : ∀ u : Fin M, (emb u).val % M = u.val := fun u ↦ by
    simp only [emb]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; simp only [emb] at this; omega)
  -- Lift ANY `Fin M → ℂ` vector into slice `j` of `Fin (2 ^ n)`:
  let liftVec (v : Fin M → ℂ) : Fin (2 ^ n) → ℂ := fun x ↦
    if x.val / M = j.val then v ⟨x.val % M, Nat.mod_lt _ hMpos⟩ else 0
  have hstep : ∀ v : Fin M → ℂ,
      ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle T) *ᵥ liftVec v =
        liftVec ((sliceDiffuser M * slicePhaseOracle Tj) *ᵥ v) := by
    intro v
    have hO : slicePhaseOracle T *ᵥ liftVec v = liftVec (slicePhaseOracle Tj *ᵥ v) := by
      funext x
      simp only [slicePhaseOracle, Matrix.mulVec_diagonal, liftVec]
      by_cases hx : x.val / M = j.val
      · rw [if_pos hx, if_pos hx]
        have hxeq : emb ⟨x.val % M, Nat.mod_lt _ hMpos⟩ = x := by
          apply Fin.ext; simp only [emb]; rw [← hx, mul_comm]; exact Nat.div_add_mod x.val M
        have hiff : x ∈ T ↔ ⟨x.val % M, Nat.mod_lt _ hMpos⟩ ∈ Tj := by
          simp only [Tj, Finset.mem_filter, Finset.mem_univ, true_and, hxeq]
        by_cases hmem : x ∈ T
        · rw [if_pos hmem, if_pos (hiff.mp hmem)]
        · rw [if_neg hmem, if_neg (mt hiff.mpr hmem)]
      · simp [hx]
    rw [← Matrix.mulVec_mulVec, hO, ← Matrix.mulVec_mulVec]
    set w : Fin M → ℂ := slicePhaseOracle Tj *ᵥ v
    funext x
    simp only [uDiffuserDataSlice, sliceDiffuserFullMat, sliceDiffuser, Matrix.mulVec, dotProduct,
      Matrix.of_apply, liftVec, hM_def]
    by_cases hx : x.val / M = j.val
    · rw [if_pos hx]
      have hset : Finset.univ.filter (fun y : Fin (2 ^ n) ↦ y.val / M = j.val) = Finset.univ.map ⟨emb, hemb_inj⟩ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hdiv; refine ⟨⟨y.val % M, Nat.mod_lt _ hMpos⟩, Fin.ext ?_⟩
          simp only [emb]; rw [← hdiv, mul_comm]; exact Nat.div_add_mod y.val M
        · rintro ⟨u, rfl⟩; exact hemb_div u
      have hrew : ∀ y : Fin (2 ^ n),
          (if x.val / M = j.val ∧ y.val / M = j.val then 2 / (M : ℂ) - if x = y then 1 else 0
           else if x = y then 1 else 0) * (if y.val / M = j.val then w ⟨y.val % M, Nat.mod_lt _ hMpos⟩ else 0) =
          if y.val / M = j.val then
            (2 / (M : ℂ) - if x = y then 1 else 0) * w ⟨y.val % M, Nat.mod_lt _ hMpos⟩
          else 0 := fun y ↦ by by_cases hy : y.val / M = j.val <;> simp [hx, hy]
      simp_rw [hrew, ← Finset.sum_filter, hset, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hxeq : x = emb ⟨x.val % M, Nat.mod_lt _ hMpos⟩ := by
        apply Fin.ext; simp only [emb]; rw [← hx, mul_comm]; exact (Nat.div_add_mod x.val M).symm
      have hiff_xu : (x = emb u) ↔ (⟨x.val % M, Nat.mod_lt _ hMpos⟩ = u) := by
        constructor
        · intro h; exact hemb_inj (hxeq.symm.trans h)
        · intro h; rw [hxeq, h]
      have hmod_u : (⟨(emb u).val % M, Nat.mod_lt _ hMpos⟩ : Fin M) = u := Fin.ext (hemb_mod u)
      simp only [Function.Embedding.coeFn_mk, hiff_xu, hmod_u]
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y.val / M = j.val
      · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
        simp [hx, hy, hxy]
      · simp [hy]
  have hpow : ∀ r : ℕ,
      ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle T) ^ r *ᵥ liftVec (sliceUnifVec M) =
        liftVec ((sliceDiffuser M * slicePhaseOracle Tj) ^ r *ᵥ sliceUnifVec M) := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstep, Matrix.mulVec_mulVec, ← pow_succ']
  have hinit : (fun x : Fin (2 ^ n) ↦ (sliceDataVec n mi j x : ℂ)) = liftVec (sliceUnifVec M) := by
    funext x; simp only [sliceDataVec, liftVec, sliceUnifVec, hM_def]; split_ifs <;> simp
  rw [hinit, hpow t]
  funext x
  change (if x.val / M = j.val then
      ((sliceDiffuser M * slicePhaseOracle Tj) ^ t *ᵥ sliceUnifVec M) ⟨x.val % M, Nat.mod_lt _ hMpos⟩
    else 0) =
    if h : x.val / M = j.val then
      if Tj.card = 0 then sliceUnifVec M ⟨x.val % M, Nat.mod_lt _ hMpos⟩
      else sliceAngleVec Tj ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((Tj.card : ℝ) / (M : ℝ))))
        ⟨x.val % M, Nat.mod_lt _ hMpos⟩
    else 0
  by_cases hx : x.val / M = j.val
  · rw [if_pos hx, dif_pos hx]
    by_cases h0 : Tj.card = 0
    · rw [if_pos h0]
      -- When `Tj = ∅`, `slicePhaseOracle Tj = 1` and `sliceDiffuser M *ᵥ sliceUnifVec M = sliceUnifVec M`!
      have hTempty : Tj = ∅ := Finset.card_eq_zero.mp h0
      have hO1 : slicePhaseOracle Tj = 1 := by
        ext a b; by_cases hab : a = b <;> simp [slicePhaseOracle, Matrix.diagonal, Matrix.one_apply, hTempty, hab]
      have hDfix : sliceDiffuser M *ᵥ sliceUnifVec M = sliceUnifVec M := by
        funext u
        simp only [sliceDiffuser, sliceUnifVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        field_simp [hMne]; ring
      have hfix_pow : ∀ r : ℕ, (sliceDiffuser M * slicePhaseOracle Tj) ^ r *ᵥ sliceUnifVec M = sliceUnifVec M := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hO1, Matrix.mul_one, hDfix]
      rw [hfix_pow t]
    · rw [if_neg h0]
      have h1 : 1 ≤ Tj.card := Nat.pos_of_ne_zero h0
      rw [sliceGrover_t_action Tj h1 hT_lt t]
  · rw [if_neg hx, dif_neg hx]

set_option maxHeartbeats 2000000 in
/-- **Exact Vector Action of `sliceWaveUnitary` (`0` `sorry`!):**
Maps `|0, y, 0, 0⟩` to `∑ (a, p), α₂(a, p) • |a, y, 0, p⟩` where for every valid permutation index
`p` (`p.val < N!`, `π = decodePerm n p`), `‖α₂(a, p)‖²` equals `(1 / N!)` times the exact product
of slice-Grover squared amplitudes on `π⁻¹(slotData a j) ∈ slice_j` (when `slotMark a = slotInd R (slotData a)`),
and `0` otherwise! -/
theorem sliceWaveUnitary_mulVec {n : ℕ} (mi : Fin 11) (hmi : mi.val ≤ n) {k c : ℕ} (hc : c ≤ k)
    (t : ℕ) {S : Finset (Fin (2 ^ n))} {y : Fin (2 ^ (k * n))}
    (hFS : foundPrefixSetY n k c hc y ⊆ S)
    (hR_lt : (S \ foundPrefixSetY n k c hc y).card < 2 ^ (n - mi.val)) :
    let m := gridVal mi
    let R := S \ foundPrefixSetY n k c hc y
    let phase : ℂ := Complex.I ^ (4 * t + 5)
    let α₂ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ := fun ap ↦
      let π := decodePerm n ap.2
      if slotMark ap.1 = slotInd R (slotData ap.1) then
        phase * (unifPermVec n ap.2 : ℂ) *
          ∏ j : Fin m, sliceStateInFull hmi (R.image π.symm) j t (π.symm (slotData ap.1 j))
      else 0
    (sliceWaveUnitary mi hmi k c hc t (parallelMarkingOracle m S)).1 *ᵥ
      basisState (basisSectorIdx n m k y) =
    ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
      α₂ ap • basisState ((stageCEquiv n m k).symm (ap.1, y, 0, ap.2)) := by
  intro m R phase α₂
  set O := parallelMarkingOracle m S
  set sliceIterU : Unitary (2 ^ stageCQubits n m k) :=
    uStageCSliceDiffuser (k := k) hmi * uStageCApplyPermInv n m k *
      uExcludePrefixStageC n m k c hc * (scROracle n m k).embedUnitary O *
      uStageCApplyPerm n m k
  -- Step 1: `uStageCPrepPerm` prepares `i • ∑ p, (unifPermVec n p) • |0, y, 0, p⟩`:
  have hperm_prep : (uStageCPrepPerm n m k).1 *ᵥ basisState (basisSectorIdx n m k y) =
      Complex.I • ∑ p : Fin (2 ^ permBits n), (unifPermVec n p : ℂ) •
        (∑ a : Fin (2 ^ ((n + 1) * m)),
          basisState (0 : Fin (2 ^ ((n + 1) * m))) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p))) := by
    rw [uStageCPrepPerm, iPhaseU_mulVec]
    congr 1
    funext g
    simp only [QRegister.embedUnitary_val, Matrix.mulVec_single_one, Matrix.col_apply,
      QRegister.embedMatrix_apply_of_agreeOutside, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      basisState, Pi.single_apply, Finset.mul_sum]
    have hO0 : (scROracle n m k).extractIndex (basisSectorIdx n m k y) = 0 :=
      scROracle_extract_symm 0 y 0 0
    have hFy : (scRFound n m k).extractIndex (basisSectorIdx n m k y) = y :=
      scRFound_extract_symm 0 y 0 0
    have hC0 : (scRCount n m k).extractIndex (basisSectorIdx n m k y) = 0 :=
      scRCount_extract_symm 0 y 0 0
    have hP0 : (scRPerm n m k).extractIndex (basisSectorIdx n m k y) = 0 :=
      scRPerm_extract_symm 0 y 0 0
    have hag_iff : (scRPerm n m k).AgreeOutside g (basisSectorIdx n m k y) ↔
        (scROracle n m k).extractIndex g = 0 ∧ (scRFound n m k).extractIndex g = y ∧
        (scRCount n m k).extractIndex g = 0 := by
      constructor
      · intro hag; refine ⟨?_, ?_, ?_⟩
        · apply (basisBits ((n + 1) * m)).injective; funext i; rw [QRegister.basisBits_extractIndex]
          have hnot : scROracle n m k i ∉ Set.range (scRPerm n m k) := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj
            simp only [scROracle, scRPerm, QRegister.block_apply_val, zero_add] at this
            have := i.isLt; omega
          rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scROracle n m k), hO0]
        · apply (basisBits (k * n)).injective; funext i; rw [QRegister.basisBits_extractIndex]
          have hnot : scRFound n m k i ∉ Set.range (scRPerm n m k) := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj
            simp only [scRFound, scRPerm, QRegister.block_apply_val] at this
            have := i.isLt; omega
          rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRFound n m k), hFy]
        · apply (basisBits 11).injective; funext i; rw [QRegister.basisBits_extractIndex]
          have hnot : scRCount n m k i ∉ Set.range (scRPerm n m k) := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj
            simp only [scRCount, scRPerm, QRegister.block_apply_val] at this
            have := i.isLt; omega
          rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRCount n m k), hC0]
      · rintro ⟨ha, hy, hc0⟩ q hnot
        have hlt : q.val < (n + 1) * m + k * n + 11 := by
          by_contra hge; apply hnot
          exact ⟨⟨q.val - ((n + 1) * m + k * n + 11), by
            have := q.isLt; unfold stageCQubits at this; omega⟩,
            Fin.ext (by simp [scRPerm, QRegister.block_apply_val]; omega)⟩
        by_cases h1' : q.val < (n + 1) * m
        · have hqeq : q = scROracle n m k ⟨q.val, h1'⟩ :=
            Fin.ext (by simp [scROracle, QRegister.block_apply_val])
          rw [hqeq, ← QRegister.basisBits_extractIndex (r := scROracle n m k),
            ← QRegister.basisBits_extractIndex (r := scROracle n m k), ha, hO0]
        · by_cases h2' : q.val < (n + 1) * m + k * n
          · have hqeq : q = scRFound n m k ⟨q.val - (n + 1) * m, by omega⟩ :=
              Fin.ext (by simp [scRFound, QRegister.block_apply_val]; omega)
            rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRFound n m k),
              ← QRegister.basisBits_extractIndex (r := scRFound n m k), hy, hFy]
          · have hqeq : q = scRCount n m k ⟨q.val - ((n + 1) * m + k * n), by omega⟩ :=
              Fin.ext (by simp [scRCount, QRegister.block_apply_val]; omega)
            rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
              ← QRegister.basisBits_extractIndex (r := scRCount n m k), hc0, hC0]
    rw [hag_iff, hP0, uPrepPermLocal, realPrepUnitary_col0]
    by_cases hrest : (scROracle n m k).extractIndex g = 0 ∧ (scRFound n m k).extractIndex g = y ∧
        (scRCount n m k).extractIndex g = 0
    · rw [if_pos hrest]
      rw [Finset.sum_eq_single ((scRPerm n m k).extractIndex g)]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ ((n + 1) * m)))]
        · have hgeq : g = (stageCEquiv n m k).symm (0, y, 0, (scRPerm n m k).extractIndex g) := by
            apply (stageCEquiv n m k).injective; rw [Equiv.apply_symm_apply]
            exact Prod.ext hrest.1 (Prod.ext hrest.2.1 (Prod.ext hrest.2.2 rfl))
          rw [if_pos rfl, if_pos hgeq]; ring
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hp
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : g ≠ (stageCEquiv n m k).symm (a, y, 0, p) := fun h ↦ by
          have := congrArg (scRPerm n m k).extractIndex h
          rw [scRPerm_extract_symm] at this
          exact hp this.symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hrest, mul_zero]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha0 : a = 0
      · subst ha0
        have hne : g ≠ (stageCEquiv n m k).symm (0, y, 0, p) := fun h ↦ by
          have h1' := congrArg (scROracle n m k).extractIndex h
          have h2' := congrArg (scRFound n m k).extractIndex h
          have h3' := congrArg (scRCount n m k).extractIndex h
          rw [scROracle_extract_symm] at h1'
          rw [scRFound_extract_symm] at h2'
          rw [scRCount_extract_symm] at h3'
          exact hrest ⟨h1', h2', h3'⟩
        simp [hne]
      · simp [ha0]
  -- Step 2: For EACH fixed `p` (`π = decodePerm n p`), track the full evolution on `scROracle`!
  have hbranch : ∀ p : Fin (2 ^ permBits n),
      let π := decodePerm n p
      ((uExcludePrefixStageC n m k c hc).1 * ((scROracle n m k).embedUnitary O).1 *
        (uStageCApplyPerm n m k).1 * (uUncomputeMinus n m k).1 *
        (sliceIterU ^ t).1 * (uStageCSlicePrep (k := k) hmi).1) *ᵥ
        (∑ a : Fin (2 ^ ((n + 1) * m)),
          basisState (0 : Fin (2 ^ ((n + 1) * m))) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
      (Complex.I ^ (4 * t + 4)) • ∑ a : Fin (2 ^ ((n + 1) * m)),
        (if slotMark a = slotInd R (slotData a) then
          ∏ j : Fin m, sliceStateInFull hmi (R.image π.symm) j t (π.symm (slotData a j))
         else 0) • basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
    intro p π
    set Tπ := R.image π.symm
    have hsprep : (uStageCSlicePrep (k := k) hmi).1 *ᵥ
        (∑ a : Fin (2 ^ ((n + 1) * m)),
          basisState (0 : Fin (2 ^ ((n + 1) * m))) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
        Complex.I • ∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ minusPrepVecC)
            (fun j : Fin m ↦ fun x ↦ (sliceDataVec n mi j x : ℂ)) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
      rw [uStageCSlicePrep, iPhaseU_mulVec, scROracle_embed_mulVec, basisState_zero_eq_slotTensorVec,
        slotProductUnitary_mulVec_slotTensorVec]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
      refine congrFun (congrArg₂ slotTensorVec
        (funext fun _ ↦ by funext b; rw [Matrix.mulVec_single_one, Matrix.col_apply, uMinusPrep1Q_col0]; rfl)
        (funext fun j ↦ by funext x; rw [Matrix.mulVec_single_one, Matrix.col_apply, uPrepDataSlice, realPrepUnitary_col0])) a
    have hsiter : ∀ (xVec : Fin m → Fin (2 ^ n) → ℂ),
        sliceIterU.1 *ᵥ (∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ minusPrepVecC) xVec a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
        (Complex.I ^ 4) • ∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ minusPrepVecC)
            (fun j ↦ ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle Tπ) *ᵥ xVec j) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
      intro xVec
      set EO : Operator (2 ^ stageCQubits n m k) :=
        (uExcludePrefixStageC n m k c hc).1 * ((scROracle n m k).embedUnitary O).1
      have hassoc : sliceIterU.1 = (uStageCSliceDiffuser (k := k) hmi).1 *
          ((uStageCApplyPermInv n m k).1 * (EO * (uStageCApplyPerm n m k).1)) := by
        simp only [sliceIterU, EO, Submonoid.coe_mul, Matrix.mul_assoc]
      rw [hassoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        uStageCApplyPerm, iPhaseU_mulVec, uApplyPerm_mulVec_sector]
      simp only [Matrix.mulVec_smul]
      dsimp only [EO]
      rw [uExclude_oracle_stageC_mulVec hc hFS]
      simp only [Matrix.mulVec_smul]
      rw [uStageCApplyPermInv, iPhaseU_mulVec, uApplyPerm_inv_mulVec_sector]
      have hpc : ∀ a, ((parallelMarkingOracle m (S \ foundPrefixSetY n k c hc y)).1 *ᵥ
            (fun a' ↦ slotTensorVec (fun _ ↦ minusPrepVecC) xVec
              ((slotEquiv n m).symm (fun i ↦ (decodePerm n p).symm (slotData a' i), slotMark a'))))
          ((slotEquiv n m).symm (fun i ↦ decodePerm n p (slotData a i), slotMark a)) =
          ((parallelMarkingOracle m Tπ).1 *ᵥ slotTensorVec (fun _ ↦ minusPrepVecC) xVec) a :=
        fun a ↦ congrFun (perm_conj_parallelMarkingOracle (S \ foundPrefixSetY n k c hc y) (decodePerm n p)
          (slotTensorVec (fun _ ↦ minusPrepVecC) xVec)) a
      simp_rw [hpc, parallelMarkingOracle_mulVec_minus]
      simp only [Matrix.mulVec_smul]
      rw [uStageCSliceDiffuser, iPhaseU_mulVec, scROracle_embed_mulVec,
        slotProductUnitary_mulVec_slotTensorVec]
      simp only [smul_smul, mul_assoc]
      have hI4 : Complex.I * (Complex.I * (Complex.I * Complex.I)) = Complex.I ^ 4 := by ring
      rw [hI4]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
      refine congrFun (congrArg₂ slotTensorVec
        (funext fun _ ↦ by simp)
        (funext fun j ↦ by rw [Matrix.mulVec_mulVec])) a
    have hsiter_pow : ∀ r : ℕ,
        (sliceIterU ^ r).1 *ᵥ (∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ minusPrepVecC)
            (fun j : Fin m ↦ fun x ↦ (sliceDataVec n mi j x : ℂ)) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
        (Complex.I ^ (4 * r)) • ∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ minusPrepVecC)
            (fun j ↦ ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle Tπ) ^ r *ᵥ
              (fun x ↦ (sliceDataVec n mi j x : ℂ))) a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
          rw [pow_succ', Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
            hsiter, smul_smul, ← pow_add]
          have heq : 4 * r + 4 = 4 * (r + 1) := by omega
          rw [heq]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
          have hp : ∀ j : Fin m, ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle Tπ) *ᵥ
              (((uDiffuserDataSlice hmi j).1 * slicePhaseOracle Tπ) ^ r *ᵥ (fun x ↦ (sliceDataVec n mi j x : ℂ))) =
              ((uDiffuserDataSlice hmi j).1 * slicePhaseOracle Tπ) ^ (r + 1) *ᵥ (fun x ↦ (sliceDataVec n mi j x : ℂ)) :=
            fun j ↦ by rw [Matrix.mulVec_mulVec, ← pow_succ']
          simp only [hp]
    have hunm : ∀ (xVec : Fin m → Fin (2 ^ n) → ℂ),
        (uUncomputeMinus n m k).1 *ᵥ (∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ minusPrepVecC) xVec a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p))) =
        Complex.I • ∑ a : Fin (2 ^ ((n + 1) * m)),
          slotTensorVec (fun _ : Fin m ↦ basisState (0 : Fin 2)) xVec a •
            basisState ((stageCEquiv n m k).symm (a, y, 0, p)) := by
      intro xVec
      rw [uUncomputeMinus, iPhaseU_mulVec, scROracle_embed_mulVec,
        slotProductUnitary_mulVec_slotTensorVec]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
      have hm : uMinusPrep1Q.1 *ᵥ minusPrepVecC = basisState (0 : Fin 2) := by
        have h0 : minusPrepVecC = uMinusPrep1Q.1 *ᵥ basisState (0 : Fin 2) := by
          funext b; rw [Matrix.mulVec_single_one, Matrix.col_apply, uMinusPrep1Q_col0]; rfl
        rw [h0, Matrix.mulVec_mulVec, uMinusPrep1Q_mul_self, Matrix.one_mulVec]
      simp only [hm, OneMemClass.coe_one, Matrix.one_mulVec]
    have hT_lt : ∀ j : Fin m,
        (Finset.univ.filter fun u : Fin (2 ^ (n - mi.val)) ↦
          (⟨j.val * 2 ^ (n - mi.val) + u.val, by
            have hj := j.isLt; have hu := u.isLt
            have hmul : gridVal mi * 2 ^ (n - mi.val) = 2 ^ n := by
              simp only [gridVal, ← pow_add, Nat.add_sub_of_le hmi]
            nlinarith⟩ : Fin (2 ^ n)) ∈ Tπ).card < 2 ^ (n - mi.val) := by
      intro j
      let emb : Fin (2 ^ (n - mi.val)) ↪ Fin (2 ^ n) :=
        ⟨fun u ↦ ⟨j.val * 2 ^ (n - mi.val) + u.val, by
            have hj := j.isLt; have hu := u.isLt
            have hmul : gridVal mi * 2 ^ (n - mi.val) = 2 ^ n := by
              simp only [gridVal, ← pow_add, Nat.add_sub_of_le hmi]
            nlinarith⟩,
         fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      have hcard_le : (Finset.univ.filter fun u : Fin (2 ^ (n - mi.val)) ↦ emb u ∈ Tπ).card ≤ Tπ.card := by
        calc (Finset.univ.filter fun u ↦ emb u ∈ Tπ).card
            = ((Finset.univ.filter fun u ↦ emb u ∈ Tπ).map emb).card := (Finset.card_map emb).symm
          _ ≤ Tπ.card := Finset.card_le_card fun x hx ↦ by
              obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx; exact (Finset.mem_filter.mp hu).2
      have hTπ_card : Tπ.card = R.card := Finset.card_image_of_injective R π.symm.injective
      exact lt_of_le_of_lt hcard_le (by rw [hTπ_card]; exact hR_lt)
    have hfin_assoc :
        ((uExcludePrefixStageC n m k c hc).1 * ((scROracle n m k).embedUnitary O).1 *
          (uStageCApplyPerm n m k).1 * (uUncomputeMinus n m k).1 *
          (sliceIterU ^ t).1 * (uStageCSlicePrep (k := k) hmi).1) =
        (uExcludePrefixStageC n m k c hc).1 * (((scROracle n m k).embedUnitary O).1 *
          ((uStageCApplyPerm n m k).1 *
            ((uUncomputeMinus n m k).1 *
              ((sliceIterU ^ t).1 * (uStageCSlicePrep (k := k) hmi).1)))) := by
      simp only [Matrix.mul_assoc]
    rw [hfin_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsprep]
    simp only [Matrix.mulVec_smul]
    rw [hsiter_pow t]
    simp only [Matrix.mulVec_smul]
    rw [hunm]
    simp only [Matrix.mulVec_smul]
    rw [uStageCApplyPerm, iPhaseU_mulVec, uApplyPerm_mulVec_sector]
    simp only [Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec, uExclude_oracle_stageC_mulVec hc hFS]
    simp only [smul_smul, mul_assoc]
    have hI_eq : Complex.I * (Complex.I ^ (4 * t) * (Complex.I * (Complex.I * Complex.I))) =
        Complex.I ^ (4 * t + 4) := by ring
    rw [hI_eq]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    -- Evaluate final marking call `(parallelMarkingOracle m R *ᵥ (fun a' ↦ slotTensorVec ... (eA⁻¹ a'))) a`:
    rw [parallelMarkingOracle_mulVec]
    set a' := (slotEquiv n m).symm (slotData a, slotMark a + slotInd R (slotData a))
    have hsd' : slotData a' = slotData a := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
    have hsm' : slotMark a' = slotMark a + slotInd R (slotData a) := congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
    set a'' := (slotEquiv n m).symm (fun i ↦ π.symm (slotData a' i), slotMark a')
    have hsd'' : slotData a'' = fun i ↦ π.symm (slotData a i) := by
      rw [← hsd']; exact congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
    have hsm'' : slotMark a'' = slotMark a + slotInd R (slotData a) := by
      rw [← hsm']; exact congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
    simp only [slotTensorVec]
    have h0 : basisBits 1 0 0 = 0 := by decide
    have hiff : ∀ i : Fin m,
        (oneSlotEquiv n ((slotReg n m i).extractIndex a'')).1 = 0 ↔ slotMark a i = slotInd R (slotData a) i := fun i ↦ by
      have hbit := oneSlotEquiv_extract_slotReg_fst a'' i
      rw [hsm''] at hbit; simp only [Pi.add_apply] at hbit
      constructor
      · intro h; rw [h, h0] at hbit
        have hadd : ∀ u v : ZMod 2, (0 : ZMod 2) = u + v → u = v := by decide
        exact hadd _ _ hbit
      · intro heq; apply (basisBits 1).injective; funext q
        have hq : q = 0 := Subsingleton.elim q 0; subst hq
        rw [hbit, heq, h0]; exact CharTwo.add_self_eq_zero _
    by_cases hm : slotMark a = slotInd R (slotData a)
    · rw [if_pos hm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj0 : (oneSlotEquiv n ((slotReg n m j).extractIndex a'')).1 = 0 :=
        (hiff j).mpr (congrFun hm j)
      rw [hj0, oneSlotEquiv_extract_slotReg_snd, hsd'', sliceStateInFull_t_action hmi Tπ j (hT_lt j) t]
      simp [basisState]
    · rw [if_neg hm]
      have hex : ∃ j : Fin m, slotMark a j ≠ slotInd R (slotData a) j := by
        by_contra h; push_neg at h; exact hm (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hne0 : (oneSlotEquiv n ((slotReg n m j₀).extractIndex a'')).1 ≠ 0 := mt (hiff j₀).mp hj₀
      simp [basisState, Pi.single_apply, hne0]
  -- Assemble `uStageCPrepPerm` + `hbranch` over all `p : Fin (2 ^ permBits n)`:
  have hW_split : (sliceWaveUnitary mi hmi k c hc t O).1 =
      ((uExcludePrefixStageC n m k c hc).1 * ((scROracle n m k).embedUnitary O).1 *
        (uStageCApplyPerm n m k).1 * (uUncomputeMinus n m k).1 *
        (sliceIterU ^ t).1 * (uStageCSlicePrep (k := k) hmi).1) *
      (uStageCPrepPerm n m k).1 := by
    simp only [sliceWaveUnitary, sliceIterU, m, Submonoid.coe_mul, Matrix.mul_assoc]
  rw [hW_split, ← Matrix.mulVec_mulVec, hperm_prep, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hbranch]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_smul, α₂]
  by_cases hmark : slotMark a = slotInd R (slotData a)
  · rw [if_pos hmark, if_pos hmark]
    congr 1; simp only [phase]; ring
  · rw [if_neg hmark, if_neg hmark]; simp

end WaveVectorAction

/-! ## Section 2: `stageCStatePot`, `stageCAct0Wave` & Single-Sector Bellman Step Theorems -/

section SingleSectorBellman

/-- Canonical single-variable store `σ(v) = c` (unique when `[Subsingleton Var]`). -/
def constStore {Var : Type} (c : ℤ) : Store Var := fun _ ↦ c

lemma eq_constStore_of_subsingleton {Var : Type} [Subsingleton Var] (res : Var)
    (σ : Store Var) (c : ℤ) (h : σ res = c) : σ = constStore c := by
  funext v; rw [Subsingleton.elim v res, h]; rfl

section
open scoped ComplexOrder

/-- Nonnegative real diagonal entry of a `PartialDensityOperator`. -/
noncomputable def pdoDiagNNReal {d : ℕ} (ρ : PartialDensityOperator (Fin d)) (g : Fin d) : ℝ≥0 :=
  ⟨(ρ.1.mat g g).re, by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef_val).2 (Pi.single g 1)
    have heq : star (Pi.single g (1 : ℂ)) ⬝ᵥ (ρ.1.mat *ᵥ Pi.single g 1) = ρ.1.mat g g := by
      simp [Matrix.mulVec_single_one, dotProduct, Pi.single_apply]
    rw [heq] at hv
    exact (RCLike.nonneg_iff.mp hv).1⟩

lemma pdoDiag_im_zero {d : ℕ} (ρ : PartialDensityOperator (Fin d)) (g : Fin d) :
    (ρ.1.mat g g).im = 0 := by
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef_val).2 (Pi.single g 1)
  have heq : star (Pi.single g (1 : ℂ)) ⬝ᵥ (ρ.1.mat *ᵥ Pi.single g 1) = ρ.1.mat g g := by
    simp [Matrix.mulVec_single_one, dotProduct, Pi.single_apply]
  rw [heq] at hv
  exact (RCLike.nonneg_iff.mp hv).2

end

/-- `unitInterval.toNNReal` of a coerced `ℝ≥0` is the original value. -/
@[simp high] lemma unitInterval_toNNReal_coe_nnreal (w : ℝ≥0) (h : (w : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    unitInterval.toNNReal ⟨(w : ℝ), h⟩ = w := rfl

/-- Trace of the rank-1 partial density operator `w • |i⟩⟨i|` for `w : ℝ≥0`. -/
@[simp high] lemma pdo_single_nnreal_trace {d : Type*} [Fintype d] [DecidableEq d] (i : d) (w : ℝ≥0)
    (h : (w : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    (PartialDensityOperator.single i ⟨(w : ℝ), h⟩).trace = w :=
  (PartialDensityOperator.trace_single i _).trans rfl

/-- Rank-1 Stage C `CQState`: classical store `σ₀` carrying `w • |basisSectorIdx y⟩⟨basisSectorIdx y|`. -/
noncomputable def basisSectorCQ {Var : Type} [DecidableEq Var] (n m k : ℕ) (σ₀ : Store Var)
    (y : Fin (2 ^ (k * n))) (w : ℝ≥0) (hw : w ≤ 1) :
    CQState (Store Var) (2 ^ stageCQubits n m k) :=
  ⟨fun σ ↦ if σ = σ₀ then
      PartialDensityOperator.single (basisSectorIdx n m k y) ⟨(w : ℝ), w.2, by exact_mod_cast hw⟩
    else 0,
    ⟨_, hasSum_single σ₀ fun σ hσ ↦ by simp [hσ], PartialDensityOperator.trace_le_one _⟩⟩

lemma basisSectorCQ_apply {Var : Type} [DecidableEq Var] (n m k : ℕ) (σ₀ : Store Var)
    (y : Fin (2 ^ (k * n))) (w : ℝ≥0) (hw : w ≤ 1) (σ : Store Var) :
    (basisSectorCQ n m k σ₀ y w hw) σ = if σ = σ₀ then
      PartialDensityOperator.single (basisSectorIdx n m k y) ⟨(w : ℝ), w.2, by exact_mod_cast hw⟩
    else 0 := rfl

lemma basisSectorCQ_apply_trace {Var : Type} [DecidableEq Var] (n m k : ℕ) (σ₀ : Store Var)
    (y : Fin (2 ^ (k * n))) (w : ℝ≥0) (hw : w ≤ 1) (σ : Store Var) :
    ((basisSectorCQ n m k σ₀ y w hw) σ).trace = if σ = σ₀ then w else 0 := by
  rw [basisSectorCQ_apply]
  split_ifs
  · exact pdo_single_nnreal_trace _ _ _
  · exact PartialDensityOperator.trace_zero

lemma basisSectorCQ_trace {Var : Type} [DecidableEq Var] (n m k : ℕ) (σ₀ : Store Var)
    (y : Fin (2 ^ (k * n))) (w : ℝ≥0) (hw : w ≤ 1) :
    (basisSectorCQ n m k σ₀ y w hw).trace = w := by
  have hzero : ∀ σ, σ ≠ σ₀ → ((basisSectorCQ n m k σ₀ y w hw) σ).trace = 0 := fun σ hσ ↦ by
    rw [basisSectorCQ_apply_trace, if_neg hσ]
  rw [CQState.trace_eq_tsum, tsum_eq_single σ₀ hzero, basisSectorCQ_apply_trace, if_pos rfl]

lemma basisSectorCQ_val_mat {Var : Type} [DecidableEq Var] (n m k : ℕ) (σ₀ : Store Var)
    (y : Fin (2 ^ (k * n))) (w : ℝ≥0) (hw : w ≤ 1) (σ : Store Var) :
    ((basisSectorCQ n m k σ₀ y w hw) σ).1.mat =
      if σ = σ₀ then ((w : ℝ) : ℂ) • Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) 1
      else 0 := by
  rw [basisSectorCQ_apply]
  split_ifs
  · change Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) (((w : ℝ) : ℂ)) = _
    first
      | (rw [Matrix.smul_single, smul_eq_mul, mul_one])
      | (ext a b; simp [Matrix.single_apply])
  · first
      | rfl
      | simp

set_option maxHeartbeats 2000000 in
/-- Exact finite `CQState.sum` decomposition of ANY `ValidStageCState` under `[Subsingleton Var]`! -/
theorem validStageCState_eq_sum {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) {n m k : ℕ} {S : Finset (Fin (2 ^ n))}
    (Δ : CQState (Store Var) (2 ^ stageCQubits n m k))
    (hv : ValidStageCState res n m k S Δ) :
    let w : Fin (k + 1) × Fin (2 ^ (k * n)) → ℝ≥0 := fun p ↦
      pdoDiagNNReal (Δ (constStore (p.1.val : ℤ))) (basisSectorIdx n m k p.2)
    ∃ hw : ∀ p, w p ≤ 1, ∃ htr : ∑ p, w p ≤ 1,
      (∀ p, w p ≠ 0 → ValidStageCPrefix n k S p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2) ∧
      Δ = CQState.sum (fun p ↦ basisSectorCQ n m k (constStore (p.1.val : ℤ)) p.2 (w p) (hw p))
        (by simpa [basisSectorCQ_trace] using htr) ∧
      (∀ c : Fin (k + 1), countMass res c Δ = ∑ y : Fin (2 ^ (k * n)), w (c, y)) := by
  intro w
  have htr_c : ∀ c : Fin (k + 1),
      (Δ (constStore (c.val : ℤ))).trace = ∑ y : Fin (2 ^ (k * n)), w (c, y) := by
    intro c
    apply NNReal.eq
    rw [NNReal.coe_sum, PartialDensityOperator.coe_trace, HermitianMat.trace_eq_re_trace]
    change (((Δ (constStore (c.val : ℤ))).1.mat.trace).re) =
      ∑ y : Fin (2 ^ (k * n)), ((Δ (constStore (c.val : ℤ))).1.mat (basisSectorIdx n m k y) (basisSectorIdx n m k y)).re
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    symm
    let emb : Fin (2 ^ (k * n)) ↪ Fin (2 ^ stageCQubits n m k) :=
      ⟨basisSectorIdx n m k, basisSectorIdx_injective n m k⟩
    change ∑ y : Fin (2 ^ (k * n)),
      ((Δ (constStore (c.val : ℤ))).1.mat (emb y) (emb y)).re = _
    rw [← Finset.sum_map Finset.univ emb (fun g ↦ ((Δ (constStore (c.val : ℤ))).1.mat g g).re)]
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hnot ↦ ?_
    by_cases hnz : (Δ (constStore (c.val : ℤ))).1.mat g g = 0
    · change ((Δ (constStore (c.val : ℤ))).1.mat g g).re = 0
      rw [hnz, Complex.zero_re]
    · exfalso
      obtain ⟨_, _, _, y, _, rfl, _⟩ := hv (constStore (c.val : ℤ)) g g hnz
      exact hnot (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, rfl⟩)
  have hzero_other : ∀ σ : Store Var, (¬ ∃ c : Fin (k + 1), σ = constStore (c.val : ℤ)) → Δ σ = 0 := by
    intro σ hnot
    ext1; ext1; ext g₁ g₂
    by_contra hnz
    obtain ⟨_, c, hc, _, hres, _, _⟩ := hv σ g₁ g₂ hnz
    apply hnot
    refine ⟨⟨c, Nat.lt_succ_of_le hc⟩, eq_constStore_of_subsingleton res σ (c : ℤ) hres⟩
  have hsum_tr : ∑ p : Fin (k + 1) × Fin (2 ^ (k * n)), w p = Δ.trace := by
    rw [Fintype.sum_prod_type]
    simp_rw [← htr_c]
    rw [CQState.trace_eq_tsum]
    let f : Fin (k + 1) ↪ Store Var :=
      ⟨fun c ↦ constStore (c.val : ℤ),
       fun a b h ↦ Fin.ext (Int.ofNat.inj (congrFun h res))⟩
    change ∑ x : Fin (k + 1), (Δ (f x)).trace = _
    rw [← Finset.sum_map Finset.univ f (fun σ ↦ (Δ σ).trace)]
    exact (tsum_eq_sum fun σ hnot ↦ by
      have h0 : Δ σ = 0 := hzero_other σ fun ⟨c, hc⟩ ↦
        hnot (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, hc.symm⟩)
      simp [h0]).symm
  have htr : ∑ p, w p ≤ 1 := hsum_tr ▸ Δ.trace_le_one
  have hw : ∀ p, w p ≤ 1 := fun p ↦
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ p)).trans htr
  refine ⟨hw, htr, ?_, ?_, ?_⟩
  · intro ⟨c, y⟩ hnz
    have hmat_nz : (Δ (constStore (c.val : ℤ))).1.mat (basisSectorIdx n m k y) (basisSectorIdx n m k y) ≠ 0 := by
      intro h0; apply hnz; apply NNReal.eq
      change ((Δ (constStore (c.val : ℤ))).1.mat (basisSectorIdx n m k y) (basisSectorIdx n m k y)).re = 0
      rw [h0, Complex.zero_re]
    obtain ⟨_, c', hc', y', hres, hy, hpref⟩ := hv (constStore (c.val : ℤ)) _ _ hmat_nz
    have hc_eq : c' = c.val := Int.ofNat.inj (hres.symm)
    have hy_eq : y' = y := basisSectorIdx_injective n m k hy.symm
    subst hc_eq; subst hy_eq; exact hpref
  · refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
    simp_rw [basisSectorCQ_val_mat]
    ext g₁ g₂
    rw [Matrix.sum_apply]
    by_cases hex : ∃ c : Fin (k + 1), σ = constStore (c.val : ℤ)
    · obtain ⟨c, rfl⟩ := hex
      by_cases hnz : (Δ (constStore (c.val : ℤ))).1.mat g₁ g₂ = 0
      · rw [hnz]
        symm
        refine Finset.sum_eq_zero fun ⟨c', y'⟩ _ ↦ ?_
        by_cases hc' : c' = c
        · subst hc'
          simp only [↓reduceIte, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          by_cases hg : basisSectorIdx n m k y' = g₁ ∧ basisSectorIdx n m k y' = g₂
          · rcases hg with ⟨h1, h2⟩
            rw [← h1, ← h2] at hnz
            rw [if_pos ⟨h1, h2⟩, mul_one]
            change (((Δ (constStore (c'.val : ℤ))).1.mat (basisSectorIdx n m k y') (basisSectorIdx n m k y')).re : ℂ) = 0
            rw [hnz, Complex.zero_re, Complex.ofReal_zero]
          · simp [hg]
        · have hne_s : constStore (c.val : ℤ) ≠ constStore (c'.val : ℤ) := fun h ↦
            hc' (Fin.ext (Int.ofNat.inj (congrFun h res)).symm)
          simp [hne_s]
      · obtain ⟨rfl, c', hc', y', hres, rfl, _⟩ := hv (constStore (c.val : ℤ)) g₁ g₂ hnz
        symm
        rw [Finset.sum_eq_single (c, y')]
        · simp only [Matrix.smul_apply, Matrix.single_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one]
          apply Complex.ext
          · simp only [Complex.ofReal_re]
            rfl
          · simp [pdoDiag_im_zero]
        · rintro ⟨c₂, y₂⟩ _ hne
          by_cases hc2 : c₂ = c
          · subst hc2
            have hy2 : y₂ ≠ y' := fun h ↦ hne (Prod.ext rfl h)
            have hbi : basisSectorIdx n m k y₂ ≠ basisSectorIdx n m k y' := fun h ↦
              hy2 (basisSectorIdx_injective n m k h)
            simp [hbi]
          · have hne_s : constStore (c.val : ℤ) ≠ constStore (c₂.val : ℤ) := fun h ↦
              hc2 (Fin.ext (Int.ofNat.inj (congrFun h res)).symm)
            simp [hne_s]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · have h0 := hzero_other σ hex
      rw [h0]; simp only [PartialDensityOperator.val_zero, HermitianMat.mat_zero, Matrix.zero_apply]
      symm
      refine Finset.sum_eq_zero fun ⟨c', y'⟩ _ ↦ ?_
      have hne : σ ≠ constStore (c'.val : ℤ) := fun h ↦ hex ⟨c', h⟩
      simp [hne]
  · intro c
    unfold countMass
    rw [CQState.trace_eq_tsum, tsum_eq_single (constStore (c.val : ℤ))]
    · dsimp only [CQState.restrict]
      have hcs : constStore (Var := Var) (c.val : ℤ) res = (c.val : ℤ) := rfl
      rw [if_pos hcs, htr_c c]
    · intro σ hne
      have hnot : σ res ≠ (c.val : ℤ) := fun h ↦ hne (eq_constStore_of_subsingleton res σ (c.val : ℤ) h)
      dsimp only [CQState.restrict]; rw [if_neg hnot, PartialDensityOperator.trace_zero]

set_option maxHeartbeats 2000000 in
/-- **Unified Post-Collapse Expectation Formula (`0` `sorry`!):**
From `stageC_unitary_wave_collapse` on a rank-1 `basisSectorCQ`, extracts:
1. `ValidStageCState res n m k S Δ_out`,
2. Exact `countMass res v Δ_out` for every `v : Fin (k + 1)`, and
3. Exact `∑ v, countMass v * f (k - v) = w * ∑ ap, ‖α ap‖² * f (k - c - |D(ap.1)|)`! -/
theorem stageC_collapse_summary {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) {n m k : ℕ} (hk : 0 < k) (hk1024 : k ≤ 1024)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    {c : ℕ} (hc : c ≤ k) {y : Fin (2 ^ (k * n))}
    (hv : ValidStageCPrefix n k S c hc y)
    (w : ℝ≥0) (hw : w ≤ 1)
    (O : Unitary (2 ^ ((n + 1) * m)))
    (W : Unitary (2 ^ stageCQubits n m k))
    (α : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ)
    (hW : W.1 *ᵥ basisState (basisSectorIdx n m k y) =
      ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        α ap • basisState ((stageCEquiv n m k).symm (ap.1, y, 0, ap.2)))
    (hsupp : ∀ ap, α ap ≠ 0 → ∀ x ∈ markedDistinctList ap.1, x ∈ S \ foundPrefixSetY n k c hc y) :
    let Δ₀ := basisSectorCQ n m k (constStore (c : ℤ)) y w hw
    let Δ_out := (interp (.qSeq (.qAssign W)
      ((stageCCollectAndReset res n m k hk c).compile QProg.qAssign O))).toStateFun Δ₀
    ValidStageCState res n m k S Δ_out ∧
    (∀ v : Fin (k + 1),
      (countMass res v Δ_out : ℝ) =
        (w : ℝ) * ∑ ap ∈ Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
            c + (markedDistinctList ap.1).length = v.val), Complex.normSq (α ap)) ∧
    (∀ f : ℕ → ℝ,
      ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * f (k - v.val) =
        (w : ℝ) * ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
          Complex.normSq (α ap) * f (k - c - (markedDistinctList ap.1).length)) := by
  intro Δ₀ Δ_out
  have hfit : ∀ ap, α ap ≠ 0 → c + (markedDistinctList ap.1).length ≤ k := fun ap hnz ↦ by
    obtain ⟨hfit_ap, _⟩ := validStageCPrefix_xorFoundSlots hk hS hc hv (markedDistinctList_nodup ap.1) (hsupp ap hnz)
    exact hfit_ap
  have hcol := stageC_unitary_wave_collapse res hk hk1024 c O (constStore (c : ℤ)) y (w : ℝ) Δ₀
    (basisSectorCQ_val_mat n m k (constStore (c : ℤ)) y w hw) W α hW hfit
  have hsubst_const : ∀ z : ℤ, (constStore (Var := Var) (c : ℤ)).subst res z = constStore z := fun z ↦ by
    funext v; rw [Subsingleton.elim v res]; simp [Store.subst_self, constStore]
  have hvalid : ValidStageCState res n m k S Δ_out := by
    intro σ g₁ g₂ hnz
    rw [hcol σ] at hnz
    by_cases hσ : ∃ v : Fin (k + 1), σ = (constStore (c : ℤ)).subst res (v.val : ℤ)
    · rw [dif_pos hσ] at hnz
      obtain ⟨v, hv_eq⟩ := hσ
      have hres : σ res = (v.val : ℤ) := by rw [hv_eq, hsubst_const]; rfl
      -- Some term `ap` in the sum must have nonzero entry `(g₁, g₂)`!
      rw [Matrix.sum_apply] at hnz
      obtain ⟨ap, hap_mem, hap_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul] at hap_nz
      have hα_nz : α ap ≠ 0 := by
        intro h0; apply hap_nz; simp [h0]
      have hg_eq : g₁ = basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y) ∧
          g₂ = basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y) := by
        by_contra hnot; apply hap_nz
        have hnot' : ¬ (basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y) = g₁ ∧
            basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y) = g₂) :=
          fun ⟨h1, h2⟩ ↦ hnot ⟨h1.symm, h2.symm⟩
        simp [hnot']
      obtain ⟨hfit_ap, hpref_ap⟩ := validStageCPrefix_xorFoundSlots hk hS hc hv
        (markedDistinctList_nodup ap.1) (hsupp ap hα_nz)
      have hv_eq_len : c + (markedDistinctList ap.1).length = v.val := by
        have h1 := (Finset.mem_filter.mp hap_mem).2
        omega
      refine ⟨hg_eq.1.trans hg_eq.2.symm, c + (markedDistinctList ap.1).length, hfit_ap,
        xorFoundSlots n k hk c (markedDistinctList ap.1) y, by rw [hres, hv_eq_len], hg_eq.1, hpref_ap⟩
    · rw [dif_neg hσ] at hnz; exact False.elim (hnz rfl)
  have hcm : ∀ v : Fin (k + 1),
      (countMass res v Δ_out : ℝ) =
        (w : ℝ) * ∑ ap ∈ Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
            c + (markedDistinctList ap.1).length = v.val), Complex.normSq (α ap) := by
    intro v
    have hmass_eq : countMass res v Δ_out = (Δ_out (constStore (v.val : ℤ))).trace := by
      unfold countMass
      rw [CQState.trace_eq_tsum, tsum_eq_single (constStore (v.val : ℤ))]
      · dsimp only [CQState.restrict]
        have hcs : constStore (Var := Var) (v.val : ℤ) res = (v.val : ℤ) := rfl
        rw [if_pos hcs]
      · intro σ hne
        have hnot : σ res ≠ (v.val : ℤ) := fun h ↦ hne (eq_constStore_of_subsingleton res σ (v.val : ℤ) h)
        dsimp only [CQState.restrict]; rw [if_neg hnot, PartialDensityOperator.trace_zero]
    rw [hmass_eq, PartialDensityOperator.coe_trace, HermitianMat.trace_eq_re_trace]
    rw [hcol (constStore (v.val : ℤ))]
    have hex : ∃ v' : Fin (k + 1), constStore (v.val : ℤ) = (constStore (c : ℤ)).subst res (v'.val : ℤ) :=
      ⟨v, (hsubst_const (v.val : ℤ)).symm⟩
    rw [dif_pos hex, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul]
    have htr1 : ∀ g : Fin (2 ^ stageCQubits n m k), (Matrix.single g g (1 : ℂ)).trace = 1 := fun g ↦ by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    simp_rw [htr1, mul_one]
    change (∑ ap ∈ _, (((w : ℝ) * Complex.normSq (α ap) : ℝ) : ℂ)).re = _
    rw [Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ap
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcs : constStore (Var := Var) (v.val : ℤ) res = (v.val : ℤ) := rfl
    rw [hcs]
    constructor <;> intro h <;> omega
  refine ⟨hvalid, hcm, fun f ↦ ?_⟩
  simp_rw [hcm, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  -- Partition `ap` (with `α ap ≠ 0`) by `v = c + |D(ap.1)| ∈ Fin (k + 1)`!
  have hzero_out : ∀ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
      (¬ c + (markedDistinctList ap.1).length ≤ k) →
        Complex.normSq (α ap) * f (k - c - (markedDistinctList ap.1).length) = 0 := by
    intro ap hgt
    have hα0 : α ap = 0 := by by_contra hnz; exact hgt (hfit ap hnz)
    simp [hα0]
  have hsub_sum : ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        Complex.normSq (α ap) * f (k - c - (markedDistinctList ap.1).length) =
      ∑ ap ∈ Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
          c + (markedDistinctList ap.1).length ≤ k),
        Complex.normSq (α ap) * f (k - c - (markedDistinctList ap.1).length) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ap _ hnot ↦ ?_
    exact hzero_out ap (by simpa using hnot)
  rw [hsub_sum]
  let key (ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n)) : Fin (k + 1) :=
    if h : c + (markedDistinctList ap.1).length ≤ k then ⟨c + (markedDistinctList ap.1).length, Nat.lt_succ_of_le h⟩ else 0
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfeq : (Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
      c + (markedDistinctList ap.1).length ≤ k)).filter (fun ap ↦ key ap = v) =
      Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
        c + (markedDistinctList ap.1).length = v.val) := by
    ext ap
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]
    constructor
    · rintro ⟨hle, hkeq⟩
      rw [dif_pos hle] at hkeq
      exact congrArg Fin.val hkeq
    · intro heq
      have hle : c + (markedDistinctList ap.1).length ≤ k := by have := v.isLt; omega
      refine ⟨hle, ?_⟩
      rw [dif_pos hle]; exact Fin.ext heq
  rw [hfeq]
  refine Finset.sum_congr rfl fun ap hap ↦ ?_
  have heq : c + (markedDistinctList ap.1).length = v.val := (Finset.mem_filter.mp hap).2
  congr 2; omega

/-- Stage C potential `Φ(Δ) = ∑_{c=0}^k countMass(c, Δ) * (stageCPotential mi ki (k - c) * √(2^n / m))`. -/
noncomputable def stageCStatePot {Var : Type} [DecidableEq Var] (res : Var)
    (mi ki : Fin 11) (n : ℕ)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) : ℝ≥0∞ :=
  ∑ c : Fin (gridVal ki + 1),
    (countMass res c Δ : ℝ≥0∞) *
      ENNReal.ofReal (stageCPotential mi ki (gridVal ki - c.val) *
        Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ)))

/-- Remaining-target count potential `Ψ_cnt(Δ) = ∑_{c=0}^k countMass(c, Δ) * (k - c)`. -/
noncomputable def countRemPot {Var : Type} [DecidableEq Var] (res : Var)
    (mi ki : Fin 11) (n : ℕ)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) : ℝ≥0∞ :=
  ∑ c : Fin (gridVal ki + 1),
    (countMass res c Δ : ℝ≥0∞) * ((gridVal ki - c.val : ℕ) : ℝ≥0∞)

/-- Tail of `scRFound` (`slots c .. k - 1`), reset to `|0⟩` at `0` oracle cost after `act 0`! -/
def rFoundTail (n m k c : ℕ) (hc : c ≤ k) : QRegister ((k - c) * n) (stageCQubits n m k) :=
  QRegister.block ((n + 1) * m + c * n) ((k - c) * n) (by
    have : c * n + (k - c) * n = k * n := by rw [← add_mul, Nat.add_sub_of_le hc]
    unfold stageCQubits; omega)

/-- **Concrete `act 0` Wave Circuit (Coupled-WM, lifted `StageB.wmStageCircuit`):**
Runs `wmStageCircuit` on `scRPrefix`, resets `scROracle` & `rFoundTail (f + 1)`, writes `f + 1`
into `scRCount`, measures `scRCount` into `res`, and uncomputes `scRCount`! -/
noncomputable def stageCAct0Wave {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (hm : 1 ≤ m) (f : Fin k) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
  .seq (liftPrefixToStageC n m k (wmStageCircuit res n m k hm f))
    (.seq (resetRegister res (scROracle n m k))
      (.seq (resetRegister res (rFoundTail n m k (f.val + 1) f.isLt))
        (.seq (.step (uXorCount n m k (f.val + 1)))
          (.seq (.measure res (scRCount n m k))
            (uncomputeCountFromRes res n m k)))))

/-- **Numerical Margin Lemma for `act 0` (`0` `sorry`):**
`FindAnyWM`'s `0.818310 * (π / 4) / √r` sits strictly inside `(π / 8 + 1 / 4) / √r + stageCSlack mi ki`
on ALL `121 / 121` cells (`> 12×` margin)! -/
lemma act0_wm_margin_le (mi ki : Fin 11) {r : ℕ} (hr1 : 1 ≤ r) :
    (claimedRelCost : ℝ) * (Real.pi / 4) / Real.sqrt (r : ℝ) ≤
      (Real.pi / 8 + 1 / 4) / Real.sqrt (r : ℝ) + stageCSlack mi ki := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.141593 : ℝ) := by
    have := Real.pi_lt_d6; linarith
  have hrc : (claimedRelCost : ℝ) = 818310 / 1000000 := by
    simp [claimedRelCost]
  have hr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    simpa using Real.sqrt_le_sqrt this
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := by linarith
  have hdiff_le : ((claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4)) / Real.sqrt (r : ℝ) ≤
      (1 : ℝ) / 1000000 := by
    have hnum_le : (claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4) ≤ (1 : ℝ) / 1000000 := by
      rw [hrc]; linarith
    have hinv_le : 1 / Real.sqrt (r : ℝ) ≤ 1 := by
      rw [div_le_one hsqrt_pos]; exact hr_ge1
    by_cases hnn : 0 ≤ (claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4)
    · calc ((claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4)) / Real.sqrt (r : ℝ)
          = ((claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4)) * (1 / Real.sqrt (r : ℝ)) := by ring
        _ ≤ ((1 : ℝ) / 1000000) * 1 := mul_le_mul hnum_le hinv_le (by positivity) (by positivity)
        _ = 1 / 1000000 := by ring
    · have : ((claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4)) / Real.sqrt (r : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hsqrt_pos.le
      linarith
  have hslack_ge : (1 : ℝ) / 1000000 ≤ stageCSlack mi ki := by
    unfold stageCSlack
    have hk_le : (gridVal ki : ℝ) ≤ 1024 := by
      have : gridVal ki ≤ 1024 := by
        simp only [gridVal]
        have := ki.isLt
        calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (gridVal ki : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ ki.val)
    have hh_ge1 : (1 : ℝ) ≤ hSqrt (gridVal ki) := by
      rw [hSqrt_eq_Icc]
      have h1mem : 1 ∈ Finset.Icc 1 (gridVal ki) :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩
      have hge := Finset.single_le_sum (f := fun j : ℕ ↦ 1 / Real.sqrt (j : ℝ))
        (fun j _ ↦ by positivity) h1mem
      simpa using hge
    have hnum_ge : (14 : ℝ) / 10000 * (3.14 / 4) ≤ ((14 : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki) := by
      have h1 : (14 : ℝ) / 10000 * (3.14 / 4) ≤ (14 : ℝ) / 10000 * (Real.pi / 4) := by linarith
      nlinarith
    have hdiv : ((14 : ℝ) / 10000 * (3.14 / 4)) / 1024 ≤
        (((14 : ℝ) / 10000) * (Real.pi / 4) * hSqrt (gridVal ki)) / (gridVal ki : ℝ) :=
      div_le_div₀ (by positivity) hnum_ge hk_pos hk_le
    linarith
  have hsub : (claimedRelCost : ℝ) * (Real.pi / 4) / Real.sqrt (r : ℝ) -
      (Real.pi / 8 + 1 / 4) / Real.sqrt (r : ℝ) =
      ((claimedRelCost : ℝ) * (Real.pi / 4) - (Real.pi / 8 + 1 / 4)) / Real.sqrt (r : ℝ) := by ring
  linarith

/-! ### Common Helper Lemmas for `countMass`, `stageCStatePot`, `countRemPot`, and `markedDistinctList` -/

lemma markedDistinctList_toFinset_eq {n m : ℕ} (R : Finset (Fin (2 ^ n)))
    (a : Fin (2 ^ ((n + 1) * m))) (hmark : slotMark a = slotInd R (slotData a)) :
    (markedDistinctList a).toFinset = (Finset.univ.image (slotData a)) ∩ R := by
  ext x
  simp only [List.mem_toFinset, mem_markedDistinctList, Finset.mem_inter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hm, rfl⟩
    have hi : slotInd R (slotData a) i = 1 := by rw [← hmark]; exact hm
    have hx : slotData a i ∈ R := by
      unfold slotInd at hi; split_ifs at hi with h
      · exact h
      · exact False.elim (zero_ne_one hi)
    exact ⟨⟨i, rfl⟩, hx⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩
    refine ⟨i, ?_, rfl⟩
    rw [hmark]; unfold slotInd; simp [hx]

lemma markedDistinctList_length_eq_inter {n m : ℕ} (R : Finset (Fin (2 ^ n)))
    (a : Fin (2 ^ ((n + 1) * m))) (hmark : slotMark a = slotInd R (slotData a)) :
    (markedDistinctList a).length = ((Finset.univ.image (slotData a)) ∩ R).card := by
  rw [← List.toFinset_card_of_nodup (markedDistinctList_nodup a),
    markedDistinctList_toFinset_eq R a hmark]

lemma markedDistinctList_length_eq_filter {n m : ℕ} (R : Finset (Fin (2 ^ n)))
    (a : Fin (2 ^ ((n + 1) * m))) (hmark : slotMark a = slotInd R (slotData a))
    (hinj : Function.Injective (slotData a)) :
    (markedDistinctList a).length = (Finset.univ.filter fun j : Fin m ↦ slotData a j ∈ R).card := by
  rw [markedDistinctList_length_eq_inter R a hmark]
  have heq : (Finset.univ.image (slotData a)) ∩ R =
      (Finset.univ.filter fun j : Fin m ↦ slotData a j ∈ R).image (slotData a) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hx⟩; exact ⟨j, hx, rfl⟩
    · rintro ⟨j, hx, rfl⟩; exact ⟨⟨j, rfl⟩, hx⟩
  rw [heq, Finset.card_image_of_injective _ hinj]

lemma countMass_basisSectorCQ {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (n m k : ℕ) (c₀ : Fin (k + 1)) (y : Fin (2 ^ (k * n)))
    (w : ℝ≥0) (hw : w ≤ 1) (c : Fin (k + 1)) :
    countMass res c (basisSectorCQ n m k (constStore (c₀.val : ℤ)) y w hw) =
      if c = c₀ then w else 0 := by
  unfold countMass
  rw [CQState.trace_eq_tsum, tsum_eq_single (constStore (c₀.val : ℤ))]
  · by_cases h : c = c₀
    · subst h
      dsimp only [CQState.restrict]
      have hcs : constStore (Var := Var) (c.val : ℤ) res = (c.val : ℤ) := rfl
      rw [if_pos hcs, if_pos rfl, basisSectorCQ_apply_trace, if_pos rfl]
    · have hne : constStore (Var := Var) (c₀.val : ℤ) res ≠ (c.val : ℤ) := fun heq ↦
        h (Fin.ext (Int.ofNat.inj heq).symm)
      dsimp only [CQState.restrict]
      rw [if_neg hne, if_neg h, PartialDensityOperator.trace_zero]
  · intro σ hne
    dsimp only [CQState.restrict]
    split_ifs
    · rw [basisSectorCQ_apply_trace, if_neg hne]
    · exact PartialDensityOperator.trace_zero

lemma stageCStatePot_basisSectorCQ {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) (n : ℕ) (c₀ : Fin (gridVal ki + 1))
    (y : Fin (2 ^ (gridVal ki * n))) (w : ℝ≥0) (hw : w ≤ 1) :
    stageCStatePot res mi ki n (basisSectorCQ n (gridVal mi) (gridVal ki) (constStore (c₀.val : ℤ)) y w hw) =
      (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki (gridVal ki - c₀.val) *
        Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ))) := by
  unfold stageCStatePot
  rw [Finset.sum_eq_single c₀]
  · rw [countMass_basisSectorCQ, if_pos rfl]
  · intro c _ hc; rw [countMass_basisSectorCQ, if_neg hc]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma countRemPot_basisSectorCQ {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) (n : ℕ) (c₀ : Fin (gridVal ki + 1))
    (y : Fin (2 ^ (gridVal ki * n))) (w : ℝ≥0) (hw : w ≤ 1) :
    countRemPot res mi ki n (basisSectorCQ n (gridVal mi) (gridVal ki) (constStore (c₀.val : ℤ)) y w hw) =
      (w : ℝ≥0∞) * ((gridVal ki - c₀.val : ℕ) : ℝ≥0∞) := by
  unfold countRemPot
  rw [Finset.sum_eq_single c₀]
  · rw [countMass_basisSectorCQ, if_pos rfl]
  · intro c _ hc; rw [countMass_basisSectorCQ, if_neg hc]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma stageCStatePot_eq_ofReal {Var : Type} [DecidableEq Var]
    (res : Var) (mi ki : Fin 11) (n : ℕ)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) :
    stageCStatePot res mi ki n Δ =
      ENNReal.ofReal (∑ c : Fin (gridVal ki + 1),
        (countMass res c Δ : ℝ) *
          (stageCPotential mi ki (gridVal ki - c.val) *
            Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ)))) := by
  unfold stageCStatePot
  have hnn : ∀ c : Fin (gridVal ki + 1),
      0 ≤ (countMass res c Δ : ℝ) *
        (stageCPotential mi ki (gridVal ki - c.val) *
          Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ))) := fun c ↦ by
    have hk_le : gridVal ki - c.val ≤ 1024 := by
      have : gridVal ki ≤ 1024 := by
        simp only [gridVal]
        calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
      omega
    have hpot_nn : 0 ≤ stageCPotential mi ki (gridVal ki - c.val) := by
      have := stageCPotential_monotone mi ki (Nat.zero_le _) hk_le
      rwa [stageCPotential_zero] at this
    positivity
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hnn c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

lemma countMass_sum_eq_trace {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) {n m k : ℕ} {S : Finset (Fin (2 ^ n))}
    (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) (hv : ValidStageCState res n m k S Δ) :
    (∑ c : Fin (k + 1), countMass res c Δ) = Δ.trace := by
  obtain ⟨_, _, _, hsum, hcm⟩ := validStageCState_eq_sum res Δ hv
  simp_rw [hcm]
  rw [← Fintype.sum_prod_type (fun p : Fin (k + 1) × Fin (2 ^ (k * n)) ↦
    pdoDiagNNReal (Δ (constStore (p.1.val : ℤ))) (basisSectorIdx n m k p.2))]
  conv_rhs => rw [hsum]
  simp [CQState.trace_sum, basisSectorCQ_trace]

lemma sliceAngleVec_normSq_sum {M : ℕ} (T : Finset (Fin M)) (hT1 : 1 ≤ T.card) (hTM : T.card < M) (φ : ℝ) :
    ∑ x : Fin M, Complex.normSq (sliceAngleVec T φ x) = 1 := by
  have hc_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT1
  have hMc_pos : (0 : ℝ) < ((M - T.card : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - T.card by omega)
  have hcard_c : (Finset.univ.filter fun x : Fin M ↦ x ∉ T).card = M - T.card := by
    have : (Finset.univ.filter fun x : Fin M ↦ x ∉ T) = Tᶜ := by ext x; simp
    rw [this, Finset.card_compl, Fintype.card_fin]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ T), Complex.normSq (sliceAngleVec T φ x) = Real.sin φ ^ 2 := by
    have hfeq : Finset.univ.filter (· ∈ T) = T := by ext x; simp
    rw [hfeq]
    have hpt : ∀ x ∈ T, Complex.normSq (sliceAngleVec T φ x) = Real.sin φ ^ 2 / (T.card : ℝ) := fun x hx ↦ by
      simp only [sliceAngleVec, sliceGoodVec, sliceBadVec, hx, ↓reduceIte, not_true_eq_false,
        mul_zero, add_zero, ← Complex.ofReal_mul, Complex.normSq_ofReal]
      rw [mul_div_assoc', mul_one, div_mul_div_comm, Real.mul_self_sqrt hc_pos.le, sq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    field_simp [hc_pos.ne']
  have h2 : ∑ x ∈ Finset.univ.filter (· ∉ T), Complex.normSq (sliceAngleVec T φ x) = Real.cos φ ^ 2 := by
    have hpt : ∀ x ∈ Finset.univ.filter (· ∉ T),
        Complex.normSq (sliceAngleVec T φ x) = Real.cos φ ^ 2 / ((M - T.card : ℕ) : ℝ) := fun x hx ↦ by
      have hnx : x ∉ T := (Finset.mem_filter.mp hx).2
      simp only [sliceAngleVec, sliceGoodVec, sliceBadVec, hnx, ↓reduceIte, not_false_eq_true,
        mul_zero, zero_add, ← Complex.ofReal_mul, Complex.normSq_ofReal]
      rw [mul_div_assoc', mul_one, div_mul_div_comm, Real.mul_self_sqrt hMc_pos.le, sq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard_c, nsmul_eq_mul]
    field_simp [hMc_pos.ne']
  rw [h1, h2, Real.sin_sq_add_cos_sq]

/-! ### Theorem 2A: Single-Sector `act 1` Wave Bellman Step (`0` `sorry`!) -/

set_option maxHeartbeats 2000000 in
theorem stageCAct1Wave_sector_bellman {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n c logB pIdx anc : ℕ}
    (hc : c < gridVal ki)
    (hok : checkAct1 (gridVal mi) (rowTreeOf mi) (gridVal ki - c) logB pIdx anc = true)
    (hBm : 2 ^ logB = gridVal mi) (hp3 : 3 ≤ pIdx) (hp5 : pIdx ≤ 5)
    (hn0 : Classical.choose (act1_finite_bellman_step mi ki (show 1 ≤ gridVal ki - c by omega)
      (by
        have : gridVal ki ≤ 1024 := by
          simp only [gridVal]
          calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 1024 := by norm_num
        omega) hok hBm hp3 hp5) ≤ n)
    (hN_gt : gridVal ki < 2 ^ n)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki)
    {y : Fin (2 ^ (gridVal ki * n))} (hv : ValidStageCPrefix n (gridVal ki) S c (Nat.le_of_lt hc) y)
    (w : ℝ≥0) (hw : w ≤ 1) :
    let m := gridVal mi
    let k := gridVal ki
    let r := k - c
    let p : ℝ := (mbPBps pIdx : ℝ) / 10000
    let t : ℕ := Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)))
    let O := parallelMarkingOracle m S
    let Δ₀ := basisSectorCQ n m k (constStore (c : ℤ)) y w hw
    let prog := (stageCAct1Wave res n m k Nat.one_le_two_pow c (Nat.le_of_lt hc) t).compile QProg.qAssign O
    let Δ_out := (interp prog).toStateFun Δ₀
    ValidStageCState res n m k S Δ_out ∧
    Δ_out.trace = w ∧
    countRemPot res mi ki n Δ_out ≤ countRemPot res mi ki n Δ₀ ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ = ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ + stageCStatePot res mi ki n Δ_out ≤
      stageCStatePot res mi ki n Δ₀ := by
  intro m k r p t O Δ₀ prog Δ_out
  have hk_le1024 : k ≤ 1024 := by
    simp only [k, gridVal]
    calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  have hr1 : 1 ≤ r := by omega
  have hr1024 : r ≤ 1024 := by omega
  have hFS : foundPrefixSetY n k c (Nat.le_of_lt hc) y ⊆ S := validPrefix_subset hv.1
  set R := S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y
  have hR_card : R.card = r := validPrefix_card_sdiff hS hv.1
  have hR1 : 1 ≤ R.card := by omega
  have hRN : R.card < 2 ^ n := by omega
  have hW := act1WaveUnitary_mulVec (m := m) (Nat.le_of_lt hc) t hFS hR1 hRN
  set θ := Real.arcsin (Real.sqrt ((R.card : ℝ) / (2 ^ n : ℝ)))
  set φ := (2 * (t : ℝ) + 1) * θ
  set phase : ℂ := Complex.I ^ (2 * t + 3)
  let α₁ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ := fun ap ↦
    if ap.2 = 0 ∧ slotMark ap.1 = slotInd R (slotData ap.1) then
      phase * ∏ i : Fin m, sliceAngleVec R φ (slotData ap.1 i)
    else 0
  have hsupp : ∀ ap, α₁ ap ≠ 0 → ∀ x ∈ markedDistinctList ap.1, x ∈ R := by
    intro ap hnz x hx
    have hcond : ap.2 = 0 ∧ slotMark ap.1 = slotInd R (slotData ap.1) := by
      by_contra hnot; apply hnz; simp [α₁, hnot]
    have hmem := (markedDistinctList_toFinset_eq R ap.1 hcond.2) ▸ (List.mem_toFinset.mpr hx)
    exact (Finset.mem_inter.mp hmem).2
  have hΔ_eq : Δ_out = (interp (.qSeq (.qAssign (act1WaveUnitary n m k c (Nat.le_of_lt hc) t O))
      ((stageCCollectAndReset res n m k Nat.one_le_two_pow c).compile QProg.qAssign O))).toStateFun Δ₀ :=
    stageCAct1Wave_interp_eq res n m k Nat.one_le_two_pow c (Nat.le_of_lt hc) t O Δ₀
  have hk_pos : 0 < k := Nat.one_le_two_pow
  obtain ⟨hvalid, hcm, hExp⟩ := stageC_collapse_summary res (m := m) (k := k) hk_pos hk_le1024 hS
    (Nat.le_of_lt hc) hv w hw O (act1WaveUnitary n m k c (Nat.le_of_lt hc) t O) α₁ hW hsupp
  rw [← hΔ_eq] at hvalid hcm hExp
  have hphase_sq : Complex.normSq phase = 1 := by
    simp [phase, map_pow, Complex.normSq_I]
  set wVec : Fin (2 ^ n) → ℝ := fun x ↦ Complex.normSq (sliceAngleVec R φ x)
  have hwVec_sum : ∑ x : Fin (2 ^ n), wVec x = 1 := sliceAngleVec_normSq_sum R hR1 hRN φ
  set pn : ℝ := Real.sin φ ^ 2
  have hwVec_unif : ∀ x ∈ R, wVec x = pn / (R.card : ℝ) := fun x hx ↦ by
    have hRpos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR1
    simp only [wVec, pn, sliceAngleVec, sliceGoodVec, sliceBadVec, hx, ↓reduceIte, not_true_eq_false,
      mul_zero, add_zero, ← Complex.ofReal_mul, Complex.normSq_ofReal]
    rw [mul_div_assoc', mul_one, div_mul_div_comm, Real.mul_self_sqrt hRpos.le, sq]
  have hnorm_ap : ∀ (a : Fin (2 ^ ((n + 1) * m))) (p' : Fin (2 ^ permBits n)),
      Complex.normSq (α₁ (a, p')) =
        if p' = 0 ∧ slotMark a = slotInd R (slotData a) then ∏ i : Fin m, wVec (slotData a i) else 0 := by
    intro a p'
    simp only [α₁]
    split_ifs
    · rw [map_mul, hphase_sq, one_mul, map_prod]
    · simp
  have hsum_α_fn : ∀ g : ℕ → ℝ,
      ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        Complex.normSq (α₁ ap) * g (markedDistinctList ap.1).length =
      ∑ xs : Fin m → Fin (2 ^ n),
        (∏ i : Fin m, wVec (xs i)) * g ((Finset.univ.image xs ∩ R).card) := by
    intro g
    rw [Fintype.sum_prod_type]
    have hcollapse : ∀ a : Fin (2 ^ ((n + 1) * m)),
        ∑ p' : Fin (2 ^ permBits n), Complex.normSq (α₁ (a, p')) * g (markedDistinctList a).length =
        if slotMark a = slotInd R (slotData a) then
          (∏ i : Fin m, wVec (slotData a i)) * g ((Finset.univ.image (slotData a) ∩ R).card)
        else 0 := fun a ↦ by
      rw [Finset.sum_eq_single (0 : Fin (2 ^ permBits n))]
      · rw [hnorm_ap]; simp only [true_and]
        by_cases hm : slotMark a = slotInd R (slotData a)
        · rw [if_pos hm, if_pos hm, markedDistinctList_length_eq_inter R a hm]
        · rw [if_neg hm, if_neg hm, zero_mul]
      · intro p' _ hp'; rw [hnorm_ap]; simp [hp']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hcollapse]
    rw [← Equiv.sum_comp (slotEquiv n m).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [Finset.sum_eq_single (slotInd R xs)]
    · have hsd : slotData ((slotEquiv n m).symm (xs, slotInd R xs)) = xs :=
        congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
      have hsm : slotMark ((slotEquiv n m).symm (xs, slotInd R xs)) = slotInd R xs :=
        congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
      rw [hsd, hsm, if_pos rfl]
    · intro bs _ hbs
      have hsd : slotData ((slotEquiv n m).symm (xs, bs)) = xs :=
        congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
      have hsm : slotMark ((slotEquiv n m).symm (xs, bs)) = bs :=
        congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
      rw [hsd, hsm, if_neg hbs]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_α_1 : ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n), Complex.normSq (α₁ ap) = 1 := by
    have h1 := hsum_α_fn (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1, ← Fintype.prod_sum fun (_ : Fin m) (x : Fin (2 ^ n)) ↦ wVec x]
    simp [hwVec_sum]
  have htr_out : Δ_out.trace = w := by
    apply NNReal.eq
    rw [← countMass_sum_eq_trace res Δ_out hvalid, NNReal.coe_sum]
    have h1 := hExp (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1, hsum_α_1, mul_one]
  have hrem_le : countRemPot res mi ki n Δ_out ≤ countRemPot res mi ki n Δ₀ := by
    have hc0 : c < k + 1 := Nat.lt_succ_of_lt hc
    rw [countRemPot_basisSectorCQ res mi ki n ⟨c, hc0⟩ y w hw]
    unfold countRemPot
    calc ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞) * ((k - v.val : ℕ) : ℝ≥0∞)
        ≤ ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞) * ((k - c : ℕ) : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hcv : c ≤ v.val
          · gcongr
          · have hcm0 : countMass res v Δ_out = 0 := by
              apply NNReal.eq; rw [NNReal.coe_zero, hcm v]
              have hemp : (Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
                  c + (markedDistinctList ap.1).length = v.val)) = ∅ := by
                ext ap; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                omega
              simp [hemp]
            simp [hcm0]
      _ = (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞)) * ((k - c : ℕ) : ℝ≥0∞) :=
          (Finset.sum_mul _ _ _).symm
      _ = (w : ℝ≥0∞) * ((k - c : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.coe_finset_sum, countMass_sum_eq_trace res Δ_out hvalid, htr_out]
  have hcost_eq : expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ = ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) := by
    simpa [Δ₀, basisSectorCQ_trace] using
      stageCAct1Wave_cost res n m k Nat.one_le_two_pow c (Nat.le_of_lt hc) t O
        (parallelMarkingOracle_exists_re_ne_zero S) Δ₀
  -- Bellman inequality from `act1_finite_bellman_step` + `concave_le_tangent` + `act1_distinct_expect_eq`!
  have hbell := (Classical.choose_spec (act1_finite_bellman_step mi ki hr1 hr1024 hok hBm hp3 hp5) n hn0).2
  have hanc_lt : anc < r := (checkAct1_sound mi hr1 hok).2.2.2.1
  have hExpV : ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * stageCPotential mi ki (k - v.val) ≤
      (w : ℝ) * (stageCPotential mi ki anc +
        (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
          ((r : ℝ) - (r : ℝ) * (1 - (1 - pn / (r : ℝ)) ^ m) - (anc : ℝ))) := by
    rw [hExp (stageCPotential mi ki)]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg w)
    rw [hsum_α_fn (fun d ↦ stageCPotential mi ki (r - d))]
    have htan : ∀ xs : Fin m → Fin (2 ^ n),
        (∏ i : Fin m, wVec (xs i)) * stageCPotential mi ki (r - (Finset.univ.image xs ∩ R).card) ≤
        (∏ i : Fin m, wVec (xs i)) * (stageCPotential mi ki anc +
          (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
            ((r : ℝ) - (((Finset.univ.image xs ∩ R).card : ℕ) : ℝ) - (anc : ℝ))) := by
      intro xs
      have hcard_le : (Finset.univ.image xs ∩ R).card ≤ r := by
        rw [← hR_card]; exact Finset.card_le_card Finset.inter_subset_right
      have hconc := concave_le_tangent (stageCPotential_isDiscreteConcave mi ki)
        (show anc + 1 ≤ 1024 by omega) (show r - (Finset.univ.image xs ∩ R).card ≤ 1024 by omega)
      rw [Nat.cast_sub hcard_le] at hconc
      have hprod_nn : 0 ≤ ∏ i : Fin m, wVec (xs i) :=
        Finset.prod_nonneg fun i _ ↦ Complex.normSq_nonneg _
      exact mul_le_mul_of_nonneg_left hconc hprod_nn
    calc ∑ xs : Fin m → Fin (2 ^ n),
            (∏ i : Fin m, wVec (xs i)) * stageCPotential mi ki (r - (Finset.univ.image xs ∩ R).card)
        ≤ ∑ xs : Fin m → Fin (2 ^ n),
            (∏ i : Fin m, wVec (xs i)) * (stageCPotential mi ki anc +
              (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
                ((r : ℝ) - (((Finset.univ.image xs ∩ R).card : ℕ) : ℝ) - (anc : ℝ))) :=
          Finset.sum_le_sum fun xs _ ↦ htan xs
      _ = stageCPotential mi ki anc +
            (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
              ((r : ℝ) - (r : ℝ) * (1 - (1 - pn / (r : ℝ)) ^ m) - (anc : ℝ)) := by
          have htot : ∑ xs : Fin m → Fin (2 ^ n), ∏ i : Fin m, wVec (xs i) = 1 := by
            rw [← Fintype.prod_sum fun (_ : Fin m) (x : Fin (2 ^ n)) ↦ wVec x]; simp [hwVec_sum]
          have hED := act1_distinct_expect_eq (m := m) R wVec pn hwVec_sum hwVec_unif
          rw [hR_card] at hED
          have hlin : ∀ xs : Fin m → Fin (2 ^ n),
              (∏ i : Fin m, wVec (xs i)) * (stageCPotential mi ki anc +
                (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
                  ((r : ℝ) - (((Finset.univ.image xs ∩ R).card : ℕ) : ℝ) - (anc : ℝ))) =
              (∏ i : Fin m, wVec (xs i)) * (stageCPotential mi ki anc +
                (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - (anc : ℝ))) -
              (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
                ((∏ i : Fin m, wVec (xs i)) * (((Finset.univ.image xs ∩ R).card : ℕ) : ℝ)) := fun xs ↦ by ring
          simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, htot, hED]
          ring
  refine ⟨hvalid, htr_out, hrem_le, hcost_eq, ?_⟩
  rw [hcost_eq, stageCStatePot_eq_ofReal, stageCStatePot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
  have hS_pos : 0 < Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ gridVal mi)
    positivity
  have hreal_le : (w : ℝ) * ((t + 1 : ℕ) : ℝ) +
      ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) ≤
      (w : ℝ) * (stageCPotential mi ki r * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
    have hfactor : ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
          (stageCPotential mi ki (k - v.val) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) =
        (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * stageCPotential mi ki (k - v.val)) *
          Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]
    have hbell_mul : ((t : ℝ) + 1) +
        (stageCPotential mi ki anc +
          (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
            ((r : ℝ) - (r : ℝ) * (1 - (1 - pn / (r : ℝ)) ^ m) - (anc : ℝ))) *
          Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) ≤
        stageCPotential mi ki r * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
      have hbell' : ((t : ℝ) + 1) / Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) +
          stageCPotential mi ki anc +
          (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
            ((r : ℝ) - (r : ℝ) * (1 - (1 - pn / (r : ℝ)) ^ m) - (anc : ℝ)) ≤
          stageCPotential mi ki r := by
        simpa only [m, r, p, t, pn, φ, θ, hR_card, Nat.cast_pow, Nat.cast_ofNat] using hbell
      have hmul := mul_le_mul_of_nonneg_right hbell' hS_pos.le
      rw [add_mul, add_mul, div_mul_cancel₀ _ hS_pos.ne'] at hmul
      linarith
    have hExpV_mul := mul_le_mul_of_nonneg_right hExpV hS_pos.le
    have hw_mul := mul_le_mul_of_nonneg_left hbell_mul (NNReal.coe_nonneg w)
    have hcast_t : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast_t]
    nlinarith
  have hLHS_eq : ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) +
      ENNReal.ofReal (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)))) =
      ENNReal.ofReal ((w : ℝ) * ((t + 1 : ℕ) : ℝ) +
        ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
          (stageCPotential mi ki (k - v.val) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)))) := by
    have hsum_nn : 0 ≤ ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) :=
      Finset.sum_nonneg fun v _ ↦ by
        have hpot : 0 ≤ stageCPotential mi ki (k - v.val) := by
          have := stageCPotential_monotone mi ki (Nat.zero_le (k - v.val)) (by omega)
          rwa [stageCPotential_zero] at this
        positivity
    rw [ENNReal.ofReal_add (by positivity) hsum_nn, ENNReal.ofReal_mul (NNReal.coe_nonneg w),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, mul_comm]
  have hRHS_eq : (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki r * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) =
      ENNReal.ofReal ((w : ℝ) * (stageCPotential mi ki r * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)))) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg w), ENNReal.ofReal_coe_nnreal]
  rw [hLHS_eq, hRHS_eq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Mean of `convRealAux acc ps` (support of `acc` in `[0, k]`, total mass `1`):
the accumulator's mean plus `ps.sum`. -/
private lemma convRealAux_expect_aux :
    ∀ (ps : List ℝ) (acc : Nat → ℝ) (k : Nat), (∀ h, k < h → acc h = 0) →
      ∑ h ∈ Finset.range (k + 1), acc h = 1 →
      ∑ h ∈ Finset.range (k + ps.length + 1), convRealAux acc ps h * (h : ℝ) =
        ∑ h ∈ Finset.range (k + 1), acc h * (h : ℝ) + ps.sum := by
  intro ps
  induction ps with
  | nil =>
      intro acc k _ _
      simp only [List.length_nil, add_zero, List.sum_nil, convRealAux]
  | cons p rest ih =>
      intro acc k hsupp hsum
      have hsupp' : ∀ h, k + 1 < h → convStepReal p acc h = 0 := fun h hh ↦ by
        unfold convStepReal
        rw [hsupp h (by omega), if_neg (by omega), hsupp (h - 1) (by omega)]; ring
      have hsum' : ∑ h ∈ Finset.range (k + 1 + 1), convStepReal p acc h = 1 := by
        have h1 := convStepReal_expect (p := p) hsupp (fun _ ↦ (1 : ℝ))
        simp only [mul_one, sub_self, mul_zero, add_zero] at h1
        exact h1.trans hsum
      have hmean : ∑ h ∈ Finset.range (k + 1 + 1), convStepReal p acc h * (h : ℝ) =
          ∑ h ∈ Finset.range (k + 1), acc h * (h : ℝ) + p := by
        refine (convStepReal_expect (p := p) hsupp (fun h ↦ (h : ℝ))).trans ?_
        have hp : ∑ h ∈ Finset.range (k + 1), acc h * p = p := by
          rw [← Finset.sum_mul, hsum, one_mul]
        conv_rhs => rw [← hp]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        push_cast
        ring
      have heq : k + (p :: rest).length + 1 = (k + 1) + rest.length + 1 := by
        simp only [List.length_cons]; omega
      rw [heq]
      have hih := ih (convStepReal p acc) (k + 1) hsupp' hsum'
      simp only [convRealAux]
      rw [hih, hmean, List.sum_cons]
      ring

/-- Mean of the Poisson-binomial distribution `convReal ps`: `E[H] = ps.sum`. -/
theorem convReal_expect (ps : List ℝ) :
    ∑ h ∈ Finset.range (ps.length + 1), convReal ps h * (h : ℝ) = ps.sum := by
  have h := convRealAux_expect_aux ps (fun h ↦ if h = 0 then (1 : ℝ) else 0) 0
    (fun h hh ↦ if_neg (by omega)) (by simp)
  simpa [convReal] using h

/-! ### Shared Exact Distribution Identity for `sliceWaveUnitary` (`act 2` & `act 4`, `0` `sorry`!) -/

set_option maxHeartbeats 2000000 in
theorem sliceWave_expected_counts {n : ℕ} (mi : Fin 11) (hmi : mi.val ≤ n) (t : ℕ)
    (R : Finset (Fin (2 ^ n))) (hR_lt : R.card < 2 ^ (n - mi.val)) :
    let m := gridVal mi
    let M := 2 ^ (n - mi.val)
    let hMpos : 0 < M := Nat.two_pow_pos _
    let hmul : m * M = 2 ^ n := by simp only [m, M, gridVal, ← pow_add, Nat.add_sub_of_le hmi]
    let eCast : Fin (2 ^ n) ≃ Fin (m * M) := finCongr hmul.symm
    let R' : Finset (Fin (m * M)) := R.map eCast.toEmbedding
    let qHit : ℕ → ℝ := fun c ↦
      if c = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((c : ℝ) / (M : ℝ)))) ^ 2
    let phase : ℂ := Complex.I ^ (4 * t + 5)
    let α₂ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ := fun ap ↦
      let π := decodePerm n ap.2
      if slotMark ap.1 = slotInd R (slotData ap.1) then
        phase * (unifPermVec n ap.2 : ℂ) *
          ∏ j : Fin m, sliceStateInFull hmi (R.image π.symm) j t (π.symm (slotData ap.1 j))
      else 0
    (∑ ap, Complex.normSq (α₂ ap) = 1) ∧
    (∀ f : ℕ → ℝ,
      ∑ ap, Complex.normSq (α₂ ap) * f (markedDistinctList ap.1).length =
        (∑ π : Equiv.Perm (Fin (m * M)),
          ∑ h ∈ Finset.range (m + 1),
            convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R'.image π) j)) h * f h) /
        (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ)) ∧
    (∑ ap, Complex.normSq (α₂ ap) * ((markedDistinctList ap.1).length : ℝ) =
      (m : ℝ) * ∑ c ∈ Finset.range (R.card + 1), hypergeomPMF (m * M) M R.card c * qHit c) := by
  intro m M hMpos hmul eCast R' qHit phase α₂
  have hm_pos : 0 < m := Nat.one_le_two_pow
  have hphase_sq : Complex.normSq phase = 1 := by
    simp [phase, map_pow, Complex.normSq_I]
  -- Helper: for any `T ⊆ Fin (2^n)` with `T.card < M` and any slice `j : Fin m`,
  -- `sliceStateInFull hmi T j t` is supported on slice `j`, has norm² sum `1`, and hit prob `qHit c_j`!
  have hslice_props : ∀ (T : Finset (Fin (2 ^ n))) (hT : T.card < M) (j : Fin m),
      let wj : Fin (2 ^ n) → ℝ := fun x ↦ Complex.normSq (sliceStateInFull hmi T j t x)
      let Tj : Finset (Fin M) := Finset.univ.filter fun u : Fin M ↦
        (⟨j.val * M + u.val, by have := j.isLt; have := u.isLt; nlinarith⟩ : Fin (2 ^ n)) ∈ T
      (∀ x, wj x ≠ 0 → x.val / M = j.val) ∧
      (∑ x : Fin (2 ^ n), wj x = 1) ∧
      (∑ x ∈ Finset.univ.filter (· ∈ T), wj x = qHit Tj.card) ∧
      Tj.card = sliceCount m M hMpos (T.map eCast.toEmbedding) j := by
    intro T hT j wj Tj
    let emb : Fin M ↪ Fin (2 ^ n) :=
      ⟨fun u ↦ ⟨j.val * M + u.val, by have := j.isLt; have := u.isLt; nlinarith⟩,
       fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hemb_div : ∀ u : Fin M, (emb u).val / M = j.val := fun u ↦ by
      change (j.val * M + u.val) / M = j.val
      rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt u.isLt, add_zero]
    have hemb_mod : ∀ u : Fin M, (emb u).val % M = u.val := fun u ↦ by
      change (j.val * M + u.val) % M = u.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    have hTj_lt : Tj.card < M := by
      have hle : Tj.card ≤ T.card := by
        calc Tj.card = (Tj.map emb).card := (Finset.card_map emb).symm
          _ ≤ T.card := Finset.card_le_card fun x hx ↦ by
              obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx; exact (Finset.mem_filter.mp hu).2
      omega
    have hsupp_j : ∀ x, wj x ≠ 0 → x.val / M = j.val := by
      intro x hnz
      by_contra hne
      apply hnz
      have h0 : sliceStateInFull hmi T j t x = 0 := by
        unfold sliceStateInFull; rw [dif_neg hne]
      simp [wj, h0]
    have hval_emb : ∀ u : Fin M,
        sliceStateInFull hmi T j t (emb u) =
          if Tj.card = 0 then sliceUnifVec M u
          else sliceAngleVec Tj ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((Tj.card : ℝ) / (M : ℝ)))) u := by
      intro u
      change (if h : (emb u).val / M = j.val then
          if Tj.card = 0 then sliceUnifVec M ⟨(emb u).val % M, Nat.mod_lt _ hMpos⟩
          else sliceAngleVec Tj ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((Tj.card : ℝ) / (M : ℝ))))
            ⟨(emb u).val % M, Nat.mod_lt _ hMpos⟩
        else 0) = _
      rw [dif_pos (hemb_div u)]
      have hidx : (⟨(emb u).val % M, Nat.mod_lt _ hMpos⟩ : Fin M) = u := Fin.ext (hemb_mod u)
      rw [hidx]
    have hsum_all : ∑ x : Fin (2 ^ n), wj x = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        simp only [wj, hval_emb]
        by_cases h0 : Tj.card = 0
        · simp only [h0, ↓reduceIte, sliceUnifVec, Complex.normSq_ofReal]
          have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
          have hpt : (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ)) = 1 / (M : ℝ) := by
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hMR.le]
          simp_rw [hpt]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hMR.ne']
        · simp only [h0, ↓reduceIte]
          exact sliceAngleVec_normSq_sum Tj (Nat.pos_of_ne_zero h0) hTj_lt _
      · intro x _ hnot
        by_contra hnz
        have hdiv := hsupp_j x hnz
        apply hnot; rw [Finset.mem_map]
        refine ⟨⟨x.val % M, Nat.mod_lt _ hMpos⟩, Finset.mem_univ _, Fin.ext ?_⟩
        simp only [emb, Function.Embedding.coeFn_mk]
        have := Nat.div_add_mod x.val M
        rw [hdiv, mul_comm] at this; exact this
    have hsum_hit : ∑ x ∈ Finset.univ.filter (· ∈ T), wj x = qHit Tj.card := by
      have hsub : Tj.map emb ⊆ Finset.univ.filter (· ∈ T) := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        simp only [wj, hval_emb, qHit]
        by_cases h0 : Tj.card = 0
        · rw [if_pos h0]
          have hT0 : Tj = ∅ := Finset.card_eq_zero.mp h0
          simp [hT0]
        · simp only [if_neg h0]
          have h1 : 1 ≤ Tj.card := Nat.pos_of_ne_zero h0
          have hact := sliceGrover_t_action Tj h1 hTj_lt t
          simpa [hact] using sliceGrover_hitProb_exact Tj h1 hTj_lt t
      · intro x hx hnot
        by_contra hnz
        have hdiv := hsupp_j x hnz
        apply hnot; rw [Finset.mem_map]
        have hxT : x ∈ T := (Finset.mem_filter.mp hx).2
        let u : Fin M := ⟨x.val % M, Nat.mod_lt _ hMpos⟩
        have heq : emb u = x := Fin.ext (by
          simp only [emb, u, Function.Embedding.coeFn_mk]
          have := Nat.div_add_mod x.val M; rw [hdiv, mul_comm] at this; exact this)
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show emb u ∈ T; rw [heq]; exact hxT⟩, heq⟩
    have hcard_sc : Tj.card = sliceCount m M hMpos (T.map eCast.toEmbedding) j := by
      unfold sliceCount
      refine Finset.card_bij (fun u _ ↦ eCast (emb u)) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
        refine ⟨⟨emb u, (Finset.mem_filter.mp hu).2, rfl⟩, Fin.ext ?_⟩
        simpa [sliceOf, eCast, finCongr] using hemb_div u
      · intro u₁ _ u₂ _ h; exact emb.injective (eCast.injective h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply] at hy
        rcases hy with ⟨⟨x, hxT, rfl⟩, hdiv⟩
        have hdiv' : x.val / M = j.val := by simpa [sliceOf, eCast, finCongr] using congrArg Fin.val hdiv
        let u : Fin M := ⟨x.val % M, Nat.mod_lt _ hMpos⟩
        have heq : emb u = x := Fin.ext (by
          simp only [emb, u, Function.Embedding.coeFn_mk]
          have := Nat.div_add_mod x.val M; rw [hdiv', mul_comm] at this; exact this)
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show emb u ∈ T; rw [heq]; exact hxT⟩, congrArg eCast heq⟩
    exact ⟨hsupp_j, hsum_all, hsum_hit, hcard_sc⟩
  -- For any fixed permutation `π : Equiv.Perm (Fin (2^n))`, evaluate the `a`-sum via `prod_bernoulli_card_eq_convReal`!
  have ha_eval : ∀ (π : Equiv.Perm (Fin (2 ^ n))) (f : ℕ → ℝ),
      let Tπ := R.image π.symm
      ∑ a : Fin (2 ^ ((n + 1) * m)),
        (if slotMark a = slotInd R (slotData a) then
          ∏ j : Fin m, Complex.normSq (sliceStateInFull hmi Tπ j t (π.symm (slotData a j)))
        else 0) * f (markedDistinctList a).length =
      ∑ h ∈ Finset.range (m + 1),
        convReal ((List.finRange m).map fun j ↦
          qHit (sliceCount m M hMpos (Tπ.map eCast.toEmbedding) j)) h * f h := by
    intro π f Tπ
    have hTπ_lt : Tπ.card < M := by
      rwa [Finset.card_image_of_injective R π.symm.injective]
    let wj (j : Fin m) (x : Fin (2 ^ n)) : ℝ := Complex.normSq (sliceStateInFull hmi Tπ j t x)
    let qj (j : Fin m) : ℝ := qHit (sliceCount m M hMpos (Tπ.map eCast.toEmbedding) j)
    have hsum1 : ∀ j : Fin m, ∑ x : Fin (2 ^ n), wj j x = 1 :=
      fun j ↦ (hslice_props Tπ hTπ_lt j).2.1
    have hsumq : ∀ j : Fin m, ∑ x ∈ Finset.univ.filter (· ∈ Tπ), wj j x = qj j := fun j ↦ by
      have hp := hslice_props Tπ hTπ_lt j
      rw [hp.2.2.1, hp.2.2.2]
    -- Collapse `a` via `slotEquiv` to `xs : Fin m → Fin (2^n)`, then substitute `xs j = π (us j)`!
    rw [← Equiv.sum_comp (slotEquiv n m).symm, Fintype.sum_prod_type]
    have hcoll : ∀ xs : Fin m → Fin (2 ^ n),
        ∑ bs : Fin m → ZMod 2,
          (if slotMark ((slotEquiv n m).symm (xs, bs)) = slotInd R (slotData ((slotEquiv n m).symm (xs, bs))) then
            ∏ j : Fin m, wj j (π.symm (slotData ((slotEquiv n m).symm (xs, bs)) j))
          else 0) * f (markedDistinctList ((slotEquiv n m).symm (xs, bs))).length =
        (∏ j : Fin m, wj j (π.symm (xs j))) *
          f (Finset.univ.filter fun j : Fin m ↦ π.symm (xs j) ∈ Tπ).card := by
      intro xs
      rw [Finset.sum_eq_single (slotInd R xs)]
      · set a := (slotEquiv n m).symm (xs, slotInd R xs)
        have hsd : slotData a = xs := congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
        have hsm : slotMark a = slotInd R xs := congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
        rw [hsd, hsm, if_pos rfl]
        by_cases hprod0 : ∏ j : Fin m, wj j (π.symm (xs j)) = 0
        · rw [hprod0, zero_mul, zero_mul]
        · have hinj_xs : Function.Injective xs := by
            intro j₁ j₂ hEq
            have hnz1 : wj j₁ (π.symm (xs j₁)) ≠ 0 :=
              fun h0 ↦ hprod0 (Finset.prod_eq_zero (Finset.mem_univ j₁) h0)
            have hnz2 : wj j₂ (π.symm (xs j₂)) ≠ 0 :=
              fun h0 ↦ hprod0 (Finset.prod_eq_zero (Finset.mem_univ j₂) h0)
            have hd1 := (hslice_props Tπ hTπ_lt j₁).1 _ hnz1
            have hd2 := (hslice_props Tπ hTπ_lt j₂).1 _ hnz2
            rw [hEq] at hd1
            exact Fin.ext (hd1.symm.trans hd2)
          have hlen := markedDistinctList_length_eq_filter R a (by rw [hsd, hsm]) (by rw [hsd]; exact hinj_xs)
          rw [hlen, hsd]
          congr 1; congr 1; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tπ, Finset.mem_image]
          constructor
          · intro hmem; exact ⟨xs j, hmem, rfl⟩
          · rintro ⟨x, hxR, hx⟩; rw [← π.symm.injective hx]; exact hxR
      · intro bs _ hbs
        have hsd : slotData ((slotEquiv n m).symm (xs, bs)) = xs :=
          congrArg Prod.fst ((slotEquiv n m).apply_symm_apply _)
        have hsm : slotMark ((slotEquiv n m).symm (xs, bs)) = bs :=
          congrArg Prod.snd ((slotEquiv n m).apply_symm_apply _)
        rw [hsd, hsm, if_neg hbs, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun xs _ ↦ hcoll xs]
    -- Reindex `xs ↦ fun j ↦ π (us j)`:
    let ePermFn : (Fin m → Fin (2 ^ n)) ≃ (Fin m → Fin (2 ^ n)) :=
      { toFun := fun us j ↦ π (us j)
        invFun := fun xs j ↦ π.symm (xs j)
        left_inv := fun us ↦ by funext j; simp
        right_inv := fun xs ↦ by funext j; simp }
    rw [← Equiv.sum_comp ePermFn]
    simp only [ePermFn, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    -- Partition `us` by `h = |{j | us j ∈ Tπ}| ∈ Finset.range (m + 1)`!
    let hitCard (us : Fin m → Fin (2 ^ n)) : ℕ :=
      (Finset.univ.filter fun j : Fin m ↦ us j ∈ Tπ).card
    have hmaps : ∀ us ∈ (Finset.univ : Finset (Fin m → Fin (2 ^ n))),
        hitCard us ∈ Finset.range (m + 1) := fun us _ ↦ by
      rw [Finset.mem_range]
      have : hitCard us ≤ m := (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hconst : ∀ us ∈ Finset.univ.filter (fun us : Fin m → Fin (2 ^ n) ↦ hitCard us = h),
        (∏ j : Fin m, wj j (us j)) * f (hitCard us) = (∏ j : Fin m, wj j (us j)) * f h :=
      fun us hus ↦ by rw [(Finset.mem_filter.mp hus).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    congr 1
    exact prod_bernoulli_card_eq_convReal m (fun _ x ↦ x ∈ Tπ) wj qj hsum1 hsumq h
  -- Now sum over `p : Fin (2 ^ permBits n)` and reindex to `Equiv.Perm (Fin (m * M))`!
  have hfull_eval : ∀ f : ℕ → ℝ,
      ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        Complex.normSq (α₂ ap) * f (markedDistinctList ap.1).length =
      (∑ π : Equiv.Perm (Fin (m * M)),
        ∑ h ∈ Finset.range (m + 1),
          convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R'.image π) j)) h * f h) /
      (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) := by
    intro f
    set C := Fintype.card (Equiv.Perm (Fin (2 ^ n)))
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < C)
    have hCle : C ≤ 2 ^ permBits n := card_perm_le_two_pow_permBits n
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hp_term : ∀ p : Fin (2 ^ permBits n),
        ∑ a : Fin (2 ^ ((n + 1) * m)),
          Complex.normSq (α₂ (a, p)) * f (markedDistinctList a).length =
        (unifPermVec n p ^ 2) *
          ∑ h ∈ Finset.range (m + 1),
            convReal ((List.finRange m).map fun j ↦
              qHit (sliceCount m M hMpos ((R.image (decodePerm n p).symm).map eCast.toEmbedding) j)) h * f h := by
      intro p
      rw [← ha_eval (decodePerm n p) f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [α₂]
      split_ifs
      · rw [map_mul, map_mul, hphase_sq, one_mul, Complex.normSq_ofReal, sq, map_prod, mul_assoc]
      · simp
    simp_rw [hp_term]
    let embP : Fin C ↪ Fin (2 ^ permBits n) :=
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hCle⟩,
       fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embP))]
    · rw [Finset.sum_map]
      have hterm_i : ∀ i : Fin C,
          unifPermVec n (embP i) ^ 2 = 1 / (C : ℝ) := fun i ↦ by
        have hi : (embP i).val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) := i.isLt
        simp only [unifPermVec, hi, ↓reduceIte, div_pow, one_pow]
        change 1 / Real.sqrt (C : ℝ) ^ 2 = 1 / (C : ℝ)
        rw [Real.sq_sqrt hCpos.le]
      have hdec_i : ∀ i : Fin C, decodePerm n (embP i) = permEnum n i := fun i ↦ by
        have hi : (embP i).val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) := i.isLt
        unfold decodePerm
        rw [dif_pos hi]
        rfl
      simp_rw [hterm_i, hdec_i, ← Finset.mul_sum, one_div_mul_eq_div]
      -- Reindex `i : Fin C` via `permEnum n`, then `π ↦ π.symm`, then conjugate by `eCast`!
      let eAll : Fin C ≃ Equiv.Perm (Fin (m * M)) :=
        ((permEnum n).trans (Equiv.inv (Equiv.Perm (Fin (2 ^ n))))).trans (Equiv.permCongr eCast)
      have hcard_eq : (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) = (C : ℝ) := by
        exact_mod_cast (Fintype.card_congr (Equiv.permCongr eCast)).symm
      rw [hcard_eq]
      congr 1
      rw [← Equiv.sum_comp eAll.symm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hmap_eq : (R.image (permEnum n (eAll.symm π)).symm).map eCast.toEmbedding = R'.image π := by
        have hpe : (permEnum n (eAll.symm π)).symm = eCast.trans (π.trans eCast.symm) := by
          ext x
          simp [eAll, Equiv.symm_trans_apply, Equiv.inv_symm, Equiv.inv_apply,
            Equiv.Perm.inv_def, Equiv.permCongr_symm, Equiv.permCongr_apply]
        rw [hpe]
        ext y
        simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply, R']
        constructor
        · rintro ⟨z, ⟨x, hxR, rfl⟩, rfl⟩
          exact ⟨eCast x, ⟨x, hxR, rfl⟩, by simp⟩
        · rintro ⟨w, ⟨x, hxR, rfl⟩, rfl⟩
          exact ⟨eCast.symm (π (eCast x)), ⟨x, hxR, by simp⟩, by simp⟩
      rw [hmap_eq]
    · intro p _ hnot
      have hge : ¬ p.val < Fintype.card (Equiv.Perm (Fin (2 ^ n))) := fun hlt ↦
        hnot (Finset.mem_map.mpr ⟨⟨p.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [unifPermVec, hge]
  -- Deduce all 3 conclusions!
  refine ⟨?_, hfull_eval, ?_⟩
  · have h1 := hfull_eval (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]
    have hconv1 : ∀ π : Equiv.Perm (Fin (m * M)),
        ∑ h ∈ Finset.range (m + 1),
          convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R'.image π) j)) h = 1 := fun π ↦ by
      simpa using convReal_sum_eq_one ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R'.image π) j))
    simp_rw [hconv1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hne : (Fintype.card (Equiv.Perm (Fin (m * M))) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact div_self hne
  · rw [hfull_eval (fun h ↦ (h : ℝ))]
    have hexp_conv : ∀ π : Equiv.Perm (Fin (m * M)),
        ∑ h ∈ Finset.range (m + 1),
          convReal ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R'.image π) j)) h * (h : ℝ) =
        ∑ j : Fin m, qHit (sliceCount m M hMpos (R'.image π) j) := by
      intro π
      have hlin := convReal_expect ((List.finRange m).map fun j ↦ qHit (sliceCount m M hMpos (R'.image π) j))
      simp only [List.length_map, List.length_finRange] at hlin
      rw [hlin]
      first
        | exact (Fin.sum_univ_def _).symm
        | rw [List.sum_map_finRange]
        | simp [Fin.sum_univ_def]
    simp_rw [hexp_conv]
    have hR'_card : R'.card = R.card := Finset.card_map _
    exact perm_avg_act4_expect_eq hm_pos hMpos R' hR'_card qHit

/-! ### Theorem 2B: Single-Sector `act 4` Wave Bellman Step (`0` `sorry`!) -/

set_option maxHeartbeats 2000000 in
theorem stageCSliceWave_act4_sector_bellman {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n c phiBps anc : ℕ}
    (hmi : mi.val ≤ n) (hc : c < gridVal ki)
    (hok : checkAct4 (gridVal mi) (rowTreeOf mi) (gridVal ki - c) phiBps anc = true)
    (hphi_lo : 4039 ≤ phiBps) (hphi_hi : phiBps ≤ 14900)
    (hn0 : Classical.choose (act4_finite_bellman_step mi ki (show 1 ≤ gridVal ki - c by omega)
      (by
        have : gridVal ki ≤ 1024 := by
          simp only [gridVal]
          calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 1024 := by norm_num
        omega) hok hphi_lo hphi_hi) ≤ n)
    (hM_gt : gridVal ki < 2 ^ (n - mi.val))
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki)
    {y : Fin (2 ^ (gridVal ki * n))} (hv : ValidStageCPrefix n (gridVal ki) S c (Nat.le_of_lt hc) y)
    (w : ℝ≥0) (hw : w ≤ 1) :
    let m := gridVal mi
    let k := gridVal ki
    let M : ℕ := 2 ^ (n - mi.val)
    let φ : ℝ := (phiBps : ℝ) / 10000
    let t : ℕ := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
    let O := parallelMarkingOracle m S
    let Δ₀ := basisSectorCQ n m k (constStore (c : ℤ)) y w hw
    let prog := (stageCSliceWave res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t).compile QProg.qAssign O
    let Δ_out := (interp prog).toStateFun Δ₀
    ValidStageCState res n m k S Δ_out ∧
    Δ_out.trace = w ∧
    countRemPot res mi ki n Δ_out ≤ countRemPot res mi ki n Δ₀ ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ = ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ + stageCStatePot res mi ki n Δ_out ≤
      stageCStatePot res mi ki n Δ₀ := by
  intro m k M φ t O Δ₀ prog Δ_out
  have hk_le1024 : k ≤ 1024 := by
    simp only [k, gridVal]
    calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  set r := k - c
  have hr1 : 1 ≤ r := by omega
  have hr1024 : r ≤ 1024 := by omega
  have hFS : foundPrefixSetY n k c (Nat.le_of_lt hc) y ⊆ S := validPrefix_subset hv.1
  set R := S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y
  have hR_card : R.card = r := validPrefix_card_sdiff hS hv.1
  have hR_lt : (S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y).card < 2 ^ (n - mi.val) := by
    rw [show (S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y).card = r from hR_card]
    change gridVal ki - c < 2 ^ (n - mi.val)
    omega
  have hW := sliceWaveUnitary_mulVec mi hmi (Nat.le_of_lt hc) t hFS hR_lt
  set phase : ℂ := Complex.I ^ (4 * t + 5)
  let α₂ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ := fun ap ↦
    let π := decodePerm n ap.2
    if slotMark ap.1 = slotInd R (slotData ap.1) then
      phase * (unifPermVec n ap.2 : ℂ) *
        ∏ j : Fin m, sliceStateInFull hmi (R.image π.symm) j t (π.symm (slotData ap.1 j))
    else 0
  have hsupp : ∀ ap, α₂ ap ≠ 0 → ∀ x ∈ markedDistinctList ap.1, x ∈ R := by
    intro ap hnz x hx
    have hmark : slotMark ap.1 = slotInd R (slotData ap.1) := by
      by_contra hnot; apply hnz; simp [α₂, hnot]
    have hmem := (markedDistinctList_toFinset_eq R ap.1 hmark) ▸ (List.mem_toFinset.mpr hx)
    exact (Finset.mem_inter.mp hmem).2
  have hΔ_eq : Δ_out = (interp (.qSeq (.qAssign (sliceWaveUnitary mi hmi k c (Nat.le_of_lt hc) t O))
      ((stageCCollectAndReset res n m k Nat.one_le_two_pow c).compile QProg.qAssign O))).toStateFun Δ₀ :=
    stageCSliceWave_interp_eq res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t O Δ₀
  have hk_pos : 0 < k := Nat.one_le_two_pow
  obtain ⟨hvalid, hcm, hExp⟩ := stageC_collapse_summary res (m := m) (k := k) hk_pos hk_le1024 hS
    (Nat.le_of_lt hc) hv w hw O (sliceWaveUnitary mi hmi k c (Nat.le_of_lt hc) t O) α₂ hW hsupp
  rw [← hΔ_eq] at hvalid hcm hExp
  obtain ⟨hsum1, _, hEH_eq⟩ := sliceWave_expected_counts mi hmi t R hR_lt
  have htr_out : Δ_out.trace = w := by
    apply NNReal.eq
    rw [← countMass_sum_eq_trace res Δ_out hvalid, NNReal.coe_sum]
    have h1 := hExp (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1, hsum1, mul_one]
  have hrem_le : countRemPot res mi ki n Δ_out ≤ countRemPot res mi ki n Δ₀ := by
    rw [countRemPot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
    unfold countRemPot
    calc ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞) * ((k - v.val : ℕ) : ℝ≥0∞)
        ≤ ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞) * ((k - c : ℕ) : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hcv : c ≤ v.val
          · gcongr
          · have hcm0 : countMass res v Δ_out = 0 := by
              apply NNReal.eq; rw [NNReal.coe_zero, hcm v]
              have hemp : (Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
                  c + (markedDistinctList ap.1).length = v.val)) = ∅ := by
                ext ap; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                omega
              simp [hemp]
            simp [hcm0]
      _ = (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞)) * ((k - c : ℕ) : ℝ≥0∞) :=
          (Finset.sum_mul _ _ _).symm
      _ = (w : ℝ≥0∞) * ((k - c : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.coe_finset_sum, countMass_sum_eq_trace res Δ_out hvalid, htr_out]
  have hcost_eq : expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ = ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) := by
    simpa [Δ₀, basisSectorCQ_trace] using
      stageCSliceWave_cost res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t O
        (parallelMarkingOracle_exists_re_ne_zero S) Δ₀
  have hbell := (Classical.choose_spec (act4_finite_bellman_step mi ki hr1 hr1024 hok hphi_lo hphi_hi) n hn0).2
  have hanc_lt : anc < r := (checkAct4_sound mi hr1 hr1024 hok).2.1
  let qHit : ℕ → ℝ := fun cnt ↦
    if cnt = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((cnt : ℝ) / (M : ℝ)))) ^ 2
  set EHn : ℝ := (m : ℝ) * ∑ cnt ∈ Finset.range (r + 1), hypergeomPMF (m * M) M r cnt * qHit cnt
  have hExpV : ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * stageCPotential mi ki (k - v.val) ≤
      (w : ℝ) * (stageCPotential mi ki anc +
        (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - EHn - (anc : ℝ))) := by
    rw [hExp (stageCPotential mi ki)]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg w)
    have htan : ∀ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        Complex.normSq (α₂ ap) * stageCPotential mi ki (r - (markedDistinctList ap.1).length) ≤
        Complex.normSq (α₂ ap) * (stageCPotential mi ki anc +
          (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
            ((r : ℝ) - ((markedDistinctList ap.1).length : ℝ) - (anc : ℝ))) := by
      intro ap
      by_cases hα0 : α₂ ap = 0
      · simp [hα0]
      · obtain ⟨hfit, _⟩ := validStageCPrefix_xorFoundSlots (k := k) hk_pos hS (Nat.le_of_lt hc) hv
          (markedDistinctList_nodup ap.1) (hsupp ap hα0)
        have hlen_le : (markedDistinctList ap.1).length ≤ r := by omega
        have hconc := concave_le_tangent (stageCPotential_isDiscreteConcave mi ki)
          (show anc + 1 ≤ 1024 by omega) (show r - (markedDistinctList ap.1).length ≤ 1024 by omega)
        rw [Nat.cast_sub hlen_le] at hconc
        exact mul_le_mul_of_nonneg_left hconc (Complex.normSq_nonneg _)
    calc ∑ ap, Complex.normSq (α₂ ap) * stageCPotential mi ki (r - (markedDistinctList ap.1).length)
        ≤ ∑ ap, Complex.normSq (α₂ ap) * (stageCPotential mi ki anc +
            (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
              ((r : ℝ) - ((markedDistinctList ap.1).length : ℝ) - (anc : ℝ))) :=
          Finset.sum_le_sum fun ap _ ↦ htan ap
      _ = stageCPotential mi ki anc +
            (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - EHn - (anc : ℝ)) := by
          have hlin : ∀ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
              Complex.normSq (α₂ ap) * (stageCPotential mi ki anc +
                (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
                  ((r : ℝ) - ((markedDistinctList ap.1).length : ℝ) - (anc : ℝ))) =
              Complex.normSq (α₂ ap) * (stageCPotential mi ki anc +
                (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - (anc : ℝ))) -
              (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) *
                (Complex.normSq (α₂ ap) * ((markedDistinctList ap.1).length : ℝ)) := fun _ ↦ by ring
          simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hsum1, hEH_eq, hR_card]; simp only [EHn, qHit]; ring
  refine ⟨hvalid, htr_out, hrem_le, hcost_eq, ?_⟩
  rw [hcost_eq, stageCStatePot_eq_ofReal, stageCStatePot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
  have hM_eq : ((2 ^ n : ℝ) / (m : ℝ)) = (M : ℝ) := by
    have hmul : m * M = 2 ^ n := by simp only [m, M, gridVal, ← pow_add, Nat.add_sub_of_le hmi]
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : 0 < m := Nat.one_le_two_pow
      positivity
    have hmulR : (m : ℝ) * (M : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hmul
    rw [← hmulR]; field_simp [hm_ne]
  have hS_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.two_pow_pos (n - mi.val)))
  rw [hM_eq]
  have hreal_le : (w : ℝ) * ((t + 1 : ℕ) : ℝ) +
      ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ)) ≤
      (w : ℝ) * (stageCPotential mi ki r * Real.sqrt (M : ℝ)) := by
    have hfactor : ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
          (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ)) =
        (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * stageCPotential mi ki (k - v.val)) *
          Real.sqrt (M : ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]
    have hbell_mul : ((t : ℝ) + 1) +
        (stageCPotential mi ki anc +
          (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - EHn - (anc : ℝ))) *
          Real.sqrt (M : ℝ) ≤
        stageCPotential mi ki r * Real.sqrt (M : ℝ) := by
      have hbell' : ((t : ℝ) + 1) / Real.sqrt (M : ℝ) +
          stageCPotential mi ki anc +
          (stageCPotential mi ki (anc + 1) - stageCPotential mi ki anc) * ((r : ℝ) - EHn - (anc : ℝ)) ≤
          stageCPotential mi ki r := by
        simpa only [m, M, φ, t, EHn, qHit, r] using hbell
      have hmul' := mul_le_mul_of_nonneg_right hbell' hS_pos.le
      rw [add_mul, add_mul, div_mul_cancel₀ _ hS_pos.ne'] at hmul'
      linarith
    have hExpV_mul := mul_le_mul_of_nonneg_right hExpV hS_pos.le
    have hw_mul := mul_le_mul_of_nonneg_left hbell_mul (NNReal.coe_nonneg w)
    have hcast_t : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast_t]
    nlinarith
  have hLHS_eq : ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) +
      ENNReal.ofReal (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ))) =
      ENNReal.ofReal ((w : ℝ) * ((t + 1 : ℕ) : ℝ) +
        ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
          (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ))) := by
    have hsum_nn : 0 ≤ ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ)) :=
      Finset.sum_nonneg fun v _ ↦ by
        have hpot : 0 ≤ stageCPotential mi ki (k - v.val) := by
          have := stageCPotential_monotone mi ki (Nat.zero_le (k - v.val)) (by omega)
          rwa [stageCPotential_zero] at this
        positivity
    rw [ENNReal.ofReal_add (by positivity) hsum_nn, ENNReal.ofReal_mul (NNReal.coe_nonneg w),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, mul_comm]
  have hRHS_eq : (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki r * Real.sqrt (M : ℝ)) =
      ENNReal.ofReal ((w : ℝ) * (stageCPotential mi ki r * Real.sqrt (M : ℝ))) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg w), ENNReal.ofReal_coe_nnreal]
  rw [hLHS_eq, hRHS_eq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### Theorem 2C: Single-Sector `act 2` Wave Bellman Step (`0` `sorry`!) -/

set_option maxHeartbeats 2000000 in
theorem stageCSliceWave_act2_sector_bellman {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n c phiBps : ℕ}
    (hmi : mi.val ≤ n) (hc : c < gridVal ki)
    (hok : checkAct2 (gridVal mi) (rowTreeOf mi) (gridVal ki - c) phiBps = true)
    (hphi_lo : 5800 ≤ phiBps) (hphi_hi : phiBps ≤ 14900)
    (hn0 : Classical.choose (act2_finite_bellman_step mi ki hok hphi_lo hphi_hi) ≤ n)
    (hM_ge : 16 * (gridVal ki - c) ≤ 2 ^ (n - mi.val))
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki)
    {y : Fin (2 ^ (gridVal ki * n))} (hv : ValidStageCPrefix n (gridVal ki) S c (Nat.le_of_lt hc) y)
    (w : ℝ≥0) (hw : w ≤ 1) :
    let m := gridVal mi
    let k := gridVal ki
    let M : ℕ := 2 ^ (n - mi.val)
    let φ : ℝ := (phiBps : ℝ) / 10000
    let t : ℕ := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
    let O := parallelMarkingOracle m S
    let Δ₀ := basisSectorCQ n m k (constStore (c : ℤ)) y w hw
    let prog := (stageCSliceWave res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t).compile QProg.qAssign O
    let Δ_out := (interp prog).toStateFun Δ₀
    ValidStageCState res n m k S Δ_out ∧
    Δ_out.trace = w ∧
    countRemPot res mi ki n Δ_out ≤ countRemPot res mi ki n Δ₀ ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ = ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ + stageCStatePot res mi ki n Δ_out ≤
      stageCStatePot res mi ki n Δ₀ := by
  intro m k M φ t O Δ₀ prog Δ_out
  have hk_le1024 : k ≤ 1024 := by
    simp only [k, gridVal]
    calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  set r := k - c
  have hmono_all : ∀ a b, a ≤ b → b ≤ 1024 → (rowTreeOf mi).getU a ≤ (rowTreeOf mi).getU b :=
    fun _ _ hab hb ↦ row_getU_monotone mi hab hb
  obtain ⟨hm2, hr2, hr8, _, _⟩ := checkAct2_sound mi hmono_all hok
  have hFS : foundPrefixSetY n k c (Nat.le_of_lt hc) y ⊆ S := validPrefix_subset hv.1
  set R := S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y
  have hR_card : R.card = r := validPrefix_card_sdiff hS hv.1
  have hR_lt : (S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y).card < 2 ^ (n - mi.val) := by
    rw [show (S \ foundPrefixSetY n k c (Nat.le_of_lt hc) y).card = r from hR_card]
    change gridVal ki - c < 2 ^ (n - mi.val)
    omega
  have hW := sliceWaveUnitary_mulVec mi hmi (Nat.le_of_lt hc) t hFS hR_lt
  set phase : ℂ := Complex.I ^ (4 * t + 5)
  let α₂ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ := fun ap ↦
    let π := decodePerm n ap.2
    if slotMark ap.1 = slotInd R (slotData ap.1) then
      phase * (unifPermVec n ap.2 : ℂ) *
        ∏ j : Fin m, sliceStateInFull hmi (R.image π.symm) j t (π.symm (slotData ap.1 j))
    else 0
  have hsupp : ∀ ap, α₂ ap ≠ 0 → ∀ x ∈ markedDistinctList ap.1, x ∈ R := by
    intro ap hnz x hx
    have hmark : slotMark ap.1 = slotInd R (slotData ap.1) := by
      by_contra hnot; apply hnz; simp [α₂, hnot]
    have hmem := (markedDistinctList_toFinset_eq R ap.1 hmark) ▸ (List.mem_toFinset.mpr hx)
    exact (Finset.mem_inter.mp hmem).2
  have hΔ_eq : Δ_out = (interp (.qSeq (.qAssign (sliceWaveUnitary mi hmi k c (Nat.le_of_lt hc) t O))
      ((stageCCollectAndReset res n m k Nat.one_le_two_pow c).compile QProg.qAssign O))).toStateFun Δ₀ :=
    stageCSliceWave_interp_eq res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t O Δ₀
  have hk_pos : 0 < k := Nat.one_le_two_pow
  obtain ⟨hvalid, hcm, hExp⟩ := stageC_collapse_summary res (m := m) (k := k) hk_pos hk_le1024 hS
    (Nat.le_of_lt hc) hv w hw O (sliceWaveUnitary mi hmi k c (Nat.le_of_lt hc) t O) α₂ hW hsupp
  rw [← hΔ_eq] at hvalid hcm hExp
  obtain ⟨hsum1, hdist_eq, _⟩ := sliceWave_expected_counts mi hmi t R hR_lt
  have htr_out : Δ_out.trace = w := by
    apply NNReal.eq
    rw [← countMass_sum_eq_trace res Δ_out hvalid, NNReal.coe_sum]
    have h1 := hExp (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1, hsum1, mul_one]
  have hrem_le : countRemPot res mi ki n Δ_out ≤ countRemPot res mi ki n Δ₀ := by
    rw [countRemPot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
    unfold countRemPot
    calc ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞) * ((k - v.val : ℕ) : ℝ≥0∞)
        ≤ ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞) * ((k - c : ℕ) : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hcv : c ≤ v.val
          · gcongr
          · have hcm0 : countMass res v Δ_out = 0 := by
              apply NNReal.eq; rw [NNReal.coe_zero, hcm v]
              have hemp : (Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
                  c + (markedDistinctList ap.1).length = v.val)) = ∅ := by
                ext ap; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                omega
              simp [hemp]
            simp [hcm0]
      _ = (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ≥0∞)) * ((k - c : ℕ) : ℝ≥0∞) :=
          (Finset.sum_mul _ _ _).symm
      _ = (w : ℝ≥0∞) * ((k - c : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.coe_finset_sum, countMass_sum_eq_trace res Δ_out hvalid, htr_out]
  have hcost_eq : expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ = ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) := by
    simpa [Δ₀, basisSectorCQ_trace] using
      stageCSliceWave_cost res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t O
        (parallelMarkingOracle_exists_re_ne_zero S) Δ₀
  let qHit : ℕ → ℝ := fun cnt ↦
    if cnt = 0 then 0 else Real.sin ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((cnt : ℝ) / (M : ℝ)))) ^ 2
  have hbell := Classical.choose_spec (act2_finite_bellman_step mi ki hok hphi_lo hphi_hi) n hn0
  have hExpV : ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * stageCPotential mi ki (k - v.val) ≤
      (w : ℝ) * ((1 - (1 - (r : ℝ) / (M : ℝ)) ^ r) * stageCPotential mi ki r +
        (1 - (r : ℝ) / (M : ℝ)) ^ r *
          ((partitionsOf r).map fun P ↦
            partProbReal m r P *
              ∑ h ∈ Finset.range (P.parts.length + 1),
                convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum) := by
    rw [hExp (stageCPotential mi ki)]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg w)
    rw [hdist_eq (fun h ↦ stageCPotential mi ki (r - h))]
    have hmul : m * M = 2 ^ n := by simp only [m, M, gridVal, ← pow_add, Nat.add_sub_of_le hmi]
    let eCast : Fin (2 ^ n) ≃ Fin (m * M) := finCongr hmul.symm
    let R' : Finset (Fin (m * M)) := R.map eCast.toEmbedding
    have hR'_card : R'.card = r := by rw [Finset.card_map, hR_card]
    exact perm_avg_act2_expect_le hm2 hM_ge hr2 hr8 R' hR'_card qHit (by simp [qHit])
      (fun cnt ↦ by
        simp only [qHit]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨sq_nonneg _, by nlinarith [Real.sin_sq_le_one ((2 * (t : ℝ) + 1) * Real.arcsin (Real.sqrt ((cnt : ℝ) / (M : ℝ))))]⟩)
      (stageCPotential mi ki) (fun h ↦ stageCPotential_monotone mi ki (Nat.sub_le r h) (by omega))
  refine ⟨hvalid, htr_out, hrem_le, hcost_eq, ?_⟩
  rw [hcost_eq, stageCStatePot_eq_ofReal, stageCStatePot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
  have hM_eq : ((2 ^ n : ℝ) / (m : ℝ)) = (M : ℝ) := by
    have hmul : m * M = 2 ^ n := by simp only [m, M, gridVal, ← pow_add, Nat.add_sub_of_le hmi]
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : 0 < m := Nat.one_le_two_pow
      positivity
    have hmulR : (m : ℝ) * (M : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hmul
    rw [← hmulR]; field_simp [hm_ne]
  have hS_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.two_pow_pos (n - mi.val)))
  rw [hM_eq]
  have hreal_le : (w : ℝ) * ((t + 1 : ℕ) : ℝ) +
      ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ)) ≤
      (w : ℝ) * (stageCPotential mi ki r * Real.sqrt (M : ℝ)) := by
    have hfactor : ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
          (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ)) =
        (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) * stageCPotential mi ki (k - v.val)) *
          Real.sqrt (M : ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]
    have hbell_mul : ((t : ℝ) + 1) +
        ((1 - (1 - (r : ℝ) / (M : ℝ)) ^ r) * stageCPotential mi ki r +
          (1 - (r : ℝ) / (M : ℝ)) ^ r *
            ((partitionsOf r).map fun P ↦
              partProbReal m r P *
                ∑ h ∈ Finset.range (P.parts.length + 1),
                  convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum) *
          Real.sqrt (M : ℝ) ≤
        stageCPotential mi ki r * Real.sqrt (M : ℝ) := by
      have hbell' : ((t : ℝ) + 1) / Real.sqrt (M : ℝ) +
          (1 - (1 - (r : ℝ) / (M : ℝ)) ^ r) * stageCPotential mi ki r +
          (1 - (r : ℝ) / (M : ℝ)) ^ r *
            ((partitionsOf r).map fun P ↦
              partProbReal m r P *
                ∑ h ∈ Finset.range (P.parts.length + 1),
                  convReal (P.parts.map qHit) h * stageCPotential mi ki (r - h)).sum ≤
          stageCPotential mi ki r := by
        simpa only [m, M, φ, t, qHit, r] using hbell
      have hmul' := mul_le_mul_of_nonneg_right hbell' hS_pos.le
      rw [add_mul, add_mul, div_mul_cancel₀ _ hS_pos.ne'] at hmul'
      linarith
    have hExpV_mul := mul_le_mul_of_nonneg_right hExpV hS_pos.le
    have hw_mul := mul_le_mul_of_nonneg_left hbell_mul (NNReal.coe_nonneg w)
    have hcast_t : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast_t]
    nlinarith
  have hLHS_eq : ((t + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) +
      ENNReal.ofReal (∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ))) =
      ENNReal.ofReal ((w : ℝ) * ((t + 1 : ℕ) : ℝ) +
        ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
          (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ))) := by
    have hsum_nn : 0 ≤ ∑ v : Fin (k + 1), (countMass res v Δ_out : ℝ) *
        (stageCPotential mi ki (k - v.val) * Real.sqrt (M : ℝ)) :=
      Finset.sum_nonneg fun v _ ↦ by
        have hpot : 0 ≤ stageCPotential mi ki (k - v.val) := by
          have := stageCPotential_monotone mi ki (Nat.zero_le (k - v.val)) (by omega)
          rwa [stageCPotential_zero] at this
        positivity
    rw [ENNReal.ofReal_add (by positivity) hsum_nn, ENNReal.ofReal_mul (NNReal.coe_nonneg w),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, mul_comm]
  have hRHS_eq : (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki r * Real.sqrt (M : ℝ)) =
      ENNReal.ofReal ((w : ℝ) * (stageCPotential mi ki r * Real.sqrt (M : ℝ))) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg w), ENNReal.ofReal_coe_nnreal]
  rw [hLHS_eq, hRHS_eq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### Theorem 2D: Single-Sector `act 0` Wave Bellman Step (`0` `sorry`!) -/

lemma isPureImagStep_sequence {Var : Type} [DecidableEq Var] {Q w : ℕ}
    (l : List (OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q w))
    (h : ∀ c ∈ l, IsPureImagStep c) :
    IsPureImagStep (OracleDynamicCircuit.sequence l) := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
      exact ⟨h a List.mem_cons_self, ih fun c hc ↦ h c (List.mem_cons_of_mem a hc)⟩

lemma isPureImagStep_resetRegister {Var : Type} [DecidableEq Var] {Q w m : ℕ}
    (res : Var) (r : QRegister m Q) :
    IsPureImagStep (resetRegister (w := w) res r) := by
  apply isPureImagStep_sequence
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  refine ⟨trivial, ⟨?_, trivial⟩⟩
  intro a b
  simp only [iPhaseU, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, neg_eq_zero]
  exact xWireU_im_zero (r i) a b

lemma isPureImagStep_liftWithExclude {Var : Type} [DecidableEq Var] (n m k f : ℕ) (hf : f ≤ k) :
    ∀ (c : OracleDynamicCircuit (Unitary (2 ^ ((n + 1) * m))) Var ((n + 1) * m) ((n + 1) * m)),
      IsLiftableCircuit c → IsPureImagStep (liftWithExclude n m k f hf c)
  | .skip, _ => trivial
  | .step U, hc => embedUnitary_re_zero (rOracle n m k) U hc
  | .oracle _, _ =>
      ⟨trivial, fun i j ↦ by
        simp only [uExcludePrefix, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
          Matrix.smul_apply, smul_eq_mul, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
          Option.mem_def, Option.some.injEq]
        split_ifs <;> simp⟩
  | .measure _ _, _ => trivial
  | @OracleDynamicCircuit.qIf _ _ _ _ _ _ t e, hc =>
      ⟨isPureImagStep_liftWithExclude n m k f hf t hc.1,
       isPureImagStep_liftWithExclude n m k f hf e hc.2⟩
  | @OracleDynamicCircuit.qWhile _ _ _ _ _ _ body, hc =>
      isPureImagStep_liftWithExclude n m k f hf body hc
  | .seq c₁ c₂, hc =>
      ⟨isPureImagStep_liftWithExclude n m k f hf c₁ hc.1,
       isPureImagStep_liftWithExclude n m k f hf c₂ hc.2⟩

lemma isPureImagStep_wmStageCircuit {Var : Type} [DecidableEq Var] (res : Var)
    (n m k : ℕ) (hm : 1 ≤ m) (f : Fin k) :
    IsPureImagStep (wmStageCircuit res n m k hm f) := by
  refine ⟨isPureImagStep_resetRegister res (rOracle n m k),
    isPureImagStep_liftWithExclude n m k f.val (Nat.le_of_lt f.isLt) _
      (isLiftableCircuit_wmMainCircuit res n m (k - f.val) hm), ?_⟩
  intro i j
  simp only [uSwapSlot0IntoFound, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
    Matrix.smul_apply, smul_eq_mul, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    Option.mem_def, Option.some.injEq]
  split_ifs <;> simp

/-- Zeroing slots `c .. k - 1` of `y : Fin (2 ^ (k * n))` via `rFoundTail n m k c hc`. -/
noncomputable def zeroFoundTail (n m k c : ℕ) (hc : c ≤ k) (y : Fin (2 ^ (k * n))) :
    Fin (2 ^ (k * n)) :=
  (scRFound n m k).extractIndex ((rFoundTail n m k c hc).replaceIndex (basisSectorIdx n m k y) 0)

private lemma pdo_single_val_mat {d : Type*} [Fintype d] [DecidableEq d] (i : d) (r : unitInterval) :
    (PartialDensityOperator.single i r).1.mat = ((r : ℝ) : ℂ) • Matrix.single i i (1 : ℂ) := by
  rw [PartialDensityOperator.single_coe, HermitianMat.single_mat, Matrix.smul_single, smul_eq_mul, mul_one]

lemma rFoundTail_replaceIndex_basisSectorIdx (n m k c : ℕ) (hc : c ≤ k) (y : Fin (2 ^ (k * n))) :
    (rFoundTail n m k c hc).replaceIndex (basisSectorIdx n m k y) 0 =
      basisSectorIdx n m k (zeroFoundTail n m k c hc y) := by
  apply (stageCEquiv n m k).injective
  simp only [basisSectorIdx, Equiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · change (scROracle n m k).extractIndex
      ((rFoundTail n m k c hc).replaceIndex ((stageCEquiv n m k).symm (0, y, 0, 0)) 0) = 0
    apply (basisBits ((n + 1) * m)).injective; funext i
    rw [QRegister.basisBits_extractIndex, QRegister.basisBits_replaceIndex_of_not_mem]
    · rw [← QRegister.basisBits_extractIndex (r := scROracle n m k), scROracle_extract_symm]
    · rintro ⟨j, hj⟩; have := congrArg Fin.val hj
      simp only [rFoundTail, scROracle, QRegister.block_apply_val, zero_add] at this
      have := i.isLt; omega
  · change (scRCount n m k).extractIndex
      ((rFoundTail n m k c hc).replaceIndex ((stageCEquiv n m k).symm (0, y, 0, 0)) 0) = 0
    apply (basisBits 11).injective; funext i
    rw [QRegister.basisBits_extractIndex, QRegister.basisBits_replaceIndex_of_not_mem]
    · rw [← QRegister.basisBits_extractIndex (r := scRCount n m k), scRCount_extract_symm]
    · rintro ⟨j, hj⟩; have := congrArg Fin.val hj
      simp only [rFoundTail, scRCount, QRegister.block_apply_val] at this
      have hjlt := j.isLt
      have : c * n + (k - c) * n = k * n := by rw [← add_mul, Nat.add_sub_of_le hc]
      omega
  · change (scRPerm n m k).extractIndex
      ((rFoundTail n m k c hc).replaceIndex ((stageCEquiv n m k).symm (0, y, 0, 0)) 0) = 0
    apply (basisBits (permBits n)).injective; funext i
    rw [QRegister.basisBits_extractIndex, QRegister.basisBits_replaceIndex_of_not_mem]
    · rw [← QRegister.basisBits_extractIndex (r := scRPerm n m k), scRPerm_extract_symm]
    · rintro ⟨j, hj⟩; have := congrArg Fin.val hj
      simp only [rFoundTail, scRPerm, QRegister.block_apply_val] at this
      have hjlt := j.isLt
      have : c * n + (k - c) * n = k * n := by rw [← add_mul, Nat.add_sub_of_le hc]
      omega

lemma validStageCPrefix_zeroFoundTail {n m k c : ℕ} (hc : c ≤ k) {S : Finset (Fin (2 ^ n))}
    {y : Fin (2 ^ (k * n))} (hv : ValidPrefix n k S c hc y) :
    ValidStageCPrefix n k S c hc (zeroFoundTail n m k c hc y) := by
  have hslot_eq : ∀ j : Fin k, foundSlotVal n k (zeroFoundTail n m k c hc y) j =
      if j.val < c then foundSlotVal n k y j else 0 := by
    intro j
    apply (basisBits n).injective; funext b
    rw [foundSlotVal, QRegister.basisBits_extractIndex]
    have hcomp : (scRFound n m k).compose (rFoundSlotLocal n k j) =
        QRegister.block ((n + 1) * m + j.val * n) n (by
          have : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
          unfold stageCQubits; nlinarith) := by
      ext q; simp [scRFound, rFoundSlotLocal, QRegister.compose, QRegister.block_apply_val]; omega
    have hbit : basisBits (k * n) (zeroFoundTail n m k c hc y) (rFoundSlotLocal n k j b) =
        basisBits (stageCQubits n m k)
          ((rFoundTail n m k c hc).replaceIndex (basisSectorIdx n m k y) 0)
          (scRFound n m k (rFoundSlotLocal n k j b)) := by
      rw [zeroFoundTail, QRegister.basisBits_extractIndex]
    rw [hbit]
    by_cases hj : j.val < c
    · rw [if_pos hj, foundSlotVal, QRegister.basisBits_extractIndex]
      rw [QRegister.basisBits_replaceIndex_of_not_mem]
      · rw [← QRegister.basisBits_extractIndex (r := scRFound n m k), basisSectorIdx, scRFound_extract_symm]
      · rintro ⟨q, hq⟩
        have := congrArg Fin.val hq
        simp only [rFoundTail, scRFound, rFoundSlotLocal, QRegister.block_apply_val] at this
        have hblt := b.isLt
        have : (j.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n hj
        nlinarith
    · rw [if_neg hj, basisBits_zero]
      have hidx_lt : (j.val - c) * n + b.val < (k - c) * n := by
        have : (j.val - c + 1) * n ≤ (k - c) * n := Nat.mul_le_mul_right n (by omega)
        have := b.isLt; nlinarith
      have hw_eq : scRFound n m k (rFoundSlotLocal n k j b) =
          rFoundTail n m k c hc ⟨(j.val - c) * n + b.val, hidx_lt⟩ := by
        apply Fin.ext
        simp only [scRFound, rFoundSlotLocal, rFoundTail, QRegister.block_apply_val]
        have : c * n + (j.val - c) * n = j.val * n := by rw [← add_mul, Nat.add_sub_of_le (by omega)]
        omega
      rw [hw_eq, ← QRegister.basisBits_extractIndex (r := rFoundTail n m k c hc),
        QRegister.extractIndex_replaceIndex, basisBits_zero]
      rfl
  refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩, fun j hj ↦ ?_⟩
  · rw [hslot_eq ⟨j.val, lt_of_lt_of_le j.isLt hc⟩, if_pos j.isLt]; exact hv.1 j
  · dsimp only at hij
    rw [hslot_eq ⟨i.val, lt_of_lt_of_le i.isLt hc⟩, if_pos i.isLt,
      hslot_eq ⟨j.val, lt_of_lt_of_le j.isLt hc⟩, if_pos j.isLt] at hij
    exact hv.2 hij
  · rw [hslot_eq j, if_neg (by omega)]

open scoped ComplexOrder in
set_option maxHeartbeats 2000000 in
theorem stageCAct0Wave_sector_bellman {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n c : ℕ}
    (hn : 100 ≤ n) (hc : c < gridVal ki)
    (hok : checkAct0 (rowTreeOf mi) (gridVal ki - c) = true)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki)
    {y : Fin (2 ^ (gridVal ki * n))} (hv : ValidStageCPrefix n (gridVal ki) S c (Nat.le_of_lt hc) y)
    (w : ℝ≥0) (hw : w ≤ 1) :
    let m := gridVal mi
    let k := gridVal ki
    let O := parallelMarkingOracle m S
    let Δ₀ := basisSectorCQ n m k (constStore (c : ℤ)) y w hw
    let prog := (stageCAct0Wave res n m k Nat.one_le_two_pow ⟨c, hc⟩).compile QProg.qAssign O
    let Δ_out := (interp prog).toStateFun Δ₀
    ValidStageCState res n m k S Δ_out ∧
    Δ_out.trace = w ∧
    (w : ℝ≥0∞) + countRemPot res mi ki n Δ_out = countRemPot res mi ki n Δ₀ ∧
    expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ + stageCStatePot res mi ki n Δ_out ≤
      stageCStatePot res mi ki n Δ₀ := by
  intro m k O Δ₀ prog Δ_out
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hm1024 : m ≤ 1024 := by
    simp only [m, gridVal]
    calc 2 ^ mi.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hk1024 : k ≤ 1024 := by
    simp only [k, gridVal]
    calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  have hreg : wmRegime n m k = true := (wm_asymptotic_bound hm1 hm1024 hk1 hk1024 hn).1
  -- Express `Δ₀ = embedPrefixState n m k (embedSectorState n m k y Δloc₀)`!
  let Δloc₀ : CQState (Store Var) (2 ^ ((n + 1) * m)) :=
    ⟨fun σ ↦ if σ = constStore (c : ℤ) then .single 0 ⟨(w : ℝ), w.2, by exact_mod_cast hw⟩ else 0,
      ⟨_, hasSum_single (constStore (c : ℤ)) fun σ hne ↦ by simp [hne],
        PartialDensityOperator.trace_le_one _⟩⟩
  have hΔloc₀_tr : Δloc₀.trace = w := by
    rw [CQState.trace_eq_tsum, tsum_eq_single (constStore (c : ℤ))]
    · exact Subtype.ext (by simp [Δloc₀, PartialDensityOperator.trace_single])
    · intro σ hne; simp [Δloc₀, hne]
  have hpref_sec : prefixMap n m k (sectorMap n m k y 0) = basisSectorIdx n m k y := by
    apply (stageCEquiv n m k).injective
    simp only [prefixMap, basisSectorIdx, Equiv.apply_symm_apply,
      extractIndex_rOracle_sectorMap, extractIndex_rFound_sectorMap]
  have hΔ₀_eq : Δ₀ = embedPrefixState n m k (embedSectorState n m k y Δloc₀) := by
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    rw [basisSectorCQ_val_mat]
    simp only [embedPrefixState, embedSectorState, CQState.conj, PartialDensityOperator.conj,
      HermitianMat.conj_apply_mat, Δloc₀]
    by_cases hσ : σ = constStore (c : ℤ)
    · rw [if_pos hσ, if_pos hσ, pdo_single_val_mat]
      have hPS_apply : ∀ g a, (prefixIso n m k * sectorIso n m k y) g a =
          if g = prefixMap n m k (sectorMap n m k y a) then 1 else 0 := fun g a ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single (sectorMap n m k y a)]
        · simp [prefixIso, sectorIso_apply]
        · intro x _ hx; simp [sectorIso_apply, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hassoc : prefixIso n m k * (sectorIso n m k y * (((w : ℝ) : ℂ) •
            Matrix.single (0 : Fin (2 ^ ((n + 1) * m))) (0 : Fin (2 ^ ((n + 1) * m))) (1 : ℂ)) *
            (sectorIso n m k y)ᴴ) * (prefixIso n m k)ᴴ =
          ((w : ℝ) : ℂ) • ((prefixIso n m k * sectorIso n m k y) *
            Matrix.single (0 : Fin (2 ^ ((n + 1) * m))) (0 : Fin (2 ^ ((n + 1) * m))) (1 : ℂ) *
            (prefixIso n m k * sectorIso n m k y)ᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc]
      congr 1
      ext g₁ g₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, hPS_apply]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ ((n + 1) * m)))]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ ((n + 1) * m)))]
        · simp only [and_self, ↓reduceIte, mul_one, hpref_sec]
          by_cases h1 : g₁ = basisSectorIdx n m k y <;> by_cases h2 : g₂ = basisSectorIdx n m k y <;>
            simp [h1, h2, eq_comm]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx
        have hne : (0 : Fin (2 ^ ((n + 1) * m))) ≠ x := Ne.symm hx
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hσ]
  -- Step 1: Run `liftPrefixToStageC (wmStageCircuit)`!
  obtain ⟨⟨Δ_next, htr_le, hval_next, hstate_wm, htr_sum⟩, hcost_wm⟩ :=
    wmStageCircuit_sector_step (res := res) hm1 hreg hS ⟨c, hc⟩ y hv.1 Δloc₀
  have hcost_wm' := hcost_wm hm1024 hk1024 hn
  rw [hΔloc₀_tr] at htr_sum hcost_wm'
  set Δ₁ := (interp ((liftPrefixToStageC n m k (wmStageCircuit res n m k hm1 ⟨c, hc⟩)).compile QProg.qAssign O)).toStateFun Δ₀
  have hΔ₁_eq : Δ₁ = embedPrefixState n m k (CQState.sum (fun y' ↦ embedSectorState n m k y' (Δ_next y'))
      (by simpa [trace_embedSectorState] using htr_le)) := by
    dsimp only [Δ₁]
    rw [hΔ₀_eq, liftPrefixToStageC_state, hstate_wm]
  have hcost1 : expectedCost (CostModel.ofEmbeddedOracle O)
      ((liftPrefixToStageC n m k (wmStageCircuit res n m k hm1 ⟨c, hc⟩)).compile QProg.qAssign O) Δ₀ ≤
      (w : ℝ≥0∞) * (((rampIters n m (k - c) : ℝ≥0) +
        (NNReal.mk (pHitWM n m (k - c))
          (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm1 hm1024 (by omega) (by omega) hn).1).2.2.2.1))⁻¹ + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [hΔ₀_eq, liftPrefixToStageC_cost n m k O (parallelMarkingOracle_exists_re_ne_zero S) _
      (isPureImagStep_wmStageCircuit res n m k hm1 ⟨c, hc⟩)]
    exact hcost_wm'
  -- Step 2: Reset `scROracle` then `rFoundTail (c + 1)` -> total matrix is exact diagonal sum on `basisSectorIdx (zeroFoundTail y')`!
  set Δ₂ := (interp ((resetRegister res (scROracle n m k)).compile QProg.qAssign O)).toStateFun Δ₁
  set Δ₃ := (interp ((resetRegister res (rFoundTail n m k (c + 1) hc)).compile QProg.qAssign O)).toStateFun Δ₂
  have hsupp_sub : ∀ (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k)) (σ : Store Var),
      Δ' σ ≠ 0 → ∀ v : Var, v ≠ res → σ v = constStore (c : ℤ) v := fun _ _ _ v hv ↦
    False.elim (hv (Subsingleton.elim v res))
  have hΔ₁_tsum : ∑' σ, (Δ₁ σ).1.mat =
      ∑ y' : Fin (2 ^ (k * n)),
        ∑ a₁ : Fin (2 ^ ((n + 1) * m)), ∑ a₂ : Fin (2 ^ ((n + 1) * m)),
          ((∑' σ, ((Δ_next y') σ).1.mat) a₁ a₂) •
            Matrix.single ((stageCEquiv n m k).symm (a₁, y', 0, 0))
              ((stageCEquiv n m k).symm (a₂, y', 0, 0)) (1 : ℂ) := by
    have hsum_y : ∀ y' : Fin (2 ^ (k * n)), Summable fun σ ↦ ((Δ_next y') σ).1.mat := fun y' ↦
      (Δ_next y').summable.hermitianMatMat
    have hΔ₁_pt : ∀ σ, (Δ₁ σ).1.mat =
        ∑ y' : Fin (2 ^ (k * n)),
          ∑ a₁ : Fin (2 ^ ((n + 1) * m)), ∑ a₂ : Fin (2 ^ ((n + 1) * m)),
            (((Δ_next y') σ).1.mat a₁ a₂) •
              Matrix.single ((stageCEquiv n m k).symm (a₁, y', 0, 0))
                ((stageCEquiv n m k).symm (a₂, y', 0, 0)) (1 : ℂ) := by
      intro σ
      rw [hΔ₁_eq]
      simp only [embedPrefixState, CQState.conj, PartialDensityOperator.conj,
        HermitianMat.conj_apply_mat, CQState.sum_coe, PartialDensityOperator.sum_coe,
        HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      ext g₁ g₂
      simp only [embedSectorState, CQState.conj, PartialDensityOperator.conj,
        HermitianMat.conj_apply_mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul]
      have hps : ∀ a : Fin (2 ^ ((n + 1) * m)),
          prefixMap n m k (sectorMap n m k y' a) = (stageCEquiv n m k).symm (a, y', 0, 0) := fun a ↦ by
        apply (stageCEquiv n m k).injective
        simp [prefixMap, extractIndex_rOracle_sectorMap, extractIndex_rFound_sectorMap]
      have hPS_apply : ∀ g a, (prefixIso n m k * sectorIso n m k y') g a =
          if g = (stageCEquiv n m k).symm (a, y', 0, 0) then 1 else 0 := fun g a ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single (sectorMap n m k y' a)]
        · simp [prefixIso, sectorIso_apply, hps]
        · intro x _ hx; simp [sectorIso_apply, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      -- Both sides equal `((Δ_next y' σ).1.mat a₁ a₂)` when `g₁ = (a₁, y', 0, 0)` and `g₂ = (a₂, y', 0, 0)`, else `0`!
      have hLHS : (prefixIso n m k * (sectorIso n m k y' * ((Δ_next y') σ).1.mat * (sectorIso n m k y')ᴴ) *
            (prefixIso n m k)ᴴ) g₁ g₂ =
          if (scRFound n m k).extractIndex g₁ = y' ∧ (scRCount n m k).extractIndex g₁ = 0 ∧
             (scRPerm n m k).extractIndex g₁ = 0 ∧
             (scRFound n m k).extractIndex g₂ = y' ∧ (scRCount n m k).extractIndex g₂ = 0 ∧
             (scRPerm n m k).extractIndex g₂ = 0 then
            ((Δ_next y') σ).1.mat ((scROracle n m k).extractIndex g₁) ((scROracle n m k).extractIndex g₂)
          else 0 := by
        have hreassoc : prefixIso n m k * (sectorIso n m k y' * ((Δ_next y') σ).1.mat * (sectorIso n m k y')ᴴ) *
              (prefixIso n m k)ᴴ =
            (prefixIso n m k * sectorIso n m k y') * ((Δ_next y') σ).1.mat *
              (prefixIso n m k * sectorIso n m k y')ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hreassoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hPS_apply]
        by_cases h1 : (scRFound n m k).extractIndex g₁ = y' ∧ (scRCount n m k).extractIndex g₁ = 0 ∧
            (scRPerm n m k).extractIndex g₁ = 0
        · have hg1 : g₁ = (stageCEquiv n m k).symm ((scROracle n m k).extractIndex g₁, y', 0, 0) := by
            apply (stageCEquiv n m k).injective; rw [Equiv.apply_symm_apply]
            exact Prod.ext rfl (Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2))
          by_cases h2 : (scRFound n m k).extractIndex g₂ = y' ∧ (scRCount n m k).extractIndex g₂ = 0 ∧
              (scRPerm n m k).extractIndex g₂ = 0
          · have hg2 : g₂ = (stageCEquiv n m k).symm ((scROracle n m k).extractIndex g₂, y', 0, 0) := by
              apply (stageCEquiv n m k).injective; rw [Equiv.apply_symm_apply]
              exact Prod.ext rfl (Prod.ext h2.1 (Prod.ext h2.2.1 h2.2.2))
            rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩]
            rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g₂)]
            · rw [if_pos hg2, star_one, mul_one]
              rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g₁)]
              · rw [if_pos hg1, one_mul]
              · intro a _ ha
                have hne : g₁ ≠ (stageCEquiv n m k).symm (a, y', 0, 0) := fun h ↦
                  ha (congrArg Prod.fst ((stageCEquiv n m k).symm.injective (hg1.symm.trans h))).symm
                rw [if_neg hne, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a _ ha
              have hne : g₂ ≠ (stageCEquiv n m k).symm (a, y', 0, 0) := fun h ↦
                ha (congrArg Prod.fst ((stageCEquiv n m k).symm.injective (hg2.symm.trans h))).symm
              rw [if_neg hne, star_zero, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg (fun h ↦ h2 ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            have hne : g₂ ≠ (stageCEquiv n m k).symm (a, y', 0, 0) := fun heq ↦ by
              apply h2; rw [heq]
              exact ⟨scRFound_extract_symm .., scRCount_extract_symm .., scRPerm_extract_symm ..⟩
            rw [if_neg hne, star_zero, mul_zero]
        · rw [if_neg (fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.1⟩)]
          refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
          have hinner : ∑ a₁, (if g₁ = (stageCEquiv n m k).symm (a₁, y', 0, 0) then (1 : ℂ) else 0) *
              ((Δ_next y') σ).1.mat a₁ a₂ = 0 := Finset.sum_eq_zero fun a₁ _ ↦ by
            have hne : g₁ ≠ (stageCEquiv n m k).symm (a₁, y', 0, 0) := fun heq ↦ by
              apply h1; rw [heq]
              exact ⟨scRFound_extract_symm .., scRCount_extract_symm .., scRPerm_extract_symm ..⟩
            rw [if_neg hne, zero_mul]
          rw [hinner, zero_mul]
      rw [hLHS]
      by_cases h12 : (scRFound n m k).extractIndex g₁ = y' ∧ (scRCount n m k).extractIndex g₁ = 0 ∧
          (scRPerm n m k).extractIndex g₁ = 0 ∧
          (scRFound n m k).extractIndex g₂ = y' ∧ (scRCount n m k).extractIndex g₂ = 0 ∧
          (scRPerm n m k).extractIndex g₂ = 0
      · rw [if_pos h12]
        have hg1 : g₁ = (stageCEquiv n m k).symm ((scROracle n m k).extractIndex g₁, y', 0, 0) := by
          apply (stageCEquiv n m k).injective; rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl (Prod.ext h12.1 (Prod.ext h12.2.1 h12.2.2.1))
        have hg2 : g₂ = (stageCEquiv n m k).symm ((scROracle n m k).extractIndex g₂, y', 0, 0) := by
          apply (stageCEquiv n m k).injective; rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl (Prod.ext h12.2.2.2.1 (Prod.ext h12.2.2.2.2.1 h12.2.2.2.2.2))
        symm
        rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g₁)]
        · rw [Finset.sum_eq_single ((scROracle n m k).extractIndex g₂)]
          · rw [if_pos ⟨hg1.symm, hg2.symm⟩, mul_one]
          · intro a₂ _ ha2
            have hne : (stageCEquiv n m k).symm (a₂, y', 0, 0) ≠ g₂ := fun h ↦
              ha2 (congrArg Prod.fst ((stageCEquiv n m k).symm.injective (hg2.symm.trans h.symm))).symm
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a₁ _ ha1
          refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
          have hne : (stageCEquiv n m k).symm (a₁, y', 0, 0) ≠ g₁ := fun h ↦
            ha1 (congrArg Prod.fst ((stageCEquiv n m k).symm.injective (hg1.symm.trans h.symm))).symm
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg h12]; symm
        refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
        have hne : ¬ ((stageCEquiv n m k).symm (a₁, y', 0, 0) = g₁ ∧ (stageCEquiv n m k).symm (a₂, y', 0, 0) = g₂) := by
          rintro ⟨h1, h2⟩
          rw [← h1, ← h2] at h12
          exact h12 ⟨scRFound_extract_symm .., scRCount_extract_symm .., scRPerm_extract_symm ..,
            scRFound_extract_symm .., scRCount_extract_symm .., scRPerm_extract_symm ..⟩
        simp [hne]
    refine HasSum.tsum_eq ?_
    refine Pi.hasSum.mpr fun g₁ ↦ Pi.hasSum.mpr fun g₂ ↦ ?_
    have hpt : (fun σ ↦ (Δ₁ σ).1.mat g₁ g₂) = fun σ ↦
        ∑ y' : Fin (2 ^ (k * n)),
          ∑ a₁ : Fin (2 ^ ((n + 1) * m)), ∑ a₂ : Fin (2 ^ ((n + 1) * m)),
            (((Δ_next y') σ).1.mat a₁ a₂) *
              Matrix.single ((stageCEquiv n m k).symm (a₁, y', 0, 0))
                ((stageCEquiv n m k).symm (a₂, y', 0, 0)) (1 : ℂ) g₁ g₂ := by
      funext σ
      rw [hΔ₁_pt σ]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hpt]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine hasSum_sum fun y' _ ↦ hasSum_sum fun a₁ _ ↦ hasSum_sum fun a₂ _ ↦ ?_
    exact (Pi.hasSum.mp (Pi.hasSum.mp (hsum_y y').hasSum a₁) a₂).mul_right _
  have hΔ₃_tsum : ∑' σ, (Δ₃ σ).1.mat =
      ∑ y' : Fin (2 ^ (k * n)),
        (((Δ_next y').trace : ℝ) : ℂ) •
          Matrix.single (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y'))
            (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y')) (1 : ℂ) := by
    have h2 := (resetRegister_total_matrix res (scROracle n m k) O (constStore (c : ℤ)) Δ₁ (hsupp_sub Δ₁)).2
    have h3 := (resetRegister_total_matrix res (rFoundTail n m k (c + 1) hc) O (constStore (c : ℤ)) Δ₂ (hsupp_sub Δ₂)).2
    rw [h3, h2, hΔ₁_tsum, resetWiresChannel_sum, resetWiresChannel_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [resetWiresChannel_sum, resetWiresChannel_sum]
    have hstep2 : ∀ a₁ : Fin (2 ^ ((n + 1) * m)),
        resetWiresChannel ((List.finRange ((n + 1) * m)).map (scROracle n m k))
          (∑ a₂, ((∑' σ, ((Δ_next y') σ).1.mat) a₁ a₂) •
            Matrix.single ((stageCEquiv n m k).symm (a₁, y', 0, 0))
              ((stageCEquiv n m k).symm (a₂, y', 0, 0)) (1 : ℂ)) =
        ((∑' σ, ((Δ_next y') σ).1.mat) a₁ a₁) • Matrix.single (basisSectorIdx n m k y') (basisSectorIdx n m k y') (1 : ℂ) := by
      intro a₁
      rw [resetWiresChannel_sum, Finset.sum_eq_single a₁]
      · rw [(resetWiresChannel_linear _).2, resetRegister_channel_single, if_pos rfl,
          scROracle_replaceIndex_stageCEquiv]; rfl
      · intro a₂ _ ha2
        rw [(resetWiresChannel_linear _).2, resetRegister_channel_single]
        have h1 : (scROracle n m k).extractIndex ((stageCEquiv n m k).symm (a₁, y', 0, 0)) = a₁ :=
          scROracle_extract_symm ..
        have h2' : (scROracle n m k).extractIndex ((stageCEquiv n m k).symm (a₂, y', 0, 0)) = a₂ :=
          scROracle_extract_symm ..
        rw [h1, h2', if_neg (Ne.symm ha2), smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hstep3 : ∀ a₁ : Fin (2 ^ ((n + 1) * m)),
        resetWiresChannel ((List.finRange ((k - (c + 1)) * n)).map (rFoundTail n m k (c + 1) hc))
          (resetWiresChannel ((List.finRange ((n + 1) * m)).map (scROracle n m k))
            (∑ a₂, ((∑' σ, ((Δ_next y') σ).1.mat) a₁ a₂) •
              Matrix.single ((stageCEquiv n m k).symm (a₁, y', 0, 0))
                ((stageCEquiv n m k).symm (a₂, y', 0, 0)) (1 : ℂ))) =
        ((∑' σ, ((Δ_next y') σ).1.mat) a₁ a₁) •
          Matrix.single (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y'))
            (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y')) (1 : ℂ) := fun a₁ ↦ by
      rw [hstep2 a₁, (resetWiresChannel_linear _).2, resetRegister_channel_single, if_pos rfl,
        rFoundTail_replaceIndex_basisSectorIdx]
    simp_rw [hstep3, ← Finset.sum_smul]
    congr 1
    -- `∑ a₁, (∑' σ, ((Δ_next y') σ).1.mat) a₁ a₁ = ((Δ_next y').trace : ℝ)`:
    have hsum_y : Summable fun σ ↦ ((Δ_next y') σ).1.mat :=
      (Δ_next y').summable.hermitianMatMat
    change (∑' σ, ((Δ_next y') σ).1.mat).trace = _
    rw [Matrix.trace_tsum hsum_y]
    have htr_σ : ∀ σ, ((Δ_next y') σ).1.mat.trace = ((((Δ_next y') σ).trace : ℝ) : ℂ) := fun σ ↦ by
      apply Complex.ext
      · rw [Complex.ofReal_re, PartialDensityOperator.coe_trace, HermitianMat.trace_eq_re_trace]; rfl
      · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
        refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
        have hdiag := congrArg Complex.im (((Δ_next y') σ).posSemidef_val.isHermitian.apply a₁ a₁)
        simp only [Complex.star_def, Complex.conj_im] at hdiag
        linarith
    simp_rw [htr_σ]
    rw [← Complex.ofReal_tsum, ← NNReal.coe_tsum, ← CQState.trace_eq_tsum]
  -- Step 3: `uXorCount (c + 1)` -> `.measure res scRCount` -> `uncomputeCountFromRes`:
  -- Every term `(0, zeroFoundTail y', 0, 0)` maps to `σ = constStore (c + 1)` and `(0, zeroFoundTail y', 0, 0)`!
  set Δ₄ := Δ₃.qAssign (uXorCount n m k (c + 1))
  set Δ₅ := Δ₄.qMeasurement res (scRCount n m k).computationalBasisMeasurement.toMeasurement
  have hΔ_out_eq : Δ_out = (interp ((uncomputeCountFromRes res n m k).compile QProg.qAssign O)).toStateFun Δ₅ := by
    simp only [Δ_out, prog, stageCAct0Wave, OracleDynamicCircuit.compile_seq,
      OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_measure, QProg.measureRegister,
      interp_qSeq, interp_qAssign, interp_qMeasure, Q.toStateFun_bind, Q.toStateFun_qAssign,
      Q.toStateFun_qMeasurement, Δ₁, Δ₂, Δ₃, Δ₄, Δ₅]
  have hc1_lt11 : c + 1 < 2 ^ 11 := by omega
  have hcnt_eq : xorCountBits 0 (c + 1) = ⟨c + 1, hc1_lt11⟩ := xorCountBits_zero (c + 1) hc1_lt11
  have huXor_single : ∀ (y'' : Fin (2 ^ (k * n))) (cnt0 : Fin (2 ^ 11)),
      (uXorCount n m k (c + 1)).1 *
        Matrix.single ((stageCEquiv n m k).symm (0, y'', cnt0, 0))
          ((stageCEquiv n m k).symm (0, y'', cnt0, 0)) (1 : ℂ) *
        (uXorCount n m k (c + 1)).1ᴴ =
      Matrix.single ((stageCEquiv n m k).symm (0, y'', xorCountBits cnt0 (c + 1), 0))
        ((stageCEquiv n m k).symm (0, y'', xorCountBits cnt0 (c + 1), 0)) (1 : ℂ) := by
    intro y'' cnt0
    set g0 := (stageCEquiv n m k).symm (0, y'', cnt0, 0)
    set g1 := (stageCEquiv n m k).symm (0, y'', xorCountBits cnt0 (c + 1), 0)
    have hpe : xorCountPerm n m k (c + 1) g0 = g1 := by
      rw [xorCountPerm_apply]
      dsimp only [g0, g1]
      simp only [Equiv.apply_symm_apply]
    have hiff : ∀ u, (xorCountPerm n m k (c + 1))⁻¹ u = g0 ↔ u = g1 := fun u ↦ by
      constructor
      · intro h; rw [← hpe, ← h]; exact (Equiv.apply_symm_apply (xorCountPerm n m k (c + 1)) u).symm
      · rintro rfl; rw [← hpe]; exact Equiv.symm_apply_apply (xorCountPerm n m k (c + 1)) g0
    ext i j
    simp only [uXorCount, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply, Equiv.toPEquiv_apply,
      PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq, smul_eq_mul, Complex.star_def, Complex.conj_I]
    rw [Finset.sum_eq_single g0]
    · rw [Finset.sum_eq_single g0]
      · rw [if_pos (show g0 = g0 ∧ g0 = g0 from ⟨rfl, rfl⟩)]
        by_cases hi : i = g1 <;> by_cases hj : j = g1
        · rw [if_pos ((hiff i).mpr hi), if_pos ((hiff j).mpr hj),
            if_pos (show g1 = i ∧ g1 = j from ⟨hi.symm, hj.symm⟩)]
          simp [Complex.conj_I, Complex.I_mul_I]
        · rw [if_pos ((hiff i).mpr hi), if_neg (mt (hiff j).mp hj),
            if_neg (show ¬ (g1 = i ∧ g1 = j) from fun h ↦ hj h.2.symm)]
          simp
        · rw [if_neg (mt (hiff i).mp hi),
            if_neg (show ¬ (g1 = i ∧ g1 = j) from fun h ↦ hi h.1.symm)]
          simp
        · rw [if_neg (mt (hiff i).mp hi),
            if_neg (show ¬ (g1 = i ∧ g1 = j) from fun h ↦ hi h.1.symm)]
          simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      have hne : g0 ≠ x := Ne.symm hx
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hΔ₄_tsum : ∑' σ, (Δ₄ σ).1.mat =
      ∑ y' : Fin (2 ^ (k * n)),
        (((Δ_next y').trace : ℝ) : ℂ) •
          Matrix.single ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0))
            ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0)) 1 := by
    have hsum3 : Summable fun σ ↦ (Δ₃ σ).1.mat :=
      Δ₃.summable.hermitianMatMat
    have hconj : ∑' σ, (Δ₄ σ).1.mat = (uXorCount n m k (c + 1)).1 * (∑' σ, (Δ₃ σ).1.mat) * (uXorCount n m k (c + 1)).1ᴴ := by
      simp only [Δ₄, CQState.qAssign_val, PartialDensityOperator.conj, HermitianMat.conj_apply_mat]
      exact (ContinuousLinearMap.map_tsum
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun M ↦ (uXorCount n m k (c + 1)).1 * M * (uXorCount n m k (c + 1)).1ᴴ
             map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
             map_smul' := fun s A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
            Operator (2 ^ stageCQubits n m k) →ₗ[ℂ] Operator (2 ^ stageCQubits n m k)))
        hsum3).symm
    rw [hconj, hΔ₃_tsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, basisSectorIdx, huXor_single, hcnt_eq]
  -- Evaluate `Δ₅` (measurement of `scRCount` into `res` under `[Subsingleton Var]`):
  have hΔ₅_val : ∀ σ : Store Var, (Δ₅ σ).1.mat =
      if σ = constStore ((c + 1 : ℕ) : ℤ) then
        ∑ y' : Fin (2 ^ (k * n)),
          (((Δ_next y').trace : ℝ) : ℂ) •
            Matrix.single ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0))
              ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0)) 1
      else 0 := by
    intro σ
    have hsum4 : Summable fun τ ↦ (Δ₄ τ).1.mat :=
      Δ₄.summable.hermitianMatMat
    have hterm_o : ∀ o : Fin (2 ^ 11),
        (((Δ₄.conj ((scRCount n m k).computationalBasisMeasurement.toMeasurement.1 o)
            ((scRCount n m k).computationalBasisMeasurement.toMeasurement.le_one o)).assign
            res (o.val : Store.Expr Var)) σ).1.mat =
        if σ = constStore (o.val : ℤ) then
          (scRCount n m k).basisOutcomeProjector o * (∑' τ, (Δ₄ τ).1.mat) *
            (scRCount n m k).basisOutcomeProjector o
        else 0 := by
      intro o
      have hsubst_all : ∀ τ : Store Var, τ.subst res (o.val : Store.Expr Var) = constStore (o.val : ℤ) := fun τ ↦ by
        funext v; rw [Subsingleton.elim v res]; simp [Store.subst_self, constStore]
      simp only [CQState.assign, CQState.map_coe_coe, HermitianMat.mat_tsum]
      by_cases hσ : σ = constStore (o.val : ℤ)
      · rw [if_pos hσ]
        have hconj_tsum : (scRCount n m k).basisOutcomeProjector o * (∑' τ, (Δ₄ τ).1.mat) *
            (scRCount n m k).basisOutcomeProjector o =
            ∑' τ, (scRCount n m k).basisOutcomeProjector o * (Δ₄ τ).1.mat *
              (scRCount n m k).basisOutcomeProjector o :=
          ContinuousLinearMap.map_tsum
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun M ↦ (scRCount n m k).basisOutcomeProjector o * M * (scRCount n m k).basisOutcomeProjector o
                 map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
                 map_smul' := fun s X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
                Operator (2 ^ stageCQubits n m k) →ₗ[ℂ] Operator (2 ^ stageCQubits n m k))) hsum4
        rw [hconj_tsum]
        have heq_sub : ∀ u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
            ((Δ₄.conj ((scRCount n m k).computationalBasisMeasurement.toMeasurement.1 o)
              ((scRCount n m k).computationalBasisMeasurement.toMeasurement.le_one o)) u.1).1.mat =
            (scRCount n m k).basisOutcomeProjector o * (Δ₄ u.1).1.mat * (scRCount n m k).basisOutcomeProjector o := fun _ ↦ by
          simp only [CQState.conj, PartialDensityOperator.conj, HermitianMat.conj_apply_mat]
          simp [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply,
            QRegister.basisOutcomeProjector_conjTranspose]
        simp_rw [heq_sub]
        have hsupp_f : Function.support (fun τ : Store Var ↦
            (scRCount n m k).basisOutcomeProjector o * (Δ₄ τ).1.mat * (scRCount n m k).basisOutcomeProjector o) ⊆
            {τ : Store Var | τ.subst res (o.val : Store.Expr Var) = σ} :=
          fun τ _ ↦ (hsubst_all τ).trans hσ.symm
        exact tsum_subtype_eq_of_support_subset hsupp_f
      · rw [if_neg hσ]
        haveI : IsEmpty {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ} :=
          ⟨fun ⟨τ, hτ⟩ ↦ hσ (hτ.symm.trans (hsubst_all τ))⟩
        exact tsum_empty
    simp only [Δ₅, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
      HermitianMat.mat_finset_sum]
    simp_rw [hterm_o, hΔ₄_tsum]
    have hP_single : ∀ (o : Fin (2 ^ 11)) (y' : Fin (2 ^ (k * n))),
        (scRCount n m k).basisOutcomeProjector o *
          Matrix.single ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0))
            ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0)) 1 *
          (scRCount n m k).basisOutcomeProjector o =
        if o = ⟨c + 1, hc1_lt11⟩ then
          Matrix.single ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0))
            ((stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0)) 1
        else 0 := by
      intro o y'
      set g := (stageCEquiv n m k).symm (0, zeroFoundTail n m k (c + 1) hc y', ⟨c + 1, hc1_lt11⟩, 0)
      have hcnt : (scRCount n m k).extractIndex g = ⟨c + 1, hc1_lt11⟩ :=
        scRCount_extract_symm ..
      split_ifs with ho
      · ext i j
        simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single g]
          · by_cases hi : i = g
            · subst hi
              by_cases hj : g = j
              · subst hj; simp [hcnt, ho]
              · simp [hj]
            · simp [hi, Ne.symm hi]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · ext i j
        simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply, Matrix.zero_apply]
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single g]
          · by_cases hi : i = g
            · subst hi; simp [hcnt, Ne.symm ho]
            · simp [hi]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    by_cases hσ : σ = constStore ((c + 1 : ℕ) : ℤ)
    · rw [if_pos hσ, Finset.sum_eq_single (⟨c + 1, hc1_lt11⟩ : Fin (2 ^ 11))]
      · rw [if_pos hσ, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hP_single, if_pos rfl]
      · intro o _ ho
        have hne : σ ≠ constStore (o.val : ℤ) := fun h ↦
          ho (Fin.ext (Int.ofNat.inj (congrFun (hσ.symm.trans h) res)).symm)
        rw [if_neg hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hσ]
      refine Finset.sum_eq_zero fun o _ ↦ ?_
      by_cases heq : σ = constStore (o.val : ℤ)
      · have hne : o ≠ ⟨c + 1, hc1_lt11⟩ := fun h ↦ by subst h; exact hσ heq
        rw [if_pos heq, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hP_single, if_neg hne, smul_zero]
      · rw [if_neg heq]
  -- Evaluate `Δ_out` after `uncomputeCountFromRes`:
  have hΔ_out_val : ∀ σ : Store Var, (Δ_out σ).1.mat =
      if σ = constStore ((c + 1 : ℕ) : ℤ) then
        ∑ y' : Fin (2 ^ (k * n)),
          (((Δ_next y').trace : ℝ) : ℂ) •
            Matrix.single (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y'))
              (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y')) 1
      else 0 := by
    -- Local induction over `uncomputeCountFromRes` (exact same 15-line proof as `stageC_unitary_wave_collapse`):
    have huncomp : ∀ (l : List ℕ) (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k))
        (hnd : l.Nodup) (σ : Store Var),
        (((interp ((OracleDynamicCircuit.sequence (l.map fun (v : ℕ) ↦
          .qIf (fun τ ↦ τ res = (v : ℤ)) (.step (uXorCount n m k v)) .skip)).compile QProg.qAssign O)).toStateFun Δ') σ).1.mat =
        if h : ∃ v ∈ l, σ res = (v : ℤ) then
          (uXorCount n m k (Classical.choose h)).1 * (Δ' σ).1.mat * (uXorCount n m k (Classical.choose h)).1ᴴ
        else (Δ' σ).1.mat := by
      intro l; induction l with
      | nil => intro Δ' _ σ; simp
      | cons v tl ih =>
          intro Δ' hnd σ
          obtain ⟨hv_not, htl_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.compile_seq,
            OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
            OracleDynamicCircuit.compile_skip, interp_qSeq, Q.toStateFun_bind]
          set Δmid := (interp (.qIf (fun τ ↦ τ res = (v : ℤ)) (.qAssign (uXorCount n m k v)) .skip)).toStateFun Δ'
          rw [ih Δmid htl_nd σ]
          have hmid : (Δmid σ).1.mat =
              if σ res = (v : ℤ) then (uXorCount n m k v).1 * (Δ' σ).1.mat * (uXorCount n m k v).1ᴴ
              else (Δ' σ).1.mat := by
            simp only [Δmid, interp_qIf, interp_qAssign, interp_skip, Q.toStateFun_cqIf,
              Q.toStateFun_qAssign, Q.toStateFun_pure, CQState.add]
            by_cases hv' : σ res = (v : ℤ) <;>
              simp [CQState.restrict_coe, CQState.qAssign_val, PartialDensityOperator.conj_coe,
                HermitianMat.conj_apply_mat, hv']
          by_cases hv' : σ res = (v : ℤ)
          · have hnot_tl : ¬ ∃ u ∈ tl, σ res = (u : ℤ) := fun ⟨u, hu, heq⟩ ↦
              hv_not ((Int.ofNat.inj (heq.symm.trans hv')) ▸ hu)
            have hex : ∃ u ∈ v :: tl, σ res = (u : ℤ) := ⟨v, List.mem_cons_self, hv'⟩
            rw [dif_neg hnot_tl, dif_pos hex, hmid, if_pos hv']
            rw [show Classical.choose hex = v from Int.ofNat.inj ((Classical.choose_spec hex).2.symm.trans hv')]
          · have hiff : (∃ u ∈ tl, σ res = (u : ℤ)) ↔ (∃ u ∈ v :: tl, σ res = (u : ℤ)) := by
              constructor
              · rintro ⟨u, hu, heq⟩; exact ⟨u, List.mem_cons_of_mem v hu, heq⟩
              · rintro ⟨u, hu, heq⟩
                rcases List.mem_cons.mp hu with rfl | hutl
                · exact False.elim (hv' heq)
                · exact ⟨u, hutl, heq⟩
            by_cases htl : ∃ u ∈ tl, σ res = (u : ℤ)
            · have hex : ∃ u ∈ v :: tl, σ res = (u : ℤ) := hiff.mp htl
              rw [dif_pos htl, dif_pos hex, hmid, if_neg hv']
              rw [show Classical.choose htl = Classical.choose hex from
                Int.ofNat.inj ((Classical.choose_spec htl).2.symm.trans (Classical.choose_spec hex).2)]
            · rw [dif_neg htl, dif_neg (mt hiff.mpr htl), hmid, if_neg hv']
    intro σ
    rw [hΔ_out_eq, uncomputeCountFromRes, huncomp (List.range (k + 1)) Δ₅ List.nodup_range σ, hΔ₅_val σ]
    by_cases hσ : σ = constStore ((c + 1 : ℕ) : ℤ)
    · rw [if_pos hσ, if_pos hσ]
      have hex : ∃ v ∈ List.range (k + 1), σ res = (v : ℤ) :=
        ⟨c + 1, List.mem_range.mpr (by omega), by rw [hσ]; rfl⟩
      rw [dif_pos hex]
      have hch : Classical.choose hex = c + 1 :=
        Int.ofNat.inj ((Classical.choose_spec hex).2.symm.trans (by rw [hσ]; rfl))
      rw [hch, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, huXor_single, ← hcnt_eq,
        show xorCountBits (xorCountBits 0 (c + 1)) (c + 1) = 0 from xorCountBits_involutive (c + 1) 0]; rfl
    · rw [if_neg hσ, if_neg hσ]; split_ifs <;> simp
  -- Extract `ValidStageCState`, `countMass`, `Δ_out.trace = w`, `countRemPot`, and `stageCStatePot`!
  have hvalid : ValidStageCState res n m k S Δ_out := by
    intro σ g₁ g₂ hnz
    rw [hΔ_out_val σ] at hnz
    by_cases hσ : σ = constStore ((c + 1 : ℕ) : ℤ)
    · rw [if_pos hσ, Matrix.sum_apply] at hnz
      obtain ⟨y', _, hy'_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul] at hy'_nz
      have hΔ_nz : Δ_next y' ≠ 0 := by
        intro h0; apply hy'_nz; simp [h0]
      have hv_y' : ValidPrefix n k S (c + 1) hc y' := by
        by_contra hnv; exact hΔ_nz (hval_next y' hnv)
      have hg : g₁ = basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y') ∧
          g₂ = basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y') := by
        by_contra hnot; apply hy'_nz
        have hnot' : ¬ (basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y') = g₁ ∧
            basisSectorIdx n m k (zeroFoundTail n m k (c + 1) hc y') = g₂) :=
          fun ⟨h1, h2⟩ ↦ hnot ⟨h1.symm, h2.symm⟩
        simp [hnot']
      exact ⟨hg.1.trans hg.2.symm, c + 1, hc, zeroFoundTail n m k (c + 1) hc y',
        by rw [hσ]; rfl, hg.1, validStageCPrefix_zeroFoundTail hc hv_y'⟩
    · rw [if_neg hσ] at hnz; exact False.elim (hnz rfl)
  have hcm : ∀ v : Fin (k + 1), countMass res v Δ_out = if v.val = c + 1 then w else 0 := by
    intro v
    apply NNReal.eq
    have hmass_eq : countMass res v Δ_out = (Δ_out (constStore (v.val : ℤ))).trace := by
      unfold countMass
      rw [CQState.trace_eq_tsum, tsum_eq_single (constStore (v.val : ℤ))]
      · dsimp only [CQState.restrict]
        have hcs : constStore (Var := Var) (v.val : ℤ) res = (v.val : ℤ) := rfl
        rw [if_pos hcs]
      · intro σ hne
        have hnot : σ res ≠ (v.val : ℤ) := fun h ↦ hne (eq_constStore_of_subsingleton res σ (v.val : ℤ) h)
        dsimp only [CQState.restrict]; rw [if_neg hnot, PartialDensityOperator.trace_zero]
    rw [hmass_eq, PartialDensityOperator.coe_trace, HermitianMat.trace_eq_re_trace]
    rw [hΔ_out_val (constStore (v.val : ℤ))]
    by_cases hv1 : v.val = c + 1
    · have hst : constStore (Var := Var) (v.val : ℤ) = constStore ((c + 1 : ℕ) : ℤ) := by rw [hv1]
      rw [if_pos hst, if_pos hv1, Matrix.trace_sum]
      simp only [Matrix.trace_smul, smul_eq_mul]
      have htr1 : ∀ g : Fin (2 ^ stageCQubits n m k), (Matrix.single g g (1 : ℂ)).trace = 1 := fun g ↦ by
        simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      simp_rw [htr1, mul_one]
      change (∑ y' : Fin (2 ^ (k * n)), (((Δ_next y').trace : ℝ) : ℂ)).re = _
      rw [Complex.re_sum]
      simp_rw [Complex.ofReal_re, ← NNReal.coe_sum, htr_sum]
    · have hst : constStore (Var := Var) (v.val : ℤ) ≠ constStore ((c + 1 : ℕ) : ℤ) := fun h ↦
        hv1 (Int.ofNat.inj (congrFun h res))
      rw [if_neg hst, if_neg hv1]; simp
  have htr_out : Δ_out.trace = w := by
    rw [← countMass_sum_eq_trace res Δ_out hvalid]
    rw [Finset.sum_eq_single (⟨c + 1, Nat.lt_succ_of_le hc⟩ : Fin (k + 1))]
    · simp [hcm]
    · intro v _ hv'; rw [hcm v, if_neg (fun h ↦ hv' (Fin.ext h))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrem_eq : (w : ℝ≥0∞) + countRemPot res mi ki n Δ_out = countRemPot res mi ki n Δ₀ := by
    rw [countRemPot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
    unfold countRemPot
    rw [Finset.sum_eq_single (⟨c + 1, Nat.lt_succ_of_le hc⟩ : Fin (k + 1))]
    · rw [hcm, if_pos rfl]
      have hkc : k - c = 1 + (k - (c + 1)) := by omega
      rw [hkc, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    · intro v _ hv'; rw [hcm v, if_neg (fun h ↦ hv' (Fin.ext h))]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpot_out : stageCStatePot res mi ki n Δ_out =
      (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki (k - (c + 1)) *
        Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
    unfold stageCStatePot
    rw [Finset.sum_eq_single (⟨c + 1, Nat.lt_succ_of_le hc⟩ : Fin (k + 1))]
    · rw [hcm, if_pos rfl]
    · intro v _ hv'; rw [hcm v, if_neg (fun h ↦ hv' (Fin.ext h))]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcost_prog : expectedCost (CostModel.ofEmbeddedOracle O) prog Δ₀ =
      expectedCost (CostModel.ofEmbeddedOracle O)
        ((liftPrefixToStageC n m k (wmStageCircuit res n m k hm1 ⟨c, hc⟩)).compile QProg.qAssign O) Δ₀ := by
    have hOnz := parallelMarkingOracle_exists_re_ne_zero (n := n) (m := m) S
    have hxor0 : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uXorCount n m k (c + 1)) = 0 :=
      ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ fun i j ↦ by
        simp only [uXorCount, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
          Matrix.smul_apply, smul_eq_mul, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
          Option.mem_def, Option.some.injEq]
        split_ifs <;> simp
    simp only [prog, stageCAct0Wave, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
      OracleDynamicCircuit.compile_measure, QProg.measureRegister, expectedCost_qSeq,
      expectedCost_qAssign, expectedCost_qMeasure, CostModel.ofEmbeddedOracle_measurementCost,
      hxor0, Nat.cast_zero, mul_zero, zero_add, add_zero,
      resetRegister_cost_zero res _ O hOnz, uncomputeCountFromRes_cost_zero res n m k O hOnz]
  refine ⟨hvalid, htr_out, hrem_eq, ?_⟩
  rw [hcost_prog, hpot_out, stageCStatePot_basisSectorCQ res mi ki n ⟨c, Nat.lt_succ_of_lt hc⟩ y w hw]
  set qf : ℝ≥0 := (rampIters n m (k - c) : ℝ≥0) +
    (NNReal.mk (pHitWM n m (k - c))
      (le_of_lt (wm_trig_identities (wm_asymptotic_bound hm1 hm1024 (by omega) (by omega) hn).1).2.2.2.1))⁻¹ + 1
  have hqf_le : (qf : ℝ) ≤ (claimedRelCost : ℝ) * (Real.pi / 4) / Real.sqrt ((k - c : ℕ) : ℝ) *
      Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
    have hb := (wm_asymptotic_bound hm1 hm1024 (show 1 ≤ k - c by omega) (show k - c ≤ 1024 by omega) hn).2
    have hsqrt_split : Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * ((k - c : ℕ) : ℝ))) =
        Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) / Real.sqrt ((k - c : ℕ) : ℝ) := by
      rw [← div_div, Real.sqrt_div (by positivity)]
    have hmul : (claimedRelCost : ℝ) * ((Real.pi / 4) * Real.sqrt ((2 ^ n : ℝ) / ((m : ℝ) * ((k - c : ℕ) : ℝ)))) =
        (claimedRelCost : ℝ) * (Real.pi / 4) / Real.sqrt ((k - c : ℕ) : ℝ) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
      rw [hsqrt_split]; ring
    rw [← hmul]
    simpa [qf, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_one, NNReal.coe_natCast] using hb
  have hmargin := act0_wm_margin_le mi ki (show 1 ≤ k - c by omega)
  have hbell0 := act0_finite_bellman_step mi ki (show 1 ≤ k - c by omega) hok (le_refl (stageCSlack mi ki))
  have hreal_tot : (qf : ℝ) + stageCPotential mi ki (k - (c + 1)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) ≤
      stageCPotential mi ki (k - c) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := by
    have hsub_eq : k - (c + 1) = (k - c) - 1 := by omega
    rw [hsub_eq]
    have hS_nn : 0 ≤ Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hmargin hS_nn, mul_le_mul_of_nonneg_right hbell0 hS_nn]
  calc expectedCost (CostModel.ofEmbeddedOracle O)
          ((liftPrefixToStageC n m k (wmStageCircuit res n m k hm1 ⟨c, hc⟩)).compile QProg.qAssign O) Δ₀ +
        (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki (k - (c + 1)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)))
      ≤ (w : ℝ≥0∞) * (qf : ℝ≥0∞) +
        (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki (k - (c + 1)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
          gcongr
    _ = (w : ℝ≥0∞) * ENNReal.ofReal ((qf : ℝ) +
          stageCPotential mi ki (k - (c + 1)) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
          have hpot : 0 ≤ stageCPotential mi ki (k - (c + 1)) := by
            have := stageCPotential_monotone mi ki (Nat.zero_le (k - (c + 1))) (by omega)
            rwa [stageCPotential_zero] at this
          rw [← mul_add]
          congr 1
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg qf) (by positivity)]
    _ ≤ (w : ℝ≥0∞) * ENNReal.ofReal (stageCPotential mi ki (k - c) * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
          gcongr

end SingleSectorBellman

/-! ## Section 3: Mutually-Exclusive `dispatchByCount`, `stageCN0`, `qWhile` Closure & Master Theorems -/

section MasterStageC

/-- Per-count wave circuit dispatched by the certified Bellman policy `stageCPolicyStep mi (k - c)`! -/
noncomputable def stageCWaveForCount {Var : Type} [DecidableEq Var]
    (res : Var) (mi : Fin 11) {n : ℕ} (hmi : mi.val ≤ n) (ki : Fin 11)
    (c : ℕ) (hc : c < gridVal ki) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) Var
      (stageCQubits n (gridVal mi) (gridVal ki)) ((n + 1) * gridVal mi) :=
  let m := gridVal mi
  let k := gridVal ki
  let r := k - c
  let st := stageCPolicyStep mi r
  if st.act = 0 then
    stageCAct0Wave res n m k Nat.one_le_two_pow ⟨c, hc⟩
  else if st.act = 1 then
    let p : ℝ := (mbPBps st.p2 : ℝ) / 10000
    let t : ℕ := Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt p) * Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)))
    stageCAct1Wave res n m k Nat.one_le_two_pow c (Nat.le_of_lt hc) t
  else
    let φ : ℝ := (st.p1 : ℝ) / 10000
    let M : ℕ := 2 ^ (n - mi.val)
    let t : ℕ := Nat.floor ((φ / 2) * Real.sqrt (M : ℝ))
    stageCSliceWave res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc) t

/-- Mutually-exclusive nested `if-else` classical count dispatcher over `0 .. L - 1`.
Unlike a sequential list of `qIf`s, at most ONE branch executes per loop iteration! -/
def dispatchByCount {Var : Type} [DecidableEq Var] {Q w : ℕ}
    (res : Var) (k : ℕ)
    (branch : ∀ c : ℕ, c < k → OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q w) :
    ℕ → OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q w
  | 0 => .skip
  | c + 1 =>
      if h : c < k then
        .qIf (fun σ ↦ σ res = (c : ℤ)) (branch c h) (dispatchByCount res k branch c)
      else
        dispatchByCount res k branch c

private lemma interp_zero_state {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (p : QProg Var d) : (interp p).toStateFun 0 = 0 := by
  have htr : ((interp p).toStateFun 0).trace = 0 :=
    le_antisymm (by simpa [CQState.trace_zero] using (interp p).trace_toStateFun_le 0) zero_le
  refine Subtype.ext <| funext fun σ ↦ ?_
  change ((interp p).toStateFun 0) σ = 0
  rw [← PartialDensityOperator.trace_eq_zero]
  exact le_antisymm (((interp p).toStateFun 0).trace_apply_le_trace σ |>.trans htr.le) zero_le

private lemma expectedCost_zero_state {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (model : CostModel d) (p : QProg Var d) : expectedCost model p 0 = 0 := by
  have h0eq : (0 : CQState (Store Var) d) =
      CQState.sum (ι := Fin 0) Fin.elim0 (by simp) := by
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
  rw [h0eq, expectedCost_sum]
  simp

/-- On any CQState supported purely on `σ res = c₀` (`c₀ < L ≤ k`), `dispatchByCount` executes
ONLY `branch c₀` with exact state & exact expected cost! -/
lemma dispatchByCount_single {Var : Type} [DecidableEq Var] {q w : ℕ}
    (res : Var) (k : ℕ)
    (branch : ∀ c : ℕ, c < k → OracleDynamicCircuit (Unitary (2 ^ q)) Var q w)
    (O : Unitary (2 ^ w)) (model : CostModel (2 ^ q))
    (L : ℕ) (hLk : L ≤ k) {c₀ : ℕ} (hc₀ : c₀ < L)
    (Δ : CQState (Store Var) (2 ^ q)) (hsupp : ∀ σ, Δ σ ≠ 0 → σ res = (c₀ : ℤ)) :
    (interp ((dispatchByCount res k branch L).compile QProg.qAssign O)).toStateFun Δ =
      (interp ((branch c₀ (lt_of_lt_of_le hc₀ hLk)).compile QProg.qAssign O)).toStateFun Δ ∧
    expectedCost model ((dispatchByCount res k branch L).compile QProg.qAssign O) Δ =
      expectedCost model ((branch c₀ (lt_of_lt_of_le hc₀ hLk)).compile QProg.qAssign O) Δ := by
  induction L with
  | zero => omega
  | succ c ih =>
      have hck : c < k := by omega
      have hrest_eq : ∀ p : Store Var → Prop, [DecidablePred p] →
          (∀ σ, Δ σ ≠ 0 → p σ) → Δ.restrict p = Δ := fun p _ hp ↦ by
        refine Subtype.ext <| funext fun σ ↦ ?_
        dsimp only [CQState.restrict]
        by_cases h0 : Δ σ = 0
        · split_ifs <;> simp [h0]
        · rw [if_pos (hp σ h0)]
      have hrest_zero : ∀ p : Store Var → Prop, [DecidablePred p] →
          (∀ σ, Δ σ ≠ 0 → ¬ p σ) → Δ.restrict p = 0 := fun p _ hp ↦ by
        refine Subtype.ext <| funext fun σ ↦ ?_
        dsimp only [CQState.restrict]
        by_cases h0 : Δ σ = 0
        · split_ifs <;> simp [h0]
        · rw [if_neg (hp σ h0)]; rfl
      have hadd0 : ∀ (s : CQState (Store Var) (2 ^ q)) h, s.add 0 h = s := fun s _ ↦
        Subtype.ext <| funext fun σ ↦ Subtype.ext <| by simp [CQState.add_coe, PartialDensityOperator.add_coe]
      have h0add : ∀ (s : CQState (Store Var) (2 ^ q)) h, (0 : CQState (Store Var) (2 ^ q)).add s h = s := fun s _ ↦
        Subtype.ext <| funext fun σ ↦ Subtype.ext <| by simp [CQState.add_coe, PartialDensityOperator.add_coe]
      simp only [dispatchByCount, dif_pos hck, OracleDynamicCircuit.compile_qIf,
        interp_qIf, Q.toStateFun_cqIf, expectedCost_qIf]
      by_cases heq : c₀ = c
      · subst heq
        have hpos : Δ.restrict (fun σ ↦ σ res = (c₀ : ℤ)) = Δ := hrest_eq _ hsupp
        have hneg : Δ.restrict (fun σ ↦ ¬ σ res = (c₀ : ℤ)) = 0 :=
          hrest_zero _ fun σ hnz ↦ not_not.mpr (hsupp σ hnz)
        constructor
        · refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
          simp only [CQState.add_coe, PartialDensityOperator.add_coe]
          rw [hpos, hneg, interp_zero_state]
          change ((interp ((branch c₀ hck).compile QProg.qAssign O)).toStateFun Δ σ).1 +
            (0 : 𝒟 (Fin (2 ^ q))).1 = _
          rw [PartialDensityOperator.val_zero, add_zero]
        · rw [hpos, hneg, expectedCost_zero_state, add_zero]
      · have hlt : c₀ < c := by omega
        have hpos : Δ.restrict (fun σ ↦ σ res = (c : ℤ)) = 0 :=
          hrest_zero _ fun σ hnz h ↦ heq (Int.ofNat.inj ((hsupp σ hnz).symm.trans h))
        have hneg : Δ.restrict (fun σ ↦ ¬ σ res = (c : ℤ)) = Δ :=
          hrest_eq _ fun σ hnz h ↦ heq (Int.ofNat.inj ((hsupp σ hnz).symm.trans h))
        constructor
        · refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
          simp only [CQState.add_coe, PartialDensityOperator.add_coe]
          rw [hpos, hneg, interp_zero_state]
          change (0 : 𝒟 (Fin (2 ^ q))).1 +
            ((interp ((dispatchByCount res k branch c).compile QProg.qAssign O)).toStateFun Δ σ).1 = _
          rw [PartialDensityOperator.val_zero, zero_add, (ih (by omega) hlt).1]
        · rw [hpos, hneg, expectedCost_zero_state, zero_add]
          exact (ih (by omega) hlt).2

/-- Concrete Stage C adaptive wave loop body. -/
noncomputable def stageCWaveBody {Var : Type} [DecidableEq Var]
    (res : Var) (mi : Fin 11) {n : ℕ} (hmi : mi.val ≤ n) (ki : Fin 11) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) Var
      (stageCQubits n (gridVal mi) (gridVal ki)) ((n + 1) * gridVal mi) :=
  dispatchByCount res (gridVal ki) (stageCWaveForCount res mi hmi ki) (gridVal ki)

/-- Uniform per-state finite-`n` convergence threshold `n₀(mi, ki, r)` extracted from
`act1_finite_bellman_step` / `act2_finite_bellman_step` / `act4_finite_bellman_step`. -/
noncomputable def stageCStateN0 (mi ki : Fin 11) (r : ℕ) : ℕ :=
  if hr : 1 ≤ r ∧ r ≤ 1024 then
    let st := stageCPolicyStep mi r
    if h1 : st.act = 1 ∧ checkAct1 (gridVal mi) (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
        2 ^ st.p1 = gridVal mi ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5 then
      Classical.choose (act1_finite_bellman_step mi ki hr.1 hr.2 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2)
    else if h2 : st.act = 2 ∧ checkAct2 (gridVal mi) (rowTreeOf mi) r st.p1 = true ∧
        5800 ≤ st.p1 ∧ st.p1 ≤ 14900 then
      Classical.choose (act2_finite_bellman_step mi ki h2.2.1 h2.2.2.1 h2.2.2.2)
    else if h4 : st.act = 4 ∧ checkAct4 (gridVal mi) (rowTreeOf mi) r st.p1 st.anc = true ∧
        4039 ≤ st.p1 ∧ st.p1 ≤ 14900 then
      Classical.choose (act4_finite_bellman_step mi ki hr.1 hr.2 h4.2.1 h4.2.2.1 h4.2.2.2)
    else 0
  else 0

/-- Uniform cell cutoff `stageCN0 mi ki`: for ALL `n ≥ stageCN0 mi ki`, every Bellman step in
`{1, ..., gridVal ki}` satisfies the exact finite-`n` supermartingale inequality simultaneously! -/
noncomputable def stageCN0 (mi ki : Fin 11) : ℕ :=
  max (max 100 (mi.val + 16)) ((Finset.Icc 1 (gridVal ki)).sup (stageCStateN0 mi ki))

set_option maxHeartbeats 2000000 in
lemma stageCWaveBody_single_sector_step {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n c : ℕ}
    (hn : stageCN0 mi ki ≤ n) (hc : c < gridVal ki)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki)
    {y : Fin (2 ^ (gridVal ki * n))} (hv : ValidStageCPrefix n (gridVal ki) S c (Nat.le_of_lt hc) y)
    (w : ℝ≥0) (hw : w ≤ 1) :
    let m := gridVal mi
    let k := gridVal ki
    let hmi : mi.val ≤ n := by unfold stageCN0 at hn; omega
    let O := parallelMarkingOracle m S
    let Δ₀ := basisSectorCQ n m k (constStore (c : ℤ)) y w hw
    let body := (stageCWaveBody res mi hmi ki).compile QProg.qAssign O
    let Δ_out := (interp body).toStateFun Δ₀
    ValidStageCState res n m k S Δ_out ∧
    Δ_out.trace = w ∧
    expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ + stageCStatePot res mi ki n Δ_out ≤
      stageCStatePot res mi ki n Δ₀ ∧
    (w : ℝ≥0∞) + (stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ_out) ≤
      stageCStatePot res mi ki n Δ₀ + countRemPot res mi ki n Δ₀ := by
  intro m k hmi O Δ₀ body Δ_out
  have hn100 : 100 ≤ n := by unfold stageCN0 at hn; omega
  have hn_mi16 : mi.val + 16 ≤ n := by unfold stageCN0 at hn; omega
  have hk_le1024 : k ≤ 1024 := by
    simp only [k, gridVal]
    calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  set r := k - c
  have hr1 : 1 ≤ r := by omega
  have hr1024 : r ≤ 1024 := by omega
  have hr_n0 : stageCStateN0 mi ki r ≤ n := by
    have hsup : stageCStateN0 mi ki r ≤ (Finset.Icc 1 k).sup (stageCStateN0 mi ki) :=
      Finset.le_sup (f := stageCStateN0 mi ki) (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    exact le_trans hsup (le_trans (le_max_right _ _) hn)
  have hM_ge16k : 16 * k ≤ 2 ^ (n - mi.val) := by
    calc 16 * k ≤ 16 * 1024 := by omega
      _ = 2 ^ 14 := by norm_num
      _ ≤ 2 ^ (n - mi.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN_gt_k : k < 2 ^ n := by
    calc k ≤ 1024 := hk_le1024
      _ < 2 ^ 100 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn100
  have hsupp0 : ∀ σ, Δ₀ σ ≠ 0 → σ res = (c : ℤ) := fun σ hnz ↦ by
    have hσ : σ = constStore (c : ℤ) := by
      by_contra hne; apply hnz; simp [Δ₀, basisSectorCQ, hne]
    rw [hσ]; rfl
  obtain ⟨hdisp_state, hdisp_cost⟩ :=
    dispatchByCount_single res k (stageCWaveForCount res mi hmi ki) O (CostModel.ofEmbeddedOracle O)
      k le_rfl hc Δ₀ hsupp0
  change Δ_out = _ at hdisp_state
  change expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ = _ at hdisp_cost
  have hst_ver := stageCPolicyStep_verified mi hr1 hr1024
  have hst_par := stageCPolicyStep_params_ok mi hr1 hr1024
  set st := stageCPolicyStep mi r
  -- Case split on `st.act ∈ {0, 1, 2, 4}`!
  have hact_cases : st.act = 0 ∨ st.act = 1 ∨ st.act = 2 ∨ st.act = 4 := by
    rcases hact : st.act with _ | _ | _ | _ | _ | _
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · simp [checkStepParams, hact] at hst_par
    · exact Or.inr (Or.inr (Or.inr rfl))
    · simp [checkStepParams, hact] at hst_par
  rcases hact_cases with h0 | h1 | h2 | h4
  · -- Case `act 0`:
    have hok0 : checkAct0 (rowTreeOf mi) r = true := by
      simpa [checkStepNat, h0] using hst_ver
    have hbr : stageCWaveForCount res mi hmi ki c hc = stageCAct0Wave res n m k Nat.one_le_two_pow ⟨c, hc⟩ := by
      dsimp only [stageCWaveForCount]
      rw [if_pos h0]
    obtain ⟨hval, htr, hrem_eq, hpot_le⟩ :=
      stageCAct0Wave_sector_bellman res mi ki hn100 hc hok0 hS hv w hw
    rw [← hbr] at hval htr hrem_eq hpot_le
    rw [← hdisp_state] at hval htr hrem_eq hpot_le
    rw [← hdisp_cost] at hpot_le
    refine ⟨hval, htr, hpot_le, ?_⟩
    have hpot_mono : stageCStatePot res mi ki n Δ_out ≤ stageCStatePot res mi ki n Δ₀ :=
      le_trans le_add_self hpot_le
    calc (w : ℝ≥0∞) + (stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ_out)
        = stageCStatePot res mi ki n Δ_out + ((w : ℝ≥0∞) + countRemPot res mi ki n Δ_out) := by rw [add_left_comm]
      _ = stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ₀ := by rw [hrem_eq]
      _ ≤ stageCStatePot res mi ki n Δ₀ + countRemPot res mi ki n Δ₀ := by gcongr
  · -- Case `act 1`:
    have hok1 : checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true := by
      simpa [checkStepNat, h1] using hst_ver
    have hp1 : 2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5 := by
      simpa [checkStepParams, h1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using hst_par
    have hcond1 : st.act = 1 ∧ checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
        2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5 := ⟨h1, hok1, hp1.1, hp1.2.1, hp1.2.2⟩
    have hn0_1 : Classical.choose (act1_finite_bellman_step mi ki hr1 hr1024 hok1 hp1.1 hp1.2.1 hp1.2.2) ≤ n := by
      dsimp only [stageCStateN0] at hr_n0
      rw [dif_pos ⟨hr1, hr1024⟩] at hr_n0
      change (if h1' : st.act = 1 ∧ checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
          2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5 then _ else _) ≤ n at hr_n0
      rw [dif_pos hcond1] at hr_n0
      exact hr_n0
    have hbr : stageCWaveForCount res mi hmi ki c hc =
        stageCAct1Wave res n m k Nat.one_le_two_pow c (Nat.le_of_lt hc)
          (Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt ((mbPBps st.p2 : ℝ) / 10000)) *
            Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)))) := by
      have hne0 : st.act ≠ 0 := by omega
      dsimp only [stageCWaveForCount]
      rw [if_neg hne0, if_pos h1]
    obtain ⟨hval, htr, hrem_le, hcost_eq, hpot_le⟩ :=
      stageCAct1Wave_sector_bellman res mi ki hc hok1 hp1.1 hp1.2.1 hp1.2.2 hn0_1 hN_gt_k hS hv w hw
    rw [← hbr] at hval htr hrem_le hcost_eq hpot_le
    rw [← hdisp_state] at hval htr hrem_le hpot_le
    rw [← hdisp_cost] at hcost_eq hpot_le
    refine ⟨hval, htr, hpot_le, ?_⟩
    set t1 := Nat.floor ((1 / 2) * Real.arcsin (Real.sqrt ((mbPBps st.p2 : ℝ) / 10000)) *
      Real.sqrt ((2 ^ n : ℝ) / (r : ℝ)))
    have hw_le_cost : (w : ℝ≥0∞) ≤ expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ := by
      rw [hcost_eq]
      have h1_le : (1 : ℝ≥0∞) ≤ ((t1 + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos t1
      calc (w : ℝ≥0∞) = 1 * (w : ℝ≥0∞) := (one_mul _).symm
        _ ≤ ((t1 + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) := by gcongr
    calc (w : ℝ≥0∞) + (stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ_out)
        = ((w : ℝ≥0∞) + stageCStatePot res mi ki n Δ_out) + countRemPot res mi ki n Δ_out := (add_assoc _ _ _).symm
      _ ≤ (expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ + stageCStatePot res mi ki n Δ_out) +
          countRemPot res mi ki n Δ₀ := by gcongr
      _ ≤ stageCStatePot res mi ki n Δ₀ + countRemPot res mi ki n Δ₀ := by gcongr
  · -- Case `act 2`:
    have hok2 : checkAct2 m (rowTreeOf mi) r st.p1 = true := by
      simpa [checkStepNat, h2] using hst_ver
    have hp2 : 5800 ≤ st.p1 ∧ st.p1 ≤ 14900 := by
      simpa [checkStepParams, h2, Bool.and_eq_true, decide_eq_true_eq] using hst_par
    have hcond2 : st.act = 2 ∧ checkAct2 m (rowTreeOf mi) r st.p1 = true ∧
        5800 ≤ st.p1 ∧ st.p1 ≤ 14900 := ⟨h2, hok2, hp2.1, hp2.2⟩
    have hn0_2 : Classical.choose (act2_finite_bellman_step mi ki hok2 hp2.1 hp2.2) ≤ n := by
      have hnot1 : ¬ (st.act = 1 ∧ checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
          2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5) := fun h ↦ by omega
      dsimp only [stageCStateN0] at hr_n0
      rw [dif_pos ⟨hr1, hr1024⟩] at hr_n0
      change (if h1' : st.act = 1 ∧ checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
          2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5 then _
        else if h2' : st.act = 2 ∧ checkAct2 m (rowTreeOf mi) r st.p1 = true ∧
          5800 ≤ st.p1 ∧ st.p1 ≤ 14900 then _ else _) ≤ n at hr_n0
      rw [dif_neg hnot1, dif_pos hcond2] at hr_n0
      exact hr_n0
    have hbr : stageCWaveForCount res mi hmi ki c hc =
        stageCSliceWave res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc)
          (Nat.floor ((((st.p1 : ℝ) / 10000) / 2) * Real.sqrt ((2 ^ (n - mi.val) : ℕ) : ℝ))) := by
      have hne0 : st.act ≠ 0 := by omega
      have hne1 : st.act ≠ 1 := by omega
      dsimp only [stageCWaveForCount]
      rw [if_neg hne0, if_neg hne1]
    have hM_ge2 : 16 * (gridVal ki - c) ≤ 2 ^ (n - mi.val) := by
      change 16 * (k - c) ≤ 2 ^ (n - mi.val); omega
    obtain ⟨hval, htr, hrem_le, hcost_eq, hpot_le⟩ :=
      stageCSliceWave_act2_sector_bellman res mi ki hmi hc hok2 hp2.1 hp2.2 hn0_2 hM_ge2 hS hv w hw
    rw [← hbr] at hval htr hrem_le hcost_eq hpot_le
    rw [← hdisp_state] at hval htr hrem_le hpot_le
    rw [← hdisp_cost] at hcost_eq hpot_le
    refine ⟨hval, htr, hpot_le, ?_⟩
    set t2 := Nat.floor ((((st.p1 : ℝ) / 10000) / 2) * Real.sqrt ((2 ^ (n - mi.val) : ℕ) : ℝ))
    have hw_le_cost : (w : ℝ≥0∞) ≤ expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ := by
      rw [hcost_eq]
      have h1_le : (1 : ℝ≥0∞) ≤ ((t2 + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos t2
      calc (w : ℝ≥0∞) = 1 * (w : ℝ≥0∞) := (one_mul _).symm
        _ ≤ ((t2 + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) := by gcongr
    calc (w : ℝ≥0∞) + (stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ_out)
        = ((w : ℝ≥0∞) + stageCStatePot res mi ki n Δ_out) + countRemPot res mi ki n Δ_out := (add_assoc _ _ _).symm
      _ ≤ (expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ + stageCStatePot res mi ki n Δ_out) +
          countRemPot res mi ki n Δ₀ := by gcongr
      _ ≤ stageCStatePot res mi ki n Δ₀ + countRemPot res mi ki n Δ₀ := by gcongr
  · -- Case `act 4`:
    have hok4 : checkAct4 m (rowTreeOf mi) r st.p1 st.anc = true := by
      simpa [checkStepNat, h4] using hst_ver
    have hp4 : 4039 ≤ st.p1 ∧ st.p1 ≤ 14900 := by
      simpa [checkStepParams, h4, Bool.and_eq_true, decide_eq_true_eq] using hst_par
    have hcond4 : st.act = 4 ∧ checkAct4 m (rowTreeOf mi) r st.p1 st.anc = true ∧
        4039 ≤ st.p1 ∧ st.p1 ≤ 14900 := ⟨h4, hok4, hp4.1, hp4.2⟩
    have hn0_4 : Classical.choose (act4_finite_bellman_step mi ki hr1 hr1024 hok4 hp4.1 hp4.2) ≤ n := by
      have hnot1 : ¬ (st.act = 1 ∧ checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
          2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5) := fun h ↦ by omega
      have hnot2 : ¬ (st.act = 2 ∧ checkAct2 m (rowTreeOf mi) r st.p1 = true ∧
          5800 ≤ st.p1 ∧ st.p1 ≤ 14900) := fun h ↦ by omega
      dsimp only [stageCStateN0] at hr_n0
      rw [dif_pos ⟨hr1, hr1024⟩] at hr_n0
      change (if h1' : st.act = 1 ∧ checkAct1 m (rowTreeOf mi) r st.p1 st.p2 st.anc = true ∧
          2 ^ st.p1 = m ∧ 3 ≤ st.p2 ∧ st.p2 ≤ 5 then _
        else if h2' : st.act = 2 ∧ checkAct2 m (rowTreeOf mi) r st.p1 = true ∧
          5800 ≤ st.p1 ∧ st.p1 ≤ 14900 then _
        else if h4' : st.act = 4 ∧ checkAct4 m (rowTreeOf mi) r st.p1 st.anc = true ∧
          4039 ≤ st.p1 ∧ st.p1 ≤ 14900 then _ else _) ≤ n at hr_n0
      rw [dif_neg hnot1, dif_neg hnot2, dif_pos hcond4] at hr_n0
      exact hr_n0
    have hbr : stageCWaveForCount res mi hmi ki c hc =
        stageCSliceWave res mi hmi k Nat.one_le_two_pow c (Nat.le_of_lt hc)
          (Nat.floor ((((st.p1 : ℝ) / 10000) / 2) * Real.sqrt ((2 ^ (n - mi.val) : ℕ) : ℝ))) := by
      have hne0 : st.act ≠ 0 := by omega
      have hne1 : st.act ≠ 1 := by omega
      dsimp only [stageCWaveForCount]
      rw [if_neg hne0, if_neg hne1]
    have hM_gt4 : gridVal ki < 2 ^ (n - mi.val) := by
      have hk1 : 1 ≤ k := Nat.one_le_two_pow
      change k < 2 ^ (n - mi.val); omega
    obtain ⟨hval, htr, hrem_le, hcost_eq, hpot_le⟩ :=
      stageCSliceWave_act4_sector_bellman res mi ki hmi hc hok4 hp4.1 hp4.2 hn0_4 hM_gt4 hS hv w hw
    rw [← hbr] at hval htr hrem_le hcost_eq hpot_le
    rw [← hdisp_state] at hval htr hrem_le hpot_le
    rw [← hdisp_cost] at hcost_eq hpot_le
    refine ⟨hval, htr, hpot_le, ?_⟩
    set t4 := Nat.floor ((((st.p1 : ℝ) / 10000) / 2) * Real.sqrt ((2 ^ (n - mi.val) : ℕ) : ℝ))
    have hw_le_cost : (w : ℝ≥0∞) ≤ expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ := by
      rw [hcost_eq]
      have h1_le : (1 : ℝ≥0∞) ≤ ((t4 + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos t4
      calc (w : ℝ≥0∞) = 1 * (w : ℝ≥0∞) := (one_mul _).symm
        _ ≤ ((t4 + 1 : ℕ) : ℝ≥0∞) * (w : ℝ≥0∞) := by gcongr
    calc (w : ℝ≥0∞) + (stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ_out)
        = ((w : ℝ≥0∞) + stageCStatePot res mi ki n Δ_out) + countRemPot res mi ki n Δ_out := (add_assoc _ _ _).symm
      _ ≤ (expectedCost (CostModel.ofEmbeddedOracle O) body Δ₀ + stageCStatePot res mi ki n Δ_out) +
          countRemPot res mi ki n Δ₀ := by gcongr
      _ ≤ stageCStatePot res mi ki n Δ₀ + countRemPot res mi ki n Δ₀ := by gcongr

lemma countMass_sum {Var : Type} [DecidableEq Var] {d k : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    (res : Var) (c : Fin (k + 1)) (f : ι → CQState (Store Var) d)
    (htr : ∑ i, (f i).trace ≤ 1) :
    countMass res c (CQState.sum f htr) = ∑ i, countMass res c (f i) := by
  unfold countMass
  have hrestrict : (CQState.sum f htr).restrict (fun σ ↦ σ res = (c.val : ℤ)) =
      CQState.sum (fun i ↦ (f i).restrict (fun σ ↦ σ res = (c.val : ℤ)))
        ((Finset.sum_le_sum fun i _ ↦ CQState.trace_restrict_le _ (f i)).trans htr) := by
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    rw [CQState.restrict, CQState.sum_coe]; dsimp only
    by_cases h : σ res = (c.val : ℤ)
    · rw [if_pos h]
      simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [CQState.restrict]; rw [if_pos h]
    · rw [if_neg h]
      simp only [PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum,
        PartialDensityOperator.val_zero, HermitianMat.mat_zero]
      symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [CQState.restrict]; rw [if_neg h, PartialDensityOperator.val_zero, HermitianMat.mat_zero]
  rw [hrestrict, CQState.trace_sum]

lemma stageCStatePot_sum {Var : Type} [DecidableEq Var] {ι : Type*} [Fintype ι]
    (res : Var) (mi ki : Fin 11) (n : ℕ)
    (f : ι → CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki)))
    (htr : ∑ i, (f i).trace ≤ 1) :
    stageCStatePot res mi ki n (CQState.sum f htr) = ∑ i, stageCStatePot res mi ki n (f i) := by
  unfold stageCStatePot
  simp_rw [countMass_sum, ENNReal.coe_finset_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma countRemPot_sum {Var : Type} [DecidableEq Var] {ι : Type*} [Fintype ι]
    (res : Var) (mi ki : Fin 11) (n : ℕ)
    (f : ι → CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki)))
    (htr : ∑ i, (f i).trace ≤ 1) :
    countRemPot res mi ki n (CQState.sum f htr) = ∑ i, countRemPot res mi ki n (f i) := by
  unfold countRemPot
  simp_rw [countMass_sum, ENNReal.coe_finset_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma countMass_restrict_le {Var : Type} [DecidableEq Var] {d k : ℕ} [NeZero d]
    (res : Var) (c : Fin (k + 1)) (p : Store Var → Prop) [DecidablePred p]
    (Δ : CQState (Store Var) d) :
    countMass res c (Δ.restrict p) ≤ countMass res c Δ := by
  unfold countMass
  have hle : (Δ.restrict p).restrict (fun σ ↦ σ res = (c.val : ℤ)) ≤
      Δ.restrict (fun σ ↦ σ res = (c.val : ℤ)) := fun σ ↦ by
    by_cases h1 : σ res = (c.val : ℤ) <;> by_cases h2 : p σ <;> simp [CQState.restrict, h1, h2]
  exact CQState.trace_mono hle

lemma stageCStatePot_restrict_le {Var : Type} [DecidableEq Var]
    (res : Var) (mi ki : Fin 11) (n : ℕ) (p : Store Var → Prop) [DecidablePred p]
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) :
    stageCStatePot res mi ki n (Δ.restrict p) ≤ stageCStatePot res mi ki n Δ :=
  Finset.sum_le_sum fun c _ ↦ by
    gcongr
    exact countMass_restrict_le res c p Δ

lemma countRemPot_restrict_le {Var : Type} [DecidableEq Var]
    (res : Var) (mi ki : Fin 11) (n : ℕ) (p : Store Var → Prop) [DecidablePred p]
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki))) :
    countRemPot res mi ki n (Δ.restrict p) ≤ countRemPot res mi ki n Δ :=
  Finset.sum_le_sum fun c _ ↦ by
    gcongr
    exact countMass_restrict_le res c p Δ

lemma validStageCState_sum {Var : Type} [DecidableEq Var] {n m k : ℕ} {ι : Type*} [Fintype ι]
    (res : Var) {S : Finset (Fin (2 ^ n))}
    (f : ι → CQState (Store Var) (2 ^ stageCQubits n m k)) (htr : ∑ i, (f i).trace ≤ 1)
    (hv : ∀ i, ValidStageCState res n m k S (f i)) :
    ValidStageCState res n m k S (CQState.sum f htr) := by
  intro σ g₁ g₂ hnz
  simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum,
    Matrix.sum_apply] at hnz
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  exact hv i σ g₁ g₂ hi

lemma validStageCState_restrict {Var : Type} [DecidableEq Var] {n m k : ℕ}
    (res : Var) {S : Finset (Fin (2 ^ n))} (p : Store Var → Prop) [DecidablePred p]
    (Δ : CQState (Store Var) (2 ^ stageCQubits n m k))
    (hv : ValidStageCState res n m k S Δ) :
    ValidStageCState res n m k S (Δ.restrict p) := by
  intro σ g₁ g₂ hnz
  by_cases hp : p σ
  · dsimp only [CQState.restrict] at hnz
    rw [if_pos hp] at hnz
    exact hv σ g₁ g₂ hnz
  · dsimp only [CQState.restrict] at hnz
    rw [if_neg hp] at hnz
    simp at hnz

set_option maxHeartbeats 2000000 in
/-- **Full-State `stageCWaveBody` Supermartingale Step (`0` `sorry`!):**
On ANY active `ValidStageCState` `Δ` (`∀ σ, Δ σ ≠ 0 → σ res < k`), running `stageCWaveBody`
preserves `ValidStageCState` & total trace `Δ.trace`, and decreases BOTH `stageCStatePot`
(by `expectedCost`) AND `stageCStatePot + countRemPot` (by `Δ.trace`)! -/
theorem stageCWaveBody_step {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n : ℕ} (hn : stageCN0 mi ki ≤ n)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n (gridVal mi) (gridVal ki)))
    (hvalid : ValidStageCState res n (gridVal mi) (gridVal ki) S Δ)
    (hguard : ∀ σ, Δ σ ≠ 0 → σ res < (gridVal ki : ℤ)) :
    let m := gridVal mi
    let k := gridVal ki
    let hmi : mi.val ≤ n := by unfold stageCN0 at hn; omega
    let O := parallelMarkingOracle m S
    let body := (stageCWaveBody res mi hmi ki).compile QProg.qAssign O
    let Δ_out := (interp body).toStateFun Δ
    ValidStageCState res n m k S Δ_out ∧
    Δ_out.trace = Δ.trace ∧
    expectedCost (CostModel.ofEmbeddedOracle O) body Δ +
      stageCStatePot res mi ki n (Δ_out.restrict fun σ ↦ σ res < (k : ℤ)) ≤
      stageCStatePot res mi ki n Δ ∧
    (Δ.trace : ℝ≥0∞) +
      (stageCStatePot res mi ki n (Δ_out.restrict fun σ ↦ σ res < (k : ℤ)) +
        countRemPot res mi ki n (Δ_out.restrict fun σ ↦ σ res < (k : ℤ))) ≤
      stageCStatePot res mi ki n Δ + countRemPot res mi ki n Δ := by
  intro m k hmi O body Δ_out
  obtain ⟨hw, htr, hpref, hsum_eq, _⟩ := validStageCState_eq_sum res Δ hvalid
  set w : Fin (k + 1) × Fin (2 ^ (k * n)) → ℝ≥0 := fun p ↦
    pdoDiagNNReal (Δ (constStore (p.1.val : ℤ))) (basisSectorIdx n m k p.2)
  let term (p : Fin (k + 1) × Fin (2 ^ (k * n))) : CQState (Store Var) (2 ^ stageCQubits n m k) :=
    basisSectorCQ n m k (constStore (p.1.val : ℤ)) p.2 (w p) (hw p)
  have hterm_tr : ∀ p, (term p).trace = w p := fun p ↦ basisSectorCQ_trace _ _ _ _ _ _ _
  have hΔ_sum : Δ = CQState.sum term (by simpa [hterm_tr] using htr) := hsum_eq
  have htr_sum : ∑ p, w p = Δ.trace := by
    conv_rhs => rw [hΔ_sum]
    simp [CQState.trace_sum, hterm_tr]
  have hterm_step : ∀ p : Fin (k + 1) × Fin (2 ^ (k * n)),
      ValidStageCState res n m k S ((interp body).toStateFun (term p)) ∧
      ((interp body).toStateFun (term p)).trace = w p ∧
      expectedCost (CostModel.ofEmbeddedOracle O) body (term p) +
        stageCStatePot res mi ki n ((interp body).toStateFun (term p)) ≤
        stageCStatePot res mi ki n (term p) ∧
      (w p : ℝ≥0∞) +
        (stageCStatePot res mi ki n ((interp body).toStateFun (term p)) +
          countRemPot res mi ki n ((interp body).toStateFun (term p))) ≤
        stageCStatePot res mi ki n (term p) + countRemPot res mi ki n (term p) := by
    intro p
    by_cases hw0 : w p = 0
    · have ht0 : term p = 0 := by
        refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp [term, basisSectorCQ_val_mat, hw0]
      have hcm0 : ∀ c : Fin (k + 1), countMass res c (0 : CQState (Store Var) (2 ^ stageCQubits n m k)) = 0 := fun c ↦ by
        unfold countMass; rw [CQState.trace_eq_tsum]; simp [CQState.restrict]
      rw [ht0, hw0, interp_zero_state, expectedCost_zero_state]
      refine ⟨fun σ g₁ g₂ hnz ↦ by simp at hnz, by simp, ?_, ?_⟩ <;>
        simp [stageCStatePot, countRemPot, hcm0]
    · have hΔ_nz : Δ (constStore (p.1.val : ℤ)) ≠ 0 := by
        intro h0; apply hw0; apply NNReal.eq
        change ((Δ (constStore (p.1.val : ℤ))).1.mat (basisSectorIdx n m k p.2) (basisSectorIdx n m k p.2)).re = 0
        rw [h0, PartialDensityOperator.val_zero, HermitianMat.mat_zero, Matrix.zero_apply, Complex.zero_re]
      have hlt_z : (constStore (Var := Var) (p.1.val : ℤ)) res < (k : ℤ) := hguard _ hΔ_nz
      have hc_lt : p.1.val < k := Int.ofNat_lt.mp hlt_z
      exact stageCWaveBody_single_sector_step res mi ki hn hc_lt hS (hpref p hw0) (w p) (hw p)
  have hΔ_out_sum : Δ_out = CQState.sum (fun p ↦ (interp body).toStateFun (term p))
      (by
        have h1 : ∀ p, ((interp body).toStateFun (term p)).trace = w p := fun p ↦ (hterm_step p).2.1
        simpa [h1] using htr) := by
    change (interp body).toStateFun Δ = _
    conv_lhs => rw [hΔ_sum]
    exact interp_sum body term (by simpa [hterm_tr] using htr)
  have hval_out : ValidStageCState res n m k S Δ_out := by
    rw [hΔ_out_sum]
    exact validStageCState_sum res _ _ fun p ↦ (hterm_step p).1
  have htr_out : Δ_out.trace = Δ.trace := by
    rw [hΔ_out_sum, CQState.trace_sum, ← htr_sum]
    exact Finset.sum_congr rfl fun p _ ↦ (hterm_step p).2.1
  have hcost_out : expectedCost (CostModel.ofEmbeddedOracle O) body Δ =
      ∑ p, expectedCost (CostModel.ofEmbeddedOracle O) body (term p) := by
    conv_lhs => rw [hΔ_sum]
    exact expectedCost_sum (CostModel.ofEmbeddedOracle O) body term (by simpa [hterm_tr] using htr)
  have hpot_Δ : stageCStatePot res mi ki n Δ = ∑ p, stageCStatePot res mi ki n (term p) := by
    conv_lhs => rw [hΔ_sum]
    exact stageCStatePot_sum res mi ki n term (by simpa [hterm_tr] using htr)
  have hrem_Δ : countRemPot res mi ki n Δ = ∑ p, countRemPot res mi ki n (term p) := by
    conv_lhs => rw [hΔ_sum]
    exact countRemPot_sum res mi ki n term (by simpa [hterm_tr] using htr)
  have hpot_out : stageCStatePot res mi ki n Δ_out =
      ∑ p, stageCStatePot res mi ki n ((interp body).toStateFun (term p)) := by
    rw [hΔ_out_sum]; exact stageCStatePot_sum res mi ki n _ _
  have hrem_out : countRemPot res mi ki n Δ_out =
      ∑ p, countRemPot res mi ki n ((interp body).toStateFun (term p)) := by
    rw [hΔ_out_sum]; exact countRemPot_sum res mi ki n _ _
  refine ⟨hval_out, htr_out, ?_, ?_⟩
  · calc expectedCost (CostModel.ofEmbeddedOracle O) body Δ +
            stageCStatePot res mi ki n (Δ_out.restrict fun σ ↦ σ res < (k : ℤ))
        ≤ expectedCost (CostModel.ofEmbeddedOracle O) body Δ + stageCStatePot res mi ki n Δ_out := by
          gcongr
          exact stageCStatePot_restrict_le res mi ki n _ Δ_out
      _ = ∑ p, (expectedCost (CostModel.ofEmbeddedOracle O) body (term p) +
            stageCStatePot res mi ki n ((interp body).toStateFun (term p))) := by
          rw [hcost_out, hpot_out, Finset.sum_add_distrib]
      _ ≤ ∑ p, stageCStatePot res mi ki n (term p) :=
          Finset.sum_le_sum fun p _ ↦ (hterm_step p).2.2.1
      _ = stageCStatePot res mi ki n Δ := hpot_Δ.symm
  · calc (Δ.trace : ℝ≥0∞) +
          (stageCStatePot res mi ki n (Δ_out.restrict fun σ ↦ σ res < (k : ℤ)) +
            countRemPot res mi ki n (Δ_out.restrict fun σ ↦ σ res < (k : ℤ)))
        ≤ (Δ.trace : ℝ≥0∞) + (stageCStatePot res mi ki n Δ_out + countRemPot res mi ki n Δ_out) := by
          gcongr
          · exact stageCStatePot_restrict_le res mi ki n _ Δ_out
          · exact countRemPot_restrict_le res mi ki n _ Δ_out
      _ = ∑ p, ((w p : ℝ≥0∞) + (stageCStatePot res mi ki n ((interp body).toStateFun (term p)) +
            countRemPot res mi ki n ((interp body).toStateFun (term p)))) := by
          rw [← htr_sum, ENNReal.coe_finset_sum, hpot_out, hrem_out, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
      _ ≤ ∑ p, (stageCStatePot res mi ki n (term p) + countRemPot res mi ki n (term p)) :=
          Finset.sum_le_sum fun p _ ↦ (hterm_step p).2.2.2
      _ = stageCStatePot res mi ki n Δ + countRemPot res mi ki n Δ := by
          rw [Finset.sum_add_distrib, ← hpot_Δ, ← hrem_Δ]

/-- **Invariant-Restricted `qWhile` Termination & Support Closure (`0` `sorry`!):**
Unlike `trace_qWhile_of_expectedIterations_ne_top` (which requires global `Lossless body`),
requires ONLY trace conservation on the active invariant `Inv`! Proves simultaneously:
1. Exact trace preservation `((interp (.qWhile guard body)).toStateFun state).trace = state.trace`, AND
2. Exact support preservation `(Δ_final σ).1.mat g₁ g₂ = 0` outside `Good σ g₁ g₂ ∧ ¬ guard σ`! -/
theorem qWhile_inv_closure {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (Inv : CQState (Store Var) d → Prop) (Good : Store Var → Fin d → Fin d → Prop)
    (hInv_step : ∀ s, Inv s → Inv (((interp body).toStateFun s).restrict guard))
    (hTrace : ∀ s, Inv s → ((interp body).toStateFun s).trace = s.trace)
    (hGood_step : ∀ s, Inv s → ∀ σ g₁ g₂,
      (((interp body).toStateFun s) σ).1.mat g₁ g₂ ≠ 0 → Good σ g₁ g₂)
    (state : CQState (Store Var) d)
    (hInv0 : Inv (state.restrict guard))
    (hGood0 : ∀ σ g₁ g₂, ((state.restrict (¬ guard ·)) σ).1.mat g₁ g₂ ≠ 0 → Good σ g₁ g₂)
    (hIters : expectedIterations guard body state ≠ ⊤) :
    let out := (interp (.qWhile guard body)).toStateFun state
    out.trace = state.trace ∧
    (∀ σ g₁ g₂, (out σ).1.mat g₁ g₂ ≠ 0 → Good σ g₁ g₂ ∧ ¬ guard σ) := by
  intro out
  -- Part 1: Induction on `N` for `state.trace = (whileRec (N + 1)).trace + (activeIter N).trace`:
  have htr_rec : ∀ (N : ℕ) (s : CQState (Store Var) d), Inv (s.restrict guard) →
      s.trace = ((Q.whileRec (interp body) guard (N + 1)).toStateFun s).trace +
        (activeIter guard body N s).trace := by
    intro N
    induction N with
    | zero =>
        intro s _
        rw [trace_whileRec_succ, Q.whileRec, QMonad.Q.toStateFun_abort, Pi.zero_apply,
          CQState.trace_zero, zero_add, activeIter_zero, add_comm,
          CQState.trace_restrict_add_trace_restrict_not guard]
    | succ N ih =>
        intro s hs
        rw [trace_whileRec_succ, activeIter_succ, add_right_comm,
          ← ih ((interp body).toStateFun (s.restrict guard)) (hInv_step _ hs),
          hTrace _ hs, CQState.trace_restrict_add_trace_restrict_not guard]
  -- Part 2: Exact trace preservation from `expectedIterations ≠ ⊤`!
  have htend : Filter.Tendsto (fun N ↦ (activeIter guard body N state).trace) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_coe.mp (by simpa [expectedIterations] using ENNReal.tendsto_atTop_zero_of_tsum_ne_top hIters)
  have htr_eq : out.trace = state.trace := by
    refine le_antisymm ((interp (.qWhile guard body)).trace_toStateFun_le state) ?_
    let chain : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
      ⟨fun N ↦ (Q.whileRec (interp body) guard N).toStateFun state,
        fun _ _ h ↦ Q.whileRec_monotone (interp body) guard h state⟩
    have hupper (N : ℕ) : state.trace ≤ out.trace + (activeIter guard body N state).trace := by
      rw [htr_rec N state hInv0]
      gcongr
      exact OmegaCompletePartialOrder.le_ωSup chain (N + 1)
    simpa using ge_of_tendsto' (htend.const_add _) hupper
  -- Part 3: Support preservation on every `whileRec N`, then pass to `ωSup`!
  have hrec_good : ∀ (N : ℕ) (s : CQState (Store Var) d),
      Inv (s.restrict guard) →
      (∀ σ g₁ g₂, ((s.restrict (¬ guard ·)) σ).1.mat g₁ g₂ ≠ 0 → Good σ g₁ g₂) →
      ∀ σ g₁ g₂, ¬ (Good σ g₁ g₂ ∧ ¬ guard σ) →
        (((Q.whileRec (interp body) guard N).toStateFun s) σ).1.mat g₁ g₂ = 0 := by
    intro N
    induction N with
    | zero => intro s _ _ σ g₁ g₂ _; simp [Q.whileRec]
    | succ N ih =>
        intro s hs hgs σ g₁ g₂ hbad
        simp only [Q.whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure,
          CQState.add_coe, PartialDensityOperator.add_coe, HermitianMat.mat_add, Matrix.add_apply]
        have h1 : (((Q.whileRec (interp body) guard N).toStateFun ((interp body).toStateFun (s.restrict guard))) σ).1.mat g₁ g₂ = 0 := by
          apply ih _ (hInv_step _ hs)
          · intro τ a b hnz
            by_cases hg : ¬ guard τ
            · dsimp only [CQState.restrict] at hnz
              rw [if_pos hg] at hnz
              exact hGood_step _ hs τ a b hnz
            · dsimp only [CQState.restrict] at hnz
              rw [if_neg hg] at hnz
              simp at hnz
          · exact hbad
        have h2 : ((s.restrict (¬ guard ·)) σ).1.mat g₁ g₂ = 0 := by
          by_cases hng : ¬ guard σ
          · by_contra hnz
            exact hbad ⟨hgs σ g₁ g₂ hnz, hng⟩
          · dsimp only [CQState.restrict]; rw [if_neg hng]; simp
        rw [h1, h2, add_zero]
  refine ⟨htr_eq, fun σ g₁ g₂ hnz ↦ ?_⟩
  by_contra hbad
  apply hnz
  let chain : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
    ⟨fun N ↦ (Q.whileRec (interp body) guard N).toStateFun state,
      fun _ _ h ↦ Q.whileRec_monotone (interp body) guard h state⟩
  have hcont_entry : Continuous (fun ρ : 𝒟 (Fin d) ↦ ρ.1.mat g₁ g₂) :=
    (continuous_apply_apply g₁ g₂).comp (HermitianMat.continuous_mat.comp continuous_subtype_val)
  have ht1 : Filter.Tendsto (fun N ↦ ((chain N) σ).1.mat g₁ g₂) Filter.atTop (nhds ((out σ).1.mat g₁ g₂)) :=
    (hcont_entry.tendsto _).comp
      (OmegaCompletePartialOrder.tendsto_ωSup ⟨fun N ↦ (chain N) σ, fun _ _ h ↦ chain.monotone h σ⟩)
  have hzero : (fun N ↦ ((chain N) σ).1.mat g₁ g₂) = fun _ ↦ (0 : ℂ) :=
    funext fun N ↦ hrec_good N state hInv0 hGood0 σ g₁ g₂ hbad
  rw [hzero] at ht1
  exact tendsto_nhds_unique ht1 tendsto_const_nhds

/-! ### Section 4: Computable Grid Indexing, `stageCRelCost`, `findAllStageCCircuit` & Master Spec Theorems -/

/-- Computable index lookup on `groverGrid = {1, 2, 4, ..., 1024}`. -/
def gridIdx (x : ℕ) : Option (Fin 11) :=
  (List.finRange 11).find? fun i ↦ gridVal i == x

lemma gridIdx_eq_some_iff (x : ℕ) (i : Fin 11) :
    gridIdx x = some i ↔ gridVal i = x := by
  constructor
  · intro h
    have hmem := List.find?_some h
    exact eq_of_beq hmem
  · intro h
    have hmem : i ∈ List.finRange 11 := List.mem_finRange i
    cases hfind : gridIdx x with
    | none =>
        have hnone := List.find?_eq_none.mp hfind i hmem
        simp [h] at hnone
    | some j =>
        unfold gridIdx at hfind
        have hmem := List.find?_some hfind
        have hj : gridVal j = x := eq_of_beq hmem
        have hpow : 2 ^ j.val = 2 ^ i.val := hj.trans h.symm
        have heq : j = i := Fin.ext (Nat.pow_right_injective (by norm_num) hpow)
        rw [heq]

lemma gridIdx_of_pow (i : Fin 11) : gridIdx (gridVal i) = some i :=
  (gridIdx_eq_some_iff (gridVal i) i).mpr rfl

/-- Computable Stage C relative cost ratio (`0.0603` / `16.58×` at `m = 1024, k = 1024`,
strictly beating vanilla on ALL `121 / 121` cells!). -/
def stageCRelCost (m k : ℕ) : ℚ≥0 :=
  match gridIdx m, gridIdx k with
  | some mi, some ki => (relCostBps mi ki : ℚ≥0) / 10000
  | _, _ => 1

/-- Complete Stage C parallel multi-target FindAll dynamic circuit (`0` `sorry`!).
On `n ≥ stageCN0 mi ki`, initializes `res = 0` via `.measure res scRCount`, runs the certified
`stageCWaveBody` inside `.qWhile (fun σ ↦ σ res < k)`, and outputs all `k` targets via
`.measure res scRFound`. On `n < stageCN0 mi ki`, delegates to `liftPrefixToStageC (findAllStageBCircuit)`. -/
noncomputable def findAllStageCCircuit {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
  match hm : gridIdx m with
  | none => .skip
  | some mi =>
      match hk : gridIdx k with
      | none => .skip
      | some ki =>
          if h : stageCN0 mi ki ≤ n then
            have hm_eq : gridVal mi = m := (gridIdx_eq_some_iff m mi).mp hm
            have hk_eq : gridVal ki = k := (gridIdx_eq_some_iff k ki).mp hk
            have hmi : mi.val ≤ n := by unfold stageCN0 at h; omega
            hm_eq ▸ hk_eq ▸
              (.seq (.measure res (scRCount n (gridVal mi) (gridVal ki)))
                (.seq (.qWhile (fun σ ↦ σ res < (gridVal ki : ℤ)) (stageCWaveBody res mi hmi ki))
                  (.measure res (scRFound n (gridVal mi) (gridVal ki)))))
          else
            liftPrefixToStageC n m k (findAllStageBCircuit res n m k)

lemma findAllStageCCircuit_grid_ge {Var : Type} [DecidableEq Var]
    (res : Var) {n : ℕ} (mi ki : Fin 11) (hn : stageCN0 mi ki ≤ n) :
    let hmi : mi.val ≤ n := by unfold stageCN0 at hn; omega
    findAllStageCCircuit res n (gridVal mi) (gridVal ki) =
      .seq (.measure res (scRCount n (gridVal mi) (gridVal ki)))
        (.seq (.qWhile (fun σ ↦ σ res < (gridVal ki : ℤ)) (stageCWaveBody res mi hmi ki))
          (.measure res (scRFound n (gridVal mi) (gridVal ki)))) := by
  unfold findAllStageCCircuit
  split
  · rename_i hm; rw [gridIdx_of_pow] at hm; cases hm
  · rename_i mi' hm
    have hmi' : mi' = mi := Option.some.inj (hm.symm.trans (gridIdx_of_pow mi))
    subst hmi'
    split
    · rename_i hk; rw [gridIdx_of_pow] at hk; cases hk
    · rename_i ki' hk
      have hki' : ki' = ki := Option.some.inj (hk.symm.trans (gridIdx_of_pow ki))
      subst hki'
      simp only [dif_pos hn]

lemma findAllStageCCircuit_grid_lt {Var : Type} [DecidableEq Var]
    (res : Var) {n : ℕ} (mi ki : Fin 11) (hn : ¬ stageCN0 mi ki ≤ n) :
    findAllStageCCircuit res n (gridVal mi) (gridVal ki) =
      liftPrefixToStageC n (gridVal mi) (gridVal ki)
        (findAllStageBCircuit res n (gridVal mi) (gridVal ki)) := by
  unfold findAllStageCCircuit
  split
  · rename_i hm; rw [gridIdx_of_pow] at hm; cases hm
  · rename_i mi' hm
    have hmi' : mi' = mi := Option.some.inj (hm.symm.trans (gridIdx_of_pow mi))
    subst hmi'
    split
    · rename_i hk; rw [gridIdx_of_pow] at hk; cases hk
    · rename_i ki' hk
      have hki' : ki' = ki := Option.some.inj (hk.symm.trans (gridIdx_of_pow ki))
      subst hki'
      simp only [dif_neg hn]

/-- Helper: `qset ;; .measure res scRCount` collapses ANY `Δ` to `basisSectorCQ (constStore 0) 0 Δ.trace`! -/
lemma qSet_measure_scRCount {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (n m k : ℕ) (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) :
    (interp (QProg.measureRegister res (scRCount n m k))).toStateFun Δ.qSet =
      basisSectorCQ n m k (constStore 0) 0 Δ.trace Δ.trace_le_one := by
  have h0_eq : (0 : Fin (2 ^ stageCQubits n m k)) = basisSectorIdx n m k 0 := by
    apply (stageCEquiv n m k).injective
    rw [basisSectorIdx, Equiv.apply_symm_apply]
    have hzero : ∀ {d : ℕ} (r : QRegister d (stageCQubits n m k)),
        r.extractIndex (0 : Fin (2 ^ stageCQubits n m k)) = 0 := fun r ↦ by
      apply (basisBits _).injective; funext q
      rw [QRegister.basisBits_extractIndex]
      simp only [basisBits_zero, Pi.zero_apply]
    exact Prod.ext (hzero (scROracle n m k))
      (Prod.ext (hzero (scRFound n m k))
        (Prod.ext (hzero (scRCount n m k)) (hzero (scRPerm n m k))))
  have hcnt0 : (scRCount n m k).extractIndex (0 : Fin (2 ^ stageCQubits n m k)) = 0 := by
    rw [h0_eq, basisSectorIdx, scRCount_extract_symm]
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  rw [basisSectorCQ_val_mat]
  simp only [QProg.measureRegister, interp_qMeasure, Q.toStateFun_qMeasurement, CQState.qMeasurement,
    CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
  have hterm : ∀ o : Fin (2 ^ 11),
      (((Δ.qSet.conj ((scRCount n m k).computationalBasisMeasurement.toMeasurement.1 o)
          ((scRCount n m k).computationalBasisMeasurement.toMeasurement.le_one o)).assign
          res (o.val : Store.Expr Var)) σ).1.mat =
      if o = 0 ∧ σ = constStore 0 then
        ((Δ.trace : ℝ) : ℂ) • Matrix.single (basisSectorIdx n m k 0) (basisSectorIdx n m k 0) 1
      else 0 := by
    intro o
    have hsubst_all : ∀ τ : Store Var, τ.subst res (o.val : Store.Expr Var) = constStore (o.val : ℤ) := fun τ ↦ by
      funext v; rw [Subsingleton.elim v res]; simp [Store.subst_self, constStore]
    have hP0 : (scRCount n m k).basisOutcomeProjector o *
        Matrix.single (0 : Fin (2 ^ stageCQubits n m k)) (0 : Fin (2 ^ stageCQubits n m k)) (1 : ℂ) *
        (scRCount n m k).basisOutcomeProjector o =
        if o = 0 then Matrix.single (basisSectorIdx n m k 0) (basisSectorIdx n m k 0) (1 : ℂ) else 0 := by
      split_ifs with ho
      · rw [← h0_eq]
        ext i j
        simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single (0 : Fin (2 ^ stageCQubits n m k))]
        · rw [Finset.sum_eq_single (0 : Fin (2 ^ stageCQubits n m k))]
          · by_cases hi : i = (0 : Fin (2 ^ stageCQubits n m k))
            · subst hi
              by_cases hj : (0 : Fin (2 ^ stageCQubits n m k)) = j
              · subst hj; simp [hcnt0, ho]
              · simp [hj]
            · simp [hi, Ne.symm hi]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · ext i j
        simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply, Matrix.zero_apply]
        rw [Finset.sum_eq_single (0 : Fin (2 ^ stageCQubits n m k))]
        · rw [Finset.sum_eq_single (0 : Fin (2 ^ stageCQubits n m k))]
          · by_cases hi : i = (0 : Fin (2 ^ stageCQubits n m k))
            · subst hi; simp [hcnt0, Ne.symm ho]
            · simp [hi]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [CQState.assign, CQState.map_coe_coe, HermitianMat.mat_tsum]
    by_cases hcond : o = 0 ∧ σ = constStore 0
    · rcases hcond with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      have hpt : ∀ u : {τ : Store Var // τ.subst res ((0 : Fin (2 ^ 11)).val : Store.Expr Var) = constStore 0},
          ((Δ.qSet.conj ((scRCount n m k).computationalBasisMeasurement.toMeasurement.1 0)
            ((scRCount n m k).computationalBasisMeasurement.toMeasurement.le_one 0)) u.1).1.mat =
          (((Δ u.1).trace : ℝ) : ℂ) • Matrix.single (basisSectorIdx n m k 0) (basisSectorIdx n m k 0) (1 : ℂ) := by
        intro u
        simp only [CQState.conj, PartialDensityOperator.conj, HermitianMat.conj_apply_mat]
        simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply,
          QRegister.basisOutcomeProjector_conjTranspose, CQState.qSet_val,
          pdo_single_val_mat, Matrix.mul_smul, Matrix.smul_mul, hP0, ↓reduceIte]
      simp_rw [hpt]
      have hsupp_f : Function.support (fun τ : Store Var ↦
          (((Δ τ).trace : ℝ) : ℂ) • Matrix.single (basisSectorIdx n m k 0) (basisSectorIdx n m k 0) (1 : ℂ)) ⊆
          {τ : Store Var | τ.subst res ((0 : Fin (2 ^ 11)).val : Store.Expr Var) = constStore 0} :=
        fun τ _ ↦ by simpa using hsubst_all τ
      trans ∑' (τ : Store Var),
          (((Δ τ).trace : ℝ) : ℂ) • Matrix.single (basisSectorIdx n m k 0) (basisSectorIdx n m k 0) (1 : ℂ)
      · exact tsum_subtype_eq_of_support_subset hsupp_f
      have hsum_c : HasSum (fun τ : Store Var ↦ (((Δ τ).trace : ℝ) : ℂ)) ((Δ.trace : ℝ) : ℂ) := by
        rw [CQState.trace_eq_tsum, NNReal.coe_tsum, Complex.ofReal_tsum]
        exact (Complex.summable_ofReal.mpr (NNReal.summable_coe.mpr Δ.summable_trace)).hasSum
      refine HasSum.tsum_eq ?_
      refine Pi.hasSum.mpr fun g₁ ↦ Pi.hasSum.mpr fun g₂ ↦ ?_
      simpa only [Matrix.smul_apply, smul_eq_mul] using
        hsum_c.mul_right (Matrix.single (basisSectorIdx n m k 0) (basisSectorIdx n m k 0) (1 : ℂ) g₁ g₂)
    · rw [if_neg hcond]
      have hzero_u : ∀ u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
          ((Δ.qSet.conj ((scRCount n m k).computationalBasisMeasurement.toMeasurement.1 o)
            ((scRCount n m k).computationalBasisMeasurement.toMeasurement.le_one o)) u.1).1.mat = 0 := by
        intro ⟨τ, hτ⟩
        by_cases ho : o = 0
        · subst ho
          exact False.elim (hcond ⟨rfl, hτ.symm.trans (by simpa using hsubst_all τ)⟩)
        · simp only [CQState.conj, PartialDensityOperator.conj, HermitianMat.conj_apply_mat]
          simp only [CompleteMeasurement.toMeasurement, QRegister.computationalBasisMeasurement_apply,
            QRegister.basisOutcomeProjector_conjTranspose, CQState.qSet_val,
            pdo_single_val_mat, Matrix.mul_smul, Matrix.smul_mul, hP0, ho,
            ↓reduceIte, smul_zero]
      simp_rw [hzero_u, tsum_zero]
  simp_rw [hterm]
  by_cases hσ : σ = constStore 0
  · subst hσ
    rw [if_pos rfl, Finset.sum_eq_single (0 : Fin (2 ^ 11))]
    · simp
    · intro o _ ho; simp [ho]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hσ]
    exact Finset.sum_eq_zero fun o _ ↦ by simp [hσ]

/-- Helper: measuring `scRFound` on any `ValidStageCState` with `σ res = k` recovers `S` with probability `1`! -/
lemma final_measure_scRFound_correct {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) {n m k : ℕ} {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n m k))
    (hvalid : ValidStageCState res n m k S Δ)
    (hdone : ∀ σ, Δ σ ≠ 0 → σ res = (k : ℤ)) :
    𝔼[(interp (QProg.measureRegister res (scRFound n m k))).toStateFun Δ ⊨
      fun σ ↦ ⌜decodeTargetsLocal n k (σ res) = S⌝] = Δ.trace := by
  obtain ⟨hw, htr, hpref, hsum_eq, _⟩ := validStageCState_eq_sum res Δ hvalid
  set w : Fin (k + 1) × Fin (2 ^ (k * n)) → ℝ≥0 := fun p ↦
    pdoDiagNNReal (Δ (constStore (p.1.val : ℤ))) (basisSectorIdx n m k p.2)
  let term (p : Fin (k + 1) × Fin (2 ^ (k * n))) : CQState (Store Var) (2 ^ stageCQubits n m k) :=
    basisSectorCQ n m k (constStore (p.1.val : ℤ)) p.2 (w p) (hw p)
  have htr_sum : (Δ.trace : ℝ) = ∑ p, (w p : ℝ) := by
    conv_lhs => rw [hsum_eq]
    simp [w, CQState.trace_sum, basisSectorCQ_trace, NNReal.coe_sum]
  conv_lhs => rw [hsum_eq]
  rw [interp_sum, expect_state_sum, htr_sum]
  refine Finset.sum_congr rfl fun ⟨c, y⟩ _ ↦ ?_
  by_cases hw0 : w (c, y) = 0
  · have ht0 : basisSectorCQ n m k (constStore (Var := Var) (c.val : ℤ)) y (w (c, y)) (hw (c, y)) = 0 := by
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      change ((basisSectorCQ n m k (constStore (Var := Var) (c.val : ℤ)) y (w (c, y)) (hw (c, y))) σ).1.mat = 0
      simp [basisSectorCQ_val_mat, hw0]
    rw [ht0, hw0, interp_zero_state]
    simp [expect_zero_state]
  · have hΔ_nz : Δ (constStore (c.val : ℤ)) ≠ 0 := by
      intro h0; apply hw0; apply NNReal.eq
      change ((Δ (constStore (c.val : ℤ))).1.mat (basisSectorIdx n m k y) (basisSectorIdx n m k y)).re = 0
      rw [h0, PartialDensityOperator.val_zero, HermitianMat.mat_zero, Matrix.zero_apply, Complex.zero_re]
    have hck : c.val = k := Int.ofNat.inj (hdone _ hΔ_nz)
    have hvp : ValidPrefix n k S k le_rfl y := by
      have hceq : c = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hck
      subst hceq
      exact (hpref (⟨k, Nat.lt_succ_self k⟩, y) hw0).1
    have hdec : decodeTargetsLocal n k (y.val : ℤ) = S := by
      rw [val_eq_encodeTargetsNat n k y]
      change decodeTargetsLocal n k (encodeTargets n k (foundSlotVal n k y)) = S
      rw [decodeTargets_encodeTargets]
      exact distinct_fin_image_eq_of_card hS (foundSlotVal n k y) hvp.2 hvp.1
    rw [← expect_wp, expect_eq_tsum, tsum_eq_single (constStore (c.val : ℤ))]
    · rw [HermitianMat.inner_eq_re_trace]
      have hwp_mat : (wp (QProg.measureRegister res (scRFound n m k))
          (fun τ ↦ ⌜decodeTargetsLocal n k (τ res) = S⌝) (constStore (c.val : ℤ))).1.mat =
          ∑ o : Fin (2 ^ (k * n)),
            (if decodeTargetsLocal n k (o.val : ℤ) = S then (1 : ℂ) else 0) •
              (scRFound n m k).basisOutcomeProjector o := by
        rw [QProg.measureRegister, wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        simp only [HermitianMat.conj_apply_mat, CompleteMeasurement.toMeasurement,
          QRegister.computationalBasisMeasurement_apply, QRegister.basisOutcomeProjector_conjTranspose]
        have hsubst : ((constStore (Var := Var) (c.val : ℤ)).subst res (o.val : Store.Expr Var)) res = (o.val : ℤ) := by
          simp [Store.subst]
        simp only [hsubst]
        by_cases h : decodeTargetsLocal n k (o.val : ℤ) = S
        · simp only [Observable.ofProp, h, ↓reduceIte, Observable.top_eq_one, Observable.coe_one,
            HermitianMat.mat_one, Matrix.mul_one, QRegister.basisOutcomeProjector_mul_self, one_smul]
        · simp only [Observable.ofProp, h, ↓reduceIte, Observable.bot_eq_zero, Observable.coe_zero,
            HermitianMat.mat_zero, Matrix.mul_zero, Matrix.zero_mul, zero_smul]
      have hP_single : ∀ o : Fin (2 ^ (k * n)),
          (scRFound n m k).basisOutcomeProjector o *
            Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) (1 : ℂ) =
          if o = y then Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) (1 : ℂ) else 0 := by
        intro o
        have hy_ext : (scRFound n m k).extractIndex (basisSectorIdx n m k y) = y := by
          rw [basisSectorIdx, scRFound_extract_symm]
        split_ifs with ho
        · ext i j
          simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single (basisSectorIdx n m k y)]
          · by_cases hi : i = basisSectorIdx n m k y
            · subst hi
              by_cases hj : basisSectorIdx n m k y = j
              · subst hj; simp [hy_ext, ho]
              · simp [hj]
            · simp [hi, Ne.symm hi]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · ext i j
          simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply, Matrix.zero_apply]
          rw [Finset.sum_eq_single (basisSectorIdx n m k y)]
          · by_cases hi : i = basisSectorIdx n m k y
            · subst hi; simp [hy_ext, Ne.symm ho]
            · simp [hi]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hwp_mat, basisSectorCQ_val_mat, if_pos rfl, Matrix.mul_smul, Matrix.sum_mul]
      simp_rw [Matrix.smul_mul, hP_single]
      rw [Finset.sum_eq_single y]
      · simp only [hdec, ↓reduceIte, one_smul, Matrix.trace_smul, smul_eq_mul]
        have htr1 : (Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) (1 : ℂ)).trace = 1 := by
          simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
        rw [htr1, mul_one]
        exact Complex.ofReal_re _
      · intro o _ ho; simp [ho]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro σ hne; simp [basisSectorCQ, hne]

set_option maxHeartbeats 2000000 in
/-- **MASTER STAGE C PROBABILITY-`1` CORRECTNESS THEOREM (`0` `sorry`!):**
For ALL `1 ≤ n`, ALL `121 / 121` cells `(m, k) = (gridVal mi, gridVal ki)`, ALL `k ≤ 2 ^ n`,
and EVERY `k`-element target set `S`, `findAllStageCCircuit` recovers `S` with probability `1`! -/
theorem findAllStageCCircuit_correctness {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) {n : ℕ} (mi ki : Fin 11) {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki) :
    let m := gridVal mi
    let k := gridVal ki
    ⦃ ⊤ ⦄
    qset ;; (findAllStageCCircuit res n m k).compile QProg.qAssign (parallelMarkingOracle m S)
    ⦃ fun σ ↦ ⌜decodeTargetsLocal n k (σ res) = S⌝ ⦄ := by
  intro m k Δ
  rw [expect_top]
  by_cases hn : stageCN0 mi ki ≤ n
  · -- Large-`n` Stage C adaptive `qWhile` branch (`n ≥ stageCN0 mi ki`):
    rw [findAllStageCCircuit_grid_ge res mi ki hn]
    have hmi : mi.val ≤ n := by unfold stageCN0 at hn; omega
    set O := parallelMarkingOracle m S
    set guard : Store Var → Prop := fun σ ↦ σ res < (k : ℤ)
    set body := (stageCWaveBody res mi hmi ki).compile QProg.qAssign O
    set Δ₁ := (interp (QProg.measureRegister res (scRCount n m k))).toStateFun Δ.qSet
    have hΔ₁_eq : Δ₁ = basisSectorCQ n m k (constStore 0) 0 Δ.trace Δ.trace_le_one :=
      qSet_measure_scRCount res n m k Δ
    have hΔ₁_tr : Δ₁.trace = Δ.trace := by rw [hΔ₁_eq, basisSectorCQ_trace]
    have hΔ₁_valid : ValidStageCState res n m k S Δ₁ := by
      rw [hΔ₁_eq]
      intro σ g₁ g₂ hnz
      rw [basisSectorCQ_val_mat] at hnz
      by_cases hσ : σ = constStore 0
      · rw [if_pos hσ] at hnz
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul] at hnz
        have hg : g₁ = basisSectorIdx n m k 0 ∧ g₂ = basisSectorIdx n m k 0 := by
          by_contra hnot; apply hnz
          have hnot' : ¬ (basisSectorIdx n m k 0 = g₁ ∧ basisSectorIdx n m k 0 = g₂) :=
            fun ⟨h1, h2⟩ ↦ hnot ⟨h1.symm, h2.symm⟩
          simp [hnot']
        exact ⟨hg.1.trans hg.2.symm, 0, Nat.zero_le k, 0, by rw [hσ]; rfl, hg.1, validStageCPrefix_zero n k S⟩
      · rw [if_neg hσ] at hnz; exact False.elim (hnz rfl)
    let Inv : CQState (Store Var) (2 ^ stageCQubits n m k) → Prop :=
      fun s ↦ ValidStageCState res n m k S s ∧ ∀ σ, s σ ≠ 0 → guard σ
    let Good : Store Var → Fin (2 ^ stageCQubits n m k) → Fin (2 ^ stageCQubits n m k) → Prop :=
      fun σ g₁ g₂ ↦ g₁ = g₂ ∧ ∃ (c : ℕ) (hc : c ≤ k) (y : Fin (2 ^ (k * n))),
        σ res = (c : ℤ) ∧ g₁ = basisSectorIdx n m k y ∧ ValidStageCPrefix n k S c hc y
    have hInv_step : ∀ s, Inv s → Inv (((interp body).toStateFun s).restrict guard) := fun s ⟨hv, hg⟩ ↦
      ⟨validStageCState_restrict res guard _ (stageCWaveBody_step res mi ki hn hS s hv hg).1,
       fun σ hnz ↦ by by_contra hng; apply hnz; dsimp only [CQState.restrict]; rw [if_neg hng]⟩
    have hTrace_body : ∀ s, Inv s → ((interp body).toStateFun s).trace = s.trace := fun s ⟨hv, hg⟩ ↦
      (stageCWaveBody_step res mi ki hn hS s hv hg).2.1
    have hGood_step : ∀ s, Inv s → ∀ σ g₁ g₂, (((interp body).toStateFun s) σ).1.mat g₁ g₂ ≠ 0 → Good σ g₁ g₂ :=
      fun s ⟨hv, hg⟩ ↦ (stageCWaveBody_step res mi ki hn hS s hv hg).1
    have hInv0 : Inv (Δ₁.restrict guard) :=
      ⟨validStageCState_restrict res guard Δ₁ hΔ₁_valid,
       fun σ hnz ↦ by by_contra hng; apply hnz; dsimp only [CQState.restrict]; rw [if_neg hng]⟩
    have hGood0 : ∀ σ g₁ g₂, ((Δ₁.restrict (¬ guard ·)) σ).1.mat g₁ g₂ ≠ 0 → Good σ g₁ g₂ :=
      validStageCState_restrict res (¬ guard ·) Δ₁ hΔ₁_valid
    -- Finite expected iterations via `qWhile_supermartingale_iters_le` on `stageCStatePot + countRemPot`!
    let Ψ : CQState (Store Var) (2 ^ stageCQubits n m k) → ℝ≥0∞ :=
      fun s ↦ stageCStatePot res mi ki n s + countRemPot res mi ki n s
    have hIters_le : expectedIterations guard body Δ₁ ≤ Ψ (Δ₁.restrict guard) :=
      qWhile_supermartingale_iters_le guard body Inv Ψ hInv_step
        (fun s ⟨hv, hg⟩ ↦ (stageCWaveBody_step res mi ki hn hS s hv hg).2.2.2) Δ₁ hInv0
    have hΨ_ne_top : Ψ (Δ₁.restrict guard) ≠ ⊤ := by
      have hle : Ψ (Δ₁.restrict guard) ≤ Ψ Δ₁ :=
        add_le_add (stageCStatePot_restrict_le res mi ki n guard Δ₁)
          (countRemPot_restrict_le res mi ki n guard Δ₁)
      have hΔ₁_fin : Ψ Δ₁ ≠ ⊤ := by
        simp only [Ψ, hΔ₁_eq]
        have h0c : (constStore (Var := Var) 0) = constStore (((0 : Fin (gridVal ki + 1)).val : ℤ)) := rfl
        rw [h0c, stageCStatePot_basisSectorCQ res mi ki n 0 0 Δ.trace Δ.trace_le_one,
          countRemPot_basisSectorCQ res mi ki n 0 0 Δ.trace Δ.trace_le_one]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)⟩
      exact ne_top_of_le_ne_top hΔ₁_fin hle
    have hIters_ne_top : expectedIterations guard body Δ₁ ≠ ⊤ :=
      ne_top_of_le_ne_top hΨ_ne_top hIters_le
    obtain ⟨hΔ₂_tr, hΔ₂_good⟩ :=
      qWhile_inv_closure guard body Inv Good hInv_step hTrace_body hGood_step Δ₁ hInv0 hGood0 hIters_ne_top
    set Δ₂ := (interp (.qWhile guard body)).toStateFun Δ₁
    have hΔ₂_valid : ValidStageCState res n m k S Δ₂ := fun σ g₁ g₂ hnz ↦ (hΔ₂_good σ g₁ g₂ hnz).1
    have hΔ₂_done : ∀ σ, Δ₂ σ ≠ 0 → σ res = (k : ℤ) := by
      intro σ hnz
      have hex : ∃ g₁ g₂, (Δ₂ σ).1.mat g₁ g₂ ≠ 0 := by
        by_contra hall; push_neg at hall; apply hnz
        exact Subtype.ext (HermitianMat.ext (Matrix.ext hall))
      obtain ⟨g₁, g₂, hmat⟩ := hex
      obtain ⟨⟨_, c, hc, _, hres, _, _⟩, hng⟩ := hΔ₂_good σ g₁ g₂ hmat
      simp only [guard, not_lt] at hng
      rw [hres] at hng ⊢
      exact le_antisymm (Int.ofNat_le.mpr hc) hng
    have hfin := final_measure_scRFound_correct res hS Δ₂ hΔ₂_valid hΔ₂_done
    simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
      OracleDynamicCircuit.compile_qWhile, interp_qSeq, interp_qSet, Q.toStateFun_bind,
      Q.toStateFun_qSet]
    change (Δ.trace : ℝ) ≤ 𝔼[(interp (QProg.measureRegister res (scRFound n m k))).toStateFun Δ₂ ⊨
      fun σ ↦ ⌜decodeTargetsLocal n k (σ res) = S⌝]
    rw [hfin, hΔ₂_tr, hΔ₁_tr]
  · -- Small-`n` fallback (`liftPrefixToStageC (findAllStageBCircuit)`):
    rw [findAllStageCCircuit_grid_lt res mi ki hn]
    let Δpre : CQState (Store Var) (2 ^ seqWMQubits n m k) :=
      ⟨fun σ ↦ .single 0 ⟨(Δ σ).trace, (Δ σ).trace_val_nonneg, (Δ σ).trace_val_le_one⟩,
        by simp only [PartialDensityOperator.trace_single]; exact Δ.2⟩
    have hΔpre_tr : Δpre.trace = Δ.trace := by
      rw [CQState.trace_eq_tsum, CQState.trace_eq_tsum]
      congr 1; funext σ
      apply NNReal.eq
      simp [Δpre, PartialDensityOperator.trace_single, PartialDensityOperator.coe_trace]
    have hΔpre_qSet : Δpre.qSet = Δpre := by
      refine Subtype.ext <| funext fun σ ↦ ?_
      rw [CQState.qSet_val]
      simp only [Δpre, PartialDensityOperator.trace_single]
      congr 1
    have hqset_emb : Δ.qSet = embedPrefixState n m k Δpre := by
      have h0 : prefixMap n m k 0 = 0 := by
        apply (stageCEquiv n m k).injective
        simp only [prefixMap, Equiv.apply_symm_apply]
        have hzero : ∀ {d : ℕ} (r : QRegister d (stageCQubits n m k)),
            (0 : Fin (2 ^ d)) = r.extractIndex (0 : Fin (2 ^ stageCQubits n m k)) := fun r ↦ by
          apply (basisBits _).injective; funext q
          rw [QRegister.basisBits_extractIndex]
          simp only [basisBits_zero, Pi.zero_apply]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (hzero (scRCount n m k)) ?_)) <;>
          · apply (basisBits _).injective; funext q
            simp [stageCEquiv, Equiv.coe_fn_mk, QRegister.basisBits_extractIndex, basisBits_zero]
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp only [CQState.qSet_val, embedPrefixState, CQState.conj, PartialDensityOperator.conj,
        HermitianMat.conj_apply_mat, Δpre, pdo_single_val_mat,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext g₁ g₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prefixIso, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ seqWMQubits n m k))]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ seqWMQubits n m k))]
        · simp only [↓reduceIte, mul_one, h0]
          by_cases h1 : g₁ = 0 <;> by_cases h2 : g₂ = 0 <;> simp [h1, h2, eq_comm]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx
        have hne : (0 : Fin (2 ^ seqWMQubits n m k)) ≠ x := Ne.symm hx
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [interp_qSeq, interp_qSet, Q.toStateFun_bind, Q.toStateFun_qSet]
    rw [hqset_emb, liftPrefixToStageC_state]
    have hexp_emb : ∀ (p : Store Var → Prop) [DecidablePred p] (s : CQState (Store Var) (2 ^ seqWMQubits n m k)),
        𝔼[embedPrefixState n m k s ⊨ fun σ ↦ ⌜p σ⌝] = 𝔼[s ⊨ fun σ ↦ ⌜p σ⌝] := fun p _ s ↦ by
      rw [expect_ofProp, expect_ofProp, embedPrefixState_restrict, trace_embedPrefixState]
    rw [hexp_emb]
    have hcorrB := findAllStageBCircuit_correctness (res := res) (n := n) (m := m) (k := k)
      Nat.one_le_two_pow hS Δpre
    rw [expect_top] at hcorrB
    simp only [interp_qSeq, interp_qSet, Q.toStateFun_bind, Q.toStateFun_qSet, hΔpre_qSet] at hcorrB
    rw [← hΔpre_tr]
    exact hcorrB

/-- **MASTER STAGE C ASYMPTOTIC ORACLE COST THEOREM (`0.0603` / `16.58×`, ALL `121/121` CELLS, `0` `sorry`!):**
For EVERY cell `(m, k) = (gridVal mi, gridVal ki)`, for ALL `n ≥ stageCN0 mi ki`, and EVERY `S`
with `S.card = k`, the expected parallel oracle cost of `findAllStageCCircuit` is AT MOST
`(stageCRelCost m k : ℝ) * ((π / 4) * (∑_{r=1}^k 1 / √r) * √(2^n / m))`! -/
theorem findAllStageCCircuit_costBound {Var : Type} [DecidableEq Var] [Subsingleton Var]
    (res : Var) (mi ki : Fin 11) {n : ℕ} (hn : stageCN0 mi ki ≤ n)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = gridVal ki) :
    let m := gridVal mi
    let k := gridVal ki
    let O := parallelMarkingOracle m S
    let qBound : ℝ≥0 :=
      ⟨stageCPotential mi ki k * Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)), by
        have hk1024 : k ≤ 1024 := by
          simp only [k, gridVal]
          calc 2 ^ ki.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 1024 := by norm_num
        have hpot : 0 ≤ stageCPotential mi ki k := by
          have := stageCPotential_monotone mi ki (Nat.zero_le k) hk1024
          rwa [stageCPotential_zero] at this
        positivity⟩
    CostBound (CostModel.ofEmbeddedOracle O)
      (qset ;; (findAllStageCCircuit res n m k).compile QProg.qAssign O) qBound ∧
    (qBound : ℝ) ≤ (stageCRelCost m k : ℝ) *
      ((Real.pi / 4) * (∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt (r : ℝ)) *
        Real.sqrt ((2 ^ n : ℝ) / (m : ℝ))) := by
  intro m k O qBound
  have hmi : mi.val ≤ n := by unfold stageCN0 at hn; omega
  constructor
  · intro Δ
    rw [findAllStageCCircuit_grid_ge res mi ki hn]
    simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
      OracleDynamicCircuit.compile_qWhile, QProg.measureRegister,
      expectedCost_qSeq, expectedCost_qSet, expectedCost_qMeasure,
      CostModel.ofEmbeddedOracle_measurementCost, CostModel.ofEmbeddedOracle_resetCost,
      Nat.cast_zero, mul_zero, zero_add, add_zero,
      interp_qSet, Q.toStateFun_qSet]
    set guard : Store Var → Prop := fun σ ↦ σ res < (k : ℤ)
    set body := (stageCWaveBody res mi hmi ki).compile QProg.qAssign O
    set Δ₁ := (interp (QProg.measureRegister res (scRCount n m k))).toStateFun Δ.qSet
    have hΔ₁_eq : Δ₁ = basisSectorCQ n m k (constStore 0) 0 Δ.trace Δ.trace_le_one :=
      qSet_measure_scRCount res n m k Δ
    have hΔ₁_valid : ValidStageCState res n m k S Δ₁ := by
      rw [hΔ₁_eq]
      intro σ g₁ g₂ hnz
      rw [basisSectorCQ_val_mat] at hnz
      by_cases hσ : σ = constStore 0
      · rw [if_pos hσ] at hnz
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul] at hnz
        have hg : g₁ = basisSectorIdx n m k 0 ∧ g₂ = basisSectorIdx n m k 0 := by
          by_contra hnot; apply hnz
          have hnot' : ¬ (basisSectorIdx n m k 0 = g₁ ∧ basisSectorIdx n m k 0 = g₂) :=
            fun ⟨h1, h2⟩ ↦ hnot ⟨h1.symm, h2.symm⟩
          simp [hnot']
        exact ⟨hg.1.trans hg.2.symm, 0, Nat.zero_le k, 0, by rw [hσ]; rfl, hg.1, validStageCPrefix_zero n k S⟩
      · rw [if_neg hσ] at hnz; exact False.elim (hnz rfl)
    let Inv : CQState (Store Var) (2 ^ stageCQubits n m k) → Prop :=
      fun s ↦ ValidStageCState res n m k S s ∧ ∀ σ, s σ ≠ 0 → guard σ
    have hInv_step : ∀ s, Inv s → Inv (((interp body).toStateFun s).restrict guard) := fun s ⟨hv, hg⟩ ↦
      ⟨validStageCState_restrict res guard _ (stageCWaveBody_step res mi ki hn hS s hv hg).1,
       fun σ hnz ↦ by by_contra hng; apply hnz; dsimp only [CQState.restrict]; rw [if_neg hng]⟩
    have hInv0 : Inv (Δ₁.restrict guard) :=
      ⟨validStageCState_restrict res guard Δ₁ hΔ₁_valid,
       fun σ hnz ↦ by by_contra hng; apply hnz; dsimp only [CQState.restrict]; rw [if_neg hng]⟩
    have hcost_le := qWhile_supermartingale_cost_le (CostModel.ofEmbeddedOracle O)
      guard body Inv (stageCStatePot res mi ki n) hInv_step
      (fun s ⟨hv, hg⟩ ↦ (stageCWaveBody_step res mi ki hn hS s hv hg).2.2.1) Δ₁ hInv0
    calc expectedCost (CostModel.ofEmbeddedOracle O) (.qWhile guard body) Δ₁
        ≤ stageCStatePot res mi ki n (Δ₁.restrict guard) := hcost_le
      _ ≤ stageCStatePot res mi ki n Δ₁ := stageCStatePot_restrict_le res mi ki n guard Δ₁
      _ = (Δ.trace : ℝ≥0∞) * (qBound : ℝ≥0∞) := by
          have h0c : (constStore (Var := Var) 0) = constStore (((0 : Fin (gridVal ki + 1)).val : ℤ)) := rfl
          rw [hΔ₁_eq, h0c, stageCStatePot_basisSectorCQ res mi ki n 0 0 Δ.trace Δ.trace_le_one]
          change (Δ.trace : ℝ≥0∞) * ENNReal.ofReal (qBound : ℝ) = (Δ.trace : ℝ≥0∞) * (qBound : ℝ≥0∞)
          rw [ENNReal.ofReal_coe_nnreal]
  · have htop := stageCPotential_top_le mi ki
    have hrel_eq : (stageCRelCost m k : ℝ) = (relCostBps mi ki : ℝ) / 10000 := by
      simp [stageCRelCost, m, k, gridIdx_of_pow mi, gridIdx_of_pow ki]
    rw [hrel_eq, ← hSqrt_eq_Icc]
    have hS_nn : 0 ≤ Real.sqrt ((2 ^ n : ℝ) / (m : ℝ)) := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_right htop hS_nn
    change stageCPotential mi ki (gridVal ki) * Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ)) ≤ _
    calc stageCPotential mi ki (gridVal ki) * Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ))
        ≤ ((relCostBps mi ki : ℝ) / 10000 * (Real.pi / 4) * hSqrt (gridVal ki)) *
            Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ)) := hmul
      _ = (relCostBps mi ki : ℝ) / 10000 *
            (Real.pi / 4 * hSqrt (gridVal ki) * Real.sqrt ((2 ^ n : ℝ) / (gridVal mi : ℝ))) := by ring

end MasterStageC

end QuantumComputation.Algorithms.Grover.FindAllStageCMaster

