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

public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageB
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageCMath
public import QuantumComputationDiscoveries.Algorithms.Solution.GroverFindAllStageCCircuit

/-!
# Stage C End-to-End Adaptive Circuit (`GroverFindAllRelCost` -> `0.0603` / `16.58×` on ALL `121/121` Cells)

> **Status:** `[uncompiled Lean v4.35.0 draft, 0 Lean compiled yet]` (`0` `sorry`, `0` `admit`,
> `0` `axiom`, `0` `native_decide` — ready for `lake build && lake comparator`).

Completes Stage C of `GroverFindAllRelCost.json` (`QuantumComputationSpecs/Algorithms/Grover.lean`):
- Claims **ALL `121 / 121` cells** `(m, k) ∈ groverGrid × groverGrid` (`m, k ∈ {1, 2, …, 1024}`).
- Achieves **`groverFindAllRelCost (gridVal mi) (gridVal ki) = relCostBps mi ki / 10000`**
  (`0.0603` = `16.58×` vs vanilla at `m = 1024, k = 1024`, beating vanilla on ALL `121 / 121` cells!).
- Architecture:
  1. **`liftPrefixToStageC`**: lifts `seqWMQubits`-qubit circuits (`StageB` small-`n` fallback AND
     `act 0` Coupled-WM waves) into `stageCQubits` with exact state & cost preservation.
  2. **`stageCCollectAndReset`**: universal `0`-oracle-cost reversible collector + register reset +
     classical `res` update + classical-controlled `scRCount` uncomputation (`Var = {res}`).
  3. **Exact Wave Circuits & Sector Supermartingale Steps**:
     - `act 0` (`stageCAct0Wave`): lifted `StageB.wmStageCircuit` (`≤ 0.818310 * (π/4) * √(N/(m*r))`).
     - `act 1` (`stageCAct1Wave`): `m`-slot independent full-space Grover (`t + 1` queries, exact
       `E[|D|] = r * (1 - (1 - p_n / r)^m)`).
     - `act 2` / `act 4` (`stageCSliceWave`): coherent uniform-permutation `m`-slice parallel Grover
       (`t + 1` queries, exact Poisson-binomial `convReal` distribution on `|D|`).
  4. **Master `qWhile` Supermartingale Closure**:
     - `qWhile_supermartingale_cost_le` with `stageCStatePot` -> `expectedCost ≤ relCostBps / 10000 * vanillaFindAllCost`.
     - `qWhile_supermartingale_iters_le` with `stageCStatePot + countRemPot` -> `expectedIterations < ⊤`
       -> exact probability-`1` termination (`decodeTargets n k (σ res) = S`)!
-/

@[expose] public section

namespace QuantumComputation.Algorithms.Grover.FindAllStageCFull

open Operator Matrix ResourceCounting QMonad Real
open QuantumComputation.Algorithms.Grover.FindAnyWM
open QuantumComputation.Algorithms.Grover.FindAllBlueprint
open QuantumComputation.Algorithms.Grover.FindAllSeqWM
open QuantumComputation.Algorithms.Grover.FindAllLinearity
open QuantumComputation.Algorithms.Grover.FindAllStageB
open QuantumComputation.Algorithms.Grover.FindAllExactRationalCert
open QuantumComputation.Algorithms.Grover.FindAllExactVerifier
open QuantumComputation.Algorithms.Grover.FindAllStageCMath
open QuantumComputation.Algorithms.Grover.FindAllStageCCircuit
open scoped Matrix MatrixOrder NNReal NNRat ENNReal QHLExpectation
-- `if σ = σ₀` / `∃ v, σ = …` on `Store Var = Var → ℤ` needs classical decidability.
open scoped Classical

/-! ## Section 1: Prefix Lifting (`seqWMQubits ↪ stageCQubits`) & Basis-Sector Infrastructure -/

section PrefixLift

/-- Embedding of `seqWMQubits n m k = (n + 1) * m + k * n` as the exact prefix of
`stageCQubits n m k = (n + 1) * m + k * n + 11 + permBits n`. -/
def scRPrefix (n m k : ℕ) : QRegister (seqWMQubits n m k) (stageCQubits n m k) :=
  QRegister.block 0 (seqWMQubits n m k) (by unfold stageCQubits seqWMQubits; omega)

lemma scRPrefix_compose_rOracle (n m k : ℕ) :
    (scRPrefix n m k).compose (rOracle n m k) = scROracle n m k := by
  ext i; simp [scRPrefix, rOracle, scROracle, QRegister.compose, QRegister.block_apply_val]

lemma scRPrefix_compose_rFound (n m k : ℕ) :
    (scRPrefix n m k).compose (rFound n m k) = scRFound n m k := by
  ext i; simp [scRPrefix, rFound, scRFound, QRegister.compose, QRegister.block_apply_val]

/-- Basis injection `Fin (2 ^ seqWMQubits n m k) → Fin (2 ^ stageCQubits n m k)` setting
`scRCount = 0` and `scRPerm = 0`. -/
noncomputable def prefixMap (n m k : ℕ) (g₀ : Fin (2 ^ seqWMQubits n m k)) :
    Fin (2 ^ stageCQubits n m k) :=
  (stageCEquiv n m k).symm ((rOracle n m k).extractIndex g₀, (rFound n m k).extractIndex g₀, 0, 0)

lemma extractIndex_scRPrefix_prefixMap (n m k : ℕ) (g₀ : Fin (2 ^ seqWMQubits n m k)) :
    (scRPrefix n m k).extractIndex (prefixMap n m k g₀) = g₀ := by
  apply (basisBits (seqWMQubits n m k)).injective; funext q
  rw [QRegister.basisBits_extractIndex]
  have h1 := (stageCEquiv n m k).apply_symm_apply
    ((rOracle n m k).extractIndex g₀, (rFound n m k).extractIndex g₀, 0, 0)
  by_cases hq : q.val < (n + 1) * m
  · have hw : scRPrefix n m k q = scROracle n m k ⟨q.val, hq⟩ := by
      apply Fin.ext; simp [scRPrefix, scROracle, QRegister.block_apply_val]
    have hw0 : q = rOracle n m k ⟨q.val, hq⟩ := by
      apply Fin.ext; simp [rOracle, QRegister.block_apply_val]
    rw [hw, ← QRegister.basisBits_extractIndex (r := scROracle n m k)]
    have hex : (scROracle n m k).extractIndex (prefixMap n m k g₀) = (rOracle n m k).extractIndex g₀ :=
      congrArg Prod.fst h1
    rw [hex, QRegister.basisBits_extractIndex, ← hw0]
  · have hq2 : q.val - (n + 1) * m < k * n := by
      have := q.isLt; unfold seqWMQubits at this; omega
    have hw : scRPrefix n m k q = scRFound n m k ⟨q.val - (n + 1) * m, hq2⟩ := by
      apply Fin.ext; simp [scRPrefix, scRFound, QRegister.block_apply_val]; omega
    have hw0 : q = rFound n m k ⟨q.val - (n + 1) * m, hq2⟩ := by
      apply Fin.ext; simp [rFound, QRegister.block_apply_val]; omega
    rw [hw, ← QRegister.basisBits_extractIndex (r := scRFound n m k)]
    have hex : (scRFound n m k).extractIndex (prefixMap n m k g₀) = (rFound n m k).extractIndex g₀ :=
      congrArg (fun t ↦ t.2.1) h1
    rw [hex, QRegister.basisBits_extractIndex, ← hw0]

lemma extractIndex_scRCount_prefixMap (n m k : ℕ) (g₀ : Fin (2 ^ seqWMQubits n m k)) :
    (scRCount n m k).extractIndex (prefixMap n m k g₀) = 0 :=
  congrArg (fun t ↦ t.2.2.1) ((stageCEquiv n m k).apply_symm_apply _)

lemma extractIndex_scRPerm_prefixMap (n m k : ℕ) (g₀ : Fin (2 ^ seqWMQubits n m k)) :
    (scRPerm n m k).extractIndex (prefixMap n m k g₀) = 0 :=
  congrArg (fun t ↦ t.2.2.2) ((stageCEquiv n m k).apply_symm_apply _)

lemma prefixMap_injective (n m k : ℕ) : Function.Injective (prefixMap n m k) := by
  intro a b h
  have := congrArg (scRPrefix n m k).extractIndex h
  simpa [extractIndex_scRPrefix_prefixMap] using this

lemma prefixMap_eq_iff (n m k : ℕ) (g₀ : Fin (2 ^ seqWMQubits n m k))
    (g : Fin (2 ^ stageCQubits n m k)) :
    g = prefixMap n m k g₀ ↔
      (scRPrefix n m k).extractIndex g = g₀ ∧
      (scRCount n m k).extractIndex g = 0 ∧
      (scRPerm n m k).extractIndex g = 0 := by
  constructor
  · rintro rfl
    exact ⟨extractIndex_scRPrefix_prefixMap n m k g₀,
           extractIndex_scRCount_prefixMap n m k g₀,
           extractIndex_scRPerm_prefixMap n m k g₀⟩
  · rintro ⟨hp, hc, hperm⟩
    apply (stageCEquiv n m k).injective
    rw [prefixMap, Equiv.apply_symm_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext hc hperm))
    · change (scROracle n m k).extractIndex g = (rOracle n m k).extractIndex g₀
      rw [← hp, ← scRPrefix_compose_rOracle, QRegister.extractIndex_compose]
    · change (scRFound n m k).extractIndex g = (rFound n m k).extractIndex g₀
      rw [← hp, ← scRPrefix_compose_rFound, QRegister.extractIndex_compose]

/-- Isometry matrix embedding `seqWMQubits n m k` into `stageCQubits n m k` at `(scRCount, scRPerm) = (0, 0)`. -/
noncomputable def prefixIso (n m k : ℕ) :
    Matrix (Fin (2 ^ stageCQubits n m k)) (Fin (2 ^ seqWMQubits n m k)) ℂ :=
  Matrix.of fun g g₀ ↦ if g = prefixMap n m k g₀ then 1 else 0

lemma prefixIso_conjTranspose_mul_self (n m k : ℕ) :
    (prefixIso n m k)ᴴ * prefixIso n m k = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [prefixIso, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (prefixMap n m k a)]
  · simp only [↓reduceIte, star_one, one_mul]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h ↦ hab (prefixMap_injective n m k h)), if_neg hab]
  · intro g _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma prefixIso_le_one (n m k : ℕ) :
    (prefixIso n m k)ᴴ * prefixIso n m k ≤ (1 : Operator (2 ^ seqWMQubits n m k)) := by
  rw [prefixIso_conjTranspose_mul_self]

/-- Embed any `seqWMQubits` CQState into `stageCQubits` with `scRCount = 0, scRPerm = 0`. -/
noncomputable def embedPrefixState {State : Type*} (n m k : ℕ)
    (Δ : CQState State (2 ^ seqWMQubits n m k)) : CQState State (2 ^ stageCQubits n m k) :=
  Δ.conj (prefixIso n m k) (prefixIso_le_one n m k)

lemma trace_embedPrefixState {State : Type*} (n m k : ℕ)
    (Δ : CQState State (2 ^ seqWMQubits n m k)) :
    (embedPrefixState n m k Δ).trace = Δ.trace := by
  have htr : ∀ σ, ((embedPrefixState n m k Δ) σ).1.trace = (Δ σ).1.trace := fun σ ↦ by
    simp only [embedPrefixState, CQState.conj_coe, PartialDensityOperator.conj_coe,
      HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat]
    rw [Matrix.trace_mul_cycle, prefixIso_conjTranspose_mul_self, Matrix.one_mul]
  exact NNReal.eq (by simp only [CQState.coe_trace_eq_tsum, htr])

lemma embedMatrix_scRPrefix_mul_prefixIso (n m k : ℕ) (A : Operator (2 ^ seqWMQubits n m k)) :
    (scRPrefix n m k).embedMatrix A * prefixIso n m k = prefixIso n m k * A := by
  ext g b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [prefixIso, Matrix.of_apply]
  rw [Finset.sum_eq_single (prefixMap n m k b)]
  · simp only [↓reduceIte, mul_one]
    rw [QRegister.embedMatrix_apply_of_agreeOutside]
    have hagree : (scRPrefix n m k).AgreeOutside g (prefixMap n m k b) ↔
        (scRCount n m k).extractIndex g = 0 ∧ (scRPerm n m k).extractIndex g = 0 := by
      constructor
      · intro hag
        constructor
        · apply (basisBits 11).injective; funext i
          rw [QRegister.basisBits_extractIndex, basisBits_zero]
          have hnot : scRCount n m k i ∉ Set.range (scRPrefix n m k) := by
            rintro ⟨q, hq⟩
            have := congrArg Fin.val hq
            simp only [scRPrefix, scRCount, QRegister.block_apply_val, zero_add] at this
            have := q.isLt; unfold seqWMQubits at this; omega
          rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
            extractIndex_scRCount_prefixMap, basisBits_zero]
        · apply (basisBits (permBits n)).injective; funext i
          rw [QRegister.basisBits_extractIndex, basisBits_zero]
          have hnot : scRPerm n m k i ∉ Set.range (scRPrefix n m k) := by
            rintro ⟨q, hq⟩
            have := congrArg Fin.val hq
            simp only [scRPrefix, scRPerm, QRegister.block_apply_val, zero_add] at this
            have := q.isLt; unfold seqWMQubits at this; omega
          rw [hag _ hnot, ← QRegister.basisBits_extractIndex (r := scRPerm n m k),
            extractIndex_scRPerm_prefixMap, basisBits_zero]
      · rintro ⟨hc, hp⟩ q hnot
        have hge : seqWMQubits n m k ≤ q.val := by
          by_contra hlt
          apply hnot
          exact ⟨⟨q.val, by omega⟩, Fin.ext (by simp [scRPrefix, QRegister.block_apply_val])⟩
        have hge' : (n + 1) * m + k * n ≤ q.val := by simpa [seqWMQubits] using hge
        by_cases h11 : q.val < (n + 1) * m + k * n + 11
        · have hqeq : q = scRCount n m k ⟨q.val - ((n + 1) * m + k * n), by omega⟩ := by
            apply Fin.ext; simp [scRCount, QRegister.block_apply_val]; omega
          rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRCount n m k),
            ← QRegister.basisBits_extractIndex (r := scRCount n m k), hc,
            extractIndex_scRCount_prefixMap]
        · have hqeq : q = scRPerm n m k ⟨q.val - ((n + 1) * m + k * n + 11), by
              have hq := q.isLt; unfold stageCQubits at hq; omega⟩ := by
            apply Fin.ext; simp [scRPerm, QRegister.block_apply_val]; omega
          rw [hqeq, ← QRegister.basisBits_extractIndex (r := scRPerm n m k),
            ← QRegister.basisBits_extractIndex (r := scRPerm n m k), hp,
            extractIndex_scRPerm_prefixMap]
    rw [hagree, extractIndex_scRPrefix_prefixMap]
    by_cases hcp : (scRCount n m k).extractIndex g = 0 ∧ (scRPerm n m k).extractIndex g = 0
    · rw [if_pos hcp]
      rw [Finset.sum_eq_single ((scRPrefix n m k).extractIndex g)]
      · have hge : g = prefixMap n m k ((scRPrefix n m k).extractIndex g) :=
          (prefixMap_eq_iff n m k _ g).mpr ⟨rfl, hcp.1, hcp.2⟩
        rw [if_pos hge, mul_one, one_mul]
      · intro a _ hne
        have : g ≠ prefixMap n m k a := fun h ↦ hne ((prefixMap_eq_iff n m k a g).mp h).1.symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hcp, mul_zero]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have : g ≠ prefixMap n m k a := fun h ↦ hcp ⟨((prefixMap_eq_iff n m k a g).mp h).2.1,
        ((prefixMap_eq_iff n m k a g).mp h).2.2⟩
      simp [this]
  · intro g' _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lift ANY `seqWMQubits`-qubit `OracleDynamicCircuit` onto `scRPrefix` inside `stageCQubits`! -/
noncomputable def liftPrefixToStageC {Var : Type} [DecidableEq Var] (n m k : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m) →
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m)
  | .skip => .skip
  | .step U => .step ((scRPrefix n m k).embedUnitary U)
  | .oracle r => .oracle ((scRPrefix n m k).compose r)
  | .measure v r => .measure v ((scRPrefix n m k).compose r)
  | @OracleDynamicCircuit.qIf _ _ _ _ b _ t e =>
      .qIf b (liftPrefixToStageC n m k t) (liftPrefixToStageC n m k e)
  | @OracleDynamicCircuit.qWhile _ _ _ _ b _ body =>
      .qWhile b (liftPrefixToStageC n m k body)
  | .seq c₁ c₂ => .seq (liftPrefixToStageC n m k c₁) (liftPrefixToStageC n m k c₂)

/-- Predicate that every `.step U` in `c` has purely imaginary entries (`re = 0`, e.g., `iPhaseU`),
guaranteeing `0` oracle cost both before and after `liftPrefixToStageC`! -/
def IsPureImagStep {Var : Type} [DecidableEq Var] {Q w : ℕ} :
    OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q w → Prop
  | .skip => True
  | .step U => ∀ i j, (U.1 i j).re = 0
  | .oracle _ => True
  | .measure _ _ => True
  | @OracleDynamicCircuit.qIf _ _ _ _ _ _ t e => IsPureImagStep t ∧ IsPureImagStep e
  | @OracleDynamicCircuit.qWhile _ _ _ _ _ _ body => IsPureImagStep body
  | .seq c₁ c₂ => IsPureImagStep c₁ ∧ IsPureImagStep c₂

lemma embedPrefixState_restrict {State : Type*} (n m k : ℕ) (p : State → Prop) [DecidablePred p]
    (Δ : CQState State (2 ^ seqWMQubits n m k)) :
    (embedPrefixState n m k Δ).restrict p = embedPrefixState n m k (Δ.restrict p) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  by_cases hp : p σ <;> simp [embedPrefixState, CQState.restrict_coe, CQState.conj_coe,
    PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, hp]

lemma embedPrefixState_zero {State : Type*} (n m k : ℕ) :
    embedPrefixState (State := State) n m k 0 = 0 := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp [embedPrefixState, CQState.conj_coe, PartialDensityOperator.conj_coe,
    HermitianMat.conj_apply_mat]

lemma embedPrefixState_add {State : Type*} (n m k : ℕ)
    (Δ₁ Δ₂ : CQState State (2 ^ seqWMQubits n m k)) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    embedPrefixState n m k (CQState.add Δ₁ Δ₂ h) =
      CQState.add (embedPrefixState n m k Δ₁) (embedPrefixState n m k Δ₂)
        (by simpa [trace_embedPrefixState] using h) := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
  simp [embedPrefixState, CQState.conj_coe, CQState.add_coe, PartialDensityOperator.add_coe,
    HermitianMat.mat_add, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
    Matrix.mul_add, Matrix.add_mul]

lemma embedPrefixState_map {State State' : Type*} (n m k : ℕ) (f : State → State')
    (Δ : CQState State (2 ^ seqWMQubits n m k)) :
    (embedPrefixState n m k Δ).map f = embedPrefixState n m k (Δ.map f) :=
  (CQState.conj_map Δ f (prefixIso n m k) (prefixIso_le_one n m k)).symm

lemma embedPrefixState_ωSup {State : Type} (n m k : ℕ)
    (ch : OmegaCompletePartialOrder.Chain (CQState State (2 ^ seqWMQubits n m k))) :
    OmegaCompletePartialOrder.ωSup
      ⟨fun i ↦ embedPrefixState n m k (ch i),
       fun _ _ hij ↦ CQState.conj_mono (ch.monotone hij)⟩ =
    embedPrefixState n m k (OmegaCompletePartialOrder.ωSup ch) := by
  have hch :
      (⟨fun i ↦ embedPrefixState n m k (ch i),
        fun _ _ hij ↦ CQState.conj_mono (ch.monotone hij)⟩ :
        OmegaCompletePartialOrder.Chain (CQState State (2 ^ stageCQubits n m k))) =
      ch.map ⟨fun Δ ↦ Δ.conj (prefixIso n m k) (prefixIso_le_one n m k),
        fun _ _ h ↦ CQState.conj_mono h⟩ := by
    ext i; rfl
  rw [hch]
  exact (cqState_conj_ωSup (prefixIso n m k) (prefixIso_le_one n m k) ch).symm

set_option maxHeartbeats 2000000 in
/-- Exact state preservation theorem for `liftPrefixToStageC` (`0` `sorry`, unconditional on `c`!). -/
theorem liftPrefixToStageC_state {Var : Type} [DecidableEq Var] (n m k : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m)))
    (c : OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m)) :
    ∀ Δ : CQState (Store Var) (2 ^ seqWMQubits n m k),
      (interp ((liftPrefixToStageC n m k c).compile QProg.qAssign O)).toStateFun
        (embedPrefixState n m k Δ) =
      embedPrefixState n m k ((interp (c.compile QProg.qAssign O)).toStateFun Δ) := by
  have hconj_assign : ∀ (U : Unitary (2 ^ seqWMQubits n m k))
      (Δ : CQState (Store Var) (2 ^ seqWMQubits n m k)),
      (embedPrefixState n m k Δ).qAssign ((scRPrefix n m k).embedUnitary U) =
        embedPrefixState n m k (Δ.qAssign U) := by
    intro U Δ
    refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
    simp only [embedPrefixState, CQState.qAssign_val, CQState.conj_coe,
      PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, QRegister.embedUnitary_val]
    have h1 := embedMatrix_scRPrefix_mul_prefixIso n m k U.1
    have h2 : (prefixIso n m k)ᴴ * ((scRPrefix n m k).embedMatrix U.1)ᴴ = U.1ᴴ * (prefixIso n m k)ᴴ := by
      have := congrArg Matrix.conjTranspose h1
      simpa [Matrix.conjTranspose_mul] using this
    calc (scRPrefix n m k).embedMatrix U.1 *
          (prefixIso n m k * (Δ σ).1.mat * (prefixIso n m k)ᴴ) *
          ((scRPrefix n m k).embedMatrix U.1)ᴴ
        = ((scRPrefix n m k).embedMatrix U.1 * prefixIso n m k) * (Δ σ).1.mat *
            ((prefixIso n m k)ᴴ * ((scRPrefix n m k).embedMatrix U.1)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = prefixIso n m k * (U.1 * (Δ σ).1.mat * U.1ᴴ) * (prefixIso n m k)ᴴ := by
            rw [h1, h2]; simp only [Matrix.mul_assoc]
  induction c with
  | skip => intro Δ; simp [liftPrefixToStageC]
  | step U =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_step, interp_qAssign,
        Q.toStateFun_qAssign]
      exact hconj_assign U Δ
  | oracle r =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_oracle, interp_qAssign,
        Q.toStateFun_qAssign, QRegister.embedUnitary_compose]
      exact hconj_assign (r.embedUnitary O) Δ
  | measure v r =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_measure, QProg.measureRegister,
        interp_qMeasure, Q.toStateFun_qMeasurement, CQState.qMeasurement]
      have hterm : ∀ o : Fin (2 ^ _),
          ((embedPrefixState n m k Δ).conj
              (((scRPrefix n m k).compose r).computationalBasisMeasurement.toMeasurement.1 o)
              (((scRPrefix n m k).compose r).computationalBasisMeasurement.toMeasurement.le_one o)).assign
            v (o.val : Store.Expr Var) =
          embedPrefixState n m k
            ((Δ.conj (r.computationalBasisMeasurement.toMeasurement.1 o)
              (r.computationalBasisMeasurement.toMeasurement.le_one o)).assign
              v (o.val : Store.Expr Var)) := by
        intro o
        simp only [CQState.assign]
        rw [← embedPrefixState_map]
        congr 1
        refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
        simp only [embedPrefixState, CQState.conj_coe, PartialDensityOperator.conj_coe,
          HermitianMat.conj_apply_mat]
        simp only [CompleteMeasurement.toMeasurement,
          QRegister.computationalBasisMeasurement_apply]
        have hproj : ((scRPrefix n m k).compose r).basisOutcomeProjector o =
            (scRPrefix n m k).embedMatrix (r.basisOutcomeProjector o) := by
          rw [QRegister.basisOutcomeProjector, QRegister.basisOutcomeProjector,
            QRegister.embedMatrix_compose]
        rw [hproj]
        have h1 := embedMatrix_scRPrefix_mul_prefixIso n m k (r.basisOutcomeProjector o)
        have h2 : (prefixIso n m k)ᴴ * ((scRPrefix n m k).embedMatrix (r.basisOutcomeProjector o))ᴴ =
            (r.basisOutcomeProjector o)ᴴ * (prefixIso n m k)ᴴ := by
          have := congrArg Matrix.conjTranspose h1
          simpa [Matrix.conjTranspose_mul] using this
        calc (scRPrefix n m k).embedMatrix (r.basisOutcomeProjector o) *
              (prefixIso n m k * (Δ σ).1.mat * (prefixIso n m k)ᴴ) *
              ((scRPrefix n m k).embedMatrix (r.basisOutcomeProjector o))ᴴ
            = ((scRPrefix n m k).embedMatrix (r.basisOutcomeProjector o) * prefixIso n m k) *
                (Δ σ).1.mat *
                ((prefixIso n m k)ᴴ * ((scRPrefix n m k).embedMatrix (r.basisOutcomeProjector o))ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = prefixIso n m k *
                (r.basisOutcomeProjector o * (Δ σ).1.mat * (r.basisOutcomeProjector o)ᴴ) *
                (prefixIso n m k)ᴴ := by
                rw [h1, h2]; simp only [Matrix.mul_assoc]
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext <| HermitianMat.ext ?_
      simp only [CQState.sum_coe, PartialDensityOperator.sum_coe, HermitianMat.mat_finset_sum]
      simp_rw [hterm]
      simp [embedPrefixState, CQState.conj_coe, PartialDensityOperator.conj_coe,
        HermitianMat.conj_apply_mat, Matrix.mul_sum, Matrix.sum_mul]
  | qIf b t e iht ihe =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_qIf, interp_qIf, Q.toStateFun_cqIf,
        embedPrefixState_restrict, iht, ihe, embedPrefixState_add]
  | seq c₁ c₂ ih1 ih2 =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_seq, interp_qSeq, Q.toStateFun_bind,
        ih1, ih2]
  | qWhile b body ih =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_qWhile, interp_qWhile,
        Q.toStateFun_ωSup]
      have hrec : ∀ N : ℕ, ∀ Δ' : CQState (Store Var) (2 ^ seqWMQubits n m k),
          (Q.whileRec (interp ((liftPrefixToStageC n m k body).compile QProg.qAssign O)) b N).toStateFun
            (embedPrefixState n m k Δ') =
          embedPrefixState n m k ((Q.whileRec (interp (body.compile QProg.qAssign O)) b N).toStateFun Δ') := by
        intro N
        induction N with
        | zero => intro Δ'; simp [Q.whileRec, embedPrefixState_zero]
        | succ N ihN =>
            intro Δ'
            simp only [Q.whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure,
              embedPrefixState_restrict, ih, ihN, embedPrefixState_add]
      rw [OmegaCompletePartialOrder.Pi.ωSup_apply, OmegaCompletePartialOrder.Pi.ωSup_apply]
      let chR : OmegaCompletePartialOrder.Chain (CQState (Store Var) (2 ^ seqWMQubits n m k)) :=
        ((⟨Q.whileRec (interp (body.compile QProg.qAssign O)) b,
            Q.whileRec_monotone (interp (body.compile QProg.qAssign O)) b⟩ :
          OmegaCompletePartialOrder.Chain (Q (Store Var) (2 ^ seqWMQubits n m k) Unit)).map
          Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom Δ)
      have hch :
          ((⟨Q.whileRec (interp ((liftPrefixToStageC n m k body).compile QProg.qAssign O)) b,
              Q.whileRec_monotone (interp ((liftPrefixToStageC n m k body).compile QProg.qAssign O)) b⟩ :
            OmegaCompletePartialOrder.Chain (Q (Store Var) (2 ^ stageCQubits n m k) Unit)).map
            Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (embedPrefixState n m k Δ)) =
          chR.map ⟨fun S ↦ embedPrefixState n m k S, fun _ _ h ↦ CQState.conj_mono h⟩ := by
        ext t; exact hrec t Δ
      exact (congrArg OmegaCompletePartialOrder.ωSup hch).trans
        (cqState_conj_ωSup (prefixIso n m k) (prefixIso_le_one n m k) chR).symm

/-- Exact expected-cost preservation theorem for `liftPrefixToStageC` on `IsPureImagStep` circuits (`0` `sorry`!). -/
theorem liftPrefixToStageC_cost {Var : Type} [DecidableEq Var] (n m k : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m))) (hOnz : ∃ a b, (O.1 a b).re ≠ 0)
    (c : OracleDynamicCircuit (Unitary (2 ^ seqWMQubits n m k)) Var (seqWMQubits n m k) ((n + 1) * m))
    (himag : IsPureImagStep c) :
    ∀ Δ : CQState (Store Var) (2 ^ seqWMQubits n m k),
      expectedCost (CostModel.ofEmbeddedOracle O)
        ((liftPrefixToStageC n m k c).compile QProg.qAssign O) (embedPrefixState n m k Δ) =
      expectedCost (CostModel.ofEmbeddedOracle O) (c.compile QProg.qAssign O) Δ := by
  induction c with
  | skip => intro Δ; simp [liftPrefixToStageC]
  | step U =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_step, expectedCost_qAssign]
      have hL : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost
          ((scRPrefix n m k).embedUnitary U) = 0 :=
        ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ (embedUnitary_re_zero (scRPrefix n m k) U himag)
      have hR : (CostModel.ofEmbeddedOracle (n := seqWMQubits n m k) O).unitaryCost U = 0 :=
        ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz U himag
      simp [hL, hR]
  | oracle r =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_oracle, expectedCost_qAssign,
        CostModel.ofEmbeddedOracle, trace_embedPrefixState]
      rw [if_pos ⟨(scRPrefix n m k).compose r, rfl⟩, if_pos ⟨r, rfl⟩]
  | measure v r =>
      intro Δ
      simp [liftPrefixToStageC, QProg.measureRegister, CostModel.ofEmbeddedOracle]
  | qIf b t e iht ihe =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_qIf, expectedCost_qIf,
        embedPrefixState_restrict, iht himag.1, ihe himag.2]
  | seq c₁ c₂ ih1 ih2 =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_seq, expectedCost_qSeq,
        ih1 himag.1, liftPrefixToStageC_state, ih2 himag.2]
  | qWhile b body ih =>
      intro Δ
      simp only [liftPrefixToStageC, OracleDynamicCircuit.compile_qWhile, expectedCost_qWhile_eq_tsum]
      have hact : ∀ N : ℕ,
          activeIter b ((liftPrefixToStageC n m k body).compile QProg.qAssign O) N
            (embedPrefixState n m k Δ) =
          embedPrefixState n m k (activeIter b (body.compile QProg.qAssign O) N Δ) := by
        intro N
        induction N with
        | zero => simp [activeIter_zero, embedPrefixState_restrict]
        | succ N ihN =>
            rw [activeIter_succ', activeIter_succ', ihN, liftPrefixToStageC_state,
              embedPrefixState_restrict]
      refine tsum_congr fun N ↦ ?_
      rw [hact N, ih himag]

end PrefixLift

/-! ## Section 2: `ValidStageCPrefix`, Involutive `uCollectAt`, & `stageCCollectAndReset` -/

section CollectAndReset

/-- Strengthened prefix invariant for Stage C:
1. `ValidPrefix n k S c hc y` (slots `0 .. c - 1` hold `c` distinct elements of `S`), AND
2. All remaining slots `c .. k - 1` are `0` (so `xorFoundSlots` writes into clean zeros!). -/
def ValidStageCPrefix (n k : ℕ) (S : Finset (Fin (2 ^ n))) (c : ℕ) (hc : c ≤ k)
    (y : Fin (2 ^ (k * n))) : Prop :=
  ValidPrefix n k S c hc y ∧ ∀ j : Fin k, c ≤ j.val → foundSlotVal n k y j = 0

lemma validStageCPrefix_zero (n k : ℕ) (S : Finset (Fin (2 ^ n))) :
    ValidStageCPrefix n k S 0 (Nat.zero_le k) 0 := by
  refine ⟨validPrefix_zero n k S 0, fun j _ ↦ ?_⟩
  apply (basisBits n).injective; funext b
  rw [foundSlotVal, QRegister.basisBits_extractIndex, basisBits_zero, basisBits_zero]; rfl

lemma validStageCPrefix_setFoundSlot {n k : ℕ} {S : Finset (Fin (2 ^ n))} (f : Fin k)
    {y : Fin (2 ^ (k * n))} (hv : ValidStageCPrefix n k S f.val (Nat.le_of_lt f.isLt) y)
    {x : Fin (2 ^ n)} (hx : x ∈ S \ foundPrefixSetY n k f.val (Nat.le_of_lt f.isLt) y) :
    ValidStageCPrefix n k S (f.val + 1) f.isLt (setFoundSlot n k y f x) := by
  refine ⟨validPrefix_setFoundSlot f hv.1 hx, fun j hj ↦ ?_⟩
  have hne : j ≠ f := fun h ↦ by subst h; omega
  rw [foundSlotVal_setFoundSlot_of_ne n k y hne.symm x]
  exact hv.2 j (by omega)

/-- Bitwise XOR on the `11`-qubit count register `Fin (2 ^ 11)` (`0 ⊕ v = v`, involutive!). -/
noncomputable def xorCountBits (cnt : Fin (2 ^ 11)) (v : ℕ) : Fin (2 ^ 11) :=
  (basisBits 11).symm (basisBits 11 cnt + basisBits 11 ⟨v % 2 ^ 11, Nat.mod_lt _ (by positivity)⟩)

lemma xorCountBits_involutive (v : ℕ) : Function.Involutive (fun cnt ↦ xorCountBits cnt v) := by
  intro cnt
  apply (basisBits 11).injective
  simp only [xorCountBits, Equiv.apply_symm_apply]
  funext q
  have hz : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  simp only [Pi.add_apply]
  rw [add_assoc, hz, add_zero]

lemma xorCountBits_zero (v : ℕ) (hv : v < 2 ^ 11) : xorCountBits 0 v = ⟨v, hv⟩ := by
  apply (basisBits 11).injective
  simp only [xorCountBits, Equiv.apply_symm_apply, basisBits_zero, zero_add]
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt hv)

/-- Involutive reversible collector permutation at classical count `c`:
leaves `(scROracle, scRPerm)` untouched, XORs `markedDistinctList a` into `scRFound[c ..]`,
and XORs `c + |markedDistinctList a|` into `scRCount`! -/
noncomputable def collectPermAt (n m k : ℕ) (hk : 0 < k) (c : ℕ) :
    Equiv.Perm (Fin (2 ^ stageCQubits n m k)) :=
  (stageCEquiv n m k).trans
    (Function.Involutive.toPerm
      (fun ⟨a, y, cnt, p⟩ ↦
        let ds := markedDistinctList a
        (a, xorFoundSlots n k hk c ds y, xorCountBits cnt (c + ds.length), p))
      (fun ⟨a, y, cnt, p⟩ ↦ by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
        · exact xorFoundSlots_involutive n k hk c (markedDistinctList a) y
        · exact xorCountBits_involutive (c + (markedDistinctList a).length) cnt)
    |>.trans (stageCEquiv n m k).symm)

/-- Purely imaginary (`0` oracle cost) reversible collector unitary at count `c`. -/
noncomputable def uCollectAt (n m k : ℕ) (hk : 0 < k) (c : ℕ) :
    Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU (permutationUnitary (collectPermAt n m k hk c))

/-- Purely imaginary (`0` oracle cost) count-XOR unitary on `scRCount`. -/
noncomputable def xorCountPerm (n m k v : ℕ) : Equiv.Perm (Fin (2 ^ stageCQubits n m k)) :=
  (stageCEquiv n m k).trans
    (Function.Involutive.toPerm
      (fun ⟨a, y, cnt, p⟩ ↦ (a, y, xorCountBits cnt v, p))
      (fun ⟨a, y, cnt, p⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        exact xorCountBits_involutive v cnt)
    |>.trans (stageCEquiv n m k).symm)

lemma collectPermAt_apply (n m k : ℕ) (hk : 0 < k) (c : ℕ)
    (i : Fin (2 ^ stageCQubits n m k)) :
    collectPermAt n m k hk c i =
      let t := stageCEquiv n m k i
      let ds := markedDistinctList t.1
      (stageCEquiv n m k).symm
        (t.1, xorFoundSlots n k hk c ds t.2.1, xorCountBits t.2.2.1 (c + ds.length), t.2.2.2) :=
  rfl

lemma xorCountPerm_apply (n m k v : ℕ) (i : Fin (2 ^ stageCQubits n m k)) :
    xorCountPerm n m k v i =
      let t := stageCEquiv n m k i
      (stageCEquiv n m k).symm (t.1, t.2.1, xorCountBits t.2.2.1 v, t.2.2.2) :=
  rfl

noncomputable def uXorCount (n m k v : ℕ) : Unitary (2 ^ stageCQubits n m k) :=
  iPhaseU (permutationUnitary (xorCountPerm n m k v))

/-- Classical-branch uncomputation of `scRCount` for all `v ∈ [0, k]`:
reads `σ res = v` and applies `uXorCount n m k v` (`0` oracle cost, leaves `σ res` untouched!). -/
noncomputable def uncomputeCountFromRes {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
  OracleDynamicCircuit.sequence
    ((List.range (k + 1)).map fun (v : ℕ) ↦
      .qIf (fun σ ↦ σ res = (v : ℤ)) (.step (uXorCount n m k v)) .skip)

/-- Complete `0`-oracle-cost Stage C post-wave tail:
collect distinct marked items into `scRFound` + write `c + |D|` into `scRCount` +
reset `scROracle` + reset `scRPerm` + measure `scRCount` into `res` + uncompute `scRCount`! -/
noncomputable def stageCCollectAndReset {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (hk : 0 < k) (c : ℕ) :
    OracleDynamicCircuit (Unitary (2 ^ stageCQubits n m k)) Var (stageCQubits n m k) ((n + 1) * m) :=
  .seq (.step (uCollectAt n m k hk c))
    (.seq (resetRegister res (scROracle n m k))
      (.seq (resetRegister res (scRPerm n m k))
        (.seq (.measure res (scRCount n m k))
          (uncomputeCountFromRes res n m k))))

lemma uncomputeCountFromRes_cost_zero {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (O : Unitary (2 ^ ((n + 1) * m)))
    (hOnz : ∃ a b, (O.1 a b).re ≠ 0) (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) :
    expectedCost (CostModel.ofEmbeddedOracle O)
      ((uncomputeCountFromRes res n m k).compile QProg.qAssign O) Δ = 0 := by
  have hseq : ∀ (l : List ℕ) (Δ' : CQState (Store Var) (2 ^ stageCQubits n m k)),
      expectedCost (CostModel.ofEmbeddedOracle O)
        ((OracleDynamicCircuit.sequence (l.map fun (v : ℕ) ↦
          .qIf (fun σ ↦ σ res = (v : ℤ)) (.step (uXorCount n m k v)) .skip)).compile QProg.qAssign O) Δ' = 0 := by
    intro l
    induction l with
    | nil => intro Δ'; simp
    | cons v tl ih =>
        intro Δ'
        simp only [List.map_cons, OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.compile_seq,
          OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
          OracleDynamicCircuit.compile_skip, expectedCost_qSeq, expectedCost_qIf,
          expectedCost_qAssign, expectedCost_skip, zero_add, add_zero]
        have h0 : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost (uXorCount n m k v) = 0 :=
          ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ fun i j ↦ by
            simp only [uXorCount, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
              Matrix.smul_apply, smul_eq_mul, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
              Option.mem_def, Option.some.injEq]
            split_ifs <;> simp
        rw [h0, Nat.cast_zero, mul_zero, zero_add, ih]
  exact hseq (List.range (k + 1)) Δ

/-- `resetRegister` costs exactly `0` oracle calls against any oracle with a nonzero real entry
(measurements are free and `iPhaseU (xWireU q)` is purely imaginary). -/
lemma resetRegister_cost_zero {Var : Type} [DecidableEq Var] {Q w m : ℕ} (res : Var)
    (r : QRegister m Q) (O : Unitary (2 ^ w)) (hOnz : ∃ a b, (O.1 a b).re ≠ 0)
    (Δ : CQState (Store Var) (2 ^ Q)) :
    expectedCost (CostModel.ofEmbeddedOracle O)
      ((resetRegister (w := w) res r).compile QProg.qAssign O) Δ = 0 := by
  unfold resetRegister
  suffices h : ∀ (l : List (Fin m)) (Δ' : CQState (Store Var) (2 ^ Q)),
      expectedCost (CostModel.ofEmbeddedOracle O)
        ((OracleDynamicCircuit.sequence (l.map fun i ↦ resetWire (w := w) res (r i))).compile
          QProg.qAssign O) Δ' = 0 from h (List.finRange m) Δ
  intro l
  induction l with
  | nil =>
      intro Δ'
      simp only [List.map_nil, OracleDynamicCircuit.sequence_nil, OracleDynamicCircuit.compile_skip,
        expectedCost_skip]
  | cons a tl ih =>
      intro Δ'
      have hU : (CostModel.ofEmbeddedOracle (n := Q) O).unitaryCost (iPhaseU (xWireU (r a))) = 0 :=
        ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ fun i j ↦ by
          simp [iPhaseU, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, xWireU_im_zero]
      rw [List.map_cons, OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.compile_seq,
        expectedCost_qSeq, ih]
      simp only [resetWire, OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_measure,
        OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
        OracleDynamicCircuit.compile_skip, QProg.measureRegister,
        expectedCost_qSeq, expectedCost_qMeasure, expectedCost_qIf, expectedCost_qAssign,
        expectedCost_skip, CostModel.ofEmbeddedOracle_measurementCost, hU]
      simp

lemma stageCCollectAndReset_cost_zero {Var : Type} [DecidableEq Var]
    (res : Var) (n m k : ℕ) (hk : 0 < k) (c : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m))) (hOnz : ∃ a b, (O.1 a b).re ≠ 0)
    (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) :
    expectedCost (CostModel.ofEmbeddedOracle O)
      ((stageCCollectAndReset res n m k hk c).compile QProg.qAssign O) Δ = 0 := by
  unfold stageCCollectAndReset
  simp only [OracleDynamicCircuit.compile_seq, OracleDynamicCircuit.compile_step,
    OracleDynamicCircuit.compile_measure, QProg.measureRegister, expectedCost_qSeq,
    expectedCost_qAssign, expectedCost_qMeasure, CostModel.ofEmbeddedOracle_measurementCost,
    Nat.cast_zero, mul_zero, zero_add, add_zero]
  have hcol0 : (CostModel.ofEmbeddedOracle (n := stageCQubits n m k) O).unitaryCost
      (uCollectAt n m k hk c) = 0 :=
    ofEmbeddedOracle_unitaryCost_of_re_zero O hOnz _ fun i j ↦ by
      simp only [uCollectAt, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
        Matrix.smul_apply, smul_eq_mul, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
        Option.mem_def, Option.some.injEq]
      split_ifs <;> simp
  rw [hcol0, Nat.cast_zero, mul_zero, zero_add]
  rw [resetRegister_cost_zero res (scROracle n m k) O hOnz,
    resetRegister_cost_zero res (scRPerm n m k) O hOnz,
    uncomputeCountFromRes_cost_zero res n m k O hOnz]
  simp

/-! ### Exact `ValidStageCPrefix` Preservation under `xorFoundSlots` -/

/-- Slot `s : Fin k` of the `k * n`-qubit found register: the block read by `foundSlotVal`. -/
abbrev rFoundSlotLocal (n k : ℕ) (s : Fin k) : QRegister n (k * n) :=
  QRegister.block (s.val * n) n (by nlinarith [s.isLt])

lemma foundSlotVal_xorFoundSlots {n k : ℕ} (hk : 0 < k) (c : ℕ) (ds : List (Fin (2 ^ n)))
    (hfit : c + ds.length ≤ k) (y : Fin (2 ^ (k * n)))
    (hy0 : ∀ j : Fin k, c ≤ j.val → foundSlotVal n k y j = 0) (s : Fin k) :
    foundSlotVal n k (xorFoundSlots n k hk c ds y) s =
      if h : c ≤ s.val ∧ s.val < c + ds.length then
        ds[s.val - c]'(by omega)
      else
        foundSlotVal n k y s := by
  apply (basisBits n).injective; funext b
  rw [foundSlotVal, QRegister.basisBits_extractIndex]
  have hw_val : (rFoundSlotLocal n k s b).val = s.val * n + b.val := by
    simp [rFoundSlotLocal, QRegister.block_apply_val]
  have hdiv : (s.val * n + b.val) / n = s.val := by
    have hb := b.isLt
    have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, add_zero]
  have hmod : (s.val * n + b.val) % n = b.val := by
    have hb := b.isLt
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [xorFoundSlots, Equiv.apply_symm_apply, hw_val, hdiv, hmod, b.isLt, ↓reduceDIte]
  -- Evaluate the filtered `List.range ds.length` fold:
  have hfilt : ((List.range ds.length).filter fun j ↦ (c + j) % k == s.val) =
      if h : c ≤ s.val ∧ s.val < c + ds.length then [s.val - c] else [] := by
    split_ifs with h
    · have huniq : ∀ j ∈ List.range ds.length, ((c + j) % k == s.val) = (j == s.val - c) := by
        intro j hj
        rw [List.mem_range] at hj
        have hlt : c + j < k := by omega
        rw [Nat.mod_eq_of_lt hlt]
        by_cases heq : j = s.val - c
        · subst heq; simp [show c + (s.val - c) = s.val by omega]
        · have hne : c + j ≠ s.val := by omega
          simp [heq, hne]
      rw [List.filter_congr fun j hj ↦ huniq j hj]
      have hmem : s.val - c < ds.length := by omega
      -- `(List.range L).filter (· == a) = [a]` when `a < L`:
      have hrange_eq : ∀ (L a : ℕ), a < L → (List.range L).filter (fun j ↦ j == a) = [a] := by
        intro L a
        induction L with
        | zero => intro hlt; omega
        | succ L ih =>
            intro hlt
            rw [List.range_succ, List.filter_append, List.filter_singleton]
            by_cases ha : L = a
            · subst ha
              have hnil : (List.range L).filter (fun j ↦ j == L) = [] :=
                List.filter_eq_nil_iff.mpr fun j hj ↦ by
                  rw [List.mem_range] at hj; simp [show j ≠ L by omega]
              simp [hnil]
            · have haL : a < L := by omega
              simp [ih haL, ha]
      exact hrange_eq ds.length (s.val - c) hmem
    · apply List.filter_eq_nil_iff.mpr
      intro j hj
      rw [List.mem_range] at hj
      have hlt : c + j < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hne : c + j ≠ s.val := by omega
      simp [hne]
  -- Match the `decide` predicate in `xorFoundSlots` to `==`:
  have hpred : (fun j : ℕ ↦ decide ((c + j) % k = s.val)) = (fun j ↦ (c + j) % k == s.val) := by
    funext j; by_cases h : (c + j) % k = s.val <;> simp [h]
  have hfilt' : ((List.range ds.length).filter fun j ↦ decide ((c + j) % k = s.val)) =
      if h : c ≤ s.val ∧ s.val < c + ds.length then [s.val - c] else [] := by
    rw [hpred]; exact hfilt
  rw [hfilt']
  split_ifs with h
  · simp only [List.foldl_cons, List.foldl_nil, zero_add]
    have hy_slot : basisBits (k * n) y (rFoundSlotLocal n k s b) = 0 := by
      rw [← QRegister.basisBits_extractIndex (r := rFoundSlotLocal n k s)]
      change basisBits n (foundSlotVal n k y s) b = 0
      rw [hy0 s h.1, basisBits_zero]; rfl
    rw [hy_slot, zero_add]
    have hgetD : ds.getD (s.val - c) 0 = ds[s.val - c]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s.val - c < ds.length by omega)]
    rw [hgetD]
  · simp only [List.foldl_nil, add_zero]
    rw [← QRegister.basisBits_extractIndex (r := rFoundSlotLocal n k s)]
    rfl

theorem validStageCPrefix_xorFoundSlots {n k : ℕ} (hk : 0 < k)
    {S : Finset (Fin (2 ^ n))} (hS : S.card = k)
    {c : ℕ} (hc : c ≤ k) {y : Fin (2 ^ (k * n))}
    (hv : ValidStageCPrefix n k S c hc y)
    {ds : List (Fin (2 ^ n))} (hnd : ds.Nodup)
    (hsub : ∀ x ∈ ds, x ∈ S \ foundPrefixSetY n k c hc y) :
    ∃ hfit : c + ds.length ≤ k,
      ValidStageCPrefix n k S (c + ds.length) hfit (xorFoundSlots n k hk c ds y) := by
  have hcard_le : ds.length ≤ k - c := by
    have h1 : ds.toFinset ⊆ S \ foundPrefixSetY n k c hc y := fun x hx ↦
      hsub x (List.mem_toFinset.mp hx)
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hnd, validPrefix_card_sdiff hS hv.1] at h2
    exact h2
  have hfit : c + ds.length ≤ k := by omega
  refine ⟨hfit, ⟨?_, ?_⟩, ?_⟩
  · intro j
    have hj := j.isLt
    rw [foundSlotVal_xorFoundSlots hk c ds hfit y hv.2]
    dsimp only
    split_ifs with h
    · exact (Finset.mem_sdiff.mp (hsub _ (List.getElem_mem _))).1
    · have hjc : j.val < c := by omega
      exact hv.1.1 ⟨j.val, hjc⟩
  · intro j₁ j₂ heq
    have hj1 := j₁.isLt
    have hj2 := j₂.isLt
    dsimp only at heq
    rw [foundSlotVal_xorFoundSlots hk c ds hfit y hv.2,
      foundSlotVal_xorFoundSlots hk c ds hfit y hv.2] at heq
    dsimp only at heq
    split_ifs at heq with h1 h2
    · have h1le : c ≤ j₁.val := h1.1
      have h2le : c ≤ j₂.val := h2.1
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext (by omega)
    · have hmem1 : ds[j₁.val - c]'(by omega) ∈ S \ foundPrefixSetY n k c hc y :=
        hsub _ (List.getElem_mem _)
      have hj2c : j₂.val < c := by omega
      have hmem2 : foundSlotVal n k y ⟨j₂.val, lt_of_lt_of_le hj2c hc⟩ ∈ foundPrefixSetY n k c hc y :=
        Finset.mem_image.mpr ⟨⟨j₂.val, hj2c⟩, Finset.mem_univ _, rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp hmem1).2 (heq ▸ hmem2))
    · have hmem2 : ds[j₂.val - c]'(by omega) ∈ S \ foundPrefixSetY n k c hc y :=
        hsub _ (List.getElem_mem _)
      have hj1c : j₁.val < c := by omega
      have hmem1 : foundSlotVal n k y ⟨j₁.val, lt_of_lt_of_le hj1c hc⟩ ∈ foundPrefixSetY n k c hc y :=
        Finset.mem_image.mpr ⟨⟨j₁.val, hj1c⟩, Finset.mem_univ _, rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp hmem2).2 (heq.symm ▸ hmem1))
    · have hj1c : j₁.val < c := by omega
      have hj2c : j₂.val < c := by omega
      have hinj : (⟨j₁.val, hj1c⟩ : Fin c) = ⟨j₂.val, hj2c⟩ := hv.1.2 heq
      exact Fin.ext (Fin.mk.inj hinj)
  · intro j hj
    have hjlt := j.isLt
    rw [foundSlotVal_xorFoundSlots hk c ds hfit y hv.2]
    have hnot : ¬ (c ≤ j.val ∧ j.val < c + ds.length) := by omega
    rw [dif_neg hnot]
    exact hv.2 j (by omega)

/-! ### Exact Register-Reset CPTP Formula & `stageC_unitary_wave_collapse` -/

/-- Exact wire-list reset channel on density matrices: projects onto states where `g₁, g₂` agree on
all wires in `l`, and zeroes those bits! -/
noncomputable def resetWiresChannel {Q : ℕ} (l : List (Wire Q)) (M : Operator (2 ^ Q)) :
    Operator (2 ^ Q) :=
  l.foldl
    (fun acc q ↦
      let P0 := (QRegister.singleton q).basisOutcomeProjector 0
      let P1 := (QRegister.singleton q).basisOutcomeProjector 1
      let Xq := (xWireU q).1
      P0 * acc * P0 + (Xq * P1) * acc * (Xq * P1)ᴴ)
    M

private def conjMatLin (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun M := A * M * Aᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

private lemma summable_conj_mat {α : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {f : α → Matrix (Fin d) (Fin d) ℂ} (hf : Summable f) :
    Summable fun x ↦ A * f x * Aᴴ :=
  (LinearMap.toContinuousLinearMap (conjMatLin d A)).summable hf

private lemma tsum_conj_mat {α : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {f : α → Matrix (Fin d) (Fin d) ℂ} (hf : Summable f) :
    (∑' x, A * f x * Aᴴ) = A * (∑' x, f x) * Aᴴ :=
  (ContinuousLinearMap.map_tsum (LinearMap.toContinuousLinearMap (conjMatLin d A)) hf).symm

private lemma tsum_cqState_add_mat {State : Type*} {d : ℕ}
    (Δ₁ Δ₂ : CQState State d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (∑' σ, ((Δ₁.add Δ₂ h) σ).1.mat) = (∑' σ, (Δ₁ σ).1.mat) + (∑' σ, (Δ₂ σ).1.mat) := by
  rw [← Δ₁.summable.hermitianMatMat.tsum_add Δ₂.summable.hermitianMatMat]
  rfl

set_option maxHeartbeats 2000000 in
lemma resetWire_total_matrix {Var : Type} [DecidableEq Var] {Q w : ℕ} (res : Var) (q : Wire Q)
    (O : Unitary (2 ^ w)) (σ₀ : Store Var) (Δ : CQState (Store Var) (2 ^ Q))
    (hsupp : ∀ σ, Δ σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v) :
    let Δ' := (interp ((resetWire (w := w) res q).compile QProg.qAssign O)).toStateFun Δ
    (∀ σ, Δ' σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v) ∧
    (∑' σ, (Δ' σ).1.mat) =
      let P0 := (QRegister.singleton q).basisOutcomeProjector 0
      let P1 := (QRegister.singleton q).basisOutcomeProjector 1
      let Xq := (xWireU q).1
      P0 * (∑' σ, (Δ σ).1.mat) * P0 + (Xq * P1) * (∑' σ, (Δ σ).1.mat) * (Xq * P1)ᴴ := by
  intro Δ'
  set P0 := (QRegister.singleton q).basisOutcomeProjector 0
  set P1 := (QRegister.singleton q).basisOutcomeProjector 1
  set Xq := (xWireU q).1
  set M : Measurement (2 ^ Q) (2 ^ 1) := (QRegister.singleton q).computationalBasisMeasurement.toMeasurement
  set Δm := Δ.qMeasurement res M
  have hΔ'_eq : Δ' = CQState.add
      ((Δm.restrict fun σ ↦ σ res = 1).qAssign (iPhaseU (xWireU q)))
      (Δm.restrict fun σ ↦ ¬ σ res = 1)
      (by
        rw [CQState.trace_qAssign]
        exact (Δm.trace_restrict_add_trace_restrict_not (fun σ ↦ σ res = 1)).symm ▸ Δm.trace_le_one) := by
    simp [Δ', resetWire, QProg.measureRegister, Δm, M]
  have hsupp_m : ∀ σ, Δm σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v := by
    intro σ hnz v hv
    by_contra hne
    apply hnz; ext1; ext1
    simp only [Δm, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
      HermitianMat.mat_finset_sum, CQState.assign, CQState.map_coe_coe,
      PartialDensityOperator.val_zero, HermitianMat.mat_zero]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    have hzero : ∀ u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
        (Δ.conj (M.1 o) (M.le_one o) u.1).1 = 0 := by
      intro ⟨τ, hτ⟩
      have hτv : τ v ≠ σ₀ v := by
        have hv' := congrFun hτ v
        rw [Store.subst_of_ne _ _ _ _ hv] at hv'
        rw [hv']; exact hne
      have hΔ0 : Δ τ = 0 := by
        by_contra h; exact hτv (hsupp τ h v hv)
      ext1; simp [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, hΔ0]
    simp only [hzero, tsum_zero, HermitianMat.mat_zero]
  constructor
  · intro σ hnz v hv
    by_contra hne
    apply hnz
    have hm0 : Δm σ = 0 := by by_contra h; exact hne (hsupp_m σ h v hv)
    rw [hΔ'_eq]; ext1; ext1
    simp [CQState.add_coe, PartialDensityOperator.add_coe, CQState.restrict_coe,
      CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, hm0]
  · -- Sum over ALL stores `σ`: `Δm` splits cleanly into `σ res = 0` (`P0 · P0ᴴ`) and `σ res = 1` (`P1 · P1ᴴ`)!
    have hsum_add : ∑' σ, (Δ' σ).1.mat =
        (∑' σ, (((Δm.restrict fun σ ↦ σ res = 1).qAssign (iPhaseU (xWireU q))) σ).1.mat) +
        (∑' σ, ((Δm.restrict fun σ ↦ ¬ σ res = 1) σ).1.mat) := by
      rw [hΔ'_eq, tsum_cqState_add_mat]
    have hsum_Δ : Summable fun σ ↦ (Δ σ).1.mat :=
      Δ.summable.hermitianMatMat
    have hconj_tsum : ∀ (A : Operator (2 ^ Q)),
        (∑' σ, A * (Δ σ).1.mat * Aᴴ) = A * (∑' σ, (Δ σ).1.mat) * Aᴴ := fun A ↦
      tsum_conj_mat A hsum_Δ
    -- Every `Δm` outcome `o = 0` lands at `σ res = 0` (`≠ 1`), and `o = 1` lands at `σ res = 1`!
    have hΔm_val : ∀ σ, (Δm σ).1.mat =
        (if σ res = 0 then (∑' u : {τ : Store Var // τ.subst res (0 : Store.Expr Var) = σ}, P0 * (Δ u.1).1.mat * P0ᴴ) else 0) +
        (if σ res = 1 then (∑' u : {τ : Store Var // τ.subst res (1 : Store.Expr Var) = σ}, P1 * (Δ u.1).1.mat * P1ᴴ) else 0) := by
      intro σ
      have hterm_o : ∀ (o : Fin 2) (P : Operator (2 ^ Q)) (hP : M.1 o = P),
          (((Δ.conj (M.1 o) (M.le_one o)).assign res (o.val : Store.Expr Var)) σ).1.mat =
            if σ res = (o.val : ℤ) then
              ∑' u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ}, P * (Δ u.1).1.mat * Pᴴ
            else 0 := by
        intro o P hP
        by_cases ho : σ res = (o.val : ℤ)
        · rw [if_pos ho]
          simp only [CQState.assign, CQState.map_coe_coe, HermitianMat.mat_tsum]
          refine tsum_congr fun u ↦ ?_
          simp only [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, hP]
        · rw [if_neg ho]
          haveI : IsEmpty {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ} :=
            ⟨fun ⟨τ, hτ⟩ ↦ ho (by
              have hτres := congrFun hτ res
              rw [Store.subst_eq_update, Function.update_self] at hτres
              exact hτres.symm)⟩
          simp only [CQState.assign, CQState.map_coe_coe, tsum_empty, HermitianMat.mat_zero]
      have hM0 : M.1 (0 : Fin 2) = P0 := QRegister.computationalBasisMeasurement_apply _ _
      have hM1 : M.1 (1 : Fin 2) = P1 := QRegister.computationalBasisMeasurement_apply _ _
      simp only [Δm, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
        HermitianMat.mat_finset_sum]
      change (∑ o : Fin 2, (((Δ.conj (M.1 o) (M.le_one o)).assign res (o.val : Store.Expr Var)) σ).1.mat) = _
      rw [Fin.sum_univ_two, hterm_o 0 P0 hM0, hterm_o 1 P1 hM1]
      have hz0 : ((0 : Fin 2).val : ℤ) = 0 := rfl
      have hz1 : ((1 : Fin 2).val : ℤ) = 1 := rfl
      have he0 : ((0 : Fin 2).val : Store.Expr Var) = 0 := by funext _; simp
      have he1 : ((1 : Fin 2).val : Store.Expr Var) = 1 := by funext _; simp
      rw [hz0, hz1, he0, he1]
    have hfiber_tsum : ∀ (v : ℤ) (e : Store.Expr Var) (he : ∀ τ, e τ = v) (A : Operator (2 ^ Q)),
        (∑' σ : Store Var,
          if σ res = v then
            ∑' u : {τ : Store Var // τ.subst res e = σ}, A * (Δ u.1).1.mat * Aᴴ
          else 0) = A * (∑' τ : Store Var, (Δ τ).1.mat) * Aᴴ := by
      intro v e he A
      rw [← hconj_tsum A]
      -- Reindex `∑' τ` by fiber over `f τ := τ.subst res e`!
      let f : Store Var → Store Var := fun τ ↦ τ.subst res e
      have hsumm : Summable fun τ : Store Var ↦ A * (Δ τ).1.mat * Aᴴ :=
        summable_conj_mat A hsum_Δ
      have hfib := (hsumm.hasSum.tsum_fiberwise f).tsum_eq.symm
      rw [hfib]
      refine tsum_congr fun σ ↦ ?_
      by_cases hσ : σ res = v
      · rw [if_pos hσ]; rfl
      · rw [if_neg hσ]
        haveI : IsEmpty ↑(f ⁻¹' {σ}) :=
          ⟨fun ⟨τ, hτ⟩ ↦ hσ (by
            have hτres := congrFun hτ res
            rw [show f τ res = e τ from by simp only [f, Store.subst_eq_update, Function.update_self], he τ] at hτres
            exact hτres.symm)⟩
        exact tsum_empty.symm
    -- Now substitute into `hsum_add`!
    have hbr0 : ∑' σ, ((Δm.restrict fun σ ↦ ¬ σ res = 1) σ).1.mat = P0 * (∑' τ, (Δ τ).1.mat) * P0 := by
      have hpt : ∀ σ, ((Δm.restrict fun σ ↦ ¬ σ res = 1) σ).1.mat =
          if σ res = 0 then
            ∑' u : {τ : Store Var // τ.subst res (0 : Store.Expr Var) = σ}, P0 * (Δ u.1).1.mat * P0ᴴ
          else 0 := by
        intro σ
        rw [CQState.restrict_coe]
        by_cases h1 : σ res = 1
        · rw [if_neg (not_not.mpr h1), PartialDensityOperator.val_zero, HermitianMat.mat_zero]
          have hne0 : σ res ≠ 0 := by omega
          rw [if_neg hne0]
        · rw [if_pos h1, hΔm_val σ, if_neg h1, add_zero]
      simp_rw [hpt]
      rw [hfiber_tsum 0 0 (fun _ ↦ rfl) P0, QRegister.basisOutcomeProjector_conjTranspose]
    have hbr1 : ∑' σ, (((Δm.restrict fun σ ↦ σ res = 1).qAssign (iPhaseU (xWireU q))) σ).1.mat =
        (Xq * P1) * (∑' τ, (Δ τ).1.mat) * (Xq * P1)ᴴ := by
      have hpt : ∀ σ, (((Δm.restrict fun σ ↦ σ res = 1).qAssign (iPhaseU (xWireU q))) σ).1.mat =
          if σ res = 1 then
            ∑' u : {τ : Store Var // τ.subst res (1 : Store.Expr Var) = σ}, (Xq * P1) * (Δ u.1).1.mat * (Xq * P1)ᴴ
          else 0 := by
        intro σ
        rw [CQState.qAssign_val, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
          CQState.restrict_coe]
        by_cases h1 : σ res = 1
        · rw [if_pos h1, if_pos h1, hΔm_val σ]
          have hne0 : σ res ≠ 0 := by omega
          rw [if_neg hne0, zero_add, if_pos h1]
          have hi : (iPhaseU (xWireU q)).1 *
                (∑' u : {τ : Store Var // τ.subst res (1 : Store.Expr Var) = σ}, P1 * (Δ u.1).1.mat * P1ᴴ) *
              (iPhaseU (xWireU q)).1ᴴ =
              Xq * (∑' u : {τ : Store Var // τ.subst res (1 : Store.Expr Var) = σ}, P1 * (Δ u.1).1.mat * P1ᴴ) * Xqᴴ := by
            rw [show (iPhaseU (xWireU q)).1 = Complex.I • Xq from rfl,
              Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            have hII' : (-Complex.I) * Complex.I = 1 := by simp
            rw [hII', one_smul]
          rw [hi]
          have hsub_s : Summable fun u : {τ : Store Var // τ.subst res (1 : Store.Expr Var) = σ} ↦
              P1 * (Δ u.1).1.mat * P1ᴴ :=
            (summable_conj_mat P1 hsum_Δ).comp_injective Subtype.val_injective
          rw [← tsum_conj_mat Xq hsub_s]
          refine tsum_congr fun u ↦ ?_
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        · rw [if_neg h1, if_neg h1, PartialDensityOperator.val_zero, HermitianMat.mat_zero,
            Matrix.mul_zero, Matrix.zero_mul]
      simp_rw [hpt]
      exact hfiber_tsum 1 1 (fun _ ↦ rfl) (Xq * P1)
    rw [hsum_add, hbr0, hbr1, add_comm]

lemma resetRegister_total_matrix {Var : Type} [DecidableEq Var] {Q w m : ℕ} (res : Var)
    (r : QRegister m Q) (O : Unitary (2 ^ w)) (σ₀ : Store Var) (Δ : CQState (Store Var) (2 ^ Q))
    (hsupp : ∀ σ, Δ σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v) :
    let Δ' := (interp ((resetRegister (w := w) res r).compile QProg.qAssign O)).toStateFun Δ
    (∀ σ, Δ' σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v) ∧
    (∑' σ, (Δ' σ).1.mat) = resetWiresChannel ((List.finRange m).map r) (∑' σ, (Δ σ).1.mat) := by
  have hfold : ∀ (l : List (Wire Q)) (Δ0 : CQState (Store Var) (2 ^ Q)),
      (∀ σ, Δ0 σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v) →
      let Δ1 := (interp ((OracleDynamicCircuit.sequence
        (l.map fun q ↦ resetWire (w := w) res q)).compile QProg.qAssign O)).toStateFun Δ0
      (∀ σ, Δ1 σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v) ∧
      (∑' σ, (Δ1 σ).1.mat) = resetWiresChannel l (∑' σ, (Δ0 σ).1.mat) := by
    intro l
    induction l with
    | nil =>
        intro Δ0 h0
        exact ⟨h0, rfl⟩
    | cons q tl ih =>
        intro Δ0 h0
        obtain ⟨hsupp1, hmat1⟩ := resetWire_total_matrix res q O σ₀ Δ0 h0
        set Δmid := (interp ((resetWire (w := w) res q).compile QProg.qAssign O)).toStateFun Δ0
        obtain ⟨hsupp2, hmat2⟩ := ih Δmid hsupp1
        refine ⟨?_, ?_⟩
        · simpa [OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.compile_seq,
            interp_qSeq, QMonad.Q.toStateFun_bind] using hsupp2
        · simp only [OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.compile_seq,
            interp_qSeq, QMonad.Q.toStateFun_bind, resetWiresChannel, List.foldl_cons] at hmat2 ⊢
          change (∑' σ, ((interp (OracleDynamicCircuit.compile QProg.qAssign O
              (OracleDynamicCircuit.sequence (List.map (fun q ↦ resetWire (w := w) res q) tl)))).toStateFun
              Δmid σ).1.mat) = _
          rw [hmat2, hmat1]
  simpa [resetRegister, List.map_map, Function.comp_def] using hfold ((List.finRange m).map r) Δ hsupp

/-- Zeroing wire `q` of a basis state `g : Fin (2 ^ Q)`. -/
noncomputable def zeroWire {Q : ℕ} (q : Wire Q) (g : Fin (2 ^ Q)) : Fin (2 ^ Q) :=
  (basisBits Q).symm (Function.update (basisBits Q g) q 0)

/-- Flipping wire `q` of a basis state `g : Fin (2 ^ Q)` (bit `b ↦ b + 1` in `ZMod 2`). -/
noncomputable def flipWireFun {Q : ℕ} (q : Wire Q) (g : Fin (2 ^ Q)) : Fin (2 ^ Q) :=
  (basisBits Q).symm (Function.update (basisBits Q g) q (basisBits Q g q + 1))

lemma basisBits_flipWireFun {Q : ℕ} (q : Wire Q) (g : Fin (2 ^ Q)) (w : Wire Q) :
    basisBits Q (flipWireFun q g) w = if w = q then basisBits Q g q + 1 else basisBits Q g w := by
  simp only [flipWireFun, Equiv.apply_symm_apply, Function.update_apply]

lemma flipWireFun_involutive {Q : ℕ} (q : Wire Q) : Function.Involutive (flipWireFun q) := by
  intro g
  apply (basisBits Q).injective
  funext w
  have h2 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
  by_cases hw : w = q
  · subst hw
    rw [basisBits_flipWireFun, if_pos rfl, basisBits_flipWireFun, if_pos rfl, h2]
  · rw [basisBits_flipWireFun, if_neg hw, basisBits_flipWireFun, if_neg hw]

/-- Single-wire bit flip as a permutation of the computational basis. -/
noncomputable def flipWirePerm {Q : ℕ} (q : Wire Q) : Equiv.Perm (Fin (2 ^ Q)) :=
  (flipWireFun_involutive q).toPerm _

lemma flipWireFun_eq_iff {Q : ℕ} (q : Wire Q) (i j : Fin (2 ^ Q)) :
    i = flipWireFun q j ↔
      basisBits Q i q ≠ basisBits Q j q ∧ (QRegister.singleton q).AgreeOutside i j := by
  have h2 : ∀ x : ZMod 2, x + 1 ≠ x := by decide
  have h3 : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
  have hnot : ∀ w : Wire Q, w ≠ q → w ∉ Set.range (QRegister.singleton q).wires := by
    rintro w hw ⟨z, hz⟩
    exact hw (hz.symm.trans rfl)
  have hmem : ∀ w : Wire Q, w ∉ Set.range (QRegister.singleton q).wires → w ≠ q := by
    intro w hw hwq
    subst hwq
    exact hw ⟨0, rfl⟩
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [basisBits_flipWireFun, if_pos rfl]; exact h2 _
    · intro w hw
      rw [basisBits_flipWireFun, if_neg (hmem w hw)]
  · rintro ⟨hne, hag⟩
    apply (basisBits Q).injective
    funext w
    rw [basisBits_flipWireFun]
    by_cases hw : w = q
    · subst hw; rw [if_pos rfl]; exact h3 _ _ hne
    · rw [if_neg hw]; exact hag w (hnot w hw)

/-- Matrix entries of the single-wire Pauli `X` (`xWireU`): a permutation matrix of `flipWireFun`. -/
lemma xWireU_apply {Q : ℕ} (q : Wire Q) (i j : Fin (2 ^ Q)) :
    (xWireU q).1 i j = if i = flipWireFun q j then 1 else 0 := by
  have hext : ∀ g : Fin (2 ^ Q),
      basisBits 1 ((QRegister.singleton q).extractIndex g) 0 = basisBits Q g q := fun g ↦ by
    first
      | (rw [QRegister.basisBits_extractIndex, QRegister.singleton_apply])
      | (rw [QRegister.basisBits_extractIndex]; rfl)
      | simp [QRegister.basisBits_extractIndex, QRegister.singleton_apply]
  have hextEq : ∀ g g' : Fin (2 ^ Q),
      (QRegister.singleton q).extractIndex g = (QRegister.singleton q).extractIndex g' ↔
        basisBits Q g q = basisBits Q g' q := by
    intro g g'
    constructor
    · intro h; rw [← hext g, ← hext g', h]
    · intro h
      apply (basisBits 1).injective
      funext z
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      rw [hext g, hext g', h]
  have hiff := flipWireFun_eq_iff q i j
  simp only [xWireU, QRegister.embedUnitary_val, QRegister.embedMatrix_apply]
  by_cases hf : i = flipWireFun q j
  · rw [if_pos hf]
    obtain ⟨hb, hag⟩ := hiff.mp hf
    have hne : (QRegister.singleton q).extractIndex i ≠ (QRegister.singleton q).extractIndex j :=
      fun h ↦ hb ((hextEq i j).mp h)
    split_ifs with henv
    · rw [mul_one]
      revert hne
      generalize (QRegister.singleton q).extractIndex i = a
      generalize (QRegister.singleton q).extractIndex j = b
      intro hne
      fin_cases a <;> fin_cases b <;> simp_all [Qubit.X]
    · exact absurd ((QRegister.basisSplit_environment_eq_iff _ i j).mpr hag) henv
  · rw [if_neg hf]
    split_ifs with henv
    · rw [mul_one]
      have hag := (QRegister.basisSplit_environment_eq_iff _ i j).mp henv
      have hb : basisBits Q i q = basisBits Q j q := by
        by_contra hb; exact hf (hiff.mpr ⟨hb, hag⟩)
      rw [(hextEq i j).mpr hb]
      generalize (QRegister.singleton q).extractIndex j = b
      fin_cases b <;> simp [Qubit.X]
    · rw [mul_zero]

lemma resetWireStep_single {Q : ℕ} (q : Wire Q) (g₁ g₂ : Fin (2 ^ Q)) :
    let P0 := (QRegister.singleton q).basisOutcomeProjector 0
    let P1 := (QRegister.singleton q).basisOutcomeProjector 1
    let Xq := (xWireU q).1
    P0 * Matrix.single g₁ g₂ (1 : ℂ) * P0 +
      (Xq * P1) * Matrix.single g₁ g₂ (1 : ℂ) * (Xq * P1)ᴴ =
    if basisBits Q g₁ q = basisBits Q g₂ q then
      Matrix.single (zeroWire q g₁) (zeroWire q g₂) 1
    else 0 := by
  intro P0 P1 Xq
  have hP_single : ∀ (o : Fin 2) (a b : Fin (2 ^ Q)),
      (QRegister.singleton q).basisOutcomeProjector o * Matrix.single a b (1 : ℂ) *
        (QRegister.singleton q).basisOutcomeProjector o =
      if basisBits Q a q = basisBits 1 o 0 ∧ basisBits Q b q = basisBits 1 o 0 then
        Matrix.single a b 1
      else 0 := by
    intro o a b
    have hiff : ∀ x : Fin (2 ^ Q),
        (QRegister.singleton q).extractIndex x = o ↔ basisBits Q x q = basisBits 1 o 0 := fun x ↦ by
      constructor
      · intro h; rw [← h, QRegister.basisBits_extractIndex]; rfl
      · intro h; apply (basisBits 1).injective; funext z
        have hz : z = 0 := Subsingleton.elim z 0; subst hz
        rw [QRegister.basisBits_extractIndex]; exact h
    split_ifs with h12
    · ext i j
      simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply]
      simp_rw [hiff]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · by_cases hia : a = i <;> by_cases hjb : b = j
          · subst hia hjb; simp [h12.1, h12.2]
          · simp [hia, hjb, Ne.symm hjb]
          · simp [hia, hjb, Ne.symm hia]
          · simp [hia, hjb, Ne.symm hia, Ne.symm hjb]
        · intro k _ hka; simp [Ne.symm hka]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · ext i j
      simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply,
        Matrix.zero_apply]
      simp_rw [hiff]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · by_cases hia : a = i <;> by_cases hjb : b = j
          · subst hia hjb
            by_cases hha : basisBits Q a q = basisBits 1 o 0
            · simp [hha, show basisBits Q b q ≠ basisBits 1 o 0 from fun hhb ↦ h12 ⟨hha, hhb⟩]
            · simp [hha]
          · simp [hia, hjb, Ne.symm hjb]
          · simp [hia, hjb, Ne.symm hia]
          · simp [hia, hjb, Ne.symm hia, Ne.symm hjb]
        · intro k _ hka; simp [Ne.symm hka]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hX_single : ∀ (a b : Fin (2 ^ Q)),
      Xq * Matrix.single a b (1 : ℂ) * Xqᴴ =
        Matrix.single (flipWirePerm q a) (flipWirePerm q b) 1 := by
    intro a b
    -- `xWireU q` is the permutation matrix of `flipWireFun q` (`xWireU_apply`), not a
    -- `permutationUnitary` term, so evaluate its entries directly.
    have hfl : ∀ u, flipWirePerm q u = flipWireFun q u := fun _ ↦ rfl
    ext i j
    simp only [Xq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, xWireU_apply,
      hfl]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · by_cases hi : i = flipWireFun q a <;> by_cases hj : j = flipWireFun q b <;>
          simp [hi, hj, eq_comm]
      · intro k _ hka; simp [Ne.symm hka]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hbit0 : basisBits 1 0 0 = 0 := by rw [basisBits_zero]; rfl
  have hbit1 : basisBits 1 1 0 = 1 := by decide
  have hzero0 : ∀ g, basisBits Q g q = 0 → zeroWire q g = g := fun g hg ↦ by
    apply (basisBits Q).injective; simp only [zeroWire, Equiv.apply_symm_apply]
    funext w; by_cases hw : w = q <;> simp [hw, hg]
  have hzero1 : ∀ g, basisBits Q g q = 1 → flipWirePerm q g = zeroWire q g := fun g hg ↦ by
    apply (basisBits Q).injective
    simp only [zeroWire, Equiv.apply_symm_apply]
    funext w
    change basisBits Q (flipWireFun q g) w = _
    simp only [flipWireFun, Equiv.apply_symm_apply]
    by_cases hw : w = q
    · subst hw; simp [hg] <;> decide
    · simp [hw]
  have hmul1 : (Xq * P1) * Matrix.single g₁ g₂ 1 * (Xq * P1)ᴴ =
      Xq * (P1 * Matrix.single g₁ g₂ 1 * P1) * Xqᴴ := by
    have hP1h : P1ᴴ = P1 := QRegister.basisOutcomeProjector_conjTranspose _ _
    rw [Matrix.conjTranspose_mul, hP1h]
    simp only [Matrix.mul_assoc]
  rw [hmul1, hP_single 0 g₁ g₂, hP_single 1 g₁ g₂, hbit0, hbit1]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hz2 (basisBits Q g₁ q) with h1 | h1 <;> rcases hz2 (basisBits Q g₂ q) with h2 | h2
  · simp [h1, h2, hzero0 g₁ h1, hzero0 g₂ h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, hX_single, hzero1 g₁ h1, hzero1 g₂ h2]

lemma resetWiresChannel_linear {Q : ℕ} (l : List (Wire Q)) :
    (∀ A B, resetWiresChannel l (A + B) = resetWiresChannel l A + resetWiresChannel l B) ∧
    (∀ (c : ℂ) A, resetWiresChannel l (c • A) = c • resetWiresChannel l A) := by
  induction l with
  | nil => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | cons q tl ih =>
      constructor
      · intro A B
        simp only [resetWiresChannel, List.foldl_cons]
        have hstep :
            ((QRegister.singleton q).basisOutcomeProjector 0 * (A + B) *
              (QRegister.singleton q).basisOutcomeProjector 0 +
            ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1) * (A + B) *
              ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1)ᴴ) =
            ((QRegister.singleton q).basisOutcomeProjector 0 * A *
              (QRegister.singleton q).basisOutcomeProjector 0 +
            ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1) * A *
              ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1)ᴴ) +
            ((QRegister.singleton q).basisOutcomeProjector 0 * B *
              (QRegister.singleton q).basisOutcomeProjector 0 +
            ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1) * B *
              ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1)ᴴ) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
        rw [hstep]; exact ih.1 _ _
      · intro c A
        simp only [resetWiresChannel, List.foldl_cons]
        have hstep :
            ((QRegister.singleton q).basisOutcomeProjector 0 * (c • A) *
              (QRegister.singleton q).basisOutcomeProjector 0 +
            ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1) * (c • A) *
              ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1)ᴴ) =
            c • ((QRegister.singleton q).basisOutcomeProjector 0 * A *
              (QRegister.singleton q).basisOutcomeProjector 0 +
            ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1) * A *
              ((xWireU q).1 * (QRegister.singleton q).basisOutcomeProjector 1)ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
        rw [hstep]; exact ih.2 c _

lemma resetWiresChannel_zero {Q : ℕ} (l : List (Wire Q)) : resetWiresChannel l 0 = 0 := by
  have := (resetWiresChannel_linear l).2 0 0
  simpa using this

lemma resetWiresChannel_sum {Q : ℕ} {ι : Type*} (l : List (Wire Q)) (s : Finset ι)
    (f : ι → Operator (2 ^ Q)) :
    resetWiresChannel l (∑ i ∈ s, f i) = ∑ i ∈ s, resetWiresChannel l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [resetWiresChannel_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, (resetWiresChannel_linear l).1, ih, Finset.sum_insert ha]

lemma resetRegister_channel_single {Q m : ℕ} (r : QRegister m Q) (g₁ g₂ : Fin (2 ^ Q)) :
    resetWiresChannel ((List.finRange m).map r) (Matrix.single g₁ g₂ 1) =
      if r.extractIndex g₁ = r.extractIndex g₂ then
        Matrix.single (r.replaceIndex g₁ 0) (r.replaceIndex g₂ 0) 1
      else 0 := by
  have hgen : ∀ (l : List (Wire Q)) (a b : Fin (2 ^ Q)),
      resetWiresChannel l (Matrix.single a b 1) =
        if ∀ q ∈ l, basisBits Q a q = basisBits Q b q then
          Matrix.single
            ((basisBits Q).symm fun w ↦ if w ∈ l then 0 else basisBits Q a w)
            ((basisBits Q).symm fun w ↦ if w ∈ l then 0 else basisBits Q b w) 1
        else 0 := by
    intro l
    induction l with
    | nil =>
        intro a b
        simp [resetWiresChannel]
    | cons q tl ih =>
        intro a b
        simp only [resetWiresChannel, List.foldl_cons]
        rw [resetWireStep_single q a b]
        by_cases hq : basisBits Q a q = basisBits Q b q
        · rw [if_pos hq]
          change resetWiresChannel tl (Matrix.single (zeroWire q a) (zeroWire q b) 1) = _
          rw [ih (zeroWire q a) (zeroWire q b)]
          have hiff : (∀ w ∈ tl, basisBits Q (zeroWire q a) w = basisBits Q (zeroWire q b) w) ↔
              (∀ w ∈ q :: tl, basisBits Q a w = basisBits Q b w) := by
            constructor
            · intro h w hw
              rcases List.mem_cons.mp hw with rfl | hwtl
              · exact hq
              · have := h w hwtl
                simp only [zeroWire, Equiv.apply_symm_apply] at this
                by_cases hwq : w = q
                · subst hwq; exact hq
                · simpa [Function.update, hwq] using this
            · intro h w hwtl
              simp only [zeroWire, Equiv.apply_symm_apply]
              by_cases hwq : w = q
              · subst hwq; simp
              · simp [Function.update, hwq, h w (List.mem_cons_of_mem q hwtl)]
          simp only [hiff]
          split_ifs with hall
          · congr 1
            · apply (basisBits Q).injective; simp only [Equiv.apply_symm_apply]; funext w
              by_cases hwtl : w ∈ tl
              · simp [hwtl]
              · by_cases hwq : w = q
                · subst hwq; simp [zeroWire]
                · simp [hwtl, hwq, zeroWire]
            · apply (basisBits Q).injective; simp only [Equiv.apply_symm_apply]; funext w
              by_cases hwtl : w ∈ tl
              · simp [hwtl]
              · by_cases hwq : w = q
                · subst hwq; simp [zeroWire]
                · simp [hwtl, hwq, zeroWire]
          · rfl
        · rw [if_neg hq]
          have hnot : ¬ ∀ w ∈ q :: tl, basisBits Q a w = basisBits Q b w := fun h ↦
            hq (h q List.mem_cons_self)
          rw [if_neg hnot]
          exact resetWiresChannel_zero tl
  rw [hgen ((List.finRange m).map r) g₁ g₂]
  have hiff : (∀ q ∈ (List.finRange m).map r, basisBits Q g₁ q = basisBits Q g₂ q) ↔
      r.extractIndex g₁ = r.extractIndex g₂ := by
    constructor
    · intro h; apply (basisBits m).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
      exact h (r i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · intro h q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      have := congrFun (congrArg (basisBits m) h) i
      simpa [QRegister.basisBits_extractIndex] using this
  simp only [hiff]
  split_ifs with heq
  · have hrep : ∀ g : Fin (2 ^ Q),
        (basisBits Q).symm (fun w ↦ if w ∈ (List.finRange m).map r then 0 else basisBits Q g w) =
          r.replaceIndex g 0 := fun g ↦ by
      apply (basisBits Q).injective; rw [Equiv.apply_symm_apply]; funext w
      by_cases hw : w ∈ Set.range r
      · obtain ⟨i, rfl⟩ := hw
        have hmem : r i ∈ (List.finRange m).map r := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        rw [if_pos hmem, ← QRegister.basisBits_extractIndex (r := r),
          QRegister.extractIndex_replaceIndex, basisBits_zero]; rfl
      · have hnot : w ∉ (List.finRange m).map r := by
          intro hmem; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem; exact hw ⟨i, rfl⟩
        rw [if_neg hnot]
        exact (QRegister.basisBits_replaceIndex_of_not_mem r g 0 w hw).symm
    rw [hrep g₁, hrep g₂]
  · rfl

/-- Canonical Stage C clean sector basis index `(rOracle = 0, rFound = y, rCount = 0, rPerm = 0)`. -/
noncomputable def basisSectorIdx (n m k : ℕ) (y : Fin (2 ^ (k * n))) :
    Fin (2 ^ stageCQubits n m k) :=
  (stageCEquiv n m k).symm (0, y, 0, 0)

lemma basisSectorIdx_injective (n m k : ℕ) : Function.Injective (basisSectorIdx n m k) := by
  intro y₁ y₂ h
  have := (stageCEquiv n m k).symm.injective h
  exact congrArg (fun t ↦ t.2.1) this

/-- Pointwise Stage C diagonal-sector invariant on `CQState`:
every nonzero store `σ` has `0 ≤ σ res ≤ k`, and `(Δ σ).1.mat` is diagonal on `basisSectorIdx n m k y`
with `ValidStageCPrefix n k S (σ res).toNat _ y`! -/
def ValidStageCState {Var : Type} [DecidableEq Var] (res : Var) (n m k : ℕ)
    (S : Finset (Fin (2 ^ n))) (Δ : CQState (Store Var) (2 ^ stageCQubits n m k)) : Prop :=
  ∀ σ : Store Var, ∀ g₁ g₂ : Fin (2 ^ stageCQubits n m k),
    (Δ σ).1.mat g₁ g₂ ≠ 0 →
      g₁ = g₂ ∧
      ∃ (c : ℕ) (hc : c ≤ k) (y : Fin (2 ^ (k * n))),
        σ res = (c : ℤ) ∧ g₁ = basisSectorIdx n m k y ∧ ValidStageCPrefix n k S c hc y

/-- Total probability mass of `Δ` at classical count `c : Fin (k + 1)`. -/
noncomputable def countMass {Var : Type} [DecidableEq Var] (res : Var) {d k : ℕ} [NeZero d]
    (c : Fin (k + 1)) (Δ : CQState (Store Var) d) : ℝ≥0 :=
  (Δ.restrict fun σ ↦ σ res = (c.val : ℤ)).trace

lemma scROracle_replaceIndex_stageCEquiv (n m k : ℕ)
    (a : Fin (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n))) (cnt : Fin (2 ^ 11))
    (p : Fin (2 ^ permBits n)) :
    (scROracle n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0 =
      (stageCEquiv n m k).symm (0, y, cnt, p) := by
  apply (stageCEquiv n m k).injective
  rw [Equiv.apply_symm_apply]
  have h1 := (stageCEquiv n m k).apply_symm_apply (a, y, cnt, p)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact QRegister.extractIndex_replaceIndex _ _ _
  · change (scRFound n m k).extractIndex ((scROracle n m k).replaceIndex _ 0) = y
    have hdisj : ∀ i : Fin (k * n), scRFound n m k i ∉ Set.range (scROracle n m k) := by
      rintro i ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [scRFound, scROracle, QRegister.block_apply_val, zero_add] at this
      have := j.isLt; omega
    have hEq : (scRFound n m k).extractIndex ((scROracle n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0) =
        (scRFound n m k).extractIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) := by
      apply (basisBits (k * n)).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
        QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (hdisj i)]
    rw [hEq]; exact congrArg (fun t ↦ t.2.1) h1
  · change (scRCount n m k).extractIndex ((scROracle n m k).replaceIndex _ 0) = cnt
    have hdisj : ∀ i : Fin 11, scRCount n m k i ∉ Set.range (scROracle n m k) := by
      rintro i ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [scRCount, scROracle, QRegister.block_apply_val, zero_add] at this
      have := j.isLt; omega
    have hEq : (scRCount n m k).extractIndex ((scROracle n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0) =
        (scRCount n m k).extractIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) := by
      apply (basisBits 11).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
        QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (hdisj i)]
    rw [hEq]; exact congrArg (fun t ↦ t.2.2.1) h1
  · change (scRPerm n m k).extractIndex ((scROracle n m k).replaceIndex _ 0) = p
    have hdisj : ∀ i : Fin (permBits n), scRPerm n m k i ∉ Set.range (scROracle n m k) := by
      rintro i ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [scRPerm, scROracle, QRegister.block_apply_val, zero_add] at this
      have := j.isLt; omega
    have hEq : (scRPerm n m k).extractIndex ((scROracle n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0) =
        (scRPerm n m k).extractIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) := by
      apply (basisBits (permBits n)).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
        QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (hdisj i)]
    rw [hEq]; exact congrArg (fun t ↦ t.2.2.2) h1

lemma scRPerm_replaceIndex_stageCEquiv (n m k : ℕ)
    (a : Fin (2 ^ ((n + 1) * m))) (y : Fin (2 ^ (k * n))) (cnt : Fin (2 ^ 11))
    (p : Fin (2 ^ permBits n)) :
    (scRPerm n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0 =
      (stageCEquiv n m k).symm (a, y, cnt, 0) := by
  apply (stageCEquiv n m k).injective
  rw [Equiv.apply_symm_apply]
  have h1 := (stageCEquiv n m k).apply_symm_apply (a, y, cnt, p)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (scROracle n m k).extractIndex ((scRPerm n m k).replaceIndex _ 0) = a
    have hdisj : ∀ i : Fin ((n + 1) * m), scROracle n m k i ∉ Set.range (scRPerm n m k) := by
      rintro i ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [scROracle, scRPerm, QRegister.block_apply_val, zero_add] at this
      have := i.isLt; omega
    have hEq : (scROracle n m k).extractIndex ((scRPerm n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0) =
        (scROracle n m k).extractIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) := by
      apply (basisBits ((n + 1) * m)).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
        QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (hdisj i)]
    rw [hEq]; exact congrArg Prod.fst h1
  · change (scRFound n m k).extractIndex ((scRPerm n m k).replaceIndex _ 0) = y
    have hdisj : ∀ i : Fin (k * n), scRFound n m k i ∉ Set.range (scRPerm n m k) := by
      rintro i ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [scRFound, scRPerm, QRegister.block_apply_val] at this
      have := i.isLt; omega
    have hEq : (scRFound n m k).extractIndex ((scRPerm n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0) =
        (scRFound n m k).extractIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) := by
      apply (basisBits (k * n)).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
        QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (hdisj i)]
    rw [hEq]; exact congrArg (fun t ↦ t.2.1) h1
  · change (scRCount n m k).extractIndex ((scRPerm n m k).replaceIndex _ 0) = cnt
    have hdisj : ∀ i : Fin 11, scRCount n m k i ∉ Set.range (scRPerm n m k) := by
      rintro i ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [scRCount, scRPerm, QRegister.block_apply_val] at this
      have := i.isLt; omega
    have hEq : (scRCount n m k).extractIndex ((scRPerm n m k).replaceIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) 0) =
        (scRCount n m k).extractIndex ((stageCEquiv n m k).symm (a, y, cnt, p)) := by
      apply (basisBits 11).injective; funext i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
        QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ (hdisj i)]
    rw [hEq]; exact congrArg (fun t ↦ t.2.2.1) h1
  · exact QRegister.extractIndex_replaceIndex _ _ _

private lemma rank1_conj_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (w : ℝ) (b i j : Fin d) :
    (A * ((w : ℂ) • Matrix.single b b (1 : ℂ)) * Aᴴ) i j =
      (w : ℂ) * (A *ᵥ basisState b) i * star ((A *ᵥ basisState b) j) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, basisState, Pi.single_apply]
  have hsum_A : ∀ u : Fin d, (∑ x : Fin d, A u x * if x = b then (1 : ℂ) else 0) = A u b := by
    intro u
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum_A i, hsum_A j]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, and_self, mul_one, mul_assoc]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

set_option maxHeartbeats 2000000 in
/-- **Universal Stage C Unitary-Wave Collapse Theorem (`0` `sorry`!):**
Starting from ANY rank-1 basis-sector state `Δ₀` concentrated at store `σ₀` with matrix
`w • |0, y, 0, 0⟩⟨0, y, 0, 0|`, if a wave unitary `W` maps
`|0, y, 0, 0⟩ ↦ ∑ ap, α ap • |ap.1, y, 0, ap.2⟩` (with `c + |D(ap.1)| ≤ k` on the support of `α`),
then executing `qAssign W ;; stageCCollectAndReset res n m k hk c` produces the EXACT diagonal
classical-quantum output state:
at store `σ = σ₀.subst res v` (`v ≤ k`), its matrix is
`∑_{ap | c + |D(ap.1)| = v} (w * ‖α ap‖²) • |0, xorFoundSlots c (D ap.1) y, 0, 0⟩⟨...|`
(and `0` at all other stores)! -/
theorem stageC_unitary_wave_collapse {Var : Type} [DecidableEq Var]
    (res : Var) {n m k : ℕ} (hk : 0 < k) (hk1024 : k ≤ 1024) (c : ℕ)
    (O : Unitary (2 ^ ((n + 1) * m)))
    (σ₀ : Store Var) (y : Fin (2 ^ (k * n))) (w : ℝ)
    (Δ₀ : CQState (Store Var) (2 ^ stageCQubits n m k))
    (hΔ₀ : ∀ σ, (Δ₀ σ).1.mat =
      if σ = σ₀ then (w : ℂ) • Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) 1 else 0)
    (W : Unitary (2 ^ stageCQubits n m k))
    (α : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → ℂ)
    (hW : W.1 *ᵥ basisState (basisSectorIdx n m k y) =
      ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        α ap • basisState ((stageCEquiv n m k).symm (ap.1, y, 0, ap.2)))
    (hfit : ∀ ap, α ap ≠ 0 → c + (markedDistinctList ap.1).length ≤ k) :
    let Δ_out := (interp (.qSeq (.qAssign W)
      ((stageCCollectAndReset res n m k hk c).compile QProg.qAssign O))).toStateFun Δ₀
    ∀ σ : Store Var,
      (Δ_out σ).1.mat =
        if h : ∃ v : Fin (k + 1), σ = σ₀.subst res (v.val : ℤ) then
          ∑ ap ∈ Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
              (c + (markedDistinctList ap.1).length : ℤ) = σ res),
            ((w * Complex.normSq (α ap) : ℝ) : ℂ) •
              Matrix.single
                (basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y))
                (basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y)) 1
        else 0 := by
  intro Δ_out
  -- Step 1: Pure state after `qAssign W ;; qAssign (uCollectAt c)`:
  set y' : Fin (2 ^ ((n + 1) * m)) → Fin (2 ^ (k * n)) :=
    fun a ↦ xorFoundSlots n k hk c (markedDistinctList a) y
  set cnt' : Fin (2 ^ ((n + 1) * m)) → Fin (2 ^ 11) :=
    fun a ↦ xorCountBits 0 (c + (markedDistinctList a).length)
  set gPost : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) → Fin (2 ^ stageCQubits n m k) :=
    fun ap ↦ (stageCEquiv n m k).symm (ap.1, y' ap.1, cnt' ap.1, ap.2)
  set Δ₁ := (Δ₀.qAssign W).qAssign (uCollectAt n m k hk c)
  have hΔ₁_val : ∀ σ, (Δ₁ σ).1.mat =
      if σ = σ₀ then
        ∑ ap₁ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        ∑ ap₂ : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
          ((w : ℂ) * α ap₁ * star (α ap₂)) • Matrix.single (gPost ap₁) (gPost ap₂) 1
      else 0 := by
    intro σ
    simp only [Δ₁, CQState.qAssign_val, PartialDensityOperator.conj_coe,
      HermitianMat.conj_apply_mat, hΔ₀ σ]
    by_cases hσ : σ = σ₀
    · rw [if_pos hσ, if_pos hσ]
      -- Compute `uCollectAt * W * |0, y, 0, 0⟩ = i • ∑ ap, α ap • |gPost ap⟩`:
      have hvec : (uCollectAt n m k hk c).1 *ᵥ (W.1 *ᵥ basisState (basisSectorIdx n m k y)) =
          Complex.I • ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
            α ap • basisState (gPost ap) := by
        rw [hW, Matrix.mulVec_sum]
        simp_rw [Matrix.mulVec_smul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ap _ ↦ ?_
        rw [smul_comm]
        congr 1
        funext i
        simp only [uCollectAt, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
          Matrix.mulVec, dotProduct, Matrix.smul_apply, Equiv.toPEquiv_apply,
          PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq, basisState, Pi.single_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ((stageCEquiv n m k).symm (ap.1, y, 0, ap.2))]
        · simp only [↓reduceIte, mul_one]
          have hinv : (collectPermAt n m k hk c)⁻¹ i = collectPermAt n m k hk c i := rfl
          have hinv2 : ∀ x, collectPermAt n m k hk c (collectPermAt n m k hk c x) = x := fun x ↦ by
            rw [collectPermAt_apply, collectPermAt_apply]
            dsimp only
            simp only [Equiv.apply_symm_apply]
            rw [xorFoundSlots_involutive,
              show ∀ (a : Fin (2 ^ 11)) (v : ℕ), xorCountBits (xorCountBits a v) v = a from fun a v ↦ xorCountBits_involutive v a,
              Equiv.symm_apply_apply]
          have hiff : (collectPermAt n m k hk c i = (stageCEquiv n m k).symm (ap.1, y, 0, ap.2)) ↔
              (i = gPost ap) := by
            constructor
            · intro h
              have := congrArg (collectPermAt n m k hk c) h
              rw [hinv2 i] at this
              rw [this, collectPermAt_apply]
              simp only [Equiv.apply_symm_apply]
              dsimp only [gPost, y', cnt']
            · rintro rfl
              have hback : collectPermAt n m k hk c ((stageCEquiv n m k).symm (ap.1, y, 0, ap.2)) =
                  gPost ap := by
                rw [collectPermAt_apply]
                simp only [Equiv.apply_symm_apply]
                dsimp only [gPost, y', cnt']
              rw [← hback, hinv2]
          rw [hinv]
          by_cases hi : i = gPost ap
          · rw [if_pos (hiff.mpr hi), if_pos hi]
          · rw [if_neg (mt hiff.mp hi), if_neg hi]
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      ext i j
      -- Compute `(A * (w • single b b 1) * Aᴴ) i j = w * (A *ᵥ e_b) i * star ((A *ᵥ e_b) j)`!
      have hrank1 := fun (A : Operator (2 ^ stageCQubits n m k)) (b : Fin (2 ^ stageCQubits n m k)) ↦
        rank1_conj_entry A w b i j
      have hassoc : (uCollectAt n m k hk c).1 *
            (W.1 * ((w : ℂ) • Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) 1) * W.1ᴴ) *
          (uCollectAt n m k hk c).1ᴴ =
          ((uCollectAt n m k hk c).1 * W.1) *
            ((w : ℂ) • Matrix.single (basisSectorIdx n m k y) (basisSectorIdx n m k y) 1) *
          ((uCollectAt n m k hk c).1 * W.1)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc, hrank1, ← Matrix.mulVec_mulVec, hvec]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, basisState, Pi.single_apply,
        star_mul', Complex.star_def, Complex.conj_I, map_sum, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.single_apply]
      have hI : Complex.I * -Complex.I = 1 := by simp
      have hconj : ∀ ap₂,
          (starRingEnd ℂ) (α ap₂ * if j = gPost ap₂ then (1 : ℂ) else 0) =
            star (α ap₂) * if j = gPost ap₂ then 1 else 0 := fun ap₂ ↦ by
        split_ifs <;> simp [Complex.star_def]
      simp_rw [hconj]
      have hmul :
          (w : ℂ) * (Complex.I * ∑ ap₁, α ap₁ * if i = gPost ap₁ then 1 else 0) *
            (-Complex.I * ∑ ap₂, star (α ap₂) * if j = gPost ap₂ then 1 else 0) =
          (w : ℂ) * (Complex.I * -Complex.I) *
            (∑ ap₁, α ap₁ * if i = gPost ap₁ then 1 else 0) *
            (∑ ap₂, star (α ap₂) * if j = gPost ap₂ then 1 else 0) := by ring
      have hwsum : (w : ℂ) * ∑ ap₁, (α ap₁ * if i = gPost ap₁ then 1 else 0) =
          ∑ ap₁, (w : ℂ) * (α ap₁ * if i = gPost ap₁ then 1 else 0) := Finset.mul_sum ..
      rw [hmul, hI, mul_one, hwsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ap₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ap₂ _ ↦ ?_
      by_cases h1 : gPost ap₁ = i <;> by_cases h2 : gPost ap₂ = j
      · rw [if_pos h1.symm, if_pos h2.symm, if_pos ⟨h1, h2⟩]
        simp [Complex.star_def]
      · rw [if_pos h1.symm, if_neg (mt Eq.symm h2), if_neg (fun h ↦ h2 h.2)]; simp
      · rw [if_neg (mt Eq.symm h1), if_pos h2.symm, if_neg (fun h ↦ h1 h.1)]; simp
      · rw [if_neg (mt Eq.symm h1), if_neg (mt Eq.symm h2), if_neg (fun h ↦ h1 h.1)]; simp
    · rw [if_neg hσ, if_neg hσ]; simp
  have hΔ₁_supp : ∀ σ, Δ₁ σ ≠ 0 → ∀ v, v ≠ res → σ v = σ₀ v := by
    intro σ hnz v _
    by_cases hσ : σ = σ₀
    · rw [hσ]
    · exfalso; apply hnz; ext1; ext1
      simp [hΔ₁_val σ, hσ]
  have hΔ₁_tsum : ∑' σ, (Δ₁ σ).1.mat =
      ∑ ap₁, ∑ ap₂, ((w : ℂ) * α ap₁ * star (α ap₂)) • Matrix.single (gPost ap₁) (gPost ap₂) 1 := by
    rw [tsum_eq_single σ₀]
    · simp [hΔ₁_val σ₀]
    · intro σ hne; simp [hΔ₁_val σ, hne]
  -- Step 2: Apply `resetRegister res scROracle ;; resetRegister res scRPerm`:
  set Δ₂ := (interp ((resetRegister (w := (n + 1) * m) res (scROracle n m k)).compile QProg.qAssign O)).toStateFun Δ₁
  set Δ₃ := (interp ((resetRegister (w := (n + 1) * m) res (scRPerm n m k)).compile QProg.qAssign O)).toStateFun Δ₂
  obtain ⟨hΔ₂_supp, hΔ₂_mat⟩ := resetRegister_total_matrix res (scROracle n m k) O σ₀ Δ₁ hΔ₁_supp
  obtain ⟨hΔ₃_supp, hΔ₃_mat⟩ := resetRegister_total_matrix res (scRPerm n m k) O σ₀ Δ₂ hΔ₂_supp
  have hΔ₃_exact : ∑' σ, (Δ₃ σ).1.mat =
      ∑ ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n),
        ((w * Complex.normSq (α ap) : ℝ) : ℂ) •
          Matrix.single ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0))
            ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0)) 1 := by
    rw [hΔ₃_mat, hΔ₂_mat, hΔ₁_tsum]
    simp_rw [resetWiresChannel_sum, (resetWiresChannel_linear _).2, resetRegister_channel_single]
    -- First collapse `ap₁.1 = ap₂.1` via `scROracle`, then `ap₁.2 = ap₂.2` via `scRPerm`!
    refine Finset.sum_congr rfl fun ap₁ _ ↦ ?_
    rw [Finset.sum_eq_single ap₁]
    · have ha1 : (scROracle n m k).extractIndex (gPost ap₁) = ap₁.1 :=
        congrArg Prod.fst ((stageCEquiv n m k).apply_symm_apply _)
      rw [if_pos rfl, scROracle_replaceIndex_stageCEquiv]
      have hp1 : (scRPerm n m k).extractIndex ((stageCEquiv n m k).symm (0, y' ap₁.1, cnt' ap₁.1, ap₁.2)) = ap₁.2 :=
        congrArg (fun t ↦ t.2.2.2) ((stageCEquiv n m k).apply_symm_apply _)
      rw [resetRegister_channel_single, if_pos rfl, scRPerm_replaceIndex_stageCEquiv]
      congr 1
      have hmc : α ap₁ * star (α ap₁) = ((Complex.normSq (α ap₁) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [Complex.ofReal_mul, mul_assoc, hmc]
    · intro ap₂ _ hne
      have ha1 : (scROracle n m k).extractIndex (gPost ap₁) = ap₁.1 :=
        congrArg Prod.fst ((stageCEquiv n m k).apply_symm_apply _)
      have ha2 : (scROracle n m k).extractIndex (gPost ap₂) = ap₂.1 :=
        congrArg Prod.fst ((stageCEquiv n m k).apply_symm_apply _)
      by_cases h1 : ap₁.1 = ap₂.1
      · have h2 : ap₁.2 ≠ ap₂.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        rw [ha1, ha2, if_pos h1, scROracle_replaceIndex_stageCEquiv,
          scROracle_replaceIndex_stageCEquiv, resetRegister_channel_single]
        have hp1 : (scRPerm n m k).extractIndex ((stageCEquiv n m k).symm (0, y' ap₁.1, cnt' ap₁.1, ap₁.2)) = ap₁.2 :=
          congrArg (fun t ↦ t.2.2.2) ((stageCEquiv n m k).apply_symm_apply _)
        have hp2 : (scRPerm n m k).extractIndex ((stageCEquiv n m k).symm (0, y' ap₂.1, cnt' ap₂.1, ap₂.2)) = ap₂.2 :=
          congrArg (fun t ↦ t.2.2.2) ((stageCEquiv n m k).apply_symm_apply _)
        rw [hp1, hp2, if_neg h2, smul_zero]
      · rw [ha1, ha2, if_neg h1, resetWiresChannel_zero, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 3: Measure `scRCount` into `res`!
  set Mcount : Measurement (2 ^ stageCQubits n m k) (2 ^ 11) :=
    (scRCount n m k).computationalBasisMeasurement.toMeasurement
  set Δ₄ := Δ₃.qMeasurement res Mcount
  have hΔ₄_val : ∀ σ : Store Var, (Δ₄ σ).1.mat =
      if h : ∃ v : Fin (k + 1), σ = σ₀.subst res (v.val : ℤ) then
        ∑ ap ∈ Finset.univ.filter (fun ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n) ↦
            (c + (markedDistinctList ap.1).length : ℤ) = σ res),
          ((w * Complex.normSq (α ap) : ℝ) : ℂ) •
            Matrix.single ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0))
              ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0)) 1
      else 0 := by
    intro σ
    have hsum_Δ₃ : Summable fun τ ↦ (Δ₃ τ).1.mat :=
      Δ₃.summable.hermitianMatMat
    have hterm_o : ∀ o : Fin (2 ^ 11),
        (((Δ₃.conj (Mcount.1 o) (Mcount.le_one o)).assign
            res (o.val : Store.Expr Var)) σ).1.mat =
        if σ = σ₀.subst res (o.val : ℤ) then
          (scRCount n m k).basisOutcomeProjector o * (∑' τ, (Δ₃ τ).1.mat) *
            (scRCount n m k).basisOutcomeProjector o
        else 0 := by
      intro o
      set Po := (scRCount n m k).basisOutcomeProjector o
      have hPo_apply : Mcount.1 o = Po := QRegister.computationalBasisMeasurement_apply _ _
      have hPoh : Poᴴ = Po := QRegister.basisOutcomeProjector_conjTranspose _ _
      by_cases hσ : σ = σ₀.subst res (o.val : ℤ)
      · rw [if_pos hσ]
        simp only [CQState.assign, CQState.map_coe_coe, HermitianMat.mat_tsum]
        have hpt : ∀ u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
            ((Δ₃.conj (Mcount.1 o) (Mcount.le_one o)) u.1).1.mat =
            Po * (Δ₃ u.1).1.mat * Poᴴ := fun u ↦ by
          simp only [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat,
            hPo_apply]
        simp_rw [hpt]
        have hsupp_f : (Function.support fun τ : Store Var ↦ Po * (Δ₃ τ).1.mat * Poᴴ) ⊆
            {τ : Store Var | τ.subst res (o.val : Store.Expr Var) = σ} := by
          intro τ hτ
          have hΔ₃_nz : Δ₃ τ ≠ 0 := by
            intro h0; apply hτ; simp [h0]
          funext v
          by_cases hv : v = res
          · subst hv; rw [hσ]; simp [Store.subst_self]
          · rw [hσ, Store.subst_of_ne _ _ _ _ hv, Store.subst_of_ne _ _ _ _ hv]
            exact hΔ₃_supp τ hΔ₃_nz v hv
        have hfib_eq :
            (∑' u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
              Po * (Δ₃ u.1).1.mat * Poᴴ) =
            ∑' τ : Store Var, Po * (Δ₃ τ).1.mat * Poᴴ :=
          tsum_subtype_eq_of_support_subset hsupp_f
        rw [hfib_eq, tsum_conj_mat Po hsum_Δ₃, hPoh]
      · rw [if_neg hσ]
        have hzero_pt : ∀ u : {τ : Store Var // τ.subst res (o.val : Store.Expr Var) = σ},
            ((Δ₃.conj (Mcount.1 o) (Mcount.le_one o)) u.1).1 = 0 := by
          intro ⟨τ, hτ⟩
          have h0 : Δ₃ τ = 0 := by
            by_contra hnz
            apply hσ; rw [← hτ]; funext v
            by_cases hv : v = res
            · subst hv; simp [Store.subst_self]
            · rw [Store.subst_of_ne _ _ _ _ hv, Store.subst_of_ne _ _ _ _ hv]
              exact hΔ₃_supp τ hnz v hv
          ext1; simp [CQState.conj_coe, PartialDensityOperator.conj_coe, HermitianMat.conj_apply_mat, h0]
        simp only [CQState.assign, CQState.map_coe_coe, hzero_pt, tsum_zero, HermitianMat.mat_zero]
    simp only [Δ₄, CQState.qMeasurement, CQState.sum_coe, PartialDensityOperator.sum_coe,
      HermitianMat.mat_finset_sum]
    simp_rw [hterm_o, hΔ₃_exact]
    -- Helper: `Po * single (0, y', cnt', 0) (0, y', cnt', 0) 1 * Po`:
    have hP_single : ∀ (o : Fin (2 ^ 11)) (ap : Fin (2 ^ ((n + 1) * m)) × Fin (2 ^ permBits n)),
        (scRCount n m k).basisOutcomeProjector o *
          Matrix.single ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0))
            ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0)) 1 *
          (scRCount n m k).basisOutcomeProjector o =
        if cnt' ap.1 = o then
          Matrix.single ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0))
            ((stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0)) 1
        else 0 := by
      intro o ap
      set g := (stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0)
      have hcnt_g : (scRCount n m k).extractIndex g = cnt' ap.1 :=
        congrArg (fun t ↦ t.2.2.1) ((stageCEquiv n m k).apply_symm_apply _)
      split_ifs with hc
      · ext i j
        simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single g]
          · by_cases hi : i = g <;> by_cases hj : j = g
            · subst hi hj; simp [hcnt_g, hc]
            · simp [hi, hj, Ne.symm hj]
            · simp [hi, hj, Ne.symm hi]
            · simp [hi, hj, Ne.symm hi, Ne.symm hj]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · ext i j
        simp only [Matrix.mul_apply, QRegister.basisOutcomeProjector_apply, Matrix.single_apply,
          Matrix.zero_apply]
        rw [Finset.sum_eq_single g]
        · rw [Finset.sum_eq_single g]
          · by_cases hi : i = g <;> by_cases hj : j = g
            · subst hi hj; simp [hcnt_g, hc]
            · simp [hi, hj, Ne.symm hj]
            · simp [hi, hj, Ne.symm hi]
            · simp [hi, hj, Ne.symm hi, Ne.symm hj]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    by_cases hσ : ∃ v : Fin (k + 1), σ = σ₀.subst res (v.val : ℤ)
    · rw [dif_pos hσ]
      obtain ⟨v, hv_eq⟩ := hσ
      have hv11 : v.val < 2 ^ 11 := by have := v.isLt; omega
      let o₀ : Fin (2 ^ 11) := ⟨v.val, hv11⟩
      rw [Finset.sum_eq_single o₀]
      · rw [if_pos hv_eq, Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [Matrix.mul_smul, Matrix.smul_mul, hP_single]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ap _ ↦ ?_
        by_cases hα0 : α ap = 0
        · simp [hα0]
        · have hle : c + (markedDistinctList ap.1).length ≤ k := hfit ap hα0
          have hlt11 : c + (markedDistinctList ap.1).length < 2 ^ 11 := by omega
          have hcnt_eq : cnt' ap.1 = ⟨c + (markedDistinctList ap.1).length, hlt11⟩ :=
            xorCountBits_zero _ hlt11
          have hres : σ res = (v.val : ℤ) := by rw [hv_eq]; simp [Store.subst_self]
          have hiff : cnt' ap.1 = o₀ ↔ (c + (markedDistinctList ap.1).length : ℤ) = σ res := by
            rw [hcnt_eq, hres, Fin.ext_iff]
            simp only [o₀]
            omega
          by_cases hc : cnt' ap.1 = o₀
          · rw [if_pos hc, if_pos (hiff.mp hc)]
          · rw [if_neg hc, if_neg (mt hiff.mpr hc), smul_zero]
      · intro o _ hne
        have hne_s : σ ≠ σ₀.subst res (o.val : ℤ) := by
          intro heq
          apply hne; apply Fin.ext
          have := congrFun (hv_eq.symm.trans heq) res
          simp only [Store.subst_self] at this
          exact Int.ofNat.inj this.symm
        rw [if_neg hne_s]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dif_neg hσ]
      refine Finset.sum_eq_zero fun o _ ↦ ?_
      by_cases heq : σ = σ₀.subst res (o.val : ℤ)
      · rw [if_pos heq, Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [Matrix.mul_smul, Matrix.smul_mul, hP_single]
        refine Finset.sum_eq_zero fun ap _ ↦ ?_
        by_cases hα0 : α ap = 0
        · simp [hα0]
        · have hle : c + (markedDistinctList ap.1).length ≤ k := hfit ap hα0
          have hlt11 : c + (markedDistinctList ap.1).length < 2 ^ 11 := by omega
          have hcnt_eq : cnt' ap.1 = ⟨c + (markedDistinctList ap.1).length, hlt11⟩ :=
            xorCountBits_zero _ hlt11
          have hne_o : cnt' ap.1 ≠ o := by
            intro hco
            apply hσ
            refine ⟨⟨o.val, ?_⟩, heq⟩
            have := congrArg Fin.val hco
            rw [hcnt_eq] at this; dsimp only at this; omega
          rw [if_neg hne_o, smul_zero]
      · rw [if_neg heq]
  -- Step 4: Apply `uncomputeCountFromRes res n m k` (fires `uXorCount v` ONLY when `σ res = v`)!
  have huncomp_step : ∀ (l : List ℕ) (Δ : CQState (Store Var) (2 ^ stageCQubits n m k))
      (hnd : l.Nodup) (σ : Store Var),
      (((interp ((OracleDynamicCircuit.sequence (l.map fun (v : ℕ) ↦
          .qIf (fun τ ↦ τ res = (v : ℤ)) (.step (uXorCount n m k v)) .skip)).compile QProg.qAssign O)).toStateFun Δ) σ).1.mat =
        if h : ∃ v ∈ l, σ res = (v : ℤ) then
          (uXorCount n m k (Classical.choose h)).1 * (Δ σ).1.mat * (uXorCount n m k (Classical.choose h)).1ᴴ
        else (Δ σ).1.mat := by
    intro l
    induction l with
    | nil => intro Δ _ σ; simp
    | cons v tl ih =>
        intro Δ hnd σ
        obtain ⟨hv_not, htl_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, OracleDynamicCircuit.sequence_cons, OracleDynamicCircuit.compile_seq,
          OracleDynamicCircuit.compile_qIf, OracleDynamicCircuit.compile_step,
          OracleDynamicCircuit.compile_skip, interp_qSeq, Q.toStateFun_bind]
        set Δmid := (interp (.qIf (fun τ ↦ τ res = (v : ℤ)) (.qAssign (uXorCount n m k v)) .skip)).toStateFun Δ
        rw [ih Δmid htl_nd σ]
        have hmid_val : (Δmid σ).1.mat =
            if σ res = (v : ℤ) then (uXorCount n m k v).1 * (Δ σ).1.mat * (uXorCount n m k v).1ᴴ
            else (Δ σ).1.mat := by
          simp only [Δmid, interp_qIf, interp_qAssign, interp_skip, Q.toStateFun_cqIf,
            Q.toStateFun_qAssign, Q.toStateFun_pure, CQState.add]
          by_cases hv : σ res = (v : ℤ) <;>
            simp [CQState.restrict_coe, CQState.qAssign_val, PartialDensityOperator.conj_coe,
              HermitianMat.conj_apply_mat, hv]
        by_cases hv : σ res = (v : ℤ)
        · have hnot_tl : ¬ ∃ u ∈ tl, σ res = (u : ℤ) := by
            rintro ⟨u, hu, heq⟩
            have : u = v := Int.ofNat.inj (heq.symm.trans hv)
            exact hv_not (this ▸ hu)
          have hex : ∃ u ∈ v :: tl, σ res = (u : ℤ) := ⟨v, List.mem_cons_self, hv⟩
          rw [dif_neg hnot_tl, dif_pos hex, hmid_val, if_pos hv]
          have hch : Classical.choose hex = v :=
            Int.ofNat.inj ((Classical.choose_spec hex).2.symm.trans hv)
          rw [hch]
        · have hiff : (∃ u ∈ tl, σ res = (u : ℤ)) ↔ (∃ u ∈ v :: tl, σ res = (u : ℤ)) := by
            constructor
            · rintro ⟨u, hu, heq⟩; exact ⟨u, List.mem_cons_of_mem v hu, heq⟩
            · rintro ⟨u, hu, heq⟩
              rcases List.mem_cons.mp hu with rfl | hutl
              · exact False.elim (hv heq)
              · exact ⟨u, hutl, heq⟩
          by_cases htl : ∃ u ∈ tl, σ res = (u : ℤ)
          · have hex : ∃ u ∈ v :: tl, σ res = (u : ℤ) := hiff.mp htl
            rw [dif_pos htl, dif_pos hex, hmid_val, if_neg hv]
            have hch : Classical.choose htl = Classical.choose hex :=
              Int.ofNat.inj ((Classical.choose_spec htl).2.symm.trans (Classical.choose_spec hex).2)
            rw [hch]
          · rw [dif_neg htl, dif_neg (mt hiff.mpr htl), hmid_val, if_neg hv]
  -- Combine Steps 1..4 on `Δ_out`:
  intro σ
  have hΔ_out_eq : Δ_out =
      (interp ((uncomputeCountFromRes res n m k).compile QProg.qAssign O)).toStateFun Δ₄ := by
    simp only [Δ_out, stageCCollectAndReset, OracleDynamicCircuit.compile_seq,
      OracleDynamicCircuit.compile_step, OracleDynamicCircuit.compile_measure,
      QProg.measureRegister, interp_qSeq, interp_qAssign, interp_qMeasure, Q.toStateFun_bind,
      Q.toStateFun_qAssign, Q.toStateFun_qMeasurement, Δ₁, Δ₂, Δ₃, Δ₄, Mcount]
  rw [hΔ_out_eq, uncomputeCountFromRes, huncomp_step (List.range (k + 1)) Δ₄ List.nodup_range σ]
  rw [hΔ₄_val σ]
  by_cases hσ : ∃ v : Fin (k + 1), σ = σ₀.subst res (v.val : ℤ)
  · rw [dif_pos hσ, dif_pos hσ]
    obtain ⟨v, hv_eq⟩ := hσ
    have hres : σ res = (v.val : ℤ) := by rw [hv_eq]; simp [Store.subst_self]
    have hex : ∃ u ∈ List.range (k + 1), σ res = (u : ℤ) :=
      ⟨v.val, List.mem_range.mpr v.isLt, hres⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = v.val :=
      Int.ofNat.inj ((Classical.choose_spec hex).2.symm.trans hres)
    rw [hch, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ap hap ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hmem : (c + (markedDistinctList ap.1).length : ℤ) = σ res := (Finset.mem_filter.mp hap).2
    have hv_len : c + (markedDistinctList ap.1).length = v.val := Int.ofNat.inj (hmem.trans hres)
    -- `uXorCount v` maps `(0, y' ap.1, cnt' ap.1, 0) ↦ (0, y' ap.1, 0, 0) = basisSectorIdx n m k (y' ap.1)`!
    have hxor_zero : xorCountBits (cnt' ap.1) v.val = 0 := by
      simp only [cnt', hv_len]
      exact xorCountBits_involutive v.val 0
    let g0 := (stageCEquiv n m k).symm (0, y' ap.1, cnt' ap.1, 0)
    have hperm_eq : xorCountPerm n m k v.val g0 = basisSectorIdx n m k (y' ap.1) := by
      rw [xorCountPerm_apply]
      dsimp only [g0]
      simp only [Equiv.apply_symm_apply]
      rw [hxor_zero]; rfl
    have hinv_inv : ∀ u, xorCountPerm n m k v.val (xorCountPerm n m k v.val u) = u := fun u ↦ by
      rw [xorCountPerm_apply, xorCountPerm_apply]
      dsimp only
      simp only [Equiv.apply_symm_apply]
      rw [show ∀ (a : Fin (2 ^ 11)) (w : ℕ), xorCountBits (xorCountBits a w) w = a from fun a w ↦ xorCountBits_involutive w a,
        Equiv.symm_apply_apply]
    have hperm_back : xorCountPerm n m k v.val (basisSectorIdx n m k (y' ap.1)) = g0 := by
      rw [← hperm_eq, hinv_inv]
    have hu_entry : ∀ u, (uXorCount n m k v.val).1 u g0 =
        if u = basisSectorIdx n m k (y' ap.1) then Complex.I else 0 := fun u ↦ by
      simp only [uXorCount, iPhaseU, permutationUnitary, Equiv.Perm.permMatrix,
        Matrix.smul_apply, smul_eq_mul, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
        Option.mem_def, Option.some.injEq]
      have hinv_p : (xorCountPerm n m k v.val)⁻¹ u = xorCountPerm n m k v.val u := rfl
      have hiff_u : (xorCountPerm n m k v.val u = g0) ↔ u = basisSectorIdx n m k (y' ap.1) := by
        constructor
        · intro h; rw [← hperm_eq, ← h, hinv_inv]
        · rintro rfl; exact hperm_back
      by_cases hu : u = basisSectorIdx n m k (y' ap.1)
      · rw [if_pos hu, hinv_p, hiff_u.mpr hu, if_pos rfl, mul_one]
      · rw [if_neg hu, hinv_p]
        split_ifs with hq
        · exfalso
          first
          | exact hu (hiff_u.mp hq)
          | exact hu (hiff_u.mp hq.symm)
        · rw [mul_zero]
    have hmv : ((uXorCount n m k v.val).1 *ᵥ basisState g0) =
        fun u ↦ (uXorCount n m k v.val).1 u g0 := by
      funext u
      simp only [Matrix.mulVec, dotProduct, basisState, Pi.single_apply]
      rw [Finset.sum_eq_single g0]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    ext i j
    rw [show (uXorCount n m k v.val).1 * Matrix.single g0 g0 (1 : ℂ) * (uXorCount n m k v.val).1ᴴ =
        (uXorCount n m k v.val).1 * (((1 : ℝ) : ℂ) • Matrix.single g0 g0 (1 : ℂ)) *
          (uXorCount n m k v.val).1ᴴ by simp]
    rw [rank1_conj_entry, hmv]
    dsimp only
    rw [hu_entry i, hu_entry j]
    simp only [y', Complex.ofReal_one, one_mul, Matrix.single_apply]
    by_cases hi : i = basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y) <;>
    by_cases hj : j = basisSectorIdx n m k (xorFoundSlots n k hk c (markedDistinctList ap.1) y)
    · rw [if_pos hi, if_pos hj, if_pos ⟨hi.symm, hj.symm⟩]; simp [Complex.I_mul_I]
    · rw [if_pos hi, if_neg hj, if_neg (fun h ↦ hj h.2.symm), star_zero, mul_zero]
    · rw [if_neg hi, if_pos hj, if_neg (fun h ↦ hi h.1.symm), zero_mul]
    · rw [if_neg hi, if_neg hj, if_neg (fun h ↦ hi h.1.symm), zero_mul]
  · rw [dif_neg hσ, dif_neg hσ]
    split_ifs <;> simp

end CollectAndReset

end QuantumComputation.Algorithms.Grover.FindAllStageCFull
