module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.Concrete
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.ReferenceComposition

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.Proof3560
open Operator Step FourierRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem reference_eq : reference = StageReplacement.updatedFull := by
  simp only [reference,beforeS3,betweenS3W,betweenW53,after53,WholeW.original,
    StageReplacement.updatedFull,StageReplacement.updatedMiddle,StageReplacement.updatedPre,
    StageReplacement.updatedPost,s3bOps,stages4_2_to_5_2Core,List.append_assoc]

theorem correct {V : Type} [DecidableEq V] {n : Nat} [NeZero (2^n)] (v : V)
    (rData : QRegister 50 n) (rAnc : QRegister 50 n) (hdisj : rData.DisjointWires rAnc) :
    RealizesCleanSubroutine rData rAnc hdisj (permutationUnitary (equalTableAddPerm z25))
      (program v rData rAnc).compile := by
    refine wholeClean v rData rAnc hdisj pre ps post supported six (equalTableAddPerm z25) ?_
    intro β hβ
    have hy_in_slice : ∀ i : Nat, (hi : i < 25) →
        m0OfBeta rData β ⟨25 + i, by omega⟩ = (sliceVal 25 25 (m0OfBeta rData β)).testBit i := by
      intro i hi
      rw [sliceVal25_m0OfBeta rData β]
      exact m0OfBeta_in rData β i hi
    have hclean_in : ∀ i : Nat, (hi : i < 50) → m0OfBeta rData β ⟨50 + i, by omega⟩ = false :=
      fun i hi => m0OfBeta_clean rData β ⟨50 + i, by omega⟩ (by dsimp only; omega)
    obtain ⟨m7, hex_full, hph_full, hIn7, hClean7, hout7⟩ :=
      exec_fullK25Ops hy_in_slice hclean_in
    have eq := StageReplacement.updated_full_eq (m0OfBeta rData β) hclean_in
    have e : execList102 reference (m0OfBeta rData β) = some m7 :=
      (congrArg (fun l => execList102 l (m0OfBeta rData β)) reference_eq).trans (eq.1.trans hex_full)
    have ph : phaseList102 reference (m0OfBeta rData β) = false :=
      (congrArg (fun l => phaseList102 l (m0OfBeta rData β)) reference_eq).trans (eq.2.trans hph_full)
    have run := runConcrete _ _ e
    rw [ph] at run
    refine ⟨m7, run, ?_⟩
    have hsplitD := localIdx_val_split rData 25 25 (by omega) β
    have hdiv_in : (localIdx rData β : ℕ) / 2 ^ 25 =
        (localIdx (rData.slice 25 25 (by omega)) β).val := by
      rw [hsplitD, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (localIdx (rData.slice 0 25 (by omega)) β).isLt, zero_add]
    have hmod_out : (localIdx rData β : ℕ) % 2 ^ 25 =
        (localIdx (rData.slice 0 25 (by omega)) β : ℕ) := by
      rw [hsplitD, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (localIdx (rData.slice 0 25 (by omega)) β).isLt]
    have hperm_val : ((equalTableAddPerm z25) (localIdx rData β)).val =
        ((localIdx (rData.slice 0 25 (by omega)) β : ℕ) +
          z25Delta (localIdx (rData.slice 25 25 (by omega)) β).val) % 33554432 +
        33554432 * (localIdx (rData.slice 25 25 (by omega)) β).val := by
      have hp := equalTableAddPerm_val_of_eq z25 (localIdx rData β)
        (localIdx (rData.slice 0 25 (by omega)) β)
        (localIdx (rData.slice 25 25 (by omega)) β) hmod_out hdiv_in
      rw [show (z25 (localIdx (rData.slice 25 25 (by omega)) β)).val =
            z25Delta (localIdx (rData.slice 25 25 (by omega)) β).val from rfl,
          mod_pow25_eq, mul_pow25_eq] at hp
      exact hp
    rw [sliceVal25_m0OfBeta rData β] at hout7
    exact bench_step_eq_perm_bit rData rAnc β hβ (m0OfBeta rData β) m7
      (localIdx (rData.slice 25 25 (by omega)) β).val
      (localIdx (rData.slice 0 25 (by omega)) β : ℕ)
      (m0OfBeta_in rData β) (outVal102_m0OfBeta rData β) hIn7 hClean7 hout7 hperm_val

#print axioms correct
end QuantumComputation.Specs.ArcsinImpl.Proof3560
