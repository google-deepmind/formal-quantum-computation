module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.Replacement
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.FourierWhole
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.WaveRun
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.RotationCertificate
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.S3A426

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.Proof3560
open FourierRun Waves SixCarryCost RotationCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def beforeS3 := s1Ops ++ hopOps 48 stash_pre ++ newForward ++ s2cOps ++ S3A426.seqs.flatten
def betweenS3W := s3bPostOps ++ hopOps stash_pre stash_41 ++ s4_1Ops ++ hopOps stash_41 stash_41p ++
  s4_1PostOps ++ hopOps stash_41p stash_42_52c ++ s4_2Ops
def betweenW53 := s5_2CoreOps ++ hopOps stash_42_52c stash_52p ++ s5_2PostOps ++ hopOps stash_52p stash_53
def after53 := hopOps stash_53 stash_post ++ s5_4Ops ++ s6aOps ++ newReturn ++ hopOps stash_post 48 ++ s7Ops

def pre := beforeS3 ++ s3bAddOps.take 78
def ps : List Pulse := [.carry 98, .gap (s3bAddOps.drop 84), .gap betweenS3W, .gap WholeW.before,
  .carry 57, .gap (.unand 85 22 57 :: WholeW.afterWindow), .gap betweenW53, .gap prologue,
  .gap (wave2.take 500), .carry 98, .gap (wave2.drop 504),
  .gap (wave3.take 509), .carry 98, .gap (wave3.drop 513),
  .gap (wave4.take 422), .carry 98, .gap (wave4.drop 426),
  .gap (wave1.take 511), .carry 98]
def post := wave1.drop 515 ++ (epilogue ++ after53)

def physical := expandWhole pre ps post
def program {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) := compileWhole v d a pre ps post
def reference := beforeS3 ++ s3bAddOps ++ betweenS3W ++ WholeW.original ++ betweenW53 ++ s5_3Ops ++ after53

theorem six : countCarries ps = 6 := rfl
theorem supported : ps.all Pulse.good = true := by decide +kernel
theorem physicalTotal : (physical.map cost).sum = 3560 := by decide +kernel
theorem length : physical.length = 21010 := by decide +kernel

theorem bound {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) :
    (program v d a).count .TOFF = 0 ∧ (program v d a).count .T ≤ 3560 := by
  have h := wholeBound v d a pre ps post
  exact ⟨h.1, h.2.trans_eq physicalTotal⟩

private theorem waves : Replaces s5_3Ops wavesPulses :=
  fun m n e => wavesRun m n e (EntryGuards.wavesClean e)

def separate := [.gap beforeS3] ++ shortS3 ++ [.gap betweenS3W] ++ wPath ++ [.gap betweenW53] ++
    wavesPulses ++ [.gap after53]

theorem modular : Replaces reference separate :=
  ((((((same beforeS3).append shortS3_correct).append (same betweenS3W)).append w_correct).append
    (same betweenW53)).append waves).append (same after53)

private theorem replaceTail (xs ys zs : List Pulse)
    (tail : ∀ t, runAll ys t = runAll zs t) (m : State) :
    runAll (xs ++ ys) m = runAll (xs ++ zs) m := by
  induction xs generalizing m with
  | nil => exact tail _
  | cons p xs ih =>
    simp only [List.cons_append,runAll]
    cases hp : p.run m <;> simp [ih]

theorem tailEq (m : State) :
    runAll [.gap post] m = runAll [.gap (wave1.drop 515), .gap epilogue, .gap after53] m := by
  unfold post
  rw [gap_merge]
  exact replaceTail [.gap (wave1.drop 515)] _ _ (gap_merge epilogue after53 []) m

theorem runConcrete (m n : State) (e : execList102 reference m = some n) :
    runAll ([.gap pre] ++ ps ++ [.gap post]) m = some (n,phaseList102 reference m) := by
  have tail := replaceTail ([.gap pre] ++ ps) _ _ tailEq m
  rw [tail]
  change runAll (.gap (beforeS3 ++ s3bAddOps.take 78) :: _) m = _
  rw [gap_merge]
  exact modular m n e

#print axioms bound
#print axioms runConcrete
end QuantumComputation.Specs.ArcsinImpl.Proof3560
