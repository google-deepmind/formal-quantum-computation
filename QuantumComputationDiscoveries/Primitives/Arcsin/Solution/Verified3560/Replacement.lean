module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.FourierRun
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.EntryGuards
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.WPulse
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.PulseWindows

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.Proof3560
open FourierRun

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def Replaces (ops : List Op102) (ps : List Pulse) : Prop :=
  ∀ m n, execList102 ops m = some n → runAll ps m = some (n,phaseList102 ops m)

theorem run_append {xs ys : List Pulse} {m a b : State} {i j : Bool}
    (hx : runAll xs m = some (a,i)) (hy : runAll ys a = some (b,j)) :
    runAll (xs ++ ys) m = some (b,xor i j) := by
  induction xs generalizing m i with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj hx)
    simpa using hy
  | cons p ps ih =>
    simp only [runAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨⟨t,f⟩,hp,⟨⟨u,g⟩,ht,h⟩⟩ := hx
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    simp [runAll,hp,ih ht]

theorem Replaces.append {l r : List Op102} {x y : List Pulse}
    (hl : Replaces l x) (hr : Replaces r y) : Replaces (l ++ r) (x ++ y) := by
  intro m n h
  rw [execList102_append] at h
  obtain ⟨s,hs,hf⟩ := Option.bind_eq_some_iff.mp h
  rw [phaseList102_append _ _ hs]
  exact run_append (hl _ _ hs) (hr _ _ hf)

theorem same (l : List Op102) : Replaces l [.gap l] := by
  intro m n h
  simp [runAll,Pulse.run,h]

theorem gap_merge (a b : List Op102) (ps : List Pulse) (m : State) :
    runAll (.gap (a ++ b) :: ps) m = runAll (.gap a :: .gap b :: ps) m := by
  cases ha : execList102 a m with
  | none => simp [runAll,Pulse.run,execList102_append,ha]
  | some t =>
    have hph := phaseList102_append a b ha
    cases hb : execList102 b t with
    | none => simp [runAll,Pulse.run,execList102_append,ha,hb]
    | some u =>
      cases hrest : runAll ps u with
      | none => simp [runAll,Pulse.run,execList102_append,ha,hb,hrest,hph]
      | some v => rcases v with ⟨f,k⟩; simp [runAll,Pulse.run,execList102_append,ha,hb,hrest,hph]

def shortS3 : List Pulse := [.gap (s3bAddOps.take 78), .carry 98, .gap (s3bAddOps.drop 84)]
def wPath : List Pulse := [.gap WholeW.before, .carry 57, .gap (.unand 85 22 57 :: WholeW.afterWindow)]

theorem shortS3_correct : Replaces s3bAddOps shortS3 := by
  intro m n h
  obtain ⟨t,hpre,hpost⟩ := Waves.s3b_pulse m n h
  have p1 := phaseList102_of_noPhase _ m (by decide +kernel : ((s3bAddOps.take 78).all Op102.noPhase) = true)
  have p2 := phaseList102_of_noPhase _ (Waves.pulse 98 t) (by decide +kernel : ((s3bAddOps.drop 84).all Op102.noPhase) = true)
  have po := phaseList102_of_noPhase _ m (by decide +kernel : s3bAddOps.all Op102.noPhase = true)
  have hp : addCarryState 98 t = Waves.pulse 98 t := addCarryState_high_first 98 t
  simp [shortS3,runAll,Pulse.run,hpre,hp,hpost,p1,p2,po]

theorem w_correct : Replaces WholeW.original wPath := by
  intro m n h
  have prefixH : ∃ t, execList102 s4_3Ops m = some t := by
    change execList102 ((s4_3Ops ++ s4_4Ops) ++ s5_1Ops) m = _ at h
    rw [List.append_assoc,execList102_append] at h
    obtain ⟨s,hs,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨s,hs⟩
  obtain ⟨_,hs⟩ := prefixH
  obtain ⟨t,n',he,hpre,_,hpost⟩ := WholeW.W_pulse m (EntryGuards.wClean hs)
  have hg : n' = n := Option.some.inj (he.symm.trans h)
  subst n'
  have p1 := phaseList102_of_noPhase _ m (by decide +kernel : WholeW.before.all Op102.noPhase = true)
  have p2 := phaseList102_of_noPhase _ (WholeW.bridgeShift t)
    (by decide +kernel : (.unand 85 22 57 :: WholeW.afterWindow).all Op102.noPhase = true)
  have po := phaseList102_of_noPhase _ m (by decide +kernel : WholeW.original.all Op102.noPhase = true)
  have hp : addCarryState 57 t = WholeW.bridgeShift t := addCarryState_high_first 57 t
  simp [wPath,runAll,Pulse.run,hpre,hp,hpost,p1,p2,po]
end QuantumComputation.Specs.ArcsinImpl.Proof3560
