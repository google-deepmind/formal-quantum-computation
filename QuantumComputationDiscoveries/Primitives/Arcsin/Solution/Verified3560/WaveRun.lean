module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.FourierRun
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.WavePermutation
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.PulseWindows

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.FourierRun
open Waves
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Decompress a list whose carry entries all use q98 into PR13 native gates. -/
def WaveRun_expand98 : List Pulse → List Op102
  | [] => []
  | .gap ops :: ps => ops ++ WaveRun_expand98 ps
  | .carry _ :: ps => usual98 ++ WaveRun_expand98 ps

def WaveRun_only98 : Pulse → Bool
  | .gap _ => true
  | .carry r => r == 98

private theorem expand_append (a b : List Pulse) : WaveRun_expand98 (a ++ b) = WaveRun_expand98 a ++ WaveRun_expand98 b := by
  induction a with
  | nil => simp [WaveRun_expand98]
  | cons p ps ih => cases p <;> simp only [List.cons_append,WaveRun_expand98,ih,List.append_assoc]

private theorem expanded_sound (ps : List Pulse) (v : ps.all WaveRun_only98 = true) (m n : State)
    (e : execList102 (WaveRun_expand98 ps) m = some n) :
    runAll ps m = some (n,phaseList102 (WaveRun_expand98 ps) m) := by
  induction ps generalizing m with
  | nil =>
    change some m = some n at e
    cases e
    rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at v
    cases p with
    | gap ops =>
      change execList102 (ops ++ WaveRun_expand98 ps) m = some n at e
      rw [execList102_append] at e
      cases h : execList102 ops m with
      | none => simp [h] at e
      | some t =>
        rw [h] at e
        change runAll _ m = some (n,phaseList102 (ops ++ WaveRun_expand98 ps) m)
        rw [phaseList102_append _ _ h]
        exact run_gap_cons ops ps m t n _ h (ih v.2 t e)
    | carry r =>
      have hr : r = 98 := by simpa [WaveRun_only98] using v.1
      subst r
      change execList102 (usual98 ++ WaveRun_expand98 ps) m = some n at e
      rw [execList102_append] at e
      cases h : execList102 usual98 m with
      | none => simp [h] at e
      | some t =>
        rw [h] at e
        have hp : phaseList102 usual98 m = false := phaseList102_of_noPhase _ _ (by decide)
        change runAll _ m = some (n,phaseList102 (usual98 ++ WaveRun_expand98 ps) m)
        rw [phaseList102_append _ _ h,hp,Bool.false_xor]
        have ht : addCarryState 98 m = t := (addCarryState_high_first 98 m).trans (usual98_guard m t h).symm
        rw [← ht]
        apply run_carry_cons
        simpa only [ht] using ih v.2 t e

def wavePulses (w : List Op102) (k : Nat) : List Pulse :=
  [.gap (w.take k), .carry 98, .gap (w.drop (k+4))]

private theorem expand_wave (w : List Op102) (k : Nat) (hq : (w.drop k).take 4 = usual98) :
    WaveRun_expand98 (wavePulses w k) = w := by
  change w.take k ++ (usual98 ++ (w.drop (k+4) ++ [])) = w
  rw [List.append_nil, ← hq]
  have h : (w.drop k).take 4 ++ w.drop (k+4) = w.drop k := by
    simpa only [List.drop_drop] using (List.take_append_drop 4 (w.drop k))
  rw [h,List.take_append_drop]

def wavesPulses : List Pulse := [.gap prologue] ++
    ((((wavePulses wave2 500 ++ wavePulses wave3 509) ++ wavePulses wave4 422) ++ wavePulses wave1 511)
      ++ [.gap epilogue])

private theorem expansion : WaveRun_expand98 wavesPulses = reordered := by
  unfold wavesPulses
  simp only [expand_append,expand_wave _ _ wave1_window,expand_wave _ _ wave2_window,
    expand_wave _ _ wave3_window,expand_wave _ _ wave4_window,WaveRun_expand98,List.append_nil]
  rfl

theorem wavesRun (m n : State) (e : execList102 s5_3Ops m = some n) (hc : Clean m) :
    runAll wavesPulses m = some (n,phaseList102 s5_3Ops m) := by
  have he : execList102 (WaveRun_expand98 wavesPulses) m = some n :=
    (congrArg (fun l => execList102 l m) expansion).trans ((reordered_eq m hc).trans e)
  have hc98 : wavesPulses.all WaveRun_only98 = true := by decide +kernel
  have h := expanded_sound wavesPulses hc98 m n he
  rw [expansion, reordered_phase] at h
  rw [original_phase]
  exact h
#print axioms wavesRun
end QuantumComputation.Specs.ArcsinImpl.FourierRun
