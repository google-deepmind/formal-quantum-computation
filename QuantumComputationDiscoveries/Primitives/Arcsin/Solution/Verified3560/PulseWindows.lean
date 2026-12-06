module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.WaveCerts

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.Waves
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The basis permutation of an increment of q23:q24 controlled by c. -/
def pulse (c : Fin 100) (m : Mem) : Mem :=
  Function.update (Function.update m 24 (xor (m 24) (m c && m 23))) 23 (xor (m 23) (m c))

def usual98 : List Op102 := [.and4t 98 23 99, .cx 99 24, .unand 98 23 99, .cx 98 23]
theorem usual98_eq (m : Mem) (h : m 99 = false) :
    execList102 usual98 m = some (pulse 98 m) := by
  simp (config := {decide := true}) [usual98, execList102, execOp102, pulse, h, Function.update_of_ne]
  funext w
  by_cases a : w = 23 <;> by_cases b : w = 24 <;> by_cases c : w = 99 <;>
    simp_all (config := {decide := true}) [Function.update_of_ne]

theorem usual98_guard (m n : Mem) (h : execList102 usual98 m = some n) : n = pulse 98 m := by
  by_cases hc : m 99 = false
  · rw [usual98_eq m hc] at h
    exact (Option.some.inj h).symm
  · simp (config := {decide := true}) [usual98,execList102,execOp102,hc] at h

def s3bWindow : List Op102 :=
  [.unand 96 21 97, .and4t 98 23 97, .cx 97 24, .unand 98 23 97, .cx 98 23, .and4t 96 21 97]
theorem s3bWindow_eq (m : Mem) (h : m 97 = (m 96 && m 21)) :
    execList102 s3bWindow m = some (pulse 98 m) := by
  simp (config := {decide := true}) [s3bWindow, execList102, execOp102, pulse, h, Function.update_of_ne]
  funext w
  by_cases a : w = 23 <;> by_cases b : w = 24 <;> by_cases c : w = 97 <;>
    simp_all (config := {decide := true}) [Function.update_of_ne]

theorem s3bWindow_guard (m n : Mem) (h : execList102 s3bWindow m = some n) : n = pulse 98 m := by
  by_cases hc : m 97 = (m 96 && m 21)
  · rw [s3bWindow_eq m hc] at h
    exact (Option.some.inj h).symm
  · simp (config := {decide := true}) [s3bWindow,execList102,execOp102,hc] at h

theorem s3b_split : s3bAddOps = (s3bAddOps.take 78) ++ (s3bWindow ++ s3bAddOps.drop 84) := by rfl

theorem s3b_pulse (m n : Mem) (h : execList102 s3bAddOps m = some n) : ∃ t,
    execList102 (s3bAddOps.take 78) m = some t ∧
    execList102 (s3bAddOps.drop 84) (pulse 98 t) = some n := by
  rw [s3b_split, execList102_append] at h
  cases he : execList102 (s3bAddOps.take 78) m with
  | none => simp [he] at h
  | some t =>
    rw [he] at h
    change execList102 (s3bWindow ++ s3bAddOps.drop 84) t = some n at h
    rw [execList102_append] at h
    cases hu : execList102 s3bWindow t with
    | none => simp [hu] at h
    | some u =>
      rw [hu] at h
      exact ⟨t,rfl, s3bWindow_guard t u hu ▸ h⟩

theorem wave1_window : (wave1.drop 511).take 4 = usual98 := by rfl
theorem wave2_window : (wave2.drop 500).take 4 = usual98 := by rfl
theorem wave3_window : (wave3.drop 509).take 4 = usual98 := by rfl
theorem wave4_window : (wave4.drop 422).take 4 = usual98 := by rfl
end QuantumComputation.Specs.ArcsinImpl.Waves
