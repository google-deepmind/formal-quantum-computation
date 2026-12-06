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

def originalBlock := ((wave1 ++ wave2) ++ wave3) ++ wave4
def reorderedBlock := ((wave2 ++ wave3) ++ wave4) ++ wave1
def prologue := s5_3Ops.take 4
def epilogue := s5_3Ops.drop 4268
def reordered := prologue ++ (reorderedBlock ++ epilogue)
theorem old_split : s5_3Ops = prologue ++ (originalBlock ++ epilogue)  := by
  let L := s5_3Ops
  have join (i k : Nat) :
      (L.drop i).take k ++ L.drop (i+k) = L.drop i := by
    simpa only [List.drop_drop] using (List.take_append_drop k (L.drop i))
  unfold prologue originalBlock epilogue wave1 wave2 wave3 wave4
  simp only [List.append_assoc]
  change L = L.take 4 ++ ((L.drop 4).take 1125 ++ ((L.drop 1129).take 1100 ++ ((L.drop 2229).take 1111 ++ ((L.drop 3340).take 928 ++ L.drop 4268))))
  rw [join 3340 928, join 2229 1111, join 1129 1100, join 4 1125, List.take_append_drop]

theorem block_eq (m : Mem) (hc : Clean m) :
    execList102 reorderedBlock m = execList102 originalBlock m := by
  have eq (a b c d : Nat) : ((b+c)+d)+a = ((a+b)+c)+d := by omega
  exact shifts_same (((shift2.append shift3).append shift4).append shift1)
    (((shift1.append shift2).append shift3).append shift4)
    (fun n => eq (delta1 n) (delta2 n) (delta3 n) (delta4 n)) m hc

private theorem prologue_clean (m n : Mem) (hc : Clean m) (he : execList102 prologue m = some n) :
    Clean n := by
  let p := fun w => target.contains w
  have hp : prologue.all (Op102.inSub p) = true := by decide +kernel
  obtain ⟨n',hn,ho,_⟩ := execList102_congr_sub p prologue hp he (m2 := m) (fun _ _ => rfl)
  have heq : n' = n := Option.some.inj (hn.symm.trans he)
  subst n'
  apply clean_of_outside _ hc
  intro w hw
  exact ho w (by simpa [p] using hw)

theorem reordered_eq (m : Mem) (hc : Clean m) :
    execList102 reordered m = execList102 s5_3Ops m := by
  rw [old_split]
  unfold reordered
  rw [execList102_append,execList102_append]
  cases he : execList102 prologue m with
  | none => rfl
  | some n =>
    simp only [Option.bind_some]
    rw [execList102_append,execList102_append,block_eq n (prologue_clean m n hc he)]

theorem reordered_phase (m : Mem) : phaseList102 reordered m = false :=
  phaseList102_of_noPhase _ _ (by decide +kernel)
theorem original_phase (m : Mem) : phaseList102 s5_3Ops m = false :=
  phaseList102_of_noPhase _ _ (by decide +kernel)
#print axioms reordered_eq
#print axioms reordered_phase
end QuantumComputation.Specs.ArcsinImpl.Waves
