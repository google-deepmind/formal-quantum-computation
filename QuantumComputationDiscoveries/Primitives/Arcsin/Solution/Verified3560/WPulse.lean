module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.WholeWBinding
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.WaveCore

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.WholeW
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The basis increment first changes 24, then 23. The first gate of the remaining gap resets 57. -/
theorem W_pulse (m : Fin 100 → Bool) (hc : ∀ w : Fin 100, w.val ∈ clean_4_3 → m w = false) :
    ∃ t n, execList102 (s4_3Ops ++ s4_4Ops ++ s5_1Ops) m = some n ∧
      execList102 before m = some t ∧ t 57 = (t 85 && t 22) ∧
      execList102 (.unand 85 22 57 :: afterWindow) (bridgeShift t) = some n := by
  obtain ⟨t,n,ho,hb,hg,he⟩ := same_W_four_T_bridge m hc
  refine ⟨t,n,ho,hb,hg,?_⟩
  have hr : execOp102 (bridgeShift t) (.unand 85 22 57) = some (bridgeReset t) := by
    simp (config := {decide := true}) [execOp102, bridgeShift, bridgeReset, toggleHigh, Function.update_of_ne, hg]
  simpa only [execList102, hr] using he

#print axioms W_pulse
end QuantumComputation.Specs.ArcsinImpl.WholeW
