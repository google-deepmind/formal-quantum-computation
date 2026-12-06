module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.Concrete

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.Proof3560
open SixCarryCost FourierRun FourierBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Zero-based offsets of the six carry words in the circuit instruction stream. -/
def carryOffsets : Nat → List Pulse → List Nat
  | _, [] => []
  | i, .gap ops :: ps => carryOffsets (i + ops.length) ps
  | i, .carry r :: ps => i :: carryOffsets (i + (carryWord r 23 24).length) ps

theorem concreteTimeline : pre.length = 2655 ∧
    carryOffsets (pre.length + (entryWord 23 24).length) ps =
      [2663,9992,15700,16813,17841,18862] ∧ post.length = 2129 := by decide +kernel

def within (p : Nat → Bool) : Physical → Bool
  | .op g => g.inSub p
  | .h q | .s q | .t q => p q

theorem physicalWidth :
    physical.all (within (fun q => decide (q < 100))) = true ∧
      (List.range 100).all (fun q => physical.any (fun g => !within (fun w => w != q) g)) = true := by
  decide +kernel

#print axioms concreteTimeline
#print axioms physicalWidth
end QuantumComputation.Specs.ArcsinImpl.Proof3560
