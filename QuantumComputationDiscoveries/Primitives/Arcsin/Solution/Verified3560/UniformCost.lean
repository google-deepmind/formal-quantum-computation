module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.Waves2341Cost

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.SixCarryCost
open Operator Step

def lowerWith {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) :
    Physical → DynamicCircuit V n
  | .op g => g.compile v d a
  | .h q => .circuit (Circuit.H (w25 d a q))
  | .s q => .circuit (Circuit.S (w25 d a q))
  | .t q => .circuit (Circuit.T (w25 d a q))

def listWith {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) :
    List Physical → DynamicCircuit V n
  | [] => .identity
  | g :: gs => .seq (lowerWith v d a g) (listWith v d a gs)

def Layout.compileWith {V : Type} {n : Nat} (p : Layout) (v : V) (d a : QRegister 50 n) :
    DynamicCircuit V n := match p with
  | .leaf xs => listWith v d a xs
  | .seq l r => .seq (l.compileWith v d a) (r.compileWith v d a)

theorem boundGate {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) (g : Physical) :
    (lowerWith v d a g).count .TOFF = 0 ∧ (lowerWith v d a g).count .T ≤ cost g := by
  cases g with
  | op g => exact ⟨g.count_TOFF_compile v d a, g.count_T_compile v d a⟩
  | h q | s q | t q => exact ⟨rfl, Nat.le_refl _⟩

theorem boundList {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) (gs : List Physical) :
    (listWith v d a gs).count .TOFF = 0 ∧ (listWith v d a gs).count .T ≤ (gs.map cost).sum := by
  induction gs with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons g gs ih =>
    obtain ⟨hz, ht⟩ := boundGate v d a g
    simp only [listWith, DynamicCircuit.count, hz, ih.1, List.map_cons, List.sum_cons]
    exact ⟨True.intro, Nat.add_le_add ht ih.2⟩

theorem Layout.uniformBound {V : Type} {n : Nat} (p : Layout) (v : V) (d a : QRegister 50 n) :
    (p.compileWith v d a).count .TOFF = 0 ∧ (p.compileWith v d a).count .T ≤ p.total := by
  induction p with
  | leaf gs => exact boundList v d a gs
  | seq l r il ir =>
    simp only [Layout.compileWith, DynamicCircuit.count, il.1, ir.1, Layout.total]
    exact ⟨True.intro, Nat.add_le_add il.2 ir.2⟩

namespace Waves2341
private theorem declaredTotal : issued.total = 3560 := by decide +kernel

theorem uniformSpacetime {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) :
    (issued.compileWith v d a).count .TOFF = 0 ∧
    (issued.compileWith v d a).count .T * (50 + 50) ≤ 356000 := by
  obtain ⟨hz, ht⟩ := issued.uniformBound v d a
  rw [declaredTotal] at ht
  exact ⟨hz, Nat.mul_le_mul_right 100 ht⟩

#print axioms uniformSpacetime
end Waves2341
end QuantumComputation.Specs.ArcsinImpl.SixCarryCost
