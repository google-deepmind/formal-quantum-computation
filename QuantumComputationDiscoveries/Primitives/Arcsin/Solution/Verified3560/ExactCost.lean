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
open SixCarryCost FourierRun Operator Step
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem opCount {V : Type} (v : V) {n : Nat} (d a : QRegister 50 n) (disj : d.DisjointWires a)
    (g : Op102) (ok : validOp g = true) : (g.compile v d a).count .T = g.tCount := by
  cases g with
  | and4t x y z =>
    obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := of_decide_eq_true ok
    have ne' {i j : Nat} (hi : i<100) (hj : j<100) (ij : i≠j) : w25 d a i ≠ w25 d a j :=
      fun eq => ij (hw25_inj d a disj hi hj eq)
    have distinct : w25 d a x ≠ w25 d a y ∧ w25 d a x ≠ w25 d a z ∧ w25 d a y ≠ w25 d a z :=
      ⟨ne' hx hy hxy, ne' hx hz hxz, ne' hy hz hyz⟩
    simp [Op102.compile,Op102.toStep,Step.compile,distinct,DynamicCircuit.count,count_T_AND4T,Op102.tCount]
  | hGadget t p n c l =>
    change checkHGadgetStatic t p n c l = true at ok
    simp [Op102.compile,ok,DynamicCircuit.count,count_T_hGadgetCircuit,Op102.tCount]
  | x q | cx _ q | z q | cz _ q | unand _ _ q | unquad _ _ q =>
    exact Nat.eq_zero_of_le_zero (Op102.count_T_compile v d a _)
  | rccx0 _ _ _ | rccx1 _ _ _ => cases ok


private theorem listCount {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n)
    (hd : d.DisjointWires a) (xs : List Physical) (h : xs.all valid = true) :
    (listWith v d a xs).count .T = (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hg : (lowerWith v d a g).count .T = cost g := by
      cases g with
      | op op => exact opCount v d a hd _ h.1
      | _ => rfl
    simp only [listWith, DynamicCircuit.count, hg, ih h.2, List.map_cons, List.sum_cons]

private theorem validCost : physical.all valid = true := by decide +kernel

theorem exactCount {V : Type} {n : Nat} (v : V) (d a : QRegister 50 n) (hd : d.DisjointWires a) :
    (program v d a).count .T = 3560 ∧ (program v d a).count .TOFF = 0 := by
  refine ⟨?_,(bound v d a).1⟩
  rw [program,wholeCount]
  exact (listCount v d a hd _ validCost).trans physicalTotal
#print axioms exactCount
end QuantumComputation.Specs.ArcsinImpl.Proof3560
