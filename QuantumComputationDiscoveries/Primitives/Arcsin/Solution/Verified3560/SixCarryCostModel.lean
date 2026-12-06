module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.StageProofB

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.SixCarryCost
open Function Operator Step

inductive Physical where
  | op (g : Op102)
  | h (q : Nat)
  | s (q : Nat)
  | t (q : Nat)

def validOp : Op102 → Bool
  | .and4t i j k => decide (i<100 ∧ j<100 ∧ k<100 ∧ i≠j ∧ i≠k ∧ j≠k)
  | .hGadget t p n c l => checkHGadgetStatic t p n c l
  | g => g.tCount == 0

def valid : Physical → Bool
  | .op g => validOp g
  | .h q | .s q | .t q => decide (q<100)

def cost : Physical → Nat
  | .op g => g.tCount
  | .t _ => 1
  | _ => 0

def lower {n : Nat} (d a : QRegister 50 n) : Physical → DynamicCircuit Unit n
  | .op g => g.compile () d a
  | .h q => .circuit (Circuit.H (w25 d a q))
  | .s q => .circuit (Circuit.S (w25 d a q))
  | .t q => .circuit (Circuit.T (w25 d a q))

theorem exactOp {n : Nat} (d a : QRegister 50 n) (disj : d.DisjointWires a)
    (g : Op102) (ok : validOp g = true) : (g.compile () d a).count .T = g.tCount := by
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
    exact Nat.eq_zero_of_le_zero (Op102.count_T_compile () d a _)
  | rccx0 _ _ _ | rccx1 _ _ _ => cases ok

theorem counts {n : Nat} (d a : QRegister 50 n) (disj : d.DisjointWires a)
    (g : Physical) (ok : valid g = true) :
    ((lower d a g).count .T, (lower d a g).count .TOFF) = (cost g, 0) := by
  cases g with
  | op g => exact Prod.ext (exactOp d a disj g ok) (g.count_TOFF_compile () d a)
  | h _ | s _ | t _ => rfl

def lowerList {n : Nat} (d a : QRegister 50 n) : List Physical → DynamicCircuit Unit n
  | [] => .identity
  | g :: gs => .seq (lower d a g) (lowerList d a gs)

theorem countList {n : Nat} (d a : QRegister 50 n) (disj : d.DisjointWires a)
    (gs : List Physical) (ok : gs.all valid = true) :
    ((lowerList d a gs).count .T, (lowerList d a gs).count .TOFF) = ((gs.map cost).sum,0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have head := counts d a disj g ok.1
    have tail := ih ok.2
    simp only [Prod.mk.injEq] at head tail
    simp [lowerList,DynamicCircuit.count,head.1,head.2,tail.1,tail.2]

inductive Layout where
  | leaf (gates : List Physical)
  | seq (l r : Layout)

def Layout.good : Layout → Bool
  | .leaf xs => xs.all valid
  | .seq l r => l.good && r.good

def Layout.total : Layout → Nat
  | .leaf xs => (xs.map cost).sum
  | .seq l r => l.total + r.total

def Layout.compile {n : Nat} (d a : QRegister 50 n) : Layout → DynamicCircuit Unit n
  | .leaf xs => lowerList d a xs
  | .seq l r => .seq (l.compile d a) (r.compile d a)

theorem Layout.exactCount {n : Nat} (d a : QRegister 50 n) (disj : d.DisjointWires a)
    (p : Layout) (ok : p.good = true) :
    ((p.compile d a).count .T, (p.compile d a).count .TOFF) = (p.total,0) := by
  induction p with
  | leaf xs => exact countList d a disj xs ok
  | seq l r il ir =>
    simp only [Layout.good,Bool.and_eq_true] at ok
    have left := il ok.1
    have right := ir ok.2
    simp only [Prod.mk.injEq] at left right
    simp [Layout.compile,Layout.total,DynamicCircuit.count,left.1,left.2,right.1,right.2]
end QuantumComputation.Specs.ArcsinImpl.SixCarryCost
