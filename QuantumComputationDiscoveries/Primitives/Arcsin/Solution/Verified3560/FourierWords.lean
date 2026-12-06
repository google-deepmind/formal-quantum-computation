module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.FourierBridge
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.UniformCost

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.FourierBridge
open SixCarryCost Operator
variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero (2^n)]

def entryWord (l z : Nat) : List Physical :=
  [.h z, .t l, .op (.cx l z), .t z, .s z, .s z, .s z, .op (.cx l z)]
def carryWord (r l z : Nat) : List Physical :=
  [.t r, .op (.cx r z), .t z, .s z, .s z, .s z, .op (.cx r z), .op (.cx r l)]
def exitWord (l z : Nat) : List Physical :=
  [.t l,.s l,.s l,.s l,.op (.cx l z),.t z,.op (.cx l z),.s z,.s z,.s z,.h z]

def FourierWords_raw : Physical → Bool
  | .h _ | .s _ | .t _ | .op (.cx _ _) => true
  | _ => false

def FourierWords_decode (d a : QRegister 50 n) : Physical → Circuit n
  | .h q => Circuit.H (w25 d a q)
  | .s q => Circuit.S (w25 d a q)
  | .t q => Circuit.T (w25 d a q)
  | .op (.cx c t) => if h : w25 d a c ≠ w25 d a t then Circuit.CNOT _ _ h else .identity
  | _ => .identity

private theorem rawKraus (v : V) (d a : QRegister 50 n) (g : Physical) (ok : FourierWords_raw g = true) :
    LowerKraus (lowerWith v d a g).compile (FourierWords_decode d a g).eval.1 := by
  cases g with
  | h q | s q | t q => exact lowerKraus_circuit _
  | op g =>
    cases g with
    | cx c t =>
      simp only [lowerWith,Op102.compile,Op102.toStep,Step.compile,FourierWords_decode]
      split
      · exact lowerKraus_circuit _
      · exact lowerKraus_skip
    | _ => cases ok

private theorem rawListKraus (v : V) (d a : QRegister 50 n) (gs : List Physical)
    (ok : gs.all FourierWords_raw = true) :
    LowerKraus (listWith v d a gs).compile (Circuit.sequence (gs.map (FourierWords_decode d a))).eval.1 := by
  induction gs with
  | nil => exact lowerKraus_skip
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact (rawKraus v d a g ok.1).qSeq (ih ok.2)

theorem entryWordKraus (v : V) (d a : QRegister 50 n) (l z : Nat)
    (hlz : w25 d a l ≠ w25 d a z) :
    LowerKraus (listWith v d a (entryWord l z)).compile
      (enter (w25 d a l) (w25 d a z) hlz).eval.1 := by
  have K := rawListKraus v d a (entryWord l z) rfl
  convert K using 2
  simp only [entryWord,enter,partialCS,tInv,s3,List.map_cons,List.map_nil,
    Circuit.sequence_cons,Circuit.sequence_nil,FourierWords_decode,dite_eq_left hlz,
    Circuit.eval_seq,Circuit.eval_identity,one_mul,mul_assoc]

theorem carryWordKraus (v : V) (d a : QRegister 50 n) (r l z : Nat)
    (hrz : w25 d a r ≠ w25 d a z) (hrl : w25 d a r ≠ w25 d a l) :
    LowerKraus (listWith v d a (carryWord r l z)).compile
      (increment (w25 d a r) (w25 d a l) (w25 d a z) hrz hrl).eval.1 := by
  have K := rawListKraus v d a (carryWord r l z) rfl
  convert K using 2
  simp only [carryWord,increment,partialCS,tInv,s3,List.map_cons,List.map_nil,
    Circuit.sequence_cons,Circuit.sequence_nil,FourierWords_decode,dite_eq_left hrz,dite_eq_left hrl,
    Circuit.eval_seq,Circuit.eval_identity,one_mul,mul_assoc]

theorem exitWordKraus (v : V) (d a : QRegister 50 n) (l z : Nat)
    (hlz : w25 d a l ≠ w25 d a z) :
    LowerKraus (listWith v d a (exitWord l z)).compile
      (leave (w25 d a l) (w25 d a z) hlz).eval.1 := by
  have K := rawListKraus v d a (exitWord l z) rfl
  convert K using 2
  simp only [exitWord,leave,partialCSInv,tInv,s3,List.map_cons,List.map_nil,
    Circuit.sequence_cons,Circuit.sequence_nil,FourierWords_decode,dite_eq_left hlz,
    Circuit.eval_seq,Circuit.eval_identity,one_mul,mul_assoc]

#print axioms entryWordKraus
#print axioms carryWordKraus
#print axioms exitWordKraus
end QuantumComputation.Specs.ArcsinImpl.FourierBridge
