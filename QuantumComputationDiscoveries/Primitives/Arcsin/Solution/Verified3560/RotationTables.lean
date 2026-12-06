module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.RotationCertificate

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.StageReplacement
open RotationCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ones (d : Nat) := 2 ^ (2 ^ d) - 1

/-- Column j of the bit-packed truth table of all d-bit numbers. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, j => if j = d then ones d <<< (2^d)
    else let v := column d j; v ||| (v <<< (2^d))

def laneMask := ones 18
def free48 (j : Nat) := if j = 23 then laneMask else 0
def entry (lo q : Nat) : Nat :=
  if 25 ≤ q ∧ q < 30 then (if lo.testBit (q-25) then laneMask else 0)
  else if 30 ≤ q ∧ q < 48 then column 18 (q-30) else 0

def zeroTree : Nat → WTree
  | 0 => .leaf 0
  | d+1 => let z := zeroTree d; .node z z

def initial (lo : Nat) :=
  (List.range 23).foldl (fun tr j => wSet tr (25+j) (entry lo (25+j))) (zeroTree 7)

def pairs : List (Nat × Nat) := [(50,72),(51,69),(52,70),(53,71),(54,82),(55,81),
  (56,52),(57,83),(58,58),(59,56),(60,80),(61,85)]

/-- Physical source of an incoming data or flag wire in the inverse rotation. -/
def origin (q : Nat) : Option Nat :=
  if 25 ≤ q ∧ q < 48 then some q else (pairs.find? (fun p => p.2 == q)).map Prod.fst

def lateTree (f : WTree) :=
  let tr := (List.range 23).foldl (fun t j => wSet t (25+j) (wGet f (25+j))) (zeroTree 7)
  pairs.foldl (fun t p => wSet t p.2 (wGet f p.1)) tr

def startLayout (lo : Nat) : Bool :=
  checkWTreeWF 7 (initial lo) &&
    decide (∀ q : Fin 100, 25 ≤ q.val → wGet (initial lo) q.val = entry lo q.val)

def returnLayout (early : WTree) : Bool :=
  checkWTreeWF 7 (lateTree early) &&
    decide (∀ q : Fin 100, 25 ≤ q.val →
      wGet (lateTree early) q.val = ((origin q.val).map (wGet early)).getD 0)

def rotations (lo : Nat) : Bool :=
  let tr := initial lo
  let run := runParSeq laneMask free48
  run [s2aOps,s2bOps] tr fun old =>
    run [newForward] tr fun f =>
      beqWTree f old && returnLayout old &&
      run [s6bOps,s6cOps] (lateTree old) fun oldRet =>
        run [newReturn] (lateTree old) fun ret => beqWTree ret oldRet

theorem table_0 : (startLayout 0 && rotations 0) = true := by decide +kernel

theorem table_1 : (startLayout 1 && rotations 1) = true := by decide +kernel

theorem table_2 : (startLayout 2 && rotations 2) = true := by decide +kernel

theorem table_3 : (startLayout 3 && rotations 3) = true := by decide +kernel

theorem table_4 : (startLayout 4 && rotations 4) = true := by decide +kernel

theorem table_5 : (startLayout 5 && rotations 5) = true := by decide +kernel

theorem table_6 : (startLayout 6 && rotations 6) = true := by decide +kernel

theorem table_7 : (startLayout 7 && rotations 7) = true := by decide +kernel

theorem table_8 : (startLayout 8 && rotations 8) = true := by decide +kernel

theorem table_9 : (startLayout 9 && rotations 9) = true := by decide +kernel

theorem table_10 : (startLayout 10 && rotations 10) = true := by decide +kernel

theorem table_11 : (startLayout 11 && rotations 11) = true := by decide +kernel

theorem table_12 : (startLayout 12 && rotations 12) = true := by decide +kernel

theorem table_13 : (startLayout 13 && rotations 13) = true := by decide +kernel

theorem table_14 : (startLayout 14 && rotations 14) = true := by decide +kernel

theorem table_15 : (startLayout 15 && rotations 15) = true := by decide +kernel

theorem table_16 : (startLayout 16 && rotations 16) = true := by decide +kernel

theorem table_17 : (startLayout 17 && rotations 17) = true := by decide +kernel

theorem table_18 : (startLayout 18 && rotations 18) = true := by decide +kernel

theorem table_19 : (startLayout 19 && rotations 19) = true := by decide +kernel

theorem table_20 : (startLayout 20 && rotations 20) = true := by decide +kernel

theorem table_21 : (startLayout 21 && rotations 21) = true := by decide +kernel

theorem table_22 : (startLayout 22 && rotations 22) = true := by decide +kernel

theorem table_23 : (startLayout 23 && rotations 23) = true := by decide +kernel

theorem table_24 : (startLayout 24 && rotations 24) = true := by decide +kernel

theorem table_25 : (startLayout 25 && rotations 25) = true := by decide +kernel

theorem table_26 : (startLayout 26 && rotations 26) = true := by decide +kernel

theorem table_27 : (startLayout 27 && rotations 27) = true := by decide +kernel

theorem table_28 : (startLayout 28 && rotations 28) = true := by decide +kernel

theorem table_29 : (startLayout 29 && rotations 29) = true := by decide +kernel

theorem table_30 : (startLayout 30 && rotations 30) = true := by decide +kernel

theorem table_31 : (startLayout 31 && rotations 31) = true := by decide +kernel

theorem complete_tables (lo : Fin 32) : (startLayout lo.val && rotations lo.val) = true := by
  fin_cases lo
  · exact table_0
  · exact table_1
  · exact table_2
  · exact table_3
  · exact table_4
  · exact table_5
  · exact table_6
  · exact table_7
  · exact table_8
  · exact table_9
  · exact table_10
  · exact table_11
  · exact table_12
  · exact table_13
  · exact table_14
  · exact table_15
  · exact table_16
  · exact table_17
  · exact table_18
  · exact table_19
  · exact table_20
  · exact table_21
  · exact table_22
  · exact table_23
  · exact table_24
  · exact table_25
  · exact table_26
  · exact table_27
  · exact table_28
  · exact table_29
  · exact table_30
  · exact table_31

end QuantumComputation.Specs.ArcsinImpl.StageReplacement
