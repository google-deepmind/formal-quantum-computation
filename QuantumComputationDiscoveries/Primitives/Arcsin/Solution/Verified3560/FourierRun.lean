module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.FourierWords
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.GapAction

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.FourierRun
open FourierBridge SixCarryCost Operator Function
abbrev State := Fin 100 → Bool

def addCarryState (r : Fin 100) (m : State) : State :=
  update (update m 23 (xor (m 23) (m r))) 24 (xor (m 24) (m r && m 23))

theorem addCarryState_high_first (r : Fin 100) (m : State) :
    addCarryState r m =
      update (update m 24 (xor (m 24) (m r && m 23))) 23 (xor (m 23) (m r)) :=
  Function.update_comm (by decide : (23 : Fin 100) ≠ 24) _ _ _

def counterValue (m : State) : Nat := (m 23).toNat + 2 * (m 24).toNat

theorem addCarryState_mod_four (r : Fin 100) (m : State) :
    counterValue (addCarryState r m) = (counterValue m + (m r).toNat) % 4 := by
  simp only [counterValue,addCarryState,Function.update_of_ne (by decide : (23 : Fin 100) ≠ 24),
    Function.update_self]
  cases m 23 <;> cases m 24 <;> cases m r <;> decide

noncomputable abbrev lift {n : Nat} (d a : QRegister 50 n) (β : BitAssignment n) (m : State) :=
  lift102 d a β (fun k => b2z (m k))

theorem liftCarry {n : Nat} (d a : QRegister 50 n) (hd : d.DisjointWires a)
    (β : BitAssignment n) (r : Fin 100) (m : State) :
    FourierBridge.addCarry (w25 d a r.val) (w25 d a 23) (w25 d a 24) (lift d a β m) =
      lift d a β (addCarryState r m) := by
  simp only [FourierBridge.addCarry,lift,addCarryState,lift102_apply_w25 d a hd β _ (by decide : 23 < 100),
    lift102_apply_w25 d a hd β _ (by decide : 24 < 100),lift102_apply_w25 d a hd β _ r.isLt,
    ← b2z_and,← b2z_xor,update_lift102 d a hd β _ (by decide : 23 < 100),
    update_lift102 d a hd β _ (by decide : 24 < 100),b2z_update]
  rfl

inductive Pulse where
  | carry (r : Fin 100)
  | gap (ops : List Op102)

def Pulse.good : Pulse → Bool
  | .carry r => decide (r.val ≠ 23 ∧ r.val ≠ 24)
  | .gap ops => ops.all (Op102.inSub FourierGaps.away)

def Pulse.ticks : Pulse → Nat
  | .carry _ => 1
  | .gap _ => 0

def countCarries : List Pulse → Nat
  | [] => 0
  | p :: ps => p.ticks + countCarries ps

def Pulse.run (p : Pulse) (m : State) : Option (State × Bool) :=
  match p with
  | .carry r => some (addCarryState r m, false)
  | .gap ops => (execList102 ops m).map (fun t => (t,phaseList102 ops m))

def runAll : List Pulse → State → Option (State × Bool)
  | [], m => some (m,false)
  | p :: ps, m => do
    let (t, i) ← p.run m
    let (s, j) ← runAll ps t
    return (s, xor i j)

theorem run_carry_cons (r : Fin 100) (tail : List Pulse) (m t : State) (bit : Bool)
    (rest : runAll tail (addCarryState r m) = some (t,bit)) :
    runAll (.carry r :: tail) m = some (t,bit) := by
  simp [runAll,Pulse.run,rest]

theorem run_gap_cons (ops : List Op102) (tail : List Pulse) (m t s : State) (bit : Bool)
    (gap : execList102 ops m = some t) (rest : runAll tail t = some (s,bit)) :
    runAll (.gap ops :: tail) m = some (s,xor (phaseList102 ops m) bit) := by
  simp [runAll,Pulse.run,gap,rest]

variable {V : Type} {n : Nat}

def Pulse.compile (p : Pulse) (v : V) (d a : QRegister 50 n) : DynamicCircuit V n :=
  match p with
  | .carry r => listWith v d a (carryWord r 23 24)
  | .gap ops => compileList102 v d a ops

def compileAll (v : V) (d a : QRegister 50 n) : List Pulse → DynamicCircuit V n
  | [] => .identity
  | p :: ps => .seq (p.compile v d a) (compileAll v d a ps)

def compileGroup (v : V) (d a : QRegister 50 n) (ps : List Pulse) : DynamicCircuit V n :=
  .seq (listWith v d a (entryWord 23 24))
    (.seq (compileAll v d a ps) (listWith v d a (exitWord 23 24)))

noncomputable abbrev counterFrame (d a : QRegister 50 n) (β : BitAssignment n)
    (k : Nat) (m : State) :=
  frame (w25 d a 23) (w25 d a 24) (omega8_inv ^ k) (lift d a β m)

variable [DecidableEq V] [NeZero (2^n)]

omit [NeZero (2^n)] in
private theorem wne (d a : QRegister 50 n) (hd : d.DisjointWires a)
    {i j : Nat} (hi : i < 100) (hj : j < 100) (h : i ≠ j) : w25 d a i ≠ w25 d a j :=
  fun eq => h (hw25_inj d a hd hi hj eq)

theorem pulseKraus (v : V) (d a : QRegister 50 n) (hd : d.DisjointWires a) (p : Pulse)
    (good : p.good = true) :
    ∃ R, LowerKraus (p.compile v d a).compile R ∧
      ∀ (β : BitAssignment n) (k : Nat) (m mf : State) (phase : Bool), p.run m = some (mf,phase) →
        R.mulVec (counterFrame d a β k m) =
          bitSign (b2z phase) • counterFrame d a β (k + p.ticks) mf := by
  cases p with
  | carry r =>
    obtain ⟨hl, hz⟩ : r.val ≠ 23 ∧ r.val ≠ 24 := of_decide_eq_true good
    have K := carryWordKraus v d a r.val 23 24 (wne d a hd r.isLt (by decide) hz)
      (wne d a hd r.isLt (by decide) hl)
    refine ⟨_, K, ?_⟩
    intro β k m mf phase run
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj run)
    simp only [counterFrame,increment_frame _ _ _ _ _ (wne d a hd (by decide) (by decide) (by decide : 23 ≠ 24)),
      Pulse.ticks,pow_succ,liftCarry d a hd,b2z_false,bitSign,↓reduceIte,one_smul]
  | gap ops =>
    obtain ⟨R, K, act⟩ := FourierGaps.gapKraus v d a hd ops good
    refine ⟨R,K,?_⟩
    intro β k m mf phase run
    simp only [Pulse.run,Option.map_eq_some_iff] at run
    obtain ⟨t, hr, hp⟩ := run
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hp
    obtain ⟨hl,hz⟩ := FourierGaps.gapPreservesPair good hr
    simp only [Pulse.ticks,Nat.add_zero,counterFrame]
    refine transport _ _ R ?_ ?_ (act β m t hr false) (act β m t hr true)
    · simp only [lift,lift102_apply_w25 d a hd β _ (by decide : 23 < 100)]
      exact congrArg b2z hl.symm
    · simp only [lift,lift102_apply_w25 d a hd β _ (by decide : 24 < 100)]
      exact congrArg b2z hz.symm

theorem sequenceKraus (v : V) (d a : QRegister 50 n) (hd : d.DisjointWires a) (ps : List Pulse)
    (good : ps.all Pulse.good = true) :
    ∃ R, LowerKraus (compileAll v d a ps).compile R ∧
      ∀ (β : BitAssignment n) (k : Nat) (m mf : State) (phase : Bool), runAll ps m = some (mf,phase) →
        R.mulVec (counterFrame d a β k m) =
          bitSign (b2z phase) • counterFrame d a β (k + countCarries ps) mf := by
  induction ps with
  | nil =>
    refine ⟨1,lowerKraus_skip,?_⟩
    intro β k m mf phase run
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj run)
    simp [countCarries,bitSign,b2z_false,Matrix.one_mulVec]
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at good
    obtain ⟨A, KA, hA⟩ := pulseKraus v d a hd p good.1
    obtain ⟨B, KB, hB⟩ := ih good.2
    refine ⟨B*A,KA.qSeq KB,?_⟩
    intro β k m mf phase run
    simp only [runAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
    obtain ⟨⟨t,i⟩,ht,⟨⟨s,j⟩,hs,eq⟩⟩ := run
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp eq
    rw [← Matrix.mulVec_mulVec,hA β k m t i ht,Matrix.mulVec_smul,hB β _ t s j hs,
        smul_smul,b2z_xor,bitSign_add,countCarries,Nat.add_assoc]

/-- Every intervening measurement uses its own original adaptive circuit. One
    lower Kraus matrix works simultaneously on all successful classical runs
    and on all their superpositions, including entanglement with unused wires. -/
theorem groupKraus (v : V) (d a : QRegister 50 n) (hd : d.DisjointWires a) (ps : List Pulse)
    (good : ps.all Pulse.good = true) (six : countCarries ps = 6) :
    ∃ R, LowerKraus (compileGroup v d a ps).compile R ∧
      ∀ (β : BitAssignment n) (m mf : State) (phase : Bool), runAll ps m = some (mf,phase) →
        R.mulVec (ket (lift d a β m)) = bitSign (b2z phase) • ket (lift d a β mf) := by
  have h := wne d a hd (by decide) (by decide) (by decide : 23 ≠ 24)
  have L := entryWordKraus v d a 23 24 h
  have U := exitWordKraus v d a 23 24 h
  obtain ⟨R,K,act⟩ := sequenceKraus v d a hd ps good
  refine ⟨_,L.qSeq (K.qSeq U),?_⟩
  intro β m mf phase run
  have hact := act β 1 m mf phase run
  simp only [counterFrame,pow_one,six] at hact
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,enter_ket,hact,Matrix.mulVec_smul,leave_frame]

#print axioms groupKraus
end QuantumComputation.Specs.ArcsinImpl.FourierRun
