module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.FourierRun
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.CleanLift

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.FourierRun
open FourierBridge SixCarryCost Operator
variable {V : Type} {n : Nat}

def compileWhole (v : V) (d a : QRegister 50 n) (pre : List Op102) (ps : List Pulse)
    (post : List Op102) : DynamicCircuit V n :=
  .seq (compileList102 v d a pre) (.seq (compileGroup v d a ps) (compileList102 v d a post))

def Pulse.expand : Pulse → List Physical
  | .carry r => carryWord r 23 24
  | .gap ops => ops.map Physical.op

def expandWhole (pre : List Op102) (ps : List Pulse) (post : List Op102) : List Physical :=
  pre.map Physical.op ++ entryWord 23 24 ++ ps.flatMap Pulse.expand ++ exitWord 23 24 ++ post.map Physical.op

private theorem run_split (xs ys : List Pulse) (m out : State) (bit : Bool)
    (hr : runAll (xs ++ ys) m = some (out,bit)) :
    ∃ t i j, runAll xs m = some (t,i) ∧ runAll ys t = some (out,j) ∧ bit = xor i j := by
  induction xs generalizing m bit with
  | nil => exact ⟨m,false,bit,rfl,hr,by simp⟩
  | cons p xs ih =>
    simp only [List.cons_append,runAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hr
    obtain ⟨⟨u,i⟩,hp,⟨⟨s,j⟩,ht,eq⟩⟩ := hr
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp eq
    obtain ⟨t,a,b,ha,hb,e⟩ := ih u j ht
    refine ⟨t,xor i a,b,?_,hb,?_⟩
    · simp [runAll,hp,ha]
    · rw [e]; cases i <;> cases a <;> cases b <;> rfl

theorem wholeKraus [DecidableEq V] [NeZero (2^n)] (v : V) (d a : QRegister 50 n)
    (hd : d.DisjointWires a) (pre : List Op102) (ps : List Pulse) (post : List Op102)
    (good : ps.all Pulse.good = true) (six : countCarries ps = 6) :
    ∃ R, LowerKraus (compileWhole v d a pre ps post).compile R ∧
      ∀ (β : BitAssignment n) (m mf : State) (phase : Bool),
        runAll ([.gap pre] ++ ps ++ [.gap post]) m = some (mf,phase) →
        R.mulVec (ket (lift d a β m)) = bitSign (b2z phase) • ket (lift d a β mf) := by
  obtain ⟨P,KP,actP,_⟩ := exists_lowerKraus_compileList102 v d a hd pre
  obtain ⟨Q,KQ,actQ⟩ := groupKraus v d a hd ps good six
  obtain ⟨U,KU,actU,_⟩ := exists_lowerKraus_compileList102 v d a hd post
  refine ⟨_,KP.qSeq (KQ.qSeq KU),?_⟩
  intro β m mf phase run
  obtain ⟨b,ij,k,hbefore,hpost,phase_eq⟩ := run_split _ _ _ _ _ run
  obtain ⟨a,i,j,hpre,hpulses,e⟩ := run_split _ _ _ _ _ hbefore
  have cap (ops : List Op102) (s t : State) (c : Bool)
      (h : runAll [.gap ops] s = some (t,c)) :
      execList102 ops s = some t ∧ c = phaseList102 ops s := by
    cases ex : execList102 ops s with
    | none => simp [runAll,Pulse.run,ex] at h
    | some s' =>
      simp [runAll,Pulse.run,ex] at h
      exact ⟨congrArg some h.1,h.2.symm⟩
  obtain ⟨ap,ip⟩ := cap pre m a i hpre
  obtain ⟨au,ku⟩ := cap post b mf k hpost
  subst i; subst k; subst ij; subst phase
  simp only [← Matrix.mulVec_mulVec,lift,actP β m a ap]
  rw [Matrix.mulVec_smul,actQ β _ _ _ hpulses,Matrix.mulVec_smul,Matrix.mulVec_smul]
  simp only [lift,actU β b mf au,smul_smul,b2z_xor,bitSign_add,mul_assoc]

theorem wholeClean [DecidableEq V] [NeZero (2^n)] (v : V) (d a : QRegister 50 n)
    (hd : d.DisjointWires a) (pre : List Op102) (ps : List Pulse) (post : List Op102)
    (good : ps.all Pulse.good = true) (six : countCarries ps = 6) (σ : Equiv.Perm (Fin (2^50)))
    (correct : ∀ β, localIdx a β = 0 → ∃ mf,
      runAll ([.gap pre] ++ ps ++ [.gap post]) (m0OfBeta d β) = some (mf,false) ∧
      lift d a β mf = writeReg β d (basisBits 50 (σ (localIdx d β)))) :
    RealizesCleanSubroutine d a hd (permutationUnitary σ)
      (compileWhole v d a pre ps post).compile := by
  obtain ⟨R,K,act⟩ := wholeKraus v d a hd pre ps post good six
  refine clean_of_basis_permutation d a hd σ K ?_
  intro β hc
  obtain ⟨mf,run,out⟩ := correct β hc
  have eq := act β _ _ _ run
  rw [out,show lift d a β (m0OfBeta d β) = β from lift102_m0OfBeta d a hd β hc] at eq
  simpa only [b2z_false,bitSign,↓reduceIte,one_smul] using eq

private theorem count_append (v : V) (d a : QRegister 50 n) {k : Nat} (g : PrimitiveGate k)
    (xs ys : List Physical) :
    (listWith v d a (xs ++ ys)).count g =
      (listWith v d a xs).count g + (listWith v d a ys).count g := by
  induction xs with
  | nil => simp [listWith,DynamicCircuit.count]
  | cons x xs ih => simp only [List.cons_append,listWith,DynamicCircuit.count,ih,Nat.add_assoc]

private theorem compileOpList (v : V) (d a : QRegister 50 n) (ops : List Op102) :
    listWith v d a (ops.map Physical.op) = compileList102 v d a ops := by
  induction ops with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,listWith,lowerWith,compileList102,ih]

private theorem count_block (v : V) (d a : QRegister 50 n) {k : Nat} (g : PrimitiveGate k)
    (ps : List Pulse) : (listWith v d a (ps.flatMap Pulse.expand)).count g =
      (compileAll v d a ps).count g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,count_append,ih,compileAll,DynamicCircuit.count]
    cases p with
    | carry r => rfl
    | gap ops => simp only [Pulse.compile,Pulse.expand,compileOpList]

theorem wholeCount (v : V) (d a : QRegister 50 n) {k : Nat} (g : PrimitiveGate k)
    (pre : List Op102) (ps : List Pulse) (post : List Op102) :
    (compileWhole v d a pre ps post).count g =
      (listWith v d a (expandWhole pre ps post)).count g := by
  simp only [compileWhole,compileGroup,DynamicCircuit.count,expandWhole,count_append,
    compileOpList,count_block,Nat.add_assoc]

theorem wholeBound (v : V) (d a : QRegister 50 n) (pre : List Op102) (ps : List Pulse) (post : List Op102) :
    (compileWhole v d a pre ps post).count .TOFF = 0 ∧
      (compileWhole v d a pre ps post).count .T ≤ ((expandWhole pre ps post).map cost).sum := by
  simpa only [wholeCount] using boundList v d a (expandWhole pre ps post)

#print axioms wholeKraus
#print axioms wholeClean
#print axioms wholeCount
#print axioms wholeBound
end QuantumComputation.Specs.ArcsinImpl.FourierRun
