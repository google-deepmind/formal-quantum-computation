module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.RotationTables
public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.LookupSemantics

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
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem column_bit (d j i : Nat) (hj : j < d) :
    (column d j).testBit i = (decide (i < 2^d) && i.testBit j) := by
  induction d generalizing j i with
  | zero => omega
  | succ d ih =>
    by_cases equal : j = d
    · subst j
      simp only [column, ones]
      by_cases small : i < 2^d
      · simp [Nat.testBit_lt_two_pow small, Nat.not_le.mpr small]
      by_cases below : i < 2^(d+1)
      · have ge : 2^d ≤ i := by omega
        have rest : i - 2^d < 2^d := by rw [pow_succ] at below; omega
        simp [ge, rest, below, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge below]
      · have rest : ¬ i - 2^d < 2^d := by rw [pow_succ] at below; omega
        simp [below, rest]
    · have lt : j < d := by omega
      simp only [column, ite_eq_right equal, Nat.testBit_or, Nat.testBit_shiftLeft, ih _ _ lt]
      by_cases small : i < 2^d
      · have below : i < 2^(d+1) := by rw [pow_succ]; omega
        simp [small, below, Nat.not_le.mpr small]
      · have ge : 2^d ≤ i := by omega
        have fix : (i - 2^d).testBit j = i.testBit j := by
          have e : 2^d + (i-2^d) = i := by omega
          simpa only [e] using (Nat.testBit_two_pow_add_gt lt (i-2^d)).symm
        have below : i - 2^d < 2^d ↔ i < 2^(d+1) := by rw [pow_succ]; omega
        simp [small, ge, fix, below]

def addr (m : Fin 100 → Bool) (start width : Nat) := sliceVal start width m

theorem addr_bit (m : Fin 100 → Bool) {start width j : Nat} (h : j < width)
    (bound : start+j < 100) : (addr m start width).testBit j = m ⟨start+j,bound⟩ := by
  unfold addr sliceVal
  rw [sumBits_testBit _ _ _ h, dite_eq_left bound]

theorem addr_bound (m : Fin 100 → Bool) (start width : Nat) :
    addr m start width < 2^width := sumBits_lt _ _

theorem lane_bit {i : Nat} (h : i < 2^18) : laneMask.testBit i = true := by
  unfold laneMask ones
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem initial_sem (m : Fin 100 → Bool) (clean : ∀ q : Fin 100, 50 ≤ q.val → m q = false) :
    ParInv (addr m 30 18) laneMask free48 m (initial (addr m 25 5)) m := by
  let lo : Fin 32 := ⟨addr m 25 5, addr_bound m 25 5⟩
  have ct := complete_tables lo
  simp only [Bool.and_eq_true, startLayout, decide_eq_true_eq] at ct
  have high := addr_bound m 30 18
  have full := lane_bit high
  refine ⟨checkWTreeWF_sound _ _ ct.1.1, full, fun _ _ => rfl, ?_⟩
  intro q hq hmask
  have bounds := isParWire_bounds hq
  have layout := ct.1.2 q bounds.1
  change wGet (initial (addr m 25 5)) q.val = entry (addr m 25 5) q.val at layout
  rw [layout]
  by_cases low : q.val < 30
  · have jlt : q.val - 25 < 5 := by omega
    have e : 25 + (q.val - 25) = q.val := by omega
    have hb := addr_bit m (start := 25) jlt (by omega)
    simp only [e] at hb
    simp only [entry, ite_eq_left (And.intro bounds.1 low), hb]
    cases m q <;> simp [full]
  by_cases data : q.val < 48
  · have ge : 30 ≤ q.val := by omega
    have jlt : q.val - 30 < 18 := by omega
    have e : 30 + (q.val - 30) = q.val := by omega
    have hb := addr_bit m (start := 30) jlt (by omega)
    simp only [e] at hb
    have h262 : addr m 30 18 < 262144 := high
    simp [entry, low, ge, data, column_bit _ _ _ jlt, h262, hb]
  have not48 : q.val ≠ 48 := by
    intro he
    simp [getFMask, free48, he, full] at hmask
  have anc : 50 ≤ q.val := by omega
  simp [entry, low, data, clean _ anc]

def dataOrHelper (q : Nat) : Prop := (25 ≤ q ∧ q < 48) ∨ 50 ≤ q

def wireValue (m : Fin 100 → Bool) (q : Nat) : Bool :=
  if h : q < 100 then m ⟨q,h⟩ else false

def transferred (early late : Fin 100 → Bool) : Prop :=
  ∀ q : Fin 100, dataOrHelper q.val →
    late q = ((origin q.val).map (wireValue early)).getD false

theorem origin_valid : ∀ q s : Fin 100, origin q.val = some s.val →
    (isParWire s.val = true ∧ getFMask free48 s.val = 0) := by decide +kernel

theorem origin_bound : ∀ q : Fin 100, ((origin q.val).map (fun n => decide (n < 100))).getD true = true := by decide +kernel

theorem late_sem {bit : Nat} {m₀ early late : Fin 100 → Bool} {tr : WTree}
    (hI : ParInv bit laneMask free48 m₀ tr early)
    (hL : returnLayout tr = true) (transfer : transferred early late) :
    ParInv bit laneMask free48 late (lateTree tr) late := by
  simp only [returnLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  refine ⟨checkWTreeWF_sound _ _ hL.1, hI.hAll, fun _ _ => rfl, ?_⟩
  intro q par mask
  have bounds := isParWire_bounds par
  have not48 : q.val ≠ 48 := by
    intro he
    simp [getFMask, free48, he, hI.hAll] at mask
  have relevant : dataOrHelper q.val := by unfold dataOrHelper; omega
  rw [transfer _ relevant, hL.2 q bounds.1]
  cases he : origin q.val with
  | none => simp
  | some s =>
    have hb := origin_bound q
    simp [he] at hb
    have valid := origin_valid q ⟨s,hb⟩ he
    simp only [Option.map_some, Option.getD_some, wireValue, dite_eq_left hb]
    exact hI.hTracked ⟨s,hb⟩ valid.1 (by rw [valid.2, Nat.zero_testBit])

/-- Both concrete windows execute, with all 100 wires preserved across substitution.
    Outside the 23 address wires and the named side flags, data in each context is arbitrary. -/
theorem rotation_windows (m : Fin 100 → Bool) (clean : ∀ q : Fin 100, 50 ≤ q.val → m q = false) :
    ∃ early, execList102 (s2aOps ++ s2bOps) m = some early ∧
      execList102 newForward m = some early ∧
      ∀ late, transferred early late →
        ∃ out, execList102 (s6bOps ++ s6cOps) late = some out ∧
          execList102 newReturn late = some out := by
  let lo : Fin 32 := ⟨addr m 25 5, addr_bound m 25 5⟩
  have ct := complete_tables lo
  simp only [Bool.and_eq_true] at ct
  have cert := ct.2
  unfold rotations at cert
  obtain ⟨tr,early,eo,low,inv,k⟩ := runParSeq_sound _ (initial_sem m clean) cert
  obtain ⟨tr',ear,ef,low',inv',k'⟩ := runParSeq_sound _ (initial_sem m clean) k
  simp only [Bool.and_eq_true] at k'
  rw [beqWTree_sound _ _ k'.1.1] at inv'
  have eq := states_eq inv' inv (fun w h => (low' w h).trans (low w h).symm)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at eo ef
  refine ⟨early,eo,ef.trans (congrArg some eq),?_⟩
  intro late transfer
  have lateInv := late_sem inv k'.1.2 transfer
  obtain ⟨to',out,era,lo1,iv1,kk⟩ := runParSeq_sound _ lateInv k'.2
  obtain ⟨tn,r,erb,lo2,iv2,kr⟩ := runParSeq_sound _ lateInv kk
  rw [beqWTree_sound _ _ kr] at iv2
  have e := states_eq iv2 iv1 (fun w h => (lo2 w h).trans (lo1 w h).symm)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at era erb
  exact ⟨out,era,erb.trans (congrArg some e)⟩

#print axioms rotation_windows
end QuantumComputation.Specs.ArcsinImpl.StageReplacement
