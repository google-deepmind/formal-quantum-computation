module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.RotationSemantics

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.StageReplacement
set_option maxHeartbeats 0

def checkTransfer (early late : WTree) : Bool :=
  (List.range 100).all (fun n =>
    if 41 ≤ n ∧ n ≠ 48 ∧ n ≠ 49 then
      Nat.beq (wGet late n) (((origin n).map (wGet early)).getD 0) else true)

theorem origin_high : ∀ q s : Fin 100, 41 ≤ q.val → origin q.val = some s.val → 41 ≤ s.val :=
  by decide +kernel

theorem upper_tracked_mask (allM : Nat) (q : Fin 100) (h : 41 ≤ q.val) :
    getFMask (fun i => if i < 16 then allM else 0) q.val = 0 := by
  by_cases hb : q.val < 49
  · have hs : ¬ q.val - 25 < 16 := by omega
    simp [getFMask, hb, hs]
  · simp [getFMask, hb]

theorem source_transfer {allM bit : Nat} {early late : Fin 100 → Bool} {a b : WTree}
    (ei : ParInv bit allM (fun j => if j < 16 then allM else 0) early a early)
    (li : ParInv bit allM (fun j => if j < 16 then allM else 0) early b late)
    (checked : checkTransfer a b = true) : transferred early late := by
  intro q hq
  unfold dataOrHelper at hq
  by_cases lo : q.val < 41
  · have ge : 25 ≤ q.val := by omega
    have top : q.val < 48 := by omega
    have masked : q.val - 25 < 16 := by omega
    have val := li.hFree q (Or.inl ⟨ge,by omega,by simpa only [ite_eq_left masked] using li.hAll⟩)
    simpa [origin, ge, top, wireValue] using val
  have ge : 41 ≤ q.val := by omega
  have par : isParWire q.val = true := by
    have bnd := q.isLt
    simp only [isParWire, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  have lb := li.hTracked q par (by rw [upper_tracked_mask _ _ ge, Nat.zero_testBit])
  unfold checkTransfer at checked
  have ok := List.all_eq_true.mp checked q.val (List.mem_range.mpr q.isLt)
  have cond : 41 ≤ q.val ∧ q.val ≠ 48 ∧ q.val ≠ 49 := by omega
  simp only [ite_eq_left cond, Nat.beq_eq] at ok
  have ct := ok
  rw [lb, ct]
  cases he : origin q.val with
  | none => simp
  | some s =>
    have hb := origin_bound q
    simp [he] at hb
    let sw : Fin 100 := ⟨s,hb⟩
    have sv := origin_valid q sw he
    have hi := origin_high q sw ge he
    have st := ei.hTracked sw sv.1 (by rw [upper_tracked_mask _ _ hi, Nat.zero_testBit])
    simpa [wireValue, hb, sw] using st.symm

theorem transfer_0 : checkTransfer trS2b_0 trS6aOut_0 = true := by decide +kernel

theorem transfer_1 : checkTransfer trS2b_1 trS6aOut_1 = true := by decide +kernel

theorem transfer_2 : checkTransfer trS2b_2 trS6aOut_2 = true := by decide +kernel

theorem transfer_3 : checkTransfer trS2b_3 trS6aOut_3 = true := by decide +kernel

theorem transfer_4 : checkTransfer trS2b_4 trS6aOut_4 = true := by decide +kernel

theorem transfer_5 : checkTransfer trS2b_5 trS6aOut_5 = true := by decide +kernel

theorem transfer_6 : checkTransfer trS2b_6 trS6aOut_6 = true := by decide +kernel

theorem transfer_7 : checkTransfer trS2b_7 trS6aOut_7 = true := by decide +kernel

end QuantumComputation.Specs.ArcsinImpl.StageReplacement
