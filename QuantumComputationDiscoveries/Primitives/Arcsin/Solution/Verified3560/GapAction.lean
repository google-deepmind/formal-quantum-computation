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

namespace QuantumComputation.Specs.ArcsinImpl.FourierGaps
open Function Operator Step

def away (q : Nat) := decide (q ≠ 23 ∧ q ≠ 24)
abbrev State := Fin 100 → Bool

theorem gapUpdate (ops : List Op102) (hs : ops.all (Op102.inSub away) = true)
    {m mf : State} (run : execList102 ops m = some mf) (b : Bool) :
    execList102 ops (update m 24 b) = some (update mf 24 b) ∧
    phaseList102 ops (update m 24 b) = phaseList102 ops m := by
  have inside (w : Fin 100) (hw : away w.val = true) : update m 24 b w = m w := by
    have ne : w ≠ 24 := fun e => by subst w; cases hw
    exact update_of_ne ne _ _
  obtain ⟨s, hr, hout, hin⟩ := execList102_congr_sub away ops hs run inside
  refine ⟨?_, phaseList102_congr_sub away ops hs run inside⟩
  rw [hr]
  congr 1
  funext w
  by_cases e : w = 24
  · subst w
    rw [hout 24 rfl, update_self, update_self]
  · rw [update_of_ne e]
    cases hw : away w.val with
    | true => exact hin w hw
    | false =>
      rw [hout w hw, update_of_ne e, execList102_outSub away hs run w hw]

theorem gapKraus {V : Type} [DecidableEq V] {n : Nat} [NeZero (2^n)]
    (v : V) (d a : QRegister 50 n) (hd : d.DisjointWires a)
    (ops : List Op102) (hs : ops.all (Op102.inSub away) = true) :
    ∃ R, LowerKraus (compileList102 v d a ops).compile R ∧
      ∀ (β : BitAssignment n) (m mf : State), execList102 ops m = some mf →
      ∀ b : Bool, R.mulVec (ket (update (lift102 d a β (fun k => b2z (m k))) (w25 d a 24) (b2z b))) =
        bitSign (b2z (phaseList102 ops m)) •
          ket (update (lift102 d a β (fun k => b2z (mf k))) (w25 d a 24) (b2z b)) := by
  obtain ⟨R, hk, hr, _⟩ := exists_lowerKraus_compileList102 v d a hd ops
  refine ⟨R, hk, ?_⟩
  intro β m mf h b
  obtain ⟨hrun, hphase⟩ := gapUpdate ops hs h b
  have he := hr β _ _ hrun
  rw [hphase] at he
  rw [update_lift102 d a hd β _ (by decide : 24 < 100), b2z_update,
      update_lift102 d a hd β _ (by decide : 24 < 100), b2z_update]
  exact he

theorem gapPreservesPair {ops : List Op102} (hs : ops.all (Op102.inSub away) = true)
    {m mf : State} (run : execList102 ops m = some mf) :
    mf 23 = m 23 ∧ mf 24 = m 24 :=
  ⟨execList102_outSub away hs run 23 rfl, execList102_outSub away hs run 24 rfl⟩

#print axioms gapKraus
end QuantumComputation.Specs.ArcsinImpl.FourierGaps
