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

namespace QuantumComputation.Specs.ArcsinImpl.EntryGuards

/-- Look for the first operation touching q. A guarded AND into q proves initial zero. -/
def firstClean (q : Nat) : List Op102 → Bool
  | [] => false
  | g :: gs =>
    if g.inSub (pNoStash q) then firstClean q gs else
      match g with
      | .and4t _ _ t => t == q
      | _ => false

theorem firstClean_sound (w : Fin 100) (ops : List Op102) {m n : Fin 100 → Bool}
    (hc : firstClean w.val ops = true) (h : execList102 ops m = some n) : m w = false := by
  induction ops generalizing m with
  | nil => cases hc
  | cons g gs ih =>
    cases hg : execOp102 m g with
    | none => simp [execList102, hg] at h
    | some u =>
      simp only [execList102, hg] at h
      simp only [firstClean] at hc
      split at hc
      next hsub =>
        have ho := execList102_outSub (pNoStash w.val) (ops := [g])
          (by simpa using hsub) (m := m) (m' := u) (by simp [execList102, hg]) w
          (by simp [pNoStash])
        exact ho ▸ ih hc h
      next =>
        cases g <;> try cases hc
        case and4t c d t =>
          simp only [beq_iff_eq] at hc
          rw [hc] at hg
          simp only [execOp102] at hg
          split at hg <;> try contradiction
          split at hg <;> first | assumption | contradiction

theorem wCleanCert : clean_4_3.all (fun q => firstClean q s4_3Ops) = true := by decide +kernel
theorem wavesCleanCert : (clean_5_3.erase 94).all (fun q => firstClean q s5_3Ops) = true := by decide +kernel

theorem wClean {m n : Fin 100 → Bool} (hr : execList102 s4_3Ops m = some n) :
    ∀ w : Fin 100, w.val ∈ clean_4_3 → m w = false :=
  fun w hw => firstClean_sound w _ (List.all_eq_true.mp wCleanCert _ hw) hr

theorem wavesClean {m n : Fin 100 → Bool} (hr : execList102 s5_3Ops m = some n) :
    ∀ w : Fin 100, w.val ∈ clean_5_3.erase 94 → m w = false :=
  fun w hw => firstClean_sound w _ (List.all_eq_true.mp wavesCleanCert _ hw) hr

#print axioms wClean
#print axioms wavesClean
end QuantumComputation.Specs.ArcsinImpl.EntryGuards
