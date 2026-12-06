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

namespace QuantumComputation.Specs.ArcsinImpl.Waves
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Mem := Fin 100 → Bool
def target : List Nat := [47,69,70,71] ++ List.range 25
def clean : List Nat := clean_5_3.erase 94
def Clean (m : Mem) := ∀ w : Fin 100, w.val ∈ clean → m w = false
def Outside (m n : Mem) := ∀ w : Fin 100, w.val ∉ target → m w = n w
private theorem clean_disjoint : clean.all (fun w => !target.contains w) = true := by decide +kernel
theorem clean_of_outside {m n : Mem} (h : Outside n m) (hc : Clean m) : Clean n := by
  intro w hw
  have hd := List.all_eq_true.mp clean_disjoint w.val hw
  have hnot : w.val ∉ target := by simpa using hd
  rw [h w hnot, hc w hw]

private theorem bits_of_val (ws : List Nat) (m n : Mem) (h : targVal ws m = targVal ws n) :
    ∀ q : Fin 100, q.val ∈ ws → m q = n q := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro q hq
    simp only [targVal] at h
    by_cases hw : w < 100
    · simp only [dite_eq_left hw] at h
      cases hm : m ⟨w, hw⟩ <;> cases hn : n ⟨w, hw⟩ <;>
        simp only [hm, hn, Bool.cond_false, Bool.cond_true] at h
      all_goals try omega
      all_goals
        rcases List.mem_cons.mp hq with hq | hq
        · have eq : q = ⟨w, hw⟩ := Fin.ext hq
          simp [eq, hm, hn]
        · exact ih (by omega) q hq
    · simp only [dite_eq_right hw, Bool.cond_false] at h
      rcases List.mem_cons.mp hq with hq | hq
      · have := q.isLt; omega
      · exact ih (by omega) q hq

theorem mem_eq {m n : Mem} (h : Outside m n) (hv : targVal target m = targVal target n) : m = n := by
  funext w
  by_cases hw : w.val ∈ target
  · exact bits_of_val target m n hv w hw
  · exact h w hw

def Shift (ops : List Op102) (delta : Mem → Nat) : Prop :=
  (∀ m n, Outside m n → delta m = delta n) ∧
  ∀ m, Clean m → ∃ n, execList102 ops m = some n ∧ Outside n m ∧
    targVal target n = (targVal target m + delta m) % (2 ^ target.length)

theorem shift_of_cert (ops : List Op102) (ds : List (Nat × Nat)) (bag : List (List Nat)) (steps : List BagStep)
    (cert : checkStageSymMod 141 clean target ops ds (addMasksZero (wireMasks target) bag) steps = true)
    (disj : bagDisjoint target bag = true) :
    Shift ops (fun m => evalBag 141 (buildSymEnv 141 m ds) bag) := by
  refine ⟨fun m n h => evalBag_congr_disjoint (by decide) (by decide) h bag disj, ?_⟩
  intro m hc
  obtain ⟨n,he,hn,hv⟩ := checkStageSymMod_sound cert hc
  refine ⟨n,he,hn,?_⟩
  rw [evalBag_addMasksZero, evalMasksVal_wireMasks (by decide) target (by decide)] at hv
  simpa only [Nat.add_comm] using hv

theorem Shift.append {a b d e} (ha : Shift a d) (hb : Shift b e) :
    Shift (a ++ b) (fun m => d m + e m) := by
  refine ⟨fun m n h => congrArg₂ Nat.add (ha.1 m n h) (hb.1 m n h), ?_⟩
  intro m hc
  obtain ⟨t,ht,hot,hvt⟩ := ha.2 m hc
  obtain ⟨n,hn,hon,hvn⟩ := hb.2 t (clean_of_outside hot hc)
  refine ⟨n,execList102_append_eq ht hn,fun w hw => (hon w hw).trans (hot w hw),?_⟩
  rw [hvn,hvt,hb.1 t m hot,Nat.mod_add_mod,Nat.add_assoc]

theorem shifts_same {a b d e} (ha : Shift a d) (hb : Shift b e) (hf : ∀ m, d m = e m)
    (m : Mem) (hc : Clean m) : execList102 a m = execList102 b m := by
  obtain ⟨t,ht,hot,hvt⟩ := ha.2 m hc
  obtain ⟨n,hn,hon,hvn⟩ := hb.2 m hc
  rw [ht,hn]
  exact congrArg some (mem_eq (fun w hw => (hot w hw).trans (hon w hw).symm) (by rw [hvt,hvn,hf]))
end QuantumComputation.Specs.ArcsinImpl.Waves
