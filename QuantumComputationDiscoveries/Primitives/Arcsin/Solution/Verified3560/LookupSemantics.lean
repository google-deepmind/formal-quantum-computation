module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.S3A426

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

namespace QuantumComputation.Specs.ArcsinImpl.StageReplacement

theorem states_eq {bit allM : Nat} {fMask : Nat → Nat} {m₀ m n : Fin 100 → Bool} {tr : WTree}
    (hm : ParInv bit allM fMask m₀ tr m) (hn : ParInv bit allM fMask m₀ tr n)
    (hlo : ∀ w : Fin 100, w.val < 25 → m w = n w) : m = n := by
  funext w
  by_cases lo : w.val < 25
  · exact hlo w lo
  by_cases special : w.val = 49
  · exact (hm.hFree w (.inr special)).trans (hn.hFree w (.inr special)).symm
  have bound := w.isLt
  have par : isParWire w.val = true := by
    simp only [isParWire, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  cases hmask : (getFMask fMask w.val).testBit bit with
  | false => exact (hm.hTracked w par hmask).trans (hn.hTracked w par hmask).symm
  | true =>
    have below : w.val < 49 := by
      by_contra hb
      simp [getFMask, hb] at hmask
    simp [getFMask, below] at hmask
    have free := Or.inl (b := w.val = 49) (And.intro (by omega : 25 ≤ w.val) (And.intro below hmask))
    exact (hm.hFree w free).trans (hn.hFree w free).symm

theorem lookup_eq {bit allM : Nat} {mask : Nat → Nat} {m₀ m : Fin 100 → Bool}
    {start out : WTree} (hI : ParInv bit allM mask m₀ start m)
    {extra : WTree → Bool}
    (hSrc : runParPhaseSeq allM mask s3aAllSeq start
        (fun tr => beqWTree tr out && extra tr) = true)
    (hNew : runParPhaseSeq allM mask S3A426.seqs start (fun tr => beqWTree tr out) = true) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m := by
  obtain ⟨ta, a, ea, pa, la, ia, ka⟩ := runParPhaseSeq_sound s3aAllSeq hI hSrc
  obtain ⟨tb, b, eb, pb, lb, ib, kb⟩ := runParPhaseSeq_sound S3A426.seqs hI hNew
  simp only [Bool.and_eq_true] at ka
  have ha := beqWTree_sound _ _ ka.1
  have hb := beqWTree_sound _ _ kb
  rw [ha] at ia
  rw [hb] at ib
  have same := states_eq ib ia (fun w h => (lb w h).trans (la w h).symm)
  exact ⟨eb.trans ((congrArg some same).trans ea.symm), pb.trans pa.symm⟩

theorem lookup_slice0 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_0 (fMaskRotSlice 0) m₀ trS2c_0 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_0_cert S3A426.slice0

theorem lookup_slice1 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_1 (fMaskRotSlice 1) m₀ trS2c_1 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_1_cert S3A426.slice1

theorem lookup_slice2 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_2 (fMaskRotSlice 2) m₀ trS2c_2 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_2_cert S3A426.slice2

theorem lookup_slice3 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_3 (fMaskRotSlice 3) m₀ trS2c_3 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_3_cert S3A426.slice3

theorem lookup_slice4 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_4 (fMaskRotSlice 4) m₀ trS2c_4 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_4_cert S3A426.slice4

theorem lookup_slice5 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_5 (fMaskRotSlice 5) m₀ trS2c_5 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_5_cert S3A426.slice5

theorem lookup_slice6 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_6 (fMaskRotSlice 6) m₀ trS2c_6 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_6_cert S3A426.slice6

theorem lookup_slice7 {bit : Nat} {m₀ m : Fin 100 → Bool}
    (hI : ParInv bit allM_7 (fMaskRotSlice 7) m₀ trS2c_7 m) :
    execList102 S3A426.seqs.flatten m = execList102 s3aOps m ∧
      phaseList102 S3A426.seqs.flatten m = phaseList102 s3aOps m :=
  lookup_eq hI s3a_7_cert S3A426.slice7

#print axioms lookup_slice0
end QuantumComputation.Specs.ArcsinImpl.StageReplacement
