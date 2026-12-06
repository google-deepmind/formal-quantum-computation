module

public import QuantumComputationDiscoveries.Primitives.Arcsin.Solution.Verified3560.SourceSlices

@[expose] public section

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option autoImplicit true

/- These proofs expose the early / late states hidden in the upstream slice theorems.
   The rest of the physical stash relay and the arithmetic proof follow PR #13. -/
namespace QuantumComputation.Specs.ArcsinImpl.StageReplacement
open RotationCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def updatedPre := newForward ++ (s2cOps ++ (S3A426.seqs.flatten ++ s3bOps))
def updatedPost := s5_4Ops ++ (s6aOps ++ newReturn)
def updatedMiddle :=
  hopOps 48 stash_pre ++ (updatedPre ++ (hopOps stash_pre stash_41 ++ (s4_1Ops ++
  (hopOps stash_41 stash_41p ++ (s4_1PostOps ++ (hopOps stash_41p stash_42_52c ++
  (stages4_2_to_5_2Core ++ (hopOps stash_42_52c stash_52p ++ (s5_2PostOps ++
  (hopOps stash_52p stash_53 ++ (s5_3Ops ++ (hopOps stash_53 stash_post ++
  (updatedPost ++ hopOps stash_post 48)))))))))))))
def updatedFull := s1Ops ++ updatedMiddle ++ s7Ops

theorem new_pre_no_stash : updatedPre.all (Op102.inSub (pNoStash stash_pre)) = true := by
  unfold updatedPre
  simp only [List.all_append, inNoStash_s2c, inNoStash_s3b]
  decide +kernel

theorem new_post_no_stash : updatedPost.all (Op102.inSub (pNoStash stash_post)) = true := by
  unfold updatedPost s5_4Ops
  simp only [List.all_append, all_inSub_flatten, inNoStash_s5_4, inNoStash_s6a]
  decide +kernel

theorem no_phase_updated_post : updatedPost.all Op102.noPhase = true := by
  unfold updatedPost s5_4Ops
  simp only [List.all_append, all_noPhase_flatten]
  decide +kernel

theorem updated_pre_slice {bit allM s4 : Nat} {fMask : Nat → Nat}
    {m1 m1a : Fin 100 → Bool} {tr0 tr2a tr2b tr2c tr3a tr3b : WTree}
    (clean : ∀ q : Fin 100, 50 ≤ q.val → m1a q = false)
    (hNew : runParPhaseSeq allM (fun j => if j < 16 then allM else 0)
      S3A426.seqs tr2c (fun tr => beqWTree tr tr3a) = true)
    (hs4 : s4 < 16)
    (hI0 : ParInv bit allM fMask m1 tr0 m1)
    (hm1a_ge25 : ∀ w : Fin 100, 25 ≤ w.val → m1a w = m1 w)
    (hfm_hi : ∀ i, 22 ≤ i → i < 24 → (fMask i).testBit bit = false)
    (hs4_bits : ∀ b < 4, (wGet tr2a (s4Wires2b.getD b 0)).testBit bit = s4.testBit b)
    (hrot16 : ∀ k < 16,
      (sliceVal 25 24 m1).testBit (s2bSrc s4 k) = uRotBit (sliceVal 25 24 m1) s4 k)
    (hrot6 : ∀ k, 16 ≤ k → k < 22 →
      (wGet tr2b (25 + k)).testBit bit = (sliceVal 25 24 m1).testBit (s2bSrc s4 k))
    (h2a : runParSeq allM fMask [s2aCertOps] tr0
      (fun tr => beqWTree tr tr2a && checkU24Restored tr0 tr && Nat.beq (wGet tr 62) 0) = true)
    (htr2b : (checkWTreeWF 7 tr2b &&
              checkEqList tr2b [47, 48] [wGet tr2a 47, wGet tr2a 48] &&
              checkEqList tr2b (rangeList 50 50) ((rangeList 50 50).map (wGet tr2a))) = true)
    (h2c : runParSeq allM (fun i => if i < 16 then allM else 0) [s2cOps] tr2b
      (fun tr => beqWTree tr tr2c) = true)
    (h3a : runParPhaseSeq allM (fun i => if i < 16 then allM else 0) s3aAllSeq tr2c
      (fun tr => beqWTree tr tr3a && checkZeroList tr
        [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 89, 90,
         94, 95, 96, 97, 98]) = true)
    (h3bPost : runParPhaseSeq allM (fun i => if i < 16 then allM else 0) [s3bPostOps] tr3a
      (fun tr => beqWTree tr tr3b && checkZeroList tr clean3bOut) = true) :
    ∃ m2b m3b : Fin 100 → Bool,
      execList102 updatedPre m1a = some m3b ∧
      phaseList102 updatedPre m1a = false ∧
      (∀ late, transferred m2b late → execList102 newReturn late =
        execList102 (s6bOps ++ s6cOps) late) ∧
      ParInv bit allM (fun j => if j < 16 then allM else 0) m2b tr2b m2b ∧
      m2b ⟨49, by decide⟩ = m1 ⟨49, by decide⟩ ∧
      (∀ k : Nat, (hk : k < 22) →
        m2b ⟨25 + k, by omega⟩ =
          m1 ⟨25 + s2bSrc s4 k, by have := s2bSrc_lt (s4 := s4) (k := k); omega⟩) ∧
      (∀ k : Nat, (hk : k < 16) → m2b ⟨25 + k, by omega⟩ = uRotBit (sliceVal 25 24 m1) s4 k) ∧
      (∀ w : Fin 100, w.val ∈ clean3bOut → m3b w = false) ∧
      ParInv bit allM (fun i => if i < 16 then allM else 0) m2b tr3b m3b ∧
      outVal102 m3b =
        (outVal102 m1a + getBits bit (bHi19Wires.map (wGet tr3a)) 0 19) % 33554432 := by
  have hI0a : ParInv bit allM fMask m1 tr0 m1a := hI0.congr_ge25 hm1a_ge25
  obtain ⟨tr2a', m2a, hex2a_cert, hlo2a, hI2a, hk2a⟩ := runParSeq_sound [s2aCertOps] hI0a h2a
  rw [List.flatten_cons, List.flatten_nil, List.append_nil] at hex2a_cert
  have hex2a : execList102 s2aOps m1a = some m2a := exec_s2aOps_of_cert hex2a_cert
  simp only [Bool.and_eq_true, Nat.beq_eq] at hk2a
  obtain ⟨⟨hbeq2a, hu24_2a⟩, hz62_2a⟩ := hk2a
  rw [beqWTree_sound _ _ hbeq2a] at hI2a hu24_2a hz62_2a
  have hm2a_u24 : ∀ i : Nat, (hi : i < 24) → m2a ⟨25 + i, by omega⟩ = m1 ⟨25 + i, by omega⟩ :=
    checkU24Restored_sound hI0 hI2a hu24_2a
  have hm2a_62 : m2a ⟨62, by decide⟩ = false := by
    obtain ⟨hpw, hfm0⟩ := isParWire_of_anc (fMask := fMask) (t := 62) (by decide) (by decide)
    rw [hI2a.hTracked ⟨62, by decide⟩ hpw (by rw [hfm0, Nat.zero_testBit]),
      hz62_2a, Nat.zero_testBit]
  obtain ⟨m2b, hex2b, hout2b, hm2b_49, hm2b_k, hm2b_16, hI2b⟩ :=
    exec_s2bOps hs4 hI2a hfm_hi hm2a_u24 hm2a_62 hs4_bits hrot16 hrot6 htr2b
  obtain ⟨tr2c', m2c, hex2c, hlo2c, hI2c, hk2c⟩ := runParSeq_sound [s2cOps] hI2b h2c
  rw [List.flatten_cons, List.flatten_nil, List.append_nil] at hex2c
  rw [beqWTree_sound _ _ hk2c] at hI2c
  obtain ⟨tr3a', m3a, hex3a, hph3a, hlo3a, hI3a, hk3a⟩ := runParPhaseSeq_sound s3aAllSeq hI2c h3a
  change execList102 s3aOps m2c = some m3a at hex3a
  change phaseList102 s3aOps m2c = false at hph3a
  simp only [Bool.and_eq_true] at hk3a
  rw [beqWTree_sound _ _ hk3a.1] at hI3a hk3a
  have hm3a_false : ∀ w : Fin 100,
      w.val ∈ [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 89, 90,
               94, 95, 96, 97, 98] →
      m3a w = false := by
    intro w hw
    have hall : ∀ x ∈ [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 89, 90,
        94, 95, 96, 97, 98], 50 ≤ x ∧ x < 100 := by
      decide
    have hr := hall w.val hw
    obtain ⟨hpw, hfm0⟩ :=
      isParWire_of_anc (fMask := fun i => if i < 16 then allM else 0) hr.1 w.isLt
    rw [hI3a.hTracked w hpw (by rw [hfm0, Nat.zero_testBit]),
        checkZeroList_sound
          [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 89, 90,
           94, 95, 96, 97, 98]
          hk3a.2 w.val hw,
        Nat.zero_testBit]
  obtain ⟨m3b_mid, hex3b_add, hI3b_mid, _, hout3b_mid⟩ :=
    checkAdder25_sound (by decide : 0 ≤ 25) s3bAdd_cert hI3a (fun _ h => by cases h) hm3a_false
  unfold adderStepVal25 at hout3b_mid
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.sub_zero,
    evalXWire, Bool.toNat_false, add_zero] at hout3b_mid
  rw [sumBits_bHi19Wires hI3a] at hout3b_mid
  obtain ⟨tr3b', m3b, hex3b_post, hph3b_post, hlo3b_post, hI3b, hk3b⟩ :=
    runParPhaseSeq_sound [s3bPostOps] hI3b_mid h3bPost
  rw [List.flatten_cons, List.flatten_nil, List.append_nil] at hex3b_post hph3b_post
  simp only [Bool.and_eq_true] at hk3b
  rw [beqWTree_sound _ _ hk3b.1] at hI3b hk3b
  have hm3b_clean : ∀ w : Fin 100, w.val ∈ clean3bOut → m3b w = false := by
    intro w hw
    have hall : ∀ x ∈ clean3bOut, 50 ≤ x ∧ x < 100 := by decide
    have hbnd := hall w.val hw
    obtain ⟨hpw, hfm0⟩ :=
      isParWire_of_anc (fMask := fun i => if i < 16 then allM else 0) hbnd.1 hbnd.2
    rw [hI3b.hTracked w hpw (by rw [hfm0, Nat.zero_testBit]),
        checkZeroList_sound clean3bOut hk3b.2 w.val hw, Nat.zero_testBit]
  have hout_2a : outVal102 m2a = outVal102 m1a := outVal102_congr hlo2a
  have hout_2c : outVal102 m2c = outVal102 m2b := outVal102_congr hlo2c
  have hout_3a : outVal102 m3a = outVal102 m2c := outVal102_congr hlo3a
  have hout_3b : outVal102 m3b = outVal102 m3b_mid := outVal102_congr hlo3b_post
  obtain ⟨early, oldF, newF, returning⟩ := rotation_windows m1a clean
  have observed : early = m2b := Option.some.inj (oldF.symm.trans (execList102_append_eq hex2a hex2b))
  subst early
  have returnEq : ∀ late, transferred m2b late → execList102 newReturn late =
      execList102 (s6bOps ++ s6cOps) late := by
    intro late valid
    obtain ⟨_, oldR, newR⟩ := returning late valid
    exact newR.trans oldR.symm
  have lookup := lookup_eq hI2c h3a hNew
  have new3a := lookup.1.trans hex3a
  refine ⟨m2b,m3b,?_,?_,returnEq,hI2b,hm2b_49,hm2b_k,hm2b_16,hm3b_clean,hI3b,?_⟩
  · exact execList102_append_eq newF (execList102_append_eq hex2c (execList102_append_eq
      new3a (execList102_append_eq hex3b_add hex3b_post)))
  · unfold updatedPre s3bOps
    rw [phaseList102_append _ _ newF, phaseList102_of_noPhase _ _ (by decide +kernel), Bool.false_xor,
        phaseList102_append _ _ hex2c, phaseList102_of_noPhase _ _ noPhase_s2c, Bool.false_xor,
        phaseList102_append _ _ new3a, lookup.2, hph3a, Bool.false_xor,
        phaseList102_append _ _ hex3b_add, phaseList102_of_noPhase _ _ noPhase_s3bAdd,
        Bool.false_xor, hph3b_post]
  · rw [hout_3b, hout3b_mid, hout_3a, hout_2c, hout2b, hout_2a]

theorem updated_post_slice {bit allM s4 : Nat} {fMask : Nat → Nat}
    {m1 m2b m53 : Fin 100 → Bool} {tr0 tr2b tr54In tr54Out tr6a tr6cIn : WTree}
    (returnEq : ∀ late, transferred m2b late → execList102 newReturn late = execList102 (s6bOps ++ s6cOps) late)
    (earlyInv : ParInv bit allM (fun j => if j < 16 then allM else 0) m2b tr2b m2b)
    (hTransfer : checkTransfer tr2b tr6a = true)
    (hs4 : s4 < 16)
    (hI0 : ParInv bit allM fMask m1 tr0 m1)
    (hfm_hi : ∀ i, 22 ≤ i → i < 24 → (fMask i).testBit bit = false)
    (hm2b_49 : m2b ⟨49, by decide⟩ = m1 ⟨49, by decide⟩)
    (hm2b_k : ∀ k : Nat, (hk : k < 22) →
      m2b ⟨25 + k, by omega⟩ =
        m1 ⟨25 + s2bSrc s4 k, by have := s2bSrc_lt (s4 := s4) (k := k); omega⟩)
    (hs4_bits6a : ∀ b < 4, (wGet tr6a (s4Wires6b.getD b 0)).testBit bit = s4.testBit b)
    (hrot6 : ∀ k, 16 ≤ k → k < 22 →
      (wGet tr2b (25 + k)).testBit bit = (sliceVal 25 24 m1).testBit (s2bSrc s4 k))
    (hI53 : ParInv bit allM (fun i => if i < 16 then allM else 0) m2b tr54In m53)
    (h54 : runParSeq allM (fun i => if i < 16 then allM else 0) s5_4Seq tr54In
      (fun tr => beqWTree tr tr54Out) = true)
    (h6a : runParSeq allM (fun i => if i < 16 then allM else 0) [s6aOps] tr54Out
      (fun tr => beqWTree tr tr6a &&
                 Nat.beq (wGet tr 62) 0 &&
                 checkEqList tr (rangeList 41 6) ((rangeList 41 6).map (wGet tr2b)) &&
                 checkEqList tr [47, 48] [wGet tr0 47, wGet tr0 48]) = true)
    (htr6cIn : (checkWTreeWF 7 tr6cIn &&
                checkEqList tr6cIn (rangeList 25 24) ((rangeList 25 24).map (wGet tr0)) &&
                checkEqList tr6cIn (rangeList 50 50) ((rangeList 50 50).map (wGet tr6a))) = true)
    (h6c : runParSeq allM fMask [s6cOps] tr6cIn
      (fun tr => beqWTree tr tr0 &&
                 checkU24Restored tr0 tr &&
                 checkZeroList tr zAnc52) = true) :
    ∃ m6c : Fin 100 → Bool,
      execList102 updatedPost m53 = some m6c ∧
      (∀ w : Fin 100, 25 ≤ w.val → m6c w = m1 w) ∧
      outVal102 m6c = outVal102 m53 := by
  obtain ⟨tr54', m54, hex54, hlo54, hI54, hk54⟩ := runParSeq_sound s5_4Seq hI53 h54
  change execList102 s5_4Ops m53 = some m54 at hex54
  rw [beqWTree_sound _ _ hk54] at hI54
  obtain ⟨tr6a', m6a, hex6a, hlo6a, hI6a, hk6a⟩ := runParSeq_sound [s6aOps] hI54 h6a
  rw [List.flatten_cons, List.flatten_nil, List.append_nil] at hex6a
  simp only [Bool.and_eq_true, Nat.beq_eq] at hk6a
  obtain ⟨⟨⟨hbeq6a, hz62_6a⟩, heq41⟩, heq47_48⟩ := hk6a
  rw [beqWTree_sound _ _ hbeq6a] at hI6a hz62_6a heq41 heq47_48
  have hm6a_62 : m6a ⟨62, by decide⟩ = false := by
    obtain ⟨hpw, hfm0⟩ :=
      isParWire_of_anc (fMask := fun i => if i < 16 then allM else 0) (t := 62)
        (by decide) (by decide)
    rw [hI6a.hTracked ⟨62, by decide⟩ hpw (by rw [hfm0, Nat.zero_testBit]),
      hz62_6a, Nat.zero_testBit]
  obtain ⟨m6b, hex6b, hout6b, hI6b⟩ :=
    exec_s6bOps hs4 hI0 hfm_hi hm2b_49 hm2b_k hI6a hm6a_62 hs4_bits6a heq41 heq47_48 hrot6 htr6cIn
  obtain ⟨tr6c', m6c, hex6c, hlo6c, hI6c, hk6c⟩ := runParSeq_sound [s6cOps] hI6b h6c
  rw [List.flatten_cons, List.flatten_nil, List.append_nil] at hex6c
  simp only [Bool.and_eq_true] at hk6c
  obtain ⟨⟨hbeq6c, hu24_6c⟩, hz52_6c⟩ := hk6c
  rw [beqWTree_sound _ _ hbeq6c] at hI6c hu24_6c hz52_6c
  have hm6c_u24 : ∀ i : Nat, (hi : i < 24) → m6c ⟨25 + i, by omega⟩ = m1 ⟨25 + i, by omega⟩ :=
    checkU24Restored_sound hI0 hI6c hu24_6c
  have hm6c_ge25 : ∀ w : Fin 100, 25 ≤ w.val → m6c w = m1 w := by
    intro w hw
    by_cases hw49 : w.val < 49
    · have hfin : w = ⟨25 + (w.val - 25), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, hm6c_u24 (w.val - 25) (by omega)]
    · by_cases hw_eq49 : w.val = 49
      · have hfin : w = ⟨49, by decide⟩ := Fin.ext hw_eq49
        rw [hfin, hI6c.hFree ⟨49, by decide⟩ (Or.inr rfl)]
      · obtain ⟨hpw, hfm0⟩ := isParWire_of_anc (fMask := fMask) (by omega) w.isLt
        have hmem : w.val ∈ zAnc52 := mem_zAnc52_iff.mpr ⟨by omega, w.isLt⟩
        rw [hI6c.hTracked w hpw (by rw [hfm0, Nat.zero_testBit]),
            hI0.hTracked w hpw (by rw [hfm0, Nat.zero_testBit])]
  have hout54 : outVal102 m54 = outVal102 m53 := outVal102_congr hlo54
  have hout6a : outVal102 m6a = outVal102 m54 := outVal102_congr hlo6a
  have hout6c : outVal102 m6c = outVal102 m6b := outVal102_congr hlo6c
  refine ⟨m6c, ?_, hm6c_ge25, ?_⟩
  · exact execList102_append_eq hex54 (execList102_append_eq hex6a
      ((returnEq m6a (source_transfer earlyInv hI6a hTransfer)).trans (execList102_append_eq hex6b hex6c)))
  · rw [hout6c, hout6b, hout6a, hout54]

theorem updated_middle_slice {start end_ cs_end j0 cnt allM : Nat}
    {cs : List (Nat × Nat × Nat × Nat)} {fmList : List Nat}
    {tr0 tr2a tr2b tr2c tr3a tr3b tr52 tr54In tr54Out tr6a tr6cIn : WTree}
    {m_in : Fin 100 → Bool}
    (hcubes : checkCubeSlice start cs_end cs allM fmList tr0 tr2a tr2b tr6a = true)
    (hleaf : checkSliceLeafMidConst start end_ j0 cnt cs tr3a tr3b = true)
    (h2a : runParSeq allM (fun i => fmList.getD i 0) [s2aCertOps] tr0
      (fun tr => beqWTree tr tr2a && checkU24Restored tr0 tr && Nat.beq (wGet tr 62) 0) = true)
    (htr2b : (checkWTreeWF 7 tr2b &&
              checkEqList tr2b [47, 48] [wGet tr2a 47, wGet tr2a 48] &&
              checkEqList tr2b (rangeList 50 50) ((rangeList 50 50).map (wGet tr2a))) = true)
    (h2c : runParSeq allM (fun i => if i < 16 then allM else 0) [s2cOps] tr2b
      (fun tr => beqWTree tr tr2c) = true)
    (h3a : runParPhaseSeq allM (fun i => if i < 16 then allM else 0) s3aAllSeq tr2c
      (fun tr => beqWTree tr tr3a && checkZeroList tr
        [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 89, 90,
         94, 95, 96, 97, 98]) = true)
    (h3bPost : runParPhaseSeq allM (fun i => if i < 16 then allM else 0) [s3bPostOps] tr3a
      (fun tr => beqWTree tr tr3b && checkZeroList tr clean3bOut) = true)
    (h41p : runParSeq allM (fun i => if i < 16 then allM else 0) [s4_1PostInnerOps] tr3b
      (fun tr => beqWTree tr (tr41pOf tr3b) &&
                 Nat.beq (wGet tr 86) 0 &&
                 Nat.beq (wGet tr 85) 0 &&
                 Nat.beq (wGet tr 52) 0 &&
                 Nat.beq (wGet tr 81) (wGet tr3b 81 ^^^ wGet tr3b 85) &&
                 checkEqList tr s41KeepWires (s41KeepWires.map (wGet tr3b))) = true)
    (h52 : runParSeq allM (fun i => if i < 16 then allM else 0) s5_2PostInnerSeq (tr41pOf tr3b)
      (fun tr => beqWTree tr tr52 &&
                 checkZeroList tr clean53Wires &&
                 checkEqList tr s52KeepWires (s52KeepWires.map (wGet tr3b))) = true)
    (htr54In : checkTrS54In allM tr3b tr52 tr54In = true)
    (h54 : runParSeq allM (fun i => if i < 16 then allM else 0) s5_4Seq tr54In
      (fun tr => beqWTree tr tr54Out) = true)
    (h6a : runParSeq allM (fun i => if i < 16 then allM else 0) [s6aOps] tr54Out
      (fun tr => beqWTree tr tr6a &&
                 Nat.beq (wGet tr 62) 0 &&
                 checkEqList tr (rangeList 41 6) ((rangeList 41 6).map (wGet tr2b)) &&
                 checkEqList tr [47, 48] [wGet tr0 47, wGet tr0 48]) = true)
    (htr6cIn : (checkWTreeWF 7 tr6cIn &&
                checkEqList tr6cIn (rangeList 25 24) ((rangeList 25 24).map (wGet tr0)) &&
                checkEqList tr6cIn (rangeList 50 50) ((rangeList 50 50).map (wGet tr6a))) = true)
    (h6c : runParSeq allM (fun i => fmList.getD i 0) [s6cOps] tr6cIn
      (fun tr => beqWTree tr tr0 &&
                 checkU24Restored tr0 tr &&
                 checkZeroList tr zAnc52) = true)
    (hNew : runParPhaseSeq allM (fun i => if i < 16 then allM else 0)
      S3A426.seqs tr2c (fun tr => beqWTree tr tr3a) = true)
    (hTransfer : checkTransfer tr2b tr6a = true)
    (hm_in_anc : ∀ i : Nat, (hi : i < 50) → m_in ⟨50 + i, by omega⟩ = false)
    (hstart : start ≤ sliceVal 25 24 (Function.update m_in ⟨48, by decide⟩ false))
    (hend : sliceVal 25 24 (Function.update m_in ⟨48, by decide⟩ false) < end_)
    (hend_cs : end_ ≤ cs_end) :
    ∃ m_out : Fin 100 → Bool,
      execList102 updatedMiddle m_in = some m_out ∧
      phaseList102 updatedMiddle m_in = false ∧
      (∀ w : Fin 100, 25 ≤ w.val → m_out w = m_in w) ∧
      outVal102 m_out =
        (outVal102 m_in +
          rawMidDelta25Slice j0 cnt
            (sliceVal 25 24 (Function.update m_in ⟨48, by decide⟩ false))) % 33554432 := by
  set m1 : Fin 100 → Bool := Function.update m_in ⟨48, by decide⟩ false
  have hm1_anc : ∀ i : Nat, (hi : i < 50) → m1 ⟨50 + i, by omega⟩ = false := by
    intro i hi; dsimp only [m1]
    rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega),
      hm_in_anc i hi]
  set u := sliceVal 25 24 m1
  have hu_lt24 : u < 16777216 := sumBits_lt 24 _
  obtain ⟨bit, us, ue, w, s4, hf, _, _, hus, hue, hs4, _, hfm_hi, hs4_bits, hrot16, hrot6, hI0⟩ :=
    checkCubeSlice_sound hcubes hm1_anc hstart (by omega)
  obtain ⟨L, hfl, hmem, hLus, hLue, hok_L⟩ :=
    checkSliceLeafMidConst_sound hleaf hstart hend hf hus hue
  obtain ⟨_, hz_le, hd_lt⟩ := ptPosOK25_all L hmem u hLus hLue
  obtain ⟨m2b, m3b, hex_pre, hph_pre, returnEq, earlyInv, hm2b_49, hm2b_k, hm2b_16, hm3b_clean, hI3b, hout3b⟩ :=
    updated_pre_slice (fun q h => by
      have := hm1_anc (q.val-50) (by omega)
      simpa [show 50 + (q.val-50) = q.val by omega] using this) hNew hs4 hI0 (fun _ _ => rfl) hfm_hi (fun b hb => (hs4_bits b hb).1)
      hrot16 hrot6 h2a htr2b h2c h3a h3bPost
  obtain ⟨hu_3b, hkv_3b, hlv0_3b, hlv_3b, hbase_eq⟩ :=
    checkLeafMidConst_sound hI3b hm2b_16 hok_L
  obtain ⟨m41, hex41, hnon41, h47_41, hval41⟩ := exec_s4_1Ops_init hm3b_clean
  have hm41_47 :
      xorControlsBool m3b s5_2PreControls (m41 ⟨47, by decide⟩) = m3b ⟨47, by decide⟩ := by
    rw [h47_41]; exact xorControlsBool_mask47_s41 m3b
  obtain ⟨st41Par, m41p, hex41p, hI41p, hm41_par_86, hm41_par_85, hm41_par_52, hm41_par_81,
      hm41_par_in, hm41p_86, hm41p_85, hm41p_52, hm41p_81, hm41p_ne86⟩ :=
    exec_s4_1PostOps_slice hI3b h41p hnon41 hm41_47
  obtain ⟨m52c, hex42_52c, hge25_52c, N_val, hN_narrow, hz52c⟩ :=
    exec_stages4_2_to_5_2Core hm3b_clean hnon41 hm41p_52 hm41p_85 hm41p_86 hm41p_ne86
      hu_3b (fun b hb => hkv_3b b (by omega)) hlv0_3b hlv_3b
  have hm52c_86 : m52c ⟨86, by decide⟩ = false :=
    (hge25_52c ⟨86, by decide⟩ (by decide)).trans hm41p_86
  have hm52c_85 : m52c ⟨85, by decide⟩ = false :=
    (hge25_52c ⟨85, by decide⟩ (by decide)).trans hm41p_85
  have hm52c_52 : m52c ⟨52, by decide⟩ = false :=
    (hge25_52c ⟨52, by decide⟩ (by decide)).trans hm41p_52
  have hm52c_81 : m52c ⟨81, by decide⟩ = xor (m3b ⟨81, by decide⟩) (m3b ⟨85, by decide⟩) :=
    (hge25_52c ⟨81, by decide⟩ (by decide)).trans hm41p_81
  have hm52c_agree :
      ∀ w : Fin 100, 25 ≤ w.val → w.val ∉ [47, 52, 69, 70, 71, 81, 85, 86] →
        m52c w = m3b w := by
    intro w hw25 hnot
    have hnot3 : w.val ∉ [52, 81, 85, 86] := by
      intro hm
      rcases (by simpa using hm : w.val = 52 ∨ w.val = 81 ∨ w.val = 85 ∨ w.val = 86)
        with h | h | h | h <;> exact hnot (by simp [h])
    have hsub : ∀ x ∈ [47, 69, 70, 71], x ∈ [47, 52, 69, 70, 71, 81, 85, 86] := by decide
    have hnot_b : w.val ∉ [47, 69, 70, 71] := fun h => hnot (hsub w.val h)
    exact (hge25_52c w hw25).trans ((hm41p_ne86 w hnot3).trans (hnon41 w hnot_b))
  have hm52c_47 :
      xorControlsBool m3b s5_2PreControls (m52c ⟨47, by decide⟩) = m3b ⟨47, by decide⟩ := by
    rw [hge25_52c ⟨47, by decide⟩ (by decide), hm41p_ne86 ⟨47, by decide⟩ (by decide), h47_41]
    exact xorControlsBool_mask47_s41 m3b
  obtain ⟨m52f, hex52p, hm52f_lt25, hm52f_blo4, hm52f_25_41, hm52f_clean, hm52f_keep, hm52f_49⟩ :=
    exec_s5_2PostOps_slice hI3b hI41p hm41_par_86 hm41_par_85 hm41_par_52 hm41_par_81
      hm41_par_in h52 hm52c_86 hm52c_85 hm52c_52 hm52c_81 hm52c_agree hm52c_47
  have hz3b : targVal z_w m3b =
      (outVal102 m1 + (33554432 - u) + u + getBits bit (bHi19Wires.map (wGet tr3a)) 0 19) %
        33554432 := by
    rw [targVal_z_w_eq_outVal102, hout3b]
    omega
  have hz52f : targVal z_w m52f =
      (targVal z_w m3b + (targVal b_lo4_w m41 + N_val) / 16) % 33554432 := by
    rw [targVal_z_w_eq_outVal102, outVal102_congr hm52f_lt25, ← targVal_z_w_eq_outVal102, hz52c]
  have hb52f : ∀ w : Fin 100, w.val ∈ b_lo4_w → m52f w = m41 w := by
    intro w hw
    have hge25 : 25 ≤ w.val ∧ w.val ∉ [52, 81, 85, 86] := by revert w hw; decide +kernel
    exact (hm52f_blo4 w hw).trans ((hge25_52c w hge25.1).trans (hm41p_ne86 w hge25.2))
  have hkeep52f : ∀ w : Fin 100, w.val ∉ badW_41_53 → m52f w = m3b w := by
    intro w hw
    have hmem102 : w.val ∈ rangeList 0 100 := mem_rangeList_iff.mpr ⟨by omega, w.isLt⟩
    rcases keepW54_props.2.2.1 w.val hmem102 hw with ⟨h25, h41⟩ | ⟨hkp, hnot3⟩
    · exact hm52f_25_41 w h25 h41
    · exact hm52f_keep w hkp hnot3
  have hcl53 : ∀ w : Fin 100, w.val ∈ clean_5_3 → m52f w = false :=
    fun w hw => hm52f_clean w (keepW54_props.2.2.2 w.val hw)
  obtain ⟨m53, hex53, hnon53, hbit47, hbit69, hbit70, hbit71,
      hm52, hm97, hm72, hm56, hm98, hm99, hz53⟩ :=
    exec_stage5_3_combine hz_le hd_lt hu_3b (fun b _ hb2 => hkv_3b b hb2)
      hN_narrow hbase_eq h47_41 hval41 hz3b hz52f hb52f hkeep52f hcl53
  have hI53 : ParInv bit allM (fun i => if i < 16 then allM else 0) m2b tr54In m53 :=
    checkTrS54In_sound hI3b hI41p h52 htr54In hm52f_25_41 hm52f_clean hm52f_keep hm52f_49
      hnon53 hbit47 hbit69 hbit70 hbit71 hm52 hm97 hm72 hm56 hm98 hm99
  obtain ⟨m6c, hex_post, hm6c_ge25, hout6c⟩ :=
    updated_post_slice returnEq earlyInv hTransfer hs4 hI0 hfm_hi hm2b_49 hm2b_k (fun b hb => (hs4_bits b hb).2)
      hrot6 hI53 h54 h6a htr6cIn h6c
  let s_pre : Fin 100 := ⟨stash_pre, by decide⟩
  let s_41 : Fin 100 := ⟨stash_41, by decide⟩
  let s_41p : Fin 100 := ⟨stash_41p, by decide⟩
  let s_42_52c : Fin 100 := ⟨stash_42_52c, by decide⟩
  let s_52p : Fin 100 := ⟨stash_52p, by decide⟩
  let s_53 : Fin 100 := ⟨stash_53, by decide⟩
  let s_post : Fin 100 := ⟨stash_post, by decide⟩
  have hs_in_pre : m_in s_pre = false := by
    have h50 : 50 ≤ stash_pre ∧ stash_pre - 50 < 50 := by decide
    have hfin : (⟨50 + (stash_pre - 50), by omega⟩ : Fin 100) = s_pre :=
      Fin.ext (by dsimp [s_pre]; omega)
    rw [← hfin]; exact hm_in_anc (stash_pre - 50) h50.2
  obtain ⟨mp0, hex_h0, hinv0⟩ := exec_swap48_relay (s0 := s_pre) (by decide) hs_in_pre
  obtain ⟨mp1, hex_c1, hinv1⟩ := exec_chunk_relay hinv0 new_pre_no_stash hex_pre
  have hs_41_ok : s_pre = s_41 ∨ m3b s_41 = false := Or.inr (hm3b_clean s_41 (by decide))
  obtain ⟨mp1h, hex_h1, hinv1h⟩ := exec_hop_relay hinv1 hs_41_ok
  obtain ⟨mp2, hex_c2, hinv2⟩ := exec_chunk_relay hinv1h inNoStash_41 hex41
  have hs_41p_ok : s_41 = s_41p ∨ m41 s_41p = false := Or.inl rfl
  obtain ⟨mp2h, hex_h2, hinv2h⟩ := exec_hop_relay hinv2 hs_41p_ok
  obtain ⟨mp3, hex_c3, hinv3⟩ := exec_chunk_relay hinv2h inNoStash_41p hex41p
  have hs_42_ok : s_41p = s_42_52c ∨ m41p s_42_52c = false := Or.inr hm41p_86
  obtain ⟨mp3h, hex_h3, hinv3h⟩ := exec_hop_relay hinv3 hs_42_ok
  obtain ⟨mp4, hex_c4, hinv4⟩ := exec_chunk_relay hinv3h inNoStash_42_52c hex42_52c
  have hs_52p_ok : s_42_52c = s_52p ∨ m52c s_52p = false :=
    Or.inr ((hge25_52c s_52p (by decide)).trans
      ((hm41p_ne86 s_52p (by decide)).trans
        ((hnon41 s_52p (by decide)).trans (hm3b_clean s_52p (by decide)))))
  obtain ⟨mp4h, hex_h4, hinv4h⟩ := exec_hop_relay hinv4 hs_52p_ok
  obtain ⟨mp5, hex_c5, hinv5⟩ := exec_chunk_relay hinv4h inNoStash_52p hex52p
  have hs_53_ok : s_52p = s_53 ∨ m52f s_53 = false := Or.inl rfl
  obtain ⟨mp5h, hex_h5, hinv5h⟩ := exec_hop_relay hinv5 hs_53_ok
  obtain ⟨mp6, hex_c6, hinv6⟩ := exec_chunk_relay hinv5h inNoStash_53 hex53
  have hs_post_ok : s_53 = s_post ∨ m53 s_post = false := Or.inl rfl
  obtain ⟨mp6h, hex_h6, hinv6h⟩ := exec_hop_relay hinv6 hs_post_ok
  obtain ⟨mp7, hex_c7, hinv7⟩ := exec_chunk_relay hinv6h new_post_no_stash hex_post
  have hm6c_48 : m6c ⟨48, by decide⟩ = false := by
    rw [hm6c_ge25 ⟨48, by decide⟩ (by decide)]
    dsimp only [m1]; exact Function.update_self ..
  have hex_end := exec_unswap48_relay hinv7 (by decide) hm6c_48
  set m_out := Function.update m6c ⟨48, by decide⟩ (m_in ⟨48, by decide⟩)
  have hex_mid_phys : execList102 updatedMiddle m_in = some m_out := by
    unfold updatedMiddle
    exact execList102_append_eq hex_h0 (execList102_append_eq hex_c1
      (execList102_append_eq hex_h1 (execList102_append_eq hex_c2
      (execList102_append_eq hex_h2 (execList102_append_eq hex_c3
      (execList102_append_eq hex_h3 (execList102_append_eq hex_c4
      (execList102_append_eq hex_h4 (execList102_append_eq hex_c5
      (execList102_append_eq hex_h5 (execList102_append_eq hex_c6
      (execList102_append_eq hex_h6 (execList102_append_eq hex_c7 hex_end)))))))))))))
  have hph_mid_phys : phaseList102 updatedMiddle m_in = false := by
    unfold updatedMiddle
    exact phaseList102_append_eq hex_h0 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c1
        ((phaseList102_chunk_relay hinv0 new_pre_no_stash hex_pre).trans hph_pre)
      (phaseList102_append_eq hex_h1 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c2 (phaseList102_of_noPhase _ _ noPhase_s4_1)
      (phaseList102_append_eq hex_h2 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c3 (phaseList102_of_noPhase _ _ noPhase_s4_1Post)
      (phaseList102_append_eq hex_h3 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c4 (phaseList102_of_noPhase _ _ noPhase_42_52c)
      (phaseList102_append_eq hex_h4 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c5 (phaseList102_of_noPhase _ _ noPhase_52p)
      (phaseList102_append_eq hex_h5 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c6 (phaseList102_of_noPhase _ _ noPhase_53)
      (phaseList102_append_eq hex_h6 (phaseList102_hopOps _ _ _)
      (phaseList102_append_eq hex_c7 (phaseList102_of_noPhase _ _ no_phase_updated_post)
        (phaseList102_hopOps _ _ _))))))))))))))
  have hm_out_ge25 : ∀ w : Fin 100, 25 ≤ w.val → m_out w = m_in w := by
    intro w hw
    by_cases hw48 : w = ⟨48, by decide⟩
    · subst hw48; dsimp only [m_out]; exact Function.update_self ..
    · dsimp only [m_out]
      rw [Function.update_of_ne hw48, hm6c_ge25 w hw]
      dsimp only [m1]; exact Function.update_of_ne hw48 ..
  have hout_m1 : outVal102 m1 = outVal102 m_in :=
    outVal102_congr (fun j hj =>
      Function.update_of_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega) _ _)
  have hout_mout : outVal102 m_out = outVal102 m6c :=
    outVal102_congr (fun j hj =>
      Function.update_of_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega) _ _)
  refine ⟨m_out, hex_mid_phys, hph_mid_phys, hm_out_ge25, ?_⟩
  unfold rawMidDelta25Slice
  rw [hfl, hout_mout, hout6c, ← targVal_z_w_eq_outVal102 m53, hz53, ← hout_m1]
  dsimp only
  omega

theorem updated_middle {m_in : Fin 100 → Bool}
    (hm1_anc : ∀ i : Nat, (hi : i < 50) → m_in ⟨50 + i, by omega⟩ = false)
    (hu_lt : sliceVal 25 24 (Function.update m_in ⟨48, by decide⟩ false) < 8388608) :
    ∃ m_out : Fin 100 → Bool,
      execList102 updatedMiddle m_in = some m_out ∧
      phaseList102 updatedMiddle m_in = false ∧
      (∀ w : Fin 100, 25 ≤ w.val → m_out w = m_in w) ∧
      outVal102 m_out =
        (outVal102 m_in +
          rawMidDelta25 (sliceVal 25 24 (Function.update m_in ⟨48, by decide⟩ false))) %
            33554432 := by
  set u := sliceVal 25 24 (Function.update m_in ⟨48, by decide⟩ false)
  unfold rawMidDelta25
  by_cases h0 : u < 3670016
  · rw [ite_eq_left h0]
    exact updated_middle_slice cubesSlice_0_cert leafMid_0_cert s2a_0_cert trS2b_0_cert s2c_0_cert
      s3a_0_cert s3bPost_0_cert s4_1PostInner_0_cert s5_2PostInner_0_cert
      trS54In_0_cert s5_4_0_cert s6a_0_cert
      trS6cIn_0_cert s6c_0_cert S3A426.slice0 transfer_0 hm1_anc (Nat.zero_le _) h0 (le_rfl)
  rw [ite_eq_right h0]
  by_cases h1 : u < 5767168
  · rw [ite_eq_left h1]
    exact updated_middle_slice cubesSlice_1_cert leafMid_1_cert s2a_1_cert trS2b_1_cert s2c_1_cert
      s3a_1_cert s3bPost_1_cert s4_1PostInner_1_cert s5_2PostInner_1_cert
      trS54In_1_cert s5_4_1_cert s6a_1_cert
      trS6cIn_1_cert s6c_1_cert S3A426.slice1 transfer_1 hm1_anc (by omega) h1 (le_rfl)
  rw [ite_eq_right h1]
  by_cases h2 : u < 7208960
  · rw [ite_eq_left h2]
    exact updated_middle_slice cubesSlice_2_cert leafMid_2_cert s2a_2_cert trS2b_2_cert s2c_2_cert
      s3a_2_cert s3bPost_2_cert s4_1PostInner_2_cert s5_2PostInner_2_cert
      trS54In_2_cert s5_4_2_cert s6a_2_cert
      trS6cIn_2_cert s6c_2_cert S3A426.slice2 transfer_2 hm1_anc (by omega) h2 (le_rfl)
  rw [ite_eq_right h2]
  by_cases h3 : u < 7995392
  · rw [ite_eq_left h3]
    exact updated_middle_slice cubesSlice_3_cert leafMid_3_cert s2a_3_cert trS2b_3_cert s2c_3_cert
      s3a_3_cert s3bPost_3_cert s4_1PostInner_3_cert s5_2PostInner_3_cert
      trS54In_3_cert s5_4_3_cert s6a_3_cert
      trS6cIn_3_cert s6c_3_cert S3A426.slice3 transfer_3 hm1_anc (by omega) h3 (le_rfl)
  rw [ite_eq_right h3]
  by_cases h4 : u < 8290304
  · rw [ite_eq_left h4]
    exact updated_middle_slice cubesSlice_4_cert leafMid_4_cert s2a_4_cert trS2b_4_cert s2c_4_cert
      s3a_4_cert s3bPost_4_cert s4_1PostInner_4_cert s5_2PostInner_4_cert
      trS54In_4_cert s5_4_4_cert s6a_4_cert
      trS6cIn_4_cert s6c_4_cert S3A426.slice4 transfer_4 hm1_anc (by omega) h4 (le_rfl)
  rw [ite_eq_right h4]
  by_cases h5 : u < 8376320
  · rw [ite_eq_left h5]
    exact updated_middle_slice cubesSlice_5_cert leafMid_5_cert s2a_5_cert trS2b_5_cert s2c_5_cert
      s3a_5_cert s3bPost_5_cert s4_1PostInner_5_cert s5_2PostInner_5_cert
      trS54In_5_cert s5_4_5_cert s6a_5_cert
      trS6cIn_5_cert s6c_5_cert S3A426.slice5 transfer_5 hm1_anc (by omega) h5 (le_rfl)
  rw [ite_eq_right h5]
  by_cases h6 : u < 8388096
  · rw [ite_eq_left h6]
    exact updated_middle_slice cubesSlice_6_cert leafMid_6_cert s2a_6_cert trS2b_6_cert s2c_6_cert
      s3a_6_cert s3bPost_6_cert s4_1PostInner_6_cert s5_2PostInner_6_cert
      trS54In_6_cert s5_4_6_cert s6a_6_cert
      trS6cIn_6_cert s6c_6_cert S3A426.slice6 transfer_6 hm1_anc (by omega) h6 (le_rfl)
  rw [ite_eq_right h6]
  exact updated_middle_slice cubesSlice_7_cert leafMid_7_cert s2a_7_cert trS2b_7_cert s2c_7_cert
    s3a_7_cert s3bPost_7_cert s4_1PostInner_7_cert s5_2PostInner_7_cert
    trS54In_7_cert s5_4_7_cert s6a_7_cert
    trS6cIn_7_cert s6c_7_cert S3A426.slice7 transfer_7 hm1_anc (by omega) hu_lt (by decide)

theorem updated_full_spec {m0 : Fin 100 → Bool}
    (hy_in : ∀ i : Nat, (hi : i < 25) → m0 ⟨25 + i, by omega⟩ = (sliceVal 25 25 m0).testBit i)
    (hanc : ∀ i : Nat, (hi : i < 50) → m0 ⟨50 + i, by omega⟩ = false) :
    ∃ m7 : Fin 100 → Bool,
      execList102 updatedFull m0 = some m7 ∧
      phaseList102 updatedFull m0 = false ∧
      (∀ w : Fin 100, 25 ≤ w.val → w.val < 50 → m7 w = m0 w) ∧
      (∀ w : Fin 100, 50 ≤ w.val → m7 w = false) ∧
      outVal102 m7 = (outVal102 m0 + z25Delta (sliceVal 25 25 m0)) % 33554432 := by
  obtain ⟨mB, m1, m1a, hexB, hexY, hexA, hex1, hmB_ge25, hm1a_ge25, hm1_49,
      hm1_anc, hm1_u24, hout1a⟩ :=
    exec_s1Ops hanc
  have hm1a_anc : ∀ i : Nat, (hi : i < 50) → m1a ⟨50 + i, by omega⟩ = false :=
    fun i hi => (hm1a_ge25 ⟨50 + i, by omega⟩ (by dsimp; omega)).trans (hm1_anc i hi)
  have hm1a_u : sliceVal 25 24 m1a = sliceVal 25 24 m1 := by
    unfold sliceVal
    refine sumBits_congr fun k hk => ?_
    have hkq : 25 + k < 100 := by omega
    rw [dite_eq_left hkq, dite_eq_left hkq]
    exact hm1a_ge25 ⟨25 + k, hkq⟩ (by dsimp; omega)
  have hm1b_u :
      sliceVal 25 24 (Function.update m1a ⟨48, by decide⟩ false) =
        sliceVal 25 24 m1 % 8388608 := by
    rw [sliceVal_update48_false, hm1a_u]
  have hm1b_lt : sliceVal 25 24 (Function.update m1a ⟨48, by decide⟩ false) < 8388608 := by
    rw [hm1b_u]; exact Nat.mod_lt _ (by decide)
  obtain ⟨m6d, hex_mid, hph_mid, hm6d_ge25_a, hout6d⟩ := updated_middle hm1a_anc hm1b_lt
  have hm6d_ge25 : ∀ w : Fin 100, 25 ≤ w.val → m6d w = m1 w :=
    fun w hw => (hm6d_ge25_a w hw).trans (hm1a_ge25 w hw)
  obtain ⟨m7, hex7, hm7_ge25, hout7⟩ := exec_s7Ops hanc hmB_ge25 hexY hm6d_ge25
  have hex_full : execList102 updatedFull m0 = some m7 := by
    unfold updatedFull
    rw [List.append_assoc]
    exact execList102_append_eq hex1 (execList102_append_eq hex_mid hex7)
  have hph_full : phaseList102 updatedFull m0 = false := by
    unfold updatedFull
    rw [List.append_assoc]
    exact phaseList102_append_eq hex1 (phaseList102_of_noPhase _ _ noPhase_s1)
      (phaseList102_append_eq hex_mid hph_mid (phaseList102_of_noPhase _ _ noPhase_s7))
  refine ⟨m7, hex_full, hph_full, fun w hw1 _ => hm7_ge25 w hw1, fun w hw50 => ?_, ?_⟩
  · rw [hm7_ge25 w (by omega)]
    have := hanc (w.val - 50) (by omega)
    simpa [show 50 + (w.val - 50) = w.val by omega] using this
  · set y := sliceVal 25 25 m0
    have hm0_49 : m0 ⟨49, by decide⟩ = y.testBit 24 := hy_in 24 (by decide)
    rw [hout7, hout6d, hout1a, hm1b_u, hm1_u24, hm0_49]
    have hcomb : (((if y.testBit 24 then 33554431 - outVal102 m0 else outVal102 m0) +
        s1AddVal (u24OfY y)) % 33554432 + rawMidDelta25 (u24OfY y % 8388608)) % 33554432 =
        ((if y.testBit 24 then 33554431 - outVal102 m0 else outVal102 m0) +
        rawDelta25 (u24OfY y)) % 33554432 := by
      unfold rawDelta25; omega
    rw [hcomb]
    unfold z25Delta u24OfY
    have hb_lt : outVal102 m0 < 33554432 := sumBits_lt 25 _
    have hD_lt : ∀ u, rawDelta25 u < 33554432 := rawDelta25_lt
    cases hs : y.testBit 24
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hu24_lt : u24OfY y < 16777216 := u24OfY_lt (sumBits_lt 25 _)
      unfold u24OfY at hu24_lt
      rw [ite_eq_right (by rw [hs]; exact Bool.false_ne_true)] at hu24_lt
      rw [Nat.mod_eq_of_lt hu24_lt]
    · simp only [↓reduceIte]
      exact sub_mod_sub_eq hb_lt (hD_lt _)


/-- Equality of successful execution, including all 100 wires and the path phase. -/
theorem updated_full_eq (m : Fin 100 → Bool)
    (clean : ∀ i : Nat, (hi : i < 50) → m ⟨50+i, by omega⟩ = false) :
    execList102 updatedFull m = execList102 fullK25Ops m ∧
    phaseList102 updatedFull m = phaseList102 fullK25Ops m := by
  have hy : ∀ i : Nat, (hi : i < 25) → m ⟨25+i, by omega⟩ = (sliceVal 25 25 m).testBit i :=
    fun i hi => (addr_bit m hi (by omega)).symm
  obtain ⟨a,ae,ap,ay,az,ao⟩ := updated_full_spec hy clean
  obtain ⟨b,be,bp,by_,bz,bo⟩ := exec_fullK25Ops hy clean
  have same : a = b := by
    funext w
    by_cases small : w.val < 25
    · have h := congrArg (fun n : Nat => n.testBit w.val) (ao.trans bo.symm)
      have sa := addr_bit a (start := 0) small (by omega)
      have sb := addr_bit b (start := 0) small (by omega)
      change (addr a 0 25).testBit w.val = (addr b 0 25).testBit w.val at h
      rw [sa,sb] at h
      simpa using h
    by_cases anc : 50 ≤ w.val
    · exact (az _ anc).trans (bz _ anc).symm
    · exact (ay _ (by omega) (by omega)).trans (by_ _ (by omega) (by omega)).symm
  exact ⟨ae.trans ((congrArg some same).trans be.symm), ap.trans bp.symm⟩

#print axioms updated_full_eq
end QuantumComputation.Specs.ArcsinImpl.StageReplacement
