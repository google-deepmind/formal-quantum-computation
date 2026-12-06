/-
Copyright 2026 Contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCore145
public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.SevenGearWalk333

@[expose] public section

/-!
# `333`-Qubit (`Ancillas = 217`) Seven-Gear `(M = 47,487)` QPE Walk (`416,070,438,741`)

Drop-in replacement for `SevenGearWalk333` using the `-648 T/core` quarter-phase Givens cascade
(`v2ParamCore145Bundle`) across all `0 ≤ d ≤ 10` (`55`-AND `π145` super-reflections), keeping the
`d = 11` fine reflection and all `333` qubits unchanged:
- Qubits: `116` system + `217` clean ancillas = `333`.
- `TOFF` gates: `0`.
- `T` count: `1,249,460,777` (`-61,378,560 T` vs. `1,310,839,337`).
- Spacetime volume (`Q × T`): `416,070,438,741` (`-20,439,060,480`, `-4.68%` vs. `436,509,499,221`).
-/

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.P450V2SevenGearWalk333

open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator QProg Matrix Circuit Real HermitianMat CoherentAlias CleanDyn AliasPrep
open SelectSwapQROM
open BlockEncodingCore BlockEncodingCircuit
open TopIntegrationBridge Phase2MidSandwich ReordOuter13Bridge
open HGadgetPrepOutOuter8 Inner18Symp14Walk Pi145SOSPermBridge
open Inner18HadWSuperLegsA Inner18HadWSuperLegsB Inner18HadWSuperLegsC
open Inner18HadWSuperLegs MainLow27HGadget HadWMux23SOSBridge
open NoNegDNegSOSAndSuperWalk LowBitPi145Select Pi145CompactRouter
open Pi145CompactSelect24 BellAsymCore BellSuperLegSplice
open BellPersistCore BellPersistSuperWalk ThreeGearBellSuper
open TailShiftWindow46847 TailShiftBox TwoGearQPEPhase5
open PhaseBD11CompactCore SevenGearBondDefer Select55PureBridge
open MainInner18SuperWalk Inner18Bound322HGadgetQrom
open DihedralWalkQPE ApproxIqft16
open HadWStateMux25CompactA Outer8Pi145Compact2RotDyn StepAnfAndCoin14Core
open Cat11CompactPhase2Bridge ZeroRcHotPrepMid21Fast StepKeep9Symp14Data
open QuantizedFactoredMag30 TailShiftThreeGear MidReflCtxRetain
open CompactZeroCmp20OuterParam CompactTuned162StepZeroCmp20
open CompactCore145Bundle NoNegSelect57Pure
open SevenGearWalk333
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.QuarterPhase96TCore145
open
  _root_.QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.DihedralWalkQPE.MultiGearQPE
  (combARem)
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowV2Walk (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Section 1: Quarter-Phase `55`-AND `SELECT` Slice and Super-Reflection (`0 ≤ d ≤ 10`) -/

/-- `(159 - d)`-inner-scratch `Core145Bundle` (`compactCoreTCount d - 648` `T`, `0 TOFF`). -/
noncomputable abbrev v2Core145Bundle (d : ℕ) (hd : d ≤ 10) (oddPass : Bool) :
    Core145Bundle (159 - d) (compactCoreTCount d - 648)
      actFlip145 (orbitalOfPi14555 oddPass) (negMaskPi14555 oddPass) :=
  v2ParamCore145Bundle d hd actFlip145 (orbitalOfPi14555 oddPass) (negMaskPi14555 oddPass)

/-- Closed-form per-step `SELECT` `T` count (`-1,296 T` per walk step). -/
def v2BellSuperStep55TCount (d : ℕ) : ℕ := compactBellSuperStep55TCount d - 1296

theorem v2BellSuperStep55TCount_eq_core (d : ℕ) :
    (compactCoreTCount d - 648) + (compactCoreTCount d - 648) + 464 +
      4 * (2 * 14 + 41 + 41) = v2BellSuperStep55TCount d := by
  dsimp [v2BellSuperStep55TCount, compactBellSuperStep55TCount, compactCoreTCount]
  omega

/-- Computable `(160 - d)`-scratch single-pass `55`-AND `wNegIn`-free `SELECT` slice. -/
def v2Select55NoNegSliceDyn {Var : Type} {N sUb : ℕ} (d : ℕ) (hd : d ≤ 10) (oddPass : Bool)
    (hs : 160 - d ≤ sUb) (v : Var) (wOuter wInner2 : ℕ) (hGiPos : 0 < wInner2)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N) :
    DynamicCircuit Var N :=
  selectLowBit24NoNegCoreSliceDyn (kInner := 159 - d) (by omega)
    (v2StepCoreUnitDyn d hd actFlip145 (orbitalOfPi14555 oddPass) (negMaskPi14555 oddPass))
    stepsA55 (stepsB55 oddPass) (by omega) v wOuter wInner2 hGiPos rMain rScrUb

theorem cleanRealizesSetV2Select55NoNegSliceDyn {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sUb : ℕ} (d : ℕ) (hd : d ≤ 10) (oddPass : Bool) (hs : 160 - d ≤ sUb) (v : Var)
    (wOuter wInner2 : ℕ) (hGiPos : 0 < wInner2)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb) :
    ∃ selectCat : Unitary (2 ^ (nUB wOuter wInner2 + 11)),
      CleanRealizesSet v rScrUb.image (rMain.embedUnitary selectCat)
        (v2Select55NoNegSliceDyn d hd oddPass hs v wOuter wInner2 hGiPos rMain rScrUb) ∧
      PreservesWires (rMain.embedUnitary selectCat).1
        ((((rMain.compose (rUBInCat wOuter wInner2 11)).compose (rAllUB wOuter wInner2)).image) ∪
          rScrUb.image) ∧
      LowBitPi145Select.SelCatEqOuterInner wOuter wInner2 selectCat
        (select55NoNegPureUnitary oddPass wOuter wInner2) ∧
      LowBitPi145Select.SelCatEqOuterInner wOuter wInner2 selectCat⁻¹
        (select55NoNegPureUnitary oddPass wOuter wInner2)⁻¹ ∧
      SelectCatPi145OneBodyMidCoreComm selectCat ∧
      (∀ A : Operator (2 ^ wInner2),
        selectCat.1 * (rMidInnerInCat wOuter wInner2 11).embedMatrix A =
          (rMidInnerInCat wOuter wInner2 11).embedMatrix A * selectCat.1) := by
  rw [v2Select55NoNegSliceDyn, select55NoNegPureUnitary]
  exact cleanRealizesSet_selectLowBit24NoNegCoreSliceDyn (by omega)
    (v2Core145Bundle d hd oddPass).toGen stepsA55 (stepsB55 oddPass) specA55
    (specB55 oddPass) runSteps24StepsA55 (runSteps24StepsB55 oddPass)
    (specB55_borrows_false oddPass) (ctrl10_pair8_lt145 oddPass)
    (y12NoNegOfState2455_indep15 oddPass) (y12NoNegOf1555_of_ge126 oddPass) (by omega) v wOuter
    wInner2 hGiPos rMain rScrUb hdisj

/-- Computable `K`-step `55`-AND `(160 - d)`-scratch Bell-persistent super-reflection. -/
def v2BellSuperNoNeg2455Dyn {Var : Type} (d : ℕ) (hd : d ≤ 10)
    (bQPE wOuter wInner2 ko km mLow sUb K : ℕ) (hkOut : ko ≤ wOuter) (hkMid : km ≤ wInner2)
    (hGiPos : 0 < wInner2) (hs : 160 - d ≤ sUb)
    (hsIn : combARem wOuter wInner2 ko km - 2 ≤ 159 - d) (v : Var)
    (pOutFwd pOutBwd P_1 pTurn P_4 :
      DynamicCircuit Var (combQubitsAt bQPE wOuter wInner2 ko km mLow sUb)) :
    DynamicCircuit Var (combQubitsAt bQPE wOuter wInner2 ko km mLow sUb) :=
  bellSuperNoNeg24GenDyn (by omega)
    (v2StepCoreUnitDyn d hd actFlip145 (orbitalOfPi14555 false) (negMaskPi14555 false))
    (v2StepCoreUnitDyn d hd actFlip145 (orbitalOfPi14555 true) (negMaskPi14555 true))
    stepsA55 stepsBFwd55 stepsBBwd55 bQPE wOuter wInner2 ko km mLow sUb K hkOut hkMid hGiPos
    (by omega) hsIn v pOutFwd pOutBwd P_1 pTurn P_4

theorem count_v2BellSuperNoNeg2455Dyn_toff {Var : Type} (d : ℕ) (hd : d ≤ 10)
    (bQPE wOuter wInner2 ko km mLow sUb K : ℕ) (hkOut : ko ≤ wOuter) (hkMid : km ≤ wInner2)
    (hGiPos : 0 < wInner2) (hs : 160 - d ≤ sUb)
    (hsIn : combARem wOuter wInner2 ko km - 2 ≤ 159 - d) (v : Var)
    {pOutFwd pOutBwd P_1 pTurn P_4 :
      DynamicCircuit Var (combQubitsAt bQPE wOuter wInner2 ko km mLow sUb)}
    (hFwd0 : pOutFwd.count .TOFF = 0) (hBwd0 : pOutBwd.count .TOFF = 0)
    (h10 : P_1.count .TOFF = 0) (hTurn0 : pTurn.count .TOFF = 0) (h40 : P_4.count .TOFF = 0) :
    (v2BellSuperNoNeg2455Dyn d hd bQPE wOuter wInner2 ko km mLow sUb K hkOut hkMid hGiPos hs hsIn v
      pOutFwd pOutBwd P_1 pTurn P_4).count .TOFF = 0 :=
  count_bellSuperNoNeg24GenDyn_toff (by omega) (v2Core145Bundle d hd false).toGen.count_toff
    (v2Core145Bundle d hd true).toGen.count_toff stepsA55 stepsBFwd55 stepsBBwd55 bQPE
    wOuter wInner2 ko km mLow sUb K hkOut hkMid hGiPos (by omega) hsIn v hFwd0 hBwd0 h10 hTurn0 h40

theorem count_v2BellSuperNoNeg2455Dyn_t {Var : Type} (d : ℕ) (hd : d ≤ 10)
    (bQPE wOuter wInner2 ko km mLow sUb K : ℕ) (hK : 1 ≤ K) (hkOut : ko ≤ wOuter)
    (hkMid : km ≤ wInner2) (hGiPos : 0 < wInner2) (hs : 160 - d ≤ sUb)
    (hsIn : combARem wOuter wInner2 ko km - 2 ≤ 159 - d) (v : Var)
    (pOutFwd pOutBwd P_1 pTurn P_4 :
      DynamicCircuit Var (combQubitsAt bQPE wOuter wInner2 ko km mLow sUb)) :
    (v2BellSuperNoNeg2455Dyn d hd bQPE wOuter wInner2 ko km mLow sUb K hkOut hkMid hGiPos hs hsIn v
      pOutFwd pOutBwd P_1 pTurn P_4).count .T =
      K * (pOutFwd.count .T + P_1.count .T + v2BellSuperStep55TCount d + pTurn.count .T +
        P_4.count .T + pOutBwd.count .T) + 232 +
        (K - 1) * (4 * (combARem wOuter wInner2 ko km - 2)) := by
  rw [v2BellSuperNoNeg2455Dyn]
  refine (count_bellSuperNoNeg24GenDyn_t (by omega)
    (v2Core145Bundle d hd false).toGen.count_t (v2Core145Bundle d hd true).toGen.count_t
    stepsA55 stepsBFwd55 stepsBBwd55 bQPE wOuter wInner2 ko km mLow sUb K hK hkOut hkMid hGiPos
    (by omega) hsIn v pOutFwd pOutBwd P_1 pTurn P_4).trans ?_
  rw [numRouterAndsStepsA55, numRouterAndsStepsB55, numRouterAndsStepsB55]
  have hc := v2BellSuperStep55TCount_eq_core d
  refine congrArg (fun x ↦ x + 232 + (K - 1) * (4 * (combARem wOuter wInner2 ko km - 2)))
    (congrArg (K * ·) ?_)
  omega

theorem cleanWalkRefl2At_v2BellSuperNoNeg2455Dyn_asym {Var : Type} [Fintype Var] [DecidableEq Var]
    (d : ℕ) (hd : d ≤ 10) {bQPE wOuter wInner2 ko km mLow sUb : ℕ} (K : ℕ) (hK : 1 ≤ K)
    {hkOut : ko ≤ wOuter} {hkMid : km ≤ wInner2} (hGiPos : 0 < wInner2) (hs : 160 - d ≤ sUb)
    (hsIn : combARem wOuter wInner2 ko km - 2 ≤ 159 - d) {v : Var}
    {prepOutImpl : Unitary (2 ^ mOutUB wOuter)} {M_fwd M_bwd : Unitary (2 ^ nUB wOuter wInner2)}
    {raw_4 raw_3 sF sB : Unitary (2 ^ (nUB wOuter wInner2 + 11))}
    {pOutFwd pOutBwd P_1 pTurn P_4 :
      DynamicCircuit Var (combQubitsAt bQPE wOuter wInner2 ko km mLow sUb)}
    (legs :
      BellAsymLegs Var bQPE wOuter wInner2 ko km mLow sUb hkOut hkMid v prepOutImpl M_fwd M_bwd
        raw_4 raw_3 sF sB pOutFwd pOutBwd P_1 pTurn P_4)
    (hs1 : CleanRealizesSet v (combScrUbRegAt bQPE wOuter wInner2 ko km mLow sUb).image
      ((combWalkCatRegAt bQPE wOuter wInner2 ko km mLow sUb).embedUnitary raw_4)
      (v2Select55NoNegSliceDyn d hd false hs v wOuter wInner2 hGiPos
        (combWalkCatRegAt bQPE wOuter wInner2 ko km mLow sUb)
        (combScrUbRegAt bQPE wOuter wInner2 ko km mLow sUb)))
    (hs2 : CleanRealizesSet v (combScrUbRegAt bQPE wOuter wInner2 ko km mLow sUb).image
      ((combWalkCatRegAt bQPE wOuter wInner2 ko km mLow sUb).embedUnitary raw_3)
      (v2Select55NoNegSliceDyn d hd true hs v wOuter wInner2 hGiPos
        (combWalkCatRegAt bQPE wOuter wInner2 ko km mLow sUb)
        (combScrUbRegAt bQPE wOuter wInner2 ko km mLow sUb)))
    (hTurnSupp : Disjoint pTurn.support
      (bellForbidSet bQPE wOuter wInner2 ko km mLow sUb (159 - d) (by omega)))
    (hInterSupp : 2 ≤ K → Disjoint (P_1.support ∪ P_4.support ∪ pOutFwd.support ∪ pOutBwd.support)
      (bellForbidSet bQPE wOuter wInner2 ko km mLow sUb (159 - d) (by omega))) :
    let uRefl2 := QubitisedWalk.reflPulledPair (inMidWalkCat 11 (mOutUB wOuter) (mMidUB wInner2))
      (MobiusOptSubcube163Walk.ubCustomMuxCatUnitary M_fwd prepOutImpl sF)
      (MobiusOptSubcube163Walk.ubCustomMuxCatUnitary M_bwd prepOutImpl sB⁻¹)⁻¹
    let R₀ := QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB wOuter) (mMidUB wInner2))
    CleanWalkRefl2At bQPE wOuter wInner2 ko km mLow sUb hkOut hkMid v
      (uRefl2 * (R₀ * uRefl2) ^ (K - 1))
      (v2BellSuperNoNeg2455Dyn d hd bQPE wOuter wInner2 ko km mLow sUb K hkOut hkMid
        hGiPos hs hsIn v
        pOutFwd pOutBwd P_1 pTurn P_4) := by
  rw [v2BellSuperNoNeg2455Dyn]
  rw [v2Select55NoNegSliceDyn] at hs1 hs2
  exact cleanWalkRefl2At_bellSuperNoNeg24GenDyn_asym (by omega)
    (v2Core145Bundle d hd false).toGen (v2Core145Bundle d hd true).toGen stepsA55
    stepsBFwd55 stepsBBwd55 specA55 (specB55 false) (specB55 true) runSteps24StepsA55
    (runSteps24StepsB55 false) (specB55_borrows_false false) (ctrl10_pair8_lt145 false)
    (runSteps24StepsB55 true) (specB55_borrows_false true) (ctrl10_pair8_lt145 true) K hK
    hGiPos (by omega) hsIn legs hs1 hs2 hTurnSupp hInterSupp

/-! ## Section 2: `333`-Qubit Seven-Gear `(M = 47,487)` QPE Walk (`416,070,438,741`) -/

/-- Parametric `55`-AND `π145` super-reflection at `(d, bQPE, sUb, K)`. -/
def v2R55GearCirc (d bQPE sUb K : ℕ) (hd : d ≤ 10 := by decide)
    (hs : 160 - d ≤ sUb := by decide)
    (hsIn : combARem 8 18 4 14 - 2 ≤ 159 - d := by decide)
    (hk1 : max 144 (121 + 33) ≤ 159 - d := by decide)
    (hkT : max 146 (121 + 33) ≤ 159 - d := by decide)
    (hUb : 159 - d ≤ sUb := by decide)
    (hs87 : 0 + 87 ≤ sUb := by decide)
    (hk4 : 68 ≤ 159 - d := by decide) : FGCircAt Unit bQPE 8 18 4 14 sUb :=
  v2BellSuperNoNeg2455Dyn d hd bQPE 8 18 4 14 0 sUb K
    (by decide) (by decide) (by decide) hs hsIn ()
    (pOutFwdAt bQPE sUb hs87) (pOutBwdAt bQPE sUb hs87)
    (pStep1At (mainKeep9HGadget400LoadCirc Unit) bQPE sUb (159 - d) hk1 hUb)
    (pTurnAt (mainKeep9HGadget400LoadCirc Unit) bQPE sUb (159 - d) hkT hUb)
    (pStep4At bQPE sUb (159 - d) hk4 hUb)

theorem countV2R55GearCirc_toff (d bQPE sUb K : ℕ) (hd : d ≤ 10 := by decide)
    (hs : 160 - d ≤ sUb := by decide)
    (hsIn : combARem 8 18 4 14 - 2 ≤ 159 - d := by decide)
    (hk1 : max 144 (121 + 33) ≤ 159 - d := by decide)
    (hkT : max 146 (121 + 33) ≤ 159 - d := by decide)
    (hUb : 159 - d ≤ sUb := by decide)
    (hs87 : 0 + 87 ≤ sUb := by decide)
    (hk4 : 68 ≤ 159 - d := by decide) :
    (v2R55GearCirc d bQPE sUb K hd hs hsIn hk1 hkT hUb hs87 hk4).count .TOFF = 0 :=
  count_v2BellSuperNoNeg2455Dyn_toff d hd bQPE 8 18 4 14 0 sUb K
    (by decide) (by decide) (by decide) hs hsIn ()
    (count_pOutFwdAt_toff ..) (count_pOutBwdAt_toff ..)
    (count_pStep1At_toff ..) (count_pTurnAt_toff ..) (count_pStep4At_toff ..)

theorem countV2R55GearCirc_t (d bQPE sUb K t : ℕ) (hK : 1 ≤ K := by decide)
    (hd : d ≤ 10 := by decide) (hs : 160 - d ≤ sUb := by decide)
    (hsIn : combARem 8 18 4 14 - 2 ≤ 159 - d := by decide)
    (hk1 : max 144 (121 + 33) ≤ 159 - d := by decide)
    (hkT : max 146 (121 + 33) ≤ 159 - d := by decide)
    (hUb : 159 - d ≤ sUb := by decide)
    (hs87 : 0 + 87 ≤ sUb := by decide)
    (hk4 : 68 ≤ 159 - d := by decide)
    (ht : K * (319 + (386 + 390) + v2BellSuperStep55TCount d +
      (732 + 390) + 366 + 279) + 232 + (K - 1) * (4 * (combARem 8 18 4 14 - 2)) = t := by
        decide) :
    (v2R55GearCirc d bQPE sUb K hd hs hsIn hk1 hkT hUb hs87 hk4).count .T = t := by
  rw [v2R55GearCirc, count_v2BellSuperNoNeg2455Dyn_t d hd bQPE 8 18 4 14 0 sUb K hK,
    count_pOutFwdAt_t, count_pOutBwdAt_t, count_pStep1At_t, count_pTurnAt_t, count_pStep4At_t]
  exact ht

/-- `Unit`-indexed top-level `333`-qubit Seven-Gear `(M = 47,487)` QPE circuit. -/
def v2Fast7gUnitProg {n : ℕ} (rSys : QRegister systemQubits_local n)
    (rAnc : QRegister mainAncillas n) : DynamicCircuit Unit n :=
  p450SymbolicSevenGearProg 8 18 4 14 149 160 160 160 160 159 156
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    regData_47487_7 threeGearWinCirc_47487_10_7 (tailShiftParams_47487_10 7) () fastIqft16Circuit
    (v2R55GearCirc 0 2 160 16384) (v2R55GearCirc 0 2 160 14720)
    (v2R55GearCirc 0 3 160 1664) (v2R55GearCirc 0 3 160 6528)
    (v2R55GearCirc 0 4 160 1664) (v2R55GearCirc 0 4 160 2432)
    (v2R55GearCirc 0 5 160 1664) (v2R55GearCirc 0 5 160 384)
    (v2R55GearCirc 1 6 159 1024) p4B_333
    (v2R55GearCirc 4 3 156 128) pRefl2F333 rSys rAnc

/-- Polymorphic `{Var : Type}` top-level `333`-qubit Seven-Gear QPE circuit. -/
def v2Fast7gProg {Var : Type} {n : ℕ} (v : Var) (rSys : QRegister systemQubits_local n)
    (rAnc : QRegister mainAncillas n) : DynamicCircuit Var n :=
  SevenGearWalk333.instUnitVar v (v2Fast7gUnitProg rSys rAnc)

/-- Top-level cost bound (`0 TOFF`, `333 Q × 1,249,460,777 T = 416,070,438,741 Q×T`). -/
theorem v2Fast7gProg_const_cost {Var : Type} {n : ℕ} (v : Var)
    (rSys : QRegister systemQubits_local n) (rAnc : QRegister mainAncillas n) :
    (v2Fast7gProg v rSys rAnc).count .TOFF = 0 ∧
      (systemQubits_local + mainAncillas) * (v2Fast7gProg v rSys rAnc).count .T ≤
        416070438741 := by
  rw [v2Fast7gProg, SevenGearWalk333.count_instUnitVar_toff, SevenGearWalk333.count_instUnitVar_t]
  exact p450SymbolicSevenGearProg_const_cost_of_eq
    (tWin := 142248) (tIqft := 12603)
    (t0A := 429097108) (t0B := 385516948) (t1A := 43580308) (t1B := 170968468)
    (t2A := 43580308) (t2B := 63694228) (t3A := 43580308) (t3B := 10057108)
    (t4A := 27736212) (t4B := 0) (tM := 3814292) (tF := 37642)
    (tTot := 1249460777) (c := 416070438741)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    regData_47487_7 threeGearWinCirc_47487_10_7 threeGearWin_47487_10_7
    threeGearWin_47487_10_7_toCirc threeGearWin_47487_10_7_cWinC
    (threeGearWin_47487_10_7.base.count_t.trans_le threeGearWin_47487_10_7_tWin.le)
    (tailShiftParams_47487_10 7) ()
    fastIqft16Circuit_count_toff fastIqft16Circuit_count_t.le
    (countV2R55GearCirc_toff 0 2 160 16384) (countV2R55GearCirc_toff 0 2 160 14720)
    (countV2R55GearCirc_toff 0 3 160 1664) (countV2R55GearCirc_toff 0 3 160 6528)
    (countV2R55GearCirc_toff 0 4 160 1664) (countV2R55GearCirc_toff 0 4 160 2432)
    (countV2R55GearCirc_toff 0 5 160 1664) (countV2R55GearCirc_toff 0 5 160 384)
    (countV2R55GearCirc_toff 1 6 159 1024) count_p4B_333_toff
    (countV2R55GearCirc_toff 4 3 156 128) count_pRefl2F333_toff
    (countV2R55GearCirc_t 0 2 160 16384 429097108).le
    (countV2R55GearCirc_t 0 2 160 14720 385516948).le
    (countV2R55GearCirc_t 0 3 160 1664 43580308).le
    (countV2R55GearCirc_t 0 3 160 6528 170968468).le
    (countV2R55GearCirc_t 0 4 160 1664 43580308).le
    (countV2R55GearCirc_t 0 4 160 2432 63694228).le
    (countV2R55GearCirc_t 0 5 160 1664 43580308).le
    (countV2R55GearCirc_t 0 5 160 384 10057108).le
    (countV2R55GearCirc_t 1 6 159 1024 27736212).le
    count_p4B_333_t.le
    (countV2R55GearCirc_t 4 3 156 128 3814292).le
    count_pRefl2F333_t.le
    rSys rAnc (by decide) (by decide)

theorem v2R55_gearCert (d bQPE sUb K : ℕ) (hd : d ≤ 10 := by decide) (hK : 1 ≤ K := by decide)
    (hs : 160 - d ≤ sUb := by decide)
    (hsIn : combARem 8 18 4 14 - 2 ≤ 159 - d := by decide)
    (hk1 : max 144 (121 + 33) ≤ 159 - d := by decide)
    (hkT : max 146 (121 + 33) ≤ 159 - d := by decide)
    (hUb : 159 - d ≤ sUb := by decide)
    (hs87 : 0 + 87 ≤ sUb := by decide)
    (hk4 : 68 ≤ 159 - d := by decide) :
    ∃ u : FGWalkU (mOutUB 8) (mMidUB 18),
      CleanWalkRefl2At bQPE 8 18 4 14 0 sUb (by decide) (by decide) () u
        (v2R55GearCirc d bQPE sUb K hd hs hsIn hk1 hkT hUb hs87 hk4) ∧
      TailShiftThreeGear.WalkKStepRefl2InvErrLe 8 18 K mainUB u 0 := by
  let rMain := combWalkCatRegAt bQPE 8 18 4 14 0 sUb
  let rScrUb := combScrUbRegAt bQPE 8 18 4 14 0 sUb
  have hMainScr := combWalkCatRegB_disjoint_scr bQPE 8 18 4 14 0 sUb
  obtain ⟨sF, hs1, hsF_pres, hsF_eq, _, _, _⟩ :=
    cleanRealizesSetV2Select55NoNegSliceDyn d hd false hs () 8 18 (by decide)
      rMain rScrUb hMainScr
  obtain ⟨sB, hs2, hsB_pres, hsB_eq, _, _, _⟩ :=
    cleanRealizesSetV2Select55NoNegSliceDyn d hd true hs () 8 18 (by decide)
      rMain rScrUb hMainScr
  have legs := bellAsymLegsMain mainKeep9HGadget400LoadBundle d hd bQPE sUb hs hk1 hkT
    hsF_pres hsB_pres
  have hClean := cleanWalkRefl2At_v2BellSuperNoNeg2455Dyn_asym d hd K hK (by decide) hs hsIn
    legs hs1 hs2
    (disjoint_supportInner18TurnDyn (mainKeep9HGadget400LoadCirc Unit) (Mag30Circ2.t72 Unit)
      (Mag30Circ2.t72 Unit) pi128Equiv rMain rScrUb hkT (by omega) hMainScr ())
    (fun _ ↦ Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_supportInner18Step1Dyn (mainKeep9HGadget400LoadCirc Unit)
          (Mag30Circ2.t72 Unit) pi128Equiv rMain rScrUb hk1 (by omega) hMainScr (),
         disjoint_supportInner18Step4ColdDyn (Mag30Circ2.t72 Unit) pi128Equiv rMain rScrUb
          (kInner := 159 - d) hk4 (by omega) hMainScr ()⟩,
       disjoint_bell_onRegister_out_slice (by omega) (by omega) hs87 _ _⟩,
      disjoint_bell_onRegister_out_slice (by omega) (by omega) hs87 _ _⟩)
  have h1 := Select55PureBridge.walkRefl2InvErrLe_noNegDNeg55_ideal
    (outer8PrepOutWordImpl SevenGearWalk333.mag8To23Word17) prepMidSpinFactoredMainPrepMid
    mainPrepMid_vanish_ge30 isValidDNegBit_routerHot128 hsF_eq hsB_eq
  exact ⟨_, hClean, Select55PureBridge.walkKStepRefl2InvErrLe_zero_of_exact hK (by
    rw [mainUB, mainUB_eq]
    exact h1)⟩

/-- Complete Seven-Gear certificate (`0` extra error on all 12 slots), drop-in replacement for
`SevenGearWalk333.fast7gSevenGearCert`. -/
theorem v2Fast7gSevenGearCert :
    SymbolicSevenGearCert 8 18 4 14 45 384 149 160 160 160 160 159 156
      (by decide) (by decide) () mainUB
      (v2R55GearCirc 0 2 160 16384) (v2R55GearCirc 0 2 160 14720)
      (v2R55GearCirc 0 3 160 1664) (v2R55GearCirc 0 3 160 6528)
      (v2R55GearCirc 0 4 160 1664) (v2R55GearCirc 0 4 160 2432)
      (v2R55GearCirc 0 5 160 1664) (v2R55GearCirc 0 5 160 384)
      (v2R55GearCirc 1 6 159 1024) p4B_333
      (v2R55GearCirc 4 3 156 128) pRefl2F333
      0 0 0 0 0 0 0 0 0 0 0 0 := by
  obtain ⟨u0A, hc0A, hi0A⟩ := v2R55_gearCert 0 2 160 16384
  obtain ⟨u0B, hc0B, hi0B⟩ := v2R55_gearCert 0 2 160 14720
  obtain ⟨u1A, hc1A, hi1A⟩ := v2R55_gearCert 0 3 160 1664
  obtain ⟨u1B, hc1B, hi1B⟩ := v2R55_gearCert 0 3 160 6528
  obtain ⟨u2A, hc2A, hi2A⟩ := v2R55_gearCert 0 4 160 1664
  obtain ⟨u2B, hc2B, hi2B⟩ := v2R55_gearCert 0 4 160 2432
  obtain ⟨u3A, hc3A, hi3A⟩ := v2R55_gearCert 0 5 160 1664
  obtain ⟨u3B, hc3B, hi3B⟩ := v2R55_gearCert 0 5 160 384
  obtain ⟨u4A, hc4A, hi4A⟩ := v2R55_gearCert 1 6 159 1024
  obtain ⟨uM, hcM, hiM⟩ := v2R55_gearCert 4 3 156 128
  obtain ⟨⟨_, _, _, _, _, _, _, wRefl2F, _, _, _, _, _, _, _, wδF,
    _, _, _, _, _, _, _, wCleanF, _, _, _, _, _, _, _, wF0,
    _, _, _, _, _, _, _, wInvF, _, _, _, _, _, _, _, wbF, _⟩⟩ :=
    SevenGearWalk333.fast7gSevenGearCert
  exact ⟨⟨u0A, u0B, u1A, u2A, u3A, u4A, uM, wRefl2F,
    0, 0, 0, 0, 0, 0, 0, wδF,
    hc0A, hc0B, hc1A, hc2A, hc3A, hc4A, hcM, wCleanF,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, wF0,
    hi0A, hi0B, hi1A, hi2A, hi3A, hi4A, hiM, wInvF,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, wbF,
    PeelSlotBCert.of_odd hc1B le_rfl hi1B le_rfl,
    PeelSlotBCert.of_odd hc2B le_rfl hi2B le_rfl,
    PeelSlotBCert.of_odd hc3B le_rfl hi3B le_rfl,
    PeelSlotBCert.of_even (by decide) (by decide) () mainUB p4B_333 (by decide) le_rfl⟩⟩

set_option exponentiation.threshold 512 in
/-- Full QPE estimation realization on `thcHamiltonian dfthc` from any `TailShiftEstTransferHyp`
(matching `P450GroundEnergy.TopBridge.solution_fg_correctness`). -/
theorem v2Fast7g_realizesEst_of_hyp {Var : Type} [Finite Var] [DecidableEq Var] {n : ℕ}
    (v₀ : Var) (estimate : Fin (2 ^ mainAncillas) → ℝ)
    (rSys : QRegister systemQubits_local n) (rAnc : QRegister mainAncillas n)
    (hdisj : rSys.DisjointWires rAnc)
    (hTransfer : TailShiftEstTransferHyp 8 18 4 14 47487 149 mainUB
      threeGearWin_47487_10_7.base.uIdeal dh4000 (-130.1526) g_deep63 kp487 estimate) :
    ∃ W : Unitary (2 ^ (systemQubits_local + mainAncillas)),
      MeasuresLowEnergiesFG (thcHamiltonian dfthc) 63 0.1 0.001 estimate W ∧
      RealizesUnitaryFromBasisOutcomesAndZeroWorkspace rSys Finset.univ rAnc hdisj W
        (v2Fast7gProg v₀ rSys rAnc).compile := by
  have : Fintype Var := Fintype.ofFinite Var
  let rSys' : SevenGearBondDefer.FGSysReg n := rSys
  let rAnc' : SevenGearBondDefer.FGAncReg 8 18 4 14 149 n := rAnc
  have hdisj' : rSys'.DisjointWires rAnc' := hdisj
  obtain ⟨W, hMeas, hReal⟩ :=
    SevenGearBondDefer.realizesEst_p450SymbolicSevenGear_of_box
      8 18 4 14 149 160 160 160 160 159 156
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      TwoGearQPEPhase5.regData_47487_7
      TailShiftWindow46847.threeGearWinCirc_47487_10_7
      TailShiftWindow46847.threeGearWin_47487_10_7
      TailShiftWindow46847.threeGearWin_47487_10_7_toCirc
      TailShiftWindow46847.threeGearWin_47487_10_7_cWinC
      (TailShiftThreeGear.tailShiftParams_47487_10 7) ()
      ApproxIqft16.fastIqft16Circuit ApproxIqft16.fastIqft16Circuit_count_toff
      (δIqft := 36 / 10 ^ 9) (ci := TwoGearBox.cFa) (wUb := TwoGearBox.w5)
      (by norm_num)
      (by unfold TwoGearBox.cFa; norm_num)
      (by unfold TwoGearBox.w5; exact TailShiftWindow46847.threeGearWin_47487_10_7_δWin.le)
      TailShiftBox.eRef_deep63_le
      ApproxIqft16.norm_fastIqft16Circuit_sub_le
      estimate rSys' rAnc' hdisj'
      v2Fast7gSevenGearCert
      (by norm_num)
      (TailShiftBox.tailShiftBox_fast_47487_10_7_deep63_dh5700
        (dh := TailShiftBox.dh4000)
        TailShiftBox.dhBounds_4000.1
        (by unfold TailShiftBox.dh4000; norm_num))
      hTransfer
  have hReal0 : RealizesUnitaryFromBasisOutcomesAndZeroWorkspace rSys' Finset.univ rAnc' hdisj' W
      (v2Fast7gUnitProg rSys' rAnc').compile := hReal
  exact ⟨W, hMeas, SevenGearWalk333.realizes_instUnitVar v₀ rSys' Finset.univ rAnc' hdisj' W
    (v2Fast7gUnitProg rSys' rAnc') hReal0⟩

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.P450V2SevenGearWalk333
