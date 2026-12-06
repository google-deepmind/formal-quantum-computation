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

namespace QuantumComputation.Specs.ArcsinImpl.FourierBridge
open Operator Function
variable {n : ℕ}

def s3 (t : Wire n) : Circuit n := (Circuit.S t).seq ((Circuit.S t).seq (Circuit.S t))
def tInv (t : Wire n) : Circuit n := (Circuit.T t).seq (s3 t)
def partialCS (c z : Wire n) (h : c ≠ z) : Circuit n :=
  (Circuit.T c).seq ((Circuit.CNOT c z h).seq ((tInv z).seq (Circuit.CNOT c z h)))
def partialCSInv (c z : Wire n) (h : c ≠ z) : Circuit n :=
  (tInv c).seq ((Circuit.CNOT c z h).seq ((Circuit.T z).seq (Circuit.CNOT c z h)))
def enter (l z : Wire n) (h : l ≠ z) : Circuit n := (Circuit.H z).seq (partialCS l z h)
def increment (r l z : Wire n) (hz : r ≠ z) (hl : r ≠ l) : Circuit n :=
  (partialCS r z hz).seq (Circuit.CNOT r l hl)
def leave (l z : Wire n) (h : l ≠ z) : Circuit n :=
  (partialCSInv l z h).seq ((s3 z).seq (Circuit.H z))

private theorem t_inv_one : bitPhaseT (1 : ZMod 2) * Complex.I ^ 3 = omega8_inv := by
  simp only [bitPhaseT, one_ne_zero, ↓reduceIte, omega8_inv]
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring_nf
  simp [Complex.I_sq]

private theorem w_inv_sq : omega8_inv ^ 2 = -Complex.I := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow]; norm_cast; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  unfold omega8_inv
  ring_nf
  simp only [hs, Complex.I_sq]
  ring

private theorem i_mul_inv : Complex.I * omega8_inv = omega8 := by
  unfold omega8 omega8_inv
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem neg_i_mul_w : -Complex.I * omega8 = omega8_inv := by
  rw [← i_mul_inv]
  linear_combination -omega8_inv * Complex.I_sq

theorem ket_s3 (t : Wire n) (β : BitAssignment n) :
    (s3 t).eval.1.mulVec (ket β) = bitPhaseI (β t) ^ 3 • ket β := by
  simp only [s3, seq_mulVec, ket_S, Matrix.mulVec_smul, smul_smul]
  ring_nf

theorem ket_tInv (t : Wire n) (β : BitAssignment n) :
    (tInv t).eval.1.mulVec (ket β) = (if β t = 0 then 1 else omega8_inv) • ket β := by
  simp only [tInv, seq_mulVec, ket_T, Matrix.mulVec_smul, ket_s3, smul_smul]
  rcases bit_cases (β t) with h | h
  · simp [h,bitPhaseI,bitPhaseT]
  · simp only [h, bitPhaseI, one_ne_zero, ↓reduceIte, t_inv_one]

noncomputable def factor (b : ZMod 2) : ℂ := bitPhaseI b * omega8_inv
noncomputable def factorInv (b : ZMod 2) : ℂ := (if b = 0 then 1 else -Complex.I) * omega8

theorem ket_partialCS (c z : Wire n) (h : c ≠ z) (β : BitAssignment n) :
    (partialCS c z h).eval.1.mulVec (ket β) =
      (if β z = 0 then 1 else factor (β c)) • ket β := by
  simp only [partialCS,seq_mulVec,ket_T,ket_CNOT,ket_tInv,Matrix.mulVec_smul,
    Function.update_self,Function.update_of_ne h,Function.update_idem,smul_smul]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
  have tr : (1 + Complex.I) / (Real.sqrt 2 : ℂ) = omega8 := rfl
  rcases bit_cases (β c) with hc | hc <;> rcases bit_cases (β z) with hz | hz <;>
    simp [hc,hz,one_add_one_zmod2,factor, bitPhaseI,bitPhaseT,
      tr, omega8_mul_omega8_inv, i_mul_inv]

theorem ket_partialCSInv (c z : Wire n) (h : c ≠ z) (β : BitAssignment n) :
    (partialCSInv c z h).eval.1.mulVec (ket β) =
      (if β z = 0 then 1 else factorInv (β c)) • ket β := by
  simp only [partialCSInv,seq_mulVec,ket_T,ket_CNOT,ket_tInv,Matrix.mulVec_smul,
    Function.update_self,Function.update_of_ne h,Function.update_idem,smul_smul]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]
  have tr : (1 + Complex.I) / (Real.sqrt 2 : ℂ) = omega8 := rfl
  rcases bit_cases (β c) with hc | hc <;> rcases bit_cases (β z) with hz | hz <;>
    simp [hc,hz,one_add_one_zmod2,factorInv,bitPhaseT,
      tr, mul_comm omega8_inv omega8, omega8_mul_omega8_inv]
  rw [← neg_i_mul_w,neg_mul,neg_smul]

/-- Fourier encoding of the two-bit counter on a full ambient ket. The
    scalar compensates for the postponed target T on each partial CS. -/
noncomputable def frame (l z : Wire n) (w : ℂ) (β : BitAssignment n) :=
  sqrtHalf • (ket (update β z 0) +
    (bitSign (β z) * bitPhaseI (β l) * w) • ket (update β z 1))

theorem enter_ket (l z : Wire n) (h : l ≠ z) (β : BitAssignment n) :
    (enter l z h).eval.1.mulVec (ket β) = frame l z omega8_inv β := by
  simp only [enter,seq_mulVec,ket_H,ket_partialCS,Matrix.mulVec_smul,Matrix.mulVec_add,
    frame, Function.update_of_ne h, Function.update_self, one_ne_zero, ↓reduceIte, one_smul, factor, smul_smul, mul_assoc]

/-- Classical increment of the two-bit counter if control r is set. -/
def addCarry (r l z : Wire n) (β : BitAssignment n) : BitAssignment n :=
  update (update β l (β l + β r)) z (β z + β r * β l)

private theorem update_phase (b l h : ZMod 2) (w : ℂ) :
    bitSign h * bitPhaseI l * w * factor b =
      bitSign (h+b*l) * bitPhaseI (l+b) * (w * omega8_inv) := by
  rcases bit_cases b with hb | hb <;> rcases bit_cases l with hl | hl <;>
      rcases bit_cases h with hh | hh <;>
    simp [hb,hl,hh,factor,bitSign,bitPhaseI,one_add_one_zmod2] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem increment_frame (r l z : Wire n) (hz : r ≠ z) (hl : r ≠ l) (hlz : l ≠ z)
    (w : ℂ) (β : BitAssignment n) :
    (increment r l z hz hl).eval.1.mulVec (frame l z w β) =
      frame l z (w * omega8_inv) (addCarry r l z β) := by
  simp only [increment,seq_mulVec,frame,ket_partialCS,ket_CNOT,Matrix.mulVec_smul,
    Matrix.mulVec_add,Function.update_self,Function.update_of_ne hz,
    Function.update_of_ne hlz,addCarry,Function.update_idem,one_ne_zero,↓reduceIte,
    one_smul,smul_smul,update_phase,Function.update_comm hlz.symm]

/-- An arbitrary coherent Kraus action that agrees on the two high-wire
    path labels commutes through the frame with its exact scalar. -/
theorem transport {l z : Wire n} {β γ : BitAssignment n} (w a : ℂ)
    (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hl : β l = γ l) (hz : β z = γ z)
    (h0 : R.mulVec (ket (update β z 0)) = a • ket (update γ z 0))
    (h1 : R.mulVec (ket (update β z 1)) = a • ket (update γ z 1)) :
    R.mulVec (frame l z w β) = a • frame l z w γ := by
  simp only [frame,Matrix.mulVec_smul,Matrix.mulVec_add,h0,h1,hl,hz]
  simp only [smul_add,smul_smul]
  congr 1 <;> ring_nf

private theorem balance : omega8_inv ^ 7 * omega8 = Complex.I := by
  calc
    _ = (omega8_inv ^ 2) ^ 3 * (omega8 * omega8_inv) := by ring
    _ = (-Complex.I) ^ 3 := by rw [w_inv_sq,omega8_mul_omega8_inv,mul_one]
    _ = _ := by linear_combination -Complex.I * Complex.I_sq

private theorem close_phase (l : ZMod 2) :
    bitPhaseI l * omega8_inv ^ 7 * factorInv l * Complex.I ^ 3 = 1 := by
  have invphase : bitPhaseI l * factorInv l = omega8 := by
    rcases bit_cases l with h | h <;> simp [h,factorInv,bitPhaseI]
    linear_combination -omega8 * Complex.I_sq
  calc
    _ = (omega8_inv ^ 7 * (bitPhaseI l * factorInv l)) * Complex.I ^ 3 := by ring
    _ = Complex.I ^ 2 * Complex.I ^ 2 := by rw [invphase,balance]; ring
    _ = 1 := by rw [Complex.I_sq]; ring

theorem leave_frame (l z : Wire n) (h : l ≠ z) (β : BitAssignment n) :
    (leave l z h).eval.1.mulVec (frame l z (omega8_inv ^ 7) β) = ket β := by
  have mid :
      ((partialCSInv l z h).seq (s3 z)).eval.1.mulVec (frame l z (omega8_inv ^ 7) β) =
      (Circuit.H z).eval.1.mulVec (ket β) := by
    simp only [frame,seq_mulVec,ket_partialCSInv,ket_s3,ket_H,
      Matrix.mulVec_smul,Matrix.mulVec_add,Function.update_of_ne h,
      Function.update_self,one_ne_zero,↓reduceIte,one_smul,smul_smul]
    simp only [bitPhaseI,one_ne_zero,↓reduceIte,one_pow,one_smul]
    congr 3
    change bitSign (β z) * bitPhaseI (β l) * omega8_inv ^ 7 * (factorInv (β l) * Complex.I ^ 3) = _
    linear_combination bitSign (β z) * close_phase (β l)
  simp only [leave,seq_mulVec] at mid ⊢
  rw [mid]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; norm_num
  rw [ket_H]
  simp only [Matrix.mulVec_smul,Matrix.mulVec_add,ket_H,Function.update_self,Function.update_idem,
    smul_smul,smul_add]
  have e := Function.update_eq_self z β
  rcases bit_cases (β z) with hb | hb <;> rw [hb] at e <;>
    simp only [hb,bitSign,one_ne_zero,↓reduceIte,e] <;> match_scalars <;>
    ring_nf <;> norm_num [hs]

#print axioms enter_ket
#print axioms increment_frame
#print axioms transport
#print axioms leave_frame

end QuantumComputation.Specs.ArcsinImpl.FourierBridge
