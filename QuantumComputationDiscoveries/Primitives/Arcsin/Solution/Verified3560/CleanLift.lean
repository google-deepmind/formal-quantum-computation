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

namespace QuantumComputation.Specs.ArcsinImpl
open Operator Matrix QProg Function HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

private theorem basis_norm {n : Nat} (β : BitAssignment n) :
    star (ket β) ⬝ᵥ ket β = 1 := by
  simp [ket, basisState, dotProduct, Pi.single_apply]

theorem LowerKraus.reverseKet {V : Type} [DecidableEq V] {n : Nat} [NeZero (2^n)]
    {P : QProg V (2^n)} {R : Matrix (Fin (2^n)) (Fin (2^n)) ℂ} (h : LowerKraus P R)
    {β γ : BitAssignment n} (hr : R.mulVec (ket β) = ket γ) :
    Rᴴ.mulVec (ket γ) = ket β := by
  have hc : (1 - Rᴴ * R).PosSemidef := by
    have hh := HermitianMat.le_iff.mp (h.conj_le_one 1)
    simpa [HermitianMat.conj_apply_mat] using hh
  have inner : star (ket β) ⬝ᵥ (Rᴴ * R) *ᵥ ket β = 1 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hr, basis_norm]
  have hv := (hc.dotProduct_mulVec_zero_iff (x := ket β)).mp (by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, basis_norm, inner, sub_self])
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hr, sub_eq_zero] at hv
  exact hv.symm

/-- A contraction that realizes a permutation on all clean kets already has
the required clean rows, even if dirty kets are mapped to superpositions. -/
theorem clean_of_basis_permutation {V : Type} [DecidableEq V] {n k m : Nat} [NeZero (2^n)]
    (d : QRegister k n) (a : QRegister m n) (hd : d.DisjointWires a)
    (σ : Equiv.Perm (Fin (2^k))) {P : QProg V (2^n)} {R : Matrix (Fin (2^n)) (Fin (2^n)) ℂ}
    (hk : LowerKraus P R)
    (hr : ∀ β, localIdx a β = 0 →
      R.mulVec (ket β) = ket (writeReg β d (basisBits k (σ (localIdx d β))))) :
    RealizesCleanSubroutine d a hd (permutationUnitary σ) P := by
  let E := (d.embedUnitary (permutationUnitary σ)).1
  let p := a.basisOutcomeProjector 0
  have clean_write (β : BitAssignment n) (x : BitAssignment k) :
      localIdx a (writeReg β d x) = localIdx a β := localIdx_writeReg_of_disjoint β d a hd x
  have action (β : BitAssignment n) :
      E.mulVec (ket β) = ket (writeReg β d (basisBits k (σ (localIdx d β)))) := by
    have eq := embedMatrix_permMatrix_mulVec_ket d σ⁻¹ β
    rw [Equiv.Perm.inv_def, Equiv.symm_symm] at eq
    dsimp only [E]
    rw [QRegister.embedUnitary_val]
    exact eq
  have undo (γ : BitAssignment n) :
      let β := writeReg γ d (basisBits k (σ.symm (localIdx d γ)))
      writeReg β d (basisBits k (σ (localIdx d β))) = γ := by
    simp [localIdx_writeReg, writeReg_writeReg, writeReg_self]
  have inv (γ : BitAssignment n) :
      Eᴴ.mulVec (ket γ) = ket (writeReg γ d (basisBits k (σ.symm (localIdx d γ)))) := by
    let β := writeReg γ d (basisBits k (σ.symm (localIdx d γ)))
    have eq : E.mulVec (ket β) = ket γ := (action β).trans (congrArg ket (undo γ))
    rw [← eq, mulVec_mulVec]
    have un : Eᴴ * E = 1 := (d.embedUnitary (permutationUnitary σ)).property.1
    rw [un, one_mulVec]
  have adj : Rᴴ * p = p * Eᴴ * p := by
    apply matrix_ext_ket
    intro γ
    simp only [← mulVec_mulVec, p, basisOutcomeProjector_mulVec_ket]
    split_ifs with h
    · let β := writeReg γ d (basisBits k (σ.symm (localIdx d γ)))
      have hb : localIdx a β = 0 := (clean_write _ _).trans h
      have step : R.mulVec (ket β) = ket γ := (hr β hb).trans (congrArg ket (undo γ))
      rw [hk.reverseKet step, inv, basisOutcomeProjector_mulVec_ket, ite_eq_left hb]
    · simp
  apply realizesCleanSubroutine_of_lowerKraus d a hd _ hk
  have eq := congrArg conjTranspose adj
  simpa [p, E, conjTranspose_mul, Matrix.mul_assoc] using eq
#print axioms clean_of_basis_permutation
end QuantumComputation.Specs.ArcsinImpl
