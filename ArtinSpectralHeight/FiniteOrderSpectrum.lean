import ArtinSpectralHeight.EulerEigenProduct
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite-order Frobenius operators give exact local eigenfactors

The local Euler factor is a determinant on the inertia invariants.
The operator has finite order, so it is annihilated by the separable
polynomial X^n-1, and its eigenspaces span. This removes any need to
assume eigenfactors and traces independently.
-/

noncomputable section
open Module Polynomial
open scoped Matrix

namespace ArtinSpectralHeight

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

structure FiniteOrderSpectrum (f : Module.End ℂ V) where
  d : ℕ
  b : Basis (Fin d) ℂ V
  eig : Fin d → ℂ
  basis_eq : ∀ j, f (b j) = eig j • b j
  norm_one : ∀ j, ‖eig j‖ = 1

theorem nonempty_finiteOrderSpectrum (f : Module.End ℂ V) {n : ℕ}
    (hn : n ≠ 0) (hf : f ^ n = 1) :
    Nonempty (FiniteOrderSpectrum f) := by
  classical
  have hp : Squarefree ((X : ℂ[X]) ^ n - 1) :=
    (Polynomial.X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hn)).squarefree
  have hm : (aeval f) ((X : ℂ[X]) ^ n - 1) = 0 := by
    simp [hf]
  have hsplit := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp hm).iSup_eigenspace_eq_top
  have hinter : DirectSum.IsInternal f.eigenspace :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨f.eigenspaces_iSupIndep, hsplit⟩
  let bs := fun (mu : ℂ) => Module.Basis.ofVectorSpace ℂ (f.eigenspace mu)
  let b := hinter.collectedBasis bs
  let := Module.Finite.finite_basis b
  let J := Σ mu : ℂ, Module.Basis.ofVectorSpaceIndex ℂ (f.eigenspace mu)
  let : Fintype J := Fintype.ofFinite _
  let e := Fintype.equivFin J
  refine ⟨⟨_, b.reindex e, fun j => (e.symm j).1, ?_, ?_⟩⟩
  · intro j
    rw [Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.mp (hinter.collectedBasis_mem bs _)
  · intro j
    let u := e.symm j
    have hx : f (b u) = u.1 • b u :=
      Module.End.mem_eigenspace_iff.mp (hinter.collectedBasis_mem bs u)
    have hx' : ∀ k : ℕ, (f^k) (b u) = u.1^k • b u := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ', Module.End.mul_apply, hk, map_smul, hx, smul_smul, pow_succ]
    have he : u.1^n • b u = (1 : ℂ) • b u := by
      rw [← hx' n, hf]
      simp
    have hpow : u.1^n = 1 := smul_left_injective ℂ (b.ne_zero u) he
    have hnorm : ‖u.1‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp hnorm

namespace FiniteOrderSpectrum

variable {f : Module.End ℂ V} (D : FiniteOrderSpectrum f)

omit [FiniteDimensional ℂ V] in
theorem toMatrix_eq : LinearMap.toMatrix D.b D.b f = Matrix.diagonal D.eig := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [LinearMap.toMatrix_apply, D.basis_eq]
  · simp [LinearMap.toMatrix_apply, D.basis_eq, hij]

omit [FiniteDimensional ℂ V] in
theorem det_factor (z : ℂ) :
    LinearMap.det ((1 : Module.End ℂ V) - z • f) = ∏ j, (1 - z * D.eig j) := by
  classical
  rw [← LinearMap.det_toMatrix D.b]
  change (LinearMap.toMatrixAlgEquiv D.b ((1 : Module.End ℂ V) - z • f)).det = _
  rw [map_sub, map_smul, map_one]
  change ((1 : Matrix (Fin D.d) (Fin D.d) ℂ) - z • LinearMap.toMatrix D.b D.b f).det = _
  rw [D.toMatrix_eq, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.det_diagonal]
  rfl

omit [FiniteDimensional ℂ V] in
theorem trace_power (k : ℕ) :
    LinearMap.trace ℂ V (f^k) = ∑ j, (D.eig j)^k := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ D.b]
  change (LinearMap.toMatrixAlgEquiv D.b (f^k)).trace = _
  rw [map_pow]
  change (LinearMap.toMatrix D.b D.b f ^ k).trace = _
  rw [D.toMatrix_eq, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

end FiniteOrderSpectrum

def finiteOrderSpectrumOf
    {W : Nat.Primes → Type} [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
    [∀ p, FiniteDimensional ℂ (W p)] (F : ∀ p, Module.End ℂ (W p))
    (hF : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ (F p)^n = 1) (p : Nat.Primes) :
    FiniteOrderSpectrum (F p) :=
  Classical.choice (let ⟨_, hn, h⟩ := hF p; nonempty_finiteOrderSpectrum (F p) hn h)

/-- Build the prime-by-prime spectrum from the actual finite-order
endomorphisms, rather than assume numerical eigenvalues as data. -/
def finiteOrderEulerEigenData
    (W : Nat.Primes → Type) [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
    [∀ p, FiniteDimensional ℂ (W p)] (F : ∀ p, Module.End ℂ (W p))
    (hF : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ (F p)^n = 1) : EulerEigenData :=
  ⟨fun p => (finiteOrderSpectrumOf F hF p).d, fun p => (finiteOrderSpectrumOf F hF p).eig,
    fun p j => ((finiteOrderSpectrumOf F hF p).norm_one j).le⟩

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.nonempty_finiteOrderSpectrum
#print axioms ArtinSpectralHeight.FiniteOrderSpectrum.det_factor
#print axioms ArtinSpectralHeight.FiniteOrderSpectrum.trace_power
