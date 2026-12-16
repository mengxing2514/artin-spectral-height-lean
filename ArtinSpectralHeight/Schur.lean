import ArtinSpectralHeight.Frobenius
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp

/-!
# Deriving the Schur package for genuine complex representations

A finite-group representation need not be given in a unitary basis.
The sum of its matrix Gram forms is an invertible invariant form. Using
this form we prove conjugation of the character under inversion. Schur's
lemma and the dimension of the endomorphism space then give the required
shifted correlation, not just the orthogonality at the identity.
-/

noncomputable section

open scoped ComplexConjugate Matrix ComplexOrder
open Module Representation

namespace ArtinSpectralHeight.Frobenius

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

/-- Finite order puts every eigenvalue on the unit circle. -/
theorem character_norm (g : G) : ‖ρ.character g‖ ≤ (finrank ℂ V : ℝ) := by
  let p := (ρ g).charpoly
  have hp : p.Splits := IsAlgClosed.splits _
  rw [Representation.character, Module.End.trace_eq_sum_roots_charpoly_of_splits hp]
  have hh : ∀ x ∈ p.roots, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) x).mpr
      (Polynomial.isRoot_of_mem_roots hx)).exists_hasEigenvector
    refine Complex.norm_eq_one_of_pow_eq_one (n := orderOf g) ?_ (orderOf_pos g).ne'
    exact smul_left_injective (R := ℂ) hv.2 <| by simp [← hv.pow_apply, ← map_pow]
  refine (norm_multiset_sum_le p.roots).trans ?_
  have h := Multiset.sum_le_card_nsmul (p.roots.map (fun x => ‖x‖)) (1 : ℝ) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact (hh x hx).le)
  simpa only [Multiset.card_map, ← hp.natDegree_eq_card_roots, p, LinearMap.charpoly_natDegree,
    nsmul_eq_mul, mul_one] using h

/-- Unitarity is proved by averaging in any basis, rather than required as
an extra input on the representation. -/
theorem character_inverse (t : G) : conj (ρ.character t) = ρ.character t⁻¹ := by
  let b := finBasis ℂ V
  let A := fun g => LinearMap.toMatrix b b (ρ g)
  have hmul (g h : G) : A (g * h) = A g * A h := by
    simp only [A, map_mul, LinearMap.toMatrix_mul]
  have hone : A 1 = 1 := by simp only [A, map_one, LinearMap.toMatrix_one]
  have hu (g : G) : IsUnit (A g) :=
    ⟨⟨A g, A g⁻¹, by rw [← hmul, mul_inv_cancel, hone],
        by rw [← hmul, inv_mul_cancel, hone]⟩, rfl⟩
  let H := ∑ g : G, (A g)ᴴ * A g
  have hH : H.PosDef := Matrix.posDef_sum Finset.univ_nonempty fun g _ =>
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit (hu g))
  have hinv : (A t)ᴴ * H * A t = H := by
    unfold H
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun g => ?_
    change _ = (A (g*t))ᴴ * A (g*t)
    rw [hmul, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  have hrel : (A t)ᴴ * H = H * A t⁻¹ := by
    have hh := congrArg (fun M => M * A t⁻¹) hinv
    change (A t)ᴴ * H * A t * A t⁻¹ = H * A t⁻¹ at hh
    rw [mul_assoc _ (A t), ← hmul, mul_inv_cancel, hone, mul_one] at hh
    exact hh
  have hunit := hH.isUnit
  have he : (A t)ᴴ = H * A t⁻¹ * (↑(hunit.unit⁻¹) :
      Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ) := by
    rw [← hrel, mul_assoc, hunit.mul_val_inv, mul_one]
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b]
  change star (Matrix.trace (A t)) = Matrix.trace (A t⁻¹)
  rw [← Matrix.trace_conjTranspose, he]
  exact Matrix.trace_units_conj hunit.unit _

variable [ρ.IsIrreducible]

omit [Fintype G] in
/-- Any central element of the image algebra acts by a scalar. -/
theorem scalar_of_commuting (M : Module.End ℂ V) (hM : ∀ t : G, M * ρ t = ρ t * M) :
    ∃ c : ℂ, M = c • (1 : Module.End ℂ V) := by
  let F : IntertwiningMap ρ ρ := ⟨M, hM⟩
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 F
  rw [IntertwiningMap.algebraMap_apply] at hc
  exact ⟨c, congrArg IntertwiningMap.toLinearMap hc.symm⟩

/-- Orthogonality with the trivial character, without choosing an
isomorphism between 1-dimensional vector spaces. -/
theorem character_zero_sum (hne : ¬ ρ.IsTrivial) : ∑ g, ρ.character g = 0 := by
  let L := ∑ g : G, ρ g
  have hl (t : G) : ρ t * L = L := by
    simp only [L, Finset.mul_sum, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun _ => rfl
  have hr (t : G) : L * ρ t = L := by
    simp only [L, Finset.sum_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight t) _ _ fun _ => rfl
  obtain ⟨c, hc⟩ := scalar_of_commuting ρ L fun t => (hr t).trans (hl t).symm
  have hz : c = 0 := by
    by_contra h
    apply hne
    refine ⟨fun t => ?_⟩
    have he := hl t
    rw [hc, mul_smul_comm, mul_one] at he
    exact smul_right_injective (Module.End ℂ V) h he
  rw [hz, zero_smul] at hc
  simp only [Representation.character, ← map_sum]
  change LinearMap.trace ℂ V L = 0
  rw [hc, map_zero]

theorem character_schur_scalar (hne : ¬ ρ.IsTrivial) :
    (∑ g, ρ.character g • ρ g⁻¹) =
      ((Fintype.card G : ℂ) / (finrank ℂ V : ℂ)) • (1 : Module.End ℂ V) := by
  let L := ∑ g : G, ρ.character g • ρ g⁻¹
  have hL (t : G) : L * ρ t = ρ t * L := by
    simp only [L, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, ← map_mul]
    refine Fintype.sum_equiv (MulAut.conj t⁻¹).toEquiv _ _ fun g => ?_
    change _ = ρ.character (t⁻¹ * g * (t⁻¹)⁻¹) • ρ (t * (t⁻¹ * g * (t⁻¹)⁻¹)⁻¹)
    rw [ρ.char_conj]
    simp only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  obtain ⟨c, hc⟩ := scalar_of_commuting ρ L hL
  have hN : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hN
  have htrace : (Nat.card G : ℂ)⁻¹ * LinearMap.trace ℂ V L = 1 := by
    have h := ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ
    rw [IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at h
    simpa only [L, map_sum, map_smul, smul_eq_mul, Representation.character] using h
  rw [hc, map_smul, smul_eq_mul, LinearMap.trace_one] at htrace
  have : Nontrivial V := by
    rcases subsingleton_or_nontrivial V with h | h
    · exact (hne ⟨fun _ => Subsingleton.elim _ _⟩).elim
    · exact h
  have hr : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'
  have hs : c = (Fintype.card G : ℂ) / (finrank ℂ V : ℂ) := by
    rw [eq_div_iff hr, Fintype.card_eq_nat_card]
    calc
      _ = (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * (c * finrank ℂ V)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
      _ = _ := by rw [htrace, mul_one]
  rw [hs] at hc
  exact hc

/-- The Schur data used in the finite-contact proof follow from the
standard nontrivial irreducible Artin representation hypotheses. -/
theorem schur_of_representation (hne : ¬ ρ.IsTrivial) :
    Schur ρ.character (finrank ℂ V : ℝ) := by
  have : Nontrivial V := by
    rcases subsingleton_or_nontrivial V with h | h
    · exact (hne ⟨fun _ => Subsingleton.elim _ _⟩).elim
    · exact h
  refine ⟨by exact_mod_cast (finrank_pos (R := ℂ) (M := V)), by simp, character_zero_sum ρ hne,
    character_norm ρ, fun t => ?_⟩
  have h := congrArg (fun M : Module.End ℂ V => LinearMap.trace ℂ V (M * ρ t))
    (character_schur_scalar ρ hne)
  simp only [Finset.sum_mul, smul_mul_assoc, one_mul, map_sum, map_smul, smul_eq_mul] at h
  simp only [character_inverse, mul_inv_rev, inv_inv]
  simp only [Representation.character, map_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  exact h

end ArtinSpectralHeight.Frobenius
