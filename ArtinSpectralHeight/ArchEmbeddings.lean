import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Galois enumeration of complex embeddings and their conjugation edges

The group-indexed average in ASH uses **all** embeddings, not one
representative per conjugate pair. For a finite Galois number field
every embedding is obtained once from a chosen base embedding. For
a totally complex field, each associated complex conjugation is a
nonidentity involution. The embedding action on labels is by *left*
multiplication by this involution, as in ASH (5.2).
-/

noncomputable section
open scoped BigOperators
open NumberField NumberField.ComplexEmbedding

namespace ArtinSpectralHeight.Archimedean

variable {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]

omit [IsGalois ℚ E] in
private theorem Rat_comp (φ ψ : E →+* ℂ) :
    φ.comp (algebraMap ℚ E) = ψ.comp (algebraMap ℚ E) := by
  ext q
  simp

/-- With one fixed complex embedding, the Galois group enumerates all
complex embeddings, regardless of the choice of base. -/
def embeddingEquiv (iota : E →+* ℂ) : (E ≃ₐ[ℚ] E) ≃ (E →+* ℂ) :=
  Equiv.ofBijective (fun g => iota.comp g.toRingHom) ⟨
    fun _ _ h => AlgEquiv.ext fun x => iota.injective (RingHom.congr_fun h x),
    fun ψ => by
      obtain ⟨g, hg⟩ := exists_comp_symm_eq_of_comp_eq iota ψ (Rat_comp _ _)
      exact ⟨g.symm, hg⟩⟩

theorem embeddingEquiv_apply (iota : E →+* ℂ) (g : E ≃ₐ[ℚ] E) :
    embeddingEquiv iota g = iota.comp g.toRingHom := rfl

/-- Complex conjugation associated to the specified embedding:
composition on the right by this automorphism conjugates that embedding. -/
def complexConjugation (φ : E →+* ℂ) : E ≃ₐ[ℚ] E :=
  (embeddingEquiv φ).symm (conjugate φ)

theorem complexConjugation_isConj (φ : E →+* ℂ) :
    IsConj φ (complexConjugation φ) := by
  exact ((embeddingEquiv φ).apply_symm_apply (conjugate φ)).symm

theorem complexConjugation_mul_self (φ : E →+* ℂ) :
    complexConjugation φ * complexConjugation φ = 1 := by
  ext x
  exact isConj_apply_apply (complexConjugation_isConj φ) x

theorem complexConjugation_ne_one [IsTotallyComplex E] (φ : E →+* ℂ) :
    complexConjugation φ ≠ 1 :=
  (isConj_ne_one_iff (complexConjugation_isConj φ)).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal φ)

/-- The label g, evaluated at φ, is conjugated by passing to cφ * g. -/
theorem left_label_conjugation (φ : E →+* ℂ) (g : E ≃ₐ[ℚ] E) :
    conjugate (φ.comp g.toRingHom) = φ.comp ((complexConjugation φ) * g).toRingHom := by
  ext x
  exact ((complexConjugation_isConj φ).eq (g x)).symm

theorem complexConjugation_conjugate (φ : E →+* ℂ) :
    complexConjugation (conjugate φ) = complexConjugation φ := by
  apply (complexConjugation_isConj (conjugate φ)).ext
  rw [NumberField.ComplexEmbedding.IsConj, involutive_conjugate]
  ext x
  change φ x = star (φ (complexConjugation φ x))
  rw [(complexConjugation_isConj φ).eq, star_star]

variable [Fintype (E ≃ₐ[ℚ] E)]

theorem embedding_average (iota : E →+* ℂ) (f : (E →+* ℂ) → ℝ) :
    ((∑ g : E ≃ₐ[ℚ] E, f (embeddingEquiv iota g)) / (Fintype.card (E ≃ₐ[ℚ] E) : ℝ)) =
      (∑ φ : E →+* ℂ, f φ) / (Fintype.card (E →+* ℂ) : ℝ) := by
  rw [Fintype.card_congr (embeddingEquiv iota)]
  exact congrArg (fun x : ℝ => x / (Fintype.card (E →+* ℂ) : ℝ))
    (Equiv.sum_comp (embeddingEquiv iota) f)

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.embeddingEquiv
#print axioms ArtinSpectralHeight.Archimedean.embedding_average
#print axioms ArtinSpectralHeight.Archimedean.complexConjugation_mul_self
#print axioms ArtinSpectralHeight.Archimedean.complexConjugation_ne_one
#print axioms ArtinSpectralHeight.Archimedean.left_label_conjugation
