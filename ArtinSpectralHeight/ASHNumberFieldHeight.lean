import ArtinSpectralHeight.ASHNumberFieldNorm
import ArtinSpectralHeight.ArchEmbeddings
import ArtinSpectralHeight.Primitive

/-!
# The full standard-Hermitian height in ASH (10.1)

All infinite embeddings are included once and the finite term runs over
all finite places, independently of a mesh's finite gain menu. The
coordinate rows used for the application have height zero. We also prove
projective invariance for general nonzero rows from Mathlib's product
formula; the complete height, rather than just the axis values, is the
one used in the external premise.
-/

noncomputable section
open NumberField
open scoped BigOperators

namespace ArtinSpectralHeight.ASHNumberField

variable {E : Type} [Field E] [NumberField E]

def hermitianNorm (φ : E →+* ℂ) (x : E × E) : ℝ :=
  Real.sqrt (‖φ x.1‖ ^ 2 + ‖φ x.2‖ ^ 2)

def idealNorm (v : FinitePlace E) (x : E × E) : ℝ :=
  max (v x.1) (v x.2)

def localValuation (v : FinitePlace E) (x : E × E) : ℝ :=
  -Real.log (Signed.localNorm (absAt v) x)

theorem idealNorm_pos (v : FinitePlace E) {x : E × E} (hx : x ≠ 0) :
    0 < idealNorm v x := by
  by_cases h : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    exact (FinitePlace.pos_iff.mpr h₂).trans_le (le_max_right _ _)
  · exact (FinitePlace.pos_iff.mpr h).trans_le (le_max_left _ _)

/-- Multiplying by the local degree exactly cancels the normalization
of the absolute value, so the product formula uses the same finite term. -/
theorem weighted_localValuation (v : FinitePlace E) {x : E × E} (hx : x ≠ 0) :
    localWeight v * localValuation v x =
    -Real.log (idealNorm v x) / Module.finrank ℚ E := by
  have hlocals : Signed.localNorm (absAt v) x =
      idealNorm v x ^ (localDegree v : ℝ)⁻¹ := by
    unfold Signed.localNorm idealNorm
    simp only [absAt_apply]
    have hd : 0 ≤ (localDegree v : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rcases le_total (v x.1) (v x.2) with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (apply_nonneg _ _) h hd)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (apply_nonneg _ _) h hd)]
  unfold localValuation localWeight
  rw [hlocals, Real.log_rpow (idealNorm_pos v hx)]
  have hv : (localDegree v : ℝ) ≠ 0 := by exact_mod_cast (localDegree_pos v).ne'
  field_simp

def height (x : E × E) : ℝ :=
  (∑ φ : E →+* ℂ, Real.log (hermitianNorm φ x)) / Module.finrank ℚ E -
    ∑' v : FinitePlace E, localWeight v * localValuation v x

/-- Nothing is discarded at the finite places. The term is written in
Mathlib's ideal-norm convention, with the cancellation already made. -/
theorem height_eq (x : E × E) (hx : x ≠ 0) :
    height x =
      (∑ φ : E →+* ℂ, Real.log (hermitianNorm φ x)) / Module.finrank ℚ E +
      ∑' v : FinitePlace E, Real.log (idealNorm v x) / Module.finrank ℚ E := by
  rw [height]
  simp only [weighted_localValuation _ hx, neg_div, tsum_neg, sub_neg_eq_add]

theorem height_axis (j : Bool) : height (Signed.axis j : E × E) = 0 := by
  unfold height localValuation hermitianNorm
  simp only [Signed.axis_primitive, Real.log_one, neg_zero, mul_zero, tsum_zero, sub_zero]
  cases j <;> simp [Signed.axis]

variable [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)]

/-- Select any finite support index map (or the identity for the full
height); use actual Galois automorphisms, embeddings, and places. -/
def standardData {P : Type} (iota : E →+* ℂ) (place : P → FinitePlace E) :
    Signed.StandardData E (E ≃ₐ[ℚ] E) P where
  action g := g.toRingHom
  embedding g := Archimedean.embeddingEquiv iota g
  abs p := absAt (place p)
  weight p := localWeight (place p)

theorem card_galois : Fintype.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E := by
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ E

theorem standardHeight_full (iota : E →+* ℂ) (x : E × E) :
    Signed.standardHeight (standardData iota (id : FinitePlace E → FinitePlace E)) x =
      height x := by
  unfold Signed.standardHeight height
  rw [card_galois (E := E)]
  have harch :
      (∑ g : E ≃ₐ[ℚ] E, Real.log (hermitianNorm (Archimedean.embeddingEquiv iota g) x)) =
        ∑ φ : E →+* ℂ, Real.log (hermitianNorm φ x) :=
    Equiv.sum_comp (Archimedean.embeddingEquiv iota) (fun φ => Real.log (hermitianNorm φ x))
  erw [harch]
  simp only [standardData, localValuation, id_eq, mul_neg, tsum_neg, sub_neg_eq_add]

end ArtinSpectralHeight.ASHNumberField

#print axioms ArtinSpectralHeight.ASHNumberField.standardHeight_full
#print axioms ArtinSpectralHeight.ASHNumberField.weighted_localValuation
#print axioms ArtinSpectralHeight.ASHNumberField.height_axis
