import ArtinSpectralHeight.ASHNumberFieldHeight
import ArtinSpectralHeight.ASHNumberFieldWeights
import ArtinSpectralHeight.ASHLocalArtin

/-!
# Numerical fields in the raw ASH inequality

Use the same finite-place identifiers as the local residue calculation.
The finite menu indexes all places above each retained rational prime.
Its weights equal the normalized residue weights by the fundamental
degree identity, with no separate comparison premise. The full height
still runs over all finite places, not the menu.
-/

noncomputable section
open NumberField
open ArtinSpectralHeight.ASHResidue.NumberFieldData

namespace ArtinSpectralHeight.ASHNumberField

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)]

abbrev NumberFieldSites (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype (E ≃ₐ[ℚ] E)] (menu : ℝ → Finset ℕ) (T : ℝ) :=
  ASHMeshPlaces (allPrimePlaces E) menu T

private theorem rationalIdeal_ne_bot {p : ℕ} (hp : p.Prime) :
    rationalIdeal p ≠ ⊥ := by
  intro h
  exact hp.ne_zero (by exact_mod_cast Ideal.span_singleton_eq_bot.mp h)

private def finitePlace {p : ℕ} (hp : p.Prime) (v : Place E p) : FinitePlace E :=
  FinitePlace.mk ⟨v.1, v.2.1, Ideal.ne_bot_of_mem_primesOver (rationalIdeal_ne_bot hp) v.2⟩

/-- Reuse the enumeration in the Frobenius packet; don't pick a second
independent enumeration of places over the same prime. -/
def indexedFinitePlace {p : ℕ} (hp : p.Prime)
    (v : Fin (allPrimePlaces E p).count) : FinitePlace E :=
  finitePlace hp (placeOf E hp v)

theorem indexedFinitePlace_weight {p : ℕ} (hp : p.Prime)
    (v : Fin (allPrimePlaces E p).count) :
    localWeight (indexedFinitePlace hp v) = (allPrimePlaces E p).weight v := by
  rw [allPrimePlaces_weight_eq E hp v]
  simp only [indexedFinitePlace, finitePlace, localWeight, localDegree, FinitePlace.maximalIdeal_mk,
    placeWeight, card_galois]

def indexedData (iota : E →+* ℂ) (menu : ℝ → Finset ℕ)
    (hmenu : ∀ T p, p ∈ menu T → p.Prime) (T : ℝ) :
    Signed.StandardData E (E ≃ₐ[ℚ] E) (NumberFieldSites E menu T) :=
  standardData iota (fun v => indexedFinitePlace (hmenu T v.1 v.1.2) v.2)

theorem indexedData_weight (iota : E →+* ℂ) (menu : ℝ → Finset ℕ)
    (hmenu : ∀ T p, p ∈ menu T → p.Prime) (T : ℝ) (v : NumberFieldSites E menu T) :
    (indexedData iota menu hmenu T).weight v = (allPrimePlaces E v.1).weight v.2 :=
  indexedFinitePlace_weight _ _

def fullData (iota : E →+* ℂ) : Signed.StandardData E (E ≃ₐ[ℚ] E) (FinitePlace E) :=
  standardData iota id

theorem fullData_height (iota : E →+* ℂ) (x : E × E) :
    Signed.fullStandardHeight (fullData iota) x = height x :=
  standardHeight_full iota x

end ArtinSpectralHeight.ASHNumberField

#print axioms ArtinSpectralHeight.ASHNumberField.indexedData_weight
#print axioms ArtinSpectralHeight.ASHNumberField.fullData_height
