import ArtinSpectralHeight.ASHNumberFieldEuler
import ArtinSpectralHeight.ASHNumberFieldAdapter
import ArtinSpectralHeight.ASHNumberFieldLower

noncomputable section
open scoped Classical
namespace ArtinSpectralHeight.ASHBand
open ASHResidue.NumberFieldData

/-- A labeling order used only to count unordered pairs once. -/
def canonicalRank (G : Type) [Fintype G] (g : G) : ℕ := (Fintype.equivFin G g).val

theorem canonicalRank_injective (G : Type) [Fintype G] :
    Function.Injective (canonicalRank G) :=
  fun _ _ h => (Fintype.equivFin G).injective (Fin.ext h)

attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- The number field determines the places, weights, projective height,
complex conjugation, residue packets and discriminant support. Only
the completed local jet arithmetic and the explicitly stated classical
theorems are supplied. -/
theorem normalized_artin_of_number_field
    {ι E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype (E ≃ₐ[ℚ] E)] [NumberField.IsTotallyComplex E]
    (iota : E →+* ℂ)
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ (E ≃ₐ[ℚ] E) (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (inputs : ∀ (T : ℝ) (m : ℕ), RamifiedFamily.Inputs (Q := allPrimePlaces E) T m)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (ASHNumberField.indexedData iota (finitePrimeMenu (discriminantFamily E (allRamification E)).support)
        (fun _ _ h => finitePrimeMenu_prime (discriminantFamily E (allRamification E)).prime h) T)
      (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume
        (fun _ _ v k x => (((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).axisVolume k
          (fun g i => decide ((x g i).1 ≠ 0)))
        (fun v => (((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).contactForm)
        (fun v => ((discriminantFamily E (allRamification E)).assemble T 0 (inputs T 0)).localDifferent v.1 v.2)
        (Archimedean.canonical (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) T Archimedean.gammaShift m))
      (Archimedean.literalArch (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) (canonicalRank (E ≃ₐ[ℚ] E)) T m) (Signed.fullStandardHeight (ASHNumberField.fullData iota)))
    (hscalar : ∀ T m (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E (allRamification E)).support) T) k,
      ((((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).band k).ScalarPivotLaw)
    (classicalData : RawEulerArtinData L Λ LK ΛK (fun i =>
      packetAmp (ρ i).character (fun n =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n)))) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  normalized_artin_of_number_field_euler iota ρ hirr hne (allRamification E) inputs
    (ASHNumberField.indexedData iota (finitePrimeMenu (discriminantFamily E (allRamification E)).support)
      (fun _ _ h => finitePrimeMenu_prime (discriminantFamily E (allRamification E)).prime h))
    (ASHNumberField.indexedData_weight iota _ _)
    (canonicalRank (E ≃ₐ[ℚ] E)) (canonicalRank_injective _) (ASHNumberField.fullData iota) thm10_2 hscalar classicalData

#print axioms normalized_artin_of_number_field
end ArtinSpectralHeight.ASHBand
