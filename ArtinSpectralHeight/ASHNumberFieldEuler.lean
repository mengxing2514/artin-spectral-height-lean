import ArtinSpectralHeight.ASHNumberFieldArtin
import ArtinSpectralHeight.ClassicalEuler

noncomputable section
open scoped Classical
namespace ArtinSpectralHeight.ASHBand
open ASHResidue.NumberFieldData

attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- The Euler derivative, initial nonvanishing and initial
holomorphy are deductions from the single classical Euler germ equality. -/
theorem normalized_artin_of_number_field_euler
    {ι E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype (E ≃ₐ[ℚ] E)] [NumberField.IsTotallyComplex E]
    (iota : E →+* ℂ)
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ (E ≃ₐ[ℚ] E) (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : ∀ p (v : Fin (allPrimePlaces E p).count), Ramification ((allPrimePlaces E p).data v))
    (inputs : ∀ (T : ℝ) (m : ℕ), RamifiedFamily.Inputs (Q := allPrimePlaces E) T m)
    (D : ∀ T, Signed.StandardData E (E ≃ₐ[ℚ] E) (ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E lower).support) T))
    (hweight : ∀ T v, (D T).weight v = ((allPrimePlaces E) v.1).weight v.2)
    (rank : (E ≃ₐ[ℚ] E) → ℕ) (hr : Function.Injective rank)
    {AllPlaces : Type} (Dfull : Signed.StandardData E (E ≃ₐ[ℚ] E) AllPlaces)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume
        (fun _ _ v k x => (((discriminantFamily E lower).assemble T m (inputs T m)).bands v.1 v.2).axisVolume k
          (fun g i => decide ((x g i).1 ≠ 0)))
        (fun v => (((discriminantFamily E lower).assemble T m (inputs T m)).bands v.1 v.2).contactForm)
        (fun v => ((discriminantFamily E lower).assemble T 0 (inputs T 0)).localDifferent v.1 v.2)
        (Archimedean.canonical (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) T Archimedean.gammaShift m))
      (Archimedean.literalArch (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) rank T m) (Signed.fullStandardHeight Dfull))
    (hscalar : ∀ T m (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E lower).support) T) k,
      ((((discriminantFamily E lower).assemble T m (inputs T m)).bands v.1 v.2).band k).ScalarPivotLaw)
    (classicalData : RawEulerArtinData L Λ LK ΛK (fun i =>
      packetAmp (ρ i).character (fun n =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n)))) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  have hs (i : ι) : Frobenius.Schur (ρ i).character (Module.finrank ℂ (V i) : ℝ) := by
    letI : (ρ i).IsIrreducible := hirr i
    exact Frobenius.schur_of_representation (ρ i) (hne i)
  obtain ⟨raw, euler⟩ := RawEulerArtinData.packet_bridge
    (fun i => (ρ i).character) (fun i => (Module.finrank ℂ (V i) : ℝ)) hs
    (fun n => Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n))
    (packetProbability_inertia (ASHResidue.PrimePlaces.packets (allPrimePlaces E))) classicalData
  exact normalized_artin_of_number_field_mesh iota ρ hirr hne lower inputs D hweight
    rank hr Dfull thm10_2 hscalar raw euler

#print axioms normalized_artin_of_number_field_euler

end ArtinSpectralHeight.ASHBand
