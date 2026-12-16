import ArtinSpectralHeight.ASHCyclicArtin
import ArtinSpectralHeight.DeterminantEuler

noncomputable section
open scoped Classical
namespace ArtinSpectralHeight.ASHBand
open ASHResidue.NumberFieldData
attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- The right-half-plane input may be the usual determinant Euler
product; the conversion to the logarithmic germ is a deduction. -/
theorem normalized_artin_from_determinant_euler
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
    (lengthData : ∀ T m (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E (allRamification E)).support) T) k,
      ((((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).band k).ArithmeticCyclicInput)
    (classicalData : RawDetArtinData L Λ LK ΛK (fun i =>
      packetAmp (ρ i).character (fun n =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n)))) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  let r (i : ι) : ℝ := Module.finrank ℂ (V i)
  let σ (n : ℕ) := Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n)
  have hs (i : ι) : Frobenius.Schur (ρ i).character (r i) := by
    let := hirr i
    exact Frobenius.schur_of_representation (ρ i) (hne i)
  have hp : PacketProbability σ :=
    packetProbability_inertia (ASHResidue.PrimePlaces.packets (allPrimePlaces E))
  exact normalized_artin_of_number_field_cyclic iota ρ hirr hne inputs thm10_2 lengthData
    (classicalData.toRawEulerArtinData r (fun i => (hs i).rank_pos.le)
      (fun i => packetAmp_hamp (hs i) σ hp))

#print axioms normalized_artin_from_determinant_euler
end ArtinSpectralHeight.ASHBand
