import ArtinSpectralHeight.ASHActualArtin
import ArtinSpectralHeight.ASHScalarValuation

noncomputable section
open scoped Classical
namespace ArtinSpectralHeight
attribute [local instance] Signed.ASHJet.Band.aRing Signed.ASHJet.Band.sRing Signed.ASHJet.Band.algebra

/-- Intrinsic arithmetic datum for one local jet family. No scalar
pivot law appears in this input. -/
structure Signed.ASHJet.Band.ArithmeticCyclicInput
    {G I : Type} (b : Signed.ASHJet.Band G I) where
  data : b.CyclicValuationsWithUnits
  exact_additivity : Signed.ASHJet.ExactAdditive b.length
  admissible_iso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module b.A X] [Module b.A Y], (X ≃ₗ[b.A] Y) →
    b.length.admissible X → b.length.admissible Y

namespace ASHBand
open ASHResidue.NumberFieldData
attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- The axis form implies the Artin conclusion with the arithmetic
cyclic content law instead of an assumed scalar colength increment. -/
theorem normalized_artin_of_number_field_cyclic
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
    (classicalData : RawEulerArtinData L Λ LK ΛK (fun i =>
      packetAmp (ρ i).character (fun n =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n)))) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_number_field iota ρ hirr hne inputs thm10_2 ?_ classicalData
  intro T m v k
  let d := lengthData T m v k
  exact Signed.ASHJet.Band.scalarPivotLaw_of_cyclicValuationsWithUnits _
    d.data d.exact_additivity d.admissible_iso

#print axioms normalized_artin_of_number_field_cyclic
end ASHBand
end ArtinSpectralHeight
