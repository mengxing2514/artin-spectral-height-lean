import ArtinSpectralHeight.ASHDeterminantArtin
import ArtinSpectralHeight.ArtinEulerNumberField

noncomputable section
open scoped Classical Topology
open Filter
namespace ArtinSpectralHeight.ASHBand
open ASHResidue.NumberFieldData
/-- Only the classical continuation/completion and induction statements
are supplied here. The right Euler product uses the canonical operator
built from the actual prime ideal rather than an arbitrary local model. -/
structure CanonicalClassicalData {ι : Type} (L Λ : ι → ℂ → ℂ) (LK ΛK : ℂ → ℂ) where
  meromorphic_L : ∀ i, Meromorphic (L i)
  meromorphic_Λ : ∀ i, Meromorphic (Λ i)
  meromorphic_LK : Meromorphic LK
  meromorphic_ΛK : Meromorphic ΛK
  dual : ι → ι
  rootNumber : ι → ℂ
  root_ne : ∀ i, rootNumber i ≠ 0
  q : ι → ℝ
  q_pos : ∀ i, 0 < q i
  plus : ι → ℕ
  minus : ι → ℕ
  initial : ∀ i (s : ℂ), 1 < s.re →
    L i s = inverseCompletionFactor (q i) (plus i) (minus i) s * Λ i s
  fe : ∀ i (s : ℂ), Λ i =ᶠ[𝓝[≠] s] fun z => rootNumber i * Λ (dual i) (1-z)
  support : Finset ι
  mult : ι → ℕ
  induction : ∀ s : ℂ, 1 < s.re → LK s = ∏ i ∈ support, (L i s) ^ mult i
  completed_induction : ∀ s : ℂ, 1 < s.re → ΛK s = ∏ i ∈ support, (Λ i s) ^ mult i

attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

theorem normalized_artin_from_canonical_det_product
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
    (classicalData : CanonicalClassicalData L Λ LK ΛK)
    (initialProduct : ∀ i (s : ℂ), 1 < s.re →
      HasProd (fun p => (determinantEulerModel (ρ i)).localFactor p s) (L i s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  let d : RawDetArtinData L Λ LK ΛK (fun i =>
      packetAmp (ρ i).character (fun n =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) n))) :=
    { meromorphic_L := classicalData.meromorphic_L
      meromorphic_Λ := classicalData.meromorphic_Λ
      meromorphic_LK := classicalData.meromorphic_LK
      meromorphic_ΛK := classicalData.meromorphic_ΛK
      localModel := fun i => determinantEulerModel (ρ i)
      initialProduct := initialProduct
      dual := classicalData.dual
      rootNumber := classicalData.rootNumber
      root_ne := classicalData.root_ne
      q := classicalData.q
      q_pos := classicalData.q_pos
      plus := classicalData.plus
      minus := classicalData.minus
      initial := classicalData.initial
      fe := classicalData.fe
      support := classicalData.support
      mult := classicalData.mult
      induction := classicalData.induction
      completed_induction := classicalData.completed_induction }
  exact normalized_artin_from_determinant_euler iota ρ hirr hne inputs thm10_2 lengthData d

#print axioms normalized_artin_from_canonical_det_product
end ArtinSpectralHeight.ASHBand
