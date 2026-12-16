import ArtinSpectralHeight.ASHMeshConstruction
import ArtinSpectralHeight.ASHNumberFieldWeights
import Mathlib.Data.Nat.PrimeFin

/-! The field discriminant bounds the rational-prime support of the lower
ramification filtration. Inertia and its Frobenius lifts are the actions
on Mathlib number-field residue rings, not an independently supplied
family of finite group cosets. -/

noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHBand
open ASHResidue.NumberFieldData

attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

def discriminantFamily (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype (E ≃ₐ[ℚ] E)]
    (lower : ∀ p (v : Fin (allPrimePlaces E p).count),
      Ramification ((allPrimePlaces E p).data v)) :
    RamifiedFamily (allPrimePlaces E) where
  support := (NumberField.discr E).natAbs.primeFactors
  prime _ h := (Nat.mem_primeFactors.mp h).1
  atPlace := lower
  unramified p hp hn v := by
    have hd : ¬ p ∣ (NumberField.discr E).natAbs := by
      intro h
      exact hn (hp.mem_primeFactors h (by simpa using NumberField.discr_ne_zero E))
    exact allPrimePlaces_inertia_bot_of_not_dvd_discr E hp hd v

theorem normalized_artin_of_number_field_mesh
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
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets (allPrimePlaces E) j)) n *
          Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  normalized_artin_of_canonical_mesh ρ hirr hne (discriminantFamily E lower)
    inputs D hweight (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g))
    (fun g => Archimedean.complexConjugation_mul_self _)
    (fun g => Archimedean.complexConjugation_ne_one _)
    rank hr Dfull thm10_2 hscalar classicalData hEuler

#print axioms discriminantFamily
#print axioms normalized_artin_of_number_field_mesh

end ArtinSpectralHeight.ASHBand
