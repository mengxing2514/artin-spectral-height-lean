import ArtinSpectralHeight.ASHCanonicalEulerArtin
import ArtinSpectralHeight.ASHFontaineEvaluation
import ArtinSpectralHeight.ASHAdicKernel
import ArtinSpectralHeight.ASHLiteralVolume

noncomputable section
open scoped Classical
namespace ArtinSpectralHeight.ASHBand
open ASHResidue.NumberFieldData
attribute [local instance] Signed.ASHJet.Band.aRing Signed.ASHJet.Band.sRing Signed.ASHJet.Band.algebra
attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- The imported content theorems, separate from the geometry and evaluation. -/
structure JetLengthTheorems {G I : Type} (b : Signed.ASHJet.Band G I) : Type where
  exact_additivity : Signed.ASHJet.ExactAdditive b.length
  admissible_iso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module b.A X] [Module b.A Y], (X ≃ₗ[b.A] Y) →
    b.length.admissible X → b.length.admissible Y

/-- The canonical Artin endpoint now accepts the primitive local evaluation
and content laws, rather than any law about abstract jet quotients. -/
theorem normalized_artin_from_local_evaluation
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
    (localData : ∀ T m (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E (allRamification E)).support) T) k,
      let b := (((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).band k
      b.EvaluationInput × JetLengthTheorems b)
    (classicalData : CanonicalClassicalData L Λ LK ΛK)
    (initialProduct : ∀ i (s : ℂ), 1 < s.re →
      HasProd (fun p => (determinantEulerModel (ρ i)).localFactor p s) (L i s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  apply normalized_artin_from_canonical_det_product iota ρ hirr hne inputs thm10_2
    _ classicalData initialProduct
  intro T m v k
  let d := localData T m v k
  exact d.1.toArithmeticCyclicInput d.2.exact_additivity d.2.admissible_iso

/-- Only values on the two coordinate directions enter the zero-flag
specialization. This transports the source inequality from the literal
cokernel integral without requiring equality on arbitrary marked rows. -/
theorem axisSourceOrders_of_volume_on_axes
    {E G P I : Type} [Field E] [Fintype G] [Fintype P] [Fintype I]
    {D : Signed.StandardData E G P} {w : I → ℝ}
    {U W : Signed.SitewiseASHData G I E P}
    {Astar : (G → I → ℕ) → (G → I → Bool) → (I → ℝ) → ℝ} {height : E × E → ℝ}
    (h : Signed.AxisSourceOrders D w U Astar height)
    (hvol : ∀ v a (l : G → I → Bool),
      U.volume v a (fun g i => Signed.axis (l g i)) =
        W.volume v a (fun g i => Signed.axis (l g i)))
    (hcontact : U.contact = W.contact) (hdiff : U.different = W.different) :
    Signed.AxisSourceOrders D w W Astar height := by
  intro k l b hs hb
  have he : ∀ v,
      U.gain w v k (fun g i => Signed.axis (l g i)) =
        W.gain w v k (fun g i => Signed.axis (l g i)) := by
    intro v
    simp only [Signed.SitewiseASHData.gain, hvol, hcontact, hdiff]
  simpa only [he] using h k l b hs hb

#print axioms axisSourceOrders_of_volume_on_axes

/-- The same endpoint with the original-frequency rank-two volume integral
in the upstream inequality, not the already evaluated mesh sum. -/
theorem normalized_artin_from_literal_axis_volume
    {ι E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype (E ≃ₐ[ℚ] E)] [NumberField.IsTotallyComplex E]
    (iota : E →+* ℂ)
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ (E ≃ₐ[ℚ] E) (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (inputs : ∀ (T : ℝ) (m : ℕ), RamifiedFamily.Inputs (Q := allPrimePlaces E) T m)
    (source : ∀ T (m : ℕ) (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E (allRamification E)).support) T),
      SourceJetFamily (E ≃ₐ[ℚ] E) m (meshShiftCount T v.1.1))
    (hcell : ∀ T m v k x, x ∈ (meshPartition T (Real.log v.1.1) m (meshShiftCount T v.1.1)).cell k →
      source T m v (Real.exp x) = inputs T m v.1 v.2 k)
    (hunit : ∀ T m (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E (allRamification E)).support) T)
      k (j : Fin (inputs T m v.1 v.2 k).Bn.slots),
      meshActive T (Real.log v.1.1) m (meshShiftCount T v.1.1) k ((inputs T m v.1 v.2 k).slot j).1 = false →
      IsUnit ((inputs T m v.1 v.2 k).Bn.parameter j))
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (ASHNumberField.indexedData iota (finitePrimeMenu (discriminantFamily E (allRamification E)).support)
        (fun _ _ h => finitePrimeMenu_prime (discriminantFamily E (allRamification E)).prime h) T)
      (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume
        (fun _ _ v k x => sourceAxisVolume T v.1.1 m (meshShiftCount T v.1.1) (source T m v) k
          (fun g i => decide ((x g i).1 ≠ 0)))
        (fun v => (((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).contactForm)
        (fun v => ((discriminantFamily E (allRamification E)).assemble T 0 (inputs T 0)).localDifferent v.1 v.2)
        (Archimedean.canonical (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) T Archimedean.gammaShift m))
      (Archimedean.literalArch (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) (canonicalRank (E ≃ₐ[ℚ] E)) T m) (Signed.fullStandardHeight (ASHNumberField.fullData iota)))
    (localData : ∀ T m (v : ASHMeshPlaces (allPrimePlaces E) (finitePrimeMenu (discriminantFamily E (allRamification E)).support) T) k,
      let b := (((discriminantFamily E (allRamification E)).assemble T m (inputs T m)).bands v.1 v.2).band k
      b.EvaluationInput × JetLengthTheorems b)
    (classicalData : CanonicalClassicalData L Λ LK ΛK)
    (initialProduct : ∀ i (s : ℂ), 1 < s.re →
      HasProd (fun p => (determinantEulerModel (ρ i)).localFactor p s) (L i s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  apply normalized_artin_from_local_evaluation iota ρ hirr hne inputs
    _ localData classicalData initialProduct
  intro T hT m
  refine axisSourceOrders_of_volume_on_axes (thm10_2 T hT m) ?_ ?_ ?_
  all_goals try rfl
  intro v a l
  have hp : 0 < (v.1.1 : ℝ) := by
    exact_mod_cast (finitePrimeMenu_prime (discriminantFamily E (allRamification E)).prime v.1.property).pos
  have hh : (fun g i => decide (((Signed.axis (l g i) : E × E)).1 ≠ 0)) = l := by
    funext g i
    cases h : l g i <;> simp [Signed.axis, h]
  simp only [Signed.SitewiseASHData.ofFlagVolume, hh]
  exact sourceAxisVolume_eq_meshBands ((discriminantFamily E (allRamification E)).atPlace v.1 v.2)
    hp m _ (source T m v) (inputs T m v.1 v.2) (hcell T m v) (hunit T m v) _ _

#print axioms normalized_artin_from_local_evaluation
#print axioms normalized_artin_from_literal_axis_volume
end ArtinSpectralHeight.ASHBand
