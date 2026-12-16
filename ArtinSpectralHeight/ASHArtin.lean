import ArtinSpectralHeight.UpstreamASH
import ArtinSpectralHeight.ArchRectangle
import ArtinSpectralHeight.ASHJetPivots
import ArtinSpectralHeight.ASHJetPlaces
import ArtinSpectralHeight.ArchLiteral
import ArtinSpectralHeight.ASHPrimePowers
import ArtinSpectralHeight.ArchEmbeddings

/-! A direct entry point from the explicit local form of ASH (10.2),
(10.5). The theorem keeps every source-to-data hypothesis visible. -/

noncomputable section

namespace ArtinSpectralHeight

/-- Equation (10.5) is supplied before zeroing flag weights or aggregating
the local gains. The scalar volume and kernel identifications below are
separate from the inequality and may be discharged by the bridge lemmas. -/
theorem normalized_artin_of_weighted_ash
    {ι G E P : Type} [Group G] [Fintype G] [Field E] [Fintype P]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (D : Signed.StandardData E G P) (c : G → G) (a : ℝ)
    (U : (_T : ℝ) → (m : ℕ) → Signed.SitewiseASHData G (Fin (m+1)) E P)
    (flagVolume : ∀ (_T : ℝ) (m : ℕ),
      (P → E × E) → (P → ℝ) → P → Signed.GeometricVol G (Fin (m+1)) E)
    (scalar : ∀ (_T : ℝ) (m : ℕ), Signed.ScalarVol G (Fin (m+1)))
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.WeightedIndependentOrders
      D (Overlap.w T m) (U T m) (flagVolume T m))
    (hzero : ∀ T m v, flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v =
      (U T m).volume v)
    (hdiff : ∀ T m, (U T m).totalDifferent D = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m, (U T m).totalContact D =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)))
    (harch : ∀ T, 0 < T → ∀ m k l b, Signed.unsignedArch (U T m).arch k l b =
      Signed.unsignedArch (Archimedean.canonical c T a m) k l b)
    (hscalar : ∀ T m, Signed.ScalarRule ((U T m).totalContact D) (scalar T m))
    (hpresented : ∀ T m, Signed.Presented (scalar T m)
      (Signed.axisVolume ((U T m).totalVolume D)))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_representations ρ hirr hne lower cosets a
    (fun T m => Archimedean.canonical c T a m) ?_
    (fun T _ m => Archimedean.canonical_reciprocal c T a m) classicalData hEuler
  intro T hT m
  have hs := hscalar T m
  rw [hcontact T m] at hs
  exact ((thm10_2 T hT m).toGeometricOrders (hzero T m)
    (hdiff T m) (hcontact T m) (harch T hT m)
    (scalar T m) hs (hpresented T m)).toPresentedOrders

/-- The unsigned source with literal reciprocal rectangles; the mesh orientation equality is proved. -/
theorem normalized_artin_of_source_rectangles
    {ι G E P : Type} [Group G] [Fintype G] [Field E] [Fintype P]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (D : Signed.StandardData E G P) (c : G → G) (a : ℝ)
    (hc : ∀ j, c j * c j = 1)
    (flagVolume : ∀ (_T : ℝ) (m : ℕ),
      (P → E × E) → (P → ℝ) → P → Signed.GeometricVol G (Fin (m+1)) E)
    (contact : ∀ (_T : ℝ) (m : ℕ), P → Signed.Form G (Fin (m+1)))
    (different : P → ℝ)
    (scalar : ∀ (_T : ℝ) (m : ℕ), Signed.ScalarVol G (Fin (m+1)))
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.WeightedIndependentOrders
      D (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (contact T m) different
        (Archimedean.rectangleData c T a m)) (flagVolume T m))
    (hdiff : ∑ v, D.weight v * different v = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m, (∑ v, D.weight v • contact T m v) =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)))
    (hscalar : ∀ T m, Signed.ScalarRule (∑ v, D.weight v • contact T m v) (scalar T m))
    (hpresented : ∀ T m, Signed.Presented (scalar T m)
      (Signed.axisVolume (fun k y => ∑ v, D.weight v *
        flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y)))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  let U : (_T : ℝ) → (m : ℕ) → Signed.SitewiseASHData G (Fin (m+1)) E P :=
    fun T m => Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (contact T m)
      different (Archimedean.rectangleData c T a m)
  exact normalized_artin_of_weighted_ash ρ hirr hne lower cosets D c a U
    flagVolume scalar thm10_2 (fun _ _ _ => rfl) (fun _ _ => hdiff) hcontact
    (fun T hT m => Archimedean.unsignedArch_rectangleData_eq c hc hT a m)
    hscalar hpresented classicalData hEuler

/-- With the source's jet-cokernel bands, neither ScalarRule nor Presented is assumed. -/
theorem normalized_artin_of_source_bands
    {ι G E P : Type} [Group G] [Fintype G] [Field E] [Fintype P]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (D : Signed.StandardData E G P) (c : G → G) (a : ℝ)
    (hc : ∀ j, c j * c j = 1)
    (flagVolume : ∀ (_T : ℝ) (m : ℕ),
      (P → E × E) → (P → ℝ) → P → Signed.GeometricVol G (Fin (m+1)) E)
    (contact : ∀ (_T : ℝ) (m : ℕ), P → Signed.Form G (Fin (m+1)))
    (different : P → ℝ)
    (bands : ∀ (_T : ℝ) (m : ℕ), Signed.ASHJet.FiniteBands G (Fin (m+1)))
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.WeightedIndependentOrders
      D (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (contact T m) different
        (Archimedean.rectangleData c T a m)) (flagVolume T m))
    (hdiff : ∑ v, D.weight v * different v = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m, (∑ v, D.weight v • contact T m v) =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)))
    (hjet : ∀ T m, Signed.ASHJet.Realizes (bands T m) (∑ v, D.weight v • contact T m v)
      (fun k y => ∑ v, D.weight v *
        flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y))
    (hscalar : ∀ T m k, ((bands T m).band k).ScalarLengthIdentity)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  exact normalized_artin_of_source_rectangles ρ hirr hne lower cosets D c a hc
    flagVolume contact different (fun T m => (bands T m).scalarVolume)
    thm10_2 hdiff hcontact
    (fun T m => (hjet T m).scalarRule (hscalar T m))
    (fun T m => (hjet T m).presented) classicalData hEuler

/-- Internal bridge with the all-order scalar identity. -/
theorem normalized_artin_of_axis_bands
    {ι G E : Type} [Group G] [Fintype G] [Field E]
    (P : ℝ → Type) [∀ T, Fintype (P T)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (D : ∀ T, Signed.StandardData E G (P T)) (c : G → G)
    (hc : ∀ j, c j * c j = 1) (hn : ∀ j, c j ≠ 1)
    (rank : G → ℕ) (hr : Function.Injective rank)
    (flagVolume : ∀ (T : ℝ) (m : ℕ),
      (P T → E × E) → (P T → ℝ) → P T → Signed.GeometricVol G (Fin (m+1)) E)
    (contact : ∀ (T : ℝ) (m : ℕ), P T → Signed.Form G (Fin (m+1)))
    (different : ∀ T, P T → ℝ)
    (bands : ∀ (_T : ℝ) (m : ℕ), Signed.ASHJet.FiniteBands G (Fin (m+1)))
    (height : E × E → ℝ) (hheight : ∀ j : Bool, height (Signed.axis j) = 0)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (contact T m) (different T)
        (Archimedean.canonical c T Archimedean.gammaShift m))
      (Archimedean.literalArch c rank T m) height)
    (hdiff : ∀ T, ∑ v, (D T).weight v * different T v = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m f, (∑ v, (D T).weight v • contact T m v) f f =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)) f f)
    (hjet : ∀ T m, Signed.ASHJet.Realizes (bands T m) (∑ v, (D T).weight v • contact T m v)
      (fun k y => ∑ v, (D T).weight v *
        flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y))
    (hscalar : ∀ T m k, ((bands T m).band k).ScalarLengthIdentity)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_representations ρ hirr hne lower cosets Archimedean.gammaShift
    (fun T m => Archimedean.canonical c T Archimedean.gammaShift m) ?_
    (fun T _ m => Archimedean.canonical_reciprocal c T Archimedean.gammaShift m)
    classicalData hEuler
  intro T hT m
  refine ⟨Overlap.w_nonneg T m, (bands T m).scalarVolume,
    Signed.axisVolume (fun k y => ∑ v, (D T).weight v *
      flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y), ?_, ?_, ?_⟩
  · intro k
    exact ((hjet T m).scalarRule (hscalar T m) k).trans
      (hcontact T m (Signed.asReal k))
  · exact (hjet T m).presented
  · have h' := (thm10_2 T hT m).toHeightInequality hheight
      (Archimedean.literalArch_eq c hc hn rank hr hT)
    intro k l b hs hb
    have h'' := h' k l b hs hb
    simp only [Signed.SitewiseASHData.totalDifferent, Signed.SitewiseASHData.totalContact,
      Signed.SitewiseASHData.ofFlagVolume, Signed.axisVolume, Signed.SitewiseASHData.totalVolume] at h''
    simpa only [Signed.axisVolume, hdiff T, hcontact T m (Signed.asReal k)] using h''

theorem normalized_artin_of_theorem10_2
    {ι G E : Type} [Group G] [Fintype G] [Field E]
    (P : ℝ → Type) [∀ T, Fintype (P T)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (D : ∀ T, Signed.StandardData E G (P T)) (c : G → G)
    (hc : ∀ j, c j * c j = 1) (hn : ∀ j, c j ≠ 1)
    (rank : G → ℕ) (hr : Function.Injective rank)
    (flagVolume : ∀ (T : ℝ) (m : ℕ),
      (P T → E × E) → (P T → ℝ) → P T → Signed.GeometricVol G (Fin (m+1)) E)
    (contact : ∀ (T : ℝ) (m : ℕ), P T → Signed.Form G (Fin (m+1)))
    (different : ∀ T, P T → ℝ)
    (bands : ∀ (_T : ℝ) (m : ℕ), Signed.ASHJet.FiniteBands G (Fin (m+1)))
    (height : E × E → ℝ) (hheight : ∀ j : Bool, height (Signed.axis j) = 0)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (contact T m) (different T)
        (Archimedean.canonical c T Archimedean.gammaShift m))
      (Archimedean.literalArch c rank T m) height)
    (hdiff : ∀ T, ∑ v, (D T).weight v * different T v = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m f, (∑ v, (D T).weight v • contact T m v) f f =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)) f f)
    (hjet : ∀ T m, Signed.ASHJet.Realizes (bands T m) (∑ v, (D T).weight v • contact T m v)
      (fun k y => ∑ v, (D T).weight v *
        flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y))
    (hscalar : ∀ T m k, ((bands T m).band k).ScalarPivotLaw)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_representations ρ hirr hne lower cosets Archimedean.gammaShift
    (fun T m => Archimedean.canonical c T Archimedean.gammaShift m) ?_
    (fun T _ m => Archimedean.canonical_reciprocal c T Archimedean.gammaShift m)
    classicalData hEuler
  intro T hT m
  refine ⟨Overlap.w_nonneg T m, (bands T m).scalarVolume,
    Signed.axisVolume (fun k y => ∑ v, (D T).weight v *
      flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y), ?_, ?_, ?_⟩
  · intro k
    exact ((hjet T m).scalarRule (fun j => (hscalar T m j).scalarLengthIdentity) k).trans
      (hcontact T m (Signed.asReal k))
  · exact (hjet T m).presented
  · have h' := (thm10_2 T hT m).toHeightInequality hheight
      (Archimedean.literalArch_eq c hc hn rank hr hT)
    intro k l b hs hb
    have h'' := h' k l b hs hb
    simp only [Signed.SitewiseASHData.totalDifferent, Signed.SitewiseASHData.totalContact,
      Signed.SitewiseASHData.ofFlagVolume, Signed.axisVolume, Signed.SitewiseASHData.totalVolume] at h''
    simpa only [Signed.axisVolume, hdiff T, hcontact T m (Signed.asReal k)] using h''

/-- The conjugation labels are constructed from the Galois number field, and the packets use the actual prime-power exponent. -/
theorem normalized_artin_of_galois_source
    {ι E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [NumberField.IsTotallyComplex E] [Fintype (E ≃ₐ[ℚ] E)]
    (P : ℝ → Type) [∀ T, Fintype (P T)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ (E ≃ₐ[ℚ] E) (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily (E ≃ₐ[ℚ] E))
    (primes : ℕ → ASHResidue.PrimePlaces (E ≃ₐ[ℚ] E))
    (D : ∀ T, Signed.StandardData E (E ≃ₐ[ℚ] E) (P T))
    (iota : E →+* ℂ)
    (rank : (E ≃ₐ[ℚ] E) → ℕ) (hr : Function.Injective rank)
    (flagVolume : ∀ (T : ℝ) (m : ℕ),
      (P T → E × E) → (P T → ℝ) → P T → Signed.GeometricVol (E ≃ₐ[ℚ] E) (Fin (m+1)) E)
    (contact : ∀ (T : ℝ) (m : ℕ), P T → Signed.Form (E ≃ₐ[ℚ] E) (Fin (m+1)))
    (different : ∀ T, P T → ℝ)
    (bands : ∀ (_T : ℝ) (m : ℕ), Signed.ASHJet.FiniteBands (E ≃ₐ[ℚ] E) (Fin (m+1)))
    (height : E × E → ℝ) (hheight : ∀ j : Bool, height (Signed.axis j) = 0)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (contact T m) (different T)
        (Archimedean.canonical (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) T Archimedean.gammaShift m))
      (Archimedean.literalArch (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g)) rank T m) height)
    (hdiff : ∀ T, ∑ v, (D T).weight v * different T v = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m f, (∑ v, (D T).weight v • contact T m v) f f =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (ASHResidue.PrimePlaces.packets primes n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)) f f)
    (hjet : ∀ T m, Signed.ASHJet.Realizes (bands T m) (∑ v, (D T).weight v • contact T m v)
      (fun k y => ∑ v, (D T).weight v *
        flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v k y))
    (hscalar : ∀ T m k, ((bands T m).band k).ScalarPivotLaw)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (ASHResidue.PrimePlaces.packets primes j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  normalized_artin_of_theorem10_2 P ρ hirr hne lower
    (ASHResidue.PrimePlaces.packets primes) D
    (fun g => Archimedean.complexConjugation (Archimedean.embeddingEquiv iota g))
    (fun g => Archimedean.complexConjugation_mul_self _) (fun g => Archimedean.complexConjugation_ne_one _)
    rank hr flagVolume contact different bands height hheight thm10_2
    hdiff hcontact hjet hscalar classicalData hEuler

/-- Per-place jet presentations directly produce the aggregate realization. -/
theorem normalized_artin_of_local_source
    {ι G E : Type} [Group G] [Fintype G] [Field E]
    (P : ℝ → Type) [∀ T, Fintype (P T)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (D : ∀ T, Signed.StandardData E G (P T)) (c : G → G)
    (hc : ∀ j, c j * c j = 1) (hn : ∀ j, c j ≠ 1)
    (rank : G → ℕ) (hr : Function.Injective rank)
    (flagVolume : ∀ (T : ℝ) (m : ℕ),
      (P T → E × E) → (P T → ℝ) → P T → Signed.GeometricVol G (Fin (m+1)) E)
    (different : ∀ T, P T → ℝ)
    (localBands : ∀ (T : ℝ) (m : ℕ), P T → Signed.ASHJet.FiniteBands G (Fin (m+1)))
    (height : E × E → ℝ) (hheight : ∀ j : Bool, height (Signed.axis j) = 0)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (fun v => (localBands T m v).contactForm) (different T)
        (Archimedean.canonical c T Archimedean.gammaShift m))
      (Archimedean.literalArch c rank T m) height)
    (hdiff : ∀ T, ∑ v, (D T).weight v * different T v = ∑ g, Inertia.beta lower g)
    (hcontact : ∀ T m f, (∑ v, (D T).weight v • (localBands T m v).contactForm) f f =
      Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n)) f f)
    (haxis : ∀ T m v k l, Signed.axisVolume
      (flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v) k l =
      (localBands T m v).axisVolume k l)
    (hscalar : ∀ T m v k, ((localBands T m v).band k).ScalarPivotLaw)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_axis_bands P ρ hirr hne lower cosets D c hc hn rank hr
    flagVolume (fun T m v => (localBands T m v).contactForm) different
    (fun T m => Signed.ASHJet.flattenPlaces (D T).weight (localBands T m))
    height hheight thm10_2 hdiff hcontact ?_ ?_ classicalData hEuler
  · intro T m
    exact Signed.ASHJet.realizes_flattenPlaces (D T).weight (localBands T m)
      (flagVolume T m (fun _ => Signed.axis true) (fun _ => 0)) (haxis T m)
  · intro T m k
    exact Signed.ASHJet.flattenPlaces_scalarIdentity (D T).weight (localBands T m)
      (fun v j => (hscalar T m v j).scalarLengthIdentity) k

#print axioms normalized_artin_of_local_source

#print axioms normalized_artin_of_galois_source

#print axioms normalized_artin_of_theorem10_2

#print axioms normalized_artin_of_source_bands

#print axioms normalized_artin_of_source_rectangles

#print axioms normalized_artin_of_weighted_ash

end ArtinSpectralHeight
