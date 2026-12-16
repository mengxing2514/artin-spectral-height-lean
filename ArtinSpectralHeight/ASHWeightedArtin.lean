import ArtinSpectralHeight.ASHArtin

noncomputable section

namespace ArtinSpectralHeight

/-- The end-to-end chain with the nonzero flag weights and full
projective height still present in the source theorem premise. -/
theorem normalized_artin_of_weighted_local_source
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
    {AllPlaces : Type} (Dfull : Signed.StandardData E G AllPlaces)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.SourceIndependentOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (fun v => (localBands T m v).contactForm) (different T)
        (Archimedean.canonical c T Archimedean.gammaShift m))
      (flagVolume T m) (Archimedean.literalArch c rank T m) (Signed.fullStandardHeight Dfull))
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
  refine normalized_artin_of_local_source P ρ hirr hne lower cosets D c hc hn rank hr
    flagVolume different localBands (Signed.fullStandardHeight Dfull)
    (Signed.fullStandardHeight_axis Dfull) ?_ hdiff hcontact haxis hscalar classicalData hEuler
  intro T hT m
  exact (thm10_2 T hT m).toAxis (fun _ => rfl)

#print axioms normalized_artin_of_weighted_local_source

end ArtinSpectralHeight
