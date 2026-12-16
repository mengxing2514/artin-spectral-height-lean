import ArtinSpectralHeight.RepresentationTheorem
import ArtinSpectralHeight.ArchCanonical

noncomputable section

namespace ArtinSpectralHeight

/-- Standard ASH geometric data, with canonical reciprocal matrices.
The spectral inequality itself and the arithmetic interpretation of its
inputs remain explicit; no analytic/window bound is assumed. -/
theorem normalized_artin_of_spectral_height
    {ι G E P : Type} [Group G] [Fintype G] [Field E]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (standard : Signed.StandardData E G P) (c : G → G) (a : ℝ)
    (hASH : ∀ T, 0 < T → ∀ m, Signed.GeometricOrders standard c T a m
      (∑ g, Inertia.beta lower g)
      (Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n))))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  normalized_artin_of_representations ρ hirr hne lower cosets a
    (fun T m => Archimedean.canonical c T a m)
    (fun T hT m => (hASH T hT m).toPresentedOrders)
    (fun T _ m => Archimedean.canonical_reciprocal c T a m)
    classicalData hEuler

#print axioms normalized_artin_of_spectral_height

end ArtinSpectralHeight
