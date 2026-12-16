import ArtinSpectralHeight.MainTheorem
import ArtinSpectralHeight.Schur

noncomputable section

namespace ArtinSpectralHeight

/-- The representation-level endpoint. Primitive local field data and
the standard Artin identities are the external arithmetic realization;
Schur estimates and packet masses are internal. The separate conductor
calculation is not needed to identify the completing factor here. -/
theorem normalized_artin_of_representations
    {ι G : Type} [Group G] [Fintype G]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (cosets : ℕ → Inertia.CosetFamily G)
    (a : ℝ) (d : ∀ (_T : ℝ) (m : ℕ), Signed.ArchData G (Fin (m+1)))
    (hASH : ∀ T, 0 < T → ∀ m, Signed.PresentedOrders
      (Overlap.w T m) (∑ g, Inertia.beta lower g)
      (Frobenius.contact (Inertia.beta lower) (fun n => Inertia.sigma (cosets n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n))) (d T m))
    (hrec : ∀ T, 0 < T → ∀ m, Archimedean.Reciprocal T a m (d T m))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (cosets j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_presented_inertia (fun i => (ρ i).character)
    (fun i => (Module.finrank ℂ (V i) : ℝ)) ?_ (Inertia.beta lower)
    cosets a d hASH hrec classicalData hEuler
  intro i
  let : (ρ i).IsIrreducible := hirr i
  exact Frobenius.schur_of_representation (ρ i) (hne i)

#print axioms normalized_artin_of_representations

end ArtinSpectralHeight
