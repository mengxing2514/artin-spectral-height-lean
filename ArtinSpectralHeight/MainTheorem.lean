import ArtinSpectralHeight.Core
import ArtinSpectralHeight.Spectral
import ArtinSpectralHeight.EulerPacket
import ArtinSpectralHeight.Normalize
import ArtinSpectralHeight.Coordinate
import ArtinSpectralHeight.InertiaPacket

noncomputable section

namespace ArtinSpectralHeight

/-- Explicit bridge from the unsigned ASH inputs on the finite meshes to the
analytic criterion, completion, and induction. The coefficients in the local
contact identity and the Euler logarithmic derivative are the same sequence.
No assumption is made on the desired prime sum, locations of its zeros and
poles, or entire continuation of the input functions. -/
theorem artin_of_independent_orders
    {ι G : Type} [Group G] [Fintype G]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (χ : ι → G → ℂ) (r : ι → ℝ)
    (hχ : ∀ i, Frobenius.Schur (χ i) (r i))
    (β : G → ℝ) (σ : ℕ → G → ℝ) (l : ℕ → ℝ)
    (amp : ι → ℕ → ℂ)
    (hlocal : ∀ i n, 2 ≤ n →
      amp i n = (l n : ℂ) * Frobenius.coeff (χ i) (σ n))
    (hamp : ∀ i n, ‖amp i n‖ ≤ r i * ArithmeticFunction.vonMangoldt n)
    (a : ℝ) (d : ∀ (_T : ℝ) (m : ℕ), Signed.ArchData G (Fin (m+1)))
    (hASH : ∀ T, 0 < T → ∀ m, Signed.IndependentOrders
      (Overlap.w T m) (∑ g, β g)
      (Frobenius.contact β σ l (dirichletCutoff T) (Overlap.w T m)
        (fun n => Overlap.q T m (Real.log n))) (d T m))
    (hrec : ∀ T, 0 < T → ∀ m, Archimedean.Reciprocal T a m (d T m))
    (completion : CompletionData L Λ)
    (induced : InductionData L Λ LK ΛK)
    (hL : ∀ i s, MeromorphicNFAt (L i) s)
    (hne : ∀ i, ∃ s, L i s ≠ 0)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s)) :
    ArtinConclusion LK ΛK := by
  have hsupport (i : ι) (n : ℕ) (hn : amp i n ≠ 0) : 2 ≤ n :=
    artinEuler_support_of_vonMangoldt (amp i) (r i) (hamp i) hn
  have habs (i : ι) := artinEuler_abs_of_vonMangoldt (amp i) (r i)
    (hχ i).rank_pos.le (hamp i)
  apply artin_of_oneSidedWindowBound amp hsupport completion induced hL hne hEuler habs
  intro i
  exact oneSided_of_spectral (hχ i) β σ l (amp i) (hlocal i) a d hASH hrec

/-- Raw meromorphic data version; analytic normal form is constructed, not an extra hypothesis. -/
theorem normalized_artin_of_independent_orders
    {ι G : Type} [Group G] [Fintype G]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (χ : ι → G → ℂ) (r : ι → ℝ)
    (hχ : ∀ i, Frobenius.Schur (χ i) (r i))
    (β : G → ℝ) (σ : ℕ → G → ℝ) (l : ℕ → ℝ)
    (amp : ι → ℕ → ℂ)
    (hlocal : ∀ i n, 2 ≤ n →
      amp i n = (l n : ℂ) * Frobenius.coeff (χ i) (σ n))
    (hamp : ∀ i n, ‖amp i n‖ ≤ r i * ArithmeticFunction.vonMangoldt n)
    (a : ℝ) (d : ∀ (_T : ℝ) (m : ℕ), Signed.ArchData G (Fin (m+1)))
    (hASH : ∀ T, 0 < T → ∀ m, Signed.IndependentOrders
      (Overlap.w T m) (∑ g, β g)
      (Frobenius.contact β σ l (dirichletCutoff T) (Overlap.w T m)
        (fun n => Overlap.q T m (Real.log n))) (d T m))
    (hrec : ∀ T, 0 < T → ∀ m, Archimedean.Reciprocal T a m (d T m))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  artin_of_independent_orders χ r hχ β σ l amp hlocal hamp a d hASH hrec
    classicalData.completion classicalData.inductionData
    (fun i => normalizeArtin_normal (L i)) classicalData.nonzero (classicalData.euler hEuler)

/-- The arithmetic entry point: only actual prime powers are used and their
common coefficients are built from the Frobenius packets. -/
theorem normalized_artin_of_frobenius_packets
    {ι G : Type} [Group G] [Fintype G]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (χ : ι → G → ℂ) (r : ι → ℝ)
    (hχ : ∀ i, Frobenius.Schur (χ i) (r i))
    (β : G → ℝ) (σ : ℕ → G → ℝ) (hσ : PacketProbability σ)
    (a : ℝ) (d : ∀ (_T : ℝ) (m : ℕ), Signed.ArchData G (Fin (m+1)))
    (hASH : ∀ T, 0 < T → ∀ m, Signed.IndependentOrders
      (Overlap.w T m) (∑ g, β g)
      (Frobenius.contact β σ ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n))) (d T m))
    (hrec : ∀ T, 0 < T → ∀ m, Archimedean.Reciprocal T a m (d T m))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (χ i) σ n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  normalized_artin_of_independent_orders χ r hχ β σ ArithmeticFunction.vonMangoldt
    (fun i => packetAmp (χ i) σ) (fun i n _ => packetAmp_hlocal (χ i) σ n)
    (fun i => packetAmp_hamp (hχ i) σ hσ) a d hASH hrec classicalData hEuler

/-- Formulation with presented two-coordinate ASH volumes and actual coset averages. -/
theorem normalized_artin_of_presented_inertia
    {ι G : Type} [Group G] [Fintype G]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (χ : ι → G → ℂ) (r : ι → ℝ)
    (hχ : ∀ i, Frobenius.Schur (χ i) (r i))
    (β : G → ℝ) (cosets : ℕ → Inertia.CosetFamily G)
    (a : ℝ) (d : ∀ (_T : ℝ) (m : ℕ), Signed.ArchData G (Fin (m+1)))
    (hASH : ∀ T, 0 < T → ∀ m, Signed.PresentedOrders
      (Overlap.w T m) (∑ g, β g)
      (Frobenius.contact β (fun n => Inertia.sigma (cosets n)) ArithmeticFunction.vonMangoldt (dirichletCutoff T)
        (Overlap.w T m) (fun n => Overlap.q T m (Real.log n))) (d T m))
    (hrec : ∀ T, 0 < T → ∀ m, Archimedean.Reciprocal T a m (d T m))
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (χ i) (fun j => Inertia.sigma (cosets j)) n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK)
    :=
  normalized_artin_of_frobenius_packets χ r hχ β (fun n => Inertia.sigma (cosets n))
    (packetProbability_inertia cosets) a d
    (fun T hT m => (hASH T hT m).toIndependentOrders) hrec classicalData hEuler

#print axioms normalized_artin_of_presented_inertia
#print axioms normalized_artin_of_frobenius_packets

#print axioms normalized_artin_of_independent_orders

#print axioms artin_of_independent_orders

end ArtinSpectralHeight
