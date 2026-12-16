import ArtinSpectralHeight.ASHWeightedArtin
import ArtinSpectralHeight.ASHFiniteBridge
import ArtinSpectralHeight.ASHDifferent

noncomputable section
open scoped Classical

namespace ArtinSpectralHeight

/-- The finite support menu may depend on the window, not on the mesh. -/
abbrev ASHMeshPlaces {G : Type} [Group G] [Fintype G]
    (primes : ℕ → ASHResidue.PrimePlaces G) (menu : ℝ → Finset ℕ) (T : ℝ) :=
  Σ p : (menu T : Type), Fin (primes p).count

namespace ASHBand.GlobalPresentation
attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- Pointwise Hilbert different expression; the field identification
is separate from the finite-sum proof. -/
def localDifferent {G : Type} [Group G] [Fintype G] {T : ℝ} {m : ℕ}
    {P : ℕ → ASHResidue.PrimePlaces G}
    (H : GlobalPresentation T m P) (p : ℕ) (v : Fin (P p).count) : ℝ :=
  (H.ramification p v).unit p * ∑ j, ((Nat.card ((H.ramification p v).lower j) : ℝ) - 1)

theorem localDifferent_eq {G : Type} [Group G] [Fintype G] {T : ℝ} {m : ℕ}
    {P : ℕ → ASHResidue.PrimePlaces G}
    (H : GlobalPresentation T m P) (p : ℕ) (v : Fin (P p).count) :
    H.localDifferent p v = ∑ t : G, (H.ramification p v).diagonal p t := by
  unfold localDifferent Ramification.diagonal
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Inertia.sum_hit]

end ASHBand.GlobalPresentation

/-- End-to-end entry with the finite place contact computed from the
literal band data, rather than supplied as an equality with a prime sum.
Only the zero-flag axes of (10.5) are an input: a single finite menu is
not required to work for arbitrary marked rows. -/
theorem normalized_artin_of_ash_local_fields
    {ι G E : Type} [Group G] [Fintype G] [Field E]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    (lower : Inertia.LowerFamily G) (primes : ℕ → ASHResidue.PrimePlaces G)
    (menu : ℝ → Finset ℕ)
    (H : ∀ (T : ℝ) (m : ℕ), ASHBand.GlobalPresentation T m primes)
    (hmenu : ∀ T m, (H T m).primes = menu T)
    (D : ∀ T, Signed.StandardData E G (ASHMeshPlaces primes menu T)) (c : G → G)
    (hc : ∀ j, c j * c j = 1) (hn : ∀ j, c j ≠ 1)
    (rank : G → ℕ) (hr : Function.Injective rank)
    (flagVolume : ∀ (T : ℝ) (m : ℕ),
      (ASHMeshPlaces primes menu T → E × E) → (ASHMeshPlaces primes menu T → ℝ) → ASHMeshPlaces primes menu T → Signed.GeometricVol G (Fin (m+1)) E)
    (different : ∀ T, ASHMeshPlaces primes menu T → ℝ)
    {AllPlaces : Type} (Dfull : Signed.StandardData E G AllPlaces)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume (flagVolume T m) (fun v => ((H T m).bands v.1 v.2).contactForm) (different T)
        (Archimedean.canonical c T Archimedean.gammaShift m))
      (Archimedean.literalArch c rank T m) (Signed.fullStandardHeight Dfull))
    (hbeta : ∀ T m t, Inertia.beta (H T m).lower t = Inertia.beta lower t)
    (hweight : ∀ T v, (D T).weight v = (primes v.1).weight v.2)
    (hdiffLocal : ∀ T v, different T v =
      (H T 0).localDifferent v.1 v.2)
    (haxis : ∀ T m v k l, Signed.axisVolume
      (flagVolume T m (fun _ => Signed.axis true) (fun _ => 0) v) k l =
      ((H T m).bands v.1 v.2).axisVolume k l)
    (hscalar : ∀ T m (v : ASHMeshPlaces primes menu T) k, (((H T m).bands v.1 v.2).band k).ScalarPivotLaw)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j => Inertia.sigma (ASHResidue.PrimePlaces.packets primes j)) n *
        Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_local_source (ASHMeshPlaces primes menu) ρ hirr hne lower
    (ASHResidue.PrimePlaces.packets primes) D c hc hn rank hr flagVolume different
    (fun T m v => (H T m).bands v.1 v.2) (Signed.fullStandardHeight Dfull)
    (Signed.fullStandardHeight_axis Dfull) thm10_2 ?_ ?_ haxis hscalar classicalData hEuler
  · intro T
    have hsum : (∑ t : G, Inertia.beta (H T 0).lower t) = ∑ t : G, Inertia.beta lower t :=
      Finset.sum_congr rfl fun t _ => hbeta T 0 t
    rw [← hsum]
    calc
      _ = ∑ v : ASHMeshPlaces primes menu T, (primes v.1).weight v.2 *
          (H T 0).localDifferent v.1 v.2 := by
            exact Finset.sum_congr rfl fun v _ => by rw [hweight, hdiffLocal]
      _ = _ := by
        rw [Fintype.sum_sigma]
        change (∑ p : (menu T : Type), ∑ v : Fin (primes p).count,
          (primes p).weight v * (H T 0).localDifferent p v) = _
        rw [Finset.sum_coe_sort (menu T) (fun p : ℕ => ∑ v : Fin (primes p).count,
          (primes p).weight v * (H T 0).localDifferent p v)]
        simp_rw [(H T 0).localDifferent_eq, (H T 0).beta_eq, hmenu T 0, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        exact Finset.sum_comm
  · intro T m f
    have h := (H T m).contact_matches f
    unfold ASHBand.GlobalPresentation.contact at h
    rw [hmenu T m, Frobenius.contact_apply] at h
    rw [Frobenius.contact_apply]
    simp_rw [hbeta T m] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hweight,
      Signed.ASHJet.FiniteBands.contactForm_apply]
    rw [Fintype.sum_sigma]
    change (∑ p : (menu T : Type), ∑ v : Fin (primes p).count,
      (primes p).weight v * ((H T m).bands p v).contact f) = _
    rw [Finset.sum_coe_sort (menu T) (fun p : ℕ => ∑ v : Fin (primes p).count,
      (primes p).weight v * ((H T m).bands p v).contact f)]
    exact h

#print axioms normalized_artin_of_ash_local_fields

end ArtinSpectralHeight
