import ArtinSpectralHeight.ArchCanonical

/-!
# Normalization from ordered to unordered pairs

The numerical right side of ASH (5.2), and consequently (10.4),
counts each unordered pair once. The conversion below is independent
of the chosen enumeration of the pieces; it is not an extra premise
on the height theorem.
-/

noncomputable section

namespace ArtinSpectralHeight.Archimedean

variable {S : Type*} [Fintype S]

/-- For any injective enumeration, split the ordered sum into its two
orientations. The diagonal is absent. This works for signed weights. -/
theorem sum_pairs_half (rank : S → ℕ) (hr : Function.Injective rank) (k : S → S → ℝ)
    (hs : ∀ s t, k s t = k t s) (hd : ∀ s, k s s = 0) :
    (∑ s, ∑ t, k s t) / 2 = ∑ s, ∑ t, if rank s < rank t then k s t else 0 := by
  let f : S → S → ℝ := fun s t => if rank s < rank t then k s t else 0
  have h (s t : S) : k s t = f s t + f t s := by
    rcases lt_trichotomy (rank s) (rank t) with hst | he | hts
    · simp [f, hst, not_lt_of_ge hst.le]
    · have he' := hr he
      subst t
      simp [f, hd]
    · rw [hs s t]
      simp [f, hts, not_lt_of_ge hts.le]
  have hsum : (∑ s, ∑ t, f t s) = ∑ s, ∑ t, f s t := Finset.sum_comm
  change _ = ∑ s, ∑ t, f s t
  simp_rw [h, Finset.sum_add_distrib, hsum]
  ring

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.sum_pairs_half
