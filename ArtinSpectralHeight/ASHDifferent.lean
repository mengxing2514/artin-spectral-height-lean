import ArtinSpectralHeight.Inertia

/-! Algebraic part of Hilbert's different formula, with the classical
local field identification isolated as a per-place input. -/

noncomputable section
open scoped Classical
namespace ArtinSpectralHeight.Inertia
variable {G : Type} [Group G] [Fintype G]

theorem sum_hit (H : Subgroup G) :
    (∑ t : G, hit H t) = (Nat.card H : ℝ) - 1 := by
  unfold hit
  rw [Finset.sum_comm, Nat.card_eq_fintype_card]
  have hs (h : H) :
      (∑ t : G, if (h : G) = t ∧ t ≠ 1 then (1 : ℝ) else 0) =
        if h = 1 then 0 else 1 := by
    rw [Finset.sum_eq_single (h : G)]
    · have he : (h : G) = 1 ↔ h = 1 := ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
      simp [he]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  simp_rw [hs, show ∀ h : H, (if h = 1 then (0 : ℝ) else 1) =
      1 - (if h = 1 then 1 else 0) from fun h => by split_ifs <;> norm_num]
  rw [Finset.sum_sub_distrib]
  simp

/-- Normalized different at a place from its lower ramification groups.
The normalization here is the one used by the ASH contact. -/
def lowerDifferent (D : LowerFamily G) (v : Fin D.count) : ℝ :=
  D.logp v / (Nat.card (D.lower v 0) : ℝ) *
    ∑ j, ((Nat.card (D.lower v j) : ℝ) - 1)

theorem sum_beta_eq_lowerDifferent (D : LowerFamily G) :
    (∑ t : G, beta D t) = ∑ v, D.n v * lowerDifferent D v := by
  unfold beta lowerDifferent
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_hit]

end ArtinSpectralHeight.Inertia
