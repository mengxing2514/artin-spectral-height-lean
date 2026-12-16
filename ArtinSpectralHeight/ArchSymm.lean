import ArtinSpectralHeight.Orders
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# Changing orientations of ASH pair coefficients

The source writes a sum over unordered pairs. Representing an edge by
its whole kernel in one orientation, or by half the full kernel in
each orientation, gives the same form. This argument also covers the
same-interval reflected pairs because the two labels are still distinct.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed

variable {G I : Type*} [Fintype G] [Fintype I]

/-- Average the two orientations of each interaction, leaving the entropy
diagonal unchanged. -/
def symmetrize (d : ArchData G I) : ArchData G I where
  diag := d.diag
  same i j := (d.same i j + d.same j i) / 2
  reflection g i h j := (d.reflection g i h j + d.reflection h j g i) / 2

private theorem cross_symm (x y b c : ℝ) : cross x y b c = cross y x c b := by
  unfold cross
  ring

theorem unsignedPair_symm (x y : ℕ) (u v : Bool) (b c : ℝ) :
    unsignedPair x y u v b c = unsignedPair y x v u c b := by
  have h : (0 < x ∧ 0 < y ∧ u = v) ↔ (0 < y ∧ 0 < x ∧ v = u) := by
    constructor <;> rintro ⟨hx, hy, h⟩ <;> exact ⟨hy, hx, h.symm⟩
  unfold unsignedPair
  rw [if_congr h rfl rfl]
  split <;> [ring; exact cross_symm _ _ _ _]

private theorem weightedSymm {J : Type*} [Fintype J] (r k : J → J → ℝ)
    (hk : ∀ x y, k x y = k y x) :
    (∑ x, ∑ y, ((r x y + r y x) / 2) * k x y) = ∑ x, ∑ y, r x y * k x y := by
  have he (x y : J) :
      ((r x y + r y x) / 2) * k x y = (r x y * k x y + r y x * k x y) / 2 := by ring
  simp only [he, ← Finset.sum_div, Finset.sum_add_distrib]
  have hh : (∑ x, ∑ y, r y x * k x y) = ∑ x, ∑ y, r x y * k x y := by
    rw [Finset.sum_comm (f := fun x y => r y x * k x y)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hk y x]
  rw [hh]
  ring

omit [Fintype G] in
theorem unsignedArch_same_symm (d : ArchData G I) (a : G → I → ℕ)
    (l : G → I → Bool) (b : I → ℝ) (g : G) :
    (∑ i, ∑ j, (symmetrize d).same i j *
      unsignedPair (a g i) (a g j) (l g i) (l g j) (b i) (b j)) =
     ∑ i, ∑ j, d.same i j *
      unsignedPair (a g i) (a g j) (l g i) (l g j) (b i) (b j) :=
  weightedSymm d.same _ (fun _i _j => unsignedPair_symm _ _ _ _ _ _)

private theorem reflect_symm (d : ArchData G I) (f : G → I → ℝ) (b : I → ℝ) :
    reflect (symmetrize d) f b = reflect d f b := by
  unfold reflect
  simp_rw [← Finset.sum_product' Finset.univ Finset.univ, Finset.univ_product_univ]
  exact weightedSymm (fun (x y : G × I) => d.reflection x.1 x.2 y.1 y.2)
    (fun x y => cross (f x.1 x.2) (f y.1 y.2) (b x.2) (b y.2))
    (fun x y => cross_symm _ _ _ _)

/-- The unsigned class-pair form is independent of orientation. In
particular, the envelope correction on a marked/unmarked pair is
preserved, not dropped. -/
theorem unsignedArch_symmetrize (d : ArchData G I) (a : G → I → ℕ)
    (l : G → I → Bool) (b : I → ℝ) :
    unsignedArch (symmetrize d) a l b = unsignedArch d a l b := by
  unfold unsignedArch
  change (diagonal d (asReal a) + _ + _) / 2 = _
  have he := Finset.sum_congr rfl
    (fun (g : G) (_ : g ∈ Finset.univ) => unsignedArch_same_symm d a l b g)
  rw [he, reflect_symm]

end ArtinSpectralHeight.Signed

#print axioms ArtinSpectralHeight.Signed.unsignedArch_symmetrize
