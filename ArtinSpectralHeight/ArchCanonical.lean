import ArtinSpectralHeight.ArchMatrix
import ArtinSpectralHeight.Primitive

/-!
# Canonical finite ASH matrix and conjugation average

Use one group element c(j) for each embedding j, after identifying
the embeddings via a base embedding and the Galois group. For actual
complex conjugations the left multiplications are fixed-point-free
involutions. Only the permutation property is needed for the analytic
estimate. Orientation is by *frequency* as in ArchMatrix, so there is
no second division by two in the reflected kernel.
-/

noncomputable section

namespace ArtinSpectralHeight.Archimedean

variable {G : Type} [Group G] [Fintype G]

open Classical in
def conjugationAverage (c : G → G) (g h : G) : ℝ :=
  (∑ j, if c j * g = h then (1 : ℝ) else 0) / (Fintype.card G : ℝ)

theorem conjugationAverage_row (c : G → G) (g : G) :
    ∑ h, conjugationAverage c g h = 1 := by
  classical
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold conjugationAverage
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [hn]

theorem conjugationAverage_col (c : G → G) (h : G) :
    ∑ g, conjugationAverage c g h = 1 := by
  classical
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold conjugationAverage
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [← eq_inv_mul_iff_mul_eq, hn]

theorem conjugationAverage_nonneg (c : G → G) (g h : G) :
    0 ≤ conjugationAverage c g h := by
  unfold conjugationAverage
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

theorem conjugationAverage_self (c : G → G) (hc : ∀ j, c j ≠ 1) (g : G) :
    conjugationAverage c g g = 0 := by
  classical
  have h (j : G) : c j * g ≠ g := fun he => hc j (mul_right_cancel (he.trans (one_mul g).symm))
  simp [conjugationAverage, h]

theorem conjugationAverage_symm (c : G → G) (hc : ∀ j, c j * c j = 1) (g h : G) :
    conjugationAverage c g h = conjugationAverage c h g := by
  classical
  have hs (j : G) (a b : G) (he : c j * a = b) : c j * b = a := by
    rw [← he, ← mul_assoc, hc, one_mul]
  have he (j : G) : c j * g = h ↔ c j * h = g := ⟨hs j _ _, hs j _ _⟩
  unfold conjugationAverage
  simp only [he]

/-- The entries are defined from the very same reciprocal overlap integral
as the finite contacts. The parameter a is the fixed diagonal shift
γ + log(2π) in the paper; no estimate on it is assumed. -/
def canonical (c : G → G) (T a : ℝ) (m : ℕ) : Signed.ArchData G (Cells m) where
  diag i := entry T a m i i
  same i j := if i = j then 0 else -entry T a m i j
  reflection g i h j := conjugationAverage c g h * entryR T m i j

theorem canonical_reciprocal (c : G → G) (T a : ℝ) (m : ℕ) :
    Reciprocal T a m (canonical c T a m) where
  diagonal _ := rfl
  self_zero i := by simp [canonical]
  distinct i j h := by simp [canonical, h]
  reflection := ⟨conjugationAverage c, conjugationAverage_row c, conjugationAverage_col c,
    fun _ _ _ _ => rfl⟩

end ArtinSpectralHeight.Archimedean

namespace ArtinSpectralHeight.Signed

variable {G E P : Type} [Group G] [Fintype G] [Field E]

/-- Geometric ASH input for a single mesh. V₁ and V are the scalar
and general primitive-row local volumes after summing over places.
No archimedean estimate or signed identity is supplied as an input. -/
def GeometricOrders (D : StandardData E G P) (c : G → G)
    (T a : ℝ) (m : ℕ) (δ : ℝ) (C : Form G (Fin (m+1))) : Prop :=
  ∃ (V₁ : ScalarVol G (Fin (m+1))) (V : GeometricVol G (Fin (m+1)) E),
    ScalarRule C V₁ ∧ Presented V₁ (axisVolume V) ∧
    StandardASH D (Overlap.w T m) δ C (Archimedean.canonical c T a m) V

theorem GeometricOrders.toPresentedOrders {D : StandardData E G P} {c : G → G}
    {T a : ℝ} {m : ℕ} {δ : ℝ} {C : Form G (Fin (m+1))}
    (h : GeometricOrders D c T a m δ C) :
    PresentedOrders (Overlap.w T m) δ C (Archimedean.canonical c T a m) := by
  obtain ⟨V₁, V, h₁, hp, h₂⟩ := h
  exact presentedOrders_of_standard D _ _ _ _ V₁ V (Overlap.w_nonneg T m) h₁ hp h₂

end ArtinSpectralHeight.Signed