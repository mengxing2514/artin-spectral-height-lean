import ArtinSpectralHeight.Coordinate

/-!
# The non-strict envelope case, including b = 0 on some cells

This restores the full finite-partition generality of the signed-form
proposition. The character application can use the simpler strict
version directly. An envelope can degenerate on a piece only if its
mark vanishes, so no nonzero numerator is ever divided by a quantity
that tends to zero.
-/

noncomputable section

open Filter
open scoped Topology
namespace ArtinSpectralHeight.Signed

/-- The ratio has a continuous value along admissible enlargements;
the numerator is identically zero if the limiting envelope vanishes. -/
theorem ratio_limit (s b : ℝ) (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 b))
    (hs : |s| ≤ b) : Tendsto (fun n => s / v n) atTop (𝓝 (s / b)) := by
  by_cases h : b = 0
  · have hz : s = 0 := abs_eq_zero.mp (le_antisymm (hs.trans h.le) (abs_nonneg _))
    simp only [hz, zero_div]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds.div hv h

theorem cross_limit (s t b c : ℝ) (v u : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 b)) (hu : Tendsto u atTop (𝓝 c))
    (hs : |s| ≤ b) (ht : |t| ≤ c) :
    Tendsto (fun n => cross s t (v n) (u n)) atTop (𝓝 (cross s t b c)) :=
  ((hv.mul hu).div_const 2).mul
    (((ratio_limit s b v hv hs).pow 2).add ((ratio_limit t c u hu ht).pow 2))

theorem B_envelope_limit (s t b c : ℝ) (v u : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 b)) (hu : Tendsto u atTop (𝓝 c))
    (hs : |s| ≤ b) (ht : |t| ≤ c) :
    Tendsto (fun n => B s t (v n) (u n)) atTop (𝓝 (B s t b c)) := by
  by_cases h : 0 < s*t
  · simp only [B, ite_eq_left h]
    exact tendsto_const_nhds
  · simp only [B, ite_eq_right h]
    exact cross_limit s t b c v u hv hu hs ht

variable {G I : Type*} [Fintype G] [Fintype I]

theorem arch_envelope_limit (d : ArchData G I) (b : I → ℝ) (v : ℕ → I → ℝ)
    (f : G → I → ℝ) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (b i)))
    (hb : ∀ g i, |f g i| ≤ b i) :
    Tendsto (fun n => arch d f (v n)) atTop (𝓝 (arch d f b)) := by
  unfold arch reflect
  refine ((tendsto_const_nhds.add ?_).add ?_).div_const 2
  · refine tendsto_finsetSum _ fun g _ => tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_
    exact B_envelope_limit _ _ _ _ _ _ (hv i) (hv j) (hb g i) (hb g j)
  · refine tendsto_finsetSum _ fun g _ => tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun h _ => tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_
    exact cross_limit _ _ _ _ _ _ (hv i) (hv j) (hb g i) (hb h j)

variable [Nonempty G]

/-- The signed spectral-height inequality with no strictness restriction.
The choice of classes is unchanged even on pieces with zero envelope:
new unmarked pieces have vanishing limiting interactions. -/
theorem signed_form_le (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I)
    (hASH : IndependentOrders w δ C d) (f : G → I → ℝ) (b : I → ℝ)
    (hf : ∀ i, ∑ g, f g i = 0) (hb : ∀ g i, |f g i| ≤ b i) :
    C f f - δ / 2 * R w f ≤ arch d f b := by
  let v (n : ℕ) (i : I) := b i + 1 / denominator n
  have hv (i : I) : Tendsto (fun n => v n i) atTop (𝓝 (b i)) := by
    simpa only [v, denominator, add_zero] using
      (tendsto_const_nhds (x := b i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply ge_of_tendsto (arch_envelope_limit d b v f hv hb)
  filter_upwards with n
  exact signed_form w δ C d hASH f (v n) hf fun g i =>
    (hb g i).trans_lt (lt_add_of_pos_right _ (one_div_pos.mpr (denominator_pos n)))

/-- Fully assembled finite signed statement: the only rank-two input
is the unsigned theorem on actual presentations, before the split. -/
theorem signed_of_presented (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I)
    (hp : PresentedOrders w δ C d) (f : G → I → ℝ) (b : I → ℝ)
    (hf : ∀ i, ∑ g, f g i = 0) (hb : ∀ g i, |f g i| ≤ b i) :
    C f f - δ / 2 * R w f ≤ arch d f b :=
  signed_form_le w δ C d hp.toIndependentOrders f b hf hb

end ArtinSpectralHeight.Signed