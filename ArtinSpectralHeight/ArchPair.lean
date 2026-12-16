import ArtinSpectralHeight.ArchCells
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From the two ordered triangles to a full ASH rectangle

The same-frequency line z = w is null. In particular a reflection
between two distinct labels *on the same interval* contributes the
two triangles, not two copies of the whole square.
-/

noncomputable section
open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

variable {T : ℝ} {m : ℕ}

def rectCell (T : ℝ) (m : ℕ) (i : Cells m) := Ioc (small T m i) (big T m i)

private theorem triangle_pair {κ z w : ℝ} (hκ : κ = -1 ∨ κ = 1)
    (hz : 0 < z) (hw : 0 < w) (hne : w ≠ z) :
    (Ioi z).indicator (fun v => 1 / (v + κ*z)) w +
    (Ioi w).indicator (fun v => 1 / (v + κ*w)) z = 1 / |w + κ*z| := by
  rcases hne.lt_or_gt with h | h
  · rw [indicator_of_notMem (show w ∉ Ioi z from h.not_gt),
      indicator_of_mem (show z ∈ Ioi w from h), zero_add]
    rcases hκ with rfl | rfl
    · rw [abs_of_neg (by linarith : w + -1*z < 0)]
      congr 1
      ring
    · rw [abs_of_pos (by linarith : 0 < w + 1*z)]
      congr 1
      ring
  · rw [indicator_of_mem (show w ∈ Ioi z from h),
      indicator_of_notMem (show z ∉ Ioi w from h.not_gt), add_zero]
    rw [abs_of_pos]
    rcases hκ with rfl | rfl <;> linarith

private theorem triangle_indicator (T : ℝ) (i j : Cells m) (κ : ℝ) :
    (∫ z in rectCell T m i, ∫ w in Ioi z ∩ rectCell T m j, 1 / (w + κ*z)) =
    (∫ z in rectCell T m i, ∫ w in rectCell T m j,
      (Ioi z).indicator (fun v => 1 / (v + κ*z)) w) := by
  refine integral_congr_ae (ae_of_all _ (fun z => ?_))
  dsimp only
  rw [setIntegral_indicator measurableSet_Ioi, inter_comm]

/-- Reversing the pair exchanges the two strict triangles. The integrability
requirements apply before the exchange; the singular self-pair for κ = -1
is handled separately by the regularized diagonal. -/
theorem rectangle_of_triangles (i j : Cells m) {κ : ℝ} (hκ : κ = -1 ∨ κ = 1)
    (hij : Integrable (Function.uncurry (fun z w : ℝ =>
      (Ioi z).indicator (fun v => 1 / (v + κ*z)) w))
      ((volume.restrict (rectCell T m i)).prod (volume.restrict (rectCell T m j))))
    (hji : Integrable (Function.uncurry (fun z w : ℝ =>
      (Ioi z).indicator (fun v => 1 / (v + κ*z)) w))
      ((volume.restrict (rectCell T m j)).prod (volume.restrict (rectCell T m i)))) :
    (∫ z in rectCell T m i, ∫ w in Ioi z ∩ rectCell T m j, 1 / (w + κ*z)) +
    (∫ z in rectCell T m j, ∫ w in Ioi z ∩ rectCell T m i, 1 / (w + κ*z)) =
    (∫ z in rectCell T m i, ∫ w in rectCell T m j, 1 / |w + κ*z|) := by
  rw [triangle_indicator, triangle_indicator, integral_integral_swap hji]
  refine (integral_integral_add hij hji.swap).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (rectCell T m i) from measurableSet_Ioc)] with z hz
  apply integral_congr_ae
  have hne : ∀ᵐ w : ℝ ∂volume, w ≠ z := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (rectCell T m j) from measurableSet_Ioc), ae_restrict_of_ae hne]
    with w hw hn
  have hp : 0 < small T m i := Real.exp_pos _
  have hq : 0 < small T m j := Real.exp_pos _
  exact triangle_pair hκ (hp.trans hz.1) (hq.trans hw.1) hn

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.rectangle_of_triangles
