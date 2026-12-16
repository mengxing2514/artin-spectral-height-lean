import ArtinSpectralHeight.ArchDilation

/-!
# Oriented reciprocal kernels, II: the two triangles

This file derives the oriented integral of the literal reciprocal kernels
1/(w-z) and 1/(w+z), including a proof of Bochner integrability. The same
`Overlap.q` thus computes both the archimedean and finite-place entries.
-/

noncomputable section
open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

variable {T : ℝ} {m : ℕ}

theorem triangle_integrable (hT : 0 < T) (i j : Cells m) {κ : ℝ}
    (hκ : κ = 1 ∨ (κ = -1 ∧ i ≠ j)) :
    Integrable (Function.uncurry (fun z w : ℝ => (Ioi z).indicator (fun v : ℝ => 1 / (v + κ*z)) w))
      ((volume.restrict (box T m i)).prod (volume.restrict (box T m j))) := by
  let F : ℝ → ℝ → ℝ := fun z w => (Ioi z).indicator (fun v : ℝ => 1 / (v + κ*z)) w
  have hm : Measurable (Function.uncurry F) := by
    have he : Function.uncurry F = ({p : ℝ × ℝ | p.1 < p.2} : Set (ℝ × ℝ)).indicator
        (fun p => 1 / (p.2 + κ*p.1)) := by
      ext p
      simp [F, Function.uncurry, indicator]
    rw [he]
    exact (show Measurable (fun p : ℝ × ℝ => 1 / (p.2 + κ*p.1)) by fun_prop).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  change Integrable (Function.uncurry F) _
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have hd := dilation_prod_integrable hT i j hκ
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (box_measurable T i), hd.prod_left_ae]
      with z hz hz'
    exact (dilation_integrable (box_measurable T j) κ (box_pos i hz)).mp hz'
  · apply hd.integral_prod_right.congr
    filter_upwards [ae_restrict_mem (μ := volume) (box_measurable T i)] with z hz
    have hp := box_pos i hz
    have hnn (w : ℝ) : 0 ≤ F z w := by
      apply indicator_nonneg
      intro t ht
      have hzt : z < t := ht
      apply div_nonneg zero_le_one
      rcases hκ with rfl | ⟨rfl,_⟩ <;> linarith
    change (∫ x in Ioi 0, dilation (box T m j) κ x z) = ∫ w in box T m j, ‖F z w‖
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    rw [dilation_integral (box_measurable T j) κ hp]
    unfold F
    rw [setIntegral_indicator measurableSet_Ioi, inter_comm]

theorem triangle_formula (hT : 0 < T) (i j : Cells m) {κ : ℝ}
    (hκ : κ = 1 ∨ (κ = -1 ∧ i ≠ j)) :
    (∫ x in Ioi 0, Overlap.q T m x i j / (1 + κ * Real.exp (-x))) =
      ∫ z in box T m i, ∫ w in Ioi z ∩ box T m j, 1 / (w + κ*z) := by
  have he := integral_integral_swap (dilation_prod_integrable hT i j hκ)
  refine Eq.trans ?_ (Eq.trans he ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => (dilation_section_integral hT i j κ (le_of_lt hx)).symm)
  · exact setIntegral_congr_fun (box_measurable T i)
      (fun z hz => dilation_integral (box_measurable T j) κ (box_pos i hz))

theorem entryR_triangle (hT : 0 < T) (i j : Cells m) :
    entryR T m i j = ∫ z in box T m i, ∫ w in Ioi z ∩ box T m j, 1 / (w + 1*z) := by
  simpa only [entryR, reflected, one_mul] using triangle_formula hT i j (Or.inl rfl)

theorem entry_triangle (hT : 0 < T) (a : ℝ) (i j : Cells m) (hij : i ≠ j) :
    -entry T a m i j =
      ∫ z in box T m i, ∫ w in Ioi z ∩ box T m j, 1 / (w + (-1)*z) := by
  rw [entry, Overlap.q_zero_off_diagonal T m (Ne.symm hij), mul_zero, zero_add,
    ← integral_neg, ← triangle_formula hT i j (Or.inr ⟨rfl,hij⟩)]
  simp only [regularized, Overlap.q_zero_off_diagonal T m (Ne.symm hij),
    mul_zero, zero_sub, neg_div, neg_neg, neg_one_mul, ← sub_eq_add_neg]

end ArtinSpectralHeight.Archimedean
