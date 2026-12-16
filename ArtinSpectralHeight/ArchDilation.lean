import ArtinSpectralHeight.ArchCells

/-!
# Oriented reciprocal kernels, I: dilation and Fubini

For both signs the substitution w = z exp x maps x > 0 exactly to
w > z.  In particular only a *half* rectangle is used, also for the
reflection term. We check integrability from the moving overlap formula,
including adjacent reciprocal cells.
-/

noncomputable section
open MeasureTheory Set
namespace ArtinSpectralHeight.Archimedean

variable {T x z κ : ℝ} {m : ℕ}

def box (T : ℝ) (m : ℕ) (i : Cells m) : Set ℝ := Ioc (small T m i) (big T m i)

theorem box_measurable (T : ℝ) (i : Cells m) : MeasurableSet (box T m i) := measurableSet_Ioc

theorem box_pos (i : Cells m) (hz : z ∈ box T m i) : 0 < z :=
  lt_trans (Real.exp_pos _) hz.1

def dilation (J : Set ℝ) (κ x z : ℝ) : ℝ :=
  J.indicator (fun _ => 1 / (1 + κ * Real.exp (-x))) (z * Real.exp x)

def upperKernel (J : Set ℝ) (κ z w : ℝ) : ℝ := J.indicator (fun t => 1 / (t + κ*z)) w

theorem dilation_measurable {J : Set ℝ} (hJ : MeasurableSet J) (κ : ℝ) :
    Measurable (Function.uncurry (dilation J κ)) := by
  let f : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp p.1
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable (fun p : ℝ × ℝ => 1 / (1 + κ * Real.exp (-p.1))) := by fun_prop
  have he : Function.uncurry (dilation J κ) =
      (f ⁻¹' J).indicator (fun p => 1 / (1 + κ * Real.exp (-p.1))) := by
    ext p
    change J.indicator (fun _ : ℝ => 1 / (1 + κ * Real.exp (-p.1))) (f p) = _
    by_cases hi : f p ∈ J
    · rw [indicator_of_mem hi, indicator_of_mem (show p ∈ f ⁻¹' J from hi)]
    · rw [indicator_of_notMem hi, indicator_of_notMem (show p ∉ f ⁻¹' J from hi)]
  rw [he]
  exact hg.indicator (hf hJ)

theorem image_dilation (hz : 0 < z) :
    (fun x => z * Real.exp x) '' Ioi (0 : ℝ) = Ioi z := by
  change ((z * ·) ∘ Real.exp) '' Ioi (0 : ℝ) = _
  rw [image_comp, Real.image_exp_Ioi, image_mul_left_Ioi hz, Real.exp_zero, mul_one]

theorem deriv_dilation (z : ℝ) :
    ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => z * Real.exp t)
      (z * Real.exp x) (Ioi 0) x :=
  fun x _ => ((Real.hasDerivAt_exp x).const_mul z).hasDerivWithinAt

theorem inj_dilation (hz : 0 < z) :
    InjOn (fun t => z * Real.exp t) (Ioi 0) :=
  fun _ _ _ _ h => Real.exp_injective (mul_left_cancel₀ hz.ne' h)

theorem dilation_jacobian (J : Set ℝ) (κ x : ℝ) (hz : 0 < z) :
    |z * Real.exp x| • upperKernel J κ z (z * Real.exp x) = dilation J κ x z := by
  rw [abs_of_pos (mul_pos hz (Real.exp_pos x)), smul_eq_mul, upperKernel, dilation]
  by_cases h : z * Real.exp x ∈ J
  · rw [indicator_of_mem h, indicator_of_mem h]
    have he : z * Real.exp x + κ * z = (z * Real.exp x) * (1 + κ * Real.exp (-x)) := by
      rw [Real.exp_neg]
      field_simp
    rw [he, ← mul_div_assoc, mul_div_mul_left _ _ (mul_pos hz (Real.exp_pos x)).ne']
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem dilation_integral {J : Set ℝ} (hJ : MeasurableSet J) (κ : ℝ) (hz : 0 < z) :
    (∫ x in Ioi 0, dilation J κ x z) = ∫ w in Ioi z ∩ J, 1 / (w + κ*z) := by
  rw [← setIntegral_indicator hJ]
  change _ = ∫ w in Ioi z, upperKernel J κ z w
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (deriv_dilation z) (inj_dilation hz) (upperKernel J κ z)
  simp only [image_dilation hz, dilation_jacobian J κ _ hz] at he
  exact he.symm

theorem dilation_integrable {J : Set ℝ} (hJ : MeasurableSet J) (κ : ℝ) (hz : 0 < z) :
    IntegrableOn (fun x => dilation J κ x z) (Ioi 0) ↔
      IntegrableOn ((Ioi z).indicator (fun w : ℝ => 1 / (w + κ*z))) J := by
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (deriv_dilation z) (inj_dilation hz) (upperKernel J κ z)
  simp only [image_dilation hz, dilation_jacobian J κ _ hz] at he
  rw [← he]
  unfold upperKernel
  rw [integrableOn_indicator_iff hJ.nullMeasurableSet,
    integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, inter_comm]

theorem dilation_section (T : ℝ) (i j : Cells m) (κ x : ℝ) :
    IntegrableOn (dilation (box T m j) κ x) (box T m i) := by
  have hi : IntegrableOn (fun _ : ℝ => 1 / (1 + κ * Real.exp (-x))) (box T m i) :=
    integrableOn_const (by simp [box])
  have hm : Measurable (fun z : ℝ => z * Real.exp x) := measurable_id.mul_const _
  have he : dilation (box T m j) κ x =
      ((fun z => z * Real.exp x) ⁻¹' box T m j).indicator (fun _ => 1 / (1 + κ * Real.exp (-x))) := by
    funext t
    unfold dilation
    by_cases ht : t * Real.exp x ∈ box T m j
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ (fun z => z * Real.exp x) ⁻¹'
        box T m j from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ (fun z => z * Real.exp x) ⁻¹'
        box T m j from ht)]
  rw [he]
  exact Integrable.indicator hi (hm (box_measurable T j))

theorem dilation_section_integral (hT : 0 < T) (i j : Cells m) (κ : ℝ) (hx : 0 ≤ x) :
    (∫ z in box T m i, dilation (box T m j) κ x z) =
      Overlap.q T m x i j / (1 + κ * Real.exp (-x)) := by
  have he : dilation (box T m j) κ x =
      ((fun z => z * Real.exp x) ⁻¹' box T m j).indicator (fun _ => 1 / (1 + κ * Real.exp (-x))) := by
    funext t
    unfold dilation
    by_cases ht : t * Real.exp x ∈ box T m j
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ (fun z => z * Real.exp x) ⁻¹'
        box T m j from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ (fun z => z * Real.exp x) ⁻¹'
        box T m j from ht)]
  have hm : Measurable (fun z : ℝ => z * Real.exp x) := measurable_id.mul_const _
  have hi : box T m i ∩ ((fun z => z * Real.exp x) ⁻¹' box T m j) =
      Ioc (max (small T m i) (Real.exp (-x) * small T m j))
          (min (big T m i) (Real.exp (-x) * big T m j)) := by
    rw [box, box, preimage_mul_const_Ioc₀ _ _ (Real.exp_pos x), Real.exp_neg,
      div_eq_inv_mul, div_eq_inv_mul]
    ext z
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [he, setIntegral_indicator (hm (box_measurable T j)), hi, setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul, q_eq_width hT hx i j, width]
  ring

theorem quotient_integrable (hT : 0 < T) (i j : Cells m)
    (hκ : κ = 1 ∨ (κ = -1 ∧ i ≠ j)) :
    IntegrableOn (fun x => Overlap.q T m x i j / (1 + κ * Real.exp (-x))) (Ioi 0) := by
  rcases hκ with rfl | ⟨rfl,hij⟩
  · simpa only [one_mul] using! reflected_integrable hT i j
  · have hi := (regularized_integrable hT i j).neg
    change IntegrableOn (fun x => -regularized T m i j x) (Ioi 0) at hi
    simpa only [regularized, Overlap.q_zero_off_diagonal T m (Ne.symm hij),
      mul_zero, zero_sub, neg_div, neg_neg, neg_one_mul, ← sub_eq_add_neg] using hi

theorem denominator_pos (hx : 0 < x) (hκ : κ = 1 ∨ κ = -1) :
    0 < 1 + κ * Real.exp (-x) := by
  rcases hκ with rfl | rfl
  · positivity
  · linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)]

theorem dilation_prod_integrable (hT : 0 < T) (i j : Cells m)
    (hκ : κ = 1 ∨ (κ = -1 ∧ i ≠ j)) :
    Integrable (Function.uncurry (dilation (box T m j) κ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (box T m i))) := by
  rw [integrable_prod_iff (dilation_measurable (box_measurable T j) κ).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (fun x => dilation_section T i j κ x), ?_⟩
  apply (quotient_integrable hT i j hκ).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have hnn (z : ℝ) : 0 ≤ dilation (box T m j) κ x z :=
    indicator_nonneg (fun _ _ => div_nonneg zero_le_one
      (denominator_pos hx' (hκ.imp_right And.left)).le) _
  change _ = ∫ z in box T m i, ‖dilation (box T m j) κ x z‖
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
  exact (dilation_section_integral hT i j κ hx'.le).symm

end ArtinSpectralHeight.Archimedean
