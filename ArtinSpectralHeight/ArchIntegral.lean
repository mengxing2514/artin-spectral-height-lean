import ArtinSpectralHeight.ArchEstimate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrable domination of the three archimedean contributions

The two same-label terms are kept together to cancel the singularity.
All integrals in the estimate are shown to be genuinely integrable,
including the signed integral; no use is made of Lean's value for an
undefined integral.
-/

noncomputable section
open MeasureTheory Set
namespace ArtinSpectralHeight.Archimedean

variable {τ : ℝ → ℝ} {x y T : ℝ}

theorem overlap_measurable (hτ : LeftSample τ) (T : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : Measurable (Function.uncurry φ)) : Measurable (overlap τ T φ) := by
  let s : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ T}
  have hs : MeasurableSet s :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  let u : ℝ × ℝ → ℝ := fun p => weight τ p.2 * weight τ (p.2 - p.1) *
    φ (τ p.2) (τ (p.2 - p.1))
  have hw := weight_measurable hτ
  have hd : Measurable (fun p : ℝ × ℝ => p.2 - p.1) := measurable_snd.sub measurable_fst
  have hu : Measurable u := ((hw.comp measurable_snd).mul (hw.comp hd)).mul
    (hφ.comp ((hτ.mono.measurable.comp measurable_snd).prodMk (hτ.mono.measurable.comp hd)))
  have he : overlap τ T φ = fun x : ℝ => ∫ y : ℝ, s.indicator u (x,y) := by
    funext x
    have hi : (fun y => s.indicator u (x,y)) =
        (Ioc x T).indicator (fun y => u (x,y)) := by
      funext t
      by_cases ht : t ∈ Ioc x T
      · rw [indicator_of_mem (show (x,t) ∈ s from ht), indicator_of_mem ht]
      · rw [indicator_of_notMem (show (x,t) ∉ s from ht), indicator_of_notMem ht]
    rw [hi, integral_indicator measurableSet_Ioc, overlap]
    split
    · rename_i hx
      rw [intervalIntegral.integral_of_le hx]
    · rename_i hx
      simp [Ioc_eq_empty_of_le (le_of_not_ge hx)]
  rw [he]
  exact (hu.indicator hs).stronglyMeasurable.integral_prod_right'.measurable

private theorem test_measurable (ω : ℝ) : Measurable (Function.uncurry (test ω)) := by
  unfold Function.uncurry test
  fun_prop

private theorem test_bound (ω u v : ℝ) : |test ω u v| ≤ 3 :=
  abs_le.mpr ⟨(test_bounds ω u v).1, (test_bounds ω u v).2.trans (by norm_num)⟩

theorem overlap_le_mass (hτ : LeftSample τ) (hT : 0 ≤ T) (hx : 0 ≤ x) (ω : ℝ) :
    overlap τ T (test ω) x ≤ mass τ T := by
  by_cases h : x ≤ T
  · have hi := pair_integrable hτ hx h (test_measurable ω) (test_bound ω)
    have hj := weight_sq_integrable hτ hx h
    have hk : IntervalIntegrable (fun t => (weight τ (t-x))^2) volume x T := by
      simpa only [zero_add, sub_add_cancel] using
        (weight_sq_integrable hτ le_rfl (sub_nonneg.mpr h)).comp_sub_right x
    have ht : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 T)] (fun t => (weight τ t)^2) :=
      Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    have hsq := weight_sq_integrable hτ le_rfl hT
    have h1 := intervalIntegral.integral_mono_interval hx h le_rfl ht hsq
    have h2 := intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr h)
      (sub_le_self T hx) ht hsq
    have hb := intervalIntegral.integral_mono_on h (hi.const_mul 2) (hj.add hk)
      (fun y _ => by
        have hu := mul_le_mul_of_nonneg_left (test_bounds ω (τ y) (τ (y-x))).2
          (mul_nonneg (weight_pos τ y).le (weight_pos τ (y-x)).le)
        nlinarith only [hu, sq_nonneg (weight τ y - weight τ (y-x))])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hj hk,
      intervalIntegral.integral_comp_sub_right (fun t => (weight τ t)^2) x, sub_self] at hb
    rw [overlap, ite_eq_left h, mass]
    linarith only [hb, h1, h2]
  · rw [overlap, ite_eq_right h]
    exact mass_nonneg τ hT

/-- A simple majorant for x/(2 sinh(x/2)); the constant is deliberately coarse. -/
theorem sinh_bound (hx : 0 < x) :
    Real.exp (-x / 2) * x / (1 - Real.exp (-x)) ≤ 4 * Real.exp ((-1/4) * x) := by
  have hp : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h0 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h0
  have h1 : x ≤ 4 * Real.exp (x / 4) * (1 - Real.exp (-x)) := by
    have h2 := mul_le_mul_of_nonneg_right
      (show x + 1 ≤ 4 * Real.exp (x / 4) by linarith [Real.add_one_le_exp (x/4)]) hp.le
    linarith only [h0, h2]
  rw [div_le_iff₀ hp]
  calc
    _ ≤ Real.exp (-x / 2) * (4 * Real.exp (x / 4) * (1 - Real.exp (-x))) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 4 * (Real.exp (-x / 2) * Real.exp (x / 4)) * (1 - Real.exp (-x)) := by ring
    _ = _ := by rw [← Real.exp_add, show -x / 2 + x / 4 = (-1 / 4) * x by ring]

def rate (ω T : ℝ) : ℝ := 1 + (1/2 + 2 * |ω|) * T

theorem density_abs (hτ : LeftSample τ) (hT : 0 ≤ T) (hx : 0 < x) (ω : ℝ) :
    |density τ T (test ω) x| ≤ (4 * rate ω T) * Real.exp ((-1/4) * x) := by
  have hp : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hmu := mass_nonneg τ hT
  have he := Real.exp_pos (-x / 2)
  have hlo := mul_le_mul_of_nonneg_left (overlap_le_mass hτ hT hx.le ω) he.le
  have hhi := mul_le_mul_of_nonneg_left (overlap_loss hτ hT hx.le ω) he.le
  have hf := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -x ≤ -x / 2 by linarith)) hmu
  have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / 2))
    (mul_nonneg he.le hmu)
  have hsplit : Real.exp (-x) = Real.exp (-x / 2) * Real.exp (-x / 2) := by
    rw [← Real.exp_add, show -x / 2 + -x / 2 = -x by ring]
  have hmn : mass τ T / 2 ≤ rate ω T := by
    unfold rate
    linarith [mass_le hτ hT, mul_nonneg (abs_nonneg ω) hT]
  have hl := mul_le_mul_of_nonneg_left hmn (mul_nonneg he.le hx.le)
  rw [density, overlap_zero τ hT ω, abs_div, abs_of_pos hp]
  have hnum : |Real.exp (-x) * mass τ T - Real.exp (-x / 2) * overlap τ T (test ω) x| ≤
      Real.exp (-x / 2) * x * rate ω T := by
    apply abs_le.mpr
    constructor
    · rw [hsplit]
      linarith only [hlo, hg, hl]
    · unfold rate
      linarith only [hf, hhi]
  calc
    _ ≤ (Real.exp (-x / 2) * x * rate ω T) / (1 - Real.exp (-x)) :=
      div_le_div_of_nonneg_right hnum hp.le
    _ = (Real.exp (-x / 2) * x / (1 - Real.exp (-x))) * rate ω T := by ring
    _ ≤ (4 * Real.exp ((-1/4) * x)) * rate ω T :=
      mul_le_mul_of_nonneg_right (sinh_bound hx) (by unfold rate; positivity)
    _ = _ := by ring

theorem refl_abs (hτ : LeftSample τ) (hT : 0 ≤ T) (hx : 0 < x) :
    |reflDensity τ T x| ≤ T * Real.exp ((-1/2) * x) := by
  have hpos := Real.exp_pos (x / 2)
  have hpos' := Real.exp_pos (-x / 2)
  have hb : |overlap τ T (fun _ _ => 1) x| ≤ T := by
    rw [overlap]
    split
    · rename_i h
      have hi := pair_integrable hτ hx.le h (φ := fun _ _ => 1)
        measurable_const (fun _ _ => by norm_num)
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg h
        (fun t _ => mul_nonneg (mul_nonneg (weight_pos τ t).le
          (weight_pos τ (t-x)).le) zero_le_one))]
      have hl := intervalIntegral.integral_mono_on h hi
        ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) (fun t ht => by
          rw [mul_one]
          exact (mul_le_mul (weight_le hτ (hx.le.trans ht.1))
            (weight_le hτ (sub_nonneg.mpr ht.1)) (weight_pos τ _).le zero_le_one).trans
              (by norm_num))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hl
      exact hl.trans (sub_le_self T hx.le)
    · simpa using hT
  rw [reflDensity, abs_div, abs_of_pos (add_pos hpos hpos')]
  calc
    _ ≤ T / Real.exp (x / 2) :=
      (div_le_div_of_nonneg_right hb (add_pos hpos hpos').le).trans
        (div_le_div_of_nonneg_left hT hpos (le_add_of_nonneg_right hpos'.le))
    _ = T * Real.exp ((-1/2) * x) := by
      rw [show (-1/2) * x = -(x/2) by ring, Real.exp_neg, div_eq_mul_inv]

private theorem integral_dom {f : ℝ → ℝ} {a C : ℝ} (ha : a < 0) (hm : Measurable f)
    (hb : ∀ x, 0 < x → |f x| ≤ C * Real.exp (a * x)) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, f x) ≤ C * (-1/a) := by
  have hd : IntegrableOn (fun x => C * Real.exp (a * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  have hf : IntegrableOn f (Ioi 0) := by
    apply Integrable.mono' hd hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact hb x hx
  refine ⟨hf, ?_⟩
  have hu := setIntegral_mono_on hf hd measurableSet_Ioi (fun x hx => (le_abs_self _).trans
    (hb x hx))
  rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero] at hu
  exact hu

theorem density_integral (hτ : LeftSample τ) (hT : 0 ≤ T) (ω : ℝ) :
    IntegrableOn (density τ T (test ω)) (Ioi 0) ∧
      (∫ x in Ioi 0, density τ T (test ω) x) ≤ 16 * rate ω T := by
  have hm : Measurable (density τ T (test ω)) := by
    have hu := overlap_measurable hτ T (test_measurable ω)
    unfold density
    fun_prop
  have h := integral_dom (by norm_num : (-1/4 : ℝ) < 0) hm (fun _ hx => density_abs hτ hT hx ω)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

theorem refl_integral (hτ : LeftSample τ) (hT : 0 ≤ T) :
    IntegrableOn (reflDensity τ T) (Ioi 0) ∧ reflCost τ T ≤ 2 * T := by
  have hm : Measurable (reflDensity τ T) := by
    have hu := overlap_measurable hτ T (φ := fun _ _ => 1) measurable_const
    unfold reflDensity
    fun_prop
  have h := integral_dom (by norm_num : (-1/2 : ℝ) < 0) hm (fun _ hx => refl_abs hτ hT hx)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- Only an affine error is needed to feed the Laplace argument. -/
theorem uniform_bound (hτ : LeftSample τ) (hT : 0 ≤ T) (a ω : ℝ) :
    sameCost τ T a (test ω) + reflCost τ T ≤
      16 + (|a| + 16 * (1/2 + 2 * |ω|) + 2) * T := by
  rw [sameCost, overlap_zero τ hT ω]
  have ha := mul_le_mul (neg_le_abs a) (mass_le hτ hT) (mass_nonneg τ hT) (abs_nonneg a)
  have hs := (density_integral hτ hT ω).2
  unfold rate at hs
  linarith only [ha, hs, (refl_integral hτ hT).2]

end ArtinSpectralHeight.Archimedean
