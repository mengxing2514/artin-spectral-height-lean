import ArtinSpectralHeight.Interface
import D5.S3.Analytic.Laplace.AbscissaSingularity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ComplexConjugate

namespace ArtinSpectralHeight

private def halfPlane (s : ℝ) : Set ℂ := {z | s < z.re}

private theorem isOpen_halfPlane (s : ℝ) : IsOpen (halfPlane s) :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem laplace_analytic {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {s : ℝ}
    (hi : ∀ x : ℝ, s < x → Integrable (fun t => Real.exp (-x * X t)) μ) :
    AnalyticOnNhd ℂ (fun z => complexMGF X μ (-z)) (halfPlane s) := by
  have hk : Iio (-s) ⊆ integrableExpSet X μ := by
    intro x hx
    change x < -s at hx
    have hh := hi (-x) (by linarith)
    simpa only [integrableExpSet, mem_ofPred_eq, neg_neg] using hh
  have hm (z : ℂ) (hz : z ∈ halfPlane s) :
      (-z).re ∈ interior (integrableExpSet X μ) := by
    refine interior_mono hk ?_
    rw [isOpen_Iio.interior_eq, mem_Iio, Complex.neg_re]
    change s < z.re at hz
    linarith
  intro z hz
  exact (analyticOnNhd_complexMGF (-z) (hm z hz)).comp (analyticAt_id.neg)

def artinLaplaceExpression (C ω : ℝ) (D : ℂ → ℂ) (z : ℂ) : ℂ :=
  (C : ℂ) * (1/z + 1/z^2) -
    (D (1/2 + z + Complex.I * ω) +
      star (D (star (1/2 + z - Complex.I * ω)))) / (2*z^2)

/-- Landau continuation with an explicit exceptional set; the continuation
assertion never assigns a value at a missing point of the original function. -/
theorem landau_continue {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {B : ℂ → ℂ} {E : Set ℂ}
    (hXm : AEMeasurable X μ) (hX : ∀ᵐ t ∂μ, 0 ≤ X t)
    (hi : ∀ x : ℝ, 1/2 < x → Integrable (fun t => Real.exp (-x * X t)) μ)
    (hB : AnalyticOnNhd ℂ B ({z : ℂ | 0 < z.re} \ E))
    (hE : ∀ x : ℝ, 0 < x → (x : ℂ) ∉ E)
    (hopen : IsOpen ({z : ℂ | 0 < z.re} \ E))
    (hconn : ∀ c : ℝ, 0 ≤ c → IsPreconnected ({z : ℂ | c < z.re} \ E))
    (hEq : ∀ z : ℂ, 1/2 < z.re → B z = complexMGF X μ (-z)) :
    (∀ x : ℝ, 0 < x → Integrable (fun t => Real.exp (-x * X t)) μ) ∧
    EqOn B (fun z => complexMGF X μ (-z)) ({z : ℂ | 0 < z.re} \ E) ∧
    AnalyticOnNhd ℂ (fun z => complexMGF X μ (-z)) {z : ℂ | 0 < z.re} ∧
    (∀ x : ℝ, 0 < x → 0 ≤ (complexMGF X μ (-(x : ℂ))).re) := by
  let K := D5.S3.Analytic.Laplace.AbscissaSingularity.convergenceSet X μ
  have hu {u v : ℝ} (hu : u ∈ K) (huv : u ≤ v) : v ∈ K := by
    apply hu.mono'
    · have hm : AEMeasurable (fun t => Real.exp (-v * X t)) μ := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [hX] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg huv) ht)
  have ha (c : ℝ) (hc : 0 ≤ c)
      (hci : ∀ x : ℝ, c < x → x ∈ K) :
      EqOn B (fun z => complexMGF X μ (-z)) (halfPlane c \ E) := by
    have hsub : halfPlane c \ E ⊆ ({z : ℂ | 0 < z.re} \ E) := by
      intro z hz
      exact ⟨hc.trans_lt hz.1, hz.2⟩
    have hc' := (laplace_analytic hci).mono (sdiff_subset : halfPlane c \ E ⊆ halfPlane c)
    let y : ℝ := max 1 c + 1
    have hy1 : 1/2 < y := by
      have := le_max_left 1 c
      dsimp [y]
      linarith
    have hyc : c < y := by
      have := le_max_right 1 c
      dsimp [y]
      linarith
    have hy : (y : ℂ) ∈ halfPlane c \ E :=
      ⟨by simpa [halfPlane] using hyc, hE y (by linarith)⟩
    have hnear : B =ᶠ[𝓝 (y : ℂ)] fun z => complexMGF X μ (-z) :=
      Filter.mem_of_superset ((isOpen_halfPlane (1/2)).mem_nhds
        (show (y : ℂ) ∈ halfPlane (1/2) by simpa [halfPlane] using hy1)) (fun z hz => hEq z hz)
    exact (hB.mono hsub).eqOn_of_preconnected_of_eventuallyEq hc' (hconn c hc) hy hnear
  have hpos (x : ℝ) (hx : 0 < x) : x ∈ K := by
    by_contra hnot
    have hb : BddBelow K := ⟨x, fun y hy => le_of_not_ge (fun hyx => hnot (hu hy hyx))⟩
    have hn : K.Nonempty := ⟨1, hi 1 (by norm_num)⟩
    let c := sInf K
    have hxlow : x ∈ lowerBounds K := fun y hy => le_of_not_ge (fun hyx => hnot (hu hy hyx))
    have hc : 0 < c := hx.trans_le (le_csInf hn hxlow)
    have hci (y : ℝ) (hy : c < y) : y ∈ K := by
      obtain ⟨u, huK, huy⟩ := exists_lt_of_csInf_lt hn hy
      exact hu huK huy.le
    have hcz : (c : ℂ) ∈ ({z : ℂ | 0 < z.re} \ E) :=
      ⟨by simpa using hc, hE c hc⟩
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hcz)
    apply (D5.S3.Analytic.Laplace.AbscissaSingularity.no_holomorphic_extension_at_abscissa
      hXm hX hn hb hR)
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hB z (hball hz)).differentiableAt.differentiableWithinAt
    · intro z hz hz'
      exact ha c hc.le hci ⟨hz', (hball hz).2⟩
  refine ⟨hpos, ha 0 le_rfl hpos, laplace_analytic hpos, ?_⟩
  intro x hx
  have heq : complexMGF X μ (-(x : ℂ)) =
      ((∫ t, Real.exp (-x * X t) ∂μ : ℝ) : ℂ) := by
    simp only [complexMGF, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      integral_complex_ofReal]
  rw [heq, Complex.ofReal_re]
  exact integral_nonneg (fun _ => (Real.exp_pos _).le)

/-- The nonnegative function in the Artin application, before forming its
density. No value of the prime sum on the negative half-line is used. -/
def artinWindowDeficit (C : ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  C * (1 + t) - S t

def laplaceDensityMeasure (U : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun t => ENNReal.ofReal (U t))

theorem laplaceDensity_ae_nonneg (U : ℝ → ℝ) :
    ∀ᵐ t ∂laplaceDensityMeasure U, 0 ≤ t := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  exact Eventually.of_forall (fun t ht => ht)

theorem laplaceDensity_integrable {U : ℝ → ℝ} (hm : Measurable U)
    (hU : ∀ t : ℝ, 0 ≤ t → 0 ≤ U t) (x : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-x * t)) (laplaceDensityMeasure U) ↔
      IntegrableOn (fun t : ℝ => U t * Real.exp (-x * t)) (Ici 0) := by
  rw [laplaceDensityMeasure,
    integrable_withDensity_iff (by fun_prop)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  exact Eventually.of_forall (fun t ht => by
    dsimp
    rw [ENNReal.toReal_ofReal (hU t ht), mul_comm])

theorem laplaceDensity_complexMGF {U : ℝ → ℝ} (hm : Measurable U)
    (hU : ∀ t : ℝ, 0 ≤ t → 0 ≤ U t) (z : ℂ) :
    complexMGF id (laplaceDensityMeasure U) (-z) =
      ∫ t : ℝ in Ici 0, (U t : ℂ) * Complex.exp (-z * t) := by
  rw [complexMGF, laplaceDensityMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  exact Eventually.of_forall (fun t ht => by
    dsimp
    rw [ENNReal.toReal_ofReal (hU t ht)]
)

/-- Elementary transform of one ramp; the antiderivative is integrated
over the true tail, not across the kink. The caller can reuse the
integrability proof supplied by its absolute-summation bound. -/
theorem laplace_ramp {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : 0 < z.re)
    (hint : IntegrableOn
      (fun t : ℝ => (max (t-x) 0 : ℝ) * Complex.exp (-z*t)) (Ici 0)) :
    (∫ t : ℝ in Ici 0, (max (t-x) 0 : ℝ) * Complex.exp (-z*t)) =
      Complex.exp (-z*x) / z^2 := by
  have hzne : z ≠ 0 := fun he => by simp [he] at hz
  let f : ℝ → ℂ := fun t =>
    -((t : ℂ) - x + z⁻¹) * Complex.exp (-z * t) / z
  have hf (t : ℝ) (ht : t ∈ Ici x) :
      HasDerivAt f ((max (t-x) 0 : ℝ) * Complex.exp (-z*t)) t := by
    have ht' : x ≤ t := ht
    rw [max_eq_left (sub_nonneg.mpr ht')]
    have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ) - x + z⁻¹) 1 t :=
      (Complex.ofRealCLM.hasDerivAt.sub_const _).add_const _
    have h₂ : HasDerivAt (fun t : ℝ => Complex.exp (-z*t))
        (Complex.exp (-z*t) * -z) t :=
      by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)).cexp
    have he : (-(1 : ℂ) * Complex.exp (-z*t) +
        -((t : ℂ) - x + z⁻¹) * (Complex.exp (-z*t) * -z)) / z =
        (↑(t : ℝ) - (x : ℂ)) * Complex.exp (-z*t) := by
      field_simp
      ring
    rw [Complex.ofReal_sub, ← he]
    exact (h₁.neg.mul h₂).div_const z
  have hnorm (t : ℝ) :
      ‖f t‖ ≤ (|t| + |x| + ‖z⁻¹‖) * Real.exp (- (z.re * t)) / ‖z‖ := by
    dsimp [f]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_exp, Complex.mul_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    gcongr
    have hh := add_le_add_left (norm_sub_le (t : ℂ) (x : ℂ)) ‖z⁻¹‖
    have hm := (norm_add_le ((t : ℂ) - (x : ℂ)) z⁻¹).trans hh
    simpa [Real.norm_eq_abs] using hm
  have hsmall : Tendsto f atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun t => hnorm t)
    have h₀ : Tendsto (fun t : ℝ => Real.exp (-(z.re * t))) atTop (𝓝 0) := by
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hz tendsto_id)
    have h₁ : Tendsto (fun t : ℝ => t * Real.exp (-(z.re * t))) atTop (𝓝 0) := by
      have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz
      simpa using hh
    have hc := (h₁.add (h₀.const_mul (|x| + ‖z⁻¹‖))).div_const ‖z‖
    have he : (fun t : ℝ => (|t| + |x| + ‖z⁻¹‖) * Real.exp (-(z.re*t)) / ‖z‖)
        =ᶠ[atTop] (fun t : ℝ =>
          (t * Real.exp (-(z.re*t)) + (|x| + ‖z⁻¹‖) * Real.exp (-(z.re*t))) / ‖z‖) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [abs_of_nonneg ht]
      ring
    simpa using hc.congr' he.symm
  have hi : IntegrableOn
      (fun t : ℝ => (max (t-x) 0 : ℝ) * Complex.exp (-z*t)) (Ioi x) :=
    hint.mono_set (fun t ht => hx.trans (le_of_lt ht))
  have hsplit : (∫ t : ℝ in Ici 0, (max (t-x) 0 : ℝ) * Complex.exp (-z*t)) =
      ∫ t : ℝ in Ioi x, (max (t-x) 0 : ℝ) * Complex.exp (-z*t) := by
    rw [← integral_indicator (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))),
      ← integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi x))]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      by_cases ht : x < t
      · rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from hx.trans ht.le),
          indicator_of_mem (show t ∈ Ioi x from ht)]
      · simp [indicator_of_notMem (show t ∉ Ioi x from ht),
          max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))])
  rw [hsplit, integral_Ioi_of_hasDerivAt_of_tendsto' hf hi hsmall]
  dsimp [f]
  field_simp
  ring

private theorem integrable_of_summable_integral_norm {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {F : ι → Ω → ℂ}
    (hi : ∀ j, Integrable (F j) μ)
    (hs : Summable (fun j => ∫ t, ‖F j t‖ ∂μ)) :
    Integrable (fun t => ∑' j, F j t) μ := by
  classical
  have hf := fun j => (hi j).aestronglyMeasurable
  refine ⟨AEStronglyMeasurable.tsum hf, ?_⟩
  change (∫⁻ t, ‖∑' j, F j t‖ₑ ∂μ) < ∞
  calc
    _ ≤ ∫⁻ t, ∑' j, ‖F j t‖ₑ ∂μ := lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
    _ = ∑' j, ∫⁻ t, ‖F j t‖ₑ ∂μ := lintegral_tsum (fun j => (hf j).aemeasurable.enorm)
    _ = ∑' j, ENNReal.ofReal (∫ t, ‖F j t‖ ∂μ) := by
      congr 1
      funext j
      symm
      simpa [ofReal_norm] using
        (ofReal_integral_eq_lintegral_ofReal (hi j).norm (Eventually.of_forall (fun _ => norm_nonneg _)))
    _ < ∞ := hs.tsum_ofReal_lt_top

/-- Absolute summability in the initial half-plane permits exact termwise
integration of the triangular window. The arithmetic cutoff is not frozen. -/
theorem laplace_triangular_window {ι : Type*} [Countable ι]
    (cutoff : ℝ → Finset ι) (shift : ι → ℝ) (amp : ι → ℂ)
    (hc : ∀ t j, shift j < t → amp j ≠ 0 → j ∈ cutoff t)
    (hs : ∀ j, 0 ≤ shift j)
    (ω : ℝ) {z : ℂ} (hz : 0 < z.re)
    (hint : ∀ j, IntegrableOn
      (fun t : ℝ => (max (t-shift j) 0 : ℝ) * Complex.exp (-z*t)) (Ici 0))
    (hab : Summable (fun j =>
      ∫ t : ℝ in Ici 0,
        ‖((amp j * Complex.exp (-(shift j : ℂ) *
          ((1/2 : ℂ) + ω * Complex.I))).re : ℂ) *
          (max (t-shift j) 0 : ℝ) * Complex.exp (-z*t)‖)) :
    (∫ t : ℝ in Ici 0, (triangularWindow (cutoff t) shift amp ω t : ℂ) *
      Complex.exp (-z*t)) =
      ∑' j, ((amp j * Complex.exp (-(shift j : ℂ) *
        ((1/2 : ℂ) + ω * Complex.I))).re : ℂ) *
        (Complex.exp (-z * shift j) / z^2) := by
  classical
  let a : ι → ℂ := fun j =>
    ((amp j * Complex.exp (-(shift j : ℂ) * ((1/2 : ℂ) + ω * Complex.I))).re : ℂ)
  let F : ι → ℝ → ℂ := fun j t =>
    a j * (max (t-shift j) 0 : ℝ) * Complex.exp (-z*t)
  have hF j : Integrable (F j) (volume.restrict (Ici 0)) := by
    simpa only [F, mul_assoc] using (hint j).const_mul (a j)
  have he (t : ℝ) : (∑' j, F j t) =
      (triangularWindow (cutoff t) shift amp ω t : ℂ) * Complex.exp (-z*t) := by
    rw [tsum_eq_sum (s := cutoff t)]
    · rw [triangularWindow, Complex.re_sum, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [F, a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.ofReal_mul]
    · intro j hj
      by_cases ha : amp j = 0
      · simp [F, a, ha]
      · have hh : t ≤ shift j := le_of_not_gt (fun h => hj (hc t j h ha))
        simp [F, max_eq_right (sub_nonpos.mpr hh)]
  calc
    _ = ∫ t : ℝ in Ici 0, (∑' j, F j t) := integral_congr_ae
      (Eventually.of_forall (fun t => (he t).symm))
    _ = ∑' j, ∫ t : ℝ in Ici 0, F j t :=
      (integral_tsum_of_summable_integral_norm hF hab).symm
    _ = _ := by
      congr 1
      funext j
      simp only [F, mul_assoc, integral_const_mul, laplace_ramp (hs j) hz (hint j), a]

def eulerTerm {ι : Type*} (shift : ι → ℝ) (amp : ι → ℂ)
    (s : ℂ) (j : ι) : ℂ :=
  amp j * Complex.exp (-(shift j : ℂ) * s)

/-- Separation of both frequency reflections before integration. Unlike the
real-axis formula this identity retains the imaginary variation of z. -/
theorem laplace_reflection {ι : Type*} [Countable ι]
    (shift : ι → ℝ) (amp : ι → ℂ) (ω : ℝ) (z : ℂ) (D : ℂ → ℂ)
    (hplus : HasSum (eulerTerm shift amp (1/2+z+Complex.I*ω))
      (D (1/2+z+Complex.I*ω)))
    (hminus : HasSum (eulerTerm shift amp (star (1/2+z-Complex.I*ω)))
      (D (star (1/2+z-Complex.I*ω)))) :
    (∑' j, ((amp j * Complex.exp (-(shift j : ℂ) *
      ((1/2 : ℂ) + ω * Complex.I))).re : ℂ) *
      (Complex.exp (-z * shift j) / z^2)) =
        (D (1/2+z+Complex.I*ω) + star (D (star (1/2+z-Complex.I*ω)))) /
          (2*z^2) := by
  have he (j : ι) :
      ((amp j * Complex.exp (-(shift j : ℂ) *
        ((1/2 : ℂ) + ω * Complex.I))).re : ℂ) *
        (Complex.exp (-z * shift j) / z^2) =
      (eulerTerm shift amp (1/2+z+Complex.I*ω) j +
        conj (eulerTerm shift amp (conj (1/2+z-Complex.I*ω)) j)) /
        (2*z^2) := by
    let A := amp j * Complex.exp (-(shift j : ℂ) * ((1/2 : ℂ) + ω * Complex.I))
    let B := Complex.exp (-z * shift j)
    have h₁ : eulerTerm shift amp (1/2+z+Complex.I*ω) j = A * B := by
      unfold eulerTerm A B
      rw [show -(shift j : ℂ) * (1/2 + z + Complex.I*ω) =
        -(shift j : ℂ) * (1/2 + ω*Complex.I) + (-z * shift j) by ring, Complex.exp_add]
      ring
    have h₂ : conj (eulerTerm shift amp (conj (1/2+z-Complex.I*ω)) j) =
        conj A * B := by
      unfold eulerTerm A B
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
      have hh : -(shift j : ℂ) * (1/2+z-Complex.I*ω) =
        (-(shift j : ℂ)) * conj ((1/2 : ℂ) + ω*Complex.I) + (-z * shift j) := by
        simp [map_ofNat]
        ring
      rw [hh, Complex.exp_add]
      ring
    rw [h₁, h₂]
    change (A.re : ℂ) * (B/z^2) = (A*B + conj A*B)/(2*z^2)
    have hA : A + conj A = 2*(A.re : ℂ) := by
      apply Complex.ext
      · simp
        ring
      · simp
    rw [← add_mul, hA, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0), mul_div_assoc]
  simp_rw [he]
  have hm := Complex.hasSum_conj'.mpr hminus
  have ht := ((hplus.add hm).div_const (2*z^2)).tsum_eq
  exact ht

private theorem integrableOn_cExp_mul_linear {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (-z*t)) (Ici 0) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(z.re*t)) * t) (Ioi 0) := by
    have H : IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Ioi 0) := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        (Real.GammaIntegral_convergent (s := 2) (by norm_num))
    have H' := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t)*t) 0 hz).mpr
      (by simpa using H)
    have H'' := H'.const_mul z.re⁻¹
    exact H''.congr (Eventually.of_forall (fun t => by dsimp; field_simp [hz.ne']))
  rw [IntegrableOn, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
  apply hi.mono'
  · exact (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) * Complex.exp (-z*t))).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall (fun t ht => by
      change 0 < t at ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Complex.norm_exp, Complex.mul_re]
      simp [mul_comm])

theorem integrableOn_laplace_ramp {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (max (t-x) 0 : ℝ) * Complex.exp (-z*t)) (Ici 0) := by
  exact Integrable.mono (integrableOn_cExp_mul_linear hz) (by fun_prop)
    (by
      apply (ae_restrict_iff' measurableSet_Ici).mpr
      exact Eventually.of_forall (fun t ht => by
        change 0 ≤ t at ht
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg ht, abs_of_nonneg (le_max_right _ _)]
        exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ hx) ht) (norm_nonneg _)))

private theorem laplace_affine {z : ℂ} (hz : 0 < z.re) (C : ℝ) :
    (∫ t : ℝ in Ici 0, ((C * (1+t) : ℝ) : ℂ) * Complex.exp (-z*t)) =
      (C : ℂ) * (1/z + 1/z^2) := by
  have hr := laplace_ramp (x := 0) le_rfl hz (integrableOn_laplace_ramp le_rfl hz)
  have he (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : max (t-0) 0 = t := by simpa only [sub_zero] using max_eq_left (show 0 ≤ t from ht)
  have hlin :
      (∫ t : ℝ in Ici 0, (t : ℂ) * Complex.exp (-z*t)) = 1/z^2 := by
    rw [← (by simpa using hr : _ = 1/z^2)]
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    exact Eventually.of_forall (fun t ht => by simp [max_eq_left (show 0 ≤ t from ht), neg_mul])
  have h₀ : IntegrableOn (fun t : ℝ => Complex.exp (-z*t)) (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
    exact integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hz) 0
  have hex :
      (∫ t : ℝ in Ici 0, Complex.exp (-z*t)) = 1/z := by
    rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
    rw [integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hz)]
    simp
  simp_rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, mul_assoc,
    add_mul, one_mul]
  rw [integral_const_mul, integral_add h₀ (integrableOn_cExp_mul_linear hz), hex, hlin]

/-- An exact bound on integrated ramp norms at every complex parameter in
the convergence half-plane. -/
theorem laplace_window_abs {ι : Type*} [Countable ι] (shift : ι → ℝ) (amp : ι → ℂ)
    (hs : ∀ j, 0 ≤ shift j) (ω : ℝ) {z : ℂ} (hz : 0 < z.re)
    (hab : Summable (fun j => ‖amp j‖ * Real.exp (-(1/2+z.re)*shift j))) :
    Summable (fun j =>
      ∫ t : ℝ in Ici 0,
        ‖((amp j * Complex.exp (-(shift j : ℂ) *
          ((1/2 : ℂ) + ω * Complex.I))).re : ℂ) *
          (max (t-shift j) 0 : ℝ) * Complex.exp (-z*t)‖) := by
  let A : ι → ℂ := fun j =>
    ((amp j * Complex.exp (-(shift j : ℂ) * ((1/2 : ℂ) + ω * Complex.I))).re : ℂ)
  have ho : Summable (fun j => (‖amp j‖ * Real.exp (-(1/2+z.re)*shift j)) / z.re^2) :=
    hab.div_const _
  refine ho.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro j
  have hval := laplace_ramp (hs j) (z := (z.re : ℂ)) (by simpa using hz)
    (integrableOn_laplace_ramp (hs j) (by simpa using hz : 0 < ((z.re : ℂ)).re))
  have hval' := congrArg Complex.re hval
  have hr : (∫ t : ℝ in Ici 0, max (t-shift j) 0 * Real.exp (-z.re*t)) =
      Real.exp (-z.re*shift j) / z.re^2 := by
    rw [← Complex.ofReal_inj]
    rw [← integral_complex_ofReal]
    push_cast
    exact hval
  have he (t : ℝ) :
      ‖A j * ↑(max (t-shift j) 0) * Complex.exp (-z*t)‖ =
        ‖A j‖ * (max (t-shift j) 0 * Real.exp (-z.re*t)) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, neg_mul, mul_assoc]
  change (∫ t : ℝ in Ici 0, ‖A j * ↑(max (t-shift j) 0) * Complex.exp (-z*t)‖) ≤ _
  simp_rw [he]
  rw [integral_const_mul, hr]
  have hb : ‖A j‖ ≤ ‖amp j‖ * Real.exp (-(shift j)/2) := by
    dsimp only [A]
    rw [Complex.norm_real]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp [div_eq_mul_inv]
  calc
    _ ≤ (‖amp j‖ * Real.exp (-(shift j)/2)) *
        (Real.exp (-z.re*shift j) / z.re^2) := by gcongr
    _ = _ := by
      rw [← mul_div_assoc, mul_assoc, ← Real.exp_add]
      congr 3
      ring

/-- Initial transform identity for the actual window deficit, proved by
absolute Euler convergence and the triangular-ramp transform. -/
theorem laplace_deficit_of_euler {ι : Type*} [Countable ι]
    (cutoff : ℝ → Finset ι) (shift : ι → ℝ) (amp : ι → ℂ)
    (hc : ∀ t j, shift j < t → amp j ≠ 0 → j ∈ cutoff t)
    (hs : ∀ j, 0 ≤ shift j)
    (C ω : ℝ) {z : ℂ} (hz : 1/2 < z.re) (D : ℂ → ℂ)
    (hD : ∀ s : ℂ, 1 < s.re → HasSum
      (fun j => amp j * Complex.exp (-(shift j : ℂ) * s)) (D s))
    (hab : ∀ x : ℝ, 1 < x →
      Summable (fun j => ‖amp j‖ * Real.exp (-x*shift j)))
    (hint : IntegrableOn (fun t : ℝ => (triangularWindow (cutoff t) shift amp ω t : ℂ) *
      Complex.exp (-z*t)) (Ici 0)) :
    artinLaplaceExpression C ω D z =
      ∫ t : ℝ in Ici 0,
        (artinWindowDeficit C (fun u => triangularWindow (cutoff u) shift amp ω u) t : ℂ) *
          Complex.exp (-z*t) := by
  have hz0 : 0 < z.re := by linarith
  have h₁ : 1 < (1/2 + z + Complex.I*ω).re := by simp; linarith
  have h₂ : 1 < ((star (1/2 + z - Complex.I*ω)) : ℂ).re := by simp; linarith
  have hn := laplace_window_abs shift amp hs ω hz0 (hab (1/2+z.re) (by linarith))
  have hw := laplace_triangular_window cutoff shift amp hc hs ω hz0
    (fun j => integrableOn_laplace_ramp (hs j) hz0) hn
  rw [laplace_reflection shift amp ω z D (hD _ h₁) (hD _ h₂)] at hw
  have ha : IntegrableOn (fun t : ℝ => ((C * (1+t) : ℝ) : ℂ) *
      Complex.exp (-z*t)) (Ici 0) := by
    have he : IntegrableOn (fun t : ℝ => Complex.exp (-z*t)) (Ici 0) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
      exact integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hz0) 0
    simpa only [IntegrableOn, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, mul_assoc,
      add_mul, one_mul, Pi.add_apply] using (he.add (integrableOn_cExp_mul_linear hz0)).const_mul (C : ℂ)
  simp_rw [artinWindowDeficit, Complex.ofReal_sub, sub_mul]
  rw [integral_sub ha hint, laplace_affine hz0 C, hw]
  rfl

theorem integrableOn_triangularWindow_laplace {ι : Type*} [Countable ι]
    (cutoff : ℝ → Finset ι) (shift : ι → ℝ) (amp : ι → ℂ)
    (hc : ∀ t j, shift j < t → amp j ≠ 0 → j ∈ cutoff t)
    (hs : ∀ j, 0 ≤ shift j)
    (ω : ℝ) {z : ℂ} (hz : 0 < z.re)
    (hab : Summable (fun j => ‖amp j‖ * Real.exp (-(1/2+z.re)*shift j))) :
    IntegrableOn (fun t : ℝ => (triangularWindow (cutoff t) shift amp ω t : ℂ) *
      Complex.exp (-z*t)) (Ici 0) := by
  classical
  let a : ι → ℂ := fun j =>
    ((amp j * Complex.exp (-(shift j : ℂ) * ((1/2 : ℂ) + ω * Complex.I))).re : ℂ)
  let F : ι → ℝ → ℂ := fun j t =>
    a j * (max (t-shift j) 0 : ℝ) * Complex.exp (-z*t)
  have hF j : Integrable (F j) (volume.restrict (Ici 0)) := by
    simpa only [F, mul_assoc] using (integrableOn_laplace_ramp (hs j) hz).const_mul (a j)
  have he (t : ℝ) : (∑' j, F j t) =
      (triangularWindow (cutoff t) shift amp ω t : ℂ) * Complex.exp (-z*t) := by
    rw [tsum_eq_sum (s := cutoff t)]
    · rw [triangularWindow, Complex.re_sum, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [F, a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.ofReal_mul]
    · intro j hj
      by_cases ha : amp j = 0
      · simp [F, a, ha]
      · have hh : t ≤ shift j := le_of_not_gt (fun h => hj (hc t j h ha))
        simp [F, max_eq_right (sub_nonpos.mpr hh)]
  exact (integrable_of_summable_integral_norm hF (laplace_window_abs shift amp hs ω hz hab)).congr
    (Eventually.of_forall he)

theorem measurable_triangularWindow {ι : Type*} [Countable ι]
    (cutoff : ℝ → Finset ι) (shift : ι → ℝ) (amp : ι → ℂ)
    (hc : ∀ t j, shift j < t → amp j ≠ 0 → j ∈ cutoff t) (ω : ℝ) :
    Measurable (fun t : ℝ => triangularWindow (cutoff t) shift amp ω t) := by
  classical
  let a : ι → ℝ := fun j =>
    (amp j * Complex.exp (-(shift j : ℂ) * ((1/2 : ℂ) + ω * Complex.I))).re
  let F : ι → ℝ → ℝ := fun j t => a j * max (t-shift j) 0
  have he (t : ℝ) : (∑' j, F j t) = triangularWindow (cutoff t) shift amp ω t := by
    rw [tsum_eq_sum (s := cutoff t)]
    · rw [triangularWindow, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [F, a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    · intro j hj
      by_cases ha : amp j = 0
      · simp [F, a, ha]
      · have hh : t ≤ shift j := le_of_not_gt (fun h => hj (hc t j h ha))
        simp [F, max_eq_right (sub_nonpos.mpr hh)]
  rw [← funext he]
  exact Measurable.tsum (fun j => by dsimp [F]; fun_prop)

/-- The analytic output required for the two pole-exclusion passes. -/
def HasLandauExtension (D : ℂ → ℂ) : Prop :=
  ∀ ω : ℝ, ∃ C : ℝ, ∀ E : Set ℂ,
    AnalyticOnNhd ℂ (artinLaplaceExpression C ω D) ({z : ℂ | 0 < z.re} \ E) →
    (∀ x : ℝ, 0 < x → (x : ℂ) ∉ E) →
    IsOpen ({z : ℂ | 0 < z.re} \ E) →
    (∀ c : ℝ, 0 ≤ c → IsPreconnected ({z : ℂ | c < z.re} \ E)) →
    ∃ F : ℂ → ℂ, EqOn (artinLaplaceExpression C ω D) F ({z : ℂ | 0 < z.re} \ E) ∧
      AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} ∧ (∀ x : ℝ, 0 < x → 0 ≤ (F x).re)

/-- Only the initial tame-half-plane Laplace evaluation and integrability remain
as inputs here; the new half-plane is obtained by Landau and analytic uniqueness. -/
theorem hasLandauExtension_of_initial_identity {D : ℂ → ℂ}
    (S : ℝ → ℝ → ℝ)
    (h : ∀ ω : ℝ, ∃ C : ℝ,
      Measurable (artinWindowDeficit C (S ω)) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ artinWindowDeficit C (S ω) t) ∧
      (∀ x : ℝ, 1/2 < x →
        IntegrableOn (fun t : ℝ => artinWindowDeficit C (S ω) t * Real.exp (-x * t))
          (Ici 0)) ∧
      (∀ z : ℂ, 1/2 < z.re →
        artinLaplaceExpression C ω D z =
          ∫ t : ℝ in Ici 0, (artinWindowDeficit C (S ω) t : ℂ) * Complex.exp (-z * t))) :
    HasLandauExtension D := by
  intro ω
  obtain ⟨C, hm, hU, hi, heq⟩ := h ω
  refine ⟨C, ?_⟩
  intro E hB hE hopen hconn
  let U := artinWindowDeficit C (S ω)
  let μ := laplaceDensityMeasure U
  have hXm : AEMeasurable (id : ℝ → ℝ) μ := measurable_id.aemeasurable
  have hj (x : ℝ) (hx : 1/2 < x) :
      Integrable (fun t : ℝ => Real.exp (-x * id t)) μ :=
    (laplaceDensity_integrable hm hU x).mpr (hi x hx)
  have hk (z : ℂ) (hz : 1/2 < z.re) :
      artinLaplaceExpression C ω D z = complexMGF id μ (-z) :=
    (heq z hz).trans (laplaceDensity_complexMGF hm hU z).symm
  obtain ⟨_, hsame, han, hp⟩ := landau_continue hXm (laplaceDensity_ae_nonneg U)
    hj hB hE hopen hconn hk
  exact ⟨fun z => complexMGF id μ (-z), hsame, han, hp⟩

/-- Starting from Euler coefficients with standard absolute convergence and
the one-sided triangular estimate, construct the required Landau extension.
No evaluated Laplace transform or integrability claim is an input here. -/
theorem hasLandauExtension_of_triangularWindow {ι : Type*} [Countable ι]
    (cutoff : ℝ → Finset ι) (shift : ι → ℝ) (amp : ι → ℂ)
    (hc : ∀ t j, shift j < t → amp j ≠ 0 → j ∈ cutoff t)
    (hs : ∀ j, 0 ≤ shift j) (D : ℂ → ℂ)
    (hw : OneSidedWindowBound (fun ω t => triangularWindow (cutoff t) shift amp ω t))
    (hD : ∀ s : ℂ, 1 < s.re → HasSum
      (fun j => amp j * Complex.exp (-(shift j : ℂ) * s)) (D s))
    (hab : ∀ x : ℝ, 1 < x →
      Summable (fun j => ‖amp j‖ * Real.exp (-x*shift j))) :
    HasLandauExtension D := by
  apply hasLandauExtension_of_initial_identity (fun ω t => triangularWindow (cutoff t) shift amp ω t)
  intro ω
  obtain ⟨C, _, hpos⟩ := nonnegative_deficit _ hw ω
  have hm : Measurable (fun t => triangularWindow (cutoff t) shift amp ω t) :=
    measurable_triangularWindow cutoff shift amp hc ω
  refine ⟨C, ?_, hpos, ?_, ?_⟩
  · unfold artinWindowDeficit
    fun_prop
  · intro x hx
    have hx0 : 0 < x := by linarith
    have ha : IntegrableOn (fun t : ℝ => Complex.exp (-(x : ℂ)*t)) (Ici 0) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
      exact integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hx0) 0
    have hb := integrableOn_cExp_mul_linear (z := (x : ℂ)) (by simpa using hx0)
    have habw := integrableOn_triangularWindow_laplace cutoff shift amp hc hs ω
      (z := (x : ℂ)) (by simpa using hx0) (by simpa using hab (1/2+x) (by linarith))
    have hg : IntegrableOn (fun t : ℝ =>
        ((artinWindowDeficit C (fun u => triangularWindow (cutoff u) shift amp ω u) t : ℂ)
          * Complex.exp (-(x : ℂ)*t))) (Ici 0) := by
      refine (((ha.add hb).const_mul (C : ℂ)).sub habw).congr ?_
      exact Eventually.of_forall (fun t => by
        simp only [artinWindowDeficit, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_one, mul_assoc, add_mul, one_mul, sub_mul, Pi.add_apply,
          Pi.sub_apply])
    have hg' := Complex.reCLM.integrable_comp hg
    refine hg'.congr (Eventually.of_forall (fun t => ?_))
    simp [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  · intro z hz
    exact laplace_deficit_of_euler cutoff shift amp hc hs C ω hz D hD hab
      (integrableOn_triangularWindow_laplace cutoff shift amp hc hs ω (by linarith)
        (hab (1/2+z.re) (by linarith)))

end ArtinSpectralHeight

#print axioms D5.S3.Analytic.Laplace.AbscissaSingularity.no_holomorphic_extension_at_abscissa
#print axioms ArtinSpectralHeight.landau_continue

#print axioms ArtinSpectralHeight.hasLandauExtension_of_triangularWindow