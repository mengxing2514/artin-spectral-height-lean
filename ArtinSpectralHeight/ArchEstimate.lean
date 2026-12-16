import ArtinSpectralHeight.Mesh

/-!
# Uniform archimedean bound before passage to the limit

This is a non-sharp variant of the paper's archimedean estimate.  It uses
the paper's same signed-product/class-correction decomposition but takes
the two terms together.  The normalized coefficient is
`-cos θ + (1 - cos θ) = -(2 cos θ - 1)`.  Monotonicity of the sample map
allows telescoping instead of invoking the general BV translation lemma.
Neither the sharp constants nor convergence of these costs is needed.
-/

noncomputable section

open MeasureTheory Set
namespace ArtinSpectralHeight.Archimedean

/-- The only properties of the logarithmic step function used in the estimate. -/
structure LeftSample (τ : ℝ → ℝ) : Prop where
  mono : Monotone τ
  nonneg : ∀ y, 0 ≤ y → 0 ≤ τ y
  le : ∀ y, 0 ≤ y → τ y ≤ y

theorem leftSample_mesh {T : ℝ} (hT : 0 < T) (m : ℕ) :
    LeftSample (Mesh.sample T m) :=
  ⟨Mesh.sample_mono hT m, fun y _ => Mesh.sample_nonneg hT m y,
    fun _ h => Mesh.sample_le hT m h⟩

def weight (τ : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp ((τ y - y) / 2)

def test (ω u v : ℝ) : ℝ := 2 * Real.cos (ω * (u - v)) - 1

/-- Only used for x ≥ 0. Diagonal value at x = 0 is the weighted mass. -/
def overlap (τ : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ T then
    ∫ y in x..T, weight τ y * weight τ (y - x) * φ (τ y) (τ (y - x))
  else 0

def mass (τ : ℝ → ℝ) (T : ℝ) : ℝ := ∫ y in (0 : ℝ)..T, (weight τ y)^2

def density (τ : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (-x) * overlap τ T φ 0 -
    Real.exp (-x / 2) * overlap τ T φ x) / (1 - Real.exp (-x))

def sameCost (τ : ℝ → ℝ) (T a : ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  -a * overlap τ T φ 0 + ∫ x in Ioi 0, density τ T φ x

def reflDensity (τ : ℝ → ℝ) (T x : ℝ) : ℝ :=
  overlap τ T (fun _ _ => 1) x / (Real.exp (x / 2) + Real.exp (-x / 2))

def reflCost (τ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ x in Ioi 0, reflDensity τ T x

variable {τ : ℝ → ℝ} {x y T : ℝ}

theorem weight_pos (τ : ℝ → ℝ) (y : ℝ) : 0 < weight τ y := Real.exp_pos _

theorem weight_le (hτ : LeftSample τ) (hy : 0 ≤ y) : weight τ y ≤ 1 := by
  rw [weight, Real.exp_le_one_iff]
  linarith [hτ.le y hy]

theorem weight_measurable (hτ : LeftSample τ) : Measurable (weight τ) :=
  Real.continuous_exp.measurable.comp ((hτ.mono.measurable.sub measurable_id).div_const 2)

theorem test_self (ω u : ℝ) : test ω u u = 1 := by simp [test]; norm_num

theorem test_bounds (ω u v : ℝ) : -3 ≤ test ω u v ∧ test ω u v ≤ 1 := by
  unfold test
  constructor
  · linarith [Real.neg_one_le_cos (ω * (u - v))]
  · linarith [Real.cos_le_one (ω * (u - v))]

theorem test_loss (ω : ℝ) {u v : ℝ} (h : v ≤ u) :
    1 - test ω u v ≤ 2 * |ω| * (u - v) := by
  have hc := Real.abs_cos_sub_cos_le 0 (ω * (u - v))
  rw [Real.cos_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)] at hc
  unfold test
  linarith [le_abs_self (1 - Real.cos (ω * (u - v)))]

/-- A one-sided estimate does not require the exact modulus of continuity
of the exponential on [-h/2,0]. -/
theorem weight_diff (hτ : LeftSample τ) (hx : 0 ≤ x) (hy : x ≤ y) :
    weight τ y - weight τ (y - x) ≤ (τ y - τ (y - x)) / 2 := by
  let u := (τ y - y) / 2
  let v := (τ (y - x) - (y - x)) / 2
  have hc := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) (weight_pos τ y).le
  have hid : weight τ y * Real.exp (v - u) = weight τ (y - x) := by
    change Real.exp u * Real.exp (v - u) = Real.exp v
    rw [← Real.exp_add, add_sub_cancel]
  rw [hid] at hc
  have hw := weight_le hτ (hx.trans hy)
  have hh : 0 ≤ τ y - τ (y - x) := sub_nonneg.mpr (hτ.mono (sub_le_self _ hx))
  have hb := mul_le_mul_of_nonneg_right hw hh
  have hp := mul_nonneg (weight_pos τ y).le hx
  dsimp [u, v] at hc
  nlinarith only [hc, hb, hp]

theorem pair_loss (hτ : LeftSample τ) (hx : 0 ≤ x) (hy : x ≤ y) (ω : ℝ) :
    (weight τ y)^2 - weight τ y * weight τ (y - x) * test ω (τ y) (τ (y - x)) ≤
      (1/2 + 2 * |ω|) * (τ y - τ (y - x)) := by
  have hd := weight_diff hτ hx hy
  have hm := hτ.mono (sub_le_self y hx)
  have hwy := weight_le hτ (hx.trans hy)
  have hwz := weight_le hτ (sub_nonneg.mpr hy)
  have hp := weight_pos τ y
  have h0 := mul_le_mul_of_nonneg_left hd hp.le
  have h1 := mul_le_mul_of_nonneg_right hwy (sub_nonneg.mpr hm)
  have h2 := mul_le_mul hwy hwz (weight_pos τ _).le zero_le_one
  have h3 := mul_le_mul_of_nonneg_right h2
    (sub_nonneg.mpr (test_bounds ω (τ y) (τ (y - x))).2)
  linarith only [h0, h1, h3, test_loss ω hm]

/-- The boundary-strip telescoping estimate. It is valid without x ≤ T/2. -/
theorem translated_le (hτ : LeftSample τ) (hx : 0 ≤ x) (h : x ≤ T) :
    (∫ y in x..T, τ y - τ (y - x)) ≤ x * T := by
  have hi (a b : ℝ) : IntervalIntegrable τ volume a b := hτ.mono.intervalIntegrable
  have hs : Monotone (fun y => τ (y - x)) :=
    fun _ _ hab => hτ.mono (by linarith)
  rw [intervalIntegral.integral_sub (hi x T) hs.intervalIntegrable,
    intervalIntegral.integral_comp_sub_right τ x, sub_self]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x T)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (T - x)) (hi (T - x) T)
  have h3 : 0 ≤ ∫ t in (0 : ℝ)..x, τ t :=
    intervalIntegral.integral_nonneg hx fun t ht => hτ.nonneg t ht.1
  have h4 : (∫ t in T - x..T, τ t) ≤ ∫ _ in T - x..T, T := by
    apply intervalIntegral.integral_mono_on (sub_le_self T hx) (hi _ _)
      (continuous_const.intervalIntegrable _ _)
    exact fun t ht => (hτ.le t ((sub_nonneg.mpr h).trans ht.1)).trans ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h4
  linarith only [h1, h2, h3, h4]

private theorem bounded_interval {a b C : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : Measurable f) (hb : ∀ y ∈ Icc a b, |f y| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc a b) volume :=
    (continuous_const.intervalIntegrable _ _).1
  apply Integrable.mono' hi hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact hb t (Ioc_subset_Icc_self ht)

theorem weight_sq_integrable (hτ : LeftSample τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => (weight τ y)^2) volume a b := by
  apply bounded_interval (C := 1) hab ((weight_measurable hτ).pow_const _)
  intro t ht
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (weight_pos τ _).le (weight_le hτ (ha.trans ht.1))

theorem pair_integrable (hτ : LeftSample τ) (hx : 0 ≤ x) (h : x ≤ T)
    {φ : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry φ))
    (hb : ∀ u v, |φ u v| ≤ 3) :
    IntervalIntegrable
      (fun y => weight τ y * weight τ (y - x) * φ (τ y) (τ (y - x))) volume x T := by
  have hs : Measurable (fun y : ℝ => y - x) := measurable_id.sub_const _
  apply bounded_interval (C := 3) h
    (((weight_measurable hτ).mul ((weight_measurable hτ).comp hs)).mul
      (hm.comp (hτ.mono.measurable.prodMk (hτ.mono.measurable.comp hs))))
  intro t ht
  change |weight τ t * weight τ (t - x) * φ (τ t) (τ (t-x))| ≤ 3
  rw [abs_mul, abs_mul, abs_of_pos (weight_pos _ _), abs_of_pos (weight_pos _ _)]
  have hw := mul_le_mul (weight_le hτ (hx.trans ht.1))
    (weight_le hτ (sub_nonneg.mpr ht.1)) (weight_pos τ _).le zero_le_one
  exact (mul_le_mul hw (hb _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mass_nonneg (τ : ℝ → ℝ) (hT : 0 ≤ T) : 0 ≤ mass τ T :=
  intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _

theorem mass_le (hτ : LeftSample τ) (hT : 0 ≤ T) : mass τ T ≤ T := by
  have h : mass τ T ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on hT (weight_sq_integrable hτ le_rfl hT)
      (continuous_const.intervalIntegrable _ _)
    exact fun y hy => pow_le_one₀ (weight_pos τ y).le (weight_le hτ hy.1)
  simpa using h

theorem overlap_zero (τ : ℝ → ℝ) (hT : 0 ≤ T) (ω : ℝ) :
    overlap τ T (test ω) 0 = mass τ T := by
  simp only [overlap, ite_eq_left hT, sub_zero, test_self, mul_one, mass, sq]

theorem overlap_loss (hτ : LeftSample τ) (hT : 0 ≤ T) (hx : 0 ≤ x) (ω : ℝ) :
    mass τ T - overlap τ T (test ω) x ≤ x * (1 + (1/2 + 2 * |ω|) * T) := by
  by_cases h : x ≤ T
  · have hm : Measurable (Function.uncurry (test ω)) := by
      unfold Function.uncurry test; fun_prop
    have hi := pair_integrable hτ hx h hm (fun u v => abs_le.mpr
      ⟨(test_bounds ω u v).1, (test_bounds ω u v).2.trans (by norm_num)⟩)
    have hs : Monotone (fun y => τ (y - x)) :=
      fun _ _ hab => hτ.mono (by linarith)
    have hj : IntervalIntegrable (fun y => τ y - τ (y - x)) volume x T :=
      hτ.mono.intervalIntegrable.sub hs.intervalIntegrable
    have hL := intervalIntegral.integral_mono_on h
      ((weight_sq_integrable hτ hx h).sub hi)
      (hj.const_mul (1/2 + 2 * |ω|)) (fun y hy => pair_loss hτ hx hy.1 ω)
    rw [intervalIntegral.integral_sub (weight_sq_integrable hτ hx h) hi,
      intervalIntegral.integral_const_mul] at hL
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (weight_sq_integrable hτ le_rfl hx) (weight_sq_integrable hτ hx h)
    rw [overlap, ite_eq_left h]
    have hb := mul_le_mul_of_nonneg_left (translated_le hτ hx h)
      (show 0 ≤ 1/2 + 2 * |ω| by positivity)
    unfold mass at *
    have hc := mass_le hτ hx
    unfold mass at hc
    linarith only [hL, ha, hb, hc]
  · rw [overlap, ite_eq_right h, sub_zero]
    calc
      mass τ T ≤ T := mass_le hτ hT
      _ ≤ x := le_of_not_ge h
      _ ≤ x * (1 + (1/2 + 2 * |ω|) * T) := by
        rw [mul_add, mul_one]
        exact le_add_of_nonneg_right (by positivity)

end ArtinSpectralHeight.Archimedean
