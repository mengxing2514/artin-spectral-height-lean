import ArtinSpectralHeight.ASHNumberFieldHeight
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Projective invariance of the ASH height

Use Mathlib's finite-place support theorem and product formula. This is
the Hermitian version (with the Euclidean rather than max archimedean
norm), not a renaming of Mathlib's max-norm projective height.
-/

noncomputable section
open NumberField
open scoped BigOperators

namespace ArtinSpectralHeight.ASHNumberField

variable {E : Type} [Field E] [NumberField E]

private theorem finiteSupport_apply {f : FinitePlace E → ℝ}
    (hf : Function.HasFiniteMulSupport f) {g : ℝ → ℝ} (hg : g 1 = 0) :
    Function.HasFiniteSupport (fun v => g (f v)) :=
  hf.subset fun _ hv h => hv ((congrArg g h).trans hg)

private theorem tsum_eq_finsum_log (f : FinitePlace E → ℝ) (hf : Function.HasFiniteMulSupport f) :
    (∑' v : FinitePlace E, Real.log (f v)) = ∑ᶠ v : FinitePlace E, Real.log (f v) :=
  tsum_eq_finsum (finiteSupport_apply hf Real.log_one)

private theorem log_productFormula {c : E} (hc : c ≠ 0) :
    (∑ φ : E →+* ℂ, Real.log ‖φ c‖) +
      ∑' v : FinitePlace E, Real.log (v c) = 0 := by
  classical
  have hφ (φ : E →+* ℂ) : ‖φ c‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun he => hc (φ.injective (he.trans (map_zero φ).symm))
  have hv (v : FinitePlace E) : 0 < v c := FinitePlace.pos_iff.mpr hc
  have hf : (∏ φ : E →+* ℂ, ‖φ c‖) = ∏ w : InfinitePlace E, w c ^ w.mult := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ‖φ c‖)]
    have (w : InfinitePlace E) (φ : E →+* ℂ) (h : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
        ‖φ c‖ = w c := by rw [← (Finset.mem_filter.mp h).2, InfinitePlace.apply]
    simp_rw [Finset.prod_congr rfl (this _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  rw [tsum_eq_finsum_log (fun v => v c) (FinitePlace.hasFiniteMulSupport hc),
    ← Real.log_finprod hv, ← Real.log_prod (fun φ _ => hφ φ),
    ← Real.log_mul (Finset.prod_ne_zero_iff.mpr fun φ _ => hφ φ)
      (finprod_ne_zero fun v => (hv v).ne'), hf, NumberField.prod_abs_eq_one hc, Real.log_one]

theorem idealNorm_finiteSupport {x : E × E} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace E => idealNorm v x) := by
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h => hx (Prod.ext h₁ h)
    simpa only [idealNorm, h₁, map_zero, max_eq_right (apply_nonneg _ _)] using
      FinitePlace.hasFiniteMulSupport h₂
  by_cases h₂ : x.2 = 0
  · simpa only [idealNorm, h₂, map_zero, max_eq_left (apply_nonneg _ _)] using
      FinitePlace.hasFiniteMulSupport h₁
  exact (FinitePlace.hasFiniteMulSupport h₁).max (FinitePlace.hasFiniteMulSupport h₂)

omit [NumberField E] in
theorem hermitianNorm_pos (φ : E →+* ℂ) {x : E × E} (hx : x ≠ 0) :
    0 < hermitianNorm φ x := by
  have hn (a : E) (ha : a ≠ 0) : 0 < ‖φ a‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (fun he => ha (φ.injective (he.trans (map_zero φ).symm))))
  unfold hermitianNorm
  apply Real.sqrt_pos_of_pos
  by_cases h : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hn _ h₂)
  · exact add_pos_of_pos_of_nonneg (hn _ h) (sq_nonneg _)

omit [NumberField E] in
theorem hermitianNorm_smul (φ : E →+* ℂ) (c : E) (x : E × E) :
    hermitianNorm φ (c • x) = ‖φ c‖ * hermitianNorm φ x := by
  unfold hermitianNorm
  change Real.sqrt (‖φ (c * x.1)‖^2 + ‖φ (c * x.2)‖^2) = _
  simp only [map_mul, norm_mul, mul_pow,
    ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem idealNorm_smul (v : FinitePlace E) (c : E) (x : E × E) :
    idealNorm v (c • x) = v c * idealNorm v x := by
  unfold idealNorm
  change max (v (c * x.1)) (v (c * x.2)) = _
  simp only [map_mul]
  rcases le_total (v x.1) (v x.2) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h (apply_nonneg _ _))]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h (apply_nonneg _ _))]

theorem height_smul {c : E} (hc : c ≠ 0) {x : E × E} (hx : x ≠ 0) :
    height (c • x) = height x := by
  have hsum := log_productFormula hc
  have hs (v : FinitePlace E) : 0 < v c := FinitePlace.pos_iff.mpr hc
  have hs' (φ : E →+* ℂ) : ‖φ c‖ ≠ 0 := norm_ne_zero_iff.mpr (fun he => hc (φ.injective (he.trans (map_zero φ).symm)))
  rw [height_eq _ (smul_ne_zero hc hx), height_eq _ hx]
  simp_rw [hermitianNorm_smul, idealNorm_smul, Real.log_mul (hs' _) (hermitianNorm_pos _ hx).ne',
    Real.log_mul (hs _).ne' (idealNorm_pos _ hx).ne', Finset.sum_add_distrib, add_div]
  let G : ℝ → ℝ := fun t => Real.log t / Module.finrank ℚ E
  have hG : G 1 = 0 := by simp [G]
  have hsa {f : FinitePlace E → ℝ} (h : Function.HasFiniteSupport f) : Summable f :=
    summable_of_ne_finset_zero (s := h.toFinset) fun v hv =>
      by_contra fun hn => hv (h.mem_toFinset.mpr hn)
  have h₁ : Summable (fun v : FinitePlace E => G (v c)) :=
    hsa (finiteSupport_apply (FinitePlace.hasFiniteMulSupport hc) hG)
  have h₂ : Summable (fun v : FinitePlace E => G (idealNorm v x)) :=
    hsa (finiteSupport_apply (idealNorm_finiteSupport hx) hG)
  rw [Summable.tsum_add h₁ h₂]
  dsimp only [G] at *
  rw [tsum_div_const]
  have H : (∑ φ : E →+* ℂ, Real.log ‖φ c‖) / (Module.finrank ℚ E : ℝ) +
      (∑' v : FinitePlace E, Real.log (v c)) / (Module.finrank ℚ E : ℝ) = 0 := by
    rw [← add_div, hsum, zero_div]
  linarith only [H]

/-- The actual projective line height attached to the standard
Hermitian metrics and the normalized finite absolute values. -/
def projectiveHeight (x : Projectivization E (E × E)) : ℝ := height x.rep

theorem projectiveHeight_mk (x : E × E) (hx : x ≠ 0) :
    projectiveHeight (Projectivization.mk E x hx) = height x := by
  unfold projectiveHeight
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  rw [← hc]
  exact height_smul c.ne_zero hx

end ArtinSpectralHeight.ASHNumberField

#print axioms ArtinSpectralHeight.ASHNumberField.height_smul
#print axioms ArtinSpectralHeight.ASHNumberField.projectiveHeight_mk
