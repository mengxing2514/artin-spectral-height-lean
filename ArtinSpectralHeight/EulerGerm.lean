import ArtinSpectralHeight.Normalize
import ArtinSpectralHeight.DirichletConvergence
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Initial Artin Euler germ built from its prime-power coefficients

The initial Euler function is the exponential of the absolutely
convergent logarithmic Dirichlet series. Its coefficients are obtained
by dividing the actual logarithmic-derivative coefficients by log n.
In particular at n=p^k this is the trace on the inertia invariants
divided by k. No pole or zero information off Re s > 1 is used here.
-/

noncomputable section

open Complex

namespace ArtinSpectralHeight

/-- Coefficient of the logarithm of the Artin Euler product. -/
def eulerLogCoeff (amp : ℕ → ℂ) (n : ℕ) : ℂ :=
  amp n / (Real.log n : ℂ)

/-- Initial Euler function. Its values outside the open convergence
half-plane are deliberately irrelevant to the continuation. -/
def eulerGerm (amp : ℕ → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (eulerLogCoeff amp) s)

private theorem euler_support (amp : ℕ → ℂ) (r : ℝ)
    (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n) :
    amp 0 = 0 ∧ amp 1 = 0 := by
  constructor
  · by_contra h
    have := artinEuler_support_of_vonMangoldt amp r ha h
    omega
  · by_contra h
    have := artinEuler_support_of_vonMangoldt amp r ha h
    omega

private theorem eulerLogCoeff_bound (amp : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n) (n : ℕ) :
    ‖eulerLogCoeff amp n‖ ≤ r := by
  by_cases hn : 2 ≤ n
  · have hpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n from hn))
    rw [eulerLogCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_le_iff₀ hpos]
    exact (ha n).trans (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hr)
  · interval_cases n <;> simp [eulerLogCoeff, hr]

theorem eulerLogCoeff_abscissa {amp : ℕ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n) :
    LSeries.abscissaOfAbsConv (eulerLogCoeff amp) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const
    ⟨r, fun n _ => eulerLogCoeff_bound amp r hr ha n⟩

private theorem logMul_eulerLogCoeff {amp : ℕ → ℂ} {r : ℝ}
    (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n) :
    LSeries.logMul (eulerLogCoeff amp) = amp := by
  funext n
  by_cases hn : 2 ≤ n
  · have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n from hn))
    have hnz : (Real.log n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    change Complex.log (n : ℂ) * (amp n / (Real.log n : ℂ)) = amp n
    rw [← Complex.natCast_log, mul_div_left_comm, div_self hnz, mul_one]
  · obtain ⟨h0,h1⟩ := euler_support amp r ha
    interval_cases n <;> simp [eulerLogCoeff, h0, h1]

private theorem term_matches (amp : ℕ → ℂ) (h0 : amp 0 = 0) (s : ℂ) (n : ℕ) :
    LSeries.term amp s n = amp n * Complex.exp (-(Real.log n : ℂ) * s) := by
  by_cases hn : n = 0
  · subst n
    simp [h0]
  rw [LSeries.term_def₀ h0, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    ← Complex.natCast_log, neg_mul, mul_neg]

theorem eulerGerm_ne (amp : ℕ → ℂ) (s : ℂ) : eulerGerm amp s ≠ 0 :=
  Complex.exp_ne_zero _

theorem eulerGerm_analytic {amp : ℕ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n)
    {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (eulerGerm amp) s := by
  have habs : LSeries.abscissaOfAbsConv (eulerLogCoeff amp) < (s.re : EReal) :=
    (eulerLogCoeff_abscissa hr ha).trans_lt (by exact_mod_cast hs)
  exact (LSeries_analyticOnNhd (eulerLogCoeff amp) s habs).cexp

theorem eulerGerm_logDeriv_hasSum {amp : ℕ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => amp n * Complex.exp (-(Real.log n : ℂ) * s))
      (-logDeriv (eulerGerm amp) s) := by
  have habs : LSeries.abscissaOfAbsConv (eulerLogCoeff amp) < (s.re : EReal) :=
    (eulerLogCoeff_abscissa hr ha).trans_lt (by exact_mod_cast hs)
  have hsum := LSeriesSummable_logMul_of_lt_re habs
  have hder := (LSeries_hasDerivAt habs).cexp
  rw [logMul_eulerLogCoeff ha] at hsum hder
  have hd : HasDerivAt (eulerGerm amp) (eulerGerm amp s * -LSeries amp s) s := hder
  have he : -logDeriv (eulerGerm amp) s = LSeries amp s := by
    rw [logDeriv_apply, hd.deriv]
    change -(eulerGerm amp s * -LSeries amp s / eulerGerm amp s) = _
    rw [mul_neg, neg_div, neg_neg, mul_div_cancel_left₀ _ (eulerGerm_ne amp s)]
  rw [he]
  have heq : LSeries.term amp s = (fun n : ℕ => amp n *
      Complex.exp (-(Real.log n : ℂ) * s)) :=
    funext (term_matches amp (euler_support amp r ha).1 s)
  rw [← heq]
  exact hsum.LSeriesHasSum

/-- A chosen continuation agreeing with the Euler germ is analytic and
nonzero on the initial half-plane. These are not extra classical inputs. -/
theorem eulerGerm_data_of_eq {amp : ℕ → ℂ} {r : ℝ} {L : ℂ → ℂ}
    (hr : 0 ≤ r) (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n)
    (hL : ∀ s : ℂ, 1 < s.re → L s = eulerGerm amp s) :
    (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s) ∧
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => amp n * Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv L s)) := by
  have he (s : ℂ) (hs : 1 < s.re) : L =ᶠ[nhds s] eulerGerm amp := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hs] with z hz
    exact hL z hz
  exact ⟨fun s hs => (eulerGerm_analytic hr ha hs).congr (he s hs).symm,
    fun s hs => by rw [hL s hs]; exact eulerGerm_ne amp s, fun s hs => by
    rw [(logDeriv_congr_nhds (he s hs)).eq_of_nhds]
    exact eulerGerm_logDeriv_hasSum hr ha hs⟩

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.eulerGerm_data_of_eq

#print axioms ArtinSpectralHeight.eulerGerm_logDeriv_hasSum
