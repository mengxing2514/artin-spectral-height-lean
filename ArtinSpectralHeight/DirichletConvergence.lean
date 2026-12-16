import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

noncomputable section

namespace ArtinSpectralHeight

/-- Elementary log-loss p-series comparison, with a strict exponent margin. -/
theorem summable_log_mul_exp_neg_log {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => Real.log n * Real.exp (-x * Real.log n)) := by
  let δ := (x-1)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hpow : δ-x < -1 := by dsimp [δ]; linarith
  have hsum := (Real.summable_nat_rpow.mpr hpow).div_const δ
  apply hsum.of_nonneg_of_le
  · intro n
    exact mul_nonneg (Real.log_natCast_nonneg n) (Real.exp_pos _).le
  · intro n
    by_cases hn : n = 0
    · subst n
      simpa using div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) (δ-x)) hδ.le
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc
        _ ≤ ((n : ℝ)^δ / δ) * Real.exp (-x * Real.log n) :=
          mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hn'.le hδ) (Real.exp_pos _).le
        _ = (n : ℝ)^(δ-x) / δ := by
          rw [Real.rpow_def_of_pos hn', Real.rpow_def_of_pos hn', div_mul_eq_mul_div,
            ← Real.exp_add]
          congr 2
          ring

/-- From the pointwise trace bound and the elementary von Mangoldt majorant,
the exact weighted norm series consumed by the Landau bridge is summable. -/
theorem artinEuler_abs_of_vonMangoldt (amp : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hamp : ∀ n : ℕ, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n) :
    ∀ x : ℝ, 1 < x → Summable (fun n : ℕ => ‖amp n‖ * Real.exp (-x * Real.log n)) := by
  intro x hx
  refine ((summable_log_mul_exp_neg_log hx).mul_left r).of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) ?_
  intro n
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((hamp n).trans (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hr))
    (Real.exp_pos _).le

/-- The majorant itself forces the required support. In particular, n=0 and n=1
do not contribute, despite mathlib's total convention for Real.log 0. -/
theorem artinEuler_support_of_vonMangoldt (amp : ℕ → ℂ) (r : ℝ)
    (hamp : ∀ n : ℕ, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n)
    {n : ℕ} (hn : amp n ≠ 0) : 2 ≤ n := by
  by_contra hh
  have hz : ArithmeticFunction.vonMangoldt n = 0 := by
    interval_cases n <;> simp
  have hnorm : ‖amp n‖ ≤ 0 := by simpa [hz] using hamp n
  exact hn (norm_le_zero_iff.mp hnorm)

/-- Natural-index weight from a prime-power trace (values off prime powers,
including 0 and 1, are automatically erased by von Mangoldt). -/
def artinEulerAmp (trace : ℕ → ℂ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * trace n

theorem artinEulerAmp_norm_le (trace : ℕ → ℂ) (r : ℝ)
    (h : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n ≠ 0 → ‖trace n‖ ≤ r) :
    ∀ n, ‖artinEulerAmp trace n‖ ≤ r * ArithmeticFunction.vonMangoldt n := by
  intro n
  by_cases hn : ArithmeticFunction.vonMangoldt n = 0
  · simp [artinEulerAmp, hn]
  · rw [artinEulerAmp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h n hn) ArithmeticFunction.vonMangoldt_nonneg

/-- A probability-weighted finite Frobenius coset average preserves a uniform
character bound, including the ramified inertia averages. -/
theorem norm_frobenius_average_le {G : Type*} [Fintype G]
    (χ : G → ℂ) (w : G → ℝ) (r : ℝ)
    (hw : ∀ g, 0 ≤ w g) (hmass : ∑ g, w g = 1)
    (hχ : ∀ g, ‖χ g‖ ≤ r) :
    ‖∑ g, (w g : ℂ) * χ g‖ ≤ r := by
  classical
  calc
    _ ≤ ∑ g, ‖(w g : ℂ) * χ g‖ := norm_sum_le _ _
    _ ≤ ∑ g, w g * r := Finset.sum_le_sum (fun g _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw g)]
      exact mul_le_mul_of_nonneg_left (hχ g) (hw g))
    _ = r := by rw [← Finset.sum_mul, hmass, one_mul]

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.artinEuler_abs_of_vonMangoldt
#print axioms ArtinSpectralHeight.artinEuler_support_of_vonMangoldt
#print axioms ArtinSpectralHeight.artinEulerAmp_norm_le

#print axioms ArtinSpectralHeight.norm_frobenius_average_le