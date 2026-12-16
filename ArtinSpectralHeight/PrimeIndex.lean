import ArtinSpectralHeight.Interface
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

noncomputable section

namespace ArtinSpectralHeight

/-- Encode prime powers by their actual integer argument, so the same
Dirichlet coefficients can be used by the triangular sum and the Euler
identity. In particular, this never treats prime powers as primes. -/
def dirichletCutoff (T : ℝ) : Finset ℕ :=
  (Finset.range (⌈Real.exp T⌉₊ + 1)).filter (fun n => 2 ≤ n)

/-- The cutoff contains every integer with positive triangular weight. -/
theorem mem_dirichletCutoff {n : ℕ} {T : ℝ} (hn : 2 ≤ n)
    (ht : Real.log n < T) : n ∈ dirichletCutoff T := by
  rw [dirichletCutoff, Finset.mem_filter, Finset.mem_range]
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt : (n : ℝ) < Real.exp T := (Real.log_lt_iff_lt_exp hp).mp ht
  have hs : (n : ℝ) ≤ (⌈Real.exp T⌉₊ : ℝ) := hlt.le.trans (Nat.le_ceil _)
  exact ⟨Nat.lt_succ_of_le (by exact_mod_cast hs), hn⟩

/-- At window length zero, no term with integer argument at least two survives. -/
theorem triangularWindow_dirichlet_zero (amp : ℕ → ℂ) (ω : ℝ) :
    triangularWindow (dirichletCutoff 0) (fun n => Real.log n) amp ω 0 = 0 := by
  unfold triangularWindow
  have hsum : (∑ j ∈ dirichletCutoff 0,
      amp j * Complex.exp (-(Real.log j : ℂ) *
        ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I)) *
        (max (0 - Real.log j) 0 : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hn2 := (Finset.mem_filter.mp hn).2
    have hpos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [max_eq_right (by linarith [Real.log_nonneg hpos])]
    simp
  rw [hsum, Complex.zero_re]

end ArtinSpectralHeight