import ArtinSpectralHeight.EulerGerm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Identification with the Euler product of the local Artin factors

The determinant at p is supplied by its finite list of eigenvalues on
the inertia invariants.  The prime-power coefficients are evaluated on
the very same list; therefore the logarithmic derivative and the
initial Artin germ cannot encode different local data. The product
is proved for Re s > 1 with no branch assumption on the product:
the logarithm is expanded only at each individual eigenfactor,
then exponentiated.
-/

noncomputable section

open Complex

namespace ArtinSpectralHeight

/-- A finite list of eigenvalues, counted with algebraic multiplicity,
for each prime, together with its norm bound. No diagonalization is
required after the determinant and power traces have been identified. -/
structure EulerEigenData where
  dim : Nat.Primes → ℕ
  eigen : ∀ p : Nat.Primes, Fin (dim p) → ℂ
  bound : ∀ p j, ‖eigen p j‖ ≤ 1

namespace EulerEigenData

def pFactor (d : EulerEigenData) (p : Nat.Primes) (s : ℂ) : ℂ :=
  ∏ j : Fin (d.dim p), (1 - d.eigen p j * (p.val : ℂ) ^ (-s))⁻¹

def powerTrace (d : EulerEigenData) (p : Nat.Primes) (k : ℕ) : ℂ :=
  ∑ j : Fin (d.dim p), d.eigen p j ^ k

private theorem pow_cpow_neg (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    (((p.val ^ k : ℕ) : ℂ)) ^ (-s) = ((p.val : ℂ) ^ (-s)) ^ k := by
  have hpk : ((p.val ^ k : ℕ) : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero)
  rw [Complex.cpow_def_of_ne_zero hpk,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero),
    ← Complex.exp_nat_mul, ← Complex.natCast_log, ← Complex.natCast_log]
  rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

private theorem local_logCoeff {amp : ℕ → ℂ} (d : EulerEigenData)
    (htrace : ∀ (p : Nat.Primes) (k : ℕ), k ≠ 0 →
      amp (p.val ^ k) = (Real.log p.val : ℂ) * d.powerTrace p k)
    (p : Nat.Primes) {k : ℕ} (hk : k ≠ 0) :
    eulerLogCoeff amp (p.val ^ k) = d.powerTrace p k / k := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hlog : (Real.log (p.val : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hp).ne'
  rw [eulerLogCoeff, htrace p k hk, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

private theorem reindex_terms {amp : ℕ → ℂ} (d : EulerEigenData)
    (htrace : ∀ (p : Nat.Primes) (k : ℕ), k ≠ 0 →
      amp (p.val ^ k) = (Real.log p.val : ℂ) * d.powerTrace p k)
    (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    LSeries.term (eulerLogCoeff amp) s (p.val ^ (k+1)) =
      ∑ j : Fin (d.dim p), (d.eigen p j * (p.val : ℂ) ^ (-s)) ^ (k+1) / (k+1 : ℕ) := by
  rw [LSeries.term_def₀ (by simp [eulerLogCoeff]), local_logCoeff d htrace p k.add_one_ne_zero,
    pow_cpow_neg, powerTrace, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by rw [mul_pow, div_mul_eq_mul_div])

private theorem logSeries_support {amp : ℕ → ℂ} {r : ℝ}
    (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n) (s : ℂ) :
    Function.support (LSeries.term (eulerLogCoeff amp) s) ⊆ {n | IsPrimePow n} := by
  intro n hn
  by_contra hnp
  have hz : ArithmeticFunction.vonMangoldt n = 0 := by
    change ¬ IsPrimePow n at hnp
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hnp]
  have hle : ‖amp n‖ ≤ 0 := by simpa [hz] using ha n
  have hna : amp n = 0 := norm_le_zero_iff.mp hle
  apply hn
  simp [LSeries.term, eulerLogCoeff, hna]

private theorem local_taylor {s : ℂ} (hs : 1 < s.re)
    (d : EulerEigenData) (p : Nat.Primes) (j : Fin (d.dim p)) :
    HasSum (fun n : ℕ => (d.eigen p j * (p.val : ℂ) ^ (-s)) ^ (n+1) / (n+1 : ℕ))
      (-Complex.log (1 - d.eigen p j * (p.val : ℂ) ^ (-s))) := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hneg : (-s).re < 0 := by simp only [Complex.neg_re]; linarith
  have hcast : (p.val : ℂ) = ((p.val : ℝ) : ℂ) := by norm_cast
  have hn : ‖d.eigen p j * (p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_nonneg (by linarith) hneg.ne]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (d.bound p j)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg hp hneg)
  simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hn

private theorem exp_local_log {s : ℂ} (hs : 1 < s.re) (d : EulerEigenData) (p : Nat.Primes) :
    Complex.exp (∑ j : Fin (d.dim p), -Complex.log (1 - d.eigen p j * (p.val : ℂ) ^ (-s))) =
      d.pFactor p s := by
  rw [Complex.exp_sum, pFactor]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hnonzero : 1 - d.eigen p j * (p.val : ℂ) ^ (-s) ≠ 0 := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hneg : (-s).re < 0 := by simp only [Complex.neg_re]; linarith
    have hcast : (p.val : ℂ) = ((p.val : ℝ) : ℂ) := by norm_cast
    have hn : ‖d.eigen p j * (p.val : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_nonneg (by linarith) hneg.ne]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (d.bound p j)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg hp hneg)
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hn
    exact (lt_irrefl _ hn)
  rw [Complex.exp_neg, Complex.exp_log hnonzero]

set_option maxHeartbeats 1600000 in
/-- The logarithmic Euler germ is precisely the convergent product of
the finite eigenfactors. This proves the initial equality from the
actual Euler-product definition once local determinant and trace data
are supplied. -/
theorem hasProd_eulerGerm {amp : ℕ → ℂ} {r : ℝ} (d : EulerEigenData)
    (hr : 0 ≤ r) (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n)
    (htrace : ∀ (p : Nat.Primes) (k : ℕ), k ≠ 0 →
      amp (p.val ^ k) = (Real.log p.val : ℂ) * d.powerTrace p k)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => d.pFactor p s) (eulerGerm amp s) := by
  have hbound : LSeries.abscissaOfAbsConv (eulerLogCoeff amp) < (s.re : EReal) :=
    (eulerLogCoeff_abscissa hr ha).trans_lt (by exact_mod_cast hs)
  let f := LSeries.term (eulerLogCoeff amp) s
  have hsum : Summable f := LSeriesSummable_of_abscissaOfAbsConv_lt_re hbound
  let g : Nat.Primes × ℕ → ℂ := fun u => f (u.1.val ^ (u.2+1))
  have hg' := Nat.Primes.prodNatEquiv.summable_iff.mpr (hsum.subtype {n | IsPrimePow n})
  have hg : Summable g := hg'
  have hsum_g : ∑' u, g u = LSeries (eulerLogCoeff amp) s := calc
    _ = ∑' n : {n : ℕ // IsPrimePow n}, f n :=
      Nat.Primes.prodNatEquiv.tsum_eq (fun n : {n : ℕ // IsPrimePow n} => f n)
    _ = _ := tsum_subtype_eq_of_support_subset (logSeries_support ha s)
  have hrow (p : Nat.Primes) : (∑' k, g (p,k)) =
      ∑ j : Fin (d.dim p), -Complex.log (1 - d.eigen p j * (p.val : ℂ) ^ (-s)) := by
    have hh := hasSum_sum (s := Finset.univ)
      (fun j (_ : j ∈ Finset.univ) => local_taylor hs d p j)
    exact (tsum_congr (fun k => reindex_terms d htrace s p k)).trans hh.tsum_eq
  have hsum_rows : HasSum (fun p : Nat.Primes => ∑' k, g (p,k))
      (LSeries (eulerLogCoeff amp) s) := by
    rw [← hsum_g, hg.tsum_prod]
    exact hg.prod.hasSum
  have hexp := hsum_rows.cexp
  unfold eulerGerm
  convert hexp using 1
  funext p
  rw [Function.comp_apply, hrow p, exp_local_log hs]

end EulerEigenData

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.EulerEigenData.hasProd_eulerGerm
