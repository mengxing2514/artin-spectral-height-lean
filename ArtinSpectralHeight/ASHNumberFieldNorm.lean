import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The actual ASH absolute value and weights at finite places

Mathlib's finite-place absolute value uses the norm of the prime ideal.
The source instead uses the absolute value taking p to 1/p. The
conversion is the positive (ef)-th root, where e is the ramification
index and f the residue degree of the prime ideal. The ASH weight is
ef/[E:Q]. Their cancellation uses no information about the height of
the test rows. The equality [E_v:Q_p]=ef is the usual local-degree
identity; the definitions below use the algebraic integer-ring side.
-/

noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped BigOperators

namespace ArtinSpectralHeight.ASHNumberField

variable {E : Type*} [Field E] [NumberField E]

/-- Positive rational prime under an actual finite place. -/
private theorem exists_rationalPrime (v : FinitePlace E) :
    ∃ p : ℕ, p.Prime ∧ v.maximalIdeal.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
  let I := v.maximalIdeal.asIdeal
  have hne : I.under ℤ ≠ ⊥ := IsIntegral.under_ne_bot ℤ v.maximalIdeal.ne_bot
  have hprime : (I.under ℤ).IsPrime := Ideal.IsPrime.under ℤ I
  obtain ⟨q, hq, heq⟩ := (Ideal.isPrime_iff_of_isPrincipalIdealRing hne).mp hprime
  refine ⟨q.natAbs, Int.prime_iff_natAbs_prime.mp hq, ?_⟩
  change I.under ℤ = Ideal.span {(q.natAbs : ℤ)}
  rcases abs_choice q with h | h <;> simpa [h] using heq

def rationalPrime (v : FinitePlace E) : ℕ := (exists_rationalPrime v).choose

theorem rationalPrime_prime (v : FinitePlace E) : (rationalPrime v).Prime :=
  (exists_rationalPrime v).choose_spec.1

theorem prime_under (v : FinitePlace E) :
    v.maximalIdeal.asIdeal.under ℤ = Ideal.span {(rationalPrime v : ℤ)} :=
  (exists_rationalPrime v).choose_spec.2

def localDegree (v : FinitePlace E) : ℕ :=
  v.maximalIdeal.asIdeal.ramificationIdx ℤ * v.maximalIdeal.asIdeal.inertiaDeg ℤ

theorem localDegree_pos (v : FinitePlace E) : 0 < localDegree v := by
  let : v.maximalIdeal.asIdeal.LiesOver (v.maximalIdeal.asIdeal.under ℤ) :=
    Ideal.over_under _
  exact mul_pos
    (Ideal.ramificationIdx_pos_of_isDedekindDomain' v.maximalIdeal.asIdeal
      (IsIntegral.under_ne_bot ℤ v.maximalIdeal.ne_bot))
    (Ideal.inertiaDeg_pos v.maximalIdeal.asIdeal ℤ)

theorem extensionDegree_pos : 0 < Module.finrank ℚ E := Module.finrank_pos

/-- An ultrametric absolute value remains one under any positive power. -/
def absRpow (a : AbsoluteValue E ℝ) (hmax : ∀ x y, a (x + y) ≤ max (a x) (a y))
    (d : ℝ) (hd : 0 < d) : AbsoluteValue E ℝ where
  toFun x := a x ^ d
  map_mul' x y := by rw [map_mul, Real.mul_rpow (a.nonneg x) (a.nonneg y)]
  nonneg' x := Real.rpow_nonneg (a.nonneg x) _
  eq_zero' x := by rw [Real.rpow_eq_zero_iff_of_nonneg (a.nonneg x), a.eq_zero]; simp [hd.ne']
  add_le' x y := by
    apply (Real.rpow_le_rpow (a.nonneg _) (hmax x y) hd.le).trans
    rcases le_total (a x) (a y) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (a.nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (a.nonneg _) _)

def absAt (v : FinitePlace E) : AbsoluteValue E ℝ :=
  absRpow v.val v.add_le (localDegree v : ℝ)⁻¹
    (inv_pos.mpr (by exact_mod_cast localDegree_pos v))

theorem absAt_apply (v : FinitePlace E) (x : E) :
    absAt v x = (v x) ^ (localDegree v : ℝ)⁻¹ := rfl

def localWeight (v : FinitePlace E) : ℝ := (localDegree v : ℝ) / Module.finrank ℚ E

theorem weight_pos (v : FinitePlace E) : 0 < localWeight v := by
  unfold localWeight
  exact div_pos (by exact_mod_cast localDegree_pos v)
    (by exact_mod_cast (extensionDegree_pos (E := E)))

/-- The normalization taking the rational prime p to norm 1/p. -/
theorem absAt_prime (v : FinitePlace E) :
    absAt v ((rationalPrime v : ℕ) : E) = ((rationalPrime v : ℕ) : ℝ)⁻¹ := by
  let p := rationalPrime v
  let I := v.maximalIdeal.asIdeal
  let e := I.ramificationIdx ℤ
  let f := I.inertiaDeg ℤ
  let : I.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(prime_under v).symm⟩
  have hp := rationalPrime_prime v
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpa : ((p : ℕ) : 𝓞 E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hspan : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) =
      Ideal.span {(p : 𝓞 E)} := by simp [Ideal.map_span]
  have hmult : multiplicity I (Ideal.span {(p : 𝓞 E)}) = e := by
    rw [← hspan]
    have hbot : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) ≠ ⊥ := by
      rw [hspan]
      exact fun h => hpa (Ideal.span_singleton_eq_bot.mp h)
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hbot).symm
  have hz := FinitePlace.apply_mul_absNorm_pow_eq_one v hpa
  change v ((p : 𝓞 E) : E) * (I.absNorm : ℝ) ^ multiplicity I _ = 1 at hz
  rw [hmult, ← Ideal.pow_inertiaDeg p I] at hz
  simp only [Nat.cast_pow, ← pow_mul] at hz
  rw [Nat.mul_comm f e] at hz
  have hv : v ((p : ℕ) : E) = (((p : ℕ) : ℝ) ^ (e * f))⁻¹ := by
    exact (eq_inv_of_mul_eq_one_left hz)
  rw [absAt_apply, hv, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  change ((p : ℝ) ^ (↑(e * f) * (↑(e * f) : ℝ)⁻¹))⁻¹ = _
  have hd : (↑(e * f) : ℝ) ≠ 0 := by exact_mod_cast (localDegree_pos v).ne'
  rw [mul_inv_cancel₀ hd, Real.rpow_one]

theorem valuationAt_prime (v : FinitePlace E) :
    -Real.log (absAt v ((rationalPrime v : ℕ) : E)) = Real.log (rationalPrime v : ℝ) := by
  rw [absAt_prime, Real.log_inv, neg_neg]

/-- The residue degree and ramification indices contribute with product
ef. This theorem is the normalization of weights at a rational prime. -/
theorem primesOver_weight_sum (p : Ideal ℤ) [p.IsPrime] [Fintype (p.primesOver (𝓞 E))] :
    (∑ v : p.primesOver (𝓞 E),
      ((v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ : ℕ) : ℝ) / Module.finrank ℚ E) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum,
    Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E), RingOfIntegers.rank]
  exact div_self (by exact_mod_cast (extensionDegree_pos (E := E)).ne')

end ArtinSpectralHeight.ASHNumberField

#print axioms ArtinSpectralHeight.ASHNumberField.absAt_prime
#print axioms ArtinSpectralHeight.ASHNumberField.primesOver_weight_sum
