import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators
namespace ArtinSpectralHeight
theorem weighted_gain_tsum_eq_sum {P : Type*} (sites : Finset P)
    (weight gain : P → ℝ) (vanishes : ∀ v ∉ sites, gain v = 0) :
    (∑' v, weight v * gain v) = ∑ v ∈ sites, weight v * gain v :=
  tsum_eq_sum (s := sites) fun v hv => by rw [vanishes v hv, mul_zero]
#print axioms weighted_gain_tsum_eq_sum
end ArtinSpectralHeight
