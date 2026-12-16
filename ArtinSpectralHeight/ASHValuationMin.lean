import ArtinSpectralHeight.ASHNumberFieldHeight

/-!
# The literal valuation minimum in the ASH height

The source convention is ν(0)=+∞. On nonzero rows min ν(x_i) is
finite. Model that convention with WithTop ℝ rather than treating
Lean's real log 0 as an ordinary valuation.
-/

noncomputable section
open NumberField

namespace ArtinSpectralHeight.ASHNumberField

variable {E : Type} [Field E] [NumberField E]

open Classical in
def extendedValuation (v : FinitePlace E) (x : E) : WithTop ℝ :=
  if x = 0 then ⊤ else ((-Real.log (absAt v x) : ℝ) : WithTop ℝ)

theorem localValuation_min (v : FinitePlace E) {x : E × E} (hx : x ≠ 0) :
    min (extendedValuation v x.1) (extendedValuation v x.2) =
      (localValuation v x : WithTop ℝ) := by
  classical
  unfold extendedValuation localValuation Signed.localNorm
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h => hx (Prod.ext h₁ h)
    simp only [h₁, ite_true, ite_eq_right h₂, map_zero, min_top_left,
      max_eq_right (apply_nonneg _ _)]
  by_cases h₂ : x.2 = 0
  · simp only [h₂, ite_eq_right h₁, ite_true, map_zero, min_top_right,
      max_eq_left (apply_nonneg _ _)]
  simp only [ite_eq_right h₁, ite_eq_right h₂]
  have h₁p : 0 < absAt v x.1 := (absAt v).pos_iff.mpr h₁
  have h₂p : 0 < absAt v x.2 := (absAt v).pos_iff.mpr h₂
  rcases le_total (absAt v x.1) (absAt v x.2) with h | h
  · rw [max_eq_right h, min_eq_right]
    exact WithTop.coe_le_coe.mpr (neg_le_neg (Real.log_le_log h₁p h))
  · rw [max_eq_left h, min_eq_left]
    exact WithTop.coe_le_coe.mpr (neg_le_neg (Real.log_le_log h₂p h))

end ArtinSpectralHeight.ASHNumberField

#print axioms ArtinSpectralHeight.ASHNumberField.localValuation_min
