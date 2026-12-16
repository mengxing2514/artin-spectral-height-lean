import ArtinSpectralHeight.Overlap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unfolding the common p-band integrals

The source is ASH §6.2 and the proof of Lemma 9.9: the common
simple band is [1,p); the high slot at pˢu carries discount p⁻ˢ.
In logarithmic coordinates its density is e⁻ˣ. The recorded
identity changes variables on each band, and the finite partition
reconstitutes precisely the mesh coefficient `Overlap.q`.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace ArtinSpectralHeight.ASHBand

/-- The high band for a slot s after the logarithmic change of coordinates. -/
def shifted (L : ℝ) (s : ℕ) : Set ℝ :=
  Ico ((s : ℝ)*L) (((s+1 : ℕ) : ℝ)*L)

/-- A band alignment records the pair of mesh cells, keeping the *base*
measure and the common half-open band. The overlap condition discards
out-of-window slots, including truncated top bands. -/
def baseSet (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1)) : Set ℝ :=
  Ico 0 L ∩ ((fun x : ℝ => x + (s : ℝ)*L) ⁻¹'
    (Ico ((a : ℝ)*L) T ∩ Overlap.cell T m ((a : ℝ)*L) i j))

def baseWidth (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1)) : ℝ :=
  ∫ x in baseSet T L m a s i j, Real.exp (-x)

private theorem baseSet_measurable (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1)) :
    MeasurableSet (baseSet T L m a s i j) :=
  measurableSet_Ico.inter
    ((measurable_id.add_const ((s : ℝ)*L)) (measurableSet_Ico.inter
      (Overlap.measurable_cell T m ((a : ℝ)*L) i j)))

theorem baseWidth_nonneg (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1)) :
    0 ≤ baseWidth T L m a s i j := integral_nonneg fun _ => (Real.exp_pos _).le

/-- Translation on a half-open interval for Lebesgue measure. -/
theorem setIntegral_Ico_translate (f : ℝ → ℝ) (L c : ℝ) (hL : 0 ≤ L) :
    (∫ x in Ico 0 L, f (x+c)) = ∫ y in Ico c (L+c), f y := by
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume)), ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_add_right, zero_add, intervalIntegral.integral_of_le
      (le_add_of_nonneg_left hL),
    setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume)).symm]

theorem baseWidth_weight (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1)) :
    baseWidth T L m a s i j = ∫ x in Ico 0 L,
      (Ico ((a : ℝ)*L) T ∩ Overlap.cell T m ((a : ℝ)*L) i j).indicator
        (fun x => Real.exp (-(x - (s : ℝ)*L))) (x+(s : ℝ)*L) := by
  let A := Ico ((a : ℝ)*L) T ∩ Overlap.cell T m ((a : ℝ)*L) i j
  let f := fun x : ℝ => Real.exp (-x)
  have hA : MeasurableSet A := measurableSet_Ico.inter (Overlap.measurable_cell T m _ i j)
  have hf : (fun x : ℝ => A.indicator (fun y => Real.exp (-(y - (s : ℝ)*L))) (x+(s : ℝ)*L)) =
      ((fun x : ℝ => x+(s : ℝ)*L) ⁻¹' A).indicator f := by
    funext x
    by_cases hx : x+(s : ℝ)*L ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (fun x : ℝ => x+(s : ℝ)*L) ⁻¹' A from hx)]
      simp [f]
    · rw [indicator_of_notMem hx, indicator_of_notMem
        (show x ∉ (fun x : ℝ => x+(s : ℝ)*L) ⁻¹' A from hx)]
  change _ = ∫ x in Ico 0 L, A.indicator _ (x+(s : ℝ)*L)
  rw [hf]
  have hm : MeasurableSet ((fun x : ℝ => x+(s : ℝ)*L) ⁻¹' A) :=
    (measurable_id.add_const _) hA
  rw [setIntegral_indicator hm]
  rfl

/-- One discounted slot pair unfolds to its exact dR mass in the high band. -/
theorem discount_baseWidth (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1)) (hL : 0 ≤ L) :
    Real.exp (-(s : ℝ)*L) * baseWidth T L m a s i j =
      ∫ y in shifted L s, (Ico ((a : ℝ)*L) T).indicator
        (Overlap.weight T m ((a : ℝ)*L) i j) y := by
  rw [baseWidth_weight, setIntegral_Ico_translate _ _ _ hL]
  have htop : L + (s : ℝ)*L = ((s+1 : ℕ) : ℝ)*L := by push_cast; ring
  rw [htop, ← integral_const_mul, shifted]
  apply setIntegral_congr_fun measurableSet_Ico
  intro y _
  dsimp only
  by_cases h₁ : y ∈ Ico ((a : ℝ)*L) T <;>
    by_cases h₂ : y ∈ Overlap.cell T m ((a : ℝ)*L) i j
  · rw [indicator_of_mem (show y ∈ Ico ((a : ℝ)*L) T ∩ Overlap.cell T m _ i j from ⟨h₁,h₂⟩), indicator_of_mem h₁, Overlap.weight, indicator_of_mem h₂,
      ← Real.exp_add]
    congr 1
    ring
  · rw [indicator_of_notMem (show y ∉ Ico ((a : ℝ)*L) T ∩ Overlap.cell T m _ i j
      from fun h => h₂ h.2), indicator_of_mem h₁, Overlap.weight, indicator_of_notMem h₂, mul_zero]
  all_goals
    rw [indicator_of_notMem (show y ∉ Ico ((a : ℝ)*L) T ∩ Overlap.cell T m _ i j
      from fun h => h₁ h.1), indicator_of_notMem h₁, mul_zero]

/-- For actual p the discount is exactly p^(-s), not the low-slot
discount. Writing it as an inverse natural power removes zpow ambiguity. -/
theorem discount_eq (p : ℝ) (hp : 0 < p) (s : ℕ) :
    Real.exp (-(s : ℝ) * Real.log p) = (p ^ s)⁻¹ := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

private theorem weighted_intervalIntegrable (T L : ℝ) (m a : ℕ) (i j : Fin (m+1))
    (u v : ℝ) :
    IntervalIntegrable ((Ico ((a : ℝ)*L) T).indicator
      (Overlap.weight T m ((a : ℝ)*L) i j)) volume u v := by
  have h : IntegrableOn (fun y : ℝ => Real.exp (-y)) (uIcc u v) :=
    (Real.continuous_exp.comp continuous_neg).integrableOn_Icc
  exact ((h.indicator (Overlap.measurable_cell T m ((a : ℝ)*L) i j)).indicator
    measurableSet_Ico).intervalIntegrable

/-- Summing the complete finite shift family gives exactly the canonical
mesh coefficient. Ambient integer shifts below zero or above M cannot
contribute when T>0; the high and low slots are written using their
nonnegative exponents on [1, exp(T)). -/
theorem sum_discount_baseWidth (T L : ℝ) (m a M : ℕ) (i j : Fin (m+1))
    (hL : 0 ≤ L) (hT : T ≤ (M : ℝ)*L) :
    ∑ s ∈ Finset.range M, Real.exp (-(s : ℝ)*L) * baseWidth T L m a s i j =
      Overlap.q T m ((a : ℝ)*L) i j := by
  let f := (Ico ((a : ℝ)*L) T).indicator (Overlap.weight T m ((a : ℝ)*L) i j)
  simp_rw [discount_baseWidth T L m a _ i j hL]
  change (∑ s ∈ Finset.range M, ∫ y in shifted L s, f y) = _
  have hband (s : ℕ) : (s : ℝ)*L ≤ ((s+1 : ℕ) : ℝ)*L := by
    push_cast
    nlinarith
  simp_rw [shifted, setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume)),
    ← intervalIntegral.integral_of_le (hband _)]
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a := fun s : ℕ => (s : ℝ)*L)
    (fun k _ => weighted_intervalIntegrable T L m a i j _ _),
    Nat.cast_zero, zero_mul, intervalIntegral.integral_of_le (mul_nonneg (Nat.cast_nonneg _) hL),
    ← setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume)), Overlap.q,
    setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr
      (Ico_subset_Ico (mul_nonneg (Nat.cast_nonneg _) hL) hT)]

theorem pre_low_slot_empty (T L : ℝ) (m a s : ℕ) (i j : Fin (m+1))
    (hL : 0 ≤ L) (ha : s < a) :
    baseWidth T L m a s i j = 0 := by
  have h : baseSet T L m a s i j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxs : x < L := hx.1.2
    have hxa : (a : ℝ)*L ≤ x + (s : ℝ)*L := hx.2.1.1
    have hsa : ((s : ℝ)+1)*L ≤ (a : ℝ)*L := by
      apply mul_le_mul_of_nonneg_right _ hL
      exact_mod_cast Nat.succ_le_of_lt ha
    nlinarith
  rw [baseWidth, h, setIntegral_empty]

/-- Choose a finite upper bound on the high exponent. -/
theorem shiftCutoff_covers (T L : ℝ) (hL : 0 < L) :
    T ≤ ((⌈T/L⌉₊ : ℕ) : ℝ)*L := (div_le_iff₀ hL).1 (Nat.le_ceil _)

/-- Equal frequencies occupy the same original cell. This is the
width of each diagonal p-band term after unfolding. -/
theorem sum_discount_diagonal (T L : ℝ) (m M : ℕ) (i : Fin (m+1)) (hL : 0 ≤ L)
    (hT : T ≤ (M : ℝ)*L) :
    ∑ s ∈ Finset.range M, Real.exp (-(s : ℝ)*L) * baseWidth T L m 0 s i i =
      Overlap.w T m i := by
  simpa [Overlap.w] using sum_discount_baseWidth T L m 0 M i i hL hT

/-- The actual ASH measure on the positive frequency variable is du/u².
This substitution proves that the logarithmic base-band density is e⁻ˣ. -/
theorem reciprocalMeasure_exp (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ u in Real.exp '' s, f (Real.log u) / u ^ 2) =
      ∫ x in s, Real.exp (-x) * f x := by
  rw [integral_image_eq_integral_abs_deriv_smul hs
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  apply setIntegral_congr_fun hs
  intro x _
  simp only [abs_of_pos (Real.exp_pos x), smul_eq_mul, Real.log_exp, Real.exp_neg]
  field_simp

theorem exp_image_Ico (a b : ℝ) :
    Real.exp '' Ico a b = Ico (Real.exp a) (Real.exp b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Real.exp_le_exp.mpr hy.1, Real.exp_lt_exp.mpr hy.2⟩
  · intro hx
    have hxpos : 0 < x := (Real.exp_pos a).trans_le hx.1
    refine ⟨Real.log x, ⟨?_, ?_⟩, Real.exp_log hxpos⟩
    · exact Real.exp_le_exp.mp (by simpa only [Real.exp_log hxpos] using hx.1)
    · exact Real.exp_lt_exp.mp (by simpa only [Real.exp_log hxpos] using hx.2)

/-- The positive-frequency base band from ASH is exactly [1,p). -/
theorem reciprocalMeasure_baseBand (p : ℝ) (hp : 0 < p) (f : ℝ → ℝ) :
    (∫ u in Ico 1 p, f (Real.log u) / u ^ 2) =
      ∫ x in Ico 0 (Real.log p), Real.exp (-x) * f x := by
  simpa only [exp_image_Ico, Real.exp_zero, Real.exp_log hp] using
    reciprocalMeasure_exp (Ico 0 (Real.log p)) measurableSet_Ico f

theorem baseWidth_zero_off_diagonal (T L : ℝ) (m s : ℕ) {i j : Fin (m+1)}
    (hij : i ≠ j) : baseWidth T L m 0 s i j = 0 := by
  have hempty : baseSet T L m 0 s i j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := hx.2.2
    simp only [Overlap.cell, mem_ofPred_eq, Nat.cast_zero, zero_mul, sub_zero] at h
    exact hij (h.1.symm.trans h.2)
  rw [baseWidth, hempty, setIntegral_empty]

/-- The exponents with no overlap give zero contacts. -/
theorem q_zero_of_le (T : ℝ) (m : ℕ) {x : ℝ} (hx : T ≤ x) (i j : Fin (m+1)) :
    Overlap.q T m x i j = 0 := by rw [Overlap.q, Ico_eq_empty (not_lt.mpr hx), setIntegral_empty]

end ArtinSpectralHeight.ASHBand
