import ArtinSpectralHeight.ArchMatrix

/-!
# Absolute integrability of the *individual* ASH entries

The moving overlap q is the length of the intersection of a reciprocal
interval and a scaled reciprocal interval. We prove this formula directly
for the same q used in the finite-place computation. It removes any need
for an external integrability or exchange-of-sums assumption.
-/

noncomputable section
open MeasureTheory Set
namespace ArtinSpectralHeight.Archimedean

variable {T x : ℝ} {m : ℕ}

def topGrid (T : ℝ) (m : ℕ) (i : Cells m) : ℝ := ((i.val : ℝ) + 1) * (T / (m + 1 : ℝ))

theorem grid_bounds (hT : 0 < T) (i : Cells m) :
    0 ≤ Overlap.grid T m i ∧ Overlap.grid T m i < topGrid T m i ∧ topGrid T m i ≤ T := by
  have hh : 0 < T / (m+1 : ℝ) := by positivity
  unfold Overlap.grid topGrid
  refine ⟨by positivity, mul_lt_mul_of_pos_right (by linarith) hh, ?_⟩
  have hi : (i.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast i.isLt
  exact (mul_le_mul_of_nonneg_right hi hh.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : (m:ℝ) + 1 ≠ 0))

theorem idx_iff (hT : 0 < T) (i : Cells m) {y : ℝ} (hy : y ∈ Ico 0 T) :
    Mesh.idx T m y = i ↔ y ∈ Ico (Overlap.grid T m i) (topGrid T m i) := by
  have hh : 0 < T / (m+1 : ℝ) := by positivity
  have hidx : (Mesh.idx T m y).val = ⌊y/(T/(m+1:ℝ))⌋₊ := by
    have hu := Mesh.sample_eq hT m hy
    unfold Mesh.sample at hu
    exact Nat.cast_injective (mul_right_cancel₀ hh.ne' hu.symm)
  rw [Fin.ext_iff, hidx, Nat.floor_eq_iff (div_nonneg hy.1 hh.le), le_div_iff₀ hh,
    div_lt_iff₀ hh]
  rfl

theorem cell_inter (hT : 0 < T) (hx : 0 ≤ x) (i j : Cells m) :
    Ico x T ∩ Overlap.cell T m x i j =
    Ico (max (Overlap.grid T m i) (Overlap.grid T m j + x))
      (min (topGrid T m i) (topGrid T m j + x)) := by
  ext y
  constructor
  · rintro ⟨hy, hi, hj⟩
    obtain ⟨hy₀,hy₁⟩ := Overlap.overlap_mem hx hy
    have hi' := (idx_iff hT i hy₀).mp hi
    have hj' := (idx_iff hT j hy₁).mp hj
    exact ⟨max_le hi'.1 (le_sub_iff_add_le.mp hj'.1), lt_min hi'.2
      (sub_lt_iff_lt_add.mp hj'.2)⟩
  · intro hy
    obtain ⟨hi,hj⟩ := max_le_iff.mp hy.1
    obtain ⟨hi',hj'⟩ := lt_min_iff.mp hy.2
    have hy₀ : y ∈ Ico x T := ⟨by linarith [(grid_bounds hT j).1],
      hi'.trans_le (grid_bounds hT i).2.2⟩
    obtain ⟨hy₁,hy₂⟩ := Overlap.overlap_mem hx hy₀
    exact ⟨hy₀, (idx_iff hT i hy₁).mpr ⟨hi,hi'⟩,
      (idx_iff hT j hy₂).mpr ⟨le_sub_iff_add_le.mpr hj, sub_lt_iff_lt_add.mpr hj'⟩⟩

theorem exp_interval (u v : ℝ) :
    (∫ y in Ico u v, Real.exp (-y)) = max (Real.exp (-u) - Real.exp (-v)) 0 := by
  by_cases h : u ≤ v
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_neg Real.exp, integral_exp,
      max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]
  · rw [Ico_eq_empty_of_le (le_of_not_ge h), setIntegral_empty,
      max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge h))))]

/-- Larger and smaller endpoints in the reciprocal variable. -/
def big (T : ℝ) (m : ℕ) (i : Cells m) : ℝ := Real.exp (-Overlap.grid T m i)
def small (T : ℝ) (m : ℕ) (i : Cells m) : ℝ := Real.exp (-topGrid T m i)

def width (T : ℝ) (m : ℕ) (i j : Cells m) (s : ℝ) : ℝ :=
  max (min (big T m i) (s * big T m j) - max (small T m i) (s * small T m j)) 0

theorem q_eq_width (hT : 0 < T) (hx : 0 ≤ x) (i j : Cells m) :
    Overlap.q T m x i j = width T m i j (Real.exp (-x)) := by
  rw [Overlap.q, Overlap.weight, setIntegral_indicator (Overlap.measurable_cell _ _ _ _ _),
    cell_inter hT hx, exp_interval]
  unfold width big small
  have hneg : Antitone (fun y : ℝ => Real.exp (-y)) :=
    fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg h)
  rw [hneg.map_max, hneg.map_min]
  simp only [neg_add_rev, Real.exp_add]

theorem width_continuous (T : ℝ) (i j : Cells m) : Continuous (width T m i j) := by
  unfold width
  fun_prop

theorem width_shift (T : ℝ) (i j : Cells m) {s : ℝ} (hs : s ≤ 1) :
    |width T m i j 1 - width T m i j s| ≤ (1 - s) * (big T m j + small T m j) := by
  have hb : 0 ≤ big T m j := (Real.exp_pos _).le
  have hl : 0 ≤ small T m j := (Real.exp_pos _).le
  have hd := mul_nonneg (sub_nonneg.mpr hs) hb
  have he := mul_nonneg (sub_nonneg.mpr hs) hl
  unfold width
  rw [one_mul, one_mul]
  have hmin : |min (big T m i) (big T m j) - min (big T m i) (s * big T m j)| ≤
      (1-s) * big T m j := by
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have hmax : |max (small T m i) (small T m j) - max (small T m i) (s * small T m j)| ≤
      (1-s) * small T m j := by
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  rw [abs_le] at hmin hmax ⊢
  rw [max_def, max_def (_ - _)]
  split_ifs <;> constructor <;> linarith

theorem measurable_q (hT : 0 < T) (i j : Cells m) :
    AEStronglyMeasurable (fun x => Overlap.q T m x i j) (volume.restrict (Ioi 0)) := by
  have hc : Continuous (fun x => width T m i j (Real.exp (-x))) := by
    exact (width_continuous T i j).comp (Real.continuous_exp.comp continuous_neg)
  apply hc.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (q_eq_width hT (le_of_lt hx) i j).symm

theorem q_after (T : ℝ) (hx : T ≤ x) (i j : Cells m) : Overlap.q T m x i j = 0 := by
  rw [Overlap.q, Ico_eq_empty_of_le hx, setIntegral_empty]

theorem regularized_bound (hT : 0 < T) (hx : 0 < x) (i j : Cells m) :
    |regularized T m i j x| ≤ Overlap.q T m 0 i j + big T m j + small T m j := by
  have hp : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hb := width_shift T i j (s := Real.exp (-x)) (by linarith)
  have hq := q_eq_width hT (x := 0) le_rfl i j
  rw [neg_zero, Real.exp_zero] at hq
  rw [← hq, ← q_eq_width hT hx.le i j, abs_le] at hb
  have hn := mul_nonneg hp.le (Overlap.q_nonneg T m 0 i j)
  rw [regularized, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith

theorem regularized_integrable (hT : 0 < T) (i j : Cells m) :
    IntegrableOn (regularized T m i j) (Ioi 0) := by
  have hm : AEStronglyMeasurable (regularized T m i j) (volume.restrict (Ioi 0)) := by
    have hm0 : Measurable (fun x : ℝ => (Real.exp (-x) * Overlap.q T m 0 i j -
        width T m i j (Real.exp (-x))) / (1 - Real.exp (-x))) := by
      have hw := (width_continuous T i j).measurable
      fun_prop
    apply hm0.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [regularized, q_eq_width hT (le_of_lt hx) i j]
  have h0 : IntegrableOn (regularized T m i j) (Ioc 0 T) := by
    have hc : IntegrableOn (fun _ : ℝ => Overlap.q T m 0 i j + big T m j + small T m j)
        (Ioc 0 T) := integrableOn_const (by simp)
    apply Integrable.mono' hc (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact regularized_bound hT hx.1 i j
  have h1 : IntegrableOn (regularized T m i j) (Ioi T) := by
    have hc : IntegrableOn (fun x : ℝ => Real.exp (-x) * Overlap.q T m 0 i j /
        (1 - Real.exp (-T))) (Ioi T) :=
      ((integrableOn_exp_neg_Ioi T).mul_const _).div_const _
    apply Integrable.mono' hc (hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hT.le) le_rfl))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' := le_of_lt (show T < x from hx)
    have hp : 0 < 1 - Real.exp (-T) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT))
    have hle := sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hx')) 1
    have hn := mul_nonneg (Real.exp_pos (-x)).le (Overlap.q_nonneg T m 0 i j)
    rw [regularized, q_after T hx', sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hn (hp.le.trans hle))]
    exact div_le_div_of_nonneg_left hn hp hle
  rw [← Ioc_union_Ioi_eq_Ioi hT.le]
  exact h0.union h1

theorem reflected_integrable (hT : 0 < T) (i j : Cells m) :
    IntegrableOn (reflected T m i j) (Ioi 0) := by
  have hm : AEStronglyMeasurable (reflected T m i j) (volume.restrict (Ioi 0)) := by
    have hm0 : Measurable (fun x : ℝ => width T m i j (Real.exp (-x)) /
        (1 + Real.exp (-x))) := by
      have hw := (width_continuous T i j).measurable
      fun_prop
    apply hm0.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [reflected, q_eq_width hT (le_of_lt hx) i j]
  have h0 : IntegrableOn (reflected T m i j) (Ioc 0 T) := by
    have hc : IntegrableOn (fun _ : ℝ => big T m i) (Ioc 0 T) :=
      integrableOn_const (by simp)
    apply Integrable.mono' hc (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hp := Real.exp_pos (-x)
    have hq : Overlap.q T m x i j ≤ big T m i := by
      rw [q_eq_width hT hx.1.le, width]
      apply max_le _ (Real.exp_pos _).le
      exact (sub_le_self _ ((Real.exp_pos _).le.trans (le_max_left (small T m i) _))).trans
        (min_le_left _ _)
    rw [reflected, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (Overlap.q_nonneg _ _ _ _ _) (by positivity))]
    exact (div_le_self (Overlap.q_nonneg _ _ _ _ _) (le_add_of_nonneg_right hp.le)).trans hq
  have h1 : IntegrableOn (reflected T m i j) (Ioi T) := by
    apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [reflected, q_after T (le_of_lt (show T < x from hx))]
  rw [← Ioc_union_Ioi_eq_Ioi hT.le]
  exact h0.union h1

end ArtinSpectralHeight.Archimedean
