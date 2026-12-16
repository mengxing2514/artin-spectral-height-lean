import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Left endpoint profiles for a logarithmic window

The index `m` means **`m+1`** intervals.  The profile is zero off `[0,T)`;
the left endpoint function itself is continued monotonically on all of ℝ.
This continuation permits telescoping even when the shift exceeds half the
window length.  It does not affect any of the profiles on the window.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace ArtinSpectralHeight.Mesh

def phase (ω t : ℝ) : ℂ :=
  Complex.exp ((-(↑(ω * t) : ℂ)) * Complex.I)

@[simp] theorem norm_phase (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  unfold phase
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase (ω : ℝ) : Continuous (phase ω) := by
  unfold phase
  fun_prop

/-- Scalar logarithmic profile after extracting the character. -/
def F (T ω : ℝ) (τ : ℝ → ℝ) : ℝ → ℂ :=
  (Ico 0 T).indicator fun y : ℝ =>
    (Real.exp ((τ y - y) / 2) : ℂ) * phase ω (τ y)

def ideal (T ω : ℝ) : ℝ → ℂ := (Ico 0 T).indicator (phase ω)

def corr (U : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, U y * conj (U (y - x))

def sample (T : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  (⌊y / (T / (m + 1 : ℝ))⌋₊ : ℝ) * (T / (m + 1 : ℝ))

/-- The index is clamped only to make it total off the window. -/
def idx (T : ℝ) (m : ℕ) (y : ℝ) : Fin (m + 1) :=
  ⟨min ⌊y / (T / (m + 1 : ℝ))⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem measurable_idx (T : ℝ) (m : ℕ) : Measurable (idx T m) := by
  exact (measurable_of_countable (fun n : ℕ =>
    (⟨min n m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)))).comp
    ((Nat.floor_mono (R := ℝ)).measurable.comp (measurable_id.div_const (T / (m + 1 : ℝ))))

theorem sample_eq {T : ℝ} (hT : 0 < T) (m : ℕ) {y : ℝ} (hy : y ∈ Ico 0 T) :
    sample T m y = ((idx T m y).val : ℝ) * (T / (m + 1 : ℝ)) := by
  have hp : 0 < (m + 1 : ℝ) := by positivity
  have hh := div_pos hT hp
  have hlt : ⌊y / (T / (m + 1 : ℝ))⌋₊ < m + 1 := by
    rw [Nat.floor_lt (div_nonneg hy.1 hh.le), Nat.cast_add, Nat.cast_one,
      div_lt_iff₀ hh, mul_div_cancel₀ _ hp.ne']
    exact hy.2
  simp only [sample, idx, min_eq_left (Nat.le_of_lt_succ hlt)]

theorem sample_mono {T : ℝ} (hT : 0 < T) (m : ℕ) : Monotone (sample T m) := by
  intro x y hxy
  have hh : 0 ≤ T / (m + 1 : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right hxy hh))) hh

theorem measurable_sample (T : ℝ) (m : ℕ) : Measurable (sample T m) := by
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    ((Nat.floor_mono (R := ℝ)).measurable.comp (measurable_id.div_const (T / (m + 1 : ℝ))))).mul_const _

theorem sample_nonneg {T : ℝ} (hT : 0 < T) (m : ℕ) (y : ℝ) :
    0 ≤ sample T m y := by
  unfold sample
  positivity

theorem sample_le {T : ℝ} (hT : 0 < T) (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    sample T m y ≤ y := by
  have hh : 0 < T / (m + 1 : ℝ) := by positivity
  exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hy hh.le))

theorem le_sample_add {T : ℝ} (hT : 0 < T) (m : ℕ) (y : ℝ) :
    y ≤ sample T m y + T / (m + 1 : ℝ) := by
  have hh : 0 < T / (m + 1 : ℝ) := by positivity
  have hl := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (y / (T / (m + 1 : ℝ))))
  simpa only [sample, add_mul, one_mul] using hl.le

theorem tendsto_sample {T : ℝ} (hT : 0 < T) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun m : ℕ => sample T m y) atTop (𝓝 y) := by
  have hh : Tendsto (fun m : ℕ => T / (m + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hlo : Tendsto (fun m : ℕ => y - T / (m + 1 : ℝ)) atTop (𝓝 y) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := y)).sub hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun m => sub_le_iff_le_add.mpr (le_sample_add hT m y)) (fun m => sample_le hT m hy)

theorem F_eq_zero_of_notMem (T ω : ℝ) (τ : ℝ → ℝ) {y : ℝ} (hy : y ∉ Ico 0 T) :
    F T ω τ y = 0 := indicator_of_notMem hy _

theorem measurable_F (T ω : ℝ) {τ : ℝ → ℝ} (hτ : Measurable τ) :
    Measurable (F T ω τ) := by
  apply Measurable.indicator _ measurableSet_Ico
  exact ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
    ((hτ.sub measurable_id).div_const 2)).mul ((continuous_phase ω).measurable.comp hτ)

theorem stronglyMeasurable_F (T ω : ℝ) (m : ℕ) :
    StronglyMeasurable (F T ω (sample T m)) :=
  (measurable_F T ω (measurable_sample T m)).stronglyMeasurable

theorem norm_F_le_one {T : ℝ} (hT : 0 < T) (ω : ℝ) (m : ℕ) (y : ℝ) :
    ‖F T ω (sample T m) y‖ ≤ 1 := by
  by_cases hy : y ∈ Ico 0 T
  · rw [F, indicator_of_mem hy, norm_mul, norm_phase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sample_le hT m hy.1)) (by norm_num)
  · simp [F_eq_zero_of_notMem T ω (sample T m) hy]

theorem tendsto_F {T : ℝ} (hT : 0 < T) (ω y : ℝ) :
    Tendsto (fun m : ℕ => F T ω (sample T m) y) atTop (𝓝 (ideal T ω y)) := by
  by_cases hy : y ∈ Ico 0 T
  · simp only [F, ideal, indicator_of_mem hy]
    have hc : Continuous (fun t : ℝ => (Real.exp ((t - y) / 2) : ℂ) * phase ω t) :=
      by unfold phase; fun_prop
    simpa [Function.comp_def] using (hc.tendsto y).comp (tendsto_sample hT hy.1)
  · simp only [F, ideal, indicator_of_notMem hy]
    exact tendsto_const_nhds

end ArtinSpectralHeight.Mesh
