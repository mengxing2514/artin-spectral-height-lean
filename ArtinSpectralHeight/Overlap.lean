import ArtinSpectralHeight.Interface
import ArtinSpectralHeight.Frobenius
import ArtinSpectralHeight.Mesh
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# From step contacts to the triangular Artin sum

Here u = exp y and x = a log p. The pushforward of dR(u) is exp(-y) dy.
For fixed T we use the entire finite set of possible prime-power contacts.
Both endpoints are handled by the literal overlap [x,T), including when
x ≥ T. No convergence of a varying prime sum or interchange of T with
the mesh limit is needed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace ArtinSpectralHeight.Overlap

open Frobenius Mesh

def grid (T : ℝ) (m : ℕ) (i : Fin (m+1)) : ℝ :=
  (i.val : ℝ) * (T / (m + 1 : ℝ))

def z (T ω : ℝ) (m : ℕ) (i : Fin (m+1)) : ℂ :=
  (Real.exp (grid T m i / 2) : ℂ) * phase ω (grid T m i)

def b (T B : ℝ) (m : ℕ) (i : Fin (m+1)) : ℝ :=
  B * Real.exp (grid T m i / 2)

theorem envelope {r B : ℝ} (hr : r < B) (T ω : ℝ) (m : ℕ) (i : Fin (m+1)) :
    r * ‖z T ω m i‖ < b T B m i := by
  rw [z, b, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_lt_mul_of_pos_right hr (Real.exp_pos _)

def cell (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) : Set ℝ :=
  {y | idx T m y = i ∧ idx T m (y-x) = j}

theorem measurable_cell (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) :
    MeasurableSet (cell T m x i j) :=
  ((measurable_idx T m) (measurableSet_singleton i)).inter
    (((measurable_idx T m).comp (measurable_id.sub_const x)) (measurableSet_singleton j))

def weight (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) : ℝ → ℝ :=
  (cell T m x i j).indicator fun y => Real.exp (-y)

/-- Pairwise contact mass after the change of variables to logarithmic height. -/
def q (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) : ℝ :=
  ∫ y in Ico x T, weight T m x i j y

def w (T : ℝ) (m : ℕ) (i : Fin (m+1)) : ℝ := q T m 0 i i

theorem weight_nonneg (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) (y : ℝ) :
    0 ≤ weight T m x i j y := by
  unfold weight
  exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y

theorem q_nonneg (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) :
    0 ≤ q T m x i j := integral_nonneg (weight_nonneg T m x i j)

theorem w_nonneg (T : ℝ) (m : ℕ) (i : Fin (m+1)) : 0 ≤ w T m i :=
  q_nonneg T m 0 i i

theorem weight_integrable (T : ℝ) (m : ℕ) (x : ℝ) (i j : Fin (m+1)) :
    Integrable (weight T m x i j) (volume.restrict (Ico x T)) := by
  have he : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ico x T) :=
    (Real.continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Ico_subset_Icc_self
  exact Integrable.indicator he (measurable_cell T m x i j)

theorem q_zero_off_diagonal (T : ℝ) (m : ℕ) {i j : Fin (m + 1)} (h : j ≠ i) :
    q T m 0 i j = 0 := by
  have hempty : cell T m 0 i j = ∅ := by
    ext y
    simp only [cell, mem_ofPred_eq, sub_zero, notMem_empty, iff_false]
    exact fun hy => h (hy.2.symm.trans hy.1)
  simp [q, weight, hempty]

theorem mass_from_kernel (T : ℝ) (m : ℕ) (u : Fin (m+1) → ℂ) :
    mass (w T m) u = (kernel (q T m 0) u).re := by
  simp only [kernel, Complex.re_sum, Complex.re_ofReal_mul, mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    rw [q_zero_off_diagonal T m hji, zero_mul]
  · simp

theorem collapse (T : ℝ) (m : ℕ) (x y : ℝ) (u : Fin (m+1) → ℂ) :
    (∑ i, ∑ j, (weight T m x i j y : ℂ) * (u i * conj (u j))) =
      (Real.exp (-y) : ℂ) * (u (idx T m y) * conj (u (idx T m (y-x)))) := by
  rw [Finset.sum_eq_single (idx T m y)]
  · rw [Finset.sum_eq_single (idx T m (y-x))]
    · have hy : y ∈ cell T m x (idx T m y) (idx T m (y-x)) := ⟨rfl, rfl⟩
      rw [weight, indicator_of_mem hy]
    · intro j _ hj
      have hy : y ∉ cell T m x (idx T m y) j := fun h => hj h.2.symm
      simp [weight, hy]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have hy : y ∉ cell T m x i j := fun h => hi h.1.symm
    simp [weight, hy]
  · simp

theorem kernel_integral (T : ℝ) (m : ℕ) (x : ℝ) (u : Fin (m+1) → ℂ) :
    kernel (q T m x) u =
      ∫ y in Ico x T, (Real.exp (-y) : ℂ) * (u (idx T m y) * conj (u (idx T m (y-x)))) := by
  let f := fun (i j : Fin (m+1)) (y : ℝ) =>
    (weight T m x i j y : ℂ) * (u i * conj (u j))
  have hi (i j : Fin (m+1)) : Integrable (f i j) (volume.restrict (Ico x T)) :=
    (weight_integrable T m x i j).ofReal.mul_const _
  have h (y : ℝ) : (Real.exp (-y) : ℂ) * (u (idx T m y) * conj (u (idx T m (y-x)))) =
      ∑ i, ∑ j, f i j y := (collapse T m x y u).symm
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [f, integral_mul_const, integral_complex_ofReal, q]

theorem overlap_mem {T x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Ico x T) :
    y ∈ Ico 0 T ∧ y - x ∈ Ico 0 T :=
  ⟨⟨hx.trans hy.1, hy.2⟩, ⟨sub_nonneg.mpr hy.1, (sub_le_self y hx).trans_lt hy.2⟩⟩

theorem profile_factor {T : ℝ} (hT : 0 < T) (ω : ℝ) (m : ℕ) {y : ℝ} (hy : y ∈ Ico 0 T) :
    F T ω (sample T m) y = (Real.exp (-y / 2) : ℂ) * z T ω m (idx T m y) := by
  rw [F, indicator_of_mem hy, sample_eq hT m hy, z, grid, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 3
  ring

theorem overlap_factor {T : ℝ} (hT : 0 < T) (ω : ℝ) (m : ℕ) {x : ℝ}
    (hx : 0 ≤ x) {y : ℝ} (hy : y ∈ Ico x T) :
    (Real.exp (-y) : ℂ) * (z T ω m (idx T m y) * conj (z T ω m (idx T m (y-x)))) =
    (Real.exp (-x / 2) : ℂ) * (F T ω (sample T m) y * conj (F T ω (sample T m) (y-x))) := by
  obtain ⟨hy₀, hy₁⟩ := overlap_mem hx hy
  rw [profile_factor hT ω m hy₀, profile_factor hT ω m hy₁, map_mul, Complex.conj_ofReal]
  have he : (Real.exp (-y) : ℂ) = (Real.exp (-x / 2) : ℂ) *
      (Real.exp (-y / 2) : ℂ) * (Real.exp (-(y-x) / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  ring

/-- The exponential weight on the two translated samples leaves the
factor exp(-x/2), independent of the mesh. -/
theorem kernel_eq_corr {T : ℝ} (hT : 0 < T) (ω : ℝ) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    kernel (q T m x) (z T ω m) =
      (Real.exp (-x / 2) : ℂ) * corr (F T ω (sample T m)) x := by
  rw [kernel_integral, corr, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ico x T) (f := fun y => F T ω (sample T m) y * conj (F T ω (sample T m) (y-x))) ?_,
    ← integral_const_mul]
  · exact setIntegral_congr_fun measurableSet_Ico fun _ hy => overlap_factor hT ω m hx hy
  · intro y hy
    by_cases hy₀ : y ∈ Ico 0 T
    · have hy₁ : y-x ∉ Ico 0 T := fun h => hy ⟨sub_nonneg.mp h.1, hy₀.2⟩
      simp [F_eq_zero_of_notMem T ω _ hy₁]
    · simp [F_eq_zero_of_notMem T ω _ hy₀]

theorem phase_sub (ω x y : ℝ) : phase ω y * conj (phase ω (y-x)) = phase ω x := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_neg, map_sub, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_sub]
  congr 1
  ring

def limitingKernel (ω T x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I)) *
    (max (T - x) 0 : ℝ)

theorem limitingKernel_eq (ω T x : ℝ) :
    limitingKernel ω T x = (Real.exp (-x / 2) : ℂ) * ((max (T - x) 0 : ℝ) • phase ω x) := by
  rw [limitingKernel, Complex.real_smul, phase, Complex.ofReal_exp, mul_left_comm
    (Complex.exp _) ((max (T-x) 0 : ℝ) : ℂ), ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-- Dominated convergence on the true overlap: outside it at least one
sample is zero, and inside it both normalized factors have norm at most 1. -/
theorem tendsto_kernel {T : ℝ} (hT : 0 < T) (ω : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m => kernel (q T m x) (z T ω m)) atTop (𝓝 (limitingKernel ω T x)) := by
  let U := fun m => F T ω (sample T m)
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico x T) := integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hlim : Tendsto
      (fun m => ∫ y in Ico x T, U m y * conj (U m (y-x)))
      atTop (𝓝 (∫ _y in Ico x T, phase ω x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ hi ?_ ?_
    · intro m
      have hm : Measurable (U m) := measurable_F T ω (measurable_sample T m)
      exact (hm.mul (Complex.continuous_conj.measurable.comp
        (hm.comp (measurable_id.sub_const x)))).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_mul_of_nonneg_right (norm_F_le_one hT ω m y) (norm_nonneg _)).trans
        (by rw [one_mul]; exact norm_F_le_one hT ω m (y-x))
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      obtain ⟨h₁,h₂⟩ := overlap_mem hx hy
      have h := (tendsto_F hT ω y).mul
        ((Complex.continuous_conj.tendsto _).comp (tendsto_F hT ω (y-x)))
      simp only [ideal, indicator_of_mem h₁, indicator_of_mem h₂, phase_sub,
        Function.comp_apply] at h
      exact h
  rw [setIntegral_const, Real.volume_real_Ico] at hlim
  rw [limitingKernel_eq]
  have hc : ∀ m : ℕ, kernel (q T m x) (z T ω m) =
      (Real.exp (-x / 2) : ℂ) * (∫ y in Ico x T, U m y * conj (U m (y-x))) := by
    intro m
    rw [kernel_integral, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ico fun _ hy => overlap_factor hT ω m hx hy
  simp_rw [hc]
  exact hlim.const_mul _

theorem tendsto_mass {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    Tendsto (fun m => mass (w T m) (z T ω m)) atTop (𝓝 T) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_kernel hT ω (le_refl 0))
  simpa [mass_from_kernel, Function.comp_def, limitingKernel, max_eq_left hT.le] using h

variable {G ι : Type} [Fintype G]

theorem tendsto_primeSum {T : ℝ} (hT : 0 < T) (ω : ℝ)
    (χ : G → ℂ) (σ : ι → G → ℝ) (l shift : ι → ℝ) (s : Finset ι)
    (hx : ∀ a ∈ s, 0 ≤ shift a) :
    Tendsto (fun m => primeSum χ σ l s (fun a => q T m (shift a)) (z T ω m))
      atTop (𝓝 (triangularWindow s shift (fun a => (l a : ℂ) * coeff χ (σ a)) ω T)) := by
  simp only [triangularWindow, primeSum, Complex.re_sum]
  refine tendsto_finsetSum _ fun a ha => ?_
  have h := (Complex.continuous_re.tendsto _).comp
    ((tendsto_kernel hT ω (hx a ha)).const_mul (coeff χ (σ a)))
  simpa only [Function.comp_def, limitingKernel, mul_assoc, Complex.re_ofReal_mul] using
    h.const_mul (l a)

end ArtinSpectralHeight.Overlap
