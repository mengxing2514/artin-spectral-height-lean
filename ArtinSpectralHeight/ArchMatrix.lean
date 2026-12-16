import ArtinSpectralHeight.ArchIntegral
import ArtinSpectralHeight.Overlap

/-!
# Reciprocal kernels on the actual mesh

For ASH (10.4) use the following equivalent integral presentation of the
entries (same-label part: ASH, p. 180, and the reciprocal-coordinate
calculation in the paper, §4). On logarithmic cells
`[i*T/(m+1),(i+1)*T/(m+1))` set `z = exp(-y)`, `z' = exp(x) z`.
Then `z < z'` means `x > 0`, and the measure `dz dz'/(z' ∓ z)`
becomes `exp(-y) dy dx/(1 ∓ exp(-x))`. The cells are read by
`Mesh.idx`; the inner integral is exactly the same `Overlap.q` that
enters the finite-place contacts. Each pair is oriented by *frequency*,
not by label. Thus the embedding-average reflection matrix has all row
and column sums one, and no additional factor 1/2 for the ordering.

The diagonal is the regularized same-cell integral:
`(exp(-x) w_i - q_ii(x))/(1 - exp(-x))`. Its evaluation as an entropy
is not required. These identities are entrywise data of the input, not
inequalities about the character, the frequency ω, or a mesh limit.
-/

noncomputable section

open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

abbrev Cells (m : ℕ) := Fin (m + 1)

def amp (T : ℝ) (m : ℕ) (i : Cells m) : ℝ := Real.exp (Overlap.grid T m i / 2)

def coeff (T : ℝ) (m : ℕ) (φ : ℝ → ℝ → ℝ) (i j : Cells m) : ℝ :=
  amp T m i * amp T m j * φ (Overlap.grid T m i) (Overlap.grid T m j)

def regularized (T : ℝ) (m : ℕ) (i j : Cells m) (x : ℝ) : ℝ :=
  (Real.exp (-x) * Overlap.q T m 0 i j - Overlap.q T m x i j) / (1 - Real.exp (-x))

def reflected (T : ℝ) (m : ℕ) (i j : Cells m) (x : ℝ) : ℝ :=
  Overlap.q T m x i j / (1 + Real.exp (-x))

def entry (T a : ℝ) (m : ℕ) (i j : Cells m) : ℝ :=
  -a * Overlap.q T m 0 i j + ∫ x in Ioi 0, regularized T m i j x

def entryR (T : ℝ) (m : ℕ) (i j : Cells m) : ℝ :=
  ∫ x in Ioi 0, reflected T m i j x

variable {m : ℕ} {T x : ℝ}

/-- Reassemble a generic matrix coefficient on every pair of cells. -/
theorem q_integral (T : ℝ) (m : ℕ) (x : ℝ) (u : Cells m → Cells m → ℝ) :
    (∑ i, ∑ j, Overlap.q T m x i j * u i j) =
      ∫ y in Ico x T, Real.exp (-y) * u (Mesh.idx T m y) (Mesh.idx T m (y-x)) := by
  let f := fun (i j : Cells m) (y : ℝ) => Overlap.weight T m x i j y * u i j
  have hi (i j : Cells m) : Integrable (f i j) (volume.restrict (Ico x T)) :=
    (Overlap.weight_integrable T m x i j).mul_const _
  have h (y : ℝ) : Real.exp (-y) * u (Mesh.idx T m y) (Mesh.idx T m (y-x)) =
      ∑ i, ∑ j, f i j y := by
    symm
    rw [Finset.sum_eq_single (Mesh.idx T m y)]
    · rw [Finset.sum_eq_single (Mesh.idx T m (y-x))]
      · have hy : y ∈ Overlap.cell T m x (Mesh.idx T m y) (Mesh.idx T m (y-x)) := ⟨rfl, rfl⟩
        simp only [f, Overlap.weight, indicator_of_mem hy]
      · intro j _ hj
        have hy : y ∉ Overlap.cell T m x (Mesh.idx T m y) j := fun h => hj h.2.symm
        simp [f, Overlap.weight, hy]
      · simp
    · intro i _ hei
      refine Finset.sum_eq_zero fun j _ => ?_
      have hy : y ∉ Overlap.cell T m x i j := fun h => hei h.1.symm
      simp [f, Overlap.weight, hy]
    · simp
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [f, integral_mul_const, Overlap.q]

theorem q_coeff (hT : 0 < T) (m : ℕ) (hx : 0 ≤ x) (φ : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, Overlap.q T m x i j * coeff T m φ i j) =
      Real.exp (-x / 2) * overlap (Mesh.sample T m) T φ x := by
  rw [q_integral, overlap]
  split
  · rename_i h
    rw [intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico (fun y hy => ?_)
    obtain ⟨hy₀,hy₁⟩ := Overlap.overlap_mem hx hy
    rw [coeff, amp, amp, weight, weight, Mesh.sample_eq hT m hy₀, Mesh.sample_eq hT m hy₁]
    unfold Overlap.grid
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← mul_assoc, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  · rename_i h
    simp [Ico_eq_empty_of_le (le_of_not_ge h)]

theorem q_coeff_zero (hT : 0 < T) (m : ℕ) (φ : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, Overlap.q T m 0 i j * coeff T m φ i j) =
      overlap (Mesh.sample T m) T φ 0 := by
  simpa using q_coeff hT m le_rfl φ

theorem regularized_sum (hT : 0 < T) (m : ℕ) (hx : 0 ≤ x) (φ : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, regularized T m i j x * coeff T m φ i j) =
      density (Mesh.sample T m) T φ x := by
  rw [density, ← q_coeff_zero hT m φ, ← q_coeff hT m hx φ]
  simp only [regularized, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem reflected_sum (hT : 0 < T) (m : ℕ) (hx : 0 ≤ x) :
    (∑ i, ∑ j, reflected T m i j x * (amp T m i * amp T m j)) =
      reflDensity (Mesh.sample T m) T x := by
  have h := q_coeff hT m hx (fun _ _ => 1)
  simp only [coeff, mul_one] at h
  simp only [reflected, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h, reflDensity]
  have he : Real.exp (-x / 2) * (Real.exp (x / 2) + Real.exp (-x / 2)) =
      1 + Real.exp (-x) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, show -x / 2 + x / 2 = 0 by ring,
      show -x / 2 + -x / 2 = -x by ring, Real.exp_zero]
  rw [← he, mul_div_mul_left _ _ (Real.exp_pos _).ne']

variable {G : Type} [Fintype G]

/-- The entrywise ASH input. The matrix `R` is the embedding average of
the permutation matrices for complex conjugation. We use only its two
marginals. Each same-label entry is oriented as in the module header. -/
structure Reciprocal (T a : ℝ) (m : ℕ) (d : Signed.ArchData G (Cells m)) : Prop where
  diagonal : ∀ i, d.diag i = entry T a m i i
  self_zero : ∀ i, d.same i i = 0
  distinct : ∀ i j, i ≠ j → d.same i j = -entry T a m i j
  reflection : ∃ R : G → G → ℝ, (∀ g, ∑ h, R g h = 1) ∧ (∀ h, ∑ g, R g h = 1) ∧
    ∀ g i h j, d.reflection g i h j = R g h * entryR T m i j

theorem Reciprocal.same_nonneg {a : ℝ} {d : Signed.ArchData G (Cells m)}
    (hd : Reciprocal T a m d) (i j : Cells m) : 0 ≤ d.same i j := by
  by_cases h : i = j
  · subst j; rw [hd.self_zero]
  rw [hd.distinct _ _ h, entry, Overlap.q_zero_off_diagonal T m (Ne.symm h), mul_zero,
    zero_add, ← integral_neg]
  refine setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_)
  rw [regularized, Overlap.q_zero_off_diagonal T m (Ne.symm h), mul_zero, zero_sub, neg_div,
    neg_neg]
  exact div_nonneg (Overlap.q_nonneg _ _ _ _ _)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx))))

end ArtinSpectralHeight.Archimedean
