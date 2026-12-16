import ArtinSpectralHeight.ArchCells

/-!
# Recombining the reciprocal matrix
-/

noncomputable section
open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

variable {T : ℝ}

theorem entry_sum (hT : 0 < T) (a : ℝ) (m : ℕ) (φ : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, entry T a m i j * coeff T m φ i j) =
      sameCost (Mesh.sample T m) T a φ := by
  have he :
      (∫ x in Ioi 0, density (Mesh.sample T m) T φ x) =
        ∫ x in Ioi 0, ∑ i, ∑ j, regularized T m i j x * coeff T m φ i j := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact (regularized_sum hT m (le_of_lt hx) φ).symm
  have hi (i j : Cells m) : IntegrableOn (fun x => regularized T m i j x * coeff T m φ i j)
      (Ioi 0) := (regularized_integrable hT i j).mul_const _
  rw [sameCost, he, ← q_coeff_zero hT m φ,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [entry, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  ring

theorem entryR_sum (hT : 0 < T) (m : ℕ) :
    (∑ i, ∑ j, entryR T m i j * (amp T m i * amp T m j)) =
      reflCost (Mesh.sample T m) T := by
  have he : reflCost (Mesh.sample T m) T =
      ∫ x in Ioi 0, ∑ i, ∑ j, reflected T m i j x * (amp T m i * amp T m j) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact (reflected_sum hT m (le_of_lt hx)).symm
  have hi (i j : Cells m) : IntegrableOn (fun x => reflected T m i j x * (amp T m i * amp T m j))
      (Ioi 0) := (reflected_integrable hT i j).mul_const _
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [entryR, integral_mul_const]

end ArtinSpectralHeight.Archimedean
