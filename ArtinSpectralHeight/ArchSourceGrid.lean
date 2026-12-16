import ArtinSpectralHeight.ArchDilation

/-!
# Original frequency bands in the ASH formulation

The frequency variable of ASH is u, not the logarithmic y used by
the Artin window. This file verifies that the common-grid intervals
in u have disjoint interiors, cover [1, exp T), and have reciprocal
coordinates exactly as in the source. It also checks the literal
du/u² contact weight, with the higher frequency u matched to u/exp x.
-/

noncomputable section
open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

variable {T x : ℝ} {m : ℕ}

def sourceBand (T : ℝ) (m : ℕ) (i : Cells m) : Set ℝ :=
  Ico (Real.exp (Overlap.grid T m i)) (Real.exp (topGrid T m i))

def sourceOverlap (T : ℝ) (m : ℕ) (x : ℝ) (i j : Cells m) : Set ℝ :=
  sourceBand T m i ∩ ((fun u : ℝ => u / Real.exp x) ⁻¹' sourceBand T m j)

theorem sourceBand_mem (i : Cells m) (y : ℝ) :
    Real.exp y ∈ sourceBand T m i ↔ y ∈ Ico (Overlap.grid T m i) (topGrid T m i) := by
  simp only [sourceBand, mem_Ico, Real.exp_le_exp, Real.exp_lt_exp]

theorem sourceBand_support (hT : 0 < T) (i : Cells m) :
    sourceBand T m i ⊆ Ico 1 (Real.exp T) := by
  have hg := grid_bounds hT i
  intro u hu
  exact ⟨(Real.one_le_exp_iff.mpr hg.1).trans hu.1,
    hu.2.trans_le (Real.exp_le_exp.mpr hg.2.2)⟩

theorem sourceBand_existsUnique (hT : 0 < T) {u : ℝ} (hu : u ∈ Ico 1 (Real.exp T)) :
    ∃! i : Cells m, u ∈ sourceBand T m i := by
  have hp : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hy : Real.log u ∈ Ico 0 T :=
    ⟨Real.log_nonneg hu.1, (Real.log_lt_iff_lt_exp hp).mpr hu.2⟩
  refine ⟨Mesh.idx T m (Real.log u), ?_, ?_⟩
  · have hm : Real.exp (Real.log u) ∈ sourceBand T m (Mesh.idx T m (Real.log u)) :=
      (sourceBand_mem _ _).mpr ((idx_iff hT _ hy).mp rfl)
    simpa only [Real.exp_log hp] using hm
  · intro j hj
    rw [← Real.exp_log hp, sourceBand_mem] at hj
    exact ((idx_iff hT j hy).mpr hj).symm

theorem reciprocal_image (i : Cells m) :
    Inv.inv '' sourceBand T m i = box T m i := by
  rw [sourceBand, box, small, big, Real.exp_neg, Real.exp_neg]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hpos := (Real.exp_pos _).trans_le hu.1
    exact ⟨(inv_lt_inv₀ (Real.exp_pos _) hpos).mpr hu.2,
      (inv_le_inv₀ hpos (Real.exp_pos _)).mpr hu.1⟩
  · intro hz
    have hp := (inv_pos.mpr (Real.exp_pos _)).trans hz.1
    refine ⟨z⁻¹, ⟨?_, ?_⟩, inv_inv z⟩
    · exact (le_inv_comm₀ (Real.exp_pos _) hp).mpr hz.2
    · exact (inv_lt_comm₀ hp (Real.exp_pos _)).mpr hz.1

theorem sourceOverlap_image (hT : 0 < T) (hx : 0 ≤ x) (i j : Cells m) :
    Real.exp '' (Ico x T ∩ Overlap.cell T m x i j) = sourceOverlap T m x i j := by
  rw [cell_inter hT hx, Real.image_exp_Ico]
  have he (y : ℝ) : Real.exp (y + x) = Real.exp y * Real.exp x := Real.exp_add y x
  have hAnti : Monotone Real.exp := Real.exp_monotone
  simp only [hAnti.map_max, hAnti.map_min, he]
  ext u
  unfold sourceOverlap sourceBand
  simp only [mem_Ico, mem_inter_iff, mem_preimage, max_le_iff, lt_min_iff,
    le_div_iff₀ (Real.exp_pos x), div_lt_iff₀ (Real.exp_pos x)]
  tauto

private theorem weightedExp (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ u in Real.exp '' S, 1 / u^2) = ∫ y in S, Real.exp (-y) := by
  have h := integral_image_eq_integral_abs_deriv_smul hS
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    Real.exp_injective.injOn (fun u : ℝ => 1 / u^2)
  rw [h]
  apply setIntegral_congr_fun hS
  intro y _
  change |Real.exp y| • (1 / Real.exp y ^ 2) = Real.exp (-y)
  rw [abs_of_pos (Real.exp_pos y), smul_eq_mul, Real.exp_neg]
  field_simp

/-- This is the source coefficient for the finite-place contact.
The formula is valid also at x=0 and when the bands do not meet. -/
theorem sourceOverlap_mass (hT : 0 < T) (hx : 0 ≤ x) (i j : Cells m) :
    (∫ u in sourceOverlap T m x i j, 1 / u^2) = Overlap.q T m x i j := by
  rw [← sourceOverlap_image hT hx, weightedExp
    _ (measurableSet_Ico.inter (Overlap.measurable_cell _ _ _ _ _)),
    Overlap.q, Overlap.weight, setIntegral_indicator (Overlap.measurable_cell _ _ _ _ _)]

/-- ASH's dR width, including the precise logarithmic mesh scale. -/
theorem sourceBand_mass (hT : 0 < T) (i : Cells m) :
    (∫ u in sourceBand T m i, 1 / u^2) = Overlap.w T m i := by
  have he : sourceOverlap T m 0 i i = sourceBand T m i := by simp [sourceOverlap]
  rw [← he, sourceOverlap_mass hT le_rfl, Overlap.w]

theorem sourceBand_width (hT : 0 < T) (i : Cells m) :
    (∫ u in sourceBand T m i, 1 / u^2) = big T m i - small T m i := by
  rw [sourceBand_mass hT, Overlap.w, q_eq_width hT le_rfl, neg_zero, Real.exp_zero, width]
  simp only [one_mul, min_self, max_self]
  rw [max_eq_left]
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (grid_bounds hT i).2.1.le))

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.sourceOverlap_mass
#print axioms ArtinSpectralHeight.Archimedean.sourceBand_width
#print axioms ArtinSpectralHeight.Archimedean.sourceBand_existsUnique
