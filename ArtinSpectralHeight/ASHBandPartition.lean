import ArtinSpectralHeight.ASHBand

/-!
# Finite base-band refinement

The dR integrals of the atoms of any finite measurable common
refinement sum to the corresponding `ASHBand.baseWidth`. This is
the finite integration step needed by (6.17)–(6.19), separate from
the valuation and arithmetic calculations.
-/
noncomputable section
open MeasureTheory Set
open scoped Classical
open Function

namespace ArtinSpectralHeight.ASHBand

structure Partition (L : ℝ) where
  count : ℕ
  cell : Fin count → Set ℝ
  measurable : ∀ k, MeasurableSet (cell k)
  covers : (⋃ k, cell k) = Ico 0 L
  disjoint : Pairwise (Disjoint on cell)

namespace Partition

variable {L : ℝ} (Q : Partition L)

theorem subset (k : Fin Q.count) : Q.cell k ⊆ Ico 0 L := by
  rw [← Q.covers]
  exact subset_iUnion Q.cell k

def width (k : Fin Q.count) : ℝ := ∫ x in Q.cell k, Real.exp (-x)

theorem width_nonneg (k : Fin Q.count) : 0 ≤ Q.width k :=
  integral_nonneg fun x => (Real.exp_pos (-x)).le

/-- Every selected atom contributes its entire base-band mass. -/
theorem sum_width_of_cover (S : Set ℝ) (b : Fin Q.count → Prop)
    (h : ∀ k x, x ∈ Q.cell k → (x ∈ S ↔ b k)) :
    (∑ k, if b k then Q.width k else 0) = ∫ x in (Ico 0 L ∩ S), Real.exp (-x) := by
  let s : Fin Q.count → Set ℝ := fun k => if b k then Q.cell k else ∅
  have he : (⋃ k, s k) = Ico 0 L ∩ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      by_cases hb : b k
      · have hc : x ∈ Q.cell k := by simpa [s, hb] using hk
        exact ⟨Q.subset k hc, (h k x hc).2 hb⟩
      · simp [s, hb] at hk
    · intro hx
      have hbase : x ∈ ⋃ k, Q.cell k := by rw [Q.covers]; exact hx.1
      obtain ⟨k, hk⟩ := mem_iUnion.mp hbase
      have hb := (h k x hk).1 hx.2
      exact mem_iUnion.mpr ⟨k, by simpa [s, hb] using hk⟩
  have hs (k : Fin Q.count) : MeasurableSet (s k) := by
    by_cases hb : b k <;> simp [s, hb, Q.measurable]
  have hd : Pairwise (Disjoint on s) := by
    intro i j hij
    change Disjoint (s i) (s j)
    by_cases hi : b i <;> by_cases hj : b j
    · simpa [s, hi, hj] using Q.disjoint hij
    all_goals simp [s, hi, hj]
  have hf (k : Fin Q.count) : IntegrableOn (fun x : ℝ => Real.exp (-x)) (s k) := by
    have h₀ : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Icc 0 L) :=
      (Real.continuous_exp.comp continuous_neg).integrableOn_Icc
    refine h₀.mono_set ?_
    by_cases hk : b k
    · exact (show s k = Q.cell k by simp [s,hk]) ▸ (Q.subset k).trans Ico_subset_Icc_self
    · simp [s,hk]
  rw [← he, integral_iUnion_fintype hs hd hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hb : b k <;> simp [s, hb, width]

end Partition

/-- On a common p-band refinement, q depends only on the integrated
mass of the high/low mesh cells. This holds for any atom endpoints,
including overlaps with the top edge of the window. -/
theorem sum_width_baseWidth {L : ℝ} (Q : Partition L) (T : ℝ) (m a s : ℕ)
    (i j : Fin (m+1)) (b : Fin Q.count → Prop)
    (h : ∀ k x, x ∈ Q.cell k →
      (x + (s : ℝ)*L ∈ Ico ((a : ℝ)*L) T ∩ Overlap.cell T m ((a : ℝ)*L) i j ↔ b k)) :
    (∑ k, if b k then Q.width k else 0) = baseWidth T L m a s i j := by
  unfold baseWidth baseSet
  refine Q.sum_width_of_cover _ b ?_
  exact h

end ArtinSpectralHeight.ASHBand
