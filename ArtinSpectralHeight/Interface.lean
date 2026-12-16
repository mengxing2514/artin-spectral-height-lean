import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Filter
open scoped Topology

namespace ArtinSpectralHeight

/-- The seam between the arithmetic and analytic parts: the constant may
depend on the frequency, but not on the window length. -/
def OneSidedWindowBound (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ ω : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 0 ≤ T → S ω T ≤ C * (1 + T)

/-- Finite multisets are not needed to name the triangular proof output:
this sum is over any explicit finite cutoff containing all positive terms. -/
def triangularWindow {ι : Type*} (cutoff : Finset ι)
    (shift : ι → ℝ) (amp : ι → ℂ) (ω T : ℝ) : ℝ :=
  (∑ j ∈ cutoff,
      amp j * Complex.exp (-(shift j : ℂ) *
        ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I)) *
        (max (T - shift j) 0 : ℝ)).re

/-- Remove the mesh by taking limits on the two arithmetic terms only.
The archimedean term is bounded uniformly; its convergence is not required. -/
theorem le_after_mesh_limit
    {S K : ℝ} {lhs cond arch : ℕ → ℝ} {a b : ℝ}
    (hl : Tendsto lhs atTop (𝓝 S)) (hc : Tendsto cond atTop (𝓝 K))
    (hbound : ∀ᶠ m in atTop, lhs m ≤ cond m + arch m)
    (harch : ∀ᶠ m in atTop, arch m ≤ a + b) :
    S ≤ K + (a + b) := by
  apply le_of_tendsto_of_tendsto hl (hc.add tendsto_const_nhds)
  filter_upwards [hbound, harch] with m hm ha
  exact hm.trans (add_le_add_right ha _)

/-- Repackage the normalized geometric estimate and the conductor term
in precisely the form used by the Laplace argument. -/
theorem oneSided_of_affine (S : ℝ → ℝ → ℝ) (k : ℝ)
    (h : ∀ ω : ℝ, ∃ A B : ℝ, ∀ T : ℝ, 0 ≤ T →
       S ω T ≤ k * T + (A + B * T)) :
    OneSidedWindowBound S := by
  intro ω
  obtain ⟨A, B, hω⟩ := h ω
  let C := 1 + |A| + |k + B|
  have hA : A ≤ C := by
    dsimp [C]
    linarith [le_abs_self A, abs_nonneg (k + B)]
  have hB : k + B ≤ C := by
    dsimp [C]
    linarith [le_abs_self (k + B), abs_nonneg A]
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    linarith [abs_nonneg A, abs_nonneg (k + B)]
  · intro T hT
    have hT' := mul_le_mul_of_nonneg_right hB hT
    calc
      S ω T ≤ k * T + (A + B * T) := hω T hT
      _ = A + (k + B) * T := by ring
      _ ≤ C + C * T := add_le_add hA hT'
      _ = C * (1 + T) := by ring

theorem nonnegative_deficit (S : ℝ → ℝ → ℝ)
    (h : OneSidedWindowBound S) (ω : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → 0 ≤ C * (1 + T) - S ω T := by
  obtain ⟨C, hC, hω⟩ := h ω
  exact ⟨C, hC, fun T hT => sub_nonneg.mpr (hω T hT)⟩

end ArtinSpectralHeight
