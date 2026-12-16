import ArtinSpectralHeight.Completion
import ArtinSpectralHeight.Landau
import ArtinSpectralHeight.PrimeIndex

noncomputable section

namespace ArtinSpectralHeight

/-- Integration check for the analytic endpoint. The Landau witnesses are
constructed in Landau.lean; the top spectral theorem must supply these
from the actual common triangular window, not take them as assumptions. -/
theorem artin_of_landau_and_classical_induction
    {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (completion : CompletionData L Λ)
    (induced : InductionData L Λ LK ΛK)
    (hL : ∀ i s, MeromorphicNFAt (L i) s)
    (hne : ∀ i, ∃ s, L i s ≠ 0)
    (hLandau : ∀ i, HasLandauExtension (fun s => -logDeriv (L i) s)) :
    ArtinConclusion LK ΛK := by
  apply artin_of_induction induced
  apply rational_of_rightRegular completion hL
  intro i
  exact rightRegular_of_landau (hL i) (hne i) (hLandau i)

/-- The full analytic half, starting with its actual one-sided arithmetic
window. The remaining inputs are the Euler logarithmic derivative on
Re(s)>1, meromorphic continuation, functional equation, and induction. -/
theorem artin_of_oneSidedWindowBound
    {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (amp : ι → ℕ → ℂ)
    (ampSupport : ∀ i n, amp i n ≠ 0 → 2 ≤ n)
    (completion : CompletionData L Λ)
    (induced : InductionData L Λ LK ΛK)
    (hL : ∀ i s, MeromorphicNFAt (L i) s)
    (hne : ∀ i, ∃ s, L i s ≠ 0)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s))
    (habs : ∀ i (x : ℝ), 1 < x →
      Summable (fun n : ℕ => ‖amp i n‖ * Real.exp (-x * Real.log n)))
    (hwin : ∀ i, OneSidedWindowBound
      (fun ω T => triangularWindow (dirichletCutoff T) (fun n => Real.log n) (amp i) ω T)) :
    ArtinConclusion LK ΛK := by
  apply artin_of_landau_and_classical_induction completion induced hL hne
  intro i
  refine hasLandauExtension_of_triangularWindow dirichletCutoff (fun n : ℕ => Real.log n)
    (amp i) ?_ ?_ (fun s => -logDeriv (L i) s) (hwin i) (hEuler i) (habs i)
  · intro T n ht hn
    exact mem_dirichletCutoff (ampSupport i n hn) ht
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)

#print axioms artin_of_oneSidedWindowBound

#print axioms artin_of_landau_and_classical_induction

end ArtinSpectralHeight