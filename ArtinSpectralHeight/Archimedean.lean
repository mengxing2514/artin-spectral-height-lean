import ArtinSpectralHeight.ArchCombine
import ArtinSpectralHeight.ArchProfile

/-!
# The archimedean estimate for the signed character profiles

The bound here is uniform at every mesh. The paper takes a limit in
this term to optimize constants; the argument for holomorphy needs only
the affine estimate below.
-/

noncomputable section

namespace ArtinSpectralHeight.Archimedean

variable {G : Type} [Group G] [Fintype G] {χ : G → ℂ} {r B T a : ℝ}
  {m : ℕ} {d : Signed.ArchData G (Fin (m+1))}

/-- No estimate for the signed ASH expression is assumed. Its only
archimedean inputs are the entries specified by `Reciprocal`. -/
theorem archSum_le (hχ : Frobenius.Schur χ r) (hB : 0 < B) (hT : 0 < T)
    (hd : Reciprocal T a m d) (ω : ℝ) :
    Frobenius.archSum χ (Overlap.z T ω m) d (Overlap.b T B m) ≤
      16 + (|a| + 16 * (1/2 + 2 * |ω|) + 2) * T := by
  have hb (i : Cells m) : 0 < Overlap.b T B m i := mul_pos hB (Real.exp_pos _)
  have har := Signed.arch_le d (pRe χ T ω m) (Overlap.b T B m) hd.same_nonneg hb
  have hai := Signed.arch_le d (pIm χ T ω m) (Overlap.b T B m) hd.same_nonneg hb
  have hraw := raw_pair hd χ hB ω
  have href := reflect_pair hd χ hB ω
  rw [energy_sum hχ, entry_sum hT a m] at hraw
  rw [energy_sum hχ, entryR_sum hT m] at href
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  refine le_trans ?_ (uniform_bound (leftSample_mesh hT m) hT.le a ω)
  unfold Frobenius.archSum
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  change 2 * (Signed.arch d (pRe χ T ω m) (Overlap.b T B m) +
    Signed.arch d (pIm χ T ω m) (Overlap.b T B m)) ≤ _
  linarith only [har, hai, hraw, href]

end ArtinSpectralHeight.Archimedean
