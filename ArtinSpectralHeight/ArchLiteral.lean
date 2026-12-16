import ArtinSpectralHeight.ArchRectangle
import ArtinSpectralHeight.ArchUnordered
import ArtinSpectralHeight.ArchReflection
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# ASH (10.4) as a literal unordered finite sum

The diagonal uses the constant of ASH §8.1's gamma shift. Each same-label
pair with distinct intervals and each reflected pair with distinct labels
occurs once. Interval endpoints may be represented by half-open intervals,
since the boundary points are null. The free injective label rank only
chooses which element of an unordered pair to enumerate.
-/

noncomputable section
open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

variable {T : ℝ} {m : ℕ}
variable {G : Type} [Group G] [Fintype G]

/-- Expand the diagonal coefficient straight from (5.2) and the shift in
ASH §8.1, with no abstract scalar representing Euler's constant. -/
def sourceDiag (T : ℝ) (m : ℕ) (i : Cells m) : ℝ :=
  (1 - Real.eulerMascheroniConstant) * (big T m i - small T m i) +
    big T m i * Real.log (big T m i) -
    small T m i * Real.log (small T m i) -
    (big T m i - small T m i) * Real.log (big T m i - small T m i) -
    Real.log (2 * Real.pi * Real.exp 1) * (big T m i - small T m i)

/-- Fixed shift in field-independent canonical ASH data. -/
def gammaShift : ℝ := Real.eulerMascheroniConstant + Real.log (2 * Real.pi)

theorem entropy_eq_sourceDiag (T : ℝ) (m : ℕ) (i : Cells m) :
    entropyDiagonal T gammaShift m i = sourceDiag T m i := by
  unfold entropyDiagonal gammaShift sourceDiag
  rw [Real.log_mul (mul_pos (by norm_num) Real.pi_pos).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-- The literal source RHS A_{*,b}. The two types of unordered pairs
are enumerated as i<j at a fixed label, and g<cθg at the embedding θ,
respectively. The diagonal and pair coefficients inside the outer
factor 1/2 are those of the source's 2AΓ. -/
def literalArch (c : G → G) (rank : G → ℕ) (T : ℝ) (m : ℕ)
    (n : G → Cells m → ℕ) (l : G → Cells m → Bool) (b : Cells m → ℝ) : ℝ :=
  ((∑ g, ∑ i, sourceDiag T m i * (Signed.asReal n g i)^2) +
    (∑ g, ∑ i, ∑ j, if i.val < j.val then
      rectangleMinus T m i j * Signed.unsignedPair (n g i) (n g j) (l g i) (l g j) (b i) (b j)
      else 0) +
    (∑ θ, ∑ g, if rank g < rank (c θ * g) then
      ∑ i, ∑ j, rectanglePlus T m i j *
        Signed.cross (Signed.asReal n g i) (Signed.asReal n (c θ*g) j) (b i) (b j)
      else 0) / (Fintype.card G : ℝ)) / 2

/-- The full rectangle for a distinct same-label pair is symmetric. -/
theorem rectangleMinus_symm (hT : 0 < T) (i j : Cells m) :
    rectangleMinus T m i j = rectangleMinus T m j i := by
  by_cases hij : i = j
  · subst j; rfl
  rw [← entry_add_swap hT 0 i j hij, ← entry_add_swap hT 0 j i (Ne.symm hij), add_comm]

private theorem same_eq_unordered (hT : 0 < T) (c : G → G)
    (n : G → Cells m → ℕ) (l : G → Cells m → Bool) (b : Cells m → ℝ) (g : G) :
    (∑ i, ∑ j, (canonical c T gammaShift m).same i j *
      Signed.unsignedPair (n g i) (n g j) (l g i) (l g j) (b i) (b j)) =
    ∑ i, ∑ j, if i.val < j.val then rectangleMinus T m i j *
      Signed.unsignedPair (n g i) (n g j) (l g i) (l g j) (b i) (b j) else 0 := by
  let k (i j : Cells m) : ℝ := if i = j then 0 else rectangleMinus T m i j *
      Signed.unsignedPair (n g i) (n g j) (l g i) (l g j) (b i) (b j)
  have hs (i j : Cells m) : k i j = k j i := by
    unfold k
    by_cases hij : i = j
    · subst j; rfl
    simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    rw [rectangleMinus_symm hT, Signed.unsignedPair_symm]
  have hd (i : Cells m) : k i i = 0 := by simp [k]
  have he (i j : Cells m) : (Signed.symmetrize (canonical c T gammaShift m)).same i j *
      Signed.unsignedPair (n g i) (n g j) (l g i) (l g j) (b i) (b j) = k i j / 2 := by
    unfold k
    by_cases hij : i = j
    · subst j; simp [Signed.symmetrize, canonical]
    simp only [Signed.symmetrize, canonical, ite_eq_right hij, ite_eq_right (Ne.symm hij),
      entry_add_swap hT gammaShift i j hij]
    ring
  rw [← Signed.unsignedArch_same_symm]
  simp only [he, ← Finset.sum_div]
  rw [sum_pairs_half Fin.val Fin.val_injective k hs hd]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : i.val < j.val
  · have hne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
    simp only [ite_eq_left hij, k, ite_eq_right hne]
  · simp only [ite_eq_right hij]

/-- No arch coefficient interface is assumed: the exact class-corrected
source sum is the oriented reciprocal kernel already checked in Lean. -/
theorem literalArch_eq (c : G → G) (hc : ∀ θ, c θ * c θ = 1)
    (hn : ∀ θ, c θ ≠ 1) (rank : G → ℕ) (hr : Function.Injective rank)
    (hT : 0 < T) (n : G → Cells m → ℕ) (l : G → Cells m → Bool) (b : Cells m → ℝ) :
    literalArch c rank T m n l b = Signed.unsignedArch (canonical c T gammaShift m) n l b := by
  unfold literalArch Signed.unsignedArch
  have hd : Signed.diagonal (canonical c T gammaShift m) (Signed.asReal n) =
        ∑ g, ∑ i, sourceDiag T m i * (Signed.asReal n g i)^2 := by
    have he (i : Cells m) : (canonical c T gammaShift m).diag i = sourceDiag T m i := by
      exact (entry_diagonal hT gammaShift i).trans (entropy_eq_sourceDiag _ _ _)
    simp only [Signed.diagonal, he]
  have hs := Finset.sum_congr rfl (fun (g : G) (_ : g ∈ Finset.univ) =>
    same_eq_unordered hT c n l b g)
  rw [hd, hs, reflected_oriented_eq_unordered c hc hn rank hr _
    (entryR_add_swap hT) (Signed.asReal n) b]

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.literalArch_eq
