import ArtinSpectralHeight.ArchTriangle
import ArtinSpectralHeight.ArchEntropy
import ArtinSpectralHeight.ArchPair
import ArtinSpectralHeight.ArchCanonical
import ArtinSpectralHeight.ArchSymm

/-!
# The literal rectangle coefficients in ASH (10.4)

In reciprocal coordinates the source coefficients are a diagonal entropy,
the full double integral over distinct intervals at the same label, and
the full double integral over conjugate labels. The symmetrization stores
each unordered pair as two half-weight entries. No analytic estimate,
change of variables or orientation adjustment is an extra hypothesis.
-/

noncomputable section
open MeasureTheory Set

namespace ArtinSpectralHeight.Archimedean

variable {T : ℝ} {m : ℕ}

/-- The full rectangle for a same-label pair of distinct pieces. -/
def rectangleMinus (T : ℝ) (m : ℕ) (i j : Cells m) : ℝ :=
  ∫ z in rectCell T m i, ∫ w in rectCell T m j, 1 / |w - z|

/-- The full rectangle for a reflected pair of pieces; these may have
the same interval but not the same label. -/
def rectanglePlus (T : ℝ) (m : ℕ) (i j : Cells m) : ℝ :=
  ∫ z in rectCell T m i, ∫ w in rectCell T m j, 1 / (w + z)

theorem entry_add_swap (hT : 0 < T) (a : ℝ) (i j : Cells m) (hij : i ≠ j) :
    -entry T a m i j + -entry T a m j i = rectangleMinus T m i j := by
  rw [entry_triangle hT a i j hij, entry_triangle hT a j i (Ne.symm hij)]
  exact (by
    simpa only [neg_one_mul, ← sub_eq_add_neg, rectangleMinus, box, rectCell] using
      rectangle_of_triangles i j (Or.inl (rfl : (-1 : ℝ) = -1))
        (triangle_integrable hT i j (Or.inr ⟨rfl,hij⟩))
        (triangle_integrable hT j i (Or.inr ⟨rfl,Ne.symm hij⟩)))

theorem entryR_add_swap (hT : 0 < T) (i j : Cells m) :
    entryR T m i j + entryR T m j i = rectanglePlus T m i j := by
  rw [entryR_triangle hT i j, entryR_triangle hT j i]
  refine (rectangle_of_triangles i j (Or.inr (rfl : (1 : ℝ) = 1))
    (triangle_integrable hT i j (Or.inl rfl))
    (triangle_integrable hT j i (Or.inl rfl))).trans ?_
  unfold rectanglePlus
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
  have hp : 0 < z := (Real.exp_pos _ : 0 < small T m i).trans hz.1
  have hq : 0 < w := (Real.exp_pos _ : 0 < small T m j).trans hw.1
  rw [one_mul, abs_of_pos (add_pos hq hp)]

/-- The source term H_i after the gamma shift, with w = L - ℓ. -/
def entropyDiagonal (T a : ℝ) (m : ℕ) (i : Cells m) : ℝ :=
  big T m i * Real.log (big T m i) - small T m i * Real.log (small T m i) -
    (big T m i - small T m i) * Real.log (big T m i - small T m i) -
    a * (big T m i - small T m i)

variable {G : Type} [Group G] [Fintype G]

/-- The matrix of ASH's unordered rectangles. Each edge is put into
both ordered entries with half weight. The same-label diagonal comes
from the regularized singular integral, not from an unregularized
self-pair. For actual complex-conjugation data the average vanishes
on identical labels. -/
def rectangleData (c : G → G) (T a : ℝ) (m : ℕ) : Signed.ArchData G (Cells m) where
  diag := entropyDiagonal T a m
  same i j := if i = j then 0 else rectangleMinus T m i j / 2
  reflection g i h j := conjugationAverage c g h * (rectanglePlus T m i j / 2)

theorem rectangleData_eq_symmetrize_canonical (c : G → G)
    (hc : ∀ t, c t * c t = 1) (hT : 0 < T) (a : ℝ) (m : ℕ) :
    rectangleData c T a m = Signed.symmetrize (canonical c T a m) := by
  have h₁ : (rectangleData c T a m).diag = (Signed.symmetrize (canonical c T a m)).diag := by
    funext i
    exact (entry_diagonal hT a i).symm
  have h₂ : (rectangleData c T a m).same = (Signed.symmetrize (canonical c T a m)).same := by
    funext i j
    by_cases hij : i = j
    · subst j
      simp [rectangleData, Signed.symmetrize, canonical]
    · simp only [rectangleData, Signed.symmetrize, canonical, ite_eq_right hij, ite_eq_right (Ne.symm hij),
        entry_add_swap hT a i j hij]
  have h₃ : (rectangleData c T a m).reflection =
      (Signed.symmetrize (canonical c T a m)).reflection := by
    funext g i h j
    change conjugationAverage c g h * (rectanglePlus T m i j / 2) =
      (conjugationAverage c g h * entryR T m i j + conjugationAverage c h g * entryR T m j i) / 2
    rw [conjugationAverage_symm c hc h g, ← entryR_add_swap hT i j]
    ring
  cases h : rectangleData c T a m
  cases h' : Signed.symmetrize (canonical c T a m)
  rw [h, h'] at h₁ h₂ h₃
  congr

/-- Equality of the complete unsigned form; this includes any chosen
partition into the single-label classes of the ASH interface. -/
theorem unsignedArch_rectangleData_eq (c : G → G)
    (hc : ∀ t, c t * c t = 1) (hT : 0 < T) (a : ℝ) (m : ℕ)
    (n : G → Cells m → ℕ) (l : G → Cells m → Bool) (b : Cells m → ℝ) :
    Signed.unsignedArch (rectangleData c T a m) n l b =
      Signed.unsignedArch (canonical c T a m) n l b := by
  rw [rectangleData_eq_symmetrize_canonical c hc hT, Signed.unsignedArch_symmetrize]

end ArtinSpectralHeight.Archimedean

namespace ArtinSpectralHeight.Signed

variable {G E P : Type} [Group G] [Fintype G] [Field E]
variable {T a : ℝ} {m : ℕ} {δ : ℝ}
variable {D : StandardData E G P} {c : G → G}
variable {C : Form G (Fin (m+1))} {V : GeometricVol G (Fin (m+1)) E}

/-- Transport the source inequality presented with literal rectangle
coefficients to the oriented reciprocal matrix needed by the rest of
the Lean proof. All local hypotheses are unchanged. -/
theorem standardASH_of_rectangle
    (hT : 0 < T) (hc : ∀ g, c g * c g = 1)
    (h : StandardASH D (Overlap.w T m) δ C
      (Archimedean.rectangleData c T a m) V) :
    StandardASH D (Overlap.w T m) δ C (Archimedean.canonical c T a m) V := by
  intro n x l b hx hprim heval hstab hcompat hb
  have h' := h n x l b hx hprim heval hstab hcompat hb
  rw [Archimedean.unsignedArch_rectangleData_eq c hc hT] at h'
  exact h'

end ArtinSpectralHeight.Signed

#print axioms ArtinSpectralHeight.Archimedean.unsignedArch_rectangleData_eq
#print axioms ArtinSpectralHeight.Signed.standardASH_of_rectangle
