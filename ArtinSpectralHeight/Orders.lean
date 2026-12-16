import ArtinSpectralHeight.ArchData
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi

/-!
# Two orthogonal coordinate lines: integral orders

Source for the external input: OpenAI, *Absolute spectral height
inequalities on the projective line*, commit
`d8a83e95f2784780115951f4e26343f0de305676`, build/main.tex,
Theorem 10.2 (thm:V), Definition 9.13, (6.17)–(6.19), Lemma 6.18(a).

The variables `C`, `δ`, and the two volume functions already include
the sum over finite places with weights n_v. No symmetry of the selected
bilinear extension of C is needed. In particular the off-diagonal local
contacts can consistently be oriented by the higher frequency.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed

variable {G I : Type*} [Fintype G] [Fintype I]

/-- dR-weighted squared norm on the common partition. -/
def R (w : I → ℝ) (f : G → I → ℝ) : ℝ :=
  ∑ i, w i * ∑ g, f g i ^ 2

/-- The (unnormalized) mass of a nonnegative order profile. -/
def mass (w : I → ℝ) (f : G → I → ℝ) : ℝ :=
  ∑ i, w i * ∑ g, f g i

/-- Integral upstream orders, viewed as real numbers only for evaluation. -/
def asReal (a : G → I → ℕ) : G → I → ℝ := fun g i => (a g i : ℝ)

/-- `true` denotes the primitive row (1,0), `false` denotes (0,1).
The label at a zero-order slot is immaterial. -/
def row (a : G → I → ℕ) (l : G → I → Bool) (j : Bool) : G → I → ℕ :=
  fun g i => if l g i = j then a g i else 0

/-- Here `none` covers every line not equal to either coordinate line.
No finite flag contributes; the common positive factor 1/N cancels. -/
def Stable (w : I → ℝ) (a : G → I → ℕ) (l : G → I → Bool) : Prop :=
  ∀ j : Option Bool, 2 * (match j with
    | some k => mass w (asReal (row a l k))
    | none => 0) ≤ mass w (asReal a)

/-- The two rules defining the unsigned pairing in (10.4): on the same
label a marked class is specified by the row. Each unmarked cell is
a singleton. Distinct labels always belong to distinct classes. -/
def unsignedPair (x y : ℕ) (u v : Bool) (b c : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y ∧ u = v then -((x : ℝ) * y) else cross x y b c

def unsignedArch (d : ArchData G I) (a : G → I → ℕ) (l : G → I → Bool)
    (b : I → ℝ) : ℝ :=
  (diagonal d (asReal a) +
    (∑ g, ∑ i, ∑ j, d.same i j * unsignedPair (a g i) (a g j) (l g i) (l g j)
      (b i) (b j)) + reflect d (asReal a) b) / 2

abbrev Form (G I : Type*) := (G → I → ℝ) →ₗ[ℝ] (G → I → ℝ) →ₗ[ℝ] ℝ
abbrev ScalarVol (G I : Type*) := (G → I → ℕ) → ℝ
abbrev RankTwoVol (G I : Type*) := (G → I → ℕ) → (G → I → Bool) → ℝ

/-- External scalar rule, ASH Lemma 6.18(a), applied with weight zero. -/
def ScalarRule (C : Form G I) (V₁ : ScalarVol G I) : Prop :=
  ∀ a, V₁ a = C (asReal a) (asReal a)

/-- External volume bookkeeping in (6.18)–(6.19): identity basis, zero
shifts and coordinate evaluations make the map block diagonal. The
length of its cokernel adds. This does not assert any signed bound. -/
def CoordinateSplit (V₁ : ScalarVol G I) (V : RankTwoVol G I) : Prop :=
  ∀ a l, V a l = V₁ (row a l true) + V₁ (row a l false)

/-- Unsigned specialization of ASH (10.5) and (10.2), **before** any
choice of signs. The standard metric makes the two primitive coordinate
lines height zero. The two rows are Galois-fixed, so the stability line
is the evaluation line. The finite flag weights are all zero.
The envelope is independent of the embedding label, hence meets (10.3).
The two-class-per-label construction with unmarked singletons satisfies
Definition 9.13. Indices denote the active cells of the common partition
in a totally imaginary Galois field. -/
def HeightInequality (w : I → ℝ) (δ : ℝ) (C : Form G I)
    (d : ArchData G I) (V : RankTwoVol G I) : Prop :=
  ∀ (a : G → I → ℕ) (l : G → I → Bool) (b : I → ℝ),
    Stable w a l → (∀ g i, (a g i : ℝ) ≤ b i) →
      (V a l - C (asReal a) (asReal a) / 2 - δ / 4 * R w (asReal a)) /
        (Fintype.card G : ℝ) ≤ unsignedArch d a l b / (2 * (Fintype.card G : ℝ))

/-- Exact external interface for a mesh.  The three ingredients remain
separate so an instantiation can identify the actual local volumes. -/
def IndependentOrders (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∃ (V₁ : ScalarVol G I) (V : RankTwoVol G I),
    ScalarRule C V₁ ∧ CoordinateSplit V₁ V ∧ HeightInequality w δ C d V

/-- The sign choice on the prescribed order. -/
def mark (f : G → I → ℝ) : G → I → Bool :=
  fun g i => decide (0 < f g i)

omit [Fintype G] [Fintype I] in
theorem row_decomposition (a : G → I → ℕ) (f : G → I → ℝ)
    (ha : ∀ g i, (a g i : ℝ) = |f g i|) :
    asReal (row a (mark f) true) + asReal (row a (mark f) false) = asReal a ∧
    asReal (row a (mark f) true) - asReal (row a (mark f) false) = f := by
  constructor
  · funext g i
    by_cases h : 0 < f g i <;> simp [asReal, row, mark, h]
  · funext g i
    by_cases h : 0 < f g i
    · simp [asReal, row, mark, h, ha, abs_of_pos h]
    · simp [asReal, row, mark, h, ha, abs_of_nonpos (le_of_not_gt h)]

theorem balanced (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (a : G → I → ℕ) (f : G → I → ℝ)
    (ha : ∀ g i, (a g i : ℝ) = |f g i|) (hf : ∀ i, ∑ g, f g i = 0) :
    Stable w a (mark f) := by
  obtain ⟨hadd, hsub⟩ := row_decomposition a f ha
  have hz : mass w f = 0 := by simp [mass, hf]
  have heq : mass w (asReal (row a (mark f) true)) -
      mass w (asReal (row a (mark f) false)) = 0 := by
    rw [← hsub] at hz
    simpa only [mass, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub] using hz
  have htotal : mass w (asReal (row a (mark f) true)) +
      mass w (asReal (row a (mark f) false)) = mass w (asReal a) := by
    have he := congrArg (mass w) hadd
    simpa only [mass, Pi.add_apply, Finset.sum_add_distrib, mul_add] using he
  intro j
  cases j with
  | none =>
    simp only [mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (Finset.sum_nonneg fun g _ => Nat.cast_nonneg _)
  | some k => cases k <;> dsimp <;> linarith only [heq, htotal]

omit [Fintype G] [Fintype I] in
/-- No cross term survives after subtracting the unsigned contact.
This works for an arbitrary real bilinear map, not just a symmetric one. -/
theorem polarization (C : Form G I) (p q : G → I → ℝ) :
    2 * (C p p + C q q) - C (p + q) (p + q) = C (p - q) (p - q) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem unsignedPair_mark (x y : ℕ) (s t b c : ℝ)
    (hx : (x : ℝ) = |s|) (hy : (y : ℝ) = |t|) :
    unsignedPair x y (decide (0 < s)) (decide (0 < t)) b c = B s t b c := by
  have hxp : 0 < x ↔ 0 < |s| := by rw [← hx, Nat.cast_pos]
  have hyp : 0 < y ↔ 0 < |t| := by rw [← hy, Nat.cast_pos]
  have hiff : (0 < x ∧ 0 < y ∧ decide (0 < s) = decide (0 < t)) ↔ 0 < s*t := by
    rw [hxp, hyp, abs_pos, abs_pos, mul_pos_iff]
    by_cases hs : 0 < s <;> by_cases ht : 0 < t <;>
      simp only [hs, ht, decide_true, decide_false] <;> grind
  unfold unsignedPair B
  rw [hx, hy, cross_abs]
  by_cases h : 0 < s*t
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← abs_mul, abs_of_pos h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem unsignedArch_mark (d : ArchData G I) (a : G → I → ℕ) (f : G → I → ℝ)
    (b : I → ℝ) (ha : ∀ g i, (a g i : ℝ) = |f g i|) :
    unsignedArch d a (mark f) b = arch d f b := by
  have hd : diagonal d (asReal a) = diagonal d f := by
    simp only [diagonal, asReal, ha, sq_abs]
  have hr : reflect d (asReal a) b = reflect d f b := by
    simp only [reflect, asReal, ha, cross_abs]
  unfold unsignedArch arch
  simp only [hd, hr, mark, unsignedPair_mark _ _ _ _ _ _ (ha _ _) (ha _ _)]

variable [Nonempty G]

/-- Integral case of the paper's signed-form proposition. The factors
2 and N are canceled *after* the volume identity has been applied. -/
theorem signed_integer (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I)
    (hASH : IndependentOrders w δ C d) (f : G → I → ℝ) (b : I → ℝ)
    (hf : ∀ i, ∑ g, f g i = 0) (hb : ∀ g i, |f g i| ≤ b i)
    (a : G → I → ℕ) (ha : ∀ g i, (a g i : ℝ) = |f g i|) :
    C f f - δ / 2 * R w f ≤ arch d f b := by
  obtain ⟨hw, V₁, V, hscalar, hsplit, hglobal⟩ := hASH
  have h := hglobal a (mark f) b (balanced w hw a f ha hf)
    (by intro g i; rw [ha]; exact hb g i)
  obtain ⟨hadd, hsub⟩ := row_decomposition a f ha
  have hp := polarization C (asReal (row a (mark f) true)) (asReal (row a (mark f) false))
  rw [hadd, hsub] at hp
  have hR : R w (asReal a) = R w f := by simp only [R, asReal, ha, sq_abs]
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hsplit a (mark f), hscalar _, hscalar _, hR, unsignedArch_mark _ _ _ _ ha,
    ← div_div (arch d f b) 2 (Fintype.card G : ℝ)] at h
  have h' := (div_le_div_iff_of_pos_right hn).mp h
  linarith only [hp, h']

end ArtinSpectralHeight.Signed