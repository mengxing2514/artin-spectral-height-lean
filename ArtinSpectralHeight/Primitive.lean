import ArtinSpectralHeight.Envelope
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Specializing the independent-orders theorem to the two coordinate rows

This module is an optional, more geometric entry point. It takes the
standard-metric, zero-flag-weight case of ASH Theorem 10.2 for arbitrary
globally primitive rows, with up to two marked classes per label. It
then checks all the conditions on the actual rows (1,0) and (0,1).
For a nonzero row x, the finite norm is max(|x₁|ᵥ,|x₂|ᵥ), so its log
is the negative of dᵥ(x) in (10.1). The passage from the given Galois
number field and its places to this data remains external.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed

variable {G I E P : Type*} [Field E]

/-- We use rows rather than representatives in a quotient space.
For two nonzero rows, determinant zero is equality in the projective line. -/
def collinear (x y : E × E) : Prop := x.1 * y.2 = x.2 * y.1

def axis (j : Bool) : E × E := if j then (1,0) else (0,1)

def act (σ : E →+* E) (x : E × E) : E × E := (σ x.1, σ x.2)

theorem axis_fixed (σ : E →+* E) (j : Bool) : act σ (axis j) = axis j := by
  cases j <;> simp [act, axis]

theorem axis_not_zero (j : Bool) : (axis j : E × E) ≠ 0 := by
  cases j <;> simp [axis, Prod.ext_iff]

def localNorm (v : AbsoluteValue E ℝ) (x : E × E) : ℝ := max (v x.1) (v x.2)

theorem axis_primitive (v : AbsoluteValue E ℝ) (j : Bool) : localNorm v (axis j) = 1 := by
  cases j <;> simp [localNorm, axis, v.map_one, v.map_zero]

/-- Standard Hermitian and nonarchimedean metrics. -/
structure StandardData (E G P : Type*) [Field E] where
  action : G → E →+* E
  embedding : G → E →+* ℂ
  abs : P → AbsoluteValue E ℝ
  weight : P → ℝ

variable [Fintype G]

def standardHeight (D : StandardData E G P) (x : E × E) : ℝ :=
  (∑ g, Real.log (Real.sqrt (‖D.embedding g x.1‖ ^ 2 + ‖D.embedding g x.2‖ ^ 2))) /
      (Fintype.card G : ℝ) + ∑' v, D.weight v * Real.log (localNorm (D.abs v) x)

theorem axis_height (D : StandardData E G P) (j : Bool) :
    standardHeight D (axis j) = 0 := by
  simp only [standardHeight, axis_primitive, Real.log_one, mul_zero, tsum_zero, add_zero]
  cases j <;> simp [axis]

variable [Fintype I]

open Classical in
/-- Unnormalized numerator of the mass of a projective line.
The flag term vanishes in the chosen specialization. -/
def lineMass (w : I → ℝ) (a : G → I → ℕ) (x : G → I → E × E) (y : E × E) : ℝ :=
  mass w (fun g i => if collinear (x g i) y then (a g i : ℝ) else 0)

/-- Test *every* projective line, not only the lines known to occur. -/
theorem axis_stability (w : I → ℝ) (a : G → I → ℕ) (l : G → I → Bool)
    (h : Stable w a l) (y : E × E) (hy : y ≠ 0) :
    2 * lineMass w a (fun g i => axis (l g i)) y ≤ mass w (asReal a) := by
  classical
  by_cases h₂ : y.2 = 0
  · have h₁ : y.1 ≠ 0 := fun e => hy (Prod.ext e h₂)
    have hc (j : Bool) : collinear (axis j) y ↔ j = true := by
      cases j <;> simp [collinear, axis, h₂, Ne.symm h₁]
    simpa only [lineMass, hc, mass, asReal, row, Nat.cast_ite, Nat.cast_zero] using h (some true)
  by_cases h₁ : y.1 = 0
  · have hc (j : Bool) : collinear (axis j) y ↔ j = false := by
      cases j <;> simp [collinear, axis, h₁, h₂]
    simpa only [lineMass, hc, mass, asReal, row, Nat.cast_ite, Nat.cast_zero] using h (some false)
  · have hc (j : Bool) : ¬ collinear (axis j) y := by
      cases j <;> simp [collinear, axis, h₂, Ne.symm h₁]
    simpa [lineMass, hc, mass] using h none

/-- Classes use a single automorphism (their index includes g), and a
single line on every marked piece of that class. Unmarked pieces have
singleton classes by the definition of unsignedArch. -/
def Compatible (a : G → I → ℕ) (l : G → I → Bool) (x : G → I → E × E) : Prop :=
  ∀ g i j, 0 < a g i → 0 < a g j → l g i = l g j → collinear (x g i) (x g j)

omit [Fintype G] [Fintype I] in
theorem axis_compatible (a : G → I → ℕ) (l : G → I → Bool) :
    Compatible a l (fun g i => (axis (l g i) : E × E)) := by
  intro g i j _ _ h
  simp only [h, collinear, mul_comm]

abbrev GeometricVol (G I E : Type*) := (G → I → ℕ) → (G → I → E × E) → ℝ

/-- Explicit ASH (10.5) at standard metrics and zero weights. This
input is restricted to globally primitive representatives, so every
evaluation is primitive at the place prescribed in the source. -/
def StandardASH (D : StandardData E G P) (w : I → ℝ) (δ : ℝ)
    (C : Form G I) (d : ArchData G I) (V : GeometricVol G I E) : Prop :=
  ∀ (a : G → I → ℕ) (x : G → I → E × E) (l : G → I → Bool) (b : I → ℝ),
    (∀ g i, x g i ≠ 0) →
    (∀ g i v, localNorm (D.abs v) (x g i) = 1) →
    (∀ g i v, localNorm (D.abs v) (act (D.action g) (x g i)) = 1) →
    (∀ y, y ≠ 0 → 2 * lineMass w a x y ≤ mass w (asReal a)) →
    Compatible a l x → (∀ g i, (a g i : ℝ) ≤ b i) →
    (V a (fun g i => act (D.action g) (x g i)) - C (asReal a) (asReal a) / 2 -
      δ / 4 * R w (asReal a)) / (Fintype.card G : ℝ) ≤
    mass w (fun g i => (a g i : ℝ) * standardHeight D (x g i)) / (Fintype.card G : ℝ) +
      unsignedArch d a l b / (2 * (Fintype.card G : ℝ))

def axisVolume (V : GeometricVol G I E) : RankTwoVol G I :=
  fun a l => V a (fun g i => axis (l g i))

theorem StandardASH.toHeightInequality {D : StandardData E G P} {w : I → ℝ}
    {δ : ℝ} {C : Form G I} {d : ArchData G I} {V : GeometricVol G I E}
    (h : StandardASH D w δ C d V) : HeightInequality w δ C d (axisVolume V) := by
  intro a l b hstable hb
  have hs := h a (fun g i => axis (l g i)) l b
    (fun _ _ => axis_not_zero _) (fun _ _ _ => axis_primitive _ _)
    (fun g i v => by rw [axis_fixed, axis_primitive])
    (axis_stability w a l hstable) (axis_compatible a l) hb
  simpa only [axisVolume, axis_fixed, axis_height, mass, mul_zero, Finset.sum_const_zero,
    zero_div, zero_add] using hs

theorem presentedOrders_of_standard (D : StandardData E G P) (w : I → ℝ) (δ : ℝ)
    (C : Form G I) (d : ArchData G I) (V₁ : ScalarVol G I) (V : GeometricVol G I E)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ScalarRule C V₁) (hp : Presented V₁ (axisVolume V))
    (h₂ : StandardASH D w δ C d V) : PresentedOrders w δ C d :=
  ⟨hw, V₁, axisVolume V, h₁, hp, h₂.toHeightInequality⟩

end ArtinSpectralHeight.Signed