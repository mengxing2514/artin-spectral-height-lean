import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean cost on a common finite partition

This is the finite quadratic form (ASh (10.4)) in the normalization of
the paper, §2.2. In particular the coefficient of an unmarked/marked
pair is generally *not* zero. All unordered-pair multiplicities and the
embedding average are included in the kernel entries.
-/

noncomputable section
open scoped BigOperators

namespace ArtinSpectralHeight.Signed

/-- `diag i` is H_i, `same i j` is the integral of 1/|z-z'| on an
oriented pair of distinct cells (zero on the other orientation), and
`reflection` similarly includes the average of conjugate-label kernels
1/(z+z'). The hypotheses on kernels are stated where they are used. -/
structure ArchData (G I : Type*) where
  diag : I → ℝ
  same : I → I → ℝ
  reflection : G → I → G → I → ℝ

/-- The cost for distinct classes in (10.4). -/
def cross (s t b c : ℝ) : ℝ := b * c / 2 * ((s / b)^2 + (t / c)^2)

/-- Two pieces with one label are in the same marked class exactly
when both are nonzero and have equal signs. -/
def B (s t b c : ℝ) : ℝ :=
  if 0 < s * t then -(s * t) else cross s t b c

theorem cross_abs (s t b c : ℝ) :
    cross |s| |t| b c = cross s t b c := by
  simp only [cross, div_pow, sq_abs]

theorem cross_scale (s t b c a : ℝ) (ha : 0 < a) :
    cross (a*s) (a*t) (a*b) (a*c) = a^2 * cross s t b c := by
  unfold cross
  rw [mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ ha.ne']
  ring

theorem B_scale (s t b c a : ℝ) (ha : 0 < a) :
    B (a*s) (a*t) (a*b) (a*c) = a^2 * B s t b c := by
  have hp : a*s*(a*t) = a^2*(s*t) := by ring
  have hiff : 0 < a*s*(a*t) ↔ 0 < s*t := by
    rw [hp, mul_pos_iff_of_pos_left (sq_pos_of_pos ha)]
  unfold B
  rw [if_congr hiff rfl rfl, hp, cross_scale s t b c a ha]
  split <;> ring

/-- Replacing a different-class pair by the raw negative product costs
at most one half the squared normalized jump times b*c. -/
theorem B_correction (s t b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    B s t b c + s*t ≤ b*c/2 * (s/b - t/c)^2 := by
  unfold B
  split
  · rw [neg_add_cancel]
    positivity
  · rename_i h
    have he : cross s t b c + s*t = b*c/2 * (s/b - t/c)^2 + 2*(s*t) := by
      unfold cross
      field_simp
      ring
    rw [he]
    linarith [le_of_not_gt h]

variable {G I : Type*} [Fintype G] [Fintype I]

def diagonal (d : ArchData G I) (f : G → I → ℝ) : ℝ :=
  ∑ g, ∑ i, d.diag i * (f g i)^2

def reflect (d : ArchData G I) (f : G → I → ℝ) (b : I → ℝ) : ℝ :=
  ∑ g, ∑ i, ∑ h, ∑ j, d.reflection g i h j * cross (f g i) (f h j) (b i) (b j)

/-- Archimedean right hand side A_{*,b}. Only the same-label kernel can
see a negative same-class pair; conjugate labels are distinct. -/
def arch (d : ArchData G I) (f : G → I → ℝ) (b : I → ℝ) : ℝ :=
  (diagonal d f + (∑ g, ∑ i, ∑ j, d.same i j * B (f g i) (f g j) (b i) (b j)) +
    reflect d f b) / 2

/-- Same-label expression before correcting pairs in different classes. -/
def raw (d : ArchData G I) (f : G → I → ℝ) : ℝ :=
  diagonal d f - (∑ g, ∑ i, ∑ j, d.same i j * (f g i * f g j))

def correction (d : ArchData G I) (f : G → I → ℝ) (b : I → ℝ) : ℝ :=
  ∑ g, ∑ i, ∑ j, d.same i j * (b i * b j / 2 * (f g i / b i - f g j / b j)^2)

theorem arch_le (d : ArchData G I) (f : G → I → ℝ) (b : I → ℝ)
    (hk : ∀ i j, 0 ≤ d.same i j) (hb : ∀ i, 0 < b i) :
    2 * arch d f b ≤ raw d f + correction d f b + reflect d f b := by
  have h : (∑ g, ∑ i, ∑ j, d.same i j * B (f g i) (f g j) (b i) (b j)) +
      (∑ g, ∑ i, ∑ j, d.same i j * (f g i * f g j)) ≤ correction d f b := by
    simp only [correction, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (B_correction _ _ _ _ (hb i) (hb j)) (hk i j)
  unfold arch raw
  linarith only [h]

theorem arch_scale (d : ArchData G I) (f : G → I → ℝ) (b : I → ℝ)
    (a : ℝ) (ha : 0 < a) :
    arch d (a • f) (a • b) = a^2 * arch d f b := by
  have hd : diagonal d (a • f) = a^2 * diagonal d f := by
    simp only [diagonal, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hr : reflect d (a • f) (a • b) = a^2 * reflect d f b := by
    simp only [reflect, Pi.smul_apply, smul_eq_mul, cross_scale _ _ _ _ _ ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hs : (∑ g, ∑ i, ∑ j, d.same i j *
      B ((a • f) g i) ((a • f) g j) ((a • b) i) ((a • b) j)) =
      a^2 * (∑ g, ∑ i, ∑ j, d.same i j * B (f g i) (f g j) (b i) (b j)) := by
    simp only [Pi.smul_apply, smul_eq_mul, B_scale _ _ _ _ _ ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  unfold arch
  rw [hd, hr, hs]
  ring

end ArtinSpectralHeight.Signed