import ArtinSpectralHeight.ASHPrimePowers
import Mathlib.Tactic.FieldSimp

/-!
# Symbolic local kernel for the ASH p-band

Here ASH (6.3) is read literally, using its residue components. The two
valuation inputs are the same-frequency uniformizer-difference count
and the unequal-valuation minimum. The latter is proved directly
from real-valued valuation triangle rules.
-/
noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

/-- The exact ultrametric minimum for an unequal pair follows from the
triangle rule applied to the difference and its two rearrangements. -/
theorem min_of_valuation_triangle {x y z : ℝ}
    (h : min x y ≤ z) (hx : min z y ≤ x) (hy : min z x ≤ y) (hne : x ≠ y) :
    z = min x y := by
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · rw [min_eq_left hxy.le] at h ⊢
    have hz : z ≤ x := by
      by_contra hz
      exact (not_lt_of_ge hx) (lt_min (lt_of_not_ge hz) hxy)
    exact le_antisymm hz h
  · rw [min_eq_right hxy.le] at h ⊢
    have hz : z ≤ y := by
      by_contra hz
      exact (not_lt_of_ge hy) (lt_min (lt_of_not_ge hz) hxy)
    exact le_antisymm hz h

theorem scaled_min_for_high_shift (p d : ℝ) (hp : 1 < p)
    (hd : 0 < d) (s a : ℕ) (ha : 0 < a) :
    (p ^ (s+a))⁻¹ * min d (p ^ a * d) = (p ^ (s+a))⁻¹ * d := by
  have hpa : 1 < p^a := one_lt_pow₀ hp ha.ne'
  rw [min_eq_left (by nlinarith)]

variable {G P R B : Type} [Group G] [Fintype G] [MulAction G P] [Group R]
  [MulAction R B] {v : P}

/-- The lower ramification filtration. It may be padded with trivial
subgroups; the identity is removed before computing the contact. -/
structure Ramification (A : ASHResidue.Data (G := G) (R := R) (B := B) v) where
  depth : ℕ
  lower : Fin (depth+1) → Subgroup G
  lower_zero : lower 0 = A.inertia
  lower_le : ∀ j, lower j ≤ A.inertia

namespace Ramification

variable {A : ASHResidue.Data (G := G) (R := R) (B := B) v} (D : Ramification A)

/-- The normalization d_v = log(p)/e_v. -/
def unit (_D : Ramification A) (p : ℝ) : ℝ := Real.log p / (Nat.card A.inertia : ℝ)

/-- The lower-count expression for one same-frequency valuation. -/
def diagonal (p : ℝ) (t : G) : ℝ :=
  D.unit p * ∑ j : Fin (D.depth+1), Inertia.hit (D.lower j) t

theorem diagonal_inv (p : ℝ) (t : G) : D.diagonal p t⁻¹ = D.diagonal p t := by
  unfold diagonal
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : t⁻¹ ≠ 1 ↔ t ≠ 1 := inv_eq_one.not
  simp only [Inertia.hit_eq, Subgroup.inv_mem_iff, he]

theorem diagonal_one (p : ℝ) : D.diagonal p 1 = 0 := by
  simp [diagonal, Inertia.hit_eq]

theorem diagonal_zero_of_notMem (p : ℝ) {t : G} (ht : t ∉ A.inertia) :
    D.diagonal p t = 0 := by
  have h₀ (j : Fin (D.depth+1)) : t ∉ D.lower j := fun h => ht (D.lower_le j h)
  simp [diagonal, Inertia.hit_eq, h₀]

/-- ASH (6.3), written for the high slot first, with high shift s+a and
low shift s. At coincident shifts the geometric valuation before the
discount is the uniformizer difference; its lower-count value follows
from the classical definition of the lower filtration. The true
diagonal is set to zero so that it can be included in finite sums. -/
def aligned (p : ℝ) (g h : G) (s a : ℕ) : ℝ :=
  if A.component g ((s : ℤ)+(a : ℤ)) = A.component h (s : ℤ) then
    if a = 0 then (p ^ s)⁻¹ * D.diagonal p (g*h⁻¹)
    else (p ^ (s+a))⁻¹ * D.unit p
  else 0

theorem aligned_diag (p : ℝ) (g h : G) (s : ℕ) :
    D.aligned p g h s 0 = (p ^ s)⁻¹ * D.diagonal p (g*h⁻¹) := by
  unfold aligned
  simp only [Nat.cast_zero, add_zero, A.component_eq_same_shift, ite_true]
  split_ifs with h
  · rfl
  · rw [D.diagonal_zero_of_notMem p h, mul_zero]

/-- On distinct shifts, the coefficient is evaluated using the literal
component labels before recovering the oriented Frobenius coset. -/
theorem aligned_off (p : ℝ) (g t : G) (s a : ℕ) (ha : a ≠ 0) :
    D.aligned p g (t⁻¹*g) s a =
    if ∃ i : A.inertia, t = (A.frob : G)^a * (i : G) then
      (p ^ (s+a))⁻¹ * D.unit p else 0 := by
  simp only [aligned, A.component_eq_oriented, ite_eq_right ha]

theorem aligned_diag_self (p : ℝ) (g : G) (s : ℕ) : D.aligned p g g s 0 = 0 := by
  rw [D.aligned_diag, mul_inv_cancel, D.diagonal_one, mul_zero]

/-- The indicator that a group element belongs to one right Frobenius
coset is the sum over the inertia subgroup, since each product is unique. -/
theorem coset_indicator (a : ℕ) (t : G) :
    (if ∃ i : A.inertia, t = (A.frob : G)^a * (i : G) then (1 : ℝ) else 0) =
      ∑ i : A.inertia, if (A.frob : G)^a * (i : G) = t then 1 else 0 := by
  split_ifs with ht
  · obtain ⟨i,hi⟩ := ht
    rw [Finset.sum_eq_single i]
    · simp [← hi]
    · intro j _ hj
      have he : (A.frob : G)^a * (j : G) ≠ t := fun he =>
        hj (Subtype.ext <| mul_left_cancel (he.trans hi))
      simp [he]
    · simp
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    exact ite_eq_right (fun h => ht ⟨i,h.symm⟩)

/-- The change from the low label h to the transport τ=g h⁻¹ is a genuine
bijection on the Galois group, independent of the source enumeration. -/
def gtEquiv (g : G) : G ≃ G :=
  (Equiv.inv G).trans (Equiv.mulLeft g)

theorem gfrob_step (p : ℝ) (s a : ℕ) (ha : a ≠ 0) (f k : G → ℝ) :
    (∑ g, ∑ h, D.aligned p g h s a * f g * k h) =
      (p ^ (s+a))⁻¹ * D.unit p *
        ∑ i : A.inertia, ∑ g, f g * k (((A.frob : G)^a * (i : G))⁻¹*g) := by
  have treindex (g : G) :
      (∑ h, D.aligned p g h s a * f g * k h) =
        ∑ t, D.aligned p g (t⁻¹ * g) s a * f g * k (t⁻¹ * g) := by
    refine Fintype.sum_equiv (gtEquiv g) _ _ ?_
    intro h
    have he : (gtEquiv g h)⁻¹ * g = h := by change (g*h⁻¹)⁻¹*g = h; group
    rw [he]
  simp_rw [treindex, D.aligned_off p _ _ s a ha]
  have hcoef (g t : G) :
      (if ∃ i : A.inertia, t = (A.frob : G)^a * (i : G) then
        (p^(s+a))⁻¹ * D.unit p else 0) * f g * k (t⁻¹*g) =
        (p^(s+a))⁻¹ * D.unit p * ((if ∃ i : A.inertia,
          t = (A.frob : G)^a * (i : G) then (1 : ℝ) else 0) * (f g * k (t⁻¹*g))) := by
    split_ifs <;> ring
  simp_rw [hcoef, coset_indicator (A := A), Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset A.inertia))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [ite_mul]

theorem inertia_step (p : ℝ) (s : ℕ) (f : G → ℝ) :
    (∑ g, ∑ h, D.aligned p g h s 0 * f g * f h) =
      (p ^ s)⁻¹ * ∑ t, D.diagonal p t * ∑ g, f g * f (t⁻¹*g) := by
  have treindex (g : G) :
      (∑ h, D.aligned p g h s 0 * f g * f h) =
        ∑ t, D.aligned p g (t⁻¹ * g) s 0 * f g * f (t⁻¹ * g) := by
    refine Fintype.sum_equiv (gtEquiv g) _ _ ?_
    intro h
    have he : (gtEquiv g h)⁻¹ * g = h := by change (g*h⁻¹)⁻¹*g = h; group
    rw [he]
  simp_rw [treindex, D.aligned_diag]
  have h (g t : G) : g * (t⁻¹*g)⁻¹ = t := by group
  simp_rw [h, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

end Ramification
end ArtinSpectralHeight.ASHBand
