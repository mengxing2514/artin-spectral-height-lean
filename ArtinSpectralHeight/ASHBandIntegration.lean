import ArtinSpectralHeight.ASHBandPartition
import ArtinSpectralHeight.ASHLocalExpand
import ArtinSpectralHeight.ASHJetPlaces

/-!
# Integral of the actual common-band scalar contact

The hypothesis on a common-band presentation is per-slot:
at an atom, the row belongs to the stated mesh cell, the coefficient is the
ASH component-dependent coefficient, and the atom is integrated against dR.
The equality to the global quadratic expression is proved, not required.
Inactive slots are harmless zero slots (they may be supplied by unit jet
parameters); no mesh index is reserved for them.
-/
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

variable {G P R B : Type} [Group G] [Fintype G] [MulAction G P] [Group R]
  [MulAction R B] {v : P} {A : ASHResidue.Data (G := G) (R := R) (B := B) v}
  (D : Ramification A)

open Signed.ASHJet

/-- Aligned slots and primitive coefficient data for a single place.
The base is the actual real p-adic frequency band and the partition is
recorded in log coordinates; all active shifts are retained. -/
structure Presentation (p T : ℝ) (m M : ℕ) (J : FiniteBands G (Fin (m+1))) where
  partition : Partition (Real.log p)
  indexing : Fin J.count ≃ Fin partition.count
  slot : ∀ k, Fin (J.band k).slots ≃ (Fin M × G)
  idx : Fin J.count → Fin M → Fin (m+1)
  active : Fin J.count → Fin M → Bool
  source : ∀ k i, (J.band k).source i = ((slot k i).2, idx k (slot k i).1)
  coefficient : ∀ k i j, (J.band k).coefficient i j =
    if active k (slot k i).1 && active k (slot k j).1
    then D.slotCoeff p (slot k i) (slot k j) else 0
  weight : ∀ k, (J.band k).weight = partition.width (indexing k)
  active_iff : ∀ k x, x ∈ partition.cell (indexing k) → ∀ s,
    (active k s = true ↔ x + (s.val : ℝ) * Real.log p ∈ Ico 0 T)
  idx_eq : ∀ k x, x ∈ partition.cell (indexing k) → ∀ s, active k s = true →
    idx k s = Mesh.idx T m (x+(s.val : ℝ)*Real.log p)

namespace Presentation

variable {D} {p T : ℝ} {m M : ℕ} {J : FiniteBands G (Fin (m+1))}
  (H : Presentation D p T m M J)

def mask (k : Fin J.count) (s : Fin M) (f : G → Fin (m+1) → ℝ) (g : G) : ℝ :=
  if H.active k s then f g (H.idx k s) else 0

def test (k : Fin J.count) (z s : Fin M) (i j : Fin (m+1)) : Prop :=
  H.active k z = true ∧ H.active k s = true ∧ H.idx k z = i ∧ H.idx k s = j

theorem coverage_iff (hp : 1 < p) (z s : Fin M) (hsz : s ≤ z) (i j : Fin (m+1))
    (k : Fin J.count) (x : ℝ) (hx : x ∈ H.partition.cell (H.indexing k)) :
    (x + (z.val : ℝ)*Real.log p ∈
      Ico (((z.val-s.val : ℕ) : ℝ)*Real.log p) T ∩
        Overlap.cell T m (((z.val-s.val : ℕ) : ℝ)*Real.log p) i j) ↔ H.test k z s i j := by
  let L := Real.log p
  let y := x + (z.val : ℝ)*L
  let u := x + (s.val : ℝ)*L
  let a := ((z.val-s.val : ℕ) : ℝ)*L
  have hL : 0 ≤ L := (Real.log_pos hp).le
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hL
  have hu : y-a = u := by
    dsimp [y,a,u]
    rw [Nat.cast_sub (show s.val ≤ z.val from hsz)]
    ring
  change (y ∈ Ico a T ∩ Overlap.cell T m a i j) ↔ H.test k z s i j
  constructor
  · rintro ⟨hh, hi, hj⟩
    obtain ⟨hy, hy'⟩ := Overlap.overlap_mem ha hh
    have hz := (H.active_iff k x hx z).2 hy
    rw [hu] at hy'
    change Mesh.idx T m (y-a) = j at hj
    rw [hu] at hj
    have hs := (H.active_iff k x hx s).2 hy'
    exact ⟨hz,hs,(H.idx_eq k x hx z hz).trans hi,
      (H.idx_eq k x hx s hs).trans hj⟩
  · rintro ⟨hz,hs,hi,hj⟩
    have hy : y ∈ Ico 0 T := (H.active_iff k x hx z).1 hz
    have hy' : u ∈ Ico 0 T := (H.active_iff k x hx s).1 hs
    refine ⟨⟨?_, hy.2⟩, (H.idx_eq k x hx z hz).symm.trans hi, ?_⟩
    · have hnon := hy'.1
      linarith
    · rw [hu]
      exact (H.idx_eq k x hx s hs).symm.trans hj

theorem weighted_test (hp : 1 < p) (z s : Fin M) (hsz : s ≤ z) (i j : Fin (m+1)) :
    (∑ k, if H.test k z s i j then (J.band k).weight else 0) =
      baseWidth T (Real.log p) m (z.val-s.val) z.val i j := by
  simp_rw [H.weight]
  calc
    _ = ∑ b, if H.test (H.indexing.symm b) z s i j then H.partition.width b else 0 :=
      Fintype.sum_equiv H.indexing _ _ fun k => by simp
    _ = _ := sum_width_baseWidth H.partition T m _ _ _ _ _ fun k x hx =>
      H.coverage_iff hp z s hsz i j (H.indexing.symm k) x (by simpa using hx)

theorem mask_pair (k : Fin J.count) (z s : Fin M) (f : G → Fin (m+1) → ℝ)
    (g h : G) :
    H.mask k z f g * H.mask k s f h =
      ∑ i, ∑ j, if H.test k z s i j then f g i * f h j else 0 := by
  by_cases hz : H.active k z = true <;> by_cases hs : H.active k s = true
  · rw [Finset.sum_eq_single (H.idx k z)]
    · rw [Finset.sum_eq_single (H.idx k s)]
      · simp [mask, test, hz, hs]
      · intro a _ ha
        simp [test, ha.symm]
      · simp
    · intro i _ hi
      simp [test, hi.symm]
    · simp
  · simp [mask, test, hs]
  · simp [mask, test, hz]
  · simp [mask, test, hz]

/-- Reordering the finite atoms groups the actual high/low shift
contact by window cells. The result has the exact unweighted
`baseWidth` from the analytic change of variables. -/
theorem weighted_pair (hp : 1 < p) (z s : Fin M) (hsz : s ≤ z) (g h : G)
    (f : G → Fin (m+1) → ℝ) :
    (∑ k, (J.band k).weight * (H.mask k z f g * H.mask k s f h)) =
      ∑ i, ∑ j, baseWidth T (Real.log p) m (z.val-s.val) z.val i j * (f g i * f h j) := by
  simp_rw [H.mask_pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← H.weighted_test hp z s hsz i j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The actual ASH (6.17) finite place contact expands to the integrated
symbolic mesh expression by explicit pair selection and finite summation. -/
theorem contact_eq_weightedMeshSum (H : Presentation D p T m M J) (hp : 1 < p) (f : G → Fin (m+1) → ℝ) :
    J.contact f = D.weightedMeshSum p T m M f := by
  have hpair (k : Fin J.count) : (J.band k).pairs ((J.band k).pull f) =
      (∑ s : Fin M, ∑ g, ∑ h, D.aligned p g h s 0 * (H.mask k s f g * H.mask k s f h))/2 +
      ∑ z : Fin M, ∑ s : Fin M, if s < z then
        ∑ g, ∑ h, D.aligned p g h s (z.val-s.val) * (H.mask k z f g * H.mask k s f h) else 0 := by
    simpa only [mask, mul_assoc] using D.band_pairs_eq p (J.band k) (H.idx k) (H.active k)
      (H.slot k) (H.source k) (H.coefficient k) f
  unfold FiniteBands.contact Ramification.weightedMeshSum
  simp only [hpair, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  · congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [mul_left_comm ((J.band _).weight), ← Finset.mul_sum]
    have hw := H.weighted_pair hp s s le_rfl g h f
    simp only [Nat.sub_self] at hw
    congr 1
    rw [← hw]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s < z
    · simp only [ite_eq_left hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [mul_left_comm ((J.band _).weight), ← Finset.mul_sum]
      congr 1
      rw [← H.weighted_pair hp z s hs.le g h f]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp [hs]

end Presentation
end ArtinSpectralHeight.ASHBand
