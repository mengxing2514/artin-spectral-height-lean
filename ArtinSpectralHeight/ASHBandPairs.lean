import ArtinSpectralHeight.ASHLocalContact
import ArtinSpectralHeight.ASHJetPairs

/-!
# Finite enumeration of the source's unordered slot pairs
-/
noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

variable {G P R B : Type} [Group G] [Fintype G] [MulAction G P] [Group R]
  [MulAction R B] {v : P} {A : ASHResidue.Data (G := G) (R := R) (B := B) v}

namespace Ramification
variable (D : Ramification A)

/-- Symmetric coefficient, by choosing the high frequency exactly once. -/
def slotCoeff {M : ℕ} (p : ℝ) (i j : Fin M × G) : ℝ :=
  if (j.1 : ℕ) ≤ i.1 then D.aligned p i.2 j.2 j.1 (i.1-j.1)
  else D.aligned p j.2 i.2 i.1 (j.1-i.1)

theorem slotCoeff_diag {M : ℕ} (p : ℝ) (s : Fin M) (g h : G) :
    D.slotCoeff p (s,g) (s,h) = (p^s.val)⁻¹ * D.diagonal p (g*h⁻¹) := by
  simp [slotCoeff, aligned_diag]

theorem slotCoeff_of_lt {M : ℕ} (p : ℝ) (s z : Fin M) (hsz : s < z) (g h : G) :
    D.slotCoeff p (z,g) (s,h) = D.aligned p g h s (z.val - s.val) := by
  unfold slotCoeff
  exact ite_eq_left hsz.le

theorem slotCoeff_symm {M : ℕ} (p : ℝ) (i j : Fin M × G) :
    D.slotCoeff p i j = D.slotCoeff p j i := by
  obtain ⟨s,g⟩ := i
  obtain ⟨z,h⟩ := j
  rcases lt_trichotomy s z with hs | hs | hs
  · have hs' : (s : ℕ) < (z : ℕ) := hs
    simp [slotCoeff, not_le.mpr hs', hs'.le]
  · subst z
    rw [D.slotCoeff_diag, D.slotCoeff_diag, ← D.diagonal_inv p (h*g⁻¹)]
    simp
  · have hs' : (z : ℕ) < (s : ℕ) := hs
    simp [slotCoeff, not_le.mpr hs', hs'.le]

theorem slotCoeff_self {M : ℕ} (p : ℝ) (i : Fin M × G) : D.slotCoeff p i i = 0 := by
  obtain ⟨s,g⟩ := i
  rw [D.slotCoeff_diag, mul_inv_cancel, D.diagonal_one, mul_zero]

theorem pair_decompose {M : ℕ} (p : ℝ) (f : Fin M → G → ℝ) :
    (∑ i : Fin M × G, ∑ j : Fin M × G, D.slotCoeff p i j * f i.1 i.2 * f j.1 j.2) / 2 =
      (∑ s : Fin M, ∑ g, ∑ h, D.aligned p g h s 0 * f s g * f s h) / 2 +
        ∑ z : Fin M, ∑ s : Fin M, if s < z then
          ∑ g, ∑ h, D.aligned p g h s (z.val-s.val) * f z g * f s h else 0 := by
  let F (z s : Fin M) (g h : G) := D.slotCoeff p (z,g) (s,h) * f z g * f s h
  let K (z s : Fin M) := ∑ g, ∑ h, F z s g h
  have hK (z s : Fin M) : K z s = K s z := by
    unfold K
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    unfold F
    rw [D.slotCoeff_symm p (z,g) (s,h)]
    ring
  have hseparate (z s : Fin M) : K z s = (if z = s then K z z else 0) +
      (if s < z then K z s else 0) + (if z < s then K s z else 0) := by
    rcases lt_trichotomy z s with h | h | h
    · simp [h, h.ne, not_lt_of_gt h, hK z s]
    · subst s; simp
    · simp [h, h.ne', not_lt_of_gt h]
  have hdouble :
      (∑ i : Fin M × G, ∑ j : Fin M × G, D.slotCoeff p i j * f i.1 i.2 * f j.1 j.2) =
       ∑ z, ∑ s, K z s := by
    simp only [Fintype.sum_prod_type, K, F]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact Finset.sum_comm
  rw [hdouble]
  have hsum_eq : (∑ z, ∑ s, K z s) = ∑ z, ∑ s,
      ((if z = s then K z z else 0) + (if s < z then K z s else 0) + (if z < s then K s z else 0)) := by
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => hseparate z s
  rw [hsum_eq]
  simp only [Finset.sum_add_distrib]
  rw [show (∑ z : Fin M, ∑ s : Fin M, if z < s then K s z else 0) =
      (∑ z : Fin M, ∑ s : Fin M, if s < z then K z s else 0) from Finset.sum_comm]
  have hd (z : Fin M) :
      (∑ s, if z = s then K z z else 0) = K z z := by simp
  have hx (z : Fin M) : K z z = ∑ g, ∑ h, D.aligned p g h z 0 * f z g * f z h := by
    simp [K, F, slotCoeff_diag, aligned_diag]
  have hy (z s : Fin M) : (if s < z then K z s else 0) =
      (if s < z then ∑ g, ∑ h, D.aligned p g h s (z.val-s.val) * f z g * f s h else 0) := by
    split_ifs with hs
    · simp [K, F, D.slotCoeff_of_lt p s z hs]
    · rfl
  simp_rw [hd, hx, hy]
  ring

/-- One scalar jet band with all shifts up to M (out-of-window rows may
be assigned zero orders). The exact source permutations and coefficients
are exposed; no weighted or aggregate contact identity is assumed. -/
theorem band_pairs_eq {I : Type} {M : ℕ} (p : ℝ) (b : Signed.ASHJet.Band G I)
    (idx : Fin M → I) (active : Fin M → Bool) (e : Fin b.slots ≃ Fin M × G)
    (hs : ∀ i, b.source i = ((e i).2, idx (e i).1))
    (hc : ∀ i j, b.coefficient i j =
      if active (e i).1 && active (e j).1 then D.slotCoeff p (e i) (e j) else 0)
    (f : G → I → ℝ) :
    b.pairs (b.pull f) =
      (∑ s : Fin M, ∑ g, ∑ h, D.aligned p g h s 0 * (if active s then f g (idx s) else 0) * (if active s then f h (idx s) else 0)) / 2 +
        ∑ z : Fin M, ∑ s : Fin M, if s < z then
          ∑ g, ∑ h, D.aligned p g h s (z.val-s.val) * (if active z then f g (idx z) else 0) * (if active s then f h (idx s) else 0) else 0 := by
  have hsym (i j : Fin b.slots) : b.coefficient i j = b.coefficient j i := by
    rw [hc, hc, D.slotCoeff_symm p (e i) (e j), Bool.and_comm]
  rw [b.pairs_eq_half (b.pull f) hsym]
  let F := fun (s : Fin M) (g : G) => if active s then f g (idx s) else 0
  have hoff (i j : Fin b.slots) :
      (if i ≠ j then b.coefficient i j * b.pull f i * b.pull f j else 0) =
      D.slotCoeff p (e i) (e j) * F (e i).1 (e i).2 * F (e j).1 (e j).2 := by
    by_cases hij : i = j
    · subst j; simp [D.slotCoeff_self]
    · cases hi : active (e i).1 <;> cases hj : active (e j).1 <;>
        simp [F, hij, hc, Signed.ASHJet.Band.pull, hs,hi,hj]
  simp_rw [hoff]
  have hsum : (∑ i : Fin b.slots, ∑ j : Fin b.slots,
      D.slotCoeff p (e i) (e j) * F (e i).1 (e i).2 * F (e j).1 (e j).2) =
      ∑ i : Fin M × G, ∑ j : Fin M × G, D.slotCoeff p i j *
        F i.1 i.2 * F j.1 j.2 := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    exact Fintype.sum_equiv e _ _ fun j => rfl
  rw [hsum]
  exact D.pair_decompose p F

end Ramification
end ArtinSpectralHeight.ASHBand
