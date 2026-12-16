import ArtinSpectralHeight.ASHBandPairs

/-!
# The local scalar contact equals inertia plus Frobenius

This is the finite-place specialization of ASH (6.3), (6.17)–(6.19).
The low index is mapped to its exponent difference from the high
index; rigorous endpoint-zero extensions make the q-coefficients
independent of the auxiliary p-band number.
-/
noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

variable {G P R B : Type} [Group G] [Fintype G] [MulAction G P] [Group R]
  [MulAction R B] {v : P} {A : ASHResidue.Data (G := G) (R := R) (B := B) v}

namespace Ramification
variable (D : Ramification A)

def weightedMeshSum (p T : ℝ) (m M : ℕ) (f : G → Fin (m+1) → ℝ) : ℝ :=
  (∑ s : Fin M, ∑ g, ∑ h, D.aligned p g h s 0 *
    ∑ i, ∑ j, baseWidth T (Real.log p) m 0 s i j * (f g i * f h j)) / 2 +
  ∑ z : Fin M, ∑ s : Fin M, if s < z then
    ∑ g, ∑ h, D.aligned p g h s (z.val-s.val) *
      ∑ i, ∑ j, baseWidth T (Real.log p) m (z.val-s.val) z i j * (f g i * f h j)
    else 0

def inertiaCorr (p : ℝ) {I : Type} (f : G → I → ℝ) (i : I) : ℝ :=
  ∑ t, D.diagonal p t * ∑ g, f g i * f (t⁻¹*g) i

def frobCorr (a : ℕ) {I : Type} (f : G → I → ℝ) (i j : I) : ℝ :=
  ((Nat.card A.inertia : ℝ)⁻¹) *
    ∑ t : A.inertia, ∑ g, f g i * f (((A.frob : G)^a * (t : G))⁻¹*g) j

private theorem finSum_width' (T L : ℝ) (m a M : ℕ) (i j : Fin (m+1))
    (hL : 0 ≤ L) (hT : T ≤ (M : ℝ)*L) :
    ∑ z : Fin M, Real.exp (-(z.val : ℝ)*L) * baseWidth T L m a z i j =
      Overlap.q T m ((a : ℝ)*L) i j := by
  calc
    _ = ∑ z ∈ Finset.range M, Real.exp (-(z : ℝ)*L) * baseWidth T L m a z i j :=
      Fin.sum_univ_eq_sum_range (fun z : ℕ => Real.exp (-(z : ℝ)*L) * baseWidth T L m a z i j) M
    _ = _ := sum_discount_baseWidth T L m a M i j hL hT

private theorem highPartner_sum {M : ℕ} (z : Fin M) (F : ℕ → ℝ) (hz : F 0 = 0)
    (hF : ∀ a, z.val < a → F a = 0) :
    (∑ s : Fin M, if s < z then F (z.val - s.val) else 0) = ∑ a : Fin M, F a := by
  change (∑ s : Fin M, (fun s : ℕ => if s < z.val then F (z.val-s) else 0) (s : ℕ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => if s < z.val then F (z.val-s) else 0) M,
    Fin.sum_univ_eq_sum_range F M]
  classical
  let u := (Finset.range M).filter (fun s => s < z.val)
  let b := (Finset.range M).filter (fun a => 0 < a ∧ a ≤ z.val)
  have hᵤ : (∑ s ∈ Finset.range M, if s < z.val then F (z.val-s) else 0) =
      ∑ s ∈ u, F (z.val-s) := (Finset.sum_filter _ _).symm
  have hᵦ : (∑ a ∈ b, F a) = ∑ a ∈ Finset.range M, F a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with ha
    · rfl
    · by_cases hzero : a = 0
      · simpa [hzero] using hz.symm
      · exact (hF a (by omega)).symm
  rw [← hᵦ]
  change (∑ s ∈ Finset.range M, if s < z.val then F (z.val-s) else 0) = _
  rw [hᵤ]
  refine Finset.sum_bij (fun s _ => z.val-s) ?_ ?_ ?_ ?_
  · intro s hs
    have hs' := (Finset.mem_filter.1 hs).2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
  · intro s hs t ht he
    have h₁ := (Finset.mem_filter.1 hs).2
    have h₂ := (Finset.mem_filter.1 ht).2
    omega
  · intro a ha
    have h₁ := (Finset.mem_filter.1 ha).2
    refine ⟨z.val-a, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
  · intro _ _; rfl

theorem local_expand (p T : ℝ) (m M : ℕ) (hp : 1 < p)
    (hT : T ≤ (M : ℝ)*Real.log p) (f : G → Fin (m+1) → ℝ) :
    weightedMeshSum D p T m M f =
      (∑ i, Overlap.w T m i * D.inertiaCorr p f i)/2 +
        ∑ a : Fin M, if a.val = 0 then 0 else
          Real.log p * ∑ i, ∑ j, Overlap.q T m ((a.val : ℝ)*Real.log p) i j *
            frobCorr (A := A) a.val f i j := by
  have hp₀ : 0 < p := by linarith
  have hL : 0 ≤ Real.log p := (Real.log_pos hp).le
  unfold weightedMeshSum
  congr 1
  · congr 1
    have hdiag (s : Fin M) :
        (∑ g, ∑ h, D.aligned p g h s 0 *
            ∑ i, ∑ j, baseWidth T (Real.log p) m 0 s i j * (f g i * f h j)) =
          (p ^ s.val)⁻¹ * ∑ i, baseWidth T (Real.log p) m 0 s i i *
            D.inertiaCorr p f i := by
      have hd (g h : G) (i : Fin (m+1)) :
          (∑ j, baseWidth T (Real.log p) m 0 s i j * (f g i * f h j)) =
            baseWidth T (Real.log p) m 0 s i i * (f g i * f h i) := by
        rw [Finset.sum_eq_single i]
        · intro j _ hj
          rw [baseWidth_zero_off_diagonal T _ m s hj.symm, zero_mul]
        · simp
      simp_rw [hd, Finset.mul_sum]
      have hi (i : Fin (m+1)) :
          (∑ g, ∑ h, D.aligned p g h s 0 *
              (baseWidth T (Real.log p) m 0 s i i * (f g i * f h i))) =
            baseWidth T (Real.log p) m 0 s i i *
              ((p^s.val)⁻¹ * D.inertiaCorr p f i) := by
        calc
          _ = baseWidth T (Real.log p) m 0 s i i *
              (∑ g, ∑ h, D.aligned p g h s 0 * f g i * f h i) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
          _ = _ := by rw [D.inertia_step]; rfl
      let K := fun (g h : G) (i : Fin (m+1)) =>
        D.aligned p g h s 0 * (baseWidth T (Real.log p) m 0 s i i * (f g i * f h i))
      change (∑ g, ∑ h, ∑ i, K g h i) = _
      have hswap : (∑ g, ∑ h, ∑ i, K g h i) = ∑ g, ∑ i, ∑ h, K g h i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ g, ∑ h, D.aligned p g h s 0 *
        (baseWidth T (Real.log p) m 0 s i i * (f g i * f h i))) = _
      rw [hi]
      ring
    simp_rw [hdiag, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← discount_eq p hp₀, ← mul_assoc]
    rw [← Finset.sum_mul, finSum_width' T _ m 0 M i i hL hT]
    simp [Overlap.w]
  · have hoff (z s : Fin M) (hs : s < z) :
        (∑ g, ∑ h, D.aligned p g h s (z.val-s.val) *
            ∑ i, ∑ j, baseWidth T (Real.log p) m (z.val-s.val) z i j * (f g i * f h j)) =
          (p ^ z.val)⁻¹ * Real.log p * ∑ i, ∑ j,
            baseWidth T (Real.log p) m (z.val-s.val) z i j * frobCorr (A := A) (z.val-s.val) f i j := by
      have hs' : s.val < z.val := hs
      have hx : s.val + (z.val-s.val) = z.val := by omega
      simp_rw [Finset.mul_sum]
      have hi (i j : Fin (m+1)) :
          (∑ g, ∑ h, D.aligned p g h s (z.val-s.val) *
              (baseWidth T (Real.log p) m (z.val-s.val) z i j * (f g i * f h j))) =
            (p^z.val)⁻¹ * Real.log p *
              (baseWidth T (Real.log p) m (z.val-s.val) z i j *
                frobCorr (A := A) (z.val-s.val) f i j) := by
        calc
          _ = baseWidth T (Real.log p) m (z.val-s.val) z i j *
              (∑ g, ∑ h, D.aligned p g h s (z.val-s.val) * f g i * f h j) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
          _ = _ := by
            rw [D.gfrob_step p s (z.val-s.val) (by omega), hx]
            unfold unit frobCorr
            ring
      let K := fun (g h : G) (i j : Fin (m+1)) =>
        D.aligned p g h s (z.val-s.val) *
          (baseWidth T (Real.log p) m (z.val-s.val) z i j * (f g i * f h j))
      change (∑ g, ∑ h, ∑ i, ∑ j, K g h i j) = _
      have hswap : (∑ g, ∑ h, ∑ i, ∑ j, K g h i j) = ∑ g, ∑ i, ∑ h, ∑ j, K g h i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hswap₂ : (∑ g, ∑ h, ∑ j, K g h i j) = ∑ g, ∑ j, ∑ h, K g h i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap₂, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ g, ∑ h, D.aligned p g h s (z.val-s.val) *
        (baseWidth T (Real.log p) m (z.val-s.val) z i j * (f g i * f h j))) = _
      rw [hi]
    let F (z : Fin M) (a : ℕ) := if a = 0 then 0 else
      (p ^ z.val)⁻¹ * Real.log p * ∑ i, ∑ j,
        baseWidth T (Real.log p) m a z i j * frobCorr (A := A) a f i j
    have hF (z s : Fin M) :
        (if s < z then ∑ g, ∑ h, D.aligned p g h s (z.val-s.val) *
            ∑ i, ∑ j, baseWidth T (Real.log p) m (z.val-s.val) z i j * (f g i * f h j) else 0) =
        if s < z then F z (z.val-s.val) else 0 := by
      by_cases hs : s < z
      · have hsz : s.val < z.val := hs
        simp only [F, ite_eq_left hs, ite_eq_right (show z.val-s.val ≠ 0 by omega), hoff z s hs]
      · simp [hs]
    simp_rw [hF]
    have hZ (z : Fin M) : F z 0 = 0 := by simp [F]
    have hbig (z : Fin M) (a : ℕ) (ha : z.val < a) : F z a = 0 := by
      simp [F, pre_low_slot_empty T _ m a z _ _ hL ha]
    simp_rw [highPartner_sum _ _ (hZ _) (hbig _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val = 0
    · simp [F,ha]
    · simp only [F, ite_eq_right ha]
      simp_rw [← discount_eq p hp₀, mul_assoc, mul_left_comm _ (Real.log p), ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, finSum_width' T _ m a.val M i j hL hT]

end Ramification
end ArtinSpectralHeight.ASHBand
