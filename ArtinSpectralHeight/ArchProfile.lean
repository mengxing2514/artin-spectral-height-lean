import ArtinSpectralHeight.ArchMatrix

/-!
# Combining the real and imaginary applications

The normalized squared-jump correction and the raw negative product have
an exact combined scalar kernel `2 cos(ωΔ) - 1` including the diagonal.
Reflection uses the row and column marginals of the embedding average.
-/

noncomputable section
open scoped ComplexConjugate
namespace ArtinSpectralHeight.Archimedean

variable {G : Type} {m : ℕ} {T ω B : ℝ}

def energy (u : ℂ) : ℝ := (u * conj u).re

def mixed (s t b c : ℝ) : ℝ := s*t - b*c/2 * (s/b - t/c)^2

abbrev pRe (χ : G → ℂ) (T ω : ℝ) (m : ℕ) := Frobenius.reProfile χ (Overlap.z T ω m)
abbrev pIm (χ : G → ℂ) (T ω : ℝ) (m : ℕ) := Frobenius.imProfile χ (Overlap.z T ω m)

theorem profile_dot (χ : G → ℂ) (T ω : ℝ) (g : G) (i j : Cells m) :
    pRe χ T ω m g i * pRe χ T ω m g j + pIm χ T ω m g i * pIm χ T ω m g j =
      energy (χ g) * (amp T m i * amp T m j *
        Real.cos (ω * (Overlap.grid T m i - Overlap.grid T m j))) := by
  let u := Overlap.grid T m i
  let v := Overlap.grid T m j
  have hφ : Mesh.phase ω u * conj (Mesh.phase ω v) = Mesh.phase ω (u-v) := by
    simpa only [sub_sub_cancel] using Overlap.phase_sub ω (u-v) u
  have hre : (Mesh.phase ω (u-v)).re = Real.cos (ω * (u-v)) := by
    rw [Mesh.phase, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hu : χ g * Overlap.z T ω m i * conj (χ g * Overlap.z T ω m j) =
      (χ g * conj (χ g)) * (((amp T m i * amp T m j : ℝ) : ℂ) * Mesh.phase ω (u-v)) := by
    rw [← hφ, Complex.ofReal_mul, Overlap.z, Overlap.z, map_mul, map_mul,
      Complex.conj_ofReal]
    dsimp only [amp, u, v]
    ring
  unfold pRe pIm Frobenius.reProfile Frobenius.imProfile
  rw [Frobenius.re_conj, hu, energy, Complex.mul_conj, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre]

theorem profile_sq (χ : G → ℂ) (T ω : ℝ) (g : G) (i : Cells m) :
    (pRe χ T ω m g i)^2 + (pIm χ T ω m g i)^2 = energy (χ g) * (amp T m i)^2 := by
  simpa only [sq, sub_self, mul_zero, Real.cos_zero, mul_one] using profile_dot χ T ω g i i

private theorem cross_pair_algebra {U V u v A D X Y : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hD : 0 < D) (hp : U^2 + V^2 = X * A^2)
    (hq : u^2 + v^2 = Y * D^2) :
    Signed.cross U u (B*A) (B*D) + Signed.cross V v (B*A) (B*D) =
      (X+Y)/2 * (A*D) := by
  unfold Signed.cross
  field_simp
  nlinarith only [congrArg (fun t => t * D^2) hp, congrArg (fun t => t * A^2) hq]

theorem cross_pair (χ : G → ℂ) (T ω : ℝ) (hB : 0 < B) (g h : G) (i j : Cells m) :
    Signed.cross (pRe χ T ω m g i) (pRe χ T ω m h j) (Overlap.b T B m i) (Overlap.b T B m j) +
    Signed.cross (pIm χ T ω m g i) (pIm χ T ω m h j) (Overlap.b T B m i) (Overlap.b T B m j) =
      (energy (χ g) + energy (χ h))/2 * (amp T m i * amp T m j) := by
  exact cross_pair_algebra hB (Real.exp_pos _) (Real.exp_pos _)
    (profile_sq χ T ω g i) (profile_sq χ T ω h j)

theorem mixed_eq (s t : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    mixed s t b c = 2 * (s*t) - Signed.cross s t b c := by
  unfold mixed Signed.cross
  field_simp
  ring

theorem mixed_pair (χ : G → ℂ) (T ω : ℝ) (hB : 0 < B) (g : G) (i j : Cells m) :
    mixed (pRe χ T ω m g i) (pRe χ T ω m g j) (Overlap.b T B m i) (Overlap.b T B m j) +
    mixed (pIm χ T ω m g i) (pIm χ T ω m g j) (Overlap.b T B m i) (Overlap.b T B m j) =
      energy (χ g) * coeff T m (test ω) i j := by
  have hb (k : Cells m) : 0 < Overlap.b T B m k := mul_pos hB (Real.exp_pos _)
  rw [mixed_eq _ _ (hb i) (hb j), mixed_eq _ _ (hb i) (hb j), coeff, test]
  linarith only [profile_dot χ T ω g i j, cross_pair χ T ω hB g g i j]

variable [Fintype G] {a : ℝ} {d : Signed.ArchData G (Cells m)}

theorem raw_matrix (hd : Reciprocal T a m d) (f : G → Cells m → ℝ) (b : Cells m → ℝ) :
    Signed.raw d f + Signed.correction d f b =
      ∑ g, ∑ i, ∑ j, entry T a m i j * mixed (f g i) (f g j) (b i) (b j) := by
  have he (i j : Cells m) : entry T a m i j =
      (if i = j then d.diag i else 0) - d.same i j := by
    by_cases h : i = j
    · subst j; rw [ite_eq_left rfl, hd.self_zero, sub_zero, hd.diagonal]
    · rw [ite_eq_right h, hd.distinct _ _ h, zero_sub, neg_neg]
  simp only [Signed.raw, Signed.diagonal, Signed.correction, he, sub_mul,
    Finset.sum_sub_distrib, mixed]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self,
    mul_zero, sub_zero, sq, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem raw_pair (hd : Reciprocal T a m d) (χ : G → ℂ) (hB : 0 < B) (ω : ℝ) :
    (Signed.raw d (pRe χ T ω m) + Signed.correction d (pRe χ T ω m) (Overlap.b T B m)) +
    (Signed.raw d (pIm χ T ω m) + Signed.correction d (pIm χ T ω m) (Overlap.b T B m)) =
    (∑ g, energy (χ g)) * (∑ i, ∑ j, entry T a m i j * coeff T m (test ω) i j) := by
  rw [raw_matrix hd, raw_matrix hd, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib, ← mul_add, mixed_pair χ T ω hB]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem marginals (R : G → G → ℝ) (hr : ∀ g, ∑ h, R g h = 1)
    (hc : ∀ h, ∑ g, R g h = 1) (E : G → ℝ) :
    (∑ g, ∑ h, R g h * ((E g + E h)/2)) = ∑ g, E g := by
  have hs : (∑ g, ∑ h, R g h * E g) = ∑ g, E g := by
    simp only [← Finset.sum_mul, hr, one_mul]
  have ht : (∑ g, ∑ h, R g h * E h) = ∑ g, E g := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, one_mul]
  simp only [← mul_div_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_div, hs, ht]
  ring

theorem reflect_pair (hd : Reciprocal T a m d) (χ : G → ℂ) (hB : 0 < B) (ω : ℝ) :
    Signed.reflect d (pRe χ T ω m) (Overlap.b T B m) +
    Signed.reflect d (pIm χ T ω m) (Overlap.b T B m) =
    (∑ g, energy (χ g)) * (∑ i, ∑ j, entryR T m i j * (amp T m i * amp T m j)) := by
  obtain ⟨R,hr,hc,hdR⟩ := hd.reflection
  rw [← marginals R hr hc (fun g => energy (χ g))]
  simp only [Signed.reflect, ← Finset.sum_add_distrib, ← mul_add, cross_pair χ T ω hB, hdR,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem energy_sum [Group G] {χ : G → ℂ} {r : ℝ} (hχ : Frobenius.Schur χ r) :
    (∑ g, energy (χ g)) = (Fintype.card G : ℝ) := by
  have h := congrArg Complex.re (hχ.correlation 1)
  simp only [inv_one, one_mul, Complex.re_sum, hχ.dim, Complex.re_ofReal_mul,
    Complex.ofReal_re, div_mul_cancel₀ _ hχ.rank_pos.ne'] at h
  exact h

end ArtinSpectralHeight.Archimedean
