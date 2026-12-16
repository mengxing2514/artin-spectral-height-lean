import ArtinSpectralHeight.Orders
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FunProp

/-!
# Passing from integral orders to signed real profiles

We first clear a common denominator. We then approximate each column by
rationals, subtracting the entire column error at one chosen nonzero
entry, if any. Thus zeros stay exactly zero, the zero-sum condition holds
on every approximating mesh, and the marked classes eventually stabilize.
The discontinuous at zero pairing rule is never treated as continuous
on the entire space.
-/

noncomputable section

open Filter
open scoped Topology
namespace ArtinSpectralHeight.Signed

/-- Positive common denominator of the n-th approximation. -/
def denominator (n : ℕ) : ℝ := (n : ℝ) + 1

theorem denominator_pos (n : ℕ) : 0 < denominator n := by
  unfold denominator
  positivity

theorem floor_approx (s : ℝ) :
    Tendsto (fun n : ℕ => (⌊denominator n * s⌋ : ℝ) / denominator n) atTop (𝓝 s) := by
  have hlow : Tendsto (fun n => s - 1 / denominator n) atTop (𝓝 s) := by
    simpa only [sub_zero, denominator] using
      (tendsto_const_nhds (x := s)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n
    have hd := denominator_pos n
    change s - 1 / denominator n ≤ (⌊denominator n * s⌋ : ℝ) / denominator n
    rw [le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith [Int.lt_floor_add_one (denominator n * s)]
  · intro n
    change (⌊denominator n * s⌋ : ℝ) / denominator n ≤ s
    rw [div_le_iff₀ (denominator_pos n), mul_comm s]
    exact Int.floor_le _

variable {G I : Type*} [Fintype G] [Fintype I]

theorem contact_continuous (C : Form G I) : Continuous (fun f => C f f) := by
  let L : (G → I → ℝ) →ₗ[ℝ] (G → I → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp C
  exact L.continuous_of_finiteDimensional.clm_apply continuous_id

theorem R_scale (w : I → ℝ) (f : G → I → ℝ) (a : ℝ) :
    R w (a • f) = a^2 * R w f := by
  simp only [R, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Same-class and different-class rules converge separately. The
assumption on the exact zeros is essential for this statement. -/
theorem B_limit (s t : ℕ → ℝ) (x y b c : ℝ)
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 y))
    (hz : x*y = 0 → ∀ n, s n*t n = 0) :
    Tendsto (fun n => B (s n) (t n) b c) atTop (𝓝 (B x y b c)) := by
  have hx : Tendsto (fun n => cross (s n) (t n) b c) atTop (𝓝 (cross x y b c)) :=
    tendsto_const_nhds.mul (((hs.div_const b).pow 2).add ((ht.div_const c).pow 2))
  rcases lt_trichotomy (x*y) 0 with h | h | h
  · rw [B, ite_eq_right (not_lt.mpr h.le)]
    apply hx.congr'
    filter_upwards [(hs.mul ht).eventually_lt_const h] with n hn
    exact (ite_eq_right (not_lt.mpr hn.le)).symm
  · rw [B, ite_eq_right (not_lt.mpr h.le)]
    apply hx.congr'
    filter_upwards with n
    exact (ite_eq_right (not_lt.mpr (hz h n).le)).symm
  · rw [B, ite_eq_left h]
    apply (hs.mul ht).neg.congr'
    filter_upwards [(hs.mul ht).eventually_const_lt h] with n hn
    exact (ite_eq_left hn).symm

theorem arch_limit (d : ArchData G I) (b : I → ℝ) (u : ℕ → G → I → ℝ)
    (f : G → I → ℝ) (hu : Tendsto u atTop (𝓝 f))
    (hz : ∀ g i, f g i = 0 → ∀ n, u n g i = 0) :
    Tendsto (fun n => arch d (u n) b) atTop (𝓝 (arch d f b)) := by
  have hu' (g : G) (i : I) : Tendsto (fun n => u n g i) atTop (𝓝 (f g i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu g) i
  have hd : Continuous (diagonal d) := by unfold diagonal; fun_prop
  have hr : Continuous (fun a => reflect d a b) := by unfold reflect cross; fun_prop
  unfold arch
  refine ((Tendsto.add ((hd.tendsto f).comp hu) ?_).add ((hr.tendsto f).comp hu)).div_const 2
  refine tendsto_finsetSum _ fun g _ => tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_
  apply B_limit _ _ _ _ _ _ (hu' g i) (hu' g j)
  intro h n
  rcases mul_eq_zero.mp h with hi | hj
  · rw [hz g i hi, zero_mul]
  · rw [hz g j hj, mul_zero]

variable [Nonempty G]

/-- Clear the common denominator of the rational profile without
requiring any rationality of the envelope. -/
theorem signed_scaled (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I)
    (hASH : IndependentOrders w δ C d) (f : G → I → ℝ) (b : I → ℝ)
    (hf : ∀ i, ∑ g, f g i = 0) (hb : ∀ g i, |f g i| ≤ b i)
    (k : ℝ) (hk : 0 < k) (z : G → I → ℤ) (hz : ∀ g i, k * f g i = (z g i : ℝ)) :
    C f f - δ / 2 * R w f ≤ arch d f b := by
  have hf' (i : I) : ∑ g, (k • f) g i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf, mul_zero]
  have hb' (g : G) (i : I) : |(k • f) g i| ≤ (k • b) i := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (hb g i) hk.le
  have h := signed_integer w δ C d hASH (k • f) (k • b) hf' hb'
    (fun g i => (z g i).natAbs) (by
      intro g i
      simp only [Pi.smul_apply, smul_eq_mul, hz, Nat.cast_natAbs, Int.cast_abs])
  simp only [arch_scale d f b k hk, R_scale, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hk)).mp
  linarith only [h]


omit [Fintype I] in
/-- Columnwise rational approximation with exact zero sums and zeros.
The correction is deliberately made *before* clearing the common
denominator and without enlarging the group of labels. -/
theorem integral_approximation (f : G → I → ℝ) (hf : ∀ i, ∑ g, f g i = 0) :
    ∃ (u : ℕ → G → I → ℝ) (z : ℕ → G → I → ℤ),
      Tendsto u atTop (𝓝 f) ∧
      (∀ n i, ∑ g, u n g i = 0) ∧
      (∀ g i, f g i = 0 → ∀ n, u n g i = 0) ∧
      (∀ n g i, denominator n * u n g i = (z n g i : ℝ)) := by
  classical
  have hp : ∀ i, ∃ g, f g i = 0 → ∀ h, f h i = 0 := by
    intro i
    by_cases h : ∃ g, f g i ≠ 0
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun h0 => False.elim (hg h0)⟩
    · push Not at h
      exact ⟨Classical.arbitrary G, fun _ => h⟩
  choose p hp using hp
  let y (n : ℕ) (g : G) (i : I) : ℤ := ⌊denominator n * f g i⌋
  let q (n : ℕ) (g : G) (i : I) : ℝ := (y n g i : ℝ) / denominator n
  let u (n : ℕ) (g : G) (i : I) : ℝ :=
    q n g i - if g = p i then ∑ h, q n h i else 0
  let z (n : ℕ) (g : G) (i : I) : ℤ :=
    y n g i - if g = p i then ∑ h, y n h i else 0
  have hq (g : G) (i : I) : Tendsto (fun n => q n g i) atTop (𝓝 (f g i)) :=
    floor_approx (f g i)
  have hy (n : ℕ) (g : G) (i : I) : denominator n * q n g i = (y n g i : ℝ) := by
    unfold q
    exact mul_div_cancel₀ _ (denominator_pos n).ne'
  refine ⟨u, z, tendsto_pi_nhds.mpr fun g => tendsto_pi_nhds.mpr fun i => ?_, ?_, ?_, ?_⟩
  · have hsum : Tendsto (fun n => ∑ h, q n h i) atTop (𝓝 (∑ h, f h i)) :=
      tendsto_finsetSum _ fun h _ => hq h i
    rw [hf] at hsum
    by_cases h : g = p i
    · simpa only [u, ite_eq_left h, sub_zero] using (hq g i).sub hsum
    · simpa only [u, ite_eq_right h, sub_zero] using hq g i
  · intro n i
    simp [u, Finset.sum_sub_distrib]
  · intro g i h n
    by_cases h' : g = p i
    · have hall := hp i (h' ▸ h)
      simp [u, q, y, hall]
    · simp [u, q, y, h, h']
  · intro n g i
    by_cases h : g = p i <;>
      simp only [u, z, h, ite_true, ite_false, mul_sub, Finset.mul_sum, hy, Int.cast_sub,
        Int.cast_sum, Int.cast_zero, mul_zero]

/-- Signed form for real step profiles. Strict domination is precisely
what the character application needs (choose B > r). The non-strict
limit, including vanishing envelope cells, is not needed here. -/
theorem signed_form (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I)
    (hASH : IndependentOrders w δ C d) (f : G → I → ℝ) (b : I → ℝ)
    (hf : ∀ i, ∑ g, f g i = 0) (hb : ∀ g i, |f g i| < b i) :
    C f f - δ / 2 * R w f ≤ arch d f b := by
  obtain ⟨u, z, hu, hu0, huz, hden⟩ := integral_approximation f hf
  have he : ∀ᶠ n in atTop, ∀ g i, |u n g i| < b i := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => ?_
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu g) i).abs.eventually_lt_const (hb g i)
  have hR : Continuous (R (G := G) w) := by unfold R; fun_prop
  have hl : Tendsto (fun n => C (u n) (u n) - δ / 2 * R w (u n)) atTop
      (𝓝 (C f f - δ / 2 * R w f)) :=
    (((contact_continuous C).tendsto f).comp hu).sub
      (tendsto_const_nhds.mul ((hR.tendsto f).comp hu))
  apply le_of_tendsto_of_tendsto hl (arch_limit d b u f hu huz)
  filter_upwards [he] with n hn
  exact signed_scaled w δ C d hASH (u n) b (hu0 n) (fun g i => (hn g i).le)
    (denominator n) (denominator_pos n) (z n) (hden n)

end ArtinSpectralHeight.Signed
