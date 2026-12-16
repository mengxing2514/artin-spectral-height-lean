import ArtinSpectralHeight.Orders
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# Finite places: signed contacts, Schur averaging, and the different

All sums over the group in this file are *unnormalized*. The factor
`|G| / r` is recovered from Schur orthogonality and is canceled only at
the last step. Thus the two factors of 2 (ordered equal-height pairs,
and the normalization of the archimedean error) are visible separately.

The parameters β and σ record the weights of the inertia contacts and
the Frobenius cosets. See Inertia.lean for their arithmetic realization.
-/

noncomputable section
open scoped ComplexConjugate

namespace ArtinSpectralHeight.Frobenius

variable {G J ι : Type} [Group G] [Fintype G]

/-- Classical finite-group character inputs, in the normalization used below.
The shift is by the inverse on the left; the resulting character value is
χ(t), not its conjugate. -/
structure Schur (χ : G → ℂ) (r : ℝ) : Prop where
  rank_pos : 0 < r
  dim : χ 1 = (r : ℂ)
  zero_sum : ∑ g, χ g = 0
  norm_le : ∀ g, ‖χ g‖ ≤ r
  correlation : ∀ t : G,
    ∑ g, χ g * conj (χ (t⁻¹ * g)) =
      (((Fintype.card G : ℝ) / r : ℝ) : ℂ) * χ t

def reProfile (χ : G → ℂ) (z : J → ℂ) (g : G) (i : J) : ℝ := (χ g * z i).re
def imProfile (χ : G → ℂ) (z : J → ℂ) (g : G) (i : J) : ℝ := (χ g * z i).im

theorem reProfile_zero {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ) (i : J) :
    ∑ g, reProfile χ z g i = 0 := by
  rw [show (∑ g, reProfile χ z g i) = (∑ g, χ g * z i).re from
    (Complex.re_sum _ _).symm, ← Finset.sum_mul, hχ.zero_sum, zero_mul, Complex.zero_re]

theorem imProfile_zero {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ) (i : J) :
    ∑ g, imProfile χ z g i = 0 := by
  rw [show (∑ g, imProfile χ z g i) = (∑ g, χ g * z i).im from
    (Complex.im_sum _ _).symm, ← Finset.sum_mul, hχ.zero_sum, zero_mul, Complex.zero_im]

theorem profile_bound {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) {z : J → ℂ} {b : J → ℝ}
    (hb : ∀ i, r * ‖z i‖ < b i) (g : G) (i : J) : ‖χ g * z i‖ < b i := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hχ.norm_le g) (norm_nonneg _)).trans_lt (hb i)

/-- Character coefficient against a measure on the finite group. -/
def coeff (χ : G → ℂ) (σ : G → ℝ) : ℂ := ∑ t, (σ t : ℂ) * χ t

/-- Inertial loss, identified with the logarithmic Artin conductor in Inertia.lean. -/
def logCond (χ : G → ℂ) (r : ℝ) (β : G → ℝ) : ℝ :=
  ∑ t, β t * (r - (χ t).re)

variable [Fintype J]

def kernel (q : J → J → ℝ) (z : J → ℂ) : ℂ :=
  ∑ i, ∑ j, (q i j : ℂ) * (z i * conj (z j))

def mass (w : J → ℝ) (z : J → ℂ) : ℝ :=
  ∑ i, w i * (z i * conj (z i)).re

def primeSum (χ : G → ℂ) (σ : ι → G → ℝ) (l : ι → ℝ) (s : Finset ι)
    (q : ι → J → J → ℝ) (z : J → ℂ) : ℝ :=
  ∑ a ∈ s, l a * (coeff χ (σ a) * kernel (q a) z).re

abbrev Contact (G J : Type) :=
  (G → J → ℝ) →ₗ[ℝ] (G → J → ℝ) →ₗ[ℝ] ℝ

/-- One pair of mesh cells, with the ordered group shift dictated by the
finite-place contact formula. -/
def pair (t : G) (i j : J) : Contact G J :=
  LinearMap.mk₂ ℝ (fun f h => ∑ g, f g i * h (t⁻¹ * g) j)
    (by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c f h
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => mul_left_comm _ _ _)

def packet (σ : G → ℝ) (i j : J) : Contact G J :=
  ∑ t, σ t • pair t i j

def block (σ : G → ℝ) (q : J → J → ℝ) : Contact G J :=
  ∑ i, ∑ j, q i j • packet σ i j

/-- Equal frequencies count ordered contacts with weight 1/2; distinct
frequencies count the larger one first and have weight one. The different
term is subtracted separately in the signed-form theorem. -/
def contact (β : G → ℝ) (σ : ι → G → ℝ) (l : ι → ℝ) (s : Finset ι)
    (w : J → ℝ) (q : ι → J → J → ℝ) : Contact G J :=
  (1 / 2 : ℝ) • (∑ i, w i • packet β i i) +
    ∑ a ∈ s, l a • block (σ a) (q a)

theorem contact_apply (β : G → ℝ) (σ : ι → G → ℝ) (l : ι → ℝ) (s : Finset ι)
    (w : J → ℝ) (q : ι → J → J → ℝ) (f h : G → J → ℝ) :
    contact β σ l s w q f h =
      1 / 2 * (∑ i, w i * ∑ t, β t * ∑ g, f g i * h (t⁻¹ * g) i) +
      ∑ a ∈ s, l a * ∑ i, ∑ j, q a i j * ∑ t, σ a t * ∑ g, f g i * h (t⁻¹ * g) j := by
  simp only [contact, block, packet, pair, LinearMap.mk₂_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Add the real and imaginary applications *after* evaluating the real
bilinear form. No positivity or complex extension of that form is assumed. -/
def combo (χ : G → ℂ) (z : J → ℂ) : Contact G J →ₗ[ℝ] ℝ where
  toFun C := C (reProfile χ z) (reProfile χ z) + C (imProfile χ z) (imProfile χ z)
  map_add' _ _ := by simp only [LinearMap.add_apply]; ring
  map_smul' _ _ := by simp only [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add]

theorem re_conj (u v : ℂ) : u.re * v.re + u.im * v.im = (u * conj v).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [Fintype J] in
theorem combo_pair {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ) (t : G) (i j : J) :
    combo χ z (pair t i j) =
      (Fintype.card G : ℝ) / r * (χ t * (z i * conj (z j))).re := by
  change ((∑ g, (χ g * z i).re * (χ (t⁻¹ * g) * z j).re) +
    (∑ g, (χ g * z i).im * (χ (t⁻¹ * g) * z j).im)) = _
  rw [← Finset.sum_add_distrib]
  simp only [re_conj, map_mul]
  rw [← Complex.re_sum, ← Complex.re_ofReal_mul, ← mul_assoc, ← hχ.correlation,
      Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by ring

omit [Fintype J] in
theorem combo_packet {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ)
    (σ : G → ℝ) (i j : J) :
    combo χ z (packet σ i j) =
      (Fintype.card G : ℝ) / r * (coeff χ σ * (z i * conj (z j))).re := by
  simp only [packet, map_sum, map_smul, smul_eq_mul, combo_pair hχ, coeff,
    Finset.sum_mul, Complex.re_sum, Finset.mul_sum, mul_assoc, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem combo_block {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ)
    (σ : G → ℝ) (q : J → J → ℝ) :
    combo χ z (block σ q) =
      (Fintype.card G : ℝ) / r * (coeff χ σ * kernel q z).re := by
  simp only [block, map_sum, map_smul, smul_eq_mul, combo_packet hχ,
    kernel, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (coeff χ σ) (q i j : ℂ), Complex.re_ofReal_mul, mul_left_comm]

theorem combo_diagonal {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ)
    (β : G → ℝ) (w : J → ℝ) :
    combo χ z (∑ i, w i • packet β i i) =
      (Fintype.card G : ℝ) / r * (coeff χ β).re * mass w z := by
  simp only [map_sum, map_smul, smul_eq_mul, combo_packet hχ, mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.re_mul_ofReal, Complex.ofReal_re]
  ring

theorem R_profiles {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (z : J → ℂ) (w : J → ℝ) :
    Signed.R w (reProfile χ z) + Signed.R w (imProfile χ z) =
      (Fintype.card G : ℝ) / r * r * mass w z := by
  unfold Signed.R mass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := combo_pair hχ z 1 i i
  rw [hχ.dim, Complex.re_ofReal_mul] at h
  change (∑ g, reProfile χ z g i * reProfile χ z (1⁻¹ * g) i) +
    (∑ g, imProfile χ z g i * imProfile χ z (1⁻¹ * g) i) = _ at h
  simp only [inv_one, one_mul] at h
  rw [← mul_add]
  simp only [sq]
  rw [h]
  ring

omit [Group G] in
theorem logCond_eq (χ : G → ℂ) (r : ℝ) (β : G → ℝ) :
    logCond χ r β = (∑ t, β t) * r - (coeff χ β).re := by
  simp only [logCond, coeff, Complex.re_sum, Complex.re_ofReal_mul,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- The exact finite-mesh arithmetic identity prior to division by the group
size. This simultaneously accounts for the diagonal and the different. -/
theorem contact_reduction {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (β : G → ℝ)
    (σ : ι → G → ℝ) (l : ι → ℝ) (s : Finset ι) (w : J → ℝ) (q : ι → J → J → ℝ)
    (z : J → ℂ) :
    combo χ z (contact β σ l s w q) -
      (∑ t, β t) / 2 * (Signed.R w (reProfile χ z) + Signed.R w (imProfile χ z)) =
      (Fintype.card G : ℝ) / r *
        (primeSum χ σ l s q z - logCond χ r β / 2 * mass w z) := by
  have hoff : combo χ z (∑ a ∈ s, l a • block (σ a) (q a)) =
      (Fintype.card G : ℝ) / r * primeSum χ σ l s q z := by
    simp only [map_sum, map_smul, smul_eq_mul, combo_block hχ, primeSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [contact, map_add, map_smul, smul_eq_mul, combo_diagonal hχ, hoff,
    R_profiles hχ, logCond_eq]
  ring

def archSum (χ : G → ℂ) (z : J → ℂ) (d : Signed.ArchData G J) (b : J → ℝ) : ℝ :=
  2 / (Fintype.card G : ℝ) *
    (Signed.arch d (reProfile χ z) b + Signed.arch d (imProfile χ z) b)

end ArtinSpectralHeight.Frobenius
