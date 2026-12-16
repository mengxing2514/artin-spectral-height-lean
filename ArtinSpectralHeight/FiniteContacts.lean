import ArtinSpectralHeight.Inertia
import ArtinSpectralHeight.Coordinate

/-!
# Local normalization bridge for the unsigned height input

The higher-frequency contact has a unique orientation. At equal
frequencies we use ordered pairs and divide by two. This module turns
the raw averages over subgroups and place indices into the exact
bilinear contact argument of the signed construction. The external
local-field facts are still the ASH contact formula, the different
formula and the identification of the ramification filtration.
-/

noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.Inertia

variable {G J ι : Type} [Group G] [Fintype G]

/-- One test function evaluated on the lower ramification groups. -/
def lowerEval (D : LowerFamily G) (F : G → ℝ) : ℝ :=
  ∑ v, D.n v * (D.logp v / (Nat.card (D.lower v 0) : ℝ) *
    ∑ j, ∑ t : D.lower v j, if (t : G) = 1 then 0 else F t)

/-- One test function evaluated at a Frobenius coset. -/
def cosetEval (P : CosetFamily G) (F : G → ℝ) : ℝ :=
  ∑ v, P.n v * ((Nat.card (P.inertia v) : ℝ)⁻¹ *
    ∑ t : P.inertia v, F (P.frob v ^ P.power * t))

theorem sum_beta (D : LowerFamily G) (F : G → ℝ) :
    (∑ t, beta D t * F t) = lowerEval D F := by
  unfold beta lowerEval
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hit, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h : G)]
  · by_cases hh : (h : G) = 1 <;> simp [hh]
  · intro t _ ht
    rw [ite_eq_right (fun he => ht he.1.symm), zero_mul]
  · simp

theorem sum_sigma (P : CosetFamily G) (F : G → ℝ) :
    (∑ t, sigma P t * F t) = cosetEval P F := by
  unfold sigma cosetEval
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Different formula after omitting the identity in every lower group. -/
def different (D : LowerFamily G) : ℝ :=
  ∑ v, D.n v * (D.logp v / (Nat.card (D.lower v 0) : ℝ) *
    ∑ j, ((Nat.card (D.lower v j) : ℝ) - 1))

theorem sum_beta_different (D : LowerFamily G) :
    ∑ t, beta D t = different D := by
  have h := sum_beta D (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold lowerEval different
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  let H := D.lower v j
  have hone (t : H) : (if (t : G) = 1 then (0 : ℝ) else 1) =
      1 - (if t = 1 then (1 : ℝ) else 0) := by
    by_cases ht : t = 1
    · simp [ht]
    · have ht' : (t : G) ≠ 1 := fun he => ht (Subtype.ext he)
      simp [ht, ht']
  change (∑ t : H, if (t : G) = 1 then (0 : ℝ) else 1) = _
  simp only [hone, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, mul_one]
  rfl

/-- Reversing the orientation of an equal-frequency pair changes
nothing on the diagonal. No symmetry assumption on the Frobenius cosets. -/
theorem equal_orientation (t : G) (f : G → ℝ) :
    (∑ g, f g * f (t⁻¹ * g)) = ∑ g, f g * f (t * g) := by
  refine Fintype.sum_equiv (Equiv.mulLeft t⁻¹) _ _ fun g => ?_
  change _ = f (t⁻¹ * g) * f (t * (t⁻¹ * g))
  rw [mul_inv_cancel_left, mul_comm]

variable [Fintype J]

/-- The expression at a common partition, with no aggregate β or σ. -/
def rawContact (D : LowerFamily G) (P : ι → CosetFamily G) (l : ι → ℝ) (s : Finset ι)
    (w : J → ℝ) (q : ι → J → J → ℝ) (f : G → J → ℝ) : ℝ :=
  1 / 2 * (∑ i, w i * lowerEval D (fun t => ∑ g, f g i * f (t * g) i)) +
    ∑ a ∈ s, l a * ∑ i, ∑ j, q a i j *
      cosetEval (P a) (fun t => ∑ g, f g i * f (t⁻¹ * g) j)

theorem contact_eq_raw (D : LowerFamily G) (P : ι → CosetFamily G) (l : ι → ℝ)
    (s : Finset ι) (w : J → ℝ) (q : ι → J → J → ℝ) (f : G → J → ℝ) :
    Frobenius.contact (beta D) (fun a => sigma (P a)) l s w q f f =
      rawContact D P l s w q f := by
  rw [Frobenius.contact_apply, rawContact]
  simp only [sum_sigma, sum_beta]
  congr 1
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun F => w i * lowerEval D F)
    (funext fun t => equal_orientation t (fun g => f g i))

/-- Unsigned upstream input phrased on raw finite-place expressions only.
Arbitrary natural orders and arbitrary row assignments are required, not
just the ones that will be constructed from characters. -/
def LocalOrders (D : LowerFamily G) (P : ι → CosetFamily G) (l : ι → ℝ)
    (s : Finset ι) (w : J → ℝ) (q : ι → J → J → ℝ) (d : Signed.ArchData G J) : Prop :=
  ∃ (V₁ : Signed.ScalarVol G J) (V : Signed.RankTwoVol G J),
    (∀ a, V₁ a = rawContact D P l s w q (Signed.asReal a)) ∧ Signed.Presented V₁ V ∧
    ∀ (a : G → J → ℕ) (row : G → J → Bool) (b : J → ℝ),
      Signed.Stable w a row → (∀ g i, (a g i : ℝ) ≤ b i) →
        (V a row - rawContact D P l s w q (Signed.asReal a) / 2 -
          different D / 4 * Signed.R w (Signed.asReal a)) /
        (Fintype.card G : ℝ) ≤ Signed.unsignedArch d a row b / (2 * (Fintype.card G : ℝ))

theorem LocalOrders.toPresented {D : LowerFamily G} {P : ι → CosetFamily G} {l : ι → ℝ}
    {s : Finset ι} {w : J → ℝ} {q : ι → J → J → ℝ} {d : Signed.ArchData G J}
    (h : LocalOrders D P l s w q d) (hw : ∀ i, 0 ≤ w i) :
    Signed.PresentedOrders w (∑ t, beta D t)
      (Frobenius.contact (beta D) (fun a => sigma (P a)) l s w q) d := by
  obtain ⟨V₁, V, hs, hp, hh⟩ := h
  refine ⟨hw, V₁, V, ?_, hp, ?_⟩
  · intro a
    rw [contact_eq_raw]
    exact hs a
  · intro a row b hstable hbound
    rw [contact_eq_raw, sum_beta_different]
    exact hh a row b hstable hbound

end ArtinSpectralHeight.Inertia
