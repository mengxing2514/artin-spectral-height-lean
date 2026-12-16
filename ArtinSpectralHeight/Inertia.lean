import ArtinSpectralHeight.Frobenius
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The inertia cosets and the Artin conductor

The finite data consist of lower ramification groups, local weights
and arithmetic Frobenius lifts. No local Euler-coefficient estimate is
assumed. The average of the character on each coset is proved to be
the trace on the inertia-fixed subspace, including at ramified primes.
-/

noncomputable section
open scoped Classical
open Module

namespace ArtinSpectralHeight.Inertia

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- The invariants for the representation restricted to H. -/
def fixedSpace (ρ : Representation ℂ G V) (H : Subgroup G) : Submodule ℂ V :=
  Representation.invariants (ρ.comp H.subtype)

def projector (ρ : Representation ℂ G V) (H : Subgroup G) : Module.End ℂ V :=
  (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h

theorem projector_mem (ρ : Representation ℂ G V) (H : Subgroup G) (v : V) :
    projector ρ H v ∈ fixedSpace ρ H := by
  intro h
  change ρ h (projector ρ H v) = _
  simp only [projector, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun u => ?_
  change ρ h (ρ u v) = ρ ((h : G) * u) v
  rw [map_mul]
  rfl

theorem projector_fix (ρ : Representation ℂ G V) (H : Subgroup G)
    (v : V) (hv : v ∈ fixedSpace ρ H) : projector ρ H v = v := by
  have hh : ∀ h : H, ρ h v = v := hv
  have hc : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  simp only [projector, LinearMap.smul_apply, LinearMap.sum_apply, hh, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [Fintype G] in
/-- A normalizing element, such as an arithmetic Frobenius lift to an
arbitrary nonnegative power, preserves the fixed subspace. -/
theorem stable_fixed (ρ : Representation ℂ G V) (H : Subgroup G) (t : G)
    (ht : ∀ h : H, t⁻¹ * (h : G) * t ∈ H) (v : V) (hv : v ∈ fixedSpace ρ H) :
    ρ t v ∈ fixedSpace ρ H := by
  intro h
  change ρ h (ρ t v) = ρ t v
  have he : ρ (t⁻¹ * (h : G) * t) v = v := hv ⟨_, ht h⟩
  calc
    _ = ρ ((h : G) * t) v := by rw [map_mul]; rfl
    _ = ρ (t * (t⁻¹ * (h : G) * t)) v := by rw [← mul_assoc, mul_inv_cancel_left]
    _ = ρ t v := by rw [map_mul, Module.End.mul_apply, he]

def fixedAction (ρ : Representation ℂ G V) (H : Subgroup G) (t : G)
    (ht : ∀ h : H, t⁻¹ * (h : G) * t ∈ H) : Module.End ℂ (fixedSpace ρ H) :=
  (ρ t).restrict (stable_fixed ρ H t ht)

variable [FiniteDimensional ℂ V]

/-- Trace cyclicity moves the projector onto the restricted space, where
it is the identity. No semisimplicity of the restricted action is required. -/
theorem trace_coset (ρ : Representation ℂ G V) (H : Subgroup G) (t : G)
    (ht : ∀ h : H, t⁻¹ * (h : G) * t ∈ H) :
    (Nat.card H : ℂ)⁻¹ * ∑ h : H, ρ.character (t * h) =
      LinearMap.trace ℂ (fixedSpace ρ H) (fixedAction ρ H t ht) := by
  let W := fixedSpace ρ H
  let L : V →ₗ[ℂ] W := LinearMap.codRestrict W (ρ t * projector ρ H)
    (fun v => stable_fixed ρ H t ht _ (projector_mem ρ H v))
  have hL : L.comp W.subtype = fixedAction ρ H t ht := by
    ext v
    change ρ t (projector ρ H v) = ρ t (v : V)
    rw [projector_fix ρ H _ v.property]
  calc
    _ = LinearMap.trace ℂ V (ρ t * projector ρ H) := by
      simp only [projector, mul_smul_comm, Finset.mul_sum, map_smul, map_sum,
        smul_eq_mul, Representation.character, map_mul]
    _ = LinearMap.trace ℂ W (L.comp W.subtype) :=
      LinearMap.trace_comp_comm' L W.subtype
    _ = _ := by rw [hL]

/-- Data over one rational prime and one exponent. The power of a lift
is retained, rather than replacing it with the full-space trace. -/
structure CosetFamily (G : Type) [Group G] [Fintype G] where
  count : ℕ
  n : Fin count → ℝ
  nonneg : ∀ v, 0 ≤ n v
  total : ∑ v, n v = 1
  inertia : Fin count → Subgroup G
  frob : Fin count → G
  power : ℕ
  normalizes : ∀ v (h : inertia v), (frob v ^ power)⁻¹ * (h : G) * (frob v ^ power) ∈ inertia v

def sigma (D : CosetFamily G) (t : G) : ℝ :=
  ∑ v, D.n v * ((Nat.card (D.inertia v) : ℝ)⁻¹ *
    ∑ h : D.inertia v, if D.frob v ^ D.power * (h : G) = t then (1 : ℝ) else 0)

theorem sigma_nonneg (D : CosetFamily G) (t : G) : 0 ≤ sigma D t := by
  refine Finset.sum_nonneg fun v _ => mul_nonneg (D.nonneg v) ?_
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem sigma_sum (D : CosetFamily G) : ∑ t, sigma D t = 1 := by
  rw [← D.total]
  unfold sigma
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hc : (Nat.card (D.inertia v) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α := D.inertia v)).ne'
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]

theorem coeff_sigma (χ : G → ℂ) (D : CosetFamily G) :
    Frobenius.coeff χ (sigma D) =
      ∑ v, (D.n v : ℂ) * ((Nat.card (D.inertia v) : ℂ)⁻¹ *
        ∑ h : D.inertia v, χ (D.frob v ^ D.power * (h : G))) := by
  unfold Frobenius.coeff sigma
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite Complex.ofReal, ite_mul]

def localTrace (ρ : Representation ℂ G V) (D : CosetFamily G) (v : Fin D.count) : ℂ :=
  LinearMap.trace ℂ (fixedSpace ρ (D.inertia v))
    (fixedAction ρ (D.inertia v) (D.frob v ^ D.power) (D.normalizes v))

theorem coeff_eq_trace (ρ : Representation ℂ G V) (D : CosetFamily G) (c : ℂ)
    (hc : ∀ v, localTrace ρ D v = c) :
    Frobenius.coeff ρ.character (sigma D) = c := by
  rw [coeff_sigma]
  calc
    _ = ∑ v, (D.n v : ℂ) * c := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [trace_coset ρ _ _ (D.normalizes v)]
      exact congrArg ((D.n v : ℂ) * ·) (hc v)
    _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, D.total, Complex.ofReal_one, one_mul]


/-- A complete finite listing of the lower ramification groups, allowing
padding by the identity subgroup. The index v ranges over all places
above all ramified primes; thus n_v is *not* globally normalized here. -/
structure LowerFamily (G : Type) [Group G] [Fintype G] where
  count : ℕ
  n : Fin count → ℝ
  nonneg : ∀ v, 0 ≤ n v
  logp : Fin count → ℝ
  logp_pos : ∀ v, 0 < logp v
  depth : Fin count → ℕ
  lower : (v : Fin count) → Fin (depth v + 1) → Subgroup G

/-- Indicator of one lower group *with the identity deleted*, so its sum
over levels gives the valuation multiplicity appearing in finite contacts. -/
def hit (H : Subgroup G) (t : G) : ℝ :=
  ∑ h : H, if (h : G) = t ∧ t ≠ 1 then (1 : ℝ) else 0

theorem hit_eq (H : Subgroup G) (t : G) : hit H t = if t ∈ H ∧ t ≠ 1 then 1 else 0 := by
  unfold hit
  by_cases ht : t ∈ H
  · rw [Finset.sum_eq_single (⟨t,ht⟩ : H)]
    · simp [ht]
    · intro u _ hu
      exact ite_eq_right fun h => hu (Subtype.ext h.1)
    · simp
  · rw [ite_eq_right (fun h => ht h.1)]
    refine Finset.sum_eq_zero fun u _ => ?_
    apply ite_eq_right
    rintro ⟨h, _⟩
    exact ht (h ▸ u.property)

def beta (D : LowerFamily G) (t : G) : ℝ :=
  ∑ v, D.n v * (D.logp v / (Nat.card (D.lower v 0) : ℝ) *
    ∑ j, hit (D.lower v j) t)

/-- The conductor exponent at v in lower numbering (Horawa, Def. 5.57).
The local field input identifies this weighted sum of the exponents with
log q; the identity below performs the complete character calculation. -/
def exponent (ρ : Representation ℂ G V) (D : LowerFamily G) (v : Fin D.count) : ℝ :=
  ∑ j, ((Nat.card (D.lower v j) : ℝ) / (Nat.card (D.lower v 0) : ℝ)) *
    ((finrank ℂ V : ℝ) - (finrank ℂ (fixedSpace ρ (D.lower v j)) : ℝ))

def conductor (ρ : Representation ℂ G V) (D : LowerFamily G) : ℝ :=
  ∑ v, D.n v * (D.logp v * exponent ρ D v)

theorem average_re_character (ρ : Representation ℂ G V) (H : Subgroup G) :
    ∑ h : H, (ρ.character h).re = (Nat.card H : ℝ) * (finrank ℂ (fixedSpace ρ H) : ℝ) := by
  have norm_one : ∀ h : H, (1 : G)⁻¹ * (h : G) * 1 ∈ H := fun h => by simp
  have hfix : fixedAction ρ H 1 norm_one = 1 := by
    ext x
    change ρ 1 (x : V) = (x : V)
    rw [map_one]
    rfl
  have he := trace_coset ρ H 1 norm_one
  simp only [one_mul, hfix, LinearMap.trace_one] at he
  have hc : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hsum := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) he
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hsum
  simpa [Complex.mul_re] using congrArg Complex.re hsum

theorem loss_hit (ρ : Representation ℂ G V) (H : Subgroup G) :
    (∑ t, hit H t * ((finrank ℂ V : ℝ) - (ρ.character t).re)) =
    (Nat.card H : ℝ) *
      ((finrank ℂ V : ℝ) - (finrank ℂ (fixedSpace ρ H) : ℝ)) := by
  let L (t : G) := (finrank ℂ V : ℝ) - (ρ.character t).re
  have h1 : L 1 = 0 := by simp [L]
  have he : (∑ t, hit H t * L t) = ∑ h : H, L h := by
    simp only [hit, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h : G)]
    · by_cases hh : (h : G) = 1
      · simp [hh, h1]
      · simp [hh]
    · intro t _ ht
      rw [ite_eq_right (fun h => ht h.1.symm), zero_mul]
    · simp
  change (∑ t, hit H t * L t) = _
  rw [he]
  simp only [L, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, nsmul_eq_mul, average_re_character]
  ring

/-- The factor β obtained directly from lower ramification-group contacts
produces the Artin conductor, not the field discriminant. This is the
second equality in the paper's inertia formula. -/
theorem logCond_beta (ρ : Representation ℂ G V) (D : LowerFamily G) :
    Frobenius.logCond ρ.character (finrank ℂ V) (beta D) = conductor ρ D := by
  unfold Frobenius.logCond beta conductor
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [loss_hit, exponent, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem beta_nonneg (D : LowerFamily G) (t : G) : 0 ≤ beta D t := by
  unfold beta
  refine Finset.sum_nonneg fun v _ => mul_nonneg (D.nonneg v)
    (mul_nonneg (div_nonneg (D.logp_pos v).le (Nat.cast_nonneg _)) ?_)
  exact Finset.sum_nonneg fun j _ => by rw [hit_eq]; split <;> norm_num

end ArtinSpectralHeight.Inertia
