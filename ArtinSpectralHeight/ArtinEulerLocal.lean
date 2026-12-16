import ArtinSpectralHeight.EulerPacket
import ArtinSpectralHeight.Inertia
import Mathlib.GroupTheory.OrderOfElement

/-!
# Local Frobenius powers and invariance of packet traces

Restriction to inertia invariants commutes with powers. Changing a
lift by right multiplication in inertia preserves every power trace;
simultaneous conjugation of inertia and the lift likewise preserves the
trace. These arguments use the complete coset also at ramified primes.
-/

noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.Inertia

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] [Fintype G] in
theorem fixedAction_pow (ρ : Representation ℂ G V) (H : Subgroup G) {t : G}
    (hn : ∀ h : H, t⁻¹*(h:G)*t ∈ H) (k : ℕ)
    (hk : ∀ h : H, (t^k)⁻¹*(h:G)*t^k ∈ H) :
    (fixedAction ρ H t hn)^k = fixedAction ρ H (t^k) hk := by
  unfold fixedAction
  rw [Module.End.pow_restrict]
  ext x
  simp only [← map_pow]

omit [FiniteDimensional ℂ V] in
theorem fixedAction_hasFiniteOrder (ρ : Representation ℂ G V)
    (H : Subgroup G) {t : G} (hn : ∀ h : H, t⁻¹*(h:G)*t ∈ H) :
    ∃ n : ℕ, n ≠ 0 ∧ (fixedAction ρ H t hn)^n = 1 := by
  refine ⟨orderOf t, (orderOf_pos t).ne', ?_⟩
  unfold fixedAction
  rw [Module.End.pow_restrict]
  ext x
  simp only [← map_pow, pow_orderOf_eq_one, map_one, LinearMap.restrict_apply,
    Module.End.one_apply]

omit [FiniteDimensional ℂ V] [Fintype G] in
/-- Replacing a Frobenius element by another member of its right coset
does not change its inertia-invariant action. -/
theorem fixedAction_eq_of_rightCoset (ρ : Representation ℂ G V)
    (H : Subgroup G) {t u : G}
    (ht : ∀ h : H, t⁻¹*(h:G)*t ∈ H) (hu : ∀ h : H, u⁻¹*(h:G)*u ∈ H)
    (h : t⁻¹*u ∈ H) :
    fixedAction ρ H t ht = fixedAction ρ H u hu := by
  ext x
  have hx : ρ (t⁻¹*u) (x : V) = x := x.property ⟨_,h⟩
  change ρ t (x : V) = ρ u (x : V)
  calc
    _ = ρ t (ρ (t⁻¹*u) (x : V)) := by rw [hx]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

def cosetCharacterAverage (χ : G → ℂ) (H : Subgroup G) (t : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ h : H, χ (t*(h:G))

omit [FiniteDimensional ℂ V] in
/-- The average is unchanged under simultaneously conjugating the
subgroup and the representative. -/
theorem cosetCharacterAverage_conj (ρ : Representation ℂ G V)
    (H : Subgroup G) (τ t : G) :
    cosetCharacterAverage ρ.character (H.map (MulAut.conj τ).toMonoidHom) (τ*t*τ⁻¹) =
      cosetCharacterAverage ρ.character H t := by
  let e : H ≃* H.map (MulAut.conj τ).toMonoidHom := H.equivMapOfInjective (MulAut.conj τ).toMonoidHom
    (MulAut.conj τ).injective
  have hcard : Nat.card (H.map (MulAut.conj τ).toMonoidHom) = Nat.card H := Nat.card_congr e.symm.toEquiv
  unfold cosetCharacterAverage
  rw [hcard]
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun h => ?_
  have he : ((e h) : G) = τ * (h : G) * τ⁻¹ :=
    Subgroup.coe_equivMapOfInjective_apply H (MulAut.conj τ).toMonoidHom
      (MulAut.conj τ).injective h
  change ρ.character (t * (h : G)) = ρ.character ((τ*t*τ⁻¹)*((e h : H.map (MulAut.conj τ).toMonoidHom) : G))
  rw [he]
  have hh : (τ * t * τ⁻¹) * (τ * (h : G) * τ⁻¹) = τ * (t * (h : G)) * τ⁻¹ := by group
  rw [hh, ρ.char_conj]

end ArtinSpectralHeight.Inertia

#print axioms ArtinSpectralHeight.Inertia.fixedAction_hasFiniteOrder
#print axioms ArtinSpectralHeight.Inertia.cosetCharacterAverage_conj
