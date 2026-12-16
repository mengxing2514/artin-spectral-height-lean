import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants

/-!
# The finite-group invariants step in Artin induction

Horawa's explicit induction on equivariant functions (Definition 5.7)
is Mathlib's coinduced representation. For finite groups this is the
ordinary induced representation; the following evaluation-at-one
identity needs no finiteness at all.
-/

namespace ArtinSpectralHeight

variable {k H G V : Type*} [CommRing k] [Group H] [Group G]
  [AddCommGroup V] [Module k V]

/-- Frobenius reciprocity for the trivial character, by direct
evaluation of a fixed equivariant function at 1. -/
def coindInvariantsEquiv (φ : H →* G) (ρ : Representation k H V) :
    (Representation.coind φ ρ).invariants ≃ₗ[k] ρ.invariants where
  toFun f := ⟨f.val.val 1, fun h => by
    have hf := f.property (φ h)
    have he := congrArg (fun u : Representation.coindV φ ρ => u.val 1) hf
    change f.val.val (1 * φ h) = f.val.val 1 at he
    have hp := f.val.property h (1 : G)
    simp only [one_mul] at he
    change f.val.val (φ h * 1) = ρ h (f.val.val 1) at hp
    rw [mul_one, he] at hp
    exact hp.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨⟨fun _ => v.val, fun h _ => (v.property h).symm⟩,
    fun g => by
      apply Subtype.ext
      funext x
      rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    have hf := f.property g
    have hf' := congrArg (fun u : Representation.coindV φ ρ => u.val 1) hf
    change f.val.val (1 * g) = f.val.val 1 at hf'
    simpa only [one_mul] using hf'.symm
  right_inv _ := rfl

/-- The induced character has no trivial constituent if the original
representation had zero invariants; Maschke then provides the
constituent list used in the classical Artin product. -/
theorem coind_invariants_eq_bot (φ : H →* G) (ρ : Representation k H V)
    (hρ : ρ.invariants = ⊥) : (Representation.coind φ ρ).invariants = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hzero : coindInvariantsEquiv φ ρ ⟨x,hx⟩ = 0 := by
    apply Subtype.ext
    exact (Submodule.mem_bot k).mp
      (hρ ▸ (coindInvariantsEquiv φ ρ ⟨x,hx⟩).property)
  have hzero' : (⟨x,hx⟩ : (Representation.coind φ ρ).invariants) = 0 :=
    (coindInvariantsEquiv φ ρ).injective (by simpa only [map_zero] using hzero)
  exact (Submodule.mem_bot k).mpr (congrArg Subtype.val hzero')

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.coindInvariantsEquiv
#print axioms ArtinSpectralHeight.coind_invariants_eq_bot
