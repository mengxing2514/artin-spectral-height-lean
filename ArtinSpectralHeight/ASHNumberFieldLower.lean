import ArtinSpectralHeight.ASHNumberFieldWeights
import ArtinSpectralHeight.ASHLowerIdeal
import ArtinSpectralHeight.ASHLocalContact

/-!
# The finite lower ramification filtration on actual prime ideals

The m-th lower subgroup of the decomposition group of a nonzero prime
ideal P in the integers is defined by all integral congruences modulo
P^(m+1). The generic Krull-intersection lemma gives exact truncation,
not an additional uniformizer assumption. Every omitted group is
trivial, so its nonidentity contact weight and its different exponent
are both zero. Identifying completion evaluations with integral
congruences and the individual uniformizer-difference valuation are
separate local-field facts.
-/
noncomputable section
open scoped NumberField Pointwise Classical

namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)]

local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E
noncomputable local instance lowerGalAct : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S

private local instance galIsGroup : IsGaloisGroup G ℤ S :=
  IsGaloisGroup.of_isFractionRing G ℤ S ℚ E

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem truncation_exists {p : ℕ} (v : Place E p) :
    ∃ N, ∀ j ≥ N, @lowerGroup G S _ _ _ v.1 j = ⊥ := by
  let : FaithfulSMul G S := IsGaloisGroup.faithful ℤ
  exact lowerGroup_eventually_bot v.1 v.2.1.ne_top

def truncation {p : ℕ} (v : Place E p) : ℕ :=
  Classical.choose (truncation_exists E v)

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem truncation_spec {p : ℕ} (v : Place E p) :
    ∀ j ≥ truncation E v, @lowerGroup G S _ _ _ v.1 j = ⊥ :=
  Classical.choose_spec (truncation_exists E v)

def datumRamification {p : ℕ} (hp : p.Prime) (v w : Place E p)
    (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) :
    ASHBand.Ramification (dataOf hp v w e) where
  depth := truncation E v
  lower j := lowerGroup v.1 j
  lower_zero := by
    rw [dataOf_inertia hp v w e]
    exact lowerGroup_zero v.1
  lower_le j := by
    rw [dataOf_inertia hp v w e]
    exact lowerGroup_le_inertia v.1 j

attribute [local instance] PrimePlaces.placeAction PrimePlaces.residueGroup PrimePlaces.residueAction

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- An ideal-power congruence retained by the finite datum. -/
theorem datumRamification_lower_eq {p : ℕ} (hp : p.Prime) (v w : Place E p)
    (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) (j : Fin ((datumRamification E hp v w e).depth+1)) :
    (datumRamification E hp v w e).lower j = @lowerGroup G S _ _ _ v.1 j := rfl

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- Exactly every omitted index is the trivial group. -/
theorem datumRamification_omitted {p : ℕ} (hp : p.Prime) (v w : Place E p)
    (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) {j : ℕ} (hj : (datumRamification E hp v w e).depth < j) :
    @lowerGroup G S _ _ _ v.1 j = ⊥ :=
  truncation_spec E v j (show truncation E v ≤ j from hj.le)

def primeRamification {p : ℕ} (hp : p.Prime) (i : Fin (primePlaces E hp).count) :
    ASHBand.Ramification ((primePlaces E hp).data i) := by
  exact datumRamification E hp _ _ _

/-- Total arithmetic family, with the same irrelevant nonprime
default as allPrimePlaces. -/
def allRamification (p : ℕ) (i : Fin (allPrimePlaces E p).count) :
    ASHBand.Ramification ((allPrimePlaces E p).data i) := by
  by_cases hp : p.Prime
  · revert i
    rw [allPrimePlaces_prime E hp]
    exact primeRamification E hp
  · revert i
    have he : allPrimePlaces E p = primePlaces E Nat.prime_two := by
      rw [allPrimePlaces, dite_eq_right hp]
    rw [he]
    exact primeRamification E Nat.prime_two

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- The lower filtration vanishes at every unramified place, even
before truncation. -/
theorem lowerGroup_bot_of_not_dvd_discr {p : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ (NumberField.discr E).natAbs) (v : Place E p) (j : ℕ) :
    @lowerGroup G S _ _ _ v.1 j = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [← inertia_bot_of_not_dvd_discr E hp hd v]
  exact lowerGroup_le_inertia v.1 j

/-- Discriminant support for the exact, canonically truncated family. -/
theorem allRamification_lower_bot_of_not_dvd_discr {p : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ (NumberField.discr E).natAbs) (i : Fin (allPrimePlaces E p).count)
    (j : Fin ((allRamification E p i).depth+1)) :
    (allRamification E p i).lower j = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [← allPrimePlaces_inertia_bot_of_not_dvd_discr E hp hd i]
  exact (allRamification E p i).lower_le j

end ArtinSpectralHeight.ASHResidue.NumberFieldData