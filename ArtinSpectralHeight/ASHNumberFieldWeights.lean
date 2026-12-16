import ArtinSpectralHeight.ASHNumberFieldResidue
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.FieldTheory.Perfect
/-!
# Canonical local weights and ASH packet data

The degree identity for a Galois extension of Dedekind domains gives
the sum-one condition in the ASH weights at every rational prime.
-/
noncomputable section
open scoped NumberField Pointwise
open NumberField

namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)]

local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E

noncomputable local instance weightGalAct : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S

private local instance galIsGroup : IsGaloisGroup G ℤ S :=
  IsGaloisGroup.of_isFractionRing G ℤ S ℚ E

noncomputable local instance placeFintype (p : ℕ) : Fintype (Place E p) :=
  let h : ((rationalIdeal p).primesOver (𝓞 E)).Finite :=
    Algebra.QuasiFinite.finite_primesOver (rationalIdeal p)
  h.fintype

omit [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)] in
theorem place_nonempty {p : ℕ} (hp : p.Prime) : Nonempty (Place E p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : (rationalIdeal p).IsPrime := (Int.ideal_span_isMaximal_of_prime p).isPrime
  infer_instance

def referencePlace {p : ℕ} (hp : p.Prime) : Place E p := (place_nonempty E hp).some

def placeWeight {p : ℕ} (v : Place E p) : ℝ :=
  ((v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ : ℕ) : ℝ) / (Fintype.card G : ℝ)

omit [IsGalois ℚ E] in
theorem placeWeight_nonneg {p : ℕ} (v : Place E p) : 0 ≤ placeWeight E v := by
  unfold placeWeight
  positivity

theorem placeWeight_total {p : ℕ} (hp : p.Prime) : ∑ v : Place E p, placeWeight E v = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : (rationalIdeal p).IsPrime := (Int.ideal_span_isMaximal_of_prime p).isPrime
  have hsum : (∑ v : Place E p, v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ) = Nat.card G :=
    Ideal.sum_ramification_inertia_eq_card (rationalIdeal p) S
  have hsum' : (∑ v : Place E p, ((v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ : ℕ) : ℝ)) =
      (Fintype.card G : ℝ) := by
    simp only [← Nat.cast_sum, hsum, Nat.card_eq_fintype_card]
  simp only [placeWeight, ← Finset.sum_div, hsum']
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def primePlaces {p : ℕ} (hp : p.Prime) : PrimePlaces G where
  P := Place E p
  R := RingAut (S ⧸ (referencePlace E hp).1)
  B := SurjHom p (referencePlace E hp)
  count := Fintype.card (Place E p)
  weight i := placeWeight E ((Fintype.equivFin (Place E p)).symm i)
  nonneg i := placeWeight_nonneg E _
  total := by
    rw [show (∑ i : Fin (Fintype.card (Place E p)),
      placeWeight E ((Fintype.equivFin (Place E p)).symm i)) = ∑ v : Place E p, placeWeight E v from
      Fintype.sum_equiv (Fintype.equivFin (Place E p)).symm _ _ fun _ => rfl]
    exact placeWeight_total E hp
  place := (Fintype.equivFin (Place E p)).symm
  data i := dataOf hp ((Fintype.equivFin (Place E p)).symm i)
    (referencePlace E hp) (quotientTransport ((Fintype.equivFin (Place E p)).symm i) (referencePlace E hp))

/-- The generic ambient interface takes a total prime-indexed family;
nonprime indices never carry a von Mangoldt contribution, so assign
the reference value at 2 rather than introduce another hypothesis. -/
def allPrimePlaces : ℕ → PrimePlaces G := fun p =>
  if hp : p.Prime then primePlaces E hp else primePlaces E Nat.prime_two

theorem allPrimePlaces_prime {p : ℕ} (hp : p.Prime) : allPrimePlaces E p = primePlaces E hp := by
  unfold allPrimePlaces
  rw [dite_eq_left hp]

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem card_inertia_eq_ramificationIdx {p : ℕ} (hp : p.Prime) (v : Place E p) :
    Nat.card (v.1.inertia G) = v.1.ramificationIdx ℤ := by
  let : Fact p.Prime := ⟨hp⟩
  let : (rationalIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : (rationalIdeal p).IsPrime := (inferInstance : (rationalIdeal p).IsMaximal).isPrime
  let : Finite (ℤ ⧸ rationalIdeal p) :=
    Nat.finite_of_card_ne_zero (by simpa [rationalIdeal, Int.card_ideal_quot] using hp.ne_zero)
  let : Finite ((rationalIdeal p).ResidueField) :=
    Finite.of_surjective _ ((rationalIdeal p).bijective_algebraMap_quotient_residueField).surjective
  let : PerfectField ((rationalIdeal p).ResidueField) := PerfectField.ofFinite
  rw [Ideal.card_inertia_eq_ramificationIdxIn (rationalIdeal p) v.1,
    Ideal.ramificationIdxIn_eq_ramificationIdx (rationalIdeal p) v.1 G]

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- A rational prime outside the discriminant has trivial inertia at
every actual place. This is the support criterion for the local
Hilbert different and the equal-frequency contact. -/
theorem inertia_bot_of_not_dvd_discr {p : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ (NumberField.discr E).natAbs) (v : Place E p) :
    v.1.inertia G = ⊥ := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hd' : ¬ (p : ℤ) ∣ NumberField.discr E := by
    intro h
    exact hd (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  let : Algebra.IsUnramifiedAt ℤ v.1 :=
    ((NumberField.not_dvd_discr_iff_forall_liesOver E S hp').mp hd')
      v.1 (place_maximal hp v) v.2.2
  apply Subgroup.eq_bot_of_card_eq
  rw [card_inertia_eq_ramificationIdx E hp v]
  exact Ideal.ramificationIdx_eq_one v.1 ℤ

theorem primePlaces_inertia_eq {p : ℕ} (hp : p.Prime) (i : Fin (primePlaces E hp).count) :
    ((primePlaces E hp).cosets 1).inertia i =
      (((Fintype.equivFin (Place E p)).symm i).1).inertia G := by
  exact dataOf_inertia hp _ _ _

/-- This is the adapter used to bound the set of possibly ramified
rational primes of the canonical family. -/
theorem allPrimePlaces_inertia_bot_of_not_dvd_discr {p : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ (NumberField.discr E).natAbs) :
    ∀ i, ((allPrimePlaces E p).cosets 1).inertia i = ⊥ := by
  rw [allPrimePlaces_prime E hp]
  intro i
  exact (primePlaces_inertia_eq E hp i).trans (inertia_bot_of_not_dvd_discr E hp hd _)

/-- The prime-place index in the ambient total family denotes the
actual ideal, using the checked equality at every prime. -/
def placeOf {p : ℕ} (hp : p.Prime) (i : Fin (allPrimePlaces E p).count) : Place E p :=
  (Fintype.equivFin (Place E p)).symm
    (Fin.cast (congrArg PrimePlaces.count (allPrimePlaces_prime E hp)) i)

theorem allPrimePlaces_weight_eq {p : ℕ} (hp : p.Prime) (i : Fin (allPrimePlaces E p).count) :
    (allPrimePlaces E p).weight i = placeWeight E (placeOf E hp i) := by
  have weightTransport (A B : PrimePlaces G) (e : A = B) (j : Fin A.count) :
      A.weight j = B.weight (Fin.cast (congrArg PrimePlaces.count e) j) := by
    subst B
    rfl
  exact weightTransport _ _ (allPrimePlaces_prime E hp) i

end ArtinSpectralHeight.ASHResidue.NumberFieldData
