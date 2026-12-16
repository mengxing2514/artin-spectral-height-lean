import ArtinSpectralHeight.ASHNumberFieldWeights

/-! Place weights agree with the cardinality of the genuine
decomposition stabilizer, divided by the degree of the field. -/
noncomputable section
open scoped NumberField Pointwise
namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)]
local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E
noncomputable local instance degreeGalAct : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S
private local instance : IsGaloisGroup G ℤ S :=
  IsGaloisGroup.of_isFractionRing G ℤ S ℚ E

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem stabilizer_card_eq_degree {p : ℕ} (hp : p.Prime) (v : Place E p) :
    Nat.card (MulAction.stabilizer G v) = v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ := by
  let : Fact p.Prime := ⟨hp⟩
  let : (rationalIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : (rationalIdeal p).IsPrime := (inferInstance : (rationalIdeal p).IsMaximal).isPrime
  let : Finite (ℤ ⧸ rationalIdeal p) :=
    Nat.finite_of_card_ne_zero (by simpa [rationalIdeal, Int.card_ideal_quot] using hp.ne_zero)
  let : Finite ((rationalIdeal p).ResidueField) :=
    Finite.of_surjective _ ((rationalIdeal p).bijective_algebraMap_quotient_residueField).surjective
  let : PerfectField ((rationalIdeal p).ResidueField) := PerfectField.ofFinite
  rw [Nat.card_congr (stabEquiv v).toEquiv, Ideal.card_stabilizer_eq (rationalIdeal p) v.1,
    Ideal.ramificationIdxIn_eq_ramificationIdx (rationalIdeal p) v.1 G,
    Ideal.inertiaDegIn_eq_inertiaDeg (rationalIdeal p) v.1 G]

theorem placeWeight_eq_stabilizer {p : ℕ} (hp : p.Prime) (v : Place E p) :
    placeWeight E v = ((Nat.card (MulAction.stabilizer G v) : ℕ) : ℝ) / (Module.finrank ℚ E : ℝ) := by
  rw [stabilizer_card_eq_degree E hp v, placeWeight]
  congr 1
  rw [← Nat.card_eq_fintype_card, IsGaloisGroup.card_eq_finrank G ℚ E]

end ArtinSpectralHeight.ASHResidue.NumberFieldData