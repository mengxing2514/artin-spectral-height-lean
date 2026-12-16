import ArtinSpectralHeight.ASHNumberFieldResidue

/-! A prime-power Frobenius coset does not depend on the lift,
and conjugating the place conjugates the packet. -/
noncomputable section
open scoped NumberField Pointwise Classical
namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E
noncomputable local instance liftGalAct : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S

/-- Arithmetic Frobenius elements act by the same p-power map on the
actual finite residue field, hence so do their a-th powers. -/
theorem same_power_lift {p : ℕ} (v : Place E p)
    (u t : MulAction.stabilizer G v)
    (hu : IsArithFrobAt ℤ (u : G) v.1) (ht : IsArithFrobAt ℤ (t : G) v.1)
    (a : ℕ) : residueAction v (u ^ a) = residueAction v (t ^ a) := by
  have h : residueAction v u = residueAction v t := by
    ext y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [residueAction_mk, residueAction_mk]
    exact (hu.mk_apply x).trans (ht.mk_apply x).symm
  rw [map_pow, map_pow,h]

/-- A difference of lifts in the ambient group belongs to the actual
inertia subgroup even after taking any prime-power exponent. -/
theorem power_diff_mem_inertia {p : ℕ} (hp : p.Prime) (v : Place E p)
    (u t : MulAction.stabilizer G v)
    (hu : IsArithFrobAt ℤ (u : G) v.1) (ht : IsArithFrobAt ℤ (t : G) v.1)
    (a : ℕ) : ((u : G) ^ a)⁻¹ * (t : G)^a ∈ v.1.inertia G := by
  let A := dataOf hp v v (RingEquiv.refl _)
  have h := same_power_lift v u t hu ht a
  have he : A.quotient ((u ^ a)⁻¹ * t^a) = 1 := by
    change (transport v v (RingEquiv.refl _)) (residueAction v ((u ^ a)⁻¹ * t^a)) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel, map_one]
  have hm := (A.mem_inertia_iff ((u ^ a)⁻¹ * t^a)).2 he
  rw [dataOf_inertia hp v v (RingEquiv.refl _)] at hm
  exact hm

end ArtinSpectralHeight.ASHResidue.NumberFieldData