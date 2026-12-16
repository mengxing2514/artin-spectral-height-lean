import ArtinSpectralHeight.ASHNumberFieldResidue

noncomputable section
open scoped NumberField Pointwise
namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E
noncomputable local instance : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S

/-- The actual embedding of the source residue field from the place
g⁻¹v, inducing reduction on the integers. -/
def sourceEmbedding {p : ℕ} (v : Place E p) (g : G) :
    (S ⧸ (g⁻¹ • v).1) →+* (S ⧸ v.1) :=
  Ideal.quotientMap v.1 (MulSemiringAction.toRingEquiv G S g).toRingHom (by
    intro x hx
    change g • x ∈ v.1
    change x ∈ g⁻¹ • v.1 at hx
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem] using hx)

theorem sourceEmbedding_mk {p : ℕ} (v : Place E p) (g : G) (x : S) :
    sourceEmbedding v g (Ideal.Quotient.mk (g⁻¹ • v).1 x) = reduction v g x :=
  rfl

theorem sourceEmbedding_surj {p : ℕ} (v : Place E p) (g : G) :
    Function.Surjective (sourceEmbedding v g) := by
  intro y
  obtain ⟨x,hx⟩ := reduction_surjective v g y
  exact ⟨Ideal.Quotient.mk (g⁻¹ • v).1 x,hx⟩

theorem sourceEmbedding_inj {p : ℕ} (v : Place E p) (g : G) :
    Function.Injective (sourceEmbedding v g) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [sourceEmbedding_mk, ← RingHom.mem_ker, reduction_ker] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

def sourceEquiv {p : ℕ} (v : Place E p) (g : G) :
    (S ⧸ (g⁻¹ • v).1) ≃+* (S ⧸ v.1) :=
  RingEquiv.ofBijective (sourceEmbedding v g) ⟨sourceEmbedding_inj v g, sourceEmbedding_surj v g⟩

theorem label_factors_through_source {p : ℕ} (hp : p.Prime) (v w : Place E p)
    (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) (g : G) :
    ((dataOf hp v w e).embed g).1 =
      (e.toRingHom.comp (sourceEquiv v g).toRingHom).comp (Ideal.Quotient.mk (g⁻¹ • v).1) :=
  RingHom.ext fun x => by rfl

end ArtinSpectralHeight.ASHResidue.NumberFieldData