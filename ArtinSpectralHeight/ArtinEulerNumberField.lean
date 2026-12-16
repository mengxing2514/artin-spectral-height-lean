import ArtinSpectralHeight.ArtinEulerLocal
import ArtinSpectralHeight.DeterminantEuler
import ArtinSpectralHeight.ASHNumberFieldWeights
import ArtinSpectralHeight.ASHNumberFieldFrobLifts

/-!
# The determinant model on a genuine number-field extension

Use the reference place over each rational prime. Its inertia is
Mathlib's actual subgroup, and its Frobenius is the arithmetic lift.
The choice of place and lift does not affect the trace, including
the ramified Euler factor.
-/

noncomputable section
open scoped NumberField Pointwise Classical

namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable {E V : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Fintype (E ≃ₐ[ℚ] E)] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E
private local instance galAction : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S
private local instance galIsGroup : IsGaloisGroup G ℤ S :=
  IsGaloisGroup.of_isFractionRing G ℤ S ℚ E
attribute [local instance] placeFintype

omit [Fintype G] in
private theorem primePlace_conj {p : ℕ} (v w : Place E p) :
    ∃ τ : G, τ • v = w := by
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (rationalIdeal p) v.1 w.1 G
  exact ⟨τ, Subtype.ext hτ⟩

omit [Fintype G] in
private theorem normalizes_inertia {p : ℕ} (hp : p.Prime) (v : Place E p)
    (u : MulAction.stabilizer G v) (a : ℕ) (h : v.1.inertia G) :
    ((u : G)^a)⁻¹ * (h : G) * (u : G)^a ∈ v.1.inertia G := by
  let A := dataOf hp v v (RingEquiv.refl _)
  have hI : A.inertia = v.1.inertia G := dataOf_inertia hp v v (RingEquiv.refl _)
  let h' : A.inertia := ⟨h, hI.symm ▸ h.property⟩
  let h'' : MulAction.stabilizer G v := ⟨h', A.inertia_subset_stabilizer h'.property⟩
  have hh := (A.mem_inertia_iff h'').1 h'.property
  have hk := (A.mem_inertia_iff ((u ^ a)⁻¹ * h'' * u ^ a)).mpr (by simp [hh])
  change ((u ^ a)⁻¹ * h'' * u ^ a : MulAction.stabilizer G v).val ∈ v.1.inertia G
  exact hI ▸ hk

/-- The actual inertia-invariant p-power trace, independent of the
chosen lift. -/
def referenceTrace (ρ : Representation ℂ G V) (p : Nat.Primes) (a : ℕ) : ℂ :=
  let v := referencePlace E p.property
  LinearMap.trace ℂ (Inertia.fixedSpace ρ (v.1.inertia G))
    (Inertia.fixedAction ρ (v.1.inertia G) ((frobenius p.property v : G)^a)
      (normalizes_inertia p.property v (frobenius p.property v) a))

private theorem trace_at_eq_reference (ρ : Representation ℂ G V)
    (p : Nat.Primes) (a : ℕ) (w : Place E p.val) :
    LinearMap.trace ℂ (Inertia.fixedSpace ρ (w.1.inertia G))
      (Inertia.fixedAction ρ (w.1.inertia G) ((frobenius p.property w : G)^a)
        (normalizes_inertia p.property w (frobenius p.property w) a)) =
    referenceTrace ρ p a := by
  let v := referencePlace E p.property
  obtain ⟨τ, hτ⟩ := primePlace_conj v w
  have hI : w.1.inertia G = (v.1.inertia G).map (MulAut.conj τ) := by
    have hv : τ • v.1 = w.1 := congrArg Subtype.val hτ
    rw [← hv, Ideal.inertia_smul]
  let u : MulAction.stabilizer G w :=
    ⟨τ * (frobenius p.property v : G) * τ⁻¹, by
      rw [MulAction.mem_stabilizer_iff]
      have hv := (MulAction.mem_stabilizer_iff.mp (frobenius p.property v).property)
      rw [← hτ]
      calc
        _ = ((τ * (frobenius p.property v : G) * τ⁻¹) * τ) • v := (mul_smul _ τ v).symm
        _ = (τ * (frobenius p.property v : G)) • v :=
          congrArg (fun q : G => q • v) (by group)
        _ = τ • v := (mul_smul _ _ _).trans (congrArg (τ • ·) hv)⟩
  have hu : IsArithFrobAt ℤ (u : G) w.1 := by
    have hv : τ • v.1 = w.1 := congrArg Subtype.val hτ
    rw [← hv]
    exact (frobenius_spec p.property v).conj τ
  have hcos := power_diff_mem_inertia p.property w u (frobenius p.property w) hu
    (frobenius_spec p.property w) a
  rw [← Inertia.fixedAction_eq_of_rightCoset ρ (w.1.inertia G)
    (normalizes_inertia p.property w u a)
    (normalizes_inertia p.property w (frobenius p.property w) a) hcos]
  unfold referenceTrace
  rw [← Inertia.trace_coset ρ _ _ (normalizes_inertia p.property w u a),
    ← Inertia.trace_coset ρ _ _ (normalizes_inertia p.property v (frobenius p.property v) a)]
  change Inertia.cosetCharacterAverage ρ.character (w.1.inertia G) ((u : G)^a) =
    Inertia.cosetCharacterAverage ρ.character (v.1.inertia G) ((frobenius p.property v : G)^a)
  have hConj : ((u : G)^a) = τ * ((frobenius p.property v : G)^a) * τ⁻¹ := by
    change ((MulAut.conj τ) (frobenius p.property v : G)) ^ a = _
    rw [← map_pow]
    rfl
  rw [hI, hConj]
  exact Inertia.cosetCharacterAverage_conj ρ (v.1.inertia G) τ _

/-- The weighted Frobenius packet computes the actual p-power trace of
the chosen reference place. The averaging over places does not change
it because all the separate traces have just been proved equal. -/
theorem coeff_packets_eq_reference (ρ : Representation ℂ G V)
    (p : Nat.Primes) (a : ℕ) (ha : a ≠ 0) :
    Frobenius.coeff ρ.character
      (Inertia.sigma (PrimePlaces.packets (allPrimePlaces E) (p.val^a))) =
        referenceTrace ρ p a := by
  rw [PrimePlaces.packets_prime_pow _ p.property ha, allPrimePlaces_prime E p.property]
  apply Inertia.coeff_eq_trace
  intro v
  let w := (Fintype.equivFin (Place E p.val)).symm v
  let D := (primePlaces E p.property).cosets a
  have hI : D.inertia v = w.1.inertia G :=
    dataOf_inertia p.property w (referencePlace E p.property) (quotientTransport w (referencePlace E p.property))
  have ht := Inertia.trace_coset ρ (D.inertia v) (D.frob v ^ D.power) (D.normalizes v)
  change Inertia.localTrace ρ D v = _
  unfold Inertia.localTrace
  rw [← ht]
  have hf : D.frob v ^ D.power = (frobenius p.property w : G)^a := rfl
  have ha' := trace_at_eq_reference ρ p a w
  rw [← Inertia.trace_coset ρ _ _ (normalizes_inertia p.property w (frobenius p.property w) a)] at ha'
  change Inertia.cosetCharacterAverage ρ.character (D.inertia v) (D.frob v ^ D.power) = _
  exact (congrArg₂ (Inertia.cosetCharacterAverage ρ.character) hI hf).trans ha'

/-- The conventional local determinant and actual packet traces share
the same restricted Frobenius operator at every prime. -/
def determinantEulerModel (ρ : Representation ℂ G V) :
    DeterminantEulerModel (packetAmp ρ.character
      (fun n => Inertia.sigma (PrimePlaces.packets (allPrimePlaces E) n))) where
  W p := Inertia.fixedSpace ρ ((referencePlace E p.property).1.inertia G)
  addGrp _ := inferInstance
  module _ := inferInstance
  finiteDimensional _ := inferInstance
  F p := let w := referencePlace E p.property
    Inertia.fixedAction ρ (w.1.inertia G) (frobenius p.property w : G)
      (by simpa using normalizes_inertia p.property w (frobenius p.property w) 1)
  orderFinite p := Inertia.fixedAction_hasFiniteOrder ρ _ _
  powTrace p k hk := by
    rw [packetAmp_hlocal, coeff_packets_eq_reference ρ p k hk,
      ArithmeticFunction.vonMangoldt_apply]
    have hpow : IsPrimePow (p.val ^ k) := (isPrimePow_pow_iff hk).mpr p.property.isPrimePow
    rw [ite_eq_left hpow, p.property.pow_minFac hk]
    congr 1
    unfold referenceTrace
    dsimp only
    rw [Inertia.fixedAction_pow]

end ArtinSpectralHeight.ASHResidue.NumberFieldData

#print axioms ArtinSpectralHeight.ASHResidue.NumberFieldData.coeff_packets_eq_reference
#print axioms ArtinSpectralHeight.ASHResidue.NumberFieldData.determinantEulerModel
