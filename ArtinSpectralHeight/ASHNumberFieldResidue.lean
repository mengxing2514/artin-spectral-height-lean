import ArtinSpectralHeight.ASHPrimePowers
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int

/-!
# Residue components from integral number-field Galois data

Places are actual prime ideals of the integers above a rational prime.
The label of g is induced by reduction after g, with domain ideal g⁻¹v.
We use surjective reduction maps rather than separately assigning
embeddings to labels, which makes the required free residue action
a consequence of surjectivity.
-/
noncomputable section
open scoped NumberField Pointwise
open NumberField

namespace ArtinSpectralHeight.ASHResidue.NumberFieldData

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)]

local notation "G" => E ≃ₐ[ℚ] E
local notation "S" => 𝓞 E

noncomputable local instance galAct : MulSemiringAction G S :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ E S

private local instance galIsGroup : IsGaloisGroup G ℤ S :=
  IsGaloisGroup.of_isFractionRing G ℤ S ℚ E

def rationalIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

abbrev Place (p : ℕ) := (rationalIdeal p).primesOver S

variable {E}

private theorem rationalIdeal_ne_bot {p : ℕ} (hp : p.Prime) :
    rationalIdeal p ≠ ⊥ := by
  rw [rationalIdeal, ne_eq, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.ne_zero

omit [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)] in
theorem place_maximal {p : ℕ} (hp : p.Prime) (v : Place E p) :
    v.1.IsMaximal :=
  Ring.DimensionLEOne.maximalOfPrime (Ideal.ne_bot_of_mem_primesOver (rationalIdeal_ne_bot hp) v.2) v.2.1

omit [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)] in
theorem cardinality_residue_base {p : ℕ} (v : Place E p) :
    Nat.card (ℤ ⧸ v.1.under ℤ) = p := by
  have h : v.1.under ℤ = rationalIdeal p := (v.1.over_def (rationalIdeal p)).symm
  rw [h]
  exact Int.card_ideal_quot p

/-- The same pointwise Galois action on ideals, restricted to the
places above p. Its stabilizer agrees exactly with the ideal stabilizer. -/
def stabEquiv {p : ℕ} (v : Place E p) :
    MulAction.stabilizer G v ≃* MulAction.stabilizer G v.1 where
  toFun g := ⟨g, congrArg Subtype.val g.property⟩
  invFun g := ⟨g, Subtype.ext g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem stabEquiv_coe {p : ℕ} (v : Place E p) (g : MulAction.stabilizer G v) :
    ((stabEquiv v g : MulAction.stabilizer G v.1) : G) = (g : G) := rfl

/-- Reduction after g as a surjective ring map on the integers.
Its kernel is the literal source place g⁻¹v. -/
def reduction {p : ℕ} (v : Place E p) (g : G) :
    S →+* (S ⧸ v.1) :=
  (Ideal.Quotient.mk v.1).comp (MulSemiringAction.toRingEquiv G S g).toRingHom

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem reduction_apply {p : ℕ} (v : Place E p) (g : G) (x : S) :
    reduction v g x = Ideal.Quotient.mk v.1 (g • x) := rfl

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem reduction_surjective {p : ℕ} (v : Place E p) (g : G) :
    Function.Surjective (reduction v g) :=
  Ideal.Quotient.mk_surjective.comp (MulSemiringAction.toRingEquiv G S g).surjective

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem reduction_ker {p : ℕ} (v : Place E p) (g : G) :
    RingHom.ker (reduction v g) = (g⁻¹ • v).1 := by
  ext x
  rw [RingHom.mem_ker, reduction_apply, Ideal.Quotient.eq_zero_iff_mem]
  change _ ↔ x ∈ g⁻¹ • v.1
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]

/-- The actual decomposition homomorphism on the residue quotient. -/
def residueAction {p : ℕ} (v : Place E p) :
    MulAction.stabilizer G v →* RingAut (S ⧸ v.1) :=
  { toFun := fun g =>
      (Ideal.Quotient.stabilizerHom v.1 (rationalIdeal p) G (stabEquiv v g)).toRingEquiv
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := fun g h => by rw [map_mul, map_mul]; rfl }

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem residueAction_mk {p : ℕ} (v : Place E p) (g : MulAction.stabilizer G v) (x : S) :
    residueAction v g (Ideal.Quotient.mk v.1 x) = Ideal.Quotient.mk v.1 ((g : G) • x) := rfl

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- An arithmetic Frobenius lift exists for the actual extension of
rings of integers. The exponent for Q is the rational prime p. -/
theorem exists_frob {p : ℕ} (hp : p.Prime) (v : Place E p) :
    ∃ φ : MulAction.stabilizer G v, IsArithFrobAt ℤ (φ : G) v.1 := by
  let : v.1.IsMaximal := place_maximal hp v
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G v.1
  exact ⟨(stabEquiv v).symm ⟨g,hg.mem_stabilizer⟩, hg⟩

def frobenius {p : ℕ} (hp : p.Prime) (v : Place E p) : MulAction.stabilizer G v :=
  Classical.choose (exists_frob hp v)

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem frobenius_spec {p : ℕ} (hp : p.Prime) (v : Place E p) :
    IsArithFrobAt ℤ (frobenius hp v : G) v.1 :=
  Classical.choose_spec (exists_frob hp v)

omit [Fintype (E ≃ₐ[ℚ] E)] in
theorem residueAction_frob {p : ℕ} (hp : p.Prime) (v : Place E p) (x : S ⧸ v.1) :
    residueAction v (frobenius hp v) x = x ^ p := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [residueAction_mk]
  have e := (frobenius_spec hp v).mk_apply x
  rwa [cardinality_residue_base v] at e

/-- Actual reduced maps into the common reference quotient. Surjectivity
is retained so that the postcomposition action is free. -/
def SurjHom (p : ℕ) (v : Place E p) :=
  { f : S →+* (S ⧸ v.1) // Function.Surjective f }

instance (p : ℕ) (v : Place E p) : MulAction (RingAut (S ⧸ v.1)) (SurjHom p v) where
  smul r f := ⟨r.toRingHom.comp f.1, r.surjective.comp f.property⟩
  one_smul _f := Subtype.ext (RingHom.ext fun _ => rfl)
  mul_smul _r _s _f := Subtype.ext (RingHom.ext fun _ => rfl)

/-- Transporting all quotients to one chosen place yields a shared
residue field. The chosen transports are arbitrary isomorphisms of
the actual fields; the Frobenius exponent is unchanged. -/
def transported {p : ℕ} (v w : Place E p) (e : (S ⧸ v.1) ≃+* (S ⧸ w.1))
    (r : RingAut (S ⧸ v.1)) : RingAut (S ⧸ w.1) :=
  e.symm.trans (r.trans e)

omit [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)] in
theorem transported_apply {p : ℕ} (v w : Place E p) (e : (S ⧸ v.1) ≃+* (S ⧸ w.1))
    (r : RingAut (S ⧸ v.1)) (x : S ⧸ w.1) :
    transported v w e r x = e (r (e.symm x)) := rfl

def transport {p : ℕ} (v w : Place E p) (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) :
    RingAut (S ⧸ v.1) →* RingAut (S ⧸ w.1) where
  toFun := transported v w e
  map_one' := by ext x; simp [transported_apply]
  map_mul' r s := by
    ext x
    change e (r (s (e.symm x))) = e (r (e.symm (e (s (e.symm x)))))
    rw [e.symm_apply_apply]

omit [NumberField E] [IsGalois ℚ E] [Fintype (E ≃ₐ[ℚ] E)] in
theorem transport_injective {p : ℕ} (v w : Place E p) (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) :
    Function.Injective (transport v w e) := by
  intro r s h
  ext x
  have he := DFunLike.congr_fun h (e x)
  change e (r (e.symm (e x))) = e (s (e.symm (e x))) at he
  rw [e.symm_apply_apply] at he
  exact e.injective he

/-- The required ASH datum is no longer arbitrary residue-label
input: it is built from the decomposition action on the true quotients,
and from the arithmetic Frobenius just constructed. -/
def dataOf {p : ℕ} (hp : p.Prime) (v w : Place E p) (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) :
    @ArtinSpectralHeight.ASHResidue.Data G (Place E p) (RingAut (S ⧸ w.1)) (SurjHom p w) _ _ _ _ v where
  quotient := (transport v w e).comp (residueAction v)
  frob := frobenius hp v
  embed g := ⟨e.toRingHom.comp (reduction v g), e.surjective.comp (reduction_surjective v g)⟩
  compat d g := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    change e (Ideal.Quotient.mk v.1 (((d : G)*g) • x)) =
      e ((residueAction v d) (e.symm (e (Ideal.Quotient.mk v.1 (g • x)))))
    rw [e.symm_apply_apply, residueAction_mk, mul_smul]
  free r r' g h := by
    ext x
    let f := e.toRingHom.comp (reduction v g)
    have hf : Function.Surjective f := e.surjective.comp (reduction_surjective v g)
    obtain ⟨y,hy⟩ := hf x
    have H := RingHom.congr_fun (congrArg Subtype.val h) y
    change r (f y) = r' (f y) at H
    rwa [hy] at H

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- The residue Frobenius of the ASH data is x↦x^p, not its inverse. -/
theorem dataOf_frob_pow {p : ℕ} (hp : p.Prime) (v w : Place E p)
    (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) (x : S ⧸ w.1) :
    (dataOf hp v w e).quotient (dataOf hp v w e).frob x = x ^ p := by
  change e (residueAction v (frobenius hp v) (e.symm x)) = x ^ p
  rw [residueAction_frob hp v, map_pow, e.apply_symm_apply]

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- There is one explicit quotient transport for each pair of places,
obtained by the number-field Galois action on the actual ideals. -/
theorem exists_quotient_transport {p : ℕ} (v w : Place E p) :
    Nonempty ((S ⧸ v.1) ≃+* (S ⧸ w.1)) := by
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (rationalIdeal p) v.1 w.1 G
  exact ⟨(Ideal.Quotient.algEquivOfEqMap (rationalIdeal p)
    (MulSemiringAction.toAlgEquiv ℤ S g) hg.symm).toRingEquiv⟩

def quotientTransport {p : ℕ} (v w : Place E p) :
    (S ⧸ v.1) ≃+* (S ⧸ w.1) := (exists_quotient_transport v w).some

omit [Fintype (E ≃ₐ[ℚ] E)] in
/-- Exact equality to Mathlib's ambient inertia subgroup, not an
untracked identification with a kernel inside the decomposition group. -/
theorem dataOf_inertia {p : ℕ} (hp : p.Prime) (v w : Place E p)
    (e : (S ⧸ v.1) ≃+* (S ⧸ w.1)) :
    (dataOf hp v w e).inertia = v.1.inertia G := by
  let q := Ideal.Quotient.stabilizerHom v.1 (rationalIdeal p) G
  let k := (stabEquiv v).toMonoidHom
  have hk : (dataOf hp v w e).quotient.ker = q.ker.comap k := by
    ext d
    change (transport v w e) ((q (k d)).toRingEquiv) = 1 ↔ q (k d) = 1
    constructor
    · intro hd
      have he : (q (k d)).toRingEquiv = 1 := transport_injective v w e
        (hd.trans (map_one (transport v w e)).symm)
      ext x
      exact DFunLike.congr_fun he x
    · intro hd
      simp [hd, show (1 : ((S ⧸ v.1) ≃ₐ[ℤ ⧸ rationalIdeal p] (S ⧸ v.1))).toRingEquiv = 1 from rfl]
  unfold Data.inertia
  rw [hk, ← Ideal.Quotient.map_ker_stabilizer_subtype v.1 (rationalIdeal p) G]
  change ((q.ker.comap k).map (MulAction.stabilizer G v).subtype) = _
  ext g
  constructor
  · rintro ⟨h,hh,he⟩
    exact ⟨k h,hh,he⟩
  · rintro ⟨h,hh,he⟩
    refine ⟨(stabEquiv v).symm h, ?_, he⟩
    change k ((stabEquiv v).symm h) ∈ q.ker
    simpa [k] using hh

end ArtinSpectralHeight.ASHResidue.NumberFieldData
