import ArtinSpectralHeight.ASHCyclicArtin

/-!
The first-jet and cyclic-cokernel comparisons use only the actual
evaluation maps and their principal kernels, not an assumed jet
isomorphism. The local evaluation and content laws remain external.
-/
noncomputable section
set_option maxHeartbeats 1500000
namespace ArtinSpectralHeight.Signed.ASHJet.Band

attribute [local instance] Band.aRing Band.sRing Band.algebra
variable {G I : Type} (b : Band G I)

/-- Primitive local inputs, before passing to any abstract jet quotient.
The active maps represent the componentwise Fontaine evaluations. -/
structure EvaluationInput where
  active : Fin b.slots → Bool
  O : Type
  [oRing : CommRing O]
  [oDomain : IsDomain O]
  oAlg : Fin b.slots → Algebra b.A O
  eval : ∀ i, @AlgHom b.A b.S O _ _ _ (Band.algebra b) (oAlg i)
  surj : ∀ i, active i = true → Function.Surjective (eval i)
  kernel : ∀ i, active i = true → RingHom.ker (@AlgHom.toRingHom b.A b.S O _ _ _ _ (oAlg i) (eval i)) = Ideal.span {b.parameter i}
  regular : ∀ i, active i = true → Function.Injective (b.parameter i * ·)
  inactive_unit : ∀ i, active i = false → IsUnit (b.parameter i)
  inactive_contacts : ∀ i j, active i = false → b.coefficient i j = 0 ∧ b.coefficient j i = 0
  cross_nonzero : ∀ i j, active i = true → j ≠ i → eval i (b.parameter j) ≠ 0
  value : Fin b.slots → O → ℝ
  mul : ∀ i x y, x ≠ 0 → y ≠ 0 → value i (x*y) = value i x + value i y
  one : ∀ i, value i 1 = 0
  cyclic_ok : ∀ i (x : O), x ≠ 0 →
    letI := oAlg i
    b.length.admissible (O ⧸ Ideal.span {x})
  cyclic_length : ∀ i (x : O), x ≠ 0 →
    letI := oAlg i
    b.length.value (O ⧸ Ideal.span {x}) = value i x
  contact : ∀ i j, active i = true → i ≠ j →
    value i (eval i (b.parameter j)) = if i < j then b.coefficient i j else b.coefficient j i

attribute [local instance] EvaluationInput.oRing EvaluationInput.oDomain

namespace EvaluationInput

variable {b} (D : b.EvaluationInput)

def firstJetEquiv (i : Fin b.slots) (hi : D.active i = true) :
    letI := D.oAlg i
    Jet (b.parameter i) 1 ≃ₐ[b.A] D.O := by
  letI := D.oAlg i
  exact
  (Ideal.quotientEquivAlgOfEq b.A (show Ideal.span {b.parameter i ^ 1} =
      RingHom.ker (D.eval i).toRingHom by rw [D.kernel i hi, pow_one])).trans
    (Ideal.quotientKerAlgEquivOfSurjective (D.surj i hi))

@[simp] theorem firstJetEquiv_mk (i : Fin b.slots) (hi : D.active i = true) (x : b.S) :
    D.firstJetEquiv i hi (Ideal.Quotient.mk _ x) = D.eval i x := by
  rfl

def cyclicQuotientEquiv (i : Fin b.slots) (hi : D.active i = true)
    (x : Jet (b.parameter i) 1) :
    (letI := D.oAlg i
    (Jet (b.parameter i) 1 ⧸ Ideal.span {x}) ≃ₐ[b.A]
      (D.O ⧸ Ideal.span {D.firstJetEquiv i hi x})) := by
  letI := D.oAlg i
  exact Ideal.quotientEquivAlg _ _ (D.firstJetEquiv i hi) (by rw [Ideal.map_span, Set.image_singleton]; rfl)

private theorem nonzeroParameter (i : Fin b.slots) (hi : D.active i = true) :
    b.parameter i ≠ 0 := by
  intro h
  have hne : (1 : b.S) ≠ 0 := by
    intro he
    exact (one_ne_zero : (1 : D.O) ≠ 0) (by simpa using congrArg (D.eval i) he)
  apply hne
  exact D.regular i hi (by simp [h])

theorem primeParameter (i : Fin b.slots) (hi : D.active i = true) :
    Prime (b.parameter i) := by
  apply (Ideal.span_singleton_prime (D.nonzeroParameter i hi)).mp
  rw [← D.kernel i hi]
  letI := D.oAlg i
  exact RingHom.ker_isPrime (D.eval i).toRingHom

theorem notDvdParameter (i j : Fin b.slots) (hi : D.active i = true) (hij : j ≠ i) :
    ¬ b.parameter i ∣ b.parameter j := by
  intro h
  apply D.cross_nonzero i j hi hij
  letI := D.oAlg i
  change b.parameter j ∈ RingHom.ker (D.eval i).toRingHom
  rw [D.kernel i hi, Ideal.mem_span_singleton]
  exact h

private theorem active_of_prime (i : Fin b.slots) (hi : Prime (b.parameter i)) :
    D.active i = true :=
  Bool.eq_true_of_not_eq_false fun h => hi.not_isUnit (D.inactive_unit i h)

private theorem active_of_jet_nonzero (i : Fin b.slots) (x : Jet (b.parameter i) 1)
    (hx : x ≠ 0) : D.active i = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  have : Subsingleton (Jet (b.parameter i) 1) :=
    Ideal.Quotient.subsingleton_iff.mpr (by simpa using Ideal.span_singleton_eq_top.mpr (D.inactive_unit i h))
  exact hx (Subsingleton.elim _ _)

def jetValue (i : Fin b.slots) (x : Jet (b.parameter i) 1) : ℝ :=
  if h : D.active i = true then D.value i (D.firstJetEquiv i h x) else 0

theorem jetValue_active (i : Fin b.slots) (hi : D.active i = true) (x : Jet (b.parameter i) 1) :
    D.jetValue i x = D.value i (D.firstJetEquiv i hi x) := dite_eq_left hi

def toCyclicValuations
    (admissible_iso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      [Module b.A X] [Module b.A Y], (X ≃ₗ[b.A] Y) →
      b.length.admissible X → b.length.admissible Y) :
    b.CyclicValuationsWithUnits where
  primeOrUnit i := by
    cases h : D.active i
    · exact Or.inl (D.inactive_unit i h)
    · exact Or.inr (D.primeParameter i h)
  zero_of_unit i j hu := by
    cases h : D.active i
    · exact D.inactive_contacts i j h
    · exact False.elim ((D.primeParameter i h).not_isUnit hu)
  regular i := by
    cases h : D.active i
    · intro x y he
      exact (D.inactive_unit i h).mul_left_cancel he
    · exact D.regular i h
  distinct i j hp h := D.notDvdParameter i j (D.active_of_prime i hp) h
  val := D.jetValue
  mul i x y hx hy := by
    have h := D.active_of_jet_nonzero i x hx
    rw [D.jetValue_active i h, D.jetValue_active i h, D.jetValue_active i h, map_mul]
    exact D.mul i _ _ (by simpa using hx) (by simpa using hy)
  one i := by
    by_cases h : D.active i = true <;> simp [jetValue, h, D.one]
  nonzero_mul i x y hx hy := by
    have h := D.active_of_jet_nonzero i x hx
    intro he
    have hc := congrArg (D.firstJetEquiv i h) he
    rw [map_mul, map_zero] at hc
    have hx' : D.firstJetEquiv i h x ≠ 0 := by simpa using hx
    have hy' : D.firstJetEquiv i h y ≠ 0 := by simpa using hy
    exact mul_ne_zero hx' hy' hc
  one_ne_zero i hp := by
    intro he
    exact (one_ne_zero : (1 : D.O) ≠ 0) (by simpa using congrArg (D.firstJetEquiv i (D.active_of_prime i hp)) he)
  cyclic_ok i x hx := by
    have h := D.active_of_jet_nonzero i x hx
    letI := D.oAlg i
    let e := D.cyclicQuotientEquiv i h x
    exact admissible_iso e.symm.toLinearEquiv (D.cyclic_ok i _ (by simpa using hx))
  cyclic_length i x hx := by
    have h := D.active_of_jet_nonzero i x hx
    letI := D.oAlg i
    rw [D.jetValue_active i h, b.length.iso (D.cyclicQuotientEquiv i h x).toLinearEquiv]
    exact D.cyclic_length i _ (by simpa using hx)
  coefficient i j hij := by
    cases h : D.active i
    · have hz := D.inactive_contacts i j h
      simp [jetValue, h, hz.1, hz.2]
    · rw [D.jetValue_active i h, D.firstJetEquiv_mk i h]
      exact D.contact i j h hij

def toArithmeticCyclicInput
    (hexact : ExactAdditive b.length)
    (hiso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      [Module b.A X] [Module b.A Y], (X ≃ₗ[b.A] Y) →
      b.length.admissible X → b.length.admissible Y) : b.ArithmeticCyclicInput :=
  ⟨D.toCyclicValuations hiso, hexact, hiso⟩

#print axioms toArithmeticCyclicInput
end EvaluationInput
end ArtinSpectralHeight.Signed.ASHJet.Band
