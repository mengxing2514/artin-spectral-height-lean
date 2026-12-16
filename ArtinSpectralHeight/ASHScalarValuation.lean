import ArtinSpectralHeight.ASHScalarLayer

noncomputable section

namespace ArtinSpectralHeight.Signed.ASHJet

section TextualLength

variable {A : Type} [CommRing A]

/-- The paper's valuation content is additive in short exact sequences
on admissible modules (ASH Lemma 6.9, labelled lem:B2length). No
ordinary module-length assumption is made. -/
def ExactAdditive (L : LengthLaw A) : Prop :=
  ∀ {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    (i : X →ₗ[A] Y) (π : Y →ₗ[A] Z),
    Function.Injective i → Function.Exact i π → Function.Surjective π →
    L.admissible X → L.admissible Y → L.admissible Z →
    L.value Y = L.value X + L.value Z

end TextualLength

namespace Band

attribute [local instance] Band.aRing Band.sRing Band.algebra

variable {G I : Type}

/-- The sole discounted cyclic quotient length input, (6.4), after
identifying O_Cp with the first jet quotient. It excludes the zero
element, for which the torsion length statement would not apply. -/
structure CyclicValuationsWithUnits (b : Band G I) where
  primeOrUnit : ∀ i, IsUnit (b.parameter i) ∨ Prime (b.parameter i)
  zero_of_unit : ∀ i j, IsUnit (b.parameter i) → b.coefficient i j = 0 ∧ b.coefficient j i = 0
  regular : ∀ i, Function.Injective (b.parameter i * ·)
  distinct : ∀ i j, Prime (b.parameter i) → j ≠ i → ¬ b.parameter i ∣ b.parameter j
  val : ∀ i, Jet (b.parameter i) 1 → ℝ
  mul : ∀ i (x y : Jet (b.parameter i) 1), x ≠ 0 → y ≠ 0 →
    val i (x * y) = val i x + val i y
  one : ∀ i, val i 1 = 0
  nonzero_mul : ∀ i (x y : Jet (b.parameter i) 1), x ≠ 0 → y ≠ 0 → x * y ≠ 0
  one_ne_zero : ∀ i, Prime (b.parameter i) → (1 : Jet (b.parameter i) 1) ≠ 0
  cyclic_ok : ∀ i (x : Jet (b.parameter i) 1), x ≠ 0 →
    b.length.admissible (Jet (b.parameter i) 1 ⧸ Ideal.span {x})
  cyclic_length : ∀ i (x : Jet (b.parameter i) 1), x ≠ 0 →
    b.length.value (Jet (b.parameter i) 1 ⧸ Ideal.span {x}) = val i x
  coefficient : ∀ i j, i ≠ j →
    val i (Ideal.Quotient.mk _ (b.parameter j)) =
      if i < j then b.coefficient i j else b.coefficient j i


variable (b : Band G I) (u : b.CyclicValuationsWithUnits)

private theorem map_parameter_ne_zero (u : b.CyclicValuationsWithUnits) (i j : Fin b.slots) (hij : i ≠ j)
    (hi : Prime (b.parameter i)) :
    (Ideal.Quotient.mk _ (b.parameter j) : Jet (b.parameter i) 1) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one] at h
  exact u.distinct i j hi hij.symm h

private theorem val_prod (i : Fin b.slots) (F : Fin b.slots → Jet (b.parameter i) 1)
    (hi : Prime (b.parameter i))
    (a : Finset (Fin b.slots)) (h : ∀ j ∈ a, F j ≠ 0) :
    (∏ j ∈ a, F j) ≠ 0 ∧
      u.val i (∏ j ∈ a, F j) = ∑ j ∈ a, u.val i (F j) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simpa using And.intro (u.one_ne_zero i hi) (u.one i)
  | @insert j a hj ih =>
    have h₁ := h j (Finset.mem_insert_self j a)
    obtain ⟨hn, hv⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨u.nonzero_mul i _ _ h₁ hn, by rw [u.mul i _ _ h₁ hn, hv]⟩

private theorem val_pow (i : Fin b.slots) (hi : Prime (b.parameter i)) (x : Jet (b.parameter i) 1) (hx : x ≠ 0) (n : ℕ) :
    x ^ n ≠ 0 ∧ u.val i (x ^ n) = (n : ℝ) * u.val i x := by
  induction n with
  | zero => simp [u.one_ne_zero i hi, u.one i]
  | succ n ih =>
    rw [pow_succ]
    exact ⟨u.nonzero_mul i _ _ ih.1 hx, by rw [u.mul i _ _ ih.1 hx, ih.2]; push_cast; ring⟩

/-- Evaluate the remaining product and check all its factors have
nonzero image, including the empty-product case. The net value is
exactly the occurrence count used in the scalar pivot. -/
theorem evaluated_pivotFactor (q : Fin b.slots → ℕ) (i : Fin b.slots)
    (hi : Prime (b.parameter i)) :
    let x : Jet (b.parameter i) 1 := Ideal.Quotient.mk _ (pivotFactor b.parameter q i)
    x ≠ 0 ∧ u.val i x = b.pivotContact q i := by
  classical
  dsimp only
  rw [pivotFactor, map_prod]
  simp only [map_pow]
  let f : Fin b.slots → Jet (b.parameter i) 1 :=
    fun j => Ideal.Quotient.mk _ (b.parameter j)
  have hpow (j : Fin b.slots) (hj : j ≠ i) :=
    val_pow b u i hi (f j) (map_parameter_ne_zero b u i j hj.symm hi) (q j)
  obtain ⟨hn, hv⟩ := val_prod b u i (fun j => (f j) ^ q j) hi (Finset.univ.erase i)
    (fun j hj => (hpow j (Finset.ne_of_mem_erase hj)).1)
  refine ⟨hn, hv.trans ?_⟩
  have hcoeff (j : Fin b.slots) (hj : j ≠ i) :
      u.val i (f j ^ q j) = (if j < i then b.coefficient j i * (q j : ℝ) else 0) +
        (if i < j then b.coefficient i j * (q j : ℝ) else 0) := by
    rw [(hpow j hj).2, u.coefficient i j hj.symm]
    rcases lt_or_gt_of_ne hj with h | h
    · simp [h, not_lt_of_gt h, mul_comm]
    · simp [h, not_lt_of_gt h, mul_comm]
  rw [show (∑ j ∈ Finset.univ.erase i, u.val i (f j ^ q j)) =
      ∑ j ∈ Finset.univ.erase i, ((if j < i then b.coefficient j i * (q j : ℝ) else 0) +
        (if i < j then b.coefficient i j * (q j : ℝ) else 0)) by
      exact Finset.sum_congr rfl (fun j hj => hcoeff j (Finset.ne_of_mem_erase hj))]
  rw [Finset.sum_add_distrib]
  unfold pivotContact
  congr 1
  · exact Finset.sum_erase _ (by simp)
  · exact Finset.sum_erase _ (by simp)



private theorem unitJet (d : b.S) (h : IsUnit d) (r : ℕ) :
    Subsingleton (Jet d r) :=
  Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr (h.pow r))

/-- With a unit parameter, every quotient at that slot is zero and the
forgetful projection is an isomorphism, not a new arithmetic premise. -/
theorem scalarLength_addLayer_unit (q : Fin b.slots → ℕ) (j : Fin b.slots)
    (h : IsUnit (b.parameter j)) :
    b.scalarLength (addLayer q j) = b.scalarLength q := by
  let ξ := b.parameter
  let f := scalarMap (A := b.A) ξ (layerOrder q j)
  let π := dropLayer (A := b.A) ξ q j
  have hpi : Function.Injective π := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    rw [LinearMap.mem_ker] at hz
    rw [Submodule.mem_bot]
    funext i
    by_cases he : i = j
    · subst i
      exact (unitJet b (ξ j) h _).elim _ _
    · exact (dropLayer_zero_iff_of_ne (A := b.A) ξ q he z).mp (congrFun hz i)
  let e := LinearEquiv.ofBijective π ⟨hpi, dropLayer_surjective ξ q j⟩
  have hmap : f.range.map e.toLinearMap = (scalarMap (A := b.A) ξ q).range := by
    change f.range.map π = (scalarMap (A := b.A) ξ q).range
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (dropLayer_comp ξ q j)
  exact b.length.iso (Submodule.Quotient.equiv _ _ e hmap)

theorem pivotContact_unit (u : b.CyclicValuationsWithUnits) (q : Fin b.slots → ℕ) (j : Fin b.slots)
    (h : IsUnit (b.parameter j)) :
    b.pivotContact q j = 0 := by
  unfold pivotContact
  simp only [fun i => (u.zero_of_unit j i h).1, fun i => (u.zero_of_unit j i h).2,
    zero_mul, ite_self, Finset.sum_const_zero, add_zero]

/-- Arithmetic primitive pivot from regular prime jet evaluations and
the usual local content laws. Neither a scalar colength formula nor
its contact increment is assumed. -/
theorem scalarPivotLaw_of_cyclicValuationsWithUnits (u : b.CyclicValuationsWithUnits)
    (hlength : ExactAdditive b.length)
    (hadm_iso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      [Module b.A X] [Module b.A Y], (X ≃ₗ[b.A] Y) →
      b.length.admissible X → b.length.admissible Y) :
    b.ScalarPivotLaw := by
  intro q j
  rcases u.primeOrUnit j with hunit | hprime
  · rw [b.scalarLength_addLayer_unit q j hunit, b.pivotContact_unit u q j hunit, add_zero]
  let ξ := b.parameter
  let f := scalarMap (A := b.A) ξ (layerOrder q j)
  let π := dropLayer (A := b.A) ξ q j
  let O := π.ker ⧸ (pivotImage f π).range
  let x : Jet (ξ j) 1 := Ideal.Quotient.mk _ (pivotFactor ξ q j)
  have hval := evaluated_pivotFactor b u q j hprime
  let e : (Jet (ξ j) 1 ⧸ Ideal.span {x}) ≃ₗ[b.A] O :=
    pivotObstructionEquiv ξ q j u.primeOrUnit u.regular u.distinct
  have hadm : b.length.admissible O :=
    hadm_iso e (u.cyclic_ok j x hval.1)
  have hvalO := (b.length.iso e).symm.trans ((u.cyclic_length j x hval.1).trans hval.2)
  have hnew : b.length.admissible (Target ξ (layerOrder q j) ⧸ f.range) :=
    b.scalar_ok (layerOrder q j)
  have hold : b.length.admissible (Target ξ q ⧸ (π.comp f).range) := by
    have hcomp : π.comp f = scalarMap (A := b.A) ξ q := dropLayer_comp ξ q j
    exact hadm_iso (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range hcomp.symm))
      (b.scalar_ok q)
  have he := hlength (obstructionInto f π) (cokerComparison f π)
    (obstructionInto_injective f π) (obstructionInto_exact f π)
    (cokerComparison_surjective f π (dropLayer_surjective ξ q j)) hadm hnew hold
  have hcomp : π.comp f = scalarMap (A := b.A) ξ q := dropLayer_comp ξ q j
  have ho : b.length.value (Target ξ q ⧸ (π.comp f).range) = b.scalarLength q :=
    b.length.iso (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range hcomp))
  change b.length.value (Target ξ (layerOrder q j) ⧸ f.range) =
    b.scalarLength q + b.pivotContact q j
  rw [he, hvalO, ho, add_comm]

#print axioms scalarPivotLaw_of_cyclicValuationsWithUnits

end Band

end ArtinSpectralHeight.Signed.ASHJet
