import ArtinSpectralHeight.ASHScalarAlgebra

/-!
# Recovering the scalar layer quotient from the actual jet projections
-/

noncomputable section
set_option maxHeartbeats 800000
namespace ArtinSpectralHeight.Signed.ASHJet

variable {A S J : Type} [CommRing A] [CommRing S] [Algebra A S] [Fintype J] [DecidableEq J]

def layerOrder (q : J → ℕ) (j : J) : J → ℕ :=
  Function.update q j (q j + 1)

omit [Fintype J] in
private theorem layerOrder_ge (q : J → ℕ) (j i : J) : q i ≤ layerOrder q j i := by
  by_cases h : i = j
  · subst i
    simp [layerOrder]
  · simp [layerOrder, h]

private abbrev jetIdeal (ξ : S) (q : ℕ) :
    Submodule A S := (Ideal.span {ξ ^ q}).restrictScalars A

private theorem power_ideal_le (ξ : S) {r k : ℕ} (h : r ≤ k) :
    jetIdeal (A := A) ξ k ≤ jetIdeal (A := A) ξ r :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow ξ h))

/-- The raw (6.18) target projection lowers the specified order by one. -/
def dropLayer (ξ : J → S) (q : J → ℕ) (j : J) :
    Target ξ (layerOrder q j) →ₗ[A] Target ξ q :=
  LinearMap.pi (fun i =>
    (Submodule.factor (R := A) (power_ideal_le (A := A) (ξ i) (layerOrder_ge q j i))).comp
      (LinearMap.proj (R := A) (φ := fun i => Jet (ξ i) (layerOrder q j i)) i))

omit [Fintype J] in
theorem dropLayer_read (ξ : J → S) (q : J → ℕ) (j : J) (x : S) :
    dropLayer (A := A) ξ q j (scalarMap (A := A) ξ (layerOrder q j) x) = scalarMap (A := A) ξ q x := by
  funext i
  rfl

omit [Fintype J] in
theorem dropLayer_comp (ξ : J → S) (q : J → ℕ) (j : J) :
    (dropLayer (A := A) ξ q j).comp (scalarMap (A := A) ξ (layerOrder q j)) = scalarMap (A := A) ξ q :=
  LinearMap.ext (dropLayer_read (A := A) ξ q j)

omit [Fintype J] in
theorem dropLayer_surjective (ξ : J → S) (q : J → ℕ) (j : J) :
    Function.Surjective (dropLayer (A := A) ξ q j) := by
  intro y
  let z i := (y i).out
  refine ⟨fun i => Ideal.Quotient.mk _ (z i), ?_⟩
  funext i
  change Ideal.Quotient.mk _ (z i) = y i
  exact Quotient.out_eq (y i)

omit [Fintype J] in
theorem dropLayer_zero_iff_of_ne (ξ : J → S) (q : J → ℕ) {j i : J} (hi : i ≠ j)
    (x : Target ξ (layerOrder q j)) :
    dropLayer (A := A) ξ q j x i = 0 ↔ x i = 0 := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x i)
  rw [← (show (Submodule.factor (R := A)
    (power_ideal_le (A := A) (ξ i) (layerOrder_ge q j i))) (x i) =
      dropLayer (A := A) ξ q j x i by rfl), ← hz]
  change (Ideal.Quotient.mk (Ideal.span {ξ i ^ q i}) z = 0) ↔
    (Ideal.Quotient.mk (Ideal.span {ξ i ^ layerOrder q j i}) z = 0)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  have he : layerOrder q j i = q i := by simp [layerOrder, hi]
  rw [he]

omit [DecidableEq J] in
/-- Compute the old kernel before adding a new scalar layer. -/
theorem scalarMap_ker_iff (ξ : J → S) (q : J → ℕ)
    (hprime : ∀ i, IsUnit (ξ i) ∨ Prime (ξ i)) (hreg : ∀ i, Function.Injective (ξ i * ·))
    (hdistinct : ∀ j i, Prime (ξ j) → i ≠ j → ¬ ξ j ∣ ξ i) (x : S) :
    x ∈ (scalarMap (A := A) ξ q).ker ↔ (∏ i, ξ i ^ q i) ∣ x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply (product_dvd_iff ξ q hprime hreg hdistinct x Finset.univ).mpr
    intro i _
    have he : Ideal.Quotient.mk (Ideal.span {ξ i ^ q i}) x = 0 := congrFun h i
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  · intro h
    funext i
    have hd := (product_dvd_iff ξ q hprime hreg hdistinct x Finset.univ).mp
      h i (Finset.mem_univ i)
    change Ideal.Quotient.mk (Ideal.span {ξ i ^ q i}) x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)

private def oneSlot (ξ : J → S) (q : J → ℕ) (j : J) :
    Jet (ξ j) (q j) →ₗ[A] Target ξ q :=
  LinearMap.single (R := A) (φ := fun i => Jet (ξ i) (q i)) j

private def raiseSlot (d : S) (q : ℕ) :
    Jet d 1 →ₗ[A] Jet d (q + 1) :=
  (Ideal.span ({d ^ (1 : ℕ)} : Set S)).restrictScalars A |>.liftQ
    ((read (A := A) d (q + 1)).comp (LinearMap.mulLeft A (d ^ q)))
    (by
      intro z hz
      change z ∈ Ideal.span ({d ^ (1 : ℕ)} : Set S) at hz
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {d ^ (q + 1)}) (d ^ q * z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hz
      rw [ha, pow_one, ← mul_assoc, ← pow_succ]
      exact dvd_mul_right _ _)

private theorem raiseSlot_mk (d : S) (q : ℕ) (z : S) :
    raiseSlot (A := A) d q (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (d ^ q * z) := rfl

private theorem raiseSlot_injective (d : S) (q : ℕ)
    (hreg : Function.Injective (d * ·)) :
    Function.Injective (raiseSlot (A := A) d q) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.mem_ker, raiseSlot_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hz
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, regular_pow hreg q (by simpa only [pow_succ, mul_assoc] using ha)⟩

omit [Fintype J] in
private theorem layerOrder_self (q : J → ℕ) (j : J) : layerOrder q j j = q j + 1 := by
  simp [layerOrder]

private def correctSlot (ξ : J → S) (q : J → ℕ) (j : J) :
    Jet (ξ j) (q j + 1) ≃ₗ[A] Jet (ξ j) (layerOrder q j j) :=
  Submodule.quotEquivOfEq (R := A) (jetIdeal (A := A) (ξ j) (q j + 1))
    (jetIdeal (A := A) (ξ j) (layerOrder q j j)) (by rw [layerOrder_self])

omit [Fintype J] in
private theorem correctSlot_mk (ξ : J → S) (q : J → ℕ) (j : J) (z : S) :
    correctSlot (A := A) ξ q j (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z := by
  rfl

/-- Map a single quotient S/(ξ_j) into the (q_j+1)-st target layer by
multiplication with ξ_j^q_j. -/
def layerMap (ξ : J → S) (q : J → ℕ) (j : J) :
    Jet (ξ j) 1 →ₗ[A] Target ξ (layerOrder q j) :=
  (oneSlot ξ (layerOrder q j) j).comp
    ((correctSlot ξ q j).toLinearMap.comp (raiseSlot (ξ j) (q j)))

omit [Fintype J] in
theorem layerMap_mk_at (ξ : J → S) (q : J → ℕ) (j : J) (z : S) :
    layerMap (A := A) ξ q j (Ideal.Quotient.mk _ z) j =
      Ideal.Quotient.mk _ (ξ j ^ q j * z) := by
  simp only [layerMap, LinearMap.comp_apply, oneSlot, LinearMap.single_apply, Pi.single_eq_same,
    LinearEquiv.coe_coe, raiseSlot_mk]
  exact correctSlot_mk (A := A) ξ q j (ξ j ^ q j * z)

omit [Fintype J] in
theorem layerMap_zero_of_ne (ξ : J → S) (q : J → ℕ) {j i : J} (hi : i ≠ j)
    (z : Jet (ξ j) 1) : layerMap (A := A) ξ q j z i = 0 := by
  simp [layerMap, oneSlot, hi]

omit [Fintype J] in
theorem layerMap_injective (ξ : J → S) (q : J → ℕ) (j : J)
    (hreg : Function.Injective (ξ j * ·)) :
    Function.Injective (layerMap (A := A) ξ q j) := by
  intro x y h
  apply raiseSlot_injective (A := A) _ _ hreg
  apply (correctSlot (A := A) ξ q j).injective
  simpa [layerMap, oneSlot] using congrFun h j

omit [Fintype J] in
theorem layerMap_range (ξ : J → S) (q : J → ℕ) (j : J) :
    (layerMap (A := A) ξ q j).range = (dropLayer (A := A) ξ q j).ker := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [LinearMap.mem_ker]
    funext i
    by_cases hi : i = j
    · subst i
      change Submodule.factor (R := A) (power_ideal_le (A := A) (ξ j) (layerOrder_ge q j j))
        (layerMap (A := A) ξ q j (Ideal.Quotient.mk _ a) j) = 0
      rw [layerMap_mk_at]
      change Ideal.Quotient.mk (Ideal.span {ξ j ^ q j}) (ξ j ^ q j * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    · change Submodule.factor (R := A) (power_ideal_le (A := A) (ξ i) (layerOrder_ge q j i))
        (layerMap (A := A) ξ q j (Ideal.Quotient.mk _ a) i) = 0
      exact (dropLayer_zero_iff_of_ne (A := A) ξ q hi _).mpr
        (layerMap_zero_of_ne (A := A) ξ q hi _)
  · intro hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x j)
    have hz := congrFun hx j
    change Submodule.factor (R := A)
      (power_ideal_le (A := A) (ξ j) (layerOrder_ge q j j)) (x j) = 0 at hz
    rw [← ha] at hz
    change Ideal.Quotient.mk (Ideal.span {ξ j ^ q j}) a = 0 at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
    obtain ⟨r, hr⟩ := hz
    refine ⟨Ideal.Quotient.mk _ r, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst i
      rw [layerMap_mk_at, ← hr, ha]
    · rw [layerMap_zero_of_ne ξ q hi]
      have hzi := congrFun hx i
      exact ((dropLayer_zero_iff_of_ne (A := A) ξ q hi x).mp hzi).symm

/-- Identification of the actual projection kernel with the local
unramified-degree-normalized evaluation ring S/(ξ_j). -/
def layerEquiv (ξ : J → S) (q : J → ℕ) (j : J)
    (hreg : Function.Injective (ξ j * ·)) :
    Jet (ξ j) 1 ≃ₗ[A] (dropLayer (A := A) ξ q j).ker :=
  LinearEquiv.ofInjective (layerMap ξ q j) (layerMap_injective ξ q j hreg) ≪≫ₗ
    LinearEquiv.ofEq _ _ (layerMap_range ξ q j)

omit [Fintype J] in
theorem layerEquiv_fst (ξ : J → S) (q : J → ℕ) (j : J)
    (hreg : Function.Injective (ξ j * ·)) (x : Jet (ξ j) 1) :
    (layerEquiv (A := A) ξ q j hreg x).1 = layerMap (A := A) ξ q j x := by
  simp [layerEquiv]


/-- After dividing out the q_j earlier layers at the current slot,
the generator of the old scalar kernel becomes the product of all
other parameters to their old orders. -/
def pivotFactor (ξ : J → S) (q : J → ℕ) (j : J) : S :=
  ∏ i ∈ Finset.univ.erase j, ξ i ^ q i

private theorem pivotFactor_mul (ξ : J → S) (q : J → ℕ) (j : J) :
    ξ j ^ q j * pivotFactor ξ q j = ∏ i, ξ i ^ q i :=
  Finset.mul_prod_erase Finset.univ (fun i => ξ i ^ q i) (Finset.mem_univ j)

private theorem mulFactor_mem_oldKer (ξ : J → S) (q : J → ℕ)
    (hprime : ∀ i, IsUnit (ξ i) ∨ Prime (ξ i)) (hreg : ∀ i, Function.Injective (ξ i * ·))
    (hdistinct : ∀ j i, Prime (ξ j) → i ≠ j → ¬ ξ j ∣ ξ i)
    (j : J) (a : S) :
    (ξ j ^ q j * (pivotFactor ξ q j * a)) ∈ (scalarMap (A := A) ξ q).ker := by
  rw [scalarMap_ker_iff ξ q hprime hreg hdistinct, ← mul_assoc, pivotFactor_mul]
  exact dvd_mul_right _ _

omit [Fintype J] in
private theorem scalar_on_oldKer_eq_layerMap (ξ : J → S) (q : J → ℕ) (j : J)
    (a : S)
    (ha : ξ j ^ q j * a ∈ (scalarMap (A := A) ξ q).ker) :
    scalarMap (A := A) ξ (layerOrder q j) (ξ j ^ q j * a) =
      layerMap (A := A) ξ q j (Ideal.Quotient.mk _ a) := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [layerMap_mk_at]
    rfl
  · rw [layerMap_zero_of_ne ξ q hi]
    have haz := congrFun (LinearMap.mem_ker.mp ha) i
    have h := congrFun (dropLayer_read (A := A) ξ q j (ξ j ^ q j * a)) i
    rw [haz] at h
    exact (dropLayer_zero_iff_of_ne (A := A) ξ q hi _).mp h

def pivotIdeal (ξ : J → S) (q : J → ℕ) (j : J) : Ideal (Jet (ξ j) 1) :=
  Ideal.span {Ideal.Quotient.mk _ (pivotFactor ξ q j)}

/-- The image of the old kernel in the new layer is precisely the
principal ideal generated by the evaluated product of the other slots. -/
theorem pivotImage_range (ξ : J → S) (q : J → ℕ) (j : J)
    (hprime : ∀ i, IsUnit (ξ i) ∨ Prime (ξ i)) (hreg : ∀ i, Function.Injective (ξ i * ·))
    (hdistinct : ∀ j i, Prime (ξ j) → i ≠ j → ¬ ξ j ∣ ξ i) :
    (((pivotIdeal ξ q j).restrictScalars A).map
      (layerEquiv ξ q j (hreg j)).toLinearMap) =
      (pivotImage (scalarMap (A := A) ξ (layerOrder q j)) (dropLayer ξ q j)).range := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ pivotIdeal ξ q j at hy
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul] at hw
    have ha := mulFactor_mem_oldKer (A := A) ξ q hprime hreg hdistinct j a
    refine ⟨⟨ξ j ^ q j * (pivotFactor ξ q j * a), by
      rwa [dropLayer_comp]⟩, ?_⟩
    apply Subtype.ext
    change scalarMap (A := A) ξ (layerOrder q j) (ξ j ^ q j * (pivotFactor ξ q j * a)) =
      (layerEquiv (A := A) ξ q j (hreg j) y).1
    rw [layerEquiv_fst, hw]
    exact scalar_on_oldKer_eq_layerMap ξ q j _ ha
  · rintro ⟨x, rfl⟩
    let x₀ : S := x.1
    have hx : x₀ ∈ ((dropLayer (A := A) ξ q j).comp
      (scalarMap (A := A) ξ (layerOrder q j))).ker := x.2
    rw [dropLayer_comp, scalarMap_ker_iff ξ q hprime hreg hdistinct] at hx
    obtain ⟨a, ha⟩ := hx
    rw [← pivotFactor_mul, mul_assoc] at ha
    let y : Jet (ξ j) 1 := Ideal.Quotient.mk _ (pivotFactor ξ q j * a)
    refine ⟨y, ?_, ?_⟩
    · change y ∈ pivotIdeal ξ q j
      exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ a, map_mul _ _ _⟩
    · apply Subtype.ext
      change (layerEquiv (A := A) ξ q j (hreg j) y).1 =
        scalarMap (A := A) ξ (layerOrder q j) x₀
      rw [layerEquiv_fst, ha]
      exact (scalar_on_oldKer_eq_layerMap ξ q j _ (mulFactor_mem_oldKer ξ q
        hprime hreg hdistinct j a)).symm

/-- The one-layer cokernel obstruction is a cyclic quotient in the
actual evaluation ring S/(ξ_j), not an additional black-box volume. -/
def pivotObstructionEquiv (ξ : J → S) (q : J → ℕ) (j : J)
    (hprime : ∀ i, IsUnit (ξ i) ∨ Prime (ξ i)) (hreg : ∀ i, Function.Injective (ξ i * ·))
    (hdistinct : ∀ j i, Prime (ξ j) → i ≠ j → ¬ ξ j ∣ ξ i) :
    (Jet (ξ j) 1 ⧸ pivotIdeal ξ q j) ≃ₗ[A]
      ((dropLayer (A := A) ξ q j).ker ⧸
        (pivotImage (scalarMap (A := A) ξ (layerOrder q j)) (dropLayer ξ q j)).range) :=
  Submodule.Quotient.equiv ((pivotIdeal ξ q j).restrictScalars A) _
    (layerEquiv ξ q j (hreg j)) (pivotImage_range ξ q j hprime hreg hdistinct)

#print axioms layerEquiv
#print axioms pivotObstructionEquiv

end ArtinSpectralHeight.Signed.ASHJet
