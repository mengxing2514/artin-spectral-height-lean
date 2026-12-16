import ArtinSpectralHeight.ASHMeshConstruction
import ArtinSpectralHeight.ArchSourceGrid

/-!
# Zero-order slots and inactive-band padding

The finite source list in (6.18) need not include an order-zero
request. On the canonical padded grid we can instead keep its slot
and put a unit parameter there. The following equivalences prove
that the explicit jet maps and their cokernels are independent of
this padding convention.
-/

noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.Signed.ASHJet

section Mask

variable {A S J : Type} [CommRing A] [CommRing S] [Algebra A S]

def maskedParameter (ξ : J → S) (active : J → Bool) (i : J) : S :=
  if active i then ξ i else 1

def maskedOrder (q : J → ℕ) (active : J → Bool) (i : J) : ℕ :=
  if active i then q i else 0

private def maskSlot (ξ : S) (n : ℕ) (c : Bool) :
    Jet (if c then ξ else 1) n ≃ₗ[A] Jet ξ (if c then n else 0) := by
  cases c
  · letI : Subsingleton (Jet (1 : S) n) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact LinearEquiv.ofSubsingleton (R := A) (Jet (1 : S) n) (Jet ξ 0)
  · exact LinearEquiv.refl A _

def maskTarget (ξ : J → S) (q : J → ℕ) (active : J → Bool) :
    Target (maskedParameter ξ active) q ≃ₗ[A] Target ξ (maskedOrder q active) :=
  LinearEquiv.piCongrRight fun i => maskSlot (ξ i) (q i) (active i)

private theorem maskSlot_read (ξ : S) (n : ℕ) (c : Bool) (x : S) :
    maskSlot (A := A) ξ n c (read (A := A) (if c then ξ else 1) n x) =
      read (A := A) ξ (if c then n else 0) x := by
  cases c
  · change _ = (read (A := A) ξ 0 x)
    exact Subsingleton.elim _ _
  · rfl

theorem maskTarget_scalarMap (ξ : J → S) (q : J → ℕ) (active : J → Bool) :
    (maskTarget (A := A) ξ q active).toLinearMap.comp
      (scalarMap (maskedParameter ξ active) q) = scalarMap ξ (maskedOrder q active) := by
  apply LinearMap.ext
  intro z
  funext i
  exact maskSlot_read (ξ i) (q i) (active i) z

theorem maskTarget_axisMap (ξ : J → S) (q : J → ℕ) (l active : J → Bool) :
    (maskTarget (A := A) ξ q active).toLinearMap.comp
      (axisMap (maskedParameter ξ active) q l) = axisMap ξ (maskedOrder q active) l := by
  apply LinearMap.ext
  intro z
  funext i
  change maskSlot (A := A) (ξ i) (q i) (active i)
    (axisMap (maskedParameter ξ active) q l z i) = axisMap (A := A) ξ (maskedOrder q active) l z i
  rw [axisMap_apply, axisMap_apply]
  exact maskSlot_read (ξ i) (q i) (active i) _

def maskScalarCokernel (ξ : J → S) (q : J → ℕ) (active : J → Bool) :
    (Target (maskedParameter ξ active) q ⧸ (scalarMap (A := A) (maskedParameter ξ active) q).range) ≃ₗ[A]
      (Target ξ (maskedOrder q active) ⧸ (scalarMap (A := A) ξ (maskedOrder q active)).range) :=
  Submodule.Quotient.equiv _ _ (maskTarget ξ q active) (by
    rw [← LinearMap.range_comp, maskTarget_scalarMap])

def maskAxisCokernel (ξ : J → S) (q : J → ℕ) (l active : J → Bool) :
    (Target (maskedParameter ξ active) q ⧸ (axisMap (A := A) (maskedParameter ξ active) q l).range) ≃ₗ[A]
      (Target ξ (maskedOrder q active) ⧸ (axisMap (A := A) ξ (maskedOrder q active) l).range) :=
  Submodule.Quotient.equiv _ _ (maskTarget ξ q active) (by
    rw [← LinearMap.range_comp, maskTarget_axisMap])

/-- Changing the axis label at a zero-order slot does not change the
actual evaluation map into its trivial quotient. -/
theorem axisMap_label_congr (ξ : J → S) (q : J → ℕ) (l h : J → Bool)
    (he : ∀ i, q i ≠ 0 → l i = h i) :
    axisMap (A := A) ξ q l = axisMap (A := A) ξ q h := by
  apply LinearMap.ext
  intro z
  funext i
  by_cases hi : q i = 0
  · have : Subsingleton (Jet (ξ i) (q i)) := hi ▸ jetZero (ξ i)
    exact Subsingleton.elim _ _
  · rw [axisMap_apply, axisMap_apply, he i hi]


private def unitMaskSlot (ξ : S) (q : ℕ) (c : Bool) (hu : c = false → IsUnit ξ) :
    Jet ξ q ≃ₗ[A] Jet ξ (if c then q else 0) := by
  cases c
  · letI : Subsingleton (Jet ξ q) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr ((hu rfl).pow _))
    exact LinearEquiv.ofSubsingleton (R := A) (Jet ξ q) (Jet ξ 0)
  · exact LinearEquiv.refl A _

private theorem unitMaskSlot_read (ξ : S) (q : ℕ) (c : Bool)
    (hu : c = false → IsUnit ξ) (z : S) :
    unitMaskSlot (A := A) ξ q c hu (read (A := A) ξ q z) =
      read (A := A) ξ (if c then q else 0) z := by
  cases c
  · change _ = (read (A := A) ξ 0 z)
    exact Subsingleton.elim _ _
  · rfl

def unitMaskTarget (ξ : J → S) (q : J → ℕ) (active : J → Bool)
    (hu : ∀ i, active i = false → IsUnit (ξ i)) :
    Target ξ q ≃ₗ[A] Target ξ (maskedOrder q active) :=
  LinearEquiv.piCongrRight (fun i => unitMaskSlot (ξ i) (q i) (active i) (hu i))

theorem unitMaskTarget_axisMap (ξ : J → S) (q : J → ℕ) (l active : J → Bool)
    (hu : ∀ i, active i = false → IsUnit (ξ i)) :
    (unitMaskTarget (A := A) ξ q active hu).toLinearMap.comp (axisMap ξ q l) =
      axisMap ξ (maskedOrder q active) l := by
  apply LinearMap.ext
  intro z
  funext i
  change unitMaskSlot (A := A) (ξ i) (q i) (active i) (hu i)
    (axisMap (A := A) ξ q l z i) = axisMap (A := A) ξ (maskedOrder q active) l z i
  rw [axisMap_apply, axisMap_apply]
  exact unitMaskSlot_read (ξ i) (q i) (active i) (hu i) _

/-- Every truly inactive request may be replaced by an arbitrary order
with a unit parameter. This is independent of how many slots are padded. -/
def unitMaskAxisCokernel (ξ : J → S) (q : J → ℕ) (l active : J → Bool)
    (hu : ∀ i, active i = false → IsUnit (ξ i)) :
    (Target ξ q ⧸ (axisMap (A := A) ξ q l).range) ≃ₗ[A]
      (Target ξ (maskedOrder q active) ⧸ (axisMap (A := A) ξ (maskedOrder q active) l).range) :=
  Submodule.Quotient.equiv _ _ (unitMaskTarget ξ q active hu) (by
    rw [← LinearMap.range_comp, unitMaskTarget_axisMap])

end Mask

#print axioms maskAxisCokernel
#print axioms maskScalarCokernel

end ArtinSpectralHeight.Signed.ASHJet

namespace ArtinSpectralHeight.ASHBand

open MeasureTheory Set

/-- ASH’s original rationally aligned frequencies, before taking log. -/
def multiplicativeFrequency {M : ℕ} (p u : ℝ) (s : Fin M) : ℝ :=
  p ^ s.val * u

theorem multiplicativeFrequency_log {M : ℕ} {p : ℝ} (hp : 0 < p)
    (x : ℝ) (s : Fin M) :
    Real.log (multiplicativeFrequency p (Real.exp x) s) =
      x + (s.val : ℝ) * Real.log p := by
  rw [multiplicativeFrequency, Real.log_mul (pow_pos hp _).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, add_comm]

/-- A finite-valued integrand with the cell values specified at signed
orders, in the original dR=du/u². No integrability is assumed: the
integrand is physically constant on each atom by the hypothesis. -/
theorem integrate_multiplicative_cells {p : ℝ} (hp : 0 < p)
    (Q : Partition (Real.log p)) (F : ℝ → ℝ) (L : Fin Q.count → ℝ)
    (hF : ∀ k x, x ∈ Q.cell k → F (Real.exp x) = L k) :
    (∫ u in Ico 1 p, F u / u ^ 2) = ∑ k, Q.width k * L k := by
  have himg : Real.exp '' Ico 0 (Real.log p) = Ico 1 p := by
    rw [Real.image_exp_Ico, Real.exp_zero, Real.exp_log hp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    Real.exp_injective.injOn (fun u : ℝ => F u / u^2)]
  have he : ∀ x : ℝ, |Real.exp x| • (F (Real.exp x) / Real.exp x ^ 2) =
      F (Real.exp x) * Real.exp (-x) := by
    intro x
    rw [abs_of_pos (Real.exp_pos x), smul_eq_mul, Real.exp_neg]
    field_simp
  simp_rw [he]
  rw [← Q.covers]
  have hI (k : Fin Q.count) :
      IntegrableOn (fun x => F (Real.exp x) * Real.exp (-x)) (Q.cell k) := by
    have h0 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Q.cell k) :=
      ((Real.continuous_exp.comp continuous_neg).integrableOn_Icc (a := 0)
        (b := Real.log p)).mono_set ((Q.subset k).trans Ico_subset_Icc_self)
    exact (h0.const_mul (L k)).congr ((ae_restrict_mem (Q.measurable k)).mono
      (fun x hx => by
        change L k * Real.exp (-x) = F (Real.exp x) * Real.exp (-x)
        rw [hF k x hx]))
  rw [integral_iUnion_fintype Q.measurable Q.disjoint hI]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  calc
    _ = ∫ x in Q.cell k, L k * Real.exp (-x) :=
      setIntegral_congr_fun (Q.measurable k) (fun x hx => by rw [hF k x hx])
    _ = Q.width k * L k := by rw [integral_const_mul, Partition.width, mul_comm]

end ArtinSpectralHeight.ASHBand

namespace ArtinSpectralHeight.ASHBand

open Signed.ASHJet
open MeasureTheory Set
attribute [local instance] Signed.ASHJet.Band.aRing Signed.ASHJet.Band.sRing Signed.ASHJet.Band.algebra

/-- Explicit original step profile with declared zeros off its support,
in the multiplicative variable u. -/
def sourceOrder {G : Type} (T : ℝ) (m : ℕ) (a : G → Fin (m+1) → ℕ) (g : G) (u : ℝ) : ℕ :=
  if u ∈ Ico 1 (Real.exp T) then a g (Mesh.idx T m (Real.log u)) else 0

/-- The marked row at order zero never matters: its jet quotient is zero. -/
def sourceAxis {G : Type} (T : ℝ) (m : ℕ) (l : G → Fin (m+1) → Bool) (g : G) (u : ℝ) : Bool :=
  l g (Mesh.idx T m (Real.log u))

variable {G P R B : Type} [Group G] [Fintype G] [MulAction G P] [Group R]
  [MulAction R B] {v : P}
  {D0 : ASHResidue.Data (G := G) (R := R) (B := B) v}

/-- Function specifying a fixed choice of algebra, local parameters,
and enumeration of raw shifted requests at a given base frequency.
No dependence on the order profile or the selected axis is allowed. -/
abbrev SourceJetFamily (G : Type) [Group G] [Fintype G] (m M : ℕ) :=
  ℝ → MeshJetInput (G := G) m M

/-- The actual pointwise term in (6.19) at identity basis and zero shifts,
with (6.18) computed literally at each u. Its active orders are cut
down in the original frequency variable u p^s, before any partition. -/
def sourceAxisLength {T p : ℝ} {m M : ℕ} (J : SourceJetFamily G m M)
    (a : G → Fin (m+1) → ℕ) (l : G → Fin (m+1) → Bool) (u : ℝ) : ℝ :=
  let K := J u
  K.Bn.axisLength
    (fun j => sourceOrder T m a (K.slot j).2 (multiplicativeFrequency p u (K.slot j).1))
    (fun j => sourceAxis T m l (K.slot j).2 (multiplicativeFrequency p u (K.slot j).1))

/-- The literal integrated local volume dR over the simple base band [1,p). -/
def sourceAxisVolume (T p : ℝ) (m M : ℕ) (J : SourceJetFamily G m M)
    (a : G → Fin (m+1) → ℕ) (l : G → Fin (m+1) → Bool) : ℝ :=
  ∫ u in Ico 1 p, sourceAxisLength (T := T) (p := p) J a l u / u^2

/-- The cell template may retain placeholder source labels or weights:
only the slot algebra, slot enumeration and raw parameters participate
in the literal source evaluation. The source realization hcell is a
single data-level condition, independent of orders, flags, volumes
or derived bounds. -/
theorem sourceAxisVolume_eq_masked_mesh
    (D : Ramification D0) {T p : ℝ} (hp : 0 < p) (m M : ℕ)
    (J : SourceJetFamily G m M)
    (base : Fin (meshPartition T (Real.log p) m M).count → MeshJetInput (G := G) m M)
    (hcell : ∀ k x, x ∈ (meshPartition T (Real.log p) m M).cell k → J (Real.exp x) = base k)
    (a : G → Fin (m+1) → ℕ) (l : G → Fin (m+1) → Bool) :
    sourceAxisVolume T p m M J a l =
      ∑ k, ((meshBands D p T m M base).band k).weight *
        let K := base k
        let act := fun j => meshActive T (Real.log p) m M k (K.slot j).1
        let F := (meshBands D p T m M base).band k
        K.Bn.axisLength (maskedOrder (F.pull a) act) (F.pull l) := by
  unfold sourceAxisVolume
  apply integrate_multiplicative_cells hp (meshPartition T (Real.log p) m M)
  intro k x hx
  unfold sourceAxisLength
  rw [hcell k x hx]
  let K := base k
  let F := (meshBands D p T m M base).band k
  let act := fun j => meshActive T (Real.log p) m M k (K.slot j).1
  let q := fun j => sourceOrder T m a (K.slot j).2
    (multiplicativeFrequency p (Real.exp x) (K.slot j).1)
  let lines := fun j => sourceAxis T m l (K.slot j).2
    (multiplicativeFrequency p (Real.exp x) (K.slot j).1)
  have hfreq (s : Fin M) : multiplicativeFrequency p (Real.exp x) s ∈ Ico 1 (Real.exp T) ↔
      x + (s.val : ℝ) * Real.log p ∈ Ico 0 T := by
    unfold multiplicativeFrequency
    have hs : p ^ s.val = Real.exp ((s.val : ℝ) * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log hp]
    rw [hs, ← Real.exp_add]
    simp [add_comm]
  have hq : q = maskedOrder (F.pull a) act := by
    funext i
    unfold q sourceOrder maskedOrder act
    have hh := (hfreq (K.slot i).1).trans
      (meshActive_iff T (Real.log p) m M k x hx (K.slot i).1).symm
    by_cases h : meshActive T (Real.log p) m M k (K.slot i).1 = true
    · rw [ite_eq_left (hh.mpr h), ite_eq_left h, multiplicativeFrequency_log hp,
        ← meshIndex_eq T (Real.log p) m M k x hx (K.slot i).1 h]
      rfl
    · rw [ite_eq_right (not_congr hh |>.mpr h), ite_eq_right h]
  change K.Bn.axisLength q lines = K.Bn.axisLength _ _
  rw [hq]
  have hmap : axisMap (A := K.Bn.A) K.Bn.parameter (maskedOrder (F.pull a) act) lines =
      axisMap (A := K.Bn.A) K.Bn.parameter (maskedOrder (F.pull a) act) (F.pull l) := by
    apply axisMap_label_congr
    intro i hi
    have he : act i = true := by
      by_contra h
      exact hi (ite_eq_right h)
    unfold lines sourceAxis
    rw [multiplicativeFrequency_log hp,
        ← meshIndex_eq T (Real.log p) m M k x hx (K.slot i).1 he]
    rfl
  let q' : Fin K.Bn.slots → ℕ := maskedOrder (F.pull a) act
  exact congrArg (fun c => K.Bn.length.value (Target K.Bn.parameter q' ⧸
    (LinearMap.range c))) hmap

/-- The literal original-frequency volume equals the exact finite mesh
volume once the omitted slots are represented by units. In particular
this does not take the equality of integrated volumes as an input. -/
theorem sourceAxisVolume_eq_meshBands
    (D : Ramification D0) {T p : ℝ} (hp : 0 < p) (m M : ℕ)
    (J : SourceJetFamily G m M)
    (base : Fin (meshPartition T (Real.log p) m M).count → MeshJetInput (G := G) m M)
    (hcell : ∀ k x, x ∈ (meshPartition T (Real.log p) m M).cell k → J (Real.exp x) = base k)
    (hunit : ∀ k (j : Fin (base k).Bn.slots),
      meshActive T (Real.log p) m M k ((base k).slot j).1 = false →
      IsUnit ((base k).Bn.parameter j))
    (a : G → Fin (m+1) → ℕ) (l : G → Fin (m+1) → Bool) :
    sourceAxisVolume T p m M J a l = (meshBands D p T m M base).axisVolume a l := by
  rw [sourceAxisVolume_eq_masked_mesh D hp m M J base hcell]
  unfold FiniteBands.axisVolume
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (((meshBands D p T m M base).band k).weight * ·)
  let K := base k
  let F := (meshBands D p T m M base).band k
  let act := fun j => meshActive T (Real.log p) m M k (K.slot j).1
  exact (K.Bn.length.iso (unitMaskAxisCokernel (A := K.Bn.A)
    K.Bn.parameter (F.pull a) (F.pull l) act (hunit k))).symm

#print axioms sourceAxisVolume_eq_meshBands


/-- Input derived solely from the fixed local Witt algebra, valuation
lengths and aligned generators, with unit parameters at inactive slots. -/
def paddedMeshJetInput (J₀ : MeshJetInput (G := G) m M) (active : Fin J₀.Bn.slots → Bool)
    (hiso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      [Module J₀.Bn.A X] [Module J₀.Bn.A Y], (X ≃ₗ[J₀.Bn.A] Y) →
        J₀.Bn.length.admissible X → J₀.Bn.length.admissible Y) :
    MeshJetInput (G := G) m M where
  Bn := { J₀.Bn with
    parameter := maskedParameter J₀.Bn.parameter active
    scalar_ok := fun q =>
      hiso (maskScalarCokernel (A := J₀.Bn.A) J₀.Bn.parameter q active).symm
        (J₀.Bn.scalar_ok (maskedOrder q active)) }
  slot := J₀.slot

/-- Canonical padding keeps all finitely many shifts, including cells
where only a proper subset of their orders is present. -/
def paddedMeshInputs (T p : ℝ) (m M : ℕ) (J₀ : MeshJetInput (G := G) m M)
    (hiso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      [Module J₀.Bn.A X] [Module J₀.Bn.A Y], (X ≃ₗ[J₀.Bn.A] Y) →
        J₀.Bn.length.admissible X → J₀.Bn.length.admissible Y) :
    Fin (meshPartition T (Real.log p) m M).count → MeshJetInput (G := G) m M :=
  fun k => paddedMeshJetInput J₀ (fun j => meshActive T (Real.log p) m M k (J₀.slot j).1) hiso

/-- For fixed aligned generators the original source volume is itself
the canonical weighted mesh sum. Neither cellwise realization hcell
nor an integrated-volume identity is required. -/
theorem sourceFixedAxisVolume_eq_paddedMesh
    (D : Ramification D0) {T p : ℝ} (hp : 0 < p) (m M : ℕ)
    (J₀ : MeshJetInput (G := G) m M)
    (hiso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      [Module J₀.Bn.A X] [Module J₀.Bn.A Y], (X ≃ₗ[J₀.Bn.A] Y) →
        J₀.Bn.length.admissible X → J₀.Bn.length.admissible Y)
    (a : G → Fin (m+1) → ℕ) (l : G → Fin (m+1) → Bool) :
    sourceAxisVolume T p m M (fun _ => J₀) a l =
      (meshBands D p T m M (paddedMeshInputs T p m M J₀ hiso)).axisVolume a l := by
  rw [sourceAxisVolume_eq_masked_mesh D hp m M _ (fun _ => J₀) (fun _ _ _ => rfl)]
  unfold FiniteBands.axisVolume
  refine Finset.sum_congr rfl fun k _ => ?_
  let raw := (meshBands D p T m M (fun _ => J₀)).band k
  let act := fun j => meshActive T (Real.log p) m M k (J₀.slot j).1
  let pad := (meshBands D p T m M (paddedMeshInputs T p m M J₀ hiso)).band k
  change raw.weight * J₀.Bn.axisLength (maskedOrder (raw.pull a) act) (raw.pull l) =
    raw.weight * pad.axisLength (raw.pull a) (raw.pull l)
  apply congrArg (raw.weight * ·)
  exact (J₀.Bn.length.iso
    (maskAxisCokernel (A := J₀.Bn.A) J₀.Bn.parameter (raw.pull a) (raw.pull l) act)).symm

#print axioms sourceFixedAxisVolume_eq_paddedMesh

/-- Every active source frequency in the compact original window is
indeed among the nonnegative shifts retained by the mesh. This turns
the finite-prefix source formula into the full ASH shifted list. -/
theorem source_active_shift_lt {T p u : ℝ} {M : ℕ} (hp : 1 < p)
    (hM : T ≤ (M : ℝ) * Real.log p) (hu : u ∈ Ico 1 p)
    (s : ℤ) (hact : p ^ s * u ∈ Ico 1 (Real.exp T)) :
    0 ≤ s ∧ s < (M : ℤ) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hlog : Real.log (p ^ s * u) = Real.log u + (s : ℝ) * Real.log p := by
    rw [Real.log_mul (zpow_pos hp0 _).ne' hu0.ne', Real.log_zpow, add_comm]
  obtain ⟨hu1, hu2⟩ : 0 ≤ Real.log u ∧ Real.log u < Real.log p :=
    ⟨Real.log_nonneg hu.1, Real.log_lt_log hu0 hu.2⟩
  have hact1 : 0 ≤ Real.log u + (s : ℝ) * Real.log p :=
    hlog ▸ Real.log_nonneg hact.1
  have hact2 : Real.log u + (s : ℝ) * Real.log p < T :=
    hlog ▸ (Real.log_lt_iff_lt_exp (mul_pos (zpow_pos hp0 _) hu0)).mpr hact.2
  have hlogp := Real.log_pos hp
  constructor
  · by_contra h
    have hneg : s ≤ -1 := by omega
    have hneg' : (s : ℝ) ≤ -1 := by exact_mod_cast hneg
    have hh := mul_le_mul_of_nonneg_right hneg' hlogp.le
    linarith
  · by_contra h
    have hge : (M : ℤ) ≤ s := not_lt.mp h
    have hge' : (M : ℝ) ≤ (s : ℝ) := by exact_mod_cast hge
    have hh := mul_le_mul_of_nonneg_right hge' hlogp.le
    linarith

#print axioms source_active_shift_lt

end ArtinSpectralHeight.ASHBand
