import ArtinSpectralHeight.ASHLocalArtin

/-! The geometry of the common frequency refinement is canonical.
The local-field input need not supply a partition, or prove its
coverage, measurability, shifted indices, or integration weights. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

abbrev CellLabel (m M : ℕ) := Fin M → Option (Fin (m+1))

def shiftedLabel (T L : ℝ) (m M : ℕ) (x : ℝ) : CellLabel m M :=
  fun s => if x + (s.val : ℝ) * L ∈ Ico 0 T
    then some (Mesh.idx T m (x + (s.val : ℝ) * L)) else none

local instance (m : ℕ) : MeasurableSpace (Option (Fin (m+1))) := ⊤
local instance (m : ℕ) : MeasurableSingletonClass (Option (Fin (m+1))) := ⟨fun _ => trivial⟩

theorem measurable_shiftedLabel (T L : ℝ) (m M : ℕ) :
    Measurable (shiftedLabel T L m M) := by
  apply Measurable.of_eval
  intro s
  apply Measurable.ite
  · exact (measurable_id.add_const ((s.val : ℝ) * L)) measurableSet_Ico
  · exact (measurable_of_countable (fun i : Fin (m+1) => some i)).comp
      ((Mesh.measurable_idx T m).comp (measurable_id.add_const _))
  · exact measurable_const

def meshPartition (T L : ℝ) (m M : ℕ) : Partition L where
  count := Fintype.card (CellLabel m M)
  cell k := Ico 0 L ∩ shiftedLabel T L m M ⁻¹'
    {(Fintype.equivFin (CellLabel m M)).symm k}
  measurable k := measurableSet_Ico.inter
    ((measurable_shiftedLabel T L m M) (measurableSet_singleton _))
  covers := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨k, hx, _⟩
      exact hx
    · intro hx
      exact ⟨Fintype.equivFin _ (shiftedLabel T L m M x), hx, by simp⟩
  disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have hi : shiftedLabel T L m M x = (Fintype.equivFin (CellLabel m M)).symm i := hx.2
    have hj : shiftedLabel T L m M x = (Fintype.equivFin (CellLabel m M)).symm j := hy.2
    exact hij ((Fintype.equivFin (CellLabel m M)).symm.injective (hi.symm.trans hj))

def meshLabel (T L : ℝ) (m M : ℕ) (k : Fin (meshPartition T L m M).count) :
    CellLabel m M := (Fintype.equivFin (CellLabel m M)).symm k

def meshActive (T L : ℝ) (m M : ℕ) (k : Fin (meshPartition T L m M).count) (s : Fin M) : Bool :=
  (meshLabel T L m M k s).isSome

def meshIndex (T L : ℝ) (m M : ℕ) (k : Fin (meshPartition T L m M).count) (s : Fin M) :
    Fin (m+1) := (meshLabel T L m M k s).getD 0

theorem meshActive_iff (T L : ℝ) (m M : ℕ) (k : Fin (meshPartition T L m M).count)
    (x : ℝ) (hx : x ∈ (meshPartition T L m M).cell k) (s : Fin M) :
    meshActive T L m M k s = true ↔ x + (s.val : ℝ) * L ∈ Ico 0 T := by
  have h : shiftedLabel T L m M x = meshLabel T L m M k := hx.2
  rw [meshActive, ← h]
  unfold shiftedLabel
  split <;> simp_all

theorem meshIndex_eq (T L : ℝ) (m M : ℕ) (k : Fin (meshPartition T L m M).count)
    (x : ℝ) (hx : x ∈ (meshPartition T L m M).cell k) (s : Fin M)
    (hs : meshActive T L m M k s = true) :
    meshIndex T L m M k s = Mesh.idx T m (x+(s.val : ℝ)*L) := by
  have h : shiftedLabel T L m M x = meshLabel T L m M k := hx.2
  rw [meshIndex, ← h]
  simp [shiftedLabel, (meshActive_iff T L m M k x hx s).1 hs]

def finitePrimeMenu (ramified : Finset ℕ) (T : ℝ) : Finset ℕ :=
  ramified ∪ ((dirichletCutoff T).filter IsPrimePow).image Nat.minFac

theorem mem_finitePrimeMenu {R : Finset ℕ} {T : ℝ} {n : ℕ}
    (hn : n ∈ dirichletCutoff T) (hpow : IsPrimePow n) :
    n.minFac ∈ finitePrimeMenu R T := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hpow⟩, rfl⟩)

theorem finitePrimeMenu_prime {R : Finset ℕ} (hR : ∀ p ∈ R, Nat.Prime p) {T : ℝ}
    {p : ℕ} (hp : p ∈ finitePrimeMenu R T) : p.Prime := by
  rcases Finset.mem_union.mp hp with h | h
  · exact hR p h
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
    have htwo : 2 ≤ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    exact Nat.minFac_prime (by omega)

def meshShiftCount (T : ℝ) (p : ℕ) : ℕ := ⌈T / Real.log p⌉₊

theorem meshShiftCount_covers (T : ℝ) {p : ℕ} (hp : p.Prime) :
    T ≤ (meshShiftCount T p : ℝ) * Real.log p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (div_le_iff₀ (Real.log_pos hp')).mp (Nat.le_ceil _)

#print axioms meshPartition
#print axioms meshIndex_eq
#print axioms meshShiftCount_covers

open Signed.ASHJet

variable {G P R B : Type} [Group G] [Fintype G] [MulAction G P] [Group R]
  [MulAction R B] {v : P} {A : ASHResidue.Data (G := G) (R := R) (B := B) v}

attribute [local instance] Band.aRing Band.sRing Band.algebra

/-- Arithmetic jets and an enumeration of their slots; the mesh labels,
weights and contact coefficients are filled in by the constructor. -/
structure MeshJetInput (m M : ℕ) where
  Bn : Band G (Fin (m+1))
  slot : Fin Bn.slots ≃ (Fin M × G)

/-- Recompute the labels, coefficients, and measure of a fixed arithmetic
jet family from the canonical partition. -/
def meshBand (D : Ramification A) (p T : ℝ) (m M : ℕ)
    (k : Fin (meshPartition T (Real.log p) m M).count)
    (B0 : Band G (Fin (m+1))) (slot : Fin B0.slots ≃ (Fin M × G)) :
    Band G (Fin (m+1)) :=
  { B0 with
    source := fun j => ((slot j).2, meshIndex T (Real.log p) m M k (slot j).1)
    coefficient := fun i j =>
      if meshActive T (Real.log p) m M k (slot i).1 &&
         meshActive T (Real.log p) m M k (slot j).1
      then D.slotCoeff p (slot i) (slot j) else 0
    weight := (meshPartition T (Real.log p) m M).width k }

def meshBands (D : Ramification A) (p T : ℝ) (m M : ℕ)
    (inputs : Fin (meshPartition T (Real.log p) m M).count → MeshJetInput (G := G) m M) :
    FiniteBands G (Fin (m+1)) where
  count := (meshPartition T (Real.log p) m M).count
  band k := meshBand D p T m M k (inputs k).Bn (inputs k).slot

def meshBands_presentation (D : Ramification A) (p T : ℝ) (m M : ℕ)
    (inputs : Fin (meshPartition T (Real.log p) m M).count → MeshJetInput (G := G) m M) :
    Presentation D p T m M (meshBands D p T m M inputs) where
  partition := meshPartition T (Real.log p) m M
  indexing := Equiv.refl _
  slot k := (inputs k).slot
  idx := meshIndex T (Real.log p) m M
  active := meshActive T (Real.log p) m M
  source _ _ := rfl
  coefficient _ _ _ := rfl
  weight _ := rfl
  active_iff := meshActive_iff T (Real.log p) m M
  idx_eq := meshIndex_eq T (Real.log p) m M

theorem jet_subsingleton_of_unit {S : Type} [CommRing S] {x : S}
    (hx : IsUnit x) (n : ℕ) : Subsingleton (Jet x n) := by
  apply Ideal.Quotient.subsingleton_iff.mpr
  exact (Ideal.span_singleton_eq_top).mpr (hx.pow n)

#print axioms meshBands_presentation
#print axioms jet_subsingleton_of_unit


/-- If every relevant prime is in the menu, omitting any other prime
does not omit a shift shorter than the window. The exponent-one prime
power is enough to prove this. -/
theorem window_le_log_of_not_mem_finitePrimeMenu {S : Finset ℕ} {T : ℝ} {p : ℕ}
    (hp : p.Prime) (hout : p ∉ finitePrimeMenu S T) : T ≤ Real.log p := by
  by_contra! h
  have hpow : IsPrimePow p := hp.isPrimePow
  have hp' := mem_finitePrimeMenu (R := S) (mem_dirichletCutoff hp.two_le h) hpow
  exact hout (by simpa only [hp.minFac_eq] using hp')

/-- At a prime with log p at least T, the only possible active aligned
shift is the zero shift. This works for any shift enumeration, including
longer padded prefixes. -/
theorem meshActive_shift_zero {T L : ℝ} (hL : 0 ≤ L) (hTL : T ≤ L)
    (m M : ℕ) (k : Fin (meshPartition T L m M).count)
    (x : ℝ) (hx : x ∈ (meshPartition T L m M).cell k)
    (s : Fin M) (hs : meshActive T L m M k s = true) : s.val = 0 := by
  have hwin := (meshActive_iff T L m M k x hx s).1 hs
  have hx0 := ((meshPartition T L m M).subset k hx).1
  by_contra hs0
  have h1 : (1 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast (show 1 ≤ s.val by omega)
  have hle : L ≤ (s.val : ℝ) * L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hL
  linarith [hwin.2]

theorem slotCoeff_zero_unramified (D : Ramification A) {M : ℕ}
    (p : ℝ) (hI : A.inertia = ⊥) (s : Fin M) (g h : G) :
    D.slotCoeff p (s,g) (s,h) = 0 := by
  rw [D.slotCoeff_diag]
  by_cases he : g * h⁻¹ = 1
  · rw [he, D.diagonal_one, mul_zero]
  · rw [D.diagonal_zero_of_notMem p (by simpa only [hI, Subgroup.mem_bot] using he), mul_zero]

theorem meshBand_coeff_zero_unramified (D : Ramification A) (p T : ℝ)
    (hL : 0 ≤ Real.log p) (hT : T ≤ Real.log p) (hI : A.inertia = ⊥)
    (m M : ℕ) (k : Fin (meshPartition T (Real.log p) m M).count)
    (x : ℝ) (hx : x ∈ (meshPartition T (Real.log p) m M).cell k)
    (bb : MeshJetInput (G := G) m M) (i j : Fin bb.Bn.slots) :
    (meshBand D p T m M k bb.Bn bb.slot).coefficient i j = 0 := by
  change (if meshActive T (Real.log p) m M k (bb.slot i).1 &&
             meshActive T (Real.log p) m M k (bb.slot j).1
          then D.slotCoeff p (bb.slot i) (bb.slot j) else 0) = 0
  split
  · rename_i hh
    obtain ⟨hi, hj⟩ := Bool.and_eq_true_iff.mp hh
    have he : (bb.slot i).1 = (bb.slot j).1 := Fin.ext
      ((meshActive_shift_zero hL hT m M k x hx _ hi).trans
        (meshActive_shift_zero hL hT m M k x hx _ hj).symm)
    change D.slotCoeff p ((bb.slot i).1, (bb.slot i).2) ((bb.slot j).1, (bb.slot j).2) = 0
    rw [← he]
    exact slotCoeff_zero_unramified D p hI _ _ _
  · rfl



/-- Check the omitted local gain under the precise classical unramified
hypotheses. There is no extra tail estimate: only the zero shift can be
active and its distinct-slot contacts vanish. The equality with the
arithmetic rank-two volume is the same realization used on retained
places, not a separate finite-support axiom. -/
theorem meshBands_zero_gain (D : Ramification A) (p T : ℝ)
    (hL : 0 ≤ Real.log p) (hT : T ≤ Real.log p) (hI : A.inertia = ⊥)
    (m M : ℕ) (inputs : Fin (meshPartition T (Real.log p) m M).count → MeshJetInput (G := G) m M)
    (hscalar : ∀ k, ((meshBands D p T m M inputs).band k).ScalarPivotLaw)
    (a : G → Fin (m+1) → ℕ) (l : G → Fin (m+1) → Bool) :
    (meshBands D p T m M inputs).axisVolume a l = 0 ∧
      (meshBands D p T m M inputs).contact (Signed.asReal a) = 0 := by
  let J := meshBands D p T m M inputs
  have hcases (k : Fin J.count) : (J.band k).weight = 0 ∨
      ∀ i j, (J.band k).coefficient i j = 0 := by
    by_cases h : ∃ x, x ∈ (meshPartition T (Real.log p) m M).cell k
    · obtain ⟨x,hx⟩ := h
      exact Or.inr (meshBand_coeff_zero_unramified D p T hL hT hI m M k x hx (inputs k))
    · left
      have hz : (meshPartition T (Real.log p) m M).cell k = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)
      change (meshPartition T (Real.log p) m M).width k = 0
      simp [Partition.width, hz]
  have hlocal (k : Fin J.count) (f : Fin (J.band k).slots → ℝ) :
      (J.band k).weight * (J.band k).pairs f = 0 := by
    rcases hcases k with hk | hk
    · rw [hk, zero_mul]
    · simp [Band.pairs, hk]
  have hcontact (f : G → Fin (m+1) → ℝ) : J.contact f = 0 := by
    unfold FiniteBands.contact
    exact Finset.sum_eq_zero fun k _ => hlocal k _
  refine ⟨?_, hcontact _⟩
  unfold FiniteBands.axisVolume
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(J.band k).axisLength_eq]
  have hL (j : Bool) : (J.band k).weight *
      (J.band k).scalarLength (Retained ((J.band k).pull a) ((J.band k).pull l) j) = 0 := by
    rw [(hscalar k).scalarLengthIdentity]
    exact hlocal k _
  rw [Signed.CoordinateBand.split]
  change (J.band k).weight *
      (J.band k).scalarLength (Retained ((J.band k).pull a) ((J.band k).pull l) true) +
    (J.band k).weight *
      (J.band k).scalarLength (Retained ((J.band k).pull a) ((J.band k).pull l) false) = 0
  exact Eq.trans (congrArg₂ (· + ·) (hL true) (hL false)) (by norm_num)

#print axioms meshBands_zero_gain

attribute [local instance] ASHResidue.PrimePlaces.placeAction
  ASHResidue.PrimePlaces.residueGroup ASHResidue.PrimePlaces.residueAction

/-- Finite support for the lower filtration is a classical arithmetic
input; reindexing into each changing mesh menu is not. -/
structure RamifiedFamily (P : ℕ → ASHResidue.PrimePlaces G) where
  support : Finset ℕ
  prime : ∀ p ∈ support, Nat.Prime p
  atPlace : ∀ p (v : Fin (P p).count), Ramification ((P p).data v)
  unramified : ∀ p, p.Prime → p ∉ support → ∀ v, ((P p).data v).inertia = ⊥

namespace RamifiedFamily
variable {Q : ℕ → ASHResidue.PrimePlaces G} (F : RamifiedFamily Q)

abbrev Place := Σ p : (F.support : Type), Fin (Q p).count

def lower : Inertia.LowerFamily G where
  count := Fintype.card F.Place
  n k := let b := (Fintype.equivFin F.Place).symm k; (Q b.1).weight b.2
  nonneg k := (Q _).nonneg _
  logp k := let b := (Fintype.equivFin F.Place).symm k; Real.log b.1
  logp_pos k := by
    dsimp
    exact Real.log_pos (by exact_mod_cast (F.prime _ ((Fintype.equivFin F.Place).symm k).1.property).one_lt)
  depth k := let b := (Fintype.equivFin F.Place).symm k; (F.atPlace b.1 b.2).depth
  lower k := let b := (Fintype.equivFin F.Place).symm k; (F.atPlace b.1 b.2).lower

theorem beta_eq (t : G) :
    Inertia.beta F.lower t =
      ∑ p ∈ F.support, ∑ v, (Q p).weight v * (F.atPlace p v).diagonal p t := by
  unfold Inertia.beta lower
  rw [← Finset.sum_coe_sort F.support]
  calc
    _ = ∑ x : F.Place, (Q x.1).weight x.2 * (F.atPlace x.1 x.2).diagonal x.1 t := by
      symm
      refine Fintype.sum_equiv (Fintype.equivFin F.Place) _ _ ?_
      intro x
      let H (y : F.Place) := (Q y.1).weight y.2 *
        (Real.log y.1 / (Nat.card ((F.atPlace y.1 y.2).lower 0) : ℝ) *
          ∑ j, Inertia.hit ((F.atPlace y.1 y.2).lower j) t)
      change (Q x.1).weight x.2 * (F.atPlace x.1 x.2).diagonal x.1 t =
        H ((Fintype.equivFin F.Place).symm ((Fintype.equivFin F.Place) x))
      rw [(Fintype.equivFin F.Place).symm_apply_apply x]
      simp only [H, Ramification.diagonal, Ramification.unit, (F.atPlace x.1 x.2).lower_zero]
    _ = _ := Fintype.sum_sigma _

abbrev Inputs (T : ℝ) (m : ℕ) :=
  ∀ p (_v : Fin (Q p).count),
    Fin (meshPartition T (Real.log p) m (meshShiftCount T p)).count →
      MeshJetInput (G := G) m (meshShiftCount T p)

def assemble (T : ℝ) (m : ℕ) (inputs : Inputs (Q := Q) T m) :
    GlobalPresentation T m Q where
  primes := finitePrimeMenu F.support T
  prime _ h := finitePrimeMenu_prime F.prime h
  complete _ hn hp := mem_finitePrimeMenu hn hp
  shiftCount := meshShiftCount T
  covers _ h := meshShiftCount_covers T (finitePrimeMenu_prime F.prime h)
  ramification := F.atPlace
  bands p v := meshBands (F.atPlace p v) p T m (meshShiftCount T p) (inputs p v)
  localBand p _ v := meshBands_presentation (F.atPlace p v) p T m (meshShiftCount T p) (inputs p v)

theorem assemble_beta (T : ℝ) (m : ℕ) (inputs : Inputs (Q := Q) T m) (t : G) :
    Inertia.beta (F.assemble T m inputs).lower t = Inertia.beta F.lower t := by
  rw [(F.assemble T m inputs).beta_eq, F.beta_eq]
  symm
  apply Finset.sum_subset (Finset.subset_union_left)
  intro p hmem hp
  have hprime := finitePrimeMenu_prime F.prime hmem
  apply Finset.sum_eq_zero
  intro v _
  have hz : (F.atPlace p v).diagonal p t = 0 := by
    by_cases ht : t = 1
    · rw [ht, Ramification.diagonal_one]
    · apply (F.atPlace p v).diagonal_zero_of_notMem p
      simpa only [F.unramified p hprime hp v, Subgroup.mem_bot] using ht
  rw [hz, mul_zero]

end RamifiedFamily

#print axioms RamifiedFamily.assemble
#print axioms RamifiedFamily.assemble_beta


/-- Specialize the checked Artin endpoint to one fixed lower filtration.
The arithmetic input now supplies only jet data, not a mesh presentation,
cutoffs, support bookkeeping, or local contact/volume formulas. The ASH
hypothesis is evaluated on the defining axis cokernels at zero flag weight. -/
theorem normalized_artin_of_canonical_mesh
    {ι E : Type} [Field E]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (ρ : ∀ i, Representation ℂ G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : ∀ i, ¬ (ρ i).IsTrivial)
    {Q : ℕ → ASHResidue.PrimePlaces G} (F : RamifiedFamily Q)
    (inputs : ∀ (T : ℝ) (m : ℕ), RamifiedFamily.Inputs (Q := Q) T m)
    (D : ∀ T, Signed.StandardData E G (ASHMeshPlaces Q (finitePrimeMenu F.support) T))
    (hweight : ∀ T v, (D T).weight v = (Q v.1).weight v.2)
    (c : G → G) (hc : ∀ j, c j * c j = 1) (hn : ∀ j, c j ≠ 1)
    (rank : G → ℕ) (hr : Function.Injective rank)
    {AllPlaces : Type} (Dfull : Signed.StandardData E G AllPlaces)
    (thm10_2 : ∀ T, 0 < T → ∀ m, Signed.AxisSourceOrders
      (D T) (Overlap.w T m)
      (Signed.SitewiseASHData.ofFlagVolume
        (fun _ _ v k x => ((F.assemble T m (inputs T m)).bands v.1 v.2).axisVolume k
          (fun g i => decide ((x g i).1 ≠ 0)))
        (fun v => ((F.assemble T m (inputs T m)).bands v.1 v.2).contactForm)
        (fun v => (F.assemble T 0 (inputs T 0)).localDifferent v.1 v.2)
        (Archimedean.canonical c T Archimedean.gammaShift m))
      (Archimedean.literalArch c rank T m) (Signed.fullStandardHeight Dfull))
    (hscalar : ∀ T m (v : ASHMeshPlaces Q (finitePrimeMenu F.support) T) k,
      (((F.assemble T m (inputs T m)).bands v.1 v.2).band k).ScalarPivotLaw)
    (classicalData : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (ρ i).character (fun j =>
        Inertia.sigma (ASHResidue.PrimePlaces.packets Q j)) n *
          Complex.exp (-(Real.log n : ℂ) * s)) (-logDeriv (L i) s)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) := by
  refine normalized_artin_of_ash_local_fields ρ hirr hne F.lower Q
    (finitePrimeMenu F.support) (fun T m => F.assemble T m (inputs T m)) (fun _ _ => rfl)
    D c hc hn rank hr
    (fun T m _ _ v k x => ((F.assemble T m (inputs T m)).bands v.1 v.2).axisVolume k
      (fun g i => decide ((x g i).1 ≠ 0)))
    (fun T v => (F.assemble T 0 (inputs T 0)).localDifferent v.1 v.2)
    Dfull thm10_2 (fun T m => F.assemble_beta T m (inputs T m)) hweight (fun _ _ => rfl)
    ?_ hscalar classicalData hEuler
  intro T m v k l
  change ((F.assemble T m (inputs T m)).bands v.1 v.2).axisVolume k
    (fun g i => decide ((Signed.axis (E := E) (l g i)).1 ≠ 0)) = _
  congr 1
  funext g i
  cases l g i <;> simp [Signed.axis]

#print axioms normalized_artin_of_canonical_mesh

end ArtinSpectralHeight.ASHBand
