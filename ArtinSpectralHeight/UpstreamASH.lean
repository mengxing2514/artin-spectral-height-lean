import ArtinSpectralHeight.CanonicalTheorem
import ArtinSpectralHeight.FiniteContacts

/-!
# Sitewise interface for OpenAI ASH Theorem 10.2

The external inequality here is written with the per-place rank-two
gain (10.2) and the three terms in (10.5). We use the standard metrics,
zero flag weights, and single-label marked classes needed by the paper.
Identification of the underlying local modules and printed kernels remains
separate from the summing and specialization performed below.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed

universe u

variable {G I E P : Type u} [Fintype G] [Fintype I] [Field E]

/-- Separate local volumes, scalar contacts, and different exponents,
before any sum over places. Zero flag weights are fixed at this interface. -/
structure SitewiseASHData (G I E P : Type u) [Field E] where
  volume : P → GeometricVol G I E
  contact : P → Form G I
  different : P → ℝ
  arch : ArchData G I

/-- The zero-flag local volume is a definition, not a comparison lemma:
use the upstream evaluation volume at the first coordinate flag with
weight zero. -/
def SitewiseASHData.ofFlagVolume
    (flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G I E)
    (contact : P → Form G I) (different : P → ℝ) (arch : ArchData G I) :
    SitewiseASHData G I E P where
  volume := flagVolume (fun _ => axis true) (fun _ => 0)
  contact := contact
  different := different
  arch := arch

variable [Fintype P]

def SitewiseASHData.totalVolume (U : SitewiseASHData G I E P)
    (D : StandardData E G P) : GeometricVol G I E :=
  fun a y => ∑ v, D.weight v * U.volume v a y

def SitewiseASHData.totalContact (U : SitewiseASHData G I E P)
    (D : StandardData E G P) : Form G I :=
  ∑ v, D.weight v • U.contact v

def SitewiseASHData.totalDifferent (U : SitewiseASHData G I E P)
    (D : StandardData E G P) : ℝ :=
  ∑ v, D.weight v * U.different v

/-- Local gain, exactly with 1/2 times the scalar contact and 1/4
times the different contribution, as in ASH (10.2). -/
def SitewiseASHData.gain (U : SitewiseASHData G I E P)
    (w : I → ℝ) (v : P) (a : G → I → ℕ) (y : G → I → E × E) : ℝ :=
  (U.volume v a y - U.contact v (asReal a) (asReal a) / 2 -
    U.different v / 4 * R w (asReal a)) / (Fintype.card G : ℝ)

/-- External Theorem 10.2 at standard metrics and zero flag weights.
The caller supplies the placewise inequality. Marked rows are primitive,
and classes in this use of the theorem never mix embedding labels. -/
def SitewiseIndependentOrders (D : StandardData E G P) (w : I → ℝ)
    (U : SitewiseASHData G I E P) : Prop :=
  ∀ (a : G → I → ℕ) (x : G → I → E × E) (l : G → I → Bool) (b : I → ℝ),
    (∀ g i, x g i ≠ 0) →
    (∀ g i v, localNorm (D.abs v) (x g i) = 1) →
    (∀ g i v, localNorm (D.abs v) (act (D.action g) (x g i)) = 1) →
    (∀ y, y ≠ 0 → 2 * lineMass w a x y ≤ mass w (asReal a)) →
    Compatible a l x → (∀ g i, (a g i : ℝ) ≤ b i) →
    (∑ v, D.weight v * U.gain w v a (fun g i => act (D.action g) (x g i))) ≤
      mass w (fun g i => (a g i : ℝ) * standardHeight D (x g i)) /
        (Fintype.card G : ℝ) +
      unsignedArch U.arch a l b / (2 * (Fintype.card G : ℝ))

theorem SitewiseASHData.sum_gain (U : SitewiseASHData G I E P)
    (D : StandardData E G P) (w : I → ℝ) (a : G → I → ℕ)
    (y : G → I → E × E) :
    (∑ v, D.weight v * U.gain w v a y) =
      (U.totalVolume D a y - U.totalContact D (asReal a) (asReal a) / 2 -
        U.totalDifferent D / 4 * R w (asReal a)) / (Fintype.card G : ℝ) := by
  simp only [SitewiseASHData.gain, SitewiseASHData.totalVolume,
    SitewiseASHData.totalContact, SitewiseASHData.totalDifferent,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Full projective height with standard Hermitian metric. The finite
place index need not have a Fintype and is deliberately distinct
from the finite list of gains on a mesh. -/
def fullStandardHeight {AllPlaces : Type u}
    (D : StandardData E G AllPlaces) (x : E × E) : ℝ :=
  standardHeight D x

omit [Fintype I] [Fintype P] in
theorem fullStandardHeight_axis {AllPlaces : Type u}
    (D : StandardData E G AllPlaces) (j : Bool) :
    fullStandardHeight D (axis j) = 0 :=
  axis_height D j

/-- Flag contribution to an unnormalized line mass. The flag weights
are on their own line, independently of the marked rows. -/
def flagMass (D : StandardData E G P) (α : P → E × E) (ω : P → ℝ)
    (y : E × E) : ℝ :=
  open Classical in
  (Fintype.card G : ℝ) * ∑ v, if collinear (α v) y then D.weight v * ω v else 0

/-- The original weighted shape of (10.1), (10.2), (10.5), with
standard Hermitian metrics and classes confined to a single label.
The volume retains a flag parameter, so specializing to zero weights
actually substitutes into the premise rather than erasing a term. -/
def WeightedIndependentOrders (D : StandardData E G P) (w : I → ℝ)
    (U : SitewiseASHData G I E P)
    (flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G I E) : Prop :=
  ∀ (α : P → E × E) (ω : P → ℝ) (a : G → I → ℕ)
    (x : G → I → E × E) (l : G → I → Bool) (b : I → ℝ),
    (∀ v, α v ≠ 0) → (∀ v, 0 ≤ ω v) →
    (∀ g i, x g i ≠ 0) →
    (∀ g i v, localNorm (D.abs v) (x g i) = 1) →
    (∀ g i v, localNorm (D.abs v) (act (D.action g) (x g i)) = 1) →
    (∀ y, y ≠ 0 → 2 * (flagMass D α ω y + lineMass w a x y) ≤
      (Fintype.card G : ℝ) * (∑ v, D.weight v * ω v) + mass w (asReal a)) →
    Compatible a l x → (∀ g i, (a g i : ℝ) ≤ b i) →
    (∑ v, D.weight v *
      ((flagVolume α ω v a (fun g i => act (D.action g) (x g i)) -
        U.contact v (asReal a) (asReal a) / 2 -
        U.different v / 4 * R w (asReal a)) / (Fintype.card G : ℝ) -
        ω v * standardHeight D (α v))) ≤
      mass w (fun g i => (a g i : ℝ) * standardHeight D (x g i)) /
        (Fintype.card G : ℝ) +
      unsignedArch U.arch a l b / (2 * (Fintype.card G : ℝ))

/-- The source uses its own archimedean functional, before orienting the pairs. -/
def SourceIndependentOrders (D : StandardData E G P) (w : I → ℝ)
    (U : SitewiseASHData G I E P)
    (flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G I E)
    (Astar : (G → I → ℕ) → (G → I → Bool) → (I → ℝ) → ℝ)
    (height : E × E → ℝ) : Prop :=
  ∀ (α : P → E × E) (ω : P → ℝ) (a : G → I → ℕ)
    (x : G → I → E × E) (l : G → I → Bool) (b : I → ℝ),
    (∀ v, α v ≠ 0) → (∀ v, 0 ≤ ω v) →
    (∀ g i, x g i ≠ 0) →
    (∀ g i v, localNorm (D.abs v) (x g i) = 1) →
    (∀ g i v, localNorm (D.abs v) (act (D.action g) (x g i)) = 1) →
    (∀ y, y ≠ 0 → 2 * (flagMass D α ω y + lineMass w a x y) ≤
      (Fintype.card G : ℝ) * (∑ v, D.weight v * ω v) + mass w (asReal a)) →
    Compatible a l x → (∀ g i, (a g i : ℝ) ≤ b i) →
    (∑ v, D.weight v *
      ((flagVolume α ω v a (fun g i => act (D.action g) (x g i)) -
        U.contact v (asReal a) (asReal a) / 2 -
        U.different v / 4 * R w (asReal a)) / (Fintype.card G : ℝ) -
        ω v * height (α v))) ≤
      mass w (fun g i => (a g i : ℝ) * height (x g i)) /
        (Fintype.card G : ℝ) +
      Astar a l b / (2 * (Fintype.card G : ℝ))

/-- Exact fragment of (10.5) needed for the Artin construction. In
contrast to arbitrary marked rows, the zero-flag coordinate data
have a support bound on finite places that depends only on the mesh.
The separate projective height is the full place sum. -/
def AxisSourceOrders (D : StandardData E G P) (w : I → ℝ)
    (U : SitewiseASHData G I E P)
    (Astar : (G → I → ℕ) → (G → I → Bool) → (I → ℝ) → ℝ)
    (height : E × E → ℝ) : Prop :=
  ∀ (k : G → I → ℕ) (l : G → I → Bool) (b : I → ℝ),
    (∀ y : E × E, y ≠ 0 → 2 * lineMass w k (fun g i => axis (l g i)) y ≤ mass w (asReal k)) →
    (∀ g i, (k g i : ℝ) ≤ b i) →
    (∑ v, D.weight v * U.gain w v k (fun g i => axis (l g i))) ≤
      mass w (fun g i => (k g i : ℝ) * height (axis (l g i))) /
        (Fintype.card G : ℝ) + Astar k l b / (2 * (Fintype.card G : ℝ))

theorem SourceIndependentOrders.toAxis
    {D : StandardData E G P} {w : I → ℝ} {U : SitewiseASHData G I E P}
    {flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G I E}
    {Astar : (G → I → ℕ) → (G → I → Bool) → (I → ℝ) → ℝ}
    {height : E × E → ℝ}
    (h : SourceIndependentOrders D w U flagVolume Astar height)
    (hv : ∀ v, flagVolume (fun _ => axis true) (fun _ => 0) v = U.volume v) :
    AxisSourceOrders D w U Astar height := by
  intro k l b hs hb
  have hstable : ∀ y, y ≠ 0 →
      2 * (flagMass D (fun _ => axis true) (fun _ => 0) y +
        lineMass w k (fun g i => axis (l g i)) y) ≤
        (Fintype.card G : ℝ) * (∑ v, D.weight v * 0) + mass w (asReal k) := by
    intro y hy
    simpa [flagMass] using hs y hy
  have hzero := h (fun _ => axis true) (fun _ => 0) k (fun g i => axis (l g i)) l b
    (fun _ => axis_not_zero true) (fun _ => le_rfl)
    (fun _ _ => axis_not_zero _) (fun _ _ _ => axis_primitive _ _)
    (fun g i v => by rw [axis_fixed, axis_primitive])
    hstable (axis_compatible k l) hb
  simpa only [hv, axis_fixed, zero_mul, sub_zero, SitewiseASHData.gain] using hzero

theorem AxisSourceOrders.toHeightInequality
    {D : StandardData E G P} {w : I → ℝ} {U : SitewiseASHData G I E P}
    {Astar : (G → I → ℕ) → (G → I → Bool) → (I → ℝ) → ℝ}
    {height : E × E → ℝ}
    (h : AxisSourceOrders D w U Astar height)
    (hz : ∀ j : Bool, height (axis j) = 0)
    (hA : ∀ k l b, Astar k l b = unsignedArch U.arch k l b) :
    HeightInequality w (U.totalDifferent D) (U.totalContact D) U.arch
      (axisVolume (U.totalVolume D)) := by
  intro k l b hs hb
  have h' := h k l b (axis_stability w k l hs) hb
  rw [U.sum_gain] at h'
  simpa only [axisVolume, hz, mul_zero, mass, Finset.sum_const_zero,
    zero_div, zero_add, hA] using h'

/-- Only the axis instances of the full projective height are used.
The finite set of places carrying a nonzero gain is not a truncation
of the height, and no agreement for arbitrary representatives is required. -/
theorem SourceIndependentOrders.axisHeightInequality
    {D : StandardData E G P} {w : I → ℝ} {U : SitewiseASHData G I E P}
    {flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G I E}
    {Astar : (G → I → ℕ) → (G → I → Bool) → (I → ℝ) → ℝ}
    {height : E × E → ℝ}
    (h : SourceIndependentOrders D w U flagVolume Astar height)
    (hz : ∀ j : Bool, height (axis j) = 0)
    (hv : ∀ v, flagVolume (fun _ => axis true) (fun _ => 0) v = U.volume v)
    (hA : ∀ k l b, Astar k l b = unsignedArch U.arch k l b) :
    HeightInequality w (U.totalDifferent D) (U.totalContact D) U.arch
      (axisVolume (U.totalVolume D)) := by
  exact (h.toAxis hv).toHeightInequality hz hA

theorem WeightedIndependentOrders.zeroFlags
    {D : StandardData E G P} {w : I → ℝ} {U : SitewiseASHData G I E P}
    {flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G I E}
    (h : WeightedIndependentOrders D w U flagVolume)
    (hv : ∀ v, flagVolume (fun _ => axis true) (fun _ => 0) v = U.volume v) :
    SitewiseIndependentOrders D w U := by
  intro a x l b hn hp he hs hc hb
  have hstable : ∀ y, y ≠ 0 →
      2 * (flagMass D (fun _ => axis true) (fun _ => 0) y + lineMass w a x y) ≤
        (Fintype.card G : ℝ) * (∑ v, D.weight v * 0) + mass w (asReal a) := by
    intro y hy
    simpa [flagMass] using hs y hy
  have hzero := h (fun _ => axis true) (fun _ => 0) a x l b
    (fun _ => axis_not_zero true) (fun _ => le_rfl) hn hp he hstable hc hb
  simpa only [hv, zero_mul, sub_zero, SitewiseASHData.gain] using hzero

/-- The normalized finite statement is derived from the raw placewise
gain; it is not a second spectral-height hypothesis. -/
theorem SitewiseIndependentOrders.toStandardASH
    {D : StandardData E G P} {w : I → ℝ} {U : SitewiseASHData G I E P}
    (h : SitewiseIndependentOrders D w U) :
    StandardASH D w (U.totalDifferent D) (U.totalContact D) U.arch (U.totalVolume D) := by
  intro a x l b hn hp hpe hs hc hb
  rw [← U.sum_gain D w a (fun g i => act (D.action g) (x g i))]
  exact h a x l b hn hp hpe hs hc hb

/-- Scalar volume and independent coordinate presentations are separate
from the upstream inequality. This constructor only uses equalities of
the raw aggregate contact, different, and archimedean matrices. -/
theorem SitewiseIndependentOrders.toGeometricOrders
    {G E P : Type} [Group G] [Fintype G] [Field E] [Fintype P]
    {D : StandardData E G P} {c : G → G} {T a δ : ℝ} {m : ℕ}
    {C : Form G (Fin (m+1))} {U : SitewiseASHData G (Fin (m+1)) E P}
    (h : SitewiseIndependentOrders D (Overlap.w T m) U)
    (hδ : U.totalDifferent D = δ) (hC : U.totalContact D = C)
    (hA : U.arch = Archimedean.canonical c T a m)
    (V₁ : ScalarVol G (Fin (m+1)))
    (hs : ScalarRule C V₁) (hp : Presented V₁ (axisVolume (U.totalVolume D))) :
    GeometricOrders D c T a m δ C := by
  refine ⟨V₁, U.totalVolume D, hs, hp, ?_⟩
  simpa only [hδ, hC, hA] using h.toStandardASH

omit [Fintype P] in
/-- Equality of numerical archimedean forms, not entrywise equality,
is the correct comparison when the source uses unordered pairs and
the implementation distributes them across oriented entries. -/
theorem StandardASH.congr_arch
    {D : StandardData E G P} {w : I → ℝ} {δ : ℝ} {C : Form G I}
    {A B : ArchData G I} {V : GeometricVol G I E}
    (h : StandardASH D w δ C A V)
    (hAB : ∀ a l b, unsignedArch A a l b = unsignedArch B a l b) :
    StandardASH D w δ C B V := by
  intro a x l b hn hp hpe hs hc hb
  rw [← hAB a l b]
  exact h a x l b hn hp hpe hs hc hb

theorem WeightedIndependentOrders.toGeometricOrders
    {G E P : Type} [Group G] [Fintype G] [Field E] [Fintype P]
    {D : StandardData E G P} {c : G → G} {T a δ : ℝ} {m : ℕ}
    {C : Form G (Fin (m+1))} {U : SitewiseASHData G (Fin (m+1)) E P}
    {flagVolume : (P → E × E) → (P → ℝ) → P → GeometricVol G (Fin (m+1)) E}
    (h : WeightedIndependentOrders D (Overlap.w T m) U flagVolume)
    (hv : ∀ v, flagVolume (fun _ => axis true) (fun _ => 0) v = U.volume v)
    (hδ : U.totalDifferent D = δ) (hC : U.totalContact D = C)
    (hA : ∀ k l b, unsignedArch U.arch k l b =
      unsignedArch (Archimedean.canonical c T a m) k l b)
    (V₁ : ScalarVol G (Fin (m+1)))
    (hs : ScalarRule C V₁) (hp : Presented V₁ (axisVolume (U.totalVolume D))) :
    GeometricOrders D c T a m δ C := by
  refine ⟨V₁, U.totalVolume D, hs, hp, ?_⟩
  simpa only [hδ, hC] using ((h.zeroFlags hv).toStandardASH).congr_arch hA

end ArtinSpectralHeight.Signed

#print axioms ArtinSpectralHeight.Signed.SitewiseIndependentOrders.toGeometricOrders
#print axioms ArtinSpectralHeight.Signed.WeightedIndependentOrders.toGeometricOrders
