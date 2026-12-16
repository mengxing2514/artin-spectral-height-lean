import ArtinSpectralHeight.Signed
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-!
# Why a zero-shift evaluation on the two axes has additive volume

At a fixed finite place and on a single base-band cell in ASH (6.18),
regroup the target by which of (1,0) and (0,1) is requested. The
remaining maps are the scalar maps F and H. This file proves the
cokernel splitting over an arbitrary coefficient ring. In particular it
does not replace the ASH valuation length by ordinary module length.

Only the elementary length properties are imported as mathematical
hypotheses; ASH §6.2, "Length over the truncated Witt ring"
(lem:B2length), supplies them on admissible modules. The objects
over the local rings and the finite decomposition into constant cells
are external presentation data. A user of the presentation constructor
need not assume the rank-two scalar-contact identity.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed

section Cokernel
variable {A X Y P Q : Type*} [Ring A] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup P] [AddCommGroup Q] [Module A X] [Module A Y] [Module A P] [Module A Q]

/-- The map on grouped output rows in (6.18). Each evaluation reads
one input, and there is no shift. -/
def coordinateMap (F : X →ₗ[A] P) (H : Y →ₗ[A] Q) : X × Y →ₗ[A] P × Q :=
  (F.comp (LinearMap.fst A X Y)).prod (H.comp (LinearMap.snd A X Y))

theorem coordinateMap_apply (F : X →ₗ[A] P) (H : Y →ₗ[A] Q) (x : X) (y : Y) :
    coordinateMap F H (x, y) = (F x, H y) := rfl

/-- The two independent sets of requests yield the direct sum of
the two scalar cokernels. No finiteness assumptions on the ambient
modules or continuity of the maps are used. -/
def coordinateCokernel (F : X →ₗ[A] P) (H : Y →ₗ[A] Q) :
    ((P × Q) ⧸ (coordinateMap F H).range) ≃ₗ[A] (P ⧸ F.range) × (Q ⧸ H.range) := by
  let π := F.range.mkQ.prodMap H.range.mkQ
  have hπ : Function.Surjective π := by
    rintro ⟨u, v⟩
    obtain ⟨x, hx⟩ := F.range.mkQ_surjective u
    obtain ⟨y, hy⟩ := H.range.mkQ_surjective v
    exact ⟨(x,y), Prod.ext hx hy⟩
  have hker : (coordinateMap F H).range = π.ker := by
    change (F.prodMap H).range = (F.range.mkQ.prodMap H.range.mkQ).ker
    rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, Submodule.ker_mkQ,
      Submodule.ker_mkQ]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective hπ)

end Cokernel

/-- Only impose the product rule on the admissible class of modules
(e.g. ASH §6.2). A finite, additive, strictly positive length on
*all* modules would be inappropriate. -/
structure LengthLaw (A : Type) [Ring A] where
  admissible : (X : Type) → [AddCommGroup X] → [Module A X] → Prop
  value : (X : Type) → [AddCommGroup X] → [Module A X] → ℝ
  iso : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y],
    (X ≃ₗ[A] Y) → value X = value Y
  additive : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y],
    admissible X → admissible Y → value (X × Y) = value X + value Y

/-- A single summand of the finite-place and step-cell integral. The
weight includes the place weight and dR-width of the base cell. The
targets are already grouped by row; empty groups are permitted. -/
structure CoordinateBand where
  A : Type
  S : Type
  P : Type
  Q : Type
  [ring : Ring A]
  [sAdd : AddCommGroup S]
  [pAdd : AddCommGroup P]
  [qAdd : AddCommGroup Q]
  [sModule : Module A S]
  [pModule : Module A P]
  [qModule : Module A Q]
  first : S →ₗ[A] P
  second : S →ₗ[A] Q
  length : LengthLaw A
  first_ok : length.admissible (P ⧸ first.range)
  second_ok : length.admissible (Q ⧸ second.range)
  weight : ℝ

attribute [local instance] CoordinateBand.ring CoordinateBand.sAdd CoordinateBand.pAdd
  CoordinateBand.qAdd CoordinateBand.sModule CoordinateBand.pModule CoordinateBand.qModule

namespace CoordinateBand

def both (u : CoordinateBand) : ℝ :=
  u.weight * u.length.value ((u.P × u.Q) ⧸ (coordinateMap u.first u.second).range)

def left (u : CoordinateBand) : ℝ :=
  u.weight * u.length.value (u.P ⧸ u.first.range)

def right (u : CoordinateBand) : ℝ :=
  u.weight * u.length.value (u.Q ⧸ u.second.range)

theorem split (u : CoordinateBand) : u.both = u.left + u.right := by
  unfold both left right
  rw [u.length.iso (coordinateCokernel u.first u.second),
    u.length.additive u.first_ok u.second_ok, mul_add]

end CoordinateBand

variable {G I : Type*}

/-- A common refinement of place and band cells for (6.18)–(6.19).
The three fields specify the objects evaluated, not an equality of
the rank-two and the combined scalar volumes. -/
def Presented (V₁ : ScalarVol G I) (V : RankTwoVol G I) : Prop :=
  ∀ a l, ∃ (n : ℕ) (u : Fin n → CoordinateBand),
    V a l = ∑ k, (u k).both ∧
    V₁ (row a l true) = ∑ k, (u k).left ∧
    V₁ (row a l false) = ∑ k, (u k).right

theorem Presented.coordinateSplit {V₁ : ScalarVol G I} {V : RankTwoVol G I}
    (h : Presented V₁ V) : CoordinateSplit V₁ V := by
  intro a l
  obtain ⟨n, u, hV, hl, hr⟩ := h a l
  rw [hV, hl, hr]
  simp only [CoordinateBand.split, Finset.sum_add_distrib]

variable [Fintype G] [Fintype I]

/-- Alternative constructor for the signed-form interface, needing
only coordinate evaluations, scalar ASH and the unsigned theorem. -/
theorem independentOrders_of_presented (w : I → ℝ) (δ : ℝ) (C : Form G I)
    (d : ArchData G I) (V₁ : ScalarVol G I) (V : RankTwoVol G I)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ScalarRule C V₁) (hp : Presented V₁ V)
    (h₂ : HeightInequality w δ C d V) : IndependentOrders w δ C d :=
  ⟨hw, V₁, V, h₁, hp.coordinateSplit, h₂⟩

/-- The version of the external interface with the block-splitting
argument proved, rather than passed as an identity on volumes. -/
def PresentedOrders (w : I → ℝ) (δ : ℝ) (C : Form G I) (d : ArchData G I) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∃ (V₁ : ScalarVol G I) (V : RankTwoVol G I),
    ScalarRule C V₁ ∧ Presented V₁ V ∧ HeightInequality w δ C d V

theorem PresentedOrders.toIndependentOrders {w : I → ℝ} {δ : ℝ} {C : Form G I}
    {d : ArchData G I} (hp : PresentedOrders w δ C d) : IndependentOrders w δ C d := by
  obtain ⟨hw, V₁, V, h₁, hp, h₂⟩ := hp
  exact independentOrders_of_presented w δ C d V₁ V hw h₁ hp h₂

end ArtinSpectralHeight.Signed