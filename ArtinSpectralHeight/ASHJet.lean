import ArtinSpectralHeight.ArchCanonical
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Pi

/-!
# Zero-shift coordinate jets in ASH (6.18)–(6.19)

At one aligned base-band cell, the target for orders `q` is the finite
product of the modules `S/(ξᵢ^qᵢ)`, where `S` is the local ASH algebra
over the scalar Witt ring `A`. A zero order requests the zero module.
With identity basis and zero shifts, a primitive coordinate row is
evaluated by reading the specified coordinate and reducing modulo
`ξᵢ^qᵢ`. We construct the splitting of this actual map rather than
postulating agreement between three independently chosen volumes.

The local length laws are imported from ASH §6.2. This module does not
construct the Witt rings or their jet parameters. It also does not
prove the existence of a simultaneous place/band presentation from a
number field.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed.ASHJet

section Jets

variable {A S J : Type} [CommRing A] [CommRing S] [Algebra A S]

/-- The target of one jet, with the zero-order quotient included. -/
abbrev Jet (ξ : S) (q : ℕ) := S ⧸ Ideal.span ({ξ ^ q} : Set S)

/-- A jet reads the input modulo the stipulated parameter power. -/
def read (ξ : S) (q : ℕ) : S →ₗ[A] Jet ξ q :=
  (Ideal.Quotient.mkₐ A _).toLinearMap

instance jetZero (ξ : S) : Subsingleton (Jet ξ 0) :=
  Ideal.Quotient.subsingleton_iff.mpr (by simp)

def Retained (q : J → ℕ) (l : J → Bool) (j : Bool) (i : J) : ℕ :=
  if l i = j then q i else 0

/-- Products here model the finite direct sums of (6.18). -/
abbrev Target (ξ : J → S) (q : J → ℕ) :=
  (i : J) → Jet (ξ i) (q i)

def scalarMap (ξ : J → S) (q : J → ℕ) : S →ₗ[A] Target ξ q :=
  LinearMap.pi (fun i => read (ξ i) (q i))

/-- Identity basis, no shift, one evaluated coordinate row per slot.
The actual rows are (1,0) for true and (0,1) for false. -/
def axisMap (ξ : J → S) (q : J → ℕ) (l : J → Bool) : S × S →ₗ[A] Target ξ q :=
  LinearMap.pi (fun i => (read (ξ i) (q i)).comp
    (if l i then LinearMap.fst A S S else LinearMap.snd A S S))

theorem axisMap_apply (ξ : J → S) (q : J → ℕ) (l : J → Bool) (x : S × S) (i : J) :
    axisMap (A := A) ξ q l x i = read (A := A) (ξ i) (q i)
      (if l i then x.1 else x.2) := by
  cases h : l i <;> simp [axisMap, h]

private def prodZero (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] [Subsingleton N] : M ≃ₗ[A] M × N where
  toFun m := (m, 0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Subsingleton.elim _ _)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def slotSplit (ξ : S) (n : ℕ) (l : Bool) : Jet ξ n ≃ₗ[A]
    Jet ξ (if l = true then n else 0) × Jet ξ (if l = false then n else 0) := by
  cases l
  · exact (prodZero (A := A) (Jet ξ n) (Jet ξ 0)).trans (LinearEquiv.prodComm A _ _)
  · exact prodZero (A := A) (Jet ξ n) (Jet ξ 0)

private theorem slotSplit_read (ξ : S) (n : ℕ) (l : Bool) (x y : S) :
    slotSplit (A := A) ξ n l (read (A := A) ξ n (if l then x else y)) =
      (read (A := A) ξ (if l = true then n else 0) x,
        read (A := A) ξ (if l = false then n else 0) y) := by
  cases l
  · change (0, read (A := A) ξ n y) = _
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · change (read (A := A) ξ n x, 0) = _
    exact Prod.ext rfl (Subsingleton.elim _ _)

private def piProd
    (P Q : J → Type) [∀ j, AddCommGroup (P j)] [∀ j, AddCommGroup (Q j)]
    [∀ j, Module A (P j)] [∀ j, Module A (Q j)] :
    ((j : J) → P j × Q j) ≃ₗ[A] ((j : J) → P j) × ((j : J) → Q j) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Regroup only the targets, with no modification of either scalar input. -/
def splitTarget (ξ : J → S) (q : J → ℕ) (l : J → Bool) : Target ξ q ≃ₗ[A]
    Target ξ (Retained q l true) × Target ξ (Retained q l false) :=
  (LinearEquiv.piCongrRight fun i => slotSplit (A := A) (ξ i) (q i) (l i)).trans
    (piProd (A := A) _ _)

/-- The source's actual map, upon transporting its target, is the coordinate
map used in the abstract additive-volume proof. -/
theorem splitTarget_axisMap (ξ : J → S) (q : J → ℕ) (l : J → Bool) :
    (splitTarget (A := A) ξ q l).toLinearMap.comp (axisMap ξ q l) =
      coordinateMap (scalarMap ξ (Retained q l true)) (scalarMap ξ (Retained q l false)) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> funext i
  · change (slotSplit (A := A) (ξ i) (q i) (l i) (axisMap ξ q l x i)).1 =
      read (A := A) (ξ i) (Retained q l true i) x.1
    rw [axisMap_apply]
    exact congrArg Prod.fst (slotSplit_read (A := A) (ξ i) (q i) (l i) x.1 x.2)
  · change (slotSplit (A := A) (ξ i) (q i) (l i) (axisMap ξ q l x i)).2 =
      read (A := A) (ξ i) (Retained q l false i) x.2
    rw [axisMap_apply]
    exact congrArg Prod.snd (slotSplit_read (A := A) (ξ i) (q i) (l i) x.1 x.2)

/-- Equality of the rank-two cokernel with the block cokernel from
`Coordinate.lean`, from the actual ideal-power evaluations. -/
def splitCokernel (ξ : J → S) (q : J → ℕ) (l : J → Bool) :
    (Target ξ q ⧸ (axisMap (A := A) ξ q l).range) ≃ₗ[A]
      ((Target ξ (Retained q l true) × Target ξ (Retained q l false)) ⧸
        (coordinateMap (scalarMap (A := A) ξ (Retained q l true))
          (scalarMap ξ (Retained q l false))).range) :=
  Submodule.Quotient.equiv _ _ (splitTarget (A := A) ξ q l) (by
    rw [← LinearMap.range_comp, splitTarget_axisMap])

end Jets


/-- A single cell of a common place/base-band refinement of (6.19).
The unweighted parameter contact belongs to the aligned slots, while
`weight` is the product of the place weight and the cell's dR-width. -/
structure Band (G I : Type) where
  A : Type
  S : Type
  [aRing : CommRing A]
  [sRing : CommRing S]
  [algebra : Algebra A S]
  slots : ℕ
  source : Fin slots → G × I
  parameter : Fin slots → S
  coefficient : Fin slots → Fin slots → ℝ
  length : LengthLaw A
  scalar_ok : ∀ q : Fin slots → ℕ,
    length.admissible (Target parameter q ⧸ (scalarMap (A := A) parameter q).range)
  weight : ℝ

attribute [local instance] Band.aRing Band.sRing Band.algebra

namespace Band

variable {G I : Type}

def pull (b : Band G I) {M : Type*} (f : G → I → M) (i : Fin b.slots) : M :=
  f (b.source i).1 (b.source i).2

/-- Each unordered pair of distinct aligned slots is counted once. -/
def pairs (b : Band G I) (f : Fin b.slots → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then b.coefficient i j * f i * f j else 0

def scalarLength (b : Band G I) (q : Fin b.slots → ℕ) : ℝ :=
  b.length.value (Target b.parameter q ⧸ (scalarMap (A := b.A) b.parameter q).range)

def axisLength (b : Band G I) (q : Fin b.slots → ℕ) (l : Fin b.slots → Bool) : ℝ :=
  b.length.value (Target b.parameter q ⧸ (axisMap (A := b.A) b.parameter q l).range)

/-- This is the pointwise scalar part of ASH Lemma 6.18(a) (before integrating).
It is a statement only about one scalar input and arbitrary unsigned orders,
with no stability condition and no two-coordinate conclusion. -/
def ScalarLengthIdentity (b : Band G I) : Prop :=
  ∀ q, b.scalarLength q = b.pairs (fun i => (q i : ℝ))

def coordinateBand (b : Band G I) (q : Fin b.slots → ℕ) (l : Fin b.slots → Bool) :
    CoordinateBand where
  A := b.A
  S := b.S
  P := Target b.parameter (Retained q l true)
  Q := Target b.parameter (Retained q l false)
  first := scalarMap b.parameter (Retained q l true)
  second := scalarMap b.parameter (Retained q l false)
  length := b.length
  first_ok := b.scalar_ok _
  second_ok := b.scalar_ok _
  weight := b.weight

theorem axisLength_eq (b : Band G I) (q : Fin b.slots → ℕ) (l : Fin b.slots → Bool) :
    b.weight * b.axisLength q l = (b.coordinateBand q l).both := by
  unfold axisLength CoordinateBand.both coordinateBand
  exact congrArg (b.weight * ·) (b.length.iso (splitCokernel b.parameter q l))

theorem pull_row (b : Band G I) (a : G → I → ℕ) (l : G → I → Bool) (j : Bool) :
    b.pull (row a l j) = Retained (b.pull a) (b.pull l) j := rfl

end Band

/-- Finite common refinement; for a fixed mesh it does not depend on the
orders, as the active frequency support and the places are fixed. -/
structure FiniteBands (G I : Type) where
  count : ℕ
  band : Fin count → Band G I

namespace FiniteBands

variable {G I : Type}

def scalarVolume (D : FiniteBands G I) : ScalarVol G I :=
  fun a => ∑ k, (D.band k).weight * (D.band k).scalarLength ((D.band k).pull a)

def axisVolume (D : FiniteBands G I) : RankTwoVol G I :=
  fun a l => ∑ k, (D.band k).weight *
    (D.band k).axisLength ((D.band k).pull a) ((D.band k).pull l)

/-- The weighted finite-place contact from (6.17). -/
def contact (D : FiniteBands G I) (f : G → I → ℝ) : ℝ :=
  ∑ k, (D.band k).weight * (D.band k).pairs ((D.band k).pull f)

theorem presented (D : FiniteBands G I) : Presented D.scalarVolume D.axisVolume := by
  intro a l
  refine ⟨D.count, fun k => (D.band k).coordinateBand ((D.band k).pull a) ((D.band k).pull l),
    ?_, ?_, ?_⟩
  · simp only [axisVolume, Band.axisLength_eq]
  · simp only [scalarVolume, Band.pull_row]
    rfl
  · simp only [scalarVolume, Band.pull_row]
    rfl

theorem scalarVolume_eq (D : FiniteBands G I)
    (h : ∀ k, (D.band k).ScalarLengthIdentity) (a : G → I → ℕ) :
    D.scalarVolume a = D.contact (asReal a) := by
  unfold scalarVolume contact
  exact Finset.sum_congr rfl (fun k _ => congrArg ((D.band k).weight * ·) (h k _))

end FiniteBands

variable {G I E : Type} [Field E]

/-- The remaining arithmetical realization of the defining integrals.
The first field equates the geometric volume on axes with the **ungrouped**
cokernel of the explicit quotient map (6.18), weighted over the actual
base-band cells of (6.19). The second identifies the weighted contact
form, not an output inequality. No agreement of grouped volumes is assumed. -/
structure Realizes (D : FiniteBands G I) (C : Form G I) (V : GeometricVol G I E) : Prop where
  volume_eq : ∀ a l, Signed.axisVolume V a l = D.axisVolume a l
  contact_eq : ∀ f, C f f = D.contact f

theorem Realizes.presented {D : FiniteBands G I} {C : Form G I} {V : GeometricVol G I E}
    (h : Realizes D C V) : Presented D.scalarVolume (Signed.axisVolume V) := by
  intro a l
  rw [h.volume_eq]
  exact D.presented a l

theorem Realizes.scalarRule {D : FiniteBands G I} {C : Form G I} {V : GeometricVol G I E}
    (h : Realizes D C V) (hscalar : ∀ k, (D.band k).ScalarLengthIdentity) :
    ScalarRule C D.scalarVolume :=
  fun a => (D.scalarVolume_eq hscalar a).trans (h.contact_eq _).symm

/-- Feed the explicit weighted local evaluation into the canonical
specialization of the independent-orders theorem. -/
theorem Realizes.geometricOrders {P : Type} [Group G] [Fintype G] {T a δ : ℝ} {m : ℕ}
    {std : StandardData E G P} {c : G → G} {D : FiniteBands G (Fin (m+1))}
    {C : Form G (Fin (m+1))} {V : GeometricVol G (Fin (m+1)) E}
    (h : Realizes D C V) (hscalar : ∀ k, (D.band k).ScalarLengthIdentity)
    (hASH : StandardASH std (Overlap.w T m) δ C (Archimedean.canonical c T a m) V) :
    GeometricOrders std c T a m δ C :=
  ⟨D.scalarVolume, V, h.scalarRule hscalar, h.presented, hASH⟩

end ArtinSpectralHeight.Signed.ASHJet
