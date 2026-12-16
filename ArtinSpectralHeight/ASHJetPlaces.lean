import ArtinSpectralHeight.ASHJet
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted finite-place sums of the zero-shift jet presentation

Each place is supplied with a finite partition of its simple base band.
In the place's own bands, the band weights are the measure of the cell;
the place degree weight is applied here, exactly once.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed.ASHJet

variable {G I E P : Type} [Fintype P]

namespace Band

/-- Oriented bilinear extension of the unordered sum: on equal profiles
the ordering of distinct slots is immaterial for symmetric coefficients. -/
def pairForm (b : Band G I) : Form G I where
  toFun f :=
    { toFun g := ∑ i, ∑ j, if i < j then b.coefficient i j * b.pull f i * b.pull g j else 0
      map_add' g h := by
        simp only [Band.pull, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp_all
      map_smul' r g := by
        simp only [Band.pull, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp_all; ring }
  map_add' g h := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Band.pull, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all; ring
  map_smul' r f := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Band.pull,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all; ring

theorem pairForm_apply (b : Band G I) (f : G → I → ℝ) :
    b.pairForm f f = b.pairs (b.pull f) := rfl

/-- Apply the place weight to every base cell belonging to that place. -/
def reweight (b : Band G I) (n : ℝ) : Band G I :=
  { b with weight := n * b.weight }

theorem reweight_scalar (b : Band G I) (n : ℝ)
    (h : b.ScalarLengthIdentity) : (b.reweight n).ScalarLengthIdentity := h

end Band

namespace FiniteBands

def contactForm (D : FiniteBands G I) : Form G I :=
  ∑ k, (D.band k).weight • (D.band k).pairForm

theorem contactForm_apply (D : FiniteBands G I) (f : G → I → ℝ) :
    D.contactForm f f = D.contact f := by
  simp only [contactForm, contact, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Band.pairForm_apply]

end FiniteBands

private def placeEquiv (D : P → FiniteBands G I) :
    (Σ v, Fin (D v).count) ≃ Fin (∑ v, (D v).count) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sigma]))

/-- Flatten the disjoint union of places and their own band cells. -/
def flattenPlaces (n : P → ℝ) (D : P → FiniteBands G I) : FiniteBands G I where
  count := ∑ v, (D v).count
  band i :=
    let x := (placeEquiv D).symm i
    ((D x.1).band x.2).reweight (n x.1)

private theorem flattenPlaces_sum (n : P → ℝ) (D : P → FiniteBands G I)
    (F : Band G I → ℝ) :
    (∑ k, F ((flattenPlaces n D).band k)) =
      ∑ v, ∑ k, F (((D v).band k).reweight (n v)) := by
  calc
    _ = ∑ x : (Σ v, Fin (D v).count), F (((D x.1).band x.2).reweight (n x.1)) := by
      symm
      apply Fintype.sum_equiv (placeEquiv D)
      intro x
      change F (((D x.1).band x.2).reweight (n x.1)) = F
        (((D ((placeEquiv D).symm ((placeEquiv D) x)).1).band
          ((placeEquiv D).symm ((placeEquiv D) x)).2).reweight
          (n ((placeEquiv D).symm ((placeEquiv D) x)).1))
      let H : (Σ v, Fin (D v).count) → ℝ :=
        fun y => F (((D y.1).band y.2).reweight (n y.1))
      exact congrArg H ((placeEquiv D).symm_apply_apply x).symm
    _ = _ := Fintype.sum_sigma _

theorem flattenPlaces_scalarVolume (n : P → ℝ) (D : P → FiniteBands G I)
    (a : G → I → ℕ) :
    (flattenPlaces n D).scalarVolume a = ∑ v, n v * (D v).scalarVolume a := by
  unfold FiniteBands.scalarVolume
  rw [flattenPlaces_sum n D (fun b => b.weight * b.scalarLength (b.pull a))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
  change (n v * ((D v).band k).weight) * ((D v).band k).scalarLength (((D v).band k).pull a) =
    n v * (((D v).band k).weight * ((D v).band k).scalarLength (((D v).band k).pull a))
  ring

theorem flattenPlaces_axisVolume (n : P → ℝ) (D : P → FiniteBands G I)
    (a : G → I → ℕ) (l : G → I → Bool) :
    (flattenPlaces n D).axisVolume a l = ∑ v, n v * (D v).axisVolume a l := by
  unfold FiniteBands.axisVolume
  rw [flattenPlaces_sum n D (fun b => b.weight * b.axisLength (b.pull a) (b.pull l))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
  change (n v * ((D v).band k).weight) * ((D v).band k).axisLength
      (((D v).band k).pull a) (((D v).band k).pull l) =
    n v * (((D v).band k).weight * ((D v).band k).axisLength
      (((D v).band k).pull a) (((D v).band k).pull l))
  ring

theorem flattenPlaces_contact (n : P → ℝ) (D : P → FiniteBands G I) (f : G → I → ℝ) :
    (flattenPlaces n D).contact f = ∑ v, n v * (D v).contact f := by
  unfold FiniteBands.contact
  rw [flattenPlaces_sum n D (fun b => b.weight * b.pairs (b.pull f))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
  change (n v * ((D v).band k).weight) * ((D v).band k).pairs (((D v).band k).pull f) =
    n v * (((D v).band k).weight * ((D v).band k).pairs (((D v).band k).pull f))
  ring

theorem flattenPlaces_scalarIdentity (n : P → ℝ) (D : P → FiniteBands G I)
    (h : ∀ v k, ((D v).band k).ScalarLengthIdentity) (i : Fin (flattenPlaces n D).count) :
    ((flattenPlaces n D).band i).ScalarLengthIdentity := by
  change (((D ((placeEquiv D).symm i).1).band ((placeEquiv D).symm i).2).reweight _).ScalarLengthIdentity
  exact Band.reweight_scalar _ _ (h _ _)

section Realization

variable [Field E]

/-- Once the zero-flag coordinate volume at each place is calculated
by its literal zero-shift (6.18) cokernel on each cell, the weighted
contact identity is automatic from the same bands. -/
theorem realizes_flattenPlaces (n : P → ℝ) (D : P → FiniteBands G I)
    (V : P → GeometricVol G I E)
    (hV : ∀ v a l, Signed.axisVolume (V v) a l = (D v).axisVolume a l) :
    Realizes (flattenPlaces n D) (∑ v, n v • (D v).contactForm)
      (fun a x => ∑ v, n v * V v a x) := by
  constructor
  · intro a l
    rw [flattenPlaces_axisVolume]
    exact Finset.sum_congr rfl (fun v _ => congrArg (n v * ·) (hV v a l))
  · intro f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      FiniteBands.contactForm_apply, flattenPlaces_contact]

end Realization

#print axioms realizes_flattenPlaces

end ArtinSpectralHeight.Signed.ASHJet
