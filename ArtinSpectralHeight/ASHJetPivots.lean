import ArtinSpectralHeight.ASHJet

/-!
# Scalar local contact count from the single-layer pivot law

The scalar proof in ASH Lemma 6.18(a) increments an order one layer at a
time. A factor from the current slot is divided out; a factor from
any other slot contributes its contact to the increment. This module
checks the counting and the zero-order base case. The arithmetic
single-layer length formula remains external.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed.ASHJet.Band

variable {G I : Type}

attribute [local instance] Band.aRing Band.sRing Band.algebra

def addLayer {b : Band G I} (q : Fin b.slots → ℕ) (j : Fin b.slots) :
    Fin b.slots → ℕ :=
  Function.update q j (q j + 1)

def pivotContact (b : Band G I) (q : Fin b.slots → ℕ) (j : Fin b.slots) : ℝ :=
  (∑ i, if i < j then b.coefficient i j * (q i : ℝ) else 0) +
    ∑ k, if j < k then b.coefficient j k * (q k : ℝ) else 0

/-- The primitive scalar law proved by one-layer colength and factor
evaluation in ASH (6.18), §6.6, proof of Lemma 6.18(a). -/
def ScalarPivotLaw (b : Band G I) : Prop :=
  ∀ q j, b.scalarLength (addLayer q j) = b.scalarLength q + b.pivotContact q j

theorem scalarLength_zero (b : Band G I) :
    b.scalarLength (fun _ => 0) = 0 := by
  let Q := Target b.parameter (fun _ => 0) ⧸
    (scalarMap (A := b.A) b.parameter (fun _ => 0)).range
  change b.length.value Q = 0
  have hQ : b.length.admissible Q := b.scalar_ok _
  have he := b.length.iso (LinearEquiv.ofSubsingleton (R := b.A) (M := Q) (M₂ := Q × Q))
  rw [b.length.additive hQ hQ] at he
  linarith

theorem pairs_zero (b : Band G I) :
    b.pairs (fun _ => 0) = 0 := by
  classical
  simp [pairs]

theorem pairs_addLayer (b : Band G I) (q : Fin b.slots → ℕ) (j : Fin b.slots) :
    b.pairs (fun i => (addLayer q j i : ℝ)) =
      b.pairs (fun i => (q i : ℝ)) + b.pivotContact q j := by
  classical
  apply (sub_eq_iff_eq_add' ).mp
  unfold pairs pivotContact
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have h (i k : Fin b.slots) :
      (if i < k then b.coefficient i k * (addLayer q j i : ℝ) * (addLayer q j k : ℝ)
        else 0) - (if i < k then b.coefficient i k * (q i : ℝ) * (q k : ℝ) else 0) =
      (if k = j then (if i < j then b.coefficient i j * (q i : ℝ) else 0) else 0) +
        (if i = j then (if j < k then b.coefficient j k * (q k : ℝ) else 0) else 0) := by
    by_cases h₁ : i = j
    · subst i
      by_cases h₂ : k = j
      · subst k
        simp
      by_cases hlt : j < k
      · simp [addLayer, h₂, hlt]
        ring
      · simp [h₂, hlt]
    by_cases h₂ : k = j
    · subst k
      by_cases hlt : i < j
      · simp [addLayer, h₁, hlt]
        ring
      · simp [h₁, hlt]
    · simp [addLayer, h₁, h₂]
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfin : (∑ i, ∑ k, if i = j then
      (if j < k then b.coefficient j k * (q k : ℝ) else 0) else 0) =
        ∑ k, if j < k then b.coefficient j k * (q k : ℝ) else 0 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hfin]

theorem ScalarPivotLaw.scalarLengthIdentity {b : Band G I}
    (h : b.ScalarPivotLaw) : b.ScalarLengthIdentity := by
  classical
  intro q
  generalize hs : ∑ i, q i = n
  induction n using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    by_cases hzero : ∀ i, q i = 0
    · have hq : q = fun _ => 0 := funext hzero
      subst q
      rw [b.scalarLength_zero]
      simpa using (b.pairs_zero).symm
    · have hs' : ∃ j, q j ≠ 0 := Classical.not_forall.mp hzero
      obtain ⟨j, hj⟩ := hs'
      let q' := Function.update q j (q j - 1)
      have hlt : (∑ i, q' i) < n := by
        rw [← hs]
        apply Finset.sum_lt_sum
        · intro i _
          by_cases hij : i = j
          · subst i
            simp [q']
          · simp [q', hij]
        · refine ⟨j, Finset.mem_univ _, ?_⟩
          simpa [q'] using Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos
      have hback : addLayer q' j = q := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [addLayer, q', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        · simp [addLayer, q', hij]
      have hsmall := ih (∑ i, q' i) hlt q' rfl
      nth_rw 1 [← hback]
      rw [h, hsmall, ← b.pairs_addLayer, hback]

#print axioms ScalarPivotLaw.scalarLengthIdentity

end ArtinSpectralHeight.Signed.ASHJet.Band
