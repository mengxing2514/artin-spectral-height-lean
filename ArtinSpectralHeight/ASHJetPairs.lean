import ArtinSpectralHeight.ASHJet

/-!
# Ordering two aligned slots does not change the local contacts

ASH (6.17) is an unordered-pair sum. With symmetric coefficients, this
is half of the off-diagonal double sum irrespective of the enumeration.
This step handles identical-frequency pairs, and permits reindexing the
distinct-frequency pairs separately by their higher frequency.
-/

noncomputable section

namespace ArtinSpectralHeight.Signed.ASHJet.Band

variable {G I : Type}

theorem pairs_eq_half (b : Band G I) (f : Fin b.slots → ℝ)
    (hsymm : ∀ i j, b.coefficient i j = b.coefficient j i) :
    b.pairs f = (∑ i, ∑ j,
      if i ≠ j then b.coefficient i j * f i * f j else 0) / 2 := by
  classical
  let F := fun i j => b.coefficient i j * f i * f j
  have hF (i j) : F i j = F j i := by
    unfold F
    rw [hsymm i j]
    ring
  have hsplit (i j : Fin b.slots) :
      (if i ≠ j then F i j else 0) =
        (if i < j then F i j else 0) + (if j < i then F j i else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne, not_lt_of_gt hij]
    · subst j
      simp
    · simp [hij, hij.ne', not_lt_of_gt hij, hF i j]
  have hrev : (∑ i, ∑ j, if j < i then F j i else 0) =
        ∑ i, ∑ j, if i < j then F i j else 0 := Finset.sum_comm
  change (∑ i, ∑ j, if i < j then F i j else 0) =
    (∑ i, ∑ j, if i ≠ j then F i j else 0) / 2
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hrev]
  ring

#print axioms pairs_eq_half

end ArtinSpectralHeight.Signed.ASHJet.Band
