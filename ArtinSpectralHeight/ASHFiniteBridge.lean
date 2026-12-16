import ArtinSpectralHeight.ASHBandIntegration
import ArtinSpectralHeight.ASHLocalExpand
import ArtinSpectralHeight.ASHLocalIndex

/-!
# Assembling the finite place contacts

All place weights and lower ramification groups are the same as in the
residue-data construction. Primes not contributing off the diagonal
can still be present, to carry the different and conductor terms.
-/
noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

open Signed.ASHJet ASHResidue

variable {G : Type} [Group G] [Fintype G]
attribute [local instance] PrimePlaces.placeAction PrimePlaces.residueGroup PrimePlaces.residueAction

/-- Finite rational-prime menu large enough for the chosen window and
all ramification. Place weights are independently normalized for each
rational prime. The local scalar and rank-two jet data are shared. -/
structure GlobalPresentation (T : ℝ) (m : ℕ) (P : ℕ → PrimePlaces G) where
  primes : Finset ℕ
  prime : ∀ p ∈ primes, p.Prime
  complete : ∀ n ∈ dirichletCutoff T, IsPrimePow n → n.minFac ∈ primes
  shiftCount : ℕ → ℕ
  covers : ∀ p ∈ primes, T ≤ (shiftCount p : ℝ) * Real.log p
  ramification : ∀ p (v : Fin (P p).count), Ramification ((P p).data v)
  bands : ∀ p (_v : Fin (P p).count), FiniteBands G (Fin (m+1))
  localBand : ∀ p ∈ primes, ∀ v,
    Presentation (ramification p v) p T m (shiftCount p) (bands p v)

namespace GlobalPresentation

variable {T : ℝ} {m : ℕ} {P : ℕ → PrimePlaces G} (D : GlobalPresentation T m P)

abbrev Place := Σ p : (D.primes : Type), Fin (P p).count

def lower : Inertia.LowerFamily G where
  count := Fintype.card D.Place
  n k := let b := (Fintype.equivFin D.Place).symm k; (P b.1).weight b.2
  nonneg k := (P _).nonneg _
  logp k := let b := (Fintype.equivFin D.Place).symm k; Real.log b.1
  logp_pos k := by
    dsimp
    exact Real.log_pos (by exact_mod_cast (D.prime _ ((Fintype.equivFin D.Place).symm k).1.property).one_lt)
  depth k := let b := (Fintype.equivFin D.Place).symm k; (D.ramification b.1 b.2).depth
  lower k := let b := (Fintype.equivFin D.Place).symm k; (D.ramification b.1 b.2).lower

def contact (f : G → Fin (m+1) → ℝ) : ℝ :=
  ∑ p ∈ D.primes, ∑ v, (P p).weight v * (D.bands p v).contact f

theorem contact_place (f : G → Fin (m+1) → ℝ) :
    (∑ x : D.Place, (P x.1).weight x.2 * (D.bands x.1 x.2).contact f) = D.contact f := by
  rw [Fintype.sum_sigma, contact]
  exact Finset.sum_coe_sort D.primes (fun p : ℕ => ∑ v, (P p).weight v * (D.bands p v).contact f)

theorem beta_eq (t : G) :
    Inertia.beta D.lower t =
      ∑ p ∈ D.primes, ∑ v, (P p).weight v * (D.ramification p v).diagonal p t := by
  unfold Inertia.beta lower
  rw [← Finset.sum_coe_sort D.primes]
  calc
    _ = ∑ x : D.Place, (P x.1).weight x.2 * (D.ramification x.1 x.2).diagonal x.1 t := by
      symm
      refine Fintype.sum_equiv (Fintype.equivFin D.Place) _ _ ?_
      intro x
      let H (y : D.Place) := (P y.1).weight y.2 *
        (Real.log y.1 / (Nat.card ((D.ramification y.1 y.2).lower 0) : ℝ) *
          ∑ j, Inertia.hit ((D.ramification y.1 y.2).lower j) t)
      change (P x.1).weight x.2 * (D.ramification x.1 x.2).diagonal x.1 t =
        H ((Fintype.equivFin D.Place).symm ((Fintype.equivFin D.Place) x))
      rw [(Fintype.equivFin D.Place).symm_apply_apply x]
      simp only [H, Ramification.diagonal, Ramification.unit, (D.ramification x.1 x.2).lower_zero]
    _ = _ := Fintype.sum_sigma _

theorem localContact (p : ℕ) (hp : p ∈ D.primes) (v : Fin (P p).count)
    (f : G → Fin (m+1) → ℝ) :
    (D.bands p v).contact f =
      (∑ i, Overlap.w T m i * (D.ramification p v).inertiaCorr p f i)/2 +
        ∑ n ∈ (dirichletCutoff T).filter (fun n => IsPrimePow n ∧ n.minFac = p),
          ArithmeticFunction.vonMangoldt n *
            ∑ i, ∑ j, Overlap.q T m (Real.log n) i j *
              Ramification.frobCorr (A := (P p).data v) (n.factorization p) f i j := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (D.prime p hp).one_lt
  rw [Presentation.contact_eq_weightedMeshSum (D.localBand p hp v) hp' f]
  rw [(D.ramification p v).local_expand p T m (D.shiftCount p) hp' (D.covers p hp) f]
  congr 1
  exact sum_localPrimePowers (D.prime p hp) T m (D.covers p hp) (fun a => Ramification.frobCorr (A := (P p).data v) a f)

theorem packet_expand (P : ℕ → PrimePlaces G) (p a : ℕ) (f : G → Fin (m+1) → ℝ) (i j : Fin (m+1)) :
    Inertia.cosetEval ((P p).cosets a) (fun t => ∑ g, f g i * f (t⁻¹*g) j) =
      ∑ v, (P p).weight v * Ramification.frobCorr (A := (P p).data v) a f i j := rfl

/-- The ramification part is grouped separately from unequal shifts. -/
theorem sum_inertia (f : G → Fin (m+1) → ℝ) :
    (∑ p ∈ D.primes, ∑ v, (P p).weight v *
      ∑ i, Overlap.w T m i * (D.ramification p v).inertiaCorr p f i) =
      ∑ i, Overlap.w T m i * ∑ t, Inertia.beta D.lower t * ∑ g, f g i * f (t⁻¹*g) i := by
  let H (i : Fin (m+1)) (t : G) := ∑ g, f g i * f (t⁻¹*g) i
  let F (p : ℕ) (v : Fin (P p).count) (i : Fin (m+1)) (t : G) :=
    (P p).weight v * ((D.ramification p v).diagonal p t *
      (Overlap.w T m i * H i t))
  change _ = ∑ i, Overlap.w T m i * ∑ t, Inertia.beta D.lower t * H i t
  calc
    _ = ∑ p ∈ D.primes, ∑ v, ∑ i, ∑ t, F p v i t := by
      change (∑ p ∈ D.primes, ∑ v, (P p).weight v *
          ∑ i, Overlap.w T m i * ∑ t, (D.ramification p v).diagonal p t * H i t) = _
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      simp only [F]
      ring
    _ = ∑ i, ∑ t, ∑ p ∈ D.primes, ∑ v, F p v i t := by
      have h₁ : (∑ p ∈ D.primes, ∑ v, ∑ i, ∑ t, F p v i t) =
          ∑ p ∈ D.primes, ∑ i, ∑ v, ∑ t, F p v i t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h₁, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h₂ : (∑ p ∈ D.primes, ∑ v, ∑ t, F p v i t) =
          ∑ p ∈ D.primes, ∑ t, ∑ v, F p v i t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h₂, Finset.sum_comm]
    _ = _ := by
      simp only [D.beta_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [F]
      ring

/-- The unequal-shift part uses the same packet as the Euler factor. -/
theorem sum_frobenius (f : G → Fin (m+1) → ℝ) :
    (∑ p ∈ D.primes, ∑ v, (P p).weight v *
      ∑ n ∈ (dirichletCutoff T).filter (fun n => IsPrimePow n ∧ n.minFac = p),
        ArithmeticFunction.vonMangoldt n *
          ∑ i, ∑ j, Overlap.q T m (Real.log n) i j *
            Ramification.frobCorr (A := (P p).data v) (n.factorization p) f i j) =
      ∑ n ∈ dirichletCutoff T, ArithmeticFunction.vonMangoldt n *
        ∑ i, ∑ j, Overlap.q T m (Real.log n) i j *
          Inertia.cosetEval (PrimePlaces.packets P n) (fun t => ∑ g, f g i * f (t⁻¹*g) j) := by
  let F (p : ℕ) (v : Fin (P p).count) (n : ℕ) :=
    (P p).weight v * (if IsPrimePow n ∧ n.minFac = p then
      ArithmeticFunction.vonMangoldt n *
        ∑ i, ∑ j, Overlap.q T m (Real.log n) i j *
          Ramification.frobCorr (A := (P p).data v) (n.factorization p) f i j else 0)
  have hf₀ :
      (∑ p ∈ D.primes, ∑ v, (P p).weight v *
        ∑ n ∈ (dirichletCutoff T).filter (fun n => IsPrimePow n ∧ n.minFac = p),
          ArithmeticFunction.vonMangoldt n *
            ∑ i, ∑ j, Overlap.q T m (Real.log n) i j *
              Ramification.frobCorr (A := (P p).data v) (n.factorization p) f i j) =
      ∑ p ∈ D.primes, ∑ v, ∑ n ∈ dirichletCutoff T, F p v n := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
  rw [hf₀]
  have h₁ : (∑ p ∈ D.primes, ∑ v, ∑ n ∈ dirichletCutoff T, F p v n) =
      ∑ p ∈ D.primes, ∑ n ∈ dirichletCutoff T, ∑ v, F p v n :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h₁, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hp : IsPrimePow n
  · have hmem := D.complete n hn hp
    rw [Finset.sum_eq_single_of_mem n.minFac hmem]
    · unfold F
      simp only [hp, true_and, ite_true, PrimePlaces.packets, packet_expand (P := P)]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_congr rfl fun v _ => by ring
    · intro p _ hp'
      simp [F, hp, Ne.symm hp']
  · simp [F,hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

/-- ASH (6.17) is now exactly the Frobenius contact in the core theorem,
rather than an external equality of arbitrary forms. -/
theorem contact_matches (f : G → Fin (m+1) → ℝ) :
    D.contact f =
      Frobenius.contact (Inertia.beta D.lower) (fun n => Inertia.sigma (PrimePlaces.packets P n))
        ArithmeticFunction.vonMangoldt (dirichletCutoff T) (Overlap.w T m)
        (fun n => Overlap.q T m (Real.log n)) f f := by
  rw [Frobenius.contact_apply]
  unfold contact
  calc
    _ = (∑ p ∈ D.primes, ∑ v, (P p).weight v *
      ((∑ i, Overlap.w T m i * (D.ramification p v).inertiaCorr p f i)/2 +
        ∑ n ∈ (dirichletCutoff T).filter (fun n => IsPrimePow n ∧ n.minFac = p),
          ArithmeticFunction.vonMangoldt n *
            ∑ i, ∑ j, Overlap.q T m (Real.log n) i j *
              Ramification.frobCorr (A := (P p).data v) (n.factorization p) f i j)) := by
      exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun v _ =>
        congrArg ((P p).weight v * ·) (D.localContact p hp v f)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
      rw [D.sum_inertia, D.sum_frobenius]
      simp only [Inertia.sum_sigma]
      ring

end GlobalPresentation
end ArtinSpectralHeight.ASHBand