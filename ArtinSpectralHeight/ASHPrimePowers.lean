import ArtinSpectralHeight.ASHBand
import ArtinSpectralHeight.ASHResidue
import ArtinSpectralHeight.FiniteContacts
import ArtinSpectralHeight.PrimeIndex
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Prime powers and normalization of local contacts

The rational prime indexing is canonical: the shift of n is log n and
the nonzero entries are exactly n = p^a. Actual local-field realization
supplies a finite list of places for each rational prime, with the
arithmetic Frobenius lift, and the actual lower ramification groups.
-/
noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHResidue

variable {G P R B : Type} [Group G] [MulAction G P] [Group R] [MulAction R B]

namespace Data
variable {v : P} (A : Data (G := G) (R := R) (B := B) v)

theorem normalizes_frob_power (a : ℕ) (i : A.inertia) :
    ((A.frob : G)^a)⁻¹ * (i : G) * (A.frob : G)^a ∈ A.inertia := by
  let i' : MulAction.stabilizer G v := ⟨i, A.inertia_subset_stabilizer i.property⟩
  have h := (A.mem_inertia_iff i').1 i.property
  apply (A.mem_inertia_iff ((A.frob^a)⁻¹ * i' * (A.frob^a))).2
  simp [h]

end Data

/-- One list of places above a rational prime. The type of its residue
automorphisms and embeddings may vary with the prime, but is shared by
the finite list of places in the package. -/
structure PrimePlaces (G : Type) [Group G] [Fintype G] where
  P : Type
  R : Type
  B : Type
  [placeAction : MulAction G P]
  [residueGroup : Group R]
  [residueAction : MulAction R B]
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ v, 0 ≤ weight v
  total : ∑ v, weight v = 1
  place : Fin count → P
  data : ∀ v, Data (G := G) (R := R) (B := B) (place v)

attribute [local instance] PrimePlaces.placeAction PrimePlaces.residueGroup PrimePlaces.residueAction

namespace PrimePlaces
variable {G : Type} [Group G] [Fintype G]

def cosets (A : PrimePlaces G) (a : ℕ) : Inertia.CosetFamily G where
  count := A.count
  n := A.weight
  nonneg := A.nonneg
  total := A.total
  inertia v := (A.data v).inertia
  frob v := (A.data v).frob
  power := a
  normalizes v := (A.data v).normalizes_frob_power a

/-- Non-prime powers are harmless, because von Mangoldt vanishes there.
This total definition needs neither partial factorization data nor an
abstract assignment of a power to each integer. -/
def packets (A : ℕ → PrimePlaces G) (n : ℕ) : Inertia.CosetFamily G :=
  (A n.minFac).cosets (n.factorization n.minFac)

theorem packets_prime_pow (A : ℕ → PrimePlaces G) {p a : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) : packets A (p^a) = (A p).cosets a := by
  unfold packets
  rw [hp.pow_minFac ha, hp.factorization_pow, Finsupp.single_eq_same]

end PrimePlaces
end ArtinSpectralHeight.ASHResidue

namespace ArtinSpectralHeight.ASHBand

/-- Every nonzero term in the finite Dirichlet cutoff is a unique
`p^a` with p prime, a positive. The shift and log-prime coefficient
are identified exactly. This allows the Frobenius packet theorem to
consume the actual algebraic prime-power bands, not an unrelated
collection of natural-number coefficients. -/
theorem vonMangoldt_primePow_reindex (s : Finset ℕ) (F : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (h : ∀ p a : ℕ, p.Prime → a ≠ 0 → p^a ∈ s → F (p^a) = K p a) :
    (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * F n) =
    ∑ n ∈ s.filter IsPrimePow,
      Real.log n.minFac * K n.minFac (n.factorization n.minFac) := by
  have he : ∀ n ∈ s, ArithmeticFunction.vonMangoldt n * F n =
      if IsPrimePow n then Real.log n.minFac * K n.minFac (n.factorization n.minFac) else 0 := by
    intro n hn
    rw [ArithmeticFunction.vonMangoldt_apply]
    by_cases hp : IsPrimePow n
    · rw [ite_eq_left hp, ite_eq_left hp]
      have he : n.minFac ^ n.factorization n.minFac = n := hp.minFac_pow_factorization_eq
      have hn1 : n ≠ 1 := hp.ne_one
      have ha : n.factorization n.minFac ≠ 0 := by
        intro hzero
        rw [hzero, pow_zero] at he
        exact hn1 he.symm
      have hh : n.minFac ^ n.factorization n.minFac ∈ s := by simpa only [he] using hn
      rw [← h _ _ (Nat.minFac_prime hn1) ha hh]
      exact congrArg (Real.log n.minFac * ·) (congrArg F he.symm)
    · simp [hp]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl he

end ArtinSpectralHeight.ASHBand
