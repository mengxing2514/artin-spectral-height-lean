import ArtinSpectralHeight.FiniteOrderSpectrum
import ArtinSpectralHeight.ClassicalEuler

/-!
# Connecting the actual right Euler product to the classical interface

The classical input supplies meromorphic continuation, its functional
equation, induction, and the determinant Euler product on Re > 1.
No separate assumption on initial nonvanishing, analyticity or the
logarithmic derivative appears. The same finite-order Frobenius
operator is used for the Euler determinant and every prime-power trace.
-/

noncomputable section

open Filter
open scoped Topology

namespace ArtinSpectralHeight

/-- Data for one rational Artin Euler product. Its local fields and the
underlying representation identify each W with an inertia-invariant
subspace and each F with arithmetic Frobenius on that subspace. -/
structure DeterminantEulerModel (amp : ℕ → ℂ) where
  W : Nat.Primes → Type
  [addGrp : ∀ p, AddCommGroup (W p)]
  [module : ∀ p, Module ℂ (W p)]
  [finiteDimensional : ∀ p, FiniteDimensional ℂ (W p)]
  F : ∀ p, Module.End ℂ (W p)
  orderFinite : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ (F p)^n = 1
  powTrace : ∀ (p : Nat.Primes) (k : ℕ), k ≠ 0 →
    amp (p.val ^ k) = (Real.log p.val : ℂ) * LinearMap.trace ℂ (W p) ((F p)^k)

attribute [local instance] DeterminantEulerModel.addGrp DeterminantEulerModel.module
  DeterminantEulerModel.finiteDimensional

namespace DeterminantEulerModel

variable {amp : ℕ → ℂ} (D : DeterminantEulerModel amp)

def localFactor (p : Nat.Primes) (s : ℂ) : ℂ :=
  (LinearMap.det ((1 : Module.End ℂ (D.W p)) - (p.val : ℂ)^(-s) • D.F p))⁻¹

theorem hasProd {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ n, ‖amp n‖ ≤ r * ArithmeticFunction.vonMangoldt n)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p => D.localFactor p s) (eulerGerm amp s) := by
  let d := finiteOrderEulerEigenData D.W D.F D.orderFinite
  have hlocal (p : Nat.Primes) : d.pFactor p s = D.localFactor p s := by
    change (∏ j : Fin (d.dim p), (1 - d.eigen p j * (p.val : ℂ)^(-s))⁻¹) = _
    rw [Finset.prod_inv_distrib, localFactor]
    congr 1
    rw [(finiteOrderSpectrumOf D.F D.orderFinite p).det_factor]
    exact Finset.prod_congr rfl (fun j _ => by
      change 1 - d.eigen p j * (p.val : ℂ)^(-s) = 1 - (p.val : ℂ)^(-s) * d.eigen p j
      rw [mul_comm (d.eigen p j)])
  have htrace (p : Nat.Primes) (k : ℕ) (hk : k ≠ 0) :
      amp (p.val ^ k) = (Real.log p.val : ℂ) * d.powerTrace p k := by
    rw [D.powTrace p k hk, (finiteOrderSpectrumOf D.F D.orderFinite p).trace_power]
    rfl
  convert d.hasProd_eulerGerm hr ha htrace hs using 1
  exact funext (fun p => (hlocal p).symm)

end DeterminantEulerModel

/-- The classical input with the conventional determinant Euler product.
All logarithmic calculus on the right is proved upon conversion. -/
structure RawDetArtinData {ι : Type*}
    (L Λ : ι → ℂ → ℂ) (LK ΛK : ℂ → ℂ) (amp : ι → ℕ → ℂ) where
  meromorphic_L : ∀ i, Meromorphic (L i)
  meromorphic_Λ : ∀ i, Meromorphic (Λ i)
  meromorphic_LK : Meromorphic LK
  meromorphic_ΛK : Meromorphic ΛK
  localModel : ∀ i, DeterminantEulerModel (amp i)
  initialProduct : ∀ i (s : ℂ), 1 < s.re →
    HasProd (fun p => (localModel i).localFactor p s) (L i s)
  dual : ι → ι
  rootNumber : ι → ℂ
  root_ne : ∀ i, rootNumber i ≠ 0
  q : ι → ℝ
  q_pos : ∀ i, 0 < q i
  plus : ι → ℕ
  minus : ι → ℕ
  initial : ∀ i (s : ℂ), 1 < s.re →
    L i s = inverseCompletionFactor (q i) (plus i) (minus i) s * Λ i s
  fe : ∀ i (s : ℂ), Λ i =ᶠ[𝓝[≠] s] fun z => rootNumber i * Λ (dual i) (1-z)
  support : Finset ι
  mult : ι → ℕ
  induction : ∀ s : ℂ, 1 < s.re → LK s = ∏ i ∈ support, (L i s) ^ mult i
  completed_induction : ∀ s : ℂ, 1 < s.re → ΛK s = ∏ i ∈ support, (Λ i s) ^ mult i

namespace RawDetArtinData

variable {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ} {amp : ι → ℕ → ℂ}

def toRawEulerArtinData (D : RawDetArtinData L Λ LK ΛK amp) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i n, ‖amp i n‖ ≤ r i * ArithmeticFunction.vonMangoldt n) :
    RawEulerArtinData L Λ LK ΛK amp where
  meromorphic_L := D.meromorphic_L
  meromorphic_Λ := D.meromorphic_Λ
  meromorphic_LK := D.meromorphic_LK
  meromorphic_ΛK := D.meromorphic_ΛK
  eulerInitial i s hs := (D.initialProduct i s hs).unique
    ((D.localModel i).hasProd (hr i) (ha i) hs)
  dual := D.dual
  rootNumber := D.rootNumber
  root_ne := D.root_ne
  q := D.q
  q_pos := D.q_pos
  plus := D.plus
  minus := D.minus
  initial := D.initial
  fe := D.fe
  support := D.support
  mult := D.mult
  induction := D.induction
  completed_induction := D.completed_induction

end RawDetArtinData

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.DeterminantEulerModel.hasProd
#print axioms ArtinSpectralHeight.RawDetArtinData.toRawEulerArtinData
