import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The kernel-generation argument in ASH §6.2 on a selected component:
one step of lifting modulo the uniformizer, followed by adic summation.
The input `complete` is completeness for the uniformizer-adic topology
in its series formulation. No closedness of the candidate kernel ideal
or Noetherian hypothesis is used.
-/
namespace ArtinSpectralHeight.Signed.ASHJet

open scoped BigOperators

section
variable {S O : Type} [CommRing S] [CommRing O] [IsDomain O]
variable (eval : S →+* O) (π ξ : S)

theorem kernel_eq_span_of_adic_lifting
    (hξ : eval ξ = 0) (hπ : eval π ≠ 0)
    (step : ∀ x : S, eval x = 0 → ∃ a b : S, x = ξ * a + π * b)
    (complete : ∀ a : ℕ → S, ∃ q : S, ∀ n : ℕ, π ^ n ∣ q - ∑ k ∈ Finset.range n, π ^ k * a k)
    (separated : ∀ x : S, (∀ n : ℕ, π ^ n ∣ x) → x = 0) :
    RingHom.ker eval = Ideal.span {ξ} := by
  classical
  apply le_antisymm
  · intro x hx
    have hrem {y a b : S} (hy : eval y = 0) (he : y = ξ * a + π * b) : eval b = 0 := by
      rw [he, map_add, map_mul, map_mul, hξ, zero_mul, zero_add] at hy
      exact (mul_eq_zero.mp hy).resolve_left hπ
    let next (y : { t : S // eval t = 0 }) : { t : S // eval t = 0 } :=
      ⟨Classical.choose (Classical.choose_spec (step y y.property)),
        hrem y.property (Classical.choose_spec (Classical.choose_spec (step y y.property)))⟩
    let r : ℕ → {t : S // eval t = 0} :=
      Nat.rec ⟨x, RingHom.mem_ker.mp hx⟩ (fun _ y => next y)
    let a (n : ℕ) : S := Classical.choose (step (r n).val (r n).property)
    have hr (n : ℕ) : (r n).val = ξ * a n + π * (r (n+1)).val := by
      change (r n).val = ξ * a n + π * (next (r n)).val
      exact Classical.choose_spec (Classical.choose_spec (step (r n).val (r n).property))
    have hpartial (n : ℕ) :
        x = ξ * (∑ k ∈ Finset.range n, π ^ k * a k) + π ^ n * (r n).val := by
      induction n with
      | zero => simp [r]
      | succ n ih =>
        calc
          x = ξ * (∑ k ∈ Finset.range n, π ^ k * a k) +
                  π ^ n * (ξ * a n + π * (r (n+1)).val) := by rw [← hr n, ← ih]
          _ = _ := by rw [Finset.sum_range_succ, pow_succ]; ring
    obtain ⟨q, hq⟩ := complete a
    have hdiff : x - ξ * q = 0 := separated _ (fun n => by
      obtain ⟨z, hz⟩ := hq n
      refine ⟨(r n).val - ξ * z, ?_⟩
      have hq' := sub_eq_iff_eq_add.mp hz
      calc
        x - ξ * q = (ξ * (∑ k ∈ Finset.range n, π ^ k * a k) + π ^ n * (r n).val) -
            ξ * (π ^ n * z + ∑ k ∈ Finset.range n, π ^ k * a k) :=
          congrArg₂ (fun y t : S => y - ξ * t) (hpartial n) hq'
        _ = _ := by ring)
    exact Ideal.mem_span_singleton.mpr ⟨q, sub_eq_zero.mp hdiff⟩
  · rw [Ideal.span_le]
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hξ)

/-- The single lifting step, obtained solely from the tilt reduction and
divisibility in the tilt. The lift need not be an additive ring map. -/
theorem kernel_eq_span_of_tilt_reduction
    {V : Type} [CommRing V] (red : S →+* V) (lift : V → S) (z₀ : V)
    (hξ : eval ξ = 0) (hπ : eval π ≠ 0)
    (redξ : red ξ = -z₀)
    (redlift : ∀ z : V, red (lift z) = z)
    (redker : ∀ x : S, red x = 0 → π ∣ x)
    (tiltDvd : ∀ x : S, eval x = 0 → z₀ ∣ red x)
    (complete : ∀ a : ℕ → S, ∃ q : S, ∀ n : ℕ, π ^ n ∣ q - ∑ k ∈ Finset.range n, π ^ k * a k)
    (separated : ∀ x : S, (∀ n : ℕ, π ^ n ∣ x) → x = 0) :
    RingHom.ker eval = Ideal.span {ξ} := by
  refine kernel_eq_span_of_adic_lifting eval π ξ hξ hπ (fun x hx => ?_) complete separated
  obtain ⟨z, hz⟩ := tiltDvd x hx
  have hr : red (x - ξ * lift (-z)) = 0 := by
    rw [map_sub, map_mul, redξ, redlift, hz, neg_mul_neg, sub_self]
  obtain ⟨b, hb⟩ := redker _ hr
  exact ⟨lift (-z), b, by rw [sub_eq_iff_eq_add.mp hb, add_comm]⟩

#print axioms kernel_eq_span_of_tilt_reduction
end

section Components
variable {C O : Type} [DecidableEq C] [CommRing O]
variable {S : C → Type} [∀ c, CommRing (S c)] (c : C) (ξ : S c)

/-- Extend a kernel generator by units on the non-selected factors. -/
def componentParameter (d : C) : S d :=
  if h : c = d then h ▸ ξ else 1

@[simp] theorem componentParameter_same : componentParameter c ξ c = ξ := by
  simp [componentParameter]

theorem componentParameter_regular (hξ : Function.Injective (ξ * ·)) :
    Function.Injective (componentParameter c ξ * ·) := by
  intro x y hxy
  funext d
  have h := congrFun hxy d
  change componentParameter c ξ d * x d = componentParameter c ξ d * y d at h
  by_cases hd : c = d
  · subst d
    exact hξ (by simpa using h)
  · simpa [componentParameter, hd] using h

theorem componentParameter_kernel (ev : S c →+* O)
    (hk : RingHom.ker ev = Ideal.span {ξ}) :
    RingHom.ker (ev.comp (Pi.evalRingHom S c)) = Ideal.span {componentParameter c ξ} := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply]
  change ev (x c) = 0 ↔ x ∈ Ideal.span {componentParameter c ξ}
  rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun d => if h : c = d then h ▸ a else x d, ?_⟩
    funext d
    by_cases hd : c = d
    · subst d
      simpa [componentParameter] using ha
    · simp [componentParameter, hd]
  · rintro ⟨a, ha⟩
    refine ⟨a c, ?_⟩
    simpa using congrFun ha c

#print axioms componentParameter_kernel
end Components
end ArtinSpectralHeight.Signed.ASHJet
