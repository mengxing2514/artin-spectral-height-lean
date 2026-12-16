import ArtinSpectralHeight.ASHAdicKernel
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! The divisibility comparison for the first step of the ASH kernel
argument. A valuation is used only on nonzero elements. In particular,
zero in the tilt is handled without assigning it a finite value. -/
namespace ArtinSpectralHeight.Signed.ASHJet

theorem tilt_dvd_of_evaluation_zero
    {S O V : Type} [CommRing S] [CommRing O] [IsDomain O] [CommRing V]
    (eval : S →+* O) (red : S →+* V) (lift : V → S) (π : S) (z₀ : V)
    (ν : O → ℝ) (v : V → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (hπ : eval π ≠ 0) (hz : z₀ ≠ 0) (hz₀ : eval (lift z₀) = eval π)
    (nonneg : ∀ o, o ≠ 0 → 0 ≤ ν o)
    (neg : ∀ o, o ≠ 0 → ν (-o) = ν o)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (lift_ne : ∀ z, z ≠ 0 → eval (lift z) ≠ 0)
    (lift_val : ∀ z, z ≠ 0 → ν (eval (lift z)) = scale * v z)
    (lift_red : ∀ z, red (lift z) = z)
    (redker : ∀ x, red x = 0 → π ∣ x)
    (dvd_of_le : ∀ z, z ≠ 0 → v z₀ ≤ v z → z₀ ∣ z)
    (x : S) (hx : eval x = 0) : z₀ ∣ red x := by
  by_cases h : red x = 0
  · rw [h]; exact dvd_zero _
  obtain ⟨a, ha⟩ := redker (x - lift (red x)) (by rw [map_sub, lift_red, sub_self])
  have he : eval (lift (red x)) = -(eval π * eval a) := by
    have h' := congrArg eval ha
    rw [map_sub, map_mul, hx, zero_sub] at h'
    simpa using congrArg Neg.neg h'
  have hpa : eval π * eval a ≠ 0 := by
    intro hh
    exact lift_ne _ h (by rw [he, hh, neg_zero])
  have ha' : eval a ≠ 0 := by
    intro hh
    exact hpa (by rw [hh, mul_zero])
  have hf : ν (eval (lift (red x))) = ν (eval π) + ν (eval a) := by
    rw [he, neg _ hpa, mul _ _ hπ ha']
  have hv₀ : ν (eval π) = scale * v z₀ := hz₀ ▸ lift_val _ hz
  rw [lift_val _ h, hv₀] at hf
  exact dvd_of_le _ h (le_of_mul_le_mul_left (by linarith [nonneg _ ha']) hscale)

theorem kernel_eq_span_of_valuation_lifts
    {S O V : Type} [CommRing S] [CommRing O] [IsDomain O] [CommRing V]
    (eval : S →+* O) (red : S →+* V) (lift : V → S) (π : S) (z₀ : V)
    (ν : O → ℝ) (v : V → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (hπ : eval π ≠ 0) (hz : z₀ ≠ 0) (hz₀ : eval (lift z₀) = eval π)
    (nonneg : ∀ o, o ≠ 0 → 0 ≤ ν o)
    (neg : ∀ o, o ≠ 0 → ν (-o) = ν o)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (lift_ne : ∀ z, z ≠ 0 → eval (lift z) ≠ 0)
    (lift_val : ∀ z, z ≠ 0 → ν (eval (lift z)) = scale * v z)
    (lift_red : ∀ z, red (lift z) = z)
    (redker : ∀ x, red x = 0 → π ∣ x)
    (dvd_of_le : ∀ z, z ≠ 0 → v z₀ ≤ v z → z₀ ∣ z)
    (redπ : red π = 0)
    (complete : ∀ a : ℕ → S, ∃ q : S, ∀ n : ℕ, π ^ n ∣ q - ∑ k ∈ Finset.range n, π ^ k * a k)
    (separated : ∀ x : S, (∀ n : ℕ, π ^ n ∣ x) → x = 0) :
    RingHom.ker eval = Ideal.span {π - lift z₀} := by
  have hξ : eval (π - lift z₀) = 0 := by rw [map_sub, hz₀, sub_self]
  have hred : red (π - lift z₀) = -z₀ := by rw [map_sub, redπ, lift_red, zero_sub]
  exact kernel_eq_span_of_tilt_reduction eval π _ red lift z₀ hξ hπ hred lift_red redker
    (tilt_dvd_of_evaluation_zero eval red lift π z₀ ν v scale hscale hπ hz hz₀ nonneg neg
      mul lift_ne lift_val lift_red redker dvd_of_le) complete separated

#print axioms tilt_dvd_of_evaluation_zero
#print axioms kernel_eq_span_of_valuation_lifts
end ArtinSpectralHeight.Signed.ASHJet
