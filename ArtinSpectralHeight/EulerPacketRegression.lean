import ArtinSpectralHeight.EulerPacket
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

noncomputable section
open scoped ComplexConjugate

namespace ArtinSpectralHeight.Regression

abbrev C2 := Multiplicative (ZMod 2)

def sign (t : C2) : ℂ := if t = 1 then 1 else -1

private def e : C2 := Multiplicative.ofAdd (1 : ZMod 2)

private theorem e_ne : e ≠ (1 : C2) := by decide

private theorem casesC2 (t : C2) : t = 1 ∨ t = e := by
  have h := (t.toAdd).val_lt
  have hval : t.toAdd.val = 0 ∨ t.toAdd.val = 1 := by omega
  rcases hval with ht | ht
  · left
    change t.toAdd = (0 : ZMod 2)
    exact (ZMod.val_injective 2) (ht.trans (by decide))
  · right
    change t.toAdd = (1 : ZMod 2)
    exact (ZMod.val_injective 2) (ht.trans (by decide))

private theorem sumC2 {A : Type*} [AddCommMonoid A] (f : C2 → A) :
    ∑ t, f t = f 1 + f e := by
  classical
  have h : Finset.univ = ({1,e} : Finset C2) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact casesC2 t
  rw [h, Finset.sum_insert (by simpa using e_ne.symm), Finset.sum_singleton]

theorem signSchur : Frobenius.Schur sign 1 := by
  have hinv : e⁻¹ = e := by decide
  have hee : e * e = (1 : C2) := by decide
  constructor
  · norm_num
  · simp [sign]
  · rw [sumC2]
    simp [sign, e_ne]
  · intro t
    rcases casesC2 t with ht | ht
    · simp [ht, sign]
    · simp [ht, sign, e_ne]
  · intro t
    have hcard : Fintype.card C2 = 2 := by decide
    rcases casesC2 t with ht | ht <;>
      rw [sumC2, ht, hcard] <;>
      simp [sign, e_ne, hinv, hee] <;> norm_num

def sigma (n : ℕ) (t : C2) : ℝ :=
  if t = (if n = 2 then e else 1) then 1 else 0

theorem sigmaProbability : PacketProbability sigma := by
  intro n _
  refine ⟨fun t => by unfold sigma; split_ifs <;> norm_num, ?_⟩
  rw [sumC2]
  by_cases h : n = 2 <;> simp [sigma, h, e_ne, e_ne.symm]

theorem coefficient_two : packetAmp sign sigma 2 = -(Real.log 2 : ℂ) := by
  rw [packetAmp_hlocal, Frobenius.coeff, sumC2]
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [sigma, sign, e_ne, e_ne.symm]

theorem c2_absolute_convergence {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => ‖packetAmp sign sigma n‖ * Real.exp (-x * Real.log n)) :=
  packetAmp_abs signSchur sigma sigmaProbability x hx

end ArtinSpectralHeight.Regression
