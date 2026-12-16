import ArtinSpectralHeight.Frobenius
import ArtinSpectralHeight.DirichletConvergence

noncomputable section
open scoped BigOperators

namespace ArtinSpectralHeight

variable {G : Type} [Fintype G]

/-- The canonical amplitude shared by the contact and the Dirichlet side. -/
def packetAmp (χ : G → ℂ) (σ : ℕ → G → ℝ) : ℕ → ℂ :=
  artinEulerAmp (fun n => Frobenius.coeff χ (σ n))

theorem packetAmp_hlocal (χ : G → ℂ) (σ : ℕ → G → ℝ) (n : ℕ) :
    packetAmp χ σ n =
      (ArithmeticFunction.vonMangoldt n : ℂ) * Frobenius.coeff χ (σ n) := rfl

/-- Only the true prime powers need a probability packet; the other natural
indices are multiplied by the zero von Mangoldt weight. -/
def PacketProbability (σ : ℕ → G → ℝ) : Prop :=
  ∀ n : ℕ, ArithmeticFunction.vonMangoldt n ≠ 0 →
    (∀ g, 0 ≤ σ n g) ∧ ∑ g, σ n g = 1

variable [Group G]

theorem packetAmp_hamp {χ : G → ℂ} {r : ℝ} (hχ : Frobenius.Schur χ r)
    (σ : ℕ → G → ℝ) (hσ : PacketProbability σ) :
    ∀ n, ‖packetAmp χ σ n‖ ≤ r * ArithmeticFunction.vonMangoldt n := by
  apply artinEulerAmp_norm_le
  intro n hn
  obtain ⟨hpos, hmass⟩ := hσ n hn
  exact norm_frobenius_average_le χ (σ n) r hpos hmass hχ.norm_le

theorem packetAmp_support {χ : G → ℂ} {r : ℝ} (hχ : Frobenius.Schur χ r)
    (σ : ℕ → G → ℝ) (hσ : PacketProbability σ) {n : ℕ}
    (hn : packetAmp χ σ n ≠ 0) : 2 ≤ n :=
  artinEuler_support_of_vonMangoldt _ r (packetAmp_hamp hχ σ hσ) hn

theorem packetAmp_abs {χ : G → ℂ} {r : ℝ} (hχ : Frobenius.Schur χ r)
    (σ : ℕ → G → ℝ) (hσ : PacketProbability σ) :
    ∀ x : ℝ, 1 < x →
      Summable (fun n : ℕ => ‖packetAmp χ σ n‖ * Real.exp (-x * Real.log n)) :=
  artinEuler_abs_of_vonMangoldt _ r hχ.rank_pos.le (packetAmp_hamp hχ σ hσ)

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.packetAmp_abs
