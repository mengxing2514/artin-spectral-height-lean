import ArtinSpectralHeight.EulerPacket
import ArtinSpectralHeight.Inertia

noncomputable section

namespace ArtinSpectralHeight

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- A canonical σ from inertia cosets discharges the packet probability input. -/
theorem packetProbability_inertia (data : ℕ → Inertia.CosetFamily G) :
    PacketProbability (fun n => Inertia.sigma (data n)) := by
  intro n _
  exact ⟨Inertia.sigma_nonneg (data n), Inertia.sigma_sum (data n)⟩

/-- In the Euler model, the canonical packet weights are the traces on the
inertia invariants, multiplied by the actual von Mangoldt weight. -/
theorem packetAmp_inertia_trace (ρ : Representation ℂ G V)
    (data : ℕ → Inertia.CosetFamily G) (c : ℕ → ℂ)
    (htrace : ∀ n, ArithmeticFunction.vonMangoldt n ≠ 0 →
      ∀ v, Inertia.localTrace ρ (data n) v = c n)
    (n : ℕ) :
    packetAmp ρ.character (fun j => Inertia.sigma (data j)) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) * c n := by
  rw [packetAmp_hlocal]
  by_cases hn : ArithmeticFunction.vonMangoldt n = 0
  · simp [hn]
  · rw [Inertia.coeff_eq_trace ρ (data n) (c n) (htrace n hn)]

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.packetProbability_inertia
#print axioms ArtinSpectralHeight.packetAmp_inertia_trace
