import ArtinSpectralHeight.EulerGerm
import ArtinSpectralHeight.EulerPacket

/-!
# Classical data without a separate Euler-derivative premise

This packages only the classical continuation and induction statements.
The equality to the logarithmic Euler function is on Re s > 1, and the
initial holomorphy, nonvanishing and logarithmic derivative are derived.
-/

noncomputable section

open Filter
open scoped Topology

namespace ArtinSpectralHeight

/-- Raw classical continuation and induction over a specified Euler germ.
This is deliberately not an existence assertion for such continuations. -/
structure RawEulerArtinData {ι : Type*}
    (L Λ : ι → ℂ → ℂ) (LK ΛK : ℂ → ℂ) (amp : ι → ℕ → ℂ) where
  meromorphic_L : ∀ i, Meromorphic (L i)
  meromorphic_Λ : ∀ i, Meromorphic (Λ i)
  meromorphic_LK : Meromorphic LK
  meromorphic_ΛK : Meromorphic ΛK
  eulerInitial : ∀ i (s : ℂ), 1 < s.re → L i s = eulerGerm (amp i) s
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

namespace RawEulerArtinData

variable {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ} {amp : ι → ℕ → ℂ}

/-- The original classical data follow after the Lean differentiation
theorem and absence of zeros in the exponential Euler germ. -/
def toRawArtinData (d : RawEulerArtinData L Λ LK ΛK amp) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i n, ‖amp i n‖ ≤ r i * ArithmeticFunction.vonMangoldt n) :
    RawArtinData L Λ LK ΛK where
  meromorphic_L := d.meromorphic_L
  meromorphic_Λ := d.meromorphic_Λ
  meromorphic_LK := d.meromorphic_LK
  meromorphic_ΛK := d.meromorphic_ΛK
  regular_initial i := (eulerGerm_data_of_eq (hr i) (ha i) (d.eulerInitial i)).1
  nonzero_initial i := by
    have h : 1 < (2 : ℂ).re := by norm_num
    exact ⟨2, h, (eulerGerm_data_of_eq (hr i) (ha i) (d.eulerInitial i)).2.1 2 h⟩
  dual := d.dual
  rootNumber := d.rootNumber
  root_ne := d.root_ne
  q := d.q
  q_pos := d.q_pos
  plus := d.plus
  minus := d.minus
  initial := d.initial
  fe := d.fe
  support := d.support
  mult := d.mult
  induction := d.induction
  completed_induction := d.completed_induction

theorem euler_logDeriv (d : RawEulerArtinData L Λ LK ΛK amp) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i n, ‖amp i n‖ ≤ r i * ArithmeticFunction.vonMangoldt n) :
    ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s) :=
  fun i => (eulerGerm_data_of_eq (hr i) (ha i) (d.eulerInitial i)).2.2

/-- Packet realization discharges the boundedness hypothesis directly.
The same coefficients are still used by the arithmetic inequality. -/
def packet_bridge {G : Type} [Group G] [Fintype G]
    (χ : ι → G → ℂ) (r : ι → ℝ) (hχ : ∀ i, Frobenius.Schur (χ i) (r i))
    (σ : ℕ → G → ℝ) (hσ : PacketProbability σ)
    (d : RawEulerArtinData L Λ LK ΛK (fun i => packetAmp (χ i) σ)) :
    PProd (RawArtinData L Λ LK ΛK)
    (∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => packetAmp (χ i) σ n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s)) :=
  ⟨d.toRawArtinData r (fun i => (hχ i).rank_pos.le) (fun i => packetAmp_hamp (hχ i) σ hσ),
    d.euler_logDeriv r (fun i => (hχ i).rank_pos.le) (fun i => packetAmp_hamp (hχ i) σ hσ)⟩

end RawEulerArtinData

end ArtinSpectralHeight

#print axioms ArtinSpectralHeight.RawEulerArtinData.toRawArtinData
#print axioms ArtinSpectralHeight.RawEulerArtinData.packet_bridge
