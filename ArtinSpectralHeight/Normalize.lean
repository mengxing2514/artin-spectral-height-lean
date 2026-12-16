import ArtinSpectralHeight.Core

/-!
# Ordinary meromorphic representatives, with normalization proved

The manuscript discusses meromorphic functions, not Lean's choice of
values at poles. Here the inputs are ordinary meromorphic functions;
normalization is performed *inside* the theorem. All initial identities
are on Re s > 1, where only the uncompleted rational functions are
assumed analytic. In particular the number-field functions are not
assumed analytic anywhere. The conclusion is about canonical extensions
which agree with the raw functions wherever those are already analytic.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace ArtinSpectralHeight

/-- The canonical representative of a meromorphic function. -/
def normalizeArtin (f : ℂ → ℂ) : ℂ → ℂ := toMeromorphicNFOn f univ

theorem normalizeArtin_normal (f : ℂ → ℂ) (s : ℂ) : MeromorphicNFAt (normalizeArtin f) s :=
  meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ s)

theorem normalizeArtin_germ {f : ℂ → ℂ} (hf : Meromorphic f) (s : ℂ) :
    normalizeArtin f =ᶠ[𝓝[≠] s] f :=
  hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)

theorem normalizeArtin_eq {f : ℂ → ℂ} (hf : Meromorphic f) {s : ℂ}
    (ha : AnalyticAt ℂ f s) : normalizeArtin f s = f s :=
  (normalization_at_analytic hf ha).eq_of_nhds

theorem normalizeArtin_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f) {s : ℂ}
    (ha : AnalyticAt ℂ f s) : logDeriv (normalizeArtin f) s = logDeriv f s :=
  (logDeriv_congr_nhds (normalization_at_analytic hf ha)).eq_of_nhds

private theorem initial_nhds {s : ℂ} (hs : 1 < s.re) : ∀ᶠ z : ℂ in 𝓝 s, 1 < z.re :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs

/-- Initial product identities are preserved under canonical normalization.
This is not immediate at a possible pole, but all factors are analytic
here by the hypotheses on the initial half-plane. -/
private theorem normalize_product {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ i, Meromorphic (f i)) (hg : Meromorphic g)
    (ha : ∀ i (s : ℂ), 1 < s.re → AnalyticAt ℂ (f i) s)
    (support : Finset ι) (m : ι → ℕ)
    (he : ∀ s : ℂ, 1 < s.re → g s = ∏ i ∈ support, (f i s) ^ m i)
    (s : ℂ) (hs : 1 < s.re) :
    normalizeArtin g s = ∏ i ∈ support, normalizeArtin (f i) s ^ m i := by
  have hprod : AnalyticAt ℂ (fun z => ∏ i ∈ support, (f i z) ^ m i) s :=
    Finset.analyticAt_fun_prod (f := fun i z => (f i z) ^ m i) support
      (fun i _ => (ha i s hs).pow (m i))
  have hga : AnalyticAt ℂ g s := hprod.congr ((initial_nhds hs).mono
    (fun z hz => (he z hz).symm))
  rw [normalizeArtin_eq hg hga, he s hs]
  exact Finset.prod_congr rfl (fun i _ => by rw [normalizeArtin_eq (hf i) (ha i s hs)])

private theorem reflect_germ (s : ℂ) :
    Tendsto (fun z : ℂ => 1-z) (𝓝[≠] s) (𝓝[≠] (1-s)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((show Continuous (fun z : ℂ => 1-z) by fun_prop).tendsto s).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using (show z ≠ s from hz)

/-- Raw form of the accepted classical Artin inputs, without any
normal-form assumptions. Only L's initial analytic germ and nonzero value
are required; every initial completed/product analytic germ is derived.
See Completion.lean for the precise role of induction and the dual. -/
structure RawArtinData {ι : Type*} (L Λ : ι → ℂ → ℂ) (LK ΛK : ℂ → ℂ) where
  meromorphic_L : ∀ i, Meromorphic (L i)
  meromorphic_Λ : ∀ i, Meromorphic (Λ i)
  meromorphic_LK : Meromorphic LK
  meromorphic_ΛK : Meromorphic ΛK
  regular_initial : ∀ i (s : ℂ), 1 < s.re → AnalyticAt ℂ (L i) s
  nonzero_initial : ∀ i, ∃ s : ℂ, 1 < s.re ∧ L i s ≠ 0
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

namespace RawArtinData

variable {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
variable (d : RawArtinData L Λ LK ΛK)

include d in
theorem regular_completed_initial (i : ι) (s : ℂ) (hs : 1 < s.re) :
    AnalyticAt ℂ (Λ i) s := by
  let R := inverseCompletionFactor (d.q i) (d.plus i) (d.minus i)
  have hR (z : ℂ) (hz : 1 < z.re) : R z ≠ 0 :=
    inverseCompletionFactor_ne_zero (d.q_pos i) _ _ (by linarith)
  have ha : AnalyticAt ℂ (L i / R) s := (d.regular_initial i s hs).div
    (inverseCompletionFactor_entire (d.q_pos i) _ _ s) (hR s hs)
  apply ha.congr
  filter_upwards [initial_nhds hs] with z hz
  change L i z / R z = Λ i z
  rw [div_eq_iff (hR z hz), mul_comm, d.initial i z hz]

/-- Normalization transports both the initial completing-factor identity
and the functional equation, including at possible poles. -/
def completion : CompletionData (fun i => normalizeArtin (L i)) (fun i => normalizeArtin (Λ i)) where
  dual := d.dual
  rootNumber := d.rootNumber
  root_ne := d.root_ne
  q := d.q
  q_pos := d.q_pos
  plus := d.plus
  minus := d.minus
  normal i := normalizeArtin_normal (Λ i)
  initial i s hs := by
    rw [normalizeArtin_eq (d.meromorphic_L i) (d.regular_initial i s hs),
      normalizeArtin_eq (d.meromorphic_Λ i) (d.regular_completed_initial i s hs)]
    exact d.initial i s hs
  fe i s := by
    filter_upwards [normalizeArtin_germ (d.meromorphic_Λ i) s, d.fe i s,
      (reflect_germ s).eventually (normalizeArtin_germ (d.meromorphic_Λ (d.dual i)) (1-s))]
      with z hz hf hr
    rw [hz, hf, hr]

/-- The same finite family and multiplicities work for the normalized
functions. -/
def inductionData : InductionData (fun i => normalizeArtin (L i))
    (fun i => normalizeArtin (Λ i)) (normalizeArtin LK) (normalizeArtin ΛK) where
  support := d.support
  mult := d.mult
  normal := normalizeArtin_normal LK
  completed_normal := normalizeArtin_normal ΛK
  initial := normalize_product d.meromorphic_L d.meromorphic_LK d.regular_initial
    d.support d.mult d.induction
  completed_initial := normalize_product d.meromorphic_Λ d.meromorphic_ΛK
    d.regular_completed_initial d.support d.mult d.completed_induction

include d in
theorem nonzero (i : ι) : ∃ s, normalizeArtin (L i) s ≠ 0 := by
  obtain ⟨s, hs, hn⟩ := d.nonzero_initial i
  exact ⟨s, by rw [normalizeArtin_eq (d.meromorphic_L i) (d.regular_initial i s hs)]; exact hn⟩

include d in
theorem euler {amp : ι → ℕ → ℂ} (he : ∀ i (s : ℂ), 1 < s.re →
    HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
      (-logDeriv (L i) s)) :
    ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (normalizeArtin (L i)) s) := by
  intro i s hs
  rw [normalizeArtin_logDeriv (d.meromorphic_L i) (d.regular_initial i s hs)]
  exact he i s hs

end RawArtinData

/-- A version of the one-sided criterion for arbitrary meromorphic
representatives, with canonical entire extensions in the conclusion. -/
theorem artin_normalized_of_oneSidedWindowBound
    {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (amp : ι → ℕ → ℂ)
    (ampSupport : ∀ i n, amp i n ≠ 0 → 2 ≤ n)
    (d : RawArtinData L Λ LK ΛK)
    (hEuler : ∀ i (s : ℂ), 1 < s.re →
      HasSum (fun n : ℕ => amp i n * Complex.exp (-(Real.log n : ℂ) * s))
        (-logDeriv (L i) s))
    (habs : ∀ i (x : ℝ), 1 < x →
      Summable (fun n : ℕ => ‖amp i n‖ * Real.exp (-x * Real.log n)))
    (hwin : ∀ i, OneSidedWindowBound
      (fun ω T => triangularWindow (dirichletCutoff T) (fun n => Real.log n) (amp i) ω T)) :
    ArtinConclusion (normalizeArtin LK) (normalizeArtin ΛK) :=
  artin_of_oneSidedWindowBound amp ampSupport d.completion d.inductionData
    (fun i => normalizeArtin_normal (L i)) d.nonzero (d.euler hEuler) habs hwin

end ArtinSpectralHeight
