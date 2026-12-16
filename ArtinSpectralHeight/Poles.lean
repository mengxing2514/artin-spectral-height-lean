import ArtinSpectralHeight.Landau
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The non-cancellation and boundary steps of the one-sided criterion

See `analytic.tex`, Proposition `prop:criterion`, and §4 of `artin.md`.
The Landau argument gives equality only **away** from the exceptional set.
At exceptional points we use a punctured limit, not the value of a
totalized quotient. The residue is proved from the local factorization
of a meromorphic function. No residue, sign, no-cancellation, or
connectedness hypothesis is passed to the final theorem.

`MeromorphicNFAt` selects the normal representative of a meromorphic germ:
in Lean a function is everywhere defined, and meromorphicity alone permits
arbitrary changes to values at isolated points. The normal representative
agrees with an analytic extension when it exists, and is zero at a pole.
-/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace ArtinSpectralHeight

/-- The two arguments of D in the complexified real-part transform. -/
private def forwardArg (ω : ℝ) (z : ℂ) : ℂ := 1/2 + z + Complex.I * ω
private def reverseArg (ω : ℝ) (z : ℂ) : ℂ := star (1/2 + z - Complex.I * ω)

private theorem forward_re (ω : ℝ) (z : ℂ) : (forwardArg ω z).re = 1/2 + z.re := by
  simp [forwardArg]

private theorem reverse_re (ω : ℝ) (z : ℂ) : (reverseArg ω z).re = 1/2 + z.re := by
  simp [reverseArg]

private theorem reverse_real (ω x : ℝ) : reverseArg ω x = forwardArg ω x := by
  apply Complex.ext <;> simp [reverseArg, forwardArg]

private theorem forward_add (ω : ℝ) (z : ℂ) (t : ℝ) :
    forwardArg ω (z + t) = forwardArg ω z + t := by
  unfold forwardArg
  ring

private theorem reverse_add (ω : ℝ) (z : ℂ) (t : ℝ) :
    reverseArg ω (z + t) = reverseArg ω z + t := by
  unfold reverseArg
  rw [show (1/2 : ℂ) + (z + t) - Complex.I * ω = 1/2 + z - Complex.I * ω + t by ring]
  simp

/-- A single frequency avoids the midpoints, including repeated summands.
We use all exceptional points of D, a harmless countable enlargement. -/
theorem exists_separating_frequency {D : ℂ → ℂ} (hD : Meromorphic D) :
    ∃ ω : ℝ, ∀ z : ℂ, AnalyticAt ℂ D (1/2 + z + Complex.I * ω) ∨
      AnalyticAt ℂ D (star (1/2 + z - Complex.I * ω)) := by
  let P := Complex.im '' {s | AnalyticAt ℂ D s}ᶜ
  have hp : P.Countable := hD.countable_compl_analyticAt.image Complex.im
  let M := image2 (fun x y : ℝ => (x + y)/2) P P
  have hm : M.Countable := hp.image2 hp _
  have hex : ∃ ω : ℝ, ω ∉ M := by
    by_contra! h
    exact not_countable_univ (hm.mono (fun x _ => h x))
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω, fun z => ?_⟩
  by_contra! hz
  apply hω
  refine ⟨_, ⟨forwardArg ω z, hz.1, rfl⟩, _, ⟨reverseArg ω z, hz.2, rfl⟩, ?_⟩
  simp [forwardArg, reverseArg]
  ring

private def badPoints (ω : ℝ) (D : ℂ → ℂ) : Set ℂ :=
  (forwardArg ω ⁻¹' {s | AnalyticAt ℂ D s}ᶜ) ∪ (reverseArg ω ⁻¹' {s | AnalyticAt ℂ D s}ᶜ)

private theorem not_bad_iff (ω : ℝ) (D : ℂ → ℂ) (z : ℂ) :
    z ∉ badPoints ω D ↔ AnalyticAt ℂ D (forwardArg ω z) ∧ AnalyticAt ℂ D (reverseArg ω z) := by
  simp [badPoints]

private theorem countable_bad {D : ℂ → ℂ} (hD : Meromorphic D) (ω : ℝ) :
    (badPoints ω D).Countable := by
  have hp := hD.countable_compl_analyticAt
  have hf : Function.Injective (forwardArg ω) := by
    intro z w h
    exact add_left_cancel (add_right_cancel h)
  have hr : Function.Injective (reverseArg ω) := by
    intro z w h
    exact add_left_cancel (sub_left_injective (b := Complex.I * (ω : ℂ)) (star_injective h))
  exact (hp.preimage hf).union (hp.preimage hr)

private theorem open_good (D : ℂ → ℂ) (ω : ℝ) :
    IsOpen ({z : ℂ | 0 < z.re} \ badPoints ω D) := by
  have hf : Continuous (forwardArg ω) := by unfold forwardArg; fun_prop
  have hr : Continuous (reverseArg ω) := by unfold reverseArg; fun_prop
  have ho := isOpen_analyticAt ℂ D
  have h : {z : ℂ | 0 < z.re} \ badPoints ω D =
      {z : ℂ | 0 < z.re} ∩ ((forwardArg ω ⁻¹' {s | AnalyticAt ℂ D s}) ∩
        (reverseArg ω ⁻¹' {s | AnalyticAt ℂ D s})) := by
    ext z
    simp [not_bad_iff]
  rw [h]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((ho.preimage hf).inter (ho.preimage hr))

/-- Removing a countable set does not disconnect an open half-plane.
Parametrize it injectively by x + iy ↦ c + exp(x) + iy. -/
theorem isPreconnected_right_diff_countable (c : ℝ) {E : Set ℂ} (hE : E.Countable) :
    IsPreconnected ({z : ℂ | c < z.re} \ E) := by
  let f : ℂ → ℂ := fun z => ((c + Real.exp z.re : ℝ) : ℂ) + z.im * Complex.I
  have hf : Continuous f := by unfold f; fun_prop
  have fr (z : ℂ) : (f z).re = c + Real.exp z.re := by simp [f, -Complex.ofReal_exp]
  have fi (z : ℂ) : (f z).im = z.im := by simp [f]
  have inj : Function.Injective f := by
    intro z w h
    apply Complex.ext
    · have hr := congrArg Complex.re h
      rw [fr, fr] at hr
      exact Real.exp_injective (add_left_cancel hr)
    · rw [← fi z, ← fi w, h]
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hpc := ((hE.preimage inj).isConnected_compl_of_one_lt_rank hdim).isPreconnected
  have heq : f '' (f ⁻¹' E)ᶜ = {z : ℂ | c < z.re} \ E := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by change c < (f w).re; rw [fr]; exact lt_add_of_pos_right _ (Real.exp_pos _), hw⟩
    · intro hz
      let w := (Real.log (z.re - c) : ℂ) + z.im * Complex.I
      have he : f w = z := by
        apply Complex.ext
        · rw [fr]
          simp [w, Real.exp_log (sub_pos.mpr hz.1)]
        · rw [fi]; simp [w]
      exact ⟨w, fun h => hz.2 (he ▸ (show f w ∈ E from h)), he⟩
  rw [← heq]
  exact hpc.image f hf.continuousOn

private theorem analytic_expression (D : ℂ → ℂ) (C ω : ℝ) :
    AnalyticOnNhd ℂ (artinLaplaceExpression C ω D)
      ({z : ℂ | 0 < z.re} \ badPoints ω D) := by
  refine DifferentiableOn.analyticOnNhd ?_ (open_good D ω)
  intro z hz
  have hn : z ≠ 0 := by
    have h : 0 < z.re := hz.1
    intro h0
    simp [h0] at h
  obtain ⟨hf, hr⟩ := (not_bad_iff ω D z).mp hz.2
  have h₁ : DifferentiableAt ℂ (fun w => D (1/2 + w + Complex.I * ω)) z :=
    hf.differentiableAt.comp z (show DifferentiableAt ℂ (forwardArg ω) z by
      unfold forwardArg; fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w => star (D (star (1/2 + w - Complex.I * ω)))) z := by
    have hd : DifferentiableAt ℂ (star ∘ D ∘ conj) (1/2 + z - Complex.I * ω) :=
      differentiableAt_star_conj_iff.mpr hr.differentiableAt
    exact hd.comp (f := fun w => 1/2 + w - Complex.I * ω) z (by fun_prop)
  apply DifferentiableAt.differentiableWithinAt
  unfold artinLaplaceExpression
  have hs : DifferentiableAt ℂ (fun w : ℂ => w^2) z := by fun_prop
  have ht : DifferentiableAt ℂ (fun w : ℂ => 2 * w^2) z := by fun_prop
  have hq : DifferentiableAt ℂ (fun w : ℂ => 1/w + 1/w^2) z :=
    ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hn).add
      ((differentiableAt_const (1 : ℂ)).div hs (pow_ne_zero 2 hn))
  exact ((differentiableAt_const (C : ℂ)).mul hq).sub
    ((h₁.add h₂).div ht (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn)))

private theorem extend_away {D : ℂ → ℂ} (hD : Meromorphic D)
    (h : HasLandauExtension D) (ω : ℝ)
    (haxis : ∀ x : ℝ, 0 < x → AnalyticAt ℂ D (forwardArg ω x)) :
    ∃ (C : ℝ) (F : ℂ → ℂ),
      EqOn (artinLaplaceExpression C ω D) F ({z : ℂ | 0 < z.re} \ badPoints ω D) ∧
      AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} ∧ (∀ x : ℝ, 0 < x → 0 ≤ (F x).re) := by
  obtain ⟨C, hC⟩ := h ω
  have hpos : ∀ x : ℝ, 0 < x → (x : ℂ) ∉ badPoints ω D := by
    intro x hx
    rw [not_bad_iff, reverse_real]
    exact ⟨haxis x hx, haxis x hx⟩
  exact ⟨C, hC _ (analytic_expression D C ω) hpos (open_good D ω)
    (fun c _ => isPreconnected_right_diff_countable c (countable_bad hD ω))⟩

private theorem tendsto_ofReal_zero_right :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

private theorem approach (s : ℂ) :
    Tendsto (fun t : ℝ => s + t) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  simpa using (tendsto_const_nhds (x := s)).add tendsto_ofReal_zero_right

private theorem approach_ne (s : ℂ) :
    Tendsto (fun t : ℝ => s + t) (𝓝[>] (0 : ℝ)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨approach s, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp [ht'.ne']

/-- Horizontal residue of the **negative** logarithmic derivative.
An order n zero contributes -n; a pole of order n contributes +n. -/
theorem logDeriv_horizontal_residue {L : ℂ → ℂ} {s : ℂ} {n : ℤ}
    (hL : MeromorphicAt L s) (hn : meromorphicOrderAt L s = n) :
    Tendsto (fun t : ℝ => (t : ℂ) * (-logDeriv L (s + t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(n : ℂ))) := by
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hn
  let a : ℂ → ℂ := fun w => w - s
  have he : L =ᶠ[𝓝[≠] s] (fun w => a w ^ n) * g := hfac
  have hlog : AnalyticAt ℂ (logDeriv g) s := hg.deriv.div hg hg0
  have hrest := tendsto_ofReal_zero_right.mul (hlog.continuousAt.tendsto.comp (approach s))
  have hlim : Tendsto (fun t : ℝ => -(n : ℂ) - (t : ℂ) * logDeriv g (s + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(n : ℂ))) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := -(n : ℂ))).sub hrest
  apply hlim.congr'
  filter_upwards [(approach_ne s).eventually (logDeriv_congr_nhdsNE he),
    (approach s).eventually hg.eventually_analyticAt,
    (approach s).eventually (hg.continuousAt.eventually_ne hg0), self_mem_nhdsWithin]
    with t ht hgt hgne htpos
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from htpos).ne'
  have ha : a (s + t) ≠ 0 := by simpa [a] using ht'
  have hda : DifferentiableAt ℂ a (s + t) := by unfold a; fun_prop
  rw [ht, logDeriv_mul (f := fun w => a w ^ n) (g := g) (s + t) (zpow_ne_zero n ha) hgne (hda.zpow (Or.inl ha))
    hgt.differentiableAt, logDeriv_fun_zpow hda]
  have hbase : logDeriv a (s + t) = 1 / (t : ℂ) := by simp [a, logDeriv_apply]
  rw [hbase]
  field_simp
  ring

private theorem horizontal_regular {D : ℂ → ℂ} {s : ℂ} (h : AnalyticAt ℂ D s) :
    Tendsto (fun t : ℝ => (t : ℂ) * D (s + t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  simpa [Function.comp_def] using
    tendsto_ofReal_zero_right.mul (h.continuousAt.tendsto.comp (approach s))

private theorem clear_laplace_denominators {C ω : ℝ} {D : ℂ → ℂ} {z b : ℂ}
    (hz : z ≠ 0) (he : artinLaplaceExpression C ω D z = b) :
    D (forwardArg ω z) = 2 * C * (1 + z) - 2 * z^2 * b - star (D (reverseArg ω z)) := by
  rw [← he]
  unfold artinLaplaceExpression forwardArg reverseArg
  field_simp
  ring

/-- On the punctured domain the other summand has a finite limit.
Consequently any residue in the first summand must vanish. -/
private theorem uncancelled {D F : ℂ → ℂ} {ω C : ℝ} {z : ℂ}
    (hD : Meromorphic D) (hz : 0 < z.re) (hr : AnalyticAt ℂ D (reverseArg ω z))
    (he : EqOn (artinLaplaceExpression C ω D) F ({w : ℂ | 0 < w.re} \ badPoints ω D))
    (hF : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re}) :
    Tendsto (fun t : ℝ => (t : ℂ) * D (forwardArg ω z + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  let G : ℂ → ℂ := fun w => 2 * C * (1 + w) - 2 * w^2 * F w - star (D (reverseArg ω w))
  have hG : ContinuousAt G z := by
    have hf : ContinuousAt F z := (hF z hz).continuousAt
    have hrev : ContinuousAt (fun w => D (reverseArg ω w)) z :=
      hr.continuousAt.comp (show ContinuousAt (reverseArg ω) z by unfold reverseArg; fun_prop)
    exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sub
      ((continuousAt_const.mul (continuousAt_id.pow 2)).mul hf)).sub hrev.star
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * G (z + t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using tendsto_ofReal_zero_right.mul (hG.tendsto.comp (approach z))
  apply ht.congr'
  filter_upwards [
    (approach_ne (forwardArg ω z)).eventually (hD _).eventually_analyticAt,
    (approach_ne (reverseArg ω z)).eventually (hD _).eventually_analyticAt,
    self_mem_nhdsWithin] with t h₁ h₂ htpos
  have htz : 0 < (z + t).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos hz htpos
  have hn : z + t ≠ 0 := fun h => by simp [h] at htz
  have hgood : z + t ∉ badPoints ω D := by
    rw [not_bad_iff, forward_add, reverse_add]
    exact ⟨h₁, h₂⟩
  rw [← forward_add, clear_laplace_denominators hn (he ⟨htz, hgood⟩)]


/-- A nonzero global meromorphic function has finite order everywhere.
Here it suffices to supply one point with nonzero value. -/
private theorem finite_order {L : ℂ → ℂ} (hL : ∀ s, MeromorphicNFAt L s)
    (hne : ∃ s, L s ≠ 0) (s : ℂ) : ∃ n : ℤ, meromorphicOrderAt L s = n := by
  obtain ⟨u, hu⟩ := hne
  have hm : Meromorphic L := fun w => (hL w).meromorphicAt
  have hn : meromorphicOrderAt L u ≠ ⊤ := by
    rw [(hL u).meromorphicOrderAt_eq_zero_iff.mpr hu]
    exact WithTop.zero_ne_top
  have hs := hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨u, hn⟩ s
  exact ⟨_, (WithTop.coe_untop₀_of_ne_top hs).symm⟩

/-- The generic frequency rules out zeros **and** poles to the right
of the critical line, via a single use of the Landau step. -/
theorem order_eq_zero_right {L : ℂ → ℂ} (hL : ∀ s, MeromorphicNFAt L s)
    (hne : ∃ s, L s ≠ 0) (h : HasLandauExtension (fun s => -logDeriv L s)) :
    ∀ s : ℂ, 1/2 < s.re → meromorphicOrderAt L s = 0 := by
  let D := fun s => -logDeriv L s
  have hm : Meromorphic L := fun w => (hL w).meromorphicAt
  have hD : Meromorphic D := hm.logDeriv.neg
  obtain ⟨ω, hg⟩ := exists_separating_frequency hD
  have haxis (x : ℝ) (_ : 0 < x) : AnalyticAt ℂ D (forwardArg ω x) := by
    rcases hg x with h₁ | h₂
    · exact h₁
    · exact reverse_real ω x ▸ (show AnalyticAt ℂ D (reverseArg ω x) from h₂)
  obtain ⟨C, F, he, hF, _⟩ := extend_away hD h ω haxis
  intro s hs
  let z := s - 1/2 - Complex.I * ω
  have hzs : forwardArg ω z = s := by unfold forwardArg z; ring
  have hz : 0 < z.re := by
    rw [← hzs, forward_re] at hs
    linarith
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * D (forwardArg ω z + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    rcases hg z with h₁ | h₂
    · exact horizontal_regular h₁
    · exact uncancelled hD hz h₂ he hF
  rw [hzs] at ht
  obtain ⟨n, hn⟩ := finite_order hL hne s
  have hr := logDeriv_horizontal_residue (hm s) hn
  have hn0 : -(n : ℂ) = 0 := tendsto_nhds_unique hr ht
  have hn' : n = 0 := by exact_mod_cast (neg_eq_zero.mp hn0)
  simpa [hn'] using hn

private theorem real_axis_bound {D F : ℂ → ℂ} {ω C : ℝ} {x : ℝ}
    (hx : 0 < x) (he : artinLaplaceExpression C ω D x = F x)
    (hf : 0 ≤ (F x).re) :
    (D (forwardArg ω x)).re ≤ C * (1 + x) := by
  have ht := clear_laplace_denominators (Complex.ofReal_ne_zero.mpr hx.ne') he
  rw [reverse_real] at ht
  have hr := congrArg Complex.re ht
  simp only [Complex.star_def, Complex.sub_re, Complex.conj_re, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, sq] at hr
  have hp := mul_nonneg (sq_nonneg x) hf
  linarith

/-- After the open-half-plane step, **every** frequency is admissible.
Here nonnegativity, and not only analytic continuation, is essential. -/
theorem order_nonneg_boundary {L : ℂ → ℂ} (hL : ∀ s, MeromorphicNFAt L s)
    (hne : ∃ s, L s ≠ 0) (h : HasLandauExtension (fun s => -logDeriv L s))
    (hright : ∀ s : ℂ, 1/2 < s.re → meromorphicOrderAt L s = 0) :
    ∀ s : ℂ, s.re = 1/2 → 0 ≤ meromorphicOrderAt L s := by
  let D := fun s => -logDeriv L s
  have hm : Meromorphic L := fun w => (hL w).meromorphicAt
  have hD : Meromorphic D := hm.logDeriv.neg
  intro s hs
  let ω := s.im
  have hax (x : ℝ) : forwardArg ω x = s + x := by
    apply Complex.ext <;> simp [forwardArg, ω, hs]
  have haxis (x : ℝ) (hx : 0 < x) : AnalyticAt ℂ D (forwardArg ω x) := by
    let w := forwardArg ω x
    have hw : meromorphicOrderAt L w = 0 := hright w (by
      rw [show w = forwardArg ω x from rfl, forward_re, Complex.ofReal_re]
      linarith)
    have ha := (hL w).meromorphicOrderAt_nonneg_iff_analyticAt.mp hw.ge
    exact (ha.deriv.div ha ((hL w).meromorphicOrderAt_eq_zero_iff.mp hw)).neg
  obtain ⟨C, F, he, _, hf⟩ := extend_away hD h ω haxis
  have hineq (x : ℝ) (hx : 0 < x) : (D (s + x)).re ≤ C * (1 + x) := by
    have hxgood : (x : ℂ) ∉ badPoints ω D := by
      rw [not_bad_iff, reverse_real]
      exact ⟨haxis x hx, haxis x hx⟩
    rw [← hax]
    exact real_axis_bound hx (he ⟨by simpa using hx, hxgood⟩) (hf x hx)
  obtain ⟨n, hn⟩ := finite_order hL hne s
  have hleft : Tendsto (fun t : ℝ => t * (D (s + t)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(n : ℝ))) := by
    have hr := (Complex.continuous_re.tendsto _).comp (logDeriv_horizontal_residue (hm s) hn)
    simpa [Function.comp_def, Complex.mul_re, D] using hr
  have hright' : Tendsto (fun t : ℝ => t * (C * (1 + t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t * (C * (1 + t))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hsigned : -(n : ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto hleft hright'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_le_mul_of_nonneg_left (hineq x hx) (show 0 < x from hx).le
  have hn' : 0 ≤ n := by exact_mod_cast (neg_nonpos.mp hsigned)
  rw [hn, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact hn'

/-- Normalized L is holomorphic on and to the right of the critical
line; it has no zero strictly to the right. -/
def RightRegular (L : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 1/2 ≤ s.re → AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 1/2 < s.re → L s ≠ 0)

/-- The two uses of Landau, combined. The supplied extension property is
proved from the Laplace integral in Landau.lean. -/
theorem rightRegular_of_landau {L : ℂ → ℂ} (hL : ∀ s, MeromorphicNFAt L s)
    (hne : ∃ s, L s ≠ 0) (h : HasLandauExtension (fun s => -logDeriv L s)) :
    RightRegular L := by
  have ho := order_eq_zero_right hL hne h
  have hb := order_nonneg_boundary hL hne h ho
  constructor
  · intro s hs
    apply (hL s).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rcases hs.eq_or_lt with h' | h'
    · exact hb s h'.symm
    · exact (ho s h').ge
  · exact fun s hs => (hL s).meromorphicOrderAt_eq_zero_iff.mp (ho s hs)

end ArtinSpectralHeight
