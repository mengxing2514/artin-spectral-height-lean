import ArtinSpectralHeight.Poles
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# From the half-plane criterion to completed Artin functions

The classical input is isolated in two structures. Their identities
compare the actual functions, not their zero sets or orders. Both the
completion and induction product identities are required only in the
region of absolute convergence. Germs elsewhere are recovered below.

* `CompletionData`: Brauer–Hecke meromorphic continuation and the functional
  equation with the dual. The archimedean factor is explicit (Horawa,
  *L-functions*, Definition 5.60 and Theorem 5.61).
* `InductionData`: finite nontrivial constituent list and Artin's product
  identities over the number field. See Horawa, Theorems 5.10, 5.21 and
  Proposition 5.59. Frobenius reciprocity is used classically in passing
  to the list of **nontrivial** constituents.

The finite representation-theory indexing and its connection to an
actual extension of number fields are external; the transfer of
holomorphy and of the restriction on completed zeros is proved here.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace ArtinSpectralHeight

/-- Holomorphy for both functions; the assertion on zeros concerns only
the completed function. The ordinary function may have trivial zeros. -/
structure ArtinConclusion (L Λ : ℂ → ℂ) : Prop where
  entire : ∀ s, AnalyticAt ℂ L s
  completed_entire : ∀ s, AnalyticAt ℂ Λ s
  zeros : ∀ s, Λ s = 0 → s.re = 1/2

/-- Normalizing an arbitrary meromorphic representative leaves every
analytic germ unchanged, in particular its logarithmic derivative on
the initial half-plane. -/
theorem normalization_at_analytic {f : ℂ → ℂ} (hm : Meromorphic f) {s : ℂ}
    (ha : AnalyticAt ℂ f s) :
    toMeromorphicNFOn f univ =ᶠ[𝓝 s] f := by
  have hn : MeromorphicNFAt (toMeromorphicNFOn f univ) s :=
    meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ s)
  exact (hn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ha.meromorphicNFAt).mp
    (hm.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s))

/-- Meromorphic identity theorem in the precise form needed here:
agreement in Re>1 gives equality on **punctured** neighborhoods everywhere.
The functions may not have sensible pointwise values at poles. -/
theorem meromorphic_germs_of_initial {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (he : ∀ s : ℂ, 1 < s.re → f s = g s) (s : ℂ) :
    f =ᶠ[𝓝[≠] s] g := by
  have hfg := hf.sub hg
  have hu : meromorphicOrderAt (f - g) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (ho.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp))] with z hz
    exact sub_eq_zero.mpr (he z hz)
  have hz : meromorphicOrderAt (f - g) s = ⊤ := by
    by_contra hne
    exact (hfg.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨s, hne⟩ 2) hu
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with z hz'
  exact sub_eq_zero.mp hz'

/-- Recover ordinary equality for two normalized representatives. -/
private theorem normal_eq_of_initial {f g : ℂ → ℂ} (hf : ∀ s, MeromorphicNFAt f s)
    (hg : ∀ s, MeromorphicNFAt g s) (he : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  funext s
  have hp := meromorphic_germs_of_initial (fun w => (hf w).meromorphicAt)
    (fun w => (hg w).meromorphicAt) he s
  exact ((hf s).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg s) |>.mp hp).eq_of_nhds

/-- Reciprocal conductor and gamma factors over ℚ. The exponents p, m
are the +1 and -1 multiplicities of complex conjugation. -/
def inverseCompletionFactor (q : ℝ) (p m : ℕ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-(s/2)) * ((Complex.Gammaℝ s)⁻¹)^p * ((Complex.Gammaℝ (s+1))⁻¹)^m

theorem inverseCompletionFactor_entire {q : ℝ} (hq : 0 < q) (p m : ℕ) (s : ℂ) :
    AnalyticAt ℂ (inverseCompletionFactor q p m) s := by
  have hx : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-(s/2))) :=
    (differentiable_id.div_const (2 : ℂ)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  have hg := Complex.differentiable_Gammaℝ_inv
  have hg' : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ (s+1))⁻¹) :=
    hg.comp (differentiable_id.add_const (1 : ℂ))
  exact ((hx.mul (hg.pow p)).mul (hg'.pow m)).analyticAt s

theorem inverseCompletionFactor_ne_zero {q : ℝ} (hq : 0 < q) (p m : ℕ)
    {s : ℂ} (hs : 0 < s.re) : inverseCompletionFactor q p m s ≠ 0 := by
  have hs' : 0 < (s + 1).re := by simpa using add_pos hs zero_lt_one
  exact mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne')))
    (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs')))

/-- Classical data for a dual-stable family of rational nontrivial
irreducibles. Normal form is a choice of representative, not a
holomorphy or nonvanishing assumption. The functional equation is an
identity of meromorphic germs; the only fact used about W is W ≠ 0. -/
structure CompletionData {ι : Type*} (L Λ : ι → ℂ → ℂ) where
  dual : ι → ι
  rootNumber : ι → ℂ
  root_ne : ∀ i, rootNumber i ≠ 0
  q : ι → ℝ
  q_pos : ∀ i, 0 < q i
  plus : ι → ℕ
  minus : ι → ℕ
  normal : ∀ i s, MeromorphicNFAt (Λ i) s
  initial : ∀ i (s : ℂ), 1 < s.re →
    L i s = inverseCompletionFactor (q i) (plus i) (minus i) s * Λ i s
  fe : ∀ i (s : ℂ), Λ i =ᶠ[𝓝[≠] s] fun z => rootNumber i * Λ (dual i) (1-z)

private theorem completed_right {ι : Type*} {L Λ : ι → ℂ → ℂ}
    (data : CompletionData L Λ) (hL : ∀ i s, MeromorphicNFAt (L i) s)
    (hr : ∀ i, RightRegular (L i)) (i : ι) : RightRegular (Λ i) := by
  let R := inverseCompletionFactor (data.q i) (data.plus i) (data.minus i)
  have hR : ∀ s, AnalyticAt ℂ R s := inverseCompletionFactor_entire (data.q_pos i) _ _
  have he (s : ℂ) : L i =ᶠ[𝓝[≠] s] R * Λ i :=
    meromorphic_germs_of_initial (fun w => (hL i w).meromorphicAt)
      (fun w => (hR w).meromorphicAt.mul (data.normal i w).meromorphicAt) (data.initial i) s
  have hquot (s : ℂ) (hs : 1/2 ≤ s.re) :
      AnalyticAt ℂ (L i / R) s ∧ Λ i =ᶠ[𝓝 s] (L i / R) ∧ R s ≠ 0 := by
    have hne : R s ≠ 0 := inverseCompletionFactor_ne_zero (data.q_pos i) _ _ (by linarith)
    have ha := ((hr i).1 s hs).div (hR s) hne
    refine ⟨ha, ((data.normal i s).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp ?_, hne⟩
    filter_upwards [he s, eventually_nhdsWithin_of_eventually_nhds
      ((hR s).continuousAt.eventually_ne hne)] with z hz hRz
    change Λ i z = L i z / R z
    rw [eq_div_iff hRz, mul_comm, hz]
    rfl
  constructor
  · intro s hs
    obtain ⟨ha, heq, _⟩ := hquot s hs
    exact ha.congr heq.symm
  · intro s hs
    obtain ⟨_, heq, hne⟩ := hquot s hs.le
    rw [heq.eq_of_nhds]
    exact div_ne_zero ((hr i).2 s hs) hne

/-- Reflect the open left half-plane using the dual. No zero information
on the line itself is used; the line's poles were excluded by the
second, sign-sensitive, Landau argument. -/
private theorem completed_left {ι : Type*} {L Λ : ι → ℂ → ℂ}
    (data : CompletionData L Λ) (hr : ∀ i, RightRegular (Λ i)) (i : ι)
    (s : ℂ) (hs : s.re < 1/2) : AnalyticAt ℂ (Λ i) s ∧ Λ i s ≠ 0 := by
  have hs' : 1/2 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have ha : AnalyticAt ℂ (fun z => Λ (data.dual i) (1 - z)) s :=
    ((hr (data.dual i)).1 _ hs'.le).comp (f := fun z => 1-z) (by fun_prop)
  have hb : AnalyticAt ℂ (fun z => data.rootNumber i * Λ (data.dual i) (1 - z)) s :=
    analyticAt_const.mul ha
  have he := ((data.normal i s).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hb.meromorphicNFAt).mp (data.fe i s)
  refine ⟨hb.congr he.symm, ?_⟩
  rw [he.eq_of_nhds]
  exact mul_ne_zero (data.root_ne i) ((hr (data.dual i)).2 _ hs')

/-- Rational conclusion, with both the completion and the removal of its
factors performed on actual meromorphic functions. -/
theorem rational_of_rightRegular {ι : Type*} {L Λ : ι → ℂ → ℂ}
    (data : CompletionData L Λ) (hL : ∀ i s, MeromorphicNFAt (L i) s)
    (hr : ∀ i, RightRegular (L i)) : ∀ i, ArtinConclusion (L i) (Λ i) := by
  have hc := completed_right data hL hr
  intro i
  have hall (s : ℂ) : AnalyticAt ℂ (Λ i) s := by
    rcases lt_or_ge s.re (1/2) with hs | hs
    · exact (completed_left data hc i s hs).1
    · exact (hc i).1 s hs
  refine ⟨?_, hall, ?_⟩
  · let R := inverseCompletionFactor (data.q i) (data.plus i) (data.minus i)
    have ha (s : ℂ) : AnalyticAt ℂ (R * Λ i) s :=
      (inverseCompletionFactor_entire (data.q_pos i) _ _ s).mul (hall s)
    have he : L i = R * Λ i :=
      normal_eq_of_initial (hL i) (fun s => (ha s).meromorphicNFAt) (data.initial i)
    rw [he]
    exact ha
  · intro s hz
    rcases lt_trichotomy s.re (1/2) with hs | hs | hs
    · exact ((completed_left data hc i s hs).2 hz).elim
    · exact hs
    · exact ((hc i).2 s hs hz).elim

/-- The two Artin product identities for the induced representation.
The family is indexed by nontrivial irreducibles; multiplicities are
natural numbers, never virtual coefficients. The list need not itself
be dual-stable; only the larger family in CompletionData is. -/
structure InductionData {ι : Type*} (L Λ : ι → ℂ → ℂ) (LK ΛK : ℂ → ℂ) where
  support : Finset ι
  mult : ι → ℕ
  normal : ∀ s, MeromorphicNFAt LK s
  completed_normal : ∀ s, MeromorphicNFAt ΛK s
  initial : ∀ s : ℂ, 1 < s.re → LK s = ∏ i ∈ support, (L i s) ^ mult i
  completed_initial : ∀ s : ℂ, 1 < s.re → ΛK s = ∏ i ∈ support, (Λ i s) ^ mult i

private theorem product_entire {ι : Type*} {L : ι → ℂ → ℂ} {LK : ℂ → ℂ}
    (support : Finset ι) (mult : ι → ℕ) (hn : ∀ s, MeromorphicNFAt LK s)
    (hi : ∀ s : ℂ, 1 < s.re → LK s = ∏ i ∈ support, (L i s) ^ mult i)
    (ha : ∀ i s, AnalyticAt ℂ (L i) s) :
    (∀ s, AnalyticAt ℂ LK s) ∧ (∀ s, LK s = ∏ i ∈ support, (L i s) ^ mult i) := by
  let P := fun s => ∏ i ∈ support, (L i s) ^ mult i
  have hp (s : ℂ) : AnalyticAt ℂ P s :=
    Finset.analyticAt_fun_prod (f := fun i z => (L i z) ^ mult i) support
      (fun i _ => (ha i s).pow (mult i))
  have he : LK = P := normal_eq_of_initial hn (fun s => (hp s).meromorphicNFAt) hi
  exact ⟨he.symm ▸ hp, fun s => congrFun he s⟩

/-- Transfer to the number field. A finite product of nonnegative powers
cannot acquire a pole or a new zero off the line. -/
theorem artin_of_induction {ι : Type*} {L Λ : ι → ℂ → ℂ} {LK ΛK : ℂ → ℂ}
    (data : InductionData L Λ LK ΛK) (h : ∀ i, ArtinConclusion (L i) (Λ i)) :
    ArtinConclusion LK ΛK := by
  have hL := product_entire (L := L) data.support data.mult data.normal data.initial
    (fun i => (h i).entire)
  have hΛ := product_entire (L := Λ) data.support data.mult data.completed_normal
    data.completed_initial (fun i => (h i).completed_entire)
  refine ⟨hL.1, hΛ.1, ?_⟩
  intro s hz
  by_contra hs
  rw [hΛ.2 s] at hz
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero (data.mult i)
    (show Λ i s ≠ 0 from fun hi => hs ((h i).zeros s hi)))) hz

end ArtinSpectralHeight
