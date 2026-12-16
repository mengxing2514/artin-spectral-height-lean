import ArtinSpectralHeight.Archimedean
import ArtinSpectralHeight.Signed
import ArtinSpectralHeight.Overlap
import ArtinSpectralHeight.PrimeIndex

noncomputable section

open Filter
open scoped Topology

namespace ArtinSpectralHeight.Frobenius

variable {G J ι : Type} [Group G] [Fintype G] [Fintype J]

/-- The two real signed inequalities give the exact character estimate on
each finite mesh. In particular the archimedean term is multiplied by r,
not r², and the arithmetical term has no surviving group-size factor. -/
theorem signed_character {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r) (β : G → ℝ)
    (σ : ι → G → ℝ) (l : ι → ℝ) (s : Finset ι) (w : J → ℝ) (q : ι → J → J → ℝ)
    (d : Signed.ArchData G J)
    (hASH : Signed.IndependentOrders w (∑ t, β t) (contact β σ l s w q) d)
    (z : J → ℂ) (b : J → ℝ) (hb : ∀ i, r * ‖z i‖ < b i) :
    2 * primeSum χ σ l s q z ≤ logCond χ r β * mass w z + r * archSum χ z d b := by
  have hr := hχ.rank_pos
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hre := Signed.signed_form w _ _ d hASH (reProfile χ z) b (reProfile_zero hχ z)
    (fun g i => (Complex.abs_re_le_norm _).trans_lt (profile_bound hχ hb g i))
  have him := Signed.signed_form w _ _ d hASH (imProfile χ z) b (imProfile_zero hχ z)
    (fun g i => (Complex.abs_im_le_norm _).trans_lt (profile_bound hχ hb g i))
  have hh := add_le_add hre him
  rw [sub_add_sub_comm, ← mul_add] at hh
  have hred := contact_reduction hχ β σ l s w q z
  apply (mul_le_mul_iff_right₀ (div_pos hn hr)).mp
  unfold archSum
  calc
    _ = 2 * ((Fintype.card G : ℝ) / r *
          (primeSum χ σ l s q z - logCond χ r β / 2 * mass w z)) +
        (Fintype.card G : ℝ) / r * (logCond χ r β * mass w z) := by ring
    _ ≤ 2 * (Signed.arch d (reProfile χ z) b + Signed.arch d (imProfile χ z) b) +
        (Fintype.card G : ℝ) / r * (logCond χ r β * mass w z) := by
      rw [← hred]
      exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) le_rfl
    _ = _ := by field_simp; ring

end ArtinSpectralHeight.Frobenius

namespace ArtinSpectralHeight

open Frobenius Overlap

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
/-- Put the genuine Dirichlet coefficients into the finite-window limit.
Only coefficients on the finite cutoff need to agree. -/
theorem tendsto_artinSum {T : ℝ} (hT : 0 < T) (ω : ℝ)
    (χ : G → ℂ) (σ : ℕ → G → ℝ) (l : ℕ → ℝ) (amp : ℕ → ℂ)
    (hlocal : ∀ n, 2 ≤ n → amp n = (l n : ℂ) * coeff χ (σ n)) :
    Tendsto (fun m => primeSum χ σ l (dirichletCutoff T)
      (fun n => q T m (Real.log n)) (z T ω m))
      atTop (𝓝 (triangularWindow (dirichletCutoff T) (fun n => Real.log n) amp ω T)) := by
  have hx : ∀ n ∈ dirichletCutoff T, 0 ≤ Real.log n := by
    intro n hn
    have h₂ : 2 ≤ n := (Finset.mem_filter.mp hn).2
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n by omega)
  have he : triangularWindow (dirichletCutoff T) (fun n => Real.log n) amp ω T =
      triangularWindow (dirichletCutoff T) (fun n => Real.log n)
        (fun n => (l n : ℂ) * coeff χ (σ n)) ω T := by
    unfold triangularWindow
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hlocal n (Finset.mem_filter.mp hn).2]
  rw [he]
  exact tendsto_primeSum hT ω χ σ l _ _ hx

/-- The one-sided estimate. The hypothesis on the finite places is the
unsigned independent-orders input with explicit local contacts, not an
estimate for characters. The reciprocal-kernel input concerns only the
archimedean coefficients on the mesh. -/
theorem oneSided_of_spectral {χ : G → ℂ} {r : ℝ} (hχ : Schur χ r)
    (β : G → ℝ) (σ : ℕ → G → ℝ) (l : ℕ → ℝ) (amp : ℕ → ℂ)
    (hlocal : ∀ n, 2 ≤ n → amp n = (l n : ℂ) * coeff χ (σ n))
    (a : ℝ) (d : ∀ (_T : ℝ) (m : ℕ), Signed.ArchData G (Fin (m+1)))
    (hASH : ∀ T, 0 < T → ∀ m, Signed.IndependentOrders (w T m) (∑ t, β t)
      (contact β σ l (dirichletCutoff T) (w T m) (fun n => q T m (Real.log n))) (d T m))
    (hrec : ∀ T, 0 < T → ∀ m, Archimedean.Reciprocal T a m (d T m)) :
    OneSidedWindowBound (fun ω T =>
      triangularWindow (dirichletCutoff T) (fun n => Real.log n) amp ω T) := by
  have hr := hχ.rank_pos
  apply oneSided_of_affine _ (logCond χ r β / 2)
  intro ω
  let C := |a| + 16 * (1/2 + 2*|ω|) + 2
  refine ⟨8 * r, r * C / 2, ?_⟩
  intro T hT
  rcases hT.eq_or_lt with hzero | hpos
  · subst T
    rw [triangularWindow_dirichlet_zero]
    linarith
  have hB : r < r + 1 := by linarith
  let U := fun m => primeSum χ σ l (dirichletCutoff T)
    (fun n => q T m (Real.log n)) (z T ω m)
  let V := fun m => mass (w T m) (z T ω m)
  let W := fun m => archSum χ (z T ω m) (d T m) (b T (r+1) m)
  have hmesh (m : ℕ) : 2 * U m ≤ logCond χ r β * V m + r * W m :=
    signed_character hχ β σ l (dirichletCutoff T) (w T m)
      (fun n => q T m (Real.log n)) (d T m) (hASH T hpos m)
      (z T ω m) (b T (r+1) m) (envelope hB T ω m)
  have harch (m : ℕ) : r * W m ≤ r * 16 + r * C * T := by
    have hd : W m ≤ 16 + C * T :=
      Archimedean.archSum_le hχ (hr.trans hB) hpos (hrec T hpos m) ω
    simpa only [mul_add, mul_assoc] using (mul_le_mul_of_nonneg_left hd hr.le)
  have h := le_after_mesh_limit
    ((tendsto_artinSum hpos ω χ σ l amp hlocal).const_mul (2 : ℝ))
    ((tendsto_mass hpos ω).const_mul (logCond χ r β))
    (Eventually.of_forall hmesh) (Eventually.of_forall harch)
  linarith only [h]

end ArtinSpectralHeight
