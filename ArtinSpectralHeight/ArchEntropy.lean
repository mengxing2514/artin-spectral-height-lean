import ArtinSpectralHeight.ArchCells

/-!
# Evaluating the diagonal of the ASH reciprocal kernel

ASH, proof of Lemma 9.9 (build/main.tex, lines 14964–14975).
The cancellation for a single reciprocal interval is constant up to the
logarithm of the endpoint ratio.  Beyond it a logarithmic primitive gives
the entropy term.  Both pieces use the actual overlap on the finite mesh.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ArtinSpectralHeight.Archimedean

variable {T : ℝ} {m : ℕ}

private theorem diagonal_overlap (hT : 0 < T) (i : Cells m) {x : ℝ} (hx : 0 ≤ x) :
    Overlap.q T m x i i = max (Real.exp (-x) * big T m i - small T m i) 0 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hb : 0 ≤ big T m i := (Real.exp_pos _).le
  have hs : 0 ≤ small T m i := (Real.exp_pos _).le
  rw [q_eq_width hT hx, width,
    min_eq_right (mul_le_of_le_one_left hb he),
    max_eq_left (mul_le_of_le_one_left hs he)]

private theorem tail_regularized {c w : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Ioi c))
    (hf : ∀ x ∈ Ici c, f x = Real.exp (-x) * w / (1 - Real.exp (-x))) :
    (∫ x in Ioi c, f x) = -w * Real.log (1 - Real.exp (-c)) := by
  let F := fun x : ℝ => w * Real.log (1 - Real.exp (-x))
  have hder : ∀ x ∈ Ici c, HasDerivAt F (f x) x := by
    intro x hx
    have hpos : 0 < 1 - Real.exp (-x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hc.trans_le hx)))
    have hd := (((hasDerivAt_id' x).neg.exp.const_sub 1).log hpos.ne').const_mul w
    rw [hf x hx]
    convert hd using 1
    simp only [Pi.neg_apply]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
    simpa [F] using (ht.log one_ne_zero).const_mul w
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hfi hlim, zero_sub, neg_mul]

/-- The diagonal in ASH (10.4), including the constant term
with parameter a = γ + log(2π). -/
theorem entry_diagonal (hT : 0 < T) (a : ℝ) (i : Cells m) :
    entry T a m i i = big T m i * Real.log (big T m i) -
      small T m i * Real.log (small T m i) -
      (big T m i - small T m i) * Real.log (big T m i - small T m i) -
      a * (big T m i - small T m i) := by
  let L := big T m i
  let l := small T m i
  let c := Real.log (L / l)
  have hl : 0 < l := Real.exp_pos _
  have hlt : l < L := Real.exp_strictMono (neg_lt_neg (grid_bounds hT i).2.1)
  have hL := hl.trans hlt
  have hc : 0 < c := Real.log_pos ((one_lt_div hl).mpr hlt)
  have he : Real.exp (-c) * L = l := by
    rw [Real.exp_neg, Real.exp_log (div_pos hL hl), inv_div, div_mul_cancel₀ _ hL.ne']
  have hq : Overlap.q T m 0 i i = L - l := by
    rw [diagonal_overlap hT i le_rfl, neg_zero, Real.exp_zero, one_mul,
      max_eq_left (sub_nonneg.mpr hlt.le)]
  have hlow : (∫ x in Ioc 0 c, regularized T m i i x) = c * l := by
    calc
      _ = ∫ _ in Ioc 0 c, l := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        have hpx : 0 < 1 - Real.exp (-x) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx.1))
        have hb : l ≤ Real.exp (-x) * L :=
          he.symm.le.trans (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg hx.2)) hL.le)
        rw [regularized, hq, diagonal_overlap hT i hx.1.le,
          max_eq_left (sub_nonneg.mpr hb), div_eq_iff hpx.ne']
        change Real.exp (-x) * (L-l) - (Real.exp (-x) * L - l) = _
        ring
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul]
  have hi := regularized_integrable hT i i
  have htail := hi.mono_set (Ioi_subset_Ioi hc.le)
  have hhigh : (∫ x in Ioi c, regularized T m i i x) =
      -(L - l) * Real.log (1 - Real.exp (-c)) := by
    apply tail_regularized hc htail
    intro x hx
    have hb : Real.exp (-x) * L ≤ l :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) hL.le).trans he.le
    rw [regularized, hq, diagonal_overlap hT i (hc.le.trans hx),
      max_eq_right (sub_nonpos.mpr hb), sub_zero]
  have he' : 1 - Real.exp (-c) = (L-l) / L := by
    rw [eq_div_iff hL.ne', sub_mul, one_mul, he]
  rw [entry, hq, ← Ioc_union_Ioi_eq_Ioi hc.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) htail, hlow, hhigh, he',
    Real.log_div (sub_pos.mpr hlt).ne' hL.ne']
  unfold c
  rw [Real.log_div hL.ne' hl.ne']
  unfold L l
  ring

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.entry_diagonal
