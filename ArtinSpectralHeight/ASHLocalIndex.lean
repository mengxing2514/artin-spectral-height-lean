import ArtinSpectralHeight.ASHPrimePowers

/-!
# Removing the local shift cutoff

Only shifts a log p < T can contribute to a finite window. Reindexing by
the actual n=p^a is injective and exactly the von Mangoldt support at p.
This permits merging independently refined base-band presentations over
the same set of primes and places.
-/
noncomputable section
open scoped Classical

namespace ArtinSpectralHeight.ASHBand

variable {G : Type} [Group G] [Fintype G]

theorem sum_localPrimePowers {p M : ℕ} (hp : p.Prime) (T : ℝ) (m : ℕ)
    (hT : T ≤ (M : ℝ) * Real.log p) (F : ℕ → Fin (m+1) → Fin (m+1) → ℝ) :
    (∑ a : Fin M, if a.val = 0 then 0 else Real.log p *
      ∑ i, ∑ j, Overlap.q T m ((a.val : ℝ)*Real.log p) i j * F a i j) =
      ∑ n ∈ (dirichletCutoff T).filter (fun n => IsPrimePow n ∧ n.minFac = p),
        ArithmeticFunction.vonMangoldt n *
          ∑ i, ∑ j, Overlap.q T m (Real.log n) i j * F (n.factorization p) i j := by
  let L := Real.log (p : ℝ)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hL : 0 < L := Real.log_pos hp'
  let K (a : ℕ) := L * ∑ i, ∑ j, Overlap.q T m ((a : ℝ)*L) i j * F a i j
  let u : Finset ℕ := (Finset.range M).filter (fun (a : ℕ) => a ≠ 0 ∧ (a : ℝ)*L < T)
  let b : Finset ℕ := (dirichletCutoff T).filter (fun (n : ℕ) => (IsPrimePow n ∧ n.minFac = p) ∧ Real.log n < T)
  let H (n : ℕ) := ArithmeticFunction.vonMangoldt n *
      ∑ i, ∑ j, Overlap.q T m (Real.log n) i j * F (n.factorization p) i j
  have hq (a : ℕ) (ha : T ≤ (a : ℝ)*L) : K a = 0 := by
    simp [K, q_zero_of_le T m ha]
  have hK : (∑ a : Fin M, if a.val = 0 then 0 else K a.val) = ∑ a ∈ u, K a := by
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => if a = 0 then 0 else K a) M,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = 0
    · simp [ha]
    · by_cases ht : (a : ℝ)*L < T
      · simp [ha,ht]
      · simp [ha,ht,hq a (le_of_not_gt ht)]
  have hH : (∑ n ∈ b, H n) = ∑ n ∈ (dirichletCutoff T).filter (fun n => IsPrimePow n ∧ n.minFac = p),
      H n := by
    unfold b
    rw [← Finset.filter_filter]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Real.log n < T
    · simp [hn]
    · simp [hn, H, q_zero_of_le T m (le_of_not_gt hn)]
  change (∑ a : Fin M, if a.val = 0 then 0 else K a.val) = _
  rw [hK, ← hH]
  refine Finset.sum_bij (fun a _ => p^a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, ha₀, hax⟩ := Finset.mem_filter.1 ha
    have ht : Real.log (p^a : ℕ) < T := by simpa [Nat.cast_pow, Real.log_pow,L] using hax
    have hpn : 2 ≤ p^a := le_trans hp.two_le (Nat.le_pow (Nat.pos_of_ne_zero ha₀))
    have hpow : IsPrimePow (p^a) := ⟨p,a,hp.prime,Nat.pos_of_ne_zero ha₀,rfl⟩
    exact Finset.mem_filter.2 ⟨mem_dirichletCutoff hpn ht, ⟨hpow,hp.pow_minFac ha₀⟩, ht⟩
  · intro a _ b _ h
    exact Nat.pow_right_injective hp.one_lt h
  · intro n hn
    obtain ⟨_, ⟨hpn,hp'⟩, ht⟩ := Finset.mem_filter.1 hn
    refine ⟨n.factorization p, ?_, ?_⟩
    · have he : p ^ n.factorization p = n := by simpa only [hp'] using hpn.minFac_pow_factorization_eq
      have h₀ : n.factorization p ≠ 0 := by
        intro hh
        rw [hh,pow_zero] at he
        exact hpn.ne_one he.symm
      have hl : ((n.factorization p : ℕ) : ℝ) * L = Real.log n := by
        rw [← Real.log_pow, ← Nat.cast_pow, he]
      have hlt := hl.trans_lt ht
      have hM : n.factorization p < M := by
        exact_mod_cast (lt_of_mul_lt_mul_right (hlt.trans_le hT) hL.le)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hM,h₀,hlt⟩
    · simpa only [hp'] using hpn.minFac_pow_factorization_eq
  · intro a ha
    have h₀ := (Finset.mem_filter.1 ha).2.1
    simp only [K,H, Nat.cast_pow, Real.log_pow, ArithmeticFunction.vonMangoldt_apply_pow h₀,
      ArithmeticFunction.vonMangoldt_apply_prime hp, hp.factorization_pow, Finsupp.single_eq_same]
    rfl

end ArtinSpectralHeight.ASHBand
