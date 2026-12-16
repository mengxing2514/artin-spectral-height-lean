import ArtinSpectralHeight.ArchUnordered

/-!
# Exact reflection orientation in the ASH archimedean form

The weights in the reflected term arise by averaging the involutions
of the actual embeddings. Each involution pairs distinct labels. The
two orientations in frequency sum to the literal rectangle, and the
two orientations in labels must not be counted twice. This identity
does not use positivity or an analytic estimate.
-/

noncomputable section

namespace ArtinSpectralHeight.Archimedean

open Signed
variable {G : Type} [Group G] [Fintype G]
variable {T a : ℝ} {m : ℕ}

omit [Fintype G] in
private theorem involution_mul {d : G} (hd : d*d = 1) (g : G) :
    d * (d*g) = g := by rw [← mul_assoc, hd, one_mul]

private theorem cross_flip (s t b c : ℝ) : cross s t b c = cross t s c b := by
  unfold cross
  ring

def reflectedWeight (R : Cells m → Cells m → ℝ)
    (f : G → Cells m → ℝ) (b : Cells m → ℝ) (g h : G) : ℝ :=
  ∑ i, ∑ j, R i j * cross (f g i) (f h j) (b i) (b j)

omit [Group G] [Fintype G] in
theorem reflectedWeight_swap (R : Cells m → Cells m → ℝ)
    (f : G → Cells m → ℝ) (b : Cells m → ℝ) (g h : G) :
    reflectedWeight R f b h g = reflectedWeight (fun i j => R j i) f b g h := by
  unfold reflectedWeight
  rw [Finset.sum_comm (f := fun i j : Cells m => R i j * cross (f h i) (f g j) (b i) (b j))]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [cross_flip]

/-- Expanding the definition of the permutation average rewrites the
stored coefficients as an average of one graph per embedding. -/
theorem reflect_eq_embedding_average (c : G → G) (f : G → Cells m → ℝ) (b : Cells m → ℝ) :
    reflect (canonical c T a m) f b =
      (∑ θ, ∑ g, reflectedWeight (entryR T m) f b g (c θ*g)) / (Fintype.card G : ℝ) := by
  classical
  unfold reflect canonical conjugationAverage reflectedWeight
  simp only
  have rearrange (g h θ : G) (i j : Cells m) :
      ((if c θ * g = h then (1 : ℝ) else 0) * entryR T m i j) *
        cross (f g i) (f h j) (b i) (b j) =
      if c θ * g = h then entryR T m i j * cross (f g i) (f h j) (b i) (b j) else 0 := by
    split <;> simp_all
  have swapSum (g : G) (i : Cells m) :
      (∑ h, ∑ j, ∑ θ, if c θ * g = h then
          entryR T m i j * cross (f g i) (f h j) (b i) (b j) else 0) =
      ∑ θ, ∑ j, entryR T m i j * cross (f g i) (f (c θ * g) j) (b i) (b j) := by
    rw [Finset.sum_comm (f := fun h j => ∑ θ, if c θ * g = h then
        entryR T m i j * cross (f g i) (f h j) (b i) (b j) else 0)]
    simp_rw [Finset.sum_comm (f := fun h θ => if c θ * g = h then
        entryR T m i _ * cross (f g i) (f h _) (b i) (b _) else 0),
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  have swapDiv (z v N : ℝ) : z / N * v = z * v / N := by ring
  simp_rw [swapDiv, Finset.sum_mul, rearrange, ← Finset.sum_div, swapSum]
  rw [Finset.sum_comm (f := fun g i => ∑ θ, ∑ j, entryR T m i j *
    cross (f g i) (f (c θ * g) j) (b i) (b j))]
  simp_rw [Finset.sum_comm (f := fun g θ => ∑ j, entryR T m _ j *
    cross (f g _) (f (c θ * g) j) (b _) (b j))]
  rw [Finset.sum_comm (f := fun i θ => ∑ g, ∑ j, entryR T m i j *
    cross (f g i) (f (c θ * g) j) (b i) (b j))]
  congr 1
  apply Finset.sum_congr rfl
  intro θ _
  exact Finset.sum_comm

/-- At one embedding, each conjugate label pair contributes one full
square. The square may contain two pieces on the same cell; neither
reflection triangle is dropped in this case. -/
theorem oriented_eq_unordered_at (d : G) (hd : d*d = 1) (hn : d ≠ 1)
    (rank : G → ℕ) (hr : Function.Injective rank)
    (R W : Cells m → Cells m → ℝ) (hW : ∀ i j, R i j + R j i = W i j)
    (f : G → Cells m → ℝ) (b : Cells m → ℝ) :
    (∑ g, reflectedWeight R f b g (d*g)) =
      ∑ g, if rank g < rank (d*g) then reflectedWeight W f b g (d*g) else 0 := by
  let F : G → ℝ := fun g => reflectedWeight R f b g (d*g)
  let F' : G → ℝ := fun g => if rank g < rank (d*g) then F g + F (d*g) else 0
  have he (g : G) : F' g + F' (d*g) = F g + F (d*g) := by
    have hne : rank g ≠ rank (d*g) := by
      intro h
      have h' : (1 : G) * g = d*g := (one_mul g).trans (hr h)
      exact hn (mul_right_cancel h').symm
    rcases hne.lt_or_gt with h | h <;>
      simp [F', involution_mul hd, h, not_lt_of_ge h.le, add_comm]
  have sum_perm (H : G → ℝ) : (∑ g, H (d*g)) = ∑ g, H g :=
    Equiv.sum_comp (Equiv.mulLeft d) H
  have heq := Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) => he g)
  simp only [Finset.sum_add_distrib, sum_perm] at heq
  have hf (g : G) :
      F g + F (d*g) = reflectedWeight W f b g (d*g) := by
    change reflectedWeight R f b g (d*g) + reflectedWeight R f b (d*g) (d*(d*g)) = _
    rw [involution_mul hd, reflectedWeight_swap R f b g (d*g)]
    simp only [reflectedWeight, ← Finset.sum_add_distrib, ← add_mul, hW]
  change (∑ g, F g) = _
  have hs : (∑ g, F g) = ∑ g, F' g := by linarith only [heq]
  simpa only [F', hf] using hs

/-- Exact independent-orders reflection coefficient, ASH (5.2),
averaged over the supplied embedding index set. -/
theorem reflected_oriented_eq_unordered (c : G → G) (hc : ∀ θ, c θ * c θ = 1)
    (hn : ∀ θ, c θ ≠ 1) (rank : G → ℕ) (hr : Function.Injective rank)
    (W : Cells m → Cells m → ℝ) (hW : ∀ i j, entryR T m i j + entryR T m j i = W i j)
    (f : G → Cells m → ℝ) (b : Cells m → ℝ) :
    reflect (canonical c T a m) f b =
      (∑ θ, ∑ g, if rank g < rank (c θ*g) then ∑ i, ∑ j,
        W i j * cross (f g i) (f (c θ*g) j) (b i) (b j) else 0) / (Fintype.card G : ℝ) := by
  rw [reflect_eq_embedding_average]
  simp_rw [oriented_eq_unordered_at (c _) (hc _) (hn _) rank hr (entryR T m) W hW f b,
    reflectedWeight]

end ArtinSpectralHeight.Archimedean

#print axioms ArtinSpectralHeight.Archimedean.reflected_oriented_eq_unordered
