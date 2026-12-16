import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Group

/-!
# Residue components of the ASH aligned slots

ASH §6.2, through (6.3), uses the component
`(g⁻¹ v, Fr⁻ˢ bar(g))`. The local-field input here is the actual
residue action at a fixed place: its decomposition homomorphism,
arithmetic Frobenius lift, and the compatible embeddings into the
residue field of the chosen ambient embedding. We prove the coset
test; no hypothesis identifies equal components with a Frobenius
coset.

The residue embedding action is free on the embeddings under
consideration, as is postcomposition by an automorphism on an
embedding onto the common finite residue field. The carrier B may
be the disjoint union over source places.
-/

noncomputable section

namespace ArtinSpectralHeight.ASHResidue

variable {G P R B : Type} [Group G] [MulAction G P] [Group R] [MulAction R B]

/-- Reduction at one place. The map \(D_v \to R_v\) has inertia as
kernel. Only its action and a lift of the arithmetic Frobenius
are used; surjectivity is not needed for the calculation. -/
structure Data (v : P) where
  quotient : MulAction.stabilizer G v →* R
  frob : MulAction.stabilizer G v
  embed : G → B
  compat : ∀ (d : MulAction.stabilizer G v) (g : G),
    embed ((d : G) * g) = quotient d • embed g
  free : ∀ (r r' : R) (g : G), r • embed g = r' • embed g → r = r'

namespace Data

variable {v : P} (A : Data (G := G) (R := R) (B := B) v)

def inertia : Subgroup G :=
  A.quotient.ker.map (MulAction.stabilizer G v).subtype

theorem mem_inertia_iff (d : MulAction.stabilizer G v) :
    (d : G) ∈ A.inertia ↔ A.quotient d = 1 := by
  constructor
  · rintro ⟨x, hx, hxd⟩
    have he : x = d := Subtype.ext hxd
    subst x
    exact hx
  · intro hd
    exact ⟨d, hd, rfl⟩

theorem inertia_subset_stabilizer : A.inertia ≤ MulAction.stabilizer G v := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

theorem same_place_iff (v : P) (g h : G) :
    g⁻¹ • v = h⁻¹ • v ↔ g * h⁻¹ ∈ MulAction.stabilizer G v := by
  rw [MulAction.mem_stabilizer_iff, mul_smul]
  constructor
  · intro he
    rw [← he, smul_inv_smul]
  · intro hd
    rw [← inv_smul_smul g (h⁻¹ • v), hd]

/-- The component label exactly as it occurs in §6.2. -/
def component (g : G) (s : ℤ) : P × B :=
  (g⁻¹ • v, (A.quotient A.frob)^(-s) • A.embed g)

/-- The quotient condition at one place is equivalent to membership
in the right inertia coset of the arithmetic Frobenius lift. -/
theorem quotient_eq_frob_iff (d : MulAction.stabilizer G v) (a : ℕ) :
    A.quotient d = (A.quotient A.frob)^a ↔
      ∃ i : A.inertia, (d : G) = (A.frob : G)^a * (i : G) := by
  constructor
  · intro he
    let i := (A.frob ^ a)⁻¹ * d
    have hi : A.quotient i = 1 := by simp [i, he]
    refine ⟨⟨i, (A.mem_inertia_iff i).2 hi⟩, ?_⟩
    change (d : G) = ((A.frob ^ a * i : MulAction.stabilizer G v) : G)
    simp [i]
  · rintro ⟨i, hi⟩
    let i' : MulAction.stabilizer G v := ⟨i, A.inertia_subset_stabilizer i.property⟩
    have hi' := (A.mem_inertia_iff i').1 i.property
    have he : d = A.frob ^ a * i' := Subtype.ext hi
    rw [he, map_mul, map_pow, hi', mul_one]

/-- The residue-label calculation after the place labels have agreed. -/
theorem embed_shift_iff (d : MulAction.stabilizer G v) (h : G) (s : ℤ) (a : ℕ) :
    (A.quotient A.frob)^(-(s + (a : ℤ))) • A.embed ((d : G) * h) =
      (A.quotient A.frob)^(-s) • A.embed h ↔
      A.quotient d = (A.quotient A.frob)^a := by
  let f := A.quotient A.frob
  have hf : f ^ (-(s + (a : ℤ))) * f ^ a = f ^ (-s) := by
    rw [← zpow_natCast, ← zpow_add]
    congr 1
    omega
  rw [A.compat, ← mul_smul]
  constructor
  · intro e
    exact mul_left_cancel ((A.free _ _ _ e).trans hf.symm)
  · intro he
    rw [he, hf]

/-- The high label is `g`. To have the same ASH component at the
lower shift, the low label must be `t⁻¹ * g`, with `t` in the
arithmetic Frobenius coset. This is the exact orientation used
in the Artin contact. -/
theorem component_eq_iff (g h : G) (s : ℤ) (a : ℕ) :
    A.component g (s + (a : ℤ)) = A.component h s ↔
      ∃ i : A.inertia, g * h⁻¹ = (A.frob : G)^a * (i : G) := by
  constructor
  · intro he
    have hp := (same_place_iff v g h).1 (congrArg Prod.fst he)
    let d : MulAction.stabilizer G v := ⟨g * h⁻¹, hp⟩
    have hm : (d : G) * h = g := by simp [d, mul_assoc]
    have hs : (A.component g (s + (a : ℤ))).2 = (A.component h s).2 := congrArg Prod.snd he
    change (A.quotient A.frob)^(-(s + (a : ℤ))) • A.embed g =
      (A.quotient A.frob)^(-s) • A.embed h at hs
    rw [← hm] at hs
    exact (A.quotient_eq_frob_iff d a).1 ((A.embed_shift_iff d h s a).1 hs)
  · rintro ⟨i, hi⟩
    let i' : MulAction.stabilizer G v := ⟨i, A.inertia_subset_stabilizer i.property⟩
    let d := A.frob ^ a * i'
    have hd : (d : G) = g * h⁻¹ := hi.symm
    have hp : g * h⁻¹ ∈ MulAction.stabilizer G v := hd ▸ d.property
    have hs := (A.embed_shift_iff d h s a).2 ((A.quotient_eq_frob_iff d a).2 ⟨i, rfl⟩)
    have hm : (d : G) * h = g := by rw [hd]; simp [mul_assoc]
    rw [hm] at hs
    exact Prod.ext ((same_place_iff v g h).2 hp) hs

theorem component_eq_same_shift (g h : G) (s : ℤ) :
    A.component g s = A.component h s ↔ g * h⁻¹ ∈ A.inertia := by
  have h := A.component_eq_iff g h s 0
  simp only [Nat.cast_zero, add_zero, pow_zero, one_mul] at h
  constructor
  · intro he
    obtain ⟨i, hi⟩ := h.1 he
    exact hi.symm ▸ i.property
  · intro he
    exact h.2 ⟨⟨_, he⟩, rfl⟩

theorem component_eq_oriented (g t : G) (s : ℤ) (a : ℕ) :
    A.component g (s + (a : ℤ)) = A.component (t⁻¹ * g) s ↔
      ∃ i : A.inertia, t = (A.frob : G)^a * (i : G) := by
  rw [A.component_eq_iff]
  have h : g * (t⁻¹ * g)⁻¹ = t := by group
  rw [h]

end Data

end ArtinSpectralHeight.ASHResidue
