import ArtinSpectralHeight.Inertia
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.Filtration

/-! Lower ramification groups using congruences modulo ideal powers.
The local Witt generator comparison and Hilbert different remain
separate arithmetic facts. -/
noncomputable section
open scoped Pointwise
namespace ArtinSpectralHeight.ASHResidue

variable {G S : Type} [Group G] [CommRing S] [MulSemiringAction G S]

/-- Globally restrict to the decomposition group before imposing
integral congruence modulo the p-th power of its stabilized ideal. -/
def lowerStab (P : Ideal S) (j : ℕ) : Subgroup (MulAction.stabilizer G P) :=
  (P ^ (j+1)).inertia (MulAction.stabilizer G P)

def lowerGroup (P : Ideal S) (j : ℕ) : Subgroup G :=
  (lowerStab P j).map (MulAction.stabilizer G P).subtype

/-- Every positive-power congruence is in particular first-order. -/
theorem lowerGroup_le_inertia (P : Ideal S) (j : ℕ) :
    lowerGroup (G := G) P j ≤ P.inertia G := by
  rintro _ ⟨g,hg,rfl⟩
  intro x
  exact (Ideal.pow_le_self (Nat.succ_ne_zero j)) (hg x)

theorem lowerGroup_zero (P : Ideal S) : lowerGroup (G := G) P 0 = P.inertia G := by
  apply le_antisymm (lowerGroup_le_inertia P 0)
  intro g hg
  have hs : g ∈ MulAction.stabilizer G P := Ideal.inertia_le_stabilizer P hg
  refine ⟨⟨g,hs⟩, ?_, rfl⟩
  change ⟨g,hs⟩ ∈ (P ^ (0+1)).inertia (MulAction.stabilizer G P)
  simpa using (show ∀ x : S, g • x - x ∈ P from hg)

theorem lowerGroup_antitone (P : Ideal S) : Antitone (lowerGroup (G := G) P) := by
  intro i j hij u hu
  obtain ⟨g,hg,rfl⟩ := hu
  refine ⟨g, ?_,rfl⟩
  intro x
  exact (Ideal.pow_le_pow_right (Nat.succ_le_succ hij)) (hg x)

theorem lowerGroup_mem_iff (P : Ideal S) (j : ℕ) (g : G) :
    g ∈ lowerGroup P j ↔ g ∈ MulAction.stabilizer G P ∧ ∀ x : S, g • x - x ∈ P ^ (j+1) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property,hu⟩
  · rintro ⟨hu,hh⟩
    exact ⟨⟨g,hu⟩, hh,rfl⟩

/-- Every nonidentity element is excluded by some congruence
of sufficiently high order (Krull intersection). -/
theorem lowerGroup_eventually_bot [IsNoetherianRing S] [IsDomain S] [Finite G]
    [FaithfulSMul G S] (P : Ideal S) (hP : P ≠ ⊤) :
    ∃ N, ∀ j ≥ N, lowerGroup (G := G) P j = ⊥ := by
  classical
  let _ := Fintype.ofFinite G
  have hex (g : G) (hg : g ≠ 1) : ∃ j : ℕ, g ∉ lowerGroup P j := by
    by_contra! h
    apply hg
    apply FaithfulSMul.eq_of_smul_eq_smul (α := S)
    intro x
    have hm : g • x - x ∈ ⨅ j : ℕ, P ^ j := by
      rw [Ideal.mem_iInf]
      intro j
      cases j with
      | zero => simp
      | succ n => exact ((lowerGroup_mem_iff P n g).1 (h n)).2 x
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP, Ideal.mem_bot, sub_eq_zero] at hm
    simpa using hm
  let b (g : G) : ℕ := if h : g = 1 then 0 else Classical.choose (hex g h)
  let N := (Finset.univ : Finset G).sup b
  refine ⟨N, fun n hn => le_antisymm ?_ bot_le⟩
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hgne
  have hb : b g ≤ n := (Finset.le_sup (f := b) (Finset.mem_univ g)).trans hn
  have he : g ∉ lowerGroup P (b g) := by
    simpa [b,hgne] using Classical.choose_spec (hex g hgne)
  exact he ((lowerGroup_antitone P hb) hg)

end ArtinSpectralHeight.ASHResidue