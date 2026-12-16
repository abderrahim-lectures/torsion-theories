import Mathlib.Order.Atoms
import Mathlib.Order.CompleteLattice.Basic

/-! Chapter 36 of the torsion-theories rewrite: semisimple torsion theories
in the lattice `R-tors`.  We work in a complete lattice `α`; the simple
torsion theories are the atoms of `α`, and a semisimple element is a join
of atoms.  -/

noncomputable section

namespace TorsionBook.Chapter36

universe u

variable {α : Type u} [CompleteLattice α]

/-- A torsion theory is semisimple when it is a join of simple torsion
theories. -/
def IsSemisimple (τ : α) : Prop :=
  ∃ S : Set α, (∀ σ ∈ S, IsAtom σ) ∧ τ = sSup S

/-- Every semisimple torsion theory is the join of all simple torsion
theories below it. -/
theorem eq_sSup_atoms_of_isSemisimple {τ : α} (h : IsSemisimple τ) :
    τ = sSup {a : α | IsAtom a ∧ a ≤ τ} := by
  rcases h with ⟨S, hS, rfl⟩
  apply le_antisymm
  · apply sSup_le
    intro σ hσ
    exact le_sSup ⟨hS σ hσ, le_sSup hσ⟩
  · apply sSup_le
    intro a ha
    exact ha.2

/-- A join of semisimple torsion theories is semisimple, so the class of
semisimple torsion theories is closed under joins. -/
theorem isSemisimple_sSup {S : Set α} (h : ∀ τ ∈ S, IsSemisimple τ) :
    IsSemisimple (sSup S) := by
  refine ⟨{a : α | IsAtom a ∧ ∃ τ ∈ S, a ≤ τ}, ?_, ?_⟩
  · intro a ha
    exact ha.1
  · apply le_antisymm
    · apply sSup_le
      intro τ hτ
      rw [eq_sSup_atoms_of_isSemisimple (h τ hτ)]
      apply sSup_le
      intro a ha
      exact le_sSup ⟨ha.1, τ, hτ, ha.2⟩
    · apply sSup_le
      intro a ha
      rcases ha with ⟨_, τ, hτ, haτ⟩
      exact le_trans haτ (le_sSup hτ)

/-- A simple (atomic) torsion theory is semisimple. -/
theorem isSemisimple_of_isAtom {a : α} (ha : IsAtom a) :
    IsSemisimple a := by
  refine ⟨{a}, ?_, ?_⟩
  · intro σ hσ
    rw [Set.mem_singleton_iff] at hσ
    rw [hσ]
    exact ha
  · exact (sSup_singleton : sSup ({a} : Set α) = a).symm

/-- The join of all simple torsion theories is semisimple. -/
theorem isSemisimple_sSup_atoms :
    IsSemisimple (sSup {a : α | IsAtom a}) := by
  refine ⟨{a : α | IsAtom a}, ?_, rfl⟩
  intro a ha
  exact ha

/-- The join of all simple torsion theories is the greatest semisimple
torsion theory. -/
theorem le_sSup_atoms_of_isSemisimple {τ : α} (h : IsSemisimple τ) :
    τ ≤ sSup {a : α | IsAtom a} := by
  rw [eq_sSup_atoms_of_isSemisimple h]
  apply sSup_le
  intro a ha
  exact le_sSup ha.1

end TorsionBook.Chapter36

end
