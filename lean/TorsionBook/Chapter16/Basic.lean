import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Basic

namespace TorsionBook.Chapter16

variable {R X : Type*} [Ring R] [AddCommGroup X] [Module R X]

/-- A submodule `N` is large in `X` when every nonzero submodule of `X` meets
`N` nontrivially. -/
def IsLarge (N : Submodule R X) : Prop :=
  ∀ A : Submodule R X, A ≠ ⊥ → A ⊓ N ≠ ⊥

/-- A submodule `N` is large in a submodule `T` when `N ≤ T` and every nonzero
submodule of `T` meets `N` nontrivially. -/
def IsLargeIn (N T : Submodule R X) : Prop :=
  N ≤ T ∧ ∀ A : Submodule R X, A ≤ T → A ≠ ⊥ → A ⊓ N ≠ ⊥

/-- A nonzero submodule `N` is uniform when any two nonzero submodules of `N`
have a nonzero intersection. -/
def IsUniform (N : Submodule R X) : Prop :=
  N ≠ ⊥ ∧ ∀ A B : Submodule R X, A ≤ N → B ≤ N →
    A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥

/-- A nonzero submodule of a uniform module is uniform. This is the first
claim in the proof of Proposition 16.4. -/
theorem isUniform_of_le {N A : Submodule R X} (hN : IsUniform N)
    (hA : A ≤ N) (hne : A ≠ ⊥) : IsUniform A := by
  refine ⟨hne, ?_⟩
  intro B C hB hC hBne hCne
  exact hN.2 B C (le_trans hB hA) (le_trans hC hA) hBne hCne

/-- If `N` is large in `X` and `A ≤ X`, then `A ⊓ N` is large in `A`. -/
theorem isLargeIn_inf {N T A : Submodule R X} (hN : IsLargeIn N T)
    (hA : A ≤ T) : IsLargeIn (A ⊓ N) A := by
  refine ⟨inf_le_left, ?_⟩
  intro B hB hBne
  have hBT : B ≤ T := le_trans hB hA
  have hBN : B ⊓ N ≠ ⊥ := hN.2 B hBT hBne
  have hEq : B ⊓ (A ⊓ N) = B ⊓ N := by
    rw [← inf_assoc, inf_eq_left.mpr hB]
  rw [hEq]
  exact hBN

end TorsionBook.Chapter16
