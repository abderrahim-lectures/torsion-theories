import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Torsion Theories — Chapter 52, Lean companion

Definitions and lemmas for "Left semiartinian rings".
Each public declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace TorsionBook.Chapter52

universe u

variable {R : Type u} [Ring R]

/-- The socle of a left R-module: the sum of all simple submodules. -/
def socle (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {N : Submodule R M | IsSimpleModule R N}

theorem socle_ne_bot_iff_exists_simple (M : Type u) [AddCommGroup M] [Module R M] :
    socle R M ≠ ⊥ ↔ ∃ N : Submodule R M, IsSimpleModule R N := by
  constructor
  · intro hne
    by_contra h
    have hset : {N : Submodule R M | IsSimpleModule R N} = ∅ := by
      ext N
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hN => h ⟨N, hN⟩
    apply hne
    rw [socle, hset, sSup_empty]
  · rintro ⟨N, hN⟩ hbot
    have hle : N ≤ socle R M :=
      le_sSup (show N ∈ {N : Submodule R M | IsSimpleModule R N} from hN)
    have hNbot : N = ⊥ := le_bot_iff.mp (hbot ▸ hle)
    haveI : IsSimpleModule R N := hN
    have hnt : Nontrivial N := IsSimpleModule.nontrivial R N
    have hsub : Subsingleton N := by
      rw [hNbot]
      infer_instance
    exact (not_subsingleton_iff_nontrivial.mpr hnt) hsub

/-- A ring R is left semiartinian when every nonzero left R-module has a
simple submodule. -/
def IsLeftSemiartinian (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Nontrivial M → ∃ N : Submodule R M, IsSimpleModule R N

/-- Left semiartinianity is equivalent to every nonzero left module having
nonzero socle. -/
theorem isLeftSemiartinian_iff_socle_ne_bot :
    IsLeftSemiartinian R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        Nontrivial M → socle R M ≠ ⊥ := by
  constructor
  · intro h M _ _ hM
    rw [socle_ne_bot_iff_exists_simple]
    exact h M hM
  · intro h M _ _ hM
    exact (socle_ne_bot_iff_exists_simple M).mp (h M hM)

/-- A semisimple ring is left semiartinian. -/
theorem isLeftSemiartinian_of_isSemisimpleRing [IsSemisimpleRing R] :
    IsLeftSemiartinian.{u} R := by
  intro M _ _ hM
  exact IsSemisimpleModule.exists_simple_submodule R M

end TorsionBook.Chapter52
