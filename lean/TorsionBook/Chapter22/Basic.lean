import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.FiniteLength

/-! Chapter 22 of the torsion-theories rewrite: modules with a relative
composition series.  The blocks record the ordinary composition-series case
of Propositions 22.2 and 22.4. -/

noncomputable section

namespace TorsionBook.Chapter22

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A module has a composition series when a finite chain of submodules runs
from `⊥` to `⊤` and every step is a maximal inclusion. -/
def HasCompositionSeries (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ s : CompositionSeries (Submodule R M), s.head = ⊥ ∧ s.last = ⊤

/-- Proposition 22.2 (Jordan--Hölder form): two composition series of the
same module have the same length. -/
theorem compositionSeries_length_eq
    (s₁ s₂ : CompositionSeries (Submodule R M))
    (h₁ : s₁.head = ⊥) (h₂ : s₂.head = ⊥)
    (t₁ : s₁.last = ⊤) (t₂ : s₂.last = ⊤) :
    s₁.length = s₂.length := by
  have hb : s₁.head = s₂.head := h₁.trans h₂.symm
  have ht : s₁.last = s₂.last := t₁.trans t₂.symm
  exact CompositionSeries.Equivalent.length_eq (CompositionSeries.jordan_holder s₁ s₂ hb ht)

/-- Proposition 22.4, ordinary case: a module has a composition series if
and only if it is both noetherian and artinian. -/
theorem hasCompositionSeries_iff
    : HasCompositionSeries R M ↔ IsNoetherian R M ∧ IsArtinian R M := by
  constructor
  · intro h
    exact (isFiniteLength_iff_isNoetherian_isArtinian).mp
      (isFiniteLength_of_exists_compositionSeries h)
  · intro h
    haveI := h.1
    haveI := h.2
    exact exists_compositionSeries_of_isNoetherian_isArtinian R M

end TorsionBook.Chapter22
