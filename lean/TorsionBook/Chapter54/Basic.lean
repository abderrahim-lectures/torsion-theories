import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic

/-!
# Torsion Theories — Chapter 54, Lean companion

Definitions and lemmas for "The support of a module".
Each public declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

open CategoryTheory CategoryTheory.Abelian

namespace TorsionBook.Chapter54

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The support of an object with respect to a family of torsion classes. -/
def support {ι : Type*} (T : ι → ObjectProperty C) (M : C) : Set ι :=
  {i | ¬ T i M}

/-- A torsion class closed under subobjects satisfies the exact-sequence
criterion: the middle term is torsion iff both outer terms are torsion. -/
theorem torsion_shortExact_iff
    (P : ObjectProperty C) [IsTorsionClass P] [P.IsClosedUnderSubobjects]
    {S : ShortComplex C} (hS : S.ShortExact) :
    P S.X₂ ↔ P S.X₁ ∧ P S.X₃ := by
  constructor
  · intro h
    exact ⟨P.prop_X₁_of_shortExact hS h, P.prop_X₃_of_shortExact hS h⟩
  · rintro ⟨h₁, h₃⟩
    exact P.prop_X₂_of_shortExact hS h₁ h₃

/-- Proposition 54.1(1): in a short exact sequence, the support of the middle
term is the union of the supports of the two outer terms. -/
theorem support_shortExact_eq_union {ι : Type*} (T : ι → ObjectProperty C)
    [∀ i, IsTorsionClass (T i)] [∀ i, (T i).IsClosedUnderSubobjects]
    {S : ShortComplex C} (hS : S.ShortExact) :
    support T S.X₂ = support T S.X₁ ∪ support T S.X₃ := by
  ext i
  simp only [support, Set.mem_ofPred_eq, Set.mem_union]
  exact (torsion_shortExact_iff (T i) hS).not.trans not_and_or

/-- Support is contravariant in the torsion theory: enlarging each torsion
class can only shrink the support. -/
theorem support_antitone {ι : Type*} {T T' : ι → ObjectProperty C}
    (h : ∀ i, T i ≤ T' i) (M : C) : support T' M ⊆ support T M := by
  intro i hi
  exact fun hTi => hi (h i M hTi)

end TorsionBook.Chapter54
