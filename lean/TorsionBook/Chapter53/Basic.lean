import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Torsion Theories — Chapter 53, Lean companion

Definitions and lemmas for "Left convenient rings".
Each public declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace TorsionBook.Chapter53

universe u

variable {α : Type u} [CompleteLattice α]

/-- A torsion theory τ is compact when it is below a join of a set of torsion
theories only if it is below a finite subjoin. -/
def IsCompactTorsionTheory (τ : α) : Prop :=
  ∀ U : Set α, τ ≤ sSup U → ∃ U' : Finset α, ↑U' ⊆ U ∧ τ ≤ U'.sup id

/-- Compactness of a torsion theory is Mathlib's compactness of a lattice
element. -/
theorem isCompactTorsionTheory_iff_isCompactElement (τ : α) :
    IsCompactTorsionTheory τ ↔ IsCompactElement τ := by
  rw [IsCompactTorsionTheory, isCompactElement_iff_exists_le_sSup_of_le_sSup]

/-- A finite join of compact torsion theories is compact. -/
theorem isCompactTorsionTheory_finsetSup {β : Type*} (s : Finset β) (f : β → α)
    (h : ∀ x ∈ s, IsCompactTorsionTheory (f x)) :
    IsCompactTorsionTheory (s.sup f) := by
  simp_rw [isCompactTorsionTheory_iff_isCompactElement] at h ⊢
  exact isCompactElement_finsetSup s h

/-- A complete lattice is algebraic when every element is a join of compact
elements. -/
def IsAlgebraicLattice (α : Type u) [CompleteLattice α] : Prop :=
  ∀ a : α, ∃ s : Set α, (∀ x ∈ s, IsCompactElement x) ∧ a = sSup s

/-- The algebraic-lattice condition is Mathlib's `IsCompactlyGenerated`. -/
theorem isAlgebraicLattice_iff_isCompactlyGenerated :
    IsAlgebraicLattice α ↔ IsCompactlyGenerated α := by
  constructor
  · intro h
    refine ⟨fun a => ?_⟩
    obtain ⟨s, hs, hsSup⟩ := h a
    exact ⟨s, hs, by rw [hsSup]; exact isLUB_sSup s⟩
  · intro h a
    obtain ⟨s, hs, hlub⟩ := IsCompactlyGenerated.exists_isLUB (α := α) a
    exact ⟨s, hs, (hlub.sSup_eq).symm⟩

end TorsionBook.Chapter53
