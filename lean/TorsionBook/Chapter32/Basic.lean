import Mathlib

namespace TorsionBook.Chapter32

universe u

/-- A complete lattice with relative pseudocomplements
`rel b c = (c : b)`, the largest `a` such that `a ⊓ b ≤ c`. -/
structure RelativePseudocomplement (L : Type u) [CompleteLattice L] where
  rel : L → L → L
  le_rel_iff : ∀ {a b c : L}, a ≤ rel b c ↔ a ⊓ b ≤ c

/-- A torsion theory `τ` is irreducible when every relative
pseudocomplement `(τ : σ)` is either `τ` or the top element. -/
def IsIrreducible {L : Type u} [CompleteLattice L]
    (H : RelativePseudocomplement L) (τ : L) : Prop :=
  ∀ σ : L, H.rel σ τ = τ ∨ H.rel σ τ = ⊤

/-- Proposition 32.1 (equivalence of (1) and (2)): a torsion theory is
irreducible if and only if it is meet-prime. -/
theorem irreducible_iff_meet_prime {L : Type u} [CompleteLattice L]
    (H : RelativePseudocomplement L) (τ : L) :
    IsIrreducible H τ ↔
      ∀ τ' τ'' : L, τ' ⊓ τ'' ≤ τ → τ' ≤ τ ∨ τ'' ≤ τ := by
  constructor
  · intro h τ' τ'' hle
    by_cases hτ' : τ' ≤ τ
    · exact Or.inl hτ'
    · right
      have hne : H.rel τ' τ ≠ ⊤ := by
        intro htop
        have htop' : (⊤ : L) ≤ H.rel τ' τ := by
          rw [htop]
        have hle' : (⊤ : L) ⊓ τ' ≤ τ := H.le_rel_iff.mp htop'
        exact hτ' (by rw [top_inf_eq] at hle'; exact hle')
      have hrel : H.rel τ' τ = τ := by
        rcases h τ' with h1 | h1
        · exact h1
        · exact absurd h1 hne
      have hle_rel : τ'' ≤ H.rel τ' τ := by
        apply H.le_rel_iff.mpr
        rw [inf_comm]
        exact hle
      exact hle_rel.trans (le_of_eq hrel)
  · intro h σ
    by_cases hσ : σ ≤ τ
    · right
      have htop : (⊤ : L) ≤ H.rel σ τ := by
        apply H.le_rel_iff.mpr
        have htopmeet : (⊤ : L) ⊓ σ = σ := top_inf_eq σ
        rw [htopmeet]
        exact hσ
      exact (top_le_iff).mp htop
    · left
      have hmeet : H.rel σ τ ⊓ σ ≤ τ := H.le_rel_iff.mp le_rfl
      rcases h (H.rel σ τ) σ hmeet with hrel | hσ'
      · apply le_antisymm hrel
        apply H.le_rel_iff.mpr
        exact inf_le_left
      · exact absurd hσ' hσ

end TorsionBook.Chapter32
