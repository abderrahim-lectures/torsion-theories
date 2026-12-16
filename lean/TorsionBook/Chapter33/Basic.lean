import Mathlib

namespace TorsionBook.Chapter33

universe u

/-- A subset of a complete lattice whose members are meet-prime. -/
structure PrimeSpectrum (L : Type u) [CompleteLattice L] where
  carrier : Set L
  isMeetPrime : ∀ {π τ σ : L},
    π ∈ carrier → τ ⊓ σ ≤ π → τ ≤ π ∨ σ ≤ π

/-- The closed set `V(τ)` of primes in the spectrum that are not above `τ`. -/
def V {L : Type u} [CompleteLattice L] (H : PrimeSpectrum L) (τ : L) : Set L :=
  {π | π ∈ H.carrier ∧ ¬ τ ≤ π}

/-- Proposition 33.16: the function `τ ↦ V(τ)` commutes with arbitrary
joins and with finite meets. -/
theorem V_sSup_and_inf {L : Type u} [CompleteLattice L] (H : PrimeSpectrum L) :
    (∀ U : Set L, V H (sSup U) = ⋃ τ ∈ U, V H τ) ∧
      (∀ τ σ : L, V H (τ ⊓ σ) = V H τ ∩ V H σ) := by
  constructor
  · intro U
    ext π
    constructor
    · intro hπ
      have hex : ∃ τ ∈ U, ¬ τ ≤ π := by
        by_contra hnone
        apply hπ.2
        apply sSup_le
        intro τ hτ
        by_contra hτπ
        exact hnone ⟨τ, hτ, hτπ⟩
      rcases hex with ⟨τ, hτU, hτπ⟩
      exact Set.mem_iUnion₂.mpr ⟨τ, hτU, ⟨hπ.1, hτπ⟩⟩
    · intro hπ
      rcases Set.mem_iUnion₂.mp hπ with ⟨τ, hτU, hπV⟩
      refine ⟨hπV.1, ?_⟩
      intro hs
      exact hπV.2 ((le_sSup hτU).trans hs)
  · intro τ σ
    ext π
    constructor
    · intro hπ
      have hτ : ¬ τ ≤ π := fun hτπ =>
        hπ.2 (inf_le_left.trans hτπ)
      have hσ : ¬ σ ≤ π := fun hσπ =>
        hπ.2 (inf_le_right.trans hσπ)
      exact ⟨⟨hπ.1, hτ⟩, ⟨hπ.1, hσ⟩⟩
    · intro hπ
      rcases hπ with ⟨hτ, hσ⟩
      refine ⟨hτ.1, ?_⟩
      intro hmeet
      rcases H.isMeetPrime hτ.1 hmeet with h | h
      · exact hτ.2 h
      · exact hσ.2 h

end TorsionBook.Chapter33
