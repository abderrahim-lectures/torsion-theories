import Mathlib

namespace TorsionBook.Chapter34

universe u

/-- A subset of a complete lattice whose members are meet-prime. -/
structure PrimeSpectrum (L : Type u) [CompleteLattice L] where
  carrier : Set L
  isMeetPrime : ∀ {π τ σ : L},
    π ∈ carrier → τ ⊓ σ ≤ π → τ ≤ π ∨ σ ≤ π

/-- A torsion theory is a meet of a nonempty set of primes. -/
def IsSemiprimeMeet {L : Type u} [CompleteLattice L]
    (H : PrimeSpectrum L) (τ : L) : Prop :=
  ∃ U : Set L, U.Nonempty ∧ (∀ π ∈ U, π ∈ H.carrier) ∧ τ = sInf U

/-- Strong irreducibility: every meet below `τ` has a member below `τ`. -/
def IsStronglyIrreducible {L : Type u} [CompleteLattice L]
    (_H : PrimeSpectrum L) (τ : L) : Prop :=
  ∀ U : Set L, U.Nonempty → sInf U ≤ τ → ∃ π ∈ U, π ≤ τ

/-- Proposition 34.1 in lattice form: if a strongly irreducible torsion
theory is semiprime, then it is prime. -/
theorem semiprime_of_stronglyIrreducible {L : Type u} [CompleteLattice L]
    (H : PrimeSpectrum L) (τ : L)
    (hstrong : IsStronglyIrreducible H τ)
    (hsemi : IsSemiprimeMeet H τ) : τ ∈ H.carrier := by
  rcases hsemi with ⟨U, hne, hsub, hinf⟩
  have hle : sInf U ≤ τ := le_of_eq hinf.symm
  rcases hstrong U hne hle with ⟨π, hπU, hπτ⟩
  have hτπ : τ ≤ π := by
    rw [hinf]
    exact sInf_le hπU
  have heq : τ = π := le_antisymm hτπ hπτ
  rw [heq]
  exact hsub π hπU

end TorsionBook.Chapter34
