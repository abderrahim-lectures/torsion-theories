import Mathlib

namespace TorsionBook.Chapter45

universe u v

/-- A family of left ideals of a ring R satisfying the closure properties of a
Gabriel filter. -/
structure GabrielFilter (R : Type u) [Ring R] where
  dense : Submodule R R → Prop
  top_dense : dense ⊤
  upward : ∀ {I J : Submodule R R}, I ≤ J → dense I → dense J
  inter : ∀ {I J : Submodule R R}, dense I → dense J → dense (I ⊓ J)

/-- A ring homomorphism phi : R →+* S is τ-perfect if every τ-dense left ideal
of R generates S as a left ideal after applying phi (condition (3) of
Proposition 45.1). -/
def DenseImageSpans {R : Type u} [Ring R] {S : Type v} [Ring S]
    (F : GabrielFilter R) (phi : R →+* S) : Prop :=
  ∀ I : Submodule R R, F.dense I →
    Submodule.span S (phi '' (I : Set R)) = ⊤

/-- The cohereditary condition of Proposition 23.13(5): every τ-dense left
ideal I satisfies 1 = a + b with a in I and b in the τ-torsion radical. -/
def CohereditaryCondition {R : Type u} [Ring R] {S : Type v} [Ring S]
    (F : GabrielFilter R) (phi : R →+* S) : Prop :=
  ∀ I : Submodule R R, F.dense I →
    ∃ a ∈ I, ∃ b : R, (1 : R) = a + b ∧ phi b = 0

/-- Cohereditary torsion theories are perfect (Golan, Corollary 45.2), in the
form that every dense left ideal generates the quotient ring as a left ideal. -/
theorem denseImageSpans_of_cohereditary {R : Type u} [Ring R]
    {S : Type v} [Ring S] (F : GabrielFilter R) (phi : R →+* S)
    (h : CohereditaryCondition F phi) : DenseImageSpans F phi := by
  intro I hI
  obtain ⟨a, haI, b, h1, hb⟩ := h I hI
  have hmem : (1 : S) ∈ Submodule.span S (phi '' (I : Set R)) := by
    have h1S : (1 : S) = phi a := by
      simpa [map_add, hb] using congrArg phi h1
    rw [h1S]
    exact Submodule.subset_span ⟨a, haI, rfl⟩
  refine le_antisymm le_top ?_
  intro q _
  have hq : q = q • (1 : S) := by simp
  rw [hq]
  exact Submodule.smul_mem _ q hmem

end TorsionBook.Chapter45
