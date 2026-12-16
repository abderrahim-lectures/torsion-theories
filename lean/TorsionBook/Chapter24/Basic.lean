import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 24 of the torsion-theories rewrite: the relative Jacobson
radical.  The block records the order-theoretic step in Proposition 24.2. -/

noncomputable section

namespace TorsionBook.Chapter24

universe u v w

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Preimages under a linear map preserve arbitrary intersections of
submodules. -/
theorem comap_sInf (f : M →ₗ[R] N) (S : Set (Submodule R N)) :
    (sInf S).comap f =
      sInf {K : Submodule R M | ∃ L ∈ S, K = L.comap f} := by
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_sInf, exists_prop]
  constructor
  · intro h K hK
    obtain ⟨L, hL, rfl⟩ := hK
    exact h L hL
  · intro h L hL
    exact h (L.comap f) ⟨L, hL, rfl⟩

/-- If every submodule in a family `P` of submodules of `M` contains the
preimage of every member of a family `S` of submodules of `N`, then the
intersection of `P` lies in the preimage of the intersection of `S`.
This is the lattice step in the proof of Proposition 24.2. -/
theorem sInf_le_comap_sInf (f : M →ₗ[R] N) (S : Set (Submodule R N))
    (P : Set (Submodule R M))
    (hP : ∀ L ∈ S, L.comap f ∈ P) :
    sInf P ≤ (sInf S).comap f := by
  rw [comap_sInf]
  apply le_sInf
  intro K hK
  obtain ⟨L, hL, rfl⟩ := hK
  exact sInf_le (hP L hL)

end TorsionBook.Chapter24
