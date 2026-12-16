import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

namespace TorsionBook.Chapter20

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A module is noetherian if and only if every submodule is finitely
generated. This is the case `τ = ξ` of the equivalence of (1) and (4) in
Proposition 20.1. -/
theorem noetherian_iff_submodules_fg :
    IsNoetherian R M ↔ ∀ s : Submodule R M, s.FG :=
  isNoetherian_def

/-- A module is noetherian if and only if a submodule and the corresponding
quotient are both noetherian. This is the case `τ = ξ` of
Proposition 20.4. -/
theorem noetherian_iff_submodule_quotient (N : Submodule R M) :
    IsNoetherian R M ↔ IsNoetherian R N ∧ IsNoetherian R (M ⧸ N) :=
  isNoetherian_iff_submodule_quotient N

/-- A finitely generated module over a left noetherian ring is noetherian.
This is the case `τ = ξ` of Corollary 20.5. -/
theorem noetherian_of_finite [IsNoetherianRing R] [Module.Finite R M] :
    IsNoetherian R M :=
  inferInstance

end TorsionBook.Chapter20
