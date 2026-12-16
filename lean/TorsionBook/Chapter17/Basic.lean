import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

namespace TorsionBook.Chapter17

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a submodule `N` and the quotient `M ⧸ N` are finitely generated, then
`M` is finitely generated. This is the case `τ = ξ` of Proposition 17.4(1). -/
theorem finite_of_finite_submodule_quotient (N : Submodule R M)
    [Module.Finite R N] [Module.Finite R (M ⧸ N)] :
    Module.Finite R M :=
  Module.Finite.of_submodule_quotient N

/-- A quotient of a finitely generated module is finitely generated. This is
the case `τ = ξ` of Proposition 17.4(2). -/
theorem finite_quotient (N : Submodule R M) [Module.Finite R M] :
    Module.Finite R (M ⧸ N) :=
  Module.Finite.of_surjective (Submodule.mkQ N) (Submodule.mkQ_surjective N)

/-- The kernel of a linear map from a finitely generated module over a left
noetherian ring is finitely generated. This is the finite-generation step in
the case `τ = ξ` of Proposition 17.5. -/
theorem ker_fg_of_finite {W : Type*} [AddCommGroup W] [Module R W]
    [IsNoetherianRing R] [Module.Finite R M] (f : M →ₗ[R] W) :
    (LinearMap.ker f).FG := by
  exact (isNoetherian_def.mp inferInstance) (LinearMap.ker f)

end TorsionBook.Chapter17
