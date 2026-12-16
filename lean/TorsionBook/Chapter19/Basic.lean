import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.FinitePresentation

namespace TorsionBook.Chapter19

/-- For a finitely generated free module `F`, a surjection `F → M` has
finitely generated kernel exactly when `M` is finitely presented. This is
the case `τ = ξ` of the equivalence of (1) and (2) in Proposition 19.3. -/
theorem finitePresentation_iff_ker_fg
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f) :
    Module.FinitePresentation R M ↔ (LinearMap.ker f).FG := by
  exact (Module.FinitePresentation.fg_ker_iff f hf).symm

/-- If a submodule `N` and the quotient `M ⧸ N` are finitely presented, then
`M` is finitely presented. This is the case `τ = ξ` of
Proposition 19.4(1). -/
theorem finitePresentation_of_submodule_quotient
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) [Module.FinitePresentation R N]
    [Module.FinitePresentation R (M ⧸ N)] :
    Module.FinitePresentation R M := by
  haveI hker :
      Module.FinitePresentation R ↥(LinearMap.ker (Submodule.mkQ N)) := by
    rw [Submodule.ker_mkQ]
    infer_instance
  exact Module.finitePresentation_of_ker (Submodule.mkQ N)
    (Submodule.mkQ_surjective N)

end TorsionBook.Chapter19
