import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Chapter 8: Relatively injective modules

Lean companion for Chapter 8 of Golan's *Torsion Theories*.
-/

universe u

namespace TorsionBook.Chapter8

/-- A torsion theory on left modules over a ring `R`. -/
structure TorsionTheory (R : Type u) [Ring R] where
  T : ∀ (M : Type u) [AddCommGroup M] [Module R M], Submodule R M
  map_le : ∀ {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N), (T M).map f ≤ T N
  idem : ∀ (M : Type u) [AddCommGroup M] [Module R M], T (T M) = ⊤
  quot : ∀ (M : Type u) [AddCommGroup M] [Module R M], T (M ⧸ T M) = ⊥
  comap_subtype : ∀ {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M), T N = (T M).comap N.subtype
  extension : ∀ {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M), T N = ⊤ → T (M ⧸ N) = ⊤ → T M = ⊤

variable {R : Type u} [Ring R]

/-- A module is τ-torsion when it equals its torsion submodule. -/
def IsTorsion (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  τ.T M = ⊤

/-- A module is τ-torsionfree when its torsion submodule is zero. -/
def IsTorsionfree (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  τ.T M = ⊥

/-- A module `M` is τ-injective when every map from a submodule `N'` of
`N` with τ-torsion quotient `N / N'` extends to a map from `N` to `M`. -/
def IsInjective (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module R N] (N' : Submodule R N),
    IsTorsion τ (N ⧸ N') → ∀ g : N' →ₗ[R] M,
      ∃ h : N →ₗ[R] M, h.comp N'.subtype = g

/-- Proposition 8.3(1): injectivity with respect to `σ` implies injectivity
with respect to every specialization `τ` of `σ`. -/
theorem isInjective_of_le {τ σ : TorsionTheory R}
    (hle : ∀ {M : Type u} [AddCommGroup M] [Module R M],
      IsTorsion τ M → IsTorsion σ M)
    {M : Type u} [AddCommGroup M] [Module R M] (hM : IsInjective σ M) :
    IsInjective τ M := by
  intro N _ _ N' hN' g
  exact hM N' (hle hN') g

/-- Proposition 8.2(1) implies Proposition 8.2(2): a τ-injective module
receives every map from a τ-dense left ideal of `R`. -/
theorem extends_from_dense_leftIdeal (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (hM : IsInjective τ M)
    (I : Submodule R R) (hI : IsTorsion τ (R ⧸ I)) (g : I →ₗ[R] M) :
    ∃ h : R →ₗ[R] M, h.comp I.subtype = g :=
  hM I hI g

/-- Proposition 8.4: a direct summand of a τ-injective module is
τ-injective. -/
theorem isInjective_of_directSummand (τ : TorsionTheory R) {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (hM : IsInjective τ M) (i : N →ₗ[R] M) (q : M →ₗ[R] N)
    (hqi : q.comp i = LinearMap.id) : IsInjective τ N := by
  intro P _ _ P' hP' g
  obtain ⟨h, hh⟩ := hM P' hP' (i.comp g)
  refine ⟨q.comp h, ?_⟩
  rw [LinearMap.comp_assoc, hh, ← LinearMap.comp_assoc, hqi,
    LinearMap.id_comp]

end TorsionBook.Chapter8
