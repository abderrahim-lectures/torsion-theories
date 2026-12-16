import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Chapter 9: Relatively neat submodules

Lean companion for Chapter 9 of Golan's *Torsion Theories*.
The definition is stated for left ideals of `R`, the reduction recorded by
Golan before Proposition 9.1.
-/

universe u

namespace TorsionBook.Chapter9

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

/-- A homomorphism `ψ : M' → M` is τ-neat when over every τ-dense left ideal
a partial extension into `M` exists exactly when one into `M'` exists. -/
def IsNeat (τ : TorsionTheory R) {M' M : Type u} [AddCommGroup M']
    [AddCommGroup M] [Module R M'] [Module R M] (ψ : M' →ₗ[R] M) : Prop :=
  ∀ (I : Submodule R R), IsTorsion τ (R ⧸ I) → ∀ (α : I →ₗ[R] M'),
    (∃ (J : Submodule R R) (h : I < J) (β : J →ₗ[R] M),
      β.comp (Submodule.inclusion (le_of_lt h)) = ψ.comp α) ↔
    (∃ (J : Submodule R R) (h : I < J) (β' : J →ₗ[R] M'),
      β'.comp (Submodule.inclusion (le_of_lt h)) = α)

/-- A submodule `N` of `M` is τ-neat when its inclusion map is τ-neat. -/
def IsNeatSubmodule (τ : TorsionTheory R) {M : Type u} [AddCommGroup M]
    [Module R M] (N : Submodule R M) : Prop :=
  IsNeat τ N.subtype

/-- Proposition 9.1(1): a composition of τ-neat homomorphisms is τ-neat. -/
theorem isNeat_comp (τ : TorsionTheory R) {M' M M'' : Type u}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    {α : M' →ₗ[R] M} {β : M →ₗ[R] M''}
    (hα : IsNeat τ α) (hβ : IsNeat τ β) : IsNeat τ (β.comp α) := by
  intro I hI γ
  constructor
  · rintro ⟨H, hH, ε, hε⟩
    have hext : ∃ (J : Submodule R R) (h : I < J) (β₁ : J →ₗ[R] M),
        β₁.comp (Submodule.inclusion (le_of_lt h)) = α.comp γ := by
      refine (hβ I hI (α.comp γ)).mp ⟨H, hH, ε, ?_⟩
      rw [← LinearMap.comp_assoc]
      exact hε
    exact (hα I hI γ).mp hext
  · rintro ⟨J, hJ, δ, hδ⟩
    have hext : ∃ (J : Submodule R R) (h : I < J) (β₁ : J →ₗ[R] M),
        β₁.comp (Submodule.inclusion (le_of_lt h)) = α.comp γ :=
      ⟨J, hJ, α.comp δ, by rw [LinearMap.comp_assoc, hδ]⟩
    obtain ⟨H, hH, ε, hε⟩ := (hβ I hI (α.comp γ)).mpr hext
    refine ⟨H, hH, ε, ?_⟩
    rw [LinearMap.comp_assoc]
    exact hε

/-- Proposition 9.1(2): if a composition `β ∘ α` is τ-neat, then `α` is
τ-neat. -/
theorem isNeat_of_comp (τ : TorsionTheory R) {M' M M'' : Type u}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    {α : M' →ₗ[R] M} {β : M →ₗ[R] M''}
    (hβα : IsNeat τ (β.comp α)) : IsNeat τ α := by
  intro I hI γ
  constructor
  · rintro ⟨J, hJ, δ, hδ⟩
    have hext : ∃ (J : Submodule R R) (h : I < J) (β₁ : J →ₗ[R] M''),
        β₁.comp (Submodule.inclusion (le_of_lt h)) =
          (β.comp α).comp γ :=
      ⟨J, hJ, β.comp δ, by rw [LinearMap.comp_assoc, hδ, ← LinearMap.comp_assoc]⟩
    exact (hβα I hI γ).mp hext
  · rintro ⟨J, hJ, δ, hδ⟩
    exact ⟨J, hJ, α.comp δ, by rw [LinearMap.comp_assoc, hδ]⟩

end TorsionBook.Chapter9
