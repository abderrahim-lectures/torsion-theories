import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 12 of the torsion-theories rewrite: relatively divisible
modules. -/

noncomputable section
universe u
namespace TorsionBook.Chapter12

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion when every linear map `M → E` is zero. -/
def IsTauTorsion (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- A module `M` is τ-torsionfree when nonzero elements of `M` are
separated by maps to `E`. -/
def IsTauTorsionFree (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] E, f m ≠ 0

/-- `M` is τ-divisible when it has the extension property for every
monomorphism whose cokernel is τ-torsionfree. -/
def IsTauDivisible (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ {N N' : Type u} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (ι : N' →ₗ[R] N), Function.Injective ι →
    IsTauTorsionFree R E (N ⧸ LinearMap.range ι) →
    ∀ (φ : N' →ₗ[R] M), ∃ ψ : N →ₗ[R] M, ψ.comp ι = φ

/-- Proposition 12.1, (1) implies (4): if `M` is τ-divisible and
τ-pure in `N`, then `M` is a direct summand of `N`. -/
theorem exists_retraction_of_isTauPure {E N : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup N] [Module R N]
    (M : Submodule R N) (hM : IsTauDivisible R E M)
    (hpure : IsTauTorsionFree R E (N ⧸ M)) :
    ∃ r : N →ₗ[R] M, r.comp M.subtype = LinearMap.id := by
  have hpure' : IsTauTorsionFree R E (N ⧸ LinearMap.range M.subtype) := by
    rw [Submodule.range_subtype]
    exact hpure
  obtain ⟨r, hr⟩ := hM M.subtype M.subtype_injective hpure' LinearMap.id
  exact ⟨r, hr⟩

/-- Exercise 12.1: a direct summand of a τ-divisible module is
τ-divisible. -/
theorem isTauDivisible_of_retract {E P M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M]
    (hP : IsTauDivisible R E P) (s : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hrs : r.comp s = LinearMap.id) : IsTauDivisible R E M := by
  intro N N' _ _ _ _ ι hι hpure φ
  obtain ⟨ψ, hψ⟩ := hP ι hι hpure (s.comp φ)
  refine ⟨r.comp ψ, ?_⟩
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun hψ x
  rw [LinearMap.comp_apply] at h
  change r (ψ (ι x)) = φ x
  rw [h]
  change (r.comp s) (φ x) = φ x
  rw [hrs]
  rfl

/-- A finite product of τ-divisible modules is τ-divisible. -/
theorem isTauDivisible_prod {E M₁ M₂ : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (h1 : IsTauDivisible R E M₁) (h2 : IsTauDivisible R E M₂) :
    IsTauDivisible R E (M₁ × M₂) := by
  intro N N' _ _ _ _ ι hι hpure φ
  obtain ⟨ψ1, hψ1⟩ := h1 ι hι hpure
    ((LinearMap.fst R M₁ M₂).comp φ)
  obtain ⟨ψ2, hψ2⟩ := h2 ι hι hpure
    ((LinearMap.snd R M₁ M₂).comp φ)
  refine ⟨ψ1.prod ψ2, ?_⟩
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change (LinearMap.prod ψ1 ψ2 (ι x)).1 = (φ x).1
    rw [LinearMap.prod_apply]
    exact LinearMap.congr_fun hψ1 x
  · change (LinearMap.prod ψ1 ψ2 (ι x)).2 = (φ x).2
    rw [LinearMap.prod_apply]
    exact LinearMap.congr_fun hψ2 x

end TorsionBook.Chapter12
