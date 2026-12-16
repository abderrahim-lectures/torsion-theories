import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 13 of the torsion-theories rewrite: relatively codivisible
modules. -/

noncomputable section
universe u
namespace TorsionBook.Chapter13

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

/-- `M` is τ-codivisible when it has the lifting property for every
surjection whose kernel is τ-torsionfree. -/
def IsTauCodivisible (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (α : P →ₗ[R] Q), Function.Surjective α →
    IsTauTorsionFree R E (LinearMap.ker α) →
    ∀ (β : M →ₗ[R] Q), ∃ γ : M →ₗ[R] P, α.comp γ = β

/-- A submodule of a τ-torsionfree module is τ-torsionfree. -/
theorem isTauTorsionFree_submodule {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (h : IsTauTorsionFree R E M) :
    IsTauTorsionFree R E S := by
  intro x hx
  have hxM : (x : M) ≠ 0 := by
    intro h0
    apply hx
    exact Subtype.ext h0
  obtain ⟨f, hf⟩ := h (x : M) hxM
  refine ⟨f.comp S.subtype, ?_⟩
  change f x ≠ 0
  exact hf

/-- Proposition 13.1, (1) implies (2): a τ-codivisible module is
projective with respect to every surjection whose domain is
τ-torsionfree. -/
theorem tauCodivisible_projective_of_torsionFree_domain {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hM : IsTauCodivisible R E M)
    {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (α : P →ₗ[R] Q) (hα : Function.Surjective α)
    (hP : IsTauTorsionFree R E P) :
    ∀ (β : M →ₗ[R] Q), ∃ γ : M →ₗ[R] P, α.comp γ = β := by
  intro β
  have hker : IsTauTorsionFree R E (LinearMap.ker α) :=
    isTauTorsionFree_submodule (LinearMap.ker α) hP
  exact hM α hα hker β

/-- Corollary 13.3: the quotient of a τ-codivisible module by a
τ-torsion submodule is τ-codivisible. -/
theorem tauCodivisible_quotient_of_tauTorsion {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hM : IsTauCodivisible R E M)
    (hN : IsTauTorsion R E N) :
    IsTauCodivisible R E (M ⧸ N) := by
  intro P Q _ _ _ _ α hα hK β
  obtain ⟨γ, hγ⟩ := hM α hα hK (β.comp N.mkQ)
  have hNγ : N ≤ LinearMap.ker γ := by
    intro x hx
    rw [LinearMap.mem_ker]
    by_contra hne
    have hmem : γ x ∈ LinearMap.ker α := by
      rw [LinearMap.mem_ker]
      have hx' := LinearMap.congr_fun hγ x
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hx'
      rw [hx']
      change β (N.mkQ x) = 0
      have hzero : (Submodule.Quotient.mk x : M ⧸ N) = 0 :=
        (Submodule.Quotient.mk_eq_zero (p := N)).mpr hx
      rw [Submodule.mkQ_apply, hzero, map_zero]
    let y : LinearMap.ker α := ⟨γ x, hmem⟩
    have hy : y ≠ 0 := by
      intro h0
      apply hne
      exact congrArg (fun z : LinearMap.ker α => (z : P)) h0
    obtain ⟨f, hf⟩ := hK y hy
    let g : N →ₗ[R] E :=
      f.comp (LinearMap.codRestrict (LinearMap.ker α) (γ.comp N.subtype)
        (fun z => by
          rw [LinearMap.mem_ker]
          change α (γ (z : M)) = 0
          have hz := LinearMap.congr_fun hγ z
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hz
          rw [hz]
          change β (Submodule.Quotient.mk (z : M)) = 0
          have hzero : (Submodule.Quotient.mk (z : M) : M ⧸ N) = 0 :=
            (Submodule.Quotient.mk_eq_zero (p := N)).mpr z.2
          rw [hzero, map_zero]))
    have hg0 : g = 0 := hN g
    have hgx := LinearMap.congr_fun hg0 ⟨x, hx⟩
    apply hf
    exact hgx
  let δ : (M ⧸ N) →ₗ[R] P := N.liftQ γ hNγ
  refine ⟨δ, ?_⟩
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on N z ?_
  intro m
  change α ((N.liftQ γ hNγ) (Submodule.Quotient.mk m)) =
    β (Submodule.Quotient.mk m)
  rw [Submodule.liftQ_apply]
  have hm := LinearMap.congr_fun hγ m
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hm
  exact hm

/-- Proposition 13.4: every projective module is τ-codivisible. -/
theorem isTauCodivisible_of_projective (E P : Type u)
    [AddCommGroup E] [Module R E] [AddCommGroup P] [Module R P]
    [Module.Projective R P] : IsTauCodivisible R E P := by
  intro N N' _ _ _ _ α hα hker β
  exact Module.projective_lifting_property α β hα

/-- Proposition 13.4, forward direction: a quotient of a projective module
by a τ-torsion submodule is τ-codivisible. -/
theorem tauCodivisible_quotient_of_projective (E P : Type u)
    [AddCommGroup E] [Module R E] [AddCommGroup P] [Module R P]
    [Module.Projective R P] (N : Submodule R P)
    (hN : IsTauTorsion R E N) :
    IsTauCodivisible R E (P ⧸ N) :=
  tauCodivisible_quotient_of_tauTorsion N
    (isTauCodivisible_of_projective E P) hN

end TorsionBook.Chapter13
