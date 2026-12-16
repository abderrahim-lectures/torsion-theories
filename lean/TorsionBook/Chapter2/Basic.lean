import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 2 of the torsion-theories rewrite: the specialization order
on torsion theories and the meet of two theories. -/

noncomputable section

namespace TorsionBook.Chapter2

universe u

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion for the torsion theory of an injective module
`E` when every `R`-linear map from `M` to `E` is zero. -/
def IsTorsion (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- The torsion theory of `E` is a specialization of the torsion theory of
`F` when every `E`-torsion module is `F`-torsion. -/
def Specializes (R : Type u) [Ring R] (E : Type u)
    [AddCommGroup E] [Module R E]
    (F : Type u) [AddCommGroup F] [Module R F] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    IsTorsion R E M → IsTorsion R F M

/-- Specialization is reflexive. -/
theorem specializes_refl (E : Type u) [AddCommGroup E] [Module R E] :
    Specializes R E E := by
  intro M _ _ h
  exact h

/-- Specialization is transitive. -/
theorem specializes_trans
    {E F G : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (hEF : Specializes R E F) (hFG : Specializes R F G) :
    Specializes R E G := by
  intro M _ _ h
  exact hFG M (hEF M h)

/-- The product `E × F` defines the meet of the torsion theories of `E`
and `F`: a module is `(E × F)`-torsion if and only if it is both
`E`-torsion and `F`-torsion (binary meet of two torsion theories). -/
theorem isTorsion_prod_iff
    {E F M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] :
    IsTorsion R (E × F) M ↔ IsTorsion R E M ∧ IsTorsion R F M := by
  constructor
  · intro h
    constructor
    · intro f
      have hpair : (f.prod (0 : M →ₗ[R] F)) = 0 :=
        h (f.prod (0 : M →ₗ[R] F))
      apply LinearMap.ext
      intro m
      have hm : (f.prod (0 : M →ₗ[R] F)) m = 0 :=
        LinearMap.congr_fun hpair m
      have h1 : ((f.prod (0 : M →ₗ[R] F)) m).1 = (0 : E × F).1 :=
        congrArg Prod.fst hm
      exact h1
    · intro g
      have hpair : ((0 : M →ₗ[R] E).prod g) = 0 :=
        h ((0 : M →ₗ[R] E).prod g)
      apply LinearMap.ext
      intro m
      have hm : ((0 : M →ₗ[R] E).prod g) m = 0 :=
        LinearMap.congr_fun hpair m
      have h2 : (((0 : M →ₗ[R] E).prod g) m).2 = (0 : E × F).2 :=
        congrArg Prod.snd hm
      exact h2
  · intro h g
    obtain ⟨hE, hF⟩ := h
    apply LinearMap.ext
    intro m
    have h1 : (LinearMap.fst R E F) (g m) = 0 :=
      LinearMap.congr_fun (hE ((LinearMap.fst R E F).comp g)) m
    have h2 : (LinearMap.snd R E F) (g m) = 0 :=
      LinearMap.congr_fun (hF ((LinearMap.snd R E F).comp g)) m
    rw [LinearMap.fst_apply] at h1
    rw [LinearMap.snd_apply] at h2
    exact Prod.ext h1 h2

end TorsionBook.Chapter2
