import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 5 of the torsion-theories rewrite: tau-torsionfree modules,
faithful torsion theories and the torsion submodule. -/

noncomputable section

namespace TorsionBook.Chapter5

universe u

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion for the torsion theory of an injective module
`E` when every `R`-linear map from `M` to `E` is zero. -/
def IsTorsion (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- A module `N` is τ-torsionfree when it embeds in a direct product of
copies of `E`. -/
def IsTorsionFree (R : Type u) [Ring R] (E : Type u) [AddCommGroup E]
    [Module R E] (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∃ (ι : Type u) (f : N →ₗ[R] (ι → E)), Function.Injective f

/-- A module `M` is faithful when the action of `R` on `M` has zero
annihilator. -/
def IsFaithful (R : Type u) [Ring R] (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ r : R, (∀ m : M, r • m = 0) → r = 0

/-- The torsion submodule `T_τ(M)`: the intersection of the kernels of
all `R`-linear maps from `M` to `E`. -/
def torsionPart (R : Type u) [Ring R] (E : Type u) [AddCommGroup E]
    [Module R E] (M : Type u) [AddCommGroup M] [Module R M] :
    Submodule R M :=
  ⨅ (f : M →ₗ[R] E), LinearMap.ker f

/-- An element of `M` lies in `T_τ(M)` exactly when every map `M → E`
kills it. -/
theorem mem_torsionPart
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] {m : M} :
    m ∈ torsionPart R E M ↔ ∀ f : M →ₗ[R] E, f m = 0 := by
  rw [torsionPart, Submodule.mem_iInf]
  constructor
  · intro h f
    exact LinearMap.mem_ker.mp (h f)
  · intro h f
    exact LinearMap.mem_ker.mpr (h f)

/-- The whole ring `R` is τ-torsionfree if and only if the member `E` of
the torsion theory is a faithful module. -/
theorem isFaithful_iff_torsionFree
    {E : Type u} [AddCommGroup E] [Module R E] :
    IsFaithful R E ↔ IsTorsionFree R E R := by
  constructor
  · intro hf
    let phi : R →ₗ[R] (E → E) :=
      LinearMap.pi (fun x : E => LinearMap.toSpanSingleton R E x)
    refine ⟨E, phi, ?_⟩
    intro a b hab
    have hzero : phi (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have hkill : ∀ x : E, (a - b) • x = 0 := by
      intro x
      have hx := congrFun hzero x
      rw [LinearMap.pi_apply, LinearMap.toSpanSingleton_apply] at hx
      rw [hx]
      rfl
    have hsub : a - b = 0 := hf (a - b) hkill
    exact sub_eq_zero.mp hsub
  · intro hF
    obtain ⟨ι, e, he⟩ := hF
    intro r hr
    have her : e r = r • e 1 := by
      have h := map_smul e r (1 : R)
      rwa [smul_eq_mul, mul_one] at h
    have hzero : e r = 0 := by
      rw [her]
      funext i
      exact hr ((e 1) i)
    have heq : e r = e 0 := by
      rw [hzero, map_zero]
    exact he heq

/-- A τ-torsionfree module has zero torsion submodule
(a torsionfree module has zero torsion submodule). -/
theorem torsionPart_eq_bot_of_isTorsionFree
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M]
    (hF : IsTorsionFree R E M) :
    torsionPart R E M = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro m hm
  obtain ⟨ι, e, he⟩ := hF
  have hx : ∀ i : ι, (e m) i = 0 := by
    intro i
    have hm' := (mem_torsionPart.mp hm)
      ((LinearMap.proj (R := R) (φ := fun _ : ι => E) i).comp e)
    exact hm'
  have he0 : e m = 0 := by
    funext i
    exact hx i
  have hm0 : e m = e 0 := by
    rw [he0, map_zero]
  exact he hm0

end TorsionBook.Chapter5
