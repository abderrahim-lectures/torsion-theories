import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 1 of the torsion-theories rewrite: torsion modules and their
closure properties. -/
noncomputable section

namespace TorsionBook.Chapter1

universe u

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion for the torsion theory of an injective module
`E` when every `R`-linear map from `M` to `E` is zero. -/
def IsTorsion (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- A module `N` is τ-torsionfree when it embeds in a direct product of
copies of `E`. -/
def IsTorsionFree (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∃ (ι : Type u) (f : N →ₗ[R] (ι → E)), Function.Injective f

/-- A submodule of a τ-torsion module is τ-torsion. -/
theorem isTorsion_submodule
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E)
    (h : IsTorsion R E M) (N : Submodule R M) :
    IsTorsion R E N := by
  intro f
  obtain ⟨g, hg⟩ := hE.out N.subtype N.subtype_injective f
  have hg0 : g = 0 := h g
  apply LinearMap.ext
  intro x
  rw [← hg x, hg0]
  rfl

/-- A homomorphic image of a τ-torsion module is τ-torsion. -/
theorem isTorsion_quotient
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M]
    (h : IsTorsion R E M) (N : Submodule R M) :
    IsTorsion R E (M ⧸ N) := by
  intro f
  have hcomp : f.comp N.mkQ = 0 := h (f.comp N.mkQ)
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := N.mkQ_surjective x
  have hm : (f.comp N.mkQ) m = 0 := LinearMap.congr_fun hcomp m
  rw [LinearMap.comp_apply] at hm
  exact hm

/-- An extension of two τ-torsion modules is τ-torsion. -/
theorem isTorsion_extension
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hN : IsTorsion R E N) (hQ : IsTorsion R E (M ⧸ N)) :
    IsTorsion R E M := by
  intro f
  have hzeroN : N ≤ f.ker := by
    intro x hx
    have hres : f.comp N.subtype = 0 := hN (f.comp N.subtype)
    have hx' : (f.comp N.subtype) ⟨x, hx⟩ = 0 :=
      LinearMap.congr_fun hres ⟨x, hx⟩
    rw [LinearMap.comp_apply] at hx'
    exact hx'
  let g : M ⧸ N →ₗ[R] E := N.liftQ f hzeroN
  have hg0 : g = 0 := hQ g
  apply LinearMap.ext
  intro x
  have hx : g (N.mkQ x) = 0 := LinearMap.congr_fun hg0 (N.mkQ x)
  change (N.liftQ f hzeroN) (N.mkQ x) = 0 at hx
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply] at hx
  exact hx

/-- Every τ-torsionfree module receives only the zero map from a
τ-torsion module (the Hom characterization of torsion modules). -/
theorem forall_torsionFree_hom_eq_zero
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M]
    (h : IsTorsion R E M) :
    ∀ (N : Type u) [AddCommGroup N] [Module R N],
      IsTorsionFree R E N → ∀ f : M →ₗ[R] N, f = 0 := by
  intro N _ _ hN f
  obtain ⟨ι, e, he⟩ := hN
  have hcoord : ∀ i : ι,
      (LinearMap.proj (R := R) (φ := fun _ : ι => E) i).comp
        (e.comp f) = 0 := by
    intro i
    exact h ((LinearMap.proj (R := R) (φ := fun _ : ι => E) i).comp
      (e.comp f))
  have hef : e.comp f = 0 := by
    apply LinearMap.ext
    intro m
    funext i
    exact LinearMap.congr_fun (hcoord i) m
  apply LinearMap.ext
  intro m
  have h0 : e (f m) = 0 := LinearMap.congr_fun hef m
  have heq : e (f m) = e 0 := by
    rw [h0, map_zero]
  exact he heq

/-- `E` is τ-torsionfree for its own torsion theory. -/
theorem isTorsionFree_self
    {E : Type u} [AddCommGroup E] [Module R E] :
    IsTorsionFree R E E := by
  refine ⟨ULift.{u} Unit,
    LinearMap.pi (fun _ : ULift.{u} Unit => LinearMap.id), ?_⟩
  intro x y hxy
  have hx := congrFun hxy (ULift.up ())
  rw [LinearMap.pi_apply, LinearMap.pi_apply,
    LinearMap.id_apply, LinearMap.id_apply] at hx
  exact hx

/-- If every τ-torsionfree module receives only the zero map from `M`,
then `M` is τ-torsion (converse of the Hom characterization). -/
theorem isTorsion_of_forall_torsionFree_hom
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M]
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      IsTorsionFree R E N → ∀ f : M →ₗ[R] N, f = 0) :
    IsTorsion R E M := by
  intro f
  exact h E isTorsionFree_self f

/-- No nonzero module is both τ-torsion and τ-torsionfree. -/
theorem eq_zero_of_isTorsion_of_isTorsionFree
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M]
    (hT : IsTorsion R E M) (hF : IsTorsionFree R E M) :
    ∀ m : M, m = 0 := by
  intro m
  obtain ⟨ι, e, he⟩ := hF
  have hcoord : ∀ i : ι,
      (LinearMap.proj (R := R) (φ := fun _ : ι => E) i).comp e = 0 := by
    intro i
    exact hT _
  have he0 : e = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    exact LinearMap.congr_fun (hcoord i) x
  have hx : e m = 0 := LinearMap.congr_fun he0 m
  have heq : e m = e 0 := by
    rw [hx, map_zero]
  exact he heq

end TorsionBook.Chapter1
