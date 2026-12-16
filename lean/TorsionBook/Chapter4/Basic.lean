import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 4 of the torsion-theories rewrite: τ-dense submodules and
the left ideal `(N : m)`. -/

noncomputable section

namespace TorsionBook.Chapter4

universe u

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion for the torsion theory of an injective module
`E` when every `R`-linear map from `M` to `E` is zero. -/
def IsTorsion (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- A submodule `N` of `M` is τ-dense in `M` when `M / N` is τ-torsion. -/
def IsDense (R : Type u) [Ring R] (E : Type u) [AddCommGroup E]
    [Module R E] {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  IsTorsion R E (M ⧸ N)

/-- A module isomorphic to a τ-torsion module is τ-torsion. -/
theorem isTorsion_of_linearEquiv
    {E A B : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : IsTorsion R E A) (e : A ≃ₗ[R] B) :
    IsTorsion R E B := by
  intro g
  have hcomp : g.comp e.toLinearMap = 0 := hA (g.comp e.toLinearMap)
  apply LinearMap.ext
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  have ha : (g.comp e.toLinearMap) a = 0 :=
    LinearMap.congr_fun hcomp a
  rw [LinearMap.comp_apply] at ha
  exact ha

/-- A submodule of a τ-torsion module is τ-torsion. -/
theorem isTorsion_of_injective
    {E C D : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (hE : Module.Injective R E) (hD : IsTorsion R E D)
    (f : C →ₗ[R] D) (hf : Function.Injective f) :
    IsTorsion R E C := by
  intro g
  obtain ⟨h, hh⟩ := hE.out f hf g
  have h0 : h = 0 := hD h
  apply LinearMap.ext
  intro c
  have hc : h (f c) = g c := hh c
  rw [← hc, h0]
  rfl

/-- A homomorphic image of a τ-torsion module is τ-torsion. -/
theorem isTorsion_of_surjective
    {E A B : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (h : IsTorsion R E A) (f : A →ₗ[R] B)
    (hf : Function.Surjective f) : IsTorsion R E B := by
  intro g
  have hcomp : g.comp f = 0 := h (g.comp f)
  apply LinearMap.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  have ha : (g.comp f) a = 0 := LinearMap.congr_fun hcomp a
  rw [LinearMap.comp_apply] at ha
  exact ha

/-- If `N ⊆ N'` and `N` is τ-dense in `M`, then `N'` is τ-dense in `M`
(monotonicity of dense submodules). -/
theorem isDense_of_le
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] {N N' : Submodule R M}
    (hNN' : N ≤ N') (hN : IsDense R E N) :
    IsDense R E N' := by
  let q : M ⧸ N →ₗ[R] M ⧸ N' := N.liftQ N'.mkQ (by
    intro x hx
    rw [LinearMap.mem_ker, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hNN' hx)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨m, rfl⟩ := N'.mkQ_surjective y
    refine ⟨N.mkQ m, ?_⟩
    change (N.liftQ N'.mkQ _) (N.mkQ m) = N'.mkQ m
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Submodule.mkQ_apply]
  exact isTorsion_of_surjective hN q hq

/-- A finite product of τ-torsion modules is τ-torsion. -/
theorem isTorsion_prod
    {E A B : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : IsTorsion R E A) (hB : IsTorsion R E B) :
    IsTorsion R E (A × B) := by
  intro g
  apply LinearMap.ext
  intro x
  have h1 : g (x.1, 0) = 0 := by
    have h := LinearMap.congr_fun (hA (g.comp (LinearMap.inl R A B))) x.1
    rw [LinearMap.comp_apply, LinearMap.inl_apply] at h
    exact h
  have h2 : g (0, x.2) = 0 := by
    have h := LinearMap.congr_fun (hB (g.comp (LinearMap.inr R A B))) x.2
    rw [LinearMap.comp_apply, LinearMap.inr_apply] at h
    exact h
  have hsplit : x = (x.1, 0) + (0, x.2) := by
    rcases x with ⟨a, b⟩
    rw [Prod.mk_add_mk, add_zero, zero_add]
  change g x = 0
  rw [hsplit, map_add, h1, h2, add_zero]

/-- The intersection of two τ-dense submodules is τ-dense
(intersection of two dense submodules). -/
theorem isDense_inf
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E)
    {N N' : Submodule R M}
    (hN : IsDense R E N) (hN' : IsDense R E N') :
    IsDense R E (N ⊓ N') := by
  let f : M →ₗ[R] (M ⧸ N) × (M ⧸ N') :=
    (LinearMap.prod N.mkQ N'.mkQ)
  have hker : f.ker = N ⊓ N' := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · intro hx
      have hp : (N.mkQ x, N'.mkQ x) = (0, 0) := hx
      have h1 : N.mkQ x = 0 := congrArg Prod.fst hp
      have h2 : N'.mkQ x = 0 := congrArg Prod.snd hp
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
      exact ⟨h1, h2⟩
    · intro hx
      obtain ⟨h1, h2⟩ := hx
      have h1' : N.mkQ x = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact h1
      have h2' : N'.mkQ x = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact h2
      exact Prod.ext h1' h2'
  have hprod : IsTorsion R E ((M ⧸ N) × (M ⧸ N')) :=
    isTorsion_prod hN hN'
  have hrange : IsTorsion R E (LinearMap.range f) :=
    isTorsion_of_injective hE hprod (LinearMap.range f).subtype
      (Submodule.subtype_injective (LinearMap.range f))
  have hquot : IsTorsion R E (M ⧸ f.ker) :=
    isTorsion_of_linearEquiv hrange (f.quotKerEquivRange).symm
  rw [hker] at hquot
  exact hquot

/-- The left ideal `(N : m) = {r ∈ R | r m ∈ N}` as a submodule of `R`. -/
def colonSubmodule (R : Type u) [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] (N : Submodule R M) (m : M) : Submodule R R :=
  LinearMap.ker ((N.mkQ).comp (LinearMap.toSpanSingleton R M m))

/-- If `N` is τ-dense in `M`, then `(N : m)` is a τ-dense left ideal of `R`
for every `m ∈ M` (the colon ideal of a dense submodule). -/
theorem isDense_colon
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E)
    (N : Submodule R M) (m : M) (hN : IsDense R E N) :
    IsDense R E (colonSubmodule R N m) := by
  let f : R →ₗ[R] M ⧸ N :=
    (N.mkQ).comp (LinearMap.toSpanSingleton R M m)
  have hrange : IsTorsion R E (LinearMap.range f) :=
    isTorsion_of_injective hE hN (LinearMap.range f).subtype
      (Submodule.subtype_injective (LinearMap.range f))
  have hquot : IsTorsion R E (R ⧸ f.ker) :=
    isTorsion_of_linearEquiv hrange (f.quotKerEquivRange).symm
  exact hquot

end TorsionBook.Chapter4
