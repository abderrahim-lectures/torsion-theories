import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 3 of the torsion-theories rewrite: the maximal torsion
submodule `T_τ(M)`. -/

noncomputable section

namespace TorsionBook.Chapter3

universe u

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion for the torsion theory of an injective module
`E` when every `R`-linear map from `M` to `E` is zero. -/
def IsTorsion (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- The τ-torsion submodule `T_τ(M)`: the intersection of the kernels of
all `R`-linear maps from `M` to `E` (the maximal torsion submodule). -/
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

/-- Every τ-torsion submodule of `M` lies in `T_τ(M)`. -/
theorem le_torsionPart_of_isTorsion
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hN : IsTorsion R E N) : N ≤ torsionPart R E M := by
  intro x hx
  rw [mem_torsionPart]
  intro f
  have hres : f.comp N.subtype = 0 := hN (f.comp N.subtype)
  have hx' : (f.comp N.subtype) ⟨x, hx⟩ = 0 :=
    LinearMap.congr_fun hres ⟨x, hx⟩
  rw [LinearMap.comp_apply] at hx'
  change f x = 0 at hx'
  exact hx'

/-- `T_τ(M)` is itself τ-torsion when `E` is injective. -/
theorem isTorsion_torsionPart
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E) :
    IsTorsion R E (torsionPart R E M) := by
  intro f
  obtain ⟨g, hg⟩ := hE.out (torsionPart R E M).subtype
    (torsionPart R E M).subtype_injective f
  apply LinearMap.ext
  intro x
  have hx : g ↑x = f x := hg x
  have hmem : (x : M) ∈ torsionPart R E M := x.2
  rw [mem_torsionPart] at hmem
  have hzero : g (x : M) = 0 := hmem g
  rw [← hx]
  exact hzero

/-- `M` is τ-torsion if and only if `T_τ(M) = M`. -/
theorem torsionPart_eq_top_iff
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] :
    torsionPart R E M = ⊤ ↔ IsTorsion R E M := by
  constructor
  · intro htop f
    apply LinearMap.ext
    intro x
    have hx : x ∈ torsionPart R E M := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_torsionPart] at hx
    exact hx f
  · intro h
    apply eq_top_iff.mpr
    intro x _
    rw [mem_torsionPart]
    intro f
    exact LinearMap.congr_fun (h f) x

/-- A homomorphism maps the torsion submodule into the torsion submodule:
`T_τ(M) f ⊆ T_τ(N)`. -/
theorem map_torsionPart_le
    {E M N : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (torsionPart R E M).map f ≤ torsionPart R E N := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  rw [mem_torsionPart] at hx ⊢
  intro g
  have hgf : (g.comp f) x = 0 := hx (g.comp f)
  rw [LinearMap.comp_apply] at hgf
  exact hgf

/-- For a submodule `N` of `M`, `T_τ(N) = T_τ(M) ∩ N`
(intersection with the ambient torsion submodule). -/
theorem torsionPart_submodule_eq_comap
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E)
    (N : Submodule R M) :
    torsionPart R E N = (torsionPart R E M).comap N.subtype := by
  apply Submodule.ext
  intro x
  rw [Submodule.mem_comap, mem_torsionPart, mem_torsionPart]
  constructor
  · intro hf g
    exact hf (g.comp N.subtype)
  · intro hg f
    obtain ⟨g, hg'⟩ := hE.out N.subtype N.subtype_injective f
    have hzero : g ↑x = 0 := hg g
    rw [← hg' x]
    exact hzero

end TorsionBook.Chapter3
