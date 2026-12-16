import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 23 of the torsion-theories rewrite: the torsion radical
functor.  We fix an injective module `E` and use the torsion theory it
defines, as in Chapter 1. -/

noncomputable section

namespace TorsionBook.Chapter23

universe u

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion when every linear map from `M` to `E` is
zero. -/
def IsTorsion (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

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
    [AddCommGroup M] [Module R M] (h : IsTorsion R E M) (N : Submodule R M) :
    IsTorsion R E (M ⧸ N) := by
  intro f
  have hcomp : f.comp N.mkQ = 0 := h (f.comp N.mkQ)
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := N.mkQ_surjective x
  have hm : (f.comp N.mkQ) m = 0 := LinearMap.congr_fun hcomp m
  rw [LinearMap.comp_apply] at hm
  exact hm

/-- The supremum of a family of τ-torsion submodules is τ-torsion. -/
theorem isTorsion_sSup
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E)
    {ι : Type u} (N : ι → Submodule R M)
    (hN : ∀ i, IsTorsion R E (N i)) :
    IsTorsion R E ↥(sSup (Set.range N : Set (Submodule R M))) := by
  let S : Submodule R M := sSup (Set.range N : Set (Submodule R M))
  change IsTorsion R E S
  intro f
  obtain ⟨g, hg⟩ := hE.out S.subtype S.subtype_injective f
  have hker : S ≤ LinearMap.ker g := by
    apply sSup_le
    rintro _ ⟨i, rfl⟩
    intro x hx
    have hzero : (g.comp (N i).subtype) = 0 :=
      hN i (g.comp (N i).subtype)
    have hx' : (g.comp (N i).subtype) ⟨x, hx⟩ = 0 :=
      LinearMap.congr_fun hzero ⟨x, hx⟩
    simpa [LinearMap.comp_apply] using hx'
  apply LinearMap.ext
  intro x
  have hxsub : (x : M) ∈ S := x.property
  have hxker : (x : M) ∈ LinearMap.ker g := hker hxsub
  have hgx : g x = 0 := hxker
  rw [← hg x]
  exact hgx

/-- The τ-torsion radical `T_τ(M)`, defined as the sum of all τ-torsion
submodules of `M`. -/
def torsionPart (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {N : Submodule R M | IsTorsion R E N}

/-- The sum of all τ-torsion submodules of `M` is itself τ-torsion. -/
theorem isTorsion_torsionPart
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] (hE : Module.Injective R E) :
    IsTorsion R E ↥(torsionPart R E M) := by
  let ι := {N : Submodule R M // IsTorsion R E N}
  let F : ι → Submodule R M := fun i => i.1
  have hrange : Set.range F = {N : Submodule R M | IsTorsion R E N} := by
    ext N
    constructor
    · rintro ⟨i, rfl⟩
      exact i.2
    · intro hN
      exact ⟨⟨N, hN⟩, rfl⟩
  have hsup : (sSup (Set.range F : Set (Submodule R M))) = torsionPart R E M := by
    unfold torsionPart
    rw [hrange]
  rw [← hsup]
  exact isTorsion_sSup hE F (fun i => i.2)

/-- Every τ-torsion submodule is contained in `T_τ(M)`. -/
theorem le_torsionPart
    {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hN : IsTorsion R E N) : N ≤ torsionPart R E M := by
  unfold torsionPart
  exact le_sSup hN

end TorsionBook.Chapter23
