import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Torsion Theories — Chapter 28, Lean companion

This file contains formalized definitions and lemmas for Chapter 28.
Each declaration matches a Lean tag tag in the LaTeX chapter.
-/


namespace TorsionBook.Chapter28

universe u

structure TorsionClass (R : Type u) [Ring R] where
  isTorsion : ∀ {M : Type u} [AddCommGroup M] [Module R M], Prop

variable {R : Type u} [Ring R] (τ : TorsionClass R)

def IsTorsion (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  τ.isTorsion (M := M)

def IsCotorsionFree (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module R N],
    IsTorsion τ N → ∀ f : M →ₗ[R] N, f = 0

def IsTorsionProjective (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∀ {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (g : N →ₗ[R] B),
    Function.Surjective f → IsTorsion τ (LinearMap.ker f) →
      ∃ h : N →ₗ[R] A, f.comp h = g

theorem lift_unique
    {N A B : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (g : N →ₗ[R] B)
    (hcot : IsCotorsionFree τ N) (hker : IsTorsion τ (LinearMap.ker f))
    (h₁ h₂ : N →ₗ[R] A) (h₁f : f.comp h₁ = g) (h₂f : f.comp h₂ = g) :
    h₁ = h₂ := by
  let d : N →ₗ[R] A := h₁ - h₂
  have hfd : f.comp d = 0 := by
    rw [LinearMap.comp_sub, h₁f, h₂f, sub_self]
  have hdker : ∀ x : N, d x ∈ LinearMap.ker f := by
    intro x
    change f (d x) = 0
    have := congrFun (congrArg DFunLike.coe hfd) x
    simpa using this
  let d' : N →ₗ[R] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) d hdker
  have hd' : d' = 0 := hcot hker d'
  have hd : d = 0 := by
    ext x
    have hx : (d' : N → LinearMap.ker f) x = 0 := by
      simpa using DFunLike.congr_fun hd' x
    have hv := congrArg (fun z : LinearMap.ker f => (z : A)) hx
    simpa [d'] using hv
  exact sub_eq_zero.mp hd

theorem colocalization_lift_unique
    {N N' M M' : Type u}
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (α : N →ₗ[R] M) (α' : N' →ₗ[R] M') (β : M →ₗ[R] M')
    (C : Submodule R M') (hC : LinearMap.range α' = C)
    (hproj : IsTorsionProjective τ N) (hcot : IsCotorsionFree τ N)
    (hker : IsTorsion τ (LinearMap.ker α'))
    (himage : LinearMap.range (β.comp α) ≤ C) :
    ∃! β' : N →ₗ[R] N', α'.comp β' = β.comp α := by
  let α'C : N' →ₗ[R] C :=
    LinearMap.codRestrict C α' (fun x => by
      rw [← hC]
      exact LinearMap.mem_range_self α' x)
  let gC : N →ₗ[R] C :=
    LinearMap.codRestrict C (β.comp α) (fun x => himage ⟨x, rfl⟩)
  have hsurj : Function.Surjective α'C := by
    intro c
    have hc : (c : M') ∈ LinearMap.range α' := by
      rw [hC]
      exact c.2
    obtain ⟨x, hx⟩ := hc
    exact ⟨x, Subtype.ext hx⟩
  have hkerC : IsTorsion τ (LinearMap.ker α'C) := by
    have heq : LinearMap.ker α'C = LinearMap.ker α' := by
      ext x
      simp [α'C, LinearMap.mem_ker]
    rwa [heq]
  obtain ⟨h, hh⟩ := hproj α'C gC hsurj hkerC
  have hcomp : α'.comp h = β.comp α := by
    ext x
    have hx : (α'C.comp h) x = gC x := DFunLike.congr_fun hh x
    have hv := congrArg (fun z : C => (z : M')) hx
    simpa [α'C, gC] using hv
  refine ⟨h, hcomp, ?_⟩
  intro β' hβ'
  exact lift_unique τ α' (β.comp α) hcot hker β' h hβ' hcomp

end TorsionBook.Chapter28
