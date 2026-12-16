import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Torsion Theories — Chapter 26, Lean companion

This file contains formalized definitions and lemmas for Chapter 26.
Each declaration matches a Lean tag tag in the LaTeX chapter.
-/


namespace TorsionBook.Chapter26

universe u v

structure TorsionRadicalData (R : Type u) [Ring R] where
  T : ∀ (M : Type v) [AddCommGroup M] [Module R M], Submodule R M
  map_le : ∀ {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N),
    Submodule.map f (T M) ≤ T N
  left_exact : ∀ {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M),
    Submodule.map N.subtype (T N) = N ⊓ T M
  idem : ∀ {M : Type v} [AddCommGroup M] [Module R M],
    T (M ⧸ T M) = ⊥

variable {R : Type u} [Ring R] (D : TorsionRadicalData.{u, v} R)

def IsTorsion (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  D.T M = ⊤

def IsTorsionFree (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  D.T M = ⊥

theorem isTorsion_of_le {M : Type v} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (h : IsTorsion D M) : IsTorsion D N := by
  change D.T N = ⊤
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective N)
  change Submodule.map N.subtype (D.T N) = Submodule.map N.subtype ⊤
  rw [D.left_exact N, h, inf_top_eq, Submodule.map_subtype_top]

theorem isTorsionFree_of_le {M : Type v} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (h : IsTorsionFree D M) : IsTorsionFree D N := by
  change D.T N = ⊥
  have h1 : Submodule.map N.subtype (D.T N) = (⊥ : Submodule R M) := by
    rw [D.left_exact N, h, inf_bot_eq]
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : (x : M) ∈ Submodule.map N.subtype (D.T N) := ⟨x, hx, rfl⟩
  rw [h1] at hmem
  have hx0 : (x : M) = 0 := (Submodule.mem_bot R).mp hmem
  exact Subtype.ext hx0

theorem isTorsion_quotient {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (h : IsTorsion D M) : IsTorsion D (M ⧸ N) := by
  change D.T (M ⧸ N) = ⊤
  have hmap := D.map_le (Submodule.mkQ N)
  rw [h, Submodule.map_top, Submodule.range_mkQ N] at hmap
  exact top_le_iff.mp hmap

theorem quotient_torsionFree (M : Type v) [AddCommGroup M] [Module R M] :
    IsTorsionFree D (M ⧸ D.T M) :=
  D.idem

theorem torsion_le_ker {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : IsTorsionFree D N) : D.T M ≤ LinearMap.ker f := by
  have hmap := D.map_le f
  rw [show D.T N = ⊥ from hf] at hmap
  intro x hx
  have hmem : f x ∈ Submodule.map f (D.T M) := ⟨x, hx, rfl⟩
  have h0 : f x = 0 := by
    have : f x ∈ (⊥ : Submodule R N) := hmap hmem
    exact (Submodule.mem_bot R).mp this
  exact h0

end TorsionBook.Chapter26
