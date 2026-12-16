import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Chapter 61

Two module lemmas used in the construction of the Cousin complex and in
the proof of Proposition 61.3: the cokernel of a composition with a
surjection, and the embedding of a cyclic quotient through a nonzero
element.
-/

universe u v

namespace TorsionBook.Chapter61

variable {R : Type u} [Ring R]

/-- A homomorphism composed with a surjection has the same range. -/
theorem range_comp_eq_of_surjective {A B C : Type v} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (q : A →ₗ[R] B) (hq : Function.Surjective q) (f : B →ₗ[R] C) :
    LinearMap.range (f.comp q) = LinearMap.range f := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨q a, rfl⟩
  · rintro ⟨b, rfl⟩
    rcases hq b with ⟨a, rfl⟩
    exact ⟨a, rfl⟩

/-- A nonzero element of a module gives an injective linear map from a
cyclic quotient `R ⧸ (0:y)` into the module. -/
theorem exists_injective_cyclic_quotient {M : Type v} [AddCommGroup M]
    [Module R M] (y : M) (hy : y ≠ 0) :
    ∃ I : Submodule R R, I ≠ ⊤ ∧ ∃ f : (R ⧸ I) →ₗ[R] M,
      Function.Injective f ∧ f (Submodule.Quotient.mk 1) = y := by
  let g : R →ₗ[R] M :=
    { toFun := fun r => r • y
      map_add' := fun r s => add_smul r s y
      map_smul' := fun r s => by
        change ((r * s) • y) = r • (s • y)
        rw [mul_smul] }
  let I : Submodule R R := LinearMap.ker g
  have hI : I ≤ LinearMap.ker g := le_rfl
  let f : (R ⧸ I) →ₗ[R] M := Submodule.liftQ I g hI
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot I g hI le_rfl
  have hIne : I ≠ ⊤ := by
    intro htop
    have hmem : (1 : R) ∈ LinearMap.ker g := by
      change (1 : R) ∈ I
      rw [htop]
      exact Submodule.mem_top
    have hzero : g 1 = 0 := hmem
    rw [show g 1 = y by simp [g]] at hzero
    exact hy hzero
  refine ⟨I, hIne, f, hf_inj, ?_⟩
  change g 1 = y
  simp [g]

end TorsionBook.Chapter61
