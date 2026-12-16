import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Torsion Theories — Chapter 27, Lean companion

This file contains formalized definitions and lemmas for Chapter 27.
Each declaration matches a Lean tag tag in the LaTeX chapter.
-/


namespace TorsionBook.Chapter27

open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R]
variable (S : Type v) [CommRing S] [Algebra R S]

def prelocalizationMap (M : Type*) [AddCommMonoid M] [Module R M] :
    M →ₗ[R] S ⊗[R] M :=
  (TensorProduct.mk R S M) 1

theorem prelocalizationMap_tmul (M : Type*) [AddCommMonoid M] [Module R M]
    (m : M) : prelocalizationMap S M m = (1 : S) ⊗ₜ[R] m := rfl

def prelocalizationR_equiv : S ⊗[R] R ≃ₗ[S] S :=
  TensorProduct.AlgebraTensorModule.rid R S S

def prelocalizationProd (M N : Type*) [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] :
    S ⊗[R] (M × N) ≃ₗ[S] (S ⊗[R] M) × (S ⊗[R] N) :=
  TensorProduct.prodRight R S S M N

theorem prelocalization_projective (P : Type*) [AddCommMonoid P] [Module R P]
    [Module.Projective R P] : Module.Projective S (S ⊗[R] P) :=
  inferInstance

end TorsionBook.Chapter27
