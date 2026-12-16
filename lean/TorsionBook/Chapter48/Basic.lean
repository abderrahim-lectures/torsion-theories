import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Torsion Theories — Chapter 48, Lean companion

This file records the commutative-ring form of Golan's characterization of a
ring epimorphism by the multiplication map on a tensor product (Proposition
48.1), and the resulting tensor-product identification of Proposition 48.1(4).
-/

noncomputable section

namespace TorsionBook.Chapter48

open CategoryTheory TensorProduct

universe u

/-- Proposition 48.1, (1) ↔ (5), for a commutative algebra `R → S`: the
algebra map is an epimorphism in the category of rings if and only if
`1 ⊗ s = s ⊗ 1` in `S ⊗[R] S` for every `s ∈ S`. -/
theorem epi_iff_one_tmul_eq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    Epi (CommRingCat.ofHom (algebraMap R S)) ↔
      ∀ s : S, (1 : S) ⊗ₜ[R] s = s ⊗ₜ[R] (1 : S) := by
  rw [CommRingCat.epi_iff_epi]
  exact Algebra.isEpi_iff_forall_one_tmul_eq R S

/-- If `R → S` is a commutative ring epimorphism, then the multiplication
map `S ⊗[R] M → M` is an isomorphism for every `S`-module `M`. This is the
conclusion of Proposition 48.1(4). -/
def tensorLid {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsEpi R S] (M : Type u) [AddCommMonoid M] [Module R M] [Module S M]
    [IsScalarTower R S M] : S ⊗[R] M ≃ₗ[S] M :=
  TensorProduct.lid' R S M

/-- The isomorphism `tensorLid` sends a pure tensor `s ⊗ m` to `s • m`. -/
theorem tensorLid_tmul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsEpi R S] (M : Type u) [AddCommMonoid M] [Module R M] [Module S M]
    [IsScalarTower R S M] (s : S) (m : M) :
    tensorLid (R := R) (S := S) M (s ⊗ₜ[R] m) = s • m :=
  rfl

end TorsionBook.Chapter48
