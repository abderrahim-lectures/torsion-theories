import Mathlib.CategoryTheory.Abelian.RightDerived

/-! # Chapter 60

The computation of a right derived functor by applying the functor to a
minimal injective resolution (Section 60.1), and the vanishing criterion
used in Propositions 60.13 and 60.19.
-/

universe u v w

noncomputable section

namespace TorsionBook.Chapter60

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type w} [Category.{v} D] [Abelian D]

/-- The computation of the right derived functor on a chosen injective
resolution. -/
def rightDerived_eq_homology
    (F : C ⥤ D) [F.Additive] {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (F.rightDerived n).obj X ≅
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) :=
  I.isoRightDerivedObj F n

/-- If the complex obtained by applying `F` to an injective resolution
of `X` is exact at `n`, then the `n`th right derived functor of `F`
vanishes at `X`. -/
theorem isZero_rightDerived_obj_of_exactAt
    (F : C ⥤ D) [F.Additive] {X : C} (I : InjectiveResolution X) (n : ℕ)
    (h : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).ExactAt n) :
    IsZero ((F.rightDerived n).obj X) := by
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F n)
  change IsZero (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact h

end TorsionBook.Chapter60

end
