import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Module.Basic

/-!
# Torsion Theories — Chapter 50, Lean companion

This file records the trivial extension ring from Golan's Example 50.2. For a
commutative ring `R` and an `R`-module `M`, the trivial extension has
multiplication `(r, m)(r', m') = (r r', r m' + r' m)`, and its square-zero
ideal has square zero.
-/

open MulOpposite TrivSqZeroExt

universe u v

namespace TorsionBook.Chapter50

/-- A ring homomorphism from the opposite ring `Rᵐᵒᵖ` to `R`, when `R` is
commutative. -/
def unopRingHom (R : Type u) [CommRing R] : Rᵐᵒᵖ →+* R where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_mul' := fun x y => by rw [MulOpposite.unop_mul, mul_comm]
  map_zero' := rfl
  map_add' := fun x y => rfl

/-- A commutative ring acts on a module from the right as it acts from the
left. -/
instance moduleOpposite (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] : Module Rᵐᵒᵖ M :=
  Module.compHom M (unopRingHom R)

/-- The left and right actions of a commutative ring on a module agree. -/
instance isCentralScalar (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] : IsCentralScalar R M :=
  ⟨fun _ _ => rfl⟩

/-- The trivial extension of `R` by `M` (Golan, Example 50.2). -/
abbrev TrivialExtension (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] := TrivSqZeroExt R M

/-- The second coordinate of a product in the trivial extension. -/
theorem trivialExtension_snd_mul (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] (x y : TrivSqZeroExt R M) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [TrivSqZeroExt.snd_mul]
  simp

/-- The square-zero ideal of the trivial extension has square zero. -/
theorem trivialExtension_inr_mul_inr (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] (m m' : M) :
    (TrivSqZeroExt.inr m : TrivSqZeroExt R M) * TrivSqZeroExt.inr m' = 0 := by
  apply TrivSqZeroExt.ext
  · simp
  · simp

end TorsionBook.Chapter50
