import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Torsion Theories — Chapter 47, Lean companion

This file records elementary definitions and lemmas around Golan's Chapter 47,
*Torsion theories compatible with ring homomorphisms*: preimages of left
ideals, the action of centralizing elements, and modules over quotient rings.
-/

namespace TorsionBook.Chapter47

universe u v

/-- The preimage `γ⁻¹(H)` of a left ideal `H` of `S` under a ring homomorphism
`γ : R →+* S`. This is a left ideal of `R`. -/
def preimageLeftIdeal {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    (H : Submodule S S) : Submodule R R where
  carrier := {r | γ r ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change γ (x + y) ∈ H
    rw [map_add]
    exact H.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change γ (c * x) ∈ H
    rw [map_mul]
    simpa using H.smul_mem (γ c) hx

/-- Membership in the preimage left ideal is membership of the image. -/
theorem mem_preimageLeftIdeal {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    (H : Submodule S S) (r : R) :
    r ∈ preimageLeftIdeal γ H ↔ γ r ∈ H :=
  Iff.rfl

/-- Taking preimages preserves inclusion of left ideals. -/
theorem preimageLeftIdeal_mono {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    {H₁ H₂ : Submodule S S} (h : H₁ ≤ H₂) :
    preimageLeftIdeal γ H₁ ≤ preimageLeftIdeal γ H₂ := by
  intro r hr
  exact h hr

/-- If an element `s ∈ S` commutes with every element in the image of `γ`,
then multiplication by `s` commutes with the restricted `R`-action. This is
the key computation in Proposition 47.7. -/
theorem smul_commute_of_commute_range {R S : Type u} [Ring R] [Ring S]
    (γ : R →+* S) (M : Type v) [AddCommGroup M] [Module S M] (s : S)
    (hs : ∀ r : R, s * γ r = γ r * s) (r : R) (m : M) :
    letI : Module R M := Module.compHom M γ
    s • (r • m) = r • (s • m) := by
  change s • (γ r • m) = γ r • (s • m)
  rw [← mul_smul, ← mul_smul, hs r]

/-- For a quotient ring `R ⧸ I`, the action of `R` on a module over the
quotient is the action through the quotient map. -/
theorem quotient_smul_mk {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module (R ⧸ I) M] (r : R) (m : M) :
    letI : Module R M := Module.compHom M (Ideal.Quotient.mk I)
    r • m = (Ideal.Quotient.mk I r) • m := by
  rfl

end TorsionBook.Chapter47
