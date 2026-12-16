import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Torsion Theories — Chapter 46, Lean companion

This file formalizes elementary parts of Golan's Chapter 46, *Action of ring
homomorphisms*. A ring homomorphism `γ : R →+* S` sends an `S`-module to an
`R`-module by restriction of scalars. It therefore acts on classes of modules.
-/

namespace TorsionBook.Chapter46

open CategoryTheory

universe u v

/-- A class of left `R`-modules, such as the class of torsion modules of a
torsion theory. This is the raw data used in Golan's definition of `γ_#`. -/
def ModuleClass (R : Type u) [Ring R] := ModuleCat.{v} R → Prop

/-- The action `γ_#` of a ring homomorphism `γ : R →+* S` on classes of
modules. An `S`-module `N` lies in the image class when `N`, viewed as an
`R`-module by restriction of scalars, lies in the original class. -/
def action {R : Type u} {S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    (C : ModuleClass.{u, v} R) : ModuleClass.{u, v} S :=
  fun N => C ((ModuleCat.restrictScalars γ).obj N)

/-- The induced map `γ_#` preserves inclusions of classes. -/
theorem action_mono {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    {C D : ModuleClass.{u, v} R} (h : ∀ M, C M → D M) :
    ∀ N, action γ C N → action γ D N := by
  intro N hN
  exact h ((ModuleCat.restrictScalars γ).obj N) hN

/-- The induced map `γ_#` sends a meet of classes to the meet of the images. -/
theorem action_iInter {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    {ι : Type*} (C : ι → ModuleClass.{u, v} R) :
    action γ (fun M => ∀ i, C i M) =
      fun N => ∀ i, action γ (C i) N := by
  rfl

/-- Under restriction of scalars along `γ`, the scalar action of `r : R` is
the scalar action of `γ r : S`. -/
theorem smul_restrictScalars {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    (M : ModuleCat.{v} S) (r : R)
    (m : (ModuleCat.restrictScalars γ).obj M) :
    r • m = γ r • (show M from m) := by
  rfl

/-- Restriction of scalars along a composition agrees with two successive
restrictions. -/
theorem restrictScalars_comp_smul {R S T : Type u} [Ring R] [Ring S] [Ring T]
    (γ : R →+* S) (δ : S →+* T) (M : ModuleCat.{v} T) (r : R)
    (m : (ModuleCat.restrictScalars (δ.comp γ)).obj M) :
    r • m = γ r • (show (ModuleCat.restrictScalars δ).obj M from m) := by
  rfl

/-- An `S`-linear map is also `R`-linear after restricting scalars along
`γ : R →+* S`. -/
theorem linearMap_restrictScalars {R S : Type u} [Ring R] [Ring S] (γ : R →+* S)
    {M N : Type v} [AddCommMonoid M] [AddCommMonoid N]
    [Module S M] [Module S N] (g : M →ₗ[S] N) (r : R) (m : M) :
    letI : Module R M := Module.compHom M γ
    letI : Module R N := Module.compHom N γ
    g (r • m) = r • g m := by
  change g (γ r • m) = γ r • g m
  exact g.map_smul (γ r) m

end TorsionBook.Chapter46
