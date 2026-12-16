import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic

/-!
# Torsion Theories — Chapter 55, Lean companion

Definitions and lemmas for "The assassin of a module".
Each public declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

open CategoryTheory CategoryTheory.Abelian

namespace TorsionBook.Chapter55

universe u v

variable {R : Type u} [Ring R]

/-- A submodule N of M is τ-cocritical when it is nonzero, τ-torsionfree,
and every proper quotient of N is τ-torsion. -/
def IsCocriticalSubmodule (τ : ObjectProperty (ModuleCat.{u} R))
    {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  Nontrivial N ∧ τ.leftOrthogonal (ModuleCat.of R N) ∧
    ∀ K : Submodule R N, K ≠ ⊤ → τ (ModuleCat.of R (N ⧸ K))

/-- The assassin of a module with respect to a family of torsion theories. -/
def assassin {ι : Type v} (T : ι → ObjectProperty (ModuleCat.{u} R))
    (M : ModuleCat.{u} R) : Set ι :=
  {i | ∃ (N : Submodule R M), N ≠ ⊥ ∧ IsCocriticalSubmodule (T i) N}

/-- The support of a module with respect to a family of torsion theories. -/
def support {ι : Type v} (T : ι → ObjectProperty (ModuleCat.{u} R))
    (M : ModuleCat.{u} R) : Set ι :=
  {i | ¬ T i M}

/-- A module with trivial left orthogonal is not torsion. -/
theorem not_isTorsion_of_leftOrthogonal {P : ObjectProperty (ModuleCat.{u} R)}
    {M : ModuleCat.{u} R} (hM : Nontrivial M) (h : P.leftOrthogonal M) : ¬ P M := by
  intro hPM
  have h1 : (𝟙 M : M ⟶ M) = 0 := h (𝟙 M) hPM
  have hlin : (LinearMap.id : M →ₗ[R] M) = 0 := congrArg ModuleCat.Hom.hom h1
  have hsub : Subsingleton M := ⟨fun x y => by
    have hx : x = 0 := by
      have := congrArg (fun f : M →ₗ[R] M => f x) hlin
      simpa using this
    have hy : y = 0 := by
      have := congrArg (fun f : M →ₗ[R] M => f y) hlin
      simpa using this
    rw [hx, hy]⟩
  exact (not_subsingleton_iff_nontrivial.mpr hM) hsub

/-- The zero module has empty assassin. -/
theorem assassin_zero {ι : Type v} (T : ι → ObjectProperty (ModuleCat.{u} R)) :
    assassin T (ModuleCat.of R PUnit) = ∅ := by
  ext i
  simp only [assassin, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro N hN
  exact absurd (Subsingleton.elim N ⊥) hN

/-- The assassin of a module is contained in its support. -/
theorem assassin_subset_support {ι : Type v} (T : ι → ObjectProperty (ModuleCat.{u} R))
    [∀ i, IsTorsionClass (T i)] [∀ i, (T i).IsClosedUnderSubobjects]
    (M : ModuleCat.{u} R) : assassin T M ⊆ support T M := by
  rintro i ⟨N, hNne, hNtriv, hNfree, hNquot⟩ hTi
  have hmono : Mono (ModuleCat.ofHom N.subtype) := inferInstance
  have hNtors : T i (ModuleCat.of R N) :=
    (T i).prop_of_mono (ModuleCat.ofHom N.subtype) hTi
  exact not_isTorsion_of_leftOrthogonal (M := ModuleCat.of R N) hNtriv hNfree hNtors

end TorsionBook.Chapter55
