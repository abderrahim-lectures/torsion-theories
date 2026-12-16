import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic

/-!
# Torsion Theories — Chapter 51, Lean companion

Definitions and lemmas for "Left seminoetherian rings".
Each public declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

open CategoryTheory CategoryTheory.Abelian

namespace TorsionBook.Chapter51

universe u

variable {R : Type u} [Ring R]

/-- A left R-module M is τ-cocritical if it is nonzero, τ-torsionfree,
and every proper quotient of M is τ-torsion. -/
def IsCocritical (τ : ObjectProperty (ModuleCat.{u} R)) (M : ModuleCat.{u} R) : Prop :=
  Nontrivial M ∧ τ.leftOrthogonal M ∧
    ∀ (N : Submodule R M), N ≠ ⊤ → τ (ModuleCat.of R (M ⧸ N))

/-- A ring R is left seminoetherian when every proper torsion theory has a
cocritical module. -/
def IsLeftSeminoetherian (R : Type u) [Ring R] : Prop :=
  ∀ (τ : ObjectProperty (ModuleCat.{u} R)), IsTorsionClass τ →
    (∃ M : ModuleCat.{u} R, ¬ τ M) → ∃ M : ModuleCat.{u} R, IsCocritical τ M

theorem isCocritical_nonzero {τ : ObjectProperty (ModuleCat.{u} R)}
    {M : ModuleCat.{u} R} (h : IsCocritical τ M) : Nontrivial M := h.1

theorem isCocritical_torsionfree {τ : ObjectProperty (ModuleCat.{u} R)}
    {M : ModuleCat.{u} R} (h : IsCocritical τ M) : τ.leftOrthogonal M := h.2.1

/-- A cocritical module is never torsion for the same theory. -/
theorem not_isTorsion_of_isCocritical {τ : ObjectProperty (ModuleCat.{u} R)}
    {M : ModuleCat.{u} R} (h : IsCocritical τ M) : ¬ τ M := by
  intro hτ
  have h1 : (𝟙 M : M ⟶ M) = 0 := h.2.1 (𝟙 M) hτ
  have hlin : (LinearMap.id : M →ₗ[R] M) = 0 := congrArg ModuleCat.Hom.hom h1
  have hsub : Subsingleton M := ⟨fun x y => by
    have hx : x = 0 := by
      have := congrArg (fun f : M →ₗ[R] M => f x) hlin
      simpa using this
    have hy : y = 0 := by
      have := congrArg (fun f : M →ₗ[R] M => f y) hlin
      simpa using this
    rw [hx, hy]⟩
  exact (not_subsingleton_iff_nontrivial.mpr h.1) hsub

section Gabriel

variable {α : Type*} [CompleteLattice α]

/-- One step of a Gabriel filtration in a complete lattice: adjoin the join of
the generators of the cocritical modules of the previous stage. -/
def gabrielStep (gen : α → α) (a : α) : α := a ⊔ gen a

/-- The finite stages of the Gabriel filtration of `a`. -/
def gabrielChain (gen : α → α) (a : α) : ℕ → α
  | 0 => a
  | n + 1 => a ⊔ gen (gabrielChain gen a n)

theorem gabrielChain_succ (gen : α → α) (a : α) (n : ℕ) :
    gabrielChain gen a (n + 1) = a ⊔ gen (gabrielChain gen a n) := rfl

theorem gabrielChain_le_succ (gen : α → α) (hgen : Monotone gen) (a : α) :
    ∀ n : ℕ, gabrielChain gen a n ≤ gabrielChain gen a (n + 1)
  | 0 => le_sup_left
  | n + 1 => by
      rw [gabrielChain_succ, gabrielChain_succ]
      exact sup_le_sup_left (hgen (gabrielChain_le_succ gen hgen a n)) a

theorem gabrielChain_mono (gen : α → α) (hgen : Monotone gen) (a : α) :
    Monotone (gabrielChain gen a) :=
  monotone_nat_of_le_succ (gabrielChain_le_succ gen hgen a)

theorem gabrielChain_step_le (gen : α → α) (a : α) (n : ℕ) :
    gen (gabrielChain gen a n) ≤ gabrielChain gen a (n + 1) :=
  le_sup_right

/-- Once a finite stage of the Gabriel filtration repeats, the chain is
constant from then on. -/
theorem gabrielChain_stabilizes (gen : α → α) (a : α) {k : ℕ}
    (hk : gabrielChain gen a k = gabrielChain gen a (k + 1)) :
    ∀ m ≥ k, gabrielChain gen a m = gabrielChain gen a k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [gabrielChain_succ]
      rw [ih]
      exact hk.symm

end Gabriel

end TorsionBook.Chapter51
