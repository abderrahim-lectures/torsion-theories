import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Chapter 58

An abstract assassin and the closure of primary submodules under finite
intersections (Proposition 58.8).
-/

universe u v

namespace TorsionBook.Chapter58

/-- An abstract assassin on the category of left `R`-modules, with the
properties of Proposition 55.2 of Golan used in the proof of Proposition
58.8. -/
structure AssassinData (R : Type u) [Ring R] (P : Type v) where
  ass : ∀ {M : Type v} [AddCommGroup M] [Module R M], Set P
  ass_iso : ∀ {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N], (M ≃ₗ[R] N) →
    ass (M := M) = ass (M := N)
  ass_sub : ∀ {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M), ass (M := N) ⊆ ass (M := M)
  ass_quot : ∀ {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M), ass (M := M) ⊆ ass (M := N) ∪ ass (M := M ⧸ N)
  ass_prod : ∀ {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N],
    ass (M := M × N) = ass (M := M) ∪ ass (M := N)
  ass_subsingleton : ∀ {M : Type v} [AddCommGroup M] [Module R M],
    Subsingleton M → ass (M := M) = ∅

namespace AssassinData

variable {R : Type u} [Ring R] {P : Type v} (A : AssassinData R P)

/-- A module is definite when each nonzero quotient has nonempty
assassin. -/
def IsDefinite {M : Type v} [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, N ≠ ⊤ → (A.ass (M := M ⧸ N)).Nonempty

/-- A submodule `N ≤ M` is `π`-primary when the assassin of `M/N` is
`{π}`. -/
def IsPercentPrimary {M : Type v} [AddCommGroup M] [Module R M]
    (π : P) (N : Submodule R M) : Prop :=
  A.ass (M := M ⧸ N) = {π}

/-- The assassin is monotone under injective linear maps. -/
theorem ass_le_of_injective {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : Function.Injective f) :
    A.ass (M := M) ⊆ A.ass (M := N) := by
  let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  rw [A.ass_iso e]
  exact A.ass_sub (LinearMap.range f)

/-- Proposition 58.8: the intersection of two `π`-primary submodules of
a definite module is `π`-primary. -/
theorem isPercentPrimary_inter {M : Type v} [AddCommGroup M] [Module R M]
    (hdef : A.IsDefinite (M := M)) {π : P} {N₁ N₂ : Submodule R M}
    (h₁ : A.IsPercentPrimary π N₁) (h₂ : A.IsPercentPrimary π N₂) :
    A.IsPercentPrimary π (N₁ ⊓ N₂) := by
  let g : M →ₗ[R] (M ⧸ N₁) × (M ⧸ N₂) :=
    LinearMap.prod (Submodule.mkQ N₁) (Submodule.mkQ N₂)
  have hker : g.ker = N₁ ⊓ N₂ := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have h1 : (Submodule.mkQ N₁) x = 0 := congrArg Prod.fst hx
      have h2 : (Submodule.mkQ N₂) x = 0 := congrArg Prod.snd hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1 h2
      exact ⟨h1, h2⟩
    · intro hx
      rcases hx with ⟨h1, h2⟩
      rw [LinearMap.mem_ker]
      apply Prod.ext
      · change (Submodule.mkQ N₁) x = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact h1
      · change (Submodule.mkQ N₂) x = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact h2
  let φ : M ⧸ (N₁ ⊓ N₂) →ₗ[R] (M ⧸ N₁) × (M ⧸ N₂) :=
    Submodule.liftQ (N₁ ⊓ N₂) g (by rw [hker])
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot (N₁ ⊓ N₂) g (by rw [hker])
      (by rw [hker])
  have hsub : A.ass (M := M ⧸ (N₁ ⊓ N₂)) ⊆ {π} := by
    calc A.ass (M := M ⧸ (N₁ ⊓ N₂))
        ⊆ A.ass (M := (M ⧸ N₁) × (M ⧸ N₂)) :=
          A.ass_le_of_injective φ hφ_inj
      _ = A.ass (M := M ⧸ N₁) ∪ A.ass (M := M ⧸ N₂) := A.ass_prod
      _ = {π} := by rw [h₁, h₂, Set.union_self]
  have hN₁ : N₁ ≠ ⊤ := by
    intro htop
    have hs : Subsingleton (M ⧸ N₁) := by
      rw [Submodule.Quotient.subsingleton_iff]
      exact htop
    have hempty : A.ass (M := M ⧸ N₁) = ∅ :=
      A.ass_subsingleton (M := M ⧸ N₁) hs
    rw [h₁] at hempty
    simp at hempty
  have hN₂ : N₂ ≠ ⊤ := by
    intro htop
    have hs : Subsingleton (M ⧸ N₂) := by
      rw [Submodule.Quotient.subsingleton_iff]
      exact htop
    have hempty : A.ass (M := M ⧸ N₂) = ∅ :=
      A.ass_subsingleton (M := M ⧸ N₂) hs
    rw [h₂] at hempty
    simp at hempty
  have hproper : N₁ ⊓ N₂ ≠ ⊤ := by
    intro htop
    apply hN₁
    exact top_le_iff.mp (by rw [← htop]; exact inf_le_left)
  have hne : (A.ass (M := M ⧸ (N₁ ⊓ N₂))).Nonempty :=
    hdef (N₁ ⊓ N₂) hproper
  rcases hne with ⟨x, hx⟩
  have hxπ : x = π := by
    have := hsub hx
    simpa using this
  have hmem : π ∈ A.ass (M := M ⧸ (N₁ ⊓ N₂)) := by
    simpa [hxπ] using hx
  apply Set.Subset.antisymm hsub
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  simpa using hmem

end AssassinData

end TorsionBook.Chapter58
