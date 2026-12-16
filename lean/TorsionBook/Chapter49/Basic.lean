import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Module.Basic

/-!
# Torsion Theories — Chapter 49, Lean companion

This file defines a Morita context in the element-level form of Golan's
Chapter 49 and proves Proposition 49.16: the two definitions of a
nondegenerate Morita context agree.
-/

set_option linter.unusedVariables false
open scoped RightActions

universe u v

/-- A Morita context `(R, M, N, S, ψ, φ)`. The module `M` is an `(R,S)`-bimodule
and `N` is an `(S,R)`-bimodule. The maps `ψ` and `φ` satisfy the two
associativity identities of Golan's definition. -/
structure MoritaContext (R S M N : Type*) [Ring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    [Module S N] [Module Rᵐᵒᵖ N] [SMulCommClass S Rᵐᵒᵖ N] where
  ψ : M → N → R
  φ : N → M → S
  ψ_add_left : ∀ (m₁ m₂ : M) (n : N), ψ (m₁ + m₂) n = ψ m₁ n + ψ m₂ n
  ψ_add_right : ∀ (m : M) (n₁ n₂ : N), ψ m (n₁ + n₂) = ψ m n₁ + ψ m n₂
  φ_add_left : ∀ (n₁ n₂ : N) (m : M), φ (n₁ + n₂) m = φ n₁ m + φ n₂ m
  φ_add_right : ∀ (n : N) (m₁ m₂ : M), φ n (m₁ + m₂) = φ n m₁ + φ n m₂
  ψ_left_R : ∀ (r : R) (m : M) (n : N), ψ (r • m) n = r * ψ m n
  ψ_right_R : ∀ (m : M) (n : N) (r : R), ψ m (n <• r) = ψ m n * r
  ψ_balanced : ∀ (m : M) (s : S) (n : N), ψ (m <• s) n = ψ m (s • n)
  φ_left_S : ∀ (s : S) (n : N) (m : M), φ (s • n) m = s * φ n m
  φ_right_S : ∀ (n : N) (m : M) (s : S), φ n (m <• s) = φ n m * s
  φ_balanced : ∀ (n : N) (r : R) (m : M), φ (n <• r) m = φ n (r • m)
  ctx₁ : ∀ (m : M) (n : N) (m' : M), m <• φ n m' = (ψ m n) • m'
  ctx₂ : ∀ (n : N) (m : M) (n' : N), n <• ψ m n' = (φ n m) • n'

namespace TorsionBook.Chapter49

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
  [Module S N] [Module Rᵐᵒᵖ N] [SMulCommClass S Rᵐᵒᵖ N]

/-- Golan's definition of a nondegenerate Morita context: `M` is a faithful
right `S`-module and `φ(N ⊗_R Rm) ≠ 0` for every nonzero `m ∈ M`. -/
def Nondegenerate (C : MoritaContext R S M N) : Prop :=
  (∀ s : S, (∀ m : M, m <• s = 0) → s = 0) ∧
  (∀ m : M, m ≠ 0 → ∃ n : N, C.φ n m ≠ 0)

/-- Additivity of `φ` in the second variable sends `0` to `0`. -/
lemma phi_zero_right (C : MoritaContext R S M N) (n : N) :
    C.φ n (0 : M) = 0 := by
  have h := C.φ_add_right n 0 0
  simp only [add_zero] at h
  exact (add_eq_left.mp h.symm)

/-- Proposition 49.16: a Morita context is nondegenerate if and only if
`im(φ)s ≠ 0` for every nonzero `s ∈ S` and `im(ψ)m ≠ 0` for every nonzero
`m ∈ M`. -/
theorem nondegenerate_iff (C : MoritaContext R S M N) :
    Nondegenerate C ↔
      (∀ s : S, s ≠ 0 → ∃ (n : N) (m : M), C.φ n m * s ≠ 0) ∧
      (∀ m : M, m ≠ 0 → ∃ (m' : M) (n : N), (C.ψ m' n) • m ≠ 0) := by
  constructor
  · intro h
    constructor
    · intro s hs
      by_contra hzero
      push Not at hzero
      have hms : ∀ m : M, m <• s = 0 := by
        intro m
        by_contra hm
        obtain ⟨n, hn⟩ := h.2 (m <• s) hm
        rw [C.φ_right_S n m s] at hn
        exact hn (hzero n m)
      exact hs (h.1 s hms)
    · intro m hm
      by_contra hzero
      push Not at hzero
      have hφ : ∀ n : N, C.φ n m = 0 := by
        intro n
        apply h.1 (C.φ n m)
        intro m'
        rw [C.ctx₁ m' n m]
        exact hzero m' n
      obtain ⟨n, hn⟩ := h.2 m hm
      exact hn (hφ n)
  · intro h
    constructor
    · intro s hs
      by_contra hs'
      obtain ⟨n, m, hnm⟩ := h.1 s hs'
      have hms : m <• s = 0 := hs m
      have hzero : C.φ n m * s = 0 := by
        rw [← C.φ_right_S n m s, hms, phi_zero_right C n]
      exact hnm hzero
    · intro m hm
      by_contra hzero
      push Not at hzero
      obtain ⟨m', n, hmn⟩ := h.2 m hm
      have hzero' : (C.ψ m' n) • m = 0 := by
        rw [← C.ctx₁ m' n m]
        simpa using congrArg (fun s => m' <• s) (hzero n)
      exact hmn hzero'

end TorsionBook.Chapter49
