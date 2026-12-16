import Mathlib.Order.Heyting.Basic
import Mathlib.Tactic

/-! Chapter 40 of the torsion-theories rewrite: direct decomposition of
torsion theories.  We formalize Proposition 40.2 in an arbitrary Heyting
algebra, the algebraic structure of the lattice `R-tors`. -/

noncomputable section

namespace TorsionBook.Chapter40

variable {α : Type*} [HeytingAlgebra α]

/-- A direct decomposition `τ = σ ⊕ σ'` in a lattice: the join is `τ` and
the two summands are disjoint. -/
def IsDirectDecomposition (τ σ σ' : α) : Prop :=
  τ = σ ⊔ σ' ∧ σ ⊓ σ' = ⊥

/-- If `τ = σ ⊔ σ'` and `σ` and `σ'` are disjoint, then `σ' = τ ⊓ σᶜ`.
This is the lattice content of Proposition 40.2. -/
theorem eq_inf_compl_of_sup_eq {τ σ σ' : α}
    (hsup : τ = σ ⊔ σ') (hdisj : σ ⊓ σ' = ⊥) :
    σ' = τ ⊓ σᶜ := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [hsup]
      exact le_sup_right
    · rw [le_compl_iff_disjoint_right]
      rw [disjoint_iff_inf_le, inf_comm, hdisj]
  · calc
      τ ⊓ σᶜ = (σ ⊔ σ') ⊓ σᶜ := by rw [hsup]
      _ = (σ ⊓ σᶜ) ⊔ (σ' ⊓ σᶜ) := by rw [inf_sup_right]
      _ = σ' ⊓ σᶜ := by rw [inf_compl_eq_bot, bot_sup_eq]
      _ ≤ σ' := inf_le_left

/-- Proposition 40.2: in a direct decomposition, the second summand is the
meet of `τ` with the pseudocomplement of the first summand. -/
theorem eq_inf_compl_of_directDecomposition {τ σ σ' : α}
    (h : IsDirectDecomposition τ σ σ') : σ' = τ ⊓ σᶜ :=
  eq_inf_compl_of_sup_eq h.1 h.2

end TorsionBook.Chapter40

end
