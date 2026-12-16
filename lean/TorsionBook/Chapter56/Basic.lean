import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Zorn

/-! # Chapter 56

Large (essential) submodules, uniform modules, and the Zorn lemma used in
the proof of Proposition 56.3.
-/

namespace TorsionBook.Chapter56

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A submodule is large when it meets every nonzero submodule. -/
def IsLarge (N : Submodule R M) : Prop :=
  ∀ L : Submodule R M, L ≠ ⊥ → N ⊓ L ≠ ⊥

/-- A module is uniform when any two nonzero submodules meet nontrivially. -/
def IsUniform (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ N₁ N₂ : Submodule R M, N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥

/-- A module is uniform exactly when each nonzero submodule is large. -/
theorem isUniform_iff_forall_isLarge :
    IsUniform R M ↔ ∀ N : Submodule R M, N ≠ ⊥ → IsLarge N := by
  constructor
  · intro h N hN L hL
    exact h N L hN hL
  · intro h N₁ N₂ h₁ h₂
    exact h N₁ h₁ N₂ h₂

/-- The Zorn step of Proposition 56.3: for `N' ≤ N ≤ M` there is a maximal
`M' ≥ N'` whose intersection with `N` is `N'`, and the image of `N` in
`M ⧸ M'` is essential. -/
theorem exists_maximal_disjoint {N' N : Submodule R M} (hNN' : N' ≤ N) :
    ∃ M' : Submodule R M,
      N' ≤ M' ∧ N ⊓ M' = N' ∧
        ∀ L : Submodule R M, M' < L →
          (L.map (Submodule.mkQ M')) ⊓ (N.map (Submodule.mkQ M')) ≠ ⊥ := by
  let S : Set (Submodule R M) := {M' | N' ≤ M' ∧ N ⊓ M' = N'}
  have hN' : N' ∈ S := ⟨le_rfl, inf_eq_right.2 hNN'⟩
  have hbound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hchain y hy
    refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
    · exact (hcs hy).1.trans (le_sSup hy)
    · apply le_antisymm
      · intro x hx
        rcases hx with ⟨hxN, hxsSup⟩
        have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
        have hmem : ∃ z ∈ c, x ∈ z :=
          (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hdir).1 hxsSup
        rcases hmem with ⟨z, hz, hxz⟩
        have hzN := (hcs hz).2
        have : x ∈ N ⊓ z := ⟨hxN, hxz⟩
        rw [hzN] at this
        exact this
      · exact le_inf hNN' (le_trans (hcs hy).1 (le_sSup hy))
  obtain ⟨M', hN'M', hmax⟩ := zorn_le_nonempty₀ S hbound N' hN'
  have hM'S : M' ∈ S := hmax.1
  have hM'N : N ⊓ M' = N' := hM'S.2
  refine ⟨M', hN'M', hM'N, ?_⟩
  intro L hML
  have hLge : M' ≤ L := le_of_lt hML
  have hne : N ⊓ L ≠ N' := by
    intro heq
    have hLmem : L ∈ S := ⟨hN'M'.trans hLge, heq⟩
    have hLeq : L = M' := le_antisymm (hmax.2 hLmem hLge) hLge
    exact (ne_of_gt hML) hLeq
  have hnot_sub : ¬ (N ⊓ L ≤ N') := by
    intro hsub
    exact hne (le_antisymm hsub (le_inf hNN' (hN'M'.trans hLge)))
  have hxexists : ∃ x, x ∈ N ⊓ L ∧ x ∉ N' := by
    by_contra h
    apply hnot_sub
    intro x hx
    by_contra hxN'
    exact h ⟨x, hx, hxN'⟩
  rcases hxexists with ⟨x, hxNL, hxN'⟩
  rcases hxNL with ⟨hxN, hxL⟩
  have hxM' : x ∉ M' := by
    intro hxM'
    have hxN'M' : x ∈ N ⊓ M' := ⟨hxN, hxM'⟩
    rw [hM'N] at hxN'M'
    exact hxN' hxN'M'
  have hxne : Submodule.mkQ M' x ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact hxM' h0
  intro hbot
  have hxmem : Submodule.mkQ M' x ∈
      (L.map (Submodule.mkQ M')) ⊓ (N.map (Submodule.mkQ M')) :=
    ⟨Submodule.mem_map_of_mem hxL, Submodule.mem_map_of_mem hxN⟩
  rw [hbot] at hxmem
  exact hxne (by simpa using hxmem)

end TorsionBook.Chapter56
