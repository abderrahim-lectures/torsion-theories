import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chapter 21 of the torsion-theories rewrite: relatively artinian
modules.  The blocks record the lattice form of Proposition 21.1 (1) and
(4). -/

noncomputable section

namespace TorsionBook.Chapter21

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A family of submodules satisfies the descending chain condition when
every descending chain in the family becomes constant. -/
def HasDCC (P : Set (Submodule R M)) : Prop :=
  ∀ f : ℕ → Submodule R M,
    (∀ n, f n ∈ P) → (∀ n, f (n + 1) ≤ f n) →
      ∃ k, ∀ n ≥ k, f n = f k

/-- Every nonempty subfamily of `P` has a finite subfamily with the same
intersection. -/
def HasFIP (P : Set (Submodule R M)) : Prop :=
  ∀ Q : Set (Submodule R M), Q ⊆ P → Q.Nonempty →
    ∃ A : Finset (Submodule R M),
      (∀ x ∈ A, x ∈ Q) ∧ sInf Q = sInf (A : Set (Submodule R M))

/-- The finite-intersection property implies the descending chain
condition; this is the implication (4) ⇒ (1) of Proposition 21.1. -/
theorem hasDCC_of_hasFIP (P : Set (Submodule R M))
    (hFIP : HasFIP P) : HasDCC P := by
  intro f hfP hfanti
  classical
  have hrange_sub : Set.range f ⊆ P := by
    rintro _ ⟨n, rfl⟩
    exact hfP n
  have hrange_ne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨A, hAq, hAinf⟩ := hFIP (Set.range f) hrange_sub hrange_ne
  have hanti : Antitone f := antitone_nat_of_succ_le hfanti
  by_cases hAempty : A = ∅
  · refine ⟨0, ?_⟩
    intro n _
    have htop : sInf (Set.range f) = ⊤ := by
      rw [hAinf, hAempty]
      simp
    have h0 : f 0 = ⊤ := le_antisymm le_top (htop ▸ sInf_le ⟨0, rfl⟩)
    have hn : f n = ⊤ := le_antisymm le_top (htop ▸ sInf_le ⟨n, rfl⟩)
    exact hn.trans h0.symm
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    let idx : Submodule R M → ℕ := fun x =>
      if h : ∃ n, f n = x then Classical.choose h else 0
    have hidx : ∀ x ∈ A, f (idx x) = x := by
      intro x hx
      have h : ∃ n, f n = x := hAq x hx
      simp [idx, h]
      exact Classical.choose_spec h
    obtain ⟨xmax, hxmaxA, hxmax⟩ := Finset.exists_max_image A idx hAne
    refine ⟨idx xmax, ?_⟩
    intro n hn
    have hle1 : f n ≤ f (idx xmax) := hanti hn
    have hle2 : f (idx xmax) ≤ f n := by
      have hbound : f (idx xmax) ≤ sInf (A : Set (Submodule R M)) := by
        apply le_sInf
        intro x hx
        have hix : idx x ≤ idx xmax := hxmax x hx
        calc f (idx xmax) ≤ f (idx x) := hanti hix
          _ = x := hidx x hx
      calc f (idx xmax) ≤ sInf (A : Set (Submodule R M)) := hbound
        _ = sInf (Set.range f) := hAinf.symm
        _ ≤ f n := sInf_le ⟨n, rfl⟩
    exact le_antisymm hle1 hle2

end TorsionBook.Chapter21
