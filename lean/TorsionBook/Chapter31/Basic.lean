import Mathlib

namespace TorsionBook.Chapter31

universe u

/-- Basic data for torsion theories on left modules over a ring `R`.
`Theory` is the complete lattice of torsion theories. `Torsion τ M` and
`TorsionFree τ M` say that a module `M` is torsion or torsionfree for `τ`.
The fields record the parts of the basic theory used in the chapter. -/
structure TorsionSetup (R : Type u) [Ring R] where
  Theory : Type u
  [lattice : CompleteLattice Theory]
  Torsion : Theory → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  TorsionFree : Theory → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  top_torsion : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Torsion ⊤ M
  bottom_torsionfree : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    TorsionFree ⊥ M
  torsion_mono : ∀ {τ σ : Theory} (M : Type u) [AddCommGroup M] [Module R M],
    τ ≤ σ → Torsion τ M → Torsion σ M
  torsionfree_antitone : ∀ {τ σ : Theory} (M : Type u) [AddCommGroup M] [Module R M],
    τ ≤ σ → TorsionFree σ M → TorsionFree τ M
  not_both : ∀ {τ : Theory} (M : Type u) [AddCommGroup M] [Module R M] [Nontrivial M],
    Torsion τ M → TorsionFree τ M → False
  torsion_of_submodule : ∀ {τ : Theory} (M : Type u) [AddCommGroup M] [Module R M]
    (N : Submodule R M), Torsion τ M → Torsion τ N
  torsionfree_of_submodule : ∀ {τ : Theory} (M : Type u) [AddCommGroup M] [Module R M]
    (N : Submodule R M), TorsionFree τ M → TorsionFree τ N
  torsion_inf_iff : ∀ {τ σ : Theory} (M : Type u) [AddCommGroup M] [Module R M],
    Torsion (τ ⊓ σ) M ↔ Torsion τ M ∧ Torsion σ M
  torsion_sInf_iff : ∀ (U : Set Theory) (M : Type u) [AddCommGroup M] [Module R M],
    Torsion (sInf U) M ↔ ∀ τ ∈ U, Torsion τ M
  torsionfree_sSup_iff : ∀ (U : Set Theory) (M : Type u) [AddCommGroup M] [Module R M],
    TorsionFree (sSup U) M ↔ ∀ τ ∈ U, TorsionFree τ M
  torsionfree_iff_no_torsion_submodule :
    ∀ {τ : Theory} (M : Type u) [AddCommGroup M] [Module R M],
      TorsionFree τ M ↔ ∀ (N : Submodule R M), N ≠ ⊥ → ¬ Torsion τ N

attribute [instance] TorsionSetup.lattice

/-- A nonzero module is decisive when it is torsion or torsionfree for
every torsion theory. -/
def IsDecisive {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ τ : D.Theory, D.Torsion τ M ∨ D.TorsionFree τ M

/-- The least torsion theory for which `M` is torsion. -/
def xi {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : D.Theory :=
  sInf {τ | D.Torsion τ M}

/-- The greatest torsion theory for which `M` is torsionfree. -/
def chi {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : D.Theory :=
  sSup {τ | D.TorsionFree τ M}

private theorem torsion_xi {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : D.Torsion (xi D M) M :=
  (D.torsion_sInf_iff {τ | D.Torsion τ M} M).mpr (fun τ hτ => hτ)

private theorem torsionfree_chi {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : D.TorsionFree (chi D M) M :=
  (D.torsionfree_sSup_iff {τ | D.TorsionFree τ M} M).mpr (fun τ hτ => hτ)

private theorem xi_le_iff {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] (τ : D.Theory) :
    xi D M ≤ τ ↔ D.Torsion τ M := by
  constructor
  · intro h
    exact D.torsion_mono M h (torsion_xi D M)
  · intro h
    exact sInf_le (show τ ∈ {σ | D.Torsion σ M} from h)

private theorem le_chi_iff {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] (τ : D.Theory) :
    τ ≤ chi D M ↔ D.TorsionFree τ M := by
  constructor
  · intro h
    exact D.torsionfree_antitone M h (torsionfree_chi D M)
  · intro h
    exact le_sSup (show τ ∈ {σ | D.TorsionFree σ M} from h)

/-- Proposition 31.2 (first statement): a nonzero module `M` is decisive
if and only if `ξ(M) = ξ(N)` for every nonzero submodule `N` of `M`. -/
theorem decisive_iff_xi_eq_submodules {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] [Nontrivial M] :
    IsDecisive D M ↔
      ∀ (N : Submodule R M), N ≠ ⊥ → xi D N = xi D M := by
  constructor
  · intro hD N hN
    apply le_antisymm
    · apply (xi_le_iff D N (xi D M)).mpr
      exact D.torsion_of_submodule M N (torsion_xi D M)
    · by_cases hMN : D.Torsion (xi D N) M
      · exact (xi_le_iff D M (xi D N)).mpr hMN
      · have hMfree : D.TorsionFree (xi D N) M := by
          rcases hD (xi D N) with h | h
          · exact absurd h hMN
          · exact h
        have hNfree : D.TorsionFree (xi D N) N :=
          D.torsionfree_of_submodule M N hMfree
        have hNtor : D.Torsion (xi D N) N := torsion_xi D N
        haveI : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
        exact False.elim (D.not_both N hNtor hNfree)
  · intro hEq τ
    by_cases h : ∃ N : Submodule R M, N ≠ ⊥ ∧ D.Torsion τ N
    · rcases h with ⟨N, hN, hNtor⟩
      left
      have hxiN : xi D N ≤ τ := (xi_le_iff D N τ).mpr hNtor
      have hxiM : xi D M ≤ τ := by
        rw [← hEq N hN]
        exact hxiN
      exact (xi_le_iff D M τ).mp hxiM
    · right
      rw [D.torsionfree_iff_no_torsion_submodule M]
      intro N hN
      intro hNtor
      exact h ⟨N, hN, hNtor⟩

end TorsionBook.Chapter31
