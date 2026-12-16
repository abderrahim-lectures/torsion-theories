import Mathlib

namespace TorsionBook.Chapter35

universe u

/-- Basic torsion-theory data over a ring `R`. -/
structure TorsionSetup (R : Type u) [Ring R] where
  Theory : Type u
  [lattice : CompleteLattice Theory]
  Torsion : Theory → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  TorsionFree : Theory → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  top_torsion : ∀ (M : Type u) [AddCommGroup M] [Module R M], Torsion ⊤ M
  torsionfree_antitone : ∀ {τ σ : Theory} (M : Type u) [AddCommGroup M] [Module R M],
    τ ≤ σ → TorsionFree σ M → TorsionFree τ M
  not_both : ∀ {τ : Theory} (M : Type u) [AddCommGroup M] [Module R M] [Nontrivial M],
    Torsion τ M → TorsionFree τ M → False
  torsionfree_sSup_iff : ∀ (U : Set Theory) (M : Type u) [AddCommGroup M] [Module R M],
    TorsionFree (sSup U) M ↔ ∀ τ ∈ U, TorsionFree τ M

attribute [instance] TorsionSetup.lattice

/-- The greatest torsion theory for which `M` is torsionfree. -/
def chi {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : D.Theory :=
  sSup {τ | D.TorsionFree τ M}

private theorem torsionfree_chi {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : D.TorsionFree (chi D M) M :=
  (D.torsionfree_sSup_iff {τ | D.TorsionFree τ M} M).mpr (fun τ hτ => hτ)

private theorem le_chi_iff {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] (τ : D.Theory) :
    τ ≤ chi D M ↔ D.TorsionFree τ M := by
  constructor
  · intro h
    exact D.torsionfree_antitone M h (torsionfree_chi D M)
  · intro h
    exact le_sSup (show τ ∈ {σ | D.TorsionFree σ M} from h)

/-- A maximal proper torsion theory. -/
def IsCoatom {R : Type u} [Ring R] (D : TorsionSetup R) (τ : D.Theory) : Prop :=
  τ ≠ ⊤ ∧ ∀ σ : D.Theory, τ < σ → σ = ⊤

/-- A module that is torsionfree for every proper torsion theory. -/
def AbsolutelyTorsionFree {R : Type u} [Ring R] (D : TorsionSetup R)
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ τ : D.Theory, τ ≠ ⊤ → D.TorsionFree τ M

/-- Proposition 35.12 in module-theoretic form: a nonzero absolutely
torsionfree module exists if and only if R-tors has a unique coatom that
lies above every proper torsion theory. -/
theorem absolutely_torsionfree_iff_unique_coatom {R : Type u} [Ring R]
    (D : TorsionSetup R)
    (hfree : ∀ τ : D.Theory, τ ≠ ⊤ →
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
        Nontrivial M ∧ D.TorsionFree τ M) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
        Nontrivial M ∧ AbsolutelyTorsionFree D M) ↔
      ∃ τ : D.Theory, IsCoatom D τ ∧ ∀ σ : D.Theory, σ ≠ ⊤ → σ ≤ τ := by
  constructor
  · rintro ⟨M, hAdd, hMod, hN, hAbs⟩
    letI : AddCommGroup M := hAdd
    letI : Module R M := hMod
    refine ⟨chi D M, ?_, ?_⟩
    · constructor
      · intro htop
        have hfreeTop : D.TorsionFree (chi D M) M := torsionfree_chi D M
        rw [htop] at hfreeTop
        exact D.not_both M (D.top_torsion M) hfreeTop
      · intro σ hlt
        by_contra hσ
        have hσle : σ ≤ chi D M := by
          apply (le_chi_iff D M σ).mpr
          exact hAbs σ hσ
        exact (not_lt_of_ge hσle) hlt
    · intro σ hσ
      exact (le_chi_iff D M σ).mpr (hAbs σ hσ)
  · rintro ⟨τ, hcoatom, hmajor⟩
    rcases hfree τ hcoatom.1 with ⟨M, hAdd, hMod, hN, hFree⟩
    refine ⟨M, hAdd, hMod, hN, ?_⟩
    intro σ hσ
    exact D.torsionfree_antitone M (hmajor σ hσ) hFree

end TorsionBook.Chapter35
