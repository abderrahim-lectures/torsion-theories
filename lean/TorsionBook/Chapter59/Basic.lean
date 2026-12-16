import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Order.WellFounded

/-! # Chapter 59

Prime modules, prime ideals in the sense of Golan, the annihilator of a
prime module, and Proposition 59.1 on the existence of prime submodules
under the ascending chain condition on ideals.
-/

universe u v

namespace TorsionBook.Chapter59

/-- An ideal `I` is prime in the ideal-product sense of Golan: if
`H K ⊆ I` for ideals `H, K`, then `H ⊆ I` or `K ⊆ I`. -/
def IsPrimeIdeal {R : Type u} [Ring R] (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ H K : Ideal R, H * K ≤ I → H ≤ I ∨ K ≤ I

/-- A left `R`-module `M` is prime when every nonzero submodule has the
same annihilator as `M`. -/
def IsPrimeModule (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ N : Submodule R M, N ≠ ⊥ → N.annihilator = Module.annihilator R M

variable {R : Type u} [Ring R]

/-- If `M` is a nonzero prime left `R`-module, then `(0:M)` is a prime
ideal. -/
theorem isPrimeIdeal_annihilator {M : Type v} [AddCommGroup M] [Module R M]
    [Nontrivial M] (hM : IsPrimeModule R M) :
    IsPrimeIdeal (Module.annihilator R M) := by
  constructor
  · intro htop
    have hs : Subsingleton M := Module.annihilator_eq_top_iff.mp htop
    obtain ⟨x, y, hxy⟩ := ‹Nontrivial M›
    exact hxy (Subsingleton.elim x y)
  · intro H K hHK
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hH, hK⟩
    -- `K ⊄ I` gives a nonzero submodule `K • ⊤`.
    have hNne : (K • (⊤ : Submodule R M)) ≠ ⊥ := by
      by_contra hbot
      apply hK
      intro k hk
      rw [Module.mem_annihilator]
      intro m
      have hkm : k • m ∈ K • (⊤ : Submodule R M) :=
        Submodule.smul_mem_smul hk Submodule.mem_top
      rw [hbot] at hkm
      simpa using hkm
    have hann : (K • (⊤ : Submodule R M)).annihilator =
        Module.annihilator R M := hM _ hNne
    apply hH
    intro h hh
    rw [← hann]
    rw [Submodule.mem_annihilator]
    intro n hn
    refine Submodule.smul_induction_on hn ?_ ?_
    · intro k hk m _
      have hkI : h * k ∈ Module.annihilator R M := by
        exact hHK (Submodule.smul_mem_smul hh hk)
      rw [Module.mem_annihilator] at hkI
      rw [← mul_smul]
      exact hkI m
    · intro x y hx hy
      rw [smul_add, hx, hy, add_zero]

/-- Proposition 59.1: under the ascending chain condition on ideals,
every nonzero left `R`-module has a nonzero prime submodule. -/
theorem exists_prime_submodule_of_wf
    (hR : WellFounded ((· > ·) : Ideal R → Ideal R → Prop))
    {M : Type v} [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ N : Submodule R M, N ≠ ⊥ ∧
      ∀ N' : Submodule R M, N' ≤ N → N' ≠ ⊥ → N'.annihilator = N.annihilator := by
  let S : Set (Ideal R) :=
    {I | ∃ N : Submodule R M, N ≠ ⊥ ∧ N.annihilator = I}
  have htopne : (⊤ : Submodule R M) ≠ ⊥ := by
    intro hbot
    obtain ⟨x, y, hxy⟩ := ‹Nontrivial M›
    have hmem : x - y ∈ (⊤ : Submodule R M) := Submodule.mem_top
    rw [hbot] at hmem
    have hzero : x - y = 0 := by simpa using hmem
    exact hxy (sub_eq_zero.mp hzero)
  have hSne : S.Nonempty := by
    refine ⟨Module.annihilator R M, ⊤, htopne, ?_⟩
    exact Submodule.annihilator_top
  obtain ⟨I, hIS, hImax⟩ := hR.has_min S hSne
  rcases hIS with ⟨N, hNne, hNann⟩
  refine ⟨N, hNne, ?_⟩
  intro N' hN'N hN'ne
  have hN'S : N'.annihilator ∈ S := ⟨N', hN'ne, rfl⟩
  have hge : I ≤ N'.annihilator := by
    rw [← hNann]
    exact Submodule.annihilator_mono hN'N
  have hle : N'.annihilator ≤ I := by
    by_contra hnot
    have hne : I ≠ N'.annihilator := by
      intro heq
      apply hnot
      rw [heq]
    have hlt : I < N'.annihilator := lt_of_le_of_ne hge hne
    exact hImax N'.annihilator hN'S hlt
  rw [← hNann] at hle
  rw [← hNann] at hge
  exact le_antisymm hle hge

end TorsionBook.Chapter59
