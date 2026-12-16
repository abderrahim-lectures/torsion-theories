import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.CompleteLattice.Finset

universe u

namespace TorsionBook.Chapter18

/-- A module is cofinitely generated for the trivial torsion theory when
every family of submodules with zero intersection has a finite subfamily
with zero intersection. -/
def IsCofinitelyGenerated (R : Type u) [Ring R] (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ {ι : Type u} (N : ι → Submodule R M), (⨅ i, N i) = ⊥ →
    ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥

/-- Every finite-dimensional vector space is cofinitely generated for the
trivial torsion theory. -/
theorem cofinitelyGenerated_of_finiteDimensional
    {K V : Type u} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : IsCofinitelyGenerated K V := by
  classical
  let P : ℕ → Prop := fun n => ∀ (W : Type u) [AddCommGroup W] [Module K W]
    [FiniteDimensional K W], Module.finrank K W = n →
      IsCofinitelyGenerated K W
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ _ hfin ι N hInf
      by_cases hzero : Subsingleton W
      · refine ⟨∅, Subsingleton.elim _ _⟩
      · have hne_top : ∃ i, N i ≠ ⊤ := by
          by_contra hall
          push Not at hall
          have htop : (⨅ i, N i) = ⊤ := by
            apply le_antisymm le_top
            exact le_iInf fun i => le_of_eq (hall i).symm
          rw [htop] at hInf
          apply hzero
          refine ⟨fun x y => ?_⟩
          have hxy : x - y ∈ (⊥ : Submodule K W) := by
            rw [← hInf]
            exact Submodule.mem_top
          exact sub_eq_zero.mp ((Submodule.mem_bot K).mp hxy)
        obtain ⟨i0, hi0⟩ := hne_top
        by_cases hbot : N i0 = ⊥
        · refine ⟨{i0}, ?_⟩
          rw [Finset.iInf_singleton]
          exact hbot
        · have hlt : N i0 < ⊤ := lt_top_iff_ne_top.mpr hi0
          have hfin_lt : Module.finrank K ↥(N i0) < n := by
            rw [← hfin]
            calc
              Module.finrank K ↥(N i0) < Module.finrank K ↥(⊤ : Submodule K W) :=
                Submodule.finrank_lt_finrank_of_lt hlt
              _ = Module.finrank K W := finrank_top K W
          let M : ι → Submodule K ↥(N i0) :=
            fun i => Submodule.comap (N i0).subtype (N i)
          have hfamInf : (⨅ i, M i) = ⊥ := by
            ext x
            constructor
            · intro hx
              have hx' : (x : W) ∈ (⨅ i, N i) := by
                rw [Submodule.mem_iInf] at hx ⊢
                intro i
                exact hx i
              rw [hInf, Submodule.mem_bot K] at hx'
              exact Subtype.ext hx'
            · intro hx
              rw [Submodule.mem_bot K] at hx
              rw [Submodule.mem_iInf]
              intro i
              have hx0 : (x : W) = 0 := congrArg Subtype.val hx
              show (x : W) ∈ N i
              rw [hx0]
              exact Submodule.zero_mem _
          have hrec : ∃ s : Finset ι, (⨅ i ∈ s, M i) = ⊥ :=
            ih (Module.finrank K ↥(N i0)) hfin_lt ↥(N i0) rfl M hfamInf
          obtain ⟨s, hs⟩ := hrec
          refine ⟨insert i0 s, ?_⟩
          rw [Finset.iInf_insert]
          have hle : N i0 ⊓ (⨅ i ∈ s, N i) ≤ ⊥ := by
            intro x hx
            rw [Submodule.mem_bot K]
            have hxW : (⟨x, hx.1⟩ : ↥(N i0)) ∈ (⨅ i ∈ s, M i) := by
              rw [Submodule.mem_iInf]
              intro i
              rw [Submodule.mem_iInf]
              intro hi
              have hx2 : x ∈ (⨅ i ∈ s, N i) := hx.2
              rw [Submodule.mem_iInf] at hx2
              have hxN : x ∈ N i := by
                have hx3 : x ∈ (⨅ (_ : i ∈ s), N i) := hx2 i
                rw [Submodule.mem_iInf] at hx3
                exact hx3 hi
              exact hxN
            rw [hs, Submodule.mem_bot K] at hxW
            exact congrArg Subtype.val hxW
          exact le_antisymm hle bot_le
  intro ι N hInf
  exact hP (Module.finrank K V) V rfl N hInf

/-- A submodule of a cofinitely generated module (for the trivial torsion
theory) is cofinitely generated. This is the case `τ = ξ` of
Proposition 18.4. -/
theorem cofinitelyGenerated_of_submodule
    {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (hM : IsCofinitelyGenerated R M) (N : Submodule R M) :
    IsCofinitelyGenerated R ↥N := by
  classical
  intro ι A hA
  by_cases hne : Nonempty ι
  · obtain ⟨i0⟩ := hne
    let B : ι → Submodule R M := fun i => Submodule.map N.subtype (A i)
    have hB : (⨅ i, B i) = ⊥ := by
      ext x
      constructor
      · intro hx
        rw [Submodule.mem_iInf] at hx
        have hxN : x ∈ N := by
          obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp (hx i0)
          exact hy ▸ y.2
        have hmem : (⟨x, hxN⟩ : ↥N) ∈ (⨅ i, A i) := by
          rw [Submodule.mem_iInf]
          intro i
          obtain ⟨y, hyA, hyx⟩ := Submodule.mem_map.mp (hx i)
          have hy : (⟨x, hxN⟩ : ↥N) = y := Subtype.ext hyx.symm
          rw [hy]
          exact hyA
        rw [hA, Submodule.mem_bot R] at hmem
        exact congrArg Subtype.val hmem
      · intro hx
        rw [Submodule.mem_bot R] at hx
        rw [hx]
        exact Submodule.zero_mem _
    obtain ⟨s, hs⟩ := hM B hB
    refine ⟨s, ?_⟩
    ext x
    constructor
    · intro hx
      rw [Submodule.mem_bot R]
      have hmem : (x : M) ∈ (⨅ i ∈ s, B i) := by
        rw [Submodule.mem_iInf]
        intro i
        rw [Submodule.mem_iInf]
        intro hi
        have hxA : x ∈ A i := by
          have hx' : x ∈ (⨅ i ∈ s, A i) := hx
          rw [Submodule.mem_iInf] at hx'
          have hx'' : x ∈ (⨅ (_ : i ∈ s), A i) := hx' i
          rw [Submodule.mem_iInf] at hx''
          exact hx'' hi
        exact Submodule.mem_map.mpr ⟨x, hxA, rfl⟩
      rw [hs, Submodule.mem_bot R] at hmem
      exact Subtype.ext hmem
    · intro hx
      rw [Submodule.mem_bot R] at hx
      rw [hx]
      exact Submodule.zero_mem _
  · have hne' : IsEmpty ι := not_nonempty_iff.mp hne
    have hsub : Subsingleton ↥N := by
      refine ⟨fun x y => ?_⟩
      have hxmem : x ∈ (⨅ i, A i) := by
        rw [Submodule.mem_iInf]
        intro i
        exact (IsEmpty.false i).elim
      have hymem : y ∈ (⨅ i, A i) := by
        rw [Submodule.mem_iInf]
        intro i
        exact (IsEmpty.false i).elim
      rw [hA, Submodule.mem_bot R] at hxmem hymem
      rw [hxmem, hymem]
    refine ⟨∅, ?_⟩
    exact Subsingleton.elim _ _

end TorsionBook.Chapter18
