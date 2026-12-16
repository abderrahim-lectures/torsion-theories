import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Torsion Theories — Chapter 30, Lean companion

This file contains formalized definitions and lemmas for Chapter 30.
Each declaration matches a Lean tag tag in the LaTeX chapter.
-/


namespace TorsionBook.Chapter30

universe u v

variable {R : Type u} [CommRing R]

/-- The map `δ_M : M → Hom_R(I, M)` of Proposition 30.6, sending `m` to the
map `a ↦ a • m`. -/
def deltaMap (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] (I →ₗ[R] M) where
  toFun m :=
    { toFun := fun a => (a : R) • m
      map_add' := by intro a b; simp [add_smul]
      map_smul' := by intro r a; simp [smul_smul] }
  map_add' := by intro m n; ext a; simp [smul_add]
  map_smul' := by intro r m; ext a; simp [smul_smul, mul_comm]

theorem mem_ker_deltaMap_iff (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] (m : M) :
    m ∈ LinearMap.ker (deltaMap I M) ↔ ∀ a : I, (a : R) • m = 0 := by
  change deltaMap I M m = 0 ↔ ∀ a : I, (a : R) • m = 0
  constructor
  · intro h a
    have := DFunLike.congr_fun h a
    simpa [deltaMap] using this
  · intro h
    ext a
    exact h a

/-- An ideal `I` is `M`-regular when every nonzero `m ∈ M` has `a ∈ I` with
`a • m ≠ 0`; by Corollary 30.7 this is the same as `M` being
`ξ(R/I)`-torsionfree. -/
def IsMRegular (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, m ≠ 0 → ∃ a : R, a ∈ I ∧ a • m ≠ 0

theorem deltaMap_injective_iff (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    Function.Injective (deltaMap I M) ↔ IsMRegular I M := by
  constructor
  · intro hinj m hm
    by_contra h
    push Not at h
    have hzero : deltaMap I M m = 0 := by
      ext a
      exact h (a : R) a.2
    have hmzero : m = 0 := hinj (by rw [hzero, map_zero])
    exact hm hmzero
  · intro hreg
    rw [injective_iff_map_eq_zero]
    intro m hm
    by_contra hne
    obtain ⟨a, ha, ham⟩ := hreg m hne
    have hzero := DFunLike.congr_fun hm ⟨a, ha⟩
    simp [deltaMap] at hzero
    exact ham hzero

theorem isMRegular_iff_span_smul (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    IsMRegular I M ↔
      ∀ m : M, m ≠ 0 → I • Submodule.span R ({m} : Set M) ≠ ⊥ := by
  constructor
  · intro hreg m hm hbot
    obtain ⟨a, ha, ham⟩ := hreg m hm
    have hmem : a • m ∈ I • Submodule.span R ({m} : Set M) :=
      (Submodule.mem_smul_span_singleton).mpr ⟨a, ha, rfl⟩
    rw [hbot] at hmem
    exact ham ((Submodule.mem_bot R).mp hmem)
  · intro hspan m hm
    have hne : I • Submodule.span R ({m} : Set M) ≠ ⊥ := hspan m hm
    by_contra h
    push Not at h
    apply hne
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_span_singleton).mp hx
    exact h a ha

theorem isMRegular_top (M : Type v) [AddCommGroup M] [Module R M] :
    IsMRegular (⊤ : Ideal R) M := by
  intro m hm
  exact ⟨1, Submodule.mem_top, by simpa using hm⟩

theorem isMRegular_mono {H I : Ideal R} (hHI : H ≤ I) (M : Type v)
    [AddCommGroup M] [Module R M] (h : IsMRegular H M) : IsMRegular I M := by
  intro m hm
  obtain ⟨a, ha, ham⟩ := h m hm
  exact ⟨a, hHI ha, ham⟩

theorem isMRegular_inf {I H : Ideal R} (M : Type v) [AddCommGroup M]
    [Module R M] (hI : IsMRegular I M) (hH : IsMRegular H M) :
    IsMRegular (I ⊓ H) M := by
  intro m hm
  obtain ⟨a, ha, ham⟩ := hI m hm
  obtain ⟨b, hb, hbam⟩ := hH (a • m) ham
  refine ⟨b * a, ⟨I.mul_mem_left b ha, H.mul_mem_right a hb⟩, ?_⟩
  rwa [mul_smul]

theorem isMRegular_mul {I H : Ideal R} (M : Type v) [AddCommGroup M]
    [Module R M] (hI : IsMRegular I M) (hH : IsMRegular H M) :
    IsMRegular (H * I) M := by
  intro m hm
  obtain ⟨a, ha, ham⟩ := hI m hm
  obtain ⟨b, hb, hbam⟩ := hH (a • m) ham
  refine ⟨b * a, Ideal.mul_mem_mul hb ha, ?_⟩
  rwa [mul_smul]

theorem isMRegular_submodule {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] (N : Submodule R M) (h : IsMRegular I M) :
    IsMRegular I N := by
  intro x hx
  have hxM : (x : M) ≠ 0 := by
    intro h0
    exact hx (Subtype.ext h0)
  obtain ⟨a, ha, ham⟩ := h x hxM
  refine ⟨a, ha, ?_⟩
  intro h0
  apply ham
  exact congrArg Subtype.val h0

theorem isMRegular_of_quotient {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] (N : Submodule R M) (hN : IsMRegular I N)
    (hQ : IsMRegular I (M ⧸ N)) : IsMRegular I M := by
  intro m hm
  by_cases hmN : m ∈ N
  · have hx : (⟨m, hmN⟩ : N) ≠ 0 := by
      intro h0
      exact hm (congrArg Subtype.val h0)
    obtain ⟨a, ha, ham⟩ := hN ⟨m, hmN⟩ hx
    refine ⟨a, ha, ?_⟩
    intro h0
    apply ham
    ext
    exact h0
  · have hq : Submodule.Quotient.mk (p := N) m ≠ 0 := by
      intro h0
      exact hmN ((Submodule.Quotient.mk_eq_zero N).mp h0)
    obtain ⟨a, ha, haq⟩ := hQ (Submodule.Quotient.mk (p := N) m) hq
    refine ⟨a, ha, ?_⟩
    intro h0
    apply haq
    rw [← Submodule.Quotient.mk_smul N a m, h0]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.zero_mem N)

end TorsionBook.Chapter30
