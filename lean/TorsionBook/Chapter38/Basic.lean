import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! Chapter 38 of the torsion-theories rewrite: the forward direction of
Proposition 38.12.  If every linear map from the quotient `R/L` to a module
`M` is zero, then the submodule `L M` is large in `M`. -/

noncomputable section

namespace TorsionBook.Chapter38

variable {R : Type*} [CommRing R]

/-- The submodule of `M` spanned by all products `a • x` with `a ∈ L`. -/
def idealMul {M : Type*} [AddCommGroup M] [Module R M]
    (L : Ideal R) (N : Submodule R M) : Submodule R M :=
  Submodule.span R {m | ∃ a ∈ L, ∃ x ∈ N, a • x = m}

/-- Every product `a • x` with `a ∈ L` and `x ∈ N` lies in `L N`. -/
lemma smul_mem_idealMul {M : Type*} [AddCommGroup M] [Module R M]
    (L : Ideal R) {N : Submodule R M} {a : R} (ha : a ∈ L)
    {x : M} (hx : x ∈ N) : a • x ∈ idealMul L N := by
  exact Submodule.subset_span ⟨a, ha, x, hx, rfl⟩

/-- A submodule `N` is large in `M` when it meets every nonzero submodule. -/
def IsLarge {M : Type*} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ K : Submodule R M, K ≠ ⊥ → N ⊓ K ≠ ⊥

/-- If there is no nonzero map `R/L → M`, then `L M` is large in `M`.
This is the first half of Proposition 38.12. -/
theorem idealMul_large_of_no_hom {M : Type*} [AddCommGroup M] [Module R M]
    (L : Ideal R)
    (hHom : ∀ f : R ⧸ (L : Submodule R R) →ₗ[R] M, f = 0) :
    IsLarge (idealMul L (⊤ : Submodule R M)) := by
  intro K hK
  by_contra hbot
  have hdisj : ∀ x ∈ K, x = 0 := by
    intro x hx
    by_contra hx0
    let φ : R →ₗ[R] M :=
      { toFun := fun r => r • x
        map_add' := fun r s => add_smul r s x
        map_smul' := fun r s => by
          simp [smul_smul] }
    have hxker : ∀ a ∈ L, a • x = 0 := by
      intro a ha
      by_contra hax
      have hmem : a • x ∈ K ⊓ idealMul L (⊤ : Submodule R M) :=
        ⟨K.smul_mem a hx, smul_mem_idealMul L ha Submodule.mem_top⟩
      have hmem' : a • x ∈ idealMul L (⊤ : Submodule R M) ⊓ K :=
        ⟨hmem.2, hmem.1⟩
      rw [hbot] at hmem'
      exact hax (by simpa using hmem')
    have hLker : (L : Submodule R R) ≤ LinearMap.ker φ := by
      intro a ha
      exact hxker a ha
    let α : (R ⧸ (L : Submodule R R)) →ₗ[R] M :=
      Submodule.liftQ (L : Submodule R R) φ hLker
    have hα0 : α = 0 := hHom α
    have h1 : α (Submodule.Quotient.mk (1 : R)) = x := by
      change (Submodule.liftQ (L : Submodule R R) φ hLker)
        (Submodule.Quotient.mk (1 : R)) = x
      rw [Submodule.liftQ_apply]
      simp [φ]
    have h0 : α (Submodule.Quotient.mk (1 : R)) = 0 := by
      rw [hα0]
      rfl
    rw [h1] at h0
    exact hx0 h0
  apply hK
  apply le_antisymm
  · intro x hx
    exact hdisj x hx
  · exact bot_le

end TorsionBook.Chapter38

end
