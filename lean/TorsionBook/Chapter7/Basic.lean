import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Chapter 7: Cotorsionfree modules

Lean companion for Chapter 7 of Golan's *Torsion Theories*.
-/

universe u

namespace TorsionBook.Chapter7

/-- A torsion theory on left modules over a ring `R`. -/
structure TorsionTheory (R : Type u) [Ring R] where
  T : ∀ (M : Type u) [AddCommGroup M] [Module R M], Submodule R M
  map_le : ∀ {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N), (T M).map f ≤ T N
  idem : ∀ (M : Type u) [AddCommGroup M] [Module R M], T (T M) = ⊤
  quot : ∀ (M : Type u) [AddCommGroup M] [Module R M], T (M ⧸ T M) = ⊥
  comap_subtype : ∀ {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M), T N = (T M).comap N.subtype
  extension : ∀ {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M), T N = ⊤ → T (M ⧸ N) = ⊤ → T M = ⊤

variable {R : Type u} [Ring R]

/-- A module is τ-torsion when it equals its torsion submodule. -/
def IsTorsion (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  τ.T M = ⊤

/-- A module is τ-torsionfree when its torsion submodule is zero. -/
def IsTorsionfree (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  τ.T M = ⊥

/-- A quotient of a τ-torsion module is τ-torsion. -/
theorem isTorsion_quot (τ : TorsionTheory R) {M : Type u} [AddCommGroup M]
    [Module R M] (N : Submodule R M) (hM : IsTorsion τ M) :
    IsTorsion τ (M ⧸ N) := by
  unfold IsTorsion at hM ⊢
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  have hmap : (τ.T M).map N.mkQ ≤ τ.T (M ⧸ N) := τ.map_le N.mkQ
  have hx : x ∈ τ.T M := by rw [hM]; exact Submodule.mem_top
  exact hmap ⟨x, hx, rfl⟩

/-- A submodule of a τ-torsion module is τ-torsion. -/
theorem isTorsion_submodule (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hM : IsTorsion τ M) : IsTorsion τ N := by
  unfold IsTorsion at hM ⊢
  rw [τ.comap_subtype N, hM]
  exact (Submodule.comap_subtype_eq_top (p := N) (p' := ⊤)).2 le_top

/-- A τ-cotorsionfree module has no nonzero map to a τ-torsion module. -/
def IsCotorsionfree (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module R N], IsTorsion τ N →
    ∀ f : M →ₗ[R] N, f = 0

/-- Proposition 7.2: a homomorphic image of a τ-cotorsionfree module is
τ-cotorsionfree. -/
theorem isCotorsionfree_of_surjective (τ : TorsionTheory R) {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hM : IsCotorsionfree τ M) : IsCotorsionfree τ N := by
  intro W _ _ hW g
  have hzero : g.comp f = 0 := hM hW (g.comp f)
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact LinearMap.congr_fun hzero x

/-- Proposition 7.2: an extension of τ-cotorsionfree modules is
τ-cotorsionfree. -/
theorem isCotorsionfree_of_quotient (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hN : IsCotorsionfree τ N) (hQ : IsCotorsionfree τ (M ⧸ N)) :
    IsCotorsionfree τ M := by
  intro W _ _ hW f
  have hker : N ≤ LinearMap.ker f := by
    intro x hx
    have hrest : f.comp N.subtype = 0 := hN hW (f.comp N.subtype)
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hrest ⟨x, hx⟩)
  let g : (M ⧸ N) →ₗ[R] W := Submodule.liftQ N f hker
  have hg : g = 0 := hQ hW g
  have hcomp : g.comp N.mkQ = f := Submodule.liftQ_mkQ N f hker
  rw [← hcomp, hg, LinearMap.zero_comp]

/-- A submodule `N` is small in `M` when `N + N' = M` forces `N' = M`. -/
def IsSmall {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ N' : Submodule R M, N ⊔ N' = ⊤ → N' = ⊤

/-- Proposition 7.6: every τ-torsion submodule of a τ-cotorsionfree module
is small. -/
theorem isSmall_of_isCotorsionfree (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hN : IsTorsion τ N) (hM : IsCotorsionfree τ M) : IsSmall N := by
  intro N' hsup
  have hrange : LinearMap.range (N'.mkQ.comp N.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact (Submodule.map_mkQ_eq_top (p := N') (p' := N)).2
      (by rw [sup_comm]; exact hsup)
  have hmap := τ.map_le (N'.mkQ.comp N.subtype)
  rw [show τ.T N = ⊤ from hN, Submodule.map_top, hrange] at hmap
  have hT : IsTorsion τ (M ⧸ N') := eq_top_iff.mpr hmap
  have hzero : N'.mkQ = 0 := hM hT N'.mkQ
  rw [eq_top_iff]
  intro x _
  have hx : N'.mkQ x = 0 := LinearMap.congr_fun hzero x
  exact (Submodule.Quotient.mk_eq_zero (p := N')).mp hx

/-- The direct sum of two τ-cotorsionfree modules is τ-cotorsionfree. -/
theorem isCotorsionfree_prod (τ : TorsionTheory R) {M₁ M₂ : Type u}
    [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
    (h₁ : IsCotorsionfree τ M₁) (h₂ : IsCotorsionfree τ M₂) :
    IsCotorsionfree τ (M₁ × M₂) := by
  intro W _ _ hW f
  have h1 : f.comp (LinearMap.inl R M₁ M₂) = 0 :=
    h₁ hW (f.comp (LinearMap.inl R M₁ M₂))
  have h2 : f.comp (LinearMap.inr R M₁ M₂) = 0 :=
    h₂ hW (f.comp (LinearMap.inr R M₁ M₂))
  apply LinearMap.ext
  intro x
  rcases x with ⟨x₁, x₂⟩
  have e1 : f (x₁, 0) = 0 := LinearMap.congr_fun h1 x₁
  have e2 : f (0, x₂) = 0 := LinearMap.congr_fun h2 x₂
  have hx : (x₁, x₂) = (x₁, 0) + (0, x₂) := by
    ext
    · exact (add_zero x₁).symm
    · exact (zero_add x₂).symm
  have hadd : f ((x₁, 0) + (0, x₂)) = 0 := by
    rw [map_add, e1, e2, add_zero]
  rw [hx]
  exact hadd

end TorsionBook.Chapter7
