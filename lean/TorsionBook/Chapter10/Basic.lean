import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Chapter 10: Absolutely pure modules

Lean companion for Chapter 10 of Golan's *Torsion Theories*.
-/

universe u

namespace TorsionBook.Chapter10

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

/-- A module `M` is τ-injective when every map from a submodule `N'` of
`N` with τ-torsion quotient `N / N'` extends to a map from `N` to `M`. -/
def IsInjective (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module R N] (N' : Submodule R N),
    IsTorsion τ (N ⧸ N') → ∀ g : N' →ₗ[R] M,
      ∃ h : N →ₗ[R] M, h.comp N'.subtype = g

/-- A module is absolutely τ-pure when it is τ-torsionfree and
τ-injective. -/
def IsAbsolutelyPure (τ : TorsionTheory R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  IsTorsionfree τ M ∧ IsInjective τ M

/-- A linear map from a τ-torsion module to a τ-torsionfree module is
zero. -/
theorem map_eq_zero_of_isTorsion (τ : TorsionTheory R) {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (f : A →ₗ[R] B) (hA : IsTorsion τ A) (hB : IsTorsionfree τ B) :
    f = 0 := by
  have hmap : (τ.T A).map f ≤ τ.T B := τ.map_le f
  rw [show τ.T A = ⊤ from hA, Submodule.map_top,
    show τ.T B = ⊥ from hB] at hmap
  apply LinearMap.ext
  intro x
  have hx : f x ∈ (⊥ : Submodule R B) := hmap ⟨x, rfl⟩
  exact (Submodule.mem_bot R).mp hx

/-- The unique extension property of Proposition 10.1(4). -/
def HasUniqueDenseExtension (τ : TorsionTheory R) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module R N] (N' : Submodule R N),
    IsTorsion τ (N ⧸ N') → ∀ g : N' →ₗ[R] M,
      ∃! h : N →ₗ[R] M, h.comp N'.subtype = g

/-- Proposition 10.1: a module is absolutely τ-pure if and only if maps from
τ-dense submodules extend uniquely. -/
theorem absolutelyPure_iff_unique_extension (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] :
    IsAbsolutelyPure τ M ↔ HasUniqueDenseExtension τ M := by
  constructor
  · rintro ⟨hfree, hinj⟩
    intro N _ _ N' hN' g
    obtain ⟨h, hh⟩ := hinj N' hN' g
    refine ⟨h, hh, ?_⟩
    intro h' hh'
    have hcomp : (h' - h).comp N'.subtype = 0 := by
      apply LinearMap.ext
      intro x
      have hx' : h' x = g x := LinearMap.congr_fun hh' x
      have hx : h x = g x := LinearMap.congr_fun hh x
      change h' x - h x = 0
      rw [hx', hx, sub_self]
    have hker : N' ≤ LinearMap.ker (h' - h) := by
      intro x hx
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hcomp ⟨x, hx⟩
    let q : (N ⧸ N') →ₗ[R] M := Submodule.liftQ N' (h' - h) hker
    have hq : q = 0 := map_eq_zero_of_isTorsion τ q hN' hfree
    have hcomp2 : q.comp N'.mkQ = h' - h := Submodule.liftQ_mkQ N' (h' - h) hker
    have hzero : h' - h = 0 := by
      rw [← hcomp2, hq, LinearMap.zero_comp]
    exact sub_eq_zero.mp hzero
  · intro hunique
    have hinj : IsInjective τ M := by
      intro N _ _ N' hN' g
      obtain ⟨h, hh, _⟩ := hunique N' hN' g
      exact ⟨h, hh⟩
    have hfree : IsTorsionfree τ M := by
      have htop : IsTorsion τ (τ.T M) := τ.idem M
      have hquot : IsTorsion τ ((τ.T M) ⧸ (⊥ : Submodule R (τ.T M))) :=
        isTorsion_quot τ (⊥ : Submodule R (τ.T M)) htop
      obtain ⟨h₀, h₀prop, h₀uniq⟩ :=
        hunique (⊥ : Submodule R (τ.T M)) hquot
          (0 : (⊥ : Submodule R (τ.T M)) →ₗ[R] M)
      have hzero_ext : (0 : (τ.T M) →ₗ[R] M).comp
          (⊥ : Submodule R (τ.T M)).subtype = 0 :=
        LinearMap.zero_comp _
      have hzero_eq : h₀ = 0 := (h₀uniq _ hzero_ext).symm
      have hsub_ext : (τ.T M).subtype.comp
          (⊥ : Submodule R (τ.T M)).subtype = 0 := by
        apply LinearMap.ext
        intro x
        have hx : (x : τ.T M) = 0 := (Submodule.mem_bot R).mp x.2
        change (x : M) = 0
        exact congrArg Subtype.val hx
      have hsub_eq : (τ.T M).subtype = h₀ := h₀uniq _ hsub_ext
      have hsub_zero : (τ.T M).subtype = 0 := by
        rw [hsub_eq, hzero_eq]
      unfold IsTorsionfree
      rw [eq_bot_iff]
      intro x hx
      have hx' : x = 0 := LinearMap.congr_fun hsub_zero ⟨x, hx⟩
      exact (Submodule.mem_bot R).mpr hx'
    exact ⟨hfree, hinj⟩

end TorsionBook.Chapter10
