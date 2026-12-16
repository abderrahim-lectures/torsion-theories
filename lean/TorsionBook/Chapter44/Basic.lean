import Mathlib

namespace TorsionBook.Chapter44

universe u v

/-- A family of left ideals of a ring R satisfying the closure properties of a
Gabriel filter. -/
structure GabrielFilter (R : Type u) [Ring R] where
  dense : Submodule R R → Prop
  top_dense : dense ⊤
  upward : ∀ {I J : Submodule R R}, I ≤ J → dense I → dense J
  inter : ∀ {I J : Submodule R R}, dense I → dense J → dense (I ⊓ J)

/-- A left R-module M is τ-torsion if every element of M is killed by a
τ-dense left ideal of R. -/
def IsTorsion {R : Type u} [Ring R] (F : GabrielFilter R)
    (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, ∃ I : Submodule R R, F.dense I ∧ ∀ r : I, (r : R) • m = 0

/-- A left R-module M is τ-torsionfree if no nonzero element of M is killed by
a τ-dense left ideal of R. -/
def IsTorsionFree {R : Type u} [Ring R] (F : GabrielFilter R)
    (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, m ≠ 0 → ¬ ∃ I : Submodule R R, F.dense I ∧ ∀ r : I, (r : R) • m = 0

/-- A submodule of a τ-torsionfree module is τ-torsionfree. -/
theorem isTorsionFree_submodule {R : Type u} [Ring R] {F : GabrielFilter R}
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsTorsionFree F M)
    (N : Submodule R M) : IsTorsionFree F N := by
  intro x hx hI
  obtain ⟨I, hdense, hann⟩ := hI
  apply hM (x : M) (fun hx0 => hx (Subtype.ext hx0))
  refine ⟨I, hdense, ?_⟩
  intro r
  exact congrArg Subtype.val (hann r)

/-- Two R-linear maps from R to a τ-torsionfree module that agree on a dense
left ideal are equal. -/
theorem eq_of_agree_on_dense {R : Type u} [Ring R] {F : GabrielFilter R}
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsTorsionFree F M)
    {I : Submodule R R} (hI : F.dense I) (f g : R →ₗ[R] M)
    (hfg : ∀ x : I, f (x : R) = g (x : R)) : f = g := by
  have hzero : (f - g) 1 = 0 := by
    by_contra hne
    apply hM ((f - g) 1) hne
    refine ⟨I, hI, ?_⟩
    intro r
    have hr : (f - g) (r : R) = 0 := by
      rw [LinearMap.sub_apply, hfg r, sub_self]
    have hs : (r : R) • (f - g) 1 = (f - g) (r : R) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hs, hr]
  apply LinearMap.ext
  intro r
  have hrg : (f - g) r = r • (f - g) 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hz : (f - g) r = 0 := by rw [hrg, hzero, smul_zero]
  have : f r - g r = 0 := by simpa using hz
  exact sub_eq_zero.mp this

end TorsionBook.Chapter44
