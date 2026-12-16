import Mathlib.RingTheory.SimpleModule.Basic

/-! Chapter 25 of the torsion-theories rewrite: the relative socle.  The
blocks record the presocle as the sum of simple submodules and its
functoriality, the ordinary case of Proposition 25.6. -/

noncomputable section

namespace TorsionBook.Chapter25

universe u v w

/-- The presocle of a module is the sum of all its simple submodules. -/
def presocle (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] : Submodule R M :=
  sSup {S : Submodule R M | IsSimpleModule R S}

/-- A linear map sends the presocle into the presocle: the ordinary case of
the statement that the relative socle is a subfunctor of the identity. -/
theorem map_presocle_le {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {N : Type w} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (presocle R M).map f ≤ presocle R N := by
  rw [Submodule.map_le_iff_le_comap]
  unfold presocle
  apply sSup_le
  intro S hS x hx
  haveI : IsSimpleModule R S := hS
  rw [Submodule.mem_comap]
  have hcases := LinearMap.injective_or_eq_zero (f.comp S.subtype)
  rcases hcases with hinj | hzero
  · let g : S →ₗ[R] N := f.comp S.subtype
    have hrange_simple : IsSimpleModule R g.range := by
      have e : g.range ≃ₗ[R] S := (LinearEquiv.ofInjective g hinj).symm
      exact IsSimpleModule.congr e
    have hle : g.range ≤ sSup {S : Submodule R N | IsSimpleModule R S} :=
      le_sSup hrange_simple
    exact hle ⟨⟨x, hx⟩, rfl⟩
  · have hfx : f x = 0 := by
      have hx' : (f.comp S.subtype) ⟨x, hx⟩ = 0 :=
        LinearMap.congr_fun hzero ⟨x, hx⟩
      simpa [LinearMap.comp_apply] using hx'
    rw [hfx]
    exact Submodule.zero_mem _

end TorsionBook.Chapter25
