import Mathlib

namespace TorsionBook.Chapter43

universe u

/-- A family of left ideals of a ring R satisfying the closure properties of a
Gabriel filter. -/
structure GabrielFilter (R : Type u) [Ring R] where
  dense : Submodule R R → Prop
  top_dense : dense ⊤
  upward : ∀ {I J : Submodule R R}, I ≤ J → dense I → dense J
  inter : ∀ {I J : Submodule R R}, dense I → dense J → dense (I ⊓ J)

/-- The set A(τ) of elements a of R for which the principal left ideal Ra is
τ-dense in R (Golan, Chapter 43). -/
def A {R : Type u} [Ring R] (F : GabrielFilter R) : Set R :=
  {a | F.dense (Submodule.span R ({a} : Set R))}

/-- A torsion theory is principal if every dense left ideal contains a dense
principal left ideal. -/
def IsPrincipal {R : Type u} [Ring R] (F : GabrielFilter R) : Prop :=
  ∀ I : Submodule R R, F.dense I →
    ∃ a : R, a ∈ I ∧ F.dense (Submodule.span R ({a} : Set R))

/-- The identity element of R lies in A(τ). -/
theorem one_mem_A {R : Type u} [Ring R] (F : GabrielFilter R) : (1 : R) ∈ A F := by
  change F.dense (Submodule.span R ({1} : Set R))
  have htop : Submodule.span R ({1} : Set R) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
  rw [htop]
  exact F.top_dense

/-- If ab lies in A(τ), then b lies in A(τ) (Golan, Chapter 43). -/
theorem mem_A_of_mul_mem_A {R : Type u} [Ring R] (F : GabrielFilter R) {a b : R}
    (h : a * b ∈ A F) : b ∈ A F := by
  change F.dense (Submodule.span R ({a * b} : Set R)) at h
  change F.dense (Submodule.span R ({b} : Set R))
  refine F.upward ?_ h
  refine Submodule.span_le.mpr ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact Submodule.mem_span_singleton.mpr ⟨a, by simp [smul_eq_mul]⟩

/-- Every principal torsion theory is of finite type (Golan, Chapter 43). -/
theorem principal_imp_finiteType {R : Type u} [Ring R] (F : GabrielFilter R)
    (h : IsPrincipal F) :
    ∀ I : Submodule R R, F.dense I →
      ∃ s : Finset R, Submodule.span R (s : Set R) ≤ I ∧
        F.dense (Submodule.span R (s : Set R)) := by
  intro I hI
  obtain ⟨a, haI, hdense⟩ := h I hI
  refine ⟨{a}, ?_, ?_⟩
  · rw [Finset.coe_singleton]
    exact (Submodule.span_singleton_le_iff_mem a I).mpr haI
  · simpa using hdense

end TorsionBook.Chapter43
