import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Chapter 57

An abstract model of the support filtration defining the `τ`-dimension
of Proposition 57.6 and of the `τ`-fundamental modules of Proposition
57.9.  The concrete prime torsion theories are replaced by an abstract
support filtration `SupportFiltration`.
-/

universe u v

noncomputable section

namespace TorsionBook.Chapter57

/-- Data for a support filtration: a monotone family of subsets `P i`
of a set `X`, a support `supp M` for each module `M`, compatible with
isomorphisms and short exact sequences, and each support is contained
in some `P i`. -/
structure SupportFiltration (R : Type u) [Ring R] where
  X : Type v
  P : Ordinal.{v} → Set X
  P_mono : Monotone P
  supp : ∀ {M : Type v} [AddCommGroup M] [Module R M], Set X
  supp_iso : ∀ {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N],
    (M ≃ₗ[R] N) → supp (M := M) = supp (M := N)
  supp_quot : ∀ {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M),
    supp (M := M) = supp (M := N) ∪ supp (M := M ⧸ N)
  dim_exists : ∀ {M : Type v} [AddCommGroup M] [Module R M],
    ∃ i : Ordinal.{v}, supp (M := M) ⊆ P i

namespace SupportFiltration

variable {R : Type u} [Ring R] (D : SupportFiltration R)

/-- The dimension of a module: the least ordinal `i` with
`supp M ⊆ P i`. -/
def dim {M : Type v} [AddCommGroup M] [Module R M] : Ordinal.{v} :=
  sInf {i | D.supp (M := M) ⊆ D.P i}

/-- The defining property of the dimension. -/
theorem dim_le_iff {M : Type v} [AddCommGroup M] [Module R M]
    (i : Ordinal.{v}) :
    D.dim (M := M) ≤ i ↔ D.supp (M := M) ⊆ D.P i := by
  constructor
  · intro hle x hx
    have hxP : x ∈ D.P (D.dim (M := M)) := by
      have hne : {j | D.supp (M := M) ⊆ D.P j}.Nonempty := D.dim_exists
      exact csInf_mem hne hx
    exact D.P_mono hle hxP
  · intro hsub
    exact csInf_le (OrderBot.bddBelow _) hsub

/-- The dimension is invariant under linear isomorphism. -/
theorem dim_iso {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    D.dim (M := M) = D.dim (M := N) := by
  apply le_antisymm
  · rw [D.dim_le_iff (M := M)]
    intro x hx
    have hx' : x ∈ D.supp (M := N) := by
      rw [← D.supp_iso e]
      exact hx
    exact (D.dim_le_iff (M := N) (D.dim (M := N))).1 le_rfl hx'
  · rw [D.dim_le_iff (M := N)]
    intro x hx
    have hx' : x ∈ D.supp (M := M) := by
      rw [D.supp_iso e]
      exact hx
    exact (D.dim_le_iff (M := M) (D.dim (M := M))).1 le_rfl hx'

/-- Proposition 57.6: the dimension of a module is the supremum of the
dimension of a submodule and the dimension of its quotient. -/
theorem dim_quotient_sup {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    D.dim (M := M) = max (D.dim (M := N)) (D.dim (M := M ⧸ N)) := by
  apply le_antisymm
  · rw [D.dim_le_iff (M := M)]
    intro x hx
    have hx' : x ∈ D.supp (M := N) ∪ D.supp (M := M ⧸ N) := by
      rw [← D.supp_quot N]
      exact hx
    rcases hx' with hxN | hxQ
    · exact D.P_mono (le_max_left _ _)
        ((D.dim_le_iff (M := N) _).1 le_rfl hxN)
    · exact D.P_mono (le_max_right _ _)
        ((D.dim_le_iff (M := M ⧸ N) _).1 le_rfl hxQ)
  · apply max_le
    · rw [D.dim_le_iff (M := N)]
      intro x hx
      have hxM : x ∈ D.supp (M := M) := by
        rw [D.supp_quot N]
        exact Or.inl hx
      exact (D.dim_le_iff (M := M) _).1 le_rfl hxM
    · rw [D.dim_le_iff (M := M ⧸ N)]
      intro x hx
      have hxM : x ∈ D.supp (M := M) := by
        rw [D.supp_quot N]
        exact Or.inr hx
      exact (D.dim_le_iff (M := M) _).1 le_rfl hxM

/-- A submodule never has larger dimension than its ambient module. -/
theorem dim_sub_le {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : D.dim (M := N) ≤ D.dim (M := M) := by
  have h := D.dim_quotient_sup N
  rw [h]
  exact le_max_left _ _

/-- If a module injects into another, its dimension is at most the
dimension of the target. -/
theorem dim_le_of_injective {A M : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (f : A →ₗ[R] M)
    (hf : Function.Injective f) : D.dim (M := A) ≤ D.dim (M := M) := by
  let e : A ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  calc D.dim (M := A) = D.dim (M := LinearMap.range f) := D.dim_iso e
    _ ≤ D.dim (M := M) := D.dim_sub_le (LinearMap.range f)

/-- A module is cocritical when every nonzero map from a submodule to
the module is injective (Proposition 14.25(3) of Golan). -/
def IsCocritical (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Submodule R M) (f : N →ₗ[R] M), f ≠ 0 → Function.Injective f

/-- The dimension condition of a `τ`-fundamental module:
`dim(M/N) < dim M` for every nonzero submodule `N`. -/
def IsFundamental {M : Type v} [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, N ≠ ⊥ → D.dim (M := M ⧸ N) < D.dim (M := M)

/-- Every nonzero submodule of a fundamental module has the same
dimension as the ambient module. -/
theorem dim_submodule_eq_of_isFundamental {M : Type v} [AddCommGroup M]
    [Module R M] (hM : D.IsFundamental (M := M)) (N : Submodule R M)
    (hN : N ≠ ⊥) : D.dim (M := N) = D.dim (M := M) := by
  have hsup : D.dim (M := M) =
      max (D.dim (M := N)) (D.dim (M := M ⧸ N)) := D.dim_quotient_sup N
  have hquot : D.dim (M := M ⧸ N) < D.dim (M := M) := hM N hN
  have hle : D.dim (M := N) ≤ D.dim (M := M) := by
    rw [hsup]
    exact le_max_left _ _
  refine le_antisymm hle ?_
  by_contra hnot
  have hlt : D.dim (M := N) < D.dim (M := M) := lt_of_not_ge hnot
  have hmax_lt : max (D.dim (M := N)) (D.dim (M := M ⧸ N)) <
      D.dim (M := M) := max_lt hlt hquot
  rw [hsup] at hmax_lt
  exact lt_irrefl _ hmax_lt

/-- Proposition 57.9 (closure under submodules): a nonzero submodule of
a fundamental module is fundamental. -/
theorem isFundamental_submodule {M : Type v} [AddCommGroup M] [Module R M]
    (hM : D.IsFundamental (M := M)) {N : Submodule R M} (hN : N ≠ ⊥) :
    D.IsFundamental (M := N) := by
  intro L hL
  let Lm : Submodule R M := L.map N.subtype
  have hLm_ne : Lm ≠ ⊥ := by
    intro hbot
    apply hL
    rw [eq_bot_iff]
    intro x hx
    have hxLm : (x : M) ∈ Lm := Submodule.mem_map_of_mem hx
    rw [hbot] at hxLm
    exact Subtype.ext (by simpa using hxLm)
  have hdim_Lm : D.dim (M := M ⧸ Lm) < D.dim (M := M) := hM Lm hLm_ne
  have hdimN : D.dim (M := N) = D.dim (M := M) :=
    D.dim_submodule_eq_of_isFundamental hM N hN
  let f : N →ₗ[R] M ⧸ Lm := (Submodule.mkQ Lm).comp N.subtype
  have hker : f.ker = L := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have hx' : (Submodule.mkQ Lm) (x : M) = 0 := hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
      rcases hx' with ⟨l, hl, hlx⟩
      have : l = x := Subtype.ext hlx
      exact this ▸ hl
    · intro hx
      rw [LinearMap.mem_ker]
      change (Submodule.mkQ Lm) (x : M) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, hx, rfl⟩
  let g : N ⧸ L →ₗ[R] M ⧸ Lm := Submodule.liftQ L f (by rw [hker])
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot L f (by rw [hker]) (by rw [hker])
  have hdim_le : D.dim (M := N ⧸ L) ≤ D.dim (M := M ⧸ Lm) :=
    D.dim_le_of_injective g hg_inj
  calc D.dim (M := N ⧸ L) ≤ D.dim (M := M ⧸ Lm) := hdim_le
    _ < D.dim (M := M) := hdim_Lm
    _ = D.dim (M := N) := hdimN.symm

/-- Proposition 57.9 (cocriticality): every fundamental module is
cocritical. -/
theorem isCocritical_of_isFundamental {M : Type v} [AddCommGroup M]
    [Module R M] (hM : D.IsFundamental (M := M)) :
    IsCocritical (R := R) (M := M) := by
  intro N f hf
  by_contra hnot
  have hker_ne : f.ker ≠ ⊥ := by
    intro hbot
    exact hnot (LinearMap.ker_eq_bot.mp hbot)
  have hrange_ne : LinearMap.range f ≠ ⊥ := by
    intro hbot
    apply hf
    ext x
    have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
    rw [hbot] at hx
    simpa using hx
  have hN : N ≠ ⊥ := by
    intro hbot
    apply hf
    ext x
    have hx0 : (x : M) = 0 := by
      have hxN : (x : M) ∈ (⊥ : Submodule R M) := by
        rw [← hbot]
        exact x.2
      simpa using hxN
    have hx : x = 0 := Subtype.ext hx0
    simp [hx]
  have hNfund : D.IsFundamental (M := N) := D.isFundamental_submodule hM hN
  have hlt : D.dim (M := N ⧸ f.ker) < D.dim (M := N) :=
    hNfund f.ker hker_ne
  have hiso : D.dim (M := N ⧸ f.ker) =
      D.dim (M := LinearMap.range f) :=
    D.dim_iso (LinearMap.quotKerEquivRange f)
  have hrange : D.dim (M := LinearMap.range f) = D.dim (M := M) :=
    D.dim_submodule_eq_of_isFundamental hM (LinearMap.range f) hrange_ne
  have hNeq : D.dim (M := N) = D.dim (M := M) :=
    D.dim_submodule_eq_of_isFundamental hM N hN
  rw [hiso, hrange, hNeq] at hlt
  exact lt_irrefl _ hlt

end SupportFiltration

end TorsionBook.Chapter57

end
