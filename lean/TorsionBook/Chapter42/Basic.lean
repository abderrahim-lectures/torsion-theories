import Mathlib

namespace TorsionBook.Chapter42

universe u

/-- A family of left ideals of a ring R satisfying the closure properties of a
Gabriel filter. -/
structure GabrielFilter (R : Type u) [Ring R] where
  dense : Submodule R R → Prop
  top_dense : dense ⊤
  upward : ∀ {I J : Submodule R R}, I ≤ J → dense I → dense J
  inter : ∀ {I J : Submodule R R}, dense I → dense J → dense (I ⊓ J)

/-- A torsion theory is of finite type if every dense left ideal has a
finitely generated dense subideal. -/
def IsFiniteType {R : Type u} [Ring R] (F : GabrielFilter R) : Prop :=
  ∀ I : Submodule R R, F.dense I →
    ∃ s : Finset R, Submodule.span R (s : Set R) ≤ I ∧
      F.dense (Submodule.span R (s : Set R))

/-- The finite-subfamily property for dense unions of left ideals
(Proposition 42.9(4)). -/
def HasFiniteUnionProperty {R : Type u} [Ring R] (F : GabrielFilter R) : Prop :=
  ∀ {ι : Type u} (J : ι → Submodule R R), F.dense (⨆ i, J i) →
    ∃ s : Finset ι, F.dense (⨆ i ∈ s, J i)

/-- Finiteness of type is equivalent to the finite-subfamily property for
dense sums of left ideals (part of Proposition 42.9). -/
theorem finiteType_iff_finite_union {R : Type u} [Ring R] (F : GabrielFilter R) :
    IsFiniteType F ↔ HasFiniteUnionProperty F := by
  constructor
  · intro h ι J hdense
    classical
    obtain ⟨s, hs_le, hs_dense⟩ := h (⨆ i, J i) hdense
    let t : {x // x ∈ s} → Finset ι := fun x =>
      (Submodule.mem_iSup_iff_exists_finset.mp
        (hs_le (Submodule.subset_span (Finset.mem_coe.mpr x.2)))).choose
    have ht : ∀ x : {x // x ∈ s}, (x : R) ∈ ⨆ i ∈ t x, J i := fun x =>
      (Submodule.mem_iSup_iff_exists_finset.mp
        (hs_le (Submodule.subset_span (Finset.mem_coe.mpr x.2)))).choose_spec
    let T : Finset ι := s.attach.biUnion t
    have hsub : ∀ x : {x // x ∈ s}, t x ⊆ T := by
      intro x i hi
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ x, hi⟩
    have hle : ∀ x : {x // x ∈ s}, (⨆ i ∈ t x, J i) ≤ (⨆ i ∈ T, J i) := by
      intro x
      refine iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup₂_of_le i (hsub x hi) le_rfl
    have hspan_le : Submodule.span R (s : Set R) ≤ ⨆ i ∈ T, J i := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      have hxmem : x ∈ ⨆ i ∈ T, J i := by
        have hx' : x ∈ s := Finset.mem_coe.mp hx
        have hxT := ht ⟨x, hx'⟩
        exact hle ⟨x, hx'⟩ hxT
      exact hxmem
    exact ⟨T, F.upward hspan_le hs_dense⟩
  · intro h I hI
    classical
    let J : I → Submodule R R := fun x => Submodule.span R ({(x : R)} : Set R)
    have hsup : (⨆ x : I, J x) = I := by
      apply le_antisymm
      · refine iSup_le fun x => ?_
        exact (Submodule.span_singleton_le_iff_mem (x : R) I).mpr x.2
      · intro y hy
        have hyJ : y ∈ J ⟨y, hy⟩ := Submodule.subset_span (by simp)
        exact le_iSup J ⟨y, hy⟩ hyJ
    have hdense : F.dense (⨆ x : I, J x) := by
      rw [hsup]
      exact hI
    obtain ⟨s, hs⟩ := h J hdense
    let s' : Finset R := s.image (fun x : I => (x : R))
    have hspan_eq : Submodule.span R (s' : Set R) = ⨆ x ∈ s, J x := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have hxJ : (x : R) ∈ J x := Submodule.subset_span (by simp)
        have hJle : J x ≤ ⨆ i ∈ s, J i :=
          le_iSup₂_of_le (f := fun i (_ : i ∈ s) => J i) x hx le_rfl
        exact hJle hxJ
      · refine iSup_le fun x => iSup_le fun hx => ?_
        refine Submodule.span_le.mpr ?_
        intro y hy
        have hyeq : y = (x : R) := by
          simpa using hy
        rw [hyeq]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    refine ⟨s', ?_, ?_⟩
    · refine Submodule.span_le.mpr ?_
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact x.2
    · rw [hspan_eq]
      exact hs

end TorsionBook.Chapter42
