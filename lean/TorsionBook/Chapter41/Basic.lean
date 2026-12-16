import Mathlib

namespace TorsionBook.Chapter41

/-- A family of left ideals of a ring R that is closed under upper bounds and
finite intersections, contains R, and satisfies the colon conditions of a
Gabriel filter. -/
structure GabrielFilter (R : Type*) [Ring R] where
  dense : Submodule R R → Prop
  top_dense : dense ⊤
  upward : ∀ {I J : Submodule R R}, I ≤ J → dense I → dense J
  inter : ∀ {I J : Submodule R R}, dense I → dense J → dense (I ⊓ J)

/-- A torsion theory on R-mod is noetherian if every ascending chain of left
ideals whose union is dense has a dense member. -/
def IsNoetherian {R : Type*} [Ring R] (F : GabrielFilter R) : Prop :=
  ∀ I : ℕ → Submodule R R, Monotone I → F.dense (⨆ n, I n) →
    ∃ k : ℕ, F.dense (I k)

/-- A left ideal I has a finitely generated dense subideal. -/
def HasFiniteDenseSubmodule {R : Type*} [Ring R] (F : GabrielFilter R)
    (I : Submodule R R) : Prop :=
  ∃ s : Finset R, Submodule.span R (s : Set R) ≤ I ∧
    F.dense (Submodule.span R (s : Set R))

/-- A torsion theory is of finite type if every dense left ideal has a
finitely generated dense subideal. -/
def IsFiniteType {R : Type*} [Ring R] (F : GabrielFilter R) : Prop :=
  ∀ I : Submodule R R, F.dense I → HasFiniteDenseSubmodule F I

private lemma mem_iSup_chain {R : Type*} [Ring R] {I : ℕ → Submodule R R}
    (hmono : Monotone I) {x : R} (hx : x ∈ ⨆ n, I n) : ∃ n, x ∈ I n := by
  have hdir : Directed (fun x y : Submodule R R => x ≤ y) I := by
    intro a b
    exact ⟨max a b, hmono (le_max_left a b), hmono (le_max_right a b)⟩
  exact (Submodule.mem_iSup_of_directed I hdir).1 hx

private lemma span_finset_le_chain {R : Type*} [Ring R] {I : ℕ → Submodule R R}
    (hmono : Monotone I) {s : Finset R} (h : ∀ x ∈ s, ∃ n, x ∈ I n) :
    ∃ n, Submodule.span R (s : Set R) ≤ I n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      rw [Finset.coe_empty, Submodule.span_empty]
      exact bot_le
  | insert a s ha ih =>
      obtain ⟨n, hn⟩ := h a (by simp)
      have hs : ∀ x ∈ s, ∃ m, x ∈ I m := by
        intro x hx
        exact h x (by simp [hx])
      obtain ⟨m, hm⟩ := ih hs
      refine ⟨max n m, ?_⟩
      have hsubset : (↑(insert a s) : Set R) ⊆ (I (max n m) : Set R) := by
        intro x hx
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hx
        · exact hmono (le_max_left n m) hn
        · exact hmono (le_max_right n m) (hm (Submodule.subset_span hx))
      exact Submodule.span_le.mpr hsubset

/-- A torsion theory of finite type is noetherian (Golan, Chapter 42). -/
theorem noetherian_of_finiteType {R : Type*} [Ring R] (F : GabrielFilter R)
    (h : IsFiniteType F) : IsNoetherian F := by
  intro I hmono hdense
  obtain ⟨s, hsI, hsdense⟩ := h (⨆ n, I n) hdense
  have hmem : ∀ x ∈ s, ∃ n, x ∈ I n := by
    intro x hx
    exact mem_iSup_chain hmono (hsI (Submodule.subset_span hx))
  obtain ⟨n, hn⟩ := span_finset_le_chain hmono hmem
  exact ⟨n, F.upward hn hsdense⟩

end TorsionBook.Chapter41
