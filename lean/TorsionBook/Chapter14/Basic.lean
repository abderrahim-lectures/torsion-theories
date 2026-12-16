import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 14 of the torsion-theories rewrite: relatively simple and
cocritical modules. -/

noncomputable section
universe u
namespace TorsionBook.Chapter14

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion when every linear map `M → E` is zero. -/
def IsTauTorsion (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- A module `M` is τ-torsionfree when nonzero elements of `M` are
separated by maps to `E`. -/
def IsTauTorsionFree (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] E, f m ≠ 0

/-- The τ-torsion submodule `T_τ(M)`: the intersection of the kernels of
all linear maps from `M` to `E` (Proposition 3.11). -/
def TorsionPart (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Submodule R M :=
  ⨅ (f : M →ₗ[R] E), LinearMap.ker f

/-- A submodule `N` of `M` is τ-pure when `M / N` is τ-torsionfree. -/
def IsTauPure (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  IsTauTorsionFree R E (M ⧸ N)

/-- `M` is τ-simple when it is not τ-torsion and `T_τ(M)` is its unique
proper τ-pure submodule. -/
def IsTauSimple (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ¬ IsTauTorsion R E M ∧
    ∀ P : Submodule R M, IsTauPure R E P →
      P = TorsionPart R E M ∨ P = ⊤

/-- `M` is τ-cocritical when it is τ-simple and τ-torsionfree. -/
def IsTauCocritical (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  IsTauSimple R E M ∧ IsTauTorsionFree R E M

/-- An element lies in `T_τ(M)` exactly when every map `M → E` kills it. -/
theorem mem_torsionPart {E M : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] {m : M} :
    m ∈ TorsionPart R E M ↔ ∀ f : M →ₗ[R] E, f m = 0 := by
  rw [TorsionPart, Submodule.mem_iInf]
  constructor
  · intro h f
    exact LinearMap.mem_ker.mp (h f)
  · intro h f
    exact LinearMap.mem_ker.mpr (h f)

/-- Every τ-torsion submodule of `M` lies in `T_τ(M)`. -/
theorem le_torsionPart_of_isTauTorsion {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : IsTauTorsion R E N) :
    N ≤ TorsionPart R E M := by
  intro x hx
  rw [mem_torsionPart]
  intro f
  have hres : f.comp N.subtype = 0 := hN (f.comp N.subtype)
  have hx' := LinearMap.congr_fun hres ⟨x, hx⟩
  change f x = 0 at hx'
  exact hx'

/-- `T_τ(M)` is τ-torsion when `E` is injective. -/
theorem isTauTorsion_torsionPart {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hE : Module.Injective R E) :
    IsTauTorsion R E (TorsionPart R E M) := by
  intro f
  obtain ⟨g, hg⟩ := hE.out (TorsionPart R E M).subtype
    (TorsionPart R E M).subtype_injective f
  apply LinearMap.ext
  intro x
  have hx : g (x : M) = f x := hg x
  have hmem : (x : M) ∈ TorsionPart R E M := x.2
  rw [mem_torsionPart] at hmem
  have hzero := hmem g
  rw [← hx]
  exact hzero

/-- A submodule of a τ-torsionfree module is τ-torsionfree. -/
theorem isTauTorsionFree_submodule {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (h : IsTauTorsionFree R E M) :
    IsTauTorsionFree R E S := by
  intro x hx
  have hxM : (x : M) ≠ 0 := by
    intro h0
    apply hx
    exact Subtype.ext h0
  obtain ⟨f, hf⟩ := h (x : M) hxM
  refine ⟨f.comp S.subtype, ?_⟩
  change f x ≠ 0
  exact hf

/-- τ-torsion is preserved by linear isomorphisms. -/
theorem isTauTorsion_of_linearEquiv {E A B : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B)
    (hA : IsTauTorsion R E A) : IsTauTorsion R E B := by
  intro g
  apply LinearMap.ext
  intro b
  have h := LinearMap.congr_fun (hA (g.comp e.toLinearMap)) (e.symm b)
  rw [LinearMap.comp_apply] at h
  change g (e (e.symm b)) = 0 at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- Proposition 14.13: if `K` is a τ-simple submodule of `M` and `N` is
a τ-pure submodule of `M`, then `K ∩ N` is τ-torsion or `K ⊆ N`. -/
theorem tauSimple_inter_eq_torsion_or_le {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hE : Module.Injective R E) (K N : Submodule R M)
    (hK : IsTauSimple R E K) (hNpure : IsTauPure R E N) :
    IsTauTorsion R E ↥(K ⊓ N) ∨ K ≤ N := by
  let S : Submodule R K := N.comap K.subtype
  have hSpure : IsTauPure R E S := by
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S z
    have hxnotS : x ∉ S := by
      intro hmem
      apply hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
    have hxN : (x : M) ∉ N := hxnotS
    obtain ⟨g, hg⟩ := hNpure (N.mkQ (x : M))
      (by
        intro h0
        apply hxN
        rw [Submodule.mkQ_apply] at h0
        exact (Submodule.Quotient.mk_eq_zero (p := N)).mp h0)
    let h : (K ⧸ S) →ₗ[R] M ⧸ N :=
      S.liftQ (N.mkQ.comp K.subtype) (by
        intro y hy
        rw [LinearMap.mem_ker]
        change N.mkQ (y : M) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hy)
    refine ⟨g.comp h, ?_⟩
    have hz' : h (Submodule.Quotient.mk x) = N.mkQ (x : M) := by
      change (N.mkQ.comp K.subtype) x = N.mkQ (x : M)
      rfl
    change g (h (Submodule.Quotient.mk x)) ≠ 0
    rw [hz']
    exact hg
  have hCases := hK.2 S hSpure
  rcases hCases with hSpart | hStop
  · left
    have hStors : IsTauTorsion R E S := by
      rw [hSpart]
      exact isTauTorsion_torsionPart hE
    let e : S ≃ₗ[R] (K ⊓ N : Submodule R M) := by
      let f : S →ₗ[R] (K ⊓ N : Submodule R M) :=
        LinearMap.codRestrict (K ⊓ N)
          (K.subtype.comp S.subtype) (by
            intro y
            exact ⟨y.1.2, y.2⟩)
      have hf : Function.Bijective f := by
        constructor
        · intro a b hab
          apply Subtype.ext
          apply Subtype.ext
          have hv := congrArg (fun z : (K ⊓ N : Submodule R M) => (z : M)) hab
          exact hv
        · intro y
          refine ⟨⟨⟨y.1, y.2.1⟩, y.2.2⟩, ?_⟩
          apply Subtype.ext
          rfl
      exact LinearEquiv.ofBijective f hf
    exact isTauTorsion_of_linearEquiv e hStors
  · right
    intro m hm
    have hx : (⟨m, hm⟩ : K) ∈ S := by
      rw [hStop]
      exact Submodule.mem_top
    exact hx

end TorsionBook.Chapter14
