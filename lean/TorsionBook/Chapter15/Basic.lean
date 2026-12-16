import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 15 of the torsion-theories rewrite: relatively full modules. -/

noncomputable section
universe u
namespace TorsionBook.Chapter15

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

/-- A submodule `N` of `M` is τ-dense when `M / N` is τ-torsion. -/
def IsTauDense (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  IsTauTorsion R E (M ⧸ N)

/-- A submodule `N` of `M` is τ-pure when `M / N` is τ-torsionfree. -/
def IsTauPure (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E]
    {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  IsTauTorsionFree R E (M ⧸ N)

/-- A submodule `N` is large in `M` when it meets every nonzero submodule
of `M`. -/
def IsLarge {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ W : Submodule R M, W ≠ ⊥ → N ⊓ W ≠ ⊥

/-- `M` is τ-full when it is τ-torsionfree and a submodule of `M` is
τ-dense if and only if it is large. -/
def IsTauFull (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  IsTauTorsionFree R E M ∧
    ∀ N : Submodule R M, IsTauDense R E N ↔ IsLarge N

/-- A submodule of a τ-torsion module is τ-torsion when `E` is
injective. -/
theorem isTauTorsion_submodule_of_injective {E Q : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]
    (hE : Module.Injective R E) (W : Submodule R Q)
    (hQ : IsTauTorsion R E Q) : IsTauTorsion R E W := by
  intro f
  obtain ⟨g, hg⟩ := hE.out W.subtype W.subtype_injective f
  have hg0 : g = 0 := hQ g
  apply LinearMap.ext
  intro x
  have hx := hg x
  change g (x : Q) = f x at hx
  rw [hg0] at hx
  exact hx.symm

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

/-- A module that is both τ-torsion and τ-torsionfree is zero. -/
theorem eq_zero_of_isTauTorsion_of_isTauTorsionFree {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hT : IsTauTorsion R E M) (hF : IsTauTorsionFree R E M) (m : M) :
    m = 0 := by
  by_contra hm
  obtain ⟨f, hf⟩ := hF m hm
  have hf0 : f = 0 := hT f
  exact hf (by rw [hf0]; rfl)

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

/-- Proposition 5.7, used in the proof of Proposition 15.2: a τ-dense
submodule of a τ-torsionfree module is large. -/
theorem dense_submodule_large_of_torsionFree {E Q : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]
    (hE : Module.Injective R E) (hQ : IsTauTorsionFree R E Q)
    (L : Submodule R Q) (hL : IsTauDense R E L) : IsLarge L := by
  intro W hW
  by_contra hne
  have hdis : L ⊓ W = ⊥ := hne
  let i : W →ₗ[R] Q ⧸ L := L.mkQ.comp W.subtype
  have hi : Function.Injective i := by
    intro a b hab
    apply Subtype.ext
    have hmemW : (a : Q) - (b : Q) ∈ W := W.sub_mem a.2 b.2
    have hmemL : (a : Q) - (b : Q) ∈ L := by
      rw [← Submodule.ker_mkQ L]
      rw [LinearMap.mem_ker]
      change L.mkQ (a : Q) - L.mkQ (b : Q) = 0
      have hab' : L.mkQ (a : Q) = L.mkQ (b : Q) := hab
      rw [hab', sub_self]
    have hmem : (a : Q) - (b : Q) ∈ L ⊓ W := ⟨hmemL, hmemW⟩
    rw [hdis, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hWtors : IsTauTorsion R E W := by
    intro f
    obtain ⟨g, hg⟩ := hE.out i hi f
    have hg0 : g = 0 := hL g
    apply LinearMap.ext
    intro x
    have hx := hg x
    change g (i x) = f x at hx
    rw [hg0] at hx
    exact hx.symm
  have hWfree : IsTauTorsionFree R E W :=
    isTauTorsionFree_submodule W hQ
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hW
  have hxzero : (⟨x, hx⟩ : W) = 0 :=
    eq_zero_of_isTauTorsion_of_isTauTorsionFree hWtors hWfree ⟨x, hx⟩
  exact hx0 (congrArg Subtype.val hxzero)

/-- If the zero submodule is large in `M`, then `M` is zero. -/
theorem subsingleton_of_bot_large {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsLarge (⊥ : Submodule R M)) : Subsingleton M := by
  constructor
  intro x y
  by_contra hxy
  have hx0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have htopne : (⊤ : Submodule R M) ≠ ⊥ := by
    intro htop
    have hmem : x - y ∈ (⊥ : Submodule R M) := by
      rw [← htop]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact hx0 hmem
  have hne := h (⊤ : Submodule R M) htopne
  exact hne (by rw [bot_inf_eq])

/-- A τ-cocritical module (described by Proposition 14.3 as a
τ-torsionfree module whose nonzero submodules are τ-dense) is τ-full. -/
theorem isTauFull_of_dense_cocritical {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hE : Module.Injective R E) (hTF : IsTauTorsionFree R E M)
    (hdense : ∀ N : Submodule R M, N ≠ ⊥ → IsTauDense R E N) :
    IsTauFull R E M := by
  refine ⟨hTF, ?_⟩
  intro N
  constructor
  · intro hNdense
    exact dense_submodule_large_of_torsionFree hE hTF N hNdense
  · intro hNlarge
    by_cases hNbot : N = ⊥
    · rw [hNbot] at hNlarge ⊢
      have hsub : Subsingleton M := subsingleton_of_bot_large hNlarge
      intro f
      apply LinearMap.ext
      intro z
      have hz0 : z = 0 := by
        refine Submodule.Quotient.induction_on (⊥ : Submodule R M) z ?_
        intro m
        have hm0 : m = 0 := @Subsingleton.elim M hsub m 0
        change (⊥ : Submodule R M).mkQ m = 0
        rw [hm0]
        exact map_zero (Submodule.mkQ (⊥ : Submodule R M))
      rw [hz0]
      exact map_zero f
    · exact hdense N hNbot

/-- Proposition 15.2, part (2): a τ-pure quotient of a τ-full module is
τ-full. -/
theorem isTauFull_quotient_of_isTauPure {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hE : Module.Injective R E) (N : Submodule R M)
    (hM : IsTauFull R E M) (hN : IsTauPure R E N) :
    IsTauFull R E (M ⧸ N) := by
  rcases hM with ⟨hMfree, hMfull⟩
  refine ⟨hN, ?_⟩
  intro L
  constructor
  · intro hLdense
    exact dense_submodule_large_of_torsionFree hE hN L hLdense
  · intro hLlarge
    let P : Submodule R M := L.comap N.mkQ
    have hNP : N ≤ P := Submodule.le_comap_mkQ N L
    have hPlarge : IsLarge P := by
      intro W hW
      by_contra hne
      have hdis : P ⊓ W = ⊥ := hne
      by_cases hWN : W ≤ N
      · have hWP : W ≤ P := le_trans hWN hNP
        have hinf : P ⊓ W = W := inf_eq_right.mpr hWP
        exact hW (by rw [← hinf]; exact hdis)
      · have hex : ∃ w ∈ W, w ∉ N := by
          by_contra h
          apply hWN
          intro x hx
          by_contra hxN
          exact h ⟨x, hx, hxN⟩
        obtain ⟨w, hwW, hwN⟩ := hex
        have himg_ne : W.map N.mkQ ≠ ⊥ := by
          intro hbot
          have hmem : N.mkQ w ∈ (⊥ : Submodule R (M ⧸ N)) := by
            rw [← hbot]
            exact Submodule.mem_map.mpr ⟨w, hwW, rfl⟩
          rw [Submodule.mem_bot] at hmem
          apply hwN
          rw [Submodule.mkQ_apply] at hmem
          exact (Submodule.Quotient.mk_eq_zero (p := N)).mp hmem
        have hint := hLlarge (W.map N.mkQ) himg_ne
        obtain ⟨y, hy, hy0⟩ :=
          (Submodule.ne_bot_iff (L ⊓ (W.map N.mkQ))).mp hint
        have hyL : y ∈ L := hy.1
        have hyMap : y ∈ W.map N.mkQ := hy.2
        obtain ⟨x, hxW, hxy⟩ := Submodule.mem_map.mp hyMap
        have hxP : x ∈ P := by
          change N.mkQ x ∈ L
          rw [hxy]
          exact hyL
        have hx0 : x ≠ 0 := by
          intro hx0
          apply hy0
          rw [← hxy, hx0]
          exact map_zero N.mkQ
        have hmem : x ∈ P ⊓ W := ⟨hxP, hxW⟩
        rw [hdis, Submodule.mem_bot] at hmem
        exact hx0 hmem
    have hPdense : IsTauDense R E P := (hMfull P).mpr hPlarge
    have hmap : Submodule.map N.mkQ P = L :=
      Submodule.map_comap_eq_self (f := N.mkQ) (q := L) (by
        have hrange : N.mkQ.range = ⊤ :=
          LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective N)
        rw [hrange]
        exact le_top)
    let e : ((M ⧸ N) ⧸ L) ≃ₗ[R] M ⧸ P :=
      (Submodule.quotEquivOfEq (P.map N.mkQ) L hmap).symm.trans
        (Submodule.quotientQuotientEquivQuotient N P hNP)
    exact isTauTorsion_of_linearEquiv e.symm hPdense

end TorsionBook.Chapter15
