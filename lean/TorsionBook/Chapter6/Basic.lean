import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Chapter 6: Pure submodules

Lean companion for Chapter 6 of Golan's *Torsion Theories*.
A torsion theory is represented by its torsion submodule `T`, with the
functorial, radical, quotient and extension properties of the book.
-/

universe u

namespace TorsionBook.Chapter6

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

/-- Every τ-torsion submodule of a module lies in its torsion submodule. -/
theorem le_torsion_of_isTorsion (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {S : Submodule R M}
    (hS : IsTorsion τ S) : S ≤ τ.T M := by
  have hmap : (τ.T S).map S.subtype ≤ τ.T M := τ.map_le S.subtype
  rw [show τ.T S = ⊤ from hS, Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap

/-- If `M / N` is τ-torsionfree then the torsion submodule of `M` lies in `N`. -/
theorem torsion_le_of_isTorsionfree_quot (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hN : IsTorsionfree τ (M ⧸ N)) : τ.T M ≤ N := by
  have hmap : (τ.T M).map N.mkQ ≤ τ.T (M ⧸ N) := τ.map_le N.mkQ
  rw [show τ.T (M ⧸ N) = ⊥ from hN] at hmap
  intro x hx
  have hmem : N.mkQ x ∈ (⊥ : Submodule R (M ⧸ N)) := hmap ⟨x, hx, rfl⟩
  have hzero : N.mkQ x = 0 := (Submodule.mem_bot R).mp hmem
  exact (Submodule.Quotient.mk_eq_zero (p := N)).mp hzero

/-- A submodule of a τ-torsionfree module is τ-torsionfree. -/
theorem isTorsionfree_submodule (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hM : IsTorsionfree τ M) : IsTorsionfree τ N := by
  unfold IsTorsionfree at hM ⊢
  rw [τ.comap_subtype N, hM, Submodule.comap_bot, Submodule.ker_subtype]

/-- The torsion submodule is τ-torsion. -/
theorem torsion_submodule_isTorsion (τ : TorsionTheory R) (M : Type u)
    [AddCommGroup M] [Module R M] : IsTorsion τ (τ.T M) :=
  τ.idem M

/-- The quotient by the torsion submodule is τ-torsionfree. -/
theorem quotient_isTorsionfree (τ : TorsionTheory R) (M : Type u)
    [AddCommGroup M] [Module R M] : IsTorsionfree τ (M ⧸ τ.T M) :=
  τ.quot M

/-- A submodule `N` is τ-pure in `M` when `M / N` is τ-torsionfree. -/
def IsPure (τ : TorsionTheory R) {M : Type u} [AddCommGroup M]
    [Module R M] (N : Submodule R M) : Prop :=
  IsTorsionfree τ (M ⧸ N)

/-- Proposition 6.1: the torsion submodule is τ-pure. -/
theorem isPure_torsionSubmodule (τ : TorsionTheory R) (M : Type u)
    [AddCommGroup M] [Module R M] : IsPure τ (τ.T M) :=
  τ.quot M

/-- If `N` is a τ-pure submodule of `M`, then the torsion submodule of `M`
lies in `N`. -/
theorem torsion_le_of_isPure (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {N : Submodule R M} (hN : IsPure τ N) :
    τ.T M ≤ N :=
  torsion_le_of_isTorsionfree_quot τ N hN

/-- Proposition 6.3: an intersection of τ-pure submodules is τ-pure. -/
theorem isPure_iInf {ι : Type*} (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (P : ι → Submodule R M)
    (hP : ∀ i, IsPure τ (P i)) : IsPure τ (⨅ i, P i) := by
  unfold IsPure IsTorsionfree
  set Q : Submodule R M := ⨅ i, P i
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  have hm : m ∈ Q := by
    rw [Submodule.mem_iInf]
    intro i
    have hle : Q ≤ (P i) := iInf_le P i
    let qi : (M ⧸ Q) →ₗ[R] (M ⧸ P i) :=
      Q.mapQ (P i) LinearMap.id (by rw [Submodule.comap_id]; exact hle)
    have hmap : (τ.T (M ⧸ Q)).map qi ≤ τ.T (M ⧸ P i) := τ.map_le qi
    have hmem : qi (Q.mkQ m) ∈ τ.T (M ⧸ P i) :=
      hmap ⟨Q.mkQ m, hx, rfl⟩
    have hzero : qi (Q.mkQ m) = 0 := by
      rw [show τ.T (M ⧸ P i) = ⊥ from hP i] at hmem
      exact (Submodule.mem_bot R).mp hmem
    have hmk : (P i).mkQ m = 0 := by
      exact hzero
    exact (Submodule.Quotient.mk_eq_zero (p := P i)).mp hmk
  exact (Submodule.Quotient.mk_eq_zero (p := Q)).mpr hm

/-- The τ-purification of `N` in `M`: the preimage of `T_τ(M/N)`. -/
def purification (τ : TorsionTheory R) {M : Type u} [AddCommGroup M]
    [Module R M] (N : Submodule R M) : Submodule R M :=
  (τ.T (M ⧸ N)).comap N.mkQ

/-- Proposition 6.4: modulo `N`, the purification is the torsion submodule
of `M / N`. -/
theorem map_purification_mkQ (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    (purification τ N).map N.mkQ = τ.T (M ⧸ N) := by
  unfold purification
  exact Submodule.map_comap_eq_of_surjective N.mkQ_surjective (τ.T (M ⧸ N))

/-- The purification of `N` contains `N`. -/
theorem le_purification (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    N ≤ purification τ N := by
  intro x hx
  unfold purification
  rw [Submodule.mem_comap]
  have hzero : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (p := N)).mpr hx
  rw [hzero]
  exact Submodule.zero_mem _

/-- A linear isomorphism preserves τ-torsionfree modules. -/
theorem isTorsionfree_of_linearEquiv (τ : TorsionTheory R) {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (e : A ≃ₗ[R] B) (hA : IsTorsionfree τ A) : IsTorsionfree τ B := by
  unfold IsTorsionfree at hA ⊢
  have hmap : (τ.T B).map (e.symm : B →ₗ[R] A) ≤ τ.T A :=
    τ.map_le (e.symm : B →ₗ[R] A)
  rw [hA] at hmap
  have hbot : (τ.T B).map (e.symm : B →ₗ[R] A) = ⊥ := le_bot_iff.mp hmap
  exact Submodule.map_eq_bot_iff.mp hbot

/-- The purification of `N` is τ-pure. -/
theorem isPure_purification (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    IsPure τ (purification τ N) := by
  unfold IsPure IsTorsionfree
  have hle : N ≤ purification τ N := le_purification τ N
  have hq := Submodule.quotientQuotientEquivQuotient (S := N)
    (T := purification τ N) hle
  rw [map_purification_mkQ τ N] at hq
  exact isTorsionfree_of_linearEquiv τ hq (τ.quot (M ⧸ N))

/-- The purification is the least τ-pure submodule containing `N`. -/
theorem purification_le_of_isPure (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {N P : Submodule R M} (hNP : N ≤ P)
    (hP : IsPure τ P) : purification τ N ≤ P := by
  intro x hx
  have hx' : N.mkQ x ∈ τ.T (M ⧸ N) := hx
  let q : (M ⧸ N) →ₗ[R] (M ⧸ P) :=
    N.mapQ P LinearMap.id (by rw [Submodule.comap_id]; exact hNP)
  have hmap : (τ.T (M ⧸ N)).map q ≤ τ.T (M ⧸ P) := τ.map_le q
  have himg : q (N.mkQ x) ∈ τ.T (M ⧸ P) := hmap ⟨N.mkQ x, hx', rfl⟩
  have hzero : q (N.mkQ x) = 0 := by
    rw [show τ.T (M ⧸ P) = ⊥ from hP] at himg
    exact (Submodule.mem_bot R).mp himg
  have hmk : P.mkQ x = 0 := by
    exact hzero
  exact (Submodule.Quotient.mk_eq_zero (p := P)).mp hmk

/-- Proposition 6.5(1): purification is idempotent. -/
theorem purification_idem (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    purification τ (purification τ N) = purification τ N := by
  apply le_antisymm
  · exact purification_le_of_isPure τ le_rfl (isPure_purification τ N)
  · exact le_purification τ (purification τ N)

/-- Proposition 6.5(3): purification is monotone. -/
theorem purification_mono (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {N W : Submodule R M} (hNW : N ≤ W) :
    purification τ N ≤ purification τ W :=
  purification_le_of_isPure τ (le_trans hNW (le_purification τ W))
    (isPure_purification τ W)

/-- A submodule `N` is τ-large when every submodule meeting `N` inside
`T_τ(M)` lies in `T_τ(M)`. -/
def IsTauLarge (τ : TorsionTheory R) {M : Type u} [AddCommGroup M]
    [Module R M] (N : Submodule R M) : Prop :=
  ∀ W : Submodule R M, N ⊓ W ≤ τ.T M → W ≤ τ.T M

/-- Corollary 6.16: a τ-large τ-pure submodule is large. -/
theorem large_of_isPure_isTauLarge (τ : TorsionTheory R) {M : Type u}
    [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hNpure : IsPure τ N) (hNlarge : IsTauLarge τ N) :
    ∀ W : Submodule R M, N ⊓ W = ⊥ → W = ⊥ := by
  intro W hW
  have hle : N ⊓ W ≤ τ.T M := by rw [hW]; exact bot_le
  have hWT : W ≤ τ.T M := hNlarge W hle
  have hTN : τ.T M ≤ N := torsion_le_of_isPure τ hNpure
  have hWN : W ≤ N := le_trans hWT hTN
  have hWle : W ≤ N ⊓ W := le_inf hWN le_rfl
  rw [hW] at hWle
  exact le_bot_iff.mp hWle

end TorsionBook.Chapter6
