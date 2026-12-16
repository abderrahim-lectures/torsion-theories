import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 11 of the torsion-theories rewrite: relatively projective
modules.  A torsion theory is represented by an injective module `E`;
`M` is τ-torsion when every linear map `M → E` is zero. -/

noncomputable section
universe u
namespace TorsionBook.Chapter11

variable {R : Type u} [Ring R]

/-- A module `M` is τ-torsion when every linear map `M → E` is zero. -/
def IsTauTorsion (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] E, f = 0

/-- A module `M` is τ-torsionfree when nonzero elements of `M` are
separated by maps to `E`.  This is equivalent to embedding `M` in a direct
product of copies of `E`. -/
def IsTauTorsionFree (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] E, f m ≠ 0

/-- `M` is τ-projective when it has the lifting property for every
surjection whose kernel is τ-torsion. -/
def IsTauProjective (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (α : P →ₗ[R] Q), Function.Surjective α →
    IsTauTorsion R E (LinearMap.ker α) →
    ∀ (β : M →ₗ[R] Q), ∃ γ : M →ₗ[R] P, α.comp γ = β

/-- `M` is τ-cotorsionfree when every linear map from `M` to a
τ-torsion module is zero. -/
def IsTauCotorsionfree (R : Type u) [Ring R] (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module R W],
    IsTauTorsion R E W → ∀ f : M →ₗ[R] W, f = 0

/-- Every projective module is τ-projective. -/
theorem isTauProjective_of_projective (E M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] [Module.Projective R M] :
    IsTauProjective R E M := by
  intro P Q _ _ _ _ α hα hτ β
  exact Module.projective_lifting_property α β hα

/-- A retract of a τ-projective module is τ-projective. -/
theorem isTauProjective_of_retract (E P M : Type u) [AddCommGroup E] [Module R E]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (hP : IsTauProjective R E P) (s : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hrs : r.comp s = LinearMap.id) : IsTauProjective R E M := by
  intro N Q _ _ _ _ α hα hτ β
  obtain ⟨γ, hγ⟩ := hP α hα hτ (β.comp r)
  refine ⟨γ.comp s, ?_⟩
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun hγ (s x)
  have h2 := LinearMap.congr_fun hrs x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h ⊢
  rw [h]
  exact congrArg β h2

/-- Proposition 11.4, (2) implies (1): if every τ-torsion module is
injective, then every module is τ-projective. -/
theorem tauProjective_of_all_torsion_injective (E : Type u) [AddCommGroup E] [Module R E]
    (hInj : ∀ (K : Type u) [AddCommGroup K] [Module R K],
      IsTauTorsion R E K → Module.Injective R K)
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsTauProjective R E M := by
  intro P Q _ _ _ _ α hα hτ β
  let K : Submodule R P := LinearMap.ker α
  have hInjK : Module.Injective R K := hInj K hτ
  letI : Module.Injective R K := hInjK
  let i : K →ₗ[R] P := K.subtype
  have hi : Function.Injective i := K.subtype_injective
  obtain ⟨h, hh⟩ := Module.Injective.out i hi (LinearMap.id : K →ₗ[R] K)
  let p : P →ₗ[R] P := LinearMap.id - i.comp h
  have hpker : K ≤ LinearMap.ker p := by
    intro x hx
    rw [LinearMap.mem_ker]
    have hx' : i ⟨x, hx⟩ = x := rfl
    have hhx : h x = ⟨x, hx⟩ := by
      have := hh ⟨x, hx⟩
      rw [hx'] at this
      exact this
    change x - i (h x) = 0
    rw [hhx]
    exact sub_eq_zero.mpr hx'
  let q : (P ⧸ K) →ₗ[R] P := K.liftQ p hpker
  let e : (P ⧸ K) ≃ₗ[R] Q := α.quotKerEquivOfSurjective hα
  have hαp : α.comp p = α := by
    apply LinearMap.ext
    intro x
    change α (x - i (h x)) = α x
    rw [map_sub]
    have hmem : i (h x) ∈ K := (h x).2
    have hk : α (i (h x)) = 0 := hmem
    rw [hk, sub_zero]
  have hαq : ∀ z : P ⧸ K, α (q z) = e z := by
    intro z
    refine Submodule.Quotient.induction_on K z ?_
    intro x
    change α ((K.liftQ p hpker) (Submodule.Quotient.mk x)) = e (Submodule.Quotient.mk x)
    rw [Submodule.liftQ_apply]
    have hpx : p x = x - i (h x) := rfl
    rw [hpx]
    have h1 := LinearMap.congr_fun hαp x
    rw [LinearMap.comp_apply] at h1
    rw [hpx] at h1
    rw [h1]
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk α hα x).symm
  let s : Q →ₗ[R] P := q.comp e.symm.toLinearMap
  have hs : α.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro y
    change α (q (e.symm y)) = y
    rw [hαq (e.symm y)]
    exact e.apply_symm_apply y
  refine ⟨s.comp β, ?_⟩
  apply LinearMap.ext
  intro x
  change α (s (β x)) = β x
  have := LinearMap.congr_fun hs (β x)
  rw [LinearMap.comp_apply] at this
  exact this

/-- Proposition 11.7: a quotient of a τ-projective module by a
τ-cotorsionfree submodule is τ-projective. -/
theorem tauProjective_quotient_of_tauCotorsionfree {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hM : IsTauProjective R E M)
    (hN : IsTauCotorsionfree R E N) :
    IsTauProjective R E (M ⧸ N) := by
  intro P Q _ _ _ _ α hα hK β
  obtain ⟨γ, hγ⟩ := hM α hα hK (β.comp N.mkQ)
  have hNγ : N ≤ LinearMap.ker γ := by
    intro x hx
    rw [LinearMap.mem_ker]
    let f : N →ₗ[R] LinearMap.ker α :=
      LinearMap.codRestrict (LinearMap.ker α) (γ.comp N.subtype) (by
        intro y
        rw [LinearMap.mem_ker]
        change α (γ (y : M)) = 0
        have hy := LinearMap.congr_fun hγ y
        rw [LinearMap.comp_apply, LinearMap.comp_apply] at hy
        rw [hy]
        change β (Submodule.Quotient.mk (y : M)) = 0
        have hzero : (Submodule.Quotient.mk (y : M) : M ⧸ N) = 0 :=
          (Submodule.Quotient.mk_eq_zero (p := N)).mpr y.2
        rw [hzero, map_zero])
    have hzero : f = 0 := hN (LinearMap.ker α) hK f
    have hfx : f ⟨x, hx⟩ = 0 := LinearMap.congr_fun hzero ⟨x, hx⟩
    have hval := congrArg (fun z : LinearMap.ker α => (z : P)) hfx
    change γ x = 0
    exact hval
  let δ : (M ⧸ N) →ₗ[R] P := N.liftQ γ hNγ
  refine ⟨δ, ?_⟩
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on N z ?_
  intro m
  change α ((N.liftQ γ hNγ) (Submodule.Quotient.mk m)) =
    β (Submodule.Quotient.mk m)
  rw [Submodule.liftQ_apply]
  have hm := LinearMap.congr_fun hγ m
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hm
  exact hm

/-- Proposition 11.11: a module is τ-projective and τ-cotorsionfree if
and only if maps from it lift uniquely along quotients by τ-torsion
submodules. -/
theorem tauProjective_cotorsionfree_iff {E M : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M] :
    (IsTauProjective R E M ∧ IsTauCotorsionfree R E M) ↔
    ∀ {M' : Type u} [AddCommGroup M'] [Module R M'] (N' : Submodule R M'),
      IsTauTorsion R E N' →
      ∀ (β : M →ₗ[R] (M' ⧸ N')),
        ∃! γ : M →ₗ[R] M', (N'.mkQ).comp γ = β := by
  constructor
  · rintro ⟨hproj, hcot⟩ M' _ _ N' hN' β
    have hker : IsTauTorsion R E (LinearMap.ker N'.mkQ) := by
      rw [Submodule.ker_mkQ]
      exact hN'
    obtain ⟨γ, hγ⟩ := hproj N'.mkQ (Submodule.mkQ_surjective N') hker β
    refine ⟨γ, hγ, ?_⟩
    intro γ' hγ'
    have hdiff : N'.mkQ.comp (γ - γ') = 0 := by
      apply LinearMap.ext
      intro m
      have h1 := LinearMap.congr_fun hγ m
      have h2 := LinearMap.congr_fun hγ' m
      rw [LinearMap.comp_apply] at h1 h2
      change N'.mkQ (γ m - γ' m) = 0
      rw [map_sub, h1, h2, sub_self]
    let d : M →ₗ[R] N' :=
      LinearMap.codRestrict N' (γ - γ') (by
        intro m
        rw [← Submodule.ker_mkQ N']
        exact LinearMap.congr_fun hdiff m)
    have hd : d = 0 := hcot N' hN' d
    have hδ : γ - γ' = 0 := by
      apply LinearMap.ext
      intro m
      have hm := LinearMap.congr_fun hd m
      have hm' := congrArg (fun z : N' => (z : M')) hm
      exact hm'
    exact (sub_eq_zero.mp hδ).symm
  · intro h
    constructor
    · intro P Q _ _ _ _ α hα hK β
      let e : (P ⧸ LinearMap.ker α) ≃ₗ[R] Q :=
        α.quotKerEquivOfSurjective hα
      obtain ⟨γ, hγ, _⟩ := h (LinearMap.ker α) hK (e.symm.comp β)
      refine ⟨γ, ?_⟩
      apply LinearMap.ext
      intro m
      have hm := LinearMap.congr_fun hγ m
      rw [LinearMap.comp_apply] at hm
      have hthis : α (γ m) = β m := by
        have hm' : (LinearMap.ker α).mkQ (γ m) = e.symm (β m) := hm
        rw [Submodule.mkQ_apply] at hm'
        have := congrArg (fun z => e z) hm'
        change e (Submodule.Quotient.mk (γ m)) = e (e.symm (β m)) at this
        rw [LinearMap.quotKerEquivOfSurjective_apply_mk α hα] at this
        rw [LinearEquiv.apply_symm_apply] at this
        exact this
      rw [LinearMap.comp_apply, hthis]
    · intro W _ _ hW f
      let N' : Submodule R W := ⊤
      have htop : IsTauTorsion R E N' := by
        intro g
        apply LinearMap.ext
        intro x
        have hcomp : g.comp
            (Submodule.topEquiv (R := R) (M := W)).symm.toLinearMap = 0 :=
          hW (g.comp (Submodule.topEquiv (R := R) (M := W)).symm.toLinearMap)
        have h0 := LinearMap.congr_fun hcomp
          (Submodule.topEquiv (R := R) (M := W) x)
        change g ((Submodule.topEquiv (R := R) (M := W)).symm
          (Submodule.topEquiv (R := R) (M := W) x)) = 0 at h0
        rw [LinearEquiv.symm_apply_apply] at h0
        exact h0
      have hfzero : N'.mkQ.comp f = 0 := by
        apply LinearMap.ext
        intro m
        change N'.mkQ (f m) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_top
      obtain ⟨γ, _, huniq⟩ := h N' htop (0 : M →ₗ[R] (W ⧸ N'))
      have hzero : N'.mkQ.comp (0 : M →ₗ[R] W) = 0 := by
        apply LinearMap.ext
        intro m
        rfl
      have hf : f = γ := huniq f hfzero
      have h0 : (0 : M →ₗ[R] W) = γ := huniq 0 hzero
      rw [hf, ← h0]

end TorsionBook.Chapter11
