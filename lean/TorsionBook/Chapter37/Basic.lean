import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic

/-! Chapter 37 of the torsion-theories rewrite: the family of ideals
containing a finite product of ideals from a given family.  This is the
filter construction behind Proposition 37.2 and the join formula of
Proposition 37.4. -/

noncomputable section

namespace TorsionBook.Chapter37

variable {R : Type*} [CommRing R]

/-- The family of ideals containing a finite product of members of `𝒜`. -/
def zeta (𝒜 : Set (Ideal R)) : Set (Ideal R) :=
  { I | ∃ l : List (Ideal R), (∀ J ∈ l, J ∈ 𝒜) ∧ l.prod ≤ I }

/-- The whole ring belongs to `zeta 𝒜`. -/
lemma zeta_top (𝒜 : Set (Ideal R)) : (⊤ : Ideal R) ∈ zeta 𝒜 := by
  refine ⟨[], ?_, ?_⟩
  · simp
  · simp

/-- Every member of `𝒜` lies in `zeta 𝒜`. -/
lemma subset_zeta (𝒜 : Set (Ideal R)) : 𝒜 ⊆ zeta 𝒜 := by
  intro J hJ
  refine ⟨[J], ?_, ?_⟩
  · intro K hK
    simp only [List.mem_singleton] at hK
    exact hK ▸ hJ
  · simp

/-- `zeta 𝒜` is closed upward. -/
lemma upward_zeta {𝒜 : Set (Ideal R)} {I J : Ideal R}
    (hI : I ∈ zeta 𝒜) (hIJ : I ≤ J) : J ∈ zeta 𝒜 := by
  rcases hI with ⟨l, hl, hle⟩
  exact ⟨l, hl, le_trans hle hIJ⟩

/-- `zeta 𝒜` is closed under multiplication of ideals. -/
lemma mul_mem_zeta {𝒜 : Set (Ideal R)} {I J : Ideal R}
    (hI : I ∈ zeta 𝒜) (hJ : J ∈ zeta 𝒜) : I * J ∈ zeta 𝒜 := by
  rcases hI with ⟨l, hl, hleI⟩
  rcases hJ with ⟨m, hm, hleJ⟩
  refine ⟨l ++ m, ?_, ?_⟩
  · intro K hK
    rcases List.mem_append.mp hK with h | h
    · exact hl K h
    · exact hm K h
  · rw [List.prod_append]
    exact mul_le_mul' hleI hleJ

/-- `zeta 𝒜` is closed under finite intersections. -/
lemma inf_mem_zeta {𝒜 : Set (Ideal R)} {I J : Ideal R}
    (hI : I ∈ zeta 𝒜) (hJ : J ∈ zeta 𝒜) : I ⊓ J ∈ zeta 𝒜 := by
  refine upward_zeta (mul_mem_zeta hI hJ) ?_
  exact le_inf Ideal.mul_le_left Ideal.mul_le_right

/-- A list whose entries lie in `𝒜 ∪ ℬ` splits into a product from `𝒜`
and a product from `ℬ`. -/
lemma split_list_union {𝒜 ℬ : Set (Ideal R)} (l : List (Ideal R))
    (hl : ∀ x ∈ l, x ∈ 𝒜 ∪ ℬ) :
    ∃ l₁ l₂ : List (Ideal R),
      (∀ x ∈ l₁, x ∈ 𝒜) ∧ (∀ x ∈ l₂, x ∈ ℬ) ∧
      l₁.prod * l₂.prod = l.prod := by
  induction l with
  | nil => exact ⟨[], [], by simp, by simp, by simp⟩
  | cons a t ih =>
      rcases ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) with
        ⟨l₁, l₂, h₁, h₂, hprod⟩
      rcases hl a (List.mem_cons_self ..) with ha | ha
      · refine ⟨a :: l₁, l₂, ?_, h₂, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha
          · exact h₁ x hx
        · simp only [List.prod_cons]
          rw [mul_assoc, hprod]
      · refine ⟨l₁, a :: l₂, h₁, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha
          · exact h₂ x hx
        · simp only [List.prod_cons]
          rw [← hprod]
          ac_rfl

/-- Ideals in `zeta (𝒜 ∪ ℬ)` are exactly the ideals containing a product
of an ideal from `zeta 𝒜` and an ideal from `zeta ℬ`. -/
lemma zeta_union_apply {𝒜 ℬ : Set (Ideal R)} {I : Ideal R} :
    I ∈ zeta (𝒜 ∪ ℬ) ↔
      ∃ J K, J ∈ zeta 𝒜 ∧ K ∈ zeta ℬ ∧ J * K ≤ I := by
  constructor
  · rintro ⟨l, hl, hle⟩
    rcases split_list_union l hl with ⟨l₁, l₂, h₁, h₂, hprod⟩
    exact ⟨l₁.prod, l₂.prod, ⟨l₁, h₁, le_refl _⟩,
      ⟨l₂, h₂, le_refl _⟩, le_trans (le_of_eq hprod) hle⟩
  · rintro ⟨J, K, ⟨l, hl, hleJ⟩, ⟨m, hm, hleK⟩, hJK⟩
    refine ⟨l ++ m, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h | h
      · exact Or.inl (hl H h)
      · exact Or.inr (hm H h)
    · rw [List.prod_append]
      exact le_trans (mul_le_mul' hleJ hleK) hJK

end TorsionBook.Chapter37

end
