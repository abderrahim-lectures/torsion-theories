import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Heyting.Basic

/-!
# Torsion Theories — Chapter 29, Lean companion

This file contains formalized definitions and lemmas for Chapter 29.
Each declaration matches a Lean tag tag in the LaTeX chapter.
-/


namespace TorsionBook.Chapter29

universe u

variable {L : Type u} [Order.Frame L]

def pcompl (a b : L) : L := sSup {c : L | a ⊓ c ≤ b}

theorem pcompl_eq_himp (a b : L) : pcompl a b = a ⇨ b := by
  apply le_antisymm
  · apply sSup_le
    intro c hc
    rw [le_himp_iff']
    exact hc
  · apply le_sSup
    show a ⊓ (a ⇨ b) ≤ b
    exact inf_himp_le

theorem pcompl_self (a : L) : pcompl a a = ⊤ := by
  rw [pcompl_eq_himp]
  exact himp_self

theorem inf_pcompl_eq_right (a b : L) : b ⊓ pcompl a b = b := by
  rw [pcompl_eq_himp]
  apply le_antisymm (inf_le_left : b ⊓ (a ⇨ b) ≤ b)
  apply le_inf le_rfl
  rw [le_himp_iff']
  exact (inf_le_right : a ⊓ b ≤ b)

theorem inf_pcompl_eq (a b : L) : a ⊓ pcompl a b = a ⊓ b := by
  rw [pcompl_eq_himp]
  exact inf_himp_self a b

theorem pcompl_inf (a b c : L) :
    pcompl a (b ⊓ c) = pcompl a b ⊓ pcompl a c := by
  rw [pcompl_eq_himp, pcompl_eq_himp, pcompl_eq_himp]
  exact himp_inf_distrib a b c

theorem pcompl_sup (a b c : L) :
    pcompl (a ⊔ b) c = pcompl a c ⊓ pcompl b c := by
  rw [pcompl_eq_himp, pcompl_eq_himp, pcompl_eq_himp]
  exact sup_himp_distrib a b c

theorem pcompl_top (a : L) : pcompl a ⊤ = ⊤ := by
  rw [pcompl_eq_himp]
  apply top_le_iff.mp
  rw [le_himp_iff]
  exact le_top

def pcomplBot (a : L) : L := pcompl a ⊥

theorem disjoint_iff_le_pcomplBot (a b : L) :
    a ⊓ b = ⊥ ↔ a ≤ pcomplBot b := by
  rw [pcomplBot, pcompl_eq_himp, le_himp_iff, le_bot_iff]

theorem pcomplBot_compl_compl (a : L) :
    pcomplBot (pcomplBot (pcomplBot a)) = pcomplBot a := by
  rw [pcomplBot, pcomplBot, pcomplBot, pcompl_eq_himp, pcompl_eq_himp,
    pcompl_eq_himp, himp_bot, himp_bot, himp_bot]
  exact compl_compl_compl a

theorem pcomplBot_sup (a b : L) :
    pcomplBot (a ⊔ b) = pcomplBot a ⊓ pcomplBot b := by
  rw [pcomplBot, pcomplBot, pcomplBot, pcompl_eq_himp, pcompl_eq_himp,
    pcompl_eq_himp, sup_himp_distrib]

end TorsionBook.Chapter29
