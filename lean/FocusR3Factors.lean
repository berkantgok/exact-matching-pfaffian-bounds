import FocusR2Matrix
import Mathlib.Algebra.Polynomial.Basic

open scoped BigOperators
open Polynomial

namespace FocusR3Factors

open FocusR2Matrix

private def pairSlots (n : ℕ) : Fin n × Fin 2 ≃ Fin (n * 2) where
  toFun x := ⟨2 * x.1.val + x.2.val, by omega⟩
  invFun x := (⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv x := by apply Fin.ext; dsimp; omega

noncomputable def edgeWeight {n : ℕ} (selected : Finset (Fin (n*2))) (u v : Fin (n*2)) : ℤ[X] :=
  if u ∈ selected ∨ v ∈ selected then X else 1

/-- If a selected part meets a matching at most once per edge, its size gives
the exact degree of the product of red/blue weights in that term. -/
theorem product_eq_X_pow {n : ℕ} (f : PerfectMatching n)
    (selected : Finset (Fin (n * 2)))
    (unique : ∀ v ∈ selected, f.val v ∉ selected) :
    (∏ i : Fin n, edgeWeight selected (endpoint (canonicalOfMatching f).val i 0)
      (endpoint (canonicalOfMatching f).val i 1)) = X ^ selected.card := by
  classical
  let ep := (pairSlots n).trans (canonicalOfMatching f).val
  let redIndices : Finset (Fin n) := Finset.univ.filter fun i => ep (i, 0) ∈ selected ∨ ep (i, 1) ∈ selected
  let selectedEndpoint (i : Fin n) := if ep (i, 0) ∈ selected then ep (i, 0) else ep (i, 1)
  have both (i : Fin n) (h : ep (i, 0) ∈ selected) : ep (i, 1) ∉ selected := by
    change endpoint (canonicalOfMatching f).val i 1 ∉ selected
    rw [← canonicalOfMatching_mate]; exact unique _ h
  have card : redIndices.card = selected.card := by
    apply Finset.card_bij (fun i _ => selectedEndpoint i)
    · intro i hi
      have he : ep (i, 0) ∈ selected ∨ ep (i, 1) ∈ selected := (Finset.mem_filter.mp hi).2
      rcases he with ha | hb
      · simp [selectedEndpoint, ha]
      · by_cases h : ep (i, 0) ∈ selected <;> simp [selectedEndpoint, h, hb]
    · intro i _ j _ eq
      by_cases a : ep (i, 0) ∈ selected <;> by_cases b : ep (j, 0) ∈ selected <;>
        simp only [selectedEndpoint, a, b, if_true, if_false] at eq <;>
        exact congrArg Prod.fst (ep.injective eq)
    · intro v hv
      obtain ⟨⟨i, b⟩, rfl⟩ := ep.surjective v
      have cases : b = 0 ∨ b = 1 := by omega
      rcases cases with rfl | rfl
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩, by simp [selectedEndpoint, hv]⟩
      · have ha : ep (i, 0) ∉ selected := fun h => both i h hv
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv⟩, by simp [selectedEndpoint, ha]⟩
  change (∏ i : Fin n, if ep (i, 0) ∈ selected ∨ ep (i, 1) ∈ selected then X else 1) = _
  rw [← Finset.prod_filter, ← card, Finset.prod_const]

#print axioms product_eq_X_pow

end FocusR3Factors
