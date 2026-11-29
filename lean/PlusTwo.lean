import FocusR3LowerBound
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Disc005uPlusTwo

variable {O B M : Type*} [Fintype O] [Fintype B] [DecidableEq B] [DecidableEq O]

def fiber (cut : O → B) (b : B) : Finset O :=
  Finset.univ.filter (fun i => cut i = b)

/-- The exact-representation obstruction, stated for a finite signed matrix
with separating test sets. The hypotheses explicitly expose the geometric
facts needed for the Pfaffian instantiation. -/
theorem lower
    (cut : O → B) (sign : O → M → ℤ) (weight : O → ℚ)
    (probe : B → Finset M) (s : ℚ) (c : ℚ)
    (probeNonempty : ∀ b, (probe b).Nonempty) (hs : s ≠ 0) (hc : 1 < c)
    (size : ∀ b, ((probe b).card : ℚ) = c * s)
    (row : ∀ i b, ∑ x ∈ probe b, (sign i x : ℚ) = if cut i = b then s else 0)
    (unit : ∀ i x, sign i x = 1 ∨ sign i x = -1)
    (identity : ∀ x, ∑ i, weight i * (sign i x : ℚ) = 1)
    (oneProbe : Nonempty B) :
    Fintype.card B + 2 ≤ Fintype.card O := by
  classical
  have totals (b : B) : ∑ i ∈ fiber cut b, weight i = c := by
    have h : ((probe b).card : ℚ) =
        (∑ i ∈ fiber cut b, weight i) * s := calc
      ((probe b).card : ℚ) = ∑ _x ∈ probe b, (1 : ℚ) := by simp
      _ = ∑ x ∈ probe b, ∑ i, weight i * (sign i x : ℚ) := by simp only [identity]
      _ = ∑ i, ∑ x ∈ probe b, weight i * (sign i x : ℚ) := Finset.sum_comm
      _ = (∑ i ∈ fiber cut b, weight i) * s := by
        simp only [← Finset.mul_sum, row, fiber, Finset.sum_filter, Finset.sum_mul]
        congr 1
        funext i
        by_cases hi : cut i = b <;> simp [hi]
    exact mul_right_cancel₀ hs (h.symm.trans (size b))
  have covers (b : B) : ∃ i, cut i = b := by
    by_contra! no
    have h := totals b
    simp [fiber, no] at h
    linarith
  choose rep hrep using covers
  have inj : Function.Injective rep := by
    intro a b hab
    rw [← hrep a, ← hrep b, hab]
  let extra := Finset.univ \ Finset.univ.image rep
  have extraCard : extra.card + Fintype.card B = Fintype.card O := by
    simpa [extra, Finset.card_image_of_injective _ inj] using
      (Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (Finset.univ.image rep)))
  by_contra! short
  have small : extra.card ≤ 1 := by omega
  have extraMem (i : O) : i ∈ extra ↔ i ≠ rep (cut i) := by
    constructor
    · intro h eq
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨cut i, Finset.mem_univ _, eq.symm⟩)
    · intro h
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hi
      obtain ⟨b, _, eq⟩ := Finset.mem_image.mp hi
      have e : b = cut i := (hrep b).symm.trans (congrArg cut eq)
      exact h ((congrArg rep e).symm.trans eq |>.symm)
  have agreement : ∃ x : M, ∀ i, sign i x = sign (rep (cut i)) x := by
    by_cases he : extra.Nonempty
    · obtain ⟨j, hj⟩ := he
      have existsEq : ∃ x ∈ probe (cut j), sign j x = sign (rep (cut j)) x := by
        by_contra! no
        have opp (x) (hx : x ∈ probe (cut j)) :
            (sign j x : ℚ) = -(sign (rep (cut j)) x : ℚ) := by
          rcases unit j x with a|a <;> rcases unit (rep (cut j)) x with b|b
          all_goals first | exact (no x hx (a.trans b.symm)).elim | simp [a, b]
        have eq : (∑ x ∈ probe (cut j), (sign j x : ℚ)) =
            -(∑ x ∈ probe (cut j), (sign (rep (cut j)) x : ℚ)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl opp
        rw [row, row] at eq
        simp only [hrep, if_true] at eq
        exact hs (by linarith)
      obtain ⟨x, _, hx⟩ := existsEq
      refine ⟨x, fun i => ?_⟩
      by_cases hi : i ∈ extra
      · have e := Finset.card_le_one.mp small i hi j hj
        simpa only [e] using hx
      · have e : i = rep (cut i) := by simpa [extraMem] using hi
        exact congrArg (fun t => sign t x) e
    · let b := Classical.choice oneProbe
      obtain ⟨x, _⟩ := probeNonempty b
      refine ⟨x, fun i => ?_⟩
      have e : i = rep (cut i) := by
        by_contra h
        exact he ⟨i, (extraMem i).2 h⟩
      exact congrArg (fun t => sign t x) e
  obtain ⟨x, hx⟩ := agreement
  let z : ℤ := ∑ b, sign (rep b) x
  have eq : (z : ℚ) * c = 1 := calc
    (z : ℚ) * c = ∑ b, (sign (rep b) x : ℚ) * c := by
      simp [z, Finset.sum_mul]
    _ = ∑ b, ∑ i ∈ fiber cut b, weight i * (sign i x : ℚ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← totals b, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hcut : cut i = b := (Finset.mem_filter.mp hi).2
      rw [hx i, hcut]
    _ = ∑ i, weight i * (sign i x : ℚ) :=
      Finset.sum_fiberwise Finset.univ cut _
    _ = 1 := identity x
  by_cases hz : z ≤ 0
  · have h : (z : ℚ) ≤ 0 := by exact_mod_cast hz
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ c)
    linarith
  · have h : (1 : ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ c)
    linarith

#print axioms lower
end Disc005uPlusTwo
