import PlusTwo
import OrderBridge

open scoped BigOperators
open FocusR3Count FocusR3LowerBound FocusR3Witness FocusR2Isolation

namespace Disc005uPlusTwo

private noncomputable instance matchingsFintype (m : ℕ) :
    Fintype (Matching (Vertex m)) := Fintype.ofFinite _

noncomputable def probe {m : ℕ} (b : Balanced m) : Finset (Matching (Vertex m)) := by
  classical
  exact Finset.univ.filter (fun f => ∀ v, side b v ≠ side b (f.val v))

theorem probe_nonempty {m : ℕ} (b : Balanced m) : (probe b).Nonempty := by
  classical
  obtain ⟨f, hf⟩ := exists_supported b
  exact ⟨f, by simpa [probe, adj] using hf⟩

theorem probe_sum {m : ℕ} (b : Balanced m) (o : Equiv.Perm (Vertex m)) :
    ∑ f ∈ probe b, (sign (rank o) f : ℚ) =
      (FocusR3Alternation.bipartiteExpansion (rank o) (side b) : ℚ) := by
  classical
  unfold probe FocusR3Alternation.bipartiteExpansion
  rw [Finset.sum_filter, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  split <;> simp_all

theorem nonalternating_zero {m : ℕ} (b : Balanced m) (o : Equiv.Perm (Vertex m))
    (notAlt : ¬ Alternates b o) :
    ∑ f ∈ probe b, (sign (rank o) f : ℚ) = 0 := by
  rw [probe_sum]
  unfold Alternates at notAlt
  push Not at notAlt
  obtain ⟨i, j, next, same⟩ := notAlt
  have inj : Function.Injective (rank o) := Fin.val_injective.comp o.symm.injective
  have adjacent : rank o (o j) = rank o (o i) + 1 := by simpa [rank] using next.symm
  rw [FocusR3Alternation.bipartite_zero_of_same_side_adjacent
    (rank o) inj (side b) (o i) (o j) adjacent same]
  rfl

theorem sign_unit {m : ℕ} (o : Equiv.Perm (Vertex m)) (f : Matching (Vertex m)) :
    sign (rank o) f = 1 ∨ sign (rank o) f = -1 := by
  unfold sign FocusR2Swap.matchingSign FocusR2Swap.crossSign
  have h (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      rcases ih with hp|hn
      · simp [hp]
      · simp [hn]
  exact h _

/-- The remaining geometric hypotheses supply exactly one representative
per unordered balanced cut and the common alternating-cut sign sum. -/
theorem pfaffian_plus_two_of_geometry {m k : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] [Nonempty B]
    (orders : Fin k → Equiv.Perm (Vertex m)) (weights : Fin k → ℚ)
    (identity : Disc005uOrderBridge.Represents orders weights)
    (half : B → Balanced m) (cut : Fin k → B) (s c : ℚ)
    (cutCard : 2 * Fintype.card B = (4*m).choose (2*m))
    (hs : s ≠ 0) (hc : 1 < c)
    (size : ∀ b, ((probe (half b)).card : ℚ) = c * s)
    (exclusive : ∀ i b, cut i ≠ b → ¬ Alternates (half b) (orders i))
    (alternatingSum : ∀ i, (FocusR3Alternation.bipartiteExpansion
      (rank (orders i)) (side (half (cut i))) : ℚ) = s) :
    (4*m).choose (2*m) + 4 ≤ 2*k := by
  have bound := lower cut (fun i f => sign (rank (orders i)) f) weights
    (fun b => probe (half b)) s c (fun b => probe_nonempty (half b)) hs hc size
    (by
      intro i b
      by_cases h : cut i = b
      · simpa [h, probe_sum] using alternatingSum i
      · simpa [h] using nonalternating_zero (half b) (orders i) (exclusive i b h))
    (fun i f => sign_unit (orders i) f) identity inferInstance
  simp only [Fintype.card_fin] at bound
  omega

#print axioms pfaffian_plus_two_of_geometry
end Disc005uPlusTwo
