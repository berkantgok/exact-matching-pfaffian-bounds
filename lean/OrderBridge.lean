import FocusR3LowerBound

open scoped BigOperators

namespace Disc005uOrderBridge

open FocusR3Count FocusR3LowerBound FocusR2Isolation

/-- A coefficient-by-coefficient representation of the all-ones matching
vector by order-induced Pfaffian sign rows, with rational weights. -/
def Represents {m k : ℕ} (orders : Fin k → Equiv.Perm (Vertex m))
    (weights : Fin k → ℚ) : Prop :=
  ∀ M : Matching (Vertex m),
    ∑ i, weights i * (sign (rank (orders i)) M : ℚ) = 1

theorem represents_universal {m k : ℕ}
    (orders : Fin k → Equiv.Perm (Vertex m)) (weights : Fin k → ℚ)
    (identity : Represents orders weights) : Universal orders := by
  classical
  intro adj red _ _ _ _ yes
  by_contra failed
  push Not at failed
  let S := FocusR2Existence.acceptedMatchings adj red m
  have sums (i : Fin k) : ∑ M ∈ S, (sign (rank (orders i)) M : ℚ) = 0 := by
    have hi := failed i
    simp only [coloredCoeff, coefficient, id_eq, mul_one] at hi
    exact_mod_cast hi
  have h : (S.card : ℚ) = 0 := calc
    (S.card : ℚ) = ∑ _M ∈ S, (1 : ℚ) := by simp
    _ = ∑ M ∈ S, ∑ i, weights i * (sign (rank (orders i)) M : ℚ) := by
      apply Finset.sum_congr rfl
      intro M _
      exact (identity M).symm
    _ = ∑ i, ∑ M ∈ S, weights i * (sign (rank (orders i)) M : ℚ) :=
      Finset.sum_comm
    _ = 0 := by simp only [← Finset.mul_sum, sums, mul_zero, Finset.sum_const_zero]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr yes)) (by exact_mod_cast h)

theorem represents_lower_bound_doubled {m k : ℕ}
    (orders : Fin k → Equiv.Perm (Vertex m)) (weights : Fin k → ℚ)
    (identity : Represents orders weights) : (4*m).choose (2*m) ≤ 2*k :=
  universal_lower_bound_doubled orders (represents_universal orders weights identity)

#print axioms represents_universal
#print axioms represents_lower_bound_doubled

end Disc005uOrderBridge
