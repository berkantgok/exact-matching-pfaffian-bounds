import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace Round2Pfaffian

/-- A chord has exactly one endpoint of the other chord in its interior. -/
def crosses (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (a < d ∧ d < b ∧ b < c) ∨
  (b < c ∧ c < a ∧ a < d) ∨ (b < d ∧ d < a ∧ a < c) ∨
  (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
  (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a)

instance (a b c d : ℕ) : Decidable (crosses a b c d) := by
  unfold crosses
  infer_instance

def pairingCrosses (rank : Fin 4 → ℕ) (p : Fin 3) : Prop :=
  if p = 0 then crosses (rank 0) (rank 1) (rank 2) (rank 3)
  else if p = 1 then crosses (rank 0) (rank 2) (rank 1) (rank 3)
  else crosses (rank 0) (rank 3) (rank 1) (rank 2)

instance (rank : Fin 4 → ℕ) (p : Fin 3) : Decidable (pairingCrosses rank p) := by
  unfold pairingCrosses
  by_cases h0 : p = 0
  · rw [if_pos h0]
    infer_instance
  · rw [if_neg h0]
    split <;> infer_instance

def signature (rank : Fin 4 → ℕ) : Fin 3 :=
  if pairingCrosses rank 0 then 0 else if pairingCrosses rank 1 then 1 else 2

private theorem distinct_ranks (rank : Fin 4 → ℕ) (h : Function.Injective rank) :
    rank 0 ≠ rank 1 ∧ rank 0 ≠ rank 2 ∧ rank 0 ≠ rank 3 ∧
      rank 1 ≠ rank 2 ∧ rank 1 ≠ rank 3 ∧ rank 2 ≠ rank 3 := by
  exact ⟨fun e => (by decide : (0 : Fin 4) ≠ 1) (h e),
    fun e => (by decide : (0 : Fin 4) ≠ 2) (h e),
    fun e => (by decide : (0 : Fin 4) ≠ 3) (h e),
    fun e => (by decide : (1 : Fin 4) ≠ 2) (h e),
    fun e => (by decide : (1 : Fin 4) ≠ 3) (h e),
    fun e => (by decide : (2 : Fin 4) ≠ 3) (h e)⟩

private theorem fin3_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  have hp := p.isLt
  rcases p with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

set_option maxHeartbeats 1000000 in
theorem crossing_exists_unique (rank : Fin 4 → ℕ) (h : Function.Injective rank) (p : Fin 3) :
    pairingCrosses rank p ↔ p = signature rank := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := distinct_ranks rank h
  rcases lt_or_gt_of_ne h01 with a01 | a10 <;>
    rcases lt_or_gt_of_ne h02 with a02 | a20 <;>
    rcases lt_or_gt_of_ne h03 with a03 | a30 <;>
    rcases lt_or_gt_of_ne h12 with a12 | a21 <;>
    rcases lt_or_gt_of_ne h13 with a13 | a31 <;>
    rcases lt_or_gt_of_ne h23 with a23 | a32 <;>
    (try (exfalso; omega)) <;>
    rcases fin3_cases p with rfl | rfl | rfl <;>
    simp_all [signature, pairingCrosses, crosses, Nat.lt_asymm]

def termSign (rank : Fin 4 → ℕ) (p : Fin 3) : ℤ :=
  if pairingCrosses rank p then -1 else 1

def localCoefficient (rank : Fin 4 → ℕ) (deleted : Fin 3) : ℤ :=
  (if deleted = 0 then 0 else termSign rank 0) +
  (if deleted = 1 then 0 else termSign rank 1) +
  (if deleted = 2 then 0 else termSign rank 2)

theorem localCoefficient_exact (rank : Fin 4 → ℕ) (h : Function.Injective rank)
    (deleted : Fin 3) : localCoefficient rank deleted ≠ 0 ↔ deleted = signature rank := by
  have h0 := crossing_exists_unique rank h 0
  have h1 := crossing_exists_unique rank h 1
  have h2 := crossing_exists_unique rank h 2
  rcases fin3_cases (signature rank) with e | e | e <;>
    rcases fin3_cases deleted with rfl | rfl | rfl <;>
    simp [localCoefficient, termSign, h0, h1, h2, e]

def blockCoefficient {m : ℕ} (ranks : Fin m → Fin 4 → ℕ) (deleted : Fin m → Fin 3) : ℤ :=
  ∏ j, localCoefficient (ranks j) (deleted j)

theorem witness_cover_surjective {m k : ℕ} (ranks : Fin k → Fin m → Fin 4 → ℕ)
    (distinct : ∀ i j, Function.Injective (ranks i j))
    (covers : ∀ deleted, ∃ i, blockCoefficient (ranks i) deleted ≠ 0) :
    Function.Surjective (fun i j => signature (ranks i j)) := by
  intro deleted
  obtain ⟨i, hi⟩ := covers deleted
  refine ⟨i, funext fun j => ?_⟩
  have hj : localCoefficient (ranks i j) (deleted j) ≠ 0 := by
    intro hz
    apply hi
    unfold blockCoefficient
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hz, Int.zero_mul]
  exact ((localCoefficient_exact (ranks i j) (distinct i j) (deleted j)).mp hj).symm

theorem witness_cover_lower_bound {m k : ℕ} (ranks : Fin k → Fin m → Fin 4 → ℕ)
    (distinct : ∀ i j, Function.Injective (ranks i j))
    (covers : ∀ deleted, ∃ i, blockCoefficient (ranks i) deleted ≠ 0) : 3^m ≤ k := by
  have bound := Fintype.card_le_of_surjective _ (witness_cover_surjective ranks distinct covers)
  simpa [Fintype.card_pi_const] using bound

#print axioms crossing_exists_unique
#print axioms witness_cover_surjective
#print axioms witness_cover_lower_bound

end Round2Pfaffian
