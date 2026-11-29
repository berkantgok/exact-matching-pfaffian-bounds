import FocusR3Witness
import FocusR3Alternation

open scoped BigOperators

namespace FocusR3LowerBound

open FocusR3Count FocusR3Witness FocusR2Isolation

def rank {m : ℕ} (order : Equiv.Perm (Vertex m)) (v : Vertex m) : ℕ := (order.symm v).val

noncomputable def coloredCoeff {m : ℕ} (adj red : Vertex m → Vertex m → Prop) [DecidableRel red]
    (order : Equiv.Perm (Vertex m)) : ℤ :=
  coefficient id (FocusR2Existence.acceptedMatchings adj red m) (fun _ => 1) (rank order)

/-- A graph-independent vertex order list hits every simple two-colored YES graph
at target m. Only red predicates restricted to graph edges are consulted. -/
def Universal {m k : ℕ} (orders : Fin k → Equiv.Perm (Vertex m)) : Prop :=
  ∀ (adj red : Vertex m → Vertex m → Prop) [DecidableRel red],
    Symmetric adj → (∀ v, ¬ adj v v) → Symmetric red →
      (FocusR2Existence.acceptedMatchings adj red m).Nonempty →
        ∃ i, coloredCoeff adj red (orders i) ≠ 0

theorem witness_coeff {m : ℕ} (s : Balanced m) (chosen : Finset (Vertex m))
    (sub : chosen ⊆ s.val) (size : chosen.card = m) (order : Equiv.Perm (Vertex m)) :
    coloredCoeff (adj s) (red chosen) order = FocusR3Alternation.bipartiteExpansion (rank order) (side s) := by
  classical
  unfold coloredCoeff coefficient FocusR2Existence.acceptedMatchings FocusR3Alternation.bipartiteExpansion
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : ∀ v, adj s v (f.val v)
  · have redExact := (red_count s chosen sub f h).trans size
    have hs : ∀ v, side s v ≠ side s (f.val v) := h
    simp [h, hs, redExact]
  · have hs : ¬ ∀ v, side s v ≠ side s (f.val v) := h
    simp [h, hs]

theorem witness_alternates {m : ℕ} (s : Balanced m) (chosen : Finset (Vertex m))
    (sub : chosen ⊆ s.val) (size : chosen.card = m) (order : Equiv.Perm (Vertex m))
    (detected : coloredCoeff (adj s) (red chosen) order ≠ 0) : Alternates s order := by
  intro i j adjacent same
  rw [witness_coeff s chosen sub size order] at detected
  apply detected
  have inj : Function.Injective (rank order) := Fin.val_injective.comp order.symm.injective
  have hr : rank order (order j) = rank order (order i) + 1 := by
    simpa [rank] using adjacent.symm
  exact FocusR3Alternation.bipartite_zero_of_same_side_adjacent
    (rank order) inj (side s) (order i) (order j) hr same

/-- Full lower bound in the signed matching definition of the Pfaffian
coefficient, on the original simple two-colored graph domain. -/
theorem universal_lower_bound {m k : ℕ} (positive : 0 < m)
    (orders : Fin k → Equiv.Perm (Vertex m)) (covers : Universal orders) :
    (4*m).choose (2*m) / 2 ≤ k := by
  apply alternating_cover_lower positive orders
  intro s
  obtain ⟨chosen, sub, size, yes⟩ := exists_colored_yes s
  obtain ⟨i, hits⟩ := covers (adj s) (red chosen) (adj_symm s) (fun _ h => h rfl)
    (red_symm chosen) yes
  exact ⟨i, witness_alternates s chosen sub size (orders i) hits⟩

/-- An exact doubled version, including the empty graph. -/
theorem universal_lower_bound_doubled {m k : ℕ}
    (orders : Fin k → Equiv.Perm (Vertex m)) (covers : Universal orders) :
    (4*m).choose (2*m) ≤ 2*k := by
  by_cases positive : 0 < m
  · obtain ⟨h, eq⟩ := middle_choose_even positive
    have bound := universal_lower_bound positive orders covers
    omega
  · have zero : m = 0 := by omega
    subst m
    let empty : Balanced 0 := ⟨∅, by decide⟩
    obtain ⟨chosen, _, _, yes⟩ := exists_colored_yes empty
    obtain ⟨i, _⟩ := covers (adj empty) (red chosen) (adj_symm empty) (fun _ h => h rfl)
      (red_symm chosen) yes
    have := i.isLt
    simp
    omega

#print axioms witness_coeff
#print axioms universal_lower_bound
#print axioms universal_lower_bound_doubled

end FocusR3LowerBound
