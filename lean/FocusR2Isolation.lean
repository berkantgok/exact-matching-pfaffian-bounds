import FocusR2Swap

open scoped BigOperators

namespace FocusR2Isolation

variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Matching (V : Type*) := {mate : V → V //
  Function.Involutive mate ∧ ∀ v, mate v ≠ v}

def sign (rank : V → ℕ) (matching : Matching V) : ℤ :=
  FocusR2Swap.matchingSign matching.val matching.property.1 matching.property.2 rank

noncomputable def coefficient {I : Type*} (matchings : I → Matching V)
    (accepted : Finset I) (weight : I → ℤ) (rank : V → ℕ) : ℤ :=
  ∑ i ∈ accepted, sign rank (matchings i) * weight i

noncomputable def restrict {I : Type*} (matchings : I → Matching V)
    (weight : I → ℤ) (u v : V) : I → ℤ :=
  fun i => if (matchings i).val u = v then weight i else 0

/-- Averaging the two adjacent orientations keeps exactly the terms using
the swapped edge. The integer formulation needs no division. -/
theorem swap_sum {I : Type*} (matchings : I → Matching V) (accepted : Finset I)
    (weight : I → ℤ) (rank : V → ℕ) (injective : Function.Injective rank)
    (u v : V) (adjacent : rank v = rank u + 1) :
    coefficient matchings accepted weight rank +
      coefficient matchings accepted weight (rank ∘ Equiv.swap u v) =
        2 * coefficient matchings accepted (restrict matchings weight u v) rank := by
  unfold coefficient
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have rule : sign (rank ∘ Equiv.swap u v) (matchings i) =
      if (matchings i).val u = v then sign rank (matchings i) else -sign rank (matchings i) :=
    FocusR2Swap.adjacent_swap_matchingSign _ (matchings i).property.1
      (matchings i).property.2 rank injective u v adjacent
  rw [rule]
  by_cases h : (matchings i).val u = v
  · simp only [h, if_true, restrict, two_mul]
  · simp [h, restrict]

def used (pairs : List (V × V)) (x : V) : Prop :=
  ∃ p ∈ pairs, x = p.1 ∨ x = p.2

def compatible (rank : V → ℕ) : List (V × V) → Prop
  | [] => True
  | (u, v) :: rest => rank v = rank u + 1 ∧ ¬ used rest u ∧ ¬ used rest v ∧ compatible rank rest

noncomputable def keep {I : Type*} (matchings : I → Matching V)
    (weight : I → ℤ) (pairs : List (V × V)) : I → ℤ := by
  classical
  exact fun i => if ∀ p ∈ pairs, (matchings i).val p.1 = p.2 then weight i else 0

private theorem keep_cons {I : Type*} (matchings : I → Matching V) (weight : I → ℤ)
    (u v : V) (rest : List (V × V)) :
    keep matchings weight ((u, v) :: rest) = keep matchings (restrict matchings weight u v) rest := by
  classical
  funext i
  by_cases h : (matchings i).val u = v <;> simp [keep, restrict, h]

/-- If the initial coefficient restricted to a list of disjoint adjacent
edges is nonzero, some composition of those swaps detects a nonzero unrestricted
coefficient. The output permutation fixes every unused vertex. -/
theorem isolate_adjacent {I : Type*} (matchings : I → Matching V) (accepted : Finset I)
    (rank : V → ℕ) (injective : Function.Injective rank) (pairs : List (V × V))
    (compatiblePairs : compatible rank pairs) (weight : I → ℤ)
    (nonzero : coefficient matchings accepted (keep matchings weight pairs) rank ≠ 0) :
    ∃ perm : Equiv.Perm V, (∀ x, ¬ used pairs x → perm x = x) ∧
      coefficient matchings accepted weight (rank ∘ perm) ≠ 0 := by
  induction pairs generalizing weight with
  | nil =>
    refine ⟨Equiv.refl _, fun _ _ => rfl, ?_⟩
    have noEdges : keep matchings weight [] = weight := by
      funext i
      simp [keep]
    rw [noEdges] at nonzero
    exact nonzero
  | cons pair rest ih =>
    obtain ⟨u, v⟩ := pair
    obtain ⟨adj, unusedU, unusedV, restCompatible⟩ := compatiblePairs
    rw [keep_cons] at nonzero
    obtain ⟨perm, fixed, seen⟩ := ih restCompatible _ nonzero
    let rank' := rank ∘ perm
    have adjacent' : rank' v = rank' u + 1 := by
      simpa [rank', fixed u unusedU, fixed v unusedV] using adj
    have equation := swap_sum matchings accepted weight rank' (injective.comp perm.injective) u v adjacent'
    have outside {x : V} (hx : ¬ used ((u, v) :: rest) x) :
        ¬ used rest x ∧ x ≠ u ∧ x ≠ v := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨p, mem, equality⟩
        exact hx ⟨p, List.mem_cons_of_mem _ mem, equality⟩
      · exact fun e => hx ⟨(u, v), List.mem_cons_self, Or.inl e⟩
      · exact fun e => hx ⟨(u, v), List.mem_cons_self, Or.inr e⟩
    by_cases good : coefficient matchings accepted weight rank' ≠ 0
    · exact ⟨perm, fun _ hx => fixed _ (outside hx).1, good⟩
    · refine ⟨(Equiv.swap u v).trans perm, ?_, ?_⟩
      · intro x hx
        obtain ⟨hr, hu, hv⟩ := outside hx
        simp [Equiv.swap_apply_def, hu, hv, fixed x hr]
      · intro zero
        change coefficient matchings accepted weight (rank' ∘ Equiv.swap u v) = 0 at zero
        rw [Classical.not_not.mp good, zero, zero_add] at equation
        change coefficient matchings accepted (restrict matchings weight u v) rank' ≠ 0 at seen
        exact seen (by omega)

#print axioms swap_sum
#print axioms isolate_adjacent

end FocusR2Isolation
