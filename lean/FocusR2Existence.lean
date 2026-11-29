import FocusR2Isolation
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators

namespace FocusR2Existence

open FocusR2Isolation

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
private theorem compatible_map {E : Type*} (rank : V → ℕ) (edge : E → V × V)
    (adj : ∀ e, rank (edge e).2 = rank (edge e).1 + 1)
    (disjoint : ∀ e f, e ≠ f →
      ((edge e).1 ≠ (edge f).1 ∧ (edge e).1 ≠ (edge f).2) ∧
      ((edge e).2 ≠ (edge f).1 ∧ (edge e).2 ≠ (edge f).2))
    (edges : List E) (unique : edges.Nodup) : compatible rank (edges.map edge) := by
  induction edges with
  | nil => trivial
  | cons e edges ih =>
    have h := List.nodup_cons.mp unique
    refine ⟨adj e, ?_, ?_, ih h.2⟩
    · rintro ⟨p, hp, endpoint⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      have dif : e ≠ f := fun eq => h.1 (eq ▸ hf)
      exact endpoint.elim (disjoint e f dif).1.1 (disjoint e f dif).1.2
    · rintro ⟨p, hp, endpoint⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      have dif : e ≠ f := fun eq => h.1 (eq ▸ hf)
      exact endpoint.elim (disjoint e f dif).2.1 (disjoint e f dif).2.2

/-- A nonzero-weight accepted matching guarantees an injective rank with nonzero
signed matching sum. No ordering or sign hypotheses are needed on the input. -/
theorem exists_detecting_order (accepted : Finset (Matching V)) (weight : Matching V → ℤ)
    (witness : Matching V) (present : witness ∈ accepted) (nonzero : weight witness ≠ 0) :
    ∃ rank : V → ℕ, Function.Injective rank ∧ coefficient id accepted weight rank ≠ 0 := by
  classical
  let E := FocusR2Swap.EdgeRep witness.val
  let slots : E × Bool ≃ V := FocusR2Swap.slotEquiv witness.val witness.property.1 witness.property.2
  let index := Fintype.equivFin E
  let edge (e : E) : V × V := (slots (e, false), slots (e, true))
  let slotRank (p : E × Bool) := 2 * (index p.1).val + if p.2 then 1 else 0
  let rank := slotRank ∘ slots.symm
  have slotInj : Function.Injective slotRank := by
    rintro ⟨e, b⟩ ⟨f, c⟩ same
    have eq : 2 * (index e).val + (if b then 1 else 0) =
        2 * (index f).val + (if c then 1 else 0) := same
    cases b <;> cases c <;> simp at eq
    · have first : e = f := index.injective (Fin.ext (by omega))
      simp [first]
    · omega
    · omega
    · have first : e = f := index.injective (Fin.ext (by omega))
      simp [first]
  have inj : Function.Injective rank := slotInj.comp slots.symm.injective
  have adj (e : E) : rank (edge e).2 = rank (edge e).1 + 1 := by simp [rank, edge, slotRank]
  have disjoint (e f : E) (h : e ≠ f) :
      ((edge e).1 ≠ (edge f).1 ∧ (edge e).1 ≠ (edge f).2) ∧
      ((edge e).2 ≠ (edge f).1 ∧ (edge e).2 ≠ (edge f).2) := by
    have apart (b c : Bool) : slots (e, b) ≠ slots (f, c) :=
      fun eq => h (congrArg Prod.fst (slots.injective eq))
    exact ⟨⟨apart _ _, apart _ _⟩, apart _ _, apart _ _⟩
  let reps : List E := Finset.univ.toList
  let pairs := reps.map edge
  have pairsCompatible : compatible rank pairs := compatible_map rank edge adj disjoint reps (Finset.nodup_toList _)
  have agree (other : Matching V) : (∀ p ∈ pairs, other.val p.1 = p.2) ↔ other = witness := by
    have atEdge (e : E) : edge e ∈ pairs := List.mem_map.mpr ⟨e, by simp [reps], rfl⟩
    have firstSlot (e : E) : slots (e, false) = e.val := rfl
    have secondSlot (e : E) : slots (e, true) = witness.val e.val := rfl
    constructor
    · intro agrees
      apply Subtype.ext
      funext v
      obtain ⟨⟨e, bit⟩, rfl⟩ := slots.surjective v
      have first : other.val e.val = witness.val e.val := by
        simpa only [edge, firstSlot, secondSlot] using agrees (edge e) (atEdge e)
      cases bit
      · simpa only [firstSlot] using first
      · rw [secondSlot, ← first, other.property.1, first, witness.property.1]
    · intro eq p hp
      rw [eq]
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      change witness.val (slots (e, false)) = slots (e, true)
      rw [firstSlot, secondSlot]
  have filteredValue : coefficient id accepted (keep id weight pairs) rank =
      sign rank witness * weight witness := by
    unfold coefficient
    rw [Finset.sum_eq_single_of_mem witness present]
    · simp only [id_eq, keep, if_pos ((agree witness).2 rfl)]
    · intro other _ unequal
      have notAgree : ¬ ∀ p ∈ pairs, other.val p.1 = p.2 := fun h => unequal ((agree other).1 h)
      simp only [id_eq, keep, if_neg notAgree, mul_zero]
  have filtered : coefficient id accepted (keep id weight pairs) rank ≠ 0 := by
    rw [filteredValue]
    exact mul_ne_zero (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) nonzero
  obtain ⟨perm, _, detected⟩ := isolate_adjacent id accepted rank inj pairs pairsCompatible weight filtered
  exact ⟨rank ∘ perm, inj.comp perm.injective, detected⟩

#print axioms exists_detecting_order

noncomputable def acceptedMatchings (adj red : V → V → Prop) [DecidableRel red]
    (target : Nat) : Finset (Matching V) := by
  classical
  letI : Fintype (Matching V) := Fintype.ofFinite _
  exact Finset.univ.filter fun f =>
    (∀ v, adj v (f.val v)) ∧
      (Finset.univ.filter fun v => v < f.val v ∧ red v (f.val v)).card = target

/-- Every YES instance in the graph matching-sum formulation has a rank
whose exact-color signed coefficient is nonzero. -/
theorem graph_yes_has_detecting_order (adj red : V → V → Prop) [DecidableRel red]
    (target : Nat) (witness : Matching V)
    (supported : ∀ v, adj v (witness.val v))
    (exactRed : (Finset.univ.filter fun v => v < witness.val v ∧ red v (witness.val v)).card = target) :
    ∃ rank : V → ℕ, Function.Injective rank ∧
      coefficient id (acceptedMatchings adj red target) (fun _ => 1) rank ≠ 0 := by
  have present : witness ∈ acceptedMatchings adj red target := by
    simp only [acceptedMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨supported, exactRed⟩
  exact exists_detecting_order _ _ witness present (by decide)

#print axioms graph_yes_has_detecting_order

end FocusR2Existence
