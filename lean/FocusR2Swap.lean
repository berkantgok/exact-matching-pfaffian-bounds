import FocusInterblock
import Mathlib.Algebra.Ring.Commute

open scoped BigOperators

namespace FocusR2Swap

open FocusLeanReferee (bit crossing_parity)

variable {V : Type*} [DecidableEq V]

/-- Only the mutual comparison of two adjacent vertices changes when they are swapped. -/
theorem adjacent_compare (rank : V → ℕ) (inj : Function.Injective rank) (u v x y : V)
    (adj : rank v = rank u + 1) (forward : (x, y) ≠ (u, v))
    (backward : (x, y) ≠ (v, u)) :
    rank (Equiv.swap u v x) < rank (Equiv.swap u v y) ↔ rank x < rank y := by
  have selfU : Equiv.swap u v u = v := Equiv.swap_apply_left _ _
  have selfV : Equiv.swap u v v = u := Equiv.swap_apply_right _ _
  have fixed {w : V} (hu : w ≠ u) (hv : w ≠ v) : Equiv.swap u v w = w := by
    simp [Equiv.swap_apply_def, hu, hv]
  have neqRank {a b : V} (h : a ≠ b) : rank a ≠ rank b := fun e => h (inj e)
  by_cases xu : x = u
  · subst x
    by_cases yu : y = u
    · subst y
      simp
    · have yv : y ≠ v := fun e => forward (by rw [e])
      rw [selfU, fixed yu yv]
      have hU := neqRank yu
      have hV := neqRank yv
      omega
  · by_cases xv : x = v
    · subst x
      by_cases yv : y = v
      · subst y
        simp
      · have yu : y ≠ u := fun e => backward (by rw [e])
        rw [selfV, fixed yu yv]
        have hU := neqRank yu
        have hV := neqRank yv
        omega
    · rw [fixed xu xv]
      by_cases yu : y = u
      · subst y
        rw [selfU]
        have hU := neqRank xu
        have hV := neqRank xv
        omega
      · by_cases yv : y = v
        · subst y
          rw [selfV]
          have hU := neqRank xu
          have hV := neqRank xv
          omega
        · rw [fixed yu yv]

private theorem sum_parity {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) : (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.add_mod (f i), Nat.add_mod (g i), hf, hs]

variable {E : Type*} [Fintype E] [LinearOrder E]

/-- Each edge has two slots, and the edge index orders otherwise unordered edge pairs. -/
def crossCount (rank : E × Bool → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then bit (Round2Pfaffian.crosses
    (rank (i, false)) (rank (i, true)) (rank (j, false)) (rank (j, true))) else 0

def contribution (rank : E × Bool → ℕ) (xy : (E × Bool) × (E × Bool)) : ℕ :=
  if xy.1.1 < xy.2.1 then bit (rank xy.1 < rank xy.2) else 0

def width (rank : E × Bool → ℕ) : ℕ := ∑ xy, contribution rank xy

theorem crossCount_parity (rank : E × Bool → ℕ) (inj : Function.Injective rank) :
    crossCount rank % 2 = width rank % 2 := by
  classical
  unfold crossCount width
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i : E, ∑ j : E, ∑ a : Bool, ∑ b : Bool,
          contribution rank ((i, a), (j, b))) % 2 := by
      apply sum_parity
      intro i _
      apply sum_parity
      intro j _
      by_cases h : i < j
      · have sep (a b : Bool) : rank (i, a) ≠ rank (j, b) :=
          fun e => h.ne (congrArg Prod.fst (inj e))
        have ends (k : E) : rank (k, false) ≠ rank (k, true) :=
          fun e => Bool.false_ne_true (congrArg Prod.snd (inj e))
        rw [if_pos h, crossing_parity _ _ _ _ (ends i) (sep _ _) (sep _ _) (sep _ _) (sep _ _) (ends j)]
        simp only [contribution, if_pos h, Fintype.sum_bool, Nat.mod_mod]
        ac_rfl
      · simp [contribution, h]
    _ = _ := by
      congr 1
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

/-- Integer sign used for a matching term in the crossing expansion. -/
def crossSign (rank : E × Bool → ℕ) : ℤ := (-1) ^ crossCount rank

omit [Fintype E] in
private theorem change_in_contribution (rank : E × Bool → ℕ) (inj : Function.Injective rank)
    (u v : E × Bool) (adj : rank v = rank u + 1) (xy : (E × Bool) × (E × Bool)) :
    (contribution (rank ∘ Equiv.swap u v) xy : ℤ) - (contribution rank xy : ℤ) =
      (if xy = (u, v) then (if u.1 < v.1 then (-1 : ℤ) else 0) else 0) +
      (if xy = (v, u) then (if v.1 < u.1 then (1 : ℤ) else 0) else 0) := by
  have different : u ≠ v := fun h => by have e := congrArg rank h; omega
  have huv : (u, v) ≠ (v, u) := fun h => different (congrArg Prod.fst h)
  have hnuv : ¬ rank v < rank u := by omega
  have hpuv : rank u < rank v := by omega
  rcases eq_or_ne xy (u, v) with rfl | forward
  · by_cases h : u.1 < v.1 <;> simp [contribution, bit, h, huv, hnuv, hpuv]
  · rcases eq_or_ne xy (v, u) with rfl | backward
    · by_cases h : v.1 < u.1 <;> simp [contribution, bit, h, huv.symm, hnuv, hpuv]
    · rcases xy with ⟨x, y⟩
      simp [contribution, Function.comp_apply, forward, backward,
        adjacent_compare rank inj u v x y adj forward backward]

private theorem change_in_width (rank : E × Bool → ℕ) (inj : Function.Injective rank)
    (u v : E × Bool) (adj : rank v = rank u + 1) :
    (width (rank ∘ Equiv.swap u v) : ℤ) - (width rank : ℤ) =
      (if u.1 < v.1 then (-1 : ℤ) else 0) + (if v.1 < u.1 then 1 else 0) := by
  unfold width
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp_rw [change_in_contribution rank inj u v adj, Finset.sum_add_distrib]
  simp

/-- The sign stays fixed when adjacent vertices are partners. Otherwise it
changes sign. Both alternatives hold for every ordering of the other vertices. -/
theorem adjacent_swap_crossSign (rank : E × Bool → ℕ) (inj : Function.Injective rank)
    (u v : E × Bool) (adj : rank v = rank u + 1) :
    crossSign (rank ∘ Equiv.swap u v) =
      if u.1 = v.1 then crossSign rank else -crossSign rank := by
  have swappedInj : Function.Injective (rank ∘ Equiv.swap u v) :=
    inj.comp (Equiv.swap u v).injective
  have delta := change_in_width rank inj u v adj
  unfold crossSign
  rw [neg_one_pow_eq_pow_mod_two (crossCount (rank ∘ Equiv.swap u v)),
    crossCount_parity _ swappedInj, neg_one_pow_eq_pow_mod_two (crossCount rank), crossCount_parity _ inj]
  rcases lt_trichotomy u.1 v.1 with lt | eq | gt
  · simp only [lt, if_true, not_lt_of_ge (le_of_lt lt), if_false] at delta
    rw [if_neg lt.ne]
    have parity : (width (rank ∘ Equiv.swap u v)) % 2 = 1 - width rank % 2 := by omega
    rw [parity]
    have cases : width rank % 2 = 0 ∨ width rank % 2 = 1 := by omega
    rcases cases with h | h <;> rw [h] <;> decide
  · have h : width (rank ∘ Equiv.swap u v) = width rank := by
      simp only [eq, lt_irrefl, if_false] at delta
      omega
    rw [h, if_pos eq]
  · simp only [gt, if_true, not_lt_of_ge (le_of_lt gt), if_false] at delta
    rw [if_neg gt.ne.symm]
    have parity : (width (rank ∘ Equiv.swap u v)) % 2 = 1 - width rank % 2 := by omega
    rw [parity]
    have cases : width rank % 2 = 0 ∨ width rank % 2 = 1 := by omega
    rcases cases with h | h <;> rw [h] <;> decide

#print axioms adjacent_compare
#print axioms crossCount_parity
#print axioms adjacent_swap_crossSign

section PartnerMap

variable {W : Type*} [LinearOrder W]

/-- One edge representative per pair of an involution, selected by a fixed
label order that is independent of the rank being swapped. -/
def EdgeRep (mate : W → W) := { x // x < mate x }

instance (mate : W → W) : LinearOrder (EdgeRep mate) :=
  inferInstanceAs (LinearOrder { x // x < mate x })

instance [Fintype W] (mate : W → W) : Fintype (EdgeRep mate) :=
  inferInstanceAs (Fintype { x // x < mate x })

/-- Label each vertex by its edge and its slot in the edge. The only
assumptions are the defining properties of a perfect-matching partner map. -/
def slotEquiv (mate : W → W) (inv : Function.Involutive mate) (neq : ∀ x, mate x ≠ x) :
    EdgeRep mate × Bool ≃ W where
  toFun p := if p.2 then mate p.1.val else p.1.val
  invFun x := if h : x < mate x then (⟨x, h⟩, false) else
    (⟨mate x, by rw [inv x]; exact lt_of_le_of_ne (le_of_not_gt h) (neq x)⟩, true)
  left_inv p := by
    obtain ⟨⟨r, hr⟩, b⟩ := p
    cases b
    · simp [hr]
    · have hn : ¬ mate r < r := not_lt_of_ge hr.le
      simp [inv r, hn]
  right_inv x := by
    by_cases h : x < mate x <;> simp [h, inv x]

theorem same_edge_iff_partner (mate : W → W) (inv : Function.Involutive mate)
    (neq : ∀ x, mate x ≠ x) (u v : W) (different : u ≠ v) :
    ((slotEquiv mate inv neq).symm u).1 = ((slotEquiv mate inv neq).symm v).1 ↔ mate u = v := by
  change ((if h : u < mate u then ((⟨u, h⟩, false) : EdgeRep mate × Bool) else
    (⟨mate u, by rw [inv u]; exact lt_of_le_of_ne (le_of_not_gt h) (neq u)⟩, true))).1 =
    ((if h : v < mate v then ((⟨v, h⟩, false) : EdgeRep mate × Bool) else
    (⟨mate v, by rw [inv v]; exact lt_of_le_of_ne (le_of_not_gt h) (neq v)⟩, true))).1 ↔
      mate u = v
  by_cases hu : u < mate u <;> by_cases hv : v < mate v
  · simp only [hu, hv, dite_true]
    constructor
    · exact fun h => (different (congrArg Subtype.val h)).elim
    · intro h
      rw [← h, inv u] at hv
      exact (hu.asymm hv).elim
  · simp only [hu, hv, dite_true, dite_false]
    exact ⟨fun h => (congrArg mate (congrArg Subtype.val h)).trans (inv v),
      fun h => Subtype.ext ((inv u).symm.trans (congrArg mate h))⟩
  · simp only [hu, hv, dite_true, dite_false]
    exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  · simp only [hu, hv, dite_false]
    constructor
    · exact fun h => (different (inv.injective (congrArg Subtype.val h))).elim
    · intro h
      have lt : mate u < u := lt_of_le_of_ne (le_of_not_gt hu) (neq u)
      exact (hv (by rw [← h, inv u]; exact lt)).elim

variable [Fintype W]

def matchingSign (mate : W → W) (inv : Function.Involutive mate) (neq : ∀ x, mate x ≠ x)
    (rank : W → ℕ) : ℤ := crossSign (rank ∘ slotEquiv mate inv neq)

/-- Adjacent transposition rule for an arbitrary perfect matching, encoded as
an involution on the vertices. Internal edge orientation is irrelevant. -/
theorem adjacent_swap_matchingSign (mate : W → W) (inv : Function.Involutive mate)
    (neq : ∀ x, mate x ≠ x) (rank : W → ℕ) (inj : Function.Injective rank)
    (u v : W) (adj : rank v = rank u + 1) :
    matchingSign mate inv neq (rank ∘ Equiv.swap u v) =
      if mate u = v then matchingSign mate inv neq rank else -matchingSign mate inv neq rank := by
  let e := slotEquiv mate inv neq
  have different : u ≠ v := fun h => by have he := congrArg rank h; omega
  have commute : (rank ∘ Equiv.swap u v) ∘ e = rank ∘ e ∘ Equiv.swap (e.symm u) (e.symm v) := by
    funext p
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    have pu : p = e.symm u ↔ e p = u := e.eq_symm_apply
    have pv : p = e.symm v ↔ e p = v := e.eq_symm_apply
    by_cases hu : e p = u <;> by_cases hv : e p = v <;> simp [pu, pv, hu, hv, different.symm]
  have slotAdj : (rank ∘ e) (e.symm v) = (rank ∘ e) (e.symm u) + 1 := by simpa using adj
  have rule := adjacent_swap_crossSign (rank ∘ e) (inj.comp e.injective) (e.symm u) (e.symm v) slotAdj
  unfold matchingSign
  change crossSign ((rank ∘ Equiv.swap u v) ∘ e) = _
  rw [commute]
  change crossSign ((rank ∘ e) ∘ Equiv.swap (e.symm u) (e.symm v)) = _
  rw [rule]
  change (if (e.symm u).1 = (e.symm v).1 then crossSign (rank ∘ e) else -crossSign (rank ∘ e)) =
    (if mate u = v then crossSign (rank ∘ e) else -crossSign (rank ∘ e))
  have partner : (e.symm u).1 = (e.symm v).1 ↔ mate u = v :=
    same_edge_iff_partner mate inv neq u v different
  by_cases h : mate u = v
  · rw [if_pos (partner.mpr h), if_pos h]
  · rw [if_neg (fun e => h (partner.mp e)), if_neg h]

#print axioms slotEquiv
#print axioms same_edge_iff_partner
#print axioms adjacent_swap_matchingSign

end PartnerMap

end FocusR2Swap
