import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

namespace FocusR3Count

abbrev Vertex (m : ℕ) := Fin (4 * m)

abbrev Balanced (m : ℕ) := {s : Finset (Vertex m) // s.card = 2 * m}

def side {m : ℕ} (s : Balanced m) (v : Vertex m) : Bool := decide (v ∈ s.val)

def Alternates {m : ℕ} (s : Balanced m) (order : Equiv.Perm (Vertex m)) : Prop :=
  ∀ i j, i.val + 1 = j.val → side s (order i) ≠ side s (order j)

theorem balanced_card (m : ℕ) : Fintype.card (Balanced m) = (4*m).choose (2*m) := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Vertex m)).powersetCard (2*m))
    (fun _ => Finset.mem_powersetCard_univ), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem side_unique {m : ℕ} (order : Equiv.Perm (Vertex m)) (first : Vertex m)
    (first_pos : first.val = 0) {a b : Balanced m} (ha : Alternates a order)
    (hb : Alternates b order) (phase : side a (order first) = side b (order first)) : a = b := by
  have eq_at : ∀ j : Vertex m, side a (order j) = side b (order j) := by
    intro j
    induction h : j.val using Nat.strong_induction_on generalizing j with
    | h n ih =>
      by_cases hn : n = 0
      · have hj : j = first := Fin.ext (h.trans (hn.trans first_pos.symm))
        simpa only [hj] using phase
      · let i : Vertex m := ⟨n-1, by have small := j.isLt; omega⟩
        have prev : i.val + 1 = j.val := by dsimp [i]; omega
        have aDiff := ha i j prev
        have bDiff := hb i j prev
        have equal := ih i.val (by dsimp [i]; omega) i rfl
        rw [equal] at aDiff
        cases h₀ : side b (order i) <;> cases h₁ : side a (order j) <;>
          cases h₂ : side b (order j) <;> simp_all
  apply Subtype.ext
  ext v
  have e := eq_at (order.symm v)
  rw [order.apply_symm_apply] at e
  by_cases h : v ∈ a.val <;> by_cases g : v ∈ b.val <;> simp_all [side]

/-- Covering both named halves of every balanced split requires at least
half as many orders: each order permits exactly two phase choices. -/
theorem alternating_cover_lower {m k : ℕ} (positive : 0 < m)
    (orders : Fin k → Equiv.Perm (Vertex m))
    (cover : ∀ s : Balanced m, ∃ i, Alternates s (orders i)) :
    (4*m).choose (2*m) / 2 ≤ k := by
  classical
  let first : Vertex m := ⟨0, by omega⟩
  let hit (s : Balanced m) := Classical.choose (cover s)
  let encode (s : Balanced m) : Fin k × Bool := (hit s, side s (orders (hit s) first))
  have injective : Function.Injective encode := by
    intro a b h
    have i : hit a = hit b := congrArg Prod.fst h
    have ha : Alternates a (orders (hit a)) := Classical.choose_spec (cover a)
    have hb : Alternates b (orders (hit b)) := Classical.choose_spec (cover b)
    have ph : side a (orders (hit a) first) = side b (orders (hit b) first) := congrArg Prod.snd h
    rw [← i] at hb ph
    exact side_unique _ first rfl ha hb ph
  have bound := Fintype.card_le_of_injective encode injective
  rw [balanced_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at bound
  omega

#print axioms balanced_card
#print axioms alternating_cover_lower

theorem middle_choose_even {m : ℕ} (positive : 0 < m) :
    ∃ n, (4*m).choose (2*m) = 2*n := by
  let n := 2*m-1
  refine ⟨(2*n+1).choose n, ?_⟩
  have a : 4*m = (2*n+1)+1 := by dsimp [n]; omega
  have b : 2*m = n+1 := by dsimp [n]; omega
  rw [a, b, Nat.choose_succ_succ', Nat.choose_symm_half]
  omega

#print axioms middle_choose_even

end FocusR3Count
