import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import PlusTwoFull

/-!
# DISC-005-U r8 "+2" — independent Challenge specification (r9 lean-verifier)

Written from `results/DISC-005-U/r8/candidate/statement.md` (claim 2) using only Mathlib notions.

* Vertices: `Fin (4*m)`. Perfect matchings of `K_(4m)`: subgraphs `M` of the complete graph
  `(⊤ : SimpleGraph (Fin (4*m)))` with `M.IsPerfectMatching`.
* A vertex order is `σ : Equiv.Perm (Fin (4*m))`, read as `σ v` = position of vertex `v`.
* The sign of the Pfaffian term of `M` in order `σ` is `(-1)^(number of crossing pairs of edges)`,
  where edges `{a,b}`, `{c,d}` cross iff `σ a < σ c < σ b < σ d` (after naming endpoints).
  Each crossing pair of edges corresponds to exactly one ordered quadruple `(a,b,c,d)` with
  `M.Adj a b`, `M.Adj c d`, `σ a < σ c < σ b < σ d`.
* `SignRepresents orders weights` : `Σ_i weights i * sign_{orders i}(M) = 1` for every perfect matching.
* Claim 2 (`pf_ord ≥ C(4m,2m)/2 + 2` for `m ≥ 2`), stated for every representing family of size `k`;
  since `C(4m,2m)` is even this is `C(4m,2m) + 4 ≤ 2k`.
-/

namespace Disc005uPlusTwoChallenge

open Classical in
/-- Number of crossing pairs of edges of `M` with respect to the vertex order `σ`. -/
noncomputable def crossings {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : (⊤ : SimpleGraph (Fin n)).Subgraph) : ℕ :=
  (Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
      M.Adj q.1 q.2.1 ∧ M.Adj q.2.2.1 q.2.2.2 ∧
        σ q.1 < σ q.2.2.1 ∧ σ q.2.2.1 < σ q.2.1 ∧ σ q.2.1 < σ q.2.2.2).card

/-- Sign of the Pfaffian term of the matching `M` in vertex order `σ`. -/
noncomputable def pfSign {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : (⊤ : SimpleGraph (Fin n)).Subgraph) : ℚ :=
  (-1) ^ crossings σ M

/-- The order-restricted Pfaffian sign identity on `K_(4m)`. -/
def SignRepresents {m k : ℕ} (orders : Fin k → Equiv.Perm (Fin (4 * m)))
    (weights : Fin k → ℚ) : Prop :=
  ∀ M : (⊤ : SimpleGraph (Fin (4 * m))).Subgraph, M.IsPerfectMatching →
    ∑ i, weights i * pfSign (orders i) M = 1

/-! ## Bridge to the frozen r8 definitions (`Disc005uOrderBridge.Represents`) -/

section Bridge

open FocusR2Swap FocusLeanReferee

/-- The subgraph of the complete graph given by a fixed-point-free involution. -/
def subgraphOf {n : ℕ} (f : FocusR2Isolation.Matching (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj u v := f.val u = v
  adj_sub := by
    intro u v h
    simp only [SimpleGraph.top_adj]
    rintro rfl
    exact f.property.2 u h
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    intro u v h
    rw [← h]
    exact f.property.1 u

theorem subgraphOf_perfect {n : ℕ} (f : FocusR2Isolation.Matching (Fin n)) :
    (subgraphOf f).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨f.val v, rfl, fun w (hw : f.val v = w) => hw.symm⟩

theorem bit_or {P Q : Prop} [Decidable P] [Decidable Q] {inst : Decidable (P ∨ Q)}
    (h : ¬(P ∧ Q)) : @bit (P ∨ Q) inst = bit P + bit Q := by
  unfold bit
  split_ifs <;> first | omega | (exfalso; tauto)

/-- Exactly one of the eight interleavings is the crossing predicate. -/
theorem bit_crosses (a b c d : ℕ) :
    bit (Round2Pfaffian.crosses a b c d) =
      bit (a < c ∧ c < b ∧ b < d) + (bit (a < d ∧ d < b ∧ b < c) +
        (bit (b < c ∧ c < a ∧ a < d) + (bit (b < d ∧ d < a ∧ a < c) +
        (bit (c < a ∧ a < d ∧ d < b) + (bit (c < b ∧ b < d ∧ d < a) +
        (bit (d < a ∧ a < c ∧ c < b) + bit (d < b ∧ b < c ∧ c < a))))))) := by
  show @bit ((a < c ∧ c < b ∧ b < d) ∨ (a < d ∧ d < b ∧ b < c) ∨
    (b < c ∧ c < a ∧ a < d) ∨ (b < d ∧ d < a ∧ a < c) ∨
    (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
    (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a)) _ = _
  rw [bit_or, bit_or, bit_or, bit_or, bit_or, bit_or, bit_or]
  all_goals omega

theorem sum_symmetrize {E : Type*} [Fintype E] [LinearOrder E] (G : E → E → ℕ)
    (diag : ∀ x, G x x = 0) :
    ∑ x, ∑ y, G x y = ∑ x, ∑ y, if x < y then G x y + G y x else 0 := by
  have split (x y : E) : G x y = (if x < y then G x y else 0) + (if y < x then G x y else 0) := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.not_gt]
    · simp [diag]
    · simp [h, h.not_gt]
  have rhs (x y : E) : (if x < y then G x y + G y x else 0) =
      (if x < y then G x y else 0) + (if x < y then G y x else 0) := by
    split_ifs <;> simp
  simp only [rhs, Finset.sum_add_distrib]
  conv_lhs => enter [2, x, 2, y]; rw [split x y]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : FocusR2Isolation.Matching (Fin n))

open Classical in
theorem crossings_eq_sum :
    crossings σ (subgraphOf f) = ∑ a, ∑ c,
      bit ((σ a).val < (σ c).val ∧ (σ c).val < (σ (f.val a)).val ∧
        (σ (f.val a)).val < (σ (f.val c)).val) := by
  unfold crossings
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (f.val a)]
  · rw [Finset.sum_eq_single (f.val c)]
    · simp [bit, subgraphOf]
    · intro d _ hd
      exact if_neg (fun h => hd (Eq.symm h.2.1))
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero (fun d _ => if_neg (fun h => hb (Eq.symm h.1)))
  · simp

theorem crossings_eq_crossCount :
    crossings σ (subgraphOf f) =
      crossCount ((fun v => (σ v).val) ∘ slotEquiv f.val f.property.1 f.property.2) := by
  rw [crossings_eq_sum]
  have e_false (x : EdgeRep f.val) : slotEquiv f.val f.property.1 f.property.2 (x, false) = x.val :=
    rfl
  have e_true (x : EdgeRep f.val) :
      slotEquiv f.val f.property.1 f.property.2 (x, true) = f.val x.val := rfl
  have ff (v : Fin n) : f.val (f.val v) = v := f.property.1 v
  let h : Fin n → Fin n → ℕ := fun a c =>
    bit ((σ a).val < (σ c).val ∧ (σ c).val < (σ (f.val a)).val ∧
        (σ (f.val a)).val < (σ (f.val c)).val)
  let G : EdgeRep f.val → EdgeRep f.val → ℕ := fun x y =>
    ∑ s : Bool, ∑ t : Bool, h (slotEquiv f.val f.property.1 f.property.2 (x, s))
      (slotEquiv f.val f.property.1 f.property.2 (y, t))
  change ∑ a, ∑ c, h a c = _
  have step1 : ∑ a, ∑ c, h a c = ∑ x, ∑ y, G x y := by
    rw [← Equiv.sum_comp (slotEquiv f.val f.property.1 f.property.2)]
    simp only [← Equiv.sum_comp (slotEquiv f.val f.property.1 f.property.2)
      (h (slotEquiv f.val f.property.1 f.property.2 _)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  have diag (x : EdgeRep f.val) : G x x = 0 := by
    simp only [G, h, Fintype.sum_bool, e_false, e_true, ff]
    unfold bit
    split_ifs <;> omega
  rw [step1, sum_symmetrize G diag]
  unfold crossCount
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split_ifs with hxy
  · simp only [G, h, Fintype.sum_bool, e_false, e_true, ff, Function.comp_apply, bit_crosses]
    omega
  · rfl

theorem pfSign_eq {m : ℕ} (σ : Equiv.Perm (Fin (4 * m)))
    (f : FocusR2Isolation.Matching (Fin (4 * m))) :
    pfSign σ (subgraphOf f) = (FocusR2Isolation.sign (FocusR3LowerBound.rank σ.symm) f : ℚ) := by
  have rank_eq : FocusR3LowerBound.rank σ.symm = fun v => (σ v).val := by
    funext v; simp [FocusR3LowerBound.rank]
  unfold pfSign FocusR2Isolation.sign matchingSign crossSign
  rw [crossings_eq_crossCount, rank_eq]
  push_cast
  rfl

theorem represents_of_signRepresents {m k : ℕ} (orders : Fin k → Equiv.Perm (Fin (4 * m)))
    (weights : Fin k → ℚ) (h : SignRepresents orders weights) :
    Disc005uOrderBridge.Represents (fun i => (orders i).symm) weights := by
  intro f
  rw [← h (subgraphOf f) (subgraphOf_perfect f)]
  apply Finset.sum_congr rfl
  intro i _
  rw [pfSign_eq]

end Bridge

theorem pf_ord_plus_two (m k : ℕ) (hm : 2 ≤ m)
    (orders : Fin k → Equiv.Perm (Fin (4 * m))) (weights : Fin k → ℚ)
    (h : SignRepresents orders weights) :
    (4 * m).choose (2 * m) + 4 ≤ 2 * k :=
  Disc005uPlusTwoFull.pf_ord_plus_two hm (fun i => (orders i).symm) weights
    (represents_of_signRepresents orders weights h)

end Disc005uPlusTwoChallenge
