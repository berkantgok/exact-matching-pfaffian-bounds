import FocusR2Isolation
import FocusR2Matrix

open scoped BigOperators

namespace FocusR3Alternation

open FocusR2Isolation (Matching)
open FocusLeanReferee (bit)
open Round2Pfaffian (crosses)

private theorem crosses_flip_left (a b c d : ℕ) : crosses b a c d ↔ crosses a b c d := by
  simp only [crosses, or_comm, or_left_comm]

private theorem crosses_flip_right (a b c d : ℕ) : crosses a b d c ↔ crosses a b c d := by
  simp only [crosses, or_comm, or_left_comm]

private theorem crosses_symm (a b c d : ℕ) : crosses c d a b ↔ crosses a b c d := by
  simp only [crosses, or_assoc, or_comm, or_left_comm]

private theorem not_crosses_self (a b : ℕ) : ¬ crosses a b a b := by
  unfold crosses
  omega

variable {V : Type*} [LinearOrder V] [Fintype V]

def directedCrossCount (mate : V → V) (rank : V → ℕ) : ℕ :=
  ∑ u, ∑ v, bit (crosses (rank u) (rank (mate u)) (rank v) (rank (mate v)))

omit [Fintype V] in
private theorem slot_mate (f : Matching V) (e : FocusR2Swap.EdgeRep f.val) (b : Bool) :
    f.val (FocusR2Swap.slotEquiv f.val f.property.1 f.property.2 (e, b)) =
      FocusR2Swap.slotEquiv f.val f.property.1 f.property.2 (e, !b) := by
  cases b with
  | false => rfl
  | true => exact f.property.1 e.val

omit [LinearOrder V] in
/-- Counting crossings by two directed endpoints counts each unordered pair
of crossing edges eight times, in any enumeration of the partner slots. -/
theorem directed_cross_count_with_slots {E : Type*} [Fintype E] [LinearOrder E]
    (mate : V → V) (rank : V → ℕ) (e : E × Bool ≃ V)
    (opposite : ∀ i b, mate (e (i, b)) = e (i, !b)) :
    directedCrossCount mate rank = 8 * FocusR2Swap.crossCount (rank ∘ e) := by
  classical
  let r := rank ∘ e
  let weight (i j : E) :=
    bit (crosses (r (i, false)) (r (i, true)) (r (j, false)) (r (j, true)))
  have symmetric (i j : E) : weight j i = weight i j := by
    simp only [weight, bit, crosses_symm]
  have diagonal (i : E) : weight i i = 0 := by
    simp only [weight, bit, not_crosses_self, if_false]
  have directions (i j : E) (b c : Bool) :
      bit (crosses (r (i, b)) (r (i, !b)) (r (j, c)) (r (j, !c))) = weight i j := by
    cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true, weight, bit,
      crosses_flip_left, crosses_flip_right]
  have regroup : directedCrossCount mate rank = 4 * ∑ i, ∑ j, weight i j := by
    unfold directedCrossCount
    rw [← e.sum_comp]
    simp_rw [← e.sum_comp (fun v => bit (crosses (rank (e _)) (rank (mate (e _))) (rank v) (rank (mate v))))]
    simp only [Fintype.sum_prod_type, opposite]
    change (∑ i, ∑ b : Bool, ∑ j, ∑ c : Bool,
        bit (crosses (r (i, b)) (r (i, !b)) (r (j, c)) (r (j, !c)))) = _
    simp only [directions, Fintype.sum_bool]
    simp_rw [← Finset.sum_add_distrib, ← two_mul, ← Finset.mul_sum]
    rw [← mul_assoc]
    rfl
  have twice : (∑ i, ∑ j, weight i j) =
      2 * ∑ i, ∑ j, if i < j then weight i j else 0 := by
    have split (i j : E) : weight i j =
        (if i < j then weight i j else 0) + (if j < i then weight j i else 0) := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.asymm]
      · simp [diagonal]
      · simp [h, h.asymm, symmetric]
    calc
      _ = ∑ i, ∑ j, ((if i < j then weight i j else 0) + (if j < i then weight j i else 0)) := by
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        have commute : (∑ i, ∑ j, if j < i then weight j i else 0) =
            ∑ i, ∑ j, if i < j then weight i j else 0 := Finset.sum_comm
        rw [commute, two_mul]
  rw [regroup, twice, ← mul_assoc]
  rfl

theorem directed_cross_count (f : Matching V) (rank : V → ℕ) :
    directedCrossCount f.val rank = 8 *
      FocusR2Swap.crossCount (rank ∘ FocusR2Swap.slotEquiv f.val f.property.1 f.property.2) :=
  directed_cross_count_with_slots f.val rank _ (slot_mate f)

/-- Conjugate the partner map by a relabeling of vertices. -/
def relabel (p : Equiv.Perm V) (f : Matching V) : Matching V :=
  ⟨p ∘ f.val ∘ p.symm, by
    constructor
    · intro x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [f.property.1, Equiv.apply_symm_apply]
    · intro x same
      apply f.property.2 (p.symm x)
      exact p.injective (same.trans (p.apply_symm_apply x).symm)⟩

def relabelEquiv (p : Equiv.Perm V) : Matching V ≃ Matching V where
  toFun := relabel p
  invFun := relabel p.symm
  left_inv := by
    intro f
    apply Subtype.ext
    ext x
    simp [relabel]
  right_inv := by
    intro f
    apply Subtype.ext
    ext x
    simp [relabel]

theorem sign_relabel (f : Matching V) (rank : V → ℕ) (p : Equiv.Perm V) :
    FocusR2Isolation.sign rank (relabel p f) = FocusR2Isolation.sign (rank ∘ p) f := by
  have directed : directedCrossCount (relabel p f).val rank = directedCrossCount f.val (rank ∘ p) := by
    unfold directedCrossCount
    rw [← Equiv.sum_comp (p : V ≃ V)]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Equiv.sum_comp (p : V ≃ V)]
    apply Finset.sum_congr rfl
    intro v _
    simp only [relabel, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  rw [directed_cross_count, directed_cross_count] at directed
  have equal := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) directed
  unfold FocusR2Isolation.sign FocusR2Swap.matchingSign FocusR2Swap.crossSign
  rw [equal]

/-- Integer signed sum of all perfect matchings of the complete bipartite
graph with vertex sides given by `side`. -/
noncomputable def bipartiteExpansion (rank : V → ℕ) (side : V → Bool) : ℤ := by
  letI : Fintype (Matching V) := Fintype.ofFinite _
  exact ∑ f : Matching V, if ∀ x, side x ≠ side (f.val x) then FocusR2Isolation.sign rank f else 0

/-- If consecutive vertices are on the same side, exchanging them pairs off
the equal-weight terms with opposite signs. -/
theorem bipartite_zero_of_same_side_adjacent (rank : V → ℕ) (inj : Function.Injective rank)
    (side : V → Bool) (u v : V) (adj : rank v = rank u + 1) (same : side u = side v) :
    bipartiteExpansion rank side = 0 := by
  classical
  letI : Fintype (Matching V) := Fintype.ofFinite _
  let p := Equiv.swap u v
  have preserve (x : V) : side (p x) = side x := by
    by_cases a : x = u <;> by_cases b : x = v <;> simp [p, Equiv.swap_apply_def, a, b, same]
  have same_support (f : Matching V) :
      (∀ x, side x ≠ side ((relabel p f).val x)) ↔ (∀ x, side x ≠ side (f.val x)) := by
    constructor
    · intro h x
      have q := h (p x)
      simpa only [relabel, Function.comp_apply, Equiv.symm_apply_apply, preserve] using q
    · intro h x
      have q := h (p.symm x)
      have sx : side (p.symm x) = side x := by
        simpa only [Equiv.apply_symm_apply] using (preserve (p.symm x)).symm
      simpa only [relabel, Function.comp_apply, preserve, sx] using q
  let term (f : Matching V) :=
    if ∀ x, side x ≠ side (f.val x) then FocusR2Isolation.sign rank f else 0
  have cancel : (∑ f : Matching V, term f) = -(∑ f : Matching V, term f) := by
    calc
      _ = ∑ f : Matching V, term (relabel p f) := (Equiv.sum_comp (relabelEquiv p) term).symm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro f _
        by_cases support : ∀ x, side x ≠ side (f.val x)
        · have supported := (same_support f).mpr support
          simp only [term, if_pos support, if_pos supported, sign_relabel]
          have not_partner : f.val u ≠ v := fun h => (support u) (h ▸ same)
          have swap := FocusR2Swap.adjacent_swap_matchingSign f.val f.property.1 f.property.2 rank inj u v adj
          simpa only [FocusR2Isolation.sign, p, if_neg not_partner] using swap
        · have unsupported := fun h => support ((same_support f).mp h)
          simp only [term, if_neg support, if_neg unsupported, neg_zero]
  change (∑ f : Matching V, term f) = 0
  omega

theorem alternate_of_bipartite_nonzero {n : ℕ} (side : Fin n → Bool)
    (hne : bipartiteExpansion (fun i : Fin n => i.val) side ≠ 0) :
    ∀ (i : Fin n), ∀ (j : Fin n), j.val = i.val + 1 → side i ≠ side j := by
  intro i j adj same
  exact hne (bipartite_zero_of_same_side_adjacent _ Fin.val_injective side i j adj same)

private def slotsForMatrix {n : ℕ} (p : Equiv.Perm (Fin (n * 2))) :
    Fin n × Bool ≃ Fin (n * 2) := by
  let base : Fin n × Fin 2 ≃ Fin (n * 2) := {
    toFun x := ⟨2 * x.1.val + x.2.val, by omega⟩
    invFun x := (⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
    left_inv x := by
      rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    right_inv x := by apply Fin.ext; dsimp; omega }
  exact ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans base).trans p

theorem matching_sign_eq_matrix_sign {n : ℕ} (f : FocusR2Matrix.PerfectMatching n) :
    FocusR2Isolation.sign (fun v => v.val) (show Matching (Fin (n * 2)) from f) =
      ((FocusR2Matrix.canonicalOfMatching f).val.sign : ℤ) := by
  classical
  let m : Matching (Fin (n * 2)) := f
  let p := (FocusR2Matrix.canonicalOfMatching f).val
  let e := slotsForMatrix p
  have hpartners (i : Fin n) (b : Bool) : f.val (e (i, b)) = e (i, !b) := by
    have pair := FocusR2Matrix.canonicalOfMatching_mate f i
    change f.val (e (i, false)) = e (i, true) at pair
    cases b
    · exact pair
    · have hopped := congrArg f.val pair
      rw [f.property.1] at hopped
      exact hopped.symm
  have chart := directed_cross_count_with_slots f.val (fun v => v.val) e hpartners
  have own := directed_cross_count m (fun v => v.val)
  have same := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (own.symm.trans chart)
  change (-1 : ℤ) ^ FocusR2Swap.crossCount ((fun v => v.val) ∘
    FocusR2Swap.slotEquiv m.val m.property.1 m.property.2) = (p.sign : ℤ)
  rw [same, FocusR2Matrix.sign_eq_crossings p (FocusR2Matrix.canonicalOfMatching f).property.1]
  simp only [FocusR2Swap.crossCount, ← Finset.prod_pow_eq_pow_sum, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  change (-1 : ℤ) ^ (if i < j then bit (crosses (FocusR2Matrix.endpoint p i 0)
    (FocusR2Matrix.endpoint p i 1) (FocusR2Matrix.endpoint p j 0) (FocusR2Matrix.endpoint p j 1)) else 0)
      = ↑(if i < j then FocusR2Matrix.crossingUnit p i j else 1 : ℤˣ)
  by_cases h : i < j
  · by_cases c : crosses (FocusR2Matrix.endpoint p i 0) (FocusR2Matrix.endpoint p i 1)
        (FocusR2Matrix.endpoint p j 0) (FocusR2Matrix.endpoint p j 1) <;>
      simp [h, c, bit, FocusR2Matrix.crossingUnit]
  · simp [h]

theorem bipartiteExpansion_relabel (rank : V → ℕ) (side : V → Bool) (p : Equiv.Perm V) :
    bipartiteExpansion (rank ∘ p) (side ∘ p) = bipartiteExpansion rank side := by
  classical
  letI : Fintype (Matching V) := Fintype.ofFinite _
  unfold bipartiteExpansion
  let term (f : Matching V) :=
    if ∀ x, side x ≠ side (f.val x) then FocusR2Isolation.sign rank f else 0
  change _ = ∑ f, term f
  rw [← Equiv.sum_comp (relabelEquiv p) term]
  apply Finset.sum_congr rfl
  intro f _
  change (if ∀ x, side (p x) ≠ side (p (f.val x)) then
    FocusR2Isolation.sign (rank ∘ p) f else 0) = term (relabel p f)
  have support : (∀ x, side (p x) ≠ side (p (f.val x))) ↔
      (∀ x, side x ≠ side ((relabel p f).val x)) := by
    constructor
    · intro h x
      simpa only [relabel, Function.comp_apply, Equiv.apply_symm_apply] using h (p.symm x)
    · intro h x
      simpa only [relabel, Function.comp_apply, Equiv.symm_apply_apply] using h (p x)
  by_cases h : ∀ x, side (p x) ≠ side (p (f.val x))
  · rw [if_pos h]
    simp only [term, if_pos (support.mp h), sign_relabel]
  · rw [if_neg h]
    simp only [term, if_neg (fun hs => h (support.mpr hs))]

open FocusR2Matrix in
/-- If every bipartite matching contributes the same product of edge weights,
the weighted matrix Pfaffian is that product times the integer crossing sum. -/
theorem matrixPfaffian_bipartite {n : ℕ} {R : Type*} [CommRing R]
    (side : Fin (n * 2) → Bool) (w : Fin (n * 2) → Fin (n * 2) → R) (c : R)
    (constant : ∀ f : PerfectMatching n, (∀ v, side v ≠ side (f.val v)) →
      (∏ i, w (endpoint (canonicalOfMatching f).val i 0)
        (endpoint (canonicalOfMatching f).val i 1)) = c) :
    matrixPfaffian (graphMatrix (fun x y => side x ≠ side y) w) =
      (bipartiteExpansion (fun v : Fin (n * 2) => v.val) side : R) * c := by
  classical
  rw [matrixPfaffian_eq_involutionGraphPfaffian _ (fun _ _ h => h.symm)]
  unfold involutionGraphPfaffian bipartiteExpansion
  rw [Finset.sum_filter, Int.cast_sum, Finset.sum_mul]
  have all_eq : (Finset.univ : Finset (PerfectMatching n)) =
      @Finset.univ (Matching (Fin (n * 2))) (Fintype.ofFinite _) := by
    exact congrArg (fun instance_ : Fintype (PerfectMatching n) => @Finset.univ _ instance_)
      (Subsingleton.elim _ _)
  apply Finset.sum_congr all_eq
  intro f _
  dsimp only
  rw [← sign_eq_crossings _ (canonicalOfMatching f).property.1]
  rw [← matching_sign_eq_matrix_sign f]
  by_cases h : ∀ v, side v ≠ side (f.val v)
  · rw [if_pos (show involutionSupported (fun x y => side x ≠ side y) f from h), if_pos h, constant f h]
  · rw [if_neg (show ¬ involutionSupported (fun x y => side x ≠ side y) f from h), if_neg h]
    simp

#print axioms directed_cross_count
#print axioms sign_relabel
#print axioms bipartite_zero_of_same_side_adjacent
#print axioms alternate_of_bipartite_nonzero
#print axioms matching_sign_eq_matrix_sign
#print axioms bipartiteExpansion_relabel
#print axioms matrixPfaffian_bipartite

end FocusR3Alternation
