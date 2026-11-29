import Round2Pfaffian
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace FocusLeanReferee

def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

set_option maxHeartbeats 1000000 in
/-- Crossings across two edges agree modulo two with the number of ordered
    cross-comparisons of their endpoints. Internal orientation is unnecessary. -/
theorem crossing_parity (a b c d : ℕ) (ab : a ≠ b) (ac : a ≠ c)
    (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    bit (Round2Pfaffian.crosses a b c d) =
      (bit (a < c) + bit (a < d) + bit (b < c) + bit (b < d)) % 2 := by
  rcases lt_or_gt_of_ne ab with hab | hba <;>
    rcases lt_or_gt_of_ne ac with hac | hca <;>
    rcases lt_or_gt_of_ne ad with had | hda <;>
    rcases lt_or_gt_of_ne bc with hbc | hcb <;>
    rcases lt_or_gt_of_ne bd with hbd | hdb <;>
    rcases lt_or_gt_of_ne cd with hcd | hdc <;>
    (try (exfalso; omega)) <;>
    simp_all [bit, Round2Pfaffian.crosses, Nat.lt_asymm]

#print axioms crossing_parity

private theorem sum_four (f : Fin 4 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [add_assoc]

private theorem parity_grouping (a b c d : ℕ) :
    (a % 2 + b % 2 + c % 2 + d % 2) % 2 = (a + b + c + d) % 2 := by omega

def betweenBlocks (a b : Fin 4 → ℕ) : ℕ :=
  bit (Round2Pfaffian.crosses (a 0) (a 1) (b 0) (b 1)) +
  bit (Round2Pfaffian.crosses (a 0) (a 1) (b 2) (b 3)) +
  bit (Round2Pfaffian.crosses (a 2) (a 3) (b 0) (b 1)) +
  bit (Round2Pfaffian.crosses (a 2) (a 3) (b 2) (b 3))

/-- The four cross-block edge comparisons reduce to all 16 endpoint
comparisons. Orientations and the relative position of the blocks are arbitrary. -/
theorem two_block_parity (a b : Fin 4 → ℕ) (ha : Function.Injective a)
    (hb : Function.Injective b) (disjoint : ∀ i j, a i ≠ b j) :
    betweenBlocks a b % 2 = (∑ i, ∑ j, bit (a i < b j)) % 2 := by
  have comparison (i j k l : Fin 4) (ij : i ≠ j) (kl : k ≠ l) :=
    crossing_parity (a i) (a j) (b k) (b l) (fun e => ij (ha e))
      (disjoint i k) (disjoint i l) (disjoint j k) (disjoint j l) (fun e => kl (hb e))
  rw [betweenBlocks, comparison 0 1 0 1 (by decide) (by decide),
    comparison 0 1 2 3 (by decide) (by decide),
    comparison 2 3 0 1 (by decide) (by decide), comparison 2 3 2 3 (by decide) (by decide),
    parity_grouping]
  conv_rhs => simp only [sum_four]
  ac_rfl

theorem endpoint_comparisons_invariant (a b : Fin 4 → ℕ) (pa pb : Equiv.Perm (Fin 4)) :
    (∑ i, ∑ j, bit (a (pa i) < b (pb j))) = ∑ i, ∑ j, bit (a i < b j) := by
  calc
    _ = ∑ i, ∑ j, bit (a (pa i) < b j) :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp pb (fun j => bit (a (pa i) < b j))
    _ = _ := Equiv.sum_comp pa (fun i => ∑ j, bit (a i < b j))

private theorem sum_parity {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.add_mod (f i), Nat.add_mod (g i), hf, hs]

def betweenCount {m : ℕ} (rank : Fin m → Fin 4 → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then betweenBlocks (rank i) (rank j) else 0

theorem betweenCount_invariant {m : ℕ} (rank : Fin m → Fin 4 → ℕ)
    (unique : Function.Injective (fun v : Fin m × Fin 4 => rank v.1 v.2))
    (p : Fin m → Equiv.Perm (Fin 4)) :
    betweenCount (fun i v => rank i (p i v)) % 2 = betweenCount rank % 2 := by
  apply sum_parity
  intro i _
  apply sum_parity
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij]
    have inj (i : Fin m) : Function.Injective (rank i) := fun a b e =>
      congrArg Prod.snd (unique (a₁ := (i, a)) (a₂ := (i, b)) e)
    have disjoint (v w : Fin 4) : rank i v ≠ rank j w := fun e =>
      hij.ne (congrArg Prod.fst (unique (a₁ := (i, v)) (a₂ := (j, w)) e))
    calc
      _ = (∑ v, ∑ w, bit (rank i (p i v) < rank j (p j w))) % 2 :=
        two_block_parity (fun v => rank i (p i v)) (fun w => rank j (p j w))
          ((inj i).comp (p i).injective) ((inj j).comp (p j).injective)
          (fun v w => disjoint (p i v) (p j w))
      _ = (∑ v, ∑ w, bit (rank i v < rank j w)) % 2 :=
        congrArg (· % 2) (endpoint_comparisons_invariant (rank i) (rank j) (p i) (p j))
      _ = _ := (two_block_parity _ _ (inj i) (inj j) disjoint).symm
  · simp [hij]

#print axioms two_block_parity
#print axioms endpoint_comparisons_invariant
#print axioms betweenCount_invariant

end FocusLeanReferee
