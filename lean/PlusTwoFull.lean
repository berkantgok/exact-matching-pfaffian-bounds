import PfaffianSpecialization
import BalancedCuts
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# DISC-005-U r7 "+2" without open hypotheses (Claude Code)

For `m ≥ 2`, every exact order-restricted representation
`∑ᵢ wᵢ · sign_{πᵢ}(M) = 1` (all perfect matchings `M` of `K_{4m}`) uses
`k ≥ C(4m,2m)/2 + 2` orders.

Compared with `Disc005uPlusTwo.pfaffian_plus_two_of_geometry` (Codex, r8 working file),
all geometric hypotheses are discharged here:
* each order alternates exactly one unordered balanced cut (`halfOf`, `exclusive`);
* the alternating cut sum is the same constant `s` for every order (relabelling);
* `s ≠ 0` follows from the identity itself (no `2^(q-1)` evaluation);
* `|c| > 1` follows from two cut-supported matchings of opposite sign, obtained by three
  *adjacent* swaps (no non-adjacent swap lemma is used);
* the abstract obstruction is reproved with `1 < |c|` instead of `1 < c`.
-/

open scoped BigOperators
open FocusR3Count FocusR3LowerBound FocusR3Witness FocusR2Isolation

namespace Disc005uPlusTwoFull
open Disc005uPlusTwo

/-! ## 0. Abstract obstruction with `1 < |c|` -/

section Abstract
variable {O B M : Type*} [Fintype O] [Fintype B] [DecidableEq B] [DecidableEq O]

theorem lower_abs
    (cut : O → B) (sign : O → M → ℤ) (weight : O → ℚ)
    (probe : B → Finset M) (s : ℚ) (c : ℚ)
    (probeNonempty : ∀ b, (probe b).Nonempty) (hs : s ≠ 0) (hc : 1 < |c|)
    (size : ∀ b, ((probe b).card : ℚ) = c * s)
    (row : ∀ i b, ∑ x ∈ probe b, (sign i x : ℚ) = if cut i = b then s else 0)
    (unit : ∀ i x, sign i x = 1 ∨ sign i x = -1)
    (identity : ∀ x, ∑ i, weight i * (sign i x : ℚ) = 1)
    (oneProbe : Nonempty B) :
    Fintype.card B + 2 ≤ Fintype.card O := by
  classical
  have totals (b : B) : ∑ i ∈ fiber cut b, weight i = c := by
    have h : ((probe b).card : ℚ) =
        (∑ i ∈ fiber cut b, weight i) * s := calc
      ((probe b).card : ℚ) = ∑ _x ∈ probe b, (1 : ℚ) := by simp
      _ = ∑ x ∈ probe b, ∑ i, weight i * (sign i x : ℚ) := by simp only [identity]
      _ = ∑ i, ∑ x ∈ probe b, weight i * (sign i x : ℚ) := Finset.sum_comm
      _ = (∑ i ∈ fiber cut b, weight i) * s := by
        simp only [← Finset.mul_sum, row, fiber, Finset.sum_filter, Finset.sum_mul]
        congr 1
        funext i
        by_cases hi : cut i = b <;> simp [hi]
    exact mul_right_cancel₀ hs (h.symm.trans (size b))
  have covers (b : B) : ∃ i, cut i = b := by
    by_contra! no
    have h := totals b
    simp [fiber, no] at h
    have hc0 : c = 0 := by linarith
    rw [hc0, abs_zero] at hc
    linarith
  choose rep hrep using covers
  have inj : Function.Injective rep := by
    intro a b hab
    rw [← hrep a, ← hrep b, hab]
  let extra := Finset.univ \ Finset.univ.image rep
  have extraCard : extra.card + Fintype.card B = Fintype.card O := by
    simpa [extra, Finset.card_image_of_injective _ inj] using
      (Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (Finset.univ.image rep)))
  by_contra! short
  have small : extra.card ≤ 1 := by omega
  have extraMem (i : O) : i ∈ extra ↔ i ≠ rep (cut i) := by
    constructor
    · intro h eq
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨cut i, Finset.mem_univ _, eq.symm⟩)
    · intro h
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hi
      obtain ⟨b, _, eq⟩ := Finset.mem_image.mp hi
      have e : b = cut i := (hrep b).symm.trans (congrArg cut eq)
      exact h ((congrArg rep e).symm.trans eq |>.symm)
  have agreement : ∃ x : M, ∀ i, sign i x = sign (rep (cut i)) x := by
    by_cases he : extra.Nonempty
    · obtain ⟨j, hj⟩ := he
      have existsEq : ∃ x ∈ probe (cut j), sign j x = sign (rep (cut j)) x := by
        by_contra! no
        have opp (x) (hx : x ∈ probe (cut j)) :
            (sign j x : ℚ) = -(sign (rep (cut j)) x : ℚ) := by
          rcases unit j x with a|a <;> rcases unit (rep (cut j)) x with b|b
          all_goals first | exact (no x hx (a.trans b.symm)).elim | simp [a, b]
        have eq : (∑ x ∈ probe (cut j), (sign j x : ℚ)) =
            -(∑ x ∈ probe (cut j), (sign (rep (cut j)) x : ℚ)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl opp
        rw [row, row] at eq
        simp only [hrep, if_true] at eq
        exact hs (by linarith)
      obtain ⟨x, _, hx⟩ := existsEq
      refine ⟨x, fun i => ?_⟩
      by_cases hi : i ∈ extra
      · have e := Finset.card_le_one.mp small i hi j hj
        simpa only [e] using hx
      · have e : i = rep (cut i) := by simpa [extraMem] using hi
        exact congrArg (fun t => sign t x) e
    · let b := Classical.choice oneProbe
      obtain ⟨x, _⟩ := probeNonempty b
      refine ⟨x, fun i => ?_⟩
      have e : i = rep (cut i) := by
        by_contra h
        exact he ⟨i, (extraMem i).2 h⟩
      exact congrArg (fun t => sign t x) e
  obtain ⟨x, hx⟩ := agreement
  let z : ℤ := ∑ b, sign (rep b) x
  have eq : (z : ℚ) * c = 1 := calc
    (z : ℚ) * c = ∑ b, (sign (rep b) x : ℚ) * c := by
      simp [z, Finset.sum_mul]
    _ = ∑ b, ∑ i ∈ fiber cut b, weight i * (sign i x : ℚ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← totals b, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hcut : cut i = b := (Finset.mem_filter.mp hi).2
      rw [hx i, hcut]
    _ = ∑ i, weight i * (sign i x : ℚ) :=
      Finset.sum_fiberwise Finset.univ cut _
    _ = 1 := identity x
  have habs : |(z : ℚ)| * |c| = 1 := by rw [← abs_mul, eq, abs_one]
  by_cases hz : z = 0
  · simp [hz] at eq
  · have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by
      have h : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      have h' : ((1 : ℤ) : ℚ) ≤ ((|z| : ℤ) : ℚ) := by exact_mod_cast h
      simpa [Int.cast_abs] using h'
    nlinarith [abs_nonneg c]

end Abstract

/-! ## 1. Halves, parity and the cut of an order -/

variable {m : ℕ}

theorem side_complement (b : Balanced m) (v : Vertex m) :
    side (complement b) v = !side b v := by
  simp [side, complement]

def evenSet (m : ℕ) : Finset (Vertex m) := Finset.univ.filter (fun v => v.val % 2 = 0)

theorem evenSet_card (m : ℕ) : (evenSet m).card = 2 * m := by
  have hu : (Finset.univ : Finset (Fin (2 * m))).card = 2 * m := by simp
  rw [← hu]
  symm
  apply Finset.card_bij (fun (i : Fin (2 * m)) _ => (⟨2 * i.val, by have := i.isLt; omega⟩ : Vertex m))
  · intro i _
    simp [evenSet]
  · intro a _ b _ h
    apply Fin.ext
    have := congrArg Fin.val h
    simp at this
    omega
  · intro v hv
    simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨⟨v.val / 2, by have := v.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only
    omega

def parHalf (m : ℕ) : Balanced m := ⟨evenSet m, evenSet_card m⟩

theorem side_parHalf (v : Vertex m) : side (parHalf m) v = decide (v.val % 2 = 0) := by
  simp [side, parHalf, evenSet]

def mapBal (o : Equiv.Perm (Vertex m)) (b : Balanced m) : Balanced m :=
  ⟨b.val.map o.toEmbedding, by rw [Finset.card_map, b.property]⟩

theorem side_mapBal (o : Equiv.Perm (Vertex m)) (b : Balanced m) (v : Vertex m) :
    side (mapBal o b) (o v) = side b v := by
  simp [side, mapBal]

def v0 (m : ℕ) (hm : 0 < m) : Vertex m := ⟨0, by omega⟩

/-- The positional parity class of an order containing the vertex `v0`. -/
noncomputable def halfOf (hm : 0 < m) (o : Equiv.Perm (Vertex m)) : Balanced m :=
  mapBal o (if (o.symm (v0 m hm)).val % 2 = 0 then parHalf m else complement (parHalf m))

theorem side_halfOf (hm : 0 < m) (o : Equiv.Perm (Vertex m)) (p : Vertex m) :
    side (halfOf hm o) (o p) =
      if (o.symm (v0 m hm)).val % 2 = 0 then decide (p.val % 2 = 0)
      else !decide (p.val % 2 = 0) := by
  unfold halfOf
  rw [side_mapBal]
  split_ifs <;> simp [side_parHalf, side_complement]

theorem v0_mem (hm : 0 < m) (o : Equiv.Perm (Vertex m)) : v0 m hm ∈ (halfOf hm o).val := by
  have h := side_halfOf hm o (o.symm (v0 m hm))
  rw [Equiv.apply_symm_apply] at h
  have : side (halfOf hm o) (v0 m hm) = true := by
    rw [h]
    split_ifs with he <;> simp [he]
  simpa [side] using this

theorem halfOf_alternates (hm : 0 < m) (o : Equiv.Perm (Vertex m)) :
    Alternates (halfOf hm o) o := by
  intro i j hij
  rw [side_halfOf, side_halfOf]
  by_cases hi : i.val % 2 = 0 <;> split_ifs <;> simp [hi] <;> omega

theorem complement_alternates {b : Balanced m} {o : Equiv.Perm (Vertex m)}
    (h : Alternates b o) : Alternates (complement b) o := by
  intro i j hij
  rw [side_complement, side_complement]
  have := h i j hij
  cases hb : side b (o i) <;> cases hc : side b (o j) <;> simp_all

/-- Any balanced half containing `v0` that alternates in `o` is `halfOf o`. -/
theorem exclusive (hm : 0 < m) (o : Equiv.Perm (Vertex m)) (b : Balanced m)
    (hv : v0 m hm ∈ b.val) (h : Alternates b o) : b = halfOf hm o := by
  by_cases ph : side b (o (v0 m hm)) = side (halfOf hm o) (o (v0 m hm))
  · exact side_unique o (v0 m hm) rfl h (halfOf_alternates hm o) ph
  · exfalso
    have hc : b = complement (halfOf hm o) := by
      apply side_unique o (v0 m hm) rfl h (complement_alternates (halfOf_alternates hm o))
      rw [side_complement]
      cases hb : side b (o (v0 m hm)) <;> cases hh : side (halfOf hm o) (o (v0 m hm)) <;> simp_all
    have hm' := v0_mem hm o
    rw [hc] at hv
    simp [complement] at hv
    exact hv hm'

/-! ## 2. The alternating cut sum is one constant -/

theorem expansion_not (r : Vertex m → ℕ) (sd : Vertex m → Bool) :
    FocusR3Alternation.bipartiteExpansion r (fun v => !sd v) =
      FocusR3Alternation.bipartiteExpansion r sd := by
  unfold FocusR3Alternation.bipartiteExpansion
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply propext
  constructor
  · intro h x e
    exact h x (by simp [e])
  · intro h x e
    exact h x (by simpa using e)

noncomputable def sConst (m : ℕ) : ℚ :=
  (FocusR3Alternation.bipartiteExpansion (rank (1 : Equiv.Perm (Vertex m))) (side (parHalf m)) : ℚ)

theorem alt_sum (hm : 0 < m) (o : Equiv.Perm (Vertex m)) :
    (FocusR3Alternation.bipartiteExpansion (rank o) (side (halfOf hm o)) : ℚ) = sConst m := by
  rw [← FocusR3Alternation.bipartiteExpansion_relabel (rank o) (side (halfOf hm o)) o]
  have hr : rank o ∘ o = rank (1 : Equiv.Perm (Vertex m)) := by
    funext v
    simp [rank]
  rw [hr]
  have hs : side (halfOf hm o) ∘ o = if (o.symm (v0 m hm)).val % 2 = 0
      then side (parHalf m) else (fun v => !side (parHalf m) v) := by
    funext v
    simp only [Function.comp_apply, side_halfOf]
    split_ifs <;> simp [side_parHalf]
  rw [hs]
  unfold sConst
  split_ifs
  · rfl
  · rw [expansion_not]

/-! ## 3. All cut probes have the same size -/

theorem mem_probe (b : Balanced m) (f : Matching (Vertex m)) :
    f ∈ probe b ↔ ∀ v, side b v ≠ side b (f.val v) := by
  classical
  simp [probe]

theorem exists_perm_side (a b : Balanced m) :
    ∃ π : Equiv.Perm (Vertex m), ∀ v, side b (π v) = side a v := by
  classical
  have h1 : a.val.card = b.val.card := by rw [a.property, b.property]
  have h2 : a.valᶜ.card = b.valᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, a.property, b.property]
  let e1 : {x // x ∈ a.val} ≃ {x // x ∈ b.val} := Finset.equivOfCardEq h1
  let e2' : {x // x ∈ a.valᶜ} ≃ {x // x ∈ b.valᶜ} := Finset.equivOfCardEq h2
  let e2 : {x // ¬ x ∈ a.val} ≃ {x // ¬ x ∈ b.val} :=
    ((Equiv.subtypeEquivRight (fun x => Finset.mem_compl)).symm.trans e2').trans
      (Equiv.subtypeEquivRight (fun x => Finset.mem_compl))
  let π : Equiv.Perm (Vertex m) :=
    ((Equiv.sumCompl (fun x => x ∈ a.val)).symm.trans (Equiv.sumCongr e1 e2)).trans
      (Equiv.sumCompl (fun x => x ∈ b.val))
  refine ⟨π, fun v => ?_⟩
  by_cases hv : v ∈ a.val
  · have e : (Equiv.sumCompl (fun x => x ∈ a.val)).symm v = Sum.inl ⟨v, hv⟩ := by
      simp [Equiv.sumCompl, hv]
    have hmem : π v ∈ b.val := by
      show (Equiv.sumCompl (fun x => x ∈ b.val))
        (Equiv.sumCongr e1 e2 ((Equiv.sumCompl (fun x => x ∈ a.val)).symm v)) ∈ b.val
      rw [e]
      exact (e1 ⟨v, hv⟩).property
    simp [side, hmem, hv]
  · have e : (Equiv.sumCompl (fun x => x ∈ a.val)).symm v = Sum.inr ⟨v, hv⟩ := by
      simp [Equiv.sumCompl, hv]
    have hmem : π v ∉ b.val := by
      show (Equiv.sumCompl (fun x => x ∈ b.val))
        (Equiv.sumCongr e1 e2 ((Equiv.sumCompl (fun x => x ∈ a.val)).symm v)) ∉ b.val
      rw [e]
      exact (e2 ⟨v, hv⟩).property
    simp [side, hmem, hv]

theorem probe_card_eq (b : Balanced m) : (probe b).card = (probe (parHalf m)).card := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_side (parHalf m) b
  symm
  apply Finset.card_bij (fun f _ => FocusR3Alternation.relabel π f)
  · intro f hf
    rw [mem_probe] at hf ⊢
    intro y
    obtain ⟨x, rfl⟩ := π.surjective y
    simp only [FocusR3Alternation.relabel, Function.comp_apply, Equiv.symm_apply_apply, hπ]
    exact hf x
  · intro f _ g _ h
    exact (FocusR3Alternation.relabelEquiv π).injective h
  · intro g hg
    refine ⟨FocusR3Alternation.relabel π.symm g, ?_, ?_⟩
    · rw [mem_probe] at hg ⊢
      intro x
      have := hg (π x)
      simp only [FocusR3Alternation.relabel, Function.comp_apply, Equiv.symm_symm] at this ⊢
      rw [← hπ x, ← hπ (π.symm (g.val (π x)))]
      simpa using this
    · exact (FocusR3Alternation.relabelEquiv π).apply_symm_apply g

/-! ## 4. Two cut-supported matchings of opposite sign (`m ≥ 2`) -/

def tbl (n : ℕ) : ℕ := if n < 6 then (n + 3) % 6 else if n % 2 = 0 then n + 1 else n - 1

theorem tbl_lt (N n : ℕ) (hN : 8 ≤ N) (he : N % 2 = 0) (hn : n < N) : tbl n < N := by
  unfold tbl
  split_ifs <;> omega

theorem tbl_tbl (n : ℕ) : tbl (tbl n) = n := by
  unfold tbl
  by_cases h : n < 6
  · rw [if_pos h, if_pos (by omega : (n + 3) % 6 < 6)]
    omega
  · rw [if_neg h]
    by_cases he : n % 2 = 0
    · rw [if_pos he, if_neg (by omega : ¬ n + 1 < 6), if_neg (by omega : ¬ (n + 1) % 2 = 0)]
      omega
    · rw [if_neg he, if_neg (by omega : ¬ n - 1 < 6), if_pos (by omega : (n - 1) % 2 = 0)]
      omega

theorem tbl_parity (n : ℕ) : tbl n % 2 ≠ n % 2 := by
  unfold tbl
  split_ifs <;> omega

def f0 (hm : 2 ≤ m) : Matching (Vertex m) :=
  ⟨fun v => ⟨tbl v.val, tbl_lt (4 * m) v.val (by omega) (by omega) v.isLt⟩,
    fun v => Fin.ext (by simp [tbl_tbl]),
    fun v h => tbl_parity v.val (by have := congrArg Fin.val h; simp at this; omega)⟩

def va (hm : 2 ≤ m) : Vertex m := ⟨0, by omega⟩
def vb (hm : 2 ≤ m) : Vertex m := ⟨1, by omega⟩
def vc (hm : 2 ≤ m) : Vertex m := ⟨2, by omega⟩

theorem sign_swap02 (hm : 2 ≤ m) (f : Matching (Vertex m))
    (hab : f.val (va hm) ≠ vb hm) (hac : f.val (va hm) ≠ vc hm) (hbc : f.val (vb hm) ≠ vc hm) :
    sign (rank (1 : Equiv.Perm (Vertex m)) ∘ Equiv.swap (va hm) (vc hm)) f =
      -sign (rank (1 : Equiv.Perm (Vertex m))) f := by
  have r1 (v : Vertex m) : rank (1 : Equiv.Perm (Vertex m)) v = v.val := by simp [rank]
  have dab : va hm ≠ vb hm := Fin.ne_of_val_ne (by simp [va, vb])
  have dac : va hm ≠ vc hm := Fin.ne_of_val_ne (by simp [va, vc])
  have dbc : vb hm ≠ vc hm := Fin.ne_of_val_ne (by simp [vb, vc])
  let R0 := rank (1 : Equiv.Perm (Vertex m))
  let R1 := R0 ∘ Equiv.swap (va hm) (vb hm)
  let R2 := R1 ∘ Equiv.swap (va hm) (vc hm)
  let R3 := R2 ∘ Equiv.swap (vb hm) (vc hm)
  have i0 : Function.Injective R0 := fun x y h => Fin.ext (by simpa [R0, r1] using h)
  have i1 : Function.Injective R1 := i0.comp (Equiv.swap _ _).injective
  have i2 : Function.Injective R2 := i1.comp (Equiv.swap _ _).injective
  have s1 : sign R1 f = -sign R0 f := by
    have := FocusR2Swap.adjacent_swap_matchingSign f.val f.property.1 f.property.2 R0 i0
      (va hm) (vb hm) (by simp [R0, r1, va, vb])
    rw [if_neg hab] at this
    exact this
  have sAC : Equiv.swap (va hm) (vb hm) (vc hm) = vc hm := Equiv.swap_apply_of_ne_of_ne dac.symm dbc.symm
  have sBac : Equiv.swap (va hm) (vc hm) (vb hm) = vb hm := Equiv.swap_apply_of_ne_of_ne dab.symm dbc
  have sAbc : Equiv.swap (vb hm) (vc hm) (va hm) = va hm := Equiv.swap_apply_of_ne_of_ne dab dac
  have s2 : sign R2 f = -sign R1 f := by
    have adj : R1 (vc hm) = R1 (va hm) + 1 := by
      show R0 (Equiv.swap (va hm) (vb hm) (vc hm)) = R0 (Equiv.swap (va hm) (vb hm) (va hm)) + 1
      rw [sAC, Equiv.swap_apply_left]
      simp only [R0, r1, vb, vc]
    have := FocusR2Swap.adjacent_swap_matchingSign f.val f.property.1 f.property.2 R1 i1
      (va hm) (vc hm) adj
    rw [if_neg hac] at this
    exact this
  have s3 : sign R3 f = -sign R2 f := by
    have adj : R2 (vc hm) = R2 (vb hm) + 1 := by
      show R0 (Equiv.swap (va hm) (vb hm) (Equiv.swap (va hm) (vc hm) (vc hm))) =
        R0 (Equiv.swap (va hm) (vb hm) (Equiv.swap (va hm) (vc hm) (vb hm))) + 1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left, sBac, Equiv.swap_apply_right]
      simp only [R0, r1, va, vb]
    have := FocusR2Swap.adjacent_swap_matchingSign f.val f.property.1 f.property.2 R2 i2
      (vb hm) (vc hm) adj
    rw [if_neg hbc] at this
    exact this
  have hR : R3 = rank (1 : Equiv.Perm (Vertex m)) ∘ Equiv.swap (va hm) (vc hm) := by
    funext x
    show R0 (Equiv.swap (va hm) (vb hm) (Equiv.swap (va hm) (vc hm) (Equiv.swap (vb hm) (vc hm) x))) =
      R0 (Equiv.swap (va hm) (vc hm) x)
    by_cases xa : x = va hm
    · subst xa
      rw [sAbc, Equiv.swap_apply_left, sAC]
    · by_cases xb : x = vb hm
      · subst xb
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left, sBac]
      · by_cases xc : x = vc hm
        · subst xc
          rw [Equiv.swap_apply_right, sBac, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne xb xc, Equiv.swap_apply_of_ne_of_ne xa xc,
            Equiv.swap_apply_of_ne_of_ne xa xb]
  rw [← hR, s3, s2, s1, neg_neg]

theorem swap_parity (hm : 2 ≤ m) (x : Vertex m) :
    side (parHalf m) (Equiv.swap (va hm) (vc hm) x) = side (parHalf m) x := by
  rw [side_parHalf, side_parHalf]
  by_cases xa : x = va hm
  · subst xa; simp [Equiv.swap_apply_left, va, vc]
  · by_cases xc : x = vc hm
    · subst xc; simp [Equiv.swap_apply_right, va, vc]
    · rw [Equiv.swap_apply_of_ne_of_ne xa xc]

theorem f0_mem (hm : 2 ≤ m) : f0 hm ∈ probe (parHalf m) := by
  rw [mem_probe]
  intro v
  rw [side_parHalf, side_parHalf]
  have := tbl_parity v.val
  simp only [f0]
  by_cases h : v.val % 2 = 0 <;> simp [h] <;> omega

theorem g0_mem (hm : 2 ≤ m) :
    FocusR3Alternation.relabel (Equiv.swap (va hm) (vc hm)) (f0 hm) ∈ probe (parHalf m) := by
  have hf := (mem_probe _ _).mp (f0_mem hm)
  rw [mem_probe]
  intro y
  simp only [FocusR3Alternation.relabel, Function.comp_apply, swap_parity]
  have h := hf ((Equiv.swap (va hm) (vc hm)).symm y)
  rw [Equiv.symm_swap, swap_parity] at h
  rw [Equiv.symm_swap]
  exact h

theorem sign_unit_one (f : Matching (Vertex m)) :
    |((sign (rank (1 : Equiv.Perm (Vertex m))) f : ℤ) : ℚ)| = 1 := by
  rcases sign_unit 1 f with h | h <;> simp [h]

theorem s_lt_card (hm : 2 ≤ m) :
    |sConst m| < ((probe (parHalf m)).card : ℚ) := by
  classical
  set P := probe (parHalf m)
  let e : Matching (Vertex m) → ℚ := fun x => (sign (rank (1 : Equiv.Perm (Vertex m))) x : ℚ)
  let g0 := FocusR3Alternation.relabel (Equiv.swap (va hm) (vc hm)) (f0 hm)
  have hf : f0 hm ∈ P := f0_mem hm
  have hg : g0 ∈ P := g0_mem hm
  have hsg : e g0 = -e (f0 hm) := by
    simp only [e, g0]
    rw [FocusR3Alternation.sign_relabel, sign_swap02 hm (f0 hm)
      (Fin.ne_of_val_ne (by simp [f0, tbl, va, vb]))
      (Fin.ne_of_val_ne (by simp [f0, tbl, va, vc]))
      (Fin.ne_of_val_ne (by simp [f0, tbl, vb, vc]))]
    exact Int.cast_neg _
  have hne : g0 ≠ f0 hm := by
    intro h
    have h1 : e (f0 hm) = -e (f0 hm) := by rw [← hsg, h]
    have h2 := sign_unit_one (f0 hm)
    have : e (f0 hm) = 0 := by linarith
    simp [e, this] at h2
  have hg' : g0 ∈ P.erase (f0 hm) := Finset.mem_erase.mpr ⟨hne, hg⟩
  have hsum : sConst m = ∑ x ∈ P, e x := by
    unfold sConst
    have := probe_sum (parHalf m) (1 : Equiv.Perm (Vertex m))
    rw [← this]
  have split : ∑ x ∈ P, e x = e (f0 hm) + e g0 + ∑ x ∈ (P.erase (f0 hm)).erase g0, e x := by
    rw [← Finset.add_sum_erase P e hf, ← Finset.add_sum_erase (P.erase (f0 hm)) e hg', add_assoc]
  have hTn : ((P.erase (f0 hm)).erase g0).card + 2 = P.card := by
    have a := Finset.card_erase_add_one hg'
    have b := Finset.card_erase_add_one hf
    omega
  have hT : (((P.erase (f0 hm)).erase g0).card : ℚ) = (P.card : ℚ) - 2 := by
    have := congrArg (Nat.cast : ℕ → ℚ) hTn
    push_cast at this
    linarith
  have bound : |∑ x ∈ (P.erase (f0 hm)).erase g0, e x| ≤
      (((P.erase (f0 hm)).erase g0).card : ℚ) := by
    calc |∑ x ∈ (P.erase (f0 hm)).erase g0, e x|
        ≤ ∑ x ∈ (P.erase (f0 hm)).erase g0, |e x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ (P.erase (f0 hm)).erase g0, (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro x _
          exact sign_unit_one x
      _ = _ := by simp
  have hzero : e (f0 hm) + e g0 = 0 := by rw [hsg, add_neg_cancel]
  rw [hsum, split, hzero, zero_add]
  calc |∑ x ∈ (P.erase (f0 hm)).erase g0, e x|
      ≤ (((P.erase (f0 hm)).erase g0).card : ℚ) := bound
    _ = (P.card : ℚ) - 2 := hT
    _ < (P.card : ℚ) := by linarith
/-! ## 5. Assembly -/

theorem pf_ord_plus_two {k : ℕ} (hm : 2 ≤ m) (orders : Fin k → Equiv.Perm (Vertex m))
    (weights : Fin k → ℚ) (identity : Disc005uOrderBridge.Represents orders weights) :
    (4 * m).choose (2 * m) + 4 ≤ 2 * k := by
  classical
  have hm0 : 0 < m := by omega
  let w := v0 m hm0
  let cut : Fin k → Cut w := fun i => ⟨halfOf hm0 (orders i), v0_mem hm0 (orders i)⟩
  let s := sConst m
  let P : ℚ := ((probe (parHalf m)).card : ℚ)
  have row (i : Fin k) (b : Cut w) :
      ∑ f ∈ probe b.val, (sign (rank (orders i)) f : ℚ) = if cut i = b then s else 0 := by
    by_cases h : cut i = b
    · rw [if_pos h, ← h]
      simp only [cut]
      rw [probe_sum]
      exact alt_sum hm0 (orders i)
    · rw [if_neg h]
      apply nonalternating_zero
      intro alt
      apply h
      exact Subtype.ext (exclusive hm0 (orders i) b.val b.property alt).symm
  let bpar : Cut w := ⟨parHalf m, by simp [w, v0, parHalf, evenSet]⟩
  have hs : s ≠ 0 := by
    intro hs0
    have hcard : ((probe (parHalf m)).card : ℚ) = 0 := calc
      ((probe (parHalf m)).card : ℚ) = ∑ _f ∈ probe (parHalf m), (1 : ℚ) := by simp
      _ = ∑ f ∈ probe (parHalf m), ∑ i, weights i * (sign (rank (orders i)) f : ℚ) := by
        apply Finset.sum_congr rfl
        intro f _
        exact (identity f).symm
      _ = ∑ i, weights i * ∑ f ∈ probe (parHalf m), (sign (rank (orders i)) f : ℚ) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have := row i bpar
        simp only [bpar] at this
        rw [this, hs0]
        simp
    have := (probe_nonempty (parHalf m)).card_pos
    have : (0 : ℚ) < ((probe (parHalf m)).card : ℚ) := by exact_mod_cast this
    linarith
  have hP : 0 < P := by
    have := (probe_nonempty (parHalf m)).card_pos
    show (0 : ℚ) < ((probe (parHalf m)).card : ℚ)
    exact_mod_cast this
  let c : ℚ := P / s
  have hlt := s_lt_card hm
  have hcs : c * s = P := div_mul_cancel₀ P hs
  have hc : 1 < |c| := by
    by_contra hle0
    have hle : |c| ≤ 1 := not_lt.mp hle0
    have hm1 : |c| * |s| = P := by rw [← abs_mul, hcs, abs_of_pos hP]
    nlinarith [abs_nonneg c, abs_nonneg s]
  have size (b : Cut w) : ((probe b.val).card : ℚ) = c * s := by
    rw [probe_card_eq, hcs]
  have bound := lower_abs cut (fun i f => sign (rank (orders i)) f) weights
    (fun b => probe b.val) s c (fun b => probe_nonempty b.val) hs hc size row
    (fun i f => sign_unit (orders i) f) identity ⟨bpar⟩
  have hcard := cut_card_doubled w
  simp only [Fintype.card_fin] at bound
  omega

#print axioms pf_ord_plus_two

end Disc005uPlusTwoFull
