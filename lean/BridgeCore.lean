import ChallengeCore
import FocusR3Witness

/-!
# DISC-005-U · Solution bridge for `ChallengeCore.universal_lower_bound_doubled`

Proof route (independent of the r6 matrix Pfaffian):
* in the full permutation sum, swapping two consecutive same-side positions of a
  balanced bipartite witness is an odd relabeling that preserves the 0/±1 matrix,
  so the signed sum vanishes;
* each nonzero term of the coloured witness equals the 0/±1 term times `X^m`;
* r6 `FocusR3Count.alternating_cover_lower` turns alternation into the count.
Reused r6 results (kernel-checked, frozen sources): `FocusR3Count.alternating_cover_lower`,
`FocusR3Count.middle_choose_even`, `FocusR3Witness.exists_supported`,
`FocusR3Witness.red_count`.
-/

open Polynomial
open scoped BigOperators

namespace DISC005UBridge

open DISC005UChallengeCore

/-! ## 1. Odd invariant relabelings kill the full permutation sum -/

theorem scaled_coeff_zero_of_odd_invariant {n : ℕ} (A : Fin (2 * n) → Fin (2 * n) → ℤ[X])
    (τ : Equiv.Perm (Fin (2 * n))) (odd : Equiv.Perm.sign τ = -1)
    (inv : ∀ x y, A (τ x) (τ y) = A x y) (d : ℕ) :
    (scaledPfaffian n A).coeff d = 0 := by
  have h : scaledPfaffian n A = -scaledPfaffian n A := by
    unfold scaledPfaffian
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun π => ?_)
    simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, odd, Equiv.Perm.coe_mul,
      Function.comp_apply, inv, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    ring
  have hc := congrArg (fun p : ℤ[X] => p.coeff d) h
  simp only [coeff_neg] at hc
  omega

/-! ## 2. Witness graphs -/

section Witness

variable {m : ℕ}

def G (s : FocusR3Count.Balanced m) (u v : Fin (4 * m)) : Prop :=
  FocusR3Count.side s u ≠ FocusR3Count.side s v

def R (s : FocusR3Count.Balanced m) (c : Finset (Fin (4 * m))) (u v : Fin (4 * m)) : Prop :=
  G s u v ∧ (u ∈ c ∨ v ∈ c)

theorem witness_yes (s : FocusR3Count.Balanced m) (c : Finset (Fin (4 * m)))
    (sub : c ⊆ s.val) (size : c.card = m) : IsYes m (G s) (R s c) := by
  classical
  obtain ⟨f, support⟩ := FocusR3Witness.exists_supported s
  let M : Finset (Fin (4 * m) × Fin (4 * m)) :=
    (Finset.univ.filter fun v => v < f.val v).image fun v => (v, f.val v)
  have inv := f.property.1
  have memM (e : Fin (4 * m) × Fin (4 * m)) : e ∈ M ↔ e.1 < e.2 ∧ e.2 = f.val e.1 := by
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact ⟨(Finset.mem_filter.mp hv).2, rfl⟩
    · rintro ⟨lt, eq⟩
      refine Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ lt⟩, ?_⟩
      rw [← eq]
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨lt, eq⟩ := (memM e).mp he
    refine ⟨lt, ?_⟩
    rw [eq]
    exact support e.1
  · intro w
    have ne := f.property.2 w
    rcases lt_or_gt_of_ne (Ne.symm ne) with h | h
    · refine ⟨(w, f.val w), ⟨(memM _).mpr ⟨h, rfl⟩, Or.inl rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨he, hw⟩
      obtain ⟨lt, eq⟩ := (memM _).mp he
      simp only at lt eq hw
      rcases hw with rfl | rfl
      · rw [eq]
      · have : f.val b = a := by rw [eq, inv]
        rw [this] at h
        exact absurd (lt.trans h) (lt_irrefl _)
    · refine ⟨(f.val w, w), ⟨(memM _).mpr ⟨h, (inv w).symm⟩, Or.inr rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨he, hw⟩
      obtain ⟨lt, eq⟩ := (memM _).mp he
      simp only at lt eq hw
      rcases hw with rfl | rfl
      · rw [← eq] at h
        exact absurd (lt.trans h) (lt_irrefl _)
      · have : f.val b = a := by rw [eq, inv]
        rw [this]
  · have filt : M.filter (fun e => R s c e.1 e.2) =
        (Finset.univ.filter fun v => v < f.val v ∧ FocusR3Witness.red c v (f.val v)).image
          fun v => (v, f.val v) := by
      ext e
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hr⟩
        exact ⟨v, ⟨hv, hr.2⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, support v, hr⟩
    rw [filt, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      FocusR3Witness.red_count s c sub f support, size]

end Witness

/-! ## 3. Swap invariance of the 0/±1 position matrix -/

noncomputable def signMatrix {N : ℕ} (sd : Fin N → Bool) (x y : Fin N) : ℤ[X] :=
  if x < y then (if sd x ≠ sd y then 1 else 0)
  else if y < x then -(if sd y ≠ sd x then 1 else 0) else 0

theorem swap_lt_iff {N : ℕ} (a b x y : Fin N) (hab : b.val = a.val + 1)
    (not_pair : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  have key (z : Fin N) : (Equiv.swap a b z).val =
      if z.val = a.val then b.val else if z.val = b.val then a.val else z.val := by
    by_cases h1 : z = a
    · subst h1
      simp
    · have h1' : z.val ≠ a.val := fun e => h1 (Fin.ext e)
      by_cases h2 : z = b
      · subst h2
        simp [h1']
      · have h2' : z.val ≠ b.val := fun e => h2 (Fin.ext e)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1', if_neg h2']
  rw [Fin.lt_def, Fin.lt_def, key, key]
  simp only [Fin.ext_iff] at not_pair
  split_ifs <;> omega

theorem signMatrix_swap {N : ℕ} (sd : Fin N → Bool) (a b : Fin N) (hab : b.val = a.val + 1)
    (same : sd a = sd b) (x y : Fin N) :
    signMatrix sd (Equiv.swap a b x) (Equiv.swap a b y) = signMatrix sd x y := by
  have sdτ (z : Fin N) : sd (Equiv.swap a b z) = sd z := by
    rcases eq_or_ne z a with rfl | za
    · rw [Equiv.swap_apply_left, same]
    · rcases eq_or_ne z b with rfl | zb
      · rw [Equiv.swap_apply_right, same]
      · rw [Equiv.swap_apply_of_ne_of_ne za zb]
  unfold signMatrix
  rw [sdτ, sdτ]
  by_cases hs : sd x = sd y
  · simp [hs]
  · have np : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hs same
      · exact hs same.symm
    have np' : ¬ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hs same.symm
      · exact hs same
    simp only [swap_lt_iff a b x y hab np, swap_lt_iff a b y x hab np']

/-! ## 4. Factorisation of the coloured witness terms -/

section Factor

variable {m : ℕ} (s : FocusR3Count.Balanced m) (c : Finset (Fin (4 * m)))
  (σ : Equiv.Perm (Fin (4 * m)))

/-- position chart -/
def chart (p : Fin (2 * (2 * m))) : Fin (4 * m) := σ (vertexCast m p)

def sd (p : Fin (2 * (2 * m))) : Bool := FocusR3Count.side s (chart σ p)

noncomputable def colour (p q : Fin (2 * (2 * m))) : ℤ[X] :=
  if chart σ p ∈ c ∨ chart σ q ∈ c then X else 1

theorem vertexCast_lt (p q : Fin (2 * (2 * m))) : vertexCast m p < vertexCast m q ↔ p < q := by
  rw [Fin.lt_def, Fin.lt_def]
  rfl

theorem entry_factor (p q : Fin (2 * (2 * m))) :
    orderMatrix (G s) (R s c) σ (vertexCast m p) (vertexCast m q) =
      signMatrix (sd s σ) p q * colour c σ p q := by
  classical
  unfold orderMatrix weight signMatrix colour sd G R chart
  simp only [vertexCast_lt]
  by_cases h1 : p < q
  · simp only [if_pos h1]
    by_cases g : FocusR3Count.side s (σ (vertexCast m p)) ≠ FocusR3Count.side s (σ (vertexCast m q))
    · simp [G, g]
    · simp [g]
  · simp only [if_neg h1]
    by_cases h2 : q < p
    · simp only [if_pos h2]
      by_cases g : FocusR3Count.side s (σ (vertexCast m q)) ≠ FocusR3Count.side s (σ (vertexCast m p))
      · have g' : FocusR3Count.side s (σ (vertexCast m p)) ≠
            FocusR3Count.side s (σ (vertexCast m q)) := fun e => g e.symm
        by_cases a : σ (vertexCast m p) ∈ c <;> by_cases b : σ (vertexCast m q) ∈ c <;>
          simp [G, g, a, b]
      · simp [g]
    · simp [h2]

end Factor

/-! ## 5. Every bipartite term carries exactly `X^m` -/

abbrev lo {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega⟩
abbrev hi {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

section Product

variable {m : ℕ} (s : FocusR3Count.Balanced m) (c : Finset (Fin (4 * m)))
  (σ : Equiv.Perm (Fin (4 * m)))

theorem chart_injective : Function.Injective (chart σ) :=
  σ.injective.comp (vertexCast m).injective

theorem red_pairs_card (sub : c ⊆ s.val) (size : c.card = m) (π : Equiv.Perm (Fin (2 * (2 * m))))
    (bip : ∀ i : Fin (2 * m), sd s σ (π (lo i)) ≠ sd s σ (π (hi i))) :
    (Finset.univ.filter fun i : Fin (2 * m) =>
      chart σ (π (lo i)) ∈ c ∨ chart σ (π (hi i)) ∈ c).card = m := by
  classical
  have inj : Function.Injective (fun t => chart σ (π t)) :=
    (chart_injective σ).comp π.injective
  have notBoth (i : Fin (2 * m)) (h1 : chart σ (π (lo i)) ∈ c) (h2 : chart σ (π (hi i)) ∈ c) :
      False := by
    apply bip i
    simp only [sd, FocusR3Count.side, sub h1, sub h2]
  refine Eq.trans (Finset.card_bij
    (fun i _ => if chart σ (π (lo i)) ∈ c then chart σ (π (lo i)) else chart σ (π (hi i)))
    ?_ ?_ ?_) size
  · intro i hi'
    have hm := (Finset.mem_filter.mp hi').2
    by_cases h : chart σ (π (lo i)) ∈ c
    · simp only [if_pos h]; exact h
    · simp only [if_neg h]; exact hm.resolve_left h
  · intro i _ j _ eq
    apply Fin.ext
    by_cases a : chart σ (π (lo i)) ∈ c <;> by_cases b : chart σ (π (lo j)) ∈ c <;>
      simp only [a, b, if_true, if_false] at eq
    all_goals
      have e := congrArg Fin.val (inj eq)
      have l1 : (lo i).val = 2 * i.val := rfl
      have l2 : (lo j).val = 2 * j.val := rfl
      have h1 : (hi i).val = 2 * i.val + 1 := rfl
      have h2 : (hi j).val = 2 * j.val + 1 := rfl
      omega
  · intro v hv
    let t : Fin (2 * (2 * m)) := π.symm ((vertexCast m).symm (σ.symm v))
    have ht : chart σ (π t) = v := by simp [t, chart]
    let i : Fin (2 * m) := ⟨t.val / 2, by have := t.isLt; omega⟩
    rcases Nat.mod_two_eq_zero_or_one t.val with even | odd
    · have hlo : lo i = t := Fin.ext (by simp only [i]; omega)
      have mem : chart σ (π (lo i)) ∈ c := by rw [hlo, ht]; exact hv
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl mem⟩, ?_⟩
      dsimp only
      rw [if_pos mem, hlo, ht]
    · have hhi : hi i = t := Fin.ext (by simp only [i]; omega)
      have mem : chart σ (π (hi i)) ∈ c := by rw [hhi, ht]; exact hv
      have notLo : chart σ (π (lo i)) ∉ c := fun h => notBoth i h mem
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr mem⟩, ?_⟩
      dsimp only
      rw [if_neg notLo, hhi, ht]

theorem signMatrix_ne_zero {N : ℕ} (sd : Fin N → Bool) (x y : Fin N)
    (h : signMatrix sd x y ≠ 0) : sd x ≠ sd y := by
  intro e
  apply h
  unfold signMatrix
  simp [e]

theorem term_factor (sub : c ⊆ s.val) (size : c.card = m) (π : Equiv.Perm (Fin (2 * (2 * m)))) :
    (∏ i : Fin (2 * m), orderMatrix (G s) (R s c) σ (vertexCast m (π (lo i)))
      (vertexCast m (π (hi i)))) =
      (∏ i : Fin (2 * m), signMatrix (sd s σ) (π (lo i)) (π (hi i))) * X ^ m := by
  classical
  simp_rw [entry_factor s c σ]
  rw [Finset.prod_mul_distrib]
  by_cases hz : (∏ i : Fin (2 * m), signMatrix (sd s σ) (π (lo i)) (π (hi i))) = 0
  · rw [hz, zero_mul, zero_mul]
  · congr 1
    have bip (i : Fin (2 * m)) : sd s σ (π (lo i)) ≠ sd s σ (π (hi i)) :=
      signMatrix_ne_zero _ _ _ (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ _))
    unfold colour
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      red_pairs_card s c σ sub size π bip]

theorem scaled_witness (sub : c ⊆ s.val) (size : c.card = m) :
    scaledPfaffian (2 * m) (fun p q => orderMatrix (G s) (R s c) σ (vertexCast m p) (vertexCast m q)) =
      scaledPfaffian (2 * m) (signMatrix (sd s σ)) * X ^ m := by
  unfold scaledPfaffian
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π _
  rw [mul_assoc, ← term_factor s c σ sub size π]

end Product

/-! ## 6. A hitting order alternates the witness split -/

theorem hits_alternates {m : ℕ} (s : FocusR3Count.Balanced m) (c : Finset (Fin (4 * m)))
    (σ : Equiv.Perm (Fin (4 * m))) (sub : c ⊆ s.val) (size : c.card = m)
    (h : Hits m (G s) (R s c) σ) : FocusR3Count.Alternates s σ := by
  intro i j hij same
  apply h
  let a := (vertexCast m).symm i
  let b := (vertexCast m).symm j
  have hab : b.val = a.val + 1 := by simp [a, b, vertexCast]; omega
  have ne : a ≠ b := fun e => by have := congrArg Fin.val e; omega
  have zero : scaledPfaffian (2 * m) (signMatrix (sd s σ)) = 0 := by
    apply Polynomial.ext
    intro d
    rw [coeff_zero]
    apply scaled_coeff_zero_of_odd_invariant _ (Equiv.swap a b) (Equiv.Perm.sign_swap ne)
    intro x y
    apply signMatrix_swap _ a b hab
    simp only [sd, chart, a, b, Equiv.apply_symm_apply]
    exact same
  rw [scaled_witness s c σ sub size, zero, zero_mul, coeff_zero]

/-! ## 7. Main target -/

theorem universal_lower_bound_doubled (m k : ℕ) (orders : Fin k → Equiv.Perm (Fin (4 * m)))
    (universal : Universal m k orders) : (4 * m).choose (2 * m) ≤ 2 * k := by
  classical
  by_cases pos : 0 < m
  · have cover : ∀ s : FocusR3Count.Balanced m, ∃ i, FocusR3Count.Alternates s (orders i) := by
      intro s
      obtain ⟨c, sub, size⟩ :=
        Finset.exists_subset_card_eq (s := s.val) (n := m) (by rw [s.property]; omega)
      obtain ⟨i, hit⟩ := universal (G s) (R s c) (fun _ _ h => Ne.symm h) (fun _ h => h rfl)
        (fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩) (fun _ _ h => h.1) (witness_yes s c sub size)
      exact ⟨i, hits_alternates s c (orders i) sub size hit⟩
    have bound := FocusR3Count.alternating_cover_lower pos orders cover
    obtain ⟨h, eq⟩ := FocusR3Count.middle_choose_even pos
    omega
  · have hm : m = 0 := by omega
    subst hm
    have yes : IsYes 0 (fun _ _ : Fin (4 * 0) => False) (fun _ _ => False) :=
      ⟨∅, ⟨by simp, fun w => absurd w.isLt (by omega)⟩, by simp⟩
    obtain ⟨i, _⟩ := universal _ _ (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
      (fun _ _ h => h) yes
    have := i.isLt
    simp
    omega

/-! ## 8. The locked r5 bound `3^m ≤ k`, all `m` -/

theorem choose_two_step (n k : ℕ) : 2 * n.choose k ≤ (n + 2).choose (k + 1) := by
  have e1 : (n + 2).choose (k + 1) = (n + 1).choose k + (n + 1).choose (k + 1) :=
    Nat.choose_succ_succ (n + 1) k
  have e2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
  have mono : n.choose k ≤ (n + 1).choose k := Nat.choose_le_choose k (Nat.le_succ n)
  omega

theorem central_ge (m : ℕ) (hm : 1 ≤ m) : 2 * 3 ^ m ≤ (4 * m).choose (2 * m) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · have h1 := choose_two_step (4 * n) (2 * n)
      have h2 := choose_two_step (4 * n + 2) (2 * n + 1)
      have e : 4 * (n + 1) = 4 * n + 2 + 2 := by ring
      have e' : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [e, e', pow_succ]
      have := ih hn
      omega

theorem r5_lower_bound (m k : ℕ) (orders : Fin k → Equiv.Perm (Fin (4 * m)))
    (universal : Universal m k orders) : 3 ^ m ≤ k := by
  have main := universal_lower_bound_doubled m k orders universal
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at main ⊢
    omega
  · have := central_ge m hm
    omega

/-! ## 9. Statement identity with the trusted ChallengeCore declaration -/

example : DISC005UChallengeCore.LowerBoundTarget :=
  @universal_lower_bound_doubled

#print axioms universal_lower_bound_doubled
#print axioms r5_lower_bound

end DISC005UBridge
