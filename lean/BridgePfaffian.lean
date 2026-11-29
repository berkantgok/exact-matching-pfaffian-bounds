import BridgeCore
import FocusR3MatrixBound

/-!
# Full permutation sum = N · (r6 matrix Pfaffian), N > 0

For every skew-symmetric `A` on `Fin (n*2)`,
`∑_π sgn π ∏_i A(π(2i), π(2i+1)) = N • matrixPfaffian A` with `N` the common
size of the matching fibres. Consequence: ChallengeCore `Hits` ⇔ r6
`orderedMatrixCoeff ≠ 0`, for every graph and every order.

Private r6 helpers (slot chart, comparison sign formula, four-endpoint lemma)
are re-proved here with identical arithmetic; only public r6 results are cited.
-/

open Polynomial
open scoped BigOperators

namespace DISC005UPfaffian

open FocusR2Matrix

/-! ## 1. Slot chart and the general (unoriented) sign formula -/

def slotE (n : ℕ) : Fin n × Fin 2 ≃ Fin (n * 2) where
  toFun x := ⟨2 * x.1.val + x.2.val, by omega⟩
  invFun x := (⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv x := by
    apply Fin.ext
    dsimp
    omega

theorem endpoint_eq {n : ℕ} (σ : Equiv.Perm (Fin (n * 2))) (i : Fin n) (b : Fin 2) :
    endpoint σ i b = σ (slotE n (i, b)) := rfl

private theorem slot_lt {n : ℕ} (x y : Fin n × Fin 2) :
    slotE n x < slotE n y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  rcases x with ⟨⟨i, hi⟩, ⟨b, hb⟩⟩
  rcases y with ⟨⟨j, hj⟩, ⟨c, hc⟩⟩
  simp only [slotE, Equiv.coe_fn_mk, Fin.lt_def, Fin.mk.injEq]
  omega

private theorem sign_eq_comparisons {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = ∏ x, ∏ y, (if x < y then if σ x < σ y then 1 else -1 else 1) := by
  have hsign : σ.sign = σ.signAux := by
    refine σ.swap_induction_on (by simp) fun π i j hne h_eq ↦ ?_
    rw [Equiv.Perm.signAux_mul, Equiv.Perm.sign_mul, h_eq, Equiv.Perm.sign_swap hne,
      Equiv.Perm.signAux_swap hne]
  rw [hsign, Equiv.Perm.signAux, Finset.prod_comm]
  let s : Fin (n) → Finset (Fin n) := fun j => Finset.univ.filter (fun i => i < j)
  have hs : Equiv.Perm.finPairsLT n = Finset.univ.sigma s := by
    ext ⟨j, i⟩
    simp [s, Equiv.Perm.mem_finPairsLT]
  rw [hs, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [show s j = Finset.univ.filter (fun x => x < j) from rfl, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i < j
  · simpa only [if_pos h, not_le] using
      (show (if σ j ≤ σ i then (-1 : ℤˣ) else 1) =
          (if σ i < σ j then 1 else -1) by split <;> simp_all [not_le])
  · simp [h]

private theorem prod_two {M : Type*} [CommMonoid M] (f : Fin 2 → M) :
    ∏ b, f b = f 0 * f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  simp

private theorem between_edges {a b c d : ℕ} (ab : a ≠ b) (ac : a ≠ c)
    (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (if a < c then (1 : ℤˣ) else -1) * (if a < d then 1 else -1) *
      ((if b < c then 1 else -1) * (if b < d then 1 else -1)) =
    if Round2Pfaffian.crosses a b c d then -1 else 1 := by
  rcases lt_or_gt_of_ne ab with hab | hba <;>
    rcases lt_or_gt_of_ne ac with hac | hca <;>
    rcases lt_or_gt_of_ne ad with had | hda <;>
    rcases lt_or_gt_of_ne bc with hbc | hcb <;>
    rcases lt_or_gt_of_ne bd with hbd | hdb <;>
    rcases lt_or_gt_of_ne cd with hcd | hdc <;>
    (try (exfalso; omega)) <;>
    simp_all [Round2Pfaffian.crosses, Nat.lt_asymm]

/-- Orientation factor of pair `i`. -/
def ori {n : ℕ} (σ : Equiv.Perm (Fin (n * 2))) (i : Fin n) : ℤˣ :=
  if endpoint σ i 0 < endpoint σ i 1 then 1 else -1

theorem sign_gen {n : ℕ} (σ : Equiv.Perm (Fin (n * 2))) :
    σ.sign = ∏ i, ∏ j, (if i < j then crossingUnit σ i j else if i = j then ori σ i else 1) := by
  rw [sign_eq_comparisons]
  let f (x y : Fin n × Fin 2) : ℤˣ :=
    if slotE n x < slotE n y then
      if σ (slotE n x) < σ (slotE n y) then 1 else -1 else 1
  have reindex :
      (∏ x : Fin (n * 2), ∏ y : Fin (n * 2),
        (if x < y then if σ x < σ y then (1 : ℤˣ) else -1 else 1)) =
      ∏ x : Fin n × Fin 2, ∏ y : Fin n × Fin 2, f x y := by
    rw [← (slotE n).prod_comp]
    apply Finset.prod_congr rfl
    intro x _
    exact ((slotE n).prod_comp _).symm
  rw [reindex]
  simp only [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  simp only [prod_two, f, slot_lt]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij, true_or, if_true]
    simp only [crossingUnit, endpoint_eq]
    have neq (x y : Fin n × Fin 2) (h : x ≠ y) :
        (σ (slotE n x)).val ≠ (σ (slotE n y)).val :=
      fun e => h ((slotE n).injective (σ.injective (Fin.ext e)))
    have across (b c : Fin 2) : (i,b) ≠ (j,c) :=
      fun e => hij.ne (congrArg Prod.fst e)
    have within (k : Fin n) : (k, (0 : Fin 2)) ≠ (k, 1) :=
      fun e => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd e)
    exact between_edges (neq _ _ (within i)) (neq _ _ (across 0 0))
      (neq _ _ (across 0 1)) (neq _ _ (across 1 0)) (neq _ _ (across 1 1))
      (neq _ _ (within j))
  · simp [ori, endpoint_eq, show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide]
  · simp [hji.not_gt, hji.ne.symm]

/-! ## 2. Enumerations, partner maps, crossing counts -/

variable {n : ℕ}

def eSlot (π : Equiv.Perm (Fin (n * 2))) : Fin n × Bool ≃ Fin (n * 2) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans (slotE n)).trans π

theorem eSlot_false (π : Equiv.Perm (Fin (n * 2))) (i : Fin n) :
    eSlot π (i, false) = endpoint π i 0 := rfl

theorem eSlot_true (π : Equiv.Perm (Fin (n * 2))) (i : Fin n) :
    eSlot π (i, true) = endpoint π i 1 := rfl

def mateFun (π : Equiv.Perm (Fin (n * 2))) (x : Fin (n * 2)) : Fin (n * 2) :=
  eSlot π (((eSlot π).symm x).1, !((eSlot π).symm x).2)

theorem mate_slot (π : Equiv.Perm (Fin (n * 2))) (i : Fin n) (b : Bool) :
    mateFun π (eSlot π (i, b)) = eSlot π (i, !b) := by
  simp [mateFun]

theorem mate_invol (π : Equiv.Perm (Fin (n * 2))) : Function.Involutive (mateFun π) := by
  intro x
  simp [mateFun]

theorem mate_ne (π : Equiv.Perm (Fin (n * 2))) (x : Fin (n * 2)) : mateFun π x ≠ x := by
  intro h
  have h' := congrArg (eSlot π).symm h
  simp only [mateFun, Equiv.symm_apply_apply] at h'
  have h2 := congrArg Prod.snd h'
  cases hb : ((eSlot π).symm x).2 <;> simp [hb] at h2

def mateM (π : Equiv.Perm (Fin (n * 2))) : PerfectMatching n :=
  ⟨mateFun π, mate_invol π, mate_ne π⟩

open FocusLeanReferee (bit) in
theorem cross_prod (π : Equiv.Perm (Fin (n * 2))) :
    (((∏ i, ∏ j, if i < j then crossingUnit π i j else 1 : ℤˣ) : ℤ)) =
      (-1 : ℤ) ^ FocusR2Swap.crossCount ((fun v : Fin (n * 2) => v.val) ∘ eSlot π) := by
  simp only [FocusR2Swap.crossCount, ← Finset.prod_pow_eq_pow_sum, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i < j
  · by_cases c : Round2Pfaffian.crosses (endpoint π i 0) (endpoint π i 1)
        (endpoint π j 0) (endpoint π j 1)
    · simp [h, c, bit, crossingUnit, Function.comp_apply, eSlot_false, eSlot_true]
    · simp [h, c, bit, crossingUnit, Function.comp_apply, eSlot_false, eSlot_true]
  · simp [h]

theorem crossCount_eq (π σ : Equiv.Perm (Fin (n * 2))) (h : mateFun π = mateFun σ) :
    FocusR2Swap.crossCount ((fun v : Fin (n * 2) => v.val) ∘ eSlot π) =
      FocusR2Swap.crossCount ((fun v : Fin (n * 2) => v.val) ∘ eSlot σ) := by
  have a := FocusR3Alternation.directed_cross_count_with_slots (mateFun π)
    (fun v : Fin (n * 2) => v.val) (eSlot π) (mate_slot π)
  have b := FocusR3Alternation.directed_cross_count_with_slots (mateFun σ)
    (fun v : Fin (n * 2) => v.val) (eSlot σ) (mate_slot σ)
  rw [h] at a
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (a.symm.trans b)

/-! ## 3. Each term depends only on its partner map -/

section Terms

variable {R : Type*} [CommRing R]

noncomputable def term (A : Fin (n * 2) → Fin (n * 2) → R) (π : Equiv.Perm (Fin (n * 2))) : R :=
  (((π.sign : ℤˣ) : ℤ) : R) * ∏ i, A (endpoint π i 0) (endpoint π i 1)

theorem split_prod (c : Fin n → Fin n → ℤˣ) (o : Fin n → ℤˣ) :
    (∏ i, ∏ j, (if i < j then c i j else if i = j then o i else 1)) =
      (∏ i, ∏ j, if i < j then c i j else 1) * ∏ i, o i := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have pt : ∀ j, (if i < j then c i j else if i = j then o i else 1) =
      (if i < j then c i j else 1) * (if i = j then o i else 1) := by
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne]
    · simp
    · simp [h.not_gt, h.ne']
  simp_rw [pt]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq]
  simp

def asym (A : Fin (n * 2) → Fin (n * 2) → R) (x y : Fin (n * 2)) : R :=
  if x < y then A x y else A y x

theorem ori_mul (A : Fin (n * 2) → Fin (n * 2) → R) (skew : ∀ u v, A u v = -A v u)
    (π : Equiv.Perm (Fin (n * 2))) (i : Fin n) :
    (((ori π i : ℤˣ) : ℤ) : R) * A (endpoint π i 0) (endpoint π i 1) =
      asym A (endpoint π i 0) (endpoint π i 1) := by
  unfold ori asym
  split_ifs with h
  · simp
  · rw [skew (endpoint π i 0) (endpoint π i 1)]
    simp

theorem eSlot_ne (π : Equiv.Perm (Fin (n * 2))) (i : Fin n) :
    eSlot π (i, true) ≠ eSlot π (i, false) := fun e => by
  have := congrArg Prod.snd ((eSlot π).injective e)
  simp at this

noncomputable def edgeEquiv (π : Equiv.Perm (Fin (n * 2))) :
    Fin n ≃ FocusR2Swap.EdgeRep (mateFun π) where
  toFun i := if h : eSlot π (i, false) < eSlot π (i, true) then
      ⟨eSlot π (i, false), by rw [mate_slot]; exact h⟩
    else ⟨eSlot π (i, true), by
      rw [mate_slot]
      exact lt_of_le_of_ne (le_of_not_gt h) (eSlot_ne π i)⟩
  invFun x := ((eSlot π).symm x.val).1
  left_inv i := by
    by_cases h : eSlot π (i, false) < eSlot π (i, true) <;> simp [h]
  right_inv x := by
    obtain ⟨v, hv⟩ := x
    obtain ⟨⟨j, b⟩, rfl⟩ := (eSlot π).surjective v
    have hv' := hv
    rw [mate_slot] at hv'
    apply Subtype.ext
    cases b
    · have h' : eSlot π (j, false) < eSlot π (j, true) := hv'
      simp [h']
    · have : ¬ eSlot π (j, false) < eSlot π (j, true) := not_lt_of_gt hv'
      simp [this]

theorem prod_asym (A : Fin (n * 2) → Fin (n * 2) → R) (π : Equiv.Perm (Fin (n * 2))) :
    ∏ i, asym A (endpoint π i 0) (endpoint π i 1) =
      ∏ x : FocusR2Swap.EdgeRep (mateFun π), A x.val (mateFun π x.val) := by
  refine Fintype.prod_equiv (edgeEquiv π) _ _ (fun i => ?_)
  rw [← eSlot_false, ← eSlot_true]
  unfold asym
  by_cases h : eSlot π (i, false) < eSlot π (i, true)
  · simp [edgeEquiv, h, mate_slot]
  · simp [edgeEquiv, h, mate_slot]

theorem term_eq (A : Fin (n * 2) → Fin (n * 2) → R) (skew : ∀ u v, A u v = -A v u)
    (π : Equiv.Perm (Fin (n * 2))) :
    term A π = (((-1 : ℤ) ^ FocusR2Swap.crossCount
        ((fun v : Fin (n * 2) => v.val) ∘ eSlot π) : ℤ) : R) *
      ∏ x : FocusR2Swap.EdgeRep (mateFun π), A x.val (mateFun π x.val) := by
  unfold term
  rw [sign_gen, split_prod, Units.val_mul, Int.cast_mul, cross_prod, mul_assoc, ← prod_asym]
  congr 1
  rw [Units.coe_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact ori_mul A skew π i

theorem term_const (A : Fin (n * 2) → Fin (n * 2) → R) (skew : ∀ u v, A u v = -A v u)
    (π σ : Equiv.Perm (Fin (n * 2))) (h : mateFun π = mateFun σ) : term A π = term A σ := by
  rw [term_eq A skew π, term_eq A skew σ, crossCount_eq π σ h]
  congr 1
  rw [h]

end Terms

/-! ## 4. Fibres of the partner map all have the same size -/

theorem eSlot_mul (ρ π : Equiv.Perm (Fin (n * 2))) : eSlot (ρ * π) = (eSlot π).trans ρ := by
  ext x
  rfl

theorem mate_mul (ρ π : Equiv.Perm (Fin (n * 2))) :
    mateFun (ρ * π) = ρ ∘ mateFun π ∘ ρ.symm := by
  funext x
  simp [mateFun, eSlot_mul]

theorem mateM_mul (ρ π σ : Equiv.Perm (Fin (n * 2))) (h : mateM π = mateM σ) :
    mateM (ρ * π) = mateM (ρ * σ) := by
  apply Subtype.ext
  change mateFun (ρ * π) = mateFun (ρ * σ)
  rw [mate_mul, mate_mul]
  have e : mateFun π = mateFun σ := congrArg Subtype.val h
  rw [e]

theorem pm_ext (σ : Equiv.Perm (Fin (n * 2))) (f g : PerfectMatching n)
    (hf : ∀ i, f.val (endpoint σ i 0) = endpoint σ i 1)
    (hg : ∀ i, g.val (endpoint σ i 0) = endpoint σ i 1) : f = g := by
  apply Subtype.ext
  funext v
  obtain ⟨⟨i, b⟩, rfl⟩ := (eSlot σ).surjective v
  cases b
  · exact (hf i).trans (hg i).symm
  · show f.val (endpoint σ i 1) = g.val (endpoint σ i 1)
    have ff := f.property.1 (endpoint σ i 0)
    have gg := g.property.1 (endpoint σ i 0)
    rw [hf i] at ff
    rw [hg i] at gg
    exact ff.trans gg.symm

theorem mateM_endpoint (σ : Equiv.Perm (Fin (n * 2))) (i : Fin n) :
    (mateM σ).val (endpoint σ i 0) = endpoint σ i 1 :=
  mate_slot σ i false

theorem mateM_canonical (g : PerfectMatching n) : mateM (canonicalOfMatching g).val = g :=
  pm_ext (canonicalOfMatching g).val _ _ (mateM_endpoint _) (canonicalOfMatching_mate g)

theorem fiber_card [DecidableEq (PerfectMatching n)] (g g' : PerfectMatching n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (n * 2)) => mateM π = g)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (n * 2)) => mateM π = g')).card := by
  let r := (canonicalOfMatching g).val
  let r' := (canonicalOfMatching g').val
  let ρ := r' * r⁻¹
  apply Finset.card_bij (fun π _ => ρ * π)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [mateM_mul ρ π r (hπ.trans (mateM_canonical g).symm)]
    have : ρ * r = r' := by simp [ρ]
    rw [this]
    exact mateM_canonical g'
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro π' hπ'
    refine ⟨ρ⁻¹ * π', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
    rw [mateM_mul ρ⁻¹ π' r' (hπ'.trans (mateM_canonical g').symm)]
    have : ρ⁻¹ * r' = r := by simp [ρ, mul_assoc]
    rw [this]
    exact mateM_canonical g

/-! ## 5. The full sum is a positive multiple of the r6 Pfaffian -/

section Main

variable {R : Type*} [CommRing R]

noncomputable def fullSum (A : Fin (n * 2) → Fin (n * 2) → R) : R :=
  ∑ π : Equiv.Perm (Fin (n * 2)), term A π

theorem fullSum_eq (A : Fin (n * 2) → Fin (n * 2) → R) (skew : ∀ u v, A u v = -A v u) :
    ∃ N : ℕ, 0 < N ∧ fullSum A = N • matrixPfaffian A := by
  classical
  refine ⟨(Finset.univ.filter (fun π : Equiv.Perm (Fin (n * 2)) =>
    mateM π = mateM (1 : Equiv.Perm (Fin (n * 2))))).card, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨1, by simp⟩
  · unfold fullSum
    rw [← Finset.sum_fiberwise Finset.univ mateM (term A)]
    have inner (g : PerfectMatching n) :
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n * 2)) => mateM π = g), term A π) =
          (Finset.univ.filter (fun π : Equiv.Perm (Fin (n * 2)) =>
            mateM π = mateM (1 : Equiv.Perm (Fin (n * 2))))).card •
            term A (canonicalOfMatching g).val := by
      have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n * 2)) => mateM π = g),
          term A π = term A (canonicalOfMatching g).val := by
        intro π hπ
        apply term_const A skew
        have h1 : mateM π = g := (Finset.mem_filter.mp hπ).2
        exact congrArg Subtype.val (h1.trans (mateM_canonical g).symm)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, fiber_card g (mateM 1)]
    simp_rw [inner]
    rw [← Finset.smul_sum]
    congr 1
    unfold matrixPfaffian
    exact (canonicalPairingEquivMatching n).symm.sum_comp (fun σ => term A σ.val)

end Main

/-! ## 6. Transport to ChallengeCore and the `Hits` equivalence -/

theorem scaled_eq_full (A : Fin (2 * n) → Fin (2 * n) → ℤ[X]) :
    DISC005UChallengeCore.scaledPfaffian n A =
      fullSum (fun p q => A (finCongr (by omega : n * 2 = 2 * n) p)
        (finCongr (by omega : n * 2 = 2 * n) q)) := by
  unfold DISC005UChallengeCore.scaledPfaffian fullSum term
  refine Fintype.sum_equiv (Equiv.permCongr (finCongr (by omega : n * 2 = 2 * n)).symm) _ _
    (fun π => ?_)
  rw [Equiv.Perm.sign_permCongr]
  congr 1

/-- `Polynomial.coeff_add` (its module is absent from the local cache); same proof. -/
theorem coeff_add' {S : Type*} [Semiring S] (p q : S[X]) (d : ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by
  rcases p with ⟨⟩
  rcases q with ⟨⟩
  simp_rw [← ofFinsupp_add, coeff]
  exact Finsupp.add_apply _ _ _

theorem coeff_full_iff (A : Fin (n * 2) → Fin (n * 2) → ℤ[X]) (skew : ∀ u v, A u v = -A v u)
    (d : ℕ) : (fullSum A).coeff d ≠ 0 ↔ (matrixPfaffian A).coeff d ≠ 0 := by
  obtain ⟨N, pos, eq⟩ := fullSum_eq A skew
  have key : ∀ K : ℕ, (K • matrixPfaffian A).coeff d = K • (matrixPfaffian A).coeff d := by
    intro K
    induction K with
    | zero => simp
    | succ k ih => rw [succ_nsmul, coeff_add', ih, succ_nsmul]
  rw [eq, key, nsmul_eq_mul]
  constructor
  · intro h z
    exact h (by rw [z, mul_zero])
  · intro h z
    rcases mul_eq_zero.mp z with a | b
    · exact absurd a (by exact_mod_cast pos.ne')
    · exact h b

theorem vertexCast_finCongr {m : ℕ} (p : FocusR3MatrixBound.Position m) :
    DISC005UChallengeCore.vertexCast m (finCongr (by omega : 2 * m * 2 = 2 * (2 * m)) p) =
      FocusR3MatrixBound.positionCast m p := Fin.ext rfl

theorem matrix_eq {m : ℕ} (G R : Fin (4 * m) → Fin (4 * m) → Prop) [DecidableRel G]
    [DecidableRel R] (σ : Equiv.Perm (Fin (4 * m))) :
    (fun p q : FocusR3MatrixBound.Position m =>
      DISC005UChallengeCore.orderMatrix G R σ
        (DISC005UChallengeCore.vertexCast m (finCongr (by omega : 2 * m * 2 = 2 * (2 * m)) p))
        (DISC005UChallengeCore.vertexCast m (finCongr (by omega : 2 * m * 2 = 2 * (2 * m)) q))) =
      graphMatrix (fun i j : FocusR3MatrixBound.Position m =>
          G (FocusR3MatrixBound.chart σ i) (FocusR3MatrixBound.chart σ j))
        (fun i j => if R (FocusR3MatrixBound.chart σ i) (FocusR3MatrixBound.chart σ j)
          then (X : ℤ[X]) else 1) := by
  funext p q
  simp only [vertexCast_finCongr]
  have lt (a b : FocusR3MatrixBound.Position m) :
      FocusR3MatrixBound.positionCast m a < FocusR3MatrixBound.positionCast m b ↔ a < b :=
    Iff.rfl
  unfold DISC005UChallengeCore.orderMatrix DISC005UChallengeCore.weight graphMatrix upperWeight
  simp only [lt, FocusR3MatrixBound.chart, Equiv.trans_apply]
  by_cases h1 : p < q
  · simp only [if_pos h1]
    by_cases g : G (σ (FocusR3MatrixBound.positionCast m p)) (σ (FocusR3MatrixBound.positionCast m q))
    · by_cases r : R (σ (FocusR3MatrixBound.positionCast m p)) (σ (FocusR3MatrixBound.positionCast m q))
      · simp [g, r]
      · simp [g, r]
    · simp [g]
  · simp only [if_neg h1]
    by_cases h2 : q < p
    · simp only [if_pos h2]
      by_cases g : G (σ (FocusR3MatrixBound.positionCast m q)) (σ (FocusR3MatrixBound.positionCast m p))
      · by_cases r : R (σ (FocusR3MatrixBound.positionCast m q)) (σ (FocusR3MatrixBound.positionCast m p))
        · simp [g, r]
        · simp [g, r]
      · simp [g]
    · simp [h2]

theorem hits_iff {m : ℕ} (G R : Fin (4 * m) → Fin (4 * m) → Prop) [DecidableRel G]
    [DecidableRel R] (σ : Equiv.Perm (Fin (4 * m))) :
    DISC005UChallengeCore.Hits m G R σ ↔ FocusR3MatrixBound.orderedMatrixCoeff G R σ ≠ 0 := by
  unfold DISC005UChallengeCore.Hits FocusR3MatrixBound.orderedMatrixCoeff
  rw [scaled_eq_full, matrix_eq G R σ]
  exact coeff_full_iff _ (graphMatrix_skew _ _) m

#print axioms fullSum_eq
#print axioms hits_iff

end DISC005UPfaffian
