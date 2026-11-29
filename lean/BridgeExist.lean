import BridgeEquiv

/-!
# Existence of a successful order for every YES instance, every `m`

The r2 theorem `FocusR2Existence.graph_yes_has_detecting_order` gives an injective
rank with nonzero signed matching sum. Steps: (i) the r6 matrix coefficient of an
order equals the r2 signed sum for the position rank of that order; (ii) the r2
sign depends only on the relative order of the rank; (iii) sorting by the r2 rank
gives an order. Consequence: the hypothesis `Universal` is satisfiable for every
`m`, so the main target is not vacuous.
-/

open Polynomial
open scoped BigOperators

namespace DISC005UExist

open FocusR2Matrix FocusR2Isolation DISC005UChallengeCore

/-! ## 1. Polynomial helpers -/

theorem coeff_sum' {ι : Type*} (s : Finset ι) (F : ι → ℤ[X]) (d : ℕ) :
    (∑ x ∈ s, F x).coeff d = ∑ x ∈ s, (F x).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DISC005UPfaffian.coeff_add', ih]

theorem coeff_intCast_mul_X_pow (z : ℤ) (k d : ℕ) :
    (((z : ℤ) : ℤ[X]) * X ^ k).coeff d = if k = d then z else 0 := by
  rw [← C_eq_intCast, C_mul_X_pow_eq_monomial, coeff_monomial]
  simp

theorem prod_ite_X {ι : Type*} [Fintype ι] (T : ι → Prop) [DecidablePred T] :
    ∏ i, (if T i then (X : ℤ[X]) else 1) = X ^ (Finset.univ.filter T).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-! ## 2. Counting red edges two ways -/

theorem count_vertex {V : Type*} [LinearOrder V] [Fintype V] (f : Matching V)
    (P : V → V → Prop) [DecidableRel P] (hP : ∀ u v, P u v → P v u) :
    (Finset.univ.filter fun v => P v (f.val v)).card =
      2 * (Finset.univ.filter fun v => v < f.val v ∧ P v (f.val v)).card := by
  have split := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun v => P v (f.val v)) (fun v => v < f.val v)
  rw [Finset.filter_filter, Finset.filter_filter] at split
  have second : (Finset.univ.filter fun v => P v (f.val v) ∧ ¬ v < f.val v).card =
      (Finset.univ.filter fun v => P v (f.val v) ∧ v < f.val v).card := by
    apply Finset.card_bij (fun v _ => f.val v)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [f.property.1 v]
      exact ⟨hP _ _ hv.1, lt_of_le_of_ne (le_of_not_gt hv.2) (f.property.2 v)⟩
    · intro a _ b _ h
      exact f.property.1.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨f.val w, ?_, f.property.1 w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [f.property.1 w]
      exact ⟨hP _ _ hw.1, not_lt_of_gt hw.2⟩
  have conj : (Finset.univ.filter fun v => P v (f.val v) ∧ v < f.val v) =
      (Finset.univ.filter fun v => v < f.val v ∧ P v (f.val v)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [conj] at split second
  omega

theorem count_position {n : ℕ} (π : Equiv.Perm (Fin (n * 2))) (g : PerfectMatching n)
    (hg : ∀ i, g.val (endpoint π i 0) = endpoint π i 1)
    (P : Fin (n * 2) → Fin (n * 2) → Prop) [DecidableRel P] (hP : ∀ u v, P u v → P v u) :
    (Finset.univ.filter fun p => P p (g.val p)).card =
      2 * (Finset.univ.filter fun i => P (endpoint π i 0) (endpoint π i 1)).card := by
  have hg1 (i : Fin n) : g.val (endpoint π i 1) = endpoint π i 0 := by
    rw [← hg i, g.property.1]
  have step1 : (Finset.univ.filter fun p => P p (g.val p)).card =
      (Finset.univ.filter fun x : Fin n × Bool =>
        P (DISC005UPfaffian.eSlot π x) (g.val (DISC005UPfaffian.eSlot π x))).card := by
    symm
    apply Finset.card_bij (fun x _ => DISC005UPfaffian.eSlot π x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro a _ b _ h
      exact (DISC005UPfaffian.eSlot π).injective h
    · intro p hp
      refine ⟨(DISC005UPfaffian.eSlot π).symm p, ?_, (DISC005UPfaffian.eSlot π).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hp ⊢
      exact hp
  have step2 : (Finset.univ.filter fun x : Fin n × Bool =>
        P (DISC005UPfaffian.eSlot π x) (g.val (DISC005UPfaffian.eSlot π x))) =
      (Finset.univ.filter fun i => P (endpoint π i 0) (endpoint π i 1)) ×ˢ
        (Finset.univ : Finset Bool) := by
    ext ⟨i, b⟩
    cases b
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
        DISC005UPfaffian.eSlot_false, hg]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
        DISC005UPfaffian.eSlot_true, hg1]
      exact ⟨hP _ _, hP _ _⟩
  rw [step1, step2, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-! ## 3. Relabelling positions to vertices -/

variable {n : ℕ} {V : Type*} [LinearOrder V] [Fintype V]

def transfer (c : Fin (n * 2) ≃ V) (g : PerfectMatching n) : Matching V :=
  ⟨c ∘ g.val ∘ c.symm, by
    constructor
    · intro x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [g.property.1, Equiv.apply_symm_apply]
    · intro x same
      apply g.property.2 (c.symm x)
      simpa using congrArg c.symm same⟩

def untransfer (c : Fin (n * 2) ≃ V) (f : Matching V) : PerfectMatching n :=
  ⟨c.symm ∘ f.val ∘ c, by
    constructor
    · intro x
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [f.property.1, Equiv.symm_apply_apply]
    · intro x same
      apply f.property.2 (c x)
      simpa using congrArg c same⟩

def transferEquiv (c : Fin (n * 2) ≃ V) : PerfectMatching n ≃ Matching V where
  toFun := transfer c
  invFun := untransfer c
  left_inv g := by
    apply Subtype.ext
    funext x
    simp [transfer, untransfer]
  right_inv f := by
    apply Subtype.ext
    funext x
    simp [transfer, untransfer]

omit [LinearOrder V] [Fintype V] in
theorem transferEquiv_apply (c : Fin (n * 2) ≃ V) (g : PerfectMatching n) :
    transferEquiv c g = transfer c g := rfl

open FocusLeanReferee (bit) in
theorem sign_transfer (c : Fin (n * 2) ≃ V) (g : PerfectMatching n) :
    sign (fun v => (c.symm v).val) (transfer c g) =
      sign (fun p : Fin (n * 2) => p.val) (show Matching (Fin (n * 2)) from g) := by
  have directed : FocusR3Alternation.directedCrossCount (transfer c g).val
      (fun v => (c.symm v).val) =
      FocusR3Alternation.directedCrossCount g.val (fun p : Fin (n * 2) => p.val) := by
    unfold FocusR3Alternation.directedCrossCount
    rw [← Equiv.sum_comp c]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Equiv.sum_comp c]
    apply Finset.sum_congr rfl
    intro v _
    simp [transfer]
  rw [FocusR3Alternation.directed_cross_count, FocusR3Alternation.directed_cross_count] at directed
  have equal := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) directed
  unfold sign FocusR2Swap.matchingSign FocusR2Swap.crossSign
  rw [equal]

open FocusLeanReferee (bit) in
theorem sign_congr {W : Type*} [LinearOrder W] [Fintype W] (r₁ r₂ : W → ℕ)
    (h : ∀ u v, r₁ u < r₁ v ↔ r₂ u < r₂ v) (f : Matching W) : sign r₁ f = sign r₂ f := by
  unfold sign FocusR2Swap.matchingSign FocusR2Swap.crossSign FocusR2Swap.crossCount
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij, Function.comp_apply]
    unfold FocusLeanReferee.bit
    exact if_congr (by simp only [Round2Pfaffian.crosses, h]) rfl rfl
  · simp only [if_neg hij]

/-! ## 4. The r6 matrix coefficient as an r2 signed sum -/

theorem coeff_formula {m : ℕ} (adj red : Fin (4 * m) → Fin (4 * m) → Prop) [DecidableRel adj]
    [DecidableRel red] (hs : ∀ u v, adj u v → adj v u) (hrs : ∀ u v, red u v → red v u)
    (σ : Equiv.Perm (Fin (4 * m))) :
    FocusR3MatrixBound.orderedMatrixCoeff adj red σ =
      coefficient id (FocusR2Existence.acceptedMatchings adj red m) (fun _ => 1)
        (fun v => ((FocusR3MatrixBound.chart σ).symm v).val) := by
  classical
  unfold FocusR3MatrixBound.orderedMatrixCoeff
  set c := FocusR3MatrixBound.chart σ with hc
  rw [matrixPfaffian_eq_involutionGraphPfaffian _ (fun _ _ h => hs _ _ h)]
  unfold involutionGraphPfaffian
  rw [coeff_sum']
  let k (g : PerfectMatching (2 * m)) : ℕ :=
    (Finset.univ.filter fun i => red (c (endpoint (canonicalOfMatching g).val i 0))
      (c (endpoint (canonicalOfMatching g).val i 1))).card
  have term (g : PerfectMatching (2 * m)) :
      (((∏ i, ∏ j, if i < j then crossingUnit (canonicalOfMatching g).val i j else 1 : ℤˣ) : ℤ)
          : ℤ[X]) *
        ∏ i, (fun i j => if red (c i) (c j) then (X : ℤ[X]) else 1)
          (endpoint (canonicalOfMatching g).val i 0) (endpoint (canonicalOfMatching g).val i 1) =
      ((sign (fun p : Fin (2 * m * 2) => p.val) (show Matching (Fin (2 * m * 2)) from g) : ℤ)
          : ℤ[X]) * X ^ k g := by
    rw [← sign_eq_crossings _ (canonicalOfMatching g).property.1,
      ← FocusR3Alternation.matching_sign_eq_matrix_sign g]
    congr 1
    exact prod_ite_X _
  simp only [term, coeff_intCast_mul_X_pow]
  rw [Finset.sum_filter]
  unfold coefficient FocusR2Existence.acceptedMatchings
  rw [Finset.sum_filter]
  have all_eq : @Finset.univ (Matching (Fin (4 * m))) (Fintype.ofFinite _) = Finset.univ :=
    congrArg (fun inst : Fintype (Matching (Fin (4 * m))) => @Finset.univ _ inst)
      (Subsingleton.elim _ _)
  rw [all_eq]
  refine Fintype.sum_equiv (M := ℤ) (transferEquiv c) _ _ (fun g => ?_)
  have hsupp : involutionSupported (fun i j : FocusR3MatrixBound.Position m => adj (c i) (c j)) g ↔
      ∀ v, adj v ((transfer c g).val v) := by
    constructor
    · intro h v
      simpa [transfer] using h (c.symm v)
    · intro h p
      simpa [transfer] using h (c p)
  have reindex : (Finset.univ.filter fun p => red (c p) (c (g.val p))).card =
      (Finset.univ.filter fun v => red v ((transfer c g).val v)).card := by
    apply Finset.card_bij (fun p _ => c p)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [transfer] using hp
    · intro a _ b _ h
      exact c.injective h
    · intro v hv
      refine ⟨c.symm v, ?_, c.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa [transfer] using hv
  have hpos : (Finset.univ.filter fun p => red (c p) (c (g.val p))).card =
      2 * (Finset.univ.filter fun i => red (c (endpoint (canonicalOfMatching g).val i 0))
        (c (endpoint (canonicalOfMatching g).val i 1))).card :=
    count_position (canonicalOfMatching g).val g (canonicalOfMatching_mate g)
      (fun p q => red (c p) (c q)) (fun _ _ h => hrs _ _ h)
  have hver := count_vertex (transfer c g) red hrs
  have hk : k g = (Finset.univ.filter fun v =>
      v < (transfer c g).val v ∧ red v ((transfer c g).val v)).card := by
    change (Finset.univ.filter fun i => red (c (endpoint (canonicalOfMatching g).val i 0))
      (c (endpoint (canonicalOfMatching g).val i 1))).card = _
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hpos.symm.trans (reindex.trans hver))
  simp only [transferEquiv_apply, hsupp, hk, ite_and, id, mul_one, sign_transfer]
  rfl

/-! ## 5. Sorting by the r2 rank -/

theorem exists_order_matrix {m : ℕ} (adj red : Fin (4 * m) → Fin (4 * m) → Prop)
    [DecidableRel adj] [DecidableRel red] (hs : ∀ u v, adj u v → adj v u)
    (hrs : ∀ u v, red u v → red v u) (f : Matching (Fin (4 * m)))
    (supported : ∀ v, adj v (f.val v))
    (exactRed : (Finset.univ.filter fun v => v < f.val v ∧ red v (f.val v)).card = m) :
    ∃ σ, FocusR3MatrixBound.orderedMatrixCoeff adj red σ ≠ 0 := by
  classical
  obtain ⟨rank, inj, nz⟩ :=
    FocusR2Existence.graph_yes_has_detecting_order adj red m f supported exactRed
  let below (v : Fin (4 * m)) := Finset.univ.filter fun u => rank u < rank v
  have below_lt (v : Fin (4 * m)) : (below v).card < 4 * m := by
    have hss : below v ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ _, lt_irrefl _⟩
    have := Finset.card_lt_card hss
    simpa using this
  let rk (v : Fin (4 * m)) : Fin (4 * m) := ⟨(below v).card, below_lt v⟩
  have rk_lt (u v : Fin (4 * m)) : (rk u).val < (rk v).val ↔ rank u < rank v := by
    constructor
    · intro h
      by_contra hn
      have sub : below v ⊆ below u := by
        intro w hw
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        omega
      have := Finset.card_le_card sub
      simp only [rk] at h
      omega
    · intro h
      have sub : below u ⊆ below v := by
        intro w hw
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        omega
      have strict : below u ⊂ below v := (Finset.ssubset_iff_of_subset sub).mpr
        ⟨u, by simp [below, h], by simp [below]⟩
      exact Finset.card_lt_card strict
  have rk_inj : Function.Injective rk := by
    intro u v e
    by_contra ne
    have rne : rank u ≠ rank v := fun h => ne (inj h)
    have ve : (rk u).val = (rk v).val := congrArg Fin.val e
    rcases lt_or_gt_of_ne rne with h | h
    · have := (rk_lt u v).mpr h
      omega
    · have := (rk_lt v u).mpr h
      omega
  let rkE : Fin (4 * m) ≃ Fin (4 * m) :=
    Equiv.ofBijective rk ((Fintype.bijective_iff_injective_and_card rk).mpr ⟨rk_inj, rfl⟩)
  refine ⟨rkE.symm, ?_⟩
  rw [coeff_formula adj red hs hrs]
  have pos (v : Fin (4 * m)) : ((FocusR3MatrixBound.chart rkE.symm).symm v).val = (rk v).val :=
    rfl
  intro zero
  apply nz
  rw [← zero]
  unfold coefficient
  apply Finset.sum_congr rfl
  intro g _
  rw [sign_congr rank (fun v => ((FocusR3MatrixBound.chart rkE.symm).symm v).val)
    (fun u v => by dsimp only; rw [pos, pos, rk_lt])]

/-! ## 6. ChallengeCore form and non-vacuity -/

theorem every_yes_has_hitting_order (m : ℕ) (G R : Fin (4 * m) → Fin (4 * m) → Prop)
    (hs : ∀ u v, G u v → G v u) (_hirr : ∀ u, ¬ G u u) (hrs : ∀ u v, R u v → R v u)
    (_hsub : ∀ u v, R u v → G u v) (yes : IsYes m G R) : ∃ σ, Hits m G R σ := by
  classical
  obtain ⟨f, hf⟩ := DISC005UEquiv.accepted_of_yes G R hs yes
  simp only [FocusR2Existence.acceptedMatchings, Finset.mem_filter, Finset.mem_univ,
    true_and] at hf
  obtain ⟨σ, h⟩ := exists_order_matrix G R hs hrs f hf.1 hf.2
  exact ⟨σ, (DISC005UPfaffian.hits_iff G R σ).mpr h⟩

theorem universal_exists (m : ℕ) :
    ∃ k, ∃ orders : Fin k → Equiv.Perm (Fin (4 * m)), Universal m k orders := by
  refine ⟨_, (Fintype.equivFin (Equiv.Perm (Fin (4 * m)))).symm, ?_⟩
  intro G R hs hirr hrs hsub yes
  obtain ⟨σ, h⟩ := every_yes_has_hitting_order m G R hs hirr hrs hsub yes
  exact ⟨Fintype.equivFin _ σ, by simpa using h⟩

#print axioms exists_order_matrix
#print axioms every_yes_has_hitting_order
#print axioms universal_exists

end DISC005UExist
