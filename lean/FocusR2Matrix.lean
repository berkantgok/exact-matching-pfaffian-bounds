import FocusInterblock
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign

open scoped BigOperators

namespace FocusR2Matrix

private def slotEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (n * 2) where
  toFun x := ⟨2 * x.1.val + x.2.val, by omega⟩
  invFun x := (⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv x := by
    apply Fin.ext
    dsimp
    omega

private theorem slot_lt {n : ℕ} (x y : Fin n × Fin 2) :
    slotEquiv n x < slotEquiv n y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  rcases x with ⟨⟨i, hi⟩, ⟨b, hb⟩⟩
  rcases y with ⟨⟨j, hj⟩, ⟨c, hc⟩⟩
  simp only [slotEquiv, Equiv.coe_fn_mk, Fin.lt_def, Fin.mk.injEq]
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

def endpoint {n : ℕ} (σ : Equiv.Perm (Fin (n * 2))) (i : Fin n) (b : Fin 2) :
    Fin (n * 2) := σ (slotEquiv n (i, b))

def crossingUnit {n : ℕ} (σ : Equiv.Perm (Fin (n * 2))) (i j : Fin n) : ℤˣ :=
  if Round2Pfaffian.crosses (endpoint σ i 0) (endpoint σ i 1)
      (endpoint σ j 0) (endpoint σ j 1) then -1 else 1

/-- The sign of a list of consecutive increasing endpoint pairs is the product
of the crossing signs, independent of which order the pairs occupy. -/
theorem sign_eq_crossings {n : ℕ} (σ : Equiv.Perm (Fin (n * 2)))
    (oriented : ∀ i, endpoint σ i 0 < endpoint σ i 1) :
    σ.sign = ∏ i, ∏ j, if i < j then crossingUnit σ i j else 1 := by
  rw [sign_eq_comparisons]
  let f (x y : Fin n × Fin 2) : ℤˣ :=
    if slotEquiv n x < slotEquiv n y then
      if σ (slotEquiv n x) < σ (slotEquiv n y) then 1 else -1 else 1
  have reindex :
      (∏ x : Fin (n * 2), ∏ y : Fin (n * 2),
        (if x < y then if σ x < σ y then (1 : ℤˣ) else -1 else 1)) =
      ∏ x : Fin n × Fin 2, ∏ y : Fin n × Fin 2, f x y := by
    rw [← (slotEquiv n).prod_comp]
    apply Finset.prod_congr rfl
    intro x _
    exact ((slotEquiv n).prod_comp _).symm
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
    unfold crossingUnit endpoint
    have neq (x y : Fin n × Fin 2) (h : x ≠ y) :
        (σ (slotEquiv n x)).val ≠ (σ (slotEquiv n y)).val :=
      fun e => h ((slotEquiv n).injective (σ.injective (Fin.ext e)))
    have across (b c : Fin 2) : (i,b) ≠ (j,c) :=
      fun e => hij.ne (congrArg Prod.fst e)
    have within (k : Fin n) : (k, (0 : Fin 2)) ≠ (k, 1) :=
      fun e => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd e)
    exact between_edges (neq _ _ (within i)) (neq _ _ (across 0 0))
      (neq _ _ (across 0 1)) (neq _ _ (across 1 0)) (neq _ _ (across 1 1))
      (neq _ _ (within j))
  · have hi : σ (slotEquiv n (i, 0)) < σ (slotEquiv n (i, 1)) := oriented i
    simp [hi, show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide]
  · simp [hji.not_gt, hji.ne.symm]

#print axioms sign_eq_crossings

/-- Each unoriented pairing is written with an increasing orientation on its
edges and its edges ordered by the lesser endpoints. -/
def CanonicalPairing (n : ℕ) :=
  {σ : Equiv.Perm (Fin (n * 2)) //
    (∀ i, endpoint σ i 0 < endpoint σ i 1) ∧ StrictMono (fun i => endpoint σ i 0)}

noncomputable instance (n : ℕ) : Fintype (CanonicalPairing n) := by
  classical
  unfold CanonicalPairing
  infer_instance

def PerfectMatching (n : ℕ) :=
  {f : Fin (n * 2) → Fin (n * 2) // Function.Involutive f ∧ ∀ v, f v ≠ v}

noncomputable instance (n : ℕ) : Fintype (PerfectMatching n) := by
  classical
  unfold PerfectMatching
  infer_instance

private theorem bit_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  have h := b.isLt
  have h' : b.val = 0 ∨ b.val = 1 := by omega
  exact h'.imp Fin.ext Fin.ext

private def representatives {n : ℕ} (f : PerfectMatching n) : Finset (Fin (n * 2)) :=
  Finset.univ.filter (fun v => v < f.val v)

private theorem rep_lt {n : ℕ} (f : PerfectMatching n) (x : representatives f) :
    x.val < f.val x.val := (Finset.mem_filter.mp x.property).2

private def repEndpoint {n : ℕ} (f : PerfectMatching n)
    (p : representatives f × Fin 2) : Fin (n * 2) :=
  if p.2 = 0 then p.1.val else f.val p.1.val

private theorem repEndpoint_bijective {n : ℕ} (f : PerfectMatching n) :
    Function.Bijective (repEndpoint f) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ eq
    rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl
    · have eq' : x.val = y.val := by simpa [repEndpoint] using eq
      rw [Subtype.ext eq']
    · have eq' : x.val = f.val y.val := by simpa [repEndpoint] using eq
      have h := rep_lt f x
      rw [eq', f.property.1 y.val] at h
      exact False.elim ((rep_lt f y).asymm h)
    · have eq' : f.val x.val = y.val := by simpa [repEndpoint] using eq
      have h := rep_lt f y
      rw [← eq', f.property.1 x.val] at h
      exact False.elim ((rep_lt f x).asymm h)
    · have eq' : f.val x.val = f.val y.val := by simpa [repEndpoint] using eq
      rw [Subtype.ext (f.property.1.injective eq')]
  · intro v
    rcases lt_or_gt_of_ne (Ne.symm (f.property.2 v)) with h | h
    · exact ⟨(⟨v, by simpa [representatives] using h⟩, 0), by simp [repEndpoint]⟩
    · have hr : f.val v < f.val (f.val v) := by rwa [f.property.1 v]
      exact ⟨(⟨f.val v, by simpa [representatives] using hr⟩, 1),
        by simp [repEndpoint, f.property.1 v]⟩

private noncomputable def repEndpointEquiv {n : ℕ} (f : PerfectMatching n) :=
  Equiv.ofBijective (repEndpoint f) (repEndpoint_bijective f)

private theorem representatives_card {n : ℕ} (f : PerfectMatching n) :
    (representatives f).card = n := by
  have h := Fintype.card_congr (repEndpointEquiv f)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h
  omega

/-- Sort the lesser endpoints and append their partners to obtain the
canonical endpoint permutation. -/
noncomputable def canonicalOfMatching {n : ℕ} (f : PerfectMatching n) : CanonicalPairing n := by
  let order := (representatives f).orderIsoOfFin (representatives_card f)
  let p : Fin n × Fin 2 ≃ Fin (n * 2) :=
    (Equiv.prodCongr order.toEquiv (Equiv.refl _)).trans (repEndpointEquiv f)
  let σ := (slotEquiv n).symm.trans p
  have he (i : Fin n) (b : Fin 2) : endpoint σ i b = repEndpoint f (order i, b) := by
    simp [endpoint, σ, p, repEndpointEquiv]
  refine ⟨σ, ?_, ?_⟩
  · intro i
    rw [he, he]
    simpa [repEndpoint] using rep_lt f (order i)
  · intro i j h
    change endpoint σ i 0 < endpoint σ j 0
    rw [he, he]
    exact order.strictMono h

theorem canonicalOfMatching_mate {n : ℕ} (f : PerfectMatching n) (i : Fin n) :
    f.val (endpoint (canonicalOfMatching f).val i 0) = endpoint (canonicalOfMatching f).val i 1 := by
  simp [canonicalOfMatching, endpoint, repEndpointEquiv, repEndpoint]

private def flipBit (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

private theorem flipBit_inv (b : Fin 2) : flipBit (flipBit b) = b := by
  rcases bit_cases b with rfl | rfl <;> decide

private theorem flipBit_ne (b : Fin 2) : flipBit b ≠ b := by
  rcases bit_cases b with rfl | rfl <;> decide

/-- Decode the partner function by flipping the second coordinate in the
pair-slot chart. -/
noncomputable def matchingOfCanonical {n : ℕ} (σ : CanonicalPairing n) : PerfectMatching n := by
  let e := (slotEquiv n).trans σ.val
  let chart x := e.symm x
  let turn (x : Fin n × Fin 2) := (x.1, flipBit x.2)
  let f x := e (turn (chart x))
  refine ⟨f, ?_, ?_⟩
  · intro x
    simp [f, chart, turn, flipBit_inv]
  · intro x h
    have hg : e (turn (chart x)) = e (chart x) := by simpa [f, chart] using h
    exact flipBit_ne (chart x).2 (congrArg Prod.snd (e.injective hg))

theorem matchingOfCanonical_mate {n : ℕ} (σ : CanonicalPairing n) (i : Fin n) :
    (matchingOfCanonical σ).val (endpoint σ.val i 0) = endpoint σ.val i 1 := by
  simp [matchingOfCanonical, endpoint, flipBit]

private theorem endpoint_surjective {n : ℕ} (σ : Equiv.Perm (Fin (n * 2))) :
    Function.Surjective (fun x : Fin n × Fin 2 => endpoint σ x.1 x.2) :=
  ((slotEquiv n).trans σ).surjective

private theorem matching_eq_of_mates {n : ℕ} (σ : CanonicalPairing n)
    (f g : PerfectMatching n)
    (hf : ∀ i, f.val (endpoint σ.val i 0) = endpoint σ.val i 1)
    (hg : ∀ i, g.val (endpoint σ.val i 0) = endpoint σ.val i 1) : f = g := by
  apply Subtype.ext
  funext v
  obtain ⟨⟨i,b⟩, rfl⟩ := endpoint_surjective σ.val v
  rcases bit_cases b with rfl | rfl
  · exact (hf i).trans (hg i).symm
  · have ff := f.property.1 (endpoint σ.val i 0)
    have gg := g.property.1 (endpoint σ.val i 0)
    rw [hf i] at ff
    rw [hg i] at gg
    exact ff.trans gg.symm

private theorem canonical_left {n : ℕ} (f : PerfectMatching n) :
    (fun i => endpoint (canonicalOfMatching f).val i 0) =
      (representatives f).orderEmbOfFin (representatives_card f) := by
  funext i
  simp [canonicalOfMatching, endpoint, repEndpointEquiv, repEndpoint,
    Finset.coe_orderIsoOfFin_apply]

theorem matchingOfCanonical_canonicalOfMatching {n : ℕ} (f : PerfectMatching n) :
    matchingOfCanonical (canonicalOfMatching f) = f :=
  matching_eq_of_mates (canonicalOfMatching f) _ _
    (matchingOfCanonical_mate _) (canonicalOfMatching_mate _)

theorem canonicalOfMatching_matchingOfCanonical {n : ℕ} (σ : CanonicalPairing n) :
    canonicalOfMatching (matchingOfCanonical σ) = σ := by
  let f := matchingOfCanonical σ
  have hmem (i : Fin n) : endpoint σ.val i 0 ∈ representatives f := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show f.val (endpoint σ.val i 0) = endpoint σ.val i 1 from matchingOfCanonical_mate σ i]
    exact σ.property.1 i
  have eleft : ∀ i, endpoint (canonicalOfMatching f).val i 0 = endpoint σ.val i 0 :=
    congrFun ((canonical_left f).trans (Finset.orderEmbOfFin_unique
      (representatives_card f) hmem σ.property.2).symm)
  have eright (i : Fin n) : endpoint (canonicalOfMatching f).val i 1 = endpoint σ.val i 1 := by
    rw [← canonicalOfMatching_mate, eleft i]
    exact matchingOfCanonical_mate σ i
  apply Subtype.ext
  ext v
  obtain ⟨⟨i,b⟩, rfl⟩ := (slotEquiv n).surjective v
  rcases bit_cases b with rfl | rfl
  · exact congrArg Fin.val (eleft i)
  · exact congrArg Fin.val (eright i)

noncomputable def canonicalPairingEquivMatching (n : ℕ) :
    CanonicalPairing n ≃ PerfectMatching n where
  toFun := matchingOfCanonical
  invFun := canonicalOfMatching
  left_inv := canonicalOfMatching_matchingOfCanonical
  right_inv := matchingOfCanonical_canonicalOfMatching

#print axioms canonicalPairingEquivMatching

/-- The division-free permutation definition of the Pfaffian. -/
noncomputable def matrixPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin (n * 2) → Fin (n * 2) → R) : R :=
  ∑ σ : CanonicalPairing n, (((σ.val.sign : ℤˣ) : ℤ) : R) *
    ∏ i, A (endpoint σ.val i 0) (endpoint σ.val i 1)

def upperWeight {V R : Type*} (adj : V → V → Prop) [DecidableRel adj] [Zero R]
    (w : V → V → R) (u v : V) : R :=
  if adj u v then w u v else 0

/-- The matrix in the order of the labels, with the absent edges zero. -/
def graphMatrix {V R : Type*} [LinearOrder V] [CommRing R]
    (adj : V → V → Prop) [DecidableRel adj] (w : V → V → R) (u v : V) : R :=
  if u < v then upperWeight adj w u v
  else if v < u then -upperWeight adj w v u else 0

theorem graphMatrix_skew {V R : Type*} [LinearOrder V] [CommRing R]
    (adj : V → V → Prop) [DecidableRel adj] (w : V → V → R) (u v : V) :
    graphMatrix adj w u v = -graphMatrix adj w v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [graphMatrix, h, not_lt_of_gt h]
  · simp [graphMatrix]
  · simp [graphMatrix, h, not_lt_of_gt h]

def supported {n : ℕ} (adj : Fin (n * 2) → Fin (n * 2) → Prop)
    (σ : CanonicalPairing n) : Prop :=
  ∀ i, adj (endpoint σ.val i 0) (endpoint σ.val i 1)

/-- The graph matching expansion: one term per supported canonical pairing
with the crossing sign and the product of edge weights. -/
noncomputable def graphPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (adj : Fin (n * 2) → Fin (n * 2) → Prop) [DecidableRel adj]
    (w : Fin (n * 2) → Fin (n * 2) → R) : R := by
  classical
  exact ∑ σ ∈ Finset.univ.filter (supported adj),
    (((∏ i, ∏ j, if i < j then crossingUnit σ.val i j else 1 : ℤˣ) : ℤ) : R) *
      ∏ i, w (endpoint σ.val i 0) (endpoint σ.val i 1)

/-- Zero entries remove unsupported pairings, and the remaining permutation
signs are precisely the products of the chord crossing signs. -/
theorem matrixPfaffian_eq_graphPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (adj : Fin (n * 2) → Fin (n * 2) → Prop) [DecidableRel adj]
    (w : Fin (n * 2) → Fin (n * 2) → R) :
    matrixPfaffian (graphMatrix adj w) = graphPfaffian adj w := by
  classical
  unfold matrixPfaffian graphPfaffian
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  rw [sign_eq_crossings σ.val σ.property.1]
  by_cases h : supported adj σ
  · rw [if_pos h]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [graphMatrix, σ.property.1 i, upperWeight, h i]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have ez : graphMatrix adj w (endpoint σ.val i 0) (endpoint σ.val i 1) = 0 := by
      simp [graphMatrix, σ.property.1 i, upperWeight, hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ez, mul_zero]

def involutionSupported {n : ℕ} (adj : Fin (n * 2) → Fin (n * 2) → Prop)
    (f : PerfectMatching n) : Prop :=
  ∀ v, adj v (f.val v)

theorem supported_iff_involutionSupported {n : ℕ}
    {adj : Fin (n * 2) → Fin (n * 2) → Prop} (symm : Symmetric adj)
    (σ : CanonicalPairing n) :
    supported adj σ ↔ involutionSupported adj (matchingOfCanonical σ) := by
  let f := matchingOfCanonical σ
  have mate (i : Fin n) : f.val (endpoint σ.val i 0) = endpoint σ.val i 1 :=
    matchingOfCanonical_mate σ i
  constructor
  · intro h v
    obtain ⟨⟨i,b⟩, rfl⟩ := endpoint_surjective σ.val v
    rcases bit_cases b with rfl | rfl
    · change adj (endpoint σ.val i 0) (f.val (endpoint σ.val i 0))
      rw [mate i]
      exact h i
    · have hflip := f.property.1 (endpoint σ.val i 0)
      rw [mate i] at hflip
      change adj (endpoint σ.val i 1) (f.val (endpoint σ.val i 1))
      rw [hflip]
      exact symm (h i)
  · intro h i
    have hadj : adj (endpoint σ.val i 0) (f.val (endpoint σ.val i 0)) :=
      h (endpoint σ.val i 0)
    rwa [mate i] at hadj

/-- A graph sum indexed by fixed-point-free partner involutions, with each
matching's sign taken over pairs of chords in its sorted endpoint chart. -/
noncomputable def involutionGraphPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (adj : Fin (n * 2) → Fin (n * 2) → Prop) (w : Fin (n * 2) → Fin (n * 2) → R) : R := by
  classical
  exact ∑ f ∈ Finset.univ.filter (involutionSupported adj),
    let σ := (canonicalOfMatching f).val
    (((∏ i, ∏ j, if i < j then crossingUnit σ i j else 1 : ℤˣ) : ℤ) : R) *
      ∏ i, w (endpoint σ i 0) (endpoint σ i 1)

theorem matrixPfaffian_eq_involutionGraphPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (adj : Fin (n * 2) → Fin (n * 2) → Prop) [DecidableRel adj] (symm : Symmetric adj)
    (w : Fin (n * 2) → Fin (n * 2) → R) :
    matrixPfaffian (graphMatrix adj w) = involutionGraphPfaffian adj w := by
  classical
  rw [matrixPfaffian_eq_graphPfaffian]
  unfold graphPfaffian involutionGraphPfaffian
  simp only [Finset.sum_filter]
  rw [← (canonicalPairingEquivMatching n).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  change (if supported adj σ then _ else _) =
    (if involutionSupported adj (matchingOfCanonical σ) then _ else _)
  have hc : canonicalOfMatching ((canonicalPairingEquivMatching n) σ) = σ :=
    canonicalOfMatching_matchingOfCanonical σ
  simp only [hc, ← supported_iff_involutionSupported symm σ]

/-- Every alternating matrix, including one in characteristic two, is the
skew completion of its upper entries on the complete relation. -/
theorem alternatingMatrix_eq_graphMatrix {V R : Type*} [LinearOrder V] [CommRing R]
    (A : V → V → R) (skew : ∀ u v, A u v = -A v u) (diag : ∀ u, A u u = 0) :
    A = graphMatrix (fun _ _ => True) A := by
  funext u v
  rcases lt_trichotomy u v with h | rfl | h
  · simp [graphMatrix, upperWeight, h]
  · simp [graphMatrix, diag]
  · simp [graphMatrix, upperWeight, h, not_lt_of_gt h, skew u v]

theorem alternatingMatrixPfaffian_eq_involutionGraphPfaffian {n : ℕ} {R : Type*}
    [CommRing R] (A : Fin (n * 2) → Fin (n * 2) → R)
    (skew : ∀ u v, A u v = -A v u) (diag : ∀ u, A u u = 0) :
    matrixPfaffian A = involutionGraphPfaffian (fun _ _ => True) A := by
  conv_lhs => rw [alternatingMatrix_eq_graphMatrix A skew diag]
  exact matrixPfaffian_eq_involutionGraphPfaffian _ (fun _ _ _ => trivial) A

#print axioms graphMatrix_skew
#print axioms matrixPfaffian_eq_graphPfaffian
#print axioms matrixPfaffian_eq_involutionGraphPfaffian
#print axioms alternatingMatrixPfaffian_eq_involutionGraphPfaffian

end FocusR2Matrix
