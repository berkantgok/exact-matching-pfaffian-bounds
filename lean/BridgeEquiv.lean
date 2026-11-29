import BridgePfaffian

/-!
# ChallengeCore `Universal` ⇔ r6 `UniversalMatrix`

For the same list of orders, the ChallengeCore universality hypothesis and the
r6 hypothesis are equivalent. Hence the trusted ChallengeCore target and the r6
theorem `matrix_universal_lower_bound_doubled` are interderivable. The r6 theorem
also gives a second, independent proof of the ChallengeCore target.
-/

open Polynomial
open scoped BigOperators

namespace DISC005UEquiv

open DISC005UChallengeCore FocusR2Matrix

variable {m : ℕ}

/-- A partner involution with exactly `m` red edges gives a ChallengeCore YES instance. -/
theorem yes_of_matching (G red : Fin (4 * m) → Fin (4 * m) → Prop) [DecidableRel red]
    (f : FocusR2Isolation.Matching (Fin (4 * m))) (support : ∀ v, G v (f.val v))
    (count : (Finset.univ.filter fun v => v < f.val v ∧ red v (f.val v)).card = m) :
    IsYes m G (fun u v => red u v ∧ G u v) := by
  classical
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
  · have inj : Function.Injective (fun v : Fin (4 * m) => (v, f.val v)) :=
      fun a b h => congrArg Prod.fst h
    refine Eq.trans ?_ ((Finset.card_image_of_injective _ inj).trans count)
    congr 1
    ext e
    simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hr, _⟩
      exact ⟨v, ⟨hv, hr⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hr, support v⟩

/-- A ChallengeCore YES instance gives an accepted partner involution. -/
theorem accepted_of_yes (G R : Fin (4 * m) → Fin (4 * m) → Prop) [DecidableRel R]
    (hs : ∀ u v, G u v → G v u) (yes : IsYes m G R) :
    (FocusR2Existence.acceptedMatchings G R m).Nonempty := by
  classical
  obtain ⟨M, ⟨edges, cover⟩, count⟩ := yes
  choose e he using fun w => (cover w).exists
  have uniq (w : Fin (4 * m)) (x : Fin (4 * m) × Fin (4 * m)) (hx : x ∈ M)
      (hw : x.1 = w ∨ x.2 = w) : x = e w := (cover w).unique ⟨hx, hw⟩ (he w)
  let f : Fin (4 * m) → Fin (4 * m) := fun w => if (e w).1 = w then (e w).2 else (e w).1
  have at1 (x : Fin (4 * m) × Fin (4 * m)) (hx : x ∈ M) : f x.1 = x.2 := by
    have h := uniq x.1 x hx (Or.inl rfl)
    have : (e x.1).1 = x.1 := by rw [← h]
    simp only [f, if_pos this, ← h]
  have at2 (x : Fin (4 * m) × Fin (4 * m)) (hx : x ∈ M) : f x.2 = x.1 := by
    have h := uniq x.2 x hx (Or.inr rfl)
    have ne : (e x.2).1 ≠ x.2 := by rw [← h]; exact (edges x hx).1.ne
    simp only [f, if_neg ne, ← h]
  have cases (w : Fin (4 * m)) :
      ((e w).1 = w ∧ f w = (e w).2) ∨ ((e w).2 = w ∧ (e w).1 ≠ w ∧ f w = (e w).1) := by
    rcases (he w).2 with h | h
    · exact Or.inl ⟨h, by simp only [f, if_pos h]⟩
    · have lt := (edges _ (he w).1).1
      rw [h] at lt
      exact Or.inr ⟨h, lt.ne, by simp only [f, if_neg lt.ne]⟩
  have inv : Function.Involutive f := by
    intro w
    rcases cases w with ⟨h, fw⟩ | ⟨h, _, fw⟩
    · rw [fw, at2 (e w) (he w).1, h]
    · rw [fw, at1 (e w) (he w).1, h]
  have fpf (w : Fin (4 * m)) : f w ≠ w := by
    rcases cases w with ⟨h, fw⟩ | ⟨_, ne, fw⟩
    · have lt := (edges _ (he w).1).1
      rw [h] at lt
      rw [fw]
      exact lt.ne'
    · rw [fw]
      exact ne
  have supp (w : Fin (4 * m)) : G w (f w) := by
    have g := (edges _ (he w).1).2
    rcases cases w with ⟨h, fw⟩ | ⟨h, _, fw⟩
    · rw [h] at g
      rw [fw]
      exact g
    · rw [h] at g
      rw [fw]
      exact hs _ _ g
  refine ⟨⟨f, inv, fpf⟩, ?_⟩
  simp only [FocusR2Existence.acceptedMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨supp, Eq.trans ?_ count⟩
  refine Finset.card_bij (fun v _ => (v, f v)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨lt, red⟩ := hv
    dsimp only
    simp only [Finset.mem_filter]
    refine ⟨?_, red⟩
    rcases cases v with ⟨h, fw⟩ | ⟨h, _, fw⟩
    · have : (v, f v) = e v := Prod.ext h.symm fw
      rw [this]
      exact (he v).1
    · have lt' := (edges _ (he v).1).1
      rw [h, ← fw] at lt'
      exact absurd (lt.trans lt') (lt_irrefl _)
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨xm, red⟩ := hx
    have fx := at1 x xm
    have mem : x.1 ∈ Finset.univ.filter (fun v => v < f v ∧ R v (f v)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [fx]
      exact ⟨(edges x xm).1, red⟩
    exact ⟨x.1, mem, Prod.ext rfl fx⟩

theorem graphMatrix_congr {V : Type*} [LinearOrder V] (adj : V → V → Prop) [DecidableRel adj]
    (w₁ w₂ : V → V → ℤ[X]) (h : ∀ u v, adj u v → w₁ u v = w₂ u v) :
    graphMatrix adj w₁ = graphMatrix adj w₂ := by
  funext u v
  unfold graphMatrix upperWeight
  by_cases a : adj u v <;> by_cases b : adj v u <;> simp [a, b, h]

theorem coeff_red_and (adj red : Fin (4 * m) → Fin (4 * m) → Prop) [DecidableRel adj]
    [DecidableRel red] (order : Equiv.Perm (Fin (4 * m))) :
    FocusR3MatrixBound.orderedMatrixCoeff adj (fun u v => red u v ∧ adj u v) order =
      FocusR3MatrixBound.orderedMatrixCoeff adj red order := by
  unfold FocusR3MatrixBound.orderedMatrixCoeff
  have e := graphMatrix_congr
    (fun i j : FocusR3MatrixBound.Position m =>
      adj (FocusR3MatrixBound.chart order i) (FocusR3MatrixBound.chart order j))
    (fun i j => if red (FocusR3MatrixBound.chart order i) (FocusR3MatrixBound.chart order j) ∧
        adj (FocusR3MatrixBound.chart order i) (FocusR3MatrixBound.chart order j)
      then (X : ℤ[X]) else 1)
    (fun i j => if red (FocusR3MatrixBound.chart order i) (FocusR3MatrixBound.chart order j)
      then (X : ℤ[X]) else 1)
    (fun u v h => by simp [h])
  rw [e]

theorem universal_iff {k : ℕ} (orders : Fin k → Equiv.Perm (Fin (4 * m))) :
    Universal m k orders ↔ FocusR3MatrixBound.UniversalMatrix orders := by
  constructor
  · intro hU adj red _ _ hs hirr hrs ⟨f, hf⟩
    simp only [FocusR2Existence.acceptedMatchings, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf
    obtain ⟨i, hit⟩ := hU adj (fun u v => red u v ∧ adj u v) (fun _ _ h => hs h) hirr
      (fun _ _ h => ⟨hrs h.1, hs h.2⟩) (fun _ _ h => h.2)
      (yes_of_matching adj red f hf.1 hf.2)
    refine ⟨i, ?_⟩
    rw [← coeff_red_and adj red (orders i)]
    exact (DISC005UPfaffian.hits_iff _ _ _).mp hit
  · intro hM G R hs hirr hrs _ yes
    classical
    obtain ⟨i, hc⟩ := hM G R (fun x y h => hs x y h) hirr (fun x y h => hrs x y h)
      (accepted_of_yes G R hs yes)
    exact ⟨i, (DISC005UPfaffian.hits_iff G R (orders i)).mpr hc⟩

/-- Second Solution route: the trusted target from the frozen r6 theorem. -/
theorem lower_bound_via_r6 (m k : ℕ) (orders : Fin k → Equiv.Perm (Fin (4 * m)))
    (universal : Universal m k orders) : (4 * m).choose (2 * m) ≤ 2 * k :=
  FocusR3MatrixBound.matrix_universal_lower_bound_doubled orders ((universal_iff orders).mp universal)

/-- Conversely the r6 theorem follows from the ChallengeCore target (BridgeCore proof). -/
theorem r6_via_challenge {k : ℕ} (orders : Fin k → Equiv.Perm (Fin (4 * m)))
    (covers : FocusR3MatrixBound.UniversalMatrix orders) : (4 * m).choose (2 * m) ≤ 2 * k :=
  DISC005UBridge.universal_lower_bound_doubled m k orders ((universal_iff orders).mpr covers)

example : DISC005UChallengeCore.LowerBoundTarget := @lower_bound_via_r6

#print axioms universal_iff
#print axioms lower_bound_via_r6
#print axioms r6_via_challenge

end DISC005UEquiv
