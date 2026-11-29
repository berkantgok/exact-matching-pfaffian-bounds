import FocusR3Count
import FocusR2Existence

namespace FocusR3Witness

open FocusR3Count FocusR2Isolation

def adj {m : ℕ} (s : Balanced m) (u v : Vertex m) : Prop := side s u ≠ side s v

def red {m : ℕ} (chosen : Finset (Vertex m)) (u v : Vertex m) : Prop :=
  u ∈ chosen ∨ v ∈ chosen

instance {m : ℕ} (s : Balanced m) : DecidableRel (adj s) := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

instance {m : ℕ} (s : Finset (Vertex m)) : DecidableRel (red s) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem adj_symm {m : ℕ} (s : Balanced m) : Symmetric (adj s) := fun _ _ h => Ne.symm h

theorem red_symm {m : ℕ} (s : Finset (Vertex m)) : Symmetric (red s) := fun _ _ h => h.symm

theorem exists_supported {m : ℕ} (s : Balanced m) :
    ∃ f : Matching (Vertex m), ∀ v, adj s v (f.val v) := by
  classical
  have card : s.val.card = s.valᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, s.property]
    omega
  let partner : (↑s.val : Type) ≃ (↑s.valᶜ : Type) := Finset.equivOfCardEq card
  let f (v : Vertex m) : Vertex m := if h : v ∈ s.val then (partner ⟨v, h⟩).val
    else (partner.symm ⟨v, Finset.mem_compl.mpr h⟩).val
  have in_side (v : Vertex m) : v ∈ s.val ↔ f v ∉ s.val := by
    by_cases h : v ∈ s.val
    · have opposite := Finset.mem_compl.mp (partner ⟨v, h⟩).property
      simp [f, h, opposite]
    · have same := (partner.symm ⟨v, Finset.mem_compl.mpr h⟩).property
      simp [f, h, same]
  have invol : Function.Involutive f := by
    intro v
    by_cases h : v ∈ s.val
    · have opposite := Finset.mem_compl.mp (partner ⟨v, h⟩).property
      simp only [f, dif_pos h, dif_neg opposite]
      exact congrArg Subtype.val (partner.symm_apply_apply ⟨v, h⟩)
    · have same := (partner.symm ⟨v, Finset.mem_compl.mpr h⟩).property
      simp only [f, dif_neg h, dif_pos same]
      exact congrArg Subtype.val (partner.apply_symm_apply ⟨v, Finset.mem_compl.mpr h⟩)
  have edge (v : Vertex m) : adj s v (f v) := by
    by_cases h : v ∈ s.val
    · have opp := (in_side v).mp h
      simp [adj, side, h, opp]
    · have opp : f v ∈ s.val := Classical.not_not.mp (mt (in_side v).mpr h)
      simp [adj, side, h, opp]
  exact ⟨⟨f, invol, fun v e => edge v (congrArg (side s) e.symm)⟩, edge⟩

/-- Every supported matching contains exactly one edge per selected vertex.
Its red edges are counted at their smaller label, as in r5. -/
theorem red_count {m : ℕ} (s : Balanced m) (chosen : Finset (Vertex m)) (sub : chosen ⊆ s.val)
    (f : Matching (Vertex m)) (support : ∀ v, adj s v (f.val v)) :
    (Finset.univ.filter fun v => v < f.val v ∧ red chosen v (f.val v)).card = chosen.card := by
  classical
  let low (v : Vertex m) := min v (f.val v)
  have opposite {v : Vertex m} (mem : v ∈ chosen) : f.val v ∉ chosen := by
    intro fm
    exact support v (by simp [side, sub mem, sub fm])
  have low_adj (v : Vertex m) : low v < f.val (low v) := by
    have distinct := f.property.2 v
    rcases lt_or_gt_of_ne (Ne.symm distinct) with h | h
    · simpa [low, min_eq_left h.le] using h
    · simpa [low, min_eq_right h.le, f.property.1 v] using h
  have image : (Finset.univ.filter fun v => v < f.val v ∧ red chosen v (f.val v)) = chosen.image low := by
    ext v
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h, ha | hb⟩
      · exact ⟨v, ha, min_eq_left h.le⟩
      · refine ⟨f.val v, hb, ?_⟩
        simp [low, f.property.1 v, min_eq_right h.le]
    · rintro ⟨u, mem, rfl⟩
      refine ⟨Finset.mem_univ _, low_adj u, ?_⟩
      by_cases h : u ≤ f.val u
      · exact Or.inl (by simpa [low, min_eq_left h] using mem)
      · exact Or.inr (by simpa [low, min_eq_right (le_of_not_ge h), f.property.1 u] using mem)
  rw [image]
  apply Finset.card_image_of_injOn
  intro u hu v hv eq
  change u ∈ chosen at hu
  change v ∈ chosen at hv
  by_cases h : u ≤ f.val u <;> by_cases g : v ≤ f.val v
  · simpa [low, min_eq_left h, min_eq_left g] using eq
  · have equal : u = f.val v := by simpa [low, min_eq_left h, min_eq_right (le_of_not_ge g)] using eq
    exact (opposite hv (equal ▸ hu)).elim
  · have equal : f.val u = v := by simpa [low, min_eq_right (le_of_not_ge h), min_eq_left g] using eq
    exact (opposite hu (equal.symm ▸ hv)).elim
  · apply f.property.1.injective
    simpa [low, min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge g)] using eq

theorem exists_colored_yes {m : ℕ} (s : Balanced m) :
    ∃ selected : Finset (Vertex m), selected ⊆ s.val ∧ selected.card = m ∧
      (FocusR2Existence.acceptedMatchings (adj s) (red selected) m).Nonempty := by
  obtain ⟨chosen, sub, card⟩ := Finset.exists_subset_card_eq (s := s.val) (n := m) (by rw [s.property]; omega)
  obtain ⟨f, support⟩ := exists_supported s
  refine ⟨chosen, sub, card, f, ?_⟩
  simp only [FocusR2Existence.acceptedMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨support, (red_count s chosen sub f support).trans card⟩

#print axioms exists_supported
#print axioms red_count
#print axioms exists_colored_yes

end FocusR3Witness
