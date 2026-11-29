import FocusR3Count

open FocusR3Count

namespace Disc005uPlusTwo

def complement {m : ℕ} (b : Balanced m) : Balanced m :=
  ⟨b.valᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, b.property]
    omega⟩

@[simp] theorem complement_complement {m : ℕ} (b : Balanced m) :
    complement (complement b) = b := by
  apply Subtype.ext
  simp [complement]

abbrev Cut {m : ℕ} (v : Vertex m) := {b : Balanced m // v ∈ b.val}

noncomputable def halvesEquiv {m : ℕ} (v : Vertex m) :
    Balanced m ≃ Cut v × Bool := by
  classical
  exact {
    toFun := fun b => if h : v ∈ b.val then (⟨b, h⟩, true)
      else (⟨complement b, by simpa [complement] using h⟩, false)
    invFun := fun b => if b.2 then b.1.val else complement b.1.val
    left_inv := by
      intro b
      by_cases h : v ∈ b.val <;> simp [h]
    right_inv := by
      rintro ⟨⟨b, h⟩, p⟩
      cases p <;> simp [h, complement]
  }

theorem cut_card_doubled {m : ℕ} (v : Vertex m) :
    2 * Fintype.card (Cut v) = (4*m).choose (2*m) := by
  classical
  have h := Fintype.card_congr (halvesEquiv v)
  rw [balanced_card, Fintype.card_prod, Fintype.card_bool] at h
  omega

#print axioms cut_card_doubled
end Disc005uPlusTwo
