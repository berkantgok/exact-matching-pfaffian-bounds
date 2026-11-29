import FocusR3LowerBound
import FocusR3Factors

open scoped BigOperators
open Polynomial

namespace FocusR3MatrixBound

open FocusR3Count FocusR3Witness FocusR2Matrix

abbrev Position (m : ℕ) := Fin ((2*m)*2)

def positionCast (m : ℕ) : Position m ≃ Vertex m := finCongr (by omega)

def chart {m : ℕ} (order : Equiv.Perm (Vertex m)) : Position m ≃ Vertex m :=
  (positionCast m).trans order

/-- The actual position-indexed skew matrix with upper triangular weights
zero (absent), X (red), and one (blue). -/
noncomputable def orderedMatrixCoeff {m : ℕ} (adj red : Vertex m → Vertex m → Prop)
    [DecidableRel adj] [DecidableRel red] (order : Equiv.Perm (Vertex m)) : ℤ :=
  (matrixPfaffian (n := 2*m) (graphMatrix
      (fun i j : Position m => adj (chart order i) (chart order j))
      (fun i j : Position m => if red (chart order i) (chart order j) then X else 1 :
        Position m → Position m → ℤ[X]))).coeff m

def UniversalMatrix {m k : ℕ} (orders : Fin k → Equiv.Perm (Vertex m)) : Prop :=
  ∀ (adj red : Vertex m → Vertex m → Prop) [DecidableRel adj] [DecidableRel red],
    Symmetric adj → (∀ v, ¬ adj v v) → Symmetric red →
      (FocusR2Existence.acceptedMatchings adj red m).Nonempty →
        ∃ i, orderedMatrixCoeff adj red (orders i) ≠ 0

theorem witness_matrix_coeff {m : ℕ} (s : Balanced m) (chosen : Finset (Vertex m))
    (sub : chosen ⊆ s.val) (size : chosen.card = m) (order : Equiv.Perm (Vertex m)) :
    orderedMatrixCoeff (adj s) (red chosen) order =
      FocusR3Alternation.bipartiteExpansion (fun p : Position m => p.val) (side s ∘ chart order) := by
  classical
  let c := chart order
  let selected : Finset (Position m) := chosen.map c.symm.toEmbedding
  have membership (p : Position m) : p ∈ selected ↔ c p ∈ chosen := by
    simp [selected]
  have selectedSize : selected.card = m := (Finset.card_map _).trans size
  have factor (f : PerfectMatching (2*m)) (support : ∀ v, side s (c v) ≠ side s (c (f.val v))) :
      (∏ i, FocusR3Factors.edgeWeight selected (endpoint (canonicalOfMatching f).val i 0)
        (endpoint (canonicalOfMatching f).val i 1)) = (X : ℤ[X])^m := by
    have no_double : ∀ v ∈ selected, f.val v ∉ selected := by
      intro v mem both
      have first := sub ((membership v).mp mem)
      have second := sub ((membership (f.val v)).mp both)
      exact support v (by simp [side, first, second])
    exact (FocusR3Factors.product_eq_X_pow f selected no_double).trans
      (congrArg (fun n : ℕ => (X : ℤ[X]) ^ n) selectedSize)
  have same (i j : Position m) :
      (if red chosen (c i) (c j) then (X : ℤ[X]) else 1) = FocusR3Factors.edgeWeight selected i j := by
    simp [red, FocusR3Factors.edgeWeight, membership]
  unfold orderedMatrixCoeff
  change (matrixPfaffian (n := 2*m) (graphMatrix
    (fun i j => side s (c i) ≠ side s (c j))
    (fun i j => if red chosen (c i) (c j) then (X : ℤ[X]) else 1))).coeff m = _
  simp_rw [same]
  change (matrixPfaffian (n := 2*m) (graphMatrix
    (fun i j => (side s ∘ c) i ≠ (side s ∘ c) j)
    (FocusR3Factors.edgeWeight selected))).coeff m =
      FocusR3Alternation.bipartiteExpansion (fun p : Position m => p.val) (side s ∘ c)
  rw [FocusR3Alternation.matrixPfaffian_bipartite (side s ∘ c) (FocusR3Factors.edgeWeight selected) _ factor,
    ← C_eq_intCast, C_mul_X_pow_eq_monomial, coeff_monomial_same]
  simp

theorem matrix_universal_lower_bound {m k : ℕ} (positive : 0 < m)
    (orders : Fin k → Equiv.Perm (Vertex m)) (covers : UniversalMatrix orders) :
    (4*m).choose (2*m) / 2 ≤ k := by
  apply alternating_cover_lower positive orders
  intro s
  obtain ⟨chosen, sub, size, yes⟩ := exists_colored_yes s
  obtain ⟨i, hits⟩ := covers (adj s) (red chosen) (adj_symm s) (fun _ h => h rfl)
    (red_symm chosen) yes
  rw [witness_matrix_coeff s chosen sub size] at hits
  refine ⟨i, ?_⟩
  intro a b consecutive
  have decision := FocusR3Alternation.alternate_of_bipartite_nonzero _ hits
    ((positionCast m).symm a) ((positionCast m).symm b)
  have position : ((positionCast m).symm b).val = ((positionCast m).symm a).val + 1 := consecutive.symm
  simpa [chart] using decision position

/-- The same bound without integer division, including at m=0. -/
theorem matrix_universal_lower_bound_doubled {m k : ℕ}
    (orders : Fin k → Equiv.Perm (Vertex m)) (covers : UniversalMatrix orders) :
    (4*m).choose (2*m) ≤ 2*k := by
  by_cases positive : 0 < m
  · obtain ⟨h, eq⟩ := middle_choose_even positive
    have bound := matrix_universal_lower_bound positive orders covers
    omega
  · have hz : m = 0 := by omega
    subst m
    let empty : Balanced 0 := ⟨∅, by decide⟩
    obtain ⟨chosen, _, _, yes⟩ := exists_colored_yes empty
    obtain ⟨i, _⟩ := covers (adj empty) (red chosen) (adj_symm empty) (fun _ h => h rfl)
      (red_symm chosen) yes
    have := i.isLt
    simp
    omega

#print axioms witness_matrix_coeff
#print axioms matrix_universal_lower_bound
#print axioms matrix_universal_lower_bound_doubled

end FocusR3MatrixBound
