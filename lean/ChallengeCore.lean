import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# DISC-005-U · Challenge, core variant (uses only locally cached Mathlib modules)

Same mathematical target as `Challenge.lean`. It exists because the local Mathlib
cache lacks `SimpleGraph`/`Set.ncard`. Its definitions are also independent of r6:

* a graph is a relation `G` on `Fin (4m)`; `Universal` asks only about symmetric,
  irreflexive `G`, and red edges are a symmetric `R` with `R ≤ G`;
* a perfect matching is a `Finset` of ordered pairs `(u, v)` with `u < v`, all
  edges of `G`, covering every vertex exactly once (`∃!`). r6 instead uses
  fixed-point-free involutions;
* red edges are counted as the pairs in `M` that satisfy `R`;
* the Pfaffian is the full signed permutation sum `= 2^n n! · Pf`.
-/

open Polynomial

namespace DISC005UChallengeCore

def IsPerfectMatching {n : ℕ} (G : Fin n → Fin n → Prop) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1 < e.2 ∧ G e.1 e.2) ∧ ∀ w : Fin n, ∃! e, e ∈ M ∧ (e.1 = w ∨ e.2 = w)

open Classical in
noncomputable def IsYes (m : ℕ) {n : ℕ} (G R : Fin n → Fin n → Prop) : Prop :=
  ∃ M : Finset (Fin n × Fin n), IsPerfectMatching G M ∧ (M.filter fun e => R e.1 e.2).card = m

open Classical in
noncomputable def weight {n : ℕ} (G R : Fin n → Fin n → Prop) (u v : Fin n) : ℤ[X] :=
  if G u v then (if R u v then X else 1) else 0

noncomputable def orderMatrix {n : ℕ} (G R : Fin n → Fin n → Prop) (σ : Fin n → Fin n)
    (p q : Fin n) : ℤ[X] :=
  if p < q then weight G R (σ p) (σ q)
  else if q < p then -weight G R (σ q) (σ p) else 0

noncomputable def scaledPfaffian (n : ℕ) (A : Fin (2 * n) → Fin (2 * n) → ℤ[X]) : ℤ[X] :=
  ∑ π : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign π : ℤˣ) : ℤ[X]) *
    ∏ i : Fin n, A (π ⟨2 * i.val, by have := i.isLt; omega⟩)
      (π ⟨2 * i.val + 1, by have := i.isLt; omega⟩)

def vertexCast (m : ℕ) : Fin (2 * (2 * m)) ≃ Fin (4 * m) := finCongr (by omega)

noncomputable def Hits (m : ℕ) (G R : Fin (4 * m) → Fin (4 * m) → Prop)
    (σ : Equiv.Perm (Fin (4 * m))) : Prop :=
  (scaledPfaffian (2 * m) (fun p q => orderMatrix G R σ (vertexCast m p) (vertexCast m q))).coeff m ≠ 0

def Universal (m k : ℕ) (orders : Fin k → Equiv.Perm (Fin (4 * m))) : Prop :=
  ∀ G R : Fin (4 * m) → Fin (4 * m) → Prop,
    (∀ u v, G u v → G v u) → (∀ u, ¬ G u u) → (∀ u v, R u v → R v u) → (∀ u v, R u v → G u v) →
    IsYes m G R → ∃ i, Hits m G R (orders i)

/-- Exact universally quantified lower-bound target, recorded as a proposition.
This definition supplies a type, not an assumption or a proof. -/
def LowerBoundTarget : Prop :=
  ∀ (m k : ℕ) (orders : Fin k → Equiv.Perm (Fin (4 * m))),
    Universal m k orders → (4 * m).choose (2 * m) ≤ 2 * k

end DISC005UChallengeCore
