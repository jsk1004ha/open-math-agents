import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Self-duality of elementary-symmetric cones

Source: Denis Serre, "Self-duality of cones associated with elementary symmetric
polynomials", https://mathoverflow.net/questions/374371 (2020-10-19).
Source-aligned statement and complete disproof prepared for @jsk1004ha.

The original question asks whether every cone Gamma(k,n), for n >= 3 and
2 <= k <= n, is self-dual for a scalar product

  B_a(x,y) = sum_i x_i*y_i + a*sigma_1(x)*sigma_1(y).

The preceding catalogue statement only asserted the orthant characterization
Gamma(n,n) = {x : all coordinates are nonnegative}. This replacement states the
actual universal existence question. Positive definiteness of B_a is explicit;
gammaSelfDual expresses equality with the dual cone under this same pairing.
All dimensions and all requested k are quantified, and sigma_j is Mathlib's
elementary symmetric function on the coordinate multiset.

The answer is negative: for n = 4 and k = 3 no real parameter a works, even
without requiring positive definiteness. A separate, complete proof file
provides OMA.disproof of this declaration. That single counterexample refutes
the original universal claim; no classification of all individual cones is
claimed. This statement deliberately leaves exactly the required main hole.
-/

open scoped BigOperators

namespace OMA.S_mo_374371

noncomputable def elementarySymmetric {n : ℕ} (j : ℕ) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ.val.map x).esymm j

/-- Membership in the cone Gamma(k,n) from the original question. -/
def gamma {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ elementarySymmetric j x

/-- The family of symmetric bilinear pairings proposed in the original question. -/
noncomputable def scalarProduct {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ i, x i * y i) + a * elementarySymmetric 1 x * elementarySymmetric 1 y

/-- Positive definiteness, required for a pairing in the family to be a scalar product. -/
def positiveDefinite (n : ℕ) (a : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < scalarProduct a x x

/-- Equality of Gamma(k,n) with its dual for the proposed pairing. -/
def gammaSelfDual (n k : ℕ) (a : ℝ) : Prop :=
  ∀ y : Fin n → ℝ,
    gamma k y ↔ ∀ x : Fin n → ℝ, gamma k x → 0 ≤ scalarProduct a y x

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n →
      ∃ a : ℝ, positiveDefinite n a ∧ gammaSelfDual n k a := by
  sorry

end OMA.S_mo_374371
