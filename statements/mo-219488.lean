import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Thresholded commutator integral and the full Hadamard-series alternative

Source: https://mathoverflow.net/questions/219488/integral-of-a-parametrized-commutator
Original question: Fabio, 28 September 2015.
General statement and proof: AI-assisted work submitted by @jsk1004ha.

This replaces the former two-by-two algebra identity with the original
arbitrary-dimensional integral, including both entry endpoints. It also states
the complete convergence criterion and exact sum for the source's proposed
Hadamard-power series alternative. Symmetric positive-definite matrices are
covered; positive definiteness is not needed for either result.

For symmetric B and all-ones J, [B,J](i,j) is the difference of two row sums.
The threshold pair kernel is K(u,v)=u*v*(1+min(u,v)). Its finite sums give the
full integral, not a restatement of an unevaluated integral.

For the series, P and M are the zero-one masks of entries equal to +1 and -1.
The series converges exactly when both masks commute with J. Equivalently,
the number of +1 entries is the same in every row, and the same is separately
true of -1 entries. In that case its value is the geometric-kernel formula
on R, obtained by replacing endpoint entries with zero. Thus division by zero
at an endpoint is never used to claim convergence. Outside this criterion
the nonnegative series diverges; even diag(1,1/2) is such a positive-definite
example. Threshold ties do not change the integral.

Exactly one statement hole, in main; the companion proof supplies all three
parts for every n with no dimension restriction or unproved hypothesis.
-/

open scoped BigOperators Matrix.Norms.Frobenius

namespace OMA.S_mo_219488

variable {V : Type*}

def ones : Matrix V V ℝ := fun _ _ => 1

def commutator [Fintype V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  A * ones - ones * A

noncomputable def threshold (b x : ℝ) : ℝ := if b < x then x else 0

noncomputable def thresholdMatrix (A : Matrix V V ℝ) (b : ℝ) : Matrix V V ℝ :=
  fun i j => threshold b (A i j)

noncomputable def thresholdGram [Fintype V] (A : Matrix V V ℝ) (i j : V) : ℝ :=
  ∑ k, ∑ l, A i k * A j l * (1 + min (A i k) (A j l))

def hadamardPower (A : Matrix V V ℝ) (p : ℕ) : Matrix V V ℝ :=
  fun i j => (A i j) ^ p

noncomputable def positiveEndpoint (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if A i j = 1 then 1 else 0

noncomputable def negativeEndpoint (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if A i j = -1 then 1 else 0

noncomputable def interiorMatrix (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if |A i j| < 1 then A i j else 0

noncomputable def geometricKernel (u v : ℝ) : ℝ := u * v / (1 - u * v)

noncomputable def seriesValue [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  2 * (Fintype.card V : ℝ) *
      (∑ i, ∑ j, ∑ k, geometricKernel (interiorMatrix A i j) (interiorMatrix A i k)) -
    2 * (∑ i, ∑ j, ∑ k, ∑ l,
      geometricKernel (interiorMatrix A i j) (interiorMatrix A k l))

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) →
      ((∫ b in (-1 : ℝ)..1, ‖commutator (thresholdMatrix A b)‖ ^ 2) =
        2 * (n : ℝ) * (∑ i, thresholdGram A i i) -
          2 * (∑ i, ∑ j, thresholdGram A i j)) ∧
      (Summable (fun p : ℕ => ‖commutator (hadamardPower A (p + 1))‖ ^ 2) ↔
        commutator (positiveEndpoint A) = 0 ∧ commutator (negativeEndpoint A) = 0) ∧
      (commutator (positiveEndpoint A) = 0 →
        commutator (negativeEndpoint A) = 0 →
        HasSum (fun p : ℕ => ‖commutator (hadamardPower A (p + 1))‖ ^ 2) (seriesValue A)) := by
  sorry

end OMA.S_mo_219488
