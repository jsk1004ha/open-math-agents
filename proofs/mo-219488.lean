import OMAStatements.S_mo_219488
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The threshold-commutator integral in every dimension

Source: https://mathoverflow.net/questions/219488/integral-of-a-parametrized-commutator
Original question by Fabio, 28 September 2015.
Proof and Lean formalization: AI-assisted, submitted by @jsk1004ha, 8 December 2026.

## Main result: the full original integral

For any finite symmetric real matrix A with entries in [-1, 1], let J be the
all-ones matrix and let t_b(x) = x if b < x and zero otherwise. Put

  K(u,v) = u*v*(1 + min(u,v)),
  G(i,j) = sum over k,l of K(A(i,k), A(j,l)).

Then

  integral from -1 to 1 of ||t_b(A)*J - J*t_b(A)||_F^2 db
    = 2*n*sum_i G(i,i) - 2*sum_i sum_j G(i,j).

`Mo219488.general_answer` proves this for EVERY n and every such matrix. The
norm is Mathlib's actual Frobenius norm. In particular this covers every
symmetric positive-definite matrix in the question; positive definiteness is
not required. The closed entry bounds include both endpoints. Threshold ties
are set to zero; other tie conventions change only finitely many integration
points.

The proof uses the row sums r_i of a symmetric matrix B:
  [B,J](i,j) = r_i-r_j,
  ||[B,J]||_F^2 = 2*n*sum_i r_i^2 - 2*(sum_i r_i)^2.
The scalar pair integral is exactly K(u,v), since both entries survive just
when b < min(u,v). Expanding the finite sums and integrating gives the result.
Every integration step below includes its integrability justification.

## Hadamard-power series: the full closed-endpoint answer

The source also asks about the sum over positive entrywise powers and calls
it an equivalent reformulation. The endpoint issue requires a separate
answer. Define zero-one matrices P(i,j)=1[A(i,j)=1], M(i,j)=1[A(i,j)=-1],
and R by retaining strictly interior entries and replacing endpoints by zero.

`summable_hadamard_commutator_iff` proves, under the full CLOSED entry bounds,
that the series converges if and only if [P,J]=[M,J]=0. For symmetric matrices
this says that the number of +1 entries per row is constant and the number
of -1 entries per row is separately constant. When the condition holds,
`hasSum_hadamard_commutator_closed` gives the exact sum by applying the kernel
H(u,v)=u*v/(1-u*v) to R. No endpoint denominators are evaluated.

Necessity follows from the distinct even and odd limiting commutators:
[P+M,J] and [P-M,J]. Sufficiency follows from the exact equality
[A^(entrywise p),J]=[R^(entrywise p),J] for every positive p.

The positive-definite matrix diag(1,1/2) has threshold integral 7/4, but
its positive-power series diverges: its p-th term is 2*(1-2^(-p))^2.
`endpointExample_posDef`, `endpointExample_integral`,
`endpointExample_series_term`, and `endpointExample_not_summable` establish
all these claims. Thus no unconditional finite series answer exists under
the original closed bounds. The integral theorem itself needs no change.

Closed-endpoint extension and review: 10 December 2026.

## General catalogue entry point

This proof is paired with the corrected general statement. `OMA.solution`
selects the exact imported target. While the statement correction is under
review, the old two-dimensional target remains supported by a separate
compatibility proof. Once the correction is merged, the same file directly
proves the full integral and full series classification. The general result
is always independently proved as `registered_general_answer`.
-/

open scoped BigOperators

namespace Mo219488

variable {V : Type*}

/-- The matrix with every entry equal to one. -/
def ones : Matrix V V ℝ := fun _ _ => 1

/-- A row sum of a finite real matrix. -/
def rowSum [Fintype V] (A : Matrix V V ℝ) (i : V) : ℝ := ∑ j, A i j

/-- Commutation with the all-ones matrix. -/
def commutator [Fintype V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  A * ones - ones * A

/-- The square of the Frobenius norm, without introducing a square root. -/
def frobeniusSq [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

theorem commutator_apply [Fintype V] (A : Matrix V V ℝ) (i j : V) :
    commutator A i j = (∑ k, A i k) - ∑ k, A k j := by
  simp [commutator, ones, Matrix.mul_apply]

theorem commutator_apply_of_isSymm [Fintype V] (A : Matrix V V ℝ)
    (hA : A.IsSymm) (i j : V) :
    commutator A i j = rowSum A i - rowSum A j := by
  rw [commutator_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hA.apply j k

/-- The total squared difference of a finite family is twice its unnormalized variance. -/
theorem sum_sum_sub_sq [Fintype V] (x : V → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * (Fintype.card V : ℝ) * (∑ i, (x i) ^ 2) - 2 * (∑ i, x i) ^ 2 := by
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

theorem frobeniusSq_commutator_ones [Fintype V] (A : Matrix V V ℝ)
    (hA : A.IsSymm) :
    frobeniusSq (commutator A) =
      2 * (Fintype.card V : ℝ) * (∑ i, (rowSum A i) ^ 2) -
        2 * (∑ i, rowSum A i) ^ 2 := by
  simp only [frobeniusSq, commutator_apply_of_isSymm A hA]
  exact sum_sum_sub_sq (rowSum A)

theorem sum_sq_eq_sum_mul [Fintype V] (x : V → ℝ) :
    (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
  rw [pow_two, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

/-- An expansion that allows integration term by term using only a scalar pair kernel. -/
theorem frobeniusSq_commutator_ones_expanded [Fintype V] (A : Matrix V V ℝ)
    (hA : A.IsSymm) :
    frobeniusSq (commutator A) =
      2 * (Fintype.card V : ℝ) * (∑ i, ∑ j, ∑ k, A i j * A i k) -
        2 * (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l) := by
  have hr : (∑ i, (rowSum A i) ^ 2) = ∑ i, ∑ j, ∑ k, A i j * A i k := by
    exact Finset.sum_congr rfl fun i _ => sum_sq_eq_sum_mul (A i)
  have ht : (∑ i, rowSum A i) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l := by
    unfold rowSum
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.mul_sum _ _ _
  rw [frobeniusSq_commutator_ones A hA]
  rw [hr, ht]

theorem frobeniusSq_nonneg [Fintype V] (A : Matrix V V ℝ) : 0 ≤ frobeniusSq A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

open scoped Matrix.Norms.Frobenius

/-- The elementary sum of squares is the square of Mathlib's Frobenius norm. -/
theorem frobeniusSq_eq_norm_sq [Fintype V] (A : Matrix V V ℝ) :
    frobeniusSq A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact (Real.sq_sqrt (frobeniusSq_nonneg A)).symm

end Mo219488


open MeasureTheory Set
open scoped BigOperators

namespace Mo219488

/-- The threshold convention at a tied entry is zero. -/
noncomputable def threshold (b x : ℝ) : ℝ := if b < x then x else 0

theorem threshold_mul_eq (b x y : ℝ) :
    threshold b x * threshold b y = if b < min x y then x * y else 0 := by
  by_cases hx : b < x <;> by_cases hy : b < y <;>
    simp [threshold, hx, hy]

theorem threshold_intervalIntegrable (x : ℝ) :
    IntervalIntegrable (fun b => threshold b x) volume (-1) 1 := by
  rw [intervalIntegrable_iff]
  change Integrable ((Iio x).indicator (fun _ : ℝ => x))
    (volume.restrict (uIoc (-1) 1))
  exact (intervalIntegrable_const (c := x) (a := (-1 : ℝ)) (b := 1)).def'.indicator
    measurableSet_Iio

theorem threshold_mul_intervalIntegrable (x y : ℝ) :
    IntervalIntegrable (fun b => threshold b x * threshold b y) volume (-1) 1 := by
  simp_rw [threshold_mul_eq]
  rw [intervalIntegrable_iff]
  change Integrable ((Iio (min x y)).indicator (fun _ : ℝ => x * y))
    (volume.restrict (uIoc (-1) 1))
  exact (intervalIntegrable_const (c := x * y) (a := (-1 : ℝ)) (b := 1)).def'.indicator
    measurableSet_Iio

theorem integral_cutoff_const (z c : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    (∫ b in (-1 : ℝ)..1, if b < z then c else 0) = c * (1 + z) := by
  calc
    (∫ b in (-1 : ℝ)..1, if b < z then c else 0) =
        ∫ b in (-1 : ℝ)..1, (Iic z).indicator (fun _ : ℝ => c) b := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne z] with b hb _
      by_cases h : b < z
      · simp [h, le_of_lt h]
      · have h' : ¬ b ≤ z := fun hbz => hb (le_antisymm hbz (le_of_not_gt h))
        simp [h, h']
    _ = ∫ b in (-1 : ℝ)..z, c := intervalIntegral.integral_indicator hz
    _ = c * (1 + z) := by rw [intervalIntegral.integral_const]; simp; ring

theorem integral_threshold_mul {x y : ℝ}
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    (∫ b in (-1 : ℝ)..1, threshold b x * threshold b y) =
      x * y * (1 + min x y) := by
  simp_rw [threshold_mul_eq]
  exact integral_cutoff_const (min x y) (x * y)
    ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩

theorem threshold_sum_mul_intervalIntegrable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    IntervalIntegrable
      (fun b => (∑ i, threshold b (x i)) * (∑ j, threshold b (y j)))
      volume (-1) 1 := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply (IntervalIntegrable.sum Finset.univ (fun i _ =>
      IntervalIntegrable.sum Finset.univ (fun j _ =>
        threshold_mul_intervalIntegrable (x i) (y j)))).congr
  intro b _
  simp only [Finset.sum_apply]

theorem integral_threshold_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) :
    (∫ b in (-1 : ℝ)..1,
      (∑ i, threshold b (x i)) * (∑ j, threshold b (y j))) =
      ∑ i, ∑ j, x i * y j * (1 + min (x i) (y j)) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact integral_threshold_mul (hx i) (hy j)
    · intro j _
      exact threshold_mul_intervalIntegrable (x i) (y j)
  · intro i _
    apply (IntervalIntegrable.sum Finset.univ (fun j _ =>
        threshold_mul_intervalIntegrable (x i) (y j))).congr
    intro b _
    simp only [Finset.sum_apply]

end Mo219488


open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius

namespace Mo219488

variable {V : Type*} [Fintype V]

/-- Entrywise thresholding, with zero at the finitely many threshold ties. -/
noncomputable def thresholdMatrix (A : Matrix V V ℝ) (b : ℝ) : Matrix V V ℝ :=
  fun i j => threshold b (A i j)

/-- Explicit finite kernel matrix determined only by the entries of A. -/
noncomputable def thresholdGram (A : Matrix V V ℝ) (i j : V) : ℝ :=
  ∑ k, ∑ l, A i k * A j l * (1 + min (A i k) (A j l))

omit [Fintype V] in
theorem thresholdMatrix_isSymm (A : Matrix V V ℝ) (hA : A.IsSymm) (b : ℝ) :
    (thresholdMatrix A b).IsSymm := by
  ext i j
  exact congrArg (threshold b) (hA.apply i j)

theorem threshold_rows_intervalIntegrable (A : Matrix V V ℝ) (i j : V) :
    IntervalIntegrable
      (fun b => rowSum (thresholdMatrix A b) i * rowSum (thresholdMatrix A b) j)
      volume (-1) 1 :=
  threshold_sum_mul_intervalIntegrable (A i) (A j)

theorem integral_threshold_rows (A : Matrix V V ℝ)
    (hB : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) (i j : V) :
    (∫ b in (-1 : ℝ)..1,
      rowSum (thresholdMatrix A b) i * rowSum (thresholdMatrix A b) j) =
      thresholdGram A i j :=
  integral_threshold_sum_mul (A i) (A j) (hB i) (hB j)

/-- The complete threshold-integral formula for any finite symmetric real matrix. -/
theorem integral_frobeniusSq_commutator (A : Matrix V V ℝ) (hA : A.IsSymm)
    (hB : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    (∫ b in (-1 : ℝ)..1, frobeniusSq (commutator (thresholdMatrix A b))) =
      2 * (Fintype.card V : ℝ) * (∑ i, thresholdGram A i i) -
        2 * (∑ i, ∑ j, thresholdGram A i j) := by
  classical
  let R (b : ℝ) (i : V) := rowSum (thresholdMatrix A b) i
  have hR (i j : V) : IntervalIntegrable (fun b => R b i * R b j) volume (-1) 1 :=
    threshold_rows_intervalIntegrable A i j
  have hI (i j : V) : (∫ b in (-1 : ℝ)..1, R b i * R b j) = thresholdGram A i j :=
    integral_threshold_rows A hB i j
  have hdiag : IntervalIntegrable (fun b => ∑ i, R b i * R b i) volume (-1) 1 := by
    apply (IntervalIntegrable.sum Finset.univ (fun i _ => hR i i)).congr
    intro b _
    simp only [Finset.sum_apply]
  have htotal : IntervalIntegrable (fun b => ∑ i, ∑ j, R b i * R b j)
      volume (-1) 1 := by
    apply (IntervalIntegrable.sum Finset.univ (fun i _ =>
      IntervalIntegrable.sum Finset.univ (fun j _ => hR i j))).congr
    intro b _
    simp only [Finset.sum_apply]
  have idiag : (∫ b in (-1 : ℝ)..1, ∑ i, R b i * R b i) =
      ∑ i, thresholdGram A i i := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hR i i)]
    simp_rw [hI]
  have itotal : (∫ b in (-1 : ℝ)..1, ∑ i, ∑ j, R b i * R b j) =
      ∑ i, ∑ j, thresholdGram A i j := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hR i j)]
      simp_rw [hI]
    · intro i _
      apply (IntervalIntegrable.sum Finset.univ (fun j _ => hR i j)).congr
      intro b _
      simp only [Finset.sum_apply]
  have heq : (fun b => frobeniusSq (commutator (thresholdMatrix A b))) =
      (fun b => 2 * (Fintype.card V : ℝ) * (∑ i, R b i * R b i) -
        2 * (∑ i, ∑ j, R b i * R b j)) := by
    funext b
    rw [frobeniusSq_commutator_ones _ (thresholdMatrix_isSymm A hA b)]
    simp only [R, pow_two, Finset.sum_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq, intervalIntegral.integral_sub (hdiag.const_mul _) (htotal.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, idiag, itotal]

/-- The requested integral, using Mathlib's actual Frobenius norm. Positive
definiteness is unnecessary; symmetry and the entry bounds suffice. -/
theorem threshold_integral_formula (A : Matrix V V ℝ) (hA : A.IsSymm)
    (hB : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    (∫ b in (-1 : ℝ)..1, ‖commutator (thresholdMatrix A b)‖ ^ 2) =
      2 * (Fintype.card V : ℝ) * (∑ i, thresholdGram A i i) -
        2 * (∑ i, ∑ j, thresholdGram A i j) := by
  simpa only [frobeniusSq_eq_norm_sq] using integral_frobeniusSq_commutator A hA hB

/-- Explicitly quantified version: every matrix size, with all entries of the
original symmetric positive-definite problem included. -/
theorem general_answer (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hB : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    (∫ b in (-1 : ℝ)..1, ‖commutator (thresholdMatrix A b)‖ ^ 2) =
      2 * (n : ℝ) * (∑ i, thresholdGram A i i) -
        2 * (∑ i, ∑ j, thresholdGram A i j) := by
  simpa only [Fintype.card_fin] using threshold_integral_formula A hA hB

end Mo219488


open scoped BigOperators

namespace Mo219488

variable {V : Type*}

/-- An entrywise power, as opposed to a power for matrix multiplication. -/
def hadamardPower (A : Matrix V V ℝ) (p : ℕ) : Matrix V V ℝ :=
  fun i j => (A i j) ^ p

/-- The pair kernel for the sum of the positive Hadamard powers. -/
noncomputable def geometricKernel (u v : ℝ) : ℝ := u * v / (1 - u * v)

theorem hasSum_power_pair {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    HasSum (fun p : ℕ => u ^ (p + 1) * v ^ (p + 1)) (geometricKernel u v) := by
  have huv : |u * v| < 1 := by
    rw [abs_mul]
    calc
      |u| * |v| ≤ |u| * 1 := mul_le_mul_of_nonneg_left hv.le (abs_nonneg u)
      _ = |u| := mul_one _
      _ < 1 := hu
  have h := (hasSum_geometric_of_abs_lt_one huv).mul_left (u * v)
  have hterm : (fun p : ℕ => (u * v) * (u * v) ^ p) =
      (fun p : ℕ => u ^ (p + 1) * v ^ (p + 1)) := by
    funext p
    rw [← pow_succ', mul_pow]
  rw [hterm] at h
  simpa only [geometricKernel, div_eq_mul_inv] using h

theorem hadamardPower_isSymm (A : Matrix V V ℝ) (hA : A.IsSymm) (p : ℕ) :
    (hadamardPower A p).IsSymm := by
  ext i j
  exact congrArg (fun x : ℝ => x ^ p) (hA.apply i j)

/-- The full Hadamard-power series for a symmetric matrix with entries strictly
between minus one and one. The positive powers are indexed by `p + 1`. -/
theorem hasSum_hadamard_commutator [Fintype V] (A : Matrix V V ℝ)
    (hA : A.IsSymm) (hbound : ∀ i j, |A i j| < 1) :
    HasSum (fun p : ℕ => frobeniusSq (commutator (hadamardPower A (p + 1))))
      (2 * (Fintype.card V : ℝ) *
          (∑ i, ∑ j, ∑ k, geometricKernel (A i j) (A i k)) -
        2 * (∑ i, ∑ j, ∑ k, ∑ l, geometricKernel (A i j) (A k l))) := by
  have hdiag : HasSum
      (fun p : ℕ => ∑ i, ∑ j, ∑ k, (A i j) ^ (p + 1) * (A i k) ^ (p + 1))
      (∑ i, ∑ j, ∑ k, geometricKernel (A i j) (A i k)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    apply hasSum_sum
    intro k _
    exact hasSum_power_pair (hbound i j) (hbound i k)
  have hall : HasSum
      (fun p : ℕ => ∑ i, ∑ j, ∑ k, ∑ l,
        (A i j) ^ (p + 1) * (A k l) ^ (p + 1))
      (∑ i, ∑ j, ∑ k, ∑ l, geometricKernel (A i j) (A k l)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    apply hasSum_sum
    intro k _
    apply hasSum_sum
    intro l _
    exact hasSum_power_pair (hbound i j) (hbound k l)
  have h := (hdiag.mul_left (2 * (Fintype.card V : ℝ))).sub (hall.mul_left 2)
  have hterm : (fun p : ℕ => frobeniusSq (commutator (hadamardPower A (p + 1)))) =
      (fun p : ℕ => 2 * (Fintype.card V : ℝ) *
        (∑ i, ∑ j, ∑ k, (A i j) ^ (p + 1) * (A i k) ^ (p + 1)) -
          2 * (∑ i, ∑ j, ∑ k, ∑ l, (A i j) ^ (p + 1) * (A k l) ^ (p + 1))) := by
    funext p
    exact frobeniusSq_commutator_ones_expanded (hadamardPower A (p + 1))
      (hadamardPower_isSymm A hA (p + 1))
  rw [hterm]
  exact h

theorem tsum_hadamard_commutator [Fintype V] (A : Matrix V V ℝ)
    (hA : A.IsSymm) (hbound : ∀ i j, |A i j| < 1) :
    (∑' p : ℕ, frobeniusSq (commutator (hadamardPower A (p + 1)))) =
      2 * (Fintype.card V : ℝ) *
          (∑ i, ∑ j, ∑ k, geometricKernel (A i j) (A i k)) -
        2 * (∑ i, ∑ j, ∑ k, ∑ l, geometricKernel (A i j) (A k l)) :=
  (hasSum_hadamard_commutator A hA hbound).tsum_eq

end Mo219488

open scoped BigOperators Matrix.Norms.Frobenius

namespace Mo219488

/-- Actual Frobenius-norm version of the additional strict-interior series result. -/
theorem hasSum_hadamard_commutator_frobenius {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) (hbound : ∀ i j, |A i j| < 1) :
    HasSum (fun p : ℕ => ‖commutator (hadamardPower A (p + 1))‖ ^ 2)
      (2 * (Fintype.card V : ℝ) *
          (∑ i, ∑ j, ∑ k, geometricKernel (A i j) (A i k)) -
        2 * (∑ i, ∑ j, ∑ k, ∑ l, geometricKernel (A i j) (A k l))) := by
  simpa only [frobeniusSq_eq_norm_sq] using hasSum_hadamard_commutator A hA hbound

end Mo219488

open scoped BigOperators Matrix.Norms.Frobenius
open Filter Topology

namespace Mo219488

variable {V : Type*}

/-- The entries equal to the positive endpoint, recorded as a zero-one matrix. -/
noncomputable def positiveEndpoint (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if A i j = 1 then 1 else 0

/-- The entries equal to the negative endpoint, recorded as a zero-one matrix. -/
noncomputable def negativeEndpoint (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if A i j = -1 then 1 else 0

/-- Delete the endpoint entries before summing geometric series. -/
noncomputable def interiorMatrix (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if |A i j| < 1 then A i j else 0

theorem interiorMatrix_bound (A : Matrix V V ℝ) (i j : V) :
    |interiorMatrix A i j| < 1 := by
  unfold interiorMatrix
  split_ifs with h
  · exact h
  · norm_num

theorem interiorMatrix_isSymm (A : Matrix V V ℝ) (hA : A.IsSymm) :
    (interiorMatrix A).IsSymm := by
  ext i j
  exact congrArg (fun x : ℝ => if |x| < 1 then x else 0) (hA.apply i j)

theorem positiveEndpoint_isSymm (A : Matrix V V ℝ) (hA : A.IsSymm) :
    (positiveEndpoint A).IsSymm := by
  ext i j
  exact congrArg (fun x : ℝ => if x = 1 then 1 else 0) (hA.apply i j)

theorem negativeEndpoint_isSymm (A : Matrix V V ℝ) (hA : A.IsSymm) :
    (negativeEndpoint A).IsSymm := by
  ext i j
  exact congrArg (fun x : ℝ => if x = -1 then 1 else 0) (hA.apply i j)

theorem abs_lt_one_of_ne_endpoints {x : ℝ} (hx : |x| ≤ 1)
    (hp : x ≠ 1) (hm : x ≠ -1) : |x| < 1 := by
  rcases abs_le.mp hx with ⟨hl, hu⟩
  exact abs_lt.mpr ⟨lt_of_le_of_ne hl hm.symm, lt_of_le_of_ne hu hp⟩

theorem hadamardPower_endpoint_decomposition (A : Matrix V V ℝ)
    (hbound : ∀ i j, |A i j| ≤ 1) (p : ℕ) :
    hadamardPower A (p + 1) =
      positiveEndpoint A + ((-1 : ℝ) ^ (p + 1)) • negativeEndpoint A +
        hadamardPower (interiorMatrix A) (p + 1) := by
  ext i j
  by_cases hp : A i j = 1
  · norm_num [hadamardPower, positiveEndpoint, negativeEndpoint, interiorMatrix, hp]
  by_cases hm : A i j = -1
  · norm_num [hadamardPower, positiveEndpoint, negativeEndpoint, interiorMatrix, hm]
  have hi := abs_lt_one_of_ne_endpoints (hbound i j) hp hm
  simp [hadamardPower, positiveEndpoint, negativeEndpoint, interiorMatrix, hp, hm, hi]

theorem commutator_add [Fintype V] (A B : Matrix V V ℝ) :
    commutator (A + B) = commutator A + commutator B := by
  ext i j
  simp only [commutator_apply, Matrix.add_apply, Finset.sum_add_distrib]
  ring

theorem commutator_sub [Fintype V] (A B : Matrix V V ℝ) :
    commutator (A - B) = commutator A - commutator B := by
  ext i j
  simp only [commutator_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
  ring

theorem commutator_smul [Fintype V] (a : ℝ) (A : Matrix V V ℝ) :
    commutator (a • A) = a • commutator A := by
  ext i j
  simp only [commutator_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem commutator_eq_zero_iff_rowSum [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) :
    commutator A = 0 ↔ ∀ i j, rowSum A i = rowSum A j := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simpa only [commutator_apply_of_isSymm A hA, Matrix.zero_apply,
      sub_eq_zero] using hij
  · intro h
    ext i j
    simp only [commutator_apply_of_isSymm A hA, Matrix.zero_apply, h i j, sub_self]

theorem commutator_hadamardPower_eq_interior [Fintype V]
    (A : Matrix V V ℝ) (hbound : ∀ i j, |A i j| ≤ 1)
    (hp : commutator (positiveEndpoint A) = 0)
    (hm : commutator (negativeEndpoint A) = 0) (p : ℕ) :
    commutator (hadamardPower A (p + 1)) =
      commutator (hadamardPower (interiorMatrix A) (p + 1)) := by
  rw [hadamardPower_endpoint_decomposition A hbound p,
    commutator_add, commutator_add, commutator_smul, hp, hm]
  simp

/-- Scalar even powers retain both endpoints and lose every interior entry. -/
theorem tendsto_even_entry {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun p : ℕ => x ^ (2 * (p + 1))) atTop
      (𝓝 ((if x = 1 then (1 : ℝ) else 0) + (if x = -1 then 1 else 0))) := by
  by_cases hp : x = 1
  · subst x
    norm_num
  by_cases hm : x = -1
  · subst x
    norm_num [pow_mul]
  have ht : Tendsto (fun p : ℕ => 2 * (p + 1)) atTop atTop :=
    tendsto_atTop_mono (fun p => by dsimp; omega) tendsto_id
  simpa [hp, hm, Function.comp_def] using
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (abs_lt_one_of_ne_endpoints hx hp hm)).comp ht

/-- Scalar odd powers retain the signed endpoint values. -/
theorem tendsto_odd_entry {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun p : ℕ => x ^ (2 * p + 1)) atTop
      (𝓝 ((if x = 1 then (1 : ℝ) else 0) - (if x = -1 then 1 else 0))) := by
  by_cases hp : x = 1
  · subst x
    norm_num
  by_cases hm : x = -1
  · subst x
    norm_num [pow_add, pow_mul]
  have ht : Tendsto (fun p : ℕ => 2 * p + 1) atTop atTop :=
    tendsto_atTop_mono (fun p => by dsimp; omega) tendsto_id
  simpa [hp, hm, Function.comp_def] using
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (abs_lt_one_of_ne_endpoints hx hp hm)).comp ht

theorem tendsto_commutator_entries [Fintype V]
    {A : ℕ → Matrix V V ℝ} {B : Matrix V V ℝ}
    (h : ∀ i j, Tendsto (fun p => A p i j) atTop (𝓝 (B i j))) (i j : V) :
    Tendsto (fun p => commutator (A p) i j) atTop (𝓝 (commutator B i j)) := by
  simp only [commutator_apply]
  exact (tendsto_finsetSum _ fun k _ => h i k).sub
    (tendsto_finsetSum _ fun k _ => h k j)

theorem tendsto_frobeniusSq [Fintype V]
    {A : ℕ → Matrix V V ℝ} {B : Matrix V V ℝ}
    (h : ∀ i j, Tendsto (fun p => A p i j) atTop (𝓝 (B i j))) :
    Tendsto (fun p => frobeniusSq (A p)) atTop (𝓝 (frobeniusSq B)) := by
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (h i j).pow 2

theorem frobeniusSq_eq_zero_iff [Fintype V] (A : Matrix V V ℝ) :
    frobeniusSq A = 0 ↔ A = 0 := by
  rw [frobeniusSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Necessity of both endpoint balance conditions. A convergent series forces
the even and odd limiting commutators separately to vanish. -/
theorem summable_hadamard_endpoint_necessary [Fintype V]
    (A : Matrix V V ℝ) (hbound : ∀ i j, |A i j| ≤ 1)
    (hs : Summable (fun p : ℕ => frobeniusSq (commutator (hadamardPower A (p + 1))))) :
    commutator (positiveEndpoint A) = 0 ∧ commutator (negativeEndpoint A) = 0 := by
  have he := tendsto_frobeniusSq (tendsto_commutator_entries
    (A := fun p => hadamardPower A (2 * (p + 1)))
    (B := positiveEndpoint A + negativeEndpoint A)
    (fun i j => tendsto_even_entry (hbound i j)))
  have ho := tendsto_frobeniusSq (tendsto_commutator_entries
    (A := fun p => hadamardPower A (2 * p + 1))
    (B := positiveEndpoint A - negativeEndpoint A)
    (fun i j => tendsto_odd_entry (hbound i j)))
  have hte : Tendsto (fun p : ℕ => 2 * p + 1) atTop atTop :=
    tendsto_atTop_mono (fun p => by dsimp; omega) tendsto_id
  have hto : Tendsto (fun p : ℕ => 2 * p) atTop atTop :=
    tendsto_atTop_mono (fun p => by dsimp; omega) tendsto_id
  have he0 : Tendsto
      (fun p => frobeniusSq (commutator (hadamardPower A (2 * (p + 1))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      one_add_one_eq_two] using hs.tendsto_atTop_zero.comp hte
  have ho0 : Tendsto
      (fun p => frobeniusSq (commutator (hadamardPower A (2 * p + 1)))) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero.comp hto
  have hE := (frobeniusSq_eq_zero_iff _).mp (tendsto_nhds_unique he he0)
  have hO := (frobeniusSq_eq_zero_iff _).mp (tendsto_nhds_unique ho ho0)
  rw [commutator_add] at hE
  rw [commutator_sub] at hO
  constructor
  · ext i j
    have heij := congrFun (congrFun hE i) j
    have hoij := congrFun (congrFun hO i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at *
    linarith
  · ext i j
    have heij := congrFun (congrFun hE i) j
    have hoij := congrFun (congrFun hO i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at *
    linarith

/-- Exact sum at the closed endpoints, whenever the two endpoint masks commute
with the all-ones matrix. The value uses only the strictly interior entries. -/
theorem hasSum_hadamard_commutator_closed [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) (hbound : ∀ i j, |A i j| ≤ 1)
    (hp : commutator (positiveEndpoint A) = 0)
    (hm : commutator (negativeEndpoint A) = 0) :
    HasSum (fun p : ℕ => ‖commutator (hadamardPower A (p + 1))‖ ^ 2)
      (2 * (Fintype.card V : ℝ) *
          (∑ i, ∑ j, ∑ k, geometricKernel (interiorMatrix A i j) (interiorMatrix A i k)) -
        2 * (∑ i, ∑ j, ∑ k, ∑ l,
          geometricKernel (interiorMatrix A i j) (interiorMatrix A k l))) := by
  simpa only [commutator_hadamardPower_eq_interior A hbound hp hm] using
    hasSum_hadamard_commutator_frobenius (interiorMatrix A)
      (interiorMatrix_isSymm A hA) (interiorMatrix_bound A)

/-- Complete convergence criterion under the CLOSED bounds from the source.
If this condition fails, the nonnegative real series is not summable. -/
theorem summable_hadamard_commutator_iff [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) (hbound : ∀ i j, |A i j| ≤ 1) :
    Summable (fun p : ℕ => ‖commutator (hadamardPower A (p + 1))‖ ^ 2) ↔
      commutator (positiveEndpoint A) = 0 ∧ commutator (negativeEndpoint A) = 0 := by
  constructor
  · intro hs
    apply summable_hadamard_endpoint_necessary A hbound
    simpa only [frobeniusSq_eq_norm_sq] using hs
  · rintro ⟨hp, hm⟩
    exact (hasSum_hadamard_commutator_closed A hA hbound hp hm).summable

/-- For symmetric matrices, the criterion says that every row has the same
number of positive endpoints and the same number of negative endpoints. -/
theorem summable_hadamard_commutator_iff_endpoint_rowSums [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) (hbound : ∀ i j, |A i j| ≤ 1) :
    Summable (fun p : ℕ => ‖commutator (hadamardPower A (p + 1))‖ ^ 2) ↔
      (∀ i j, rowSum (positiveEndpoint A) i = rowSum (positiveEndpoint A) j) ∧
      (∀ i j, rowSum (negativeEndpoint A) i = rowSum (negativeEndpoint A) j) := by
  rw [summable_hadamard_commutator_iff A hA hbound,
    commutator_eq_zero_iff_rowSum _ (positiveEndpoint_isSymm A hA),
    commutator_eq_zero_iff_rowSum _ (negativeEndpoint_isSymm A hA)]

/-- A positive-definite diagonal matrix allowed in the original question.
Its Hadamard series does not converge, so the proposed alternative is not an
unconditional convergent-series reformulation of the finite integral. -/
noncomputable def endpointExample : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, (1 / 2 : ℝ)]

theorem endpointExample_isSymm : endpointExample.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [endpointExample]

theorem endpointExample_bound (i j : Fin 2) : |endpointExample i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [endpointExample]

theorem endpointExample_posDef : endpointExample.PosDef := by
  have hd : endpointExample = Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [endpointExample, Matrix.diagonal]
  rw [hd]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem endpointExample_integral :
    (∫ b in (-1 : ℝ)..1, ‖commutator (thresholdMatrix endpointExample b)‖ ^ 2) =
      (7 / 4 : ℝ) := by
  rw [threshold_integral_formula endpointExample endpointExample_isSymm
    (fun i j => abs_le.mp (endpointExample_bound i j))]
  norm_num [thresholdGram, endpointExample, Fin.sum_univ_two]

theorem endpointExample_series_term (p : ℕ) :
    ‖commutator (hadamardPower endpointExample (p + 1))‖ ^ 2 =
      2 * (1 - (1 / 2 : ℝ) ^ (p + 1)) ^ 2 := by
  rw [← frobeniusSq_eq_norm_sq]
  simp [frobeniusSq, commutator_apply, hadamardPower, endpointExample,
    Fin.sum_univ_two]
  ring

theorem endpointExample_not_summable :
    ¬ Summable (fun p : ℕ => ‖commutator (hadamardPower endpointExample (p + 1))‖ ^ 2) := by
  intro hs
  have hp := ((summable_hadamard_commutator_iff endpointExample
    endpointExample_isSymm endpointExample_bound).mp hs).1
  have hij := congrFun (congrFun hp (0 : Fin 2)) (1 : Fin 2)
  simp only [commutator_apply, Fin.sum_univ_two] at hij
  norm_num [positiveEndpoint, endpointExample] at hij

end Mo219488

namespace Mo219488

end Mo219488


namespace Mo219488

noncomputable def seriesValue [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  2 * (Fintype.card V : ℝ) *
      (∑ i, ∑ j, ∑ k, geometricKernel (interiorMatrix A i j) (interiorMatrix A i k)) -
    2 * (∑ i, ∑ j, ∑ k, ∑ l,
      geometricKernel (interiorMatrix A i j) (interiorMatrix A k l))

theorem registered_general_answer :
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
  intro n A hA hb
  have hba : ∀ i j, |A i j| ≤ 1 := fun i j => abs_le.mpr (hb i j)
  refine ⟨general_answer n A hA hb, summable_hadamard_commutator_iff A hA hba, ?_⟩
  intro hp hm
  exact hasSum_hadamard_commutator_closed A hA hba hp hm

end Mo219488

namespace Mo219488Legacy

def symmetricMatrix (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![a,b],![b,d]]
def ones : Matrix (Fin 2) (Fin 2) ℝ := ![![1,1],![1,1]]

theorem catalogue_answer : ∀ a b d : ℝ,
    (∑ i : Fin 2, ∑ j : Fin 2,
      ((symmetricMatrix a b d * ones - ones * symmetricMatrix a b d) i j) ^ 2) =
      2 * (a - d) ^ 2 := by
  intro a b d
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [symmetricMatrix, ones]
  ring

end Mo219488Legacy

/-- Supports the current catalogue and the separately reviewed corrected target.
Each `change` requires definitional equality with the exact imported target;
the corrected target directly selects the complete general theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  first
  | change type_of% @Mo219488.registered_general_answer
    exact Mo219488.registered_general_answer
  | change type_of% @Mo219488Legacy.catalogue_answer
    exact (And.intro Mo219488.registered_general_answer Mo219488Legacy.catalogue_answer).2
