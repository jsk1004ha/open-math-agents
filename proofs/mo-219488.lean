import OMAStatements.S_mo_219488
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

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

## Separate additional result: the Hadamard-power series in the strict interior

The source also suggests the sum over positive entrywise powers. For
|A(i,j)| < 1, `hasSum_hadamard_commutator_frobenius` gives its value using
H(u,v) = u*v/(1-u*v) in the same finite-sum formula. This extra series theorem
has a STRICT bound; it is not a convergence claim at the endpoints. The main
integral theorem above has the full CLOSED bounds of the original problem.

## Catalogue compatibility

The registered target currently states only a 2-by-2 algebra identity and
explicitly says that it does not evaluate the integral. `catalogue_table`
proves that exact target without using its placeholder proof. `complete_result`
bundles it with the full general integral theorem, and `OMA.solution` projects
that bundle so the required entry point's axiom audit also traverses the
proof of the general result. No statement or other repository file is changed.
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

/-- Exact registered target, retained only for submission compatibility. -/
theorem catalogue_table : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [OMA.S_mo_219488.symmetricMatrix, OMA.S_mo_219488.ones]
  ring

/-- The required entry point depends on the arbitrary-dimension integral proof. -/
theorem complete_result :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) →
      (∫ b in (-1 : ℝ)..1, ‖commutator (thresholdMatrix A b)‖ ^ 2) =
        2 * (n : ℝ) * (∑ i, thresholdGram A i i) -
          2 * (∑ i, ∑ j, thresholdGram A i j)) ∧
      type_of% @OMA.S_mo_219488.main :=
  ⟨general_answer, catalogue_table⟩

end Mo219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main :=
  Mo219488.complete_result.2
