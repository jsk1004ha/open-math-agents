/-
Certified improved lower bound for the unrestricted two-copy quantum cloning game

An explicit finite strategy, with one private qubit per player and permutation
responses, attains p = t / 16, where t is the greatest real root of
  t^3 - 14*t^2 + 47*t - 26 = 0.
The Lean proof encloses the probability by the exact rational bounds
  0.5748151561875 < p < 0.57481515625.
It also includes a simpler fully rational strategy with score
  73843 / 128464 > 0.5748 > (5 + sqrt 17) / 16.
The last expression is the published lower bound of Naig and Fenner.

Scope: legality and attained success probability of explicit finite strategies.
This file does not prove the exact supremum over arbitrary private-register
dimensions. It must not be represented as a complete solution of that problem.

Problem: https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game
Reference: https://arxiv.org/html/2608.00930v1

Verified environment:
  Lean 4.33.1
  Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474
  Command (from that Mathlib checkout): lake env lean TwoCopyCloningLowerBound.lean

Main theorem: CloningAlgebraicCertified.attainable_cubic_value
Only propext, Classical.choice, and Quot.sound occur in its axiom audit.
The finite integer certificates are reduced by Lean's kernel; root existence,
root ordering, normalization, unitarity, Bell projections, and the Born-rule
identity are proved in Lean. Numerical optimization was used for discovery;
it is not a premise or trusted component of this proof.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Order
import Mathlib.Topology.Order.IntermediateValue



/-!
Exact integer certificate for a two-copy quantum cloning strategy.

The reference register has dimension 4, and each player's register has
dimension 8 (two output qubits and one private qubit). The local responses
are permutation matrices. All finite checks below are reduced in Lean's
kernel; no external numerical solver is part of their proof.
-/

namespace CloningPermutationData
open scoped BigOperators Matrix

abbrev R := Fin 4
abbrev L := Fin 8
abbrev Q4 := R
abbrev Q8 := L
abbrev K := Fin 16
abbrev Ix := R × L × L

/-- Row-to-input convention: `(U *ᵥ w) i = w (p i)`. -/
def p : L → L := ![0, 5, 3, 6, 4, 2, 7, 1]
def q : L → L := ![0, 3, 2, 4, 5, 6, 7, 1]
def permA (x : R) : L → L := if x = 1 then p else if x = 2 then q else id
def permB (x : R) : L → L := if x = 1 then q else if x = 2 then p else id

def gateA (x : R) : Matrix L L ℤ := fun i j => if permA x i = j then 1 else 0
def gateB (x : R) : Matrix L L ℤ := fun i j => if permB x i = j then 1 else 0

/-- Flattening uses the order `R₁ R₂ A₁ A₂ E_A B₁ B₂ E_B`. -/
def index (i : Ix) : ℕ := 64 * i.1.val + 8 * i.2.1.val + i.2.2.val

/-- A sparse, unnormalised integer pure state with 22 nonzero amplitudes. -/
def state (i : Ix) : ℤ :=
  let n := index i
  if n ∈ [0, 255] then 82
  else if n ∈ [66, 80, 95, 123, 132, 160, 175, 189] then 41
  else if n ∈ [29, 43, 212, 226] then 29
  else if n ∈ [15, 57, 198, 240] then 20
  else if n ∈ [101, 108, 147, 154] then 8
  else 0

/-- `k` records the two untested output bits, followed by the private bits.
The tested output bits equal the corresponding reference bits. -/
def pick (x r : R) (k : K) : Ix :=
  (r,
    ⟨2 * (2 * (if x.val / 2 = 0 then r.val / 2 else k.val / 8) +
      (if x.val % 2 = 0 then r.val % 2 else (k.val / 4) % 2)) +
      (k.val / 2) % 2, by split_ifs <;> omega⟩,
    ⟨2 * (2 * (if x.val / 2 = 0 then k.val / 8 else r.val / 2) +
      (if x.val % 2 = 0 then (k.val / 4) % 2 else r.val % 2)) +
      k.val % 2, by split_ifs <;> omega⟩)

def contraction (x : R) (k : K) : ℤ :=
  ∑ r : R, state (r, permA x (pick x r k).2.1, permB x (pick x r k).2.2)

def rawContraction (x : R) (k : K) : ℤ :=
  ∑ r : R, ∑ a : L, ∑ b : L,
    gateA x (pick x r k).2.1 a * gateB x (pick x r k).2.2 b * state (r,a,b)

def contractions := contraction

def stateNorm : ℤ := 32116
def contractionNorm : ℤ := 295372

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem permA_bijective : ∀ x : R, Function.Bijective (permA x) := by decide +kernel
theorem permB_bijective : ∀ x : R, Function.Bijective (permB x) := by decide +kernel
theorem gateA_unitary : ∀ x : R, (gateA x)ᵀ * gateA x = 1 := by decide +kernel
theorem gateB_unitary : ∀ x : R, (gateB x)ᵀ * gateB x = 1 := by decide +kernel
theorem rawContraction_eq : ∀ x k, rawContraction x k = contractions x k := by decide +kernel
theorem norm_correct : ∑ i : Ix, state i ^ 2 = stateNorm := by decide +kernel
theorem contractions_correct : ∑ x : R, ∑ k : K, contraction x k ^ 2 =
    contractionNorm := by decide +kernel
theorem norm_positive : 0 < stateNorm := by decide
theorem score_certificate : 5748 * (16 * stateNorm) <
    10000 * contractionNorm := by decide
theorem score_certificate_sum : 5748 * (16 * stateNorm) <
    10000 * (∑ x : R, ∑ k : K, contractions x k ^ 2) := by
  change 5748 * (16 * stateNorm) < 10000 * (∑ x : R, ∑ k : K, contraction x k ^ 2)
  rw [contractions_correct]
  exact score_certificate
theorem pick_injective : ∀ x : R,
    Function.Injective (fun rk : R × K => pick x rk.1 rk.2) := by decide +kernel

#print axioms norm_correct
#print axioms contractions_correct
#print axioms pick_injective

end CloningPermutationData


open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
noncomputable section
open Matrix

namespace CloningBridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unnormalized pure-state density matrix. -/
def pureMatrix (w : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec w (star w)

/-- Density matrix of a vector whose squared norm is N. -/
def rho (w : ι → ℂ) (N : ℝ) : Matrix ι ι ℂ := N⁻¹ • pureMatrix w

lemma pureMatrix_posSemidef (w : ι → ℂ) : (pureMatrix w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w

lemma rho_posSemidef (w : ι → ℂ) {N : ℝ} (hN : 0 < N) :
    (rho w N).PosSemidef :=
  (pureMatrix_posSemidef w).smul (le_of_lt (inv_pos.mpr hN))

lemma trace_pureMatrix (w : ι → ℂ) :
    Matrix.trace (pureMatrix w) = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
  simp [pureMatrix, Matrix.trace_vecMulVec, dotProduct, Complex.mul_conj]

lemma rho_trace (w : ι → ℂ) {N : ℝ} (hN : 0 < N)
    (hw : ∑ i, Complex.normSq (w i) = N) : Matrix.trace (rho w N) = 1 := by
  rw [rho, Matrix.trace_smul, trace_pureMatrix, hw]
  simp [Algebra.smul_def, ne_of_gt hN]

lemma conjugate_pureMatrix (M : Matrix κ ι ℂ) (w : ι → ℂ) :
    M * pureMatrix w * Mᴴ = pureMatrix (M *ᵥ w) := by
  simp only [pureMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose, star_star]

lemma conjugate_rho (M : Matrix κ ι ℂ) (w : ι → ℂ) (N : ℝ) :
    M * rho w N * Mᴴ = N⁻¹ • pureMatrix (M *ᵥ w) := by
  simp only [rho, Matrix.mul_smul, Matrix.smul_mul, conjugate_pureMatrix]

variable [DecidableEq ι]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Bell-pair isometry, with two selected qubits and an arbitrary finite spectator register.
The `pick r k` function places reference index r and the untouched index k.
The four reference amplitudes are each 1/2. -/
def bellMap (pick : Fin 4 → σ → ι) : Matrix ι σ ℂ :=
  fun i k => (1 / 2 : ℂ) * ∑ r : Fin 4, if i = pick r k then 1 else 0

def bellProjector (pick : Fin 4 → σ → ι) : Matrix ι ι ℂ :=
  bellMap pick * (bellMap pick)ᴴ

def bellContraction (pick : Fin 4 → σ → ι) (z : ι → ℂ) : σ → ℂ :=
  fun k => ∑ r : Fin 4, z (pick r k)

lemma bellMap_conjTranspose_mulVec (pick : Fin 4 → σ → ι) (z : ι → ℂ) :
    (bellMap pick)ᴴ *ᵥ z = fun k => (1 / 2 : ℂ) * bellContraction pick z k := by
  ext k
  have hc (i : ι) : star (bellMap pick i k) = bellMap pick i k := by simp [bellMap]
  change (∑ i, star (bellMap pick i k) * z i) = _
  simp_rw [hc, bellMap, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [bellContraction, mul_ite, ite_mul, Finset.mul_sum]

lemma bell_score (pick : Fin 4 → σ → ι) (W : Matrix ι ι ℂ)
    (w : ι → ℂ) (N : ℝ) :
    (Matrix.trace (bellProjector pick * (W * rho w N * Wᴴ))).re =
      (∑ k : σ, Complex.normSq (bellContraction pick (W *ᵥ w) k)) / (4 * N) := by
  rw [conjugate_rho, Matrix.mul_smul, Matrix.trace_smul]
  have ht : Matrix.trace (bellProjector pick * pureMatrix (W *ᵥ w)) =
      Matrix.trace (pureMatrix ((bellMap pick)ᴴ *ᵥ (W *ᵥ w))) := by
    rw [bellProjector, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simpa using congrArg Matrix.trace (conjugate_pureMatrix (bellMap pick)ᴴ (W *ᵥ w))
  rw [ht, trace_pureMatrix, bellMap_conjTranspose_mulVec]
  simp only [Complex.normSq_mul, map_div₀, map_one, map_ofNat]
  simp [Algebra.smul_def, Complex.mul_re, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma bellMap_isometry (pick : Fin 4 → σ → ι)
    (hinj : Function.Injective (fun p : Fin 4 × σ => pick p.1 p.2)) :
    (bellMap pick)ᴴ * bellMap pick = 1 := by
  have heq (r s : Fin 4) (k l : σ) : pick r k = pick s l ↔ r = s ∧ k = l := by
    constructor
    · intro h
      have h' : (r, k) = (s, l) := hinj h
      exact Prod.mk.inj h'
    · rintro ⟨rfl, rfl⟩
      rfl
  ext k l
  change (((bellMap pick)ᴴ *ᵥ fun i => bellMap pick i l) k) = _
  rw [bellMap_conjTranspose_mulVec]
  by_cases hkl : k = l
  · subst l
    norm_num [bellContraction, bellMap, heq]
  · simp [bellContraction, bellMap, heq, hkl, Matrix.one_apply]

lemma bellProjector_isHermitian (pick : Fin 4 → σ → ι) :
    (bellProjector pick).IsHermitian :=
  (Matrix.posSemidef_self_mul_conjTranspose (bellMap pick)).isHermitian

lemma bellProjector_idempotent (pick : Fin 4 → σ → ι)
    (hinj : Function.Injective (fun p : Fin 4 × σ => pick p.1 p.2)) :
    bellProjector pick * bellProjector pick = bellProjector pick := by
  unfold bellProjector
  calc
    bellMap pick * (bellMap pick)ᴴ * (bellMap pick * (bellMap pick)ᴴ) =
        bellMap pick * ((bellMap pick)ᴴ * bellMap pick) * (bellMap pick)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = bellMap pick * (bellMap pick)ᴴ := by rw [bellMap_isometry pick hinj, Matrix.mul_one]

section Local
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The local response acts on A and B and leaves the reference register unchanged. -/
def localResponse (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    Matrix (Fin 4 × α × β) (Fin 4 × α × β) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (U ⊗ₖ V)

lemma localResponse_unitary (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (localResponse U V)ᴴ * localResponse U V = 1 := by
  simp only [localResponse, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, hV, Matrix.one_kronecker_one]

lemma localResponse_mulVec (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (w : (Fin 4 × α × β) → ℂ) (r : Fin 4) (a : α) (b : β) :
    (localResponse U V *ᵥ w) (r, a, b) =
      ∑ a' : α, ∑ b' : β, U a a' * V b b' * w (r, a', b') := by
  simp [localResponse, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

end Local

lemma bell_score_div (pick : Fin 4 → σ → ι) (W : Matrix ι ι ℂ)
    (w : ι → ℂ) (N D : ℝ) (c : σ → ℂ)
    (hc : ∀ k, bellContraction pick (W *ᵥ w) k = c k / (D : ℂ)) :
    (Matrix.trace (bellProjector pick * (W * rho w N * Wᴴ))).re =
      (∑ k : σ, Complex.normSq (c k)) / (4 * N * D ^ 2) := by
  rw [bell_score]
  simp_rw [hc, Complex.normSq_div, Complex.normSq_ofReal]
  rw [← Finset.sum_div]
  simp only [div_div]
  congr 1
  ring

#print axioms localResponse_unitary
#print axioms localResponse_mulVec
#print axioms bell_score_div
#print axioms rho_posSemidef
#print axioms rho_trace
#print axioms bell_score
#print axioms bellMap_isometry
#print axioms bellProjector_idempotent

end CloningBridge

namespace CloningPermutationCertified
open Matrix CloningPermutationData
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder
noncomputable section

/-- Complex amplitudes of the explicit integer state. -/
def amplitudes (i : Ix) : ℂ := (CloningPermutationData.state i : ℂ)
def normSquared : ℝ := (stateNorm : ℝ)
def complexify (G : Matrix L L ℤ) : Matrix L L ℂ := fun i j => (G i j : ℂ)
def unitaryA (x : R) : Matrix L L ℂ := complexify (gateA x)
def unitaryB (x : R) : Matrix L L ℂ := complexify (gateB x)
def response (x : R) : Matrix Ix Ix ℂ := CloningBridge.localResponse (unitaryA x) (unitaryB x)

/-- A density matrix on R₁R₂A₁A₂E_AB₁B₂E_B, with one private qubit per player. -/
def initialState : Matrix Ix Ix ℂ := CloningBridge.rho amplitudes normSquared

/-- The two tested pairs are Bell pairs; the untested outputs and private qubits
are the spectator register. Each Bell amplitude is 1/2 for the two pairs. -/
def testProjector (x : R) : Matrix Ix Ix ℂ := CloningBridge.bellProjector (pick x)

/-- The Born-rule success probability averaged over the four challenges. -/
def winningProbability : ℝ :=
  (∑ x : R, (Matrix.trace (testProjector x *
    (response x * initialState * (response x)ᴴ))).re) / 4

lemma normSquared_pos : 0 < normSquared := by
  change (0 : ℝ) < (stateNorm : ℝ)
  exact_mod_cast CloningPermutationData.norm_positive

lemma amplitudes_norm : ∑ i : Ix, Complex.normSq (amplitudes i) = normSquared := by
  simp only [amplitudes, Complex.normSq_intCast, ← pow_two, ← Int.cast_pow, ← Int.cast_sum]
  rw [CloningPermutationData.norm_correct]
  rfl

lemma initialState_posSemidef : initialState.PosSemidef :=
  CloningBridge.rho_posSemidef amplitudes normSquared_pos
lemma initialState_trace : Matrix.trace initialState = 1 :=
  CloningBridge.rho_trace amplitudes normSquared_pos amplitudes_norm

lemma integer_unitary (G : Matrix L L ℤ) (hG : Gᵀ * G = 1) :
    (complexify G)ᴴ * complexify G = 1 := by
  ext i j
  have hgij := congrArg (fun M : Matrix L L ℤ => (M i j : ℂ)) hG
  simpa only [complexify, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    star_intCast, Int.cast_sum, Int.cast_mul, Matrix.one_apply, apply_ite,
    Int.cast_one, Int.cast_zero] using hgij

lemma unitaryA_isUnitary (x : R) : (unitaryA x)ᴴ * unitaryA x = 1 :=
  integer_unitary _ (gateA_unitary x)
lemma unitaryB_isUnitary (x : R) : (unitaryB x)ᴴ * unitaryB x = 1 :=
  integer_unitary _ (gateB_unitary x)
lemma response_isUnitary (x : R) : (response x)ᴴ * response x = 1 :=
  CloningBridge.localResponse_unitary _ _ (unitaryA_isUnitary x) (unitaryB_isUnitary x)

lemma contraction_exact (x : R) (k : K) :
    CloningBridge.bellContraction (pick x) (response x *ᵥ amplitudes) k =
      (contractions x k : ℂ) := by
  rw [← rawContraction_eq x k]
  unfold CloningBridge.bellContraction
  conv_lhs =>
    arg 2
    ext r
    rw [show pick x r k = (r,(pick x r k).2.1,(pick x r k).2.2) by rfl]
  simp only [response, CloningBridge.localResponse_mulVec, unitaryA, unitaryB,
    complexify, amplitudes, rawContraction, Int.cast_sum, Int.cast_mul]

lemma testProjector_isHermitian (x : R) : (testProjector x).IsHermitian :=
  CloningBridge.bellProjector_isHermitian (pick x)
lemma testProjector_idempotent (x : R) : testProjector x * testProjector x = testProjector x :=
  CloningBridge.bellProjector_idempotent (pick x) (pick_injective x)

lemma singleScore (x : R) :
    (Matrix.trace (testProjector x * (response x * initialState * (response x)ᴴ))).re =
    ((∑ k : K, contractions x k ^ 2 : ℤ) : ℝ) / (4 * normSquared) := by
  rw [testProjector, initialState, CloningBridge.bell_score]
  simp only [contraction_exact, Complex.normSq_intCast, ← pow_two, Int.cast_sum, Int.cast_pow]

/-- Exact evaluation of the full density-matrix Born-rule expression. -/
theorem winningProbability_eq : winningProbability = (73843 : ℝ) / 128464 := by
  simp only [winningProbability, singleScore, ← Finset.sum_div, ← Int.cast_sum]
  change ((∑ x : R, ∑ k : K, contraction x k ^ 2 : ℤ) : ℝ) /
    (4 * normSquared) / 4 = _
  rw [contractions_correct]
  norm_num [normSquared, stateNorm, contractionNorm]

/-- The concrete finite strategy gives a rigorous strict lower bound. -/
theorem winningProbability_gt : (5748 : ℝ) / 10000 < winningProbability := by
  rw [winningProbability_eq]
  norm_num

lemma published_lower_lt : (5 + Real.sqrt 17) / 16 < (5748 : ℝ) / 10000 := by
  have hs := Real.sqrt_nonneg (17 : ℝ)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  nlinarith

/-- The explicit strategy is legal, its tests are orthogonal Bell projectors, and
its exact winning probability is 73843/128464, strictly greater than 0.5748.
This establishes a lower bound; it makes no assertion of global optimality. -/
theorem certified_cloning_strategy :
    initialState.PosSemidef ∧ Matrix.trace initialState = 1 ∧
    (∀ x : R, (unitaryA x)ᴴ * unitaryA x = 1 ∧
      (unitaryB x)ᴴ * unitaryB x = 1 ∧
      (response x)ᴴ * response x = 1 ∧
      (testProjector x).IsHermitian ∧
      testProjector x * testProjector x = testProjector x) ∧
    winningProbability = (73843 : ℝ) / 128464 ∧
    (5748 : ℝ) / 10000 < winningProbability ∧
    (5 + Real.sqrt 17) / 16 < winningProbability := by
  refine ⟨initialState_posSemidef, initialState_trace, ?_, winningProbability_eq,
    winningProbability_gt, lt_trans published_lower_lt winningProbability_gt⟩
  intro x
  exact ⟨unitaryA_isUnitary x, unitaryB_isUnitary x, response_isUnitary x,
    testProjector_isHermitian x, testProjector_idempotent x⟩

#print axioms winningProbability_eq
#print axioms certified_cloning_strategy

end
end CloningPermutationCertified

/-!
Integer Gram data for the algebraic permutation strategy.

This file is concatenated after `CloningPermutationData`; it deliberately
contains no local import. The finite certificates use `decide +kernel`.
-/
namespace CloningAlgebraicData
open Matrix CloningPermutationData
open scoped BigOperators Matrix

abbrev J := Fin 5

def classSupports : J → List ℕ :=
  ![[0, 255],
    [66, 80, 95, 123, 132, 160, 175, 189],
    [29, 43, 212, 226],
    [15, 57, 198, 240],
    [101, 108, 147, 154]]

/-- The five disjoint amplitude classes in the 256-dimensional state space. -/
def classBasis : Matrix Ix J ℤ :=
  fun i t => if index i ∈ classSupports t then 1 else 0

/-- The Bell contraction of each amplitude class after the exact responses. -/
def contractBasis : Matrix (R × K) J ℤ := fun xk t =>
  ∑ r : R, classBasis
    (r, permA xk.1 (pick xk.1 r xk.2).2.1,
      permB xk.1 (pick xk.1 r xk.2).2.2) t

def diagGram : Matrix J J ℤ := Matrix.diagonal ![2, 8, 4, 4, 4]

def scoreGram : Matrix J J ℤ :=
  !![8, 16, 4, 4, 0;
     16, 32, 8, 8, 0;
     4, 8, 12, 0, 8;
     4, 8, 0, 4, 0;
     0, 0, 8, 0, 8]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact orthogonality and sizes of the five coordinate-support classes. -/
theorem class_gram : classBasisᵀ * classBasis = diagGram := by decide +kernel

/-- Exact quadratic form for the sum of the four unnormalised Bell scores. -/
theorem contraction_gram : contractBasisᵀ * contractBasis = scoreGram := by
  decide +kernel

#print axioms class_gram
#print axioms contraction_gram

end CloningAlgebraicData


namespace CloningAlgebraicBridge
open Matrix
open scoped BigOperators
noncomputable section

lemma gram_norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    (∑ i, ((M *ᵥ v) i)^2) = dotProduct v ((Mᵀ * M) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

lemma gram_norm_int {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℤ) (G : Matrix n n ℤ) (hG : Mᵀ * M = G) (v : n → ℝ) :
    (∑ i, ((M.map (Int.castRingHom ℝ) *ᵥ v) i)^2) =
      dotProduct v (G.map (Int.castRingHom ℝ) *ᵥ v) := by
  rw [gram_norm]
  have hM : (M.map (Int.castRingHom ℝ))ᵀ * M.map (Int.castRingHom ℝ) =
      G.map (Int.castRingHom ℝ) := by
    change Mᵀ.map (Int.castRingHom ℝ) * M.map (Int.castRingHom ℝ) = _
    rw [← Matrix.map_mul, hG]
  rw [hM]

/-- The polynomial specifying the improved attainable probability. -/
def cubic (t : ℝ) : ℝ := t^3 - 14*t^2 + 47*t - 26

/-- Five class amplitudes of the unnormalised pure state. -/
def coefficients (t : ℝ) : Fin 5 → ℝ :=
  ![2*(t-1), t-1, t^2-9*t+4, 4, (t-1)*(t-9)]

def diagonalGram : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![2,8,4,4,4]
def scoreGram : Matrix (Fin 5) (Fin 5) ℝ :=
  !![8,16,4,4,0; 16,32,8,8,0; 4,8,12,0,8; 4,8,0,4,0; 0,0,8,0,8]

def normSquared (t : ℝ) : ℝ :=
  2*(2*(t-1))^2 + 8*(t-1)^2 + 4*(t^2-9*t+4)^2 + 4*4^2 + 4*((t-1)*(t-9))^2

lemma normSquared_pos (t : ℝ) : 0 < normSquared t := by
  unfold normSquared
  positivity

lemma diagonal_norm (t : ℝ) :
    dotProduct (coefficients t) (diagonalGram *ᵥ coefficients t) = normSquared t := by
  norm_num [coefficients, diagonalGram, normSquared, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ]
  ring

lemma coefficient_eigenvector {t : ℝ} (ht : cubic t = 0) :
    scoreGram *ᵥ coefficients t = t • (diagonalGram *ᵥ coefficients t) := by
  unfold cubic at ht
  ext i
  fin_cases i <;>
    norm_num [coefficients, scoreGram, diagonalGram, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul] <;>
    nlinarith only [ht]

lemma score_norm {t : ℝ} (ht : cubic t = 0) :
    dotProduct (coefficients t) (scoreGram *ᵥ coefficients t) = t * normSquared t := by
  rw [coefficient_eigenvector ht, dotProduct_smul, diagonal_norm, smul_eq_mul]

/-- A root exists in a narrow rational interval; only the intermediate value
 theorem and exact rational arithmetic are used. -/
theorem exists_cubic_root :
    ∃ t : ℝ, (9197042499 : ℝ)/1000000000 < t ∧ t < (9197042500 : ℝ)/1000000000 ∧ cubic t = 0 := by
  have hc : Continuous cubic := by unfold cubic; fun_prop
  have hlo : cubic ((9197042499 : ℝ)/1000000000) < 0 := by norm_num [cubic]
  have hhi : (0 : ℝ) < cubic ((9197042500 : ℝ)/1000000000) := by norm_num [cubic]
  obtain ⟨t, ht, heq⟩ :=
    intermediate_value_Ioo (by norm_num : (9197042499 : ℝ)/1000000000 ≤ (9197042500 : ℝ)/1000000000)
      hc.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht.1, ht.2, heq⟩


/-- Strict monotonicity above 9 identifies this root as the largest real root. -/
lemma cubic_strictMonoOn : StrictMonoOn cubic (Set.Ici (9 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x - 9 := sub_nonneg.mpr hx
  have hy0 : 0 ≤ y - 9 := sub_nonneg.mpr hy
  have hbr : 0 < 38 + 13*(x-9) + 13*(y-9) + (x-9)^2 +
      (x-9)*(y-9) + (y-9)^2 := by positivity
  have hp := mul_pos (sub_pos.mpr hxy) hbr
  have heq : cubic y - cubic x = (y-x) *
      (38 + 13*(x-9) + 13*(y-9) + (x-9)^2 + (x-9)*(y-9) + (y-9)^2) := by
    unfold cubic
    ring
  exact sub_pos.mp (heq.symm ▸ hp)

lemma cubic_root_greatest {t : ℝ} (ht9 : 9 ≤ t) (ht : cubic t = 0) :
    ∀ s : ℝ, cubic s = 0 → s ≤ t := by
  intro s hs
  by_contra h
  have hts : t < s := lt_of_not_ge h
  have hlt := cubic_strictMonoOn ht9 (ht9.trans hts.le) hts
  rw [ht, hs] at hlt
  exact lt_irrefl 0 hlt

#print axioms cubic_root_greatest

#print axioms coefficient_eigenvector
#print axioms exists_cubic_root

end
end CloningAlgebraicBridge

namespace CloningAlgebraicCertified
open Matrix CloningPermutationData CloningAlgebraicData
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder
noncomputable section

def realState (t : ℝ) : Ix → ℝ :=
  classBasis.map (Int.castRingHom ℝ) *ᵥ CloningAlgebraicBridge.coefficients t

def amplitudes (t : ℝ) (i : Ix) : ℂ := (realState t i : ℂ)
def realContraction (t : ℝ) : R × K → ℝ :=
  contractBasis.map (Int.castRingHom ℝ) *ᵥ CloningAlgebraicBridge.coefficients t

def density (t : ℝ) : Matrix Ix Ix ℂ :=
  CloningBridge.rho (amplitudes t) (CloningAlgebraicBridge.normSquared t)

def winningProbability (t : ℝ) : ℝ :=
  (∑ x : R, (Matrix.trace (CloningPermutationCertified.testProjector x *
    (CloningPermutationCertified.response x * density t *
      (CloningPermutationCertified.response x)ᴴ))).re) / 4

lemma diagGram_real : diagGram.map (Int.castRingHom ℝ) = CloningAlgebraicBridge.diagonalGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagGram, CloningAlgebraicBridge.diagonalGram, Matrix.map_apply, Matrix.diagonal_apply]

lemma scoreGram_real : scoreGram.map (Int.castRingHom ℝ) = CloningAlgebraicBridge.scoreGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scoreGram, CloningAlgebraicBridge.scoreGram, Matrix.map_apply]

lemma amplitudes_norm (t : ℝ) :
    ∑ i : Ix, Complex.normSq (amplitudes t i) = CloningAlgebraicBridge.normSquared t := by
  simp only [amplitudes, Complex.normSq_ofReal, ← pow_two]
  change (∑ i : Ix,
    ((classBasis.map (Int.castRingHom ℝ) *ᵥ CloningAlgebraicBridge.coefficients t) i)^2) = _
  rw [CloningAlgebraicBridge.gram_norm_int classBasis diagGram class_gram,
    diagGram_real, CloningAlgebraicBridge.diagonal_norm]

lemma density_posSemidef (t : ℝ) : (density t).PosSemidef :=
  CloningBridge.rho_posSemidef (amplitudes t) (CloningAlgebraicBridge.normSquared_pos t)
lemma density_trace (t : ℝ) : Matrix.trace (density t) = 1 :=
  CloningBridge.rho_trace (amplitudes t) (CloningAlgebraicBridge.normSquared_pos t) (amplitudes_norm t)

lemma response_mulVec (w : Ix → ℂ) (x r : R) (a b : L) :
    (CloningPermutationCertified.response x *ᵥ w) (r,a,b) =
      w (r, permA x a, permB x b) := by
  rw [CloningPermutationCertified.response, CloningBridge.localResponse_mulVec]
  simp [CloningPermutationCertified.unitaryA, CloningPermutationCertified.unitaryB,
    CloningPermutationCertified.complexify, gateA, gateB]

lemma realContraction_expand (t : ℝ) (x : R) (k : K) :
    (∑ r : R, realState t (r, permA x (pick x r k).2.1, permB x (pick x r k).2.2)) =
      realContraction t (x,k) := by
  simp only [realState, realContraction, Matrix.mulVec, dotProduct, Matrix.map_apply,
    contractBasis, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma contraction_exact (t : ℝ) (x : R) (k : K) :
    CloningBridge.bellContraction (pick x)
      (CloningPermutationCertified.response x *ᵥ amplitudes t) k =
      (realContraction t (x,k) : ℂ) := by
  unfold CloningBridge.bellContraction
  conv_lhs =>
    arg 2
    ext r
    rw [show pick x r k = (r,(pick x r k).2.1,(pick x r k).2.2) by rfl]
  simp only [response_mulVec, amplitudes, ← Complex.ofReal_sum]
  rw [realContraction_expand]

lemma contractions_norm {t : ℝ} (ht : CloningAlgebraicBridge.cubic t = 0) :
    (∑ x : R, ∑ k : K, Complex.normSq (CloningBridge.bellContraction (pick x)
      (CloningPermutationCertified.response x *ᵥ amplitudes t) k)) =
      t * CloningAlgebraicBridge.normSquared t := by
  simp_rw [contraction_exact, Complex.normSq_ofReal, ← pow_two]
  rw [← Fintype.sum_prod_type']
  change (∑ p : R × K,
    ((contractBasis.map (Int.castRingHom ℝ) *ᵥ CloningAlgebraicBridge.coefficients t) p)^2) = _
  rw [CloningAlgebraicBridge.gram_norm_int contractBasis scoreGram contraction_gram,
    scoreGram_real, CloningAlgebraicBridge.score_norm ht]

/-- Exact algebraic evaluation of the quantum Born-rule expression. -/
theorem winningProbability_eq {t : ℝ} (ht : CloningAlgebraicBridge.cubic t = 0) :
    winningProbability t = t / 16 := by
  simp only [winningProbability, density, CloningPermutationCertified.testProjector,
    CloningBridge.bell_score]
  rw [← Finset.sum_div, contractions_norm ht]
  field_simp [ne_of_gt (CloningAlgebraicBridge.normSquared_pos t)]
  <;> ring

/-- An algebraic probability is attained by a legal finite-dimensional strategy.
No assertion of optimality over all strategies is made. -/
theorem attainable_cubic_value :
    ∃ t : ℝ, (9197042499 : ℝ)/1000000000 < t ∧ t < (9197042500 : ℝ)/1000000000 ∧
      CloningAlgebraicBridge.cubic t = 0 ∧
      (∀ s : ℝ, CloningAlgebraicBridge.cubic s = 0 → s ≤ t) ∧
      (density t).PosSemidef ∧ Matrix.trace (density t) = 1 ∧
      (∀ x : R, (CloningPermutationCertified.unitaryA x)ᴴ *
          CloningPermutationCertified.unitaryA x = 1 ∧
        (CloningPermutationCertified.unitaryB x)ᴴ *
          CloningPermutationCertified.unitaryB x = 1) ∧
      winningProbability t = t / 16 ∧
      (5748 : ℝ)/10000 < winningProbability t ∧
      (73843 : ℝ)/128464 < winningProbability t := by
  obtain ⟨t, hlo, hhi, ht⟩ := CloningAlgebraicBridge.exists_cubic_root
  refine ⟨t, hlo, hhi, ht,
    CloningAlgebraicBridge.cubic_root_greatest (by linarith) ht,
    density_posSemidef t, density_trace t, ?_, winningProbability_eq ht, ?_, ?_⟩
  · intro x
    exact ⟨CloningPermutationCertified.unitaryA_isUnitary x,
      CloningPermutationCertified.unitaryB_isUnitary x⟩
  · rw [winningProbability_eq ht]
    linarith
  · rw [winningProbability_eq ht]
    linarith

#print axioms winningProbability_eq
#print axioms attainable_cubic_value

end
end CloningAlgebraicCertified
