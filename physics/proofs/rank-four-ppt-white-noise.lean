import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Complete certificate for the rank-four three-qubit PPT white-noise question,
with the exact2/5noise threshold for the explicit state.

Base counterexample certificate: @dzako, PR220627, commit
c4757e02bb02fe5df4563bc0b62165f3dc6d7d80, Apache2.0.
Original proposed statement definitions: @tarnhold, PR218067.
Known state family: Cianciaruso, Bromley and Adesso (2016),
doi:10.1038/npjqi.2016.30.

Changes in this version: explicit product-state convex decomposition, all-noise
separability equivalence, and attained least-threshold theorem.
No mathematical novelty or upstream acceptance is claimed.
-/


/-!
Base disproof certificate by @dzako, using the statement definitions of @tarnhold
(PR 218067). The counterexample family is known from Cianciaruso, Bromley and
Adesso, Accessible quantification of multiparticle entanglement (2016),
doi:10.1038/npjqi.2016.30; @JoseBrox also identified the negative answer in
statement PR 218909. This file does not claim mathematical novelty.

rho = (I + (2 XXX + 2 YYY + ZZZ)/3)/8.
It is a rank-four PPT density matrix. Every fully separable state has
correlation XXX+YYY+ZZZ at most one, while its required white-noise mixture
has correlation 5/(3 sqrt(2)) > 1.
-/

/-!
Formal statement of the physics problem rank-four-ppt-white-noise:
White-noise robustness of rank-four three-qubit PPT states
https://lefttosolve.com/physics/p/rank-four-ppt-white-noise

Let $H = (\mathbb{C}^2)^{\otimes 3}$ with the computational product basis indexed by
$i \in \{0, 1\}^3$. For a matrix $\rho$ on $H$ and $r \in \{1, 2, 3\}$, define its
partial transpose on qubit $r$ by
$\rho^{\Gamma_r}_{i,j} = \rho_{i[r \leftarrow j_r],\, j[r \leftarrow i_r]}$.
A density matrix is PPT across all three cuts if $\rho$ and each $\rho^{\Gamma_r}$
are Hermitian positive semidefinite and $\operatorname{Tr}(\rho) = 1$.

A matrix is fully separable if it is a finite convex combination of projectors
$|a \otimes b \otimes c\rangle\langle a \otimes b \otimes c|$ with
$a, b, c \in \mathbb{C}^2$ unit vectors. For $0 \le \lambda \le 1$, mix in white
noise by forming $(1 - \lambda)\rho + \lambda I_8 / 8$.

Question: For every PPT density matrix $\rho$ on $H$ of rank exactly four, is
$(1 - \lambda_0)\rho + \lambda_0 I_8 / 8$ fully separable at
$\lambda_0 = 1 - 1/\sqrt{2}$?

Written by @tarnhold.
-/

namespace OMA.Physics.rank_four_ppt_white_noise

open scoped Matrix ComplexOrder

/-- Computational product basis index $i \in \{0, 1\}^3$ for $(\mathbb{C}^2)^{\otimes 3}$. -/
abbrev Qubit3 := Fin 3 → Fin 2

/-- Partial transpose of a three-qubit matrix $\rho$ on qubit $r \in \mathrm{Fin}\, 3$:
$\rho^{\Gamma_r}_{i,j} = \rho_{i[r \leftarrow j_r],\, j[r \leftarrow i_r]}$. -/
def partialTranspose (r : Fin 3) (ρ : Matrix Qubit3 Qubit3 ℂ) :
    Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun i j => ρ (Function.update i r (j r)) (Function.update j r (i r))

/-- A three-qubit density matrix is PPT across all three single-qubit cuts if $\rho$
and each $\rho^{\Gamma_r}$ are Hermitian positive semidefinite and $\operatorname{Tr}(\rho) = 1$. -/
def IsPPTDensityMatrix (ρ : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ r : Fin 3, (partialTranspose r ρ).PosSemidef

/-- A unit vector in $\mathbb{C}^2$ under the standard inner product. -/
def IsUnitVec2 (v : Fin 2 → ℂ) : Prop :=
  ∑ k : Fin 2, ‖v k‖ ^ 2 = 1

/-- The pure product state $|a \otimes b \otimes c\rangle$ on $(\mathbb{C}^2)^{\otimes 3}$. -/
def productVec (a b c : Fin 2 → ℂ) : Qubit3 → ℂ :=
  fun i => a (i 0) * b (i 1) * c (i 2)

/-- The rank-one projector $|a \otimes b \otimes c\rangle\langle a \otimes b \otimes c|$. -/
def productProjector (a b c : Fin 2 → ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun i j => productVec a b c i * star (productVec a b c j)

/-- The set of pure three-qubit product state projectors
$|a \otimes b \otimes c\rangle\langle a \otimes b \otimes c|$ for unit vectors
$a, b, c \in \mathbb{C}^2$. -/
def pureProductProjectors : Set (Matrix Qubit3 Qubit3 ℂ) :=
  {P | ∃ a b c : Fin 2 → ℂ,
    IsUnitVec2 a ∧ IsUnitVec2 b ∧ IsUnitVec2 c ∧ P = productProjector a b c}

/-- A three-qubit matrix is fully separable if it is a finite convex combination of
pure three-qubit product state projectors. -/
def IsFullySeparable (M : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  M ∈ convexHull ℝ pureProductProjectors

/-- The white-noise mixture $(1 - \lambda)\rho + \lambda I_8 / 8$. -/
noncomputable def whiteNoiseMix (lam : ℝ) (ρ : Matrix Qubit3 Qubit3 ℂ) :
    Matrix Qubit3 Qubit3 ℂ :=
  ((1 - lam : ℝ) : ℂ) • ρ + ((lam / 8 : ℝ) : ℂ) • (1 : Matrix Qubit3 Qubit3 ℂ)

/-- The threshold parameter $\lambda_0 = 1 - 1/\sqrt{2}$. -/
noncomputable def lambda0 : ℝ := 1 - (Real.sqrt 2)⁻¹


set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def bitsEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ Qubit3 where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun i := (i 0, i 1, i 2)
  left_inv p := by rcases p with ⟨a,b,c⟩; rfl
  right_inv i := by ext k; fin_cases k <;> rfl

lemma sum_bits {R : Type*} [AddCommMonoid R] (f : Qubit3 → R) :
    ∑ i, f i = f ![0,0,0] + f ![0,0,1] + f ![0,1,0] + f ![0,1,1] +
      f ![1,0,0] + f ![1,0,1] + f ![1,1,0] + f ![1,1,1] := by
  rw [← Fintype.sum_equiv bitsEquiv (fun p => f (bitsEquiv p)) f (fun _ => rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, bitsEquiv, add_assoc]

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I;Complex.I,0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
def triple (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  fun i j => P (i 0) (j 0) * P (i 1) (j 1) * P (i 2) (j 2)
noncomputable def rho : Matrix Qubit3 Qubit3 ℂ :=
  (1 / 8 : ℂ) • (1 + (2 / 3 : ℂ) • triple pauliX +
    (2 / 3 : ℂ) • triple pauliY + (1 / 3 : ℂ) • triple pauliZ)

lemma triple_hermitian (P : Matrix (Fin 2) (Fin 2) ℂ)
    (h : P.conjTranspose = P) : (triple P).conjTranspose = triple P := by
  apply Matrix.ext
  intro i j
  change star (P (j 0) (i 0) * P (j 1) (i 1) * P (j 2) (i 2)) = _
  have h0 : star (P (j 0) (i 0)) = P (i 0) (j 0) := congrFun (congrFun h (i 0)) (j 0)
  have h1 : star (P (j 1) (i 1)) = P (i 1) (j 1) := congrFun (congrFun h (i 1)) (j 1)
  have h2 : star (P (j 2) (i 2)) = P (i 2) (j 2) := congrFun (congrFun h (i 2)) (j 2)
  simp only [star_mul, h0, h1, h2, triple]
  ring

lemma pauliX_hermitian : pauliX.conjTranspose = pauliX := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.conjTranspose_apply]

lemma pauliY_hermitian : pauliY.conjTranspose = pauliY := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliY, Matrix.conjTranspose_apply]

lemma pauliZ_hermitian : pauliZ.conjTranspose = pauliZ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.conjTranspose_apply]

lemma rho_hermitian : rho.conjTranspose = rho := by
  simp only [rho, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, triple_hermitian _ pauliX_hermitian,
    triple_hermitian _ pauliY_hermitian, triple_hermitian _ pauliZ_hermitian]
  norm_num

lemma rho_square : rho * rho = (1 / 4 : ℂ) • rho := by
  ext i j
  obtain ⟨⟨i0,i1,i2⟩,rfl⟩ := bitsEquiv.surjective i
  obtain ⟨⟨j0,j1,j2⟩,rfl⟩ := bitsEquiv.surjective j
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
    norm_num [bitsEquiv, Matrix.mul_apply, sum_bits, rho, triple, pauliX, pauliY, pauliZ,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.I_sq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.reduceFinMk] <;>
      ring_nf <;> norm_num [Complex.I_sq]

lemma rho_trace : rho.trace = 1 := by
  norm_num [Matrix.trace, Matrix.diag, sum_bits, rho, triple, pauliX, pauliY,
    pauliZ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.reduceFinMk]

lemma rho_posSemidef : rho.PosSemidef := by
  have hg : ((2 : ℂ) • rho).conjTranspose * ((2 : ℂ) • rho) = rho := by
    rw [Matrix.conjTranspose_smul, rho_hermitian, Matrix.smul_mul, Matrix.mul_smul,
      rho_square, smul_smul, smul_smul]
    norm_num
  rw [← hg]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma rho_partialTranspose (r : Fin 3) : partialTranspose r rho = rho.transpose := by
  have pt_one : partialTranspose r (1 : Matrix Qubit3 Qubit3 ℂ) = 1 := by
    apply Matrix.ext
    intro i j
    have he : Function.update i r (j r) = Function.update j r (i r) ↔ i = j := by
      constructor
      · intro h
        funext k
        by_cases hk : k = r
        · subst k
          have hh := congrFun h r
          simpa using hh.symm
        · have hh := congrFun h k
          simpa [Function.update_of_ne hk] using hh
      · rintro rfl
        rfl
    simp [partialTranspose, Matrix.one_apply, he]
  have pt_add (A B : Matrix Qubit3 Qubit3 ℂ) :
      partialTranspose r (A+B) = partialTranspose r A + partialTranspose r B := rfl
  have pt_smul (t : ℂ) (A : Matrix Qubit3 Qubit3 ℂ) :
      partialTranspose r (t • A) = t • partialTranspose r A := rfl
  have pt_triple (P : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ)
      (hp : ∀ i j, P j i = s * P i j) : partialTranspose r (triple P) = s • triple P := by
    apply Matrix.ext
    intro i j
    fin_cases r
    · change P (j 0) (i 0) * P (i 1) (j 1) * P (i 2) (j 2) = s * _
      rw [hp (i 0) (j 0)]
      dsimp [triple]
      ring
    · change P (i 0) (j 0) * P (j 1) (i 1) * P (i 2) (j 2) = s * _
      rw [hp (i 1) (j 1)]
      dsimp [triple]
      ring
    · change P (i 0) (j 0) * P (i 1) (j 1) * P (j 2) (i 2) = s * _
      rw [hp (i 2) (j 2)]
      dsimp [triple]
      ring
  have hx : ∀ i j, pauliX j i = (1 : ℂ) * pauliX i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [pauliX]
  have hy : ∀ i j, pauliY j i = (-1 : ℂ) * pauliY i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [pauliY]
  have hz : ∀ i j, pauliZ j i = (1 : ℂ) * pauliZ i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [pauliZ]
  have tx : (triple pauliX).transpose = triple pauliX := by
    apply Matrix.ext; intro i j
    change pauliX (j 0) (i 0) * pauliX (j 1) (i 1) * pauliX (j 2) (i 2) = _
    rw [hx (i 0) (j 0), hx (i 1) (j 1), hx (i 2) (j 2)]
    simp [triple]
  have ty : (triple pauliY).transpose = -triple pauliY := by
    apply Matrix.ext; intro i j
    change pauliY (j 0) (i 0) * pauliY (j 1) (i 1) * pauliY (j 2) (i 2) = _
    rw [hy (i 0) (j 0), hy (i 1) (j 1), hy (i 2) (j 2)]
    simp [triple]
  have tz : (triple pauliZ).transpose = triple pauliZ := by
    apply Matrix.ext; intro i j
    change pauliZ (j 0) (i 0) * pauliZ (j 1) (i 1) * pauliZ (j 2) (i 2) = _
    rw [hz (i 0) (j 0), hz (i 1) (j 1), hz (i 2) (j 2)]
    simp [triple]
  simp only [rho, pt_smul, pt_add, pt_one, pt_triple pauliX 1 hx,
    pt_triple pauliY (-1) hy, pt_triple pauliZ 1 hz,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, tx, ty, tz,
    one_smul, neg_one_smul]

lemma rho_ppt : IsPPTDensityMatrix rho := by
  refine ⟨rho_posSemidef, rho_trace, ?_⟩
  intro r
  rw [rho_partialTranspose]
  exact rho_posSemidef.transpose

open LinearMap in
lemma projection_rank_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (h : A * A = A) : (A.rank : ℂ) = A.trace := by
  have hi : IsIdempotentElem A.mulVecLin := by
    change A.mulVecLin.comp A.mulVecLin = A.mulVecLin
    rw [← Matrix.mulVecLin_mul, h]
  have ht := hi.isProj_range.trace
  simpa only [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, Matrix.rank] using ht.symm

lemma rho_rank : rho.rank = 4 := by
  have hid : ((4 : ℂ) • rho) * ((4 : ℂ) • rho) = (4 : ℂ) • rho := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rho_square, smul_smul, smul_smul]
    norm_num
  have ht := projection_rank_trace ((4 : ℂ) • rho) hid
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors rho (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    Matrix.trace_smul, rho_trace] at ht
  norm_num at ht
  exact_mod_cast ht

def bloch (v : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (star (v 0) * v 1).re, 2 * (star (v 0) * v 1).im,
    Complex.normSq (v 0) - Complex.normSq (v 1)]

lemma bloch_sq (v : Fin 2 → ℂ) (h : IsUnitVec2 v) : ∑ k, bloch v k ^ 2 = 1 := by
  have hn : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
    simpa [IsUnitVec2, Fin.sum_univ_two, Complex.sq_norm] using h
  calc
    ∑ k, bloch v k ^ 2 = (Complex.normSq (v 0) + Complex.normSq (v 1)) ^ 2 := by
      simp [bloch, Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im]
      <;> ring
    _ = 1 := by rw [hn]; norm_num

lemma triple_bound (a b c : Fin 3 → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hc : ∑ i, c i ^ 2 = 1) : ∑ i, a i * (b i * c i) ≤ 1 := by
  have cb : ∀ i, c i ^ 2 ≤ 1 := by
    intro i
    rw [← hc]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  have bc : (∑ i, (b i * c i) ^ 2) ≤ 1 := by
    calc
      _ ≤ ∑ i, b i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (cb i)
      _ = 1 := hb
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => b i * c i)
  simp only [ha, one_mul] at hcs
  have hs : (∑ i, a i * (b i * c i)) ^ 2 ≤ 1 := hcs.trans bc
  nlinarith [sq_nonneg ((∑ i, a i * (b i * c i)) - 1)]

def expect2 (P : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, P i j * a j * star (a i)

lemma expect2_X (v : Fin 2 → ℂ) : expect2 pauliX v = (bloch v 0 : ℂ) := by
  apply Complex.ext <;>
    simp [expect2, pauliX, bloch, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

lemma expect2_Y (v : Fin 2 → ℂ) : expect2 pauliY v = (bloch v 1 : ℂ) := by
  apply Complex.ext <;>
    simp [expect2, pauliY, bloch, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

lemma expect2_Z (v : Fin 2 → ℂ) : expect2 pauliZ v = (bloch v 2 : ℂ) := by
  apply Complex.ext <;>
    simp [expect2, pauliZ, bloch, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, Complex.normSq_apply, Matrix.cons_val_two] <;> ring

lemma triple_product_trace (P : Matrix (Fin 2) (Fin 2) ℂ) (a b c : Fin 2 → ℂ) :
    ((triple P) * productProjector a b c).trace =
      expect2 P a * expect2 P b * expect2 P c := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_bits, triple,
    productProjector, productVec, expect2, Fin.sum_univ_two, star_mul]
  <;> ring

def corr (M : Matrix Qubit3 Qubit3 ℂ) : ℝ :=
  (((triple pauliX) * M).trace + ((triple pauliY) * M).trace +
    ((triple pauliZ) * M).trace).re

lemma corr_add (M N : Matrix Qubit3 Qubit3 ℂ) : corr (M + N) = corr M + corr N := by
  simp [corr, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  <;> ring

lemma corr_smul (t : ℝ) (M : Matrix Qubit3 Qubit3 ℂ) : corr (t • M) = t * corr M := by
  simp [corr, Matrix.mul_smul, Matrix.trace_smul, Complex.add_re]
  <;> ring

lemma corr_product (a b c : Fin 2 → ℂ) :
    corr (productProjector a b c) = ∑ i, bloch a i * (bloch b i * bloch c i) := by
  simp [corr, triple_product_trace, expect2_X, expect2_Y, expect2_Z,
    Fin.sum_univ_succ, mul_assoc, add_assoc]

lemma separable_corr {M : Matrix Qubit3 Qubit3 ℂ} (h : IsFullySeparable M) : corr M ≤ 1 := by
  have hp : pureProductProjectors ⊆ {N | corr N ≤ 1} := by
    rintro N ⟨a,b,c,ha,hb,hc,rfl⟩
    change corr (productProjector a b c) ≤ 1
    rw [corr_product]
    exact triple_bound _ _ _ (bloch_sq _ ha) (bloch_sq _ hb) (bloch_sq _ hc)
  have hconv : Convex ℝ {N : Matrix Qubit3 Qubit3 ℂ | corr N ≤ 1} := by
    intro A hA B hB a b ha hb hab
    change corr (a • A + b • B) ≤ 1
    rw [corr_add, corr_smul, corr_smul]
    change corr A ≤ 1 at hA
    change corr B ≤ 1 at hB
    nlinarith
  exact convexHull_min hp hconv h

lemma corr_rho : corr rho = 5 / 3 := by
  norm_num [corr, Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_bits, rho, triple,
    pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.reduceFinMk,
    Complex.add_re, Complex.mul_re, Complex.mul_im]
  <;> ring_nf

lemma corr_identity : corr (1 : Matrix Qubit3 Qubit3 ℂ) = 0 := by
  norm_num [corr, Matrix.trace, Matrix.diag, sum_bits, triple,
    pauliX, pauliY, pauliZ, Matrix.cons_val_two]

lemma real_smul_matrix (r : ℝ) (M : Matrix Qubit3 Qubit3 ℂ) : (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

lemma corr_noisy : corr (whiteNoiseMix lambda0 rho) = (Real.sqrt 2)⁻¹ * (5 / 3) := by
  rw [whiteNoiseMix, real_smul_matrix, real_smul_matrix, corr_add, corr_smul,
    corr_smul, corr_rho, corr_identity]
  simp [lambda0]

lemma noisy_not_separable : ¬ IsFullySeparable (whiteNoiseMix lambda0 rho) := by
  intro h
  have hb := separable_corr h
  rw [corr_noisy] at hb
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hm := mul_le_mul_of_nonneg_left hb hp.le
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt hp
  field_simp [hn] at hm
  nlinarith


theorem explicit_counterexample :
    ∃ R : Matrix Qubit3 Qubit3 ℂ,
      IsPPTDensityMatrix R ∧ R.rank = 4 ∧
        ¬ IsFullySeparable (whiteNoiseMix lambda0 R) :=
  ⟨rho, rho_ppt, rho_rank, noisy_not_separable⟩

theorem main : ¬ (∀ R : Matrix Qubit3 Qubit3 ℂ,
    IsPPTDensityMatrix R → R.rank = 4 →
      IsFullySeparable (whiteNoiseMix lambda0 R)) := by
  intro h
  exact noisy_not_separable (h rho rho_ppt rho_rank)

end OMA.Physics.rank_four_ppt_white_noise

#print axioms OMA.Physics.rank_four_ppt_white_noise.main


/-!
Exact noise threshold for the explicitly given rank-four PPT state.
The state and base separating witness are attributed in PPTBase.lean.
This file extends the fixed-visibility counterexample to every real noise parameter.
-/
namespace OMA.Physics.rank_four_ppt_white_noise

lemma corr_whiteNoiseMix (lam : ℝ) :
    corr (whiteNoiseMix lam rho) = (1 - lam) * (5 / 3) := by
  rw [whiteNoiseMix, real_smul_matrix, real_smul_matrix, corr_add, corr_smul,
    corr_smul, corr_rho, corr_identity]
  ring

lemma two_fifths_le_of_noise_separable {lam : ℝ}
    (h : IsFullySeparable (whiteNoiseMix lam rho)) : (2 / 5 : ℝ) ≤ lam := by
  have hw := separable_corr h
  rw [corr_whiteNoiseMix] at hw
  linarith

lemma noise_entangled_below_two_fifths {lam : ℝ} (h : lam < (2 / 5 : ℝ)) :
    ¬ IsFullySeparable (whiteNoiseMix lam rho) := by
  intro hs
  exact (not_le_of_gt h) (two_fifths_le_of_noise_separable hs)

lemma lambda0_mem_unitInterval : 0 ≤ lambda0 ∧ lambda0 ≤ 1 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hge : 1 ≤ Real.sqrt 2 := by nlinarith
  have hi : (Real.sqrt 2)⁻¹ ≤ (1 : ℝ) := by
    exact inv_le_one_of_one_le₀ hge
  have hi0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr hp.le
  dsimp [lambda0]
  constructor <;> linarith

lemma lambda0_lt_two_fifths : lambda0 < (2 / 5 : ℝ) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hmul : (3 / 5 : ℝ) * Real.sqrt 2 < 1 := by nlinarith
  have hi : (3 / 5 : ℝ) < (Real.sqrt 2)⁻¹ := by
    simpa using (lt_inv_mul_iff₀' hp).2 hmul
  dsimp [lambda0]
  linarith

end OMA.Physics.rank_four_ppt_white_noise

#print axioms OMA.Physics.rank_four_ppt_white_noise.two_fifths_le_of_noise_separable
#print axioms OMA.Physics.rank_four_ppt_white_noise.noise_entangled_below_two_fifths



/-!
Exact separable side of the white-noise threshold for the attributed M₃ state.

The state family is from Cianciaruso, Bromley and Adesso (2016),
doi:10.1038/npjqi.2016.30. The counterexample and definitions in PPTBase are
credited there to @dzako and @tarnhold. This file supplies an explicit convex
decomposition into unit product projectors; it makes no historical novelty claim.
-/

namespace OMA.Physics.rank_four_ppt_white_noise

open scoped Matrix ComplexOrder

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev ThreeQubitMatrix := Matrix Qubit3 Qubit3 ℂ
abbrev OneQubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def qubitProjector (v : Fin 2 → ℂ) : OneQubitMatrix :=
  fun i j => v i * star (v j)

def tensorThree (A B C : OneQubitMatrix) : ThreeQubitMatrix :=
  fun i j => A (i 0) (j 0) * B (i 1) (j 1) * C (i 2) (j 2)

noncomputable def equatorialVector (z : ℂ) : Fin 2 → ℂ :=
  ![(Real.sqrt (1 / 2) : ℂ), (Real.sqrt (1 / 2) : ℂ) * z]

def ketZero : Fin 2 → ℂ := ![1, 0]
def ketOne : Fin 2 → ℂ := ![0, 1]

lemma equatorialVector_unit (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnitVec2 (equatorialVector z) := by
  have hs : (Real.sqrt (1 / 2)) ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  simp [IsUnitVec2, equatorialVector, Fin.sum_univ_two, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, hz, hs]
  norm_num

lemma ketZero_unit : IsUnitVec2 ketZero := by
  norm_num [IsUnitVec2, ketZero, Fin.sum_univ_two]

lemma ketOne_unit : IsUnitVec2 ketOne := by
  norm_num [IsUnitVec2, ketOne, Fin.sum_univ_two]

lemma equatorialVector_projector (z : ℂ) :
    qubitProjector (equatorialVector z) =
      (1 / 2 : ℂ) • !![1, star z; z, z * star z] := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
  have hi : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, hs]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitProjector, equatorialVector, star_mul, Matrix.smul_apply]
  all_goals ring_nf
  all_goals rw [hi]
  all_goals ring

lemma xPlus_projector : qubitProjector (equatorialVector 1) =
    (1 / 2 : ℂ) • (1 + pauliX) := by
  rw [equatorialVector_projector]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.one_apply]

lemma xMinus_projector : qubitProjector (equatorialVector (-1)) =
    (1 / 2 : ℂ) • (1 - pauliX) := by
  rw [equatorialVector_projector]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.one_apply]

lemma yPlus_projector : qubitProjector (equatorialVector Complex.I) =
    (1 / 2 : ℂ) • (1 + pauliY) := by
  rw [equatorialVector_projector]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliY, Matrix.one_apply, Complex.I_sq]

lemma yMinus_projector : qubitProjector (equatorialVector (-Complex.I)) =
    (1 / 2 : ℂ) • (1 - pauliY) := by
  rw [equatorialVector_projector]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliY, Matrix.one_apply, Complex.I_sq]

lemma zPlus_projector : qubitProjector ketZero = (1 / 2 : ℂ) • (1 + pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitProjector, ketZero, pauliZ, Matrix.one_apply]

lemma zMinus_projector : qubitProjector ketOne = (1 / 2 : ℂ) • (1 - pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitProjector, ketOne, pauliZ, Matrix.one_apply]

lemma productProjector_tensor (a b c : Fin 2 → ℂ) :
    productProjector a b c =
      tensorThree (qubitProjector a) (qubitProjector b) (qubitProjector c) := by
  ext i j
  simp [productProjector, productVec, tensorThree, qubitProjector, star_mul]
  ring

lemma triple_identity : triple (1 : OneQubitMatrix) = (1 : ThreeQubitMatrix) := by
  ext i j
  obtain ⟨⟨i0, i1, i2⟩, rfl⟩ := bitsEquiv.surjective i
  obtain ⟨⟨j0, j1, j2⟩, rfl⟩ := bitsEquiv.surjective j
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
    norm_num [bitsEquiv, triple, Matrix.one_apply, Matrix.cons_val_two, Fin.reduceFinMk]

lemma pure_product_separable (a b c : Fin 2 → ℂ)
    (ha : IsUnitVec2 a) (hb : IsUnitVec2 b) (hc : IsUnitVec2 c) :
    IsFullySeparable (productProjector a b c) :=
  subset_convexHull ℝ pureProductProjectors ⟨a, b, c, ha, hb, hc, rfl⟩

lemma separable_four (A B C D : ThreeQubitMatrix)
    (hA : IsFullySeparable A) (hB : IsFullySeparable B)
    (hC : IsFullySeparable C) (hD : IsFullySeparable D)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) :
    IsFullySeparable (a • A + b • B + c • C + d • D) := by
  let w : Fin 4 → ℝ := ![a, b, c, d]
  let M : Fin 4 → ThreeQubitMatrix := ![A, B, C, D]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w, ha, hb, hc, hd]
  have hsum : ∑ i, w i = 1 := by
    simpa [w, Fin.sum_univ_succ, add_assoc] using hs
  have hM : ∀ i ∈ (Finset.univ : Finset (Fin 4)), M i ∈ convexHull ℝ pureProductProjectors := by
    intro i _
    fin_cases i
    · simpa [M, IsFullySeparable] using hA
    · simpa [M, IsFullySeparable] using hB
    · simpa [M, IsFullySeparable] using hC
    · simpa [M, IsFullySeparable] using hD
  have h := (convex_convexHull ℝ pureProductProjectors).sum_mem hw hsum hM
  simpa [M, w, Fin.sum_univ_succ, IsFullySeparable, add_assoc] using h

noncomputable def axisState (P : OneQubitMatrix) : ThreeQubitMatrix :=
  (1 / 8 : ℂ) • (1 + triple P)

noncomputable def whiteState : ThreeQubitMatrix := (1 / 8 : ℂ) • 1

lemma axisState_decomposition (P : OneQubitMatrix) (a b : Fin 2 → ℂ)
    (ha : qubitProjector a = (1 / 2 : ℂ) • (1 + P))
    (hb : qubitProjector b = (1 / 2 : ℂ) • (1 - P)) :
    (1 / 4 : ℝ) • productProjector a a a +
      (1 / 4 : ℝ) • productProjector a b b +
      (1 / 4 : ℝ) • productProjector b a b +
      (1 / 4 : ℝ) • productProjector b b a = axisState P := by
  simp_rw [productProjector_tensor, ha, hb]
  rw [axisState, ← triple_identity]
  ext i j
  simp [tensorThree, triple, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Complex.real_smul]
  ring

lemma axisState_separable (P : OneQubitMatrix) (a b : Fin 2 → ℂ)
    (hau : IsUnitVec2 a) (hbu : IsUnitVec2 b)
    (ha : qubitProjector a = (1 / 2 : ℂ) • (1 + P))
    (hb : qubitProjector b = (1 / 2 : ℂ) • (1 - P)) :
    IsFullySeparable (axisState P) := by
  rw [← axisState_decomposition P a b ha hb]
  apply separable_four
  · exact pure_product_separable _ _ _ hau hau hau
  · exact pure_product_separable _ _ _ hau hbu hbu
  · exact pure_product_separable _ _ _ hbu hau hbu
  · exact pure_product_separable _ _ _ hbu hbu hau
  all_goals norm_num

lemma axisStateX_separable : IsFullySeparable (axisState pauliX) := by
  apply axisState_separable pauliX (equatorialVector 1) (equatorialVector (-1))
  · exact equatorialVector_unit _ (by norm_num)
  · exact equatorialVector_unit _ (by norm_num)
  · exact xPlus_projector
  · exact xMinus_projector

lemma axisStateY_separable : IsFullySeparable (axisState pauliY) := by
  apply axisState_separable pauliY (equatorialVector Complex.I) (equatorialVector (-Complex.I))
  · exact equatorialVector_unit _ (by norm_num)
  · exact equatorialVector_unit _ (by norm_num)
  · exact yPlus_projector
  · exact yMinus_projector

lemma axisStateZ_separable : IsFullySeparable (axisState pauliZ) :=
  axisState_separable _ _ _ ketZero_unit ketOne_unit zPlus_projector zMinus_projector

lemma axisStateNegZ_separable : IsFullySeparable (axisState (-pauliZ)) := by
  apply axisState_separable (-pauliZ) ketOne ketZero ketOne_unit ketZero_unit
  · simpa only [sub_eq_add_neg] using zMinus_projector
  · simpa only [sub_neg_eq_add] using zPlus_projector

lemma whiteState_separable : IsFullySeparable whiteState := by
  have h := (convex_convexHull ℝ pureProductProjectors)
    axisStateZ_separable axisStateNegZ_separable
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • axisState pauliZ + (1 / 2 : ℝ) • axisState (-pauliZ) = whiteState := by
    ext i j
    simp [axisState, whiteState, triple, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul]
    ring
  rw [he] at h
  exact h

theorem noise_separable_of_two_fifths_le {lam : ℝ}
    (h : 2 / 5 ≤ lam) (h1 : lam ≤ 1) : IsFullySeparable (whiteNoiseMix lam rho) := by
  have hdec :
      (2 * (1 - lam) / 3 : ℝ) • axisState pauliX +
      (2 * (1 - lam) / 3 : ℝ) • axisState pauliY +
      ((1 - lam) / 3 : ℝ) • axisState pauliZ +
      ((5 * lam - 2) / 3 : ℝ) • whiteState = whiteNoiseMix lam rho := by
    ext i j
    simp [axisState, whiteState, whiteNoiseMix, rho, Matrix.smul_apply,
      Matrix.add_apply, Complex.real_smul]
    ring
  rw [← hdec]
  apply separable_four _ _ _ _ axisStateX_separable axisStateY_separable
    axisStateZ_separable whiteState_separable
  · linarith
  · linarith
  · linarith
  · linarith
  · ring

#print axioms noise_separable_of_two_fifths_le

end OMA.Physics.rank_four_ppt_white_noise



/-!
The complete exact-threshold result, for genuine finite complex density matrices
and finite convex combinations of unit three-qubit product projectors.
See PPTBase.lean and README.md for prior-work attribution.
-/
namespace OMA.Physics.rank_four_ppt_white_noise

/-- In the physical noise range, separability occurs exactly at and above 2/5. -/
theorem exact_noise_threshold {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsFullySeparable (whiteNoiseMix lam rho) ↔ (2 / 5 : ℝ) ≤ lam := by
  constructor
  · exact two_fifths_le_of_noise_separable
  · intro h
    exact noise_separable_of_two_fifths_le h h1

/-- The word threshold denotes an attained least noise level, not just a bound. -/
theorem noise_threshold_isLeast :
    IsLeast {lam : ℝ | 0 ≤ lam ∧ lam ≤ 1 ∧
      IsFullySeparable (whiteNoiseMix lam rho)} (2 / 5 : ℝ) := by
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    exact noise_separable_of_two_fifths_le (le_refl _) (by norm_num)
  · intro lam hlam
    exact two_fifths_le_of_noise_separable hlam.2.2

/-- One explicit state satisfies every physical hypothesis and has threshold 2/5. -/
theorem certified_counterexample_with_exact_threshold :
    IsPPTDensityMatrix rho ∧ rho.rank = 4 ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
        (IsFullySeparable (whiteNoiseMix lam rho) ↔ (2 / 5 : ℝ) ≤ lam)) ∧
      ¬ IsFullySeparable (whiteNoiseMix lambda0 rho) := by
  exact ⟨rho_ppt, rho_rank, fun _ h0 h1 => exact_noise_threshold h0 h1,
    noisy_not_separable⟩

end OMA.Physics.rank_four_ppt_white_noise

namespace OMA

theorem disproof_rank_four_ppt_white_noise :
    ¬ (∀ R : Matrix Physics.rank_four_ppt_white_noise.Qubit3
        Physics.rank_four_ppt_white_noise.Qubit3 ℂ,
      Physics.rank_four_ppt_white_noise.IsPPTDensityMatrix R → R.rank = 4 →
      Physics.rank_four_ppt_white_noise.IsFullySeparable
        (Physics.rank_four_ppt_white_noise.whiteNoiseMix
          Physics.rank_four_ppt_white_noise.lambda0 R)) :=
  Physics.rank_four_ppt_white_noise.main

end OMA

#print axioms OMA.disproof_rank_four_ppt_white_noise
#print axioms OMA.Physics.rank_four_ppt_white_noise.exact_noise_threshold
#print axioms OMA.Physics.rank_four_ppt_white_noise.noise_threshold_isLeast
#print axioms OMA.Physics.rank_four_ppt_white_noise.certified_counterexample_with_exact_threshold
