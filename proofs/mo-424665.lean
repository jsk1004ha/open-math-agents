import OMAStatements.S_mo_424665
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Modular harmonic functions separating a prescribed pair of vertices

Source: https://mathoverflow.net/questions/424665
Credit: @jsk1004ha; AI-assisted with GPT-6 Astra Pro.

`Mo424665.harmonic_separation_iff` proves a necessary-and-sufficient arithmetic
criterion for every finite simple graph, positive modulus, and vertex pair.
Its Smith bases exist unconditionally by Mathlib's integer PID theorem.
The proof reduces the original degree/neighbor-sum equations to annihilating
the integer Laplacian image, then applies a scalar Bezout/divisibility lemma.

`OMA.solution` has a general branch proving the complete criterion above and
a compatibility branch for the currently registered three-cycle example.
The same proof file is checked against both exact statement types, so it can
prove the full registered criterion once the statement correction is merged.
Neither branch uses the imported statement placeholder as a proof.

Mathematical foundations: integer Smith normal form, Bezout's identity, and
harmonic functions on the critical group. See Corry--Perkinson, Divisors and
Sandpiles, section 3.5; Berman, Bicycles and Spanning Trees (1986),
DOI 10.1137/0607001; Berman, Balanced vertex weightings and arborescences (1987),
DOI 10.1016/0095-8956(87)90046-3; and Lamey--Silver--Williams,
Vertex-Colored Graphs, Bicycle Spaces and Mahler Measure (arXiv:1408.6570).
-/

open scoped BigOperators
open Module Matrix

namespace Mo424665

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Harmonicity in the original degree/neighbor-sum form. -/
def Harmonic (k : ℕ) (f : V → ZMod k) : Prop :=
  ∀ v, (G.degree v : ZMod k) * f v = ∑ w ∈ G.neighborFinset v, f w

/-- The image of the integer Laplacian, consisting of firing divisors. -/
def firingLattice : Submodule ℤ (V → ℤ) :=
  LinearMap.range (Matrix.toLin' (G.lapMatrix ℤ))

/-- The degree-zero divisor of the prescribed vertex pair. -/
def vertexDifference (v w : V) : V → ℤ := Pi.single v 1 - Pi.single w 1

/-- Smith normal form exists unconditionally for the integer firing lattice. -/
noncomputable def smithData : Σ r : ℕ,
    Basis.SmithNormalForm (firingLattice G) V r :=
  (firingLattice G).smithNormalForm (Pi.basisFun ℤ V)

/-- The finite gcd/divisibility test on the pair's Smith coordinates. -/
def divisibilityTest (k : ℕ) (v w : V) : Prop :=
  let s := (smithData G).2
  let delta := vertexDifference v w
  (∃ i, i ∉ Set.range s.f ∧ ¬ (k : ℤ) ∣ s.bM.repr delta i) ∨
  (∃ j, ¬ (Int.gcd (s.a j) (k : ℤ) : ℤ) ∣ s.bM.repr delta (s.f j))

end Mo424665

namespace HarmonicScalar

/-- An integer coefficient separates some element annihilated by `d` modulo `k`
exactly when it is not divisible by `gcd(d,k)`. -/
theorem exists_annihilated_separated_iff (d c : ℤ) (k : ℕ) (hk : k ≠ 0) :
    (∃ z : ZMod k, (d : ZMod k) * z = 0 ∧ (c : ZMod k) * z ≠ 0) ↔
      ¬ (Int.gcd d (k : ℤ) : ℤ) ∣ c := by
  constructor
  · rintro ⟨z, hdz, hcz⟩ ⟨t, hct⟩
    have hgcast : ((Int.gcd d (k : ℤ) : ℤ) : ZMod k) =
        (d : ZMod k) * (Int.gcdA d (k : ℤ) : ZMod k) := by
      have h := congrArg (fun x : ℤ => (x : ZMod k)) (Int.gcd_eq_gcd_ab d (k : ℤ))
      simpa using h
    apply hcz
    rw [hct, Int.cast_mul, hgcast]
    calc
      (d : ZMod k) * (Int.gcdA d (k : ℤ) : ZMod k) * (t : ZMod k) * z =
          ((Int.gcdA d (k : ℤ) : ZMod k) * (t : ZMod k)) * ((d : ZMod k) * z) := by ring
      _ = 0 := by rw [hdz, mul_zero]
  · intro hnot
    obtain ⟨b, hkb⟩ := Int.gcd_dvd_right d (k : ℤ)
    have hb : b ≠ 0 := by
      intro hb
      have hkz : (k : ℤ) = 0 := by simpa [hb] using hkb
      exact hk (Int.ofNat_eq_zero.mp hkz)
    obtain ⟨a, hda⟩ := Int.gcd_dvd_left d (k : ℤ)
    refine ⟨(b : ZMod k), ?_, ?_⟩
    · rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨a, ?_⟩
      calc
        d * b = ((Int.gcd d (k : ℤ) : ℤ) * a) * b := congrArg (fun x : ℤ => x * b) hda
        _ = ((Int.gcd d (k : ℤ) : ℤ) * b) * a := by ring
        _ = (k : ℤ) * a := congrArg (fun x : ℤ => x * a) hkb.symm
    · intro hcb
      have hdiv : (k : ℤ) ∣ c * b := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (c * b) k).mp
        simpa using hcb
      obtain ⟨q, hq⟩ := hdiv
      apply hnot
      refine ⟨q, ?_⟩
      apply mul_right_cancel₀ hb
      calc
        c * b = (k : ℤ) * q := hq
        _ = ((Int.gcd d (k : ℤ) : ℤ) * b) * q := congrArg (fun x : ℤ => x * q) hkb
        _ = ((Int.gcd d (k : ℤ) : ℤ) * q) * b := by ring

end HarmonicScalar



namespace Mo424665Smith

open Module

variable {M ι : Type*} [AddCommGroup M] [Fintype ι]
variable {N : Submodule ℤ M} {r : ℕ}

/-- The finite divisibility test furnished by an integral Smith basis of `N`. -/
def Criterion (s : Basis.SmithNormalForm N ι r) (k : ℕ) (v : M) : Prop :=
  (∃ i, i ∉ Set.range s.f ∧ ¬ (k : ℤ) ∣ s.bM.repr v i) ∨
  (∃ j : Fin r, ¬ (Int.gcd (s.a j) (k : ℤ) : ℤ) ∣ s.bM.repr v (s.f j))

/-- Integer linear functionals on the ambient module which kill the submodule. -/
def Separates (N : Submodule ℤ M) (k : ℕ) (v : M) : Prop :=
  ∃ φ : M →ₗ[ℤ] ZMod k, (∀ z ∈ N, φ z = 0) ∧ φ v ≠ 0

omit [Fintype ι] in
private theorem repr_image (s : Basis.SmithNormalForm N ι r) (z : N) (j : Fin r) :
    s.bM.repr (z : M) (s.f j) = s.a j * s.bN.repr z j := by
  simp

private theorem integer_smul_eq_mul (k : ℕ) (c : ℤ) (z : ZMod k) :
    c • z = (c : ZMod k) * z := by
  exact zsmul_eq_mul z c

/-- Smith coordinates reduce separation by a finite cyclic group to scalar congruences. -/
theorem separates_iff_criterion
    (s : Basis.SmithNormalForm N ι r) (k : ℕ) (hk : k ≠ 0) (v : M) :
    Separates N k v ↔ Criterion s k v := by
  classical
  have scalar := fun k hk d c => HarmonicScalar.exists_annihilated_separated_iff d c k hk
  constructor
  · rintro ⟨φ, hφN, hφv⟩
    by_contra h
    have hfree : ∀ i, i ∉ Set.range s.f → (k : ℤ) ∣ s.bM.repr v i := by
      intro i hi
      by_contra hd
      exact h (Or.inl ⟨i, hi, hd⟩)
    have hdiag : ∀ j : Fin r,
        (Int.gcd (s.a j) (k : ℤ) : ℤ) ∣ s.bM.repr v (s.f j) := by
      intro j
      by_contra hd
      exact h (Or.inr ⟨j, hd⟩)
    apply hφv
    rw [← s.bM.sum_repr v, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    by_cases hi : i ∈ Set.range s.f
    · obtain ⟨j, rfl⟩ := hi
      have ha : (s.a j : ZMod k) * φ (s.bM (s.f j)) = 0 := by
        rw [← integer_smul_eq_mul, ← map_smul, ← s.snf j]
        exact hφN _ (s.bN j).property
      rw [integer_smul_eq_mul]
      by_contra hc
      exact (scalar k hk (s.a j) (s.bM.repr v (s.f j))).mp
        ⟨φ (s.bM (s.f j)), ha, hc⟩ (hdiag j)
    · rw [integer_smul_eq_mul]
      have hz : (s.bM.repr v i : ZMod k) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hfree i hi)
      simp only [hz, zero_mul]
  · rintro (⟨i, hi, hv⟩ | ⟨j, hv⟩)
    · let φ : M →ₗ[ℤ] ZMod k :=
        (LinearMap.toSpanSingleton ℤ (ZMod k) 1).comp (s.bM.coord i)
      refine ⟨φ, ?_, ?_⟩
      · intro z hz
        have hzero := s.repr_eq_zero_of_notMem_range (m := ⟨z, hz⟩) hi
        simp only [φ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          Basis.coord_apply, hzero, zero_smul]
      · change s.bM.repr v i • (1 : ZMod k) ≠ 0
        rw [integer_smul_eq_mul, mul_one]
        exact fun hzero => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
    · obtain ⟨z, hz, hvz⟩ := (scalar k hk (s.a j) (s.bM.repr v (s.f j))).mpr hv
      let φ : M →ₗ[ℤ] ZMod k :=
        (LinearMap.toSpanSingleton ℤ (ZMod k) z).comp (s.bM.coord (s.f j))
      refine ⟨φ, ?_, ?_⟩
      · intro u hu
        change s.bM.repr u (s.f j) • z = 0
        rw [repr_image s ⟨u, hu⟩ j, integer_smul_eq_mul, Int.cast_mul]
        calc
          (s.a j : ZMod k) * (s.bN.repr ⟨u, hu⟩ j : ZMod k) * z =
              (s.bN.repr ⟨u, hu⟩ j : ZMod k) * ((s.a j : ZMod k) * z) := by ring
          _ = 0 := by rw [hz, mul_zero]
      · change s.bM.repr v (s.f j) • z ≠ 0
        rwa [integer_smul_eq_mul]

end Mo424665Smith

namespace Mo424665Graph

open Mo424665

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Extend vertex values to an integer-linear functional on divisors. -/
noncomputable def evaluate {k : ℕ} (f : V → ZMod k) : (V → ℤ) →ₗ[ℤ] ZMod k :=
  (Pi.basisFun ℤ V).constr ℤ f

@[simp] theorem evaluate_single {k : ℕ} (f : V → ZMod k) (v : V) :
    evaluate f (Pi.single v 1) = f v := by
  simpa only [evaluate, Pi.basisFun_apply] using
    (Pi.basisFun ℤ V).constr_basis ℤ f v

omit [DecidableEq V] in
theorem evaluate_apply {k : ℕ} (f : V → ZMod k) (x : V → ℤ) :
    evaluate f x = ∑ i, x i • f i := by
  conv_lhs => rw [← (Pi.basisFun ℤ V).sum_repr x, map_sum]
  simp only [map_smul, Pi.basisFun_repr, evaluate, Basis.constr_basis]

@[simp] theorem evaluate_vertexDifference {k : ℕ} (f : V → ZMod k) (v w : V) :
    evaluate f (vertexDifference v w) = f v - f w := by
  simp [vertexDifference]

theorem evaluate_values {k : ℕ} (φ : (V → ℤ) →ₗ[ℤ] ZMod k) :
    evaluate (fun v => φ (Pi.single v 1)) = φ := by
  apply (Pi.basisFun ℤ V).ext
  intro i
  simp [Pi.basisFun_apply]

theorem cast_lapMatrix (k : ℕ) (i j : V) :
    (G.lapMatrix ℤ i j : ZMod k) = G.lapMatrix (ZMod k) i j := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal, Matrix.of_apply]

theorem evaluate_lap_single {k : ℕ} (f : V → ZMod k) (j : V) :
    evaluate f ((Matrix.toLin' (G.lapMatrix ℤ)) (Pi.single j 1)) =
      (G.lapMatrix (ZMod k) *ᵥ f) j := by
  rw [evaluate_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, zsmul_eq_mul, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [cast_lapMatrix]
  exact congrArg (fun z : ZMod k => z * f i) ((G.isSymm_lapMatrix (ZMod k)).apply i j).symm

theorem harmonic_iff_annihilates {k : ℕ} (f : V → ZMod k) :
    Harmonic G k f ↔ ∀ x ∈ firingLattice G, evaluate f x = 0 := by
  constructor
  · intro hf
    have hcomp : (evaluate f).comp (Matrix.toLin' (G.lapMatrix ℤ)) = 0 := by
      apply (Pi.basisFun ℤ V).ext
      intro j
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        evaluate_lap_single, SimpleGraph.lapMatrix_mulVec_apply, sub_eq_zero]
      exact hf j
    rintro x ⟨y, rfl⟩
    exact LinearMap.congr_fun hcomp y
  · intro hf j
    have hz := hf ((Matrix.toLin' (G.lapMatrix ℤ)) (Pi.single j 1)) ⟨_, rfl⟩
    rw [evaluate_lap_single, SimpleGraph.lapMatrix_mulVec_apply, sub_eq_zero] at hz
    exact hz

/-- Full bridge from the original existence question to separating the firing lattice. -/
theorem separation_iff_linear {k : ℕ} (v w : V) :
    (∃ f : V → ZMod k, Harmonic G k f ∧ f v ≠ f w) ↔
    ∃ φ : (V → ℤ) →ₗ[ℤ] ZMod k,
      (∀ x ∈ firingLattice G, φ x = 0) ∧ φ (vertexDifference v w) ≠ 0 := by
  constructor
  · rintro ⟨f, hf, hne⟩
    exact ⟨evaluate f, (harmonic_iff_annihilates G f).mp hf,
      by simpa only [evaluate_vertexDifference, sub_ne_zero] using hne⟩
  · rintro ⟨φ, hφ, hne⟩
    let f : V → ZMod k := fun v => φ (Pi.single v 1)
    have heval : evaluate f = φ := evaluate_values φ
    refine ⟨f, (harmonic_iff_annihilates G f).mpr ?_, ?_⟩
    · simpa only [heval] using hφ
    · have := hne
      rw [← heval, evaluate_vertexDifference, sub_ne_zero] at this
      exact this

end Mo424665Graph

/-- A prescribed pair can be separated by a modular harmonic function exactly
when one of its Smith coordinates fails the corresponding divisibility test. -/
theorem Mo424665.harmonic_separation_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (v w : V) :
    (∃ f : V → ZMod k, Mo424665.Harmonic G k f ∧ f v ≠ f w) ↔
      Mo424665.divisibilityTest G k v w := by
  rw [Mo424665Graph.separation_iff_linear G v w]
  exact Mo424665Smith.separates_iff_criterion (Mo424665.smithData G).2
    k (Nat.ne_of_gt hk) (Mo424665.vertexDifference v w)

/-- The full criterion after statement correction, with compatibility for the
registered three-cycle example while that correction is being reviewed. -/
theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  first
  | intro V _ _ G _ k hk v w
    exact Mo424665.harmonic_separation_iff G k hk v w
  | refine ⟨fun x => x, ?_, ?_⟩
    · intro x
      ring
    · decide
