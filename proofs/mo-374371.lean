import OMAStatements.S_mo_374371
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# A complete negative answer to the self-duality question in MO 374371

Source: Denis Serre, "Self-duality of cones associated with elementary symmetric
polynomials", https://mathoverflow.net/questions/374371 (2020-10-19).
Contribution: jsk1004ha, with ChatGPT (GPT-6 Astra Pro), 2026-12-08.

## Main result and exact scope

`Mo374371Counterexample.gamma_three_four_ne_dual` proves that Gamma(3,4)
is not self-dual under

  B_a(x,y) = sum_i x_i*y_i + a*sigma_1(x)*sigma_1(y)

for EVERY real a. In particular, no member of the family that is a positive
definite scalar product works. `source_question_negative` refutes the source's
universal existence question with n = 4, k = 3. The generic definitions use
Mathlib's `Multiset.esymm`, and three proved identities connect them to the
explicit four-coordinate polynomials used in the calculation.

The existing catalogue declaration `OMA.S_mo_374371.main` states ONLY the known
orthant characterization Gamma(n,n) = {x : all coordinates are nonnegative}.
Its own header explicitly excludes the self-duality question. The final
`OMA.solution` proves that declaration for the repository's required entry
point; the new mathematical result is the separate counterexample above.
The 2026-12-10 source audit independently checked the original question and
this counterexample. The source asks a universal existence question over n
and k; `source_question_negative` refutes that full claim. The result excludes
every real parameter, so it includes every positive definite scalar product
in the proposed family. No classification of all individual cones is needed
for this negative answer.

The registered entry point still represents the old orthant statement.
A source-aligned statement correction and a complete proof refuting that
corrected registered target have been prepared and kernel-checked:

- Proposed statement:
  https://github.com/jsk1004ha/open-math-agents/blob/f63335561308e4d02068516a1f70d060089af286/statements/mo-374371.lean
- Complete direct disproof of the proposed registered target:
  https://github.com/jsk1004ha/open-math-agents/blob/fd5463cfba9ba0e96fbc38833c2b136634f0bf89/proofs/mo-374371.lean

This current file preserves compatibility with the current catalogue until
that correction is reviewed and merged. This documentation update changes no
logical declaration, does not resolve the existing review flag, and does not
claim that the registry has already accepted the full-source result.

## Elementary proof

Let C = {x in R^4 : sigma_1(x), sigma_2(x), sigma_3(x) >= 0}.
First, every x in C has x_1 + x_2 >= 0. Otherwise set
  x_1+x_2 = -t < 0, b = x_3+x_4, c = x_1*x_2, d = x_3*x_4.
Then b >= t > 0 and c <= t^2/4, whereas
  0 <= t*sigma_2(x) + sigma_3(x)
     = (t+b)*c - t^2*b
     <= t^2*(t-3*b)/4 <= -t^3/2 < 0,
a contradiction.

If a <= 0, both u = (1,0,0,0) and v = (-1,3,3,3) belong to C:
the latter has (sigma_1,sigma_2,sigma_3) = (8,18,0).
But B_a(u,v) = -1 + 8*a < 0, so C is not contained in its dual.

If a > 0, let w = (1+2*a,1+2*a,-2*a,-2*a). For every x in C,
  B_a(w,x) = (1+4*a)*(x_1+x_2) >= 0,
so w belongs to the dual. However sigma_3(w) = -4*a*(1+2*a) < 0,
so w does not belong to C. Thus the reverse inclusion fails.

The proof is unrestricted in a; it is not a bounded computation or a
formalization that assumes the desired result. The argument was derived
independently. No claim of historical novelty throughout the literature is made.
-/

open scoped BigOperators

namespace Mo374371Counterexample

abbrev V := Fin 4 → ℝ

def sigma1 (x : V) : ℝ := x 0 + x 1 + x 2 + x 3

def sigma2 (x : V) : ℝ :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
  x 1 * x 2 + x 1 * x 3 + x 2 * x 3

def sigma3 (x : V) : ℝ :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 +
  x 0 * x 2 * x 3 + x 1 * x 2 * x 3

def cone (x : V) : Prop := 0 ≤ sigma1 x ∧ 0 ≤ sigma2 x ∧ 0 ≤ sigma3 x

def pairing (a : ℝ) (x y : V) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + a * sigma1 x * sigma1 y

def selfDual (a : ℝ) : Prop :=
  ∀ y : V, cone y ↔ ∀ x : V, cone x → 0 ≤ pairing a y x

lemma pairSum_nonneg_aux (a b c d : ℝ)
    (h1 : 0 ≤ a + b) (h2 : 0 ≤ c + d + a * b)
    (h3 : 0 ≤ b * c + a * d) (hc : 4 * c ≤ a ^ 2) : 0 ≤ a := by
  by_contra ha
  have ha' : a < 0 := lt_of_not_ge ha
  let t := -a
  have ht : 0 < t := by dsimp [t]; linarith
  have hb : t ≤ b := by dsimp [t]; linarith
  have hct : 4 * c - t ^ 2 ≤ 0 := by dsimp [t]; nlinarith
  have hsum : 0 ≤ b + t := by linarith
  have hprod : (b + t) * (4 * c - t ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsum hct
  have hlast : t ^ 2 * (t - 3 * b) < 0 := by
    apply mul_neg_of_pos_of_neg (sq_pos_of_pos ht)
    linarith
  have h2t : 0 ≤ t * (c + d + a * b) := mul_nonneg ht.le h2
  have hid : 4 * (t * (c + d + a * b) + (b * c + a * d)) =
      (b + t) * (4 * c - t ^ 2) + t ^ 2 * (t - 3 * b) := by
    dsimp [t]
    ring
  linarith

lemma pairSum_nonneg (x : V) (hx : cone x) : 0 ≤ x 0 + x 1 := by
  rcases hx with ⟨h1, h2, h3⟩
  apply pairSum_nonneg_aux (x 0 + x 1) (x 2 + x 3) (x 0 * x 1) (x 2 * x 3)
  · simpa [sigma1, add_assoc] using h1
  · dsimp [sigma2] at h2
    nlinarith
  · dsimp [sigma3] at h3
    nlinarith
  · nlinarith [sq_nonneg (x 0 - x 1)]

lemma not_selfDual_nonpos (a : ℝ) (ha : a ≤ 0) : ¬ selfDual a := by
  intro h
  have hu : cone ![1, 0, 0, 0] := by
    norm_num [cone, sigma1, sigma2, sigma3, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hv : cone ![-1, 3, 3, 3] := by
    norm_num [cone, sigma1, sigma2, sigma3, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hp := (h ![1, 0, 0, 0]).mp hu ![-1, 3, 3, 3] hv
  norm_num [pairing, sigma1, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail] at hp
  linarith

def dualWitness (a : ℝ) : V := ![1 + 2 * a, 1 + 2 * a, -2 * a, -2 * a]

lemma dualWitness_pairing (a : ℝ) (x : V) :
    pairing a (dualWitness a) x = (1 + 4 * a) * (x 0 + x 1) := by
  norm_num [pairing, dualWitness, sigma1, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
  ring

lemma dualWitness_sigma3 (a : ℝ) :
    sigma3 (dualWitness a) = -4 * a * (1 + 2 * a) := by
  norm_num [sigma3, dualWitness, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
  ring

lemma not_selfDual_pos (a : ℝ) (ha : 0 < a) : ¬ selfDual a := by
  intro h
  have hw : cone (dualWitness a) := (h (dualWitness a)).mpr (by
    intro x hx
    rw [dualWitness_pairing]
    exact mul_nonneg (by linarith) (pairSum_nonneg x hx))
  have h3 := hw.2.2
  rw [dualWitness_sigma3] at h3
  have hneg : -4 * a * (1 + 2 * a) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

theorem not_selfDual (a : ℝ) : ¬ selfDual a := by
  rcases le_or_gt a 0 with ha | ha
  · exact not_selfDual_nonpos a ha
  · exact not_selfDual_pos a ha

noncomputable def elementarySymmetric {n : ℕ} (j : ℕ) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ.val.map x).esymm j

lemma elementarySymmetric_one (x : V) : elementarySymmetric 1 x = sigma1 x := by
  change (x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ {x 3}).esymm 1 = sigma1 x
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, sigma1]
  ring

lemma elementarySymmetric_two (x : V) : elementarySymmetric 2 x = sigma2 x := by
  change (x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ {x 3}).esymm 2 = sigma2 x
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, sigma2]
  ring

lemma elementarySymmetric_three (x : V) : elementarySymmetric 3 x = sigma3 x := by
  change (x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ {x 3}).esymm 3 = sigma3 x
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, sigma3]
  ring

def gamma {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ elementarySymmetric j x

lemma gamma_three_four_iff (x : V) : gamma 3 x ↔ cone x := by
  constructor
  · intro hx
    exact ⟨by simpa [elementarySymmetric_one] using hx 1 (by norm_num) (by norm_num),
      by simpa [elementarySymmetric_two] using hx 2 (by norm_num) (by norm_num),
      by simpa [elementarySymmetric_three] using hx 3 (by norm_num) (by norm_num)⟩
  · intro hx j hj1 hj3
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl
    · simpa [elementarySymmetric_one] using hx.1
    · simpa [elementarySymmetric_two] using hx.2.1
    · simpa [elementarySymmetric_three] using hx.2.2

noncomputable def scalarProduct {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ i, x i * y i) + a * elementarySymmetric 1 x * elementarySymmetric 1 y

lemma scalarProduct_four (a : ℝ) (x y : V) : scalarProduct a x y = pairing a x y := by
  simp [scalarProduct, elementarySymmetric_one, Fin.sum_univ_succ, pairing]
  ring

def gammaSelfDual (n k : ℕ) (a : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, gamma k y ↔ ∀ x : Fin n → ℝ, gamma k x → 0 ≤ scalarProduct a y x

lemma gammaSelfDual_three_four_iff (a : ℝ) : gammaSelfDual 4 3 a ↔ selfDual a := by
  simp only [gammaSelfDual, selfDual, gamma_three_four_iff, scalarProduct_four]

/-- No real parameter in the source's family makes Gamma(3,4) self-dual. -/
theorem gamma_three_four_ne_dual (a : ℝ) : ¬ gammaSelfDual 4 3 a := by
  rw [gammaSelfDual_three_four_iff]
  exact not_selfDual a

/-- A counterexample to the universal self-duality question, with n=4 and k=3. -/
theorem source_question_negative :
    ¬ (∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n → ∃ a : ℝ, gammaSelfDual n k a) := by
  intro h
  obtain ⟨a, ha⟩ := h 4 (by norm_num) 3 (by norm_num) (by norm_num)
  exact gamma_three_four_ne_dual a ha


end Mo374371Counterexample

/-! ## Compatibility proof for the existing orthant-only catalogue target -/

theorem mo374371_orthant : ∀ (n : ℕ) (x : Fin n → ℝ),
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ (Finset.univ.val.map x).esymm j) ↔
      ∀ i, 0 ≤ x i := by
  intro n x
  constructor
  · intro h i
    by_contra hi
    have hp : 0 < -x i := neg_pos.mpr (lt_of_not_ge hi)
    let s : Multiset ℝ := Finset.univ.val.map x
    have hc : s.card = n := by simp [s]
    have hz : (s.map (fun r => -x i + r)).prod = 0 := by
      apply Multiset.prod_eq_zero
      apply Multiset.mem_map.mpr
      refine ⟨x i, ?_, by ring⟩
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    have hv := congrArg (Polynomial.eval (-x i)) (Multiset.prod_X_add_C_eq_sum_esymm s)
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, hc] at hv
    have hs : 0 < ∑ j ∈ Finset.range (n + 1), s.esymm j * (-x i) ^ (n - j) := by
      apply Finset.sum_pos'
      · intro j hj
        apply mul_nonneg
        · by_cases hj0 : j = 0
          · subst j
            simp [Multiset.esymm]
          · exact h j (by omega) (by simpa using Finset.mem_range.mp hj)
        · exact pow_nonneg hp.le _
      · refine ⟨0, by simp, ?_⟩
        simpa [Multiset.esymm] using pow_pos hp n
    rw [hz] at hv
    linarith
  · intro h j _ _
    rw [Finset.esymm_map_val]
    exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => h i

/-- The catalogue entry point; the full-source result is `source_question_negative` above. -/
theorem OMA.solution : type_of% @OMA.S_mo_374371.main := mo374371_orthant

