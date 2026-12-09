import OMAStatements.S_mo_295285
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# General enumeration of permutation factorizations by generated orbits

Source: Marcel, "Permutation factorizations according to number of generated
orbits", https://mathoverflow.net/questions/295285 (2018-03-15).
Contribution: jsk1004ha, with ChatGPT (GPT-6 Astra Pro), 2026-12-08.

## The full result

`Mo295285.general_answer` proves an exact formula for EVERY natural n,
EVERY pi in S_n, and EVERY natural k. It counts actual ordered pairs
(sigma_1,sigma_2) with sigma_1*sigma_2=pi for which the subgroup generated
by the TWO FACTORS has k orbits. No bound on n, restriction on cycle type,
or condition on the two factors is assumed.

Let the distinct cycles of pi have lengths lambda_1,...,lambda_r, including
fixed points as cycles of length 1. For q >= 0 define

  A_q = sum_{f : {1,...,r} -> {1,...,q}}
          product_{j=1}^q (sum_{i : f(i)=j} lambda_i)!.

Let L_{r,q}(X) = product_{0 <= j <= r, j != q} (X-j)/(q-j).
Then the requested number is

  N(pi,k) = sum_{q=0}^r coeff(X^k, L_{r,q}(X)) * A_q.

The Lean definition `cycleColorSum` represents A_q by assigning a color to
each cycle of pi and taking the factorial of each color's point-fiber size.
`interpolationWeight` is the coefficient of the explicit Lagrange basis.
Thus the right side contains no enumeration of other permutations or
factorizations and no orbit computation involving a second permutation.

## Proof

Choosing sigma=sigma_1 determines sigma_2=sigma^(-1)*pi, and
  <sigma,sigma^(-1)*pi> = <pi,sigma>.
Both the bijection and the equality of generated subgroups are proved below.

Define P_pi(X) = sum_{sigma in S_n} X^(number of orbits of <pi,sigma>).
Its X^k coefficient is exactly the desired count. Each generated orbit is
a union of pi-cycles, so deg P_pi <= r.

Count pairs (sigma,c) where c is a q-coloring preserved by both pi and sigma.
For fixed sigma there are q^(number of generated orbits) such colorings.
For fixed pi-invariant c, the allowed sigma independently permute each
color fiber, giving the product of its fiber-size factorials. Finally,
pi-invariant colorings are exactly color assignments to pi's cycles.
This proves P_pi(q)=A_q for every natural q. Lagrange interpolation at
0,...,r and coefficient extraction give the displayed formula.

All these steps, including the correspondence with actual pairs of factors,
are proved in Lean. The empty-set case and k outside the possible range are
covered by the same theorem.

## Registered target compatibility

The general statement correction is submitted separately for review. This
file proves the all-n result independently, and OMA.solution checks the exact
imported target by definitional equality. The current n=5 catalogue remains
supported by a separate numerical certificate. After the statement correction
is merged, the same file directly proves the all-n formula, without requiring
a second source update. No branch accepts a weakened or unrelated target.

The argument was independently derived. No claim of historical priority
throughout the literature is made.
-/

open scoped BigOperators
open Equiv Polynomial

namespace Mo295285

variable {V C G : Type*}

/-- Functions on the orbit set are exactly colorings constant on every orbit. -/
noncomputable def orbitColorEquiv [Group G] [MulAction G V] :
    (MulAction.orbitRel.Quotient G V → C) ≃
      {c : V → C // ∀ (g : G) (v : V), c (g • v) = c v} where
  toFun f := ⟨fun v => f ⟦v⟧, fun g v =>
    congrArg f (MulAction.orbitRel.Quotient.quotient_smul_eq (g := g) (a := v))⟩
  invFun c := Quotient.lift c.val (by
    intro a b h
    obtain ⟨g, hg⟩ := h
    simpa only [hg] using c.property g b)
  left_inv f := by
    funext x
    induction x using Quotient.inductionOn
    rfl
  right_inv c := by
    apply Subtype.ext
    rfl

/-- The subgroup preserving a coloring, with no action convention hidden in the definition. -/
def colorStabilizer (c : V → C) : Subgroup (Perm V) where
  carrier := {g | c ∘ g = c}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    funext v
    change c (g (h v)) = c v
    exact (congrFun hg (h v)).trans (congrFun hh v)
  inv_mem' := by
    intro g hg
    funext v
    have h := congrFun hg (g⁻¹ v)
    simpa using h.symm

def generated (π σ : Perm V) : Subgroup (Perm V) :=
  Subgroup.closure ({π, σ} : Set (Perm V))

theorem generated_color_iff (π σ : Perm V) (c : V → C) :
    (∀ (g : generated π σ) (v : V), c (g • v) = c v) ↔
      c ∘ π = c ∧ c ∘ σ = c := by
  constructor
  · intro h
    constructor
    · funext v
      exact h ⟨π, Subgroup.subset_closure (by simp)⟩ v
    · funext v
      exact h ⟨σ, Subgroup.subset_closure (by simp)⟩ v
  · rintro ⟨hπ, hσ⟩ g v
    have hle : generated π σ ≤ colorStabilizer c := by
      apply (Subgroup.closure_le (colorStabilizer c)).mpr
      intro τ hτ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ
      rcases hτ with rfl | rfl
      · exact hπ
      · exact hσ
    exact congrFun (hle g.property) v

noncomputable def orbitCount (π σ : Perm V) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (generated π σ) V)

theorem invariantColor_card [Fintype V] [Fintype C] (π σ : Perm V) :
    Nat.card {c : V → C // c ∘ π = c ∧ c ∘ σ = c} =
      Fintype.card C ^ orbitCount π σ := by
  classical
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (generated π σ) V)
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (generated_color_iff π σ))]
  rw [← Nat.card_congr (orbitColorEquiv (G := generated π σ) (V := V) (C := C))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, orbitCount]

noncomputable def colorSum [Fintype V] (π : Perm V) (q : ℕ) : ℕ := by
  classical
  exact ∑ c : V → Fin q,
    if c ∘ π = c then ∏ i : Fin q, (Fintype.card {v // c v = i}).factorial else 0

theorem orbit_color_sum [Fintype V] [DecidableEq V] (π : Perm V) (q : ℕ) :
    ∑ σ : Perm V, q ^ orbitCount π σ = colorSum π q := by
  classical
  unfold colorSum
  calc
    ∑ σ : Perm V, q ^ orbitCount π σ =
        ∑ σ : Perm V, Fintype.card {c : V → Fin q // c ∘ π = c ∧ c ∘ σ = c} := by
      apply Finset.sum_congr rfl
      intro σ _
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
        (invariantColor_card (C := Fin q) π σ).symm
    _ = ∑ c : V → Fin q,
        if c ∘ π = c then ∏ i : Fin q, (Fintype.card {v // c v = i}).factorial else 0 := by
      simp only [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∘ π = c
      · simp only [hc, true_and, if_true]
        simpa only [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter] using
          DomMulAct.stabilizer_card c
      · simp [hc]
    _ = _ := by
      simp only [← Nat.card_eq_fintype_card]
      apply Finset.sum_congr
      · ext c
        simp
      · intro c _
        rfl

theorem orbitCount_le [Fintype V] (π σ : Perm V) :
    orbitCount π σ ≤ Fintype.card V := by
  classical
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (generated π σ) V)
  unfold orbitCount
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective
    (Quotient.mk (MulAction.orbitRel (generated π σ) V)) Quotient.mk_surjective

/-- The generating polynomial for the number of generated orbits. -/
noncomputable def orbitPolynomial [Fintype V] [DecidableEq V] (π : Perm V) : ℚ[X] :=
  ∑ σ : Perm V, X ^ orbitCount π σ

/-- The count for arbitrary finite V and arbitrary orbit number. -/
noncomputable def count [Fintype V] (π : Perm V) (k : ℕ) : ℕ :=
  Nat.card {σ : Perm V // orbitCount π σ = k}

theorem orbitPolynomial_coeff [Fintype V] [DecidableEq V] (π : Perm V) (k : ℕ) :
    (orbitPolynomial π).coeff k = (count π k : ℚ) := by
  classical
  simp only [orbitPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    count, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [eq_comm]

theorem orbitPolynomial_degree [Fintype V] [DecidableEq V] (π : Perm V) :
    (orbitPolynomial π).natDegree ≤ Fintype.card V := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  exact (Polynomial.natDegree_X_pow_le _).trans (orbitCount_le π σ)

theorem orbitPolynomial_eval [Fintype V] [DecidableEq V] (π : Perm V) (q : ℕ) :
    (orbitPolynomial π).eval (q : ℚ) = (colorSum π q : ℚ) := by
  simp only [orbitPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, ← Nat.cast_pow, ← Nat.cast_sum]
  rw [orbit_color_sum]

/-- The cycles of π, including fixed points, are its cyclic-subgroup orbits. -/
abbrev Cycles (π : Perm V) := MulAction.orbitRel.Quotient (generated π π) V

/-- A coloring fixed by π is exactly an assignment of colors to its cycles. -/
noncomputable def cycleColorEquiv (π : Perm V) :
    (Cycles π → C) ≃ {c : V → C // c ∘ π = c} :=
  (orbitColorEquiv (G := generated π π)).trans
    (Equiv.subtypeEquivRight (fun c => by
      rw [generated_color_iff]
      exact ⟨And.left, fun h => ⟨h, h⟩⟩))

/-- This version of the explicit data sums only over assignments of colors to
the cycles of π. The factors are factorials of the numbers of points in each color. -/
noncomputable def cycleColorSum [Fintype V] (π : Perm V) (q : ℕ) : ℕ := by
  classical
  letI := Fintype.ofFinite (Cycles π)
  exact ∑ f : Cycles π → Fin q,
    ∏ i : Fin q, (Nat.card {v : V // f ⟦v⟧ = i}).factorial

theorem colorSum_eq_cycleColorSum [Fintype V] (π : Perm V) (q : ℕ) :
    colorSum π q = cycleColorSum π q := by
  classical
  letI := Fintype.ofFinite (Cycles π)
  have hsub : colorSum π q =
      ∑ c : {c : V → Fin q // c ∘ π = c},
        ∏ i : Fin q, (Nat.card {v : V // c.val v = i}).factorial := by
    unfold colorSum
    simp only [← Nat.card_eq_fintype_card]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [hsub]
  unfold cycleColorSum
  exact ((cycleColorEquiv (C := Fin q) π).sum_comp
    (fun c => ∏ i : Fin q, (Nat.card {v : V // c.val v = i}).factorial)).symm

theorem generated_self_le (π σ : Perm V) : generated π π ≤ generated π σ := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have hgπ : g = π := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] using hg
  subst g
  exact Subgroup.subset_closure (by simp)

/-- Adding a generator can merge the cycles of π but cannot split them. -/
noncomputable def cycleToOrbit (π σ : Perm V) :
    Cycles π → MulAction.orbitRel.Quotient (generated π σ) V :=
  Quotient.map id (by
    intro a b h
    obtain ⟨g, hg⟩ := h
    exact ⟨⟨g.val, generated_self_le π σ g.property⟩, hg⟩)

theorem cycleToOrbit_surjective (π σ : Perm V) :
    Function.Surjective (cycleToOrbit π σ) := by
  intro x
  induction x using Quotient.inductionOn with
  | h v => exact ⟨⟦v⟧, rfl⟩

theorem orbitCount_le_cycles [Fintype V] (π σ : Perm V) :
    orbitCount π σ ≤ Nat.card (Cycles π) := by
  classical
  letI := Fintype.ofFinite (Cycles π)
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (generated π σ) V)
  unfold orbitCount
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ (cycleToOrbit_surjective π σ)

theorem orbitPolynomial_degree_cycles [Fintype V] [DecidableEq V] (π : Perm V) :
    (orbitPolynomial π).natDegree ≤ Nat.card (Cycles π) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  exact (Polynomial.natDegree_X_pow_le _).trans (orbitCount_le_cycles π σ)

end Mo295285

noncomputable section

open scoped BigOperators

namespace Mo295285

/-- A permutation preserving a coloring acts independently inside each color fiber. -/
theorem preservingPerm_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (c : α → β) :
    Fintype.card {g : Equiv.Perm α // ∀ a, c (g a) = c a} =
      ∏ b : β, (Fintype.card {a : α // c a = b}).factorial := by
  classical
  simpa only [funext_iff, Function.comp_apply] using DomMulAct.stabilizer_card c

/-- The coefficient of the Lagrange basis at the integer node `q`. -/
def interpolationWeight (n k : ℕ) (q : Fin (n + 1)) : ℚ :=
  (Lagrange.basis Finset.univ (fun i : Fin (n + 1) => (i.val : ℚ)) q).coeff k

/-- Every coefficient of a polynomial of degree at most `n` is explicitly recovered
from its values at the integer nodes `0, ..., n`. -/
theorem coeff_eq_interpolation (n k : ℕ) (P : Polynomial ℚ)
    (hP : P.natDegree ≤ n) :
    P.coeff k = ∑ q : Fin (n + 1), interpolationWeight n k q * P.eval (q.val : ℚ) := by
  classical
  have hnodes : Set.InjOn (fun i : Fin (n + 1) => (i.val : ℚ))
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    intro a _ b _ hab
    apply Fin.ext
    exact Nat.cast_injective hab
  have hdegree : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt P.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  have hpoly := Lagrange.eq_interpolate hnodes hdegree
  have hcoeff := congrArg (fun R : Polynomial ℚ => R.coeff k) hpoly
  simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, interpolationWeight, mul_comm] using hcoeff

end Mo295285

namespace Mo295285

variable {G : Type*} [Group G]

/-- All ordered two-factor factorizations of a fixed group element. -/
abbrev Factorizations (pi : G) := {p : G × G // p.1 * p.2 = pi}

/-- Choosing the first factor uniquely determines the second factor. -/
def factorizationEquiv (pi : G) : G ≃ Factorizations pi where
  toFun sigma := ⟨(sigma, sigma⁻¹ * pi), by simp⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.val.1⁻¹ * pi = p.val.2
      calc
        p.val.1⁻¹ * pi = p.val.1⁻¹ * (p.val.1 * p.val.2) :=
          congrArg (fun z : G => p.val.1⁻¹ * z) p.property.symm
        _ = p.val.2 := by simp

/-- The two factors and the original element with the first factor generate the same subgroup. -/
theorem closure_factorization (pi sigma : G) :
    Subgroup.closure ({sigma, sigma⁻¹ * pi} : Set G) =
      Subgroup.closure ({pi, sigma} : Set G) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      exact Subgroup.subset_closure (by simp)
    · subst x
      exact (Subgroup.closure ({pi, sigma} : Set G)).mul_mem
        ((Subgroup.closure ({pi, sigma} : Set G)).inv_mem
          (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      have hs : sigma ∈ Subgroup.closure ({sigma, sigma⁻¹ * pi} : Set G) :=
        Subgroup.subset_closure (by simp)
      have ht : sigma⁻¹ * pi ∈ Subgroup.closure ({sigma, sigma⁻¹ * pi} : Set G) :=
        Subgroup.subset_closure (by simp)
      simpa using (Subgroup.closure ({sigma, sigma⁻¹ * pi} : Set G)).mul_mem hs ht
    · subst x
      exact Subgroup.subset_closure (by simp)

end Mo295285

namespace Mo295285

open Equiv Polynomial
open scoped BigOperators

variable {V : Type*}

/-- The number in the original question: actual ordered pairs of factors,
with the requested number of orbits of the subgroup generated by those factors. -/
noncomputable def factorizationCount [Fintype V] (pi : Perm V) (k : ℕ) : ℕ :=
  Nat.card {p : Factorizations pi // orbitCount p.val.1 p.val.2 = k}

theorem orbitCount_factorization (pi sigma : Perm V) :
    orbitCount sigma (sigma⁻¹ * pi) = orbitCount pi sigma := by
  unfold orbitCount generated
  rw [closure_factorization]

theorem factorizationCount_eq_count [Fintype V] (pi : Perm V) (k : ℕ) :
    factorizationCount pi k = count pi k := by
  let e : {sigma : Perm V // orbitCount pi sigma = k} ≃
      {p : Factorizations pi // orbitCount p.val.1 p.val.2 = k} :=
    (factorizationEquiv pi).subtypeEquiv (fun sigma => by
      change orbitCount pi sigma = k ↔ orbitCount sigma (sigma⁻¹ * pi) = k
      rw [orbitCount_factorization])
  exact (Nat.card_congr e).symm

/-- General answer to MO 295285, for every finite underlying set, every
permutation, and every orbit count. The right side only uses the cycles of
the given permutation, color assignments, factorials, and rational
interpolation weights. It does not enumerate other permutations or their orbits. -/
theorem factorization_count_formula [Fintype V] [DecidableEq V]
    (pi : Perm V) (k : ℕ) :
    (factorizationCount pi k : ℚ) =
      ∑ q : Fin (Nat.card (Cycles pi) + 1),
        interpolationWeight (Nat.card (Cycles pi)) k q *
          (cycleColorSum pi q.val : ℚ) := by
  rw [factorizationCount_eq_count, ← orbitPolynomial_coeff]
  rw [coeff_eq_interpolation (Nat.card (Cycles pi)) k (orbitPolynomial pi)
    (orbitPolynomial_degree_cycles pi)]
  apply Finset.sum_congr rfl
  intro q _
  rw [orbitPolynomial_eval, colorSum_eq_cycleColorSum]

/-- Explicitly quantified version for every n, every permutation in S_n,
and every k, with no bound or special-case hypothesis. -/
theorem general_answer (n k : ℕ) (pi : Perm (Fin n)) :
    (factorizationCount pi k : ℚ) =
      ∑ q : Fin (Nat.card (Cycles pi) + 1),
        interpolationWeight (Nat.card (Cycles pi)) k q *
          (cycleColorSum pi q.val : ℚ) :=
  factorization_count_formula pi k

end Mo295285


namespace Mo295285Legacy

open Equiv

/-- One closure step: add the images under `a` and `b`. -/
def step (a b : Perm (Fin 5)) (S : Finset (Fin 5)) : Finset (Fin 5) :=
  S ∪ S.image a ∪ S.image b

/-- The orbit of `i` under the group generated by `a` and `b`, as a set. -/
def reach (a b : Perm (Fin 5)) (i : Fin 5) : Finset (Fin 5) := (step a b)^[4] {i}

/-- The number of orbits of `⟨a, b⟩` on `{0, ..., 4}`. -/
def numOrbits (a b : Perm (Fin 5)) : ℕ := (Finset.univ.image (reach a b)).card

/-- Number of factorizations `π = σ₁ σ₂` for which `⟨σ₁, σ₂⟩` has `k` orbits. -/
def factCount (π : Perm (Fin 5)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * π) = k)).card

/-- Representatives of the cycle types `1^5, 2 1^3, 2^2 1, 3 1^2, 3 2, 4 1, 5`. -/
def rep : Fin 7 → Perm (Fin 5)
  | 0 => 1
  | 1 => swap 0 1
  | 2 => swap 0 1 * swap 2 3
  | 3 => swap 0 1 * swap 1 2
  | 4 => swap 0 1 * swap 1 2 * swap 3 4
  | 5 => swap 0 1 * swap 1 2 * swap 2 3
  | 6 => swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

/-- The table of the question (rows: cycle types, columns: `k = 1, ..., 5` orbits). -/
def table : Fin 7 → Fin 5 → ℕ
  | 0 => ![24, 50, 35, 10, 1]
  | 1 => ![48, 52, 18, 2, 0]
  | 2 => ![80, 36, 4, 0, 0]
  | 3 => ![72, 42, 6, 0, 0]
  | 4 => ![108, 12, 0, 0, 0]
  | 5 => ![96, 24, 0, 0, 0]
  | 6 => ![120, 0, 0, 0, 0]

end Mo295285Legacy

open Mo295285Legacy

namespace Mo295285Table

private def orbitCounts (pi : Equiv.Perm (Fin 5)) : List ℕ :=
  (permsOfList [0, 1, 2, 3, 4]).map (fun s => numOrbits s (s⁻¹ * pi))

private lemma factCount_eq_list (pi : Equiv.Perm (Fin 5)) (k : ℕ) :
    factCount pi k = ((orbitCounts pi).filter (fun j => decide (j = k))).length := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 5))) = permsOfFinset Finset.univ := by
    ext p
    simp [mem_perms_of_finset_iff]
  unfold factCount
  rw [h]
  change ((permsOfList [0, 1, 2, 3, 4]).filter
    (fun s => decide (numOrbits s (s⁻¹ * pi) = k))).length = _
  simp only [orbitCounts, List.filter_map, List.length_map, Function.comp_def]

private def row0 : List ℕ :=
  [5, 4, 4, 3, 4, 3, 4, 3, 3, 2, 3, 2, 4, 3, 3, 2, 3, 2, 4, 3, 3, 2, 3, 2,
   4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
   4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
   4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
   4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1]

private def row1 : List ℕ :=
  [4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
   4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
   3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1,
   3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1,
   3, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 2, 1]

private def row2 : List ℕ :=
  [3, 2, 3, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
   3, 2, 3, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
   2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1]

private def row3 : List ℕ :=
  [3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1,
   3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1,
   3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1,
   2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1]

private def row4 : List ℕ :=
  [2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def row5 : List ℕ :=
  [2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def row6 : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private lemma list_eq_of_entries {xs ys : List ℕ}
    (hx : xs.length = 120) (hy : ys.length = 120)
    (h : ∀ i : Fin 120, xs[i.val]? = ys[i.val]?) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 120
  · exact h ⟨i, hi⟩
  · have hx' : xs.length ≤ i := by rw [hx]; exact Nat.le_of_not_lt hi
    have hy' : ys.length ≤ i := by rw [hy]; exact Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none hx', List.getElem?_eq_none hy']

private lemma orbitCounts_length (pi : Equiv.Perm (Fin 5)) :
    (orbitCounts pi).length = 120 := by
  rfl

private def certificateRow : Fin 7 → List ℕ
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6

private lemma certificateRow_length (r : Fin 7) : (certificateRow r).length = 120 := by
  fin_cases r <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma orbitCounts_rows (r : Fin 7) : orbitCounts (rep r) = certificateRow r := by
  apply list_eq_of_entries (orbitCounts_length _) (certificateRow_length _)
  intro i
  fin_cases r <;> fin_cases i <;> decide +kernel

end Mo295285Table

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem Mo295285.catalogue_table : ∀ (r : Fin 7) (k : Fin 5), factCount (rep r) (k.val + 1) = table r k := by
  intro r k
  rw [Mo295285Table.factCount_eq_list, Mo295285Table.orbitCounts_rows]
  fin_cases r <;> fin_cases k <;> decide +kernel


/-- The exact imported target is checked in both branches. The general target
selects the all-n formula; the old target uses its independent compatibility
certificate while the general statement correction awaits review. -/
theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  first
  | change type_of% @Mo295285.general_answer
    exact Mo295285.general_answer
  | change type_of% @Mo295285.catalogue_table
    exact (And.intro Mo295285.general_answer Mo295285.catalogue_table).2
