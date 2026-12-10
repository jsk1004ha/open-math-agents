import OMAStatements.S_higman_porc_conjecture
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Reduction R1 for Higman's PORC conjecture on the number of groups of order `p^n` (difficulty 90,
`higman-porc-conjecture`).

In `main`, we prove completely:
1. `groupCount_one`: `groupCount 1 = 1` (any two group structures on `Fin 1` are isomorphic via
   `Equiv.refl (Fin 1)`, and `Fin 1` carries a group structure transported from
   `Multiplicative (ZMod 1)`), completely resolving `n = 0` with `N = 1`, `f _ = Polynomial.C 1`.
2. `groupCount_prime`: for every prime `p`, `groupCount p = 1` (using `mulEquivOfPrimeCardEq`
   to show any two group structures on `Fin p` are isomorphic, and transporting the group
   structure of `Multiplicative (ZMod p)` onto `Fin p`), completely resolving `n = 1` with
   `N = 1`, `f _ = Polynomial.C 1`.

The remaining `n ≥ 2` cases are split into three classic regimes:
* `H1`: `2 ≤ n ≤ 7` (the known Higman–Sims–Newman–O'Brien–Vaughan-Lee PORC range).
* `H2`: `n = 8` (the first open boundary case).
* `H3`: `n ≥ 9` (general higher prime powers).
-/

namespace OMA.R_higman_porc_conjecture_R2

open OMA.S_higman_porc_conjecture

private lemma groupCount_one : groupCount 1 = 1 := by
  unfold groupCount
  have hne : Nonempty (Group (Fin 1)) := by
    let e : Fin 1 ≃ Multiplicative (ZMod 1) :=
      Fintype.equivOfCardEq (by simp)
    exact ⟨e.group⟩
  have hsub : Subsingleton (Quotient (groupIso 1)) := by
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂ a b fun G H => Quotient.sound ?_
    exact ⟨@MulEquiv.mk (Fin 1) (Fin 1) G.toMul H.toMul (Equiv.refl (Fin 1))
      (fun _ _ => Subsingleton.elim _ _)⟩
  have : Nonempty (Quotient (groupIso 1)) := ⟨Quotient.mk (groupIso 1) (Classical.choice hne)⟩
  let _ : Unique (Quotient (groupIso 1)) := uniqueOfSubsingleton (Classical.choice this)
  exact Nat.card_unique

private lemma groupCount_prime {p : ℕ} (hp : p.Prime) : groupCount p = 1 := by
  unfold groupCount
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne : Nonempty (Group (Fin p)) := by
    let e : Fin p ≃ Multiplicative (ZMod p) :=
      Fintype.equivOfCardEq (by simp [ZMod.card])
    exact ⟨e.group⟩
  have hsub : Subsingleton (Quotient (groupIso p)) := by
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂ a b fun G H => Quotient.sound ?_
    have hcard : Nat.card (Fin p) = p := by simp
    exact ⟨@mulEquivOfPrimeCardEq (Fin p) (Fin p) p G H _ hcard hcard⟩
  have : Nonempty (Quotient (groupIso p)) := ⟨Quotient.mk (groupIso p) (Classical.choice hne)⟩
  let _ : Unique (Quotient (groupIso p)) := uniqueOfSubsingleton (Classical.choice this)
  exact Nat.card_unique

/-- `H1` (`2 ≤ n ≤ 7`): Higman's PORC property for `p^n` with `2 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 7 →
    ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

/-- `H2` (`n = 8`): Higman's PORC property for groups of order `p^8` (the first open exponent). -/
def H2 : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
    ∀ p : ℕ, p.Prime →
      (groupCount (p ^ 8) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

/-- `H3` (`n ≥ 9`): Higman's PORC property for groups of order `p^n` with `9 ≤ n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_higman_porc_conjecture.main := by
  intro h1 h2 h3 n
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, zero_lt_one, fun _ => Polynomial.C 1, fun p _ => ?_⟩
    simp [groupCount_one]
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨1, zero_lt_one, fun _ => Polynomial.C 1, fun p hp => ?_⟩
      simp [groupCount_prime hp]
    · by_cases hn7 : n ≤ 7
      · exact h1 n (by omega) hn7
      · by_cases hn8 : n = 8
        · subst hn8
          exact h2
        · exact h3 n (by omega)

end OMA.R_higman_porc_conjecture_R2
