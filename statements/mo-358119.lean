import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Counting all admissible tuples with a prescribed last offset

Source: https://mathoverflow.net/questions/358119/the-number-of-admissible-tuples-with-last-element-equal-to-h-k-1
Question by Lagrida Yassine, 21 April 2020.
General solution and formal proof prepared for @jsk1004ha.

The previous registration stated only the examples h = 6 and h = 8. This
statement gives an exact finite arithmetic formula for EVERY h > 0, over all
tuple lengths. An increasing tuple beginning at 0 and ending at h is represented
by its finite set of offsets in [0,h]. Ordering that set increasingly is its
unique inverse representation; the distinct endpoints ensure length at least 2.

Admissibility is exactly the source's prime-shift condition: for every prime q
there exists a prime p >= q such that q does not divide the product of p+x over
the offsets. This is not a claim about infinitely many simultaneous prime tuples.

Only primes q <= h+1 can obstruct a set of offsets in [0,h]. A witness chooses
one shift residue modulo each such q that avoids the two endpoints. The set
freePositions contains the interior offsets avoided by that same residue choice.
The explicit answer is inclusion-exclusion on the powersets of these sets:

  sum over nonempty T subset witnesses of
    (-1)^(|T|+1) * 2^(|intersection of freePositions(w) over w in T|).

The right-hand side has no admissibility predicate or quantification over
unbounded primes. It may have many terms: no efficient algorithm or asymptotic
estimate is claimed. The complete proof includes the equivalence of the original
prime-shift definition and the missing-residue condition, using Dirichlet's
theorem, and the finite inclusion-exclusion argument.

This is a correction of the existing mo-358119 registration, not a new problem
ID. Its existing proof PR can target this exact main after the correction lands.
The sole statement hole is the required body of main.
-/

open scoped BigOperators

namespace OMA.S_mo_358119

/-- The original question's condition on prime shifts and their product. -/
def primeAdmissible (S : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ p : ℕ,
    p.Prime ∧ q ≤ p ∧ ¬ q ∣ ∏ x ∈ S, (p + x)

/-- All potentially obstructing primes for offsets in [0,h]. -/
def smallPrimes (h : ℕ) : Finset ℕ :=
  (Finset.range (h + 2)).filter Nat.Prime

def interior (h : ℕ) : Finset ℕ := Finset.Ioo 0 h

/-- One shift residue modulo every potentially obstructing prime. -/
abbrev ResidueChoice (h : ℕ) := (q : smallPrimes h) → Fin q.val

/-- Residue choices avoiding both endpoints. -/
def witnesses (h : ℕ) : Finset (ResidueChoice h) :=
  Finset.univ.filter (fun w => ∀ q, ¬ q.val ∣ (w q).val ∧ ¬ q.val ∣ (w q).val + h)

/-- Interior offsets compatible with one complete residue choice. -/
def freePositions (h : ℕ) (w : ResidueChoice h) : Finset ℕ :=
  (interior h).filter (fun x => ∀ q, ¬ q.val ∣ (w q).val + x)

open Classical in
/-- All admissible increasing tuples, represented by their offset sets. -/
noncomputable def primeFamily (h : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (h + 1)).powerset.filter
    (fun S => 0 ∈ S ∧ h ∈ S ∧ primeAdmissible S)

/-- Explicit finite arithmetic answer, with every intersection evaluated. -/
def countFormula (h : ℕ) : ℤ :=
  ∑ t : (witnesses h).powerset.filter (·.Nonempty),
    (-1 : ℤ) ^ (t.val.card + 1) *
      2 ^ ((t.val.inf' (Finset.mem_filter.1 t.property).2 (freePositions h)).card)

theorem main :
    ∀ h : ℕ, 0 < h → ((primeFamily h).card : ℤ) = countFormula h := by
  sorry

end OMA.S_mo_358119
