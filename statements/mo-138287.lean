import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Exact maximum weight of a vertex sequence with neighbor resets

Source: https://mathoverflow.net/questions/138287
Author of the question: Mark Schmidt.
General solution and formal proof: AI-assisted research for @jsk1004ha.

This corrects the previous registration, which restricted the graph to two
vertices and the sequence to length three. The original question permits any
finite simple undirected graph, arbitrary real weights, and a prescribed length.

Legal expresses the original append rule: between consecutive occurrences of a
vertex there must be an occurrence of one of its neighbors. Consecutive letters
need not be adjacent. Ready examines the suffix after an occurrence and checks
that a neighbor is seen before the next occurrence, if there is a next one.

For a size b, initialValue is the sum of the b largest vertex weights. For a
size r, starValue is the greatest weight of a center together with r-1 distinct
neighbors. Edges between leaves are permitted. These are finite local maxima;
they do not optimize over legal words. A candidate is an initial size and a list
of star sizes whose total is k. Every used star size must actually exist.

The explicit answer is the maximum of these one-dimensional knapsack candidates.
The theorem asserts both the upper bound and an attaining legal word, and does
the same for the average when k is positive. The feasible-length premise is
necessary because, for example, an edgeless n-vertex graph has no legal word of
length greater than n. Empty graphs, isolated vertices, disconnected graphs,
negative weights, and length zero are otherwise included without restrictions.

The mathematical proof establishes the exact multiplicity criterion
  m(v) <= 1 + sum of m(u) over neighbors u of v,
then decomposes every feasible vector into one zero-one subset plus a list of
vertex-star indicators. Replacing each component by the best component of its
same size gives the formula, with every candidate attained by the criterion.

This registration intentionally leaves only main as the statement hole.
The separate proof file supplies the complete general proof. It is available
for review on the prepared proof branch:
https://github.com/jsk1004ha/open-math-agents/blob/mo-138287-general-proof/proofs/mo-138287.lean
-/

namespace OMA.S_mo_138287

universe u


/-- A neighbor of v occurs before its next occurrence, if there is one. -/
def Ready {V : Type*} (G : SimpleGraph V) (v : V) : List V → Prop
  | [] => True
  | u :: l => v ≠ u ∧ (G.Adj v u ∨ Ready G v l)

/-- Every repeat has a neighboring occurrence since the previous occurrence. -/
def Legal {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | v :: l => Ready G v l ∧ Legal G l

/-- The total, rather than average, weight of a word. -/
def wordWeight {V : Type*} (w : V → ℝ) (l : List V) : ℝ :=
  (l.map w).sum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A center and a nonempty subset of its neighbors; not necessarily induced. -/
def IsVertexStar (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ c ∈ S, 2 ≤ S.card ∧ ∀ x ∈ S, x ≠ c → G.Adj c x

/-- A finite subset maximum, used only at sizes with a witness. -/
noncomputable def subsetValue (w : V → ℝ) (p : Finset V → Prop) : ℝ :=
  sSup {t : ℝ | ∃ S : Finset V, p S ∧ (∑ v ∈ S, w v) = t}

/-- The best total weight of b distinct vertices. -/
noncomputable def initialValue (w : V → ℝ) (b : ℕ) : ℝ :=
  subsetValue w (fun S => S.card = b)

/-- The best total weight of an r-vertex star. -/
noncomputable def starValue (G : SimpleGraph V) (w : V → ℝ) (r : ℕ) : ℝ :=
  subsetValue w (fun S => IsVertexStar G S ∧ S.card = r)

/-- The size-only formula, excluding nonexistent base and star sizes. -/
def knapsackTotals (G : SimpleGraph V) (w : V → ℝ) (k : ℕ) : Set ℝ :=
  {t | ∃ b : ℕ, ∃ rs : List ℕ,
    b ≤ Fintype.card V ∧
      (∀ r ∈ rs, ∃ S : Finset V, IsVertexStar G S ∧ S.card = r) ∧
      b + rs.sum = k ∧ initialValue w b + (rs.map (starValue G w)).sum = t}

theorem main :
    ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (k : ℕ),
      (∃ l : List V, Legal G l ∧ l.length = k) →
      ((∀ l : List V, Legal G l → l.length = k →
          wordWeight w l ≤ sSup (knapsackTotals G w k)) ∧
        ∃ l : List V, Legal G l ∧ l.length = k ∧
          wordWeight w l = sSup (knapsackTotals G w k)) ∧
      (0 < k →
        (∀ l : List V, Legal G l → l.length = k →
          wordWeight w l / (k : ℝ) ≤ sSup (knapsackTotals G w k) / (k : ℝ)) ∧
        ∃ l : List V, Legal G l ∧ l.length = k ∧
          wordWeight w l / (k : ℝ) = sSup (knapsackTotals G w k) / (k : ℝ)) := by
  sorry

end OMA.S_mo_138287

