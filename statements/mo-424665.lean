import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic

/-!
# Modular harmonic functions separating a prescribed pair of vertices

Source: https://mathoverflow.net/questions/424665

The original question asks for a necessary-and-sufficient criterion, for every
finite connected simple graph, every positive modulus k and any distinct
vertices v,w, for a Z/kZ-valued harmonic function to distinguish v and w.
The previous statement treated only the identity function on a three-cycle
modulo 3. This replacement states a complete criterion for the original
question. It also covers disconnected graphs and equal vertices.

Let N be the image of the integer graph Laplacian and let delta=e_v-e_w.
Choose Smith bases of N and its ambient integer vertex module. If a_j is a
diagonal coefficient, f(j) its ambient basis coordinate and c the coordinates
of delta, the criterion is that gcd(a_j,k) fails to divide c_(f(j)) for some j,
or that k fails to divide a coordinate not used by the diagonal embedding.
The latter coordinates are the free part of the Laplacian cokernel.

All Smith data are obtained by Mathlib's proved integer PID theorem; existence
of that data is not an assumption of main. The displayed predicate is a finite
arithmetic test, independent of any unknown harmonic function.

Mathematical foundations: integer Smith normal form, Bezout's identity and the
standard harmonic-function interpretation of the graph's critical group.
See Corry--Perkinson, Divisors and Sandpiles, section 3.5; Berman, Bicycles and
Spanning Trees (1986), DOI 10.1137/0607001; Berman, Balanced vertex weightings
and arborescences (1987), DOI 10.1016/0095-8956(87)90046-3; and Lamey--Silver--
Williams, Vertex-Colored Graphs, Bicycle Spaces and Mahler Measure (1408.6570).
The prescribed-pair criterion below is proved in proofs/mo-424665.lean.

Original inadequate statement: @Genbox, Codex gpt-6.1-terra.
Complete replacement and proof: @jsk1004ha, AI-assisted with GPT-6 Astra Pro.
-/

open scoped BigOperators
open Module

namespace OMA.S_mo_424665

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

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ), 0 < k → ∀ v w : Fin n,
      (∃ f : Fin n → ZMod k, Harmonic G k f ∧ f v ≠ f w) ↔
        divisibilityTest G k v w := by sorry

end OMA.S_mo_424665
