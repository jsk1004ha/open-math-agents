import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic

/-!
# Modular harmonic functions separating two vertices

Source: https://mathoverflow.net/questions/424665/mathbb-z-k-harmonic-function-that-distinguishes-two-vertices-of-a-graph
Formalization: @jsk1004ha; AI-assisted with GPT-6 Astra Pro.

For every finite simple graph, every positive modulus, and every prescribed
vertex pair, determine exactly when a modular harmonic function separates them.
The criterion is a finite integer gcd/divisibility test in Smith coordinates.
Smith normal form is provided unconditionally by the integer PID theorem.
Connected graphs from the source are included; connectedness is unnecessary.
-/

open scoped BigOperators
open Module Matrix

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


/-- Full finite-graph arithmetic characterization of modular separation. -/
theorem main (k : ℕ) (hk : 0 < k) (v w : V) :
    (∃ f : V → ZMod k, Harmonic G k f ∧ f v ≠ f w) ↔
      divisibilityTest G k v w := by sorry

end OMA.S_mo_424665
