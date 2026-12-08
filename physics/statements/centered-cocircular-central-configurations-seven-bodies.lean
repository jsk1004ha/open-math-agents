import Mathlib

/-!
# Centered co-circular central configurations of seven bodies

Formal statement of the catalogue problem:
https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies

Source: Chenciner's question, Problem 12 in Albouy, Cabral and Santos,
Some problems on the classical n-body problem (2012):
https://arxiv.org/abs/1305.3191

The seven labelled positions belong to the Euclidean plane, lie on the unit
circle, and are pairwise distinct. Masses are arbitrary strictly positive real
numbers. The centre of mass is the literal mass-weighted sum divided by the
total mass; no normalization of the total mass is imposed. The force equation
uses every other body, the Newtonian inverse-cube distance factor, and one
common real multiplier. The conclusion requires equal masses and a regular
heptagon up to one common rotation and an arbitrary relabelling. Relabelling
also covers reversal of the cyclic order, so no orientation is prescribed.

This formal statement is submitted for review with its final theorem body
deliberately open. Chih-Yao Wu has published a broader classification with a
companion Lean development; it is acknowledged as prior work and is neither
assumed nor imported here:
https://hexagonmath.org/2611.00760v1
https://github.com/andersonwu2000/Asterism-formalizations/tree/4b489a4cf5273b2309d0cc32219ba3aa0ac4a10c/projects/acs12
-/

namespace OMA.Physics.centered_cocircular_central_configurations_seven_bodies

noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2)

abbrev Masses := Fin 7 → ℝ

abbrev Positions := Fin 7 → Point

/-- All seven masses are strictly positive; their total need not be one. -/
def PositiveMasses (m : Masses) : Prop :=
  ∀ i, 0 < m i

/-- Every position lies on the unit circle with centre at the origin. -/
def OnUnitCircle (q : Positions) : Prop :=
  ∀ i, ‖q i‖ = 1

/-- The usual centre of mass in the Euclidean plane. -/
def centerOfMass (m : Masses) (q : Positions) : Point :=
  (∑ i, m i)⁻¹ • ∑ i, m i • q i

/-- Newtonian acceleration of body `i`, with all six other bodies included. -/
def acceleration (m : Masses) (q : Positions) (i : Fin 7) : Point :=
  ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- All seven force equations hold with the same real multiplier. -/
def IsCentralConfiguration (m : Masses) (q : Positions) : Prop :=
  ∃ lam : ℝ, ∀ i, acceleration m q i = (-lam) • q i

/-- Every pair of bodies has the same mass. -/
def EqualMasses (m : Masses) : Prop :=
  ∀ i j, m i = m j

/-- A rotated regular heptagon, with no restriction on the original labels. -/
def IsRegularHeptagon (q : Positions) : Prop :=
  ∃ theta : ℝ, ∃ label : Equiv.Perm (Fin 7), ∀ k : Fin 7,
    q (label k) 0 = Real.cos (theta + 2 * Real.pi * (k.val : ℝ) / 7) ∧
    q (label k) 1 = Real.sin (theta + 2 * Real.pi * (k.val : ℝ) / 7)

/-- The exact universal assertion posed by the seven-body catalogue problem. -/
theorem main (m : Masses) (q : Positions)
    (hm : PositiveMasses m)
    (hq : OnUnitCircle q)
    (hdistinct : Function.Injective q)
    (hcenter : centerOfMass m q = 0)
    (hcentral : IsCentralConfiguration m q) :
    EqualMasses m ∧ IsRegularHeptagon q := by
  sorry

end

end OMA.Physics.centered_cocircular_central_configurations_seven_bodies
