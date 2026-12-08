import Mathlib

/-!
Formal statement of the nine-dimensional homogeneous monostable simplex problem.
The ten vertices have equal mass. Barycentric gradients encode the affine
coordinates relative to the vertices; the dot product below is Euclidean.
The stability predicate uses strict positivity, excluding a projection onto
an edge or another proper subface of the facet.
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open Finset

/-- Euclidean dot product in coordinates. -/
def dot (x y : Fin 9 → ℝ) : ℝ := ∑ k, x k * y k

/-- The gradients of the ten affine barycentric coordinate functions.
For affinely independent vertices these exist uniquely. The first condition
records that their sum is zero, since the sum of the coordinates is one. -/
def BarycentricGradients (v u : Fin 10 → Fin 9 → ℝ) : Prop :=
  (∀ k : Fin 9, ∑ i : Fin 10, u i k = 0) ∧
  ∀ i j k : Fin 10,
    dot (u i) (fun a => v j a - v k a) =
      (if i = j then 1 else 0) - (if i = k then 1 else 0)

/-- Facet opposite vertex i is stable. For the centroid G, its projection
onto the facet hyperplane is G - u_i / (10 * dot u_i u_i).
The j-th barycentric coordinate at this projection equals
(1 - dot u_i u_j / dot u_i u_i) / 10. All nine other coordinates
must be strictly positive for the projection to lie in the relative interior.
-/
def StableFacet (u : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j ≠ i → dot (u i) (u j) < dot (u i) (u i)

/-- Is there a nondegenerate homogeneous 9-simplex with exactly one stable
facet? The auxiliary gradients are uniquely determined by its vertices. -/
theorem main :
    ∃ (v u : Fin 10 → Fin 9 → ℝ),
      AffineIndependent ℝ v ∧ BarycentricGradients v u ∧
      ∃! i : Fin 10, StableFacet u i := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
