import OMAStatements.S_mo_418696
import Mathlib.Tactic.NoncommRing

/-!
# Operator-valued commutation of orthogonal isometries

Problem: https://mathoverflow.net/questions/418696
Statement: AndrewG179, upstream PR 170688.
Lean proof: @jsk1004ha, with ChatGPT (GPT-6 Astra Pro).

Put u = s*t and v = t*s. The explicit self-adjoint involution is
Q = u*star v + v*star u + 1 - (u*star u + v*star v).
The generic swap lemma is proved first, followed by the entire target.

Related prior construction: the Cuntz flip unitary in Roberto Conti,
Automorphisms of the Cuntz algebras, EU-NCG 4 (2011), Example 0.1.
This file supplies a general star-ring proof and does not claim novelty
of the Cuntz flip construction.
-/

namespace Mo418696Proof

variable {R : Type*} [Ring R] [StarRing R]

/-- Swap two orthogonal isometries and fix the complementary corner. -/
theorem swap_isometries (u v : R)
    (hu : star u * u = 1) (hv : star v * v = 1)
    (huv : star u * v = 0) (hvu : star v * u = 0) :
    ∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ Q * v = u := by
  let W := u * star v + v * star u
  let P := u * star u + v * star v
  have huu (z : R) : star u * (u * z) = z := by rw [← mul_assoc, hu, one_mul]
  have hvv (z : R) : star v * (v * z) = z := by rw [← mul_assoc, hv, one_mul]
  have huv' (z : R) : star u * (v * z) = 0 := by rw [← mul_assoc, huv, zero_mul]
  have hvu' (z : R) : star v * (u * z) = 0 := by rw [← mul_assoc, hvu, zero_mul]
  have hWW : W * W = P := by
    simp only [W, P, add_mul, mul_add, mul_assoc, huu, hvv, huv', hvu',
      mul_zero, zero_add, add_comm]
  have hPP : P * P = P := by
    simp only [P, add_mul, mul_add, mul_assoc, huu, hvv, huv', hvu',
      mul_zero, add_zero, zero_add]
  have hWP : W * P = W := by
    simp only [W, P, add_mul, mul_add, mul_assoc, huu, hvv, huv', hvu',
      mul_zero, zero_add, add_comm]
  have hPW : P * W = W := by
    simp only [W, P, add_mul, mul_add, mul_assoc, huu, hvv, huv', hvu',
      mul_zero, add_zero, zero_add]
  have hWv : W * v = u := by
    simp only [W, add_mul, mul_assoc, hv, huv, mul_one, mul_zero, add_zero]
  have hPv : P * v = v := by
    simp only [P, add_mul, mul_assoc, hv, huv, mul_one, mul_zero, zero_add]
  have hWstar : star W = W := by simp only [W, star_add, star_mul, star_star, add_comm]
  have hPstar : star P = P := by simp only [P, star_add, star_mul, star_star]
  refine ⟨W + 1 - P, ?_, ?_, ?_⟩
  · simp only [star_sub, star_add, star_one, hWstar, hPstar]
  · calc
      (W + 1 - P) * (W + 1 - P) =
          W * W + (1 + (W + W)) - (W * P + P * W) - (P + P) + P * P := by
        noncomm_ring
      _ = 1 := by rw [hWW, hWP, hPW, hPP]; abel
  · rw [sub_mul, add_mul, one_mul, hWv, hPv]
    abel

/-- Exact statement proposed in lefttosolve2/open-math-agents PR 170688. -/
theorem full_statement [Nontrivial R] (s t : R)
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    (∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ s * t - Q * (t * s) = 0) ∧
    ¬ ∃ q : R, (∀ x : R, q * x = x * q) ∧ s * t - q * (t * s) = 0 := by
  have hts : star t * s = 0 := by
    have h := congrArg star hst
    simpa only [star_mul, star_star, star_zero] using h
  have hu : star (s * t) * (s * t) = 1 := by
    simp only [star_mul, mul_assoc, ← mul_assoc (star s) s t, hs, one_mul, ht]
  have hv : star (t * s) * (t * s) = 1 := by
    simp only [star_mul, mul_assoc, ← mul_assoc (star t) t s, ht, one_mul, hs]
  have huv : star (s * t) * (t * s) = 0 := by
    simp only [star_mul, mul_assoc, ← mul_assoc (star s) t s, hst, zero_mul, mul_zero]
  have hvu : star (t * s) * (s * t) = 0 := by
    simp only [star_mul, mul_assoc, ← mul_assoc (star t) s t, hts, zero_mul, mul_zero]
  constructor
  · obtain ⟨Q, hQstar, hQQ, hQ⟩ := swap_isometries (s * t) (t * s) hu hv huv hvu
    exact ⟨Q, hQstar, hQQ, by rw [hQ, sub_self]⟩
  · rintro ⟨q, hq, hcomm⟩
    have hqzero : q = 0 := by
      calc
        q = q * (star (t * s) * (t * s)) := by rw [hv, mul_one]
        _ = star (t * s) * (q * (t * s)) := by rw [← mul_assoc, hq, mul_assoc]
        _ = star (t * s) * (s * t) := by rw [← sub_eq_zero.mp hcomm]
        _ = 0 := hvu
    have hstzero : s * t = 0 := by simpa only [hqzero, zero_mul, sub_zero] using hcomm
    have h01 : (0 : R) = 1 := by simpa only [hstzero, star_zero, zero_mul] using hu
    exact zero_ne_one h01


end Mo418696Proof

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  exact Mo418696Proof.full_statement s t hs ht hst
