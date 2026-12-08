import Mathlib

/-!
# A harmonic function on a three-cycle

This verifies a concrete case of the cycle-graph example in the question: on
C₃, there is a Z/3Z-harmonic function distinguishing vertices 0 and 1.
The two neighbours of x are x+1 and x-1 modulo 3.

Source: https://mathoverflow.net/questions/424665
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_424665

theorem main : ∃ f : ZMod 3 → ZMod 3,
    (∀ x, 2 * f x = f (x+1) + f (x-1)) ∧ f 0 ≠ f 1 := by sorry

end OMA.S_mo_424665