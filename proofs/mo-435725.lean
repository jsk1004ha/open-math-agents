import OMAStatements.S_mo_435725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  have hnonneg : ∀ x : V, 0 ≤ D x (σ x) - p x - p (σ x) := by
    intro x
    linarith [hp x (σ x)]
  have hsum_eq :
      ∑ x : V, (D x (σ x) - p x - p (σ x)) =
        (∑ x : V, D x (σ x)) - 2 * (∑ x : V, p x) := by
    simp only [Finset.sum_sub_distrib]
    have hperm : ∑ x : V, p (σ x) = ∑ x : V, p x :=
      Equiv.sum_comp σ p
    linarith
  have hsingle : ∀ a : V, D a (σ a) - p a - p (σ a) ≤ U - 2 * (∑ x : V, p x) := by
    intro a
    have hle :
        D a (σ a) - p a - p (σ a) ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
      Finset.single_le_sum (fun x _ => hnonneg x) (Finset.mem_univ a)
    linarith
  constructor
  · intro huv
    have h1 := hsingle u
    rw [huv] at h1
    linarith
  · intro hvu
    have h2 := hsingle v
    rw [hvu, hD v u] at h2
    linarith
