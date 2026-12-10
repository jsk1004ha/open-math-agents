import OMAStatements.S_erdos_1170

/-!
Reduction R1 for Erdős Problem 1170 (`erdos-1170`): consistency with ZFC of
`ω₂ → (α)²₂` for all `α < ω₂`.

In `main`, we prove completely:
1. `pairPartition_of_isEmptySet`: inside any membership structure `E`, the partition relation
   `PairPartition E κ α` holds unconditionally whenever `IsEmptySet E α` (witnessing `H = α`
   and `f = α` as the empty order isomorphism).
2. `trichotomy_below_omega2`: from `IsNextCardinal E ω₁ ω₂`, every `α` with `E α ω₂` satisfies
   `α = ω₁ ∨ E α ω₁ ∨ E ω₁ α`.

This reduces `main` to three mathematically distinct hypotheses:
* `H1` (Uncountable ordinals `ω₁ < α < ω₂`): existence of a ZFC model `E` with `ω, ω₁, ω₂`
  satisfying `PairPartition E ω₂ α` for all `α` with `E α ω₂` and `E ω₁ α`.
* `H2` (Baumgartner–Hajnal theorem in ZFC for non-empty countable ordinals): in every ZFC
  model `E` with `ω, ω₁, ω₂`, `PairPartition E ω₂ α` holds for every non-empty `α` with `E α ω₁`.
* `H3` (Boundary / downward closure at `ω₁` in ZFC): in every ZFC model `E` with `ω, ω₁, ω₂`,
  `PairPartition E ω₂ α` for all `ω₁ < α < ω₂` implies `PairPartition E ω₂ ω₁`.
-/

namespace OMA.R_erdos_1170_R1

open OMA.S_erdos_1170

private lemma pairPartition_of_isEmptySet (E : Membership) (κ α : ℕ) (hα : IsEmptySet E α) :
    PairPartition E κ α := by
  intro red _
  refine ⟨α, fun x hx => (hα x hx).elim, ?_, true, fun x _ hx => (hα x hx).elim⟩
  refine ⟨α, ⟨fun p hp => (hα p hp).elim, fun x hx => (hα x hx).elim⟩,
    fun x hx => (hα x hx).elim, fun i _ _ _ hi => (hα i hi).elim⟩

private lemma trichotomy_below_omega2 (E : Membership) (ω₁ ω₂ α : ℕ)
    (hnext : IsNextCardinal E ω₁ ω₂) (hα : E α ω₂) :
    α = ω₁ ∨ E α ω₁ ∨ E ω₁ α := by
  have hord : IsOrdinal E ω₂ := hnext.1.1
  have hω₁ : E ω₁ ω₂ := hnext.2.1
  exact hord.2.2 α ω₁ hα hω₁

/-- `H1` (Uncountable ordinals `ω₁ < α < ω₂`): there is a model `E` of ZFC with `ω, ω₁, ω₂`
satisfying `ω₂ → (α)²₂` for every ordinal `α` with `ω₁ < α < ω₂`. -/
def H1 : Prop :=
  ∃ E : Membership, ModelsZFC E ∧
    ∃ ω ω₁ ω₂, IsOmega E ω ∧ IsNextCardinal E ω ω₁ ∧
      IsNextCardinal E ω₁ ω₂ ∧ ∀ α, E α ω₂ → E ω₁ α → PairPartition E ω₂ α

/-- `H2` (Baumgartner–Hajnal in ZFC for non-empty countable ordinals): in every ZFC model `E`
with `ω, ω₁, ω₂`, `ω₂ → (α)²₂` holds for every non-empty ordinal `α < ω₁`. -/
def H2 : Prop :=
  ∀ E : Membership, ModelsZFC E →
    ∀ ω ω₁ ω₂, IsOmega E ω → IsNextCardinal E ω ω₁ → IsNextCardinal E ω₁ ω₂ →
      ∀ α, E α ω₁ → (∃ x, E x α) → PairPartition E ω₂ α

/-- `H3` (Downward monotonicity at `ω₁` in ZFC): in every ZFC model `E` with `ω, ω₁, ω₂`,
if `ω₂ → (α)²₂` holds for all `ω₁ < α < ω₂`, then `ω₂ → (ω₁)²₂` holds as well. -/
def H3 : Prop :=
  ∀ E : Membership, ModelsZFC E →
    ∀ ω ω₁ ω₂, IsOmega E ω → IsNextCardinal E ω ω₁ → IsNextCardinal E ω₁ ω₂ →
      (∀ α, E α ω₂ → E ω₁ α → PairPartition E ω₂ α) → PairPartition E ω₂ ω₁

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1170.main := by
  rintro ⟨E, hZFC, ω, ω₁, ω₂, hω, hω₁, hω₂, hbig⟩ hBH hdown
  refine ⟨E, hZFC, ω, ω₁, ω₂, hω, hω₁, hω₂, ?_⟩
  intro α hα
  rcases trichotomy_below_omega2 E ω₁ ω₂ α hω₂ hα with heq | hlt | hgt
  · rw [heq]
    exact hdown E hZFC ω ω₁ ω₂ hω hω₁ hω₂ hbig
  · by_cases hne : ∃ x, E x α
    · exact hBH E hZFC ω ω₁ ω₂ hω hω₁ hω₂ α hlt hne
    · have hempty : IsEmptySet E α := fun x hx => hne ⟨x, hx⟩
      exact pairPartition_of_isEmptySet E ω₂ α hempty
  · exact hbig α hα hgt

end OMA.R_erdos_1170_R1
