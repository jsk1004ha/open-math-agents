import OMAStatements.S_zariski_cancellation_affine_three_space
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.FiniteType

/-!
Reduction R1 for the Zariski cancellation problem for `𝔸³` over `ℂ` (difficulty 95,
`zariski-cancellation-affine-three-space`).

In `main`, we prove completely:
1. `isDomain_of_poly_equiv`: any `ℂ`-algebra `A` with `A[T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]` is an
   integral domain (`IsDomain A`), by pulling back `IsDomain (MvPolynomial (Fin 4) ℂ)` along the
   injective ring homomorphism `e ∘ Polynomial.C`.
2. `isNoetherianRing_of_poly_equiv`: any such `A` is Noetherian (`IsNoetherianRing A`), as a
   surjective homomorphic image of `MvPolynomial (Fin 4) ℂ` via evaluation at `T = 0`.
3. `finiteType_of_poly_equiv`: any such `A` is a finitely generated `ℂ`-algebra
   (`Algebra.FiniteType ℂ A`).
4. Lifting a polynomial decomposition `A ≃ₐ[ℂ] B[U]` via `Polynomial.mapAlgEquiv` gives
   `B[U][T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]`, and composing `B ≃ₐ[ℂ] ℂ[x₁, x₂]` with
   `(MvPolynomial.finSuccEquiv ℂ 2).symm` recovers `A ≃ₐ[ℂ] ℂ[x₁, x₂, x₃]`.

This splits the conjecture into three classic algebraic-geometry components:
* `H1` (Existence of a locally nilpotent `ℂ`-derivation with a slice on `A`): every Noetherian
  finitely generated `ℂ`-algebra domain `A` with `A[T] ≅ ℂ[x₁, x₂, x₃, x₄]` admits a locally
  nilpotent derivation `D : Derivation ℂ A A` and an element `s : A` with `D s = 1`.
* `H2` (Slice Theorem in characteristic 0): any `ℂ`-algebra domain `A` admitting a locally
  nilpotent `ℂ`-derivation with a slice decomposes as a polynomial ring `A ≃ₐ[ℂ] Polynomial B`.
* `H3` (Double cancellation for `𝔸²` inside `𝔸⁴`, Fujita / Miyanishi–Sugie): any `ℂ`-algebra `B`
  with `B[U][T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]` satisfies `B ≃ₐ[ℂ] ℂ[x₁, x₂]`.
-/

namespace OMA.R_zariski_cancellation_affine_three_space_R2

open OMA.S_zariski_cancellation_affine_three_space

private lemma isDomain_of_poly_equiv {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) : IsDomain A := by
  have hinj : Function.Injective (e.toRingHom.comp Polynomial.C) :=
    e.injective.comp Polynomial.C_injective
  exact hinj.isDomain

private lemma isNoetherianRing_of_poly_equiv {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) : IsNoetherianRing A := by
  have : IsNoetherianRing (MvPolynomial (Fin 4) ℂ) := MvPolynomial.isNoetherianRing
  let f : MvPolynomial (Fin 4) ℂ →+* A :=
    (Polynomial.eval₂RingHom (RingHom.id A) 0).comp e.symm.toRingHom
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨e (Polynomial.C a), ?_⟩
    simp [f]
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin 4) ℂ) A f hsurj

private lemma finiteType_of_poly_equiv {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) : Algebra.FiniteType ℂ A := by
  let eval0 : Polynomial A →ₐ[ℂ] A :=
    { Polynomial.eval₂RingHom (RingHom.id A) 0 with
      commutes' := fun r => by simp [Algebra.algebraMap_eq_smul_one] }
  let f : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] A := eval0.comp e.symm.toAlgHom
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨e (Polynomial.C a), ?_⟩
    simp [f, eval0]
  exact Algebra.FiniteType.of_surjective f hsurj

/-- `H1` (Existence of a locally nilpotent `ℂ`-derivation with a slice): every Noetherian
finitely generated `ℂ`-algebra domain `A` with `A[T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]` admits a locally
nilpotent `ℂ`-derivation `D : Derivation ℂ A A` and a slice `s : A` with `D s = 1`. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    IsDomain A → IsNoetherianRing A → Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
      ∃ (D : Derivation ℂ A A) (s : A),
        (∀ a : A, ∃ n : ℕ, (D^[n]) a = 0) ∧ D s = 1

/-- `H2` (Slice Theorem in characteristic 0): if a `ℂ`-algebra domain `A` admits a locally
nilpotent `ℂ`-derivation `D` with a slice `s : A` (`D s = 1`), then `A` is isomorphic as a
`ℂ`-algebra to a polynomial ring `Polynomial B` over some `ℂ`-algebra `B`. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    IsDomain A →
    (∃ (D : Derivation ℂ A A) (s : A), (∀ a : A, ∃ n : ℕ, (D^[n]) a = 0) ∧ D s = 1) →
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B), Nonempty (A ≃ₐ[ℂ] Polynomial B)

/-- `H3` (Double cancellation for `𝔸²` inside `𝔸⁴`): if `B[U][T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]` for a
`ℂ`-algebra `B`, then `B ≃ₐ[ℂ] ℂ[x₁, x₂]`. -/
def H3 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B],
    Nonempty (Polynomial (Polynomial B) ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
      Nonempty (B ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_zariski_cancellation_affine_three_space.main := by
  intro h1 h2 h3 A _ _ ⟨e⟩
  have hdom : IsDomain A := isDomain_of_poly_equiv e
  have hnoeth : IsNoetherianRing A := isNoetherianRing_of_poly_equiv e
  have hft : Algebra.FiniteType ℂ A := finiteType_of_poly_equiv e
  have hlnd := h1 A hdom hnoeth hft ⟨e⟩
  rcases h2 A hdom hlnd with ⟨B, hBring, hBalg, ⟨eB⟩⟩
  let _ := hBring
  let _ := hBalg
  have e4 : Polynomial (Polynomial B) ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    (Polynomial.mapAlgEquiv eB.symm).trans e
  rcases h3 B ⟨e4⟩ with ⟨e2⟩
  exact ⟨eB.trans ((Polynomial.mapAlgEquiv e2).trans (MvPolynomial.finSuccEquiv ℂ 2).symm)⟩

end OMA.R_zariski_cancellation_affine_three_space_R2
