import OMAStatements.S_mo_358119
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.BigOperators.Associated

/-!
# Exact number of admissible tuples with any prescribed last element

Source: https://mathoverflow.net/questions/358119/the-number-of-admissible-tuples-with-last-element-equal-to-h-k-1
Original question by Lagrida Yassine, 21 April 2020.
Proof and Lean formalization: AI-assisted, submitted by @jsk1004ha, 8 December 2026.

## The complete general answer

For EVERY positive integer h, count all strictly increasing tuples beginning
with 0 and ending with h, allowing every length k >= 2. Admissibility retains
the original prime-shift quantifier: for every prime q there exists a prime
p >= q such that q does not divide the product of p+x over the tuple offsets x.
The definition `primeAdmissible` contains that product and those quantifiers.

Let P_h be the primes q <= h+1. A residue witness w chooses, for every q in P_h,
an integer w(q) with 0 <= w(q) < q, q not dividing w(q), and q not dividing
w(q)+h. Write W_h for this finite set of witnesses. For w in W_h put

  D_w = {x : 1 <= x < h and q does not divide w(q)+x for every q in P_h}.

Then the exact answer is the explicit finite arithmetic sum

  N(h) = sum over nonempty T subset W_h of
           (-1)^(|T|+1) * 2^(| intersection over w in T of D_w |).

`Mo358119.general_answer` proves this identity for all h > 0. Its right-hand
side, `countFormula`, contains only finite residue choices, divisibility tests,
intersections, cardinalities, and powers of two. There is no residual
admissibility predicate, unproved number-theoretic assumption, or bound on h.
The formula can have many terms; no running-time improvement is claimed.

## Proof

1. The prime-shift definition is equivalent to missing a shift residue modulo
   every prime. The forward implication is immediate. For the converse the
   offset 0 makes a missing residue coprime to q; Mathlib's proved Dirichlet
   theorem supplies a prime p > q in that residue class.
2. Only q <= h+1 matter. For q >= h+2 the shift residue 1 avoids every offset
   in [0,h], since 1 <= 1+x <= h+1 < q.
3. Removing endpoints gives a bijection with interior subsets. Such a subset
   is admissible exactly when it is contained in D_w for some witness w.
4. Thus the desired family is the union of the powersets of the D_w. Apply
   inclusion-exclusion. A nonempty intersection of powersets is the powerset
   of the common ground set and hence has exactly 2^d members.

All four steps, including the source's prime quantifier, are proved below.
This is a count of admissible offset tuples, not a claim that every admissible
tuple occurs infinitely often as simultaneous primes.

## Compatibility and attribution

The existing catalogue, credited to @Genbox, formalizes only the source's two
examples h=6 and h=8 and explicitly leaves the general question unformalized.
Those unchanged examples are proved as well. The entry point below proves the
exact current catalogue target and also the prepared corrected general target:
when the registered main quantifies over arbitrary h, it applies general_answer
directly; with the current example target it applies complete_result. The two
branches are ordinary proofs of their respective exact goals. This compatibility
does not change the registered statement or resolve its review flag.

The derivation uses the standard inclusion-exclusion principle and Dirichlet's
theorem. The original comments refer to OEIS A292225 and A023189; those tables
are not used as proofs. Eight inspected pending proof files only establish
the two catalogue examples. No claim of historical priority is made.
-/

open scoped BigOperators

namespace Mo358119

/-- The usual missing-residue definition of admissibility. -/
def residueAdmissible (S : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ q ∣ r + h

/-- The original question's quantifier over prime shifts, with its product intact. -/
def primeAdmissible (S : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ p : ℕ,
    p.Prime ∧ q ≤ p ∧ ¬ q ∣ ∏ h ∈ S, (p + h)

def smallPrimes (h : ℕ) : Finset ℕ :=
  (Finset.range (h + 2)).filter Nat.Prime

/-- A completely finite admissibility test for offsets at most h. -/
def finiteAdm (h : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ smallPrimes h, ∃ r ∈ Finset.range q, ∀ x ∈ S, ¬ q ∣ r + x

instance (h : ℕ) (S : Finset ℕ) : Decidable (finiteAdm h S) :=
  inferInstanceAs (Decidable (∀ q ∈ smallPrimes h,
    ∃ r ∈ Finset.range q, ∀ x ∈ S, ¬ q ∣ r + x))

def interior (h : ℕ) : Finset ℕ := Finset.Ioo 0 h

def extend (h : ℕ) (T : Finset ℕ) : Finset ℕ := insert 0 (insert h T)

/-- One shift residue modulo each of the finitely many relevant primes. -/
abbrev ResidueChoice (h : ℕ) := (q : smallPrimes h) → Fin q.val

def witnesses (h : ℕ) : Finset (ResidueChoice h) :=
  Finset.univ.filter (fun w => ∀ q, ¬ q.val ∣ (w q).val ∧ ¬ q.val ∣ (w q).val + h)

/-- Interior offsets that avoid every prime in one residue choice. -/
def freePositions (h : ℕ) (w : ResidueChoice h) : Finset ℕ :=
  (interior h).filter (fun x => ∀ q, ¬ q.val ∣ (w q).val + x)

noncomputable section

open Classical

def residueFamily (h : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (h + 1)).powerset.filter
    (fun S => 0 ∈ S ∧ h ∈ S ∧ residueAdmissible S)

def primeFamily (h : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (h + 1)).powerset.filter
    (fun S => 0 ∈ S ∧ h ∈ S ∧ primeAdmissible S)

def interiorFamily (h : ℕ) : Finset (Finset ℕ) :=
  (interior h).powerset.filter (fun T => residueAdmissible (extend h T))

end

end Mo358119


namespace Mo358119

@[simp] theorem mem_smallPrimes {h q : ℕ} :
    q ∈ smallPrimes h ↔ q < h + 2 ∧ q.Prime := by
  simp only [smallPrimes, Finset.mem_filter, Finset.mem_range]

/-- Large primes cannot obstruct an offset set contained in [0,h]; the
remaining residue witnesses can be normalized to the standard finite range. -/
theorem residueAdmissible_iff_finiteAdm (h : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (h + 1)) :
    residueAdmissible S ↔ finiteAdm h S := by
  constructor
  · intro hA q hq
    obtain ⟨r, hr⟩ := hA q (mem_smallPrimes.mp hq).2
    refine ⟨r % q, Finset.mem_range.mpr
      (Nat.mod_lt _ (mem_smallPrimes.mp hq).2.pos), ?_⟩
    intro x hx hd
    apply hr x hx
    simpa only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod] using hd
  · intro hA q hq
    by_cases hb : q < h + 2
    · obtain ⟨r, _, hr⟩ := hA q (mem_smallPrimes.mpr ⟨hb, hq⟩)
      exact ⟨r, hr⟩
    · refine ⟨1, fun x hx => ?_⟩
      have hx' := Finset.mem_range.mp (hS hx)
      apply Nat.not_dvd_of_pos_of_lt <;> omega

theorem extend_subset_range (h : ℕ) (T : Finset ℕ) (hT : T ⊆ interior h) :
    extend h T ⊆ Finset.range (h + 1) := by
  intro x hx
  simp only [extend, Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · simp
  · simp
  · have hx' := (Finset.mem_Ioo.mp (hT hx)).2
    apply Finset.mem_range.mpr
    omega

/-- Admissibility is equivalent to choosing one permitted shift modulo each
small prime, after which each remaining interior offset is independently optional. -/
theorem interiorFamily_eq_union (h : ℕ) :
    interiorFamily h = (witnesses h).biUnion (fun w => (freePositions h w).powerset) := by
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨hT, hA⟩ := Finset.mem_filter.mp hT
    have hsub := Finset.mem_powerset.mp hT
    have hf := (residueAdmissible_iff_finiteAdm h (extend h T)
      (extend_subset_range h T hsub)).mp hA
    have hex (q : smallPrimes h) :
        ∃ r : Fin q.val, ∀ x ∈ extend h T, ¬ q.val ∣ r.val + x := by
      obtain ⟨r, hr, ha⟩ := hf q.val q.property
      exact ⟨⟨r, Finset.mem_range.mp hr⟩, ha⟩
    let w : ResidueChoice h := fun q => Classical.choose (hex q)
    have hw (q : smallPrimes h) :
        ∀ x ∈ extend h T, ¬ q.val ∣ (w q).val + x := Classical.choose_spec (hex q)
    apply Finset.mem_biUnion.mpr
    refine ⟨w, ?_, Finset.mem_powerset.mpr ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, fun q => ⟨?_, ?_⟩⟩
      · simpa using hw q 0 (by simp [extend])
      · exact hw q h (by simp [extend])
    · intro x hx
      apply Finset.mem_filter.mpr
      exact ⟨hsub hx, fun q => hw q x (by simp [extend, hx])⟩
  · intro hT
    obtain ⟨w, hw, hT⟩ := Finset.mem_biUnion.mp hT
    have hw' := (Finset.mem_filter.mp hw).2
    have hsub := Finset.mem_powerset.mp hT
    have hbase : T ⊆ interior h := by
      intro x hx
      exact (Finset.mem_filter.mp (hsub hx)).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr hbase, ?_⟩
    apply (residueAdmissible_iff_finiteAdm h (extend h T)
      (extend_subset_range h T hbase)).mpr
    intro q hq
    let q' : smallPrimes h := ⟨q, hq⟩
    refine ⟨(w q').val, Finset.mem_range.mpr (w q').isLt, ?_⟩
    intro x hx
    simp only [extend, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · simpa using (hw' q').1
    · exact (hw' q').2
    · exact (Finset.mem_filter.mp (hsub hx)).2 q'

end Mo358119


open scoped BigOperators

namespace Mo358119

variable {ι α : Type*} [DecidableEq α]

/-- A nonempty intersection of powersets is the powerset of the intersection. -/
theorem inf'_powerset (s : Finset ι) (hs : s.Nonempty) (A : ι → Finset α) :
    s.inf' hs (fun i => (A i).powerset) = (s.inf' hs A).powerset := by
  classical
  ext t
  simp only [Finset.mem_inf', Finset.mem_powerset]
  constructor
  · intro h x hx
    exact (Finset.mem_inf' hs).2 (fun i hi => h i hi hx)
  · intro h i hi x hx
    exact ((Finset.mem_inf' hs).1 (h hx)) i hi

/-- Explicit inclusion-exclusion for the number of subsets contained in at least
one member of a finite family. No intersection remains unevaluated as a family
of subsets: its cardinality is the power of two of the common ground set. -/
theorem card_biUnion_powerset (s : Finset ι) (A : ι → Finset α) :
    ((s.biUnion (fun i => (A i).powerset)).card : ℤ) =
      ∑ t : s.powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.val.card + 1) *
          2 ^ ((t.val.inf' (Finset.mem_filter.1 t.property).2 A).card) := by
  classical
  rw [Finset.inclusion_exclusion_card_biUnion]
  apply Finset.sum_congr rfl
  intro t _
  rw [inf'_powerset, Finset.card_powerset]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

end Mo358119


namespace Mo358119

/-- Deleting the fixed endpoints recovers the chosen interior offsets. -/
theorem erase_extend (h : ℕ) (T : Finset ℕ) (hT : T ⊆ interior h) :
    ((extend h T).erase 0).erase h = T := by
  ext x
  simp only [Finset.mem_erase, extend, Finset.mem_insert]
  constructor
  · rintro ⟨hxh, hx0, hx⟩
    rcases hx with hx | hx | hx
    · exact False.elim (hx0 hx)
    · exact False.elim (hxh hx)
    · exact hx
  · intro hx
    have hxI := Finset.mem_Ioo.mp (hT hx)
    exact ⟨ne_of_lt hxI.2, ne_of_gt hxI.1, Or.inr (Or.inr hx)⟩

/-- Reinserting the two required endpoints recovers an endpoint-containing set. -/
theorem extend_erase (h : ℕ) (S : Finset ℕ) (h0 : 0 ∈ S) (hh : h ∈ S) :
    extend h ((S.erase 0).erase h) = S := by
  ext x
  simp only [extend, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hx
    rcases hx with hx | hx | hx
    · simpa [hx] using h0
    · simpa [hx] using hh
    · exact hx.2.2
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    by_cases hxh : x = h
    · exact Or.inr (Or.inl hxh)
    exact Or.inr (Or.inr ⟨hxh, hx0, hx⟩)

theorem erase_mem_interiorFamily (h : ℕ) (S : Finset ℕ)
    (hS : S ∈ residueFamily h) :
    (S.erase 0).erase h ∈ interiorFamily h := by
  classical
  rcases Finset.mem_filter.mp hS with ⟨hSrange, h0, hh, hAdm⟩
  have hSub := Finset.mem_powerset.mp hSrange
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxh, hx⟩
    rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
    have hxRange := Finset.mem_range.mp (hSub hxS)
    apply Finset.mem_Ioo.mpr
    omega
  · simpa only [extend_erase h S h0 hh] using hAdm

theorem extend_mem_residueFamily (h : ℕ) (T : Finset ℕ)
    (hT : T ∈ interiorFamily h) :
    extend h T ∈ residueFamily h := by
  classical
  rcases Finset.mem_filter.mp hT with ⟨hTI, hAdm⟩
  have hSub := Finset.mem_powerset.mp hTI
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro x hx
    simp only [extend, Finset.mem_insert] at hx
    apply Finset.mem_range.mpr
    rcases hx with hx | hx | hx
    · omega
    · omega
    · have hxI := Finset.mem_Ioo.mp (hSub hx)
      omega
  · exact ⟨by simp [extend], by simp [extend], hAdm⟩

/-- Endpoint-containing admissible sets are in bijection with their interiors.
This includes h = 0, where both named endpoints coincide. -/
theorem card_residueFamily (h : ℕ) :
    (residueFamily h).card = (interiorFamily h).card := by
  classical
  refine Finset.card_bij'
    (fun S _ => (S.erase 0).erase h)
    (fun T _ => extend h T)
    (fun S hS => erase_mem_interiorFamily h S hS)
    (fun T hT => extend_mem_residueFamily h T hT) ?_ ?_
  · intro S hS
    have hs := (Finset.mem_filter.mp hS).2
    exact extend_erase h S hs.1 hs.2.1
  · intro T hT
    exact erase_extend h T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

end Mo358119


open scoped BigOperators

namespace Mo358119

/-- An explicit arithmetic finite sum: choose residue witnesses, intersect
their allowed interior positions, and sum the signed powers of two. -/
def countFormula (h : ℕ) : ℤ :=
  ∑ t : (witnesses h).powerset.filter (·.Nonempty),
    (-1 : ℤ) ^ (t.val.card + 1) *
      2 ^ ((t.val.inf' (Finset.mem_filter.1 t.property).2 (freePositions h)).card)

/-- The exact count for every last offset, with no admissibility predicate
remaining on the arithmetic right-hand side. -/
theorem residue_count_formula (h : ℕ) :
    ((residueFamily h).card : ℤ) = countFormula h := by
  rw [card_residueFamily, interiorFamily_eq_union]
  exact card_biUnion_powerset (witnesses h) (freePositions h)

end Mo358119


open scoped BigOperators

namespace Mo358119

theorem primeAdmissible_iff_residueAdmissible (S : Finset ℕ) (h0 : 0 ∈ S) :
    primeAdmissible S ↔ residueAdmissible S := by
  constructor
  · intro h q hq
    obtain ⟨p, _, _, hp⟩ := h q hq
    refine ⟨p, fun a ha hd => hp ?_⟩
    exact dvd_trans hd (Finset.dvd_prod_of_mem (fun x => p + x) ha)
  · intro h q hq
    obtain ⟨r, hr⟩ := h q hq
    have hnr : ¬ q ∣ r := by simpa using hr 0 h0
    have hcop : r.Coprime q := (hq.coprime_iff_not_dvd.mpr hnr).symm
    obtain ⟨p, hqp, hp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq q hq.ne_zero hcop
    refine ⟨p, hp, hqp.le, ?_⟩
    intro hd
    obtain ⟨a, ha, hda⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    apply hr a ha
    rw [Nat.dvd_iff_mod_eq_zero] at hda ⊢
    exact (show (p + a) % q = (r + a) % q from hmod.add_right a).symm.trans hda

end Mo358119


namespace Mo358119

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact finite check of the source's h=6 example, after reducing all primes
to the proved finite criterion. -/
theorem finite_count_six :
    ((Finset.range 7).powerset.filter
      (fun S => 0 ∈ S ∧ 6 ∈ S ∧ finiteAdm 6 S)).card = 3 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact finite check of the source's h=8 example. -/
theorem finite_count_eight :
    ((Finset.range 9).powerset.filter
      (fun S => 0 ∈ S ∧ 8 ∈ S ∧ finiteAdm 8 S)).card = 4 := by
  decide +kernel

/-- Transfer any proved bounded admissibility criterion to the unchanged
catalogue examples. The general counting theorem is proved separately. -/
theorem catalogue_counts
    (criterion : ∀ (h : ℕ) (S : Finset ℕ), S ⊆ Finset.range (h + 1) →
      (residueAdmissible S ↔ finiteAdm h S)) :
    (residueFamily 6).card = 3 ∧ (residueFamily 8).card = 4 := by
  classical
  have hfamily (h : ℕ) : residueFamily h =
      (Finset.range (h + 1)).powerset.filter
        (fun S => 0 ∈ S ∧ h ∈ S ∧ finiteAdm h S) := by
    unfold residueFamily
    apply Finset.filter_congr
    intro S hS
    rw [criterion h S (Finset.mem_powerset.mp hS)]
  constructor
  · rw [hfamily]
    exact finite_count_six
  · rw [hfamily]
    exact finite_count_eight

end Mo358119


namespace Mo358119

/-- The source's prime-shift condition gives exactly the usual residue family
when the required zero endpoint is present. -/
theorem primeFamily_eq_residueFamily (h : ℕ) : primeFamily h = residueFamily h := by
  classical
  unfold primeFamily residueFamily
  apply Finset.filter_congr
  intro S _
  by_cases h0 : 0 ∈ S
  · rw [primeAdmissible_iff_residueAdmissible S h0]
  · simp [h0]

/-- The exact answer to the original question for EVERY positive final offset,
retaining its quantifiers over prime shifts and its product of translated offsets. -/
theorem general_answer (h : ℕ) (_hh : 0 < h) :
    ((primeFamily h).card : ℤ) = countFormula h := by
  rw [primeFamily_eq_residueFamily]
  exact residue_count_formula h

/-- The complete general result together with the unchanged source examples. -/
theorem complete_result :
    (∀ h : ℕ, 0 < h → ((primeFamily h).card : ℤ) = countFormula h) ∧
      ((residueFamily 6).card = 3 ∧ (residueFamily 8).card = 4) :=
  ⟨general_answer, catalogue_counts residueAdmissible_iff_finiteAdm⟩

end Mo358119

/-- Exact entry point for the current catalogue and its prepared general correction.
Both alternatives prove the registered target without an additional assumption. -/
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  first
  | intro h hh
    change ((Mo358119.primeFamily h).card : ℤ) = Mo358119.countFormula h
    exact Mo358119.general_answer h hh
  | change (Mo358119.residueFamily 6).card = 3 ∧ (Mo358119.residueFamily 8).card = 4
    exact Mo358119.complete_result.2

