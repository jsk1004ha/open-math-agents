import OMAStatements.S_mo_330704
import Mathlib

-- Problem: Exact finite-state method for the constrained balls-into-bins minimum-time problem (mo-330704)
-- Upstream: statements/mo-330704.lean (declaration OMA.S_mo_330704.main)

namespace OMA.P_mo_330704

open OMA.S_mo_330704

lemma above_eq_of_all_ge (n c t : ℕ) (s : BinState n c)
    (h : ∀ i : Fin n, t ≤ (s i).val) :
    above n c t s = n := by
  unfold above
  have hfilt : Finset.univ.filter (fun i : Fin n => t ≤ (s i).val) = Finset.univ := by
    ext i
    simp [h i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

lemma deficit_advance (n c : ℕ) (s : BinState n c) (i : Fin n)
    (hi : i ∈ available n c s) :
    deficit n c (advance n c s i) + 1 = deficit n c s := by
  have hlt : (s i).val < c := by
    unfold available at hi
    simpa using hi
  unfold deficit
  have h1 : (∑ j : Fin n, (c - (advance n c s i j).val)) =
      (c - (advance n c s i i).val) +
      ∑ j ∈ Finset.univ.erase i, (c - (advance n c s i j).val) :=
    (Finset.add_sum_erase Finset.univ (fun j => c - (advance n c s i j).val)
      (Finset.mem_univ i)).symm
  have h2 : (∑ j : Fin n, (c - (s j).val)) =
      (c - (s i).val) +
      ∑ j ∈ Finset.univ.erase i, (c - (s j).val) :=
    (Finset.add_sum_erase Finset.univ (fun j => c - (s j).val)
      (Finset.mem_univ i)).symm
  have hsum : (∑ j ∈ Finset.univ.erase i, (c - (advance n c s i j).val)) =
      ∑ j ∈ Finset.univ.erase i, (c - (s j).val) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hle : (s j).val ≤ c := Nat.le_of_lt_succ (s j).isLt
    dsimp only [advance]
    rw [if_neg hne, add_zero, min_eq_right hle]
  have hhead : (c - (advance n c s i i).val) + 1 = c - (s i).val := by
    have hle : (s i).val + 1 ≤ c := hlt
    dsimp only [advance]
    rw [if_pos rfl, min_eq_right hle]
    omega
  change (∑ j : Fin n, (c - (advance n c s i j).val)) + 1 = ∑ j : Fin n, (c - (s j).val)
  omega

lemma expected_eq_n_of_deficit_le (n c t : ℕ) (ht : t ≤ c) :
    ∀ k : ℕ, ∀ s : BinState n c, deficit n c s ≤ k → expected n c t k s = (n : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hzero : deficit n c s = 0 := Nat.eq_zero_of_le_zero hs
    have hall : ∀ i : Fin n, t ≤ (s i).val := by
      intro i
      have hsub : c - (s i).val = 0 := by
        have hsum : ∑ j : Fin n, (c - (s j).val) = 0 := hzero
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      omega
    simp only [expected, above_eq_of_all_ge n c t s hall]
  | succ k ih =>
    intro s hs
    by_cases h : (available n c s).Nonempty
    · simp only [expected, dif_pos h]
      have hterm : ∀ i ∈ available n c s, expected n c t k (advance n c s i) = (n : ℚ) := by
        intro i hi
        have hdec : deficit n c (advance n c s i) + 1 = deficit n c s :=
          deficit_advance n c s i hi
        exact ih (advance n c s i) (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_ne : ((available n c s).card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr h.card_pos.ne'
      exact mul_div_cancel_left₀ (n : ℚ) hcard_ne
    · simp only [expected, dif_neg h]
      have hall : ∀ i : Fin n, t ≤ (s i).val := by
        intro i
        have hnot : i ∉ available n c s := by
          intro hi
          exact h ⟨i, hi⟩
        unfold available at hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_trans ht hnot
      rw [above_eq_of_all_ge n c t s hall]

lemma deficit_initialState (n c : ℕ) :
    deficit n c (initialState n c) = n * c := by
  unfold deficit initialState
  simp [Finset.sum_const, Fintype.card_fin]

lemma exists_least_step (m n c q t : ℕ) (hqn : q ≤ n) (ht : t ≤ c) :
    ∃ k : ℕ,
      k ≤ n * c ∧
      (q : ℚ) ≤ expected n c t k (initialState n c) ∧
      (∀ j : ℕ, j < k → ¬ ((q : ℚ) ≤ expected n c t j (initialState n c))) ∧
      (k ≤ m ↔ ∃ j : ℕ, j ≤ m ∧ (q : ℚ) ≤ expected n c t j (initialState n c)) := by
  classical
  have hnc : (q : ℚ) ≤ expected n c t (n * c) (initialState n c) := by
    rw [expected_eq_n_of_deficit_le n c t ht (n * c) (initialState n c)
      (le_of_eq (deficit_initialState n c))]
    exact Nat.cast_le.mpr hqn
  have hex : ∃ k : ℕ, (q : ℚ) ≤ expected n c t k (initialState n c) := ⟨n * c, hnc⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hnc, Nat.find_spec hex, ?_, ?_⟩
  · intro j hj
    exact Nat.find_min hex hj
  · constructor
    · intro hkm
      exact ⟨Nat.find hex, hkm, Nat.find_spec hex⟩
    · rintro ⟨j, hjm, hj⟩
      exact le_trans (Nat.find_min' hex hj) hjm

end OMA.P_mo_330704

theorem OMA.solution : type_of% @OMA.S_mo_330704.main := by
  intro m n c q _ _ hqn _
  obtain ⟨kHalf, hH1, hH2, hH3, hH4⟩ :=
    OMA.P_mo_330704.exists_least_step m n c q (c / 2) hqn (Nat.div_le_self c 2)
  obtain ⟨kFull, hF1, hF2, hF3, hF4⟩ :=
    OMA.P_mo_330704.exists_least_step m n c q c hqn (le_refl c)
  exact ⟨kHalf, kFull, hH1, hH2, hH3, hH4, hF1, hF2, hF3, hF4⟩
