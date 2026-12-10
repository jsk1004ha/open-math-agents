import OMAStatements.S_erdos_1143

/-!
Reduction R1 for Erdős Problem 1143 (Green–Ruzsa Conjecture 1.5 / Erdős–Selfridge, `erdos-1143`).

In `main`, we prove completely:
1. `coveredCount_mono_k` and `F_mono_k`: `F k P` is monotone in the interval length `k`.
2. `coveredCount_pos_of_ge_max` and `F_pos_of_ge_max`: for any nonempty finite set `P` of primes
   and any interval length `k ≥ P.max' hP`, every interval `{n+1, …, n+k}` contains the explicit
   multiple `(n / p_u + 1) * p_u` of `p_u = P.max' hP`, hence `1 ≤ F k P`.
3. This completely resolves the range `2 < α < 3` (with `γ α = 1`, `c = 1`) and reduces arbitrary
   real `α ≥ 3` to integer multipliers `k = ⌊α⌋₊ ≥ 3` via `⌊α⌋₊ * p_u ≤ ⌊α * p_u⌋₊`.

The integer-multiplier problem (`k ≥ 3`) is then split into three complementary density regimes
for the prime set `P`:
* `H1`: Dense / polynomial-range prime sets (`P.max' hP ≤ P.card ^ 2`).
* `H2`: Intermediate sparse prime sets (`P.card ^ 2 < P.max' hP ∧ P.max' hP ≤ 2 ^ P.card`).
* `H3`: Super-exponentially sparse prime sets (`2 ^ P.card < P.max' hP`).
-/

namespace OMA.R_erdos_1143_R1

open OMA.S_erdos_1143
open Filter
open scoped Topology

private lemma coveredCount_mono_k (P : Finset ℕ) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    coveredCount P n k₁ ≤ coveredCount P n k₂ := by
  unfold coveredCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans (Nat.add_le_add_left hk n)⟩, hx.2⟩

private lemma F_mono_k (P : Finset ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    F k₁ P ≤ F k₂ P := by
  unfold F
  exact ciInf_mono (OrderBot.bddBelow _) (fun n => coveredCount_mono_k P n hk)

private lemma coveredCount_pos_of_ge_max (P : Finset ℕ) (hP : P.Nonempty)
    (hprime : ∀ p ∈ P, p.Prime) (n k : ℕ) (hk : P.max' hP ≤ k) :
    1 ≤ coveredCount P n k := by
  set p := P.max' hP
  have hp_mem : p ∈ P := Finset.max'_mem P hP
  have hp_pos : 0 < p := (hprime p hp_mem).pos
  let m : ℕ := (n / p + 1) * p
  have hm_gt : n + 1 ≤ m := by
    have hlt : n < m := by
      have hdiv := Nat.div_add_mod n p
      have hmod := Nat.mod_lt n hp_pos
      dsimp [m]
      nlinarith
    omega
  have hm_le : m ≤ n + k := by
    have hdiv := Nat.div_mul_le_self n p
    dsimp [m]
    nlinarith
  have hm_mem : m ∈ (Finset.Icc (n + 1) (n + k)).filter (fun x => ∃ q ∈ P, q ∣ x) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hm_gt, hm_le⟩, ⟨p, hp_mem, dvd_mul_left p _⟩⟩
  exact Finset.one_le_card.mpr ⟨m, hm_mem⟩

private lemma F_pos_of_ge_max (P : Finset ℕ) (hP : P.Nonempty)
    (hprime : ∀ p ∈ P, p.Prime) (k : ℕ) (hk : P.max' hP ≤ k) :
    1 ≤ F k P := by
  unfold F
  exact le_ciInf (fun n => coveredCount_pos_of_ge_max P hP hprime n k hk)

private lemma floor_mul_ge_floor_nat (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    ⌊α⌋₊ * m ≤ ⌊α * (m : ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hα) (Nat.cast_nonneg m)

/-- `H1` (Dense / quadratic-range prime sets): Green–Ruzsa Conjecture 1.5 for integer
multipliers `k ≥ 3` restricted to prime sets `P` with `P.max' hP ≤ P.card ^ 2`. -/
def H1 : Prop :=
  ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) →
        P.max' hP ≤ P.card ^ 2 →
          c * (P.card : ℝ) ^ (1 - γ k) ≤ (F (k * P.max' hP) P : ℝ)

/-- `H2` (Intermediate sparse prime sets): Green–Ruzsa Conjecture 1.5 for integer
multipliers `k ≥ 3` restricted to prime sets `P` with `P.card ^ 2 < P.max' hP ≤ 2 ^ P.card`. -/
def H2 : Prop :=
  ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) →
        P.card ^ 2 < P.max' hP → P.max' hP ≤ 2 ^ P.card →
          c * (P.card : ℝ) ^ (1 - γ k) ≤ (F (k * P.max' hP) P : ℝ)

/-- `H3` (Super-exponentially sparse prime sets): Green–Ruzsa Conjecture 1.5 for integer
multipliers `k ≥ 3` restricted to prime sets `P` with `2 ^ P.card < P.max' hP`. -/
def H3 : Prop :=
  ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) →
        2 ^ P.card < P.max' hP →
          c * (P.card : ℝ) ^ (1 - γ k) ≤ (F (k * P.max' hP) P : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1143.main := by
  rintro ⟨γ₁, hγ₁, hb₁⟩ ⟨γ₂, hγ₂, hb₂⟩ ⟨γ₃, hγ₃, hb₃⟩
  let γ_nat : ℕ → ℝ := fun k => max (γ₁ k) (max (γ₂ k) (γ₃ k))
  have hγ_nat : Tendsto γ_nat atTop (𝓝 0) := by
    have h23 : Tendsto (fun k => max (γ₂ k) (γ₃ k)) atTop (𝓝 (max (0 : ℝ) 0)) := hγ₂.max hγ₃
    rw [max_self] at h23
    have h123 : Tendsto γ_nat atTop (𝓝 (max (0 : ℝ) 0)) := hγ₁.max h23
    simpa [max_self] using h123
  let γ : ℝ → ℝ := fun α => if α < 3 then 1 else γ_nat ⌊α⌋₊
  refine ⟨γ, ?_, ?_⟩
  · have hfloor : Tendsto (fun α : ℝ => γ_nat ⌊α⌋₊) atTop (𝓝 0) :=
      hγ_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun α hα => Nat.le_floor hα⟩)
    refine hfloor.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with α hα
    simp [γ, not_lt.mpr hα]
  · intro α hα2
    by_cases hα3 : α < 3
    · refine ⟨1, zero_lt_one, ?_⟩
      intro P hP hprime
      have hγ_eq : γ α = 1 := if_pos hα3
      rw [hγ_eq, sub_self, Real.rpow_zero, mul_one]
      have hge : P.max' hP ≤ ⌊α * (P.max' hP : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hp_nonneg : (0 : ℝ) ≤ (P.max' hP : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact_mod_cast F_pos_of_ge_max P hP hprime _ hge
    · push Not at hα3
      have hk3 : 3 ≤ ⌊α⌋₊ := Nat.le_floor (by exact_mod_cast hα3)
      rcases hb₁ ⌊α⌋₊ hk3 with ⟨c₁, hc₁, hP₁⟩
      rcases hb₂ ⌊α⌋₊ hk3 with ⟨c₂, hc₂, hP₂⟩
      rcases hb₃ ⌊α⌋₊ hk3 with ⟨c₃, hc₃, hP₃⟩
      let c : ℝ := min c₁ (min c₂ c₃)
      have hc_pos : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
      refine ⟨c, hc_pos, ?_⟩
      intro P hP hprime
      have hγ_eq : γ α = γ_nat ⌊α⌋₊ := if_neg (not_lt.mpr hα3)
      have hcard_ge1 : (1 : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr hP
      have hF_mono : (F (⌊α⌋₊ * P.max' hP) P : ℝ) ≤ (F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := by
        exact_mod_cast F_mono_k P (floor_mul_ge_floor_nat α (by linarith) (P.max' hP))
      rw [hγ_eq]
      by_cases h1 : P.max' hP ≤ P.card ^ 2
      · have hexp : 1 - γ_nat ⌊α⌋₊ ≤ 1 - γ₁ ⌊α⌋₊ := by
          dsimp [γ_nat]; linarith [le_max_left (γ₁ ⌊α⌋₊) (max (γ₂ ⌊α⌋₊) (γ₃ ⌊α⌋₊))]
        calc c * (P.card : ℝ) ^ (1 - γ_nat ⌊α⌋₊)
            ≤ c₁ * (P.card : ℝ) ^ (1 - γ_nat ⌊α⌋₊) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ c₁ * (P.card : ℝ) ^ (1 - γ₁ ⌊α⌋₊) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp) hc₁.le
          _ ≤ (F (⌊α⌋₊ * P.max' hP) P : ℝ) := hP₁ P hP hprime h1
          _ ≤ (F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := hF_mono
      · push Not at h1
        by_cases h2 : P.max' hP ≤ 2 ^ P.card
        · have hexp : 1 - γ_nat ⌊α⌋₊ ≤ 1 - γ₂ ⌊α⌋₊ := by
            dsimp [γ_nat]
            linarith [le_trans (le_max_left (γ₂ ⌊α⌋₊) (γ₃ ⌊α⌋₊))
              (le_max_right (γ₁ ⌊α⌋₊) (max (γ₂ ⌊α⌋₊) (γ₃ ⌊α⌋₊)))]
          calc c * (P.card : ℝ) ^ (1 - γ_nat ⌊α⌋₊)
              ≤ c₂ * (P.card : ℝ) ^ (1 - γ_nat ⌊α⌋₊) :=
                mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _))
                  (Real.rpow_nonneg (by linarith) _)
            _ ≤ c₂ * (P.card : ℝ) ^ (1 - γ₂ ⌊α⌋₊) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp) hc₂.le
            _ ≤ (F (⌊α⌋₊ * P.max' hP) P : ℝ) := hP₂ P hP hprime h1 h2
            _ ≤ (F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := hF_mono
        · push Not at h2
          have hexp : 1 - γ_nat ⌊α⌋₊ ≤ 1 - γ₃ ⌊α⌋₊ := by
            dsimp [γ_nat]
            linarith [le_trans (le_max_right (γ₂ ⌊α⌋₊) (γ₃ ⌊α⌋₊))
              (le_max_right (γ₁ ⌊α⌋₊) (max (γ₂ ⌊α⌋₊) (γ₃ ⌊α⌋₊)))]
          calc c * (P.card : ℝ) ^ (1 - γ_nat ⌊α⌋₊)
              ≤ c₃ * (P.card : ℝ) ^ (1 - γ_nat ⌊α⌋₊) :=
                mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _))
                  (Real.rpow_nonneg (by linarith) _)
            _ ≤ c₃ * (P.card : ℝ) ^ (1 - γ₃ ⌊α⌋₊) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp) hc₃.le
            _ ≤ (F (⌊α⌋₊ * P.max' hP) P : ℝ) := hP₃ P hP hprime h2
            _ ≤ (F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := hF_mono

end OMA.R_erdos_1143_R1
