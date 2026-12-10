import OMAStatements.S_erdos_1208
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
Reduction R1 for Erdős Problem 1208 (`erdos-1208`): existence of the logarithmic growth exponent
of `F d n` (maximum guaranteed distinct-distance subset size in `n`-point sets in `ℝ^d`).

The guaranteed size is positive for nonempty point sets and monotone in the number
of points. Bounds from the two adjacent powers of two then squeeze the full
logarithmic ratio, provided its values on powers of two converge.

The three hypotheses ask for this dyadic limit in dimension two, dimension three,
and dimensions at least four. The logarithmic limit yields the required power
bounds for all sufficiently large sizes.

-/

namespace OMA.R_erdos_1208_R1

open OMA.S_erdos_1208
open Filter
open scoped Topology

private lemma hasDistinctDistances_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasDistinctDistances ({x} : Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  unfold HasDistinctDistances
  simp

private lemma one_le_F (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F d n := by
  unfold F
  have hbdd : BddAbove {k : ℕ | k ≤ n ∧ ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n →
      ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B ⊆ A ∧ B.card = k ∧ HasDistinctDistances B} :=
    ⟨n, fun k hk => hk.1⟩
  have hmem : 1 ∈ {k : ℕ | k ≤ n ∧ ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n →
      ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B ⊆ A ∧ B.card = k ∧ HasDistinctDistances B} := by
    refine ⟨hn, fun A hA => ?_⟩
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x,
      hasDistinctDistances_singleton x⟩
  exact le_csSup hbdd hmem

private lemma F_mono {d m n : ℕ} (hmn : m ≤ n) : F d m ≤ F d n := by
  unfold F
  apply csSup_le
  · refine ⟨0, Nat.zero_le _, ?_⟩
    exact fun A _ => ⟨∅, Finset.empty_subset _, Finset.card_empty, by
      classical
      simp [HasDistinctDistances]⟩
  · intro k hk
    apply le_csSup ⟨n, fun j hj => hj.1⟩
    refine ⟨hk.1.trans hmn, fun A hA => ?_⟩
    obtain ⟨A', hsub, hcard⟩ := Finset.exists_subset_card_eq (s := A) (hA ▸ hmn)
    obtain ⟨B, hB, hBk, hdist⟩ := hk.2 A' hcard
    exact ⟨B, hB.trans hsub, hBk, hdist⟩

private lemma tendsto_log_ratio_of_dyadic (d : ℕ) (α : ℝ)
    (hlim : Tendsto (fun k : ℕ => Real.log (F d (2 ^ k) : ℝ) / ((k : ℝ) * Real.log 2))
      atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => Real.log (F d n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 α) := by
  let q (k : ℕ) : ℝ := Real.log (F d (2 ^ k) : ℝ) / ((k : ℝ) * Real.log 2)
  change Tendsto q atTop (𝓝 α) at hlim
  have hshift : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk0]
  have hdown : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hup.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlo_seq : Tendsto (fun k : ℕ => q k * ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 α) := by
    simpa only [mul_one] using hlim.mul hdown
  have hhi_seq : Tendsto (fun k : ℕ => q (k + 1) * (((k : ℝ) + 1) / (k : ℝ))) atTop (𝓝 α) := by
    simpa only [mul_one, Function.comp_apply] using (hlim.comp hshift).mul hup
  have hindex : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.2 fun k => (Filter.eventually_ge_atTop (2 ^ k)).mono fun _ hn =>
      Nat.le_log_of_pow_le (by decide) hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pow (k : ℕ) : Real.log (↑((2 : ℕ) ^ k) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hsqueeze : ∀ᶠ n : ℕ in atTop,
      (q (Nat.log 2 n) * ((Nat.log 2 n : ℝ) / ((Nat.log 2 n : ℝ) + 1)) ≤
        Real.log (F d n : ℝ) / Real.log (n : ℝ)) ∧
      (Real.log (F d n : ℝ) / Real.log (n : ℝ) ≤
        q (Nat.log 2 n + 1) * (((Nat.log 2 n : ℝ) + 1) / (Nat.log 2 n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    let k : ℕ := Nat.log 2 n
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (x := 1) (by decide) (by simpa using hn)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_lo : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← hlog_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
    have hlog_hi : Real.log (n : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← hlog_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hhi)
    have hFlog_lo : Real.log (F d (2 ^ k) : ℝ) ≤ Real.log (F d n : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_F d (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))))
      · exact_mod_cast (F_mono (d := d) hlo)
    have hFlog_hi : Real.log (F d n : ℝ) ≤ Real.log (F d (2 ^ (k + 1)) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_F d (by omega)))
      · exact_mod_cast (F_mono (d := d) hhi)
    have hF_nonneg : 0 ≤ Real.log (F d n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (one_le_F d (by omega)))
    have hFhi_nonneg : 0 ≤ Real.log (F d (2 ^ (k + 1)) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (one_le_F d (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))))
    have hlow_eq : q k * ((k : ℝ) / ((k : ℝ) + 1)) =
        Real.log (F d (2 ^ k) : ℝ) / (((k : ℝ) + 1) * Real.log 2) := by
      dsimp [q]
      field_simp [hk_pos.ne', hk1_pos.ne', hlog2.ne']
    have hhigh_eq : q (k + 1) * (((k : ℝ) + 1) / (k : ℝ)) =
        Real.log (F d (2 ^ (k + 1)) : ℝ) / ((k : ℝ) * Real.log 2) := by
      simp only [q, Nat.cast_add, Nat.cast_one]
      field_simp [hk_pos.ne', hk1_pos.ne', hlog2.ne']
    change (q k * ((k : ℝ) / ((k : ℝ) + 1)) ≤ _) ∧
      (_ ≤ q (k + 1) * (((k : ℝ) + 1) / (k : ℝ)))
    rw [hlow_eq, hhigh_eq]
    exact ⟨
      (div_le_div_of_nonneg_right hFlog_lo (by positivity)).trans
        (div_le_div_of_nonneg_left hF_nonneg hlogn hlog_hi),
      (div_le_div_of_nonneg_right hFlog_hi hlogn.le).trans
        (div_le_div_of_nonneg_left hFhi_nonneg (by positivity) hlog_lo)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlo_seq.comp hindex) (hhi_seq.comp hindex)
    (hsqueeze.mono fun _ hn => hn.1) (hsqueeze.mono fun _ hn => hn.2)


private lemma asymptotic_of_tendsto_log_ratio (d : ℕ) (α : ℝ)
    (hlim : Tendsto (fun n : ℕ => Real.log (F d n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 α)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (α - ε) ≤ (F d n : ℝ) ∧ (F d n : ℝ) ≤ (n : ℝ) ^ (α + ε) := by
  intro ε hε
  have hIoo : ∀ᶠ n : ℕ in atTop,
      Real.log (F d n : ℝ) / Real.log (n : ℝ) ∈ Set.Ioo (α - ε) (α + ε) :=
    hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hIoo, Filter.eventually_ge_atTop 2] with n hn_lim hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hF_pos : (0 : ℝ) < (F d n : ℝ) := by
    have h1 : 1 ≤ F d n := one_le_F d (by omega)
    exact_mod_cast (by omega : 0 < F d n)
  have hlow : (α - ε) * Real.log (n : ℝ) ≤ Real.log (F d n : ℝ) := by
    have h := (lt_div_iff₀ hlogn_pos).mp hn_lim.1
    linarith
  have hhigh : Real.log (F d n : ℝ) ≤ (α + ε) * Real.log (n : ℝ) := by
    have h := (div_lt_iff₀ hlogn_pos).mp hn_lim.2
    linarith
  constructor
  · rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    calc Real.exp ((α - ε) * Real.log (n : ℝ))
        ≤ Real.exp (Real.log (F d n : ℝ)) := Real.exp_le_exp.mpr hlow
      _ = (F d n : ℝ) := Real.exp_log hF_pos
  · rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    calc (F d n : ℝ)
        = Real.exp (Real.log (F d n : ℝ)) := (Real.exp_log hF_pos).symm
      _ ≤ Real.exp ((α + ε) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hhigh

/-- `H1` (Planar case `d = 2`): the logarithmic growth ratio along powers of two converges. -/
def H1 : Prop :=
  ∃ α : ℝ, Tendsto (fun k : ℕ => Real.log (F 2 (2 ^ k) : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 α)

/-- `H2` (Three-dimensional case `d = 3`): the logarithmic growth ratio `log (F 3 n) / log n`
converges. -/
def H2 : Prop :=
  ∃ α : ℝ, Tendsto (fun k : ℕ => Real.log (F 3 (2 ^ k) : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 α)

/-- `H3` (Higher dimensions `d ≥ 4`): for every dimension `d ≥ 4`, the logarithmic growth ratio
`log (F d n) / log n` converges. -/
def H3 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    ∃ α : ℝ, Tendsto (fun k : ℕ => Real.log (F d (2 ^ k) : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 α)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1208.main := by
  intro h2 h3 h4 d hd
  by_cases hd2 : d = 2
  · subst hd2
    rcases h2 with ⟨α, hα⟩
    exact ⟨α, asymptotic_of_tendsto_log_ratio 2 α (tendsto_log_ratio_of_dyadic 2 α hα)⟩
  · by_cases hd3 : d = 3
    · subst hd3
      rcases h3 with ⟨α, hα⟩
      exact ⟨α, asymptotic_of_tendsto_log_ratio 3 α (tendsto_log_ratio_of_dyadic 3 α hα)⟩
    · have hd4 : 4 ≤ d := by omega
      rcases h4 d hd4 with ⟨α, hα⟩
      exact ⟨α, asymptotic_of_tendsto_log_ratio d α (tendsto_log_ratio_of_dyadic d α hα)⟩

end OMA.R_erdos_1208_R1
