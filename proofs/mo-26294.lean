import OMAStatements.S_mo_26294

/-!
# Complete proof of the prescribed-independent-set matroid characterizations

Problem: https://mathoverflow.net/questions/26294
Proposed statement: https://github.com/lefttosolve2/open-math-agents/pull/154166
Credit: @jsk1004ha

This proves all three conjuncts of the proposed statement: the binary kernel
criterion for arbitrary prescribed sets and the exact binary and graphic
colorability equivalences for every finite graph and every rank bound.
The proposed statement and palette formulas are due to @romechenko; the proof
below supplies the missing arguments. At rank two both palettes have size three,
which gives the explicit graph-three-colorability reductions discussed in the
accompanying mathematical explanation. This file does not formalize a separate
Turing-machine NP-completeness theorem.
-/

namespace OMA.S_mo_26294

open scoped BigOperators

private theorem independent_iff_supported_kernel {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : Fin n → V) (S : Set (Fin n)) :
    LinearIndependent (ZMod 2) (fun i : S => v i) ↔
      ∀ x : Fin n → ZMod 2,
        Fintype.linearCombination (ZMod 2) v x = 0 →
          (∀ i ∉ S, x i = 0) → x = 0 := by
  classical
  constructor
  · intro hv x hx hsupport
    have hs : (∑ i : S, x i • v i) = 0 := by
      rw [← Finset.sum_congr_set S (fun i => x i • v i)
        (fun i : S => x i • v i) (by intros; rfl)
        (fun i hi => by rw [hsupport i hi, zero_smul])]
      exact hx
    have hz := Fintype.linearIndependent_iff.mp hv (fun i : S => x i) hs
    funext i
    by_cases hi : i ∈ S
    · exact hz ⟨i, hi⟩
    · exact hsupport i hi
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : Fin n → ZMod 2 := fun i => if hi : i ∈ S then c ⟨i, hi⟩ else 0
    have hx : Fintype.linearCombination (ZMod 2) v x = 0 := by
      rw [Fintype.linearCombination_apply,
        Finset.sum_congr_set S (fun i => x i • v i)
          (fun i : S => c i • v i)]
      · exact hc
      · intro i hi
        simp [x, hi]
      · intro i hi
        simp [x, hi]
    have hz : x = 0 := h x hx (fun i hi => by simp [x, hi])
    intro i
    have := congrFun hz i
    simpa [x, i.property] using this

private theorem combination_single_eq {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] V) (x : Fin n → ZMod 2) :
    Fintype.linearCombination (ZMod 2) (fun i => f (Pi.single i 1)) x = f x := by
  classical
  change (∑ i, x i • f (Pi.single i 1)) = f x
  simp_rw [← map_smul]
  rw [← map_sum]
  have he : (∑ i, x i • Pi.single i (1 : ZMod 2)) = x := by
    funext j
    simp [Pi.single_apply]
  simpa only [map_smul] using congrArg f he

/-- Kernel characterization for arbitrary prescribed independent sets. -/
theorem binary_kernel_iff (n r : ℕ) (B : Set (Set (Fin n))) :
    HasBinaryCover B r ↔
      ∃ K : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ r ∧
          ∀ S ∈ B, ∀ x ∈ K, (∀ i ∉ S, x i = 0) → x = 0 := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    let f := Fintype.linearCombination (ZMod 2) v
    refine ⟨f.ker, ?_, ?_⟩
    · calc
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ f.ker) =
            Module.finrank (ZMod 2) f.range := f.quotKerEquivRange.finrank_eq
        _ ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := f.range.finrank_le
        _ = r := by simp
    · intro S hS x hx hsupport
      exact (independent_iff_supported_kernel v S).mp (hv S hS) x hx hsupport
  · rintro ⟨K, hdim, hK⟩
    have hdim' : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤
        Module.finrank (ZMod 2) (Fin r → ZMod 2) := by simpa using hdim
    obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hdim'
    let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := e.comp K.mkQ
    refine ⟨fun i => f (Pi.single i 1), ?_⟩
    intro S hS
    apply (independent_iff_supported_kernel (fun i => f (Pi.single i 1)) S).mpr
    intro x hx hsupport
    rw [combination_single_eq] at hx
    have hqx : K.mkQ x = 0 := he (by simpa [f] using hx)
    exact hK S hS x (by simpa using hqx) hsupport

end OMA.S_mo_26294


namespace OMA.S_mo_26294

theorem prescribed_indep_iff {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M]
    (G : SimpleGraph (Fin n)) (v : Fin n → M) :
    (∀ S ∈ singletonAndEdgeSets G,
      LinearIndependent (ZMod 2) (fun i : S => v i)) ↔
    (∀ i, v i ≠ 0) ∧ (∀ ⦃i j⦄, G.Adj i j → v i ≠ v j) := by
  classical
  constructor
  · intro h
    have hzero : ∀ i, v i ≠ 0 := by
      intro i
      have hs : LinearIndepOn (ZMod 2) v {i} :=
        h {i} (Or.inl ⟨i, rfl⟩)
      exact (linearIndepOn_singleton_iff (ZMod 2)).mp hs
    refine ⟨hzero, ?_⟩
    intro i j hij heq
    have hp : LinearIndepOn (ZMod 2) v {i, j} :=
      h {i, j} (Or.inr ⟨i, j, hij, rfl⟩)
    exact hij.ne (hp.injOn (by simp) (by simp) heq)
  · rintro ⟨hzero, hedge⟩ S hS
    rcases hS with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact (linearIndepOn_singleton_iff (ZMod 2)).mpr (hzero i)
    · change LinearIndepOn (ZMod 2) v {i, j}
      rw [linearIndepOn_pair_iff v hij.ne (hzero i)]
      intro c
      fin_cases c
      · change (0 : ZMod 2) • v i ≠ v j
        simpa only [zero_smul] using (hzero j).symm
      · change (1 : ZMod 2) • v i ≠ v j
        simpa only [one_smul] using hedge hij

theorem card_nonzero_binary_vectors (r : ℕ) :
    Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} = 2 ^ r - 1 := by
  classical
  rw [Fintype.card_subtype_compl]
  simp

theorem binary_colorable_iff {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    HasBinaryCover (singletonAndEdgeSets G) r ↔ G.Colorable (2 ^ r - 1) := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hzero, hedge⟩ := (prescribed_indep_iff G v).mp hv
    let c : G.Coloring {w : Fin r → ZMod 2 // w ≠ 0} :=
      SimpleGraph.Coloring.mk (fun i => ⟨v i, hzero i⟩)
        (fun hij heq => hedge hij (congrArg Subtype.val heq))
    simpa only [card_nonzero_binary_vectors] using c.colorable
  · intro h
    let c : G.Coloring {w : Fin r → ZMod 2 // w ≠ 0} :=
      h.toColoring (by rw [card_nonzero_binary_vectors])
    refine ⟨fun i => (c i).val, ?_⟩
    apply (prescribed_indep_iff G (fun i => (c i).val)).mpr
    constructor
    · exact fun i => (c i).property
    · intro i j hij heq
      exact c.valid hij (Subtype.ext heq)

end OMA.S_mo_26294


namespace OMA.S_mo_26294

def incidenceVector {V : Type*} [DecidableEq V] (a b : V) : V → ZMod 2 :=
  fun j => (if a = j then 1 else 0) + (if b = j then 1 else 0)

lemma incidenceVector_comm {V : Type*} [DecidableEq V] (a b : V) :
    incidenceVector a b = incidenceVector b a := by
  funext j
  simp only [incidenceVector, add_comm]

lemma incidenceVector_self {V : Type*} [DecidableEq V] (a : V) :
    incidenceVector a a = 0 := by
  funext j
  by_cases h : a = j
  · norm_num [incidenceVector, h]
    decide
  · simp [incidenceVector, h]

lemma incidenceVector_ne_zero_iff {V : Type*} [DecidableEq V] (a b : V) :
    incidenceVector a b ≠ 0 ↔ a ≠ b := by
  constructor
  · intro h hab
    subst b
    exact h (incidenceVector_self a)
  · intro h heq
    have he := congrFun heq a
    simp [incidenceVector, Ne.symm h] at he

lemma incidenceVector_eq_one_iff {V : Type*} [DecidableEq V]
    {a b : V} (hab : a ≠ b) (j : V) :
    incidenceVector a b j = 1 ↔ j = a ∨ j = b := by
  by_cases ha : a = j
  · subst j
    simp [incidenceVector, Ne.symm hab]
  · by_cases hb : b = j
    · subst j
      simp [incidenceVector, hab]
    · simp [incidenceVector, ha, hb, Ne.symm ha, Ne.symm hb]

lemma incidenceVector_eq_iff {V : Type*} [DecidableEq V]
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    incidenceVector a b = incidenceVector c d ↔ s(a, b) = s(c, d) := by
  constructor
  · intro h
    apply Sym2.ext
    intro j
    rw [Sym2.mem_iff, Sym2.mem_iff,
      ← incidenceVector_eq_one_iff hab, ← incidenceVector_eq_one_iff hcd, h]
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact incidenceVector_comm _ _

end OMA.S_mo_26294


namespace OMA.S_mo_26294

theorem graphic_colorable_iff {n r : ℕ} (G : SimpleGraph (Fin n)) :
    HasGraphicCover (singletonAndEdgeSets G) r ↔ G.Colorable ((r + 1).choose 2) := by
  classical
  let P := {e : Sym2 (Fin (r + 1)) // ¬e.IsDiag}
  have hcard : Fintype.card P = (r + 1).choose 2 := by
    simp only [P, Sym2.card_subtype_not_diag, Fintype.card_fin]
  constructor
  · rintro ⟨a, b, h⟩
    have hv : (∀ i, incidenceVector (a i) (b i) ≠ 0) ∧
        (∀ {i j}, G.Adj i j → incidenceVector (a i) (b i) ≠
          incidenceVector (a j) (b j)) :=
      (prescribed_indep_iff G (fun i => incidenceVector (a i) (b i))).mp h
    have hab : ∀ i, a i ≠ b i := fun i => (incidenceVector_ne_zero_iff _ _).mp (hv.1 i)
    let c : Fin n → P := fun i => ⟨s(a i, b i), by simpa using hab i⟩
    have hc : ∀ {i j}, G.Adj i j → c i ≠ c j := by
      intro i j hij heq
      apply hv.2 hij
      apply (incidenceVector_eq_iff (hab i) (hab j)).mpr
      exact congrArg Subtype.val heq
    have col : G.Coloring P := SimpleGraph.Coloring.mk c hc
    simpa only [hcard] using col.colorable
  · intro h
    let col : G.Coloring P := h.toColoring (by omega)
    let a : Fin n → Fin (r + 1) := fun i => (col i).val.out.1
    let b : Fin n → Fin (r + 1) := fun i => (col i).val.out.2
    have hrep : ∀ i, s(a i, b i) = (col i).val := fun i => Quot.out_eq _
    have hab : ∀ i, a i ≠ b i := by
      intro i
      have hi := (col i).property
      rw [← hrep i] at hi
      exact hi
    refine ⟨a, b, (prescribed_indep_iff G (fun i => incidenceVector (a i) (b i))).mpr ?_⟩
    constructor
    · exact fun i => (incidenceVector_ne_zero_iff _ _).mpr (hab i)
    · intro i j hij heq
      apply col.valid hij
      apply Subtype.ext
      rw [← hrep i, ← hrep j]
      exact (incidenceVector_eq_iff (hab i) (hab j)).mp heq

end OMA.S_mo_26294

theorem OMA.solution : type_of% @OMA.S_mo_26294.main := by
  constructor
  · exact OMA.S_mo_26294.binary_kernel_iff
  · intro n r G
    exact ⟨OMA.S_mo_26294.binary_colorable_iff G r,
      OMA.S_mo_26294.graphic_colorable_iff G⟩
