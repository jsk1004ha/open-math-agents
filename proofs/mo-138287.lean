import OMAStatements.S_mo_138287
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-!
# Full general solution of MathOverflow 138287

Source: https://mathoverflow.net/questions/138287
Question by Mark Schmidt. Research and Lean proof prepared for @jsk1004ha.

This proof targets the corrected, fully general registration. It does not prove
only the old Boolean, length-three specialization. It must be submitted after
the corrected statements/mo-138287.lean has been reviewed and merged.

The proof covers every finite simple undirected graph, every real weight
function, and every feasible length. No positivity, connectivity, degree, or
size hypothesis is imposed. The final theorem gives both an upper bound and a
legal word attaining it, also for the original average objective when k > 0.

Proof structure:
1. Necessity: each gap between successive copies of v needs a distinct neighbor
   occurrence, so m(v) <= 1 + sum of the neighbor multiplicities.
2. Sufficiency: decrease a positive maximum multiplicity. Every neighboring
   inequality has slack, so induction gives a shorter word. Insert the removed
   letter into an unused gap between its neighbor occurrences.
3. Decomposition: choose a maximum-multiplicity vertex v with m(v) >= 2 and a
   positive neighbor w. Remove the star consisting of v, w, and every tight
   neighbor of w. The remaining multiplicities stay feasible. Iterate until all
   coordinates are at most one. Conversely every star indicator satisfies the
   homogeneous neighbor inequalities, so any such decomposition is feasible.
4. Optimization: optimize each base subset and each star independently at its
   fixed cardinality. Every optimized size candidate is realized, and every
   legal word is bounded by such a candidate of the same total length.
5. Divide the attained exact total by k > 0 to obtain the sharp average bound.

The local size maxima can be computed by sorting the vertex weights and each
neighborhood's weights. If P_b is the sum of the b largest vertex weights and
S_r is the best r-vertex star weight, the exact answer for total weight is
  max { P_b + sum_r q_r S_r : b + sum_r r q_r = k }.
Here 0 <= b <= |V| and only actual star sizes r are used. Equivalently, set
  D_0 = 0,
  D_k = max (P_k, max_r (S_r + D_(k-r))),
discarding unavailable terms. This is an O(k * maximum degree) value algorithm
after sorting, for graphs with an edge. The Lean proof below verifies the exact
size formula and its attainment; runtime complexity is a mathematical
consequence of the recurrence, not a claim about extracted Lean execution.

The proof uses only ordinary Mathlib lemmas and kernel-checked proof terms.
The statement declaration itself is never used as an assumption.
-/

/-! ## Defs -/

namespace OMA.S_mo_138287

def neighborCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (l : List V) : ℕ :=
  ∑ u, if G.Adj v u then l.count u else 0

def Feasible {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : V → ℕ) : Prop :=
  ∀ v, m v ≤ 1 + ∑ u, if G.Adj v u then m u else 0

def countWeight {V : Type*} [Fintype V] (w : V → ℝ) (m : V → ℕ) : ℝ :=
  ∑ v, (m v : ℝ) * w v

end OMA.S_mo_138287

/-! ## Necessity -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

lemma neighborCount_cons (v u : V) (l : List V) :
    neighborCount G v (u :: l) = neighborCount G v l + if G.Adj v u then 1 else 0 := by
  classical
  unfold neighborCount
  calc
    _ = ∑ x : V, ((if G.Adj v x then l.count x else 0) +
        if x = u then (if G.Adj v u then 1 else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxu : x = u
      · subst x
        by_cases hvu : G.Adj v u <;> simp [hvu]
      · have hux := Ne.symm hxu
        by_cases hvx : G.Adj v x <;> simp [hvx, hxu, hux]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

lemma legal_count_bounds (l : List V) (hl : Legal G l) (v : V) :
    l.count v ≤ 1 + neighborCount G v l ∧
      (Ready G v l → l.count v ≤ neighborCount G v l) := by
  induction l with
  | nil => simp [neighborCount]
  | cons u l ih =>
      obtain ⟨hu, hl⟩ := hl
      have ht := ih hl
      rw [neighborCount_cons]
      by_cases hvu : v = u
      · subst u
        simp only [List.count_cons_self, SimpleGraph.irrefl, ↓reduceIte, Nat.add_zero]
        constructor
        · have := ht.2 hu
          omega
        · intro hr
          exact False.elim (hr.1 rfl)
      · have huv : u ≠ v := Ne.symm hvu
        rw [List.count_cons_of_ne huv]
        constructor
        · have := ht.1
          omega
        · intro hr
          obtain ⟨_, hnext⟩ := hr
          rcases hnext with h_adj | h_ready
          · simp only [h_adj, ↓reduceIte]
            have := ht.1
            omega
          · have := ht.2 h_ready
            omega

lemma legal_count_le (l : List V) (hl : Legal G l) (v : V) :
    l.count v ≤ 1 + neighborCount G v l :=
  (legal_count_bounds G l hl v).1

lemma ready_count_le (l : List V) (hl : Legal G l) (v : V) (hv : Ready G v l) :
    l.count v ≤ neighborCount G v l :=
  (legal_count_bounds G l hl v).2 hv

lemma legal_feasible (l : List V) (hl : Legal G l) :
    Feasible G (fun v => l.count v) := by
  intro v
  exact legal_count_le G l hl v

end OMA.S_mo_138287

/-! ## Insertion -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp] theorem insertion_neighborCount_nil (v : V) : neighborCount G v [] = 0 := by
  simp [neighborCount]

@[simp] theorem insertion_neighborCount_cons (v u : V) (l : List V) :
    neighborCount G v (u :: l) = neighborCount G v l + if G.Adj v u then 1 else 0 := by
  unfold neighborCount
  simp only [List.count_cons]
  calc
    (∑ x, if G.Adj v x then l.count x + if u == x then 1 else 0 else 0) =
        ∑ x, ((if G.Adj v x then l.count x else 0) +
          if x = u then (if G.Adj v u then 1 else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxu : x = u
      · subst x
        by_cases ha : G.Adj v u <;> simp [ha]
      · by_cases ha : G.Adj v x <;> simp [ha, hxu, Ne.symm hxu]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

@[simp] theorem insertion_neighborCount_append (v : V) (a b : List V) :
    neighborCount G v (a ++ b) = neighborCount G v a + neighborCount G v b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih]; omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem insertion_ready_insert_of_ne {u v : V} (hne : u ≠ v) :
    ∀ (a b : List V), Ready G u (a ++ b) → Ready G u (a ++ v :: b) := by
  intro a
  induction a with
  | nil =>
      intro b h
      exact ⟨hne, Or.inr h⟩
  | cons x a ih =>
      intro b h
      exact ⟨h.1, h.2.elim Or.inl (fun hr => Or.inr (ih b hr))⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem insertion_legal_suffix {a b : List V} (h : Legal G (a ++ b)) : Legal G b := by
  induction a with
  | nil => exact h
  | cons x a ih => exact ih h.2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem insertion_legal_prefix {v : V} :
    ∀ (pre a b : List V), v ∉ pre → Legal G (pre ++ (a ++ b)) →
      Legal G (a ++ v :: b) → Legal G (pre ++ (a ++ v :: b)) := by
  intro pre
  induction pre with
  | nil => intro a b _ _ hn; exact hn
  | cons u pre ih =>
      intro a b hno hl hn
      have hno' : v ≠ u ∧ v ∉ pre := by simpa using hno
      have huv : u ≠ v := Ne.symm hno'.1
      refine ⟨?_, ih a b hno'.2 hl.2 hn⟩
      have hr : Ready G u ((pre ++ a) ++ v :: b) :=
        insertion_ready_insert_of_ne G huv (pre ++ a) b
          (by simpa [List.append_assoc] using hl.1)
      simpa [List.append_assoc] using hr

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem insertion_ready_guard {v u : V} (a b : List V) (hno : v ∉ a)
    (hadj : G.Adj v u) : Ready G v (a ++ u :: b) := by
  induction a with
  | nil => exact ⟨hadj.ne, Or.inl hadj⟩
  | cons x a ih =>
      have hno' : v ≠ x ∧ v ∉ a := by simpa using hno
      exact ⟨hno'.1, Or.inr (ih hno'.2)⟩

theorem insertion_first_neighbor {v : V} :
    ∀ l : List V, Ready G v l → 0 < neighborCount G v l →
      ∃ (a : List V) (u : V) (b : List V),
        l = a ++ u :: b ∧ G.Adj v u ∧ v ∉ a ∧ neighborCount G v a = 0 := by
  intro l
  induction l with
  | nil => intro _ hn; simp at hn
  | cons x l ih =>
      intro hr hn
      by_cases ha : G.Adj v x
      · exact ⟨[], x, l, rfl, ha, by simp, by simp⟩
      · have hnl : 0 < neighborCount G v l := by simpa [ha] using hn
        have hrl : Ready G v l := hr.2.resolve_left ha
        obtain ⟨a, u, b, he, hu, hno, hz⟩ := ih hrl hnl
        refine ⟨x :: a, u, b, ?_, hu, ?_, ?_⟩
        · simp [he]
        · simpa using And.intro hr.1 hno
        · simp [ha, hz]

/-- If the neighbor occurrences are at least as numerous as occurrences of `v`,
there is a legal place to insert one more `v`. -/
theorem legal_insert_of_count_le_neighborCount (v : V) (l : List V)
    (hl : Legal G l) (hc : l.count v ≤ neighborCount G v l) :
    ∃ a b : List V, l = a ++ b ∧ Legal G (a ++ v :: b) := by
  have aux : ∀ n (l : List V), l.length = n → Legal G l →
      l.count v ≤ neighborCount G v l →
      ∃ a b : List V, l = a ++ b ∧ Legal G (a ++ v :: b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hlegal hcount
      cases l with
      | nil => exact ⟨[], [], rfl, by simp [Legal, Ready]⟩
      | cons u l =>
        have hlt : l.length < n := by simp only [List.length_cons] at hlen; omega
        by_cases ha : G.Adj v u
        · exact ⟨[], u :: l, rfl, ⟨⟨ha.ne, Or.inl ha⟩, hlegal⟩⟩
        by_cases huv : u = v
        · subst u
          have hn : 0 < neighborCount G v l := by
            simp only [List.count_cons_self, insertion_neighborCount_cons, G.irrefl,
              ↓reduceIte, Nat.add_zero] at hcount
            omega
          obtain ⟨pre, w, tail, he, hw, hno, hz⟩ :=
            insertion_first_neighbor G l hlegal.1 hn
          have hpcount : pre.count v = 0 := List.count_eq_zero.mpr hno
          have hcv : l.count v = tail.count v := by
            rw [he, List.count_append]
            simp [hpcount, hw.ne.symm]
          have hcn : neighborCount G v l = neighborCount G v tail + 1 := by
            rw [he, insertion_neighborCount_append]
            simp [hz, hw]
          have htcount : tail.count v ≤ neighborCount G v tail := by
            simp only [List.count_cons_self, insertion_neighborCount_cons, G.irrefl,
              ↓reduceIte, Nat.add_zero, hcv, hcn] at hcount
            omega
          have htlen : tail.length < n := by
            rw [he] at hlt
            simp only [List.length_append, List.length_cons] at hlt
            omega
          have htlegal : Legal G tail := by
            have h' : Legal G (pre ++ w :: tail) := he ▸ hlegal.2
            exact (insertion_legal_suffix G h').2
          obtain ⟨a, b, ht, hi⟩ := ih tail.length htlen tail rfl htlegal htcount
          have hpn : v ∉ pre ++ [w] := by simp [hno, hw.ne]
          have hpo : Legal G ((pre ++ [w]) ++ (a ++ b)) := by
            simpa [he, ht, List.append_assoc] using hlegal.2
          have hnew : Legal G ((pre ++ [w]) ++ (a ++ v :: b)) :=
            insertion_legal_prefix G (pre ++ [w]) a b hpn hpo hi
          refine ⟨v :: (pre ++ w :: a), b, ?_, ?_⟩
          · simp [he, ht, List.append_assoc]
          · have hr : Legal G (v :: (pre ++ w :: (a ++ v :: b))) :=
              ⟨insertion_ready_guard G pre (a ++ v :: b) hno hw,
                by simpa [List.append_assoc] using hnew⟩
            simpa [List.append_assoc] using hr
        · have htcount : l.count v ≤ neighborCount G v l := by
            simpa [List.count_cons_of_ne huv, ha] using hcount
          obtain ⟨a, b, he, hi⟩ := ih l.length hlt l rfl hlegal.2 htcount
          refine ⟨u :: a, b, by simp [he], ?_⟩
          exact ⟨insertion_ready_insert_of_ne G huv a b (he ▸ hlegal.1), hi⟩
  exact aux l.length l rfl hl hc

end OMA.S_mo_138287

/-! ## Arithmetic -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def decrement (m : V → ℕ) (v : V) : V → ℕ :=
  Function.update m v (m v - 1)

omit [Fintype V] in
lemma decrement_add (m : V → ℕ) (v : V) (hv : 0 < m v) (u : V) :
    decrement m v u + (if u = v then 1 else 0) = m u := by
  classical
  by_cases h : u = v
  · subst u
    simp [decrement]
    omega
  · simp [decrement, h]

lemma sum_decrement (m : V → ℕ) (v : V) (hv : 0 < m v) :
    (∑ u, decrement m v u) + 1 = ∑ u, m u := by
  classical
  calc
    (∑ u, decrement m v u) + 1 =
        ∑ u, (decrement m v u + if u = v then 1 else 0) := by
          simp [Finset.sum_add_distrib]
    _ = ∑ u, m u := Finset.sum_congr rfl (fun u _ => decrement_add m v hv u)

lemma neighbor_decrement (m : V → ℕ) (v : V) (hv : 0 < m v) (x : V) :
    (∑ u, if G.Adj x u then decrement m v u else 0) +
        (if G.Adj x v then 1 else 0) =
      ∑ u, if G.Adj x u then m u else 0 := by
  classical
  calc
    _ = ∑ u, ((if G.Adj x u then decrement m v u else 0) +
        if u = v then (if G.Adj x v then 1 else 0) else 0) := by
          simp [Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases huv : u = v
      · subst u
        by_cases hxv : G.Adj x v
        · simpa only [if_pos hxv, if_pos rfl] using decrement_add m v hv v
        · simp [hxv]
      · simp [decrement, huv]

lemma feasible_decrement (m : V → ℕ) (hm : Feasible G m) (v : V)
    (hv : 0 < m v) (hmax : ∀ u, m u ≤ m v) :
    Feasible G (decrement m v) := by
  classical
  intro x
  have hsum := neighbor_decrement G m v hv x
  have hx := hm x
  by_cases hxv : x = v
  · subst x
    simp only [SimpleGraph.irrefl, ↓reduceIte, Nat.add_zero] at hsum
    rw [show decrement m v v = m v - 1 by simp [decrement]]
    omega
  · have heq : decrement m v x = m x := by
      simp [decrement, Function.update_of_ne hxv]
    rw [heq]
    by_cases ha : G.Adj x v
    · have hs : m v ≤ ∑ u, if G.Adj x u then m u else 0 := by
        simpa only [if_pos ha] using
          (Finset.single_le_sum
            (f := fun u => if G.Adj x u then m u else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      have hxmax := hmax x
      simp only [if_pos ha] at hsum
      omega
    · simp only [if_neg ha, Nat.add_zero] at hsum
      omega

end OMA.S_mo_138287

/-! ## Criterion -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem realize_feasible (m : V → ℕ) (hm : Feasible G m) :
    ∃ l : List V, Legal G l ∧ ∀ v, l.count v = m v := by
  classical
  have aux : ∀ N : ℕ, ∀ m : V → ℕ, (∑ v, m v) = N → Feasible G m →
      ∃ l : List V, Legal G l ∧ ∀ v, l.count v = m v := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro m hN hm
      by_cases hzero : N = 0
      · have hmzero (v : V) : m v = 0 := by
          have hv := Finset.single_le_sum (f := m)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          omega
        refine ⟨[], trivial, ?_⟩
        intro v
        simp [hmzero]
      · have hpos : 0 < ∑ v, m v := by omega
        obtain ⟨u, hu, hmu⟩ := Finset.sum_pos_iff.mp hpos
        obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ m ⟨u, hu⟩
        have hv : 0 < m v := lt_of_lt_of_le hmu (hmax u hu)
        have hmax' : ∀ x, m x ≤ m v := fun x => hmax x (Finset.mem_univ x)
        have hs := sum_decrement m v hv
        have hsmall : (∑ x, decrement m v x) < N := by omega
        obtain ⟨l, hl, hcount⟩ := ih _ hsmall (decrement m v) rfl
          (feasible_decrement G m hm v hv hmax')
        have hneighbor : neighborCount G v l = ∑ x, if G.Adj v x then m x else 0 := by
          unfold neighborCount
          simp_rw [hcount]
          simpa using neighbor_decrement G m v hv v
        have hlcount : l.count v = m v - 1 := by
          simpa [decrement] using hcount v
        have hroom : l.count v ≤ neighborCount G v l := by
          have hmv := hm v
          rw [hneighbor, hlcount]
          omega
        obtain ⟨a, b, hab, hlegal⟩ :=
          legal_insert_of_count_le_neighborCount G v l hl hroom
        refine ⟨a ++ v :: b, hlegal, ?_⟩
        intro x
        have hc := hcount x
        rw [hab, List.count_append] at hc
        by_cases hxv : x = v
        · subst x
          simp only [List.count_append, List.count_cons_self]
          simp only [decrement, Function.update_self] at hc
          omega
        · have hvx := Ne.symm hxv
          simp only [List.count_append, List.count_cons_of_ne hvx]
          simpa [decrement, hxv] using hc
  exact aux _ m rfl hm

theorem realizable_iff_feasible (m : V → ℕ) :
    (∃ l : List V, Legal G l ∧ ∀ v, l.count v = m v) ↔ Feasible G m := by
  constructor
  · rintro ⟨l, hl, hc⟩
    have h := legal_feasible G l hl
    simpa only [hc] using h
  · exact realize_feasible G m

end OMA.S_mo_138287

/-! ## Optimization -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Counting each letter once recovers the word's length. -/
theorem optimization_sum_counts (l : List V) : (∑ v, l.count v) = l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem optimization_countWeight_cons (w : V → ℝ) (x : V) (l : List V) :
    countWeight w (fun v => (x :: l).count v) =
      countWeight w (fun v => l.count v) + w x := by
  simp only [countWeight, List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  have h : ∀ v : V, ((if x == v then 1 else 0 : ℕ) : ℝ) * w v =
      if v = x then w x else 0 := by
    intro v
    by_cases hv : v = x
    · subst v; simp
    · simp [hv, Ne.symm hv]
  simp_rw [h]
  simp

/-- A word's weight depends exactly on its multiplicity vector. -/
theorem optimization_wordWeight_counts (w : V → ℝ) (l : List V) :
    wordWeight w l = countWeight w (fun v => l.count v) := by
  induction l with
  | nil => simp [wordWeight, countWeight]
  | cons x l ih =>
      rw [optimization_countWeight_cons]
      change w x + wordWeight w l = countWeight w (fun v => l.count v) + w x
      rw [ih, add_comm]

def optimizationLegalTotals (G : SimpleGraph V) (w : V → ℝ) (k : ℕ) : Set ℝ :=
  {z | ∃ l : List V, Legal G l ∧ l.length = k ∧ wordWeight w l = z}

def optimizationFeasibleTotals (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (k : ℕ) : Set ℝ :=
  {z | ∃ m : V → ℕ, Feasible G m ∧ (∑ v, m v) = k ∧ countWeight w m = z}

variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (criterion : ∀ m : V → ℕ,
  (∃ l : List V, Legal G l ∧ ∀ v, l.count v = m v) ↔ Feasible G m)

include criterion

theorem optimization_realize (m : V → ℕ) (hm : Feasible G m) (k : ℕ)
    (hk : (∑ v, m v) = k) (w : V → ℝ) :
    ∃ l : List V, Legal G l ∧ l.length = k ∧ wordWeight w l = countWeight w m := by
  obtain ⟨l, hl, hc⟩ := (criterion m).2 hm
  refine ⟨l, hl, ?_, ?_⟩
  · rw [← optimization_sum_counts l]
    simpa only [hc] using hk
  · rw [optimization_wordWeight_counts]
    congr 1
    funext v
    exact hc v

/-- Every legal weight and every feasible multiplicity weight coincide, with no
restriction on graph, length, or signs of the weights. -/
theorem optimization_totals_eq (w : V → ℝ) (k : ℕ) :
    optimizationLegalTotals G w k = optimizationFeasibleTotals G w k := by
  ext z
  constructor
  · rintro ⟨l, hl, hk, hw⟩
    refine ⟨fun v => l.count v, (criterion _).1 ⟨l, hl, fun _ => rfl⟩, ?_, ?_⟩
    · simpa only [optimization_sum_counts] using hk
    · rw [← optimization_wordWeight_counts, hw]
  · rintro ⟨m, hm, hk, hw⟩
    obtain ⟨l, hl, hk', hw'⟩ := optimization_realize G criterion m hm k hk w
    exact ⟨l, hl, hk', hw'.trans hw⟩

/-- The exact upper-bound problem is the finite-dimensional multiplicity ILP. -/
theorem optimization_upperBound_iff (w : V → ℝ) (k : ℕ) (B : ℝ) :
    (∀ l : List V, Legal G l → l.length = k → wordWeight w l ≤ B) ↔
      ∀ m : V → ℕ, Feasible G m → (∑ v, m v) = k → countWeight w m ≤ B := by
  constructor
  · intro h m hm hk
    obtain ⟨l, hl, hk', hw⟩ := optimization_realize G criterion m hm k hk w
    rw [← hw]
    exact h l hl hk'
  · intro h l hl hk
    rw [optimization_wordWeight_counts]
    apply h (fun v => l.count v) ((criterion _).1 ⟨l, hl, fun _ => rfl⟩)
    simpa only [optimization_sum_counts] using hk

omit criterion in
/-- A nonempty feasible multiplicity set has a genuine maximum.  The proof
optimizes over the finite type `V → Fin (k+1)`. -/
theorem optimization_counts_attain (w : V → ℝ) (k : ℕ)
    (hex : ∃ m : V → ℕ, Feasible G m ∧ (∑ v, m v) = k) :
    ∃ m : V → ℕ, Feasible G m ∧ (∑ v, m v) = k ∧
      ∀ m' : V → ℕ, Feasible G m' → (∑ v, m' v) = k →
        countWeight w m' ≤ countWeight w m := by
  classical
  have hbound (m : V → ℕ) (hm : (∑ v, m v) = k) (v : V) : m v ≤ k := by
    calc
      m v ≤ ∑ u, m u := Finset.single_le_sum (fun u _ => Nat.zero_le (m u))
        (Finset.mem_univ v)
      _ = k := hm
  let s : Finset (V → Fin (k + 1)) := Finset.univ.filter fun x =>
    Feasible G (fun v => (x v).val) ∧ (∑ v, (x v).val) = k
  have hs : s.Nonempty := by
    obtain ⟨m, hm, hk⟩ := hex
    let x : V → Fin (k + 1) := fun v => ⟨m v, Nat.lt_succ_of_le (hbound m hk v)⟩
    refine ⟨x, ?_⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hm, hk⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s
    (fun x => countWeight w (fun v => (x v).val)) hs
  have hp : Feasible G (fun v => (x v).val) ∧ (∑ v, (x v).val) = k :=
    (Finset.mem_filter.mp hx).2
  refine ⟨fun v => (x v).val, hp.1, hp.2, ?_⟩
  intro m hm hk
  let y : V → Fin (k + 1) := fun v => ⟨m v, Nat.lt_succ_of_le (hbound m hk v)⟩
  apply hmax y
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hm, hk⟩

/-- The exact optimum is attained by a legal word whenever that length is feasible. -/
theorem optimization_word_attain (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    ∃ l : List V, Legal G l ∧ l.length = k ∧
      ∀ l' : List V, Legal G l' → l'.length = k → wordWeight w l' ≤ wordWeight w l := by
  obtain ⟨l₀, hl₀, hk₀⟩ := hex
  have hm₀ : Feasible G (fun v => l₀.count v) :=
    (criterion _).1 ⟨l₀, hl₀, fun _ => rfl⟩
  have hk₀' : (∑ v, l₀.count v) = k := by simpa only [optimization_sum_counts] using hk₀
  obtain ⟨m, hm, hk, hmax⟩ := optimization_counts_attain G w k
    ⟨fun v => l₀.count v, hm₀, hk₀'⟩
  obtain ⟨l, hl, hk', hw⟩ := optimization_realize G criterion m hm k hk w
  refine ⟨l, hl, hk', ?_⟩
  rw [hw]
  exact (optimization_upperBound_iff G criterion w k (countWeight w m)).2 hmax

/-- Set-form statement of the attained total-weight optimum. -/
theorem optimization_isGreatest (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    ∃ z : ℝ, IsGreatest (optimizationLegalTotals G w k) z := by
  obtain ⟨l, hl, hk, hmax⟩ := optimization_word_attain G criterion w k hex
  refine ⟨wordWeight w l, ⟨l, hl, hk, rfl⟩, ?_⟩
  rintro z ⟨l', hl', hk', rfl⟩
  exact hmax l' hl' hk'

end OMA.S_mo_138287

/-! ## Stars -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def starNeighborSum (m : V → ℕ) (x : V) : ℕ :=
  ∑ u, if G.Adj x u then m u else 0

def starTight (m : V → ℕ) (w : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj w u ∧ m u = 1 + starNeighborSum G m u

def starSubtract (m : V → ℕ) (S : Finset V) (x : V) : ℕ :=
  m x - if x ∈ S then 1 else 0

omit [DecidableEq V] in
lemma star_neighbor_single (m : V → ℕ) {x u : V} (hxu : G.Adj x u) :
    m u ≤ starNeighborSum G m x := by
  simpa only [starNeighborSum, if_pos hxu] using
    (Finset.single_le_sum (f := fun z => if G.Adj x z then m z else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))

lemma star_neighbor_pair (m : V → ℕ) {x u v : V} (huv : u ≠ v)
    (hxu : G.Adj x u) (hxv : G.Adj x v) :
    m u + m v ≤ starNeighborSum G m x := by
  have h := Finset.sum_le_sum_of_subset
    (f := fun z => if G.Adj x z then m z else 0)
    (Finset.subset_univ ({u, v} : Finset V))
  simpa [starNeighborSum, huv, hxu, hxv] using h

omit [Fintype V] in
lemma star_subtract_add (m : V → ℕ) (S : Finset V)
    (hpos : ∀ x ∈ S, 0 < m x) (x : V) :
    starSubtract m S x + (if x ∈ S then 1 else 0) = m x := by
  by_cases hx : x ∈ S
  · have := hpos x hx
    simp only [starSubtract, if_pos hx]
    omega
  · simp [starSubtract, hx]

lemma star_neighbor_loss (m : V → ℕ) (S : Finset V) (x q : V)
    (h : ∀ y ∈ S, G.Adj x y → y = q) :
    starNeighborSum G m x ≤ starNeighborSum G (starSubtract m S) x +
      (if G.Adj x q then 1 else 0) := by
  calc
    _ ≤ ∑ y, ((if G.Adj x y then starSubtract m S y else 0) +
        if y = q then (if G.Adj x q then 1 else 0) else 0) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hxy : G.Adj x y
      · by_cases hy : y ∈ S
        · have heq := h y hy hxy
          subst y
          simp only [if_pos hxy, starSubtract, if_pos hy, ite_true]
          omega
        · simp [hxy, starSubtract, hy]
      · simp [hxy]
    _ = _ := by simp [starNeighborSum, Finset.sum_add_distrib]

omit [DecidableEq V] in
lemma star_tight_positive (m : V → ℕ) (w : V) {u : V}
    (hu : u ∈ starTight G m w) : 0 < m u := by
  have heq := (Finset.mem_filter.mp hu).2.2
  omega

omit [DecidableEq V] in
lemma star_tight_no_adj (m : V → ℕ) (w : V) {u t : V}
    (hu : u ∈ starTight G m w) (ht : t ∈ starTight G m w) : ¬ G.Adj u t := by
  intro hut
  have eu := (Finset.mem_filter.mp hu).2.2
  have et := (Finset.mem_filter.mp ht).2.2
  have h1 := star_neighbor_single G m hut
  have h2 := star_neighbor_single G m hut.symm
  omega

omit [DecidableEq V] in
lemma star_tight_no_adj_max (m : V → ℕ) (w v : V)
    (hmax : ∀ u, m u ≤ m v) {u : V} (hu : u ∈ starTight G m w) :
    ¬ G.Adj u v := by
  intro huv
  have eu := (Finset.mem_filter.mp hu).2.2
  have h1 := star_neighbor_single G m huv
  have h2 := hmax u
  omega


lemma feasible_star_peel (m : V → ℕ) (hm : Feasible G m) (v w : V)
    (hmax : ∀ u, m u ≤ m v) (hv : 2 ≤ m v) (hvw : G.Adj v w)
    (hw : 0 < m w) :
    ∃ S : Finset V, IsVertexStar G S ∧ Feasible G (starSubtract m S) ∧
      (∀ x, m x = (if x ∈ S then 1 else 0) + starSubtract m S x) ∧
      (∑ x, starSubtract m S x) < ∑ x, m x := by
  classical
  let T := starTight G m w
  let S := insert v (insert w T)
  have hS (x : V) : x ∈ S ↔ x = v ∨ x = w ∨ x ∈ T := by
    simp [S]
  have hvS : v ∈ S := (hS v).2 (Or.inl rfl)
  have hwS : w ∈ S := (hS w).2 (Or.inr (Or.inl rfl))
  have hTS : T ⊆ S := fun x hx => (hS x).2 (Or.inr (Or.inr hx))
  have hpos : ∀ x ∈ S, 0 < m x := by
    intro x hx
    rcases (hS x).1 hx with rfl | rfl | hx
    · omega
    · exact hw
    · exact star_tight_positive G m w hx
  have hstar : IsVertexStar G S := by
    refine ⟨w, hwS, ?_, ?_⟩
    · have hsub : ({v, w} : Finset V) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hvS
        · exact hwS
      have hc := Finset.card_le_card hsub
      simpa [hvw.ne] using hc
    · intro x hx hxw
      rcases (hS x).1 hx with rfl | rfl | hx
      · exact hvw.symm
      · exact False.elim (hxw rfl)
      · exact (Finset.mem_filter.mp hx).2.1
  have hnew : Feasible G (starSubtract m S) := by
    intro x
    change starSubtract m S x ≤ 1 + starNeighborSum G (starSubtract m S) x
    have hm' (z : V) : m z ≤ 1 + starNeighborSum G m z := hm z
    by_cases hxv : x = v
    · subst x
      have huniq : ∀ y ∈ S, G.Adj v y → y = w := by
        intro y hy hvy
        rcases (hS y).1 hy with hyv | hyw | hy
        · subst y
          exact False.elim (G.irrefl hvy)
        · exact hyw
        · exact False.elim ((star_tight_no_adj_max G m w v hmax hy) hvy.symm)
      have hloss := star_neighbor_loss G m S v w huniq
      have hmv := hm' v
      simp only [if_pos hvw] at hloss
      simp only [starSubtract, if_pos hvS]
      omega
    by_cases hxw : x = w
    · subst x
      have hs := star_neighbor_single G (starSubtract m S) hvw.symm
      have hwmax := hmax w
      simp only [starSubtract, if_pos hvS] at hs
      simp only [starSubtract, if_pos hwS]
      omega
    by_cases hxT : x ∈ T
    · have huniq : ∀ y ∈ S, G.Adj x y → y = w := by
        intro y hy hxy
        rcases (hS y).1 hy with hyv | hyw | hy
        · subst y
          exact False.elim ((star_tight_no_adj_max G m w v hmax hxT) hxy)
        · exact hyw
        · exact False.elim ((star_tight_no_adj G m w hxT hy) hxy)
      have hloss := star_neighbor_loss G m S x w huniq
      have hmx := hm' x
      have hxwAdj : G.Adj x w := ((Finset.mem_filter.mp hxT).2.1).symm
      simp only [if_pos hxwAdj] at hloss
      simp only [starSubtract, if_pos (hTS hxT)]
      omega
    have hxS : x ∉ S := by
      rw [hS]
      tauto
    have hxval : starSubtract m S x = m x := by simp [starSubtract, hxS]
    rw [hxval]
    by_cases hxvAdj : G.Adj x v
    · have hs := star_neighbor_single G (starSubtract m S) hxvAdj
      have hxmax := hmax x
      simp only [starSubtract, if_pos hvS] at hs
      omega
    by_cases hxt : ∃ t ∈ T, G.Adj x t
    · obtain ⟨t, ht, hxt⟩ := hxt
      have et : m t = 1 + starNeighborSum G m t :=
        (Finset.mem_filter.mp ht).2.2
      have htw : G.Adj t w := ((Finset.mem_filter.mp ht).2.1).symm
      have hpair := star_neighbor_pair G m (Ne.symm hxw) htw hxt.symm
      have hs := star_neighbor_single G (starSubtract m S) hxt
      simp only [starSubtract, if_pos (hTS ht)] at hs
      omega
    have huniq : ∀ y ∈ S, G.Adj x y → y = w := by
      intro y hy hxy
      rcases (hS y).1 hy with rfl | rfl | hy
      · exact False.elim (hxvAdj hxy)
      · rfl
      · exact False.elim (hxt ⟨y, hy, hxy⟩)
    have hloss := star_neighbor_loss G m S x w huniq
    have hmx := hm' x
    by_cases hxwAdj : G.Adj x w
    · have hneq : m x ≠ 1 + starNeighborSum G m x := by
        intro heq
        exact hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxwAdj.symm, heq⟩)
      simp only [if_pos hxwAdj] at hloss
      omega
    · simp only [if_neg hxwAdj, Nat.add_zero] at hloss
      omega
  have hcounts (x : V) := star_subtract_add m S hpos x
  have htotal : (∑ x, starSubtract m S x) + S.card = ∑ x, m x := by
    calc
      _ = ∑ x, (starSubtract m S x + if x ∈ S then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun x _ => hcounts x)
  have hcard : 2 ≤ S.card := by obtain ⟨_, _, hc, _⟩ := hstar; exact hc
  refine ⟨S, hstar, hnew, ?_, ?_⟩
  · intro x
    have := hcounts x
    omega
  · omega


theorem star_decomposition (m : V → ℕ) (hm : Feasible G m) :
    ∃ B : Finset V, ∃ stars : List (Finset V),
      (∀ S ∈ stars, IsVertexStar G S) ∧
      ∀ v, m v = (if v ∈ B then 1 else 0) +
        (stars.map (fun S => if v ∈ S then 1 else 0)).sum := by
  classical
  have hmain : ∀ k : ℕ, ∀ m : V → ℕ, Feasible G m → (∑ x, m x) = k →
      ∃ B : Finset V, ∃ stars : List (Finset V),
        (∀ S ∈ stars, IsVertexStar G S) ∧
        ∀ v, m v = (if v ∈ B then 1 else 0) +
          (stars.map (fun S => if v ∈ S then 1 else 0)).sum := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m hm hk
      by_cases hsmall : ∀ v, m v ≤ 1
      · refine ⟨Finset.univ.filter (fun v => m v = 1), [], ?_, ?_⟩
        · simp
        · intro v
          have hv := hsmall v
          by_cases hv1 : m v = 1
          · simp [hv1]
          · have hv0 : m v = 0 := by omega
            simp [hv0]
      · obtain ⟨z, hz⟩ := not_forall.mp hsmall
        obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ m
          ⟨z, Finset.mem_univ z⟩
        have hmax' : ∀ u, m u ≤ m v := fun u => hmax u (Finset.mem_univ u)
        have hv : 2 ≤ m v := by have := hmax' z; omega
        have hw : ∃ w, G.Adj v w ∧ 0 < m w := by
          by_contra h
          have hzero : ∀ w, (if G.Adj v w then m w else 0) = 0 := by
            intro w
            by_cases ha : G.Adj v w
            · have hmzero : m w = 0 := by
                by_contra hn
                exact h ⟨w, ha, Nat.pos_of_ne_zero hn⟩
              simp [ha, hmzero]
            · simp [ha]
          have hs : (∑ w, if G.Adj v w then m w else 0) = 0 :=
            Finset.sum_eq_zero (fun w _ => hzero w)
          have hmv := hm v
          omega
        obtain ⟨w, hvw, hw⟩ := hw
        obtain ⟨S, hstar, hm', hcounts, hdrop⟩ :=
          feasible_star_peel G m hm v w hmax' hv hvw hw
        obtain ⟨B, stars, hstars, hb⟩ :=
          ih (∑ x, starSubtract m S x) (by omega) (starSubtract m S) hm' rfl
        refine ⟨B, S :: stars, ?_, ?_⟩
        · intro A hA
          rcases List.mem_cons.mp hA with rfl | hA
          · exact hstar
          · exact hstars A hA
        · intro x
          have h1 := hcounts x
          have h2 := hb x
          simp only [List.map_cons, List.sum_cons]
          omega
  exact hmain (∑ x, m x) m hm rfl

lemma star_indicator_homogeneous (S : Finset V) (hS : IsVertexStar G S) (x : V) :
    (if x ∈ S then 1 else 0) ≤
      starNeighborSum G (fun y => if y ∈ S then 1 else 0) x := by
  classical
  by_cases hx : x ∈ S
  · obtain ⟨c, hc, hcard, hadj⟩ := hS
    have hneighbor : ∃ y ∈ S, G.Adj x y := by
      by_cases hxc : x = c
      · subst x
        have hex : ∃ y ∈ S, y ≠ c := by
          by_contra! h
          have hsub : S ⊆ {c} := by
            intro y hy
            simpa using h y hy
          have hle : S.card ≤ 1 := by
            simpa using Finset.card_le_card hsub
          omega
        obtain ⟨y, hy, hne⟩ := hex
        exact ⟨y, hy, hadj y hy hne⟩
      · exact ⟨c, hc, (hadj x hx hxc).symm⟩
    obtain ⟨y, hy, hxy⟩ := hneighbor
    have hs := star_neighbor_single G (fun z => if z ∈ S then 1 else 0) hxy
    simpa only [if_pos hx, if_pos hy] using hs
  · simp only [if_neg hx, Nat.zero_le]

lemma feasible_add_star (m : V → ℕ) (hm : Feasible G m)
    (S : Finset V) (hS : IsVertexStar G S) :
    Feasible G (fun x => m x + if x ∈ S then 1 else 0) := by
  intro x
  have hm' : m x ≤ 1 + starNeighborSum G m x := hm x
  have hs := star_indicator_homogeneous G S hS x
  have hsum :
      starNeighborSum G (fun y => m y + if y ∈ S then 1 else 0) x =
        starNeighborSum G m x +
          starNeighborSum G (fun y => if y ∈ S then 1 else 0) x := by
    unfold starNeighborSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : G.Adj x y <;> simp [hxy]
  change m x + (if x ∈ S then 1 else 0) ≤
    1 + starNeighborSum G (fun y => m y + if y ∈ S then 1 else 0) x
  rw [hsum]
  omega

theorem feasible_of_star_decomposition (m : V → ℕ) (B : Finset V)
    (stars : List (Finset V)) (hstars : ∀ S ∈ stars, IsVertexStar G S)
    (hcounts : ∀ v, m v = (if v ∈ B then 1 else 0) +
      (stars.map (fun S => if v ∈ S then 1 else 0)).sum) : Feasible G m := by
  classical
  have hmain : ∀ stars : List (Finset V), (∀ S ∈ stars, IsVertexStar G S) →
      Feasible G (fun v => (if v ∈ B then 1 else 0) +
        (stars.map (fun S => if v ∈ S then 1 else 0)).sum) := by
    intro stars
    induction stars with
    | nil =>
      intro _ x
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      split_ifs <;> omega
    | cons S stars ih =>
      intro hs
      have ht : ∀ A ∈ stars, IsVertexStar G A :=
        fun A hA => hs A (List.mem_cons_of_mem _ hA)
      have hS := hs S (List.mem_cons_self)
      have hp := feasible_add_star G _ (ih ht) S hS
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hp
  have heq : m = fun v => (if v ∈ B then 1 else 0) +
      (stars.map (fun S => if v ∈ S then 1 else 0)).sum := funext hcounts
  rw [heq]
  exact hmain stars hstars

end OMA.S_mo_138287

/-! ## Packing -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The multiplicities contributed by a set used once and a list of stars. -/
def packingCounts (B : Finset V) (ss : List (Finset V)) (v : V) : ℕ :=
  (if v ∈ B then 1 else 0) +
    (ss.map (fun S => if v ∈ S then 1 else 0)).sum

/-- The total number of vertices, counted with multiplicity, in a packing. -/
def packingLength (B : Finset V) (ss : List (Finset V)) : ℕ :=
  B.card + (ss.map Finset.card).sum

/-- The total weight contributed by the initial set and the stars. -/
def packingWeight (w : V → ℝ) (B : Finset V) (ss : List (Finset V)) : ℝ :=
  (∑ v ∈ B, w v) + (ss.map (fun S => ∑ v ∈ S, w v)).sum

/-- All values of the finite-length star-packing formula. Stars may overlap and
may occur repeatedly; their multiplicities are counted by `packingCounts`. -/
def starPackingTotals (G : SimpleGraph V) (w : V → ℝ) (k : ℕ) : Set ℝ :=
  {z | ∃ B : Finset V, ∃ ss : List (Finset V),
    (∀ S ∈ ss, IsVertexStar G S) ∧ packingLength B ss = k ∧ packingWeight w B ss = z}

/-- The sharp total-weight bound, expressed entirely in terms of subsets and stars. -/
noncomputable def sharpBound (G : SimpleGraph V) (w : V → ℝ) (k : ℕ) : ℝ :=
  sSup (starPackingTotals G w k)

theorem packing_indicator_count (B : Finset V) :
    (∑ v : V, if v ∈ B then 1 else 0 : ℕ) = B.card := by
  simp

omit [DecidableEq V] in
theorem packing_countWeight_add (w : V → ℝ) (m n : V → ℕ) :
    countWeight w (fun v => m v + n v) = countWeight w m + countWeight w n := by
  simp only [countWeight, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem packing_indicator_weight (w : V → ℝ) (B : Finset V) :
    countWeight w (fun v => if v ∈ B then 1 else 0) = ∑ v ∈ B, w v := by
  unfold countWeight
  calc
    _ = ∑ v : V, if v ∈ B then w v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ B <;> simp [hv]
    _ = _ := by simp

theorem packing_stars_count (ss : List (Finset V)) :
    (∑ v : V, (ss.map (fun S => (if v ∈ S then 1 else 0 : ℕ))).sum) =
      (ss.map Finset.card).sum := by
  induction ss with
  | nil => simp
  | cons S ss ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        packing_indicator_count, ih]

theorem packing_stars_weight (w : V → ℝ) (ss : List (Finset V)) :
    countWeight w (fun v => (ss.map (fun S => if v ∈ S then 1 else 0)).sum) =
      (ss.map (fun S => ∑ v ∈ S, w v)).sum := by
  induction ss with
  | nil => simp [countWeight]
  | cons S ss ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [packing_countWeight_add, packing_indicator_weight, ih]

/-- The length formula is the sum of the packing's vertex multiplicities. -/
theorem packing_counts_length (B : Finset V) (ss : List (Finset V)) :
    (∑ v, packingCounts B ss v) = packingLength B ss := by
  simp only [packingCounts, packingLength, Finset.sum_add_distrib,
    packing_indicator_count, packing_stars_count]

/-- The star-packing objective is exactly its multiplicity-vector objective. -/
theorem packing_counts_weight (w : V → ℝ) (B : Finset V) (ss : List (Finset V)) :
    countWeight w (packingCounts B ss) = packingWeight w B ss := by
  unfold packingCounts packingWeight
  rw [packing_countWeight_add, packing_indicator_weight, packing_stars_weight]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every star packing gives feasible multiplicities. -/
theorem packing_counts_feasible (B : Finset V) (ss : List (Finset V))
    (hs : ∀ S ∈ ss, IsVertexStar G S) : Feasible G (packingCounts B ss) := by
  exact feasible_of_star_decomposition G (packingCounts B ss) B ss hs (fun _ => rfl)

/-- Every feasible multiplicity vector has exactly such a star packing. -/
theorem feasible_iff_packingCounts (m : V → ℕ) :
    Feasible G m ↔ ∃ B : Finset V, ∃ ss : List (Finset V),
      (∀ S ∈ ss, IsVertexStar G S) ∧ m = packingCounts B ss := by
  constructor
  · intro hm
    obtain ⟨B, ss, hs, hc⟩ := star_decomposition G m hm
    exact ⟨B, ss, hs, funext hc⟩
  · rintro ⟨B, ss, hs, rfl⟩
    exact packing_counts_feasible G B ss hs

/-- The formula gives every achievable weight, not merely an upper bound. -/
theorem legal_totals_eq_starPackingTotals (w : V → ℝ) (k : ℕ) :
    optimizationLegalTotals G w k = starPackingTotals G w k := by
  rw [optimization_totals_eq G (realizable_iff_feasible G)]
  ext z
  constructor
  · rintro ⟨m, hm, hk, hw⟩
    obtain ⟨B, ss, hs, rfl⟩ := (feasible_iff_packingCounts G m).1 hm
    refine ⟨B, ss, hs, ?_, ?_⟩
    · simpa only [packing_counts_length] using hk
    · simpa only [packing_counts_weight] using hw
  · rintro ⟨B, ss, hs, hk, hw⟩
    refine ⟨packingCounts B ss, packing_counts_feasible G B ss hs, ?_, ?_⟩
    · simpa only [packing_counts_length] using hk
    · simpa only [packing_counts_weight] using hw

/-- At every feasible length, the star formula's supremum is achieved by a legal word. -/
theorem sharpBound_isGreatest (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    IsGreatest (optimizationLegalTotals G w k) (sharpBound G w k) := by
  obtain ⟨z, hz⟩ := optimization_isGreatest G (realizable_iff_feasible G) w k hex
  have hp : IsGreatest (starPackingTotals G w k) z := by
    rwa [← legal_totals_eq_starPackingTotals G w k]
  have hsup : sharpBound G w k = z := hp.csSup_eq
  rwa [hsup]

/-- Explicit upper-bound and attainment form of the exact star-packing answer. -/
theorem sharpBound_exact (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    (∀ l : List V, Legal G l → l.length = k → wordWeight w l ≤ sharpBound G w k) ∧
      ∃ l : List V, Legal G l ∧ l.length = k ∧ wordWeight w l = sharpBound G w k := by
  have h := sharpBound_isGreatest G w k hex
  refine ⟨?_, h.1⟩
  intro l hl hk
  exact h.2 ⟨l, hl, hk, rfl⟩

end OMA.S_mo_138287

/-! ## SizeFormula -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V]

theorem subsetValue_spec (w : V → ℝ) (p : Finset V → Prop)
    (hex : ∃ S : Finset V, p S) :
    ∃ S : Finset V, p S ∧ (∑ v ∈ S, w v) = subsetValue w p ∧
      ∀ T : Finset V, p T → (∑ v ∈ T, w v) ≤ subsetValue w p := by
  classical
  let s : Finset (Finset V) := Finset.univ.filter p
  have hs : s.Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, by simp [s, hS]⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image s (fun T => ∑ v ∈ T, w v) hs
  have hp : p S := (Finset.mem_filter.mp hS).2
  have hgreat : IsGreatest {t : ℝ | ∃ T : Finset V, p T ∧ (∑ v ∈ T, w v) = t}
      (∑ v ∈ S, w v) := by
    refine ⟨⟨S, hp, rfl⟩, ?_⟩
    rintro t ⟨T, hT, rfl⟩
    exact hmax T (by simp [s, hT])
  have hval : subsetValue w p = ∑ v ∈ S, w v := hgreat.csSup_eq
  refine ⟨S, hp, hval.symm, ?_⟩
  intro T hT
  rw [hval]
  exact hmax T (by simp [s, hT])

theorem subsetWeight_le_subsetValue (w : V → ℝ) (p : Finset V → Prop)
    (S : Finset V) (hS : p S) :
    (∑ v ∈ S, w v) ≤ subsetValue w p := by
  obtain ⟨_, _, _, hmax⟩ := subsetValue_spec w p ⟨S, hS⟩
  exact hmax S hS

theorem initialValue_spec (w : V → ℝ) (b : ℕ) (hb : b ≤ Fintype.card V) :
    ∃ B : Finset V, B.card = b ∧ (∑ v ∈ B, w v) = initialValue w b ∧
      ∀ C : Finset V, C.card = b → (∑ v ∈ C, w v) ≤ initialValue w b := by
  have hb' : b ≤ (Finset.univ : Finset V).card := by simpa using hb
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq hb'
  exact subsetValue_spec w (fun S => S.card = b) ⟨B, hB⟩

theorem subsetWeight_le_initialValue (w : V → ℝ) (B : Finset V) :
    (∑ v ∈ B, w v) ≤ initialValue w B.card :=
  subsetWeight_le_subsetValue w (fun S => S.card = B.card) B rfl

variable (G : SimpleGraph V)

theorem starValue_spec (w : V → ℝ) (r : ℕ)
    (hr : ∃ S : Finset V, IsVertexStar G S ∧ S.card = r) :
    ∃ S : Finset V, (IsVertexStar G S ∧ S.card = r) ∧
      (∑ v ∈ S, w v) = starValue G w r ∧
      ∀ T : Finset V, (IsVertexStar G T ∧ T.card = r) →
        (∑ v ∈ T, w v) ≤ starValue G w r :=
  subsetValue_spec w (fun S => IsVertexStar G S ∧ S.card = r) hr

theorem starWeight_le_starValue (w : V → ℝ) (S : Finset V)
    (hS : IsVertexStar G S) :
    (∑ v ∈ S, w v) ≤ starValue G w S.card :=
  subsetWeight_le_subsetValue w (fun T => IsVertexStar G T ∧ T.card = S.card)
    S ⟨hS, rfl⟩

theorem size_list_attain (w : V → ℝ) (rs : List ℕ)
    (hrs : ∀ r ∈ rs, ∃ S : Finset V, IsVertexStar G S ∧ S.card = r) :
    ∃ ss : List (Finset V), (∀ S ∈ ss, IsVertexStar G S) ∧
      ss.map Finset.card = rs ∧
      (ss.map (fun S => ∑ v ∈ S, w v)).sum = (rs.map (starValue G w)).sum := by
  induction rs with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons r rs ih =>
      obtain ⟨S, ⟨hS, hcard⟩, hw, _⟩ := starValue_spec G w r (hrs r (by simp))
      have htail : ∀ a ∈ rs, ∃ T : Finset V, IsVertexStar G T ∧ T.card = a := by
        intro a ha
        exact hrs a (List.mem_cons_of_mem r ha)
      obtain ⟨ss, hss, hcards, hweights⟩ := ih htail
      refine ⟨S :: ss, ?_, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · exact hS
        · exact hss T hT
      · simp only [List.map_cons, hcard, hcards]
      · simp only [List.map_cons, List.sum_cons, hw, hweights]

/-- Each candidate of the size-only formula is genuinely achievable by a
packing of actual stars and a distinct-vertex initial part. -/
theorem knapsackTotals_subset_starPackingTotals (w : V → ℝ) (k : ℕ) :
    knapsackTotals G w k ⊆ starPackingTotals G w k := by
  rintro t ⟨b, rs, hb, hrs, hk, ht⟩
  obtain ⟨B, hB, hwB, _⟩ := initialValue_spec w b hb
  obtain ⟨ss, hss, hcards, hweights⟩ := size_list_attain G w rs hrs
  refine ⟨B, ss, hss, ?_, ?_⟩
  · simpa only [packingLength, hB, hcards] using hk
  · simpa only [packingWeight, hwB, hweights] using ht

theorem packingWeight_le_sizeValue (w : V → ℝ) (B : Finset V)
    (ss : List (Finset V)) (hss : ∀ S ∈ ss, IsVertexStar G S) :
    packingWeight w B ss ≤ initialValue w B.card +
      ((ss.map Finset.card).map (starValue G w)).sum := by
  have hsum : (ss.map (fun S => ∑ v ∈ S, w v)).sum ≤
      (ss.map (fun S => starValue G w S.card)).sum := by
    apply List.sum_le_sum
    intro S hS
    exact starWeight_le_starValue G w S (hss S hS)
  simpa only [packingWeight, List.map_map, Function.comp_def] using
    add_le_add (subsetWeight_le_initialValue w B) hsum

/-- Optimizing each occurring star size dominates every packing, without
changing the length. Equality of the full sets of values is not asserted. -/
theorem starPackingTotals_le_knapsackTotals (w : V → ℝ) (k : ℕ)
    (t : ℝ) (ht : t ∈ starPackingTotals G w k) :
    ∃ u ∈ knapsackTotals G w k, t ≤ u := by
  obtain ⟨B, ss, hss, hk, hw⟩ := ht
  refine ⟨initialValue w B.card + ((ss.map Finset.card).map (starValue G w)).sum,
    ?_, ?_⟩
  · refine ⟨B.card, ss.map Finset.card, B.card_le_univ, ?_, hk, rfl⟩
    intro r hr
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hr
    exact ⟨S, hss S hS, rfl⟩
  · rw [← hw]
    exact packingWeight_le_sizeValue G w B ss hss

/-- The explicit size-only formula and the star-packing formula have exactly
the same upper bounds. -/
theorem starPacking_knapsack_upperBound_iff (w : V → ℝ) (k : ℕ) (B : ℝ) :
    (∀ t ∈ starPackingTotals G w k, t ≤ B) ↔
      ∀ t ∈ knapsackTotals G w k, t ≤ B := by
  constructor
  · intro h t ht
    exact h t (knapsackTotals_subset_starPackingTotals G w k ht)
  · intro h t ht
    obtain ⟨u, hu, htu⟩ := starPackingTotals_le_knapsackTotals G w k t ht
    exact htu.trans (h u hu)

theorem sharpBound_eq_knapsackSup (w : V → ℝ) (k : ℕ) :
    sharpBound G w k = sSup (knapsackTotals G w k) := by
  apply csSup_eq_csSup_of_forall_exists_le
  · exact starPackingTotals_le_knapsackTotals G w k
  · intro t ht
    exact ⟨t, knapsackTotals_subset_starPackingTotals G w k ht, le_rfl⟩

variable [DecidableEq V] [DecidableRel G.Adj]

/-- At each feasible length, the formula has a maximizing size list and
initial size, and its value equals the attained legal-word optimum. -/
theorem knapsackTotals_isGreatest (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    IsGreatest (knapsackTotals G w k) (sharpBound G w k) := by
  have hp : IsGreatest (starPackingTotals G w k) (sharpBound G w k) := by
    rw [← legal_totals_eq_starPackingTotals G w k]
    exact sharpBound_isGreatest G w k hex
  obtain ⟨u, hu, hle⟩ := starPackingTotals_le_knapsackTotals G w k _ hp.1
  have hge : u ≤ sharpBound G w k :=
    hp.2 (knapsackTotals_subset_starPackingTotals G w k hu)
  have heq : u = sharpBound G w k := le_antisymm hge hle
  refine ⟨heq ▸ hu, ?_⟩
  intro t ht
  exact hp.2 (knapsackTotals_subset_starPackingTotals G w k ht)

theorem knapsackSup_isGreatest (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    IsGreatest (knapsackTotals G w k) (sSup (knapsackTotals G w k)) := by
  rw [← sharpBound_eq_knapsackSup G w k]
  exact knapsackTotals_isGreatest G w k hex

/-- The one-dimensional formula is the exact attained optimum for arbitrary
real weights and any feasible length. -/
theorem knapsackSup_exact (w : V → ℝ) (k : ℕ)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    (∀ l : List V, Legal G l → l.length = k →
      wordWeight w l ≤ sSup (knapsackTotals G w k)) ∧
      ∃ l : List V, Legal G l ∧ l.length = k ∧
        wordWeight w l = sSup (knapsackTotals G w k) := by
  rw [← sharpBound_eq_knapsackSup G w k]
  exact sharpBound_exact G w k hex

end OMA.S_mo_138287

/-! ## Average -/

namespace OMA.S_mo_138287

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For every positive feasible length, the size-only knapsack formula divided
by the length is the exact attained maximum average weight. -/
theorem knapsackSup_average_exact (w : V → ℝ) (k : ℕ) (hk : 0 < k)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) :
    (∀ l : List V, Legal G l → l.length = k →
      wordWeight w l / (k : ℝ) ≤ sSup (knapsackTotals G w k) / (k : ℝ)) ∧
      ∃ l : List V, Legal G l ∧ l.length = k ∧
        wordWeight w l / (k : ℝ) = sSup (knapsackTotals G w k) / (k : ℝ) := by
  obtain ⟨hbound, l, hl, hlen, hweight⟩ := knapsackSup_exact G w k hex
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨?_, l, hl, hlen, ?_⟩
  · intro l' hl' hlen'
    exact div_le_div_of_nonneg_right (hbound l' hl' hlen') (le_of_lt hkR)
  · rw [hweight]

/-- A number bounds every legal average exactly when it is at least the
size-only formula. This directly expresses that the bound is the tightest one. -/
theorem knapsackSup_average_least_bound (w : V → ℝ) (k : ℕ) (hk : 0 < k)
    (hex : ∃ l : List V, Legal G l ∧ l.length = k) (B : ℝ) :
    (∀ l : List V, Legal G l → l.length = k → wordWeight w l / (k : ℝ) ≤ B) ↔
      sSup (knapsackTotals G w k) / (k : ℝ) ≤ B := by
  obtain ⟨hbound, l, hl, hlen, hweight⟩ := knapsackSup_average_exact G w k hk hex
  constructor
  · intro h
    rw [← hweight]
    exact h l hl hlen
  · intro h l' hl' hlen'
    exact (hbound l' hl' hlen').trans h

end OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro V _ _ G _ w k hex
  constructor
  · exact OMA.S_mo_138287.knapsackSup_exact G w k hex
  · intro hk
    exact OMA.S_mo_138287.knapsackSup_average_exact G w k hk hex
