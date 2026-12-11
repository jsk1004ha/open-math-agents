import OMAReductions.R_wp_overfull_conjecture_R1

namespace OMA.P_wp_overfull_conjecture_R1_H2

open SimpleGraph

section LowerBound

private lemma overfull_not_colorable {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : G.Subgraph)
    (hover : OMA.S_wp_overfull_conjecture.IsOverfull S)
    (hmax : OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree)
    {m : ℕ} (hm : m ≤ G.maxDegree) (c : G.lineGraph.Coloring (Fin m)) : False := by
  classical
  let E : Finset G.edgeSet := Finset.univ.filter (fun e : G.edgeSet => (e : Sym2 V) ∈ S.edgeSet)
  have hE_card : E.card = S.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    have himg : E.image (fun e : G.edgeSet => (e : Sym2 V)) = S.edgeSet.toFinset := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        E]
      constructor
      · rintro ⟨⟨_, _⟩, hmem, rfl⟩
        exact hmem
      · intro hmem
        exact ⟨⟨e, S.edgeSet_subset hmem⟩, hmem, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcolor_bound : ∀ i : Fin m, (E.filter (fun e => c e = i)).card ≤ S.verts.ncard / 2 := by
    intro i
    let Ei := E.filter (fun e => c e = i)
    have hdisj : Set.PairwiseDisjoint (Ei : Set G.edgeSet) (fun e => (e : Sym2 V).toFinset) := by
      intro e₁ he₁ e₂ he₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hc₁ : c e₁ = i := (Finset.mem_filter.mp he₁).2
      have hc₂ : c e₂ = i := (Finset.mem_filter.mp he₂).2
      have hadj : G.lineGraph.Adj e₁ e₂ := by
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨hne, v, Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
      exact c.valid hadj (hc₁.trans hc₂.symm)
    have hsub : Ei.biUnion (fun e => (e : Sym2 V).toFinset) ⊆ S.verts.toFinset := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨e, he, hve⟩ := hv
      have heS : (e : Sym2 V) ∈ S.edgeSet := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      rw [Set.mem_toFinset]
      have hvmem : v ∈ (e : Sym2 V) := Sym2.mem_toFinset.mp hve
      rcases e with ⟨e, _⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hadjS : S.Adj u w := by simpa [SimpleGraph.Subgraph.mem_edgeSet] using heS
        rcases Sym2.mem_iff.mp hvmem with rfl | rfl
        · exact S.edge_vert hadjS
        · exact S.edge_vert hadjS.symm
    have hcard2 : ∀ e ∈ Ei, ((e : Sym2 V).toFinset).card = 2 := by
      intro e _
      rcases e with ⟨e, heG⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hne : u ≠ w := G.ne_of_adj heG
        simp [Sym2.toFinset_mk_eq, Finset.card_pair hne]
    have hle : 2 * Ei.card ≤ S.verts.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      calc 2 * Ei.card
          = ∑ _e ∈ Ei, 2 := by simp [mul_comm]
        _ = ∑ e ∈ Ei, ((e : Sym2 V).toFinset).card := by
            refine Finset.sum_congr rfl fun e he => (hcard2 e he).symm
        _ = (Ei.biUnion (fun e => (e : Sym2 V).toFinset)).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ S.verts.toFinset.card := Finset.card_le_card hsub
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [Ei, mul_comm] using hle)
  have hsum : E.card = ∑ i : Fin m, (E.filter (fun e => c e = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hij ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  have hle_total : S.edgeSet.ncard ≤ m * (S.verts.ncard / 2) := by
    rw [← hE_card, hsum]
    calc ∑ i : Fin m, (E.filter (fun e => c e = i)).card
        ≤ ∑ _i : Fin m, (S.verts.ncard / 2) := Finset.sum_le_sum fun i _ => hcolor_bound i
      _ = m * (S.verts.ncard / 2) := by simp
  have hle_max : m * (S.verts.ncard / 2) ≤ G.maxDegree * (S.verts.ncard / 2) :=
    Nat.mul_le_mul_right _ hm
  unfold OMA.S_wp_overfull_conjecture.IsOverfull at hover
  rw [hmax] at hover
  omega

private lemma le_lineGraph_chromaticNumber {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : G.Subgraph)
    (hover : OMA.S_wp_overfull_conjecture.IsOverfull S)
    (hmax : OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree) :
    ((G.maxDegree + 1 : ℕ) : ℕ∞) ≤ G.lineGraph.chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_coloring]
  intro m c
  by_contra hlt
  push Not at hlt
  exact overfull_not_colorable G S hover hmax (Nat.lt_succ_iff.mp hlt) c

end LowerBound

section Vizing

private structure PartialCol {V : Type} (G : SimpleGraph V) (k : ℕ) where
  col : V → V → Option (Fin k)
  symm : ∀ u v, col u v = col v u
  support : ∀ u v, (col u v).isSome → G.Adj u v
  proper : ∀ u v₁ v₂ c, col u v₁ = some c → col u v₂ = some c → v₁ = v₂

private def PartialCol.free {V : Type} {G : SimpleGraph V} {k : ℕ} (P : PartialCol G k)
    (v : V) (c : Fin k) : Prop :=
  ∀ w, P.col v w ≠ some c

private lemma PartialCol.exists_free {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (P : PartialCol G k) (hk : G.maxDegree < k) (v : V) :
    ∃ c : Fin k, P.free v c := by
  classical
  let used : Finset (Fin k) := (G.neighborFinset v).biUnion fun w =>
    match P.col v w with
    | none => ∅
    | some c => {c}
  have hcard : used.card ≤ G.degree v := by
    calc used.card
        ≤ ∑ w ∈ G.neighborFinset v, (match P.col v w with | none => (∅ : Finset (Fin k)) | some c => {c}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset v, 1 := by
          refine Finset.sum_le_sum fun w _ => ?_
          cases P.col v w <;> simp
      _ = G.degree v := by simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : used.card < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (hcard.trans (G.degree_le_maxDegree v)) hk
  obtain ⟨c, hc⟩ : ∃ c : Fin k, c ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := fun c _ => hall c
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  refine ⟨c, fun w hw => hc ?_⟩
  have hadj : G.Adj v w := P.support v w (by simp [hw])
  rw [Finset.mem_biUnion]
  exact ⟨w, (G.mem_neighborFinset v w).mpr hadj, by simp [hw]⟩

private def kempeGraph {V : Type} {G : SimpleGraph V} {k : ℕ} (P : PartialCol G k)
    (α β : Fin k) : SimpleGraph V where
  Adj u v := P.col u v = some α ∨ P.col u v = some β
  symm := ⟨fun u v h => by rw [P.symm u v] at h; exact h⟩
  loopless := ⟨fun u h =>
    G.loopless.irrefl u (P.support u u (by rcases h with h | h <;> simp [h]))⟩

private lemma kempeGraph_unique_neighbor {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) {α β : Fin k} {u v₁ v₂ v₃ : V}
    (h1 : (kempeGraph P α β).Adj u v₁)
    (h2 : (kempeGraph P α β).Adj u v₂)
    (h3 : (kempeGraph P α β).Adj u v₃) :
    v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact Or.inl (P.proper u v₁ v₂ α h1 h2)
  · exact Or.inl (P.proper u v₁ v₂ α h1 h2)
  · exact Or.inr (Or.inl (P.proper u v₁ v₃ α h1 h3))
  · exact Or.inr (Or.inr (P.proper u v₂ v₃ β h2 h3))
  · exact Or.inr (Or.inr (P.proper u v₂ v₃ α h2 h3))
  · exact Or.inr (Or.inl (P.proper u v₁ v₃ β h1 h3))
  · exact Or.inl (P.proper u v₁ v₂ β h1 h2)
  · exact Or.inl (P.proper u v₁ v₂ β h1 h2)

private lemma kempeGraph_deg_le_one_of_free {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) {α β : Fin k} {u v₁ v₂ : V} (hf : P.free u α ∨ P.free u β)
    (h1 : (kempeGraph P α β).Adj u v₁) (h2 : (kempeGraph P α β).Adj u v₂) :
    v₁ = v₂ := by
  rcases hf with hf | hf
  · rcases h1 with h1 | h1
    · exact absurd h1 (hf v₁)
    · rcases h2 with h2 | h2
      · exact absurd h2 (hf v₂)
      · exact P.proper u v₁ v₂ β h1 h2
  · rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact P.proper u v₁ v₂ α h1 h2
      · exact absurd h2 (hf v₂)
    · exact absurd h1 (hf v₁)

private lemma mem_support_of_closed {V : Type} {H : SimpleGraph V} {S : List V}
    (hclosed : ∀ v ∈ S, ∀ z, H.Adj v z → z ∈ S)
    {a b : V} (w : H.Walk a b) (ha : a ∈ S) : b ∈ S := by
  induction w with
  | nil => exact ha
  | cons hab _ ih => exact ih (hclosed _ ha _ hab)

private lemma walk_support_getElem {V : Type} {H : SimpleGraph V} {a b : V}
    (w : H.Walk a b) (i : ℕ) (hi : i < w.support.length) :
    w.support[i] = w.getVert i := by
  induction w generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  | cons _ w' ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private lemma kempeGraph_at_most_two_endpoints {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (P : PartialCol G k) {α β : Fin k} {x u₁ u₂ : V}
    (hx : P.free x α ∨ P.free x β)
    (hu₁ : P.free u₁ α ∨ P.free u₁ β)
    (hu₂ : P.free u₂ α ∨ P.free u₂ β)
    (hne1 : u₁ ≠ x) (hne2 : u₂ ≠ x) (hne12 : u₁ ≠ u₂)
    (hr1 : (kempeGraph P α β).Reachable x u₁)
    (hr2 : (kempeGraph P α β).Reachable x u₂) : False := by
  let H := kempeGraph P α β
  obtain ⟨w₁⟩ := hr1
  let p₁ := w₁.toPath
  have hnodup : p₁.1.support.Nodup := p₁.2.support_nodup
  have hlen : 2 ≤ p₁.1.support.length := by
    have hsup := p₁.1.length_support
    have hne0 : p₁.1.length ≠ 0 := by
      intro h0
      have : x = u₁ := SimpleGraph.Walk.eq_of_length_eq_zero h0
      exact hne1 this.symm
    omega
  have hclosed : ∀ v ∈ p₁.1.support, ∀ z, H.Adj v z → z ∈ p₁.1.support := by
    intro v hv z hvz
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv
    by_cases h0 : idx = 0
    · subst h0
      have hvx : v = x := by
        rw [walk_support_getElem] at hget
        simpa using hget.symm
      rw [hvx] at hvz
      have hadj1 : H.Adj x (p₁.1.support[1]'(by omega)) := by
        have hstep := p₁.1.adj_getVert_succ (i := 0) (by have := p₁.1.length_support; omega)
        simp only [SimpleGraph.Walk.getVert_zero] at hstep
        rwa [walk_support_getElem p₁.1 1 (by omega)]
      have hz : z = p₁.1.support[1]'(by omega) :=
        kempeGraph_deg_le_one_of_free P hx hvz hadj1
      rw [hz]
      exact List.getElem_mem _
    · by_cases hlast : idx = p₁.1.support.length - 1
      · have hvu : v = u₁ := by
          rw [walk_support_getElem] at hget
          have heq : idx = p₁.1.length := by have := p₁.1.length_support; omega
          rw [heq, SimpleGraph.Walk.getVert_length] at hget
          exact hget.symm
        rw [hvu] at hvz
        have hadj_prev : H.Adj u₁ (p₁.1.support[idx - 1]'(by omega)) := by
          have hstep := p₁.1.adj_getVert_succ (i := idx - 1) (by have := p₁.1.length_support; omega)
          have h1 : idx - 1 + 1 = p₁.1.length := by have := p₁.1.length_support; omega
          rw [h1, SimpleGraph.Walk.getVert_length] at hstep
          rw [walk_support_getElem p₁.1 (idx - 1) (by omega)]
          exact hstep.symm
        have hz : z = p₁.1.support[idx - 1]'(by omega) :=
          kempeGraph_deg_le_one_of_free P hu₁ hvz hadj_prev
        rw [hz]
        exact List.getElem_mem _
      · have hprev_adj : H.Adj v (p₁.1.support[idx - 1]'(by omega)) := by
          have hstep := p₁.1.adj_getVert_succ (i := idx - 1) (by have := p₁.1.length_support; omega)
          have h1 : idx - 1 + 1 = idx := by omega
          rw [h1] at hstep
          rw [walk_support_getElem p₁.1 (idx - 1) (by omega)]
          rw [← walk_support_getElem p₁.1 idx hidx, hget] at hstep
          exact hstep.symm
        have hnext_adj : H.Adj v (p₁.1.support[idx + 1]'(by omega)) := by
          have hstep := p₁.1.adj_getVert_succ (i := idx) (by have := p₁.1.length_support; omega)
          rw [walk_support_getElem p₁.1 (idx + 1) (by omega)]
          rw [← walk_support_getElem p₁.1 idx hidx, hget] at hstep
          exact hstep
        have hne_pn : p₁.1.support[idx - 1]'(by omega) ≠ p₁.1.support[idx + 1]'(by omega) := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        rcases kempeGraph_unique_neighbor P hvz hprev_adj hnext_adj with h | h | h
        · rw [h]; exact List.getElem_mem _
        · rw [h]; exact List.getElem_mem _
        · exact absurd h hne_pn
  obtain ⟨w₂⟩ := hr2
  have hu₂_mem : u₂ ∈ p₁.1.support :=
    mem_support_of_closed hclosed w₂ (SimpleGraph.Walk.start_mem_support p₁.1)
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu₂_mem
  have hne0 : idx ≠ 0 := by
    intro h0
    subst h0
    rw [walk_support_getElem] at hget
    exact hne2 (by simpa using hget.symm)
  have hnelast : idx ≠ p₁.1.support.length - 1 := by
    intro hlast
    rw [walk_support_getElem] at hget
    have heq : idx = p₁.1.length := by have := p₁.1.length_support; omega
    rw [heq, SimpleGraph.Walk.getVert_length] at hget
    exact hne12 hget
  have hprev_adj : H.Adj u₂ (p₁.1.support[idx - 1]'(by omega)) := by
    have hstep := p₁.1.adj_getVert_succ (i := idx - 1) (by have := p₁.1.length_support; omega)
    have h1 : idx - 1 + 1 = idx := by omega
    rw [h1] at hstep
    rw [walk_support_getElem p₁.1 (idx - 1) (by omega)]
    rw [← walk_support_getElem p₁.1 idx hidx, hget] at hstep
    exact hstep.symm
  have hnext_adj : H.Adj u₂ (p₁.1.support[idx + 1]'(by omega)) := by
    have hstep := p₁.1.adj_getVert_succ (i := idx) (by have := p₁.1.length_support; omega)
    rw [walk_support_getElem p₁.1 (idx + 1) (by omega)]
    rw [← walk_support_getElem p₁.1 idx hidx, hget] at hstep
    exact hstep
  have heq_pn : p₁.1.support[idx - 1]'(by omega) = p₁.1.support[idx + 1]'(by omega) :=
    kempeGraph_deg_le_one_of_free P hu₂ hprev_adj hnext_adj
  have := (List.Nodup.getElem_inj_iff hnodup).mp heq_pn
  omega

private noncomputable def kempeSwap {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) (α β : Fin k) : PartialCol G k := by
  classical
  let H := kempeGraph P α β
  let swapColor (c : Fin k) : Fin k := if c = α then β else if c = β then α else c
  refine
    { col := fun u v =>
        if H.Reachable x u then (P.col u v).map swapColor else P.col u v
      symm := ?_
      support := ?_
      proper := ?_ }
  · intro u v
    by_cases hcol : P.col u v = some α ∨ P.col u v = some β
    · have hadj : H.Adj u v := hcol
      have hiff : H.Reachable x u ↔ H.Reachable x v :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      by_cases hu : H.Reachable x u
      · have hv : H.Reachable x v := hiff.mp hu
        simp [hu, hv, P.symm u v]
      · have hv : ¬ H.Reachable x v := mt hiff.mpr hu
        simp [hu, hv, P.symm u v]
    · push Not at hcol
      have hmap : (P.col u v).map swapColor = P.col u v := by
        cases h : P.col u v with
        | none => rfl
        | some c =>
          simp only [Option.map_some, Option.some.injEq, swapColor]
          have h1 : c ≠ α := fun hc => hcol.1 (by rw [h, hc])
          have h2 : c ≠ β := fun hc => hcol.2 (by rw [h, hc])
          simp [h1, h2]
      rw [P.symm u v] at hmap ⊢
      split_ifs <;> simp [hmap]
  · intro u v hs
    apply P.support u v
    split_ifs at hs with hu
    · simpa using hs
    · exact hs
  · intro u v₁ v₂ c h1 h2
    split_ifs at h1 h2 with hu
    · cases hc1 : P.col u v₁ with
      | none => simp [hc1] at h1
      | some c₁ =>
        cases hc2 : P.col u v₂ with
        | none => simp [hc2] at h2
        | some c₂ =>
          simp only [hc1, hc2, Option.map_some, Option.some.injEq] at h1 h2
          have hswap_inj : ∀ a b, swapColor a = swapColor b → a = b := by
            intro a b hab
            dsimp [swapColor] at hab
            by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
            by_cases hb1 : b = α <;> by_cases hb2 : b = β <;>
            simp_all
          have hceq : c₁ = c₂ := hswap_inj c₁ c₂ (h1.trans h2.symm)
          subst hceq
          exact P.proper u v₁ v₂ c₁ hc1 hc2
    · exact P.proper u v₁ v₂ c h1 h2

private lemma kempeSwap_isSome {V : Type} {G : SimpleGraph V} {k : ℕ} (P : PartialCol G k)
    (x : V) (α β : Fin k) (u v : V) :
    ((kempeSwap P x α β).col u v).isSome ↔ (P.col u v).isSome := by
  classical
  simp only [kempeSwap]
  split_ifs <;> simp

private lemma kempeSwap_eq_of_not_reach {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) (α β : Fin k) {u : V}
    (hu : ¬ (kempeGraph P α β).Reachable x u) (v : V) :
    (kempeSwap P x α β).col u v = P.col u v := by
  classical
  simp [kempeSwap, hu]

private lemma kempeSwap_col_of_reach {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) (α β : Fin k) {u : V}
    (hu : (kempeGraph P α β).Reachable x u) (v : V) :
    (kempeSwap P x α β).col u v =
      (P.col u v).map (fun c => if c = α then β else if c = β then α else c) := by
  classical
  simp [kempeSwap, hu]

private lemma kempeSwap_col_of_ne {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) (α β : Fin k) {c : Fin k} (hc1 : c ≠ α) (hc2 : c ≠ β)
    (u v : V) :
    (kempeSwap P x α β).col u v = some c ↔ P.col u v = some c := by
  classical
  simp only [kempeSwap]
  split_ifs with hu
  · cases h : P.col u v with
    | none => simp
    | some d =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases h1 : d = α <;> by_cases h2 : d = β <;> simp_all [eq_comm]
  · rfl

private lemma kempeSwap_free_of_reach_α {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) {α β : Fin k} (hab : α ≠ β) {u : V}
    (hu : (kempeGraph P α β).Reachable x u) (hf : P.free u α) :
    (kempeSwap P x α β).free u β := by
  intro w hw
  rw [kempeSwap_col_of_reach P x α β hu w] at hw
  cases h : P.col u w with
  | none => simp [h] at hw
  | some d =>
    simp only [h, Option.map_some, Option.some.injEq] at hw
    by_cases h1 : d = α
    · subst h1; exact hf w h
    · by_cases h2 : d = β
      · subst h2; simp [h1] at hw; exact hab hw
      · simp [h1, h2] at hw

private lemma kempeSwap_free_of_reach_β {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) {α β : Fin k} (hab : α ≠ β) {u : V}
    (hu : (kempeGraph P α β).Reachable x u) (hf : P.free u β) :
    (kempeSwap P x α β).free u α := by
  intro w hw
  rw [kempeSwap_col_of_reach P x α β hu w] at hw
  cases h : P.col u w with
  | none => simp [h] at hw
  | some d =>
    simp only [h, Option.map_some, Option.some.injEq] at hw
    by_cases h1 : d = α
    · subst h1; simp at hw; exact hab hw.symm
    · by_cases h2 : d = β
      · subst h2; exact hf w h
      · simp [h1, h2] at hw

private lemma kempeSwap_free_of_ne {V : Type} {G : SimpleGraph V} {k : ℕ}
    (P : PartialCol G k) (x : V) {α β c : Fin k} (hc1 : c ≠ α) (hc2 : c ≠ β) {u : V}
    (hf : P.free u c) : (kempeSwap P x α β).free u c := by
  intro w hw
  rw [kempeSwap_col_of_ne P x α β hc1 hc2] at hw
  exact hf w hw

private structure IsFan {V : Type} {G : SimpleGraph V} {k : ℕ} (P : PartialCol G k)
    (x y₀ : V) (F : List V) : Prop where
  ne_nil : F ≠ []
  nodup : F.Nodup
  head_eq : F.head ne_nil = y₀
  adj : ∀ y ∈ F, G.Adj x y
  uncolored : P.col x y₀ = none
  step : ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ c : Fin k, P.col x F[i + 1] = some c ∧ P.free F[i] c

private lemma shiftFan_aux {V : Type} {G : SimpleGraph V} {k : ℕ} {x y₀ : V} :
    ∀ (n : ℕ) (P : PartialCol G k) (F : List V) (hF : IsFan P x y₀ F),
      F.length = n → ∀ c : Fin k, P.free x c → P.free (F.getLast hF.ne_nil) c →
      ∃ P' : PartialCol G k,
        (∀ u v, (P.col u v).isSome → (P'.col u v).isSome) ∧ (P'.col x y₀).isSome := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ F hF hlen
    exact absurd (List.length_eq_zero_iff.mp hlen) hF.ne_nil
  | succ m ih =>
    intro P F hF hlen c hfx hflast
    cases m with
    | zero =>
      have hlast_eq : F.getLast hF.ne_nil = y₀ := by
        cases F with
        | nil => exact absurd rfl hF.ne_nil
        | cons a t =>
          cases t with
          | nil =>
            have hh := hF.head_eq
            simp at hh ⊢
            exact hh
          | cons b t' => simp at hlen
      rw [hlast_eq] at hflast
      have hadj : G.Adj x y₀ := hF.adj y₀ (by rw [← hF.head_eq]; exact List.head_mem hF.ne_nil)
      have hne : x ≠ y₀ := G.ne_of_adj hadj
      let P' : PartialCol G k :=
        { col := fun u v =>
            if (u = x ∧ v = y₀) ∨ (u = y₀ ∧ v = x) then some c else P.col u v
          symm := fun u v => by
            by_cases h1 : (u = x ∧ v = y₀) ∨ (u = y₀ ∧ v = x)
            · have h2 : (v = x ∧ u = y₀) ∨ (v = y₀ ∧ u = x) := by tauto
              simp [h1, h2]
            · have h2 : ¬ ((v = x ∧ u = y₀) ∨ (v = y₀ ∧ u = x)) := by tauto
              simp [h1, h2, P.symm u v]
          support := fun u v hs => by
            split_ifs at hs with h
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj
              · exact hadj.symm
            · exact P.support u v hs
          proper := fun u v₁ v₂ d h1 h2 => by
            by_cases h1' : (u = x ∧ v₁ = y₀) ∨ (u = y₀ ∧ v₁ = x)
            · by_cases h2' : (u = x ∧ v₂ = y₀) ∨ (u = y₀ ∧ v₂ = x)
              · rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h2' with ⟨hux, hv⟩ | ⟨huy, hv⟩
                · exact hv.symm
                · exact absurd huy hne
                · exact absurd hux hne.symm
                · exact hv.symm
              · simp only [h1', ↓reduceIte] at h1
                simp only [h2', ↓reduceIte] at h2
                have hd : c = d := Option.some.inj h1
                subst hd
                rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd h2 (hfx v₂)
                · exact absurd h2 (hflast v₂)
            · by_cases h2' : (u = x ∧ v₂ = y₀) ∨ (u = y₀ ∧ v₂ = x)
              · simp only [h1', ↓reduceIte] at h1
                simp only [h2', ↓reduceIte] at h2
                have hd : c = d := Option.some.inj h2
                subst hd
                rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd h1 (hfx v₁)
                · exact absurd h1 (hflast v₁)
              · simp only [h1', ↓reduceIte] at h1
                simp only [h2', ↓reduceIte] at h2
                exact P.proper u v₁ v₂ d h1 h2 }
      refine ⟨P', ?_, ?_⟩
      · intro u v hs
        dsimp [P']
        split_ifs
        · simp
        · exact hs
      · dsimp [P']
        simp
    | succ m' =>
      let z := F.getLast hF.ne_nil
      have hidx_last : m' + 1 < F.length := by omega
      obtain ⟨d, hcol_z, hfree_prev⟩ := hF.step m' (by omega)
      have hz_eq : F[m' + 1] = z := by
        simp only [z, List.getLast_eq_getElem]
        congr 1
        omega
      rw [hz_eq] at hcol_z
      have hadj_z : G.Adj x z := hF.adj z (List.getLast_mem hF.ne_nil)
      have hne_xz : x ≠ z := G.ne_of_adj hadj_z
      let P1 : PartialCol G k :=
        { col := fun u v =>
            if (u = x ∧ v = z) ∨ (u = z ∧ v = x) then some c else P.col u v
          symm := fun u v => by
            by_cases h1 : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
            · have h2 : (v = x ∧ u = z) ∨ (v = z ∧ u = x) := by tauto
              simp [h1, h2]
            · have h2 : ¬ ((v = x ∧ u = z) ∨ (v = z ∧ u = x)) := by tauto
              simp [h1, h2, P.symm u v]
          support := fun u v hs => by
            split_ifs at hs with h
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj_z
              · exact hadj_z.symm
            · exact P.support u v hs
          proper := fun u v₁ v₂ e h1 h2 => by
            by_cases h1' : (u = x ∧ v₁ = z) ∨ (u = z ∧ v₁ = x)
            · by_cases h2' : (u = x ∧ v₂ = z) ∨ (u = z ∧ v₂ = x)
              · rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h2' with ⟨hux, hv⟩ | ⟨huz, hv⟩
                · exact hv.symm
                · exact absurd huz hne_xz
                · exact absurd hux hne_xz.symm
                · exact hv.symm
              · simp only [h1', ↓reduceIte] at h1
                simp only [h2', ↓reduceIte] at h2
                have he : c = e := Option.some.inj h1
                subst he
                rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd h2 (hfx v₂)
                · exact absurd h2 (hflast v₂)
            · by_cases h2' : (u = x ∧ v₂ = z) ∨ (u = z ∧ v₂ = x)
              · simp only [h1', ↓reduceIte] at h1
                simp only [h2', ↓reduceIte] at h2
                have he : c = e := Option.some.inj h2
                subst he
                rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd h1 (hfx v₁)
                · exact absurd h1 (hflast v₁)
              · simp only [h1', ↓reduceIte] at h1
                simp only [h2', ↓reduceIte] at h2
                exact P.proper u v₁ v₂ e h1 h2 }
      have hcd : c ≠ d := fun h => hfx z (h ▸ hcol_z)
      have hP1_isSome : ∀ u v, (P.col u v).isSome → (P1.col u v).isSome := by
        intro u v hs
        dsimp [P1]
        split_ifs
        · simp
        · exact hs
      have hP1_free_x : P1.free x d := by
        intro w hw
        dsimp [P1] at hw
        split_ifs at hw with h
        · exact hcd (Option.some.inj hw)
        · have hwz : w = z := P.proper x w z d hw hcol_z
          exact h (Or.inl ⟨rfl, hwz⟩)
      let F' := F.dropLast
      have hF'_len : F'.length = m' + 1 := by
        simp [F', hlen]
      have hF'_ne : F' ≠ [] := by
        intro h
        rw [h] at hF'_len
        simp at hF'_len
      have hF'_get : ∀ (i : ℕ) (hi : i < F'.length), F'[i] = F[i]'(by omega) := by
        intro i hi
        exact List.getElem_dropLast hi
      have hF'_sub : ∀ y ∈ F', y ∈ F := fun y hy => List.dropLast_subset F hy
      have hz_notin : z ∉ F' := by
        intro hzmem
        obtain ⟨i, hi, higet⟩ := List.getElem_of_mem hzmem
        rw [hF'_get i hi] at higet
        rw [← hz_eq] at higet
        have := (List.Nodup.getElem_inj_iff hF.nodup).mp higet
        omega
      have hF'_fan : IsFan P1 x y₀ F' := by
        refine
          { ne_nil := hF'_ne
            nodup := hF.nodup.sublist (List.dropLast_sublist F)
            head_eq := ?_
            adj := fun y hy => hF.adj y (hF'_sub y hy)
            uncolored := ?_
            step := ?_ }
        · rw [List.head_eq_getElem_zero hF'_ne, hF'_get 0 (by omega),
              ← List.head_eq_getElem_zero hF.ne_nil, hF.head_eq]
        · have hy0_ne_z : y₀ ≠ z := by
            intro h
            have hy0_mem : y₀ ∈ F' := by
              rw [← hF.head_eq]
              have : F'[0]'(by omega) = F[0]'(by omega) := hF'_get 0 (by omega)
              rw [List.head_eq_getElem_zero hF.ne_nil, ← this]
              exact List.getElem_mem _
            exact hz_notin (h ▸ hy0_mem)
          dsimp [P1]
          simp only [hne_xz, hy0_ne_z, and_false, false_and, or_self, ↓reduceIte, hF.uncolored]
        · intro i hi
          obtain ⟨e, he_col, he_free⟩ := hF.step i (by omega)
          refine ⟨e, ?_, ?_⟩
          · rw [hF'_get (i + 1) hi]
            have hne_z : F[i + 1]'(by omega) ≠ z := by
              intro h
              rw [← hz_eq] at h
              have := (List.Nodup.getElem_inj_iff hF.nodup).mp h
              omega
            dsimp [P1]
            simp only [hne_xz, hne_z, and_false, false_and, or_self, ↓reduceIte]
            exact he_col
          · rw [hF'_get i (by omega)]
            have hne_z : F[i]'(by omega) ≠ z := by
              intro h
              rw [← hz_eq] at h
              have := (List.Nodup.getElem_inj_iff hF.nodup).mp h
              omega
            have hne_x : F[i]'(by omega) ≠ x := (G.ne_of_adj (hF.adj _ (List.getElem_mem _))).symm
            intro w hw
            dsimp [P1] at hw
            have hcond : ¬ ((F[i]'(by omega) = x ∧ w = z) ∨ (F[i]'(by omega) = z ∧ w = x)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact hne_x h
              · exact hne_z h
            simp only [hcond, ↓reduceIte] at hw
            exact he_free w hw
      have hP1_free_last : P1.free (F'.getLast hF'_ne) d := by
        have hlast' : F'.getLast hF'_ne = F[m']'(by omega) := by
          rw [List.getLast_eq_getElem, hF'_get (F'.length - 1) (by omega)]
          congr 1
          omega
        rw [hlast']
        have hne_z : F[m']'(by omega) ≠ z := by
          intro h
          rw [← hz_eq] at h
          have := (List.Nodup.getElem_inj_iff hF.nodup).mp h
          omega
        have hne_x : F[m']'(by omega) ≠ x := (G.ne_of_adj (hF.adj _ (List.getElem_mem _))).symm
        intro w hw
        dsimp [P1] at hw
        have hcond : ¬ ((F[m']'(by omega) = x ∧ w = z) ∨ (F[m']'(by omega) = z ∧ w = x)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hne_x h
          · exact hne_z h
        simp only [hcond, ↓reduceIte] at hw
        exact hfree_prev w hw
      obtain ⟨P', hP'_sub, hP'_y0⟩ := ih P1 F' hF'_fan hF'_len d hP1_free_x hP1_free_last
      exact ⟨P', fun u v hs => hP'_sub u v (hP1_isSome u v hs), hP'_y0⟩

private lemma shiftFan {V : Type} {G : SimpleGraph V} {k : ℕ} (P : PartialCol G k)
    {x y₀ : V} {F : List V} (hF : IsFan P x y₀ F)
    {c : Fin k} (hfx : P.free x c) (hflast : P.free (F.getLast hF.ne_nil) c) :
    ∃ P' : PartialCol G k,
      (∀ u v, (P.col u v).isSome → (P'.col u v).isSome) ∧ (P'.col x y₀).isSome :=
  shiftFan_aux F.length P F hF rfl c hfx hflast

private lemma extend_from_fan {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree < k) (P : PartialCol G k) {x y₀ : V} :
    ∀ (rem : ℕ) (F : List V), IsFan P x y₀ F → Fintype.card V - F.length ≤ rem →
      ∃ P' : PartialCol G k,
        (∀ u v, (P.col u v).isSome → (P'.col u v).isSome) ∧ (P'.col x y₀).isSome := by
  intro rem
  induction rem with
  | zero =>
    intro F hF hrem
    have hx_notin : x ∉ F := fun hx => G.loopless.irrefl x (hF.adj x hx)
    have hcard : F.length < Fintype.card V := by
      have hsub : F.toFinset ⊂ (Finset.univ : Finset V) := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨x, Finset.mem_univ x, by simp [hx_notin]⟩
      have hlt := Finset.card_lt_card hsub
      rw [List.toFinset_card_of_nodup hF.nodup, Finset.card_univ] at hlt
      exact hlt
    omega
  | succ rem ih =>
    intro F hF hrem
    let y_r := F.getLast hF.ne_nil
    obtain ⟨β, hβ_free⟩ := P.exists_free hk y_r
    by_cases hβx : P.free x β
    · exact shiftFan P hF hβx hβ_free
    · unfold PartialCol.free at hβx
      push Not at hβx
      obtain ⟨w, hw_col⟩ := hβx
      by_cases hw_mem : w ∈ F
      · obtain ⟨j, hj, hjget⟩ := List.getElem_of_mem hw_mem
        have hjpos : 0 < j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          subst hj0
          have hw_y0 : w = y₀ := by
            rw [← hjget, ← List.head_eq_getElem_zero hF.ne_nil, hF.head_eq]
          rw [hw_y0, hF.uncolored] at hw_col
          simp at hw_col
        obtain ⟨α, hα_free⟩ := P.exists_free hk x
        have hαβ : α ≠ β := fun h => hα_free w (h ▸ hw_col)
        have hj1_lt : j - 1 < F.length := by omega
        obtain ⟨c_prev, hc_prev_col, hc_prev_free⟩ := hF.step (j - 1) (by omega)
        have hj_idx : j - 1 + 1 = j := by omega
        have hc_prev_eq : c_prev = β := by
          have : F[j - 1 + 1]'(by omega) = w := by simp only [hj_idx]; exact hjget
          rw [this, hw_col] at hc_prev_col
          exact (Option.some.inj hc_prev_col).symm
        rw [hc_prev_eq] at hc_prev_free
        let P' := kempeSwap P x α β
        have hP'_sub : ∀ u v, (P.col u v).isSome → (P'.col u v).isSome :=
          fun u v hs => (kempeSwap_isSome P x α β u v).mpr hs
        have hP'_free_x : P'.free x β :=
          kempeSwap_free_of_reach_α P x hαβ (SimpleGraph.Reachable.refl x) hα_free
        by_cases hr_prev : (kempeGraph P α β).Reachable x (F[j - 1]'hj1_lt)
        · have hj1_ne_last : F[j - 1]'hj1_lt ≠ y_r := by
            intro heq
            simp only [y_r, List.getLast_eq_getElem] at heq
            have := (List.Nodup.getElem_inj_iff hF.nodup).mp heq
            omega
          have hne_prev_x : F[j - 1]'hj1_lt ≠ x :=
            (G.ne_of_adj (hF.adj _ (List.getElem_mem _))).symm
          have hne_last_x : y_r ≠ x :=
            (G.ne_of_adj (hF.adj _ (List.getLast_mem hF.ne_nil))).symm
          have hnr_last : ¬ (kempeGraph P α β).Reachable x y_r := fun hr_last =>
            kempeGraph_at_most_two_endpoints P (Or.inl hα_free) (Or.inr hc_prev_free)
              (Or.inr hβ_free) hne_prev_x hne_last_x hj1_ne_last hr_prev hr_last
          have hF_P' : IsFan P' x y₀ F := by
            refine
              { ne_nil := hF.ne_nil
                nodup := hF.nodup
                head_eq := hF.head_eq
                adj := hF.adj
                uncolored := ?_
                step := ?_ }
            · rw [kempeSwap_col_of_reach P x α β (SimpleGraph.Reachable.refl x) y₀, hF.uncolored]
              rfl
            · intro i hi
              by_cases hij : i = j - 1
              · subst hij
                refine ⟨α, ?_, ?_⟩
                · rw [kempeSwap_col_of_reach P x α β (SimpleGraph.Reachable.refl x)]
                  have : F[j - 1 + 1]'hi = w := by simp only [hj_idx]; exact hjget
                  rw [this, hw_col]
                  simp [hαβ.symm]
                · exact kempeSwap_free_of_reach_β P x hαβ hr_prev hc_prev_free
              · obtain ⟨e, he_col, he_free⟩ := hF.step i hi
                have heα : e ≠ α := fun h => hα_free F[i + 1] (h ▸ he_col)
                have heβ : e ≠ β := by
                  intro h
                  have he_col' : P.col x F[i + 1] = some β := h ▸ he_col
                  have heq_w : F[i + 1] = w := P.proper x F[i + 1] w β he_col' hw_col
                  rw [← hjget] at heq_w
                  have := (List.Nodup.getElem_inj_iff hF.nodup).mp heq_w
                  omega
                refine ⟨e, ?_, ?_⟩
                · exact (kempeSwap_col_of_ne P x α β heα heβ _ _).mpr he_col
                · exact kempeSwap_free_of_ne P x heα heβ he_free
          have hP'_free_last : P'.free (F.getLast hF_P'.ne_nil) β := by
            intro z hz
            rw [kempeSwap_eq_of_not_reach P x α β hnr_last z] at hz
            exact hβ_free z hz
          obtain ⟨P'', hP''_sub, hP''_y0⟩ := shiftFan P' hF_P' hP'_free_x hP'_free_last
          exact ⟨P'', fun u v hs => hP''_sub u v (hP'_sub u v hs), hP''_y0⟩
        · let F_pre := F.take j
          have hpre_len : F_pre.length = j := by
            simp [F_pre, Nat.min_eq_left (Nat.le_of_lt hj)]
          have hpre_ne : F_pre ≠ [] := by
            intro h; rw [h] at hpre_len; simp at hpre_len; omega
          have hpre_get : ∀ (i : ℕ) (hi : i < F_pre.length), F_pre[i] = F[i]'(by omega) :=
            fun i hi => List.getElem_take
          have hF_pre : IsFan P' x y₀ F_pre := by
            refine
              { ne_nil := hpre_ne
                nodup := hF.nodup.sublist (List.take_sublist j F)
                head_eq := ?_
                adj := fun y hy => hF.adj y (List.take_subset j F hy)
                uncolored := ?_
                step := ?_ }
            · rw [List.head_eq_getElem_zero hpre_ne, hpre_get 0 (by omega),
                  ← List.head_eq_getElem_zero hF.ne_nil, hF.head_eq]
            · rw [kempeSwap_col_of_reach P x α β (SimpleGraph.Reachable.refl x) y₀, hF.uncolored]
              rfl
            · intro i hi
              obtain ⟨e, he_col, he_free⟩ := hF.step i (by omega)
              have heα : e ≠ α := fun h => hα_free F[i + 1] (h ▸ he_col)
              have heβ : e ≠ β := by
                intro h
                have he_col' : P.col x (F[i + 1]'(by omega)) = some β := h ▸ he_col
                have heq_w : F[i + 1]'(by omega) = w := P.proper x _ w β he_col' hw_col
                rw [← hjget] at heq_w
                have := (List.Nodup.getElem_inj_iff hF.nodup).mp heq_w
                omega
              refine ⟨e, ?_, ?_⟩
              · rw [hpre_get (i + 1) hi]
                exact (kempeSwap_col_of_ne P x α β heα heβ _ _).mpr he_col
              · rw [hpre_get i (by omega)]
                exact kempeSwap_free_of_ne P x heα heβ he_free
          have hP'_free_last : P'.free (F_pre.getLast hF_pre.ne_nil) β := by
            have hlast_eq : F_pre.getLast hF_pre.ne_nil = F[j - 1]'hj1_lt := by
              rw [List.getLast_eq_getElem, hpre_get (F_pre.length - 1) (by omega)]
              congr 1
              omega
            rw [hlast_eq]
            intro z hz
            rw [kempeSwap_eq_of_not_reach P x α β hr_prev z] at hz
            exact hc_prev_free z hz
          obtain ⟨P'', hP''_sub, hP''_y0⟩ := shiftFan P' hF_pre hP'_free_x hP'_free_last
          exact ⟨P'', fun u v hs => hP''_sub u v (hP'_sub u v hs), hP''_y0⟩
      · let F2 := F ++ [w]
        have hF2 : IsFan P x y₀ F2 := by
          refine
            { ne_nil := by simp [F2]
              nodup := List.nodup_append.mpr ⟨hF.nodup, List.nodup_singleton w,
                fun a ha b hb => by simp at hb; subst hb; exact fun h => hw_mem (h ▸ ha)⟩
              head_eq := by
                have hF_pos : 0 < F.length := List.length_pos_iff.mpr hF.ne_nil
                rw [List.head_eq_getElem_zero]
                dsimp [F2]
                rw [List.getElem_append_left hF_pos, ← List.head_eq_getElem_zero hF.ne_nil,
                    hF.head_eq]
              adj := fun y hy => by
                simp only [F2, List.mem_append, List.mem_singleton] at hy
                rcases hy with hy | rfl
                · exact hF.adj y hy
                · exact P.support x y (by simp [hw_col])
              uncolored := hF.uncolored
              step := fun i hi => by
                have hi' : i + 1 < F.length + 1 := by simpa [F2] using hi
                by_cases hilt : i + 1 < F.length
                · obtain ⟨e, he_col, he_free⟩ := hF.step i hilt
                  refine ⟨e, ?_, ?_⟩
                  · dsimp [F2]; rw [List.getElem_append_left hilt]; exact he_col
                  · dsimp [F2]; rw [List.getElem_append_left (by omega)]; exact he_free
                · have hieq : i = F.length - 1 := by omega
                  refine ⟨β, ?_, ?_⟩
                  · have h1 : i + 1 = F.length := by omega
                    dsimp [F2]
                    rw [List.getElem_append_right (by omega)]
                    have hsub : i + 1 - F.length = 0 := by omega
                    simp only [hsub, List.getElem_singleton]
                    exact hw_col
                  · have h2 : i < F.length := by omega
                    dsimp [F2]
                    rw [List.getElem_append_left h2]
                    have : F[i]'h2 = y_r := by
                      simp only [y_r, List.getLast_eq_getElem, hieq]
                    rw [this]
                    exact hβ_free }
        have hrem2 : Fintype.card V - F2.length ≤ rem := by
          simp only [F2, List.length_append, List.length_singleton]
          omega
        exact ih F2 hF2 hrem2

private lemma vizing_partial_extend {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialCol G (G.maxDegree + 1)) {x y : V}
    (hadj : G.Adj x y) (hnone : P.col x y = none) :
    ∃ P' : PartialCol G (G.maxDegree + 1),
      (∀ u v, (P.col u v).isSome → (P'.col u v).isSome) ∧ (P'.col x y).isSome := by
  have hF : IsFan P x y [y] :=
    { ne_nil := by simp
      nodup := List.nodup_singleton y
      head_eq := rfl
      adj := fun z hz => by simp at hz; subst hz; exact hadj
      uncolored := hnone
      step := fun i hi => by simp at hi }
  exact extend_from_fan (Nat.lt_succ_self G.maxDegree) P (Fintype.card V) [y] hF (by simp)

private lemma vizing_exists_total {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    ∃ P : PartialCol G (G.maxDegree + 1), ∀ u v, G.Adj u v → (P.col u v).isSome := by
  classical
  let countUncolored (P : PartialCol G (G.maxDegree + 1)) : ℕ :=
    (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ P.col p.1 p.2 = none).card
  suffices ∀ n (P : PartialCol G (G.maxDegree + 1)), countUncolored P ≤ n →
      ∃ P' : PartialCol G (G.maxDegree + 1), ∀ u v, G.Adj u v → (P'.col u v).isSome by
    let P0 : PartialCol G (G.maxDegree + 1) :=
      { col := fun _ _ => none
        symm := fun _ _ => rfl
        support := fun _ _ h => by simp at h
        proper := fun _ _ _ _ h => by simp at h }
    exact this (countUncolored P0) P0 le_rfl
  intro n
  induction n with
  | zero =>
    intro P h0
    refine ⟨P, fun u v hadj => ?_⟩
    by_contra hns
    have hnone : P.col u v = none := Option.not_isSome_iff_eq_none.mp hns
    have hmem : (u, v) ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ P.col p.1 p.2 = none) := by
      simp [hadj, hnone]
    have hpos : 0 < countUncolored P := Finset.card_pos.mpr ⟨(u, v), hmem⟩
    omega
  | succ n ih =>
    intro P hn
    by_cases hdone : countUncolored P = 0
    · exact ih P (by omega)
    · have hpos : 0 < countUncolored P := by omega
      obtain ⟨⟨x, y⟩, hmem⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨hadj, hnone⟩ := hmem
      obtain ⟨P', hsub, hxy⟩ := vizing_partial_extend P hadj hnone
      have hssub :
          (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ P'.col p.1 p.2 = none) ⊂
          (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ P.col p.1 p.2 = none) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(x, y), by simp [hadj, hnone], ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _ hEq
          rw [hEq] at hxy
          simp at hxy
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          by_contra hne
          have hs : (P.col p.1 p.2).isSome := Option.isSome_iff_ne_none.mpr hne
          have hs' := hsub p.1 p.2 hs
          rw [hp.2] at hs'
          simp at hs'
      have hlt : countUncolored P' < countUncolored P := Finset.card_lt_card hssub
      exact ih P' (by omega)

private lemma lineGraph_colorable_vizing {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lineGraph.Colorable (G.maxDegree + 1) := by
  obtain ⟨P, htot⟩ := vizing_exists_total (G := G)
  have hfn : ∀ e : G.edgeSet, ∃ c : Fin (G.maxDegree + 1),
      ∀ u v, (e : Sym2 V) = s(u, v) → P.col u v = some c := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hs : (P.col a b).isSome := htot a b he
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨c, fun u v huv => ?_⟩
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · rw [P.symm]; exact hc
  choose f hf using hfn
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro e₁ e₂ hadj heq
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
  have hc1 : P.col v w₁ = some (f ⟨e₁, he₁⟩) := hf ⟨e₁, he₁⟩ v w₁ hw₁
  have hc2 : P.col v w₂ = some (f ⟨e₂, he₂⟩) := hf ⟨e₂, he₂⟩ v w₂ hw₂
  rw [← heq] at hc2
  have hw : w₁ = w₂ := P.proper v w₁ w₂ (f ⟨e₁, he₁⟩) hc1 hc2
  subst hw
  exact hne (Subtype.ext (hw₁.trans hw₂.symm))

end Vizing

end OMA.P_wp_overfull_conjecture_R1_H2

theorem OMA.solution : OMA.R_wp_overfull_conjecture_R1.H2 := by
  intro V _ G _ _ hsub
  classical
  obtain ⟨S, hover, hmax⟩ := hsub
  unfold OMA.S_wp_overfull_conjecture.IsClassTwo
  apply le_antisymm
  · exact (OMA.P_wp_overfull_conjecture_R1_H2.lineGraph_colorable_vizing G).chromaticNumber_le
  · exact OMA.P_wp_overfull_conjecture_R1_H2.le_lineGraph_chromaticNumber G S hover hmax
