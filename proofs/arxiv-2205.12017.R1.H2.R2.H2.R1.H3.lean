import OMAReductions.R_arxiv_2205_12017_R1_H2_R2_H2_R1

namespace OMA.H3_Arxiv220512017

open OMA.S_arxiv_2205_12017

inductive Cert where
  | L : List Int → Cert
  | N : List Nat → List Cert → Cert

def popcnt (k m : Nat) : Nat :=
  (List.range k).countP (fun i => m.testBit i)

def isKnownPair (np m : Nat) : Bool :=
  (List.range np).any (fun r => m.testBit (2 * r) && m.testBit (2 * r + 1))

def isForbMask (k minSz np : Nat) (no3 : Bool) (m : Nat) : Bool :=
  let pc := popcnt k m
  (1 ≤ pc && pc < minSz) || (minSz == 2 && pc == 2 && !isKnownPair np m) ||
  (no3 && pc == 3 && !(minSz == 3 && m.testBit 0 && m.testBit 1 && m.testBit 2))

def linComb (k : Nat) (rows : List Nat) (cs : List Int) : List Int :=
  (List.range k).map fun i =>
    (cs.zip rows).foldl (fun acc p => if p.2.testBit i then acc + p.1 else acc) 0

def maskOfVal (v : List Int) (target : Int) : Nat :=
  (v.zipIdx).foldl (fun acc p => if p.1 == target then acc ||| (1 <<< p.2) else acc) 0

def isForbVec (k minSz np : Nat) (no3 : Bool) (v : List Int) : Bool :=
  let cPos := v.countP (· == 1)
  let cNeg := v.countP (· == -1)
  let cZero := v.countP (· == 0)
  if cPos + cNeg + cZero != k then false
  else if cPos + cNeg == 1 then true
  else if cPos == 1 && cNeg == 1 then true
  else if cNeg == 0 then isForbMask k minSz np no3 (maskOfVal v 1)
  else if cPos == 0 then isForbMask k minSz np no3 (maskOfVal v (-1))
  else false

def properIntervalsFromGo (k : Nat) (perm : List Nat) (i : Nat) :
    Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | rem + 1, j, cur, acc =>
    let m := cur ||| (1 <<< perm.getD j 0)
    let acc' := if i == 0 && j + 1 == k then acc else m :: acc
    properIntervalsFromGo k perm i rem (j + 1) m acc'

def properIntervalsFrom (k : Nat) (perm : List Nat) (i : Nat) : List Nat :=
  properIntervalsFromGo k perm i (k - i) i 0 []

def properIntervals (k : Nat) (perm : List Nat) : List Nat :=
  ((List.range k).map (properIntervalsFrom k perm)).flatten

def isPerm (k : Nat) (perm : List Nat) : Bool :=
  perm.length == k && (List.range k).all (fun i => perm.contains i)

mutual
  def checkCert (k minSz np : Nat) (no3 : Bool) (rows : List Nat) : Cert → Bool
    | .L cs => isForbVec k minSz np no3 (linComb k rows cs)
    | .N perm chs =>
      isPerm k perm &&
      checkChildren k minSz np no3 rows
        ((properIntervals k perm).filter (fun m => !isForbMask k minSz np no3 m)) chs

  def checkChildren (k minSz np : Nat) (no3 : Bool) (rows : List Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | m :: ms, ch :: chs =>
      checkCert k minSz np no3 (m :: rows) ch && checkChildren k minSz np no3 rows ms chs
    | _, _ => false
end

def maskSum {G : Type} [AddCommGroup G] {k : Nat} (a : Fin k → G) (m : Nat) : G :=
  ∑ i : Fin k, if m.testBit i.val then a i else 0

lemma my_zsmul_sum {G : Type} [AddCommGroup G] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → G) (c : Int) :
    c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
  induction s using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, zsmul_add, ih, Finset.sum_insert hx]

lemma foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), add_assoc]

lemma foldl_linComb_eq {k : Nat} (rows : List Nat) (cs : List Int) (i : Fin k) :
    (linComb k rows cs).getD i.val 0 =
      (cs.zip rows).foldl (fun acc p => acc + if p.2.testBit i.val then p.1 else 0) 0 := by
  have hi : i.val < k := i.isLt
  simp only [linComb, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  congr 1
  funext acc p
  split_ifs <;> simp

lemma linComb_sum_zero {G : Type} [AddCommGroup G] {k : Nat} (a : Fin k → G)
    (rows : List Nat) (cs : List Int) (hrows : ∀ r ∈ rows, maskSum a r = 0) :
    ∑ i : Fin k, ((linComb k rows cs).getD i.val 0) • a i = 0 := by
  have haux : ∀ (l : List (Int × Nat)), (∀ p ∈ l, maskSum a p.2 = 0) →
      ∑ i : Fin k, (l.foldl (fun acc p => acc + if p.2.testBit i.val then p.1 else 0) 0) • a i = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      have hp : maskSum a p.2 = 0 := hl p (by simp)
      have hps : ∀ q ∈ ps, maskSum a q.2 = 0 := fun q hq => hl q (by simp [hq])
      calc
        ∑ i : Fin k, ((p :: ps).foldl (fun acc q => acc + if q.2.testBit i.val then q.1 else 0) 0) • a i
            = ∑ i : Fin k, ((if p.2.testBit i.val then p.1 else 0) +
                ps.foldl (fun acc q => acc + if q.2.testBit i.val then q.1 else 0) 0) • a i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [List.foldl_cons, zero_add]
              rw [foldl_add_shift (fun q => if q.2.testBit i.val then q.1 else 0) ps]
        _ = (∑ i : Fin k, (if p.2.testBit i.val then p.1 else 0) • a i) +
            (∑ i : Fin k, (ps.foldl (fun acc q => acc + if q.2.testBit i.val then q.1 else 0) 0) • a i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => add_zsmul _ _ _
        _ = p.1 • maskSum a p.2 + 0 := by
              rw [ih hps]
              congr 1
              simp only [maskSum, my_zsmul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp [zsmul_zero]
        _ = 0 := by rw [hp, zsmul_zero, add_zero]
  have h1 : ∑ i : Fin k, ((linComb k rows cs).getD i.val 0) • a i =
      ∑ i : Fin k, ((cs.zip rows).foldl (fun acc p => acc + if p.2.testBit i.val then p.1 else 0) 0) • a i := by
    refine Finset.sum_congr rfl fun i _ => by rw [foldl_linComb_eq]
  rw [h1]
  exact haux (cs.zip rows) (fun p hp => hrows p.2 (List.of_mem_zip hp).2)

lemma countP_eq_card_filter {k : Nat} (v : List Int) (hv : v.length = k) (P : Int → Bool) :
    v.countP P = (Finset.univ.filter (fun i : Fin k => P (v.getD i.val 0) = true)).card := by
  have h1 : v = (List.finRange k).map (fun i : Fin k => v.getD i.val 0) := by
    apply List.ext_getElem
    · simp [hv]
    · intro n hn1 hn2
      simp [List.getD, List.getElem?_eq_getElem hn1]
  conv_lhs => rw [h1]
  rw [List.countP_map]
  have hnd : (List.finRange k).Nodup := List.nodup_finRange k
  rw [List.countP_eq_length_filter]
  have hsub : ((List.finRange k).filter (fun i : Fin k => P (v.getD i.val 0))).toFinset =
      Finset.univ.filter (fun i : Fin k => P (v.getD i.val 0) = true) := by
    ext i
    simp
  rw [← hsub, List.toFinset_card_of_nodup (hnd.filter _)]
  rfl

lemma testBit_one_shift (a b : Nat) : (1 <<< a).testBit b = (a == b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hab : a = b
  · subst hab; simp
  · have hbeq : (a == b) = false := beq_false_of_ne hab
    rw [hbeq]
    by_cases hge : b ≥ a
    · have hpos : b - a ≠ 0 := by omega
      have htb : (1 : Nat).testBit (b - a) = false := by
        cases h : (b - a) with
        | zero => omega
        | succ d => simp [Nat.testBit_succ]
      simp [hge, htb]
    · simp [hge]

lemma testBit_maskOfVal {k : Nat} (v : List Int) (hv : v.length = k) (target : Int) (i : Fin k) :
    (maskOfVal v target).testBit i.val = (v.getD i.val 0 == target) := by
  have haux : ∀ (l : List (Int × Nat)) (acc : Nat),
      (l.foldl (fun a p => if p.1 == target then a ||| (1 <<< p.2) else a) acc).testBit i.val =
        (acc.testBit i.val || l.any (fun p => p.1 == target && p.2 == i.val)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      by_cases hpt : p.1 == target
      · simp only [hpt, ite_true, Bool.true_and, Nat.testBit_or, testBit_one_shift, Bool.or_assoc]
      · simp [hpt]
  simp only [maskOfVal]
  rw [haux, Nat.zero_testBit, Bool.false_or]
  have hi : i.val < v.length := by omega
  cases h : (v.getD i.val 0 == target)
  · simp only [List.any_eq_false]
    intro p hp
    have hzi := List.mem_zipIdx hp
    simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and] at hzi
    rcases hzi with ⟨h1, h2⟩
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hpt heq
    have hvget : v.getD i.val 0 = p.1 := by
      rw [← heq]
      simp [List.getD, List.getElem?_eq_getElem h1, h2]
    rw [hvget, hpt] at h
    simp at h
  · rw [List.any_eq_true]
    refine ⟨(v[i.val]'hi, i.val), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨i.val, by simp [hi], by simp⟩
    · have hvget : v.getD i.val 0 = v[i.val]'hi := by
        simp [List.getD, List.getElem?_eq_getElem hi]
      rw [← hvget, h]
      simp

lemma forbVec_contradiction {G : Type} [AddCommGroup G] {k minSz np : Nat} {no3 : Bool}
    (a : Fin k → G) (hinj : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (hforb : ∀ m, isForbMask k minSz np no3 m = true → maskSum a m ≠ 0)
    (v : List Int) (hv : v.length = k)
    (hsum : ∑ i : Fin k, (v.getD i.val 0) • a i = 0)
    (hfv : isForbVec k minSz np no3 v = true) : False := by
  simp only [isForbVec] at hfv
  set cPos := v.countP (· == 1)
  set cNeg := v.countP (· == -1)
  set cZero := v.countP (· == 0)
  have htot : cPos + cNeg + cZero = k := by
    by_contra hne
    have hne' : (cPos + cNeg + cZero != k) = true := bne_iff_ne.mpr hne
    simp [hne'] at hfv
  have hall : ∀ i : Fin k, v.getD i.val 0 = 1 ∨ v.getD i.val 0 = -1 ∨ v.getD i.val 0 = 0 := by
    let S1 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == 1) = true)
    let S2 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == -1) = true)
    let S3 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == 0) = true)
    have h1 : cPos = S1.card := countP_eq_card_filter v hv (· == 1)
    have h2 : cNeg = S2.card := countP_eq_card_filter v hv (· == -1)
    have h3 : cZero = S3.card := countP_eq_card_filter v hv (· == 0)
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi1 hi2; omega
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro i hi12 hi3
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi12 hi3
      rcases hi12 with h | h <;> omega
    have hcard : (S1 ∪ S2 ∪ S3).card = (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, Finset.card_fin]
      omega
    have huniv : S1 ∪ S2 ∪ S3 = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro i
    have hi : i ∈ S1 ∪ S2 ∪ S3 := by rw [huniv]; exact Finset.mem_univ i
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi
    tauto
  have hne_tot : (cPos + cNeg + cZero != k) = false := by simp [htot]
  simp only [hne_tot, Bool.false_eq_true, ↓reduceIte] at hfv
  by_cases h1 : cPos + cNeg = 1
  · let S1 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == 1) = true)
    let S2 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == -1) = true)
    have hc1 : cPos = S1.card := countP_eq_card_filter v hv (· == 1)
    have hc2 : cNeg = S2.card := countP_eq_card_filter v hv (· == -1)
    rcases (by omega : S1.card = 1 ∧ S2.card = 0 ∨ S1.card = 0 ∧ S2.card = 1) with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hs1
      have hsum' : ∑ i : Fin k, (v.getD i.val 0) • a i = a i0 := by
        rw [Finset.sum_eq_single i0]
        · have : i0 ∈ S1 := by rw [hi0]; simp
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at this
          rw [this, one_zsmul]
        · intro j _ hj
          have hj1 : j ∉ S1 := by rw [hi0]; simp [hj]
          have hj2 : j ∉ S2 := by rw [Finset.card_eq_zero.mp hs2]; simp
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hj1 hj2
          rcases hall j with h | h | h
          · exact absurd h hj1
          · exact absurd h hj2
          · rw [h, zero_zsmul]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum'] at hsum
      exact ha0 i0 hsum
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hs2
      have hsum' : ∑ i : Fin k, (v.getD i.val 0) • a i = -a i0 := by
        rw [Finset.sum_eq_single i0]
        · have : i0 ∈ S2 := by rw [hi0]; simp
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at this
          rw [this, neg_one_zsmul]
        · intro j _ hj
          have hj1 : j ∉ S1 := by rw [Finset.card_eq_zero.mp hs1]; simp
          have hj2 : j ∉ S2 := by rw [hi0]; simp [hj]
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hj1 hj2
          rcases hall j with h | h | h
          · exact absurd h hj1
          · exact absurd h hj2
          · rw [h, zero_zsmul]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum', neg_eq_zero] at hsum
      exact ha0 i0 hsum
  · simp only [beq_iff_eq, h1, ↓reduceIte] at hfv
    by_cases h2 : cPos = 1 ∧ cNeg = 1
    · let S1 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == 1) = true)
      let S2 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == -1) = true)
      have hc1 : S1.card = 1 := by rw [← countP_eq_card_filter v hv (· == 1)]; exact h2.1
      have hc2 : S2.card = 1 := by rw [← countP_eq_card_filter v hv (· == -1)]; exact h2.2
      obtain ⟨i1, hi1⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨i2, hi2⟩ := Finset.card_eq_one.mp hc2
      have hv1 : v.getD i1.val 0 = 1 := by
        have : i1 ∈ S1 := by rw [hi1]; simp
        simpa [S1] using this
      have hv2 : v.getD i2.val 0 = -1 := by
        have : i2 ∈ S2 := by rw [hi2]; simp
        simpa [S2] using this
      have hne : i1 ≠ i2 := by intro heq; rw [heq] at hv1; omega
      have hsum' : ∑ i : Fin k, (v.getD i.val 0) • a i = a i1 + (-a i2) := by
        have hsub : ({i1, i2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne, hv1, hv2, one_zsmul, neg_one_zsmul]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hj1 : j ∉ S1 := by rw [hi1]; simp [hj.1]
          have hj2 : j ∉ S2 := by rw [hi2]; simp [hj.2]
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hj1 hj2
          rcases hall j with h | h | h
          · exact absurd h hj1
          · exact absurd h hj2
          · rw [h, zero_zsmul]
      rw [hsum'] at hsum
      have heq : a i1 = a i2 := by
        have := add_eq_zero_iff_eq_neg.mp hsum
        simpa using this
      exact hne (hinj heq)
    · have h2b : (cPos == 1 && cNeg == 1) = false := by
        simp [beq_iff_eq]; tauto
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at hfv
      by_cases hneg0 : cNeg = 0
      · simp only [hneg0, ↓reduceIte] at hfv
        have hnoNeg : ∀ i : Fin k, v.getD i.val 0 ≠ -1 := by
          let S2 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == -1) = true)
          have hc2 : S2.card = 0 := by rw [← countP_eq_card_filter v hv (· == -1)]; exact hneg0
          intro i hi
          have : i ∈ S2 := by simp [S2]; exact hi
          rw [Finset.card_eq_zero.mp hc2] at this
          exact Finset.notMem_empty i this
        have hms : maskSum a (maskOfVal v 1) = ∑ i : Fin k, (v.getD i.val 0) • a i := by
          simp only [maskSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [testBit_maskOfVal v hv 1 i]
          rcases hall i with h | h | h
          · rw [h]; simp
          · exact absurd h (hnoNeg i)
          · rw [h]; simp
        exact hforb (maskOfVal v 1) hfv (hms.trans hsum)
      · simp only [hneg0, ↓reduceIte] at hfv
        by_cases hpos0 : cPos = 0
        · simp only [hpos0, ↓reduceIte] at hfv
          have hnoPos : ∀ i : Fin k, v.getD i.val 0 ≠ 1 := by
            let S1 := Finset.univ.filter (fun i : Fin k => (v.getD i.val 0 == 1) = true)
            have hc1 : S1.card = 0 := by rw [← countP_eq_card_filter v hv (· == 1)]; exact hpos0
            intro i hi
            have : i ∈ S1 := by simp [S1]; exact hi
            rw [Finset.card_eq_zero.mp hc1] at this
            exact Finset.notMem_empty i this
          have hms : -(maskSum a (maskOfVal v (-1))) = ∑ i : Fin k, (v.getD i.val 0) • a i := by
            simp only [maskSum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [testBit_maskOfVal v hv (-1) i]
            rcases hall i with h | h | h
            · exact absurd h (hnoPos i)
            · rw [h]; simp
            · rw [h]; simp
          have hz : maskSum a (maskOfVal v (-1)) = 0 := neg_eq_zero.mp (hms.trans hsum)
          exact hforb (maskOfVal v (-1)) hfv hz
        · simp [hpos0] at hfv

lemma perm_properties {k : Nat} (perm : List Nat) (hp : isPerm k perm = true) :
    perm.length = k ∧ perm.Nodup ∧ (∀ x ∈ perm, x < k) ∧ (∀ x < k, x ∈ perm) := by
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_eq_mem, decide_eq_true_eq] at hp
  rcases hp with ⟨hlen, hall⟩
  have hsub : (List.range k).toFinset ⊆ perm.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_range] at hx
    exact hall x hx
  have hcard_le : k ≤ perm.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (List.nodup_range), List.length_range] at this
  have hcard_ge : perm.toFinset.card ≤ k := by
    calc perm.toFinset.card ≤ perm.length := List.toFinset_card_le perm
      _ = k := hlen
  have hcard_eq : perm.toFinset.card = perm.length := by omega
  have hnd : perm.Nodup := by
    have aux : ∀ (l : List Nat), l.toFinset.card = l.length → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hc
        by_cases hx : x ∈ xs
        · have : (x :: xs).toFinset = xs.toFinset := by
            ext y; simp only [List.mem_toFinset, List.mem_cons]
            exact ⟨fun h => h.elim (fun heq => heq ▸ hx) id, Or.inr⟩
          have hle := List.toFinset_card_le xs
          simp only [this, List.length_cons] at hc; omega
        · have hne : x ∉ xs.toFinset := by simpa using hx
          have : (x :: xs).toFinset.card = xs.toFinset.card + 1 := by
            rw [List.toFinset_cons, Finset.card_insert_of_notMem hne]
          simp only [List.length_cons] at hc
          exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩
    exact aux perm hcard_eq
  have heq_set : perm.toFinset = (List.range k).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range]; omega)).symm ▸ Finset.Subset.refl _
    · rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range]; omega
  refine ⟨hlen, hnd, ?_, hall⟩
  intro x hx
  have : x ∈ (List.range k).toFinset := by rw [← heq_set]; exact List.mem_toFinset.mpr hx
  rwa [List.mem_toFinset, List.mem_range] at this

lemma go_mem_acc {k : Nat} (perm : List Nat) (i : Nat) :
    ∀ (rem t cur : Nat) (acc : List Nat) (x : Nat),
      x ∈ acc → x ∈ properIntervalsFromGo k perm i rem t cur acc := by
  intro rem
  induction rem with
  | zero =>
    intro t cur acc x hx
    simp [properIntervalsFromGo, hx]
  | succ d ih =>
    intro t cur acc x hx
    simp only [properIntervalsFromGo]
    apply ih
    split_ifs
    · exact hx
    · exact List.mem_cons_of_mem _ hx

lemma take_succ_drop_eq {α : Type} (l : List α) (i t : Nat) (hit : i ≤ t) (ht : t < l.length) :
    (l.take (t + 1)).drop i = (l.take t).drop i ++ [l[t]'ht] := by
  rw [List.take_succ_eq_append_getElem ht, List.drop_append_of_le_length]
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
  exact hit

lemma properIntervals_spec {k : Nat} (perm : List Nat) (hlen : perm.length = k) (i j : Nat)
    (hij : i < j) (hjk : j ≤ k) (hprop : ¬(i = 0 ∧ j = k)) :
    ((perm.take j).drop i).foldl (fun acc x => acc ||| (1 <<< x)) 0 ∈ properIntervals k perm := by
  have hgo : ∀ (rem t : Nat), t + rem = k → i ≤ t → t < j → ∀ (cur : Nat) (acc : List Nat),
      cur = ((perm.take t).drop i).foldl (fun a x => a ||| (1 <<< x)) 0 →
      (((perm.take j).drop i).foldl (fun a x => a ||| (1 <<< x)) 0) ∈
        properIntervalsFromGo k perm i rem t cur acc := by
    intro rem
    induction rem with
    | zero => intro t hsum _ htj _ _ _; omega
    | succ d ih =>
      intro t hsum ht htj cur acc hcur
      simp only [properIntervalsFromGo]
      have hltp : t < perm.length := by omega
      have hget : perm.getD t 0 = perm[t]'hltp := by
        simp [List.getD, List.getElem?_eq_getElem hltp]
      have hstep : (cur ||| (1 <<< perm.getD t 0)) =
          ((perm.take (t + 1)).drop i).foldl (fun a x => a ||| (1 <<< x)) 0 := by
        rw [hcur, hget, take_succ_drop_eq perm i t ht hltp, List.foldl_append]
        simp
      by_cases hteq : t + 1 = j
      · have hcond : (i == 0 && t + 1 == k) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        apply go_mem_acc
        rw [← hteq, ← hstep]
        exact List.mem_cons_self
      · exact ih (t + 1) (by omega) (by omega) (by omega) _ _ hstep
  have hfrom : ((perm.take j).drop i).foldl (fun acc x => acc ||| (1 <<< x)) 0 ∈
      properIntervalsFrom k perm i := by
    exact hgo (k - i) i (by omega) le_rfl hij 0 [] (by simp)
  simp only [properIntervals, List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨properIntervalsFrom k perm i, ⟨i, by omega, rfl⟩, hfrom⟩

lemma foldl_or_testBit (l : List Nat) (init x : Nat) :
    (l.foldl (fun acc y => acc ||| (1 <<< y)) init).testBit x =
      (init.testBit x || l.any (fun y => y == x)) := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, testBit_one_shift, Bool.or_assoc]

lemma sublist_sum_eq_maskSum {G : Type} [AddCommGroup G] {k : Nat}
    (a : Fin k → G) (sub : List Nat) (hnd : sub.Nodup) (hlt : ∀ x ∈ sub, x < k) :
    (sub.map (fun x => if h : x < k then a ⟨x, h⟩ else 0)).sum =
      maskSum a (sub.foldl (fun acc x => acc ||| (1 <<< x)) 0) := by
  have h1 : (sub.map (fun x => if h : x < k then a ⟨x, h⟩ else 0)).sum =
      ∑ x ∈ sub.toFinset, if h : x < k then a ⟨x, h⟩ else 0 := by
    simpa using (List.sum_toFinset (fun x => if h : x < k then a ⟨x, h⟩ else 0) hnd).symm
  rw [h1]
  simp only [maskSum]
  have h2 : ∑ i : Fin k, (if (sub.foldl (fun acc x => acc ||| (1 <<< x)) 0).testBit i.val = true then a i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ∈ sub), a i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
    have hiff : (sub.any (fun y => y == i.val) = true) ↔ i.val ∈ sub := by
      simp [List.any_eq_true]
    by_cases hmem : i.val ∈ sub
    · simp [hmem, hiff.mpr hmem]
    · have hfalse : sub.any (fun y => y == i.val) = false := by
        cases h : sub.any (fun y => y == i.val)
        · rfl
        · exact absurd (hiff.mp h) hmem
      simp [hmem, hfalse]
  rw [h2]
  symm
  refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact List.mem_toFinset.mpr hi
  · intro i1 _ i2 _ heq
    exact Fin.ext heq
  · intro x hx
    rw [Finset.mem_coe, List.mem_toFinset] at hx
    refine ⟨⟨x, hlt x hx⟩, ?_, rfl⟩
    simp [hx]
  · intro i _
    simp [i.isLt]

lemma checkChildren_mem {k minSz np : Nat} {no3 : Bool} {rows : List Nat}
    {ms : List Nat} {chs : List Cert}
    (h : checkChildren k minSz np no3 rows ms chs = true)
    {m : Nat} (hm : m ∈ ms) :
    ∃ ch ∈ chs, checkCert k minSz np no3 (m :: rows) ch = true := by
  induction ms generalizing chs with
  | nil => simp at hm
  | cons x xs ih =>
    cases chs with
    | nil => simp [checkChildren] at h
    | cons c cs =>
      simp only [checkChildren, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hxs
      · exact ⟨c, List.mem_cons_self, h.1⟩
      · obtain ⟨ch, hch_mem, hch_ok⟩ := ih h.2 hxs
        exact ⟨ch, List.mem_cons_of_mem _ hch_mem, hch_ok⟩

lemma cert_sound {G : Type} [AddCommGroup G] [DecidableEq G]
    {k minSz np : Nat} {no3 : Bool}
    (a : Fin k → G) (hinj : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (hforb : ∀ m, isForbMask k minSz np no3 m = true → maskSum a m ≠ 0)
    (hnot : ¬ Sequenceable (Finset.univ.image a))
    (cert : Cert) (rows : List Nat) (hrows : ∀ r ∈ rows, maskSum a r = 0)
    (hchk : checkCert k minSz np no3 rows cert = true) : False := by
  match cert with
  | .L cs =>
    simp only [checkCert] at hchk
    have hvlen : (linComb k rows cs).length = k := by simp [linComb]
    have hsum := linComb_sum_zero a rows cs hrows
    exact forbVec_contradiction a hinj ha0 hforb (linComb k rows cs) hvlen hsum hchk
  | .N perm chs =>
    simp only [checkCert, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hp, hch⟩
    rcases perm_properties perm hp with ⟨hlen, hnd, hlt, hall⟩
    let f : Nat → G := fun x => if h : x < k then a ⟨x, h⟩ else 0
    let l : List G := perm.map f
    have hl_len : l.length = k := by simp [l, hlen]
    have hl_nd : l.Nodup := by
      refine hnd.map_on ?_
      intro x hx y hy hxy
      have hxk := hlt x hx
      have hyk := hlt y hy
      simp only [f, hxk, hyk, ↓reduceDIte] at hxy
      have := hinj hxy
      exact congrArg Fin.val this
    have hl_fin : l.toFinset = Finset.univ.image a := by
      ext g
      simp only [l, List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxk := hlt x hx
        exact ⟨⟨x, hxk⟩, by simp [f, hxk]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, hall i.val i.isLt, by simp [f, i.isLt]⟩
    have hbad : ∃ i j, i < j ∧ j ≤ k ∧ (l.take i).sum = (l.take j).sum ∧ ¬(i = 0 ∧ j = k) := by
      by_contra hgood
      push Not at hgood
      apply hnot
      exact ⟨l, hl_nd, hl_fin, fun i j hij hj heq => by rw [hl_len]; exact hgood i j hij (by omega) heq⟩
    rcases hbad with ⟨i, j, hij, hjk, heq, hprop⟩
    have htake : (l.take j).length = j := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have hsplit := List.take_append_drop i (l.take j)
    have hpre : (l.take j).take i = l.take i := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
    have happ : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
      have hs : (l.take i ++ (l.take j).drop i).sum = (l.take j).sum := by
        simpa [hpre] using congrArg List.sum hsplit
      simpa [List.sum_append] using hs.symm
    have hmid : ((l.take j).drop i).sum = 0 := by
      have hcancel : (l.take i).sum + ((l.take j).drop i).sum = (l.take i).sum + 0 := by
        rw [← happ, heq, add_zero]
      exact add_left_cancel hcancel
    let sub := (perm.take j).drop i
    have hsub_map : sub.map f = (l.take j).drop i := by
      simp [sub, l, List.map_drop, List.map_take]
    have hsub_nd : sub.Nodup := (hnd.take (i := j)).drop (i := i)
    have hsub_lt : ∀ x ∈ sub, x < k := fun x hx =>
      hlt x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
    let m := sub.foldl (fun acc x => acc ||| (1 <<< x)) 0
    have hm_zero : maskSum a m = 0 := by
      rw [← sublist_sum_eq_maskSum a sub hsub_nd hsub_lt, hsub_map, hmid]
    have hm_mem : m ∈ properIntervals k perm := properIntervals_spec perm hlen i j hij hjk hprop
    have hm_not_forb : isForbMask k minSz np no3 m = false := by
      cases hf : isForbMask k minSz np no3 m
      · rfl
      · exact absurd hm_zero (hforb m hf)
    have hm_filt : m ∈ (properIntervals k perm).filter (fun x => !isForbMask k minSz np no3 x) := by
      rw [List.mem_filter]
      exact ⟨hm_mem, by simp [hm_not_forb]⟩
    obtain ⟨ch, hch_mem, hch_ok⟩ := checkChildren_mem hch hm_filt
    refine cert_sound a hinj ha0 hforb hnot ch (m :: rows) ?_ hch_ok
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hro
    · exact hm_zero
    · exact hrows r hro

lemma popcnt_eq_card {k : Nat} (m : Nat) :
    popcnt k m = (Finset.univ.filter (fun i : Fin k => m.testBit i.val = true)).card := by
  simp only [popcnt, List.countP_eq_length_filter]
  have h1 : ((List.range k).filter (fun i => m.testBit i)).toFinset.card =
      ((List.range k).filter (fun i => m.testBit i)).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← h1]
  refine Finset.card_bij (fun x hx => ⟨x, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hx; exact hx.1⟩) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hx
    simp [hx.2]
  · intro x1 _ x2 _ heq
    exact congrArg Fin.val heq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.val, ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨i.isLt, hi⟩

lemma maskSum_eq_sum_image {G : Type} [AddCommGroup G] [DecidableEq G] {k : Nat}
    (a : Fin k → G) (hinj : Function.Injective a) (m : Nat) :
    maskSum a m = ∑ x ∈ (Finset.univ.filter (fun i : Fin k => m.testBit i.val = true)).image a, x := by
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  simp only [maskSum, Finset.sum_filter]

lemma inv_pair_partition {G : Type} [AddCommGroup G] [DecidableEq G]
    (P : Finset G) (hinv : ∀ x ∈ P, -x ∈ P ∧ -x ≠ x) :
    ∃ (p : Nat) (f : Fin (2 * p) → G),
      Function.Injective f ∧ Finset.univ.image f = P ∧
      ∀ (r : Fin p), f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩ = 0 := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hne : P.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hnx : -x ∈ P := (hinv x hx).1
      have hne_x : -x ≠ x := (hinv x hx).2
      let P' := (P.erase x).erase (-x)
      have hinv' : ∀ y ∈ P', -y ∈ P' ∧ -y ≠ y := by
        intro y hy
        simp only [P', Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy1, hy2, hyP⟩
        have hny := hinv y hyP
        refine ⟨⟨?_, ?_, hny.1⟩, hny.2⟩
        · intro heq; exact hy2 (neg_inj.mp heq)
        · intro heq; exact hy1 (by rw [← neg_neg y, heq])
      have hcard' : P'.card < n := by
        have h1 : (P.erase x).card = P.card - 1 := Finset.card_erase_of_mem hx
        have hnx' : -x ∈ P.erase x := Finset.mem_erase.mpr ⟨hne_x, hnx⟩
        have h2 : P'.card = (P.erase x).card - 1 := Finset.card_erase_of_mem hnx'
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨p', f', hf'_inj, hf'_img, hf'_sum⟩ := ih P'.card hcard' P' hinv' rfl
      refine ⟨p' + 1, fun i =>
        if h : i.val < 2 * p' then f' ⟨i.val, h⟩
        else if i.val = 2 * p' then x else -x, ?_, ?_, ?_⟩
      · intro i j hij
        have hmem_f' : ∀ (t : Fin (2 * p')), f' t ≠ x ∧ f' t ≠ -x := by
          intro t
          have ht : f' t ∈ P' := by rw [← hf'_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
          simp only [P', Finset.mem_erase] at ht
          exact ⟨ht.2.1, ht.1⟩
        by_cases hi : i.val < 2 * p' <;> by_cases hj : j.val < 2 * p'
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hval : (⟨i.val, hi⟩ : Fin (2 * p')).val = (⟨j.val, hj⟩ : Fin (2 * p')).val := congrArg Fin.val (hf'_inj hij)
          exact Fin.ext hval
        · simp only [hi, hj, ↓reduceDIte] at hij
          split_ifs at hij
          · exact absurd hij (hmem_f' ⟨i.val, hi⟩).1
          · exact absurd hij (hmem_f' ⟨i.val, hi⟩).2
        · simp only [hi, hj, ↓reduceDIte] at hij
          split_ifs at hij
          · exact absurd hij.symm (hmem_f' ⟨j.val, hj⟩).1
          · exact absurd hij.symm (hmem_f' ⟨j.val, hj⟩).2
        · simp only [hi, hj, ↓reduceDIte] at hij
          by_cases hi0 : i.val = 2 * p' <;> by_cases hj0 : j.val = 2 * p'
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            exact absurd hij.symm hne_x
          · simp only [hi0, hj0, ↓reduceIte] at hij
            exact absurd hij hne_x
          · exact Fin.ext (by omega)
      · ext g
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hi : i.val < 2 * p'
          · simp only [hi, ↓reduceDIte]
            have : f' ⟨i.val, hi⟩ ∈ P' := by rw [← hf'_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            simp only [P', Finset.mem_erase] at this
            exact this.2.2
          · simp only [hi, ↓reduceDIte]
            split_ifs
            · exact hx
            · exact hnx
        · intro hg
          by_cases hgx : g = x
          · subst hgx
            refine ⟨⟨2 * p', by omega⟩, ?_⟩
            simp
          · by_cases hgnx : g = -x
            · subst hgnx
              refine ⟨⟨2 * p' + 1, by omega⟩, ?_⟩
              simp
            · have hg' : g ∈ P' := by simp [P', hgx, hgnx, hg]
              rw [← hf'_img] at hg'
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hg'
              refine ⟨⟨t.val, by omega⟩, ?_⟩
              simp [t.isLt]
      · intro r
        by_cases hr : r.val < p'
        · have h1 : 2 * r.val < 2 * p' := by omega
          have h2 : 2 * r.val + 1 < 2 * p' := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hf'_sum ⟨r.val, hr⟩
        · have hreq : r.val = p' := by omega
          simp only [hreq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          have hne2 : ¬(2 * p' + 1 < 2 * p') := by omega
          have hne3 : 2 * p' + 1 ≠ 2 * p' := by omega
          simp [hne2]
    · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hPe
      refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, fun r => Fin.elim0 r⟩

lemma extend_inj {G : Type} [DecidableEq G] {k m : Nat} (A B : Finset G)
    (hBA : B ⊆ A) (hA : A.card = k) (hB : B.card = m)
    (f : Fin m → G) (hf_inj : Function.Injective f) (hf_img : Finset.univ.image f = B) :
    ∃ a : Fin k → G, Function.Injective a ∧ Finset.univ.image a = A ∧
      ∀ (i : Fin m), a ⟨i.val, by
        have := Finset.card_le_card hBA; omega⟩ = f i := by
  have hmle : m ≤ k := by have := Finset.card_le_card hBA; omega
  let R := A \ B
  have hRcard : R.card = k - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA, hA, hB]
  let eR : R ≃ Fin (k - m) := R.equivFinOfCardEq hRcard
  let a : Fin k → G := fun i =>
    if h : i.val < m then f ⟨i.val, h⟩
    else (eR.symm ⟨i.val - m, by omega⟩).val
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    have hfB : ∀ t : Fin m, f t ∈ B := fun t => by
      rw [← hf_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have heR : ∀ t : Fin (k - m), (eR.symm t).val ∉ B := fun t =>
      (Finset.mem_sdiff.mp (eR.symm t).property).2
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      have hval : (⟨i.val, hi⟩ : Fin m).val = (⟨j.val, hj⟩ : Fin m).val := congrArg Fin.val (hf_inj hij)
      exact Fin.ext hval
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      exact absurd (hij ▸ hfB ⟨i.val, hi⟩) (heR ⟨j.val - m, by omega⟩)
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      exact absurd (hij.symm ▸ hfB ⟨j.val, hj⟩) (heR ⟨i.val - m, by omega⟩)
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      have := eR.symm.injective (Subtype.ext hij)
      have hval : i.val - m = j.val - m := congrArg Fin.val this
      exact Fin.ext (by omega)
  · ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < m
      · simp only [a, hi, ↓reduceDIte]
        exact hBA (hf_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [a, hi, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (eR.symm ⟨i.val - m, by omega⟩).property).1
    · intro hg
      by_cases hgB : g ∈ B
      · rw [← hf_img] at hgB
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hgB
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        simp [a, t.isLt]
      · have hgR : g ∈ R := Finset.mem_sdiff.mpr ⟨hg, hgB⟩
        let t := eR ⟨g, hgR⟩
        have htlt : t.val < k - m := t.isLt
        refine ⟨⟨m + t.val, by omega⟩, ?_⟩
        have hnot : ¬(m + t.val < m) := by omega
        have hlt : m + t.val < k := by omega
        simp only [a, hnot, ↓reduceDIte]
        have hsub : (⟨m + t.val - m, by omega⟩ : Fin (k - m)) = t := Fin.ext (by simp)
        rw [hsub]
        simp [t]
  · intro i
    simp [a, i.isLt]

-- Certificates for k = 8
def c_k8_m2_p1_no3 : Cert := .N [4,6,2,0,7,1,3,5] [.N [3,6,2,0,5,4,1,7] [.L [1,-1],.N [1,3,5,0,6,7,2,4] [.L [1,-1,1,-1],.L [1,-1],.L [1,-1,1,-1],.L [-1,1,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.N [1,3,2,5,0,4,6,7] [.L [1,0,-1,1],.L [1,0,-1],.L [1,1,-1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [-1,0,0,1],.L [1,-1],.L [1,-1,1,-1]],.L [-1,1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1]],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [1,0,-1],.N [0,3,4,6,2,7,5,1] [.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1,0,-1],.N [3,0,6,4,1,2,5,7] [.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-2,1,1,1],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [2,-1,-1,1]],.L [1,-1,0,1]],.L [1,0,-1],.L [1,0,-1],.N [2,6,4,7,0,5,1,3] [.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,0,1],.L [-1,1,1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1]]],.N [3,7,1,4,0,6,2,5] [.N [2,6,0,4,1,7,5,3] [.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [1,0,-1],.N [0,3,2,7,4,6,1,5] [.L [1,1,0,-1,-1],.L [-1,-1,1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,1,-1,-1],.L [-1,0,0,1],.L [1,0,-1],.L [1,-1,0,0,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1,0,0,1]],.L [1,-1],.L [1,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [-1,1]],.L [1,0,-1],.N [4,5,1,3,0,6,7,2] [.L [1,-1,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1],.L [1,-1,1],.L [1,0,0,-1],.L [-1,1],.N [5,6,2,1,3,0,4,7] [.L [1,-1,1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1,0,1]],.L [1,-1,1],.L [-1,1],.L [1,-1],.L [1,-1,0,1],.L [1,0,-1],.L [-1,0,1]],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [1,0,-1],.L [1,-1],.N [1,7,5,0,2,4,6,3] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.N [1,7,0,6,3,4,2,5] [.L [-1,0,0,1,1],.L [1,0,0,0,-1],.L [1,1,0,-1,-1],.L [-1,0,0,1,1],.L [1,0,1,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,1,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1]],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,0,1]],.L [-1,1],.L [1,-1],.N [3,4,7,0,2,1,6,5] [.L [1,1,-1],.L [1,0,-1],.L [1,1,-1,-1],.L [-1,0,1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,1,0,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1]]],.N [1,3,2,0,7,6,4,5] [.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,-1],.N [5,7,4,2,3,0,6,1] [.L [1,0,-1,1],.L [1,-1,0,1],.L [1,-1],.L [1,0,-1,1],.L [-1,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1],.N [6,3,2,0,5,7,1,4] [.L [-1,1],.L [-1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1],.L [-1,0,1],.L [1,1,-1,-1],.L [1,0,0,-1],.L [1,1,0,-1],.L [1,0,0,0,-1],.L [1,1,0,-1]],.L [1,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1]],.N [0,5,4,1,6,7,2,3] [.L [1,1,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,1,-1],.N [2,0,7,6,4,5,3,1] [.L [-1,0,1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [1,-1,-1,1],.L [1,0,0,-1,1],.L [1,-1],.L [-1,1,1,-1,1],.L [1,-1,-1,1,-1],.L [1,-1,0,0,1],.L [1,-1,-1,1],.L [1,-1],.L [1,-1,-1,1],.L [1,-1],.L [1,-1,0,1,-1]],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [-1,1],.L [-1,1]],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1],.L [1,-1,1],.N [1,5,6,0,7,2,4,3] [.L [1,-1,1,-1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1,1],.N [3,7,2,0,6,4,5,1] [.L [-1,1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,1,0,-1]],.L [1,0,-1,1]],.L [-1,1,-1]],.N [2,4,7,1,6,0,5,3] [.L [-1,1],.L [1,-1,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1],.N [3,4,2,0,6,1,5,7] [.L [1,1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.L [1,-1,1,-1],.L [-1,1],.L [1,-1,0,1]],.L [-1,1],.L [-1,1],.L [1,0,-1],.N [2,6,4,1,7,0,5,3] [.L [1,1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [-1,0,1],.L [1,0,0,-1],.L [1,-1],.L [-1,1],.L [-1,1],.L [1,-1,0,1]],.L [1,0,-1],.L [1,0,-1],.N [1,5,2,0,3,6,4,7] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,0,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,-1],.L [1,0,-1,1],.L [-1,0,1,-1]]],.N [5,2,7,0,3,6,1,4] [.L [1,-1],.N [1,6,0,2,4,7,5,3] [.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.N [4,5,1,7,0,3,2,6] [.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,0,1],.L [1,0,0,-1],.L [1,0,0,-1]],.L [-1,1],.L [1,-1,1]],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [1,-1],.L [-1,1],.L [1,0,-1],.N [4,5,1,7,0,6,3,2] [.N [3,6,4,0,7,5,2,1] [.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,1,0,1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [1,-1],.L [1,-1,1,-1],.L [-1,1,0,0,1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [-1,1,-1,1,1]],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,0,1,1],.L [1,-1,0,1],.L [1,0,-1],.L [1,0,-1]],.L [1,0,-1],.L [1,0,-1],.N [5,7,0,6,1,2,4,3] [.L [-1,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,1,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [1,-1]]],.L [1,-1],.N [0,5,6,1,3,7,2,4] [.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.N [1,5,6,4,3,7,2,0] [.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1,1],.L [-1,1],.L [1,-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,1,-1],.L [1,0,-1,1]],.N [4,6,2,3,1,7,5,0] [.L [1,0,-1,1],.N [5,3,6,1,4,0,2,7] [.L [-1,0,1],.L [1,-1,-1,1],.L [1,-1,-1,1,-1],.L [-1,1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,0,-1],.L [-1,1,0,0,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,1,-1]],.L [-1,0,1],.L [1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,-1],.L [1,0,-1],.L [1,0,-1,1],.L [1,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,1]],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1],.L [-1,1],.L [1,-1,1],.N [4,6,2,3,1,7,5,0] [.L [1,0,-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [1,0,-1],.N [4,2,7,0,3,1,5,6] [.L [1,1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,1,0,0,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1],.L [1,-1,1,-1],.L [1,-1],.L [1,-1,1,-1],.L [1,-1]],.L [1,0,0,-1],.L [1,0,0,-1]],.L [1,-1,1]],.N [3,4,0,7,1,5,6,2] [.N [5,4,7,3,2,0,6,1] [.L [-1,1],.L [1,0,-1,1],.L [1,-1],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,0,-1],.L [1,0,0,-1]],.L [1,0,-1],.N [3,4,0,7,1,2,5,6] [.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,0,0,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,1,-1]],.L [-1,1],.L [1,0,-1],.L [1,0,-1],.N [2,5,3,0,7,1,4,6] [.L [1,1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [1,0,0,-1],.L [1,-1],.L [-1,1],.L [-1,1],.L [1,-1,0,1]],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1,1],.L [-1,1]],.L [1,-1],.L [1,-1],.N [1,6,5,0,7,2,3,4] [.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.N [1,3,2,5,6,7,4,0] [.L [1,0,-1,1],.N [4,0,6,7,1,5,2,3] [.L [1,0,-1],.L [1,0,0,0,-1],.L [-1,0,1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [-2,1,1,1],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [2,-1,1,-1]],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,-1],.L [-1,1],.L [1,-1,0,1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1]],.N [1,4,7,0,5,2,3,6] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.N [2,4,6,0,5,7,1,3] [.L [1,0,-1,1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1,1]],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [-1,1],.L [1,0,-1,1],.L [1,-1],.L [1,0,-1,1],.L [1,-1],.L [1,0,-1,1]],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1],.L [1,-1,1],.N [1,4,3,0,2,5,7,6] [.L [1,0,0,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1,1],.N [1,6,0,2,4,7,5,3] [.L [1,-1,0,1,-1],.L [1,0,0,0,-1],.L [-1,1,1,-1,1],.L [-1,1,0,0,1],.L [1,-1,-1,1],.L [-1,1,1,-1,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1,-1],.L [1,0,0,-1,1],.L [-1,0,0,1,-1]],.L [-1,0,1,-1]],.L [1,-1,1]],.L [1,-1],.L [1,-1],.N [6,0,3,2,1,7,5,4] [.N [4,5,7,3,6,1,2,0] [.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,0,1],.L [-1,1,1],.L [-1,1,0,1],.L [-1,1],.L [-1,1,0,1],.L [1,-1]],.L [1,0,-1],.N [2,6,0,7,1,4,3,5] [.L [1,-1,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,1],.L [1,0,0,-1],.L [-1,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1]],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1],.N [3,7,0,5,1,2,4,6] [.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1,1,-1],.L [-1,1],.L [1,-1],.L [1,-1,1]],.L [-1,1]]]
def c_k8_m2_p1_disj3 : Cert := .N [5,0,7,3,1,4,2,6] [.N [6,2,1,4,0,7,3,5] [.N [6,5,1,2,0,4,7,3] [.L [-1,1],.L [1,-1],.L [-1,1,1],.L [1,-1,-1],.L [1,-1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1,-1],.L [-1,0,1,1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,0,1]],.N [2,1,3,0,5,4,7,6] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1,-1],.L [-1,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1,-1,0,1],.L [-1,0,1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1]],.L [-1,0,1,1],.N [6,2,1,4,0,5,3,7] [.L [-1,1,-1],.L [1,-1,1],.L [-1,1],.L [1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1,-1],.L [1,0,-1],.L [1,1,-1,-1,-1],.L [-1,0,1,1],.L [1,1,-1,-1,-1],.L [1,0,-1],.L [-1,0,1]],.L [1,0,-1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,1,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,-1,-1],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [-1,1]],.N [7,2,5,3,0,4,1,6] [.N [1,2,5,4,7,3,0,6] [.L [1,-1],.L [-1,1,-1,1,1],.L [-1,1,0,0,1],.L [1,-1,0,-1],.L [-1,1,0,1,1],.L [-1,0,0,1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,-1,1,1],.N [4,5,7,6,0,3,1,2] [.L [-1,0,1],.L [-1,1,1,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,-1,-1,0,1,1],.L [-1,1,1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,-1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1,-1,1,0,-1],.L [1,0,1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1]],.L [-1,0,1],.L [-1,0,1],.L [1,1,-1]],.L [-1,1],.L [1,-1],.L [-1,1,1],.L [1,-1,-1],.L [-1,0,1],.L [1,-1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [-1,1],.L [1,-1],.L [-1,0,1,1],.N [5,2,7,0,3,1,4,6] [.N [0,3,2,7,4,5,6,1] [.L [1,0,0,0,-1],.L [1,0,1,-1,-1,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [1,-1,-1,0,0,1],.L [-1,0,-1,1,1,1],.L [1,0,0,0,-1],.L [-1,1,0,0,1],.L [-1,1,1,0,0,-1],.L [1,-1,-1,0,0,1],.L [-1,0,0,0,1],.L [1,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,1],.L [-1,0,1,0,0,-1],.L [-1,1,1,-1],.L [-1,0,1,0,0,-1],.L [-1,1,1,-1],.L [1,-1,-1,1,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1,-1],.L [-1,-1,1,1,1],.L [1,1,-1,-1,-1],.L [-1,-1,1,1,2],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,1],.L [1,0,0,-1],.L [1,-1,0,0,1],.L [1,-1,1]],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.N [1,6,7,5,3,2,0,4] [.L [-1,1],.L [-1,1,1,-1],.L [1,-1,-1,0,1],.N [0,7,5,1,2,6,4,3] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,-1,0,0,1],.L [1,-1],.L [1,0,-1,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1,1,1,0,-1],.L [-1,1,0,-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1],.L [1,0,0,0,-1],.L [-1,0,1]],.L [1,-1,-1],.L [1,-1,-1,1,1],.L [-1,1,1,0,-1],.L [1,-1,-1,0,1],.L [1,0,-1],.L [-1,1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,0,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [1,1,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1]]],.N [2,7,4,3,1,5,0,6] [.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,0,1],.N [6,0,2,3,1,5,4,7] [.L [1,1,0,-1,-1],.L [-1,-1,1,1],.L [-1,0,0,1,1],.L [-1,-1,1,1,1],.L [1,0,0,-1,-1],.L [-1,-1,1,1],.L [-1,0,0,1,1],.L [-1,-1,1,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1],.L [1,0,0,-1],.L [-1,-1,1,1],.L [-1,0,0,1,1],.L [1,0,-1,-1,1],.L [1,0,-1,0,1],.L [1,-1],.L [1,-1],.N [2,0,4,3,5,1,7,6] [.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,1,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1],.L [-1,0,-1,1,1],.L [-1,1,0,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [-1,1,0,1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,-1,0,1],.N [4,3,6,2,0,5,7,1] [.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [1,-1,0,1,0,-2],.L [1,-1,0,0,0,-1],.L [-1,1,-1,0,0,1],.L [-1,1,-1,-1,0,2,1],.L [1,0,0,1,-1,-1],.L [1,-1,1,1,-1,-1],.L [-1,1,0,-1,1,1],.L [1,-1,1,1,0,-1,-1],.L [1,-1,0,1,0,-1],.L [-1,1,0,-1,0,1,1],.L [1,-1,0,1,0,-1,-1],.L [-1,0,0,-1,1,1],.L [-1,0,0,-1,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1,0,1],.L [-1,0,0,0,1],.L [-1,1]],.L [1,0,-1,0,1]],.L [-1,1],.L [-1,0,1,0,-1]],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1],.N [4,5,7,1,3,2,0,6] [.L [-1,0,1,0,-1],.L [-1,1],.L [1,-1],.L [1,0,-1,-1,1],.L [-1,0,1,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1,0,1],.L [-1,-1,1,1],.L [-1,-1,1,1,1],.L [-1,-1,1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,-1,1,1],.L [1,1,-1,-1],.L [1,1,0,-1,-1]],.L [-1,0,1,1],.N [7,4,2,0,3,5,1,6] [.L [-1,0,0,1],.N [1,7,3,2,5,4,0,6] [.L [1,0,0,-1,0,1],.L [-1,0,-1,1,1,1],.L [-1,0,0,1],.L [1,0,0,-1,-1,1],.L [-1,0,0,1,1],.L [1,0,1,-1,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,1,-1],.L [-1,1,0,1,0,-1],.L [-1,1,1,0,0,-1],.L [1,0,0,-1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,1],.L [-1,0,0,0,1],.L [1,-1],.L [1,-1,-1,0,1,1],.L [-1,1,1,0,-1,-1],.L [-1,1,1,0,-1,-1],.L [1,-1,-1,1,1]],.L [-1,0,0,1,1],.L [1,0,-1,-1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1],.L [1,0,0,-1],.N [2,5,7,0,3,4,1,6] [.L [1,0,0,-1,0,1],.L [-1,1],.L [1,-1],.L [1,0,0,-1,-1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,0,-1,0,1],.L [1,1,0,-1,-1],.L [1,1,0,-1,-1],.L [-1,-1,0,1,1,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,1],.L [-1,-1,0,1,1],.L [-1,-1,1,0,1],.L [1,1,-1]],.L [1,0,-1],.L [1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,1],.L [1,0,-1,0,1],.L [1,-1,0,0,1],.L [-1,1,0,-1]],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.N [2,1,4,0,5,3,6,7] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,1,0,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1,0,-1],.L [1,0,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,1,1,0,-1],.L [-1,1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1]]],.N [5,0,7,3,1,2,4,6] [.L [-1,1,-1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.N [7,0,5,3,1,2,4,6] [.L [-1,0,1,-1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,1,-1],.N [7,2,3,0,5,1,6,4] [.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,0,0,1],.L [-1,1,1],.L [-1,1,1],.L [1,0,-1,1,-1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,-1],.L [1,-1],.N [4,6,0,5,1,7,3,2] [.L [-1,1,-1,0,0,1],.L [-1,1,-1,-1,1],.L [1,-1,1,1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,-1,0,0,0,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,0,1,1],.L [1,0,0,0,0,0,-1],.L [1,0,0,0,-1,1],.L [-1,0,0,0,1],.L [-1,0,1,1],.L [1,1,-1,0,-1,1],.L [-1,0,1,0,1,-1,-1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,-1,1,1,0,0,1],.L [1,1,-1,-1]],.L [1,0,0,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,-1,1,0,1],.L [-1,0,-1,1],.L [1,0,1,-1],.L [-1,0,-1,1]],.L [-1,-1,1,1],.L [-1,-1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,1,0,-1,-1],.L [1,1,0,-1,-1],.L [-1,0,0,1]],.L [-1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.N [5,0,6,1,3,4,7,2] [.L [-1,-1,1],.L [1,0,0,0,-1],.N [4,6,2,3,1,5,0,7] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,-1,0,0,-1,1],.L [-1,1,0,0,1],.L [1,-1,0,1,-1],.L [-1,1,1,-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1,1,-1,-1],.N [7,0,4,3,1,6,5,2] [.L [1,1,0,0,-1],.L [-1,-1,0,0,1,1],.L [-1,0,0,0,1],.L [-1,-1,1,1,0,1],.L [1,0,0,0,-1],.L [-1,-1,1,0,0,1],.L [-1,0,0,0,0,1,1],.L [-1,-1,1,0,0,1,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,0,0,0,-1],.L [-1,-1,1,0,0,1],.L [-1,0,1],.L [1,0,-1,0,0,-1,1],.L [1,0,-1,-1,1],.L [-1,0,1],.L [1,-1],.L [1,0,-1,0,0,0,1],.L [-1,1],.L [1,0,-1,0,0,0,1]],.L [1,-1],.L [1,0,0,-1],.L [1,-1,0,0,0,1],.L [-1,1],.L [-1,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,-1,1],.L [-1,0,0,1,-1]],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1],.L [1,0,0,-1,-1],.L [1,-1],.N [6,1,4,0,7,3,2,5] [.L [-1,1],.L [1,-1,1,0,0,-1],.N [5,3,7,0,2,1,4,6] [.L [-1,0,0,0,1,0,-1],.L [1,0,0,0,-1,0,1],.L [-1,0,-1,0,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1],.L [-1,0,-1,1,0,1,1],.L [1,0,1,-1,0,-1,-1],.L [1,0,0,0,0,-1,-1],.L [-1,1,0,0,0,1],.L [-1,1,-1,0,0,1],.L [1,-1,1,-1,1,-1,-1],.L [-1,1,-1,0,0,1,1],.L [1,-1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [1,-1,0,0,1,-1,-1],.L [1,0,0,0,0,-1],.L [-1,1,0,0,-1,1,1],.L [-1,0,1]],.L [-1,1,0,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,-1],.L [-1,0,-1,1],.L [1,0,0,-1,0,1],.L [-1,0,0,0,1,1],.L [1,1,0,-1,-1],.L [1,0,-1],.L [-1,-1,1,0,1,1],.L [-1,-1,0,1,1],.L [1,1,-1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,0,1]],.L [1,-1],.L [-1,1,0,1],.L [1,0,0,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1]],.N [6,0,4,3,5,2,1,7] [.L [1,1,0,-1,-1],.N [5,0,6,3,1,4,2,7] [.L [1,-1,0,0,1],.L [-1,1],.L [1,-1,-1,0,1],.L [-1,1,0,0,0,1],.L [1,0,0,0,-1,-1],.L [-1,1],.L [-1,1,1,0,-1],.L [-1,1,0,0,0,1],.L [1,0,0,0,-1,-1],.L [-1,1,1],.L [1,-1,-1,0,1,1],.L [-1,1],.L [-1,0,0,0,1,1],.L [1,-1,-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,-1],.L [1,0,0,0,-1],.L [-1,0,1],.L [-1,0,0,0,1]],.L [-1,-1,1,1],.N [6,5,2,0,4,1,7,3] [.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,1,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,0,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,-1,0,1,1],.L [1,1,0,-1,-1],.L [-1,0,1]],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,-1,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,-1],.L [-1,0,1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.N [7,0,5,4,1,2,3,6] [.L [-1,0,0,1,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,1,-1],.L [2,-1,1,-1,0,-1],.L [1,-1,1,0,-1,-1],.L [-2,1,-1,1,2,1],.L [1,0,0,0,-1,-1],.L [1,-1,1,-1,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,0,1]],.L [-1,1],.L [-1,1]],.L [-1,0,1,1],.N [2,0,3,1,6,4,7,5] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [1,0,-1],.L [1,-1,0,1],.L [-1,1],.L [-1,1],.L [-1,1,1,-1,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1,0,-1],.L [-1,0,1,0,-1],.L [-1,0,1,0,-1]],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.N [3,7,2,4,1,5,0,6] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,-1,1,1],.L [1,0,-1],.L [-1,1,1,-1],.L [-1,1],.L [1,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [-1,1,1,-1,-1],.L [1,0,0,0,-1],.L [1,-1,-1,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.N [2,1,6,5,4,3,0,7] [.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1,1],.L [-1,1],.L [-1,0,1,1,-1,-1],.L [1,0,-1,-1,1,1],.L [1,-1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,-1,0,0,-1,1],.L [-1,1,0,0,1],.L [-1,1,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,1,-1,0,1,1],.L [1,0,0,-1,0,1],.L [1,0,0,0,-1],.L [1,0,0,-1,0,1],.L [1,0,1,0,-1,-1]]],.L [-1,0,1]],.L [1,-1,-1],.N [6,4,2,1,3,5,0,7] [.L [-1,0,1],.L [1,1,-1,-1],.L [-1,0,1,1],.N [7,6,0,3,1,4,5,2] [.L [-1,0,1],.L [1,0,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [1,-1,-1,1],.L [1,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1,0,1],.L [-1,1],.L [-1,0,0,1]],.L [1,0,-1,-1],.L [1,1,-1,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [1,0,-1],.N [6,0,4,3,7,2,1,5] [.L [1,1,0,-1,-1],.N [7,0,4,3,1,6,5,2] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,1,0,0,0,1],.L [1,-1,-1,0,1],.L [-1,1],.L [-1,0,0,0,1,1],.L [-1,1,0,0,0,1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [1,0,0,0,-1],.L [-1,1],.L [-1,1,1,0,-1],.L [1,-1,-1,1],.L [1,-1,-1,0,1,1],.L [-1,1,1,0,-1],.L [1,0,-1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [1,-1,-1,0,1,1]],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,0,-1,-1],.L [-1,1,1],.L [-1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [-1,0,1],.L [-1,1],.L [1,-1],.N [7,6,1,2,0,3,5,4] [.L [-1,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,-1],.L [-1,0,1,1],.L [1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1],.L [1,0,-1],.L [-1,0,0,0,1,1],.L [-1,-1,1,1],.L [-1,-1,1,1],.L [-1,0,0,0,1]],.L [-1,1],.L [-1,1]],.L [-1,0,1,1],.N [5,7,3,6,0,2,1,4] [.L [-1,1,0,0,-1],.L [-1,1,0,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,0,0,-1,-1],.L [1,0,-1],.N [6,2,5,0,3,1,4,7] [.L [1,-1,-1,1,1,1],.L [-1,1,1,-1,-1],.L [1,-1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,0,-1,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [1,0,0,0,-1,-1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,1,0,-1,-1,-1],.L [1,0,0,0,-1],.L [-1,-1,0,1,1,1],.L [1,1,0,0,-1,-1]],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.N [1,4,5,2,3,0,6,7] [.L [-1,0,1,-1],.L [1,0,-1,1],.L [-1,0,1,-1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,1,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,1,0,0,1],.L [-1,1,1,0,0,-1],.L [-1,0,1,0,0,-1],.L [1,0,-1,0,0,1],.L [1,-1],.L [-1,1,1,0,0,-1],.L [1,0,0,0,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,1],.L [1,0,0,-1],.L [-1,1,0,1,-1]],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,1,-1,-1]],.N [1,5,7,3,2,0,4,6] [.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1,-1],.L [1,0,0,-1,-1],.L [-1,1,1,0,-1],.L [1,-1,-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.N [7,6,3,0,5,1,4,2] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1,1,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,-1,0,0,1],.L [-1,0,1,0,0,1],.L [-1,1,0,-1,0,1],.L [1,-1,0,1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,1,0,-1,0,1],.L [-1,0,1],.L [1,-1,0,1],.L [1,0,0,1,-1,-1]],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,1,0,-1,-1],.L [1,1,0,-1,-1],.N [7,3,2,1,4,5,0,6] [.L [-1,0,0,1],.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,0,-1,-1],.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,0,-1,-1],.L [1,-1,-1],.L [1,0,0,1,-1,-1],.L [1,0,0,1,-1,-1],.L [-1,0,0,0,1,1],.L [1,-1,-1],.L [-1,0,1],.L [1,0,0,0,0,-1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [-1,1,1,0,-1]]],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [-1,1]],.L [1,0,-1],.L [-1,1,1],.L [1,-1,-1],.L [1,-1,-1],.N [6,2,4,0,3,5,1,7] [.L [-1,0,1],.L [1,1,-1,-1],.L [-1,0,1,1],.N [6,2,5,0,3,1,4,7] [.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,1,1],.L [1,-1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1,-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,1]],.L [1,0,-1,-1],.L [1,1,-1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [1,0,-1],.N [2,7,4,3,1,5,0,6] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,-1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [-1,1,1],.L [1,0,0,-1],.L [-1,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,0,-1],.L [1,-1],.N [7,0,5,1,3,4,6,2] [.L [1,0,-1,0,1],.L [1,0,-1,-1,1],.L [1,0,-1,-1,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,0,0,0,-1],.L [-1,1],.L [-1,0,1,0,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,0,0,0,1],.L [-1,0,1],.L [-1,1],.L [1,-1,0,0,-1,1],.L [1,0,0,0,-1],.L [-1,1,-1,0,1],.L [1,-1,1,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,-1,0,1]],.L [-1,0,1,1],.N [5,0,2,1,4,7,3,6] [.L [1,-1,1],.L [1,0,0,0,-1],.L [-1,1,-1,0,1],.L [1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.N [5,3,0,4,2,6,1,7] [.L [1,1,-1],.L [1,0,-1,1],.L [-1,0,1,-1,1],.L [-1,0,1,-1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,1,-1,-1],.L [1,0,0,1,-1,-1],.L [-1,0,0,0,1,1],.L [-1,1,0,0,0,1],.L [-1,0,0,0,1],.L [1,-1],.L [1,-1],.N [2,3,0,6,1,4,5,7] [.L [1,0,0,0,0,-1],.L [-1,1,-1,0,0,1,1],.L [1,-1,1,0,0,-1,-1],.L [1,0,0,0,0,-1,-1],.L [-1,1,-1,1,0,1],.L [1,-1,1,-1,0,0,1],.L [-1,1,-1,1],.L [-1,0,0,0,0,1,1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,0,0,0,0,-1],.L [-1,1,0,1,-1],.L [-1,1,0,1,-1],.L [-1,1,0,2,-1,-1,-1],.L [-1,1],.L [1,-1,0,-1,1,0,1],.L [1,-1,0,-1,0,1,1],.L [-1,0,0,1,-1],.L [-1,0,1,1,0,-1,-1],.L [-1,0,0,1,0,0,-1]],.L [-1,1],.L [-1,0,0,1]],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,0,0,-1],.L [-1,1,0,0,-1],.L [-1,0,1]],.N [5,0,6,3,1,2,4,7] [.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.N [4,0,5,1,3,2,7,6] [.L [-1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,1,0,0,1],.L [-1,1],.L [1,0,-1,-1],.L [1,-1],.L [-1,0,1],.L [1,-1,0,0,0,1],.L [1,0,0,-1],.L [-1,1,0,1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1],.L [1,-1,1,-1,0,1],.L [-1,0,0,1],.L [1,-1,1,-1,0,1],.L [-1,1,-1]],.L [1,0,0,-1,-1],.L [-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,0,-1],.N [6,5,3,2,1,7,0,4] [.L [1,-1,-1,0,1,1],.L [-1,1,1,0,0,-1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,0,1],.L [1,-1],.L [1,0,0,-1],.L [1,0,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,0,-1],.L [-1,-1,0,1,1,1],.L [1,1,0,0,-1,-1]],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [1,1,0,-1,-1],.L [1,1,0,-1,-1],.L [-1,0,0,1]],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [-1,1]],.N [6,2,0,3,4,5,1,7] [.L [1,1,-1,-1],.N [6,2,4,0,3,7,1,5] [.L [-1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,-1,-1,1,1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1]],.L [-1,0,1,1],.N [5,7,4,3,0,2,6,1] [.L [-1,1,1,-1,-1],.L [-1,1,1,-1,-1],.L [1,-1,-1,1,1],.L [-1,1],.L [1,-1],.L [1,0,-1,0,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,1],.L [1,-1,-1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,1],.L [-1,0,0,1,1],.L [1,-1,0,1],.L [1,0,0,0,-1],.N [7,6,1,4,0,5,2,3] [.L [1,-1,0,-1,1,1],.L [-1,1,0,1,-1],.L [-1,0,1,1,-1],.L [-1,0,1,1,-1],.L [1,0,-1,-1,1],.L [-1,1],.L [1,0,0,0,0,-1],.L [-1,0,1,0,-1,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,1,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,0,0,1]]],.L [1,0,-1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [1,0,-1],.N [7,1,6,4,3,0,2,5] [.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,0,-1,-1],.N [5,7,1,3,0,4,6,2] [.L [1,0,0,-1,1],.L [-1,0,0,1],.L [1,0,-1,-1,1],.L [1,0,-1,-1,1],.L [-1,1,1],.L [-1,0,0,1],.L [1,1,0,-1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,1,0,0,0,1],.L [1,0,0,0,-1,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,0,0,1,1],.L [1,-1],.L [-1,1,0,-1,1,1],.L [1,-1,0,1,-1]],.L [1,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,0,1],.L [-1,1],.L [-1,0,0,1,1],.L [1,-1],.L [-1,1],.L [1,0,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,-1],.L [1,0,1,-1,-1]],.L [-1,0,1,1],.L [-1,1,0,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.N [6,2,4,5,3,1,7,0] [.L [-1,0,0,1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [-1,1,0,1],.N [4,2,0,5,1,3,7,6] [.L [1,0,0,0,-1],.L [-1,0,1,-1,1,1],.L [1,0,-1,1,-1,-1],.L [1,0,0,0,-1,-1],.L [1,-1],.L [1,-1,0,1],.L [-1,1,0,-1,0,1],.L [1,-1,0,1,0,-1],.L [1,-1,1,0,0,-1],.L [1,-1,1,0,0,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.N [7,0,6,5,3,2,1,4] [.L [-1,0,1,-1,0,-1,1],.L [1,0,-1,0,0,1],.L [-1,1],.L [1,-1,-1,1,1],.L [1,0,-1,1,0,0,-1],.L [1,0,-1,0,1],.L [-1,1,0,0,-1,1],.L [1,-1,0,0,1,-1],.L [1,0,-1,0,1,0,-1],.L [-1,0,1,0,-1,1,1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1,0,1],.L [-1,0,1],.L [-1,1,0,0,-1,1],.L [-1,1,0,0,-1,1],.L [-1,0,0,1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [-1,-1,1,0,0,0,1]],.L [-1,1,0,0,-1,1],.L [1,0,-1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,0,0,1],.L [-1,1,-1,1,-1],.L [-1,1,-1]],.L [1,-1,1,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,0,0,-1,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,-1],.L [-1,0,1],.N [6,1,7,3,0,4,5,2] [.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,1],.L [-1,0,0,1,0,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,1,-1,0,-1],.L [1,0,0,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,1],.L [1,0,0,-1],.L [-1,1],.L [1,-1,0,0,-1,1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1],.L [1,-1,0,1,-1],.L [1,0,-1],.L [-1,0,1,-1,1,1],.L [1,0,-1,1,-1]],.L [-1,0,1],.L [1,1,-1,0,-1],.L [1,0,0,0,-1]],.L [-1,1],.L [1,-1,1]],.L [-1,1,1],.N [5,3,0,4,1,7,2,6] [.N [6,4,7,1,3,0,2,5] [.L [-1,0,1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,1,1],.L [1,0,-1,1],.L [-1,1,1,-1],.L [-1,0,0,1,1],.L [1,-1,-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1]],.N [5,6,4,7,1,2,0,3] [.L [-1,1,1,-1,-1],.L [-1,1,1,-1,-1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [1,-1,-1,1],.L [-1,0,1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1]],.L [-1,0,1,1],.N [2,0,3,1,6,4,7,5] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1],.L [1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1,1,-1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1,-1],.L [-1,1,0,0,-1],.L [-1,1,0,0,-1]],.L [1,0,-1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,-1],.L [1,-1,1],.L [-1,1],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1,-1]],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.N [6,1,7,2,4,0,3,5] [.L [1,-1,1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,0,-1,-1],.N [0,7,3,1,2,4,5,6] [.L [1,0,1,-1,-1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.N [3,0,2,7,4,1,6,5] [.L [1,0,0,0,-1],.L [-1,0,1,-1,1,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,-1],.L [1,0,-1],.N [7,0,4,6,3,2,1,5] [.L [-1,1],.L [-1,1,1,-1,0,-1],.L [1,-1,-1,1,0,1],.L [-1,1,1,-1],.L [1,0,-1],.L [1,-1,0,1,-1,1],.L [1,0,-1,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,0,-1,-1],.L [1,0,-1,1,0,0,-1],.L [-1,0,1,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,1],.L [-1,0,0,0,0,1],.L [-1,-1,0,1,0,1,1],.L [-1,-1,1,0,0,0,1],.L [1,1,0,-1,0,-1],.L [-1,-1,0,1,0,1,1],.L [1,0,0,-1]],.L [-1,0,1,0,0,1],.L [-1,0,0,1,0,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,-1,0,0,1],.L [-1,0,0,1],.L [-1,1,-1,1,-1],.L [-1,1,0,0,-1]],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,0,1],.L [1,1,-1]],.L [-1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [-1,0,1],.N [6,3,1,4,2,5,0,7] [.L [1,1,0,-1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.N [7,4,3,1,2,6,0,5] [.L [-1,0,0,0,1],.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,1,0,1],.L [1,0,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,0,1,1],.L [1,-1,1,0,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [-1,1],.L [1,-1],.L [-1,1]],.L [-1,1],.L [1,-1,0,1]],.L [-1,0,1,1],.N [0,3,4,5,2,6,1,7] [.L [1,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1,-1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,-1,1,1],.L [1,0,-1],.L [-1,1,1,-1],.L [-1,0,0,1],.L [-1,1,1,-1,-1],.L [1,0,-1],.L [-1,1,1,-1],.L [-1,1,1,-1,-1],.L [-1,0,1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.N [2,6,5,1,4,3,0,7] [.L [1,-1,-1,1,1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [1,-1,-1,1,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [1,-1,-1,1],.L [1,-1,-1,1,1],.L [-1,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1],.L [-1,1],.L [1,0,1,-1,-1]],.L [1,1,-1,-1]],.L [-1,1]]
def c_k8_m2_p1_ov3 : Cert := .N [7,3,5,2,0,6,1,4] [.N [2,0,6,3,1,5,7,4] [.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.N [4,1,5,0,6,3,7,2] [.L [1,-1,0,1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1],.L [-1,1],.L [1,0,-1,0,-1],.L [1,0,0,0,-1],.L [1,-1,0,1],.L [-1,1],.L [1,0,-1,0,-1],.L [1,-1],.L [1,-1,0,1],.L [1,-1,0,0,1],.L [-1,0,1,0,1],.L [-1,1],.L [-1,0,0,1],.N [4,0,3,1,7,6,5,2] [.L [-1,0,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,-1,0,-1],.L [-1,1,0,0,0,1],.L [1,-1,-1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,1,0,0,0,1],.L [1,0,0,-1,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,1],.L [-1,0,1,1,-1],.L [-1,0,1],.L [-1,1,0,0,-1,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1],.L [-1,0,1,0,0,-1],.L [-1,0,1,0,0,-1]],.L [1,0,0,-1],.L [-1,0,1],.L [-1,1,0,0,-1],.L [-1,0,0,1]],.L [1,-1,0,-1],.L [-1,0,1],.L [1,0,0,-1],.L [1,-1,0,-1],.L [1,-1,0,-1],.L [1,-1,0,-1],.N [1,6,2,3,7,0,5,4] [.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [1,0,-1,0,-1],.L [-1,1,0,1,-1],.L [-1,1,0,1,-1],.L [1,0,0,-1],.L [-1,0,1,1],.N [5,7,1,6,0,3,4,2] [.L [1,0,0,-1,1,-1],.L [1,-1,0,0,1],.L [-1,1,0,0,-1,1],.L [1,0,0,-1,0,-1],.L [1,-1,0,0,1,-1],.L [-1,0,1],.L [-1,1,0,0,-1,1],.L [-1,0,1,0,0,1],.L [1,-1,0,0,1,-1],.L [1,-1],.L [1,0,0,0,0,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,1,1,-1],.L [1,0,-1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,1,-1,0,-1],.L [1,1,-1,0,-1],.N [7,1,5,3,6,2,0,4] [.L [1,0,0,-1,1,-1],.L [-1,0,0,1,0,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,0,-1,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1,-1],.L [1,-1,-1],.L [-1,1,1,0,0,-1],.L [1,-1,-1,0,0,1],.L [-1,1,1,0,1,-1],.L [-1,1,1,0,1,-1],.L [-1,0,1,0,1,-1],.L [1,0,0,0,-1],.L [1,-1,-1,1,-1,1],.L [-1,0,0,0,1],.L [-1,1,1,-1,1,-1],.L [-1,1,0,-1,1]]],.N [4,7,0,5,3,2,6,1] [.L [1,1,-1,0,-1],.N [2,1,6,5,0,3,7,4] [.L [1,0,-1,1],.L [1,0,-1],.L [1,-1,-1,1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [-1,0,1],.L [-1,1,1,-1],.L [1,0,-1],.L [1,0,0,-1,0,-1],.L [-1,1,1],.L [1,-1,-1,1,0,1],.L [1,0,-1],.L [-1,0,0,1,0,1],.L [1,-1,-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,-1],.L [1,0,0,-1]],.L [-1,0,1,0,1],.L [-1,0,1,1],.N [2,1,6,3,0,5,7,4] [.L [1,0,-1,1],.L [-1,0,1,-1,1],.L [1,0,-1,1,-1],.L [-1,0,1,0,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1,0,-1],.L [1,-1,0,0,1,-1],.L [-1,0,0,0,1],.L [1,0,-1],.L [-1,0,0,1,0,1],.L [-1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,-1],.L [-1,1,-1,1,-1,1],.L [-1,1,0,0,-1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1],.L [1,-1,1,-1,1],.L [-1,1,-1,1],.L [1,-1,1]],.L [-1,1,0,1],.N [0,7,2,3,6,5,4,1] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,-1,0,-1,1],.L [-1,0,0,1],.L [-1,1,-1,1,-1],.L [-1,1,0,1,-1],.L [-1,1,0,1,-1],.L [1,-1],.L [-1,1,-1,1,-1],.L [-1,1,-1,1,-1],.L [1,-1,1,-1,1],.L [-1,1,-1,1],.L [1,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1,-1],.L [1,-1,1],.L [1,-1,1]],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [-1,1]],.N [1,6,7,0,5,3,2,4] [.L [-1,1,-1,1],.L [1,0,0,-1],.L [-1,1,-1,2],.L [-1,1,0,1],.L [1,-1,0,-1],.N [3,6,2,7,0,5,1,4] [.L [-1,0,0,1],.L [-1,1,0,1,-1],.L [-1,1,0,1],.L [-1,1,1],.L [1,0,-1,0,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1,-1,1,-1],.N [7,3,6,2,0,5,1,4] [.L [-1,0,1],.L [-1,0,1,0,1,-1],.L [-1,0,1,0,1],.L [-1,0,1,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1,0,-1],.L [-1,1,-1,0,1],.L [-1,1,0,-1,1,-1],.L [-1,1,0,-1,1,-1],.L [-1,1],.L [-1,1],.L [-1,0,0,0,1],.L [1,-1,1],.L [1,-1,1],.L [1,0,0,0,0,-1],.L [1,-1,1],.L [-1,1,-1]],.L [1,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,0,-1,1,-1],.L [1,0,-1,1,-1],.L [-1,0,1,-1,2],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,-1,1,-1]],.N [3,6,2,0,7,5,4,1] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,1,-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.N [1,6,4,2,5,0,3,7] [.L [-1,1,0,-1],.L [1,-1,1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,-1,1,-1],.L [-1,1,0,0,0,-1],.L [1,-1,0,1,-1,1],.L [1,-1,0,1,-1,1],.L [-1,1,0,0,1,-1],.L [-1,1,-1],.L [1,-1,0,1,-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,0,1],.L [1,1,-1,-1,0,-1],.L [-1,0,0,0,1]],.L [-1,0,0,1],.L [1,0,-1],.N [1,2,4,7,5,3,0,6] [.L [-1,1,-1,0,0,1],.L [-1,1,-1,1,-1,1],.L [1,-1,1,-1,1,-1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,0,0,-1],.L [1,-1],.L [-1,0,1,0,1],.L [1,-1,0,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,1,-1,0,-1]],.L [-1,0,1,0,1],.L [-1,1],.L [1,-1],.L [-1,0,1,-1,2],.L [-1,0,1,-1,1],.L [1,0,-1,1,-1],.L [1,0,-1,1,-1]],.N [6,0,3,4,5,7,2,1] [.L [-1,1,-1,1],.L [-1,1,-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.N [2,3,1,7,0,6,5,4] [.L [-1,0,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,-1,1,0,1,1],.L [1,0,0,-1,0,-1],.L [1,0,0,-1,1,-1],.L [-1,0,0,1,0,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.L [1,0,0,0,0,-1],.L [1,1,-1,0,0,-1],.L [1,0,-1,0,1,-1],.L [1,0,-1,0,1,-1],.L [-1,-1,1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [-1,1],.L [1,-1,0,0,1]],.L [1,-1],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.N [7,6,5,0,4,3,2,1] [.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1,1],.L [1,-1,-1,1],.L [1,-1,-1,1],.L [-1,1,0,0,1],.L [1,-1,0,0,0,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,0,0,0,-1],.L [1,-1,0,1,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1],.L [-1,1,-1,1,0,1],.L [-1,0,0,0,1]],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,-1,1],.L [-1,0,1],.L [1,0,-1,1,-1],.L [-1,0,1],.L [1,0,-1,1,-1],.L [1,0,-1,1,-1]],.L [-1,1,0,1],.N [7,1,2,0,5,4,6,3] [.L [1,0,-1,1,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.N [5,7,2,1,4,0,3,6] [.L [-1,0,0,1],.L [1,0,0,-1,1,-1],.L [-1,1,0,1,-1],.L [1,-1],.L [1,0,0,-1,0,-1],.L [1,0,0,-1,1,-1],.N [0,5,3,7,1,4,6,2] [.L [1,1,0,0,-1,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,0,1],.L [1,0,0,-1,0,1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1,1,-1],.L [1,0,0,0,-1,1,-1],.L [-1,0,0,1,0,-1,1],.L [-1,0,0,1],.L [-1,0,-1,0,1,0,2],.L [-1,1],.L [1,-1,1,-1,0,1,-1],.L [1,-1,1,-1],.L [-1,1],.L [-1,1,-1,1,0,-1,1],.L [1,-1],.L [-1,0,0,1,-1],.L [1,-1],.L [-1,0,0,1,-1]],.L [-1,1],.L [1,0,0,-1,0,-1],.L [1,0,-1],.L [1,-1,0,0,0,1],.L [-1,1],.L [-1,0,0,0,1,1],.L [-1,0,1,-1,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,1,-1,0,1],.L [-1,0,0,0,1],.L [1,0,-1,1],.L [-1,-1,1,0,0,1]],.L [1,-1,0,1,-1],.L [1,-1],.L [-1,0,0,1],.N [7,5,3,1,6,0,2,4] [.L [-1,0,0,1],.L [1,0,0,-1,1,-1],.L [-1,-1,1,1,-1,1],.L [1,1,-1,0,0,-1],.L [1,0,0,-1,0,-1],.L [1,0,0,-1,1,-1],.N [6,7,4,2,5,1,3,0] [.L [-1,0,0,1,0,-1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,0,-1,1],.L [-1,0,0,1],.L [-1,-1,0,1],.L [-1,0,1,0,1,-1],.L [1,0,-1,0,-1,1],.L [-1,0,0,0,1,0,1],.L [1,0,0,0,-1,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,-1,-1,1,-1],.L [-1,0,1,0,0,0,1],.L [-1,0,1,-1,1,0,1],.L [-1,1,1,-1,1],.L [-1,0,0,0,1,0,1],.L [-1,1],.L [1,-1],.L [1,0,0,0,0,0,-1]],.L [1,1,-1,0,0,-1],.L [1,0,0,-1,0,-1],.L [1,0,-1],.L [1,1,-1],.L [-1,-1,1,0,0,1],.L [-1,0,0,0,1,1],.L [-1,0,1,-1,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,1,-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,1]],.L [1,-1,1],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,1,-1]],.L [1,-1,1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,1]],.L [1,-1],.N [4,3,7,2,0,6,1,5] [.N [4,7,5,3,0,6,1,2] [.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,-1,1],.L [-1,1,1,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1,-1],.L [-1,0,1,0,1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,-1,1,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.N [2,4,6,3,7,0,5,1] [.L [-1,1],.L [1,-1,-1,0,0,1],.L [1,-1,-1,0,0,1],.L [1,-1,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,-1,1],.L [-1,0,1,1,-1,1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,-1,1,-1],.L [1,0,-1],.L [-1,-1,0,1,0,1],.L [-1,-1,0,1,0,1],.L [1,1,0,-1,1,-1],.L [-1,0,0,1,-1,1],.L [1,0,0,0,0,-1]]],.N [2,3,7,0,6,1,4,5] [.L [-1,1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,0,0,-1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,-1,1,-1],.L [-1,1,0,0,1],.L [1,0,-1,1,-1],.L [1,0,-1,1],.L [-1,0,1,-1,1],.L [-1,1,0,-1,2],.L [1,0,-1,1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,-1,1,-1],.L [1,-1,0,1,-1],.N [0,2,5,6,4,7,3,1] [.L [-1,0,0,0,1],.L [-1,1,-1,0,2,-1],.L [1,-1,0,0,-1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1,1],.L [-1,1,0,0,1,-1],.L [-1,1,0,0,1,-1],.L [-1,0,1,1,-1],.L [-1,1,1],.L [1,-1,0,0,0,1],.L [1,0,0,-1,1],.L [-1,1,0,0,1,-1],.L [1,0,-1,-1,2,-1],.L [-1,0,1,0,-1,1],.L [-1,0,1],.L [1,0,-1,0,1,-1],.L [-1,0,1],.L [1,0,-1,0,1,-1],.L [1,0,-1,0,1,-1]],.L [1,-1,0,1,-1]],.L [1,0,-1],.L [1,-1],.N [0,5,3,7,2,4,1,6] [.L [-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,-1],.L [1,0,-1,1],.L [1,0,-1,0,1],.L [1,-1,0,0,1],.N [1,6,4,2,7,5,3,0] [.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,1],.L [1,-1],.L [-1,0,1,0,0,-1],.L [-1,0,1,0,0,-1],.L [-1,0,1,0,0,-1],.L [1,0,-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,0,0,-1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.L [1,-1],.L [1,0,0,-1,1],.L [-1,1,-1,1],.L [-1,0,0,1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,0,0,0,1]],.L [-1,1],.L [-1,0,0,1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1,0,0,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,1],.L [1,-1,0,1],.L [-1,1,0,-1]],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,1],.L [-1,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [-1,0,1],.L [1,0,0,-1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [1,-1,1]],.N [7,0,4,2,3,6,5,1] [.N [1,3,0,4,2,7,5,6] [.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,1,1,0,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,1,0,-1],.L [-1,1],.N [1,5,6,2,7,4,3,0] [.L [-1,0,0,1,-1],.L [1,-1,1,0,0,-1],.L [1,0,0,-1,1],.L [-1,1,0,0,0,1],.L [-1,0,0,1],.L [-1,1,-1,0,0,1],.L [-1,0,0,1,0,-1],.L [1,-1],.L [1,0,0,-1,0,1],.L [-1,0,1,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,1],.L [1,0,0,-1,0,1],.L [-1,0,1,0,1],.L [-1,1],.L [-1,0,1,0,1,-1],.L [-1,0,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,0,1]],.L [1,-1,-1,1,1],.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [1,0,-1,1,1]],.N [1,5,6,2,7,4,3,0] [.L [-1,0,1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [-1,1,1,-1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [-1,1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,1],.L [-1,1],.L [1,-1],.N [3,1,4,7,6,5,2,0] [.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,1],.L [-1,1,0,1,-1],.L [-1,0,0,1],.L [1,-1,0,0,1,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,1],.L [1,0,-1,-1,1,1],.L [-1,0,1,1,-1],.L [-1,1],.L [-1,0,0,1,-1],.L [-1,0,1,1,-1,-1],.L [1,0,-1,-1,1,1],.L [1,0,0,-1,1,1],.L [-1,0,0,1,0,-1],.L [-1,-1,1,1,0,-1],.L [1,1,0,-1,0,1],.L [-1,-1,0,1],.L [-1,0,0,0,1]],.L [-1,1],.L [-1,0,0,1]],.L [1,0,-1],.N [5,2,6,3,0,4,1,7] [.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [1,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [1,-1,0,1,-1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1],.L [1,-1,0,1]],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.N [7,2,5,3,0,4,1,6] [.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [1,-1,0,1,-1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1],.L [1,-1,0,1]],.L [1,-1],.L [-1,0,1],.N [0,5,7,6,3,1,4,2] [.L [-1,-1,1],.L [1,0,-1,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1,1],.L [-1,0,1,0,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,1,1,-1],.L [-1,0,1,0,-1],.L [1,0,-1,1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1,-1],.L [1,-1],.L [1,-1,0,1,-1]],.L [1,-1,0,1],.N [7,6,3,2,1,4,0,5] [.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [1,-1],.L [1,-1,1,0,-1],.L [-1,1,-1,1,1],.N [0,2,1,4,6,5,7,3] [.L [1,0,0,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1,0,-1,1,1],.L [1,-1,0,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1,0,1,-1,-1],.L [1,0,-1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [1,0,0,-1,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,0,0,1,-1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,1,1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1]],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.N [0,3,7,5,6,4,1,2] [.L [-1,0,0,0,1],.L [-1,1,-1,1],.L [1,0,0,-1,0,1],.L [-1,1,0,1,0,-1],.L [-1,0,0,1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,0,-1,1,1],.L [-1,1,0,1,-1,-1],.L [1,0,0,-1,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1,1,0,-1]]],.L [-1,0,1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,1,0,-1],.L [1,-1,1],.L [-1,1,-1]],.L [-1,1],.L [1,-1],.L [1,-1],.N [0,7,3,1,2,6,5,4] [.L [-1,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,1],.L [1,-1],.N [0,7,2,1,3,6,5,4] [.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,0,-1],.L [1,-1],.L [1,-1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [-1,0,1,-1]],.N [4,2,3,6,1,7,5,0] [.L [-1,0,0,1],.L [1,0,-1,0,1],.N [0,6,4,3,2,5,1,7] [.L [-1,1,-1,0,0,1],.L [-1,1,-1,0,1],.L [1,-1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.L [1,0,0,-1,0,1],.L [1,-1],.L [-1,0,1,1,-1],.L [1,-1,0,1,-1],.L [1,0,0,-1,0,1],.L [1,-1],.L [1,0,-1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,0,1],.L [1,0,-1],.L [1,0,0,-1,1],.L [-1,0,1],.L [1,1,-1,-1,1]],.L [1,-1],.L [-1,1,1,-1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [1,-1],.L [1,-1,-1,1,1],.L [1,0,-1],.L [1,0,-1,1],.L [-1,1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [-1,1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1,-1,1],.L [-1,1,0,-1,1],.L [1,0,0,0,-1],.N [1,6,7,5,2,3,4,0] [.L [-1,0,1,0,-1,1],.L [2,-1,-1,-1,2],.L [1,0,-1,-1,1,1],.L [1,0,-1,-1,1,1],.L [-1,0,1,1,-1],.L [-1,1,0,1,-1,-1],.L [1,-1,0,-1,1,1],.L [2,-1,-1,-1,0,2],.L [1,0,0,-1,0,1],.L [1,-1,0,-1,0,1],.L [-1,1],.L [-2,1,1,1,0,-2],.L [1,-1,-1,0,0,1],.L [-1,1,0,0,1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]]],.N [4,6,5,2,1,3,7,0] [.L [-1,0,1,-1],.L [-1,0,1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,-1],.L [-1,0,1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,-1],.L [1,0,-1],.L [1,0,-1,1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,1,-1,-1],.L [1,-1,1,0,-1],.L [-1,1,-1,1,1],.L [-1,0,0,1]],.L [-1,1],.N [4,0,2,1,3,5,7,6] [.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,1,-1,1,1],.L [1,0,-1],.L [1,-1,1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1],.L [-1,1,-1,1,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [-1,1],.L [-1,1],.L [1,0,-1,1],.N [6,2,5,1,7,0,4,3] [.L [-1,0,0,1,0,-1],.L [1,0,0,-1,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,-1],.L [1,0,0,-1,1],.L [1,-1],.N [4,1,5,0,7,3,2,6] [.L [1,0,0,0,-1,1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,1,-1,0,2],.L [-1,0,1,0,0,0,1],.L [1,0,0,-1,1,-1,-1],.L [1,0,0,0,0,0,-1],.L [-1,1],.L [1,0,-1],.L [1,-1],.L [1,0,0,0,-1],.L [1,-1,0,0,0,0,1],.L [1,0,-1],.L [-1,1,0,0,0,1,-1],.L [-1,0,0,0,1],.L [-1,0,1,0,-1,1,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,-1,1],.L [-1,0,0,1,-1,1],.L [-1,0,0,0,1,0,-1]],.L [-1,0,1,-1,1,1],.L [1,0,-1,1,-1,-1],.L [-1,1],.L [1,-1],.L [-1,0,1,-1,0,2],.L [-1,1,0,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,-1,1,0,-1],.L [-1,0,1,-1,1,1],.L [1,0,-1,1,0,-1],.L [1,0,-1,1,-1],.L [-1,0,0,0,1]],.L [-1,1],.N [4,2,1,7,6,5,0,3] [.L [-1,-1,1],.L [1,0,-1,1,0,-1],.L [1,1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1,1,0,-1],.L [-1,-1,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,-1,0,1],.L [1,0,0,-1,1],.L [-1,0,0,1,-1,1],.L [1,-1,0,0,0,-1],.L [-1,0,0,1,-1],.N [3,1,4,6,5,2,0,7] [.L [1,1,0,-1],.L [-1,0,-1,1],.L [1,0,0,0,-1,1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,-1,1],.L [1,0,0,0,-1,1],.L [1,0,1,-1],.L [-1,0,-1,1,0,0,1],.L [-1,1,-1,1],.L [-1,0,0,0,1,-1],.L [-1,0,-1,1],.L [1,-1,1,0,-1,0,1],.L [1,-1,1,-1,1,-1],.L [-1,0,0,0,1,0,-1],.L [-1,1,-1,0,1,0,-1],.L [1,-1],.L [-1,0,0,0,0,1],.L [1,-1],.L [-1,1,0,0,-1,1,1]],.L [-1,1,0,0,0,1],.L [1,0,0,-1,1],.L [1,0,0,-1,0,1],.L [1,-1,1,-1]],.L [-1,0,1,0,-1],.L [-1,0,1,-1]],.L [-1,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1,0,-1],.L [-1,1,0,-1],.L [-1,1,-1]],.N [0,7,4,1,5,3,6,2] [.N [1,5,6,2,4,7,3,0] [.L [-1,0,1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [1,-1,-1,1,1],.L [1,0,-1,0,1],.L [-1,1,1,0,-1],.L [-1,0,1,0,-1],.N [1,5,3,4,6,7,0,2] [.L [-1,-1,0,1],.L [-1,-1,1,1,0,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,-1,1,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,0,1,1,0,-1],.L [-1,0,1,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,1],.L [1,0,-1],.L [-1,1,0,0,1],.L [-1,1],.L [1,0,-1],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [1,-1,0,1,-1,-1]],.L [-1,0,1,0,-1],.L [-1,1,0,1],.L [-1,1],.L [-1,1,0,1,-1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [-1,0,0,1]],.L [1,0,0,-1],.N [1,3,6,5,4,0,7,2] [.L [1,1,-1,1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,1,0,1,-1],.L [1,-1,0,-1,1],.L [1,0,-1,1,1],.L [1,0,-1,1],.L [-1,1],.L [-1,1,0,1,-1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [-1,0,0,1]],.N [4,7,3,0,5,2,1,6] [.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1],.L [1,-1,1,-1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1],.N [6,1,4,0,7,3,2,5] [.L [-1,0,0,1,-1],.L [1,1,0,-1,1,-1],.L [1,1,0,-1,1,-1],.L [-1,-1,0,1,0,1],.L [-1,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,1,-1],.L [1,1,-1],.L [-1,0,1,0,1,-1],.L [-1,0,1,0,1,-1],.L [1,0,-1,1,-1],.L [1,0,0,0,-1],.L [-1,1,1,-1,1],.L [-1,0,0,0,1],.L [1,-1,-1,1,-1,1],.L [-1,1,0,0,1,-1]],.L [1,0,-1,1],.L [-1,-1,1,0,1]],.L [-1,1],.N [5,2,3,4,1,6,7,0] [.L [-1,0,0,1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,1,1,0,-1],.L [-1,1,0,1,-1],.L [1,-1,0,-1,1],.L [1,0,-1,0,1],.L [-1,1,0,1],.L [1,-1,0,-1],.L [1,-1],.L [1,0,-1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1],.L [1,0,0,0,-1],.N [0,5,7,6,4,2,1,3] [.L [1,-1],.L [1,-1],.L [1,-1,0,-1,1,1],.L [-1,1,0,1,0,-1],.L [1,-1,0,-1,1],.L [-1,1],.L [-1,1,0,1,-1,-1],.L [1,-1,0,-1,1,1],.L [-1,0,1,1,0,-1],.L [-1,0,1,1,0,-1],.L [-1,1,1,0,0,-1],.L [1,-1,-1,0,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,0,1],.L [1,0,-1],.L [1,1,-1,0,-1],.L [-1,0,0,0,1]]],.L [-1,1,-1],.N [5,7,3,2,4,0,6,1] [.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [-1,1,0,1,-1],.L [1,-1,0,-1,1],.L [-1,0,1],.L [-1,0,0,1],.L [-1,1,0,1,-1],.L [1,0,0,-1],.N [6,1,7,4,3,2,5,0] [.L [1,-1,0,0,1],.L [-1,1,0,0,-1,1],.L [-1,1,0,0,-1,1],.L [-1,1],.L [-1,0,0,1],.L [1,-1,0,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,1,1,-1],.L [1,-1,0,0,0,1],.L [-1,0,1,0,1,-1],.L [1,0,-1,0,-1,1],.L [-1,0,0,0,1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,0,1],.L [1,1,0,-1,-1,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,1,-1],.L [-1,0,1],.N [6,2,3,5,0,4,7,1] [.L [-1,0,0,0,1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [1,1,0,-1,0,1],.L [1,0,0,0,-1],.L [1,0,0,-1,0,1],.L [1,0,-1,0,-1,1],.L [-1,0,1,0,1],.L [-1,0,0,0,1],.L [1,-1,-1,1,-1],.L [1,-1,-1,1,-1],.L [1,0,-1],.L [1,-1],.L [-1,1,1,-1,1],.L [1,0,-1],.L [-1,1,1,-1,1],.L [1,-1,-1,1,0,-1],.L [-1,1,1,-1,0,1]],.L [1,0,-1,1],.L [1,0,0,0,-1]],.L [1,-1,1],.L [-1,1],.L [-1,1,-1],.L [1,-1,1],.L [1,-1,1],.L [-1,1],.N [0,6,4,1,7,5,3,2] [.L [-1,-1,1],.L [1,1,-1,1,-1],.L [1,1,-1,1,-1],.L [-1,0,1,-1,1],.L [-1,0,1],.L [-1,0,1,-1],.L [-1,0,1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.N [3,0,5,2,4,6,7,1] [.L [1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,0,1],.L [1,0,1,-1],.L [1,0,1,-1],.L [1,0,1,-1],.L [-1,0,0,1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,1,0,1,0,-1],.L [-1,0,-1,1],.L [-1,1,-1,1,0,-1],.L [1,-1,1,-1,0,1],.L [-1,1],.L [1,-1],.L [-1,1]],.L [-1,0,1,-1],.L [1,-1],.N [4,6,5,2,1,3,7,0] [.L [1,0,0,-1,1,1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [1,-1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,0,1],.L [-1,1],.L [-1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,0,0,1],.L [-1,1,0,-1,1,1],.L [1,-1,0,1,-1,-1],.L [-1,0,1],.L [-1,1,0,-1,1,1],.L [-1,0,0,0,1]],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.L [-1,1,0,1,-1],.L [-1,1,0,1,-1]],.L [1,-1,1],.L [1,-1,0,1],.L [-1,1,0,-1],.L [-1,1,0,-1],.L [-1,0,1]],.L [-1,1],.N [4,3,2,7,0,6,5,1] [.L [-1,0,1],.N [7,3,0,4,2,6,5,1] [.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,-1,-1,1,-1],.L [-1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,1,-1,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1,-1,1]],.L [1,0,-1],.N [5,2,6,3,0,4,1,7] [.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,-1],.N [3,2,7,6,0,5,1,4] [.L [-1,0,0,0,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1],.L [-1,-1,1,1],.L [-1,-1,1,1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,-1,-1,1],.L [1,1,-1,-1,1,-1],.L [-1,0,0,1],.L [-1,0,1,0,-1,1],.L [1,0,-1,0,1,-1],.L [-1,0,0,1],.L [1,0,0,-1,1,-1],.L [1,-1,0,0,1],.L [1,0,0,0,0,-1],.L [1,-1,0,0,1],.L [-1,1,0,0,-1]],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [-1,0,0,1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1],.L [1,-1,0,1]],.N [6,5,4,2,0,7,1,3] [.L [-1,1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [1,-1,0,1,-1],.N [6,0,7,2,3,4,1,5] [.L [-1,-1,1],.L [1,1,-1],.L [1,1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1,-1,1],.L [1,0,-1,1,0,-1],.L [-1,1,1,-1,0,1],.L [-1,0,0,0,1],.L [1,0,-1,1],.L [-1,0,1,-1,0,1],.L [1,-1,-1,1],.L [1,-1,0,1,-1],.L [-1,1,0,-1,1,1],.L [-1,1,0,0,0,1],.L [1,0,-1,1],.N [7,4,6,3,1,5,2,0] [.L [-1,0,0,1,0,-1],.L [1,0,0,-1,1],.L [-1,0,0,1,-1,0,1],.L [1,-1,1,-1,0,1],.L [-1,0,0,1],.L [1,-1,1,0,-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1,0,0,-1,0,1],.L [-1,1,0,0,1],.L [1,-1,1,0,-1,0,1],.L [-1,1,-1,0,1],.L [-1,1,-1,0,1],.L [1,-1,1,0,-1],.L [-1,1],.L [-1,1,0,-1,1,1],.L [1,-1,0,1,-1,-1],.L [1,0,-1],.L [-1,0,1,0,0,0,1],.L [-1,0,0,0,1]],.L [1,-1,0,0,1,-1]],.L [1,0,-1],.L [-1,1],.L [1,-1,0,1,-1],.L [1,-1],.L [-1,0,0,1],.N [2,0,6,3,1,7,4,5] [.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.N [3,5,4,1,7,0,2,6] [.L [1,1,1,-2,1,0,-1],.L [-1,-1,-1,2,-1,0,2],.L [-1,0,0,1,-1,0,1],.L [1,0,0,-1,1,0,-1],.L [1,0,0,-1],.L [-1,-1,0,1,0,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,0,-1,1],.L [-1,0,1,0,0,0,1],.L [1,0,0,-1,0,1,-1],.L [1,0,0,-1,1,1,-1],.L [-1,0,0,1,-1,0,1],.L [-1,0,1,0,0,0,1],.L [-1,1,1,0,0,-1],.L [1,0,0,0,0,0,-1],.L [1,-1,-1,1],.L [-1,1],.L [-1,0,1],.L [-1,1,1,-1,1,0,-1],.L [-1,0,0,0,1]],.L [1,0,-1],.L [1,1,-1],.L [-1,-1,1,0,0,1],.L [-1,0,1,-1,0,1],.L [1,0,-1,1,0,-1],.L [1,0,-1,0,1,-1],.L [1,1,-1],.N [7,2,0,5,1,4,3,6] [.L [-1,0,1],.L [-1,0,1],.L [1,-1,-1,1,-1],.L [-1,0,1,0,0,0,1],.L [1,0,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,-1,0,1,0,0,1],.L [-1,-1,-1,2,-1,0,2],.L [1,0,0,-1],.L [1,0,0,0,0,0,-1],.L [1,1,1,-2,1,1,-2],.L [-1,-1,-1,2,-1,0,2],.L [1,0,1,-1,0,0,-1],.L [-1,-1,-1,2,-1,-1,2],.L [-1,-1,-1,2,-1,0,1],.L [-1,0,-1,1,0,0,1],.L [1,0,0,-1,1],.L [1,-1],.L [1,0,1,-1]],.L [-1,0,1,-1,0,1],.L [1,1,-2,1,1,-1],.L [1,0,-1,1],.L [-1,0,1,-1,0,1],.L [-1,0,1,-1,0,1],.L [1,0,-1,1,1,-1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1]],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1],.L [-1,1,-1,0,1],.L [1,-1,1]],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.N [0,3,1,4,7,5,6,2] [.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,1,-1,0,1],.N [3,1,6,2,5,7,4,0] [.L [1,0,-1,1],.L [1,1,-2,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,-1,1,0,0,1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [1,-1,0,-1,1],.L [-1,0,0,1],.L [-1,0,1,0,0,-1],.L [1,-1,0,-1,1,1],.L [-1,1,0,1,0,-1],.L [-1,0,1,0,0,-1],.L [1,-1,0,0,0,1],.L [1,-1,1,-1],.L [-1,1,0,0,0,-1],.L [1,-1,1,-1],.L [-1,1,-1,1]],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1],.N [1,2,6,7,5,0,4,3] [.L [1,1,-1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,-1,0,-1],.L [-1,0,1,0,0,-1],.L [-1,0,1,0,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1,0,0,-1],.L [1,0,-1,0,1,1],.L [1,0,-1,0,1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,1,-1,0,-1],.L [-1,1,0,0,1],.L [-1,0,0,0,1]],.L [-1,1,0,-1],.L [-1,1,0,0,-1],.L [1,-1,0,1,1],.L [-1,1,0,0,-1],.L [-1,0,1]],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.N [4,3,7,2,0,6,1,5] [.N [7,5,6,0,3,4,1,2] [.L [-1,1,0,1,-1],.L [1,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1,0,-1,1,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,1,0,1],.L [-1,1,-1,1,0,1],.L [1,-1,1,-1,0,-1],.L [-1,0,0,0,1],.N [7,1,3,2,4,0,6,5] [.L [1,0,-1],.L [-1,-1,1,0,0,1,1],.L [-1,0,1,0,0,0,1],.L [1,0,-1,0,0,0,-1],.L [1,0,-1,0,-1],.L [-1,0,0,0,0,1],.L [1,0,-1,1,-1],.L [-1,0,1,-1,1,0,1],.L [-1,1,0,0,0,0,1],.L [1,0,-1,1,-1,0,-1],.L [-1,0,1,-1,1],.L [1,0,0,0,0,-1],.L [1,-1],.L [-1,0,1,0,1],.L [-1,0,0,0,0,1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,1],.L [-1,1,0,0,1,-1],.L [-1,0,0,0,1]],.L [1,-1,0,0,0,-1],.L [-1,1,-1,1,0,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,1,-1,1,0,1],.L [1,-1,1,0,0,-1],.L [1,-1,1,-1],.L [1,-1,1,-1,1,-1]],.N [5,1,4,0,7,3,6,2] [.L [-1,1,-1,1,-1,1],.L [1,-1,1,-1,1,-1],.L [-1,1,0,0,-1,2],.L [-1,1,0,0,0,1],.L [-1,1,0,1,-1,1],.L [1,0,0,0,0,-1],.L [1,-1,0,0,1,-1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [1,-1,0,0,1,-1],.L [1,-1],.L [1,0,-1],.L [-1,1,1],.L [1,0,-1,1,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1],.L [-1,0,1,0,1,-1],.L [-1,0,0,0,1]],.L [1,0,0,-1],.L [-1,1,0,1],.N [7,0,5,1,6,2,3,4] [.L [1,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,1,0,0,1],.L [-1,0,0,1,0,1],.L [-1,1],.L [1,0,0,0,0,-1],.L [1,0,0,-1,1,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.L [-1,1,-1,1],.L [-1,0,0,1,-1,1],.L [-1,1,-1,1,-1],.L [1,-1,1,-1,1],.L [1,-1,1,-1,1],.L [-1,1,-1,1,-1],.L [-1,1,-1],.L [1,-1,1],.L [-1,0,0,0,1],.L [-1,1,0,0,0,-1],.L [1,-1,1,0,0,1]],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.N [3,2,5,6,4,0,7,1] [.L [1,-1,1,0,0,1],.L [-1,1,0,0,0,-1],.L [1,-1,0,0,0,1],.L [1,0,0,-1],.L [-1,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [1,0,-1],.L [-1,1,0,0,-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1]],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,0,0,-1],.L [1,0,-1,1,-1],.L [-1,0,1,-1,1]],.L [-1,1],.L [1,-1,1,-1],.L [-1,1],.L [1,-1,1,-1],.L [-1,1,-1,1]],.N [1,7,0,2,5,3,6,4] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.N [3,6,2,7,0,5,1,4] [.L [-1,0,0,1],.L [-1,1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,1,0,-1],.N [7,6,4,2,0,5,1,3] [.L [1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1,-1,0,1],.L [1,0,0,-1,0,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,0,1],.N [6,5,1,4,0,2,7,3] [.L [1,0,0,0,-1,1],.L [1,0,0,0,-1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,1,1,0,0,-1,1],.L [-1,1,0,0,0,-1,1],.L [1,-1,0,0,0,1,-1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,1,0,-1],.L [1,0,0,-1],.L [1,0,0,0,0,0,-1],.L [1,-1],.L [-1,1,1,0,-1,0,1],.L [1,0,0,-1],.L [-1,1],.L [-1,1,1,0,-1,0,1],.L [-1,1,1,0,-1,0,1],.L [-1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,0,-1]],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,0,0,0,-1],.L [-1,-1,1,0,0,1],.L [1,1,-1]],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1,0,-1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,-1,0,1]],.L [1,-1],.L [-1,0,1],.N [4,0,7,5,1,2,6,3] [.L [1,-1,1,0,-1],.L [-1,1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,0,-1],.L [-1,1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,0,-1,1],.L [-1,1],.L [-1,0,1],.N [6,3,5,1,2,0,7,4] [.L [-1,0,0,1,0,-1],.L [-1,1,-1,0,0,1],.L [-1,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1,0,1,0,-1],.L [-1,1],.L [-1,0,0,0,1,1],.L [-1,1,1,-1,0,1],.L [1,-1,-1,1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,-1],.N [4,5,2,7,1,6,0,3] [.L [1,0,0,0,-1,0,1],.L [1,-1,0,0,0,0,1],.L [-1,1],.L [1,-1,0,0,-1,1,1],.L [-1,1,0,0,1,0,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,-1,0,0,0,0,1],.L [-1,1,0,-1,1,0,-1],.L [-1,1],.L [1,0,-1],.L [1,0,-1,0,0,1],.L [1,0,0,0,0,0,-1],.L [-1,0,1,0,-1,0,2],.L [1,0,0,0,0,0,-1],.L [1,0,-1,1,0,0,-1],.L [-1,0,0,0,0,1]],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1,1,0,-1]],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,-1,1,1],.L [1,1,-1,-1,1]],.L [1,0,-1],.L [-1,1,1,-1],.N [6,5,1,4,0,2,7,3] [.L [1,0,-1,1],.L [1,-1,0,1],.L [-1,1,0,-1,1],.L [1,0,-1],.L [1,-1,0,1,-1],.N [5,7,3,6,0,2,1,4] [.N [5,4,3,1,7,0,2,6] [.L [-1,0,1,0,0,1,-1],.L [1,0,-1],.L [-1,1,1],.L [-1,0,1,1,-1,0,1],.L [1,0,-1,0,0,-1],.L [-1,0,1,0,-1,1,1],.L [-1,0,0,1,-1,0,1],.L [-1,0,0,1,-1,0,2],.L [-1,0,0,1,-1,0,2],.L [1,0,0,-1],.L [1,-1],.L [-1,1,0,0,0,0,1],.L [-1,0,0,0,0,1,1],.L [-1,0,-1,1,0,0,1],.L [1,0,0,0,0,0,-1],.L [1,0,0,0,0,0,-1],.L [-1,0,-1,1,0,-1,2],.L [1,0,1,-1,0,1,-1],.L [1,0,1,-1,0,1,-1],.L [1,0,1,0,-1]],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,-1,1,0,-1,1],.L [1,1,-1,0,1,-1],.L [-1,-1,1,0,0,1],.L [-1,-1,1,0,0,1],.L [1,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,1,0,0,1],.L [1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [1,-1]],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,-1,0,1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.N [3,0,4,2,1,5,6,7] [.L [-1,0,1,-1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.N [2,7,1,6,5,4,3,0] [.L [1,0,-1,0,0,0,1],.L [-1,-1,1,0,1],.L [-1,0,0,0,1],.L [1,0,-1,0,-1,1,1],.L [-1,0,0,1],.L [-1,-1,0,1,0,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,0,-1,1],.L [-1,0,0,1,0,-1,1],.L [1,0,0,-1,0,1,-1],.L [1,0,0,0,-1,1],.L [1,-1,0,0,0,1],.L [1,-1,1,-1,0,1],.L [-1,1,-1,1,0,-1,1],.L [-1,0,0,1,0,-1],.L [-1,1,-1,1,0,-1],.L [1,0,1,-1,0,0,-1],.L [-1,1,0,0,0,0,-1],.L [-1,1,-1,1,-1,0,1],.L [-1,0,0,1,-1,0,1]],.L [1,0,-1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,-1,0,1,-1],.L [1,-1,0,0,0,1],.N [3,1,4,7,5,2,0,6] [.L [1,-1,1,-1,1,0,-1],.L [-1,0,0,1,-1,0,1],.L [-1,1,-1,1,-1,0,2],.L [1,-1,0,-1,1],.L [-1,1,0,1,-1,0,1],.L [1,0,-1,0,0,1],.L [-1,1,0,1,-1,-1,1],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1,0,1,-1],.L [-1,0,0,1,0,-1],.L [1,0,-1,0,0,0,1],.L [-1,0,1],.L [-1,0,0,1],.L [-1,0,1,0,0,0,-1],.L [1,1,-1,0,-1,0,1],.L [1,1,-1,0,-1,0,1],.L [1,0,0,0,-1,0,1],.L [1,0,0,0,-1,0,1],.L [-1,-1,1,0,1,0,-1]],.L [-1,0,0,1],.L [1,-1,0,-1,1,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,-1,1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1]],.L [-1,1,-1,0,2],.L [-1,0,0,1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,-1,0,1],.L [1,0,-1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1,0,-1],.N [7,6,2,0,5,3,4,1] [.L [-1,0,1,0,-1],.N [1,7,0,6,3,2,4,5] [.L [1,0,0,0,0,-1],.L [1,-1,0,0,1,-1],.L [1,-1,-1,1,0,-1],.L [-1,1,0,0,0,1],.L [-1,1,1,-1,0,2],.L [-1,1],.L [-1,1,1,-1,0,1],.L [1,-1],.L [1,-1,-1,1,0,-1],.L [-1,1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,-1,-1,1,0,-1],.L [-1,0,1,0,1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,0,0,-1,0,1]],.L [-1,0,1],.L [-1,0,1,1,-1],.L [-1,1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1,1,-1],.L [-1,1,0,1],.L [1,-1,0,0,-1],.L [1,0,-1,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1,0,0,-1],.L [-1,0,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,-1,0,2]],.N [7,0,3,4,2,6,1,5] [.L [-1,0,0,1],.N [3,4,2,0,7,1,5,6] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,-1,0,1],.L [-1,0,0,0,1],.L [1,-1],.N [5,0,2,6,3,1,4,7] [.L [-1,0,1,-1,1,0,-1],.L [1,0,0,0,-1,0,1],.L [-1,0,0,0,1,1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1,0,1],.L [1,0,0,0,0,-1],.L [1,0,1,-1,0,-1,-1],.L [1,0,0,-1,0,0,-1],.L [-1,1,0,1],.L [1,0,1,-1,0,-1],.L [-1,0,-1,1,0,1,1],.L [1,-1,1,-1],.L [1,-1,0,-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1,0,0,1],.L [1,0,0,-1],.L [-1,0,1],.L [1,-1,0,0,0,1]],.L [-1,1,-1,1],.L [1,-1,0,-1,1],.L [-1,1,-1,1,0,-1],.L [1,-1,1,-1,0,1],.L [-1,1,-1,1],.L [1,0,0,-1],.L [1,0,0,0,0,-1],.L [1,-1,1,-1,1],.L [-1,1,0,1,-1],.L [-1,1,-1,1,-1],.L [1,-1,0,-1,1,1],.L [1,0,0,-1,1]],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1,0,0,-1],.L [1,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1,0,0,-1],.L [-1,1,1],.L [-1,0,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,-1,0,1],.L [1,-1],.N [3,5,2,0,6,4,1,7] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1,-1],.L [1,0,-1,-1,0,1],.L [-1,0,1,1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,1,-1],.L [-1,1],.L [1,-1,0,1,0,-1]],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1,1]]],.N [7,6,5,2,0,4,3,1] [.N [1,7,0,6,3,2,4,5] [.L [1,0,0,0,-1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [1,-1,0,-1],.N [1,3,4,6,2,0,5,7] [.L [1,-1,1,0,1],.L [1,-1,0,0,1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,0,0,-1],.L [-1,1,0,0,0,-1],.L [-1,1,0,0,0,-1],.L [1,-1,0,0,0,1],.L [-1,0,0,1,1,-1],.L [1,0,-1,0,-1],.L [-1,0,0,1,0,-1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,0,1],.L [-1,-1,1,1,1],.L [-1,0,1,0,1],.L [1,1,0,-1,-1],.L [-1,0,1,0,1],.L [1,0,-1]],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1,0,-1],.L [1,-1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1,-1],.L [-1,0,1,1,-1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1]],.L [-1,1,0,-1],.N [4,5,1,6,0,7,2,3] [.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,0,0,0,-1],.L [1,-1,0,1,-1],.L [1,-1],.N [3,2,1,4,5,6,7,0] [.L [-1,0,0,0,1],.L [-1,1,-1,1,0,-1],.L [1,-1,1,-1,0,1],.L [1,-1,1,-1,0,1],.L [1,-1,0,-1,1,1],.L [-1,1,-1,1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,1,0,1,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,1],.L [1,-1,0,0,1],.L [-1,0,0,1],.L [-1,0,0,1,0,-1],.L [-1,0,0,1,0,-1],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,-1,0,0,1]],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [-1,1],.L [-1,1,1,-1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1,1,-1],.L [1,-1],.L [-1,0,1],.L [1,-1,0,1],.L [1,0,-1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1],.L [1,0,0,-1],.N [0,7,3,2,4,1,6,5] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.N [1,7,6,5,0,2,4,3] [.L [-1,1,0,0,-1],.L [-1,1,0,0,-1],.L [1,-1,1,0,1,-1],.L [-1,1,-1,0,0,1],.L [1,0,0,-1],.L [1,-1,1,0,1],.L [-1,1,-1],.L [1,-1,1],.L [-1,0,0,1],.L [-1,1],.L [-1,0,-1,1],.L [1,0,1,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,1,-1],.L [1,1,0,-1,-1],.L [1,0,0,-1,0,1],.L [-1,-1,1,1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1,0,1,-1]],.L [-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1],.N [0,3,4,2,1,6,5,7] [.L [1,0,-1],.L [1,0,0,0,-1],.L [-1,0,1,0,1],.L [1,-1],.L [1,0,0,-1],.L [-1,0,1,0,1,-1],.L [1,0,-1],.L [-1,1],.L [-1,0,1,1,0,-1],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,-1,1],.L [1,0,0,-1,0,1],.L [-1,1,-1,0,0,1],.L [1,0,0,-1,1],.L [1,-1,1,0,1,-1],.L [-1,1,-1]],.L [-1,1,1,0,-1],.L [-1,1,0,1,-1],.L [1,-1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1]]],.L [-1,1],.L [1,0,-1],.N [1,7,6,0,4,2,3,5] [.N [5,2,6,3,0,4,1,7] [.L [-1,0,1,0,-1],.L [1,-1,0,-1,1],.L [1,0,0,-1],.L [-1,0,1,1,-1],.L [1,0,-1],.L [-1,1,0,1,-1],.L [1,0,0,-1],.L [-1,0,1,1,-1],.L [1,0,-1],.L [1,-1,0,-1],.L [-1,0,0,1],.N [2,5,0,3,1,6,4,7] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,-1,0,-1],.L [1,0,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,0,-1],.N [5,2,3,6,1,4,0,7] [.L [1,-1,1,0,0,-1,1],.L [1,-1,0,0,0,0,1],.L [1,-1,1,0,-1,0,1],.L [1,-1,0,0,-1,0,2],.L [-1,1,0,0,1,0,-1],.L [-1,0,0,1,0,1,-1],.L [1,0,0,-1,0,-1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,-1,0,-1],.L [1,-1,0,0,0,0,1],.L [-1,0,1],.L [-1,0,1,0,0,0,1],.L [-1,0,1,1],.L [1,0,0,0,-1,1],.L [-1,0,0,0,1],.L [1,1,-1,-1,0,0,-1],.L [1,0,0,0,0,0,-1],.L [1,1,-1,-1,0,0,-1],.L [1,1,-1,0,0,0,-1]],.L [-1,1,0,0,0,1],.L [1,-1,-1],.L [1,0,0,0,0,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,1,1],.L [1,0,-1],.L [-1,1],.L [1,-1,-1,0,0,1],.L [1,0,0,-1,1],.L [1,0,-1],.L [-1,0,1]],.L [-1,0,1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,0,0,0,-1],.N [3,0,4,1,2,7,6,5] [.L [1,-1,1],.L [-1,1],.L [-2,1,-1,1,1],.L [1,-1],.L [1,0,-1,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,0,1],.N [5,1,2,4,0,7,3,6] [.L [1,-1,1,0,0,0,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,0,0,1],.L [-1,1],.L [-1,0,0,0,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,0,0,-1,0,-1],.L [1,0,0,1,-1],.L [1,-1],.L [-1,0,1,0,0,1,-1],.L [2,0,-1,-1,-1,-1,2],.L [1,0,-1,0,0,0,1],.L [1,0,-1,0,0,0,1],.L [1,1,-1,0,-1,0,1],.L [2,0,-1,-1,1,-1],.L [-1,-1,1,1,0,1,-1],.L [-1,0,0,1,0,1,-1]],.L [-1,0,1,1,0,-1],.L [1,0,-1,-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1,-1],.L [-1,0,1,0,1,-1],.L [-1,0,1]],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,-1]],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [1,-1],.N [5,1,6,4,0,7,2,3] [.N [1,4,2,3,6,0,5,7] [.L [1,0,1,-1],.L [1,0,1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,0,-1],.L [-1,0,0,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,1,-1],.L [-1,1,0,0,1],.L [1,-1,-1,0,-1,1],.L [-1,1,0,0,1,-1],.L [1,0,0,0,-1],.L [1,-1,0,0,-1,1],.L [-1,1,1,0,1,-1],.L [-1,0,0,0,1],.L [1,-1,0,0,-1,1],.L [1,-1,-1,1,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1]],.L [1,0,-1,1],.L [-1,0,1],.N [5,1,2,4,0,7,3,6] [.L [1,-1,1],.L [1,-1,1],.L [-1,1,-1,0,1],.L [1,-1],.L [1,-1,1,0,-1],.L [1,0,1,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,1,-1,0,1],.L [1,-1,0,0,-1,1],.L [1,0,0,-1,0,1],.N [0,2,6,1,3,5,4,7] [.L [1,0,1,-1,-1],.L [-1,0,0,0,1],.L [1,1,0,0,-1,-1],.L [1,1,-1,0,0,-1],.L [1,0,-1,1,0,-1],.L [1,0,0,0,-1,0,1],.L [-1,-1,0,0,1,1],.L [-1,-1,1,0,0,1],.L [1,1,-1,1,-1,-1,1],.L [-1,0,1,0,0,1,-1],.L [1,1,-1,0,0,-1,1],.L [-1,-1,1,0,0,1],.L [-1,-1,2,-1,0,1,-1],.L [-1,0,1],.L [1,1,-1,1,0,-1],.L [1,0,-1,1],.L [1,0,-2,1,1,-1,1],.L [-1,0,1,-1,0,1,-1],.L [-1,0,2,-1,-1,1,-1],.L [-1,0,1,0,0,0,-1]],.L [-1,1,0,0,1,-1],.L [-1,1,0,0,1,-1],.L [1,0,-1],.L [1,-1,0,1,-1],.L [1,0,-1],.L [-1,1,0,-1,1],.L [1,0,-1],.L [-1,0,1]],.L [1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,1,1,0,-1],.L [-1,1,0,1],.L [1,-1],.N [1,3,2,6,0,4,7,5] [.L [-1,0,0,0,1],.L [-1,-1,0,1,1],.L [1,1,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,1,0,-1,-1,1],.L [-1,-1,1,1,1,-1],.L [-1,0,0,1,1,-1],.L [-1,0,1,0,1],.N [4,3,5,7,1,6,0,2] [.L [-1,1,0,-1],.L [-1,2,0,-1,-1,-1,1],.L [1,-2,0,1,1,1,-1],.L [-1,1,0,0,0,-1,1],.L [1,-1,0,0,0,1,-1],.L [-1,1,0,0,-1,0,1],.L [-1,1,0,0,-1,0,1],.L [-1,1,-1,0,0,0,1],.L [1,-1,1,0,0,0,-1],.L [1,-1],.L [-1,1,0,0,-1,-1,2],.L [1,-1,0,0,0,1],.L [-1,1,0,0,0,-1,1],.L [1,-1,0,0,0,1,-1],.L [-1,0,0,1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1,0,0,1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,1],.L [1,1,0,-1,-1,-1,1]],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,1,1,0,-1],.L [1,0,-1,-1,0,1],.L [1,0,0,-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [1,-1,0,0,1]],.L [1,0,0,-1],.L [1,-1],.L [1,0,0,-1],.L [-1,0,0,1]],.N [3,7,2,0,6,4,5,1] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [1,0,-1,1],.N [5,6,4,3,7,0,2,1] [.L [-1,1],.L [-1,1,0,0,1,-1],.L [-1,1,1,-1,1],.L [1,-1,-1,1,-1],.L [-1,1,1,0,1,-1],.L [-1,0,0,1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,-1,-1,1,-1,1],.L [-1,1,1,-1,1],.L [1,0,-1,0,-1,1],.L [-1,1,0,0,1],.L [-1,0,1,-1,1,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1]]],.L [-1,1],.L [-1,1,1,-1],.N [6,4,1,5,0,2,7,3] [.L [1,0,-1,1],.L [1,-1,0,1],.L [-1,1,0,-1,1],.L [1,0,-1],.L [1,-1,0,1,-1],.N [7,5,6,0,3,4,1,2] [.L [-1,0,1,0,-1],.L [1,1,-1,0,1,-1],.L [1,0,-1,1,0,-1],.L [-1,0,1],.L [1,0,-1,0,1,-1],.L [1,1,-1,0,1,-1],.L [1,0,-1,1,0,-1],.L [-1,0,1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,0,0,1],.N [0,3,4,5,6,1,7,2] [.L [-1,1],.L [-1,1,1,0,-1,1],.L [1,-1],.L [-1,1,1],.L [1,0,0,-1,0,1,-1],.L [1,-1,-1,0,1],.L [-1,1,1,0,0,0,-1],.L [1,-1,-1,0,0,0,1],.L [-1,0,0,1,0,-1,1],.L [-1,0,0,1],.L [-1,0,0,1,0,-1],.L [1,0,-1],.L [-1,0,0,1,0,-1,1],.L [1,1,0,-1,-1,1],.L [-1,0,1],.L [1,0,0,-1,0,1],.L [-1,-1,0,1,0,0,1],.L [-1,0,-1,1,0,-1,1],.L [-1,-1,-1,1,1,-1,1],.L [1,1,0,-1]],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,1,0,0,1],.L [1,-1],.L [1,-1,0,0,-1,1],.L [1,-1,1,-1,-1,1]],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,-1,0,1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.N [4,5,7,1,2,6,0,3] [.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,1],.L [1,-1,0,-1,1,1],.L [1,0,-1,0,1,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [1,-1,0,0,0,1],.N [7,1,3,0,4,5,6,2] [.L [1,-1,1,-1,1,0,-1],.L [-1,1,-1,1,-1,0,2],.L [1,-1,1,-1,1,0,-2],.L [-1,0,0,1,-1,0,2],.L [1,0,0,-1,0,1,-1],.L [1,0,0,0,0,0,-1],.L [1,0,1,-1,0,0,-1],.L [-1,-1,0,1,0,0,1],.L [-1,0,-1,1,0,0,2],.L [1,0,0,-1],.L [-1,0,-1,1,0,0,1],.L [-1,-1,0,1,0,0,1],.L [1,0,1,-1,0,0,-1],.L [-1,0,0,1],.L [1,1,0,-1,0,1,-1],.L [-1,-1,0,1,1,-1],.L [1,1,-1,0,-1,0,1],.L [-1,0,0,1,0,-1],.L [1,0,0,0,-1,0,1],.L [-1,0,0,0,1,0,-1]],.L [-1,0,0,1],.N [3,7,6,5,1,4,2,0] [.L [-1,1,0,0,0,0,-1],.L [-1,1,0,1,-1,-1],.L [1,-1,0,-1,1,1],.L [-1,0,0,1,0,-1,1],.L [-1,0,0,1],.L [-1,0,0,1,0,-1],.L [1,-1,0,0,0,1],.L [-1,0,0,1,0,-1,1],.L [1,0,-1,0,-1,1,1],.L [1,0,0,-1,0,1,-1],.L [1,-1,0,0,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,-1,0,1,0,0,1],.L [-1,-1,1,0,1],.L [1,1,-1,0,-1],.L [1,0,0,0,-1,0,1],.L [-1,0,0,0,1],.L [1,1,0,0,-1,-1]],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,0,1,1],.L [1,0,0,-1,0,1],.L [1,0,0,0,-1],.L [-1,-1,1,0,0,1]],.L [-1,1,-1,0,2],.L [-1,0,0,1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [3,6,2,5,0,4,1,7] [.L [-1,0,0,1],.L [-1,1],.L [1,0,0,-1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,1,0,-1],.N [3,4,5,6,1,2,0,7] [.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,0,-1],.L [-1,0,1,0,-1,1],.L [1,0,-1,0,1,-1],.L [-1,0,1,1,-1],.L [1,0,0,-1],.L [-1,1,1,0,-1,1],.L [-1,1,0,0,-1,1],.L [-1,1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1]],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,0,1,-1],.L [1,-1,0,1,-1],.L [-1,1,0,-1,2],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1]],.L [-1,0,1]],.L [1,0,-1],.L [1,0,-1],.N [5,0,3,1,2,4,7,6] [.L [-1,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,-1,-1],.N [1,5,6,4,2,7,3,0] [.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [-1,0,1],.L [-1,0,1,1,-1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,0,1,1,-1],.L [-1,0,1,1,-1],.L [1,0,-1,-1,1],.L [-1,0,1,1],.L [-1,1,0,0,-1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,1,1],.L [-1,1,1],.L [1,-1,-1],.L [-1,0,1],.L [1,-1,-1,1],.N [5,4,6,2,1,3,7,0] [.L [-1,0,1],.L [-1,0,1,1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,-1],.L [-1,0,1,1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,-1],.L [1,0,-1,-1],.L [1,0,-1],.L [1,0,-1,-1,1],.L [-1,1],.L [-1,0,1,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,1,0,-1],.L [-1,1],.L [-1,1,-1,0,1],.L [-1,0,0,1]],.L [-1,1,1],.L [1,-1],.N [5,4,6,3,1,2,7,0] [.L [-1,0,1],.L [-1,0,1,1,-1],.L [1,0,-1],.L [-1,0,1,1],.N [6,0,4,2,7,3,1,5] [.L [1,0,0,-1],.L [1,0,0,-1,-1,1],.N [7,0,6,4,5,1,3,2] [.L [-1,1,1,-1,-1,-1,1],.L [-1,1],.L [1,-1,-1,1,1,1,-1],.L [-1,1,1,-1,0,-1,1],.L [1,0,-1],.L [-1,1,0,-1,1],.L [1,-1,-1,1,1,1,-1],.L [-1,0,0,0,1,0,1],.L [1,0,-1,1,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1,-1,1],.L [-1,0,1],.L [1,0,-1,0,1,1,-1],.L [-1,-1,1,0,0,0,1],.L [-1,-1,0,1,1,1],.L [1,1,-1],.L [-1,-1,1,0,0,1],.L [1,1,0,-1,0,-1]],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,-1,1,1,1],.L [1,0,-1],.L [1,0,-1,0,-1,1],.L [-1,0,1,0,1],.L [1,-1,0,1,0,-1],.L [1,0,-1,0,0,1],.L [-1,0,1,0,1,-1],.L [1,0,-1],.L [-1,1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,1,0,-1,0,1],.L [1,-1,0,1,1,-1],.L [1,-1,0,1,1,-1],.L [1,-1,1]],.L [-1,0,1,1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1],.L [1,0,-1,-1,1],.N [0,3,7,1,2,5,4,6] [.L [-1,0,0,0,1],.L [-1,1,0,-1,0,1],.L [-2,1,1,-1,1,1],.L [1,-1,0,1,0,-1],.L [-1,0,1,0,1],.L [1,-1,0,1,1,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [1,-1],.L [2,-1,-1,1,1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.N [6,5,4,2,3,1,7,0] [.L [-1,0,0,0,1],.L [1,-1,0,0,-1,0,1],.L [1,0,0,0,-1,-1,1],.L [-1,1,0,0,1,1,-1],.L [-1,1,0,0,1,1,-1],.L [1,-1,1,0,-1,-1,1],.L [-1,1,0,0,0,1,-1],.L [1,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,0,1,1,-1],.L [1,0,0,0,-1,-1,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,0,0,1],.L [-1,0,1],.L [-2,0,1,1,-1,1,1],.L [1,0,-1,0,1,1,-1],.L [-1,0,1,0,-1,0,1],.L [1,0,0,0,0,0,-1]],.L [1,0,-1],.L [1,0,0,-1],.L [-1,-1,1,1,1,-1],.L [-1,0,0,1,1,-1],.L [-1,0,0,1]],.L [-1,0,1,1],.L [-1,0,0,1],.L [1,-1],.L [-1,0,0,1,1],.L [-1,1],.L [1,-1,1,0,-1],.L [-1,1,-1,0,1]],.L [1,-1],.N [3,0,7,1,2,6,4,5] [.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,0,0,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [1,-1,0,0,-1],.L [1,-1],.N [5,0,2,1,3,6,7,4] [.L [-1,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [-1,1,-1,1,1,-1],.L [1,-1],.L [-1,0,0,1,1],.L [-1,0,-1,1,1],.L [-1,1],.L [1,0,0,-1],.N [6,1,3,2,7,0,4,5] [.L [-2,1,0,-1,1,1],.L [-1,0,1,-1,1,1,-1],.L [1,0,-1],.L [1,-1,0,0,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,0,0,1],.L [1,0,-1],.L [-2,1,0,1,-1,1,2],.L [1,0,0,-1,0,0,-1],.L [1,0,0,-1,0,0,-1],.L [-2,1,0,1,-1,1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,0,1],.L [-1,1,-1,1,0,0,1],.L [-1,1,-1,1,0,0,1],.L [1,0,1,-1,0,0,-1]],.L [-1,0,0,1,1,-1],.L [-1,0,0,1]],.L [-1,1,1],.L [-1,1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1,-1],.L [-1,0,1,1,-1],.L [-1,0,1]],.L [-1,1,1,-1],.L [-1,1]]]
def c_k8_m2_p2_no3 : Cert := .N [6,1,7,3,0,2,4,5] [.N [0,2,1,4,3,7,6,5] [.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [1,-1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1,0,1],.L [-1,1]],.L [1,0,-1],.L [1,-1,-1],.L [1,-1,-1],.L [-1,1,1],.L [1,-1,-1],.L [1,-1,-1],.L [1,-1,-1],.L [-1,1,1],.L [1,-1],.N [6,2,4,3,0,7,1,5] [.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,0,-1,-1],.L [-1,0,1,1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1,1],.L [-1,1,0,1],.L [-1,1,-1,1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,-1,1]],.L [-1,1,1],.L [1,-1],.N [6,4,5,0,7,2,1,3] [.L [-1,1],.L [1,-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1],.L [-1,1],.L [1,0,0,-1],.L [1,0,-1,-1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,1,1]]]
def c_k8_m2_p2_d3 : Cert := .N [0,4,1,6,3,5,7,2] [.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1,0,-1],.L [-1,1,1,1],.L [-1,1,1,1],.L [1,-1],.N [3,1,2,4,0,5,7,6] [.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,0,1,1,1],.N [6,4,1,5,2,7,0,3] [.L [1,0,-1,0,1],.L [-1,0,0,1,0,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1],.L [-1,1,-1,1,1,1],.L [-1,0,0,1,1,1],.L [-1,0,-1,1,1,1],.N [3,0,6,2,5,7,4,1] [.L [-1,0,-1,0,1,1,1],.L [-1,0,0,0,0,1,1],.L [1,0,1,0,-1,-1,-1],.L [1,-1,1,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [-1,0,0,-1,1,1,1],.L [1,0,0,1,-1,-1,-1],.L [1,0,0,1,-1,-1,-1],.L [-1,0,0,-1,2,1,1],.L [1,-1,0,0,-1],.L [-1,0,0,-1,1,1,1],.L [-1,1],.L [1,-1,0,0,-1,0,1],.L [-1,1,0,0,1],.L [1,-1,0,0,0,0,1],.L [-1,1],.L [1,-1],.L [-1,0,0,0,1],.L [1,-1,0,-1,0,1,1],.L [-1,1,0,1,-1,-1]],.L [-1,0,-1,1,1,2],.L [1,0,0,0,-1,-1],.L [-1,0,-1,1,1,1],.L [1,0,1,-1,-1,-1],.L [-1,0,-1,1,2,1],.L [-1,0,-1,1,1,1],.L [-1,0,0,0,1,1],.L [1,1,0,0,-1,-1]],.L [-1,0,0,1,1],.L [-1,-1,1,1,2],.N [1,2,7,4,6,3,5,0] [.L [-1,1,0,-1],.L [1,-1,-1,1,1,1],.L [-1,1,1,-1,0,-1],.L [1,-1,-1,1,0,1],.L [-1,1,1,0,0,-1],.L [-1,1,0,0,0,-1],.L [-1,1,0,0,0,-1],.L [-1,1,1,-1,0,-1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,1,1,-1,-1,-1],.L [-1,0,1],.L [-1,0,0,1,1],.N [5,7,4,3,0,2,6,1] [.L [-1,0,1,0,0,0,-1],.L [1,-1,0,0,0,0,1],.L [-1,1],.L [-1,1,1,0,-1,0,-1],.L [1,-1],.L [-1,1,1,1,-2,-1,-2],.L [1,-1,0,0,1],.L [1,0,-1,-1,1,0,1],.L [1,-1],.L [-1,0,1,1,-1],.L [1,-1,0,0,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,0,-1,-1],.L [-1,0,0,-1,1,1,1],.L [-1,0,0,0,0,1,1],.L [1,1,0,0,-1,-1,-1]],.L [1,0,-1,0,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,-1,-1,2,2,2],.L [-1,0,-1,1,1,1]],.L [-1,0,1,1,1],.L [1,1,-1,-1,-1],.L [1,1,-1,-1,-1],.L [1,1,-1,-1,-1],.L [-1,-1,2,1,1],.L [1,0,-1],.N [2,1,6,4,0,3,7,5] [.L [-1,-1,0,1,1,1],.L [1,0,-1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [-1,1,1,-1,1],.L [1,0,-1,0,1],.L [-1,0,0,1,0,1],.L [1,0,-1],.L [1,-1,-1,1],.L [-1,1,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,1,1,-1],.L [1,-1,-1,0,0,1],.L [1,-1,-1,1,0,1],.L [1,-1,-1,1,0,1],.L [-1,1,0,0,1],.L [1,-1,-1,1,0,1],.L [1,-1],.L [-1,1,1,-1,0,-1]],.L [-1,0,1,0,1],.L [-1,-1,1,1,1],.N [5,6,2,0,7,1,3,4] [.L [-1,0,-1,1,1,1],.L [1,0,1,-1,-1,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,1,1],.L [-1,0,-1,1,1,1],.L [1,-1],.L [1,-1,-1,1],.L [1,-1,-1,1],.L [-1,1,1,-1,1],.L [-1,1,0,-1,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [1,-1,-1,1,0,1],.L [-1,0,1],.L [-1,0,1]],.L [-1,0,1]],.L [-1,1,0,1],.N [4,7,1,5,3,0,2,6] [.L [-1,1,-1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [-1,0,1,1,1],.L [-1,1,-1],.L [1,-1,1],.L [-1,1,-1,0,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [1,-1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.N [5,0,2,1,6,3,7,4] [.L [1,-1],.L [-1,0,0,0,1,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,0,0,-1],.L [1,1,0,-1,-1,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [1,1,-1,0,-1,-1],.L [-1,-1,0,1,1,1],.L [-1,0,0,0,1,1],.L [1,1,-1,0,-1],.L [1,1,-1,0,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1,-1],.L [1,0,-1,0,0,1],.L [-1,0,1,-1]],.L [-1,0,0,1,1],.L [1,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,1,-1,-1,-1]],.L [-1,1,1,1],.N [6,5,3,4,0,2,7,1] [.L [-1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [-1,0,1,1,1],.L [1,0,-1],.L [-1,-1,1,1,1],.L [-1,-1,1,2,1],.L [-1,-1,1,2,1],.L [-1,0,1,1,1],.N [4,0,5,1,2,7,3,6] [.L [-1,0,-1,1,1,1],.L [-1,0,0,1,0,1],.L [-1,0,-1,1,1,2],.L [-1,0,-1,1,1,2],.L [-1,0,0,1,1,1],.L [1,0,0,0,0,-1],.L [-1,-1,-1,1,2,2],.L [-1,-1,-1,1,2,2],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,-1,0,1,1,1],.L [-1,-1,0,1,1,1],.N [0,2,5,1,4,3,7,6] [.L [-1,0,0,-1,1,1,1],.L [-1,0,-1,-1,1,2,2],.L [-1,0,0,-1,1,1,2],.L [-1,0,0,0,1,1,1],.L [1,-1,-1,0,0,1],.L [-1,0,-1,0,1,1,1],.L [-1,0,0,-1,1,1,1],.L [1,0,0,0,-1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,0,0,0,-1],.L [1,-1,-1,0,0,1,1],.L [-1,1,1,0,0,-1],.L [1,-1,-1,-1,0,2,1],.L [-1,0,1],.L [1,-1,-1,0,0,1,1],.L [1,-1,-1,-1,0,2,1],.L [-1,1,1,0,0,-1,-1],.L [-1,0,1,1,0,0,-1],.L [-1,0,0,1]],.L [-1,-1,0,1,2,1],.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,1]],.L [-1,0,0,1,1],.N [2,1,5,4,0,3,7,6] [.L [-1,-1,-1,1,2,2],.L [-1,0,-1,1,1,1],.L [-1,0,-1,1,1,2],.L [-1,0,0,1,1,1],.L [-1,1,0,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [1,-1,-1,0,1],.L [1,-1,-1,0,1],.L [-1,0,-1,1,1,1],.L [-1,0,-1,1,1,1],.L [-1,1],.L [-1,1,1,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1,-1,0,1,1],.L [-1,1,1,-1,-1],.L [1,-1,-1,0,1,1],.L [-1,1,1,0,-1,-1]],.L [1,0,0,-1,-1],.L [-1,-1,1,1,1],.L [-1,-1,1,1,1],.N [3,5,0,4,6,2,7,1] [.L [-1,-1,-1,1,2,2],.L [-1,0,-1,1,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,-1,1,1,1],.L [1,0,0,-1],.L [1,0,1,-1,-1,-1],.L [1,-1,0,-1,0,1],.L [-1,1,0,1],.L [1,0,0,-1],.L [-1,0,-1,1,1,1],.L [-1,1],.L [1,-1],.L [1,0,0,-1],.L [1,-1,0,0,0,1],.L [1,-1,-1,0,1,1],.L [-1,1,0,0,0,-1],.L [1,-1,-1,0,1,1],.L [1,-1,0,0,0,1]],.L [1,1,0,-1,-1],.L [-1,0,0,1,1],.N [1,6,7,2,5,3,4,0] [.L [1,-1,-1,0,1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,1],.L [-1,1,0,1,1],.L [-1,1],.L [1,-1,0,-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,1],.L [1,0,0,0,-1],.L [-1,1,-1,1,1],.L [-1,0,-1,1,2,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,-1,1,2,1],.L [1,0,0,-1],.L [-1,0,-1,1,1,1],.L [1,1,0,0,-1,-1]]],.N [2,4,5,0,6,7,1,3] [.L [-1,-1,1,1,1],.L [1,1,-1,-1,-1],.L [-1,-1,2,1,1],.L [-1,-1,2,1,1],.L [-1,0,1,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.L [-1,0,1,1,1],.L [1,0,-1],.N [1,3,4,5,2,0,7,6] [.L [-1,-1,0,1,1,1],.L [1,0,-1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1,0,0,-1],.L [1,-1,0,0,-1],.L [-1,0,-1,1,1,1],.L [1,0,1,-1,-1,-1],.L [1,-1,1,-1,-1],.L [-1,1,-1,1,1,1],.L [-1,0,-1,1,1,1],.L [-1,1,-1,0,1,1],.L [1,-1],.L [-1,1,-1,0,1,1],.L [-1,1,-1,0,1,1],.L [-1,1]],.L [-1,0,1,0,1],.L [-1,1,0,0,1],.N [1,7,3,6,0,5,4,2] [.L [1,0,-1,1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,0,0,1,1,1],.L [1,-1,-1,1,0,1],.L [-1,1,0,0,1],.L [1,-1,-1,0,0,1],.L [1,-1,0,-1],.L [-1,1,0,1,1],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,-1,2,1,1],.L [1,0,0,-1],.L [1,0,1,-1,-1,-1],.L [-1,0,-1,1,1,1]],.L [1,0,0,0,-1],.N [0,7,3,4,6,1,5,2] [.L [1,-1,0,0,0,1],.L [1,-1,1,-1],.L [-1,1,-1,1,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,-1,0,-1,0,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.L [1,0,-1,0,1],.L [1,0,-1],.L [-1,-1,1,0,1,1]],.N [3,4,5,1,6,2,7,0] [.L [1,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1,1,1],.L [-1,1,0,1,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.L [-1,1,-1,1,1,1],.L [1,-1,1,-1,-1,-1],.L [1,0,-1,0,1],.L [1,0,-1],.L [-1,1,0,0,1],.L [-1,1,-1,1,1,1],.L [1,-1],.L [1,-1],.L [-1,1,-1,1,1,1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [-1,1,-1,0,1,1]],.L [-1,1],.L [1,-1,1]],.N [5,7,3,1,2,6,0,4] [.L [1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1,0,-1],.L [1,-1,1],.L [-1,0,0,1,1],.L [1,-1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.N [2,4,6,0,5,3,7,1] [.L [-1,1],.L [1,0,1,-1,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,1,0,-1,-1,-1],.L [1,1,0,-1,-1,-1],.L [-1,0,1,0,0,1],.L [1,0,0,-1],.L [-1,-1,0,1,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,-1,0,1,1,1],.L [1,1,-1,0,-1],.L [1,1,-1,0,0,-1],.L [1,1,-1],.L [-1,0,1],.L [1,0,-1,1]],.L [-1,0,0,1,1],.L [1,0,-1,0,-1],.N [1,3,7,6,2,5,0,4] [.L [1,0,-1,1],.L [-1,0,1],.L [-1,1,1,-1],.L [1,0,-1],.L [-1,1,1],.L [1,0,-1,0,0,1],.L [1,-1,-1,1,0,1],.L [-1,1,1,0,0,-1],.L [1,-1,-1,0,0,1],.L [-1,0,0,1,1,1],.L [-1,1],.L [1,-1,-1,0,1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1],.L [1,0,1,-1,-1,-1],.L [1,0,0,-1]],.L [1,1,-1,-1,-1],.L [1,0,-1]],.N [4,6,2,5,1,7,0,3] [.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,1],.L [-1,0,1,1,1],.L [1,0,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1],.L [1,-1],.N [0,5,4,3,6,1,7,2] [.L [1,0,0,-1],.L [1,1,0,-1,-1,-1],.L [1,1,0,-1,-1,-1],.L [-1,0,0,1,1,1],.L [-1,-1,1,1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,0,1],.L [1,1,-1,-1],.L [1,0,-1],.L [-1,-1,0,1,1,1],.L [-1,-1,0,1,1,1],.L [-1,-1,1,0,0,1],.L [1,0,-1],.L [1,1,-1],.L [-1,-1,1,0,0,1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [-1,0,1,-1]],.L [1,-1,0,1],.N [1,7,2,6,5,0,4,3] [.L [1,-1,0,0,0,1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,0,0,-1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,-1,0,-1,0,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [-1,1,-1,1,1],.L [-1,1,-1,1,1],.L [-1,0,-1,1,2,1]],.L [1,-1],.L [-1,1,0,-1],.L [1,-1,0,1],.N [2,1,4,6,7,5,0,3] [.L [1,1,-1,0,0,-1],.L [1,1,-1,0,0,-1],.L [1,1,-1,0,0,-1],.L [-1,0,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [1,0,0,-1,0,-1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,-1,0,-1,0,1],.L [1,0,-1,0,1,1],.L [1,0,-1,0,1],.L [-1,1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.L [-1,1,-1,1,1]],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.N [1,5,2,4,3,7,6,0] [.L [1,1,-1],.L [-1,-1,0,1,1,1],.L [1,0,0,-1,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1,0,-1],.L [-1,1],.L [1,-1,0,-1,0,1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [-1,1]]],.L [1,-1],.N [6,1,7,3,0,2,4,5] [.N [0,3,7,6,2,5,4,1] [.L [-1,0,1,-1,0,1],.L [1,0,-1],.L [1,-1,0,0,-1],.L [1,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [-1,0,1],.L [1,-1,0,0,-1,1],.L [1,0,-1],.L [1,0,0,-1,-1],.L [-1,1,0,1,1],.L [1,-1,0,0,-1,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [1,-1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1,1,-1,-1],.L [1,0,0,-1],.L [1,-1,1,-1,-1],.L [1,0,0,-1]],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,1,1,1],.L [-1,1,-1,0,1],.L [1,-1,1,0,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,1,-1,0,1],.L [-1,0,0,1,1],.N [6,2,4,5,0,7,3,1] [.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [1,0,-1,0,0,-1],.L [-1,1,0,0,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,1,1,-1,-1],.L [1,0,-1,1,0,-1],.L [-1,0,1,-1,0,1]],.N [4,5,2,6,1,3,7,0] [.L [1,-1,1,-1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.N [3,1,7,6,5,2,4,0] [.L [-1,0,0,1,-1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,0,1],.L [1,-1,0,-1,1],.L [-1,0,0,0,1,1,1],.L [1,-1,0,-1,1,1],.L [1,-1,0,-1,1,1],.L [1,-1],.L [1,-1,-1,0,0,1,1],.L [-1,1,1,0,0,-1],.L [1,0,0,-1,0,1],.L [1,-1,-1,0,1,1,1],.L [-1,1,1,0,0,-1,-1],.L [1,-1,-1,0,0,1,1],.L [1,-1,0,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,1,1,-1,0,0,-1],.L [-1,0,1,-1,1],.L [1,0,-1,1]],.L [1,0,0,-1,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,0,-1],.L [-1,-1,0,1,2,1],.L [1,1,0,-1,-2,-1],.N [3,6,7,4,1,5,0,2] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1],.L [-1,0,0,1,0,0,1],.L [1,0,0,-1,0,0,-1],.L [-1,1,0,0,0,-1],.L [1,-1,0,0,0,1],.L [-1,1,0,0,1,-1],.L [1,0,0,0,-1,0,-1],.L [-1,1,1,-1,1,-1],.L [-1,1,1,-1,0,-2],.L [-1,0,1,0,0,-1],.L [-1,0,1,0,0,-1,1],.L [1,-1,-1,1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,0,1],.L [1,0,-1,1,-1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [1,1,0,-1,0,-1,-1]],.L [1,0,-1,0,0,-1],.L [1,1,-1,0,-1,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,0,1,-1,0,1],.L [1,0,-1,1,0,-1],.L [-1,0,1,-1,0,1]],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1,-1],.L [-1,-1,1,1,1],.N [6,5,1,3,7,2,0,4] [.L [1,0,0,-1],.L [1,1,0,-1,-1,-1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,0,-1],.L [1,1,0,-1,-1,-1],.L [1,0,-1],.L [-1,1,1,-1],.L [-1,1,1,-1,0,1],.L [-1,1,1,-1,0,1],.L [-1,0,1,-1,0,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [1,-1,-1,1,1],.L [-1,1],.L [-1,1]],.L [1,0,-1]],.L [-1,1,1],.N [3,4,7,5,1,6,0,2] [.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,-1],.L [-1,1,1,0,1],.L [-1,1],.N [3,0,5,7,4,6,1,2] [.L [-1,-1,1,1,0,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,-1],.L [-1,0,1,1,0,1],.L [1,0,-1],.L [1,-1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [1,-1,0,0,0,1],.L [1,0,0,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [-1,1],.L [1,-1,1,0,-1],.L [1,0,0,-1],.L [1,-1,1,0,-1],.L [-1,1,-1,0,1]],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.L [-1,0,1,1,1],.L [-1,1,0,-1,1],.N [4,3,0,7,1,2,5,6] [.L [-1,-1,1,1,0,1],.L [-1,-1,1,1,0,1],.L [1,0,-1,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,0,1,0,1,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,0,-1,0,0,-1],.L [1,-1,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,-1,0,0,-1],.L [1,-1,0,0,-1],.L [-1,1,0,-1,1],.L [1,-1],.L [1,-1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,1,-1,0,1]],.L [-1,1,0,0,1],.N [1,4,3,5,0,7,6,2] [.L [-1,-1,0,1,1,2],.L [-1,-1,1,1,0,2],.L [1,1,-1,-1,0,-2],.L [1,0,-1,0,0,-1],.L [-1,0,1,1,0,1],.L [1,1,-1,-1,0,-1],.L [1,1,-1,-1,-1,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,-1,0,0,-1,1],.L [1,0,-1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.N [2,6,1,5,4,3,7,0] [.L [-1,0,1,-1],.L [1,1,-1],.L [-1,-1,1,0,1],.L [-1,0,0,0,1,1,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,0,1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,0,1],.L [1,1,0,0,-1,0,-1],.L [-1,-1,0,1,1,0,1],.L [-1,0,0,1,0,0,1],.L [1,0,0,-1,0,0,-1],.L [1,0,1,-1,-1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,0,1],.L [1,0,0,-1],.L [-1,1,-1,1,0,1,1],.L [1,-1,1,-1,0,0,-1]],.L [1,-1,0,0,0,1],.L [-1,1,0,0,0,-1]],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.N [4,3,6,5,1,7,0,2] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,1,0,-1,-1,-1],.L [1,0,-1,-1],.L [-1,0,1,1,0,1],.L [1,0,0,-1],.L [-1,-1,0,1,1,1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,0,-1],.L [-1,1,1,0,0,1],.L [1,0,0,-1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1,1],.L [-1,1,1,0,-1,1],.L [-1,0,1,0,-1,1],.L [1,0,-1,0,1,-1],.L [1,0,-1,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,1,1,-1]]],.L [1,0,-1],.N [3,6,1,4,5,7,0,2] [.N [1,7,2,6,5,0,4,3] [.L [1,0,-1],.L [1,-1,-1,0,1],.L [1,-1,-1,0,1],.L [1,0,-1,0,0,-1],.L [-1,0,1,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [-1,-1,0,1,1,1],.L [1,1,0,-1,-1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [-1,-1,0,1,1,1],.L [-1,-1,0,1,1,1],.L [-1,-1,-1,1,2,1]],.L [-1,-1,1,1,1],.L [-1,0,1,0,1],.N [2,7,6,3,1,4,0,5] [.L [-1,0,1],.L [1,0,0,0,-1],.L [-1,1,0,-1,1],.L [1,-1],.L [-1,0,0,1,1,1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1,1],.L [1,-1,1],.L [1,0,1,-1,-1,-1],.L [-1,0,0,1,1,1],.L [1,-1,1],.L [-1,0,0,0,1,1],.L [1,0,0,-1,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,-1]],.L [-1,0,1,1,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.L [-1,1,1,0,1],.L [1,0,-1],.N [0,4,6,2,5,1,7,3] [.L [1,0,0,-1],.L [1,1,-1,-1,0,-1],.L [1,1,-1,-1,0,-1],.L [1,0,0,-1,0,-1],.L [-1,0,1,1,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,-1,-1],.L [1,-1,0,0,-1],.L [-1,-1,1,1,0,1],.L [-1,-1,1,1,0,1],.L [-1,0,1,0,0,1],.L [-1,1,0,0,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,-1,1]],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,1],.N [2,6,4,1,5,7,0,3] [.L [1,0,0,-1],.L [1,1,-1,-1,0,-1],.L [1,1,-1,-1,0,-1],.L [1,0,-1,-1],.L [-1,0,1,1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [-1,1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,1],.L [-1,0,1,0,-1,1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,-1,1]],.L [-1,1,0,0,1],.L [1,-1],.L [1,-1],.L [1,-1]]]
def c_k8_m2_p2_o1 : Cert := .N [1,3,7,0,2,4,5,6] [.N [0,2,5,1,4,3,7,6] [.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,0,1],.L [-1,0,1,1,1],.L [1,-1,-1],.N [6,1,5,7,3,0,2,4] [.L [-1,1],.L [-1,1,1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.N [3,1,6,2,5,7,4,0] [.L [1,0,0,-1],.L [-1,0,0,0,0,1,1],.L [1,-1,0,0,0,0,1],.L [-1,1],.L [-1,1],.L [-1,1,0,-1,-1,0,1],.L [1,0,-1],.L [-1,1,1,0,0,-1,-1],.L [1,-1,-1,0,0,1,1],.L [-1,1],.L [-1,1,0,-1],.L [1,-1,0,0,0,1,1],.L [-1,1,0,0,0,0,-1],.L [1,-1,0,0,-1,1,1],.L [-1,0,1],.L [1,0,0,-1,-1,0,1],.L [-1,0,0,0,1,1],.L [1,0,0,-1,-1,1,1],.L [1,0,0,0,-1],.L [1,0,1,-1,-1]],.L [1,-1,-1,0,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [1,-1,-1],.L [1,0,-1,-1],.L [-1,0,1,1,0,-1],.L [1,0,-1,-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,-1],.L [-1,0,0,0,1,1],.L [1,1,-1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1]],.N [2,5,4,7,0,3,6,1] [.L [1,-1,0,0,0,1],.L [-1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,0,-1,-1,1,1],.L [1,0,0,-1],.L [1,0,-1,-1,0,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,0,1],.L [1,0,-1,-1,0,1],.N [0,2,5,1,3,4,7,6] [.L [1,0,0,0,-1],.L [1,0,-1],.L [1,0,0,0,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [1,0,0,-1,-1],.L [-1,0,1],.L [1,1,0,-1,-1,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,-1,0,0,1],.L [1,-1,-1,0,1],.L [-1,-1,0,1,1,1],.L [1,0,0,-1,-1,0,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,1,0,-1],.L [-1,0,0,1,1,0,-1],.L [-1,1],.L [1,-1,-1,0,1,1,1]],.L [-1,0,1,1],.L [1,1,-1,-1],.L [-1,-1,1,1,1],.L [-1,0,1,0,0,1],.L [-1,-1,0,1,1,1],.L [-1,0,0,0,1,1],.L [1,0,-1]],.L [-1,0,1,1],.L [-1,1,1],.N [7,0,5,3,1,2,4,6] [.L [-1,0,0,1],.L [1,0,-1,-1,0,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,1,-1,0,1,1],.L [1,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1,1],.L [-1,1,-1,-1,1,1],.L [1,-1,1,1,0,-1],.L [1,-1,1,1,0,-1],.L [-1,1,-1]],.L [-1,0,1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [-1,1]],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [-1,1,1,1],.N [6,1,2,0,4,3,7,5] [.L [1,1,0,-1,-1],.L [-1,0,0,1,1],.N [6,5,4,2,0,7,1,3] [.L [-1,0,0,1],.L [1,-1,0,0,0,1],.L [-1,1,0,1,0,-1],.L [-1,1,1,0,0,-1],.L [1,-1],.L [1,0,1,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.N [1,2,6,0,3,4,5,7] [.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,0,0,0,-1,-1],.L [-1,0,1,0,0,1],.L [-1,0,0,0,1,1,1],.L [1,0,-1,0,0,0,1],.L [-1,0,0,0,0,1,1],.L [-1,0,1,1,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,-1,-1,0,0,1],.L [1,1,-1,-1],.L [-1,-1,1,1,1],.L [-1,-1,1,1,1],.L [-1,0,0,1,1],.L [1,1,-1,-1,-1,0,1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,0,0,1],.L [-1,0,0,1,1,0,-1],.L [-1,1,0,0,0,0,-1]],.L [-1,0,0,1,1,1],.L [1,-1,0,0,0,1],.L [1,-1,-1,0,1,1],.L [-1,1],.L [1,-1,-1,0,0,1],.L [1,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,1,0,0,1],.L [-1,0,1]],.L [1,0,0,-1,-1],.N [6,5,7,3,4,0,2,1] [.L [-1,1,0,0,-1,-1],.N [3,0,4,1,5,2,6,7] [.L [1,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,1,1],.L [-1,1,0,-1,1,1,1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,1,0,1],.L [1,0,0,1,-1,-1,-1],.L [-1,0,1,-1,1],.L [-1,0,1],.L [-1,0,0,0,1],.L [-1,0,0,-1,1,1,1],.L [1,0,-1,1],.L [1,-1,-1,1,0,1],.L [1,-1,0,1,0,0,-1],.L [1,-1,0,1,0,0,-1],.L [-1,1,0,-1,0,1,1],.L [1,-1,0,1,0,-1],.L [1,-1],.L [1,0,-1,0,0,1,1]],.L [-1,1,0,0,0,-1],.L [-1,0,1,1],.L [-1,1,0,1,0,-1],.L [-1,0,1],.L [-1,0,1,1,0,-1],.L [-1,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,-1],.L [1,-1,1],.L [1,0,0,0,0,-1]],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,-1,-1],.L [1,0,-1],.L [1,-1],.L [-1,1,1],.L [-1,1],.L [-1,1,1,0,-1],.L [-1,1]],.L [-1,0,1,1],.L [-1,1,1],.L [1,-1,-1],.L [1,-1,-1],.N [6,5,1,3,0,4,2,7] [.N [1,3,6,2,0,5,7,4] [.L [1,-1],.L [-1,1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,-1,0,0,-1],.L [-1,1,1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,-1,0,0,-1],.L [1,-1,-1,0,-1,1],.L [1,-1,-1,-1,0,1],.L [1,0,-1],.L [1,-1,-1,0,0,1],.L [1,-1,-1,0,0,1],.L [-1,1,1,1,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.N [0,3,4,5,1,6,7,2] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,1,-1,-1,-1],.L [-1,1,0,1],.L [-1,1,1],.L [1,0,1,-1,-1],.L [-1,0,-1,1,1,1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,0,0,1],.L [-1,1],.L [-1,1,1,0,-1],.N [0,5,3,6,2,4,7,1] [.L [-1,-1,1,1,1],.L [1,0,-1],.L [1,0,-1,-1,0,0,1],.L [1,0,0,0,-1,-1],.L [-1,0,1,1,1,0,-1],.L [1,0,-1,0,0,0,1],.L [-1,0,1,1,0,0,-1],.L [1,-1,0,1,0,-1],.L [1,0,-1,-1,0,0,1],.L [-1,1,0,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [1,0,-1,-1,0,0,1],.L [1,-1],.L [-1,1,-1,-1,0,1,1],.L [1,-1,0,0,0,0,1],.L [-1,1],.L [-1,1,-1,0,0,1],.L [1,-1,1,1,0,-1,-1],.L [-1,1,-1,-1,0,1,1]],.L [1,-1,0,0,1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [1,-1,-1,1,1],.L [-1,1,1,-1],.L [-1,0,1]],.N [4,3,1,5,0,2,6,7] [.L [1,0,1,0,-1,-1],.L [-1,0,-1,1,1,1],.L [1,0,1,-1,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,-1,0,0,0,1],.L [-1,1],.L [1,0,0,0,-1,-1],.L [1,-1],.L [-1,1,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,-1],.L [-1,1,1,0,-1],.L [1,0,0,-1],.L [1,-1,-1,0,1,1],.L [1,-1,-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1]],.L [1,1,-1,-1,-1],.L [-1,0,1,1,1],.L [1,1,0,-1,-1],.L [-1,0,0,1,1],.L [1,1,-1,-1,-1],.L [-1,0,1,1,1],.L [-1,0,1,1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,-1],.L [1,-1],.L [-1,1]],.N [7,6,2,4,0,3,1,5] [.L [1,-1,1],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.N [1,3,7,6,5,4,2,0] [.L [-1,1,-1],.L [1,-1,1],.L [1,-1,1],.L [-1,1,-1,1],.L [-1,1],.L [-1,1,-1],.L [-1,1,-1,1,0,-1],.L [1,-1,1,-1,0,1],.L [1,-1,0,0,0,1],.L [-1,1,0,1,0,-1],.L [-1,1,0,0,-1,-1],.L [1,-1,0,0,1,1],.L [-1,1,0,0,0,-1],.L [1,-1,0,-1,1,1],.L [1,-1,1,-1,1,1],.L [1,-1,1,-1,0,1],.L [-1,0,0,1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1]],.N [5,3,0,4,1,2,7,6] [.L [1,1,0,-1,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,0,1,0,0,1],.L [-1,1,0,0,1,1],.L [1,0,0,0,0,-1],.L [-1,1,0,0,0,1],.L [-1,0,1,0,0,1],.L [1,-1,0,0,0,-1],.L [1,-1],.L [-1,0,1],.L [-1,1,0,0,0,1],.L [-1,0,1,-1,0,1],.L [1,-1,0,1,0,-1],.L [-1,1]],.L [1,-1],.L [-1,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,1],.L [-1,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,0,1],.L [-1,0,0,1,1],.L [1,1,-1,-1,-1],.L [-1,-1,1,1,1]],.L [-1,1,1],.N [7,3,6,2,0,5,1,4] [.L [-1,1,-1],.L [-1,1,-1,1],.L [1,-1,1,-1],.L [1,-1],.L [-1,1,-1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [1,-1,1],.L [-1,1],.L [1,-1,1,0,-1],.L [1,-1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,0,-1],.L [-1,0,1,0,1],.L [-1,0,1]],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,1],.N [0,3,5,1,2,4,6,7] [.L [1,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,1,0,1,1],.N [7,2,0,3,4,1,5,6] [.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,1,0,1,1],.L [1,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,1,0,1],.L [-1,0,1,0,0,1],.L [1,-1],.L [1,-1],.L [1,-1,-1,0,1],.L [-1,0,0,1],.L [-1,1,1,0,-1],.L [1,-1,-1,1,1]],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [-1,1,0,0,1],.N [5,7,3,0,2,4,1,6] [.L [-1,1,-1,1,0,-1],.L [1,-1,1,-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1,1,-1],.L [1,-1,1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1],.L [1,-1,1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,-1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,0,1],.L [1,0,-1,1,0,-1],.L [1,0,-1,1,0,-1],.L [-1,0,1,-1,0,1]],.L [1,-1,1,0,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,1],.L [-1,1],.N [7,0,6,3,4,2,5,1] [.L [1,-1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [1,-1,0,0,-1],.L [-1,1,0,1,1],.N [3,5,6,2,0,4,7,1] [.L [-1,1],.L [-1,1,-1,1],.L [1,-1,1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,1,0,1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,0,1],.L [1,0,0,-1,0,0,-1],.L [1,0,0,-1,1,0,-1],.L [1,0,0,-1],.L [1,0,-1,0,0,-1],.L [1,0,-1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,1,-1,0,0,-1,-1],.L [1,1,-1,0,0,-1,-1],.L [1,0,-1,1,-1],.L [-1,0,1,0,0,0,1],.L [-1,-1,1,0,0,1,1]],.L [1,-1,1,-1,-1],.L [1,-1,0,0,-1],.L [1,0,0,-1,-1],.L [-1,0,1,0,1,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,1,0,1],.L [-1,0,1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,-1,1,0,0,1]]],.L [-1,1]]
def c_k8_m2_p2_o2 : Cert := .N [7,4,0,5,2,1,3,6] [.L [-1,1],.N [6,3,1,5,0,2,7,4] [.L [1,0,1,-1,-1],.N [2,1,6,5,0,3,7,4] [.L [-1,1,-1,1],.L [1,-1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [-1,0,1,-1,2,1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1],.L [1,0,-1,1,-1,-1],.L [-1,1,1],.L [1,-1,0,-1,1,1],.L [1,-1],.L [-1,0,1,-1,1,1],.L [1,-1,-1,0,0,1],.L [1,0,-1,1,-1],.L [1,0,-1,1,-1],.L [-1,0,1,0,1],.L [1,0,-1,1,-1],.L [1,0,-1],.L [1,0,-1,1,-1]],.L [1,-1,1,-1,-1],.L [1,0,0,-1,-1],.L [-1,1,-1,2,1],.L [1,-1,1,-1],.L [-1,1,-1,1,1],.L [1,0,0,-1,-1],.L [1,-1,1,-1,-1],.L [-1,1,0,1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1,1,-1,-1],.L [-1,1,0,0,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1]],.L [1,-1],.N [0,3,7,1,2,4,5,6] [.N [6,2,1,3,5,0,7,4] [.L [1,1,0,0,-1,-1],.L [-1,0,0,0,1,1],.L [1,0,-1,1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,1,-1,1,1],.L [-1,0,0,0,1,1],.L [-1,0,1,-1,1],.L [1,0,0,0,-1,-1],.L [1,0,-1,1,-1],.L [-1,0,1,0,1],.L [1,0,-1,1],.L [-1,0,0,0,1,1],.L [-1,1,1,-1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [1,-1,-1,0,1,1],.L [1,0,-1,1],.L [-1,1,1,0,-1,-1],.L [-1,1,0,1,-1]],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1],.L [-1,1,0,1],.L [1,-1,1],.L [-1,1,-1,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [1,-1,1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [-1,0,1],.L [1,-1,0,0,1],.N [4,6,1,5,0,2,7,3] [.L [1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [1,-1,0,1],.L [1,-1,0,1,0,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,1,-1,1,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,1],.L [1,0,-1,1,-1],.L [-1,0,0,1],.L [1,0,-1,0,0,1],.L [1,0,-1,1,-1],.L [-1,-1,1,0,1],.L [1,1,-1,0,-1],.L [1,0,0,0,-1]],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.N [2,6,4,7,0,5,1,3] [.L [-1,0,0,1],.L [-1,0,1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.N [1,6,5,2,7,3,0,4] [.L [1,0,-1,0,1,0,-1],.L [1,0,-1,0,1,-1,-1],.L [-1,0,0,1,-1,1],.L [1,0,0,-1,1,-1],.L [-1,0,0,1,-1,1,1],.L [1,0,-1],.L [-1,0,0,1,0,0,-1],.L [-1,0,0,1,-1,1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [-1,0,0,1,0,0,-1],.L [1,0,0,-1,1,-1,1],.L [1,0,0,-1,1,-1],.L [1,0,0,-1,0,-1,1],.L [1,0,0,0,0,-1],.L [1,-1,1,0,0,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,1,-1],.L [1,-1],.L [-1,0,0,0,1]],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [-1,1,0,0,1,1],.L [-1,0,0,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1,-1],.L [1,0,0,0,0,-1],.L [1,-1,0,1,-1,-1],.L [-1,1,0,-1,1,1]]],.N [0,4,7,2,5,6,3,1] [.L [1,-1,0,1,1],.L [1,0,-1],.L [-1,1,1,-1,-1],.L [-1,1,1,-1,-1],.L [-1,1],.L [-1,0,1],.L [1,-1,0,1,1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1,0,1,1],.N [4,5,0,2,6,1,3,7] [.L [1,0,-1,0,1,1],.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [1,-1,0,0,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [-1,1,0,0,1,1],.L [-1,1,-1,1,1,1],.L [1,-1,1,0,-1,-2],.L [1,0,0,0,-1,-1],.L [1,-1,0,0,0,-1],.L [-1,1,-1,0,1,2],.L [-1,0,0,0,1,1],.L [1,-1,0,1,-1,-1],.L [1,0,0,1,-1,-1],.L [-1,0,1,-1],.L [-1,0,1,-1]],.L [-1,1,0,0,-1],.L [-1,1,-1,1],.N [4,0,3,1,5,6,7,2] [.L [-1,0,0,1],.L [-1,0,0,0,1,1],.L [1,0,-1,0,1],.N [4,2,7,5,1,6,0,3] [.L [-1,0,0,0,1],.L [-3,-1,1,3,1,-2,-2],.L [-1,0,0,1,0,-1],.L [1,0,-1,-1,0,1,1],.L [-1,0,1,1,0,-1],.L [3,2,-2,-3,1,1,1],.L [1,1,-1,-1,1,0,-1],.L [-1,0,1,0,0,0,1],.L [1,0,-1,0,0,0,-1],.L [1,0,-1,-1,1],.L [-3,-1,1,3,-2,-2,1],.L [-1,0,1,1,-1,-1],.L [1,0,-1,-1,1,1],.L [-1,0,0,1,-1,0,1],.L [1,0,-1,0,1,0,-1],.L [3,-1,-2,0,1,1,-2],.L [-1,1],.L [1,0,0,0,0,0,-1],.L [1,-1,0,1,0,-1,-1],.L [-1,1,0,-1,0,1,1]],.L [-1,0,1],.L [-1,0,0,0,1,1],.L [1,0,-1,1],.L [-1,1,0,0,0,1],.L [-1,0,1,-1,0,1],.L [1,-1,-1,1],.L [-1,0,1,-1],.L [-1,1,0,-1,1,1],.L [1,0,-1,1],.L [-1,1,1,-1],.L [1,-1,0,1,0,-1],.L [-1,1,1,-1,-1],.L [-1,1,0,0,0,1],.L [1,-1,-1,1,1,1],.L [1,-1],.L [-1,1]],.L [1,0,0,-1],.N [0,7,3,5,4,1,6,2] [.L [-1,-1,1,-1,1,1],.L [1,0,-1,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1,0,1],.L [-1,0,1,0,0,-1],.L [1,0,-1,1],.L [1,-1,-1,0,2,1],.L [-1,1,1,0,-1,-1],.L [1,0,-1,0,1,1],.L [1,0,-1,1],.L [-1,1],.L [1,-1],.L [1,0,-1,0,1,1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1,0,0,1],.L [1,-1,0,-1,1,1],.L [-1,1,-1,1,0,1]],.N [2,0,6,1,5,4,3,7] [.L [-1,1,-1,1,1,1],.L [-1,0,0,0,1,1],.L [1,-1,0,0,0,-1],.L [-1,1,0,1,-1,1],.L [-1,1,0,1,0,1],.L [1,0,0,0,0,-1],.L [1,-1,0,0,1,-1],.L [-1,1,0,1,-1,1],.L [1,-1,0,0,0,-1],.L [-1,1,1,0,-1],.L [-1,1,0,0,-1,1],.L [-1,1,0,1,-1],.L [-1,1,0,0,0,1],.L [1,-1,-1,0,1,1],.L [1,0,-1,0,1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,0,1,1],.L [-1,0,1,0,0,-1],.L [1,0,-1,0,1,1]],.L [1,-1,1],.L [1,0,1,-1,-1]],.L [-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,0,-1,-1],.N [5,4,0,7,2,1,3,6] [.L [1,-1,0,1,1],.N [2,6,1,5,4,3,7,0] [.L [-1,-1,1],.L [1,0,-1,1],.L [-1,0,1,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1,1],.L [-1,0,1,0,-1],.L [1,0,-1,1],.L [1,-1,-1,1,0,1],.L [-1,1,1,-1],.L [1,0,-1,0,1,1],.L [1,0,-1,1],.L [-1,1,0,-1,1,1],.L [1,-1,0,1,-1,-1],.L [1,0,-1,0,1,1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1,-1],.L [1,-1],.L [1,-1,0,1,-1]],.L [1,0,-1],.N [0,3,6,5,2,1,7,4] [.L [-1,-1,1,0,0,1],.L [1,0,-1,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [-1,1,0,-1,1,1],.L [1,0,-1,1,0,1],.L [-1,0,1,0,0,-1],.L [1,0,-1,1],.L [1,-1,0,1,-1],.L [-1,1,1,-1,0,-1],.L [1,0,-1,0,1,1],.L [1,0,-1,1],.L [-1,1,0,-1,1],.L [-1,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1,-1,0,1,1],.L [1,-1,0,0,0,1],.L [1,-1,0,1]],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,0,-1,-1],.L [-1,1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.N [0,7,4,1,2,5,3,6] [.L [-1,0,0,1],.L [-1,1,0,1,-1],.L [-1,1,0,1],.L [1,-1,-1,0,1,1],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [-1,1,1,0,-1,-1],.L [1,-1,-1,0,1,1],.L [-1,1,1,0,0,-1],.L [-1,0,0,1],.L [-1,1,1,0,-1,-1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [1,-1],.L [-1,0,0,0,1,1],.L [1,0,-1,1],.L [1,0,0,0,-1],.L [-1,0,1,0,0,-1],.L [1,0,-1,1,0,1]],.L [-1,0,0,1,1],.N [0,2,7,6,3,4,5,1] [.L [-1,1,-1,1,0,1],.L [1,-1,0,-1,1,1],.L [1,-1],.L [1,-1,0,-1,0,1],.L [-1,0,1],.L [-1,1,0,1,-1,-1],.L [1,-1,0,0,0,1],.L [-1,1,0,1,0,-1],.L [1,0,-1,0,0,1],.L [-1,1,1,0,-1,-1],.L [1,-1,0,0,0,1],.L [-1,1,0,1,-1,-1],.L [-1,0,1,0,0,-1],.L [1,-1,-1,0,2,1],.L [1,0,-1,0,1,1],.L [-1,0,1,0,0,-1],.L [1,0,-1,1],.L [1,0,-1,0,1,1],.L [1,0,-1,1],.L [1,0,-1,0,1,1]],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1,-1]],.L [-1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.N [7,5,1,6,2,0,3,4] [.L [-1,1],.N [1,7,3,5,2,4,6,0] [.L [1,-1,1,0,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [1,-1,0,0,-1],.L [1,-1,1,0,-1],.L [1,-1,0,0,-1,1],.L [1,-1,0,-1,0,1],.L [-1,1,0,1,1,-1],.L [1,-1,1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,1,1,0,-1],.L [1,-1,0,-1,0,1],.L [1,-1,1,-1,-1],.L [-1,0,1,1,0,-1],.L [-1,1,0,1,0,-1],.L [1,-1,0,-1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,-1,1]],.L [1,-1],.N [4,6,0,2,7,1,3,5] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [-1,1,-1,1],.L [-1,1,-1,0,1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1],.L [-1,1,-1,0,1,1],.L [-1,1,0,0,1],.L [1,-1,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,1,-1,-1],.N [4,5,0,7,3,6,1,2] [.L [1,-1,0,0,-1,1,1],.L [1,-1,0,0,-1,1,1],.L [1,-1,0,1,-1],.L [1,-1,-1,1,-1,1,1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1,1,1],.L [1,-1],.L [1,-1,-1,1,0,0,1],.L [-1,1,1,-1],.L [-1,0,1,0,0,1],.L [-1,1,0,-1,1],.L [-1,0,1,-1,0,1],.L [1,0,-1,1,1,-1,-1],.L [-1,0,1,-1,0,1,1],.L [1,0,-1,1,1,-1],.L [-1,0,1,-1,-1,1,1],.L [-1,0,1,-1,0,1],.L [1,0,0,0,1,-1,-1],.L [-1,0,0,0,0,1,1],.L [-1,-1,1,0,-1,1,1]],.L [-1,0,1]],.N [2,5,4,0,6,1,7,3] [.L [-1,0,1,1,0,-1],.L [1,0,0,-1],.L [-1,1,0,1,-1,-1],.L [1,-1,0,-1,1,1],.L [-1,1,0,1,-1],.L [-1,0,0,1],.L [1,-1,0,-1,2,1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1],.L [1,-1,1,-1,1,1],.L [1,0,0,0,0,-1],.L [-1,1,-1,1,-1],.L [-1,1,-1,0,0,1],.L [1,0,0,0,0,-1],.L [-1,1,0,0,-1],.L [-1,1,-1,0,0,1],.L [1,-1,0,0,1,1],.L [-1,1,-1],.L [1,0,0,1,-1,-1]],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,0,0,-1,-1],.N [6,3,7,1,2,0,5,4] [.L [-1,1,-1,-1,1],.L [-1,1,0,-1],.N [0,7,3,6,2,4,1,5] [.L [1,0,0,1,0,-1,-1],.L [-1,1,0,-1,0,0,1],.L [1,-1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1],.L [1,-1,0,0,0,0,1],.L [-1,1,0,0,1,0,-1],.L [1,-1],.L [-1,1,1,0,0,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,1,0,0,0,-1],.L [1,0,-1,0,0,0,1],.L [-1,0,1],.L [-1,1,0,0,1,-1,-1],.L [1,-1,0,0,-1,1,1],.L [-1,0,1,1,0,-1,-1],.L [-1,0,0,0,1],.L [1,0,0,-1],.L [1,0,-1,0,0,1,1]],.L [1,0,0,0,-1,-1],.L [-1,1],.L [1,0,0,1,-1,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,1],.L [-1,0,1],.L [-1,0,0,0,1,1],.L [-1,0,1,0,0,1],.L [-1,0,1,1],.L [1,0,0,0,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,-1,0,0,1,1]],.L [-1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,1],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1]],.L [-1,0,1,1],.N [7,1,3,6,2,0,5,4] [.L [1,0,1,-1,-1],.N [4,5,2,1,6,7,0,3] [.L [-1,0,1,1,-1,-1],.L [1,0,-1,-1,1,1],.L [-1,0,1,1,-1],.L [-1,0,1,1,-1],.L [1,0,-1,-1,1],.L [-1,-1,1,0,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1,1,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,1],.L [1,-1],.L [1,-1,0,-1,1],.L [-1,1,0,1],.L [1,-1,0,0,1],.L [-1,1,0,1,-1],.L [1,-1],.L [1,-1,0,-1,1,1],.L [1,-1],.L [-1,1,-1,0,1,1]],.L [-1,1],.L [1,0,0,-1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1],.L [-1,1],.L [1,0,0,-1,-1],.L [1,-1],.L [-1,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [1,-1,-1,0,1],.L [-1,0,1],.L [1,-1,-1,1,1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1]],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,1,-1,-1]]
def c_k8_m2_p3_no3 : Cert := .N [7,4,0,5,2,1,6,3] [.L [-1,1,0,1],.L [1,-1],.L [-1,1,1,1],.L [1,-1,0,-1],.L [1,-1,-1],.L [1,-1,0,-1],.L [-1,1,1,1],.L [1,-1,-1,-1],.L [1,-1,0,-1],.L [1,0,0,-1],.L [-1,1,1,1],.N [3,4,2,7,5,1,6,0] [.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,1,1,1],.L [1,-1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,1,1],.L [1,-1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1],.L [1,-1,0,1],.L [1,-1]],.L [1,0,-1],.L [-1,0,1,1]]
def c_k8_m2_p3_0 : Cert := .N [5,6,1,4,3,0,2,7] [.L [-1,-1,1,1,1],.L [-1,0,1,0,1],.L [-1,-1,2,1,1],.L [-1,0,1,1,1],.L [1,0,-1,-1,-1],.N [0,2,7,4,1,3,6,5] [.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,0,0,1,1,1],.L [-1,1,0,0,1,1],.L [-1,0,1],.N [5,7,2,1,3,4,0,6] [.L [-1,1,-1,0,1],.L [-1,1,-1,-1,1,1,1],.L [1,-1,1,1,-1,-1,-1],.L [1,-1,0,1,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,1],.L [1,-1,0,1,0,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [-1,0,1,0,0,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,1,0,0,1],.L [1,0,0,0,0,-1,-1],.L [1,0,-1,0,0,-1],.L [1,0,-1],.L [-1,0,0,0,0,1,1],.L [1,0,-1,0,0,-1],.L [-1,0,0,1],.L [-1,-1,1,1,0,1],.L [1,1,-1,-1]],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,1,0,1,1],.L [-1,1],.N [0,7,4,1,2,5,3,6] [.L [1,-1,1,-1,0,1],.L [-1,1,0,1,0,-1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,-1,0,0,0,1],.L [1,-1],.N [6,5,1,2,4,3,7,0] [.L [1,0,1,-1,1,-1,-1,-1],.L [1,-1,1,-1,1,0,-1],.L [3,-2,2,-3,1,-1,-2],.L [-1,0,0,1,0,1,1],.L [1,-1,0,-1,1,0,-1],.L [1,-1,1,0,1,0,-1,-1],.L [-1,1],.L [-1,0,0,0,0,1,1,1],.L [3,-2,-1,0,1,-1,-2],.L [1,0,0,0,0,-1,-1,-1],.L [-1,0,0,0,1],.L [-1,0,0,1,0,0,1],.L [-3,1,2,0,1,-1,1],.L [-1,0,1,0,1],.L [1,0,0,0,0,0,-1],.L [-1,0,1,0,1,0,0,-1],.L [1,0,-1,1,-1],.L [1,0,-1,0,0,0,0,1],.L [1,0,-1],.L [-1,0,1,-1,0,0,0,1]],.L [-1,0,0,0,1,1,1],.L [-1,0,1,0,1,1],.L [-1,0,0,1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,1,1],.L [-1,0,1,0,1,1],.L [1,0,0,1,-1,-1,-1],.L [1,0,0,1,-1,-1,-1],.L [1,1,-1,1,-1,-2,-1],.L [-1,0,0,0,1,1],.L [-1,-1,1,-1,1,2,1],.L [-1,0,0,-1,1,1,1]],.L [-1,1,0,0,1],.L [-1,1,-1,1,1,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,1,-1,-1],.L [1,-1,1,0,-1],.L [1,0,1,-1,-1,-1],.L [-1,0,-1,1,1,1]],.N [7,1,3,0,4,6,2,5] [.L [-1,0,-1,1,1,1],.L [-1,0,0,0,1,1],.N [6,1,2,4,3,0,7,5] [.L [-1,-1,1,0,0,1,1],.L [-1,-1,1,1,0,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,0,0,1],.L [-1,0,0,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,0,-1,-1],.L [1,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,1,0,1,0,0,-1],.L [1,-1,1,0,-1,-1],.L [1,-1,0,0,0,0,1],.L [1,-1,0,0,0,0,1],.L [1,-1,0,0,-1,0,1],.L [1,-1,0,0,0,0,1],.L [-1,1,-1,-1,1,1,1],.L [-1,1,-1,0,1]],.L [-1,1,0,0,0,1],.L [-1,1,1],.L [-1,0,0,0,1,1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [1,0,0,-1,-1,-1],.L [-1,0,1],.L [1,-1],.L [1,-1,-1,0,0,1],.L [-1,0,0,1,1,1],.L [1,-1,-1,0,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1],.L [-1,0,0,1,1],.N [0,4,6,2,1,3,7,5] [.L [1,0,-1,-1,0,1,1],.L [2,-1,-1,-2,1,1,1],.L [-2,1,1,2,-1,-1,1],.L [4,-1,-3,-2,1,-1,-1],.L [-1,0,1,1],.L [-2,1,1,2,-1,-1,-1],.L [1,-1,-1,-1,1,1,1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,1,1],.L [-1,1,0,0,-1,0,1],.L [-2,1,1,0,-1,1,1],.L [-1,1,1,0,-1],.L [-1,1,0,-1,1,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,0,-1,1,2,1],.L [-1,0,0,-1,1,1,1],.L [1,0,0,1,-1,-1,-1],.L [-1,0,0,-1,1,1,1]]],.N [2,5,0,4,7,1,3,6] [.L [-1,-1,0,1,1,2],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [-1,1,0,1],.L [-1,0,1],.L [-1,0,0,1,0,1],.L [-1,1],.L [1,-1],.N [7,2,1,4,0,6,5,3] [.L [1,-1,1,0,0,-1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.N [2,4,6,5,0,3,1,7] [.L [-1,0,0,0,1],.L [-1,1,0,0,0,0,0,-1],.L [-4,3,-3,1,2,1,-1,-1],.L [2,-1,1,-1,0,-1,-1,1],.L [-2,1,-1,1,0,1,1,1],.L [-2,1,-1,1,0,1,-1,-1],.L [2,-1,1,-1,0,-1,1,1],.L [1,0,1,-1,0,-1],.L [4,-1,1,-3,2,-3,-1,-1],.L [1,-1,0,-1,1,0,0,1],.L [-1,1,-1],.L [1,-1,1,-1,1,0,0,1],.L [2,-1,1,-1,2,-1,-1,-1],.L [1,-1,0,0,1,0,-1],.L [1,0,0,0,1,-1,-1,-1],.L [1,0,0,0,1,-1,-1,-1],.L [-1,0,0,0,-1,1,1,2],.L [-1,0,0,0,0,0,1,1],.L [1,0,-1,0,1,0,-1,-1],.L [1,0,-1,0,1,0,-1]],.L [-1,0,0,1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,0,-1],.L [1,0,-1,0,0,1],.L [1,0,0,0,-1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,1,0,-1,-1],.L [-1,0,0,0,1,0,1],.L [1,1,-1,0,-1],.L [1,1,0,0,-1,0,-1],.L [-1,-1,1,0,1],.L [-1,0,0,-1,1,1,1]],.N [7,1,2,4,3,0,6,5] [.L [-1,1,-1,0,0,1,1],.L [-1,1,-1,1,0,0,1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,1,0,0,1],.L [-1,0,0,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,0,-1,-1],.L [1,0,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,1,1,0,0,-1],.L [1,1,-1,0,-1,-1],.L [1,0,-1,0,0,0,1],.L [1,0,-1,0,0,0,1],.L [1,0,-1,0,-1,0,1],.L [1,0,-1,0,0,0,1],.L [-1,-1,1,-1,1,1,1],.L [-1,-1,1,0,1]],.L [-1,1],.L [-1,0,-1,1,1,1],.L [-1,1,-1,0,1],.L [1,-1,1]],.L [-1,0,1,1,1],.N [3,1,6,5,0,4,7,2] [.L [-1,1,-1],.L [1,0,1,-1,-1,-1],.L [-1,0,-1,1,1,2],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [-1,0,-1,1,1,1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [-1,1,0,1,-1],.L [1,-1,0,-1,1],.N [0,7,4,2,5,6,3,1] [.L [1,0,-1,0,0,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,1],.L [-1,1,1,0,0,0,-1],.L [-1,0,0,1],.L [-1,0,0,0,1,1],.L [1,0,-1,0,-1,1,1],.L [-1,0,1,0,1,0,-1],.L [1,0,-1,1,-1],.L [1,0,0,0,-1],.L [-1,1,0,1,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [-1,1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,1],.L [1,-1,0,1,0,-1],.L [1,0,0,1,-1,-1,-1],.L [-1,0,1,-1]],.L [-1,0,0,1,0,1],.L [1,-1,0,-1,1,1],.L [-1,1,1,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,1,1],.L [1,-1,0,0,1,1],.L [1,0,-1],.L [-1,0,1]],.L [1,1,-1,-1,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,1]]
def c_k8_m2_p3_1 : Cert := .N [7,5,0,4,2,1,6,3] [.N [6,2,7,5,3,1,4,0] [.L [-1,0,1],.L [-1,1,1,0,0,-1],.L [-1,1,0,0,1],.N [0,7,2,6,5,1,4,3] [.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,1,0,1,0,-1],.L [-1,0,0,1,1,0,1],.L [-1,0,0,1],.L [-1,1,0,1,0,-1,-1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,-1,1],.L [1,-1],.L [-1,0,0,1],.L [1,-1,0,0,0,1],.L [-1,1,-1,1,1,-1],.L [1,-1,1,0,-1],.L [-1,1,0,0,0,-1],.L [1,-1,1,0,-1,1],.L [1,-1,1,0,-1],.L [-1,0,0,0,1,0,1],.L [1,0,0,1,-1,-1,-1],.L [-1,0,-1,0,1,1,1]],.N [5,6,1,4,2,0,3,7] [.L [1,-1,0,0,1,1],.L [-1,1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1,0,1],.L [1,0,0,0,-1,-1,-1],.L [1,-1,1,0,0,1],.L [-1,1,-1,1,0,-1],.L [1,0,1,-1,-1,0,-1],.L [1,-1,1,0,0,0,-1],.L [1,-1],.L [-1,0,-1,0,1,1,1],.L [1,0,0,0,-1,0,-1],.L [1,0,0,0,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [1,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,-1,0,0,-1],.L [1,0,0,0,0,-1],.L [1,0,-1,0,1,-1],.L [-1,0,1,0,-1,1]],.L [-1,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1,-1,-1],.L [1,-1,1,0,-1],.L [-1,1,-1,0,1,1],.L [1,0,1,-1,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,-1,1,1,1],.L [1,0,1,-1,-1,-1],.L [-1,0,0,1,1,1],.L [-1,-1,0,1,1,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,0,-1]],.L [-1,0,1,0,1],.L [-1,1,1],.L [-1,0,1,1,1],.L [-1,1,1,0,1],.L [1,0,-1],.L [-1,1,1],.L [1,0,-1,0,-1],.L [-1,1,1,0,1],.L [1,0,-1,-1,-1],.L [1,-1],.L [1,0,-1,0,-1],.L [-1,1,0,0,1],.L [-1,0,1,1,1],.N [3,6,5,0,2,7,4,1] [.L [-1,-1,0,1,1,1],.L [1,1,0,-1,-1,-1],.L [-1,-1,1,1,1,1],.L [-1,-1,1,1,1,1],.L [-1,0,1,1,1],.L [-1,-1,1,1,0,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,1,1,0,1],.L [1,1,0,-1,-1,-1],.N [5,7,2,1,3,4,0,6] [.L [-1,1],.L [-1,1],.L [-1,1,0,-1,0,1,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,-1,-1,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,1,0,0,1],.L [-1,0,0,0,1,1,1],.N [3,0,7,5,1,4,6,2] [.L [-1,1,0,-1],.L [1,0,0,1,0,-1,-1,-1],.L [-2,1,1,-2,-1,1,1,2],.L [1,-1,0,1,1,-1,0,-1],.L [-1,1,0,-1,0,1,0,1],.L [-1,0,1],.L [1,0,-1,0,1,0,0,-1],.L [1,0,0,0,0,-1,0,-1],.L [-1,1,0,0,0,1,-1],.L [-2,1,1,0,1,1,-1],.L [-1,0,1,0,-1,0,0,1],.L [-2,1,1,0,-1,1,-1],.L [-1,1,0,0,0,0,-1],.L [-1,1,0,1,0,0,-1,-1],.L [-1,0,0,0,0,1,0,1],.L [-1,0,0,0,0,1,0,1],.L [-1,0,0,0,1,1],.L [-2,1,-1,0,1,1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1,0,0,-1]],.L [-1,0,0,0,0,1,1],.L [-1,0,1,0,0,1],.L [1,0,0,0,0,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,0,-1,-1,-1],.L [-1,-1,0,0,1,1,2],.L [-1,-1,0,1,1,1,1],.L [1,0,1,0,-1,-1,-1],.L [-1,-1,-1,1,2,1,1],.L [-1,-1,0,1,1,0,1]],.L [-1,0,1,1],.L [-1,0,0,1,1,1],.L [-1,0,1],.N [1,7,4,3,0,2,5,6] [.L [-1,1,0,-1,0,0,1],.N [3,7,0,5,1,6,4,2] [.L [1,0,-1,1,1,0,-1,-1],.L [1,0,0,1,0,-1,-1,-1],.L [-1,0,0,-1,0,1,1,2],.L [-1,1,0,-1,1,0,0,1],.L [-1,1,0,-1,1,1,0,1],.L [-1,0,1,-1,0,0,0,1],.L [-1,0,0,0,0,1,0,1],.L [-1,1,0,0,1,0,-1],.L [-1,1,0,0,1,1,-1],.L [-1,0,0,0,1,1,0,1],.L [-1,0,0,0,0,1,0,1],.L [1,0,1,0,-1,-1,0,-1],.L [1,0,0,0,0,-1,0,-1],.L [-1,0,0,0,1,1,0,1],.L [-1,0,-1,0,1,1,0,1],.L [1,-1,1,0,-1,-1,1],.L [1,0,1,-1,-1,-1],.L [1,-1,1,-1,-1,0,1,1],.L [1,0,0,-1],.L [-1,0,0,1,1,0,0,-1]],.L [-1,1,0,-1,0,1,1],.L [1,-1,0,1,0,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,1,0,-1,0,1],.L [-1,1],.L [-1,1,0,0,0,1],.L [-1,1,-1,0,1,1,1],.L [-1,1,-1,0,1,1,1],.L [1,0,1,0,-1,-1,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,0,0,0,0,-1],.L [1,0,1,0,-1,-1,-1],.L [-1,0,-1,1,1,1,1],.L [1,0,1,0,-1,-1,-1],.L [-1,0,0,1,1],.L [-1,0,0,1]],.L [-1,1,0,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1]],.N [1,6,4,3,5,0,2,7] [.L [-1,1],.L [-1,1],.N [7,0,5,2,6,3,4,1] [.L [-1,0,-1,1,1,0,1],.N [0,5,3,1,4,7,6,2] [.L [-1,0,1,-1,1],.L [1,0,-1,1,0,0,0,-1],.L [-1,0,0,0,0,1,1,1],.L [1,-1,-1,0,1],.L [-1,0,1,0,0,0,0,1],.L [-1,1,1,0,-1,-1],.L [1,0,0,0,1,-1,-1,-1],.L [1,-1,-1,0,1,1],.L [1,0,-1],.L [1,-1,-1,-1,1,1,0,1],.L [1,1,0,0,0,-1,-1,-1],.L [1,-1,-1,0,1,1],.L [-1,0,1],.L [1,-1,-1,-1,1,1,0,1],.L [-1,0,0,1,-1,0,0,1],.L [1,-1,-1,-1,1,1,1,1],.L [1,0,0,-1],.L [1,-1,-1,0,0,1,1,1],.L [-1,0,0,1],.L [-1,1,0,1,0,-1,0,-1]],.L [-1,0,0,1,1],.L [-1,1,-1,1,0,1],.L [-1,0,0,1,1,1],.L [-1,0,-1,1,1,0,1],.L [-1,0,0,1,1],.L [1,-1,1,-1],.L [-1,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [-1,0,0,1],.L [-1,1,-1,1],.L [1,0,0,0,-1,-1],.L [1,-1],.L [1,0,0,0,0,-1],.L [1,0,-1,0,0,-1,1],.L [-1,0,1,0,0,1],.L [1,-1,0,0,0,0,1],.L [1,-1,0,0,1],.L [1,0,-1,1,0,-1]],.L [-1,0,0,1,1,1],.L [1,0,0,-1,-1,-1],.N [6,0,7,3,1,4,2,5] [.L [-1,0,0,1],.L [-1,1,-1,1,0,0,1],.L [-1,1,0,0,0,0,1],.L [1,-1,0,0,0,0,-1],.L [-1,1,0,0,0,1,1],.L [-1,1,-1,0,0,1,1],.L [-1,0,0,0,0,1,1],.L [-1,1,0,0,0,0,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,1,0,-1,-1],.L [-1,1,0,-1,0,1,1],.L [-1,0,1,-1,0,1,1],.L [-1,0,0,0,1,1,1],.L [2,-1,-1,2,0,-1,-1],.L [1,0,-1,1,0,-1],.L [-1,0,0,0,1,1,1],.L [-1,0,1],.L [-2,-1,1,0,2,1,1],.L [2,1,-1,0,-2,-1,1]],.L [-1,0,0,1,1],.L [-1,0,1,1],.L [-1,0,1,1,1],.L [-1,0,1,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,1,0,-1,-1,-1],.L [-1,-1,1,1,1,1],.L [-1,-1,1,1,1,1],.L [-1,-1,1,1,0,1],.N [6,4,2,0,3,5,7,1] [.L [1,0,-1,0,0,0,1],.L [1,0,0,-1],.L [-1,-1,0,1,1,1,1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,-1],.L [-1,0,-1,1,1,1,1],.L [-1,1,0,0,0,1],.L [1,-1,0,1,0,-1,-1],.L [1,0,1,0,-1,-1,-1],.L [-1,1],.L [-1,1,0,-1,0,1,1],.L [-1,1,0,-1,0,1],.N [0,5,2,6,7,4,1,3] [.L [-1,0,1],.L [-1,0,0,0,1,1],.L [1,0,-1],.L [1,0,0,0,-1,-1],.L [-1,0,1,1],.L [-1,0,0,0,1],.L [1,-1,0,0,-1,0,1,1],.L [-1,0,1,1,0,0,0,-1],.L [1,0,-1,-1,1],.L [1,-1,0,-1,0,0,0,1],.L [-1,0,1,1,0,-1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,-1,0,0,0,1],.L [1,-1,0,0,-1,0,1,1],.L [1,-1,0,-1,0,0,1,1],.L [-1,1,-1,0,1,1],.L [-1,0,0,1,-1,0,0,1],.L [1,-1],.L [1,0,1,0,0,-1,-1,-1]],.L [-1,1,0,-1,0,0,1]],.L [-1,0,1]],.N [0,5,3,1,4,7,6,2] [.L [-1,-1,0,1,2,1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.N [4,6,7,2,0,5,3,1] [.L [-1,0,1,0,0,-1],.L [-1,0,1,1,0,-1,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,1,0,1,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [-1,1,-1,1,0,1],.L [-1,1,-1,1,0,1],.L [-1,0,0,1],.L [-1,0,-1,1,1,1,1],.L [1,-1,1,0,0,-1],.L [-1,1,-1,0,0,1,1],.L [-1,0,-1,1,1,1,1],.L [1,0,1,0,-1,-2,-1],.L [-1,0,0,0,1,1,1],.L [-1,1,-1,0,0,1],.L [1,-1,1,0,0,-1],.L [-1,0,0,-1,1,1,1]],.L [-1,0,-1,1,1,1],.L [1,0,1,-1,-1,-1],.L [1,0,1,-1,-1,-1],.N [7,2,6,1,3,5,0,4] [.L [-1,0,0,1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1,-1,1,0,1],.L [-1,1,-1,1,0,1,1],.L [-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,-1,1,-1,0,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [1,-1,1,0,0,-1,-1],.L [1,-1],.L [1,-1,1,0,0,-1],.L [-1,1,-1,0,0,1,1],.L [-1,0,0,0,1,1,1],.L [1,-1,1,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1]],.L [-1,1,0,1],.L [1,-1,1],.L [-1,1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1,0,0,-1],.L [-1,1,1,0,-1,-1],.L [-1,0,1]],.L [-1,1],.L [-1,0,0,1,1],.N [7,0,5,2,6,3,4,1] [.N [0,7,1,3,5,2,6,4] [.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,0,1,1],.L [1,-1,0,1,0,-1,-1],.L [-1,1,0,0,0,1,1],.L [1,-1,-1],.L [1,-1,-1,1],.L [1,-1,-1,1],.L [-1,1,0,0,0,1],.L [-1,1,1],.L [-1,0,1,0,1,1],.L [1,-1,-1,1],.L [-1,0,0,0,0,1,1],.L [1,0,-1,0,-1],.L [1,0,-1,0,-1],.L [-1,0,0,0,1,1],.L [1,-1,-1,0,0,0,1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1],.L [-1,0,0,1,1],.L [1,1,0,-1,-1]],.N [7,1,4,3,6,2,5,0] [.N [7,5,0,3,6,2,4,1] [.L [-1,0,1],.L [1,0,-1,-1,1],.L [1,0,-1,-1,0,0,0,1],.L [1,0,-1,-1,0,0,0,1],.L [1,0,-1,-1,0,-1,0,1],.L [1,1,-1,-1,1,-1],.L [-1,-1,0,1,0,1,0,1],.L [-2,-1,1,1,1,1,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,0,-1,-1,-1],.L [1,0,0,-1],.L [-1,0,0,0,1,0,1],.L [-1,0,-1,0,1,1,1,1],.L [-2,1,-1,0,2,1,2,1],.L [1,0,0,0,0,0,-1],.L [-2,1,-1,0,2,1,2,-1],.L [2,-1,1,-1,-1,-1,-1],.L [2,-1,1,0,-2,-1,0,1],.L [1,-1,0,0,-1,0,0,1],.L [-1,1,-1,-1,1,0,1,1]],.L [1,-1,-1,1],.L [-1,0,1,0,1],.N [0,2,5,6,3,4,7,1] [.L [-2,-1,1,0,1,1,1,1],.L [-2,-1,1,1,2,1],.L [2,1,-1,-2,-1,-1,-1,1],.L [-1,0,0,0,1,1,1],.L [1,0,-1,-1,0,-1,0,1],.L [-1,0,0,0,1],.L [-2,-1,1,2,1,1,1,-1],.L [1,0,0,0,0,-1,-1],.L [2,-1,-1,-1,0,-1,0,2],.L [-2,1,1,1,0,1],.L [2,1,-1,-3,0,-1,0,2],.L [1,0,0,-1,0,-1,0,1],.L [-1,0,0,1,0,1],.L [2,-1,-1,-2,1,-1,1,1],.L [1,0,0,-1,0,-1,0,1],.L [1,-1,0,0,0,0,0,1],.L [-1,1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1,0,0,0,0,-1]],.L [-1,1,1],.L [1,1,0,0,-1,-1,-1],.L [1,0,-1],.L [-1,-1,0,1,1,1,1],.L [1,0,-1,0,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,-1,0,-1,0,1],.L [1,1,0,-1,-1,-1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [1,0,0,0,0,-1],.L [-1,1,1,0,0,0,-1],.L [1,-1,-1,0,0,0,1],.L [-1,0,0,1],.L [-1,0,0,1,1],.L [-1,1]],.L [-1,0,1,1],.N [3,4,7,5,0,2,1,6] [.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1,-1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,0,1],.L [-1,1,-1,0,0,0,1],.L [-1,0,0,0,1,1,1],.L [-1,0,0,1,1,0,1],.L [-1,1,0,0,0,-1],.L [-1,1,-1,0,0,0,1],.L [-1,1,-1,0,0,0,1],.L [-1,1,0,0,0,-1,1],.L [1,-1,1],.L [1,0,0,0,-1,0,-1],.L [-1,0,0,1,0,0,1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1]],.L [-1,0,1,1,1],.L [-2,-1,1,1,1,1],.L [-1,0,1,1],.L [-1,0,1,0,1],.L [-1,0,1,1,1],.L [1,0,0,-1,-1,-1],.L [-1,0,1],.L [-2,1,1,1,1,-1],.L [1,0,0,-1,-1],.L [1,-1,0,-1],.L [1,0,0,0,-1],.L [2,-1,-1,-1,-1,1],.L [1,-1,0,-1],.L [1,-1,0,-1,0,1],.L [1,-1],.L [2,-1,1,-1,-1,-1]]]
def c_k8_m2_p3_2 : Cert := .N [4,1,2,0,7,3,5,6] [.N [3,0,2,7,4,1,5,6] [.L [1,0,0,0,-1],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.L [1,-1,-1],.L [1,0,0,-1,-1,-1],.L [1,0,-1],.L [1,-1,-1,0,0,1],.L [-1,1,1],.L [-1,0,0,1,1,1],.L [-1,1,1,1],.L [-1,1,1,0,0,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,1],.L [-1,1],.L [-1,0,0,1,0,1],.L [-1,0,1,1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.N [4,3,0,2,6,1,7,5] [.L [-1,-1,0,0,1,1,1],.L [1,1,0,0,-1,-1,-1],.L [1,0,0,-1,0,-1],.L [1,0,-1,-1],.L [-1,0,1,1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [1,0,0,0,0,-1,-1],.L [-1,0,0,1,0,1,1],.L [-1,1,0,1,0,1],.L [1,0,0,-1],.L [1,-1,-1,0,1],.L [-1,0,1,1],.L [1,-1,0,-1],.L [1,-1,-1,0,1,0,1],.L [-1,1,1,1,-1,0,-1],.L [-1,1,0,0,0,1],.L [-1,0,0,1],.L [1,-1],.L [-1,1]]],.L [1,0,-1,0,-1],.N [6,5,0,7,3,1,2,4] [.L [1,1,-1,-1,0,-1],.L [-1,0,1,1],.L [1,1,-1,-1,-1,-1],.L [-1,-1,1,1,1,2],.L [-1,0,1,0,1,1],.L [1,0,-1],.L [-1,-1,1,1,1,1],.N [5,7,1,2,4,3,0,6] [.L [-1,1,0,0,0,-1],.N [5,6,0,4,1,3,7,2] [.L [2,-1,1,2,-2,-2,-1,-2],.L [-1,0,0,0,1,1],.L [1,0,0,0,0,-1,0,-1],.L [-1,0,0,-1,1,1,1,2],.L [-1,0,0,0,1,1,0,1],.L [-2,-1,-1,0,2,2,1,2],.L [-1,0,-1,0,1,1,0,2],.L [-1,-1,0,0,1,1,1,1],.L [-1,-1,1,1],.L [-1,0,0,0,1,0,1,1],.L [-2,-1,0,1,0,1,0,2],.L [1,1,-1,-1,1],.L [-1,-1,1,1],.L [-2,-1,1,2,0,0,1],.L [-1,-1,1,1,-1],.L [-1,-1,1,1,0,0,0,-1],.L [-1,0,0,1],.L [-1,0,1,0,0,-1],.L [1,0,-1,-1,1,1,0,1],.L [1,0,0,0,0,0,-1]],.L [-1,0,1],.L [1,-1,-1,1,0,0,1],.L [1,0,0,0,-1,-1,-1],.L [-1,0,1,0,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1,0,0,1],.L [-1,0,0,1,0,1,1],.L [1,0,-1,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,0,-1,-1],.L [-1,-1,0,1,1,1,2],.L [1,0,0,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,-1,0,1,1,2,1],.N [6,0,4,1,3,7,2,5] [.L [-1,0,-1,0,1,1,1,1],.L [-1,0,-1,0,1,1,0,2],.L [-1,1,0,0,0,0,0,1],.L [-1,1,0,0,1],.L [-1,0,0,0,1,0,1,1],.L [1,0,0,0,0,0,0,-1],.L [-1,1,0,0,0,0,0,1],.L [1,-1,-1,-1,1,1,1,1],.L [-1,0,0,1,0,0,1],.L [1,0,0,0,0,-1,-1,-1],.L [-1,1],.L [-1,1,1,1,-1,-1,-1,-1],.L [-1,0,0,1],.L [1,0,-1,-1,1,0,0,1],.L [-1,0,1,0,0,-1],.L [1,0,-1,-1,1,1,0,1],.L [1,1,-1,0,0,0,-1],.L [1,0,0,0,0,0,-1],.L [1,0,-1,0,0,0,0,1],.L [-1,-1,0,0,1,1,1]],.L [-1,-1,0,1,1,1,1],.L [1,0,1,-1,0,-1,-1]],.L [-1,0,0,1,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,1,0,0,1],.N [5,0,3,1,4,7,6,2] [.L [-1,0,-1,1,1,1,1],.L [1,0,1,0,-1,-1,-2],.L [-1,0,0,0,1,1,1],.L [1,-1,0,0,-1],.L [-1,1,0,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,0,0,0,1,1],.L [1,-1,0,0,-1],.L [1,-1,0,-1],.L [-1,0,0,1,0,1,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,-1,0,0,0,1],.L [-1,1,1,0,0,-1,-1],.L [1,-1,-1,0,0,1,1],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,-1,0,0,0,1],.L [-1,0,0,1]],.L [-1,0,0,0,1,1],.L [-1,1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1,1],.L [1,-1,1]],.L [-1,0,1,1,1],.L [1,0,-1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,1,1],.L [-1,1,0,1,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1,0,-1],.L [-1,1,1,1],.L [1,-1],.N [4,2,1,3,6,0,5,7] [.L [1,1,0,-1,-1,-1],.L [-1,0,0,0,1,1],.L [-1,-1,1,1,1,1],.L [-1,-1,1,1,2,1],.L [1,0,0,-1,-1,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [-1,0,0,1,1,1],.L [-1,0,1,0,1,1],.N [2,5,0,4,6,1,7,3] [.L [-1,-1,0,0,1,1,1],.L [1,1,0,0,-1,-1,-1],.L [1,0,1,-1,-2,-1],.L [-1,0,-1,1,2,1,1],.L [-1,0,0,1,1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,0,-1,0,-1],.L [-1,0,0,1,1,0,1],.L [-1,1,0,1,1],.L [1,0,1,-1,-1,-1],.L [-1,0,-1,1,1,1,1],.L [-1,0,0,1,0,0,1],.L [1,-1,0,-1],.L [-1,1,-1,1,1],.L [-1,1,-1,1,1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [1,-1],.L [-1,1]],.L [-1,0,0,0,1,1],.N [2,6,1,5,3,4,0,7] [.L [-1,0,-1,1,0,1,1],.N [6,4,7,0,3,1,5,2] [.L [-1,0,0,0,1],.L [-2,-1,0,-1,3,2,1,1],.L [1,1,-1,1,-1,-1,-1],.L [-1,-1,1,-1,1,1,1,1],.L [-1,0,0,0,1,1,0,1],.L [-2,-1,-1,0,2,2,1,2],.L [-1,-1,0,0,1,1,1,1],.L [-1,-1,0,0,1,1,1,1],.L [-1,0,0,1,0,0,0,1],.L [1,0,0,0,0,-1,-1,-1],.L [-2,-1,0,1,1,0,1,1],.L [-1,0,0,1,0,-1,0,1],.L [-1,0,0,1,0,0,0,1],.L [-2,1,-1,2,0,0,1,2],.L [-2,-1,1,0,0,0,1,2],.L [1,0,0,-1,1,0,0,-1],.L [2,-1,0,-1,1,0,-1,-1],.L [1,0,-1,0,1],.L [-2,1,0,1,-1,0,1,1],.L [-1,1]],.L [-1,1],.L [1,-1,1,0,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,1,0,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,0,0,1,1,0,1],.L [1,-1,0,1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,1,1],.L [-1,0,1,0,0,0,1],.L [-1,0,0,0,1,1],.L [1,0,0,0,-1,-1],.L [1,0,-1],.N [5,2,7,0,3,1,6,4] [.L [-1,-1,0,0,1,1,1],.L [-1,-1,-1,1,1,1,1,1],.L [1,0,0,-1],.L [1,1,0,-1,0,0,-1,-1],.L [-1,-1,0,0,1,1,2,1],.L [-1,0,-1,0,1,1,1,1],.L [-1,0,0,0,1,0,1],.L [1,0,0,0,0,0,-1,-1],.L [-1,0,0,0,1,0,1,1],.L [-1,0,0,0,1,0,1,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1,0,-1,0,1],.L [-1,0,0,0,1,0,0,1],.L [-1,1,0,0,1],.L [-1,0,0,0,0,0,1,1],.L [1,0,-1,0,0,1],.L [1,-1,-1,1],.L [-1,0,1,0,0,-1],.L [-1,1,1,-1],.L [-1,0,0,-1,1,1,0,1]],.L [-1,-1,0,1,1,1,1],.L [-1,-1,0,1,1,1,1]],.L [-1,1,0,0,0,1],.L [1,0,-1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,-1,0,0,1]],.L [-1,1,0,1],.N [3,5,1,4,7,0,2,6] [.L [1,-1,1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [1,0,0,-1,-1,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [-1,0,1,1,0,1],.N [3,5,0,6,1,4,2,7] [.L [1,1,-1,0,0,0,-1],.L [-1,-1,0,1,1,0,1],.L [1,0,-1,0,0,0,-1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [-1,-1,0,1,1,0,1],.L [-1,-1,0,1,1,0,1],.L [1,0,0,0,-1,0,-1],.L [-1,0,-1,1,1,1,1],.L [-1,0,0,1,1,0,1],.L [1,0,0,0,0,0,-1],.L [-1,0,-1,1,1,0,1],.L [-1,0,-1,1,1,1,1],.L [-1,1,-1,1,1,1],.L [1,-1],.L [-1,0,-1,1,1,1],.L [-1,1,-1,1,0,1],.L [-1,1,-1,0,1,1],.L [1,-1],.L [1,-1,0,0,0,-1,1]],.L [-1,0,0,1,0,1],.N [6,5,1,3,7,2,0,4] [.N [5,7,1,2,4,3,0,6] [.L [1,-1,-1,-1,1,1,1,1],.L [1,-1,-1,-1,1,1,0,1],.L [2,-1,-2,-1,1,0,1,1],.L [-2,1,2,1,-1,0,1,-1],.L [1,0,0,0,0,-1,-1,-1],.L [2,-1,-2,-1,1,2,1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1,0,0,0,1],.L [-1,0,0,0,1,0,1,1],.L [-2,1,2,-1,-1,0,1,-1],.L [-1,0,0,0,0,0,1,1],.L [1,0,0,0,0,0,-1,-1],.L [-1,0,0,-1,1,1,1,1],.L [1,0,0,0,0,0,-1],.L [-2,-1,0,-1,1,2,3,1],.L [-1,0,0,-1,1,1,2],.L [-1,-1,-1,0,1,1,1,2],.L [-1,0,0,-1,1,1,1],.L [1,0,1,0,-1,0,-1,-1]],.L [-1,-1,0,1,1,1,1],.L [-1,0,1,0,0,0,1],.N [2,0,3,5,1,6,4,7] [.L [1,0,0,0,0,0,-1],.L [1,0,0,0,0,-1,-1],.L [-1,0,0,0,0,1,1,1],.L [-2,1,-1,-1,1,2,2,2],.L [2,-1,1,1,-1,-2,-2,-2],.L [-2,-1,-1,1,1,2,2,2],.L [-1,0,0,1,0,0,0,1],.L [-1,0,-1,0,1,1,1,2],.L [-1,0,-1,0,1,1,1,2],.L [-1,0,0,0,1,1,0,1],.L [2,-1,1,-1,1,0,0,-2],.L [1,-1,1,0,0,0,0,-1],.L [-1,1,0,-1,0,1],.L [-1,1],.L [-1,1,0,0,0,0,-1],.L [-1,1,0,-1,0,1],.L [1,-1,0,0,0,0,1],.L [-1,1,0,-1],.L [-1,1,1,-1,0,0,-1,-1],.L [-1,0,0,0,1]],.L [-1,0,0,1,0,1,1],.L [1,0,-1,1,0,0,-1],.L [-1,0,1,0,0,0,1],.L [-1,0,1,0,0,0,1],.L [1,0,-1,0,0,0,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,0,1,0,-1,0,1],.L [1,-1,-1,1,1],.L [1,0,0,0,0,-1,-1],.L [-1,1,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,1,0,1],.L [1,-1,0,0,0,-1,1],.L [1,-1,0,0,0,0,1],.L [1,-1,0,0,0,0,1],.L [-1,0,-1,1,1,1]],.L [-1,-1,1,1,1,1],.L [1,0,-1],.L [-1,-1,1,1,1],.L [1,1,-1,-1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,-1,1,1,1]],.N [6,2,0,3,5,7,1,4] [.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1,0,-1],.L [-1,0,1,1,1],.L [1,-1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1,-1],.L [1,0,-1,0,-1],.L [1,-1,0,0,0,-1],.L [1,0,0,-1,-1,-1],.L [1,-1,1,0,0,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,0,0,1,1,1],.L [-1,1],.L [1,-1,1,0,0,-1],.L [-1,1,-1,1,0,1],.L [-1,1,-1,0,0,1],.L [-1,0,0,1,0,1],.N [7,2,1,4,0,6,5,3] [.L [1,-1],.L [1,-1],.L [-1,1,-1,1,1,1],.L [-1,0,-1,2,1,1],.L [-1,0,0,1,1,0,1],.L [-1,0,-1,1,1,1],.L [-1,0,-1,1,1,1,1],.L [-1,0,-1,1,1,1,1],.L [-1,0,0,0,1,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,1,0,1],.L [1,0,0,0,-1,0,-1],.L [-1,0,0,0,1,1,1],.L [-1,0,-1,1,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,-1,0,1,1,0,1],.L [1,1,-1,0,0,0,-1],.L [-1,0,1]]],.N [4,1,3,5,0,7,2,6] [.N [2,7,0,5,1,6,4,3] [.L [-1,0,-1,1,1,1],.L [1,1,0,0,-1,-1,-1],.L [-1,-1,0,0,1,1,2],.L [-1,-1,0,1,1,1,1],.L [-1,0,0,1,1,0,1],.L [-1,-1,0,0,1,1,1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1,1,0,1],.L [-1,1,0,1,1],.L [-1,0,0,0,1,0,1],.L [1,0,-1,0,0,1,-1],.L [1,0,0,0,-1,0,-1],.L [1,0,-1,0,0,0,-1],.L [-1,0,1,0,0,-1,1],.L [-1,0,0,0,1,0,1],.L [1,-1,-1,0,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,1,0,0,-1]],.L [-1,0,0,1,0,1],.L [-1,0,0,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1,-1,-1],.L [1,-1,1,0,0,-1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,1],.L [-1,0,0,1,1,1],.L [-1,0,1,0,1,1],.L [1,-1],.N [4,6,5,1,3,7,0,2] [.L [1,0,0,0,-1],.L [1,1,-1,0,-1,0,-1],.L [-1,0,1,0,0,0,1],.N [4,0,7,1,3,5,2,6] [.L [-1,0,0,-1,1,1,1],.L [1,-1,0,1],.L [1,-1,0,1,0,0,-1],.L [-2,1,1,-1,0,1,1,1],.L [2,-1,-1,1,0,-1,-1,-1],.L [2,-1,-1,1,0,1,1,-1],.L [-2,1,1,-1,0,-1,1,1],.L [-1,0,1,0,0,0,0,1],.L [-1,0,1,0,0,0,0,1],.L [-1,0,0,0,1,0,1,1],.L [-1,1,0,0,0,-1],.L [1,-1,-1,0,1,1,1],.L [1,-1,-1,0,1,1],.L [1,-1],.L [2,-1,-1,-1,2,1,1,-1],.L [-1,0,0,0,0,0,1,1],.L [-1,0,0,1,0,0,0,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1]],.L [-1,0,0,1,1,0,1],.L [-1,0,1,0,0,-1,1],.L [-1,0,1,0,0,0,1],.L [-1,0,1,0,0,0,1],.L [1,0,-1,0,0,0,-1],.L [-1,0,0,1,0,1,1],.L [1,0,-1,1,0,0,-1],.L [-1,1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,0,0,0,1],.N [3,7,6,5,1,4,2,0] [.L [2,-1,0,-1,-1,1,0,1],.L [-2,1,0,1,1,1,0,-1],.L [1,-1,0,-1,0,0,1],.L [1,-1,0,0,0,-1],.L [-1,1,-1,0,1,2,1],.L [-1,0,0,0,1],.L [1,-1,0,-1,0,0,1],.L [-1,1,-1,0,1,2],.L [1,-1,1,0,-1,-2],.L [-1,0,0,0,1,1,0,1],.L [-1,0,0,1,0,0,-1,1],.L [-2,1,-2,1,1,3,0,1],.L [-1,0,-1,0,1,1,1,1],.L [-1,0,-1,0,1,2,1,1],.L [-1,0,0,0,0,1,0,1],.L [-1,0,0,0,0,1,0,1],.L [1,0,0,0,0,-1,0,-1],.L [-2,1,-2,-1,1,3,2,1],.L [1,0,0,1,0,-1,-1,-1],.L [2,1,0,1,-1,-1,-2,-1]],.L [-1,1,0,0,-1,0,1],.L [1,0,0,0,0,-1,-1],.L [1,-1,0,0,1],.L [-1,0,0,1,0,1],.L [-1,0,-1,1,1,1]],.L [1,0,-1,0,-1],.L [-1,0,1,1,1],.L [1,0,-1],.L [-1,-1,1,1,1],.L [1,0,-1,-1],.L [-1,-1,1,1,1],.L [1,0,-1],.L [-1,0,1]]]
def c_k8_m2_p4 : Cert := .N [2,0,3,5,1,7,4,6] [.L [1,0,0,-1],.L [1,0,-1,-1],.L [-1,0,1,1,1],.L [-1,0,1,1,1],.L [-1,1,1,1,1],.N [6,3,0,2,7,4,1,5] [.L [1,-1,-1,1],.L [1,0,-1,0,-1],.L [1,0,-1,0,-1],.L [1,0,-1,-1,-1],.L [1,0,-1,0,-1,-1],.L [1,0,0,0,-1],.L [1,0,-1,0,-1],.N [0,3,7,5,2,6,1,4] [.L [-1,1,1,0,-1,-1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [1,0,-1,-1],.L [-1,0,0,1,1,1,1],.L [-1,0,1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1,1],.L [-1,-1,0,2,1,2,1],.L [-1,0,0,1,1,1,1],.N [1,2,5,6,0,3,4,7] [.L [1,-1,1,0,0,0,-1,-1],.L [1,0,1,0,-1,-1,-1,-1],.L [1,0,1,0,-1,-1,-2,-1],.L [1,0,1,0,-1,-1,-2,-1],.L [1,0,0,0,0,-1,-1,-1],.L [1,0,1,0,-1,-1,-2],.N [1,5,3,6,0,2,7,4] [.L [4,3,-1,4,-2,-3,-4,-6,-4],.L [-4,-1,-1,-4,2,5,4,6,4],.L [1,0,0,1,-1,-1,0,-1,-1],.L [-8,3,-1,-4,2,5,4,10,8],.L [-1,0,0,0,0,1,1,1,1],.L [1,0,0,1,-1,-1,0,-1],.L [-2,1,-1,0,2,1],.L [-4,3,-1,0,2,1,0,2],.L [4,-1,-1,0,-2,-3,0,-2],.L [-8,3,-1,4,2,5,4,2],.L [4,-1,3,0,-2,-3,0,-2],.L [2,-1,1,0,0,-1,0,-2],.L [-8,3,-1,4,2,5,-4,2],.L [-2,1,-1,2,0,1],.L [1,-1,0,0,0,0,1],.L [8,-5,-1,-4,2,-3,4,2],.L [-4,3,-1,4,-2,1,0,-2],.L [-2,1,1,2,0,-1,-2,-2],.L [4,-1,-1,-4,2,1,0,2],.L [-1,0,0,1,-1,0,1]],.L [1,0,1,0,-1,-1,-2,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,1,0,-1,-1,-1,-1],.L [1,0,0,-1],.L [1,1,0,-1,-1,-1],.L [1,0,0,-1,-1],.L [1,1,0,-1,-1],.L [1,1,0,0,-1,-1,-1],.L [-1,-1,1,0,1,1],.L [-1,-1,1,0,0,1],.L [-1,0,1],.L [-1,0,1,0,0,0,-1]],.L [1,0,0,-1,-1],.L [1,1,0,-2,-1,-1,-1],.L [-1,0,-1,1,2,1,1],.L [1,1,0,-1,-1,-2],.L [1,1,0,-1,-1,-1,-1],.L [1,1,1,-1,-2,-2,-1],.L [1,1,1,-1,-1,-2,-1],.L [1,0,1,0,-1,-1,-1],.L [-1,0,-1,0,1,1,1]],.L [1,0,-1,0,-1,-1],.L [-1,0,1,1,1,1],.N [2,5,7,0,3,1,4,6] [.L [-1,1],.L [-1,1,0,0,1],.L [-1,1,1],.L [-1,1,1],.L [-1,0,0,1,1,1,1],.L [-1,1,1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,0,0,0,1],.L [-1,0,0,0,1,1,1],.L [-1,0,0,1,1,1,1],.L [-1,1],.L [-1,0,0,0,0,1,1],.N [2,4,0,7,3,5,1,6] [.L [1,0,0,1,0,-1,-1,-1],.L [1,0,-1],.L [1,-1,-1,0,1,0,0,1],.L [-1,0,1,0,0,1,1],.L [-1,0,0,0,1,1,1,1],.L [1,-1,-1,0,1,0,1,1],.L [1,-1,0,0,0,0,0,1],.L [1,-1,0,-1,0,0,1,1],.L [-1,1,0,0,0,1],.L [-1,0,0,0,1,1,1,1],.L [1,-1,0,-1,0,1,1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,0,0,0,1],.L [-1,0,0,1,1,0,0,1],.L [-1,0,0,1],.N [6,0,4,7,1,2,5,3] [.L [-1,-1,0,0,0,1,1,1,1],.L [20,13,-11,-2,-4,-20,-9,2,-2],.L [-20,-7,9,-2,-4,20,11,2,18],.L [10,3,-1,-2,6,-10,-9,-8,-12],.L [1,0,0,0,0,-1,-1,0,-1],.L [-5,-2,4,3,1,0,1,-3,-2],.L [1,0,-1,0,0,0,0,1],.L [-1,0,0,1,-1,0,1,1,1],.L [-10,3,-1,8,-4,0,11,2,8],.L [5,-2,-1,-2,1,0,-4,-3,-2],.L [20,-7,-11,-2,16,0,-9,2,-2],.L [5,-2,-1,-2,6,0,-4,-3,-2],.L [-5,3,-1,3,-4,0,6,2,3],.L [10,-7,-1,-2,6,0,-9,-8,-2],.L [-5,3,-1,3,-4,0,1,2,3],.L [-1,1,-1,1,-1,0,1,1,1],.L [1,-1],.L [10,-7,9,-2,6,0,-9,-8,-12],.L [-20,13,-11,-2,-4,0,11,22,18],.L [20,-7,9,-2,-4,0,-9,-18,-2]],.L [-1,0,0,1,1],.L [-1,0,0,1],.L [-1,0,-1,0,1,1,1,1],.L [-1,-1,-1,0,2,1,1,2]],.L [-1,0,0,1,0,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,0,0,0,1,1],.L [1,1,0,-1,-1,-1,-1],.L [-1,0,-1,0,1,1,1],.L [1,1,0,-1,0,-1,-1],.L [1,1,1,-1,-1,-1,-1]],.N [4,2,6,1,5,7,0,3] [.L [1,0,1,-1,-1,-1],.L [1,0,1,0,-1,-1,-1],.L [1,1,1,-1,-2,-2,-1],.L [-1,0,-1,1,2,1,1],.L [1,0,0,-1,-1,0,-1],.L [1,1,1,-1,-1,-2,-1],.L [1,1,0,-1,-1,-1,-1],.L [-1,0,-1,1,1,1,1],.L [1,0,0,-1,-1,0,-1],.L [-1,0,0,1,1,1,1],.L [1,1,0,-1,-1,0,-1],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1,1,0,1],.L [-1,0,1,1,0,0,1],.N [5,1,3,4,6,2,7,0] [.L [-2,1,-1,0,0,1,2,1],.L [-1,0,0,0,0,1,0,1],.L [1,0,1,0,-1,-1,-1,-1],.L [1,0,1,1,-1,-2,-2,-1],.L [-1,0,0,0,1,1,1,1],.L [-1,0,0,-1,0,1,1,1],.L [-1,-1,-1,-1,1,2,2,2],.L [-2,-1,-1,-2,2,3,4,3],.L [-1,0,0,-1,1,1,2,1],.L [1,0,0,0,-1,0,-1,-1],.L [-1,-1,0,0,1,1,0,1],.L [-1,-1,0,0,1,1,1,1],.L [1,0,0,0,-1,0,-1],.L [-2,-1,1,0,2,1,2,1],.L [-1,-1,0,-1,1,2,1,1],.L [1,0,0,1,-1,-1,-1],.L [2,1,-1,0,-2,-1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1,0,-1],.L [-1,0,1]],.L [-1,0,0,0,1,0,1],.L [-1,0,1,0,0,0,1],.L [-1,1,1,0,-1,-1],.L [-1,0,1,1],.L [-1,1,1,0,-1,-1]],.L [1,1,-1,-1,-1,-1],.L [1,0,-1,-1,0,-1],.L [1,1,-1,-1,-1],.L [-1,-1,1,1,1,1],.L [-1,-1,0,2,1,1],.L [-1,-1,0,1,1,1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,0,1]],.L [-1,0,0,1,1],.N [2,6,1,4,7,0,3,5] [.L [-1,-1,1,0,1,2],.L [-1,-1,1,1,1,2],.L [-1,-1,1,1,1,2],.L [-1,-1,2,1,1,2],.L [1,0,-1,0,-1,-1],.L [-1,-1,1,1,0,2],.L [-1,0,1,0,0,1],.L [1,0,-1,0,0,-1],.L [-1,0,1,0,1,1],.L [-1,0,1,1,1,1],.N [7,4,6,0,2,5,1,3] [.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [1,0,1,-2,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1,-1,0,-1],.L [1,0,1,-1,-1,-1,-1],.L [1,0,1,-1,-1,-1,-1],.L [-1,-1,-1,2,2,1,2],.L [-1,0,-1,1,2,1,2],.L [1,0,0,0,-1,-1,-1],.L [-1,-1,-1,2,1,1,2],.L [1,1,0,-1,-1,0,-1],.L [-1,-1,0,1,1,0,2],.L [-1,-1,0,1,1,1,2],.L [1,1,0,-1,-1,0,-1],.L [1,0,0,0,-1,0,-1],.L [-1,0,0,0,1,1,1],.N [3,0,5,7,2,1,4,6] [.L [1,0,1,-1],.L [1,0,0,-1,0,0,0,1],.L [1,0,0,-1,0,0,-1,1],.L [1,0,0,-1],.L [-1,0,0,0,1,1,1,1],.L [1,0,0,-1,0,0,0,1],.N [1,5,0,2,4,7,3,6] [.L [-1,0,0,0,0,0,1,0,1],.L [-8,3,4,-2,-1,0,2,1,7],.L [16,-5,-4,-2,7,0,-14,-7,-17],.L [-4,3,0,2,-1,0,2,1,3],.L [4,-1,0,-2,-1,0,-2,-3,-1],.L [-4,3,0,-2,-1,0,2,1,3],.L [-16,11,-4,-2,-9,0,18,9,15],.L [1,-1],.L [8,-5,4,-2,-1,0,-6,-7,-1],.L [-8,3,-4,-2,-1,8,10,9,7],.L [8,-5,4,-2,7,0,-6,-7,-9],.L [-1,1,-1,1,-1,0,1,1,1],.L [-4,3,-4,2,-1,0,2,5,3],.L [16,-5,12,-2,7,-16,-14,-23,-17],.L [-16,11,-4,14,-9,0,2,9,-1],.L [-8,3,-4,6,-1,0,2,9,-1],.L [1,0,0,0,0,-1,0,-1],.L [-1,0,-1,1,0,0,1,1],.L [8,3,4,-2,-1,-8,-6,-7,-1],.L [-16,-5,-4,-2,7,16,2,9,-1]],.L [1,-1,0,0,-1],.L [1,-1,-1],.L [1,0,0,0,-1,-1,0,-1],.L [1,-1,0,0,-1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,-1,0,0,0,0,1],.L [1,-1,0,0,-1],.L [1,-1,-1,0,0,1,0,1],.L [1,0,-1],.L [-1,0,1,-1,1,1,1,1],.L [-1,0,1,-1,0,1,1,1],.L [-1,0,0,-1,1,1,1,2],.L [-1,0,0,-1,1,1,0,2]],.L [-1,0,0,0,0,1,1],.L [-1,0,1,-1]],.L [1,0,-1,0,0,-1],.L [1,-1],.L [1,-1],.N [7,0,3,4,1,2,6,5] [.L [1,-1,-1,1,1,0,1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,0,0,1,1],.L [1,0,0,-1,0,-1,-1],.L [-1,1,0,-1,0,1],.L [-1,0,0,0,0,1,1],.L [1,0,0,0,0,-1,-1],.L [-1,0,-1,1,1,2,2],.L [1,0,0,0,-1,-1,-1],.N [0,3,7,4,1,2,6,5] [.L [1,0,-1,-1,1,1,0,1],.L [-1,0,1,0,0,0,1],.L [-1,1,1],.L [-1,0,1,0,0,0,1,1],.L [1,0,0,0,-1,0,-1,-1],.L [-1,1,1,0,0,0,0,-1],.L [-1,1,0,0,1],.L [-1,0,1,0,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,0,0,1,1,1,1],.L [-1,0,1],.N [7,4,3,6,0,2,1,5] [.L [-1,0,1,1,0,0,0,0,-1],.L [-8,-3,6,4,-1,8,1,3,-2],.L [-4,-3,2,4,-1,4,1,3,2],.L [-2,-1,0,2,-1,2,1,3,2],.L [1,0,0,0,0,-1,0,-1,-1],.L [2,1,-2,0,1,-2,-1,-1],.L [-1,-1,1,1,-1,1,1,1,1],.L [8,5,-2,-4,7,-8,-7,-13,-10],.L [4,1,-2,0,3,-4,-3,-5,-6],.L [-2,-1,0,0,-1,2,3,3,4],.L [1,1,0,0,0,-1,0,-1,-1],.L [2,1,0,0,1,-2,-1,-3,-2],.L [-2,-1,0,0,-1,2,1,3,4],.L [-8,-3,-2,-4,-1,8,9,11,14],.L [4,1,2,0,3,-4,-3,-5,-6],.L [-1,0,0,0,-1,1,1,1,2],.L [1,0,1,1,0,-1,-1,-1,-2],.L [-4,1,-2,0,-1,0,1,3,6],.L [8,-3,6,4,-1,0,-7,-5,-10],.L [4,-3,2,4,-1,0,-3,-1,-2]],.L [-1,0,0,-1,1,1,1,2],.L [-1,0,0,0,1,1,0,1],.L [-1,0,0,-1,0,1,1,2],.L [-1,0,0,-1,1,1,1,2],.L [-1,0,-1,-1,2,2,1,2],.L [-1,0,-1,-1,2,1,1,2],.L [1,0,1,0,-1,-1,0,-1],.L [1,1,1,0,-1,-1,-1,-1]],.L [-1,0,0,0,0,1,1],.L [-1,0,-1,1,1,1,2],.L [1,1,0,-1,-1,-1,-1],.L [-1,0,-1,0,1,1,2],.L [-1,0,-1,1,1,1,2],.L [-1,-1,-1,2,2,1,2],.L [-1,-1,-1,2,1,1,2],.L [1,1,0,-1,-1,0,-1],.L [1,1,0,-1,-1,-1]],.N [0,2,1,5,3,6,4,7] [.L [1,0,0,0,0,0,-1],.L [1,1,0,-1,-1,-1,-1],.L [2,1,-1,0,-1,-2,-1],.L [1,1,0,-1,-1,-2,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,-1,0,1,1,1,1],.L [-2,-1,1,0,1,2,1],.L [-1,-1,0,1,1,2,1],.L [-1,0,0,0,1,1,1],.L [-1,0,0,1,1,1,1],.L [-1,0,1,-1],.L [-1,-1,0,1,1,1,1],.N [6,0,7,5,2,1,4,3] [.L [1,0,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,1,1,0,-2,-2,-2,-1],.L [4,2,3,-1,-6,-5,-4,-5],.L [-4,-2,-1,-1,6,7,4,7],.L [1,1,0,-1,0,-1],.L [2,2,1,-1,-2,-3,-2,-1],.L [-2,-2,-1,1,2,3,2,3],.L [-1,-1,0,0,1,2,1,2],.L [-1,0,0,0,1,1,1,1],.L [-2,-2,-1,1,2,3,2,1],.L [-1,-1,-1,1,1,1,1,1],.L [-1,-1,0,0,1,2,1,1],.L [-1,0,0,0,0,1,1,1],.L [-1,0,-1,0,1,1,1,1],.L [-1,0,0,0,0,1,0,1],.L [-1,0,0,0,0,1,1,1],.L [-1,0,0,-1,0,1,1,2],.L [-1,0,0,0,0,0,1,1],.L [-1,1,1,0,-1,-1,-1]],.L [-1,0,0,1,1,0,1],.L [1,0,-1,0,0,0,1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,1,1],.L [-1,0,-1,1,1,1,1],.L [-1,1],.L [-2,1,-1,2,1,0,1]],.L [1,-1,0,-1,0,1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1]],.L [-1,0,1,1,1],.L [-1,1,1,1,1],.N [6,4,7,0,5,2,1,3] [.L [1,0,-1],.L [-1,-1,1,1,1,1],.L [1,0,-1,-1],.L [-1,-1,1,2,1,1],.L [1,0,-1,-1,0,-1],.L [-1,-1,0,1,1,1],.L [1,0,-1,-1],.L [-1,-1,0,2,1,1],.L [1,0,-1,-1,0,-1],.L [-1,0,1,1,1,1],.N [3,7,5,1,4,2,6,0] [.L [1,-1,-1,0,1,0,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,0,0,1,1,1],.L [-1,0,0,1,1,1,1],.L [-1,1],.L [-1,0,0,0,1,0,1],.N [3,5,6,1,2,4,7,0] [.L [1,1,0,-1,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [-1,0,-1,0,1,2,1,1],.L [-1,0,0,0,1,1,1,1],.L [1,0,0,-1,-1,0,1],.N [5,3,7,4,2,1,6,0] [.L [-12,-4,1,7,9,4,-1,3,-6],.L [-6,-4,1,1,3,4,5,3],.L [-3,-1,1,1,0,1,2,3],.L [6,2,-5,1,-3,-2,-1,-3],.L [-1,0,0,0,0,1,1,1,1],.L [-1,-1,0,0,0,1,1,1,1],.L [3,2,-2,1,0,-2,-1,-3],.L [12,8,-11,7,-3,-8,-1,-9,-6],.L [-3,-1,1,-2,0,4,2,3,3],.L [-12,-4,1,-5,-3,16,11,15,18],.L [6,2,-5,1,3,-2,-1,-3],.L [-12,-4,13,-5,-3,4,-1,3,6],.L [1,0,-1,1,0,-1],.L [-1,0,0,0,-1,1,1,1,2],.L [1,0,-1,1],.L [-6,2,1,-5,-3,4,5,3,6],.L [12,-4,1,7,9,-8,-13,-9,-18],.L [-12,8,1,-5,-3,4,-1,3,6],.L [6,-4,1,1,3,-2,-1,-3,-6],.L [3,-1,1,1,0,-2,-1,0,-3]],.L [1,0,1,0,-1,-2,0,-1],.L [1,-1],.L [1,0,0,0,-1,-1,0,-1],.L [1,0,1,0,-1,-1,0,-1],.L [1,0,1,0,-1,-1,0,-1],.L [1,-1,1,0,-1],.L [-1,0,0,-1,1,1,1,2],.L [1,-1,1],.L [1,-1,0,0,0,1],.L [-1,1,0,-1,0,0,1,1],.L [-1,1,0,-1,0,0,1],.L [-1,0,0,-1,1,1,1,1],.L [-1,0,0,-1,0,1,1,1]],.L [-1,0,0,1,1,0,1],.L [1,0,0,-1,-1,0,-1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,0,1],.L [1,1,0,-1,-2,0,-1],.L [1,0,0,-1,-1,0,-1],.L [-1,0,-1,0,1,1,1],.L [1,1,0,-1,-1,0,-1],.L [-1,-1,-1,1,2,1,2],.L [-1,-1,-1,1,2,1,1],.L [1,0,1,0,-1,-1,-1],.L [-1,0,-1,0,1,1,1]],.N [1,3,6,0,4,7,5,2] [.L [-1,-1,0,1,1,1,1],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,-2,-1,-1,-1],.L [-1,0,0,1,1,1,1],.N [7,0,5,6,3,1,2,4] [.L [-1,0,1],.L [-1,1,1,0,0,0,-1],.L [1,-1,-1,-1,0,1,1,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1,1,1,1],.L [-1,1,1,0,-1,0,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,-1,0,0,1],.L [1,-1,0,-1],.L [1,0,0,0,0,-1,-1,-1],.L [1,-1,0,-1,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [-1,0,0,0,0,1,1,1],.L [-1,0,-1,0,1,1,1,1],.L [-1,0,0,0,0,0,1,1],.L [1,0,1,0,-1,-1,-1,-1],.L [-1,0,0,0,0,0,1,1],.L [1,1,1,0,-1,-1,-2,-1],.L [-1,-1,-1,-1,1,2,2,2]],.L [1,1,0,-1,-1,-1,-1],.L [-1,0,-1,1,1,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [1,1,1,-1,-2,-1,-1],.L [-1,0,-1,1,1,1,1],.L [1,0,0,-1,-1],.L [-1,0,-1,1,2,1,1],.L [-1,0,-1,0,1,1,1],.L [1,0,0,-1,-1],.L [1,-1],.L [-1,0,0,1,1],.L [-1,1],.L [-1,1]],.N [5,2,4,6,0,3,7,1] [.L [1,0,0,0,-1],.L [1,0,0,-1,-1],.L [-1,0,-1,0,2,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [-1,0,-1,0,1,1,1],.L [1,0,1,0,-1,-1,-1],.L [-1,-1,-1,1,2,2,2],.L [-1,0,-1,1,1,2,1],.L [1,0,0,-1,0,-1,-1],.L [-1,-1,-1,1,2,1,2],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,-2,-1,-1,-1],.L [-1,-1,0,2,1,1,2],.L [1,1,0,-1,-1,-1,-1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,0,1,1],.N [4,1,6,3,5,0,7,2] [.L [-1,-1,-1,0,2,1,1,2],.L [-1,0,-1,0,1,1,1,2],.L [1,0,1,-1,-1,-1,0,-1],.L [-1,0,-1,0,1,2,1,2],.L [-1,0,0,0,1,1,1,1],.L [1,0,1,-1,-1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1,1,1,1],.L [1,0,0,-1,-1,0,0,1],.N [1,4,6,2,0,5,3,7] [.L [5,2,3,4,-1,-7,-5,-4,-8],.L [20,7,18,9,4,-27,-20,-29,-33],.L [-1,0,-1,0,-1,1,1,2,2],.L [10,-3,8,-1,4,-7,-10,-9,-13],.L [-5,2,-2,-1,-1,3,5,6,7],.L [-1,0,-1,0,-1,1,1,2,1],.L [-5,2,-2,-1,-6,3,5,6,7],.L [5,-3,3,-1,4,-2,-5,-4,-3],.L [-10,7,-2,-1,-6,3,10,11,7],.L [10,-3,-2,-1,4,-7,-10,-9,-3],.L [5,-3,3,-1,4,-2,0,-4,-3],.L [-1,1,-1,1,-1,0,0,1],.L [1,-1],.L [20,-13,-2,-11,4,-7,0,-9,7],.L [-10,7,-2,9,-6,-7,0,1,-3],.L [20,-13,-2,-11,4,13,0,-9,7],.L [-5,2,3,4,-1,-2,0,1,-3],.L [5,-3,-2,-1,-1,3,0,1,2],.L [-20,7,18,9,4,-7,0,-9,-13],.L [1,0,-1,0,-1,0,0,1,1]],.L [1,0,0,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,-1],.L [-1,1,0,0,0,1],.L [1,-1,-1,0,1,0,0,1],.L [1,-1,-1,0,1,0,1,1],.L [1,0,-1,0,0,0,0,1],.L [-1,0,1,-1,0,0,1]],.L [-1,0,0,0,0,1,1],.L [1,0,-1,-1,1]],.L [-1,0,0,1,1,1],.L [-1,-1,0,1,1,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,1,1],.L [1,-1],.L [1,-1],.L [-1,0,0,0,1,1]],.N [5,1,3,0,7,2,4,6] [.L [1,-1,1],.L [1,-1],.L [1,-1],.L [1,-1,0,0,-1],.L [-1,0,1,1,1,1],.L [-1,0,0,0,1,1],.L [1,-1],.L [-1,0,1,0,1,1],.L [1,0,-1,0,-1,-1],.L [1,0,-1,0,-1,-1],.N [1,2,5,7,3,6,0,4] [.L [1,1,-1,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,1,-1,-1,0,-1],.L [-1,0,0,1,1,1,1],.N [1,2,4,0,7,5,6,3] [.L [1,0,1,0,-1,0,-1,-1],.L [-1,0,0,-1,0,1,1,2],.L [1,-1,0,0,0,0,0,-1],.L [1,-1,0,0,0,0,0,-1],.L [-2,1,0,-1,2,2,1,3],.L [-1,0,0,-1,1,1,1,1],.L [-1,1,1,-1,0,0,0,1],.L [-1,1,1,-1,0,1,0,1],.L [2,-1,0,1,-2,-2,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,0,1,-1,0,1,0,1],.L [-2,1,2,-1,0,2,-1,1],.L [1,0,0,0,-1,-1],.L [1,0,-1,0,0,-1],.L [1,-1,-1,0,1,0,1],.L [1,0,0,0,-1,-1],.L [-1,0,1,0,0,1],.L [-1,0,0,0,1,1],.L [1,0,0,-1,-1,0,0,1],.L [-1,-1,0,0,1,1,1]],.L [1,0,-1,0,0,-1,1],.L [-1,0,0,1,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [1,0,-1,0,0,0,1],.L [1,0,-1,-1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,0,1,0,1],.L [1,-1],.L [-1,1,-1,1,1,0,1],.L [1,-1],.L [-1,0,-1,1,1,1,1],.L [-1,0,-1,1,1,1,1]],.L [1,0,-1,0,-1],.N [6,2,1,7,3,4,0,5] [.L [-1,-1,-1,1,1,2,2],.L [-1,0,0,1,0,0,1],.L [-1,0,0,1,0,1,1],.L [-1,0,0,1,0,1,1],.L [1,0,0,-1,0,-1,-1],.N [0,5,7,3,4,2,1,6] [.L [-1,0,1,0,0,0,-1],.L [1,0,0,-1],.L [1,1,-1,-1,0,0,1],.L [-1,0,1,0,0,1],.L [3,-1,-1,-1,0,-2,-1,-1],.L [1,0,0,-1,0,0,0,1],.L [-3,-1,2,2,0,1,-1,-1],.L [3,-1,-1,-1,0,-2,-1,2],.L [-1,1,0,0,0,1,1],.L [-1,0,0,0,1,1,1,1],.L [-1,0,1,0,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,0,0,1,0,1,1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,0,0,1,1],.L [1,0,1,0,-1,-1,-2,-1],.L [-1,1,0,-1,0,1,0,1],.L [-1,0,0,-1,1,1,1,1],.L [-1,1,-1,-1,1,1,2,1]],.L [-1,0,0,0,0,1,1],.L [-1,1],.L [-1,1,0,0,0,0,1],.L [2,-1,-1,0,-1,0,-1],.L [1,0,-1,0,1],.L [1,0,-1],.L [-1,1,0,0,0,-1,1],.L [-2,1,1,0,1,0,1],.L [-1,1,0,0,0,-1],.L [-1,1],.L [1,-1,-1,0,0,1,1],.L [-1,1,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,0,0,-1]],.L [1,0,-1,-1,-1],.N [2,4,3,0,6,1,5,7] [.L [1,0,0,0,0,-1],.L [1,0,0,0,-1,-1],.L [-1,0,-1,1,1,2,1],.L [2,1,1,-2,-1,-3,-3],.L [-2,-1,-1,2,3,3,3],.N [6,4,2,5,0,3,7,1] [.L [-1,0,0,-1,1,1,1,1],.L [3,2,1,2,-3,-5,-4,-2],.L [-1,0,0,-1,1,2,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [-3,-1,1,-1,0,4,2,1],.L [-2,0,1,-1,0,3,1,1],.L [1,0,0,0,0,-1,-1],.L [3,-1,-2,-1,0,-2,-1,1],.L [2,0,-1,-1,0,-1,-1,-1],.L [1,1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,-1,-1],.L [1,0,-1,-1,0,0,0,1],.L [-2,0,1,1,0,1,1,1],.L [-1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-2,2,1,1,0,-1,-1,-1],.L [-3,2,1,2,0,-2,-1,1],.L [1,0,0,-1,0,1]],.L [-1,0,-1,1,1,1,1],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [-1,0,0,1,1,1,1],.L [1,1,0,-1,0,-1,-1],.L [1,1,0,-1,0,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [1,0,-1,-1],.L [-2,-1,-1,2,1,1,3],.L [-1,0,0,0,1,0,1],.L [-1,0,0,1,1,0,1],.L [1,1,0,-1,-1,0,-1],.L [-1,0,0,1,0,0,1],.L [1,0,-1,0,0,1]],.L [-1,-1,1,1,1,1],.L [-1,-1,2,1,1,1],.N [2,4,1,7,3,0,6,5] [.L [-1,1,0,-1,0,0,1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,0,0,1,1],.L [1,0,0,-1,0,-1,-1],.L [-1,1,0,0,0,-1,1],.L [1,0,-1],.L [-1,1,0,0,0,0,1],.L [-1,0,0,1,0,1,1],.L [-1,0,0,1,1,1,1],.L [1,0,-1,0,1],.L [1,0,-1],.L [-1,0,0,1,0,1,1],.L [2,1,-1,-2,-1,-1,-1],.N [4,6,0,7,2,1,5,3] [.L [-1,0,0,-1,1,1,1,1],.L [-1,1,0,-1,1,1,0,1],.L [2,0,-1,1,-2,-1,-1,-1],.L [-2,0,1,-1,2,1,1,3],.L [1,0,0,0,-1,-1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1,0,-1],.L [1,0,0,0,-1,0,0,-1],.L [1,0,0,0,-1,-1,0,-1],.L [-1,0,0,0,1,1,1,1],.L [1,0,-1],.L [-1,0,1,0,0,0,0,1],.L [-1,0,1,0,0,0,0,1],.L [1,0,0,-1,0,0,-1],.L [1,1,-1,-1,0,1],.L [1,1,-1,-1],.L [1,0,0,-1],.L [1,1,0,-1,0,0,-1],.L [1,1,0,-1,0,0,-1],.L [-2,0,-1,1,0,1,1,1]],.L [1,0,0,-1,0,-1],.L [1,1,0,-2,-1,-1],.L [1,1,0,-1,-1,-1],.L [1,1,0,-1,-1,-1],.L [1,1,0,-1,-1,-1]],.L [-1,-1,1,1,1,1],.L [-1,-1,1,1,1,1]],.N [6,1,7,4,3,0,5,2] [.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.L [1,-1,-1,1],.L [-1,0,1,0,1,1],.L [-1,0,1,1,1,1],.L [1,-1,0,0,1],.L [1,-1,0,1],.L [1,-1],.L [1,-1],.L [-1,0,1,1,1,1],.L [1,-1,0,0,0,1],.N [1,5,0,2,4,7,3,6] [.L [-1,0,0,0,1,0,1],.L [1,1,0,-1,-1,-1,-1],.L [1,0,0,0,-1,0,-1],.L [1,0,0,-1,-1,0,-1],.L [-1,0,0,1,1,1,1],.L [-1,0,-1,0,2,1,1],.L [-1,0,-1,1,2,1,1],.L [-1,0,-1,1,2,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [-1,1,-1,0,1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,-1,1,1,1,1],.N [2,5,0,6,3,4,7,1] [.L [-1,0,0,-1,0,2,1,1],.L [-1,0,0,-1,1,2,1,1],.L [-1,-1,0,-1,2,2,2,1],.L [-2,-1,1,-2,2,4,3,2],.L [1,0,0,0,-1,-1,-1],.L [-1,-1,0,-1,2,2,1,1],.L [1,1,0,0,-1,-1,-1],.L [-1,-1,1,-1,1,2,1,1],.L [2,1,-1,0,-2,-2,-1],.L [-2,-1,1,0,2,2,1,2],.L [-1,-1,1,-1,1,1,1,1],.L [-1,-1,1,-1,1,1,1,1],.L [1,0,-1],.L [-1,0,1,0,0,0,0,1],.L [1,1,0,0,-1,-1,-1],.L [-1,0,1],.L [1,0,0,-1,-1,1],.L [-1,0,1],.L [1,0,0,-1,0,1],.L [1,-1,0,-1,1,1,1]],.L [-1,1],.L [1,0,0,-1,0,-1],.L [-1,1],.L [-1,1],.L [-1,0,0,1,0,1]],.L [1,-1],.L [1,0,-1,-1,-1],.N [1,3,0,6,4,2,7,5] [.L [-1,0,0,0,0,1,1],.L [-1,0,0,0,0,1,1],.L [-1,1,0,0,0,0,1],.L [-1,1,-1,1,1,1,1],.L [1,0,0,-1,0,-1,-1],.L [-1,0,-1,1,1,1,1],.L [1,-1],.L [-1,1,-1,1,1,1,1],.L [1,-1,0,-1],.L [1,0,0,-1,-1,-1],.L [-1,1,-1,1,1,0,1],.L [1,0,1,-1,-1,-1,-1],.L [1,-1,0,-1],.L [-1,0,-1,2,2,1,1],.L [-1,0,-1,1,1,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.N [2,4,0,7,3,5,1,6] [.L [-1,1,0,-1,0,1,1,1],.L [1,-1],.L [-1,1,1],.L [1,0,0,0,-1,-1,-1],.L [-1,0,0,0,1,1,1,1],.L [-1,1,1,0,0,0,-1],.L [-1,0,1,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,0,1,1,1,1],.L [1,0,0,-1,0,1],.N [3,4,6,1,7,2,0,5] [.L [-2,-1,-1,2,0,2,1,1],.L [1,1,1,-1,-1,-1],.L [4,3,1,-2,-4,-4,1,-1],.L [-8,-5,1,2,4,8,1,7,4],.L [-4,-1,1,2,0,4,1,3,4],.L [-1,-1,0,0,0,1,1,1,1],.L [-8,-5,1,2,4,8,1,-1,4],.L [-2,-1,1,0,0,2,1,1,2],.L [2,1,-1,0,0,-2,-1,-1,-2],.L [1,0,0,0,0,-1,-1,0,-1],.L [8,3,1,2,-4,-8,1,-1,-4],.L [-4,-1,1,-2,0,4,1,3,4],.L [1,0,0,0,0,-1,0,0,-1],.L [-8,3,1,-6,-4,8,9,7,12],.L [-1,0,1,-1,0,0,0,1,1],.L [4,-1,-3,2,0,0,1,-1,-4],.L [2,-1,-1,2,0,0,-1,-1,-2],.L [8,-5,-7,2,4,0,1,-1,-4],.L [-1,1,1,-1,-1,0,1,1,1],.L [-4,3,1,-2,-4,0,5,3,4]],.L [1,0,0,-1],.L [-1,-1,0,0,2,1,1,1],.L [1,0,0,-1,0,0,0,1],.L [-1,0,0,1],.L [1,1,0,-1,-1],.L [1,1,0,-1],.L [-1,-1,0,0,1,1,1,1],.L [1,1,1,0,-1,-1,-1,-1]],.L [1,0,0,-1,-1],.L [1,1,0,-1,-1,-1]],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.N [5,7,0,4,6,2,1,3] [.L [1,-1,0,-1,0,1],.L [1,0,0,-1,-1],.L [1,0,0,-1,-1],.L [-1,0,-1,2,2,1,1],.L [1,0,0,-1,-1,0,-1],.N [7,4,3,0,6,5,2,1] [.L [1,-1,0,-1,1,1,0,1],.L [-1,1,0,0,0,0,1],.L [-1,1,0,0,0,0,1],.L [1,0,-1,0,-1],.L [1,0,0,0,-1,-1,-1],.L [-1,1,0,0,-1,0,1],.N [3,7,2,5,0,6,1,4] [.L [3,1,-1,0,-1,-1,1,-3,1],.L [6,4,-1,-3,-1,-4,-2,-6,1],.L [-3,-2,2,3,-1,2,1,3,1],.L [12,4,-1,-9,5,-16,-8,-12,-5],.L [-6,-2,-1,3,-1,8,4,6,7],.L [1,1,0,0,0,-1,-1,-1],.L [-1,-1,1,1,-1,1,1,1,1],.L [6,4,-1,-3,5,-10,-8,-6,-5],.L [-12,-8,-1,3,-7,20,16,12,19],.L [12,4,-1,3,5,-16,-20,-12,-17],.L [6,4,-1,-3,5,-4,-8,-6,-5],.L [-6,-2,-1,3,-7,8,10,6,7],.L [3,1,2,0,2,-4,-5,-3,-5],.L [-1,0,0,0,-1,1,2,1,2],.L [-1,0,0,1,-1,1,1,0,1],.L [1,0,1,0,0,-1,-1,0,-1],.L [-3,1,-1,0,-1,2,4,0,4],.L [-3,1,-1,0,-1,2,1,0,4],.L [-6,4,-1,-3,-1,2,4,0,7],.L [3,-2,2,3,-1,-1,-2,0,-2]],.L [-1,0,0,-1,1,2,1,1],.L [-1,0,0,-1,1,2,2,1],.L [1,0,0,0,0,-1,-1,-1],.L [-1,0,0,-1,1,1,1,1],.L [1,0,-1],.L [-1,0,1,-1,1,1,1,1],.L [1,1,0,0,-1,-1,-1,-1],.L [-1,0,1,-1,1,1,0,1],.L [-1,0,0,-1,1,2,1,1],.L [-1,-1,0,-1,2,2,1,2],.L [-1,-1,0,-1,2,2,1,1],.L [1,1,0,0,-1,-1,0,-1],.L [1,1,0,0,-1,-1,0,-1]],.L [1,0,0,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [1,0,0,-1,0,-1,-1],.L [-1,0,-1,1,1,1,1],.L [1,0,1,-1,-1,-1,-1],.L [-1,-1,-1,1,2,2,2],.L [-1,-1,-1,1,2,2,2],.L [-1,-1,-1,1,2,2,1],.L [1,1,0,0,-1,-1,-1],.L [-1,-1,0,0,1,2,1],.L [-1,0,-1,1,1,1,1],.L [-1,0,0,0,0,1,1],.L [-1,0,0,0,0,1,1]],.L [1,0,0,-1,-1],.L [-1,-1,0,2,1,1]],.L [-1,1,1,0,1],.N [0,2,4,1,6,5,7,3] [.L [1,1,-1,-1,0,-1],.L [1,0,0,-1,0,-1],.L [-1,-1,1,1,0,2],.L [1,0,-1,-1,0,-1],.L [1,0,-1,-1,0,-1],.N [4,7,2,1,5,0,6,3] [.L [1,-1,0,-1,0,0,1],.L [-1,1,0,1],.L [1,-1,-1,0,0,0,1],.L [1,-1,-1],.L [1,0,0,-1,-1,0,-1],.L [1,-1,-1,0,1,0,1],.L [1,0,-1],.L [1,0,-1,0,0,-1],.L [1,0,0,-1,-1,0,-1],.L [-1,0,0,1,1,1,1],.L [1,0,-1],.L [1,0,0,0,-1,0,-1],.N [7,2,1,5,6,4,3,0] [.L [1,0,-1,-1,0,1,0,1],.L [1,0,0,-1],.L [1,-1,0,-1,0,1,0,1],.L [-1,0,1,0,1,1],.L [-1,0,0,0,1,1,1,1],.L [1,-1,0,-1,1,1,0,1],.L [-1,1],.L [-1,1,1,0,0,0,0,-1],.L [-1,0,0,0,0,1,1,1],.L [1,0,0,0,0,-1,-1,-1],.L [-1,1,0,0,0,0,-1],.L [-1,0,0,0,0,1,0,1],.N [4,0,3,6,5,1,2,7] [.L [-1,0,-1,0,-1,1,2,1,2],.L [2,-1,1,1,2,-2,-2,-1,-3],.L [-1,0,0,-1,-1,1,2,1,2],.L [1,-1],.L [1,0,0,0,0,0,-1,-1,-1],.L [-1,0,0,-1,-1,1,1,1,2],.L [1,0,0,1,0,0,-1,-1,-1],.L [-2,1,1,-1,0,0,0,1,1],.L [2,-1,-1,1,0,0,0,-1,-1],.L [-1,0,0,0,0,1,1,1,1],.L [-2,1,1,-1,0,0,0,1,-1],.L [-1,1],.L [-1,1,1,0,0,0,-1,0,-1],.L [1,0,0,0,-1,0,0,-1],.L [-1,1,1,0,0,0,-1,-1,-1],.L [-1,0,1],.L [1,0,-1,0,-1,0,1,0,1],.L [1,0,-1,0,-1,1,1,0,1],.L [-2,-1,1,1,2,0,0,1,-1],.L [1,0,0,-1,-1,0,1,0,1]],.L [-1,0,-1,-1,1,2,1,2],.L [1,0,0,0,0,-1],.L [-1,0,-1,-1,1,2,1,1],.L [-1,0,-1,-1,1,2,1,2],.L [-1,0,0,-1,1,1,0,1],.L [-1,0,0,-1,1,1,1,1],.L [-1,-1,0,-1,1,2,1,2]],.L [-1,0,0,0,1,1,1],.L [-1,0,0,0,1,0,1],.L [-1,0,0,0,1,0,1],.L [-1,-1,0,0,1,1,2],.L [1,1,0,-1,-1,0,-1],.L [1,1,0,0,-1,-1,-1],.L [-1,-1,-1,1,1,1,2]],.N [4,0,3,6,5,7,2,1] [.L [-1,-1,-1,1,1,1,2],.L [-1,0,-1,1,1,1,1],.L [-1,-1,-1,1,2,1,2],.L [-1,-1,-1,2,2,1,2],.L [1,0,0,-1,-1,-1],.L [-1,-1,-1,1,1,1,2],.L [1,1,0,-1,-1,-1,-1],.L [1,1,0,-1,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [-1,0,0,1,1,1,1],.N [5,6,0,7,3,4,2,1] [.L [1,-1],.L [1,0,0,0,-1,-1],.L [2,-1,1,0,-2,-1,-1,-1],.L [-1,0,-1,-1,2,2,1,2],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,-1,-1,2,1,1,2],.L [-1,0,-1,-1,2,1,1,2],.L [-2,-1,-1,-2,4,3,3,3],.L [1,0,0,0,-1,0,-1,-1],.L [1,0,1,0,-1,0,-1,-1],.L [-1,-1,-1,-1,2,2,1,2],.L [-1,-1,-1,-1,2,2,2,2],.L [-1,-1,0,0,1,1,2,1],.L [-1,-1,0,0,1,1,1],.L [-1,-1,0,0,1,1,2],.L [-1,-1,0,0,1,1,1,1],.L [1,0,0,0,0,0,-1],.L [-1,0,0,0,0,0,1,1],.L [-2,-1,1,0,0,1,1,1]],.L [-1,-1,0,1,1,1,1],.L [-1,0,0,1,1,1],.L [1,0,-1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,-1,-1,0,0,0,1],.L [1,0,-1,0,0,-1,1],.L [1,0,-1],.L [1,-1,-1,0,1,0,1]],.N [1,3,5,7,0,6,2,4] [.L [-1,0,1,-1,0,1],.L [-1,0,1,0,0,1],.L [1,1,-1,0,-1,-1,-1],.L [-1,0,0,1,0,1,1],.L [-1,0,0,1,1,1,1],.L [1,1,-1,0,-1,-1],.L [-1,-1,0,1,2,1,1],.L [-1,-1,0,1,2,1,1],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1,-1,-1],.L [1,0,-1],.L [1,0,0,-1,-1],.N [7,4,3,0,6,1,5,2] [.L [1,1,1,0,-2,-2,-1,-1],.L [1,0,1,0,-1,-1,-1,-1],.L [-1,0,-1,-1,2,2,1,2],.L [1,1,0,0,-2,-1,-1,-1],.L [-1,0,0,0,1,1,1,1],.L [-1,0,-1,-1,1,2,1,2],.L [-1,0,0,-1,1,1,1,1],.L [-1,-1,0,-1,2,2,1,2],.L [-1,0,0,0,0,1,1,1],.L [1,0,0,0,0,-1,-1,-1],.L [-1,0,0,-1,1,0,1,1],.L [-1,0,0,0,0,0,1,1],.N [1,5,6,2,0,4,7,3] [.L [-1,1,0,1,0,0,-1,-1,-1],.L [-1,0,0,1],.L [-1,0,1,1,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,0,0,-1,-1,0,-1],.L [-1,0,1,1,0,-1,-1,0,-1],.L [1,0,-1,0,0,1],.L [-1,0,1,0,-1,0,1,0,1],.L [1,0,-1],.L [1,0,0,0,0,-1,-1,-1],.L [-1,0,1,0,-1,0,0,0,1],.L [1,0,0,0,1,-1,-1,0,-1],.L [-1,-1,0,0,-1,2,2,1,2],.L [-1,0,0,0,-1,2,1,1,1],.L [-1,-1,0,0,-1,1,2,1,2],.L [1,1,0,0,0,-1,-1,-1,-1],.L [1,1,0,1,0,-1,-2,-2,-2],.L [1,1,0,1,0,-1,-2,-1,-2],.L [1,0,0,1,0,-1,-1,-1,-1],.L [1,0,1,1,0,-2,-2,-1,-1]],.L [-1,1,1,0,-1,-1],.L [1,0,0,0,0,0,0,-1],.L [-1,1,1,0,-1,-1,-1],.L [-1,1,1,0,-1,-1],.L [-1,0,1,0,0,-1],.L [-1,0,1],.L [1,0,-1,-1,1,1,0,1]],.L [1,0,0,-1,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1,0,-1],.L [1,0,1,-2,-1,0,-1],.L [1,-1,0,0,1],.L [1,0,1,-1,-1,0,-1],.L [-1,1,-1,1]],.L [-1,0,1,1,0,1],.L [-1,0,1,1,1,1],.L [-1,-1,1,1,0,1],.L [-1,0,0,1,0,1],.L [-1,0,1,1,0,1],.L [-1,0,1,1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,1,1],.L [-1,0,1,0,1],.L [1,-1,0,0,-1,1]],.L [-1,0,1,0,1],.L [-1,1,1,0,1],.N [4,3,7,1,6,2,5,0] [.L [1,-1,0,0,-1,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1,0,0,-1],.L [-1,0,1,1,1,1],.L [-1,1,0,-1,1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,1,1],.L [-1,0,1,0,1,1],.L [-1,0,1,1,1,1],.L [-1,0,1,0,0,1],.L [-1,0,1,0,0,1],.N [7,2,1,4,0,6,3,5] [.L [1,-1,-1,1,1,0,1],.L [1,0,-1],.L [1,0,-1,0,0,-1],.L [1,0,0,-1,-1,0,-1],.L [1,0,0,-1,0,-1,-1],.L [1,0,-1],.L [1,0,0,0,-1,0,-1],.N [4,1,5,6,2,0,7,3] [.L [-1,0,0,0,0,1,0,1],.L [-1,0,0,0,0,1,0,1],.L [-1,1,1,0,-1,0,0,-1],.L [-1,1,0,0,0,1],.L [1,0,0,0,-1,-1,0,-1],.L [-1,0,0,-1,1,1,0,1],.L [1,0,-1,0,1],.L [1,0,-1,1,0,0,0,-1],.L [1,0,-1],.L [-1,0,0,0,1,1,1,1],.L [1,0,-1,1],.L [1,0,0,1,-1,-1,0,-1],.L [1,0,-1],.L [-1,0,0,-1,2,1,1,1],.L [-1,1,0,-1,1],.L [1,0,0,0,-1,0,-1],.L [1,0,0,0,-1,0,-1],.N [0,3,6,4,1,2,7,5] [.L [-1,0,0,-1,-1,2,1,1,2],.L [1,0,0,1,0,-1,-1,-1,-1],.L [-2,-1,1,-1,0,2,1,2,2],.L [2,1,-1,1,0,-2,-1,-2,-2],.L [1,0,0,0,0,-1,0,-1,-1],.L [-2,-1,1,-1,0,2,1,2],.L [1,1,0,0,0,-1,0,-1,-1],.L [-1,-1,1,0,0,1,0,1],.L [1,0,0,0,-1,0,0,-1],.L [-1,0,0,0,0,1,1,1,1],.L [-1,-1,1,0,0,1],.L [-1,0,1],.L [-1,0,1,0,1,0,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,0,1,-1,0,0,-1],.L [-2,1,1,1,2,-2,-1,0,-2],.L [1,0,0,-1,-1,1,0,0,1],.L [1,0,0,-1,-1,1,1,0,1],.L [-1,0,0,1],.L [2,-1,1,-1,0,0,-1]],.L [1,0,0,0,-1,0,-1],.L [1,1,1,0,-2,-1,-1,-2]],.L [1,0,0,-1,0,-1,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,0,0,-1],.L [1,0,0,-1,0,0,-1],.L [-1,-1,0,1,1,1,2],.L [-1,-1,-1,2,2,1,2],.L [1,1,0,-2,-1,0,-1],.L [1,1,0,-1,-1,-1,-1],.L [-1,-1,-1,2,2,1,2],.L [-1,-1,-1,2,1,1,2],.L [-1,0,-1,1,1,1,1],.L [-1,0,-1,1,1,0,1]],.L [1,0,-1,-1,0,-1],.N [7,1,2,4,6,3,5,0] [.L [1,0,-1],.L [1,0,-1],.L [1,-1,-1,0,0,0,1],.L [1,0,-1,0,0,-1],.L [-1,0,0,1,1,1,1],.L [1,-1,-1,1,0,0,1],.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,1,0,0,1,1],.L [1,0,0,0,-1,-1,-1],.L [1,-1,0,0,-1,0,1],.L [1,0,0,-1,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,1,-1,-1,-1,-1],.N [6,1,4,2,7,0,5,3] [.L [-1,1,1,0,0,0,-1],.L [1,0,-1],.L [1,0,-1,-1,0,0,0,1],.L [1,0,-1,-1],.L [1,0,0,0,-1,-1,0,-1],.L [1,0,-1,-1,1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1,0,0,-1],.L [1,1,0,0,-1,-1,-1,-1],.L [-1,0,0,0,1,1,1,1],.L [1,0,0,-1,0,0,-1,1],.N [2,0,5,7,3,6,1,4] [.L [7,-2,4,-1,5,-3,-7,-4,-4],.L [10,-3,9,2,4,-11,-10,-9,-6],.L [1,0,1,1,0,-1,-1,-2,-1],.L [-1,0,0,0,-1,2,1,1,1],.L [2,1,1,0,0,-3,-2,-3,-2],.L [1,0,1,1,0,-1,-1,-1,-1],.L [2,1,1,2,0,-3,-2,-3,-2],.L [-1,0,0,-1,-1,2,1,1,2],.L [4,3,1,2,0,-7,-4,-5,-6],.L [-4,-1,1,-2,0,5,4,3,6],.L [7,5,4,6,-2,-10,-7,-11,-4],.L [4,3,1,2,0,-7,-4,-5,-2],.L [-1,-1,0,0,0,2,1,1,1],.L [1,1,0,0,-1,-1,-1,-1],.L [-4,-1,1,-2,0,5,0,3,2],.L [1,1,0,0,-1,-1,0,-1],.L [-7,-2,4,-1,5,4,0,3,3],.L [-2,-1,1,0,0,1,0,1,2],.L [-10,-3,9,2,4,-1,0,1,4],.L [-1,0,1,1,0,0,0,-1]],.L [1,1,0,0,-1,-2,-1],.L [1,0,1,0,-1,-1,-1,-1],.L [1,1,0,0,-1,-1,-1],.L [1,1,0,0,-1,-1,-1],.L [1,1,1,0,-1,-1,-2,-1],.L [1,1,1,0,-1,-1,-1,-1],.L [-1,0,-1,0,1,1,1,1],.L [-1,0,-1,-1,1,1,1,2]],.L [-1,0,0,0,1,1],.L [-1,0,-1,1,1,1,1],.L [-1,0,-1,1,1,0,1],.L [-1,0,-1,1,1,1,1],.L [-1,-1,-1,1,1,1,2]],.N [4,6,5,3,0,7,2,1] [.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,-1,-1,1,2,1,2],.L [-1,-1,-1,2,2,1,2],.L [1,0,0,-1,-1,-1],.L [-1,0,-1,1,1,0,1],.L [-1,0,-1,1,1,1,1],.L [-1,-1,-1,2,1,1,2],.L [-1,0,-1,2,1,1,1],.L [-1,0,0,1,1,1,1],.L [-1,-1,-1,1,1,1,2],.L [-1,-1,0,1,1,1,1],.L [-1,0,-1,1,1,1,1],.L [-1,0,0,0,1,1,1],.L [-1,-1,0,1,1,1,1],.L [1,0,0,-1,0,-1],.L [-1,0,0,1,0,1,1],.N [2,7,4,6,0,3,1,5] [.L [1,-1,0,-1,1,0,0,1],.L [1,0,0,0,-1,-1],.L [1,-1,0,0,-1],.L [1,0,0,0,-1,-1,-1],.L [1,0,0,0,-1,0,-1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1,-1],.L [1,0,1,0,-1,-1,-1,-1],.L [1,1,1,0,-2,-1,-1,-2],.L [-1,0,0,0,1,1,1,1],.L [1,0,0,1,-1,-1,0,-1],.L [1,1,1,1,-2,-2,-1,-2],.L [1,1,0,0,-1,-1,-1,-1],.L [1,1,0,0,-1,-1,-1,-1],.L [1,1,1,1,-2,-1,-1,-2],.L [1,1,0,0,-1,0,-1,-1],.L [-1,-1,0,-1,2,1,1,2],.L [-1,0,0,0,0,0,1,1],.L [-1,0,0,0,0,0,1,1],.L [-1,-1,0,0,0,1,1,1]],.L [1,0,0,-1,0,0,-1],.L [1,-1,-1,0,1,0,1]],.L [-1,-1,1,1,0,2],.L [-1,-1,1,1,0,1],.L [1,1,-1,-1,0,-1],.L [1,1,-1,-1,0,-1]],.L [-1,1,0,0,1],.L [1,-1]]
def c_k8_m3_noother3 : Cert := .N [4,6,0,2,3,1,5,7] [.N [7,6,4,0,3,2,1,5] [.L [-1,1],.N [5,3,7,4,0,1,6,2] [.L [1,-1,1],.L [1,-1],.L [1,-1,1,-1],.L [1,-1],.L [-1,1],.L [1,-1,1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1]],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.N [4,0,1,6,2,5,3,7] [.L [1,0,-1],.L [1,0,-1],.L [-1,1,1],.L [-1,1,1],.L [1,0,0,-1],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [-1,1]]],.N [1,0,5,2,3,4,6,7] [.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.N [7,1,0,5,2,4,3,6] [.N [3,2,6,5,0,4,1,7] [.L [-1,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,0,1],.L [1,0,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1,-1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [1,-1],.L [1,-1],.L [-1,1,-1,1]],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [-1,1],.L [-1,0,1],.L [-1,0,1]],.L [1,-1],.L [1,-1],.L [1,-1],.N [7,1,2,5,0,3,4,6] [.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,1]],.L [-1,1],.N [7,6,1,5,2,0,4,3] [.L [-1,1,-1,1],.L [1,-1,1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.N [6,5,3,4,0,2,7,1] [.L [1,0,0,-1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [1,0,-1,1,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,0,1,0,1],.L [-1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1]],.L [1,0,-1],.L [-1,0,1]],.L [-1,1],.L [-1,1],.L [1,-1,1]],.L [1,-1],.N [5,7,2,1,4,0,3,6] [.N [0,2,3,1,5,7,6,4] [.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [-1,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [-1,1],.L [-1,1,1,-1],.L [-1,0,1,-1]],.N [0,1,3,2,4,5,7,6] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [1,0,-1,1],.L [-1,1],.L [-1,1,1,-1],.L [-1,1],.L [-1,1],.L [-1,0,1,-1]],.L [1,0,-1],.L [-1,1],.N [0,2,3,1,4,6,7,5] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,-1],.L [-1,0,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,0,-1,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [-1,1],.L [-1,1,1,-1],.L [-1,0,1,-1]],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1,1]],.N [1,7,0,2,6,5,3,4] [.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [-1,1],.N [3,6,7,0,5,1,2,4] [.L [-1,0,1],.L [-1,1],.N [4,6,2,0,7,1,3,5] [.L [-1,0,0,1],.L [1,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,-1],.L [-1,1,-1,0,1],.L [-1,1],.L [1,-1,0,1]],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,-1,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.N [3,4,0,2,5,1,6,7] [.L [1,0,0,-1],.L [1,-1,0,-1,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [1,0,-1],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,0,1],.L [1,0,-1,1]]],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.N [7,5,4,2,3,1,0,6] [.L [-1,1,-1,1],.L [-1,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [-1,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [-1,1,0,1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,0,-1]],.L [1,-1,1]],.L [1,-1],.L [1,-1],.N [7,4,0,6,1,2,5,3] [.N [1,4,0,7,2,6,5,3] [.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1]],.N [2,0,5,1,6,4,7,3] [.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.N [2,1,3,0,6,7,4,5] [.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1],.L [1,1,-1,-1,1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,-1,1,1,-1],.L [-1,0,1],.L [1,0,0,-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1]],.L [-1,1],.L [1,0,-1,1],.L [-1,1],.L [-1,1],.L [1,0,-1,1]],.L [1,0,-1],.L [-1,1],.N [2,3,1,0,6,5,4,7] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [-1,1,1,-1],.L [-1,1],.L [1,-1],.L [-1,1,1,-1],.L [-1,1],.L [-1,1,1,-1],.L [-1,0,1,-1]],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1]],.L [1,-1],.L [1,-1],.L [1,-1],.N [6,0,2,7,1,5,3,4] [.N [4,5,3,6,2,1,7,0] [.L [1,0,-1,1],.L [1,-1,-1,1],.L [1,0,-1],.L [1,-1,-1,1],.L [-1,1,1,-1],.L [1,0,-1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,0,1],.L [1,-1,-1,1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,0,0,-1]],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.N [6,5,2,1,7,3,0,4] [.L [-1,0,1],.N [5,3,0,1,7,2,4,6] [.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,0,-1,1,-1],.L [-1,0,1,0,1],.L [1,0,-1,1,-1],.L [1,0,-1,1,-1],.L [1,0,0,0,-1],.L [1,0,-1,1,-1],.L [1,-1,0,1,-1],.L [-1,0,1,-1,1],.L [1,-1],.L [1,-1,0,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,0,1],.L [-1,1,0,1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [1,-1,1,-1],.L [-1,1,-1,1]],.L [-1,1]],.N [3,5,7,2,4,1,0,6] [.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.N [1,3,7,6,5,2,4,0] [.L [1,1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1,1,-1],.L [1,-1]],.L [-1,1],.L [1,0,-1],.N [0,2,6,1,7,5,3,4] [.L [1,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [1,-1,0,1],.L [-1,0,1],.L [1,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,-1,0,1]],.N [6,7,4,5,2,1,3,0] [.L [1,-1,0,1],.N [3,5,1,6,2,0,7,4] [.L [1,0,1,-1],.L [1,0,0,-1],.L [1,-1,1,0,-1],.L [-1,1,-1,1,1],.L [-1,1,-1,0,1],.L [1,-1,1,0,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,0,0,0,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [-1,1,-1,0,1],.L [1,-1],.L [1,0,-1]],.L [1,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,1,-1,-1],.L [1,0,0,-1]],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.N [3,6,4,0,5,1,2,7] [.L [-1,1],.N [3,0,4,2,1,6,7,5] [.L [1,-1,1,0,-1],.L [1,0,0,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,0,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,1],.L [-1,-1,2,1,-1],.L [1,0,-1,-1,1],.L [-1,-1,1,1],.L [-1,0,0,1],.L [-1,0,1,1,-1]],.L [1,-1,-1,1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [1,-1],.L [1,0,0,-1],.L [-1,1,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,1]]],.N [4,0,1,3,2,5,7,6] [.N [6,7,5,1,0,3,2,4] [.L [-1,0,1],.N [7,6,4,0,1,5,3,2] [.L [1,-1,-1,1,1],.L [-1,1,1,-1],.L [1,-1],.L [1,-1,-1,0,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,-1,-1,0,1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,0,-1],.L [1,0,0,-1]],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,-1],.L [1,0,0,-1],.L [1,-1],.L [-1,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1],.N [0,6,5,2,7,1,3,4] [.L [-1,1,-1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.N [5,3,0,1,7,2,4,6] [.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,0,0,0,-1],.L [1,-1],.L [1,0,0,0,-1],.L [-1,1],.L [-1,1],.L [-1,1,1,-1]],.L [1,0,-1]],.N [3,4,1,5,7,2,0,6] [.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1],.N [3,7,4,1,5,0,2,6] [.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,1,0,1],.L [1,-1,1],.L [1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,1,-1,0,-1],.L [1,0,-1]],.L [1,0,0,-1],.L [-1,1,0,1],.L [1,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,-1],.L [1,-1],.L [1,-1]]]]
def c_k8_m3_d3 : Cert := .N [4,7,3,2,5,0,1,6] [.L [-1,1],.N [5,6,3,4,2,1,7,0] [.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.N [5,0,3,2,1,6,4,7] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1,-1,0,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [-1,0,0,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,1],.L [-1,1,0,-1],.L [1,-1,0,1,1]],.L [-1,0,1],.L [1,-1],.N [0,4,5,1,3,6,2,7] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1,1,-1],.L [1,-1],.L [1,-1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [-1,1],.N [5,4,6,3,2,7,1,0] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,1],.L [1,-1,0,-1,1,1],.L [-1,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1]],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,0,1],.L [1,0,-1,1]],.L [1,-1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,-1],.L [-1,1,1],.L [1,-1,-1],.N [5,0,4,2,1,7,3,6] [.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.N [1,5,0,4,3,6,2,7] [.L [-1,0,0,0,1],.L [1,0,1,-1,-1],.L [-1,0,0,1,1],.L [-1,1,-1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [-1,0,0,1,1],.L [-1,1],.L [1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1]],.L [-1,0,0,1],.N [6,3,7,4,2,5,1,0] [.L [-1,0,1],.N [6,1,4,7,3,5,2,0] [.L [-1,1,0,-1,0,1],.L [-1,1,1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [-1,0,1],.L [1,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,0,0,0,-1,-1],.L [-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,-1,1,1,1],.L [1,1,0,-1,-1],.L [-1,0,-1,1,1,1],.L [-1,0,0,0,0,1]],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,0,-1,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,0,0,1,1],.L [1,0,0,-1],.L [1,-1,1,-1],.L [-1,0,0,1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]],.L [1,-1],.N [6,1,7,2,4,0,3,5] [.L [-1,1,0,-1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,0,0,1],.L [-1,1],.L [1,0,0,0,-1],.L [1,-1],.L [1,0,0,-1,-1],.L [-1,0,1],.N [1,0,6,2,4,7,3,5] [.L [1,0,-1,1],.L [1,0,0,0,0,-1],.L [-1,0,1,-1,0,1],.L [-1,1,1,-1],.L [1,0,-1],.L [-1,0,0,0,0,1],.L [1,-1],.L [1,-1],.L [1,0,-1],.L [-1,1,0,0,1],.L [-1,0,1,-1],.L [-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1]],.L [1,0,-1],.L [1,0,-1,-1],.L [-1,0,0,0,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1]],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [1,-1],.N [2,4,7,3,5,6,1,0] [.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,-1,0,-1],.L [-1,0,1],.L [1,0,0,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1,0,-1],.L [-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.L [1,-1,1,-1],.L [-1,1,-1,1,1],.L [1,-1,1],.L [-1,1,-1,0,1],.L [-1,1,-1,0,1]],.L [-1,1]],.N [6,1,5,0,2,3,7,4] [.N [4,0,1,3,5,6,2,7] [.L [1,0,1,-1,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,-1,0,-1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [-1,0,0,1,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,-1],.L [1,0,0,-1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,1,1,-1],.L [1,0,-1,1]],.N [4,0,3,1,5,6,7,2] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,0,0,0,1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [1,0,0,-1],.L [-1,1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [-1,1],.L [-1,1],.L [-1,1,1,-1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [1,0,-1,1]],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,-1,-1],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [-1,0,1,1],.L [-1,0,0,1],.L [1,-1],.N [4,7,3,0,5,2,1,6] [.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,0,0,-1,-1],.L [-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,0,1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,1,-1,0,-1],.L [1,1,-1,0,-1],.L [-1,0,0,0,1]],.L [-1,1],.L [1,-1],.L [-1,0,1]],.N [1,2,4,0,3,7,5,6] [.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,0,1],.L [-1,0,1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,0,-1],.N [1,5,4,2,3,7,0,6] [.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,1],.L [-1,1],.L [1,-1,0,1]],.L [-1,1],.N [6,1,2,4,0,5,7,3] [.L [-1,0,0,0,1],.L [-1,1,-1,0,1],.L [1,-1,1,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [-1,0,0,1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1]],.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1,0,1],.L [1,-1,0,1],.N [6,4,3,1,5,0,7,2] [.L [-1,0,0,1],.L [1,-1,1,-1,-1],.L [1,-1,1,-1,-1],.L [-1,0,0,1,1],.L [-1,1,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,0,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1,1]]],.L [-1,1,1],.N [1,6,7,5,0,3,4,2] [.L [1,-1,1,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1],.N [7,0,6,5,3,2,4,1] [.L [-1,1],.L [1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,1,0,-1],.L [-1,-1,1],.L [-1,-1,1,1],.L [-1,-1,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,-1,0,1,1],.L [1,1,0,-1,-1],.L [-1,0,0,0,1]],.L [1,-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1]],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [-1,1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [2,6,1,0,3,5,7,4] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.N [1,6,7,5,2,3,4,0] [.L [1,-1,0,1,1],.L [-1,0,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [-1,1,0,0,-1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1,-1,1],.L [-1,1],.L [-1,1,-1],.L [1,-1,1],.L [-1,1,-1,1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,1,-1,-1],.L [-1,0,0,1,1],.L [1,0,0,-1]],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,0,0,1],.L [1,-1],.N [6,5,4,0,3,1,7,2] [.L [1,1,-1,-1],.L [-1,0,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [1,0,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,-1],.L [-1,0,0,1,1],.L [-1,0,0,0,1],.L [-1,1],.L [1,-1,1,0,-1],.L [-1,1],.L [-1,1,-1,0,1],.L [-1,0,0,0,1]],.L [-1,0,1,1],.L [1,0,-1],.N [6,1,5,2,0,3,7,4] [.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [1,-1],.L [1,-1],.L [-1,0,0,1,1],.L [-1,0,0,0,1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,0,1]],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1]],.L [-1,0,1]]
def c_k8_m3_o1 : Cert := .N [7,4,3,2,0,6,1,5] [.L [-1,1],.N [6,4,0,1,3,2,7,5] [.L [-1,0,1],.N [7,3,0,2,4,1,6,5] [.L [-1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,1,1],.L [1,1,0,-1,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.N [4,7,2,1,5,3,0,6] [.L [-1,0,0,1],.L [-1,0,1,1,-1],.L [1,0,-1,-1,1],.L [1,0,0,-1],.L [-1,0,0,1,0,1],.L [-1,0,0,1,-1,1],.L [-1,0,0,1,-1,1],.L [1,-1,1],.L [-1,1,-1,0,0,1],.L [-1,1],.L [-1,1,0,0,-1],.L [1,-1,1],.L [-1,1,-1,0,0,1],.L [-1,1],.L [1,-1,1],.L [1,-1,1,1,-1],.L [-1,1],.L [1,-1,1,1,-1],.L [1,-1,0,0,0,1],.L [-1,0,0,0,1]],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,-1],.L [1,-1],.L [-1,0,0,0,1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,1],.L [-1,1],.L [1,-1,0,1]],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,1,0,1],.N [6,0,3,1,2,7,4,5] [.L [-1,0,0,1],.N [2,4,1,0,3,7,6,5] [.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,1,0,1],.L [-1,1,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,1,0,1],.L [-1,1,1,0,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,1,1,0,0,-1],.L [1,0,-1,0,0,1],.L [-1,1],.L [-1,1,1,0,0,-1],.L [1,-1,0,-1,1,1],.L [1,0,-1,0,0,1],.L [-1,0,1,0,0,-1]],.L [1,0,0,0,-1],.L [-1,1],.L [-1,0,1,0,1],.L [1,0,0,-1],.L [1,0,0,0,-1],.L [-1,1],.L [-1,0,1,0,1],.L [1,-1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,0,1,-1,1],.L [1,0,-1],.N [2,1,5,0,7,4,3,6] [.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,0,-1,1],.L [1,-1,-1,1,0,1],.L [1,-1,0,1,-1],.L [-1,1,1,-1,1,-1],.L [-1,1,1,-1,1,-1],.L [1,0,-1,0,0,1],.L [-1,1,0,-1,1],.L [-1,0,1,0,1,-1],.L [-1,0,1,0,1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,0,0,0,1]],.L [-1,0,1],.L [-1,0,1],.L [-1,1,0,0,-1]],.L [-1,0,0,1],.L [1,-1],.N [6,5,1,3,2,0,7,4] [.L [1,-1,1],.L [-1,1,-1,1],.L [1,-1],.L [1,-1,1,-1],.L [1,-1],.L [-1,1,-1,1],.L [-1,1],.L [1,-1,1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,-1],.L [-1,0,1,0,1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,0,1],.L [1,0,-1],.L [-1,0,0,1]],.L [-1,1],.L [-1,1],.L [1,-1,1]],.L [1,-1],.N [3,1,4,2,0,7,6,5] [.L [-1,0,1],.N [5,4,0,6,3,2,1,7] [.L [-1,0,0,1],.N [3,7,4,2,6,1,0,5] [.L [-1,0,0,0,1],.L [1,0,-1,-1,1,1],.L [-1,0,0,1],.L [-1,0,1,1,-1],.L [1,0,0,-1],.L [1,0,0,-1,1],.L [1,0,0,-1,1],.L [-1,1,1,0,-1],.L [1,0,0,-1],.L [-1,1,0,0,0,1],.L [1,0,0,-1,1],.L [-1,1,1,0,-1],.L [1,-1,-1,0,1],.L [-1,1,0,0,0,1],.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [1,-1,0,0,1,-1],.L [-1,0,0,0,0,1],.L [1,-1],.L [-1,0,0,0,0,1]],.L [1,0,0,-1],.L [1,0,-1],.N [0,3,1,2,7,4,6,5] [.L [1,0,0,0,-1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1,-1],.L [-1,1],.L [-1,0,0,0,0,1],.L [-1,0,1],.L [-1,0,1,1,-1],.L [1,-1,0,0,1],.L [-1,-1,1,1],.L [1,0,0,-1,1],.L [1,0,0,-1,1],.L [1,0,0,-1,0,1],.L [-1,1,0,0,0,-1],.L [-1,1,0,0,0,-1]],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,0,0,-1],.L [1,0,-1],.L [1,0,-1,1],.L [-1,1],.L [1,0,-1,1],.L [-1,1],.L [-1,1],.L [-1,0,0,0,1]],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.N [6,3,7,4,0,5,2,1] [.L [1,0,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,1,0,1,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,0,1,-1],.L [1,0,-1],.L [1,-1],.L [-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [-1,1,-1,1],.L [-1,1,-1,1],.L [1,-1,1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]],.L [-1,0,0,1],.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.N [4,3,2,7,0,1,6,5] [.L [1,1,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,0,0,-1],.L [1,0,-1],.L [-1,1,0,0,1],.L [1,0,-1,1],.L [1,0,0,0,-1],.L [-1,0,1,-1,1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [1,-1],.L [1,-1],.L [-1,0,0,0,1],.L [-1,1,-1,1,1],.N [7,6,5,3,1,4,2,0] [.L [-1,0,1],.L [-1,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,1,-1],.L [1,-1,0,0,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1,1,-1],.L [-1,0,0,0,1,1],.L [1,-1,1,0,-1],.L [-1,1,-1,1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1]]],.L [-1,1,-1]],.N [4,5,7,6,2,3,1,0] [.N [6,2,3,4,1,0,5,7] [.L [1,1,-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1],.N [1,5,7,2,4,3,6,0] [.L [1,0,-1],.L [1,0,-1,0,1,-1],.L [-1,0,1,0,0,1],.L [-1,1,1],.L [-1,0,0,1],.L [-1,0,1,0,-1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [1,0,-1],.L [-1,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,1],.L [-1,1],.L [1,0,0,0,-1],.L [-1,0,0,1,0,-1],.L [1,0,0,0,-1],.L [-1,-1,-1,1,1]],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,-1,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1,0,-1],.L [1,0,0,-1],.L [1,-1,1,-1,-1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [-1,1,0,0,1],.L [1,-1]],.L [-1,1,0,-1],.N [3,6,0,4,7,5,2,1] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1,0,1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [-1,1,0,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,1],.L [1,0,-1,1],.L [-1,0,0,0,1]],.L [1,-1,0,1],.L [-1,1],.L [1,-1,1,1],.L [-1,1,-1],.N [7,5,2,3,4,6,0,1] [.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,-1,1,1],.L [-1,1,-1,1,1],.L [1,-1],.L [1,-1,1,-1,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,-1,0,1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1],.L [1,1,-1],.L [-1,0,0,0,1]],.L [1,-1,1],.L [-1,1],.L [-1,1,-1],.L [-1,1,-1],.L [1,-1,1],.L [-1,1],.N [0,1,7,2,5,6,3,4] [.L [-1,-1,1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1,-1],.L [1,0,-1,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1],.N [3,5,7,6,2,4,1,0] [.L [1,-1,0,0,-1,1],.L [-1,0,0,1,0,-1],.L [-1,1,1],.L [-1,1,0,1,0,-1],.L [-1,0,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,0,0,1,-1],.L [-1,0,0,1,-1],.L [1,0,0,-1,1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,0,-1,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,-1,1]],.L [-1,0,1,-1],.L [1,-1],.L [1,0,-1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,0,-1,0,1],.L [-1,0,1,0,-1]],.L [1,-1,1],.L [1,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1]],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1,1],.N [0,2,4,1,5,6,7,3] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1],.L [-1,1],.L [-1,0,0,1],.L [1,-1,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1],.N [4,7,5,6,2,3,1,0] [.L [-1,1],.L [-1,0,1,0,-1],.N [1,2,5,4,0,7,3,6] [.L [-1,0,0,1,-1],.L [1,0,-1],.L [-1,0,1,0,0,1],.L [-1,1,1,-1,1,1],.L [1,-1,-1,1,-1,-1],.L [-1,0,1],.L [1,-1,0,1,-1,-1],.L [1,-1,0,1,-1,-1],.L [1,-1,0,1,-1,-1],.L [-1,1,0,0,1],.L [1,0,-1],.L [1,-1,-1,1,-1],.L [1,0,0,0,-1],.L [-1,1,0,0,1],.L [-1,1,0,-1,1,1],.L [1,0,0,0,-1],.L [1,-1,1,0,-1],.L [-1,0,0,0,1],.L [-1,0,-1,1],.L [1,0,1,-1,0,1]],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1,1,1],.L [-1,0,1,-1],.L [-1,-1,2,-1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,0,1,-1],.L [-1,-1,2,-1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [-1,-1,1],.L [-1,-1,1],.L [1,1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,0,-1]],.L [1,-1,0,1],.N [2,6,5,7,4,3,1,0] [.L [-1,0,1,-1],.L [-1,0,1,-1],.L [-1,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,1],.L [-1,1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,1,0,1],.L [1,-1,1,-1],.L [-1,0,1,0,-1],.L [1,-1],.L [1,-1,1,-1,-1],.L [-1,0,0,1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1]],.L [1,-1,0,1],.L [-1,1,-1],.L [-1,1,-1],.N [2,5,0,1,6,7,3,4] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,-1,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [1,0,-1,1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,0,0,1],.L [-1,1,-1,1,1],.L [1,-1,1,-1,-1],.L [-1,1,0,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,1],.L [-1,0,1,0,-1],.L [-1,0,0,1]],.L [1,-1,1,1],.L [-1,1,0,-1],.N [4,2,5,6,3,1,7,0] [.L [1,1,-1,0,1],.L [-1,0,1,-1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1,-1],.L [-1,0,1,-1],.L [1,0,-1,1],.L [-1,1,1,-1],.L [1,-1,0,0,-1],.L [-1,0,1,0,-1],.L [1,0,-1,0,1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [1,-1],.L [1,-1,1,-1,-1],.L [-1,0,0,0,1]]],.L [-1,0,1],.N [5,4,1,0,3,2,7,6] [.N [2,6,5,3,1,4,7,0] [.L [-1,1,1,-1],.L [-1,1,2,-1,-1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,1,1],.L [-1,1,1,0,-1],.L [1,-1,-1,0,1],.L [1,-1,-1,0,1],.L [1,-1,-1,0,1],.L [-1,1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,0,1],.N [5,0,1,4,3,2,7,6] [.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1,1],.L [-1,1,0,0,0,1],.L [1,0,0,1,-1,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,1,0,0,0,1],.L [-1,1,0,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1,0,-1,1],.L [-1,0,0,0,1],.L [-1,1],.L [-1,1,0,1,-1],.L [1,-1,1],.L [-1,1,0,1,-1],.L [-1,1,0,1,-1]],.L [1,0,0,-1],.L [-1,1],.L [1,0,1,-1,-1],.L [-1,0,0,1]],.L [1,1,-1,-1],.L [1,0,-1],.L [-1,0,1,1],.N [7,4,0,5,3,6,2,1] [.L [-1,0,0,1],.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [-1,1,1,0,-1],.L [-1,1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,-1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1,0,1],.L [-1,1,1,-1,-1],.L [1,-1,-1,1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,0,0,1]],.L [1,1,-1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.N [6,3,5,4,0,7,1,2] [.L [1,0,-1,0,1],.L [1,-1,0,0,1],.L [1,0,0,-1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,-1,1],.L [1,-1],.L [-1,0,0,1],.N [6,7,3,1,4,0,5,2] [.L [-1,0,1,0,0,-1],.L [1,0,-1,0,0,1],.L [1,0,-1,0,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.L [1,0,-1,1],.L [-1,0,1,-1,1],.L [-1,0,1,-1,1],.L [-1,1,0,0,0,1],.L [1,1,-1,1,-1],.L [1,0,0,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [1,0,0,1,-1,-1],.L [1,-1],.L [1,0,0,0,0,-1],.L [-1,1],.L [-1,1,-1,1,0,1],.L [-1,1,-1,1,0,1]],.L [1,-1,1],.L [-1,1,-1,0,1],.L [1,-1,1],.L [1,-1,1],.L [-1,1,-1,0,1],.L [1,-1,1],.L [1,0,0,0,-1],.L [-1,1,0,-1]],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1],.L [-1,1],.L [-1,1],.L [1,-1],.N [6,5,3,2,0,4,1,7] [.L [1,0,-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.N [6,5,2,3,0,7,4,1] [.L [-1,1,0,0,-1],.L [-1,1,0,1,-1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,-1,-1,0,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [1,-1,-1,1],.L [1,-1,-1,1],.L [-1,0,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1,1,-1,-1],.L [1,0,-1],.L [1,0,0,0,-1],.L [-1,0,1,-1,1,1],.L [-1,0,0,0,1],.L [1,0,0,1,-1,-1],.L [-1,1,0,-1]],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,-1,1,-1,-1],.L [-1,0,1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,-1,1,-1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,1,-1,1,1],.L [1,0,1,-1,-1],.L [1,0,1,-1,-1],.N [1,6,4,7,5,3,2,0] [.L [-1,1,-1,1],.L [1,-1],.L [1,-2,1,-2,1,1],.L [1,-1,0,-1,0,1],.L [-1,1,0,1],.L [-1,1,0,1,0,-1],.L [-1,1,0,1,0,-1],.L [1,-1,0,-1,0,1],.L [1,-1,0,-1,0,1],.L [-1,1,0,1],.L [-1,1],.L [1,-1,0,-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1]]],.L [-1,1],.L [1,-1,1]],.L [1,0,-1],.N [2,4,1,3,0,5,6,7] [.L [-1,0,0,1],.N [7,0,1,5,2,3,4,6] [.L [-1,0,0,0,1],.N [0,6,4,3,2,5,1,7] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,-1,0,1,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,0,1],.L [-1,0,1],.L [-1,0,1,1,0,-1],.L [-1,0,1,1,0,-1],.L [-1,0,1,1,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,0,0,1],.L [1,0,0,-1,0,1],.L [1,0,-1,-1,1,1],.L [-1,1,1,0,-1],.L [-1,0,0,0,0,1],.L [-1,1,1,0,-1],.L [-1,1]],.L [1,0,0,0,-1],.L [-1,0,1],.N [1,4,7,5,2,3,6,0] [.L [1,-1,0,1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,1],.L [-1,1],.L [-1,1],.L [-1,1,0,0,0,-1],.L [-1,1,0,0,-1],.L [1,-1,0,0,0,1],.L [1,-1,0,0,0,1],.L [-1,1],.L [-1,1,0,0,-1],.L [-1,1,0,0,-1],.L [-1,1,0,1,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1,0,1],.L [1,0,0,-1,0,1],.L [-1,0,0,1],.L [-1,-1,1,1],.L [-1,0,0,1],.L [1,1,0,-1,-1]],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1],.L [-1,0,0,1,1],.L [1,0,-1],.L [-1,0,0,0,1],.L [1,-1,-1,1,1],.L [1,-1],.L [-1,1,1,0,-1],.L [1,0,-1,0,1],.L [-1,1],.L [-1,1,1,0,-1],.L [-1,1],.L [-1,1],.L [-1,0,0,1]],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1,-1,1],.N [4,3,7,0,1,5,2,6] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,-1,1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,0,1],.L [1,-1,1,0,-1],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,1,-1,0,1],.L [1,-1,0,1],.L [-1,1,0,-1,1],.L [-1,1,0,-1,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,1],.L [-1,0,0,0,1],.L [1,0,-1,1],.L [-1,0,1,-1]],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [1,-1,0,1],.N [7,6,4,0,5,3,2,1] [.N [4,2,7,6,5,1,0,3] [.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,0,1],.L [1,-1,0,0,0,-1],.L [-1,1,0,0,-1,1],.L [-1,0,1],.L [-1,1,0,1,-1],.L [-1,0,1,0,0,1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1,0,1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,0,0,0,0,1],.L [-1,-1,1,0,1],.L [1,0,0,0,-1]],.L [-1,1,-1,1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,-1],.L [-1,0,1,1,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [1,1,-1]],.L [-1,1,0,-1]],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [7,6,5,3,0,1,4,2] [.L [1,-1,0,1],.N [7,6,5,0,3,1,4,2] [.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1,0,0,1],.L [-1,0,1,1],.L [-1,0,1],.L [1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,0,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,0,1],.N [3,2,0,4,1,5,6,7] [.L [1,0,-1,1,0,-1],.L [1,0,0,0,-1],.L [-1,0,0,0,1,1],.L [-1,0,0,0,1,1],.L [-1,1,0,1],.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [1,0,0,0,0,-1],.L [-1,1,0,1],.L [-1,0,1,0,0,1],.L [-1,0,-1,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,1,0,1,0,-1],.L [-1,1,0,1,0,-1],.L [-1,1,0,1,0,-1],.L [-1,0,0,1],.L [-1,0,0,1],.L [-1,0,1]],.L [-1,0,0,0,1]],.N [2,5,7,6,0,1,3,4] [.L [1,-1,1,1,-1],.L [1,-1,0,1],.L [-1,1,0,-1,1],.L [1,-1,0,1,-1],.L [-1,1,0,0,1],.L [1,-1,0,1],.L [-1,1],.L [1,0,-1],.L [1,-1],.L [-1,0,1,1],.L [-1,1],.L [-1,0,1],.L [1,-1],.N [1,5,7,6,0,2,3,4] [.L [1,-1,0,0,1],.L [1,-1,0,0,1],.L [1,0,0,-1],.L [1,0,-1,0,1,-1],.L [-1,0,1,0,0,1],.L [1,0,-1,0,1],.L [-1,0,1],.L [-1,0,1,0,-1,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1,0,0,1],.L [-1,0,1,-1,0,1],.L [1,0,-1,1,0,-1],.L [-1,1],.L [-1,0,0,0,0,1],.L [1,0,-1,1,0,-1],.L [1,0,0,0,-1],.L [-1,0,1,-1,0,1],.L [1,0,0,0,-1],.L [-1,0,0,0,1]],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,-1],.L [-1,1,1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [-1,0,1],.L [1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1]],.N [5,2,6,0,1,3,4,7] [.L [-1,1],.N [7,1,6,4,5,0,2,3] [.L [-1,0,1],.N [3,4,5,6,0,7,2,1] [.L [-1,0,0,0,1],.L [1,0,0,-1,-1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,1,0,1],.L [-1,0,0,1],.L [1,0,-1,0,-1,1],.L [1,-1,-1,0,0,1],.L [1,-1,-1,1],.L [-1,1,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,0,1,0,1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,0,0,0,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1]],.L [1,0,-1],.L [-1,0,1,1],.N [7,4,6,3,0,5,2,1] [.L [-1,1,0,0,0,-1],.L [1,-1,0,0,0,1],.L [-1,1,0,0,1,-1],.L [-1,1,0,0,1,-1],.L [-1,0,1,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,0,0,1,1],.L [-1,0,1,0,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [1,1,-1,-1,-1],.L [1,0,-1],.L [-1,-1,1,1,1,1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,0,0,0,0,-1],.L [-1,0,1],.L [1,0,0,0,0,-1],.L [-1,0,0,0,0,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1,0,1],.L [1,0,-1,-1],.L [-1,0,1],.L [1,-1,0,-1,1],.L [1,-1],.L [-1,1,0,1],.L [-1,0,0,1],.L [1,-1],.L [1,0,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,0,0,1]],.L [-1,1,0,1],.L [-1,1,0,1],.L [1,-1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1,1],.N [7,4,2,1,6,3,5,0] [.L [1,-1,1,1],.L [1,-1,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,1],.L [-1,0,0,0,1],.L [1,-1,0,1],.L [-1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,1,0,-1],.L [1,-1,0,1],.L [1,0,-1],.L [-1,0,1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1,1],.L [-1,0,1],.L [-1,0,1,1],.L [-1,0,0,1]],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [-1,1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [2,0,4,6,3,1,7,5] [.L [-1,0,0,0,1],.N [5,3,6,0,4,7,1,2] [.L [-1,0,0,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [-1,0,0,1,1],.L [1,0,0,-1,-1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,-1,-1,0,0,1],.L [-1,0,0,1,1],.L [-1,1,1],.L [-1,1],.L [-1,1],.L [1,-1,-1,0,1],.L [1,-1,-1,0,1],.L [-1,0,0,0,1],.L [1,0,-1],.L [1,-1,-1,0,1],.L [-1,0,1],.L [-1,1,1,0,-1],.L [-1,0,1,0,-1,1]],.L [1,0,0,-1],.L [-1,0,0,1,1],.L [-1,1,0,0,1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1,-1],.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [1,0,-1],.L [-1,1],.L [-1,1,1],.L [-1,1],.L [-1,1],.L [-1,0,1]],.L [-1,0,1]]]
def c_k8_m4 : Cert := .N [5,4,0,7,2,1,3,6] [.N [6,5,7,0,3,4,2,1] [.L [-1,1],.N [6,3,2,0,5,7,1,4] [.L [-1,0,0,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.L [1,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1]],.L [1,-1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [1,-1],.L [-1,1,1],.L [-1,1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1]],.N [6,3,2,1,7,0,5,4] [.L [-1,0,1],.N [6,1,7,3,0,2,4,5] [.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [-1,0,1,1],.L [-1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,-1],.L [-1,0,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [-1,1,1],.L [-1,1,1],.L [-1,0,1],.L [1,-1],.L [1,-1],.N [6,7,5,1,4,0,2,3] [.L [-1,1],.N [0,4,2,3,5,1,6,7] [.L [-1,0,-1,1,1],.L [-1,0,-1,1,1],.L [1,0,0,0,-1],.L [1,-1,1,0,-1],.L [1,0,1,-1],.L [1,-1,1,0,-1],.L [1,-1,1,0,-1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [-1,1,-1,0,1],.L [-1,1,0,0,1],.L [-1,1,0,-1,1],.L [1,-1],.L [-1,1]],.L [1,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,0,-1],.L [-1,0,1,1],.L [1,-1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,-1,1,1]],.L [1,-1],.L [-1,1]],.N [4,5,1,7,0,3,2,6] [.L [-1,1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,1],.N [2,3,0,7,5,4,1,6] [.L [-1,0,0,1],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1,1],.N [0,2,6,1,3,4,5,7] [.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [-1,1,0,0,1],.L [-1,1,0,0,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1,0,1]]],.L [1,-1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [6,5,7,0,2,4,3,1] [.L [1,-1,0,1],.L [-1,1],.L [-1,1,1,-1],.L [1,-1,-1,1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1],.L [1,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [-1,0,1]],.L [1,-1],.N [5,3,1,0,7,2,6,4] [.L [-1,0,1],.N [6,4,7,0,5,2,1,3] [.L [-1,0,1],.L [1,-1,-1,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1,1,-1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [-1,0,1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,-1],.L [1,-1],.N [6,1,7,3,0,2,4,5] [.L [1,-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,1,1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,1,-1,-1],.L [1,1,-1,-1],.L [1,0,-1]],.L [1,-1],.L [-1,1],.L [1,-1],.L [-1,1]],.N [3,6,1,2,0,4,5,7] [.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,-1],.N [6,7,4,2,5,0,1,3] [.L [1,0,-1,1],.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [1,0,-1,1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [-1,1],.L [1,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.N [5,3,2,0,6,1,7,4] [.L [1,-1,1,-1],.L [1,-1,1,-1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [-1,0,1],.L [1,0,-1],.L [1,1,-1],.L [-1,0,1],.L [1,0,-1,1]],.L [-1,1],.L [1,-1,1]],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.N [7,6,1,4,3,2,0,5] [.L [1,-1,1],.L [-1,1],.L [1,-1],.L [1,-1],.N [7,4,6,3,5,1,2,0] [.L [-1,1],.N [6,5,7,2,3,1,4,0] [.L [1,0,0,-1,1],.L [-1,1,-1,1],.L [1,0,0,-1],.L [1,-1],.L [-1,1,-1,0,1],.L [-1,1,-1,0,1],.L [-1,1,0,0,1],.L [1,-1,1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,1,0,0,1],.L [-1,0,0,0,1],.L [1,0,0,0,-1],.L [1,0,-1,1,-1]],.L [1,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1],.L [1,0,-1],.L [1,0,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [-1,0,0,1]],.L [1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [1,2,6,3,4,5,0,7] [.L [-1,0,1],.L [1,0,-1],.L [1,-1,-1,1],.L [1,-1],.L [-1,1,1,-1],.L [-1,1,1,-1],.L [1,-1],.L [1,-1,-1,1],.L [1,-1,0,1],.L [-1,1],.L [1,-1,-1,1],.L [-1,1],.L [-1,1],.L [1,-1,0,1]],.L [-1,0,1]],.L [-1,1]]
def c_k8_m5 : Cert := .N [5,3,2,1,4,7,0,6] [.L [-1,1],.N [0,4,2,3,6,1,5,7] [.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.L [1,-1],.L [1,-1],.N [5,0,7,2,4,1,3,6] [.L [1,1,-1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [-1,0,1],.L [-1,0,0,1]],.L [-1,1],.L [1,-1,1]],.L [1,-1],.L [-1,1],.L [1,-1],.L [1,-1],.L [-1,1],.N [7,3,6,2,0,4,1,5] [.N [3,6,2,0,4,1,5,7] [.L [-1,0,0,1],.L [1,0,0,-1],.L [1,0,0,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,0,1],.L [1,0,-1],.L [1,1,-1]],.L [-1,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,-1],.L [-1,0,1]],.N [2,3,0,6,4,1,5,7] [.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,0,1],.N [5,7,3,6,0,4,1,2] [.L [1,-1,0,1],.L [-1,1],.L [1,-1],.L [-1,0,1],.L [1,0,-1],.L [1,0,-1],.L [-1,1],.L [1,0,0,-1],.L [1,0,-1]],.L [1,-1],.L [1,-1],.L [1,-1],.L [-1,1]]]
def c_k8_m6 : Cert := .N [3,7,5,4,0,1,2,6] [.L [-1,1],.L [1,-1],.L [-1,1],.N [6,0,1,4,5,3,7,2] [.L [-1,0,1],.L [-1,1],.L [-1,0,1],.L [1,0,-1],.L [-1,0,1]],.L [-1,1]]
def c_k8_m7 : Cert := .N [0,3,5,4,7,1,6,2] [.L [-1,1],.L [-1,1]]
def c_k8_m8 : Cert := .N [6,2,1,0,5,3,4,7] []
set_option maxHeartbeats 4000000 in
lemma ok_k8_m2_p1_no3 : checkCert 8 2 1 true [3] c_k8_m2_p1_no3 = true := by decide
set_option maxHeartbeats 8000000 in
lemma ok_k8_m2_p1_disj3 : checkCert 8 2 1 false [28, 3] c_k8_m2_p1_disj3 = true := by decide
set_option maxHeartbeats 12000000 in
lemma ok_k8_m2_p1_ov3 : checkCert 8 2 1 false [13, 3] c_k8_m2_p1_ov3 = true := by decide
set_option maxHeartbeats 1000000 in
lemma ok_k8_m2_p2_no3 : checkCert 8 2 2 true [12, 3] c_k8_m2_p2_no3 = true := by decide
set_option maxHeartbeats 6000000 in
lemma ok_k8_m2_p2_d3 : checkCert 8 2 2 false [112, 12, 3] c_k8_m2_p2_d3 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m2_p2_o1 : checkCert 8 2 2 false [49, 12, 3] c_k8_m2_p2_o1 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m2_p2_o2 : checkCert 8 2 2 false [21, 12, 3] c_k8_m2_p2_o2 = true := by decide
set_option maxHeartbeats 1000000 in
lemma ok_k8_m2_p3_no3 : checkCert 8 2 3 true [48, 12, 3] c_k8_m2_p3_no3 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m2_p3_0 : checkCert 8 2 3 false [21, 48, 12, 3] c_k8_m2_p3_0 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m2_p3_1 : checkCert 8 2 3 false [69, 48, 12, 3] c_k8_m2_p3_1 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m2_p3_2 : checkCert 8 2 3 false [193, 48, 12, 3] c_k8_m2_p3_2 = true := by decide
set_option maxHeartbeats 8000000 in
lemma ok_k8_m2_p4 : checkCert 8 2 4 false [192, 48, 12, 3] c_k8_m2_p4 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m3_noother3 : checkCert 8 3 0 true [7] c_k8_m3_noother3 = true := by decide
set_option maxHeartbeats 4000000 in
lemma ok_k8_m3_d3 : checkCert 8 3 0 false [56, 7] c_k8_m3_d3 = true := by decide
set_option maxHeartbeats 6000000 in
lemma ok_k8_m3_o1 : checkCert 8 3 0 false [25, 7] c_k8_m3_o1 = true := by decide
set_option maxHeartbeats 2000000 in
lemma ok_k8_m4 : checkCert 8 4 0 false [15] c_k8_m4 = true := by decide
set_option maxHeartbeats 1000000 in
lemma ok_k8_m5 : checkCert 8 5 0 false [31] c_k8_m5 = true := by decide
set_option maxHeartbeats 1000000 in
lemma ok_k8_m6 : checkCert 8 6 0 false [63] c_k8_m6 = true := by decide
set_option maxHeartbeats 1000000 in
lemma ok_k8_m7 : checkCert 8 7 0 false [127] c_k8_m7 = true := by decide
set_option maxHeartbeats 1000000 in
lemma ok_k8_m8 : checkCert 8 8 0 false [255] c_k8_m8 = true := by decide


lemma maskSum_prefix {G : Type} [AddCommGroup G] [DecidableEq G] {k m : Nat}
    (a : Fin k → G) (hm : m ≤ k) :
    maskSum a ((1 <<< m) - 1) = ∑ i : Fin m, a ⟨i.val, by omega⟩ := by
  simp only [maskSum]
  have htb : ∀ i : Fin k, (((1 <<< m) - 1 : Nat).testBit i.val = true) ↔ i.val < m := by
    intro i
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp
  have h1 : ∑ i : Fin k, (if (((1 <<< m) - 1 : Nat).testBit i.val = true) then a i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), a i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hilt : i.val < m
    · simp [hilt, (htb i).mpr hilt]
    · have hfalse : (((1 <<< m) - 1 : Nat).testBit i.val) = false := by
        cases h : (((1 <<< m) - 1 : Nat).testBit i.val)
        · rfl
        · exact absurd ((htb i).mp h) hilt
      simp [hilt, hfalse]
  rw [h1]
  symm
  refine Finset.sum_nbij (fun i : Fin m => (⟨i.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro i _; simp [i.isLt]
  · intro i1 _ i2 _ h
    have hval : (⟨i1.val, by omega⟩ : Fin k).val = (⟨i2.val, by omega⟩ : Fin k).val := congrArg Fin.val h
    exact Fin.ext hval
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    exact ⟨⟨i.val, hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _; rfl

lemma maskSum_pair {G : Type} [AddCommGroup G] {k : Nat}
    (a : Fin k → G) (r : Nat) (hr : 2 * r + 1 < k) :
    maskSum a ((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))) =
      a ⟨2 * r, by omega⟩ + a ⟨2 * r + 1, by omega⟩ := by
  simp only [maskSum]
  let i1 : Fin k := ⟨2 * r, by omega⟩
  let i2 : Fin k := ⟨2 * r + 1, by omega⟩
  have hne : i1 ≠ i2 := by
    intro h
    have hv : (2 * r : Nat) = 2 * r + 1 := congrArg Fin.val h
    omega
  have hsub : ({i1, i2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have ht1 : (((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))).testBit i1.val) = true := by
      simp [i1, Nat.testBit_or]
    have ht2 : (((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))).testBit i2.val) = true := by
      simp [i2, Nat.testBit_or]
    simp [ht1, ht2, i1, i2]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : j.val ≠ 2 * r := fun h => hj.1 (Fin.ext h)
    have h2 : j.val ≠ 2 * r + 1 := fun h => hj.2 (Fin.ext h)
    have htb : (((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))).testBit j.val) = false := by
      rw [Nat.testBit_or, testBit_one_shift, testBit_one_shift, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm]; rfl
    simp [htb]


lemma maskSum_triple {G : Type} [AddCommGroup G] {k : Nat}
    (a : Fin k → G) (x y z : Fin k) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    maskSum a ((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)) = a x + a y + a z := by
  simp only [maskSum]
  have hsub : ({x, y, z} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hx_not : x ∉ ({y, z} : Finset (Fin k)) := by simp [hxy, hxz]
    rw [Finset.sum_insert hx_not, Finset.sum_pair hyz]
    have htx : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit x.val) = true := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift]; simp
    have hty : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit y.val) = true := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift]; simp
    have htz : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit z.val) = true := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift, testBit_one_shift]; simp
    simp [htx, hty, htz, add_assoc]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : x.val ≠ j.val := fun h => hj.1 (Fin.ext h.symm)
    have h2 : y.val ≠ j.val := fun h => hj.2.1 (Fin.ext h.symm)
    have h3 : z.val ≠ j.val := fun h => hj.2.2 (Fin.ext h.symm)
    have htb : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit j.val) = false := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift, testBit_one_shift,
          beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]; rfl
    simp [htb]

lemma pair_triple_enum {G : Type} [AddCommGroup G] [DecidableEq G]
    (A P T : Finset G) (h0 : (0 : G) ∉ A) (hA : A.card = 8)
    (hPA : P ⊆ A) (hPinv : ∀ x ∈ P, -x ∈ P ∧ -x ≠ x)
    (hTA : T ⊆ A) (hTcard : T.card = 3) (hTsum : ∑ x ∈ T, x = 0) :
    ∃ (p q : Nat) (a : Fin 8 → G),
      P.card = 2 * p ∧ q = (T ∩ P).card ∧ q ≤ p ∧ q ≤ 3 ∧ 3 - q ≤ 8 - 2 * p ∧
      Function.Injective a ∧ Finset.univ.image a = A ∧
      (∀ (r : Nat) (_ : r < p) (h1 : 2 * r < 8) (h2 : 2 * r + 1 < 8),
        a ⟨2 * r, h1⟩ + a ⟨2 * r + 1, h2⟩ = 0) ∧
      (Finset.univ.filter (fun i : Fin 8 => i.val < 2 * p)).image a = P ∧
      (∀ (i : Nat) (_ : i < q) (h1 : 2 * i < 8), a ⟨2 * i, h1⟩ ∈ T ∩ P) ∧
      (∀ (j : Nat) (_ : j < 3 - q) (h1 : 2 * p + j < 8), a ⟨2 * p + j, h1⟩ ∈ T \ P) := by
  let Q := T ∩ P
  let q := Q.card
  have hQsubP : Q ⊆ P := Finset.inter_subset_right
  have hQsubT : Q ⊆ T := Finset.inter_subset_left
  have hQ_disj : Disjoint Q (Q.image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro x hx hnx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hnx
    have hxT : x ∈ T := hQsubT hx
    have hyT : y ∈ T := hQsubT hy
    have hyP : y ∈ P := hQsubP hy
    have hxy : y ≠ x := by rw [← hyx]; exact (hPinv y hyP).2.symm
    have hT2 : ({y, x} : Finset G) ⊆ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hrem_card : (T \ {y, x}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT2, hTcard, Finset.card_pair hxy]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem_card
    have hzT : z ∈ T := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
    have hsplit : T = {y, x} ∪ (T \ {y, x}) := (Finset.union_sdiff_of_subset hT2).symm
    have hdisj_s : Disjoint ({y, x} : Finset G) (T \ {y, x}) := Finset.disjoint_sdiff
    have hsum0 : y + x + z = 0 := by
      have := hTsum
      rw [hsplit, Finset.sum_union hdisj_s, Finset.sum_pair hxy, hz, Finset.sum_singleton] at this
      exact this
    have hz0 : z = 0 := by
      rw [← hyx, add_neg_cancel, zero_add] at hsum0; exact hsum0
    exact h0 (hTA (hz0 ▸ hzT))
  let Qpair := Q ∪ Q.image (fun x => -x)
  have hQp_sub : Qpair ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hQsubP h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact (hPinv y (hQsubP hy)).1
  have hQp_card : Qpair.card = 2 * q := by
    rw [Finset.card_union_of_disjoint hQ_disj,
        Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h)]
    omega
  let P_rest := P \ Qpair
  have hPr_inv : ∀ x ∈ P_rest, -x ∈ P_rest ∧ -x ≠ x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hnx := hPinv x hx.1
    refine ⟨Finset.mem_sdiff.mpr ⟨hnx.1, ?_⟩, hnx.2⟩
    intro hmem
    apply hx.2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x, h1, neg_neg x⟩)
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
      have : x = y := neg_inj.mp hyx.symm
      exact Finset.mem_union_left _ (this ▸ hy)
  obtain ⟨p', f', hf'_inj, hf'_img, hf'_sum⟩ := inv_pair_partition P_rest hPr_inv
  have hPr_card : P_rest.card = 2 * p' := by
    rw [← hf'_img, Finset.card_image_of_injective _ hf'_inj, Finset.card_fin]
  have hP_card : P.card = 2 * (q + p') := by
    have h1 : P_rest.card = P.card - Qpair.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQp_sub]
    have hle := Finset.card_le_card hQp_sub
    omega
  let p := q + p'
  have hp_le4 : 2 * p ≤ 8 := by have := Finset.card_le_card hPA; omega
  let eQ : Q ≃ Fin q := Q.equivFin
  let fP : Fin (2 * p) → G := fun i =>
    if h : i.val < 2 * q then
      if i.val % 2 = 0 then (eQ.symm ⟨i.val / 2, by omega⟩).val
      else -(eQ.symm ⟨i.val / 2, by omega⟩).val
    else f' ⟨i.val - 2 * q, by omega⟩
  have hfP_inj : Function.Injective fP := by
    intro i j hij
    have hmem_Q : ∀ (t : Fin q), (eQ.symm t).val ∈ Q := fun t => (eQ.symm t).property
    have hmem_f' : ∀ (t : Fin (2 * p')), f' t ∉ Qpair := fun t =>
      (Finset.mem_sdiff.mp (hf'_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))).2
    by_cases hi : i.val < 2 * q <;> by_cases hj : j.val < 2 * q
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      by_cases hei : i.val % 2 = 0 <;> by_cases hej : j.val % 2 = 0
      · simp only [hei, hej, ↓reduceIte] at hij
        have := eQ.symm.injective (Subtype.ext hij)
        have hval : i.val / 2 = j.val / 2 := congrArg Fin.val this
        exact Fin.ext (by omega)
      · simp only [hei, hej, ↓reduceIte] at hij
        have h1 : (eQ.symm ⟨i.val / 2, by omega⟩).val ∈ Q := hmem_Q _
        have h2 : -(eQ.symm ⟨j.val / 2, by omega⟩).val ∈ Q.image (fun x => -x) :=
          Finset.mem_image_of_mem _ (hmem_Q _)
        rw [← hij] at h2
        exact absurd h2 (Finset.disjoint_left.mp hQ_disj h1)
      · simp only [hei, hej, ↓reduceIte] at hij
        have h1 : (eQ.symm ⟨j.val / 2, by omega⟩).val ∈ Q := hmem_Q _
        have h2 : -(eQ.symm ⟨i.val / 2, by omega⟩).val ∈ Q.image (fun x => -x) :=
          Finset.mem_image_of_mem _ (hmem_Q _)
        rw [hij] at h2
        exact absurd h2 (Finset.disjoint_left.mp hQ_disj h1)
      · simp only [hei, hej, ↓reduceIte] at hij
        have := eQ.symm.injective (Subtype.ext (neg_inj.mp hij))
        have hval : i.val / 2 = j.val / 2 := congrArg Fin.val this
        exact Fin.ext (by omega)
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      have h1 : fP i ∈ Qpair := by
        simp only [fP, hi, ↓reduceDIte]
        split_ifs
        · exact Finset.mem_union_left _ (hmem_Q _)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hmem_Q _))
      have h2 : fP i = f' ⟨j.val - 2 * q, by omega⟩ := by simpa [fP, hi] using hij
      exact absurd (h2 ▸ h1) (hmem_f' _)
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      have h1 : fP j ∈ Qpair := by
        simp only [fP, hj, ↓reduceDIte]
        split_ifs
        · exact Finset.mem_union_left _ (hmem_Q _)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hmem_Q _))
      have h2 : fP j = f' ⟨i.val - 2 * q, by omega⟩ := by simpa [fP, hj] using hij.symm
      exact absurd (h2 ▸ h1) (hmem_f' _)
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      have hval : i.val - 2 * q = j.val - 2 * q := congrArg Fin.val (hf'_inj hij)
      exact Fin.ext (by omega)
  have hfP_img : Finset.univ.image fP = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      by_cases hi : i.val < 2 * q
      · simp only [fP, hi, ↓reduceDIte]
        split_ifs
        · exact hQsubP (eQ.symm _).property
        · exact (hPinv _ (hQsubP (eQ.symm _).property)).1
      · simp only [fP, hi, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (hf'_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).1
    · rw [Finset.card_image_of_injective _ hfP_inj, Finset.card_fin, hP_card]
  -- Now enumerate T \ P right after P, then A \ (P ∪ T)!
  let R1 := T \ P
  have hR1_card : R1.card = 3 - q := by
    rw [Finset.card_sdiff, Finset.inter_comm, hTcard]
  have hPR1_disj : Disjoint P R1 := Finset.disjoint_sdiff
  have hPR1_sub : P ∪ R1 ⊆ A := Finset.union_subset hPA (Finset.Subset.trans Finset.sdiff_subset hTA)
  have hPR1_card : (P ∪ R1).card = 2 * p + (3 - q) := by
    rw [Finset.card_union_of_disjoint hPR1_disj, hP_card, hR1_card]
  have hq_le3 : q ≤ 3 := by have := Finset.card_le_card hQsubT; omega
  have h3q_le : 3 - q ≤ 8 - 2 * p := by have := Finset.card_le_card hPR1_sub; omega
  let eR1 : R1 ≃ Fin (3 - q) := R1.equivFinOfCardEq hR1_card
  let fPR1 : Fin (2 * p + (3 - q)) → G := fun i =>
    if h : i.val < 2 * p then fP ⟨i.val, h⟩
    else (eR1.symm ⟨i.val - 2 * p, by omega⟩).val
  have hfPR1_inj : Function.Injective fPR1 := by
    intro i j hij
    by_cases hi : i.val < 2 * p <;> by_cases hj : j.val < 2 * p
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have hval : (⟨i.val, hi⟩ : Fin (2 * p)).val = (⟨j.val, hj⟩ : Fin (2 * p)).val := congrArg Fin.val (hfP_inj hij)
      exact Fin.ext hval
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have h1 : fP ⟨i.val, hi⟩ ∈ P := hfP_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (eR1.symm ⟨j.val - 2 * p, by omega⟩).val ∉ P :=
        (Finset.mem_sdiff.mp (eR1.symm _).property).2
      exact absurd (hij ▸ h1) h2
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have h1 : fP ⟨j.val, hj⟩ ∈ P := hfP_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (eR1.symm ⟨i.val - 2 * p, by omega⟩).val ∉ P :=
        (Finset.mem_sdiff.mp (eR1.symm _).property).2
      exact absurd (hij.symm ▸ h1) h2
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have hval : i.val - 2 * p = j.val - 2 * p := congrArg Fin.val (eR1.symm.injective (Subtype.ext hij))
      exact Fin.ext (by omega)
  have hfPR1_img : Finset.univ.image fPR1 = P ∪ R1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      by_cases hi : i.val < 2 * p
      · simp only [fPR1, hi, ↓reduceDIte]
        exact Finset.mem_union_left _ (hfP_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [fPR1, hi, ↓reduceDIte]
        exact Finset.mem_union_right _ (eR1.symm _).property
    · rw [Finset.card_image_of_injective _ hfPR1_inj, Finset.card_fin, hPR1_card]
  obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
    extend_inj A (P ∪ R1) hPR1_sub hA hPR1_card fPR1 hfPR1_inj hfPR1_img
  refine ⟨p, q, a, hP_card, rfl, by omega, hq_le3, h3q_le, ha_inj, ha_img, ?_, ?_, ?_, ?_⟩
  · intro r hr h1lt h2lt
    rw [ha_eq ⟨2 * r, by omega⟩, ha_eq ⟨2 * r + 1, by omega⟩]
    have h1 : 2 * r < 2 * p := by omega
    have h2 : 2 * r + 1 < 2 * p := by omega
    simp only [fPR1, h1, h2, ↓reduceDIte]
    by_cases hrq : r < q
    · have h1' : 2 * r < 2 * q := by omega
      have h2' : 2 * r + 1 < 2 * q := by omega
      simp only [fP, h1', h2', ↓reduceDIte]
      have he1 : (2 * r) % 2 = 0 := by omega
      have he2 : (2 * r + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * r) / 2 = r := by omega
      have hd2 : (2 * r + 1) / 2 = r := by omega
      simp only [he1, he2, ↓reduceIte]
      have heq1 : (⟨(2 * r) / 2, by omega⟩ : Fin q) = ⟨r, hrq⟩ := Fin.ext hd1
      have heq2 : (⟨(2 * r + 1) / 2, by omega⟩ : Fin q) = ⟨r, hrq⟩ := Fin.ext hd2
      rw [heq1, heq2, add_neg_cancel]
    · have h1' : ¬(2 * r < 2 * q) := by omega
      have h2' : ¬(2 * r + 1 < 2 * q) := by omega
      simp only [fP, h1', h2', ↓reduceDIte]
      have hidx1 : (⟨2 * r - 2 * q, by omega⟩ : Fin (2 * p')) = ⟨2 * (r - q), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨2 * r + 1 - 2 * q, by omega⟩ : Fin (2 * p')) = ⟨2 * (r - q) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]
      exact hf'_sum ⟨r - q, by omega⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have heq := ha_eq ⟨i.val, by omega⟩
      simp only [fPR1, hi, ↓reduceDIte] at heq
      have hfin : (⟨i.val, by omega⟩ : Fin 8) = i := Fin.ext rfl
      rw [hfin] at heq
      have hmem : fP ⟨i.val, hi⟩ ∈ Finset.univ.image fP := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [hfP_img] at hmem
      rw [heq]
      exact hmem
    · rw [Finset.card_image_of_injective _ ha_inj, hP_card]
      have hcf : (Finset.univ.filter (fun i : Fin 8 => i.val < 2 * p)).card = 2 * p := by
        have hbij : (Finset.univ.filter (fun i : Fin 8 => i.val < 2 * p)).card = (Finset.univ : Finset (Fin (2 * p))).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, by simp at hi; exact hi⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i1 hi1 i2 hi2 h
            have hval : (⟨i1.val, by simp at hi1; exact hi1⟩ : Fin (2 * p)).val = (⟨i2.val, by simp at hi2; exact hi2⟩ : Fin (2 * p)).val := congrArg Fin.val h
            exact Fin.ext hval
          · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], rfl⟩
        rw [hbij, Finset.card_fin]
      omega
  · intro i hi h1lt
    rw [ha_eq ⟨2 * i, by omega⟩]
    have h1 : 2 * i < 2 * p := by omega
    have h2 : 2 * i < 2 * q := by omega
    have h3 : (2 * i) % 2 = 0 := by omega
    simp only [fPR1, fP, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    exact (eQ.symm _).property
  · intro j hj h1lt
    rw [ha_eq ⟨2 * p + j, by omega⟩]
    have h1 : ¬(2 * p + j < 2 * p) := by omega
    simp only [fPR1, h1, ↓reduceDIte]
    exact (eR1.symm _).property

lemma sum_three_of_mem {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (hT : T.card = 3) (x y z : G)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y + z = ∑ w ∈ T, w := by
  have hsub : ({x, y, z} : Finset G) ⊆ T := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, z} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have heq : ({x, y, z} : Finset G) = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]

end OMA.H3_Arxiv220512017

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1_H2_R2_H2_R1.H3 := by
  classical
  intro G _ _ A h0 hcard hzero
  by_contra hnot
  have hex : ∃ n, ∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ B.card = n ∧ ∑ x ∈ B, x = 0 := by
    rcases hzero with ⟨B, hBA, hBne, hBsum⟩
    exact ⟨B.card, B, hBA, hBne, rfl, hBsum⟩
  obtain ⟨B, hBA, hBne, hBcard, hBsum⟩ := Nat.find_spec hex
  have hmin : ∀ C : Finset G, C ⊆ A → C.Nonempty → C.card < Nat.find hex → ∑ x ∈ C, x ≠ 0 := by
    intro C hCA hCne hClt hCsum
    exact Nat.find_min hex hClt ⟨C, hCA, hCne, rfl, hCsum⟩
  generalize Nat.find hex = m at hBcard hmin
  have hm_ge2 : 2 ≤ m := by
    have hpos : 1 ≤ m := by rw [← hBcard]; exact Finset.Nonempty.card_pos hBne
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hBcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hBcard
    simp only [Finset.sum_singleton] at hBsum
    subst hBsum
    exact h0 (hBA (Finset.mem_singleton_self 0))
  have hm_le8 : m ≤ 8 := by
    have := Finset.card_le_card hBA; omega
  by_cases hm2 : m = 2
  · let P := A.filter (fun x => -x ∈ A ∧ -x ≠ x)
    have hinv : ∀ x ∈ P, -x ∈ P ∧ -x ≠ x := by
      intro x hx
      simp only [P, Finset.mem_filter] at hx ⊢
      refine ⟨⟨hx.2.1, by simp [hx.1], fun h => hx.2.2 (by simpa using h.symm)⟩, hx.2.2⟩
    have hPsub : P ⊆ A := Finset.filter_subset _ _
    have hPne : P.Nonempty := by
      rw [hm2] at hBcard
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hBcard
      rw [Finset.sum_pair hxy] at hBsum
      have hy : y = -x := eq_neg_of_add_eq_zero_right hBsum
      refine ⟨x, ?_⟩
      simp only [P, Finset.mem_filter]
      exact ⟨hBA (by simp), hy ▸ hBA (by simp), hy ▸ hxy.symm⟩
    -- Helper: given any enumeration a of A whose first 2p elements are inverse pairs covering P,
    -- isForbMask 8 2 p no3 holds (provided no3 -> no 3-element zero-sum subset)
    have mk_forb : ∀ (p : Nat) (a : Fin 8 → G) (no3 : Bool),
        Function.Injective a → Finset.univ.image a = A →
        P.card = 2 * p →
        (Finset.univ.filter (fun i : Fin 8 => i.val < 2 * p)).image a = P →
        (∀ (r : Nat) (_ : r < p) (h1 : 2 * r < 8) (h2 : 2 * r + 1 < 8),
          a ⟨2 * r, h1⟩ + a ⟨2 * r + 1, h2⟩ = 0) →
        (no3 = true → ∀ T : Finset G, T ⊆ A → T.card = 3 → ∑ x ∈ T, x ≠ 0) →
        ∀ mask, OMA.H3_Arxiv220512017.isForbMask 8 2 p no3 mask = true →
          OMA.H3_Arxiv220512017.maskSum a mask ≠ 0 := by
      intro p a no3 ha_inj ha_img hPcard hPimg hpsum hno3 mask hm
      have hp_le4 : 2 * p ≤ 8 := by have := Finset.card_le_card hPsub; omega
      have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
        intro i hi
        have : a i ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hi] at this; exact h0 this
      simp only [OMA.H3_Arxiv220512017.isForbMask, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hm
      let S := Finset.univ.filter (fun i : Fin 8 => mask.testBit i.val = true)
      have hScard : S.card = OMA.H3_Arxiv220512017.popcnt 8 mask :=
        (OMA.H3_Arxiv220512017.popcnt_eq_card mask).symm
      rcases hm with (⟨h1, h2⟩ | ⟨⟨_, hpc2⟩, hnotpair⟩) | ⟨⟨hno3t, hpc3⟩, _⟩
      · have hS1 : S.card = 1 := by omega
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hS1
        rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
        change ∑ x ∈ S.image a, x ≠ 0
        rw [hi0, Finset.image_singleton, Finset.sum_singleton]
        exact ha0 i0
      · have hS2 : S.card = 2 := by omega
        obtain ⟨i1, i2, hne, hS12⟩ := Finset.card_eq_two.mp hS2
        rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
        change ∑ x ∈ S.image a, x ≠ 0
        rw [hS12, Finset.image_insert, Finset.image_singleton, Finset.sum_pair (fun h => hne (ha_inj h))]
        intro hsum0
        have ha1A : a i1 ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i1)
        have ha2A : a i2 ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i2)
        have hneg : a i2 = -a i1 := eq_neg_of_add_eq_zero_right hsum0
        have ha1P : a i1 ∈ P := by
          simp only [P, Finset.mem_filter]
          exact ⟨ha1A, hneg ▸ ha2A, fun h => hne (ha_inj (hneg.trans h).symm)⟩
        rw [← hPimg] at ha1P
        obtain ⟨j1, hj1, hj1eq⟩ := Finset.mem_image.mp ha1P
        have hi1j1 : i1 = j1 := ha_inj hj1eq.symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        have hi1_lt : i1.val < 2 * p := hi1j1 ▸ hj1
        let r := i1.val / 2
        have hr : r < p := by omega
        have hpair_zero : a ⟨2 * r, by omega⟩ + a ⟨2 * r + 1, by omega⟩ = 0 := hpsum r hr (by omega) (by omega)
        have hmem : ∀ i : Fin 8, mask.testBit i.val = true ↔ i = i1 ∨ i = i2 := by
          intro i
          have : i ∈ S ↔ i = i1 ∨ i = i2 := by rw [hS12]; simp
          simpa [S] using this
        have hbits : mask.testBit (2 * r) = true ∧ mask.testBit (2 * r + 1) = true := by
          by_cases heven : i1.val % 2 = 0
          · have hi1' : i1 = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
            have hi2' : i2 = ⟨2 * r + 1, by omega⟩ := by
              apply ha_inj
              have : a i1 + a ⟨2 * r + 1, by omega⟩ = 0 := by rw [congrArg a hi1']; exact hpair_zero
              exact add_left_cancel (hsum0.trans this.symm)
            exact ⟨(hmem ⟨2 * r, by omega⟩).mpr (Or.inl hi1'.symm),
                   (hmem ⟨2 * r + 1, by omega⟩).mpr (Or.inr hi2'.symm)⟩
          · have hi1' : i1 = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
            have hi2' : i2 = ⟨2 * r, by omega⟩ := by
              apply ha_inj
              have : a ⟨2 * r, by omega⟩ + a i1 = 0 := by rw [congrArg a hi1']; exact hpair_zero
              rw [add_comm] at this
              exact add_left_cancel (hsum0.trans this.symm)
            exact ⟨(hmem ⟨2 * r, by omega⟩).mpr (Or.inr hi2'.symm),
                   (hmem ⟨2 * r + 1, by omega⟩).mpr (Or.inl hi1'.symm)⟩
        have hisp : OMA.H3_Arxiv220512017.isKnownPair p mask = true := by
          simp only [OMA.H3_Arxiv220512017.isKnownPair, List.any_eq_true, List.mem_range,
            Bool.and_eq_true]
          exact ⟨r, hr, hbits.1, hbits.2⟩
        exact Bool.false_ne_true (hnotpair.symm.trans hisp)
      · rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
        refine hno3 hno3t (S.image a) ?_ ?_
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · rw [Finset.card_image_of_injective _ ha_inj]; omega
    by_cases h3 : ∃ T : Finset G, T ⊆ A ∧ T.card = 3 ∧ ∑ x ∈ T, x = 0
    · rcases h3 with ⟨T, hTA, hTcard, hTsum⟩
      obtain ⟨p, q, a, hPcard, hqdef, hqp, hq3, h3q, ha_inj, ha_img, hpsum, hPimg, hQmem, hRmem⟩ :=
        OMA.H3_Arxiv220512017.pair_triple_enum A P T h0 hcard hPsub hinv hTA hTcard hTsum
      have hp_ge1 : 1 ≤ p := by have := Finset.Nonempty.card_pos hPne; omega
      have hp_le4 : p ≤ 4 := by have := Finset.card_le_card hPsub; omega
      have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
        intro i hi
        have : a i ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hi] at this; exact h0 this
      have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
      have hforb := mk_forb p a false ha_inj ha_img hPcard hPimg hpsum (by intro h; cases h)
      have hpair_row : ∀ r, r < p →
          OMA.H3_Arxiv220512017.maskSum a ((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))) = 0 := by
        intro r hr
        rw [OMA.H3_Arxiv220512017.maskSum_pair a r (by omega)]
        exact hpsum r hr (by omega) (by omega)
      have hT_row : ∀ (x y z : Fin 8), x ≠ y → x ≠ z → y ≠ z →
          a x ∈ T → a y ∈ T → a z ∈ T →
          OMA.H3_Arxiv220512017.maskSum a ((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)) = 0 := by
        intro x y z hxy hxz hyz hx hy hz
        rw [OMA.H3_Arxiv220512017.maskSum_triple a x y z hxy hxz hyz,
            OMA.H3_Arxiv220512017.sum_three_of_mem T hTcard (a x) (a y) (a z) hx hy hz
              (fun h => hxy (ha_inj h)) (fun h => hxz (ha_inj h)) (fun h => hyz (ha_inj h))]
        exact hTsum
      interval_cases p
      · interval_cases q
        · -- p=1, q=0: T = {a2, a3, a4}, mask 28
          have hT28 : OMA.H3_Arxiv220512017.maskSum a 28 = 0 := by simpa using (hT_row ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 2 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p1_disj3 [28, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hT28; exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p1_disj3
        · -- p=1, q=1: T = {a0, a2, a3}, mask 13
          have hT13 : OMA.H3_Arxiv220512017.maskSum a 13 = 0 := by simpa using (hT_row ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p1_ov3 [13, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hT13; exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p1_ov3
      · interval_cases q
        · -- p=2, q=0: T = {a4, a5, a6}, mask 112
          have hT112 : OMA.H3_Arxiv220512017.maskSum a 112 = 0 := by simpa using (hT_row ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨6, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 2 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p2_d3 [112, 12, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                exact hT112; exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p2_d3
        · -- p=2, q=1: T = {a0, a4, a5}, mask 49
          have hT49 : OMA.H3_Arxiv220512017.maskSum a 49 = 0 := by simpa using (hT_row ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p2_o1 [49, 12, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                exact hT49; exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p2_o1
        · -- p=2, q=2: T = {a0, a2, a4}, mask 21
          have hT21 : OMA.H3_Arxiv220512017.maskSum a 21 = 0 := by simpa using (hT_row ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p2_o2 [21, 12, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                exact hT21; exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p2_o2
      · have hq_ge1 : 1 ≤ q := by omega
        interval_cases q
        · -- p=3, q=1: T = {a0, a6, a7}, mask 193
          have hT193 : OMA.H3_Arxiv220512017.maskSum a 193 = 0 := by simpa using (hT_row ⟨0, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p3_2 [193, 48, 12, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                exact hT193; exact hpair_row 2 (by omega); exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p3_2
        · -- p=3, q=2: T = {a0, a2, a6}, mask 69
          have hT69 : OMA.H3_Arxiv220512017.maskSum a 69 = 0 := by simpa using (hT_row ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨6, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p3_1 [69, 48, 12, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                exact hT69; exact hpair_row 2 (by omega); exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p3_1
        · -- p=3, q=3: T = {a0, a2, a4}, mask 21
          have hT21 : OMA.H3_Arxiv220512017.maskSum a 21 = 0 := by simpa using (hT_row ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 2 (by omega) (by omega))).1)
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p3_0 [21, 48, 12, 3]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                exact hT21; exact hpair_row 2 (by omega); exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
            OMA.H3_Arxiv220512017.ok_k8_m2_p3_0
      · -- p=4
        exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m2_p4 [192, 48, 12, 3]
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
              exact hpair_row 3 (by omega); exact hpair_row 2 (by omega)
              exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
          OMA.H3_Arxiv220512017.ok_k8_m2_p4
    · -- no 3-element zero-sum subset
      push Not at h3
      obtain ⟨p, f, hf_inj, hf_img, hf_sum⟩ := OMA.H3_Arxiv220512017.inv_pair_partition P hinv
      have hPcard : P.card = 2 * p := by
        rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hp_ge1 : 1 ≤ p := by have := Finset.Nonempty.card_pos hPne; omega
      have hp_le4 : p ≤ 4 := by have := Finset.card_le_card hPsub; omega
      obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
        OMA.H3_Arxiv220512017.extend_inj A P hPsub hcard hPcard f hf_inj hf_img
      have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
        intro i hi
        have : a i ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hi] at this; exact h0 this
      have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
      have hPimg : (Finset.univ.filter (fun i : Fin 8 => i.val < 2 * p)).image a = P := by
        apply Finset.eq_of_subset_of_card_le
        · intro g hg
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have heq := ha_eq ⟨i.val, hi⟩
          have hfin : (⟨i.val, by omega⟩ : Fin 8) = i := Fin.ext rfl
          rw [hfin] at heq
          rw [heq]
          exact hf_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [Finset.card_image_of_injective _ ha_inj, hPcard]
          have hbij : (Finset.univ.filter (fun i : Fin 8 => i.val < 2 * p)).card = (Finset.univ : Finset (Fin (2 * p))).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val, by simp at hi; exact hi⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i1 hi1 i2 hi2 h
              have hval : (⟨i1.val, by simp at hi1; exact hi1⟩ : Fin (2 * p)).val = (⟨i2.val, by simp at hi2; exact hi2⟩ : Fin (2 * p)).val := congrArg Fin.val h
              exact Fin.ext hval
            · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], rfl⟩
          rw [hbij, Finset.card_fin]
      have hpsum : ∀ (r : Nat) (_ : r < p) (h1 : 2 * r < 8) (h2 : 2 * r + 1 < 8),
          a ⟨2 * r, h1⟩ + a ⟨2 * r + 1, h2⟩ = 0 := by
        intro r hr h1 h2
        rw [ha_eq ⟨2 * r, by omega⟩, ha_eq ⟨2 * r + 1, by omega⟩]
        exact hf_sum ⟨r, hr⟩
      have hforb_t := mk_forb p a true ha_inj ha_img hPcard hPimg hpsum (fun _ T hTA hTc => h3 T hTA hTc)
      have hforb_f := mk_forb p a false ha_inj ha_img hPcard hPimg hpsum (by intro h; cases h)
      have hpair_row : ∀ r, r < p →
          OMA.H3_Arxiv220512017.maskSum a ((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))) = 0 := by
        intro r hr
        rw [OMA.H3_Arxiv220512017.maskSum_pair a r (by omega)]
        exact hpsum r hr (by omega) (by omega)
      interval_cases p
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb_t hnot' OMA.H3_Arxiv220512017.c_k8_m2_p1_no3 [3]
          (by intro r hr; simp at hr; subst hr; exact hpair_row 0 (by omega))
          OMA.H3_Arxiv220512017.ok_k8_m2_p1_no3
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb_t hnot' OMA.H3_Arxiv220512017.c_k8_m2_p2_no3 [12, 3]
          (by intro r hr; simp at hr; rcases hr with rfl | rfl
              exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
          OMA.H3_Arxiv220512017.ok_k8_m2_p2_no3
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb_t hnot' OMA.H3_Arxiv220512017.c_k8_m2_p3_no3 [48, 12, 3]
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
              exact hpair_row 2 (by omega); exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
          OMA.H3_Arxiv220512017.ok_k8_m2_p3_no3
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb_f hnot' OMA.H3_Arxiv220512017.c_k8_m2_p4 [192, 48, 12, 3]
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
              exact hpair_row 3 (by omega); exact hpair_row 2 (by omega)
              exact hpair_row 1 (by omega); exact hpair_row 0 (by omega))
          OMA.H3_Arxiv220512017.ok_k8_m2_p4
  · -- m >= 3
    by_cases hm3 : m = 3
    · -- Split on whether there exists another 3-element zero-sum subset T ≠ B
      by_cases hother : ∃ T : Finset G, T ⊆ A ∧ T ≠ B ∧ T.card = 3 ∧ ∑ x ∈ T, x = 0
      · rcases hother with ⟨T, hTA, hTB, hTcard, hTsum⟩
        have hBcard3 : B.card = 3 := by omega
        -- |T ∩ B| <= 1 (if >= 2, since |T|=|B|=3 and sums are 0, T = B!)
        have hinter_le1 : (T ∩ B).card ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ (T ∩ B).card := by omega
          have hlt3 : (T ∩ B).card < 3 := by
            by_contra hge3
            have heqB : T ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            have hBT : B ⊆ T := heqB ▸ Finset.inter_subset_left
            exact hTB (Finset.eq_of_subset_of_card_le hBT (by omega)).symm
          have h2 : (T ∩ B).card = 2 := by omega
          obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
          have hxyB : ({x, y} : Finset G) ⊆ B := hxy_eq ▸ Finset.inter_subset_right
          have hxyT : ({x, y} : Finset G) ⊆ T := hxy_eq ▸ Finset.inter_subset_left
          have hBc1 : (B \ {x, y}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxyB, hBcard3, Finset.card_pair hxy]
          have hTc1 : (T \ {x, y}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxyT, hTcard, Finset.card_pair hxy]
          obtain ⟨z1, hz1⟩ := Finset.card_eq_one.mp hBc1
          obtain ⟨z2, hz2⟩ := Finset.card_eq_one.mp hTc1
          have hs1 : x + y + z1 = 0 := by
            have := hBsum
            rw [← Finset.union_sdiff_of_subset hxyB, Finset.sum_union Finset.disjoint_sdiff,
                Finset.sum_pair hxy, hz1, Finset.sum_singleton] at this
            exact this
          have hs2 : x + y + z2 = 0 := by
            have := hTsum
            rw [← Finset.union_sdiff_of_subset hxyT, Finset.sum_union Finset.disjoint_sdiff,
                Finset.sum_pair hxy, hz2, Finset.sum_singleton] at this
            exact this
          have hz12 : z1 = z2 := add_left_cancel (hs1.trans hs2.symm)
          apply hTB
          rw [← Finset.union_sdiff_of_subset hxyT, ← Finset.union_sdiff_of_subset hxyB, hz1, hz2, hz12]
        by_cases h0int : (T ∩ B).card = 0
        · -- Disjoint: B = {a0, a1, a2}, T = {a3, a4, a5}
          have hdisj : Disjoint B T := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.inter_comm T B ▸ Finset.card_eq_zero.mp h0int)
          let eB : B ≃ Fin 3 := B.equivFinOfCardEq hBcard3
          let eT : T ≃ Fin 3 := T.equivFinOfCardEq hTcard
          let f : Fin 6 → G := fun i =>
            if h : i.val < 3 then (eB.symm ⟨i.val, h⟩).val
            else (eT.symm ⟨i.val - 3, by omega⟩).val
          have hf_inj : Function.Injective f := by
            intro i j hij
            by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              have hval : (⟨i.val, hi⟩ : Fin 3).val = (⟨j.val, hj⟩ : Fin 3).val := congrArg Fin.val (eB.symm.injective (Subtype.ext hij))
              exact Fin.ext hval
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              exact absurd (hij ▸ (eB.symm _).property) (Finset.disjoint_right.mp hdisj (eT.symm _).property)
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              exact absurd (hij.symm ▸ (eB.symm _).property) (Finset.disjoint_right.mp hdisj (eT.symm _).property)
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              have hval : i.val - 3 = j.val - 3 := congrArg Fin.val (eT.symm.injective (Subtype.ext hij))
              exact Fin.ext (by omega)
          have hBT_card : (B ∪ T).card = 6 := by
            rw [Finset.card_union_of_disjoint hdisj, hBcard3, hTcard]
          have hf_img : Finset.univ.image f = B ∪ T := by
            apply Finset.eq_of_subset_of_card_le
            · intro g hg; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
              by_cases hi : i.val < 3
              · simp only [f, hi, ↓reduceDIte]; exact Finset.mem_union_left _ (eB.symm _).property
              · simp only [f, hi, ↓reduceDIte]; exact Finset.mem_union_right _ (eT.symm _).property
            · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hBT_card]
          obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
            OMA.H3_Arxiv220512017.extend_inj A (B ∪ T) (Finset.union_subset hBA hTA) hcard hBT_card f hf_inj hf_img
          have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
            intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
          have hforb : ∀ mask, OMA.H3_Arxiv220512017.isForbMask 8 3 0 false mask = true →
              OMA.H3_Arxiv220512017.maskSum a mask ≠ 0 := by
            intro mask hm
            simp only [OMA.H3_Arxiv220512017.isForbMask, show (3 == 2) = false from rfl,
              Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hm
            let S := Finset.univ.filter (fun i : Fin 8 => mask.testBit i.val = true)
            have hScard : S.card = OMA.H3_Arxiv220512017.popcnt 8 mask :=
              (OMA.H3_Arxiv220512017.popcnt_eq_card mask).symm
            rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
            refine hmin (S.image a) ?_ ?_ ?_
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · rw [Finset.card_image_of_injective _ ha_inj]; omega
          have hB7 : OMA.H3_Arxiv220512017.maskSum a 7 = 0 := by
            change OMA.H3_Arxiv220512017.maskSum a ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2)) = 0
            rw [OMA.H3_Arxiv220512017.maskSum_triple a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [OMA.H3_Arxiv220512017.sum_three_of_mem B hBcard3 _ _ _
              (by rw [ha_eq ⟨0, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨1, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨2, by omega⟩]; simp [f])
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)]
            exact hBsum
          have hT56 : OMA.H3_Arxiv220512017.maskSum a 56 = 0 := by
            change OMA.H3_Arxiv220512017.maskSum a ((1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 5)) = 0
            rw [OMA.H3_Arxiv220512017.maskSum_triple a ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [OMA.H3_Arxiv220512017.sum_three_of_mem T hTcard _ _ _
              (by rw [ha_eq ⟨3, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨4, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨5, by omega⟩]; simp [f])
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)]
            exact hTsum
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m3_d3 [56, 7]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hT56; exact hB7)
            OMA.H3_Arxiv220512017.ok_k8_m3_d3
        · -- Overlap 1: T ∩ B = {u}, B = {u, b1, b2}, T = {u, t1, t2} -> a0=u, a1=b1, a2=b2, a3=t1, a4=t2
          have h1int : (T ∩ B).card = 1 := by omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1int
          have huT : u ∈ T := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
          have huB : u ∈ B := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
          have hB'c : (B.erase u).card = 2 := by rw [Finset.card_erase_of_mem huB, hBcard3]
          have hT'c : (T.erase u).card = 2 := by rw [Finset.card_erase_of_mem huT, hTcard]
          obtain ⟨b1, b2, hb12, hB'⟩ := Finset.card_eq_two.mp hB'c
          obtain ⟨t1, t2, ht12, hT'⟩ := Finset.card_eq_two.mp hT'c
          have hb1B : b1 ∈ B := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_self b1 {b2})).2
          have hb2B : b2 ∈ B := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).2
          have ht1T : t1 ∈ T := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_self t1 {t2})).2
          have ht2T : t2 ∈ T := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))).2
          have hub1 : u ≠ b1 := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_self b1 {b2})).1.symm
          have hub2 : u ≠ b2 := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).1.symm
          have hut1 : u ≠ t1 := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_self t1 {t2})).1.symm
          have hut2 : u ≠ t2 := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))).1.symm
          have hdisj_bt : ∀ x ∈ B.erase u, x ∉ T.erase u := by
            intro x hxB hxT
            have hxint : x ∈ T ∩ B := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hxT).2, (Finset.mem_erase.mp hxB).2⟩
            rw [hu_eq, Finset.mem_singleton] at hxint
            exact (Finset.mem_erase.mp hxB).1 hxint
          have hb1t1 : b1 ≠ t1 := fun h => hdisj_bt b1 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          have hb1t2 : b1 ≠ t2 := fun h => hdisj_bt b1 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          have hb2t1 : b2 ≠ t1 := fun h => hdisj_bt b2 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          have hb2t2 : b2 ≠ t2 := fun h => hdisj_bt b2 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          let f : Fin 5 → G := fun i =>
            match i.val with | 0 => u | 1 => b1 | 2 => b2 | 3 => t1 | _ => t2
          have hf_inj : Function.Injective f := by
            intro i j hij
            have hi5 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
            have hj5 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
            rcases hi5 with hi | hi | hi | hi | hi <;> rcases hj5 with hj | hj | hj | hj | hj
            all_goals simp only [f, hi, hj] at hij
            all_goals first
              | exact Fin.ext (by omega)
              | exact absurd hij hub1 | exact absurd hij hub2 | exact absurd hij hut1
              | exact absurd hij hut2 | exact absurd hij.symm hub1 | exact absurd hij.symm hub2
              | exact absurd hij.symm hut1 | exact absurd hij.symm hut2
              | exact absurd hij hb12 | exact absurd hij.symm hb12
              | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij hb1t1 | exact absurd hij.symm hb1t1
              | exact absurd hij hb1t2 | exact absurd hij.symm hb1t2
              | exact absurd hij hb2t1 | exact absurd hij.symm hb2t1
              | exact absurd hij hb2t2 | exact absurd hij.symm hb2t2
          let S5 : Finset G := Finset.univ.image f
          have hS5sub : S5 ⊆ A := by
            intro g hg; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
            have hi5 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
            rcases hi5 with hi | hi | hi | hi | hi <;> simp only [f, hi]
            · exact hBA huB
            · exact hBA hb1B
            · exact hBA hb2B
            · exact hTA ht1T
            · exact hTA ht2T
          have hS5card : S5.card = 5 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
          obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
            OMA.H3_Arxiv220512017.extend_inj A S5 hS5sub hcard hS5card f hf_inj rfl
          have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
            intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
          have hforb : ∀ mask, OMA.H3_Arxiv220512017.isForbMask 8 3 0 false mask = true →
              OMA.H3_Arxiv220512017.maskSum a mask ≠ 0 := by
            intro mask hm
            simp only [OMA.H3_Arxiv220512017.isForbMask, show (3 == 2) = false from rfl,
              Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hm
            let S := Finset.univ.filter (fun i : Fin 8 => mask.testBit i.val = true)
            have hScard : S.card = OMA.H3_Arxiv220512017.popcnt 8 mask :=
              (OMA.H3_Arxiv220512017.popcnt_eq_card mask).symm
            rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
            refine hmin (S.image a) ?_ ?_ ?_
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · rw [Finset.card_image_of_injective _ ha_inj]; omega
          have hB7 : OMA.H3_Arxiv220512017.maskSum a 7 = 0 := by
            change OMA.H3_Arxiv220512017.maskSum a ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2)) = 0
            rw [OMA.H3_Arxiv220512017.maskSum_triple a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [ha_eq ⟨0, by omega⟩, ha_eq ⟨1, by omega⟩, ha_eq ⟨2, by omega⟩]
            simp only [f]
            rw [OMA.H3_Arxiv220512017.sum_three_of_mem B hBcard3 u b1 b2 huB hb1B hb2B hub1 hub2 hb12]
            exact hBsum
          have hT25 : OMA.H3_Arxiv220512017.maskSum a 25 = 0 := by
            change OMA.H3_Arxiv220512017.maskSum a ((1 <<< 0) ||| (1 <<< 3) ||| (1 <<< 4)) = 0
            rw [OMA.H3_Arxiv220512017.maskSum_triple a ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [ha_eq ⟨0, by omega⟩, ha_eq ⟨3, by omega⟩, ha_eq ⟨4, by omega⟩]
            simp only [f]
            rw [OMA.H3_Arxiv220512017.sum_three_of_mem T hTcard u t1 t2 huT ht1T ht2T hut1 hut2 ht12]
            exact hTsum
          exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m3_o1 [25, 7]
            (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hT25; exact hB7)
            OMA.H3_Arxiv220512017.ok_k8_m3_o1
      · -- No other 3-element zero-sum subset!
        push Not at hother
        have hBcard3 : B.card = 3 := by omega
        let eB : B ≃ Fin 3 := B.equivFinOfCardEq hBcard3
        let f : Fin 3 → G := fun i => (eB.symm i).val
        have hf_inj : Function.Injective f := fun i j h => eB.symm.injective (Subtype.ext h)
        have hf_img : Finset.univ.image f = B := by
          ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          exact ⟨by rintro ⟨i, rfl⟩; exact (eB.symm i).property, fun hg => ⟨eB ⟨g, hg⟩, by simp⟩⟩
        obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
          OMA.H3_Arxiv220512017.extend_inj A B hBA hcard hBcard3 f hf_inj hf_img
        have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
          intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
        have hrow : OMA.H3_Arxiv220512017.maskSum a 7 = 0 := by
          have h1 := OMA.H3_Arxiv220512017.maskSum_prefix a (m := 3) (by omega)
          have h7 : (1 <<< 3) - 1 = 7 := rfl
          rw [h7] at h1
          rw [h1]
          have h2 : ∑ i : Fin 3, a ⟨i.val, by omega⟩ = ∑ i : Fin 3, f i :=
            Finset.sum_congr rfl fun i _ => ha_eq i
          rw [h2]
          have hsi : ∑ x ∈ Finset.univ.image f, x = ∑ i : Fin 3, f i :=
            Finset.sum_image (fun x _ y _ h => hf_inj h)
          rw [← hsi, hf_img]
          exact hBsum
        have hforb : ∀ mask, OMA.H3_Arxiv220512017.isForbMask 8 3 0 true mask = true →
            OMA.H3_Arxiv220512017.maskSum a mask ≠ 0 := by
          intro mask hm
          simp only [OMA.H3_Arxiv220512017.isForbMask, show (3 == 2) = false from rfl,
            Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq, Bool.not_eq_true', Bool.true_and] at hm
          let S := Finset.univ.filter (fun i : Fin 8 => mask.testBit i.val = true)
          have hScard : S.card = OMA.H3_Arxiv220512017.popcnt 8 mask :=
            (OMA.H3_Arxiv220512017.popcnt_eq_card mask).symm
          rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
          rcases hm with ⟨h1, h2⟩ | ⟨hpc3, hnot012⟩
          · refine hmin (S.image a) ?_ ?_ ?_
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · rw [Finset.card_image_of_injective _ ha_inj]; omega
          · refine hother (S.image a) ?_ ?_ (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · intro heqB
              have hbit : ∀ j : Fin 3, mask.testBit j.val = true := by
                intro j
                have hjB : a ⟨j.val, by omega⟩ ∈ B := by
                  rw [ha_eq j]; exact hf_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
                rw [← heqB] at hjB
                obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp hjB
                have : i = ⟨j.val, by omega⟩ := ha_inj hia
                subst this
                simpa [S] using hi
              have hb0 := hbit ⟨0, by omega⟩
              have hb1 := hbit ⟨1, by omega⟩
              have hb2 := hbit ⟨2, by omega⟩
              simp [hb0, hb1, hb2] at *
        exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m3_noother3 [7]
          (by intro r hr; simp at hr; subst hr; exact hrow)
          OMA.H3_Arxiv220512017.ok_k8_m3_noother3
    · -- m >= 4
      let eB : B ≃ Fin m := B.equivFinOfCardEq hBcard
      let f : Fin m → G := fun i => (eB.symm i).val
      have hf_inj : Function.Injective f := fun i j h => eB.symm.injective (Subtype.ext h)
      have hf_img : Finset.univ.image f = B := by
        ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        exact ⟨by rintro ⟨i, rfl⟩; exact (eB.symm i).property, fun hg => ⟨eB ⟨g, hg⟩, by simp⟩⟩
      obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
        OMA.H3_Arxiv220512017.extend_inj A B hBA hcard hBcard f hf_inj hf_img
      have ha0 : ∀ i : Fin 8, a i ≠ 0 := by
        intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
      have hrow : OMA.H3_Arxiv220512017.maskSum a ((1 <<< m) - 1) = 0 := by
        rw [OMA.H3_Arxiv220512017.maskSum_prefix a hm_le8]
        have h1 : ∑ i : Fin m, a ⟨i.val, by omega⟩ = ∑ i : Fin m, f i :=
          Finset.sum_congr rfl fun i _ => ha_eq i
        rw [h1]
        have hsi : ∑ x ∈ Finset.univ.image f, x = ∑ i : Fin m, f i :=
          Finset.sum_image (fun x _ y _ h => hf_inj h)
        rw [← hsi, hf_img]
        exact hBsum
      have hforb : ∀ mask, OMA.H3_Arxiv220512017.isForbMask 8 m 0 false mask = true →
          OMA.H3_Arxiv220512017.maskSum a mask ≠ 0 := by
        intro mask hm
        have hne2 : (m == 2) = false := beq_false_of_ne hm2
        simp only [OMA.H3_Arxiv220512017.isForbMask, hne2, Bool.false_and, Bool.or_false,
          Bool.and_eq_true, decide_eq_true_eq] at hm
        let S := Finset.univ.filter (fun i : Fin 8 => mask.testBit i.val = true)
        have hScard : S.card = OMA.H3_Arxiv220512017.popcnt 8 mask :=
          (OMA.H3_Arxiv220512017.popcnt_eq_card mask).symm
        rw [OMA.H3_Arxiv220512017.maskSum_eq_sum_image a ha_inj]
        refine hmin (S.image a) ?_ ?_ ?_
        · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
        · rw [Finset.card_image_of_injective _ ha_inj]; omega
      have hm_ge4 : 4 ≤ m := by omega
      clear eB f hf_inj hf_img ha_eq hBcard hBsum hBne hBA hmin
      interval_cases m
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m4 [15]
          (by simpa using hrow) OMA.H3_Arxiv220512017.ok_k8_m4
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m5 [31]
          (by simpa using hrow) OMA.H3_Arxiv220512017.ok_k8_m5
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m6 [63]
          (by simpa using hrow) OMA.H3_Arxiv220512017.ok_k8_m6
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m7 [127]
          (by simpa using hrow) OMA.H3_Arxiv220512017.ok_k8_m7
      · exact OMA.H3_Arxiv220512017.cert_sound a ha_inj ha0 hforb hnot' OMA.H3_Arxiv220512017.c_k8_m8 [255]
          (by simpa using hrow) OMA.H3_Arxiv220512017.ok_k8_m8
