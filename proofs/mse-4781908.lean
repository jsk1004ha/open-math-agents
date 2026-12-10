import OMAStatements.S_mse_4781908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hScard⟩
    let A : Finset (V × Bool) := S.image (fun v => (v, false))
    let B : Finset (V × Bool) := S.image (fun v => (v, true))
    refine ⟨A, B, ?_, ?_, ?_⟩
    · intro ⟨v, b⟩
      rcases hS v with ⟨u, hu, rfl | hadj⟩
      · refine ⟨(u, false), Finset.mem_image_of_mem _ hu, ?_⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, by simp⟩)
      · exact ⟨(u, false), Finset.mem_image_of_mem _ hu, Or.inr (Or.inl hadj)⟩
    · intro ⟨v, b⟩
      rcases hS v with ⟨u, hu, rfl | hadj⟩
      · refine ⟨(u, true), Finset.mem_image_of_mem _ hu, ?_⟩
        cases b
        · exact Or.inr (Or.inr ⟨rfl, by simp⟩)
        · exact Or.inl rfl
      · exact ⟨(u, true), Finset.mem_image_of_mem _ hu, Or.inr (Or.inl hadj)⟩
    · have hA : A.card ≤ S.card := Finset.card_image_le
      have hB : B.card ≤ S.card := Finset.card_image_le
      have hAB : (A ∩ B).card = 0 := by
        rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
        intro p hpA hpB
        rcases Finset.mem_image.mp hpA with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hpB with ⟨b, _, h⟩
        cases h
      omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have hdom : ∀ (X : Finset (V × Bool)),
        OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) X →
        OMA.S_mse_4781908.dominates G (X.image Prod.fst) := by
      intro X hX v
      rcases hX (v, false) with ⟨u, hu, heq | hadj⟩
      · exact ⟨u.1, Finset.mem_image_of_mem _ hu, Or.inl (congrArg Prod.fst heq)⟩
      · rcases hadj with hadjG | ⟨heq1, _⟩
        · exact ⟨u.1, Finset.mem_image_of_mem _ hu, Or.inr hadjG⟩
        · exact ⟨u.1, Finset.mem_image_of_mem _ hu, Or.inl heq1⟩
    have hSA : (A.image Prod.fst).card ≤ A.card := Finset.card_image_le
    have hSB : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
    by_cases hle : (A.image Prod.fst).card ≤ k
    · exact ⟨A.image Prod.fst, hdom A hA, hle⟩
    · exact ⟨B.image Prod.fst, hdom B hB, by omega⟩
