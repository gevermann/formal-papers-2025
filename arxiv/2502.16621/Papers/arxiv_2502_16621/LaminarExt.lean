module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.LevelPlanarity

import Mathlib.Data.Finset.Max

/-!
# Extending Laminar Consecutivity Orders by Isolated Elements

This module proves that any linear order on a subset `S ⊆ L` satisfying the restriction of a
laminar consecutivity family `F` on `L` can be extended to a linear order on all of `L`
satisfying `F` (`insert_isolated_into_laminar` and `extend_laminar_order`), supporting the
isolated-vertex elimination step of Lemma `lem:level-monotone` (`main.tex:268`).
-/

public section

namespace Papers.arxiv_2502_16621

/-- Insert a single element `w ∈ L` into a linear order `σ'` on `L \ {w}` while preserving
consecutivity of every set in a laminar family `F` on `L`. -/
theorem insert_isolated_into_laminar {α : Type*} [DecidableEq α] {L : Finset α} {w : α}
    {F : Finset (Finset α)} (hlam : IsLaminar F)
    (hsub : ∀ A ∈ F, A ⊆ L)
    (σ' : LinearOrder {x : α // x ∈ L.erase w})
    (hsat : ∀ A ∈ F, ∀ (x y z : {u : α // u ∈ L.erase w}),
      x.1 ∈ A → y.1 ∈ A → σ'.le x z → σ'.le z y → z.1 ∈ A) :
    ∃ σ : LinearOrder {x : α // x ∈ L},
      (∀ (x y : {u : α // u ∈ L.erase w}),
        σ.le ⟨x.1, Finset.mem_of_mem_erase x.2⟩ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ ↔ σ'.le x y) ∧
      (∀ A ∈ F, ∀ (x y z : {u : α // u ∈ L}),
        x.1 ∈ A → y.1 ∈ A → σ.le x z → σ.le z y → z.1 ∈ A) := by
  classical
  rw [isLaminar_iff] at hlam
  let Sw : Finset (Finset α) := F.filter fun A ↦ w ∈ A ∧ (A.erase w).Nonempty
  by_cases hSw : Sw.Nonempty
  · obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image Sw Finset.card hSw
    have hM_F : M ∈ F := (Finset.mem_filter.mp hM_mem).1
    have hwM : w ∈ M := (Finset.mem_filter.mp hM_mem).2.1
    have hM_ne : (M.erase w).Nonempty := (Finset.mem_filter.mp hM_mem).2.2
    have hM_le_all : ∀ A ∈ Sw, M ⊆ A := by
      intro A hA
      by_cases hAM : M = A
      · subst hAM; exact Finset.Subset.refl _
      · have hA_F : A ∈ F := (Finset.mem_filter.mp hA).1
        have hwA : w ∈ A := (Finset.mem_filter.mp hA).2.1
        rcases Finset.nestedOrDisjoint_def.mp (hlam hM_F hA_F hAM) with hsub1 | hsub2 | hdisj
        · exact hsub1
        · have hcard : A.card ≤ M.card := Finset.card_le_card hsub2
          have hcard2 : M.card ≤ A.card := hM_min A hA
          have heq := Finset.eq_of_subset_of_card_le hsub2 (le_antisymm hcard2 hcard ▸ le_refl _)
          rw [heq]
        · exact False.elim ((Finset.disjoint_left.mp hdisj) hwM hwA)
    let Msub : Finset {u : α // u ∈ L.erase w} :=
      Finset.univ.filter fun u ↦ u.1 ∈ M.erase w
    have hMsub_ne : Msub.Nonempty := by
      obtain ⟨m0, hm0⟩ := hM_ne
      have hm0L : m0 ∈ L.erase w :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm0).1,
          hsub M hM_F (Finset.mem_of_mem_erase hm0)⟩
      exact ⟨⟨m0, hm0L⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
    obtain ⟨mMax, hmMax_mem, hmMax_ge⟩ :=
      Finset.exists_max_image Msub (orderRank σ') hMsub_ne
    have hmMax_M : mMax.1 ∈ M.erase w := (Finset.mem_filter.mp hmMax_mem).2
    let key : {x : α // x ∈ L} → ℕ := fun x ↦
      if hx : x.1 = w then 2 * orderRank σ' mMax + 1
      else 2 * orderRank σ' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
    have hkey_inj : Function.Injective key := by
      intro x y hxy
      dsimp only [key] at hxy
      split_ifs at hxy with hx hy hy
      · exact Subtype.ext (hx.trans hy.symm)
      · omega
      · omega
      · have hr : orderRank σ' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ =
            orderRank σ' ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := by omega
        have heq := orderRank_injective σ' hr
        exact Subtype.ext (congrArg (fun p : {u : α // u ∈ L.erase w} ↦ p.1) heq)
    refine ⟨linearOrderOfInj key hkey_inj, ?_, ?_⟩
    · intro x y
      rw [linearOrderOfInj_le_iff]
      have hx : x.1 ≠ w := (Finset.mem_erase.mp x.2).1
      have hy : y.1 ≠ w := (Finset.mem_erase.mp y.2).1
      dsimp only [key]
      simp only [hx, hy, ↓reduceDIte]
      have h1 : (2 * orderRank σ' x ≤ 2 * orderRank σ' y) ↔
          orderRank σ' x ≤ orderRank σ' y := by omega
      exact h1.trans (orderRank_le_iff σ' x y)
    · intro A hA x y z hxA hyA hxz hzy
      rw [linearOrderOfInj_le_iff] at hxz hzy
      by_cases hwA : w ∈ A
      · by_cases hzw : z.1 = w
        · rwa [hzw]
        · have hzL : z.1 ∈ L.erase w := Finset.mem_erase.mpr ⟨hzw, z.2⟩
          by_cases hA_emp : (A.erase w).Nonempty
          · have hA_Sw : A ∈ Sw := Finset.mem_filter.mpr ⟨hA, hwA, hA_emp⟩
            have hmMax_A : mMax.1 ∈ A := hM_le_all A hA_Sw (Finset.mem_of_mem_erase hmMax_M)
            dsimp only [key] at hxz hzy
            simp only [hzw, ↓reduceDIte] at hxz hzy
            by_cases hxw : x.1 = w <;> by_cases hyw : y.1 = w
            · simp only [hxw, hyw, ↓reduceDIte] at hxz hzy
              omega
            · simp only [hxw, hyw, ↓reduceDIte] at hxz hzy
              have hle1 : σ'.le mMax ⟨z.1, hzL⟩ := (orderRank_le_iff σ' _ _).mp (by omega)
              have hle2 : σ'.le ⟨z.1, hzL⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hyw, y.2⟩⟩ :=
                (orderRank_le_iff σ' _ _).mp (by omega)
              exact hsat A hA mMax ⟨y.1, Finset.mem_erase.mpr ⟨hyw, y.2⟩⟩ ⟨z.1, hzL⟩
                hmMax_A hyA hle1 hle2
            · simp only [hxw, hyw, ↓reduceDIte] at hxz hzy
              have hle1 : σ'.le ⟨x.1, Finset.mem_erase.mpr ⟨hxw, x.2⟩⟩ ⟨z.1, hzL⟩ :=
                (orderRank_le_iff σ' _ _).mp (by omega)
              have hle2 : σ'.le ⟨z.1, hzL⟩ mMax := (orderRank_le_iff σ' _ _).mp (by omega)
              exact hsat A hA ⟨x.1, Finset.mem_erase.mpr ⟨hxw, x.2⟩⟩ mMax ⟨z.1, hzL⟩
                hxA hmMax_A hle1 hle2
            · simp only [hxw, hyw, ↓reduceDIte] at hxz hzy
              have hle1 : σ'.le ⟨x.1, Finset.mem_erase.mpr ⟨hxw, x.2⟩⟩ ⟨z.1, hzL⟩ :=
                (orderRank_le_iff σ' _ _).mp (by omega)
              have hle2 : σ'.le ⟨z.1, hzL⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hyw, y.2⟩⟩ :=
                (orderRank_le_iff σ' _ _).mp (by omega)
              exact hsat A hA ⟨x.1, Finset.mem_erase.mpr ⟨hxw, x.2⟩⟩
                ⟨y.1, Finset.mem_erase.mpr ⟨hyw, y.2⟩⟩ ⟨z.1, hzL⟩ hxA hyA hle1 hle2
          · have hxw : x.1 = w := by
              by_contra hne
              exact hA_emp ⟨x.1, Finset.mem_erase.mpr ⟨hne, hxA⟩⟩
            have hyw : y.1 = w := by
              by_contra hne
              exact hA_emp ⟨y.1, Finset.mem_erase.mpr ⟨hne, hyA⟩⟩
            dsimp only [key] at hxz hzy
            simp only [hxw, hyw, hzw, ↓reduceDIte] at hxz hzy
            omega
      · have hxw : x.1 ≠ w := fun h ↦ hwA (h ▸ hxA)
        have hyw : y.1 ≠ w := fun h ↦ hwA (h ▸ hyA)
        have hxL : x.1 ∈ L.erase w := Finset.mem_erase.mpr ⟨hxw, x.2⟩
        have hyL : y.1 ∈ L.erase w := Finset.mem_erase.mpr ⟨hyw, y.2⟩
        by_cases hzw : z.1 = w
        · dsimp only [key] at hxz hzy
          simp only [hxw, hyw, hzw, ↓reduceDIte] at hxz hzy
          have hle1 : σ'.le ⟨x.1, hxL⟩ mMax := (orderRank_le_iff σ' _ _).mp (by omega)
          have hle2 : σ'.le mMax ⟨y.1, hyL⟩ := (orderRank_le_iff σ' _ _).mp (by omega)
          have hmMax_A : mMax.1 ∈ A := hsat A hA ⟨x.1, hxL⟩ ⟨y.1, hyL⟩ mMax hxA hyA hle1 hle2
          have hAM_ne : A ≠ M := fun h ↦ hwA (h ▸ hwM)
          rcases Finset.nestedOrDisjoint_def.mp (hlam hA hM_F hAM_ne) with hsubAM | hsubMA | hdisj
          · have hyM : y.1 ∈ M.erase w := Finset.mem_erase.mpr ⟨hyw, hsubAM hyA⟩
            have hyMsub : (⟨y.1, hyL⟩ : {u : α // u ∈ L.erase w}) ∈ Msub :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyM⟩
            have hle_max := hmMax_ge ⟨y.1, hyL⟩ hyMsub
            omega
          · exact False.elim (hwA (hsubMA hwM))
          · exact False.elim ((Finset.disjoint_left.mp hdisj) hmMax_A
              (Finset.mem_of_mem_erase hmMax_M))
        · have hzL : z.1 ∈ L.erase w := Finset.mem_erase.mpr ⟨hzw, z.2⟩
          dsimp only [key] at hxz hzy
          simp only [hxw, hyw, hzw, ↓reduceDIte] at hxz hzy
          exact hsat A hA ⟨x.1, hxL⟩ ⟨y.1, hyL⟩ ⟨z.1, hzL⟩ hxA hyA
            ((orderRank_le_iff σ' _ _).mp (by omega))
            ((orderRank_le_iff σ' _ _).mp (by omega))
  · let N : ℕ := L.card + 1
    let key : {x : α // x ∈ L} → ℕ := fun x ↦
      if hx : x.1 = w then N else orderRank σ' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
    have hr_lt : ∀ u : {u : α // u ∈ L.erase w}, orderRank σ' u < N := by
      intro u
      have h1 := orderRank_lt_card σ' u
      have h2 : Fintype.card {u : α // u ∈ L.erase w} = (L.erase w).card :=
        Fintype.card_coe (L.erase w)
      have h3 : (L.erase w).card ≤ L.card := Finset.card_le_card (Finset.erase_subset w L)
      dsimp only [N]; omega
    have hkey_inj : Function.Injective key := by
      intro x y hxy
      dsimp only [key] at hxy
      split_ifs at hxy with hx hy hy
      · exact Subtype.ext (hx.trans hy.symm)
      · have := hr_lt ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩; omega
      · have := hr_lt ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩; omega
      · have heq := orderRank_injective σ' hxy
        exact Subtype.ext (congrArg (fun p : {u : α // u ∈ L.erase w} ↦ p.1) heq)
    refine ⟨linearOrderOfInj key hkey_inj, ?_, ?_⟩
    · intro x y
      rw [linearOrderOfInj_le_iff]
      have hx : x.1 ≠ w := (Finset.mem_erase.mp x.2).1
      have hy : y.1 ≠ w := (Finset.mem_erase.mp y.2).1
      dsimp only [key]
      simp only [hx, hy, ↓reduceDIte]
      exact orderRank_le_iff σ' x y
    · intro A hA x y z hxA hyA hxz hzy
      rw [linearOrderOfInj_le_iff] at hxz hzy
      by_cases hwA : w ∈ A
      · have hA_only : ∀ u ∈ A, u = w := by
          intro u hu
          by_contra hne
          exact hSw ⟨A, Finset.mem_filter.mpr ⟨hA, hwA, ⟨u, Finset.mem_erase.mpr ⟨hne, hu⟩⟩⟩⟩
        have hxw : x.1 = w := hA_only x.1 hxA
        have hyw : y.1 = w := hA_only y.1 hyA
        have hzw : z.1 = w := by
          by_contra hne
          dsimp only [key] at hxz hzy
          simp only [hxw, hyw, hne, ↓reduceDIte] at hxz hzy
          have := hr_lt ⟨z.1, Finset.mem_erase.mpr ⟨hne, z.2⟩⟩
          omega
        rwa [hzw]
      · have hxw : x.1 ≠ w := fun h ↦ hwA (h ▸ hxA)
        have hyw : y.1 ≠ w := fun h ↦ hwA (h ▸ hyA)
        have hzw : z.1 ≠ w := by
          intro hzw
          dsimp only [key] at hzy
          simp only [hyw, hzw, ↓reduceDIte] at hzy
          have := hr_lt ⟨y.1, Finset.mem_erase.mpr ⟨hyw, y.2⟩⟩
          omega
        dsimp only [key] at hxz hzy
        simp only [hxw, hyw, hzw, ↓reduceDIte] at hxz hzy
        exact hsat A hA ⟨x.1, Finset.mem_erase.mpr ⟨hxw, x.2⟩⟩
          ⟨y.1, Finset.mem_erase.mpr ⟨hyw, y.2⟩⟩ ⟨z.1, Finset.mem_erase.mpr ⟨hzw, z.2⟩⟩ hxA hyA
          ((orderRank_le_iff σ' _ _).mp hxz) ((orderRank_le_iff σ' _ _).mp hzy)

/-- Extend a linear order `σ₀` on any subset `S ⊆ L` satisfying a laminar family `F` on `L`
(restricted to `S`) to a linear order `σ` on all of `L` satisfying `F` and agreeing with `σ₀`
on `S`. -/
theorem extend_laminar_order {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (L S : Finset α) (hSL : S ⊆ L), (L \ S).card = n →
      ∀ {F : Finset (Finset α)}, IsLaminar F → (∀ A ∈ F, A ⊆ L) →
      ∀ (σ₀ : LinearOrder {x : α // x ∈ S}),
      (∀ A ∈ F, ∀ (x y z : {u : α // u ∈ S}),
        x.1 ∈ A → y.1 ∈ A → σ₀.le x z → σ₀.le z y → z.1 ∈ A) →
      ∃ σ : LinearOrder {x : α // x ∈ L},
        (∀ (x y : {u : α // u ∈ S}),
          σ.le ⟨x.1, hSL x.2⟩ ⟨y.1, hSL y.2⟩ ↔ σ₀.le x y) ∧
        (∀ A ∈ F, ∀ (x y z : {u : α // u ∈ L}),
          x.1 ∈ A → y.1 ∈ A → σ.le x z → σ.le z y → z.1 ∈ A)
  | 0, L, S, hSL, hcard, F, _hlam, _hsub, σ₀, hsat => by
    have heq : S = L := by
      have hemp : L \ S = ∅ := Finset.card_eq_zero.mp hcard
      exact Finset.Subset.antisymm hSL (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    subst heq
    exact ⟨σ₀, fun _ _ ↦ Iff.rfl, hsat⟩
  | n + 1, L, S, hSL, hcard, F, hlam, hsub, σ₀, hsat => by
    classical
    have hne : (L \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw_sdiff⟩ := hne
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hw_sdiff).2
    let L' : Finset α := L.erase w
    have hSL' : S ⊆ L' := fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hwS (h ▸ hx), hSL hx⟩
    have hcard' : (L' \ S).card = n := by
      have heq : L' \ S = (L \ S).erase w := by
        ext x; simp only [L', Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [heq, Finset.card_erase_of_mem hw_sdiff, hcard]
      omega
    let F' : Finset (Finset α) := F.image (fun A ↦ A.erase w)
    have hlam' : IsLaminar F' := by
      rw [isLaminar_iff] at hlam ⊢
      intro A' hA' B' hB' hneAB
      obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hB'
      have hne0 : A ≠ B := fun h ↦ hneAB (h ▸ rfl)
      rcases Finset.nestedOrDisjoint_def.mp (hlam hAF hBF hne0) with h1 | h2 | h3
      · exact Finset.NestedOrDisjoint.of_subset (Finset.erase_subset_erase w h1)
      · exact Finset.NestedOrDisjoint.of_superset (Finset.erase_subset_erase w h2)
      · exact Finset.NestedOrDisjoint.of_disjoint
          (h3.mono (Finset.erase_subset w A) (Finset.erase_subset w B))
    have hsub' : ∀ A' ∈ F', A' ⊆ L' := by
      intro A' hA'
      obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA'
      exact Finset.erase_subset_erase w (hsub A hAF)
    have hsat' : ∀ A' ∈ F', ∀ (x y z : {u : α // u ∈ S}),
        x.1 ∈ A' → y.1 ∈ A' → σ₀.le x z → σ₀.le z y → z.1 ∈ A' := by
      intro A' hA' x y z hx hy hxz hzy
      obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA'
      have hzA := hsat A hAF x y z (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
        hxz hzy
      exact Finset.mem_erase.mpr ⟨fun h ↦ hwS (h ▸ z.2), hzA⟩
    obtain ⟨σ', hσ'_ext, hσ'_sat⟩ :=
      extend_laminar_order n L' S hSL' hcard' hlam' hsub' σ₀ hsat'
    have hsat_orig : ∀ A ∈ F, ∀ (x y z : {u : α // u ∈ L.erase w}),
        x.1 ∈ A → y.1 ∈ A → σ'.le x z → σ'.le z y → z.1 ∈ A := by
      intro A hAF x y z hx hy hxz hzy
      have hx' : x.1 ∈ A.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp x.2).1, hx⟩
      have hy' : y.1 ∈ A.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp y.2).1, hy⟩
      have hz' := hσ'_sat (A.erase w) (Finset.mem_image.mpr ⟨A, hAF, rfl⟩) x y z hx' hy' hxz hzy
      exact Finset.mem_of_mem_erase hz'
    obtain ⟨σ, hσ_ext, hσ_sat⟩ :=
      insert_isolated_into_laminar hlam hsub σ' hsat_orig
    refine ⟨σ, fun x y ↦ ?_, hσ_sat⟩
    exact (hσ_ext ⟨x.1, hSL' x.2⟩ ⟨y.1, hSL' y.2⟩).trans (hσ'_ext x y)

end Papers.arxiv_2502_16621
