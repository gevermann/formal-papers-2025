module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Dobrynin, Aleksey N. Glebov, and
   H. Golmohammadi, "On restrained coalitions in graphs: bounds and exact values",
   arXiv:2512.11440 (v1), https://arxiv.org/abs/2512.11440v1. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_11440/README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.SubdividedStar
public import Papers.arxiv_2512_11440.Trees

/-!
# Trees Realizing Arbitrary Gaps $C(T) - RC(T) = k$ (`arXiv:2512.11440v1`, Proposition 6)

Lean 4 formalization of Proposition 6 (`\label{PropCRC-2}`, lines 394–422) of
Andrey A. Dobrynin, Aleksey N. Glebov, and H. Golmohammadi,
*On restrained coalitions in graphs: bounds and exact values* (`arXiv:2512.11440v1`).

## Main declarations

- **Small-path coalition numbers**: `Papers.arxiv_2512_11440.coalitionNumber_pathGraph_two`,
  `Papers.arxiv_2512_11440.coalitionNumber_pathGraph_six`.
- **Subdivided star family**:
  `Papers.arxiv_2512_11440.coalitionNumber_uniformSubdividedStar`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_uniformSubdividedStar`.
- **Arbitrary coalition/restrained-coalition gap**:
  `Papers.arxiv_2512_11440.exists_isTree_coalitionNumber_sub_restrainedCoalitionNumber_eq`.

## Source correspondence

Corresponds to Proposition 6 (`\label{PropCRC-2}`, lines 394–422) of
`Restrained_coalition.tex` (`arXiv:2512.11440v1`):
- $k = 0$: `Papers.arxiv_2512_11440.coalitionNumber_pathGraph_two` together with
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_le_five`.
- $k = 1$: private `pathGraph_three_coalitionNumber` together with
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_le_five`.
- $k = 2$: `Papers.arxiv_2512_11440.coalitionNumber_pathGraph_six` together with
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_six_le`.
- $k \ge 3$: `Papers.arxiv_2512_11440.coalitionNumber_uniformSubdividedStar` and
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_uniformSubdividedStar` on
  `SimpleGraph.uniformSubdividedStar`, combined via `SimpleGraph.isTree_subdividedStar` in
  `Papers.arxiv_2512_11440.exists_isTree_coalitionNumber_sub_restrainedCoalitionNumber_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

/-! ### 1. Coalition Numbers of $P_2$, $P_3$, and $P_6$ -/

section SmallPaths

/-- The path graph $P_2$ has coalition number `2`. -/
theorem coalitionNumber_pathGraph_two : (pathGraph 2).coalitionNumber = 2 := by
  rw [pathGraph_two_eq_top, coalitionNumber_top, Fintype.card_fin]

private lemma pathGraph_three_coalitionNumber : (pathGraph 3).coalitionNumber = 3 := by
  refine le_antisymm ((pathGraph 3).coalitionNumber_le_card.trans_eq (by simp)) ?_
  have hpart :
      (pathGraph 3).IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) := by
    refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∀ x : Fin 3,
          ¬ (pathGraph 3).IsDominatingSet (({x} : Finset (Fin 3)) : Set (Fin 3)) →
            ∃ y : Fin 3, (pathGraph 3).IsCoalition (({x} : Finset (Fin 3)) : Set (Fin 3))
              (({y} : Finset (Fin 3)) : Set (Fin 3)) := by decide
      obtain ⟨v, hv⟩ := hex u (by simpa using hnA)
      exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hpart

/-- The path graph $P_6$ has coalition number `5`. -/
theorem coalitionNumber_pathGraph_six : (pathGraph 6).coalitionNumber = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hπ, hcard⟩ := (pathGraph 6).exists_isCoalitionPartition_card_eq_coalitionNumber
    rw [← hcard]
    by_contra hlt
    have hle6 : π.parts.card ≤ 6 := π.card_parts_le_card.trans_eq (by simp)
    have h6 : π.parts.card = 6 := by omega
    have hcard1 : ∀ P ∈ π.parts, P.card = 1 := fun P hP ↦ by
      by_contra hne1
      have hpos := Finset.card_pos.mpr (π.nonempty_of_mem_parts hP)
      have h2 : 2 ≤ P.card := by omega
      have hsum := π.sum_card_parts
      rw [Finset.card_univ, Fintype.card_fin, ← Finset.add_sum_erase _ _ hP] at hsum
      have hrest : 5 ≤ ∑ Q ∈ π.parts.erase P, Q.card := by
        calc 5 = (π.parts.erase P).card := by
                have := Finset.card_erase_add_one hP; omega
          _ = ∑ _ ∈ π.parts.erase P, 1 := by simp
          _ ≤ ∑ Q ∈ π.parts.erase P, Q.card := Finset.sum_le_sum fun Q hQ ↦
                Finset.card_pos.mpr (π.nonempty_of_mem_parts (Finset.erase_subset _ _ hQ))
      omega
    have hp0_mem : ({(0 : Fin 6)} : Finset (Fin 6)) ∈ π.parts := by
      have hp := π.part_mem.mpr (Finset.mem_univ (0 : Fin 6))
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard1 _ hp)
      have h0 := π.mem_part (Finset.mem_univ (0 : Fin 6))
      rw [ha, Finset.mem_singleton] at h0
      rw [ha, ← h0] at hp
      exact hp
    have hnd0 : ¬ (pathGraph 6).IsDominatingSet (({(0 : Fin 6)} : Finset (Fin 6)) : Set _) := by
      decide
    obtain ⟨B, hB, hcoal⟩ := hπ.1 {0} hp0_mem hnd0
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hcard1 B hB)
    have hbad : ∀ x : Fin 6, ¬ (pathGraph 6).IsCoalition
        (({(0 : Fin 6)} : Finset (Fin 6)) : Set _) (({x} : Finset (Fin 6)) : Set _) := by
      decide
    exact hbad x hcoal
  · let p0 : Finset (Fin 6) := {0, 5}
    let p1 : Finset (Fin 6) := {1}
    let p2 : Finset (Fin 6) := {2}
    let p3 : Finset (Fin 6) := {3}
    let p4 : Finset (Fin 6) := {4}
    let parts : Finset (Finset (Fin 6)) := {p0, p1, p2, p3, p4}
    let π : Finpartition (Finset.univ : Finset (Fin 6)) :=
      { parts := parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro X hX Y hY hXY
          simp only [parts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hX hY
          rcases hX with rfl | rfl | rfl | rfl | rfl <;>
            rcases hY with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hXY | decide
        sup_parts := by decide
        bot_notMem := by decide }
    have hcp : (pathGraph 6).IsCoalitionPartition π := by
      rw [isCoalitionPartition_iff]
      change (∀ A ∈ parts, ¬ (pathGraph 6).IsDominatingSet (A : Set (Fin 6)) →
          ∃ B ∈ parts, (pathGraph 6).IsCoalition (A : Set (Fin 6)) (B : Set (Fin 6))) ∧
        (∀ A ∈ parts, (pathGraph 6).IsDominatingSet (A : Set (Fin 6)) → A.card = 1)
      decide
    have hcard : π.parts.card = 5 := by
      change parts.card = 5
      decide
    exact hcard ▸ card_le_coalitionNumber_of_isCoalitionPartition hcp

end SmallPaths

/-! ### 2. Subdivided Stars and Arbitrary Gaps $C(T) - RC(T) = k$ -/

section SubdividedStars

private lemma uniformSubdividedStar_adj_center (k : ℕ) (i : Fin k) :
    (uniformSubdividedStar k 2).Adj none (some ⟨i, 0⟩) :=
  (subdividedStar_adj_none_some k (fun _ ↦ 2) ⟨i, 0⟩).mpr rfl

private lemma uniformSubdividedStar_adj_leaf (k : ℕ) (i : Fin k) :
    (uniformSubdividedStar k 2).Adj (some ⟨i, 0⟩) (some ⟨i, 1⟩) :=
  (subdividedStar_adj_some_some k (fun _ ↦ 2) ⟨i, 0⟩ ⟨i, 1⟩).mpr ⟨rfl, Or.inl rfl⟩

private lemma uniformSubdividedStar_leaf_degree (k : ℕ) (i : Fin k) :
    (uniformSubdividedStar k 2).degree (some ⟨i, 1⟩) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨some ⟨i, 0⟩, (uniformSubdividedStar_adj_leaf k i).symm, fun w hw ↦ ?_⟩
  rcases w with _ | ⟨iw, jw⟩
  · rw [uniformSubdividedStar_def, subdividedStar_adj_some_none] at hw
    dsimp only at hw; omega
  · rw [uniformSubdividedStar_def, subdividedStar_adj_some_some] at hw
    dsimp only at hw
    rcases hw with ⟨hi, hj⟩
    have hj0 : jw = 0 := Fin.ext (by
      change (1 : Fin 2).val + 1 = jw.val ∨ jw.val + 1 = (1 : Fin 2).val at hj
      have := jw.isLt; simp only [Fin.val_one] at hj; omega)
    obtain rfl := hi; obtain rfl := hj0; rfl

private lemma uniformSubdividedStar_leaf_adj_eq {k : ℕ} {i : Fin k}
    {w : Option (Σ _ : Fin k, Fin 2)}
    (hw : (uniformSubdividedStar k 2).Adj (some ⟨i, 1⟩) w) :
    w = some ⟨i, 0⟩ := by
  obtain ⟨_, _, huniq⟩ :=
    degree_eq_one_iff_existsUnique_adj.mp (uniformSubdividedStar_leaf_degree k i)
  exact (huniq w hw).trans
    (huniq (some ⟨i, 0⟩) (uniformSubdividedStar_adj_leaf k i).symm).symm

private lemma uniformSubdividedStar_mid_adj_eq {k : ℕ} {i : Fin k}
    {w : Option (Σ _ : Fin k, Fin 2)}
    (hw : (uniformSubdividedStar k 2).Adj (some ⟨i, 0⟩) w) :
    w = none ∨ w = some ⟨i, 1⟩ := by
  rcases w with _ | ⟨iw, jw⟩
  · exact Or.inl rfl
  · rw [uniformSubdividedStar_def, subdividedStar_adj_some_some] at hw
    dsimp only at hw
    rcases hw with ⟨hi, hj⟩
    have hj1 : jw = 1 := Fin.ext (by
      change (0 : Fin 2).val + 1 = jw.val ∨ jw.val + 1 = (0 : Fin 2).val at hj
      have := jw.isLt; simp only [Fin.val_zero] at hj; omega)
    obtain rfl := hi; obtain rfl := hj1
    exact Or.inr rfl

private lemma card_biUnion_pair_le_add_one {α : Type*} [DecidableEq α] {k : ℕ}
    (E : Fin k → Finset α) (hE1 : ∀ i, 1 ≤ (E i).card) (hE2 : ∀ i, (E i).card ≤ 2)
    (hinter : ∀ i j, (E i).card = 2 → (E j).card = 2 → ¬ Disjoint (E i) (E j)) :
    (Finset.univ.biUnion E).card ≤ k + 1 := by
  let I2 := Finset.univ.filter fun i ↦ (E i).card = 2
  let I1 := Finset.univ.filter fun i ↦ (E i).card = 1
  have huniv_eq : (Finset.univ : Finset (Fin k)) = I2 ∪ I1 := by
    ext i; simp only [I2, I1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    have := hE1 i; have := hE2 i; omega
  have hI_disj : Disjoint I2 I1 := by
    rw [Finset.disjoint_left]; intro i hi2 hi1
    simp only [I2, I1, Finset.mem_filter, Finset.mem_univ, true_and] at hi2 hi1; omega
  have hcard_split : I2.card + I1.card = k := by
    rw [← Finset.card_union_of_disjoint hI_disj, ← huniv_eq, Finset.card_univ, Fintype.card_fin]
  have hI1_le : (I1.biUnion E).card ≤ I1.card := by
    calc (I1.biUnion E).card ≤ ∑ i ∈ I1, (E i).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ I1, 1 := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = I1.card := by simp
  have hI2_le : (I2.biUnion E).card ≤ I2.card + 1 := by
    by_cases hne : I2 = ∅
    · simp [hne]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨a, b, hab, hEi₀⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hi₀).2
      have hstar : ∀ x : α, (∀ j ∈ I2, x ∈ E j) → (I2.biUnion E).card ≤ I2.card + 1 := by
        intro x hx
        have hsub : I2.biUnion E ⊆ insert x (I2.biUnion fun j ↦ (E j).erase x) := by
          intro y hy
          obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
          by_cases hyx : y = x
          · exact hyx ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj,
              Finset.mem_erase.mpr ⟨hyx, hyj⟩⟩)
        have hsum : (I2.biUnion fun j ↦ (E j).erase x).card ≤ I2.card := by
          calc (I2.biUnion fun j ↦ (E j).erase x).card
                ≤ ∑ j ∈ I2, ((E j).erase x).card := Finset.card_biUnion_le
            _ = ∑ _ ∈ I2, 1 := Finset.sum_congr rfl fun j hj ↦ by
                  have h2 := (Finset.mem_filter.mp hj).2
                  have := Finset.card_erase_add_one (hx j hj); omega
            _ = I2.card := by simp
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      by_cases ha_all : ∀ j ∈ I2, a ∈ E j
      · exact hstar a ha_all
      · push Not at ha_all
        obtain ⟨j₁, hj₁, haj₁⟩ := ha_all
        have hi₀2 : (E i₀).card = 2 := (Finset.mem_filter.mp hi₀).2
        have hj₁2 : (E j₁).card = 2 := (Finset.mem_filter.mp hj₁).2
        have hdisj01 := hinter i₀ j₁ hi₀2 hj₁2
        rw [Finset.not_disjoint_iff] at hdisj01
        obtain ⟨x01, hx0, hx1⟩ := hdisj01
        have hxb : x01 = b := by
          rw [hEi₀, Finset.mem_insert, Finset.mem_singleton] at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 haj₁
          · rfl
        have hbj₁ : b ∈ E j₁ := hxb ▸ hx1
        obtain ⟨c, hbc, hEj₁⟩ : ∃ c, b ≠ c ∧ E j₁ = {b, c} := by
          obtain ⟨u, v, huv, hEuv⟩ := Finset.card_eq_two.mp hj₁2
          rw [hEuv, Finset.mem_insert, Finset.mem_singleton] at hbj₁
          rcases hbj₁ with rfl | rfl
          · exact ⟨v, huv, hEuv⟩
          · exact ⟨u, huv.symm, hEuv.trans (Finset.pair_comm u b)⟩
        have hca : c ≠ a := fun h ↦ haj₁ (h ▸ hEj₁ ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
        by_cases hb_all : ∀ j ∈ I2, b ∈ E j
        · exact hstar b hb_all
        · push Not at hb_all
          obtain ⟨j₂, hj₂, hbj₂⟩ := hb_all
          have hj₂2 : (E j₂).card = 2 := (Finset.mem_filter.mp hj₂).2
          have hpair_eq : ∀ {S : Finset α} {x y : α},
              S.card = 2 → x ≠ y → x ∈ S → y ∈ S → S = {x, y} :=
            fun hSc hxy hxS hyS ↦ (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption) (by rw [hSc, Finset.card_pair hxy])).symm
          have ha2 : a ∈ E j₂ := by
            obtain ⟨y, hy0, hy2⟩ := Finset.not_disjoint_iff.mp (hinter i₀ j₂ hi₀2 hj₂2)
            rw [hEi₀, Finset.mem_insert, Finset.mem_singleton] at hy0
            rcases hy0 with rfl | rfl <;> [exact hy2; exact absurd hy2 hbj₂]
          have hc2 : c ∈ E j₂ := by
            obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp (hinter j₁ j₂ hj₁2 hj₂2)
            rw [hEj₁, Finset.mem_insert, Finset.mem_singleton] at hy1
            rcases hy1 with rfl | rfl <;> [exact absurd hy2 hbj₂; exact hy2]
          have hEj₂ : E j₂ = {a, c} := hpair_eq hj₂2 hca.symm ha2 hc2
          have hsub3 : I2.biUnion E ⊆ {a, b, c} := by
            intro y hy
            obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
            by_contra hyabc
            have hyne : y ≠ a ∧ y ≠ b ∧ y ≠ c := by
              simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hyabc
            have hj2 : (E j).card = 2 := (Finset.mem_filter.mp hj).2
            have hdisj_step : ∀ (j' : Fin k) (u v w : α), (E j').card = 2 → E j' = {v, w} →
                y ≠ u → y ≠ v → y ≠ w → v ≠ u → w ≠ u → u ∈ E j → False :=
              fun j' u v w hj'2 hEj' hyu hyv hyw hvu hwu hu ↦ by
                have hEq : E j = {y, u} := hpair_eq hj2 hyu hyj hu
                have hdisj : Disjoint (E j') (E j) := by
                  rw [hEj', hEq, Finset.disjoint_left]; intro z hz1 hz2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
                    first | exact hyv rfl | exact hvu rfl | exact hyw rfl | exact hwu rfl
                exact hinter j' j hj'2 hj2 hdisj
            obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (hinter i₀ j hi₀2 hj2)
            rw [hEi₀, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with hza | hzb
            · rw [hza] at hz2
              exact hdisj_step j₁ a b c hj₁2 hEj₁ hyne.1 hyne.2.1 hyne.2.2 hab.symm hca hz2
            · rw [hzb] at hz2
              exact hdisj_step j₂ b a c hj₂2 hEj₂ hyne.2.1 hyne.1 hyne.2.2 hab hbc.symm hz2
          have hi01 : i₀ ≠ j₁ := fun h ↦ haj₁ (h ▸ hEi₀ ▸ Finset.mem_insert_self _ _)
          have hi02 : i₀ ≠ j₂ := fun h ↦ hbj₂ (h ▸ hEi₀ ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))
          have hj12 : j₁ ≠ j₂ := fun h ↦ hbj₂ (h ▸ hEj₁ ▸ Finset.mem_insert_self _ _)
          have h3le : 3 ≤ I2.card := by
            have hc3 : ({i₀, j₁, j₂} : Finset (Fin k)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hi01, hi02]), Finset.card_pair hj12]
            exact hc3 ▸ Finset.card_le_card fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          exact (Finset.card_le_card hsub3).trans (Finset.card_le_three.trans (by omega))
  have hunion : Finset.univ.biUnion E ⊆ I2.biUnion E ∪ I1.biUnion E := by
    intro y hy
    obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hy
    have hi : i ∈ I2 ∪ I1 := huniv_eq ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hi with hi2 | hi1
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi2, hyi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi1, hyi⟩)
  exact (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma uniformSubdividedStar_not_isDominatingSet_singleton {k : ℕ} (hk : 3 ≤ k)
    (x : Option (Σ _ : Fin k, Fin 2)) :
    ¬ (uniformSubdividedStar k 2).IsDominatingSet
        ({x} : Set (Option (Σ _ : Fin k, Fin 2))) :=
  fun hxdom ↦ by
    rcases x with _ | ⟨i, j⟩
    · have hnot : (some ⟨⟨0, by omega⟩, 1⟩ : Option (Σ _ : Fin k, Fin 2)) ∉
          ({none} : Set _) := by simp
      obtain ⟨y, hy, hadj⟩ := hxdom _ hnot
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hadj' := uniformSubdividedStar_leaf_adj_eq hadj
      cases hadj'
    · fin_cases j
      · let j' : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj' : j' ≠ i := by
          intro h
          have hj'val : j'.val = if i.val = 0 then 1 else 0 := by
            dsimp [j']; split_ifs <;> rfl
          have := congrArg Fin.val h
          rw [hj'val] at this
          split_ifs at this <;> omega
        have hnot : (some ⟨j', 1⟩ : Option (Σ _ : Fin k, Fin 2)) ∉
            ({some ⟨i, 0⟩} : Set _) := by
          intro h
          rw [Set.mem_singleton_iff] at h
          exact hj' (congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.1) (Option.some.inj h))
        obtain ⟨y, hy, hadj⟩ := hxdom _ hnot
        rw [Set.mem_singleton_iff] at hy; subst hy
        have hadj' := uniformSubdividedStar_leaf_adj_eq hadj
        exact hj' (congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.1) (Option.some.inj hadj')).symm
      · have hnot : (none : Option (Σ _ : Fin k, Fin 2)) ∉
            ({some ⟨i, 1⟩} : Set _) := by simp
        obtain ⟨y, hy, hadj⟩ := hxdom _ hnot
        rw [Set.mem_singleton_iff] at hy; subst hy
        rw [uniformSubdividedStar_def, subdividedStar_adj_none_some] at hadj
        dsimp only at hadj; omega

private lemma coalitionNumber_uniformSubdividedStar_le {k : ℕ} (hk : 3 ≤ k) :
    (uniformSubdividedStar k 2).coalitionNumber ≤ k + 2 := by
  classical
  obtain ⟨π, hπ, hcard⟩ :=
    (uniformSubdividedStar k 2).exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]; by_contra hlt
  have hk3 : k + 3 ≤ π.parts.card := by omega
  have hnondom : ∀ P ∈ π.parts,
      ¬ (uniformSubdividedStar k 2).IsDominatingSet
          (P : Set (Option (Σ _ : Fin k, Fin 2))) := fun P hP hdom ↦ by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hπ.2 P hP hdom)
    exact uniformSubdividedStar_not_isDominatingSet_singleton hk x (by simpa [hx] using hdom)
  let E : Fin k → Finset (Finset (Option (Σ _ : Fin k, Fin 2))) := fun i ↦
    {π.part (some ⟨i, 0⟩), π.part (some ⟨i, 1⟩)}
  have hE1 : ∀ i, 1 ≤ (E i).card := fun i ↦ Finset.card_pos.mpr
    ⟨_, Finset.mem_insert_self _ _⟩
  have hE2 : ∀ i, (E i).card ≤ 2 := fun i ↦ Finset.card_le_two
  have hsub_erase : π.parts.erase (π.part none) ⊆ Finset.univ.biUnion E := by
    intro P hP
    have hP0 : P ≠ π.part none := (Finset.mem_erase.mp hP).1
    have hPp : P ∈ π.parts := Finset.erase_subset _ _ hP
    obtain ⟨x, hxP⟩ := π.nonempty_of_mem_parts hPp
    rcases x with _ | ⟨i, j⟩
    · exact absurd (π.part_eq_of_mem hPp hxP).symm hP0
    · rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [← π.part_eq_of_mem hPp hxP]
      fin_cases j
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hge_biU : k + 2 ≤ (Finset.univ.biUnion E).card := by
    have hc := Finset.card_erase_add_one (π.part_mem.mpr (Finset.mem_univ none))
    exact (by omega : k + 2 ≤ (π.parts.erase (π.part none)).card).trans
      (Finset.card_le_card hsub_erase)
  have hex_disj : ∃ i j : Fin k, (E i).card = 2 ∧ (E j).card = 2 ∧ Disjoint (E i) (E j) := by
    by_contra hnone; push Not at hnone
    have hle := card_biUnion_pair_le_add_one E hE1 hE2 hnone; omega
  obtain ⟨i, j, hi2, hj2, hdisj⟩ := hex_disj
  have h4card : (E i ∪ E j).card = 4 := by rw [Finset.card_union_of_disjoint hdisj, hi2, hj2]
  obtain ⟨P₅, hP₅p, hP₅not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : (E i ∪ E j).card < π.parts.card)
  obtain ⟨Q, hQp, hcoal⟩ := hπ.1 P₅ hP₅p (hnondom P₅ hP₅p)
  have hhit : ∀ t : Fin k, E t ⊆ E i ∪ E j → ∃ R ∈ E t, R = Q := fun t ht ↦ by
    let lt : Option (Σ _ : Fin k, Fin 2) := some ⟨t, 1⟩
    have hlt_not : lt ∉ P₅ := fun h ↦ hP₅not (ht (by
      rw [← π.part_eq_of_mem hP₅p h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    by_cases hltQ : lt ∈ Q
    · exact ⟨π.part lt, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        π.part_eq_of_mem hQp hltQ⟩
    · obtain ⟨w, hw, hadj⟩ := hcoal.isDominatingSet_union lt (by simp [hlt_not, hltQ])
      have hw_eq := uniformSubdividedStar_leaf_adj_eq hadj
      rw [hw_eq] at hw
      rcases hw with hmP | hmQ
      · exact absurd (ht (by
          rw [← π.part_eq_of_mem hP₅p hmP]; exact Finset.mem_insert_self _ _)) hP₅not
      · exact ⟨π.part (some ⟨t, 0⟩), Finset.mem_insert_self _ _,
          π.part_eq_of_mem hQp hmQ⟩
  obtain ⟨R₁, hR₁, rfl⟩ := hhit i Finset.subset_union_left
  obtain ⟨R₂, hR₂, hEq⟩ := hhit j Finset.subset_union_right
  exact (Finset.disjoint_left.mp hdisj hR₁) (hEq ▸ hR₂)

private lemma le_coalitionNumber_uniformSubdividedStar {k : ℕ} (hk : 3 ≤ k) :
    k + 2 ≤ (uniformSubdividedStar k 2).coalitionNumber := by
  classical
  let L : Finset (Option (Σ _ : Fin k, Fin 2)) :=
    Finset.univ.image fun i : Fin k ↦ some ⟨i, 1⟩
  let midOrCenter : Option (Fin k) → Option (Σ _ : Fin k, Fin 2) :=
    Option.map fun i ↦ ⟨i, 0⟩
  let S : Option (Fin k) → Finset (Option (Σ _ : Fin k, Fin 2)) := fun o ↦ {midOrCenter o}
  let parts : Finset (Finset (Option (Σ _ : Fin k, Fin 2))) := insert L (Finset.univ.image S)
  have hL_iff : ∀ x : Option (Σ _ : Fin k, Fin 2), x ∈ L ↔ ∃ i : Fin k, x = some ⟨i, 1⟩ :=
    fun x ↦ by simp [L, eq_comm]
  have hmid_inj : Function.Injective midOrCenter := by
    intro a b h
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · cases h
    · cases h
    · exact congrArg some (congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.1) (Option.some.inj h))
  have hS_inj : Function.Injective S := fun a b h ↦ by
    have hm : midOrCenter a ∈ S a := Finset.mem_singleton_self _
    rw [h] at hm
    exact hmid_inj (Finset.mem_singleton.mp hm)
  have hL_not : L ∉ Finset.univ.image S := fun h ↦ by
    rw [Finset.mem_image] at h
    rcases h with ⟨o, _, ho⟩
    have hl : (some ⟨⟨0, by omega⟩, 1⟩ : Option (Σ _ : Fin k, Fin 2)) ∈ L :=
      (hL_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩
    rw [← ho] at hl
    rcases o with _ | i
    · cases Finset.mem_singleton.mp hl
    · have h10 := congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.2.val)
        (Option.some.inj (Finset.mem_singleton.mp hl))
      dsimp only at h10; omega
  let π : Finpartition (Finset.univ : Finset (Option (Σ _ : Fin k, Fin 2))) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _) (fun x _ ↦ by
      rcases x with _ | ⟨i, j⟩
      · refine ⟨S none, ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨none, Finset.mem_univ _, rfl⟩), Finset.mem_singleton_self _⟩, fun P ⟨hP, hxP⟩ ↦ ?_⟩
        simp only [parts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hP
        rcases hP with rfl | ⟨o, rfl⟩
        · obtain ⟨i, hi⟩ := (hL_iff _).mp hxP; cases hi
        · rcases o with _ | i
          · rfl
          · cases Finset.mem_singleton.mp hxP
      · fin_cases j
        · refine ⟨S (some i), ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨some i, Finset.mem_univ _, rfl⟩), Finset.mem_singleton_self _⟩, fun P ⟨hP, hxP⟩ ↦ ?_⟩
          simp only [parts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hP
          rcases hP with rfl | ⟨o, rfl⟩
          · obtain ⟨j, hj⟩ := (hL_iff _).mp hxP
            have h01 := congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.2.val) (Option.some.inj hj)
            dsimp only at h01; omega
          · rcases o with _ | j
            · cases Finset.mem_singleton.mp hxP
            · have hij : i = j :=
                congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.1)
                  (Option.some.inj (Finset.mem_singleton.mp hxP))
              subst hij; rfl
        · refine ⟨L, ⟨Finset.mem_insert_self _ _, (hL_iff _).mpr ⟨i, rfl⟩⟩,
            fun P ⟨hP, hxP⟩ ↦ ?_⟩
          simp only [parts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hP
          rcases hP with rfl | ⟨o, rfl⟩
          · rfl
          · rcases o with _ | j
            · cases Finset.mem_singleton.mp hxP
            · have h10 := congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.2.val)
                (Option.some.inj (Finset.mem_singleton.mp hxP))
              dsimp only at h10; omega)
      (by
        intro h; rw [Finset.mem_insert, Finset.mem_image] at h
        rcases h with h | ⟨o, _, ho⟩
        · have hl : (some ⟨⟨0, by omega⟩, 1⟩ : Option (Σ _ : Fin k, Fin 2)) ∈ L :=
            (hL_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩
          exact Finset.notMem_empty _ (h ▸ hl)
        · exact Finset.singleton_ne_empty _ ho)
  have hcard : π.parts.card = k + 2 := by
    change parts.card = k + 2; dsimp only [parts]
    rw [Finset.card_insert_of_notMem hL_not, Finset.card_image_of_injective _ hS_inj,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hnL : ¬ (uniformSubdividedStar k 2).IsDominatingSet
      (L : Set (Option (Σ _ : Fin k, Fin 2))) := fun hdom ↦ by
    have h0not : (none : Option (Σ _ : Fin k, Fin 2)) ∉ (L : Set _) := fun h ↦ by
      obtain ⟨i, hi⟩ := (hL_iff _).mp h; cases hi
    obtain ⟨w, hw, hadj⟩ := hdom none h0not
    obtain ⟨i, rfl⟩ := (hL_iff w).mp hw
    rw [uniformSubdividedStar_def, subdividedStar_adj_none_some] at hadj
    dsimp only at hadj; omega
  have hnS : ∀ o : Option (Fin k),
      ¬ (uniformSubdividedStar k 2).IsDominatingSet
        (S o : Set (Option (Σ _ : Fin k, Fin 2))) := fun o hdom ↦
    uniformSubdividedStar_not_isDominatingSet_singleton hk (midOrCenter o)
      (by simpa [S] using hdom)
  have hdisj_SL : ∀ o : Option (Fin k),
      Disjoint (S o : Set (Option (Σ _ : Fin k, Fin 2)))
        (L : Set (Option (Σ _ : Fin k, Fin 2))) := fun o ↦
    Set.disjoint_left.mpr fun x hxS hxL ↦ by
      obtain ⟨i, rfl⟩ := (hL_iff x).mp hxL
      rw [Finset.mem_coe, Finset.mem_singleton] at hxS
      rcases o with _ | j
      · cases hxS
      · have h10 := congrArg (fun p : Σ _ : Fin k, Fin 2 ↦ p.2.val) (Option.some.inj hxS)
        simp only [Fin.val_one, Fin.val_zero] at h10; omega
  have hS0_L : (uniformSubdividedStar k 2).IsCoalition
      (S none : Set (Option (Σ _ : Fin k, Fin 2)))
      (L : Set (Option (Σ _ : Fin k, Fin 2))) := by
    refine ⟨hdisj_SL none, hnS none, hnL, fun u hu ↦ ?_⟩
    have huL : u ∉ L := fun h ↦ hu (Or.inr h)
    have huS : u ∉ S none := fun h ↦ hu (Or.inl h)
    rcases u with _ | ⟨i, j⟩
    · exact absurd (Finset.mem_singleton_self _) huS
    · fin_cases j
      · exact ⟨none, Or.inl (Finset.mem_singleton_self _),
          (uniformSubdividedStar_adj_center k i).symm⟩
      · exact absurd ((hL_iff _).mpr ⟨i, rfl⟩) huL
  have hSi_L : ∀ o : Option (Fin k),
      (uniformSubdividedStar k 2).IsCoalition
        (S o : Set (Option (Σ _ : Fin k, Fin 2)))
        (L : Set (Option (Σ _ : Fin k, Fin 2))) := fun o ↦ by
    rcases o with _ | i
    · exact hS0_L
    · refine ⟨hdisj_SL (some i), hnS (some i), hnL, fun u hu ↦ ?_⟩
      have huL : u ∉ L := fun h ↦ hu (Or.inr h)
      rcases u with _ | ⟨ju, j⟩
      · exact ⟨some ⟨i, 0⟩, Or.inl (Finset.mem_singleton_self _),
          uniformSubdividedStar_adj_center k i⟩
      · fin_cases j
        · exact ⟨some ⟨ju, 1⟩, Or.inr ((hL_iff _).mpr ⟨ju, rfl⟩),
            uniformSubdividedStar_adj_leaf k ju⟩
        · exact absurd ((hL_iff _).mpr ⟨ju, rfl⟩) huL
  have hcp : (uniformSubdividedStar k 2).IsCoalitionPartition π := by
    refine ⟨fun A hA _ ↦ ?_, fun A hA hdom ↦ ?_⟩
    · change A ∈ parts at hA; rw [Finset.mem_insert, Finset.mem_image] at hA
      rcases hA with rfl | ⟨o, _, rfl⟩
      · exact ⟨S none, by simp [π, parts], hS0_L.symm⟩
      · exact ⟨L, by simp [π, parts], hSi_L o⟩
    · change A ∈ parts at hA; rw [Finset.mem_insert, Finset.mem_image] at hA
      rcases hA with rfl | ⟨o, _, rfl⟩
      · exact absurd hdom hnL
      · exact absurd hdom (hnS o)
  exact hcard ▸ card_le_coalitionNumber_of_isCoalitionPartition hcp

/-- When `3 ≤ k`, the coalition number of `uniformSubdividedStar k 2` equals `k + 2`. -/
theorem coalitionNumber_uniformSubdividedStar {k : ℕ} (hk : 3 ≤ k) :
    (uniformSubdividedStar k 2).coalitionNumber = k + 2 :=
  le_antisymm (coalitionNumber_uniformSubdividedStar_le hk)
    (le_coalitionNumber_uniformSubdividedStar hk)

/-- When `3 ≤ k`, the restrained coalition number of `uniformSubdividedStar k 2` equals `2`. -/
theorem restrainedCoalitionNumber_uniformSubdividedStar {k : ℕ} (hk : 3 ≤ k) :
    (uniformSubdividedStar k 2).restrainedCoalitionNumber = 2 := by
  classical
  refine le_antisymm ?_
    ((uniformSubdividedStar k 2).two_le_restrainedCoalitionNumber_of_two_le_card (by simp; omega))
  obtain ⟨π, hπ, hcard⟩ :=
    (uniformSubdividedStar k 2).exists_isRDPartition_card_eq_restrainedCoalitionNumber
  rw [← hcard]; by_contra hlt
  have h3 : 3 ≤ π.parts.card := by omega
  have hT : (uniformSubdividedStar k 2).IsTree := isTree_subdividedStar k (fun _ ↦ 2)
  obtain ⟨P_w, ⟨hPw, hPw_deg⟩, _⟩ := exists_part_forall_degree_eq_one_mem_of_isTree hT hπ h3
  have hleaves : ∀ i : Fin k, (some ⟨i, 1⟩ : Option (Σ _ : Fin k, Fin 2)) ∈ P_w := fun i ↦
    hPw_deg _ (uniformSubdividedStar_leaf_degree k i)
  have hnrd : ∀ X ∈ π.parts,
      ¬ (uniformSubdividedStar k 2).IsRestrainedDominatingSet
          (X : Set (Option (Σ _ : Fin k, Fin 2))) :=
    fun X hX hrd ↦ by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hπ.2 X hX hrd)
      exact uniformSubdividedStar_not_isDominatingSet_singleton hk x (by simpa [hx] using hrd.1)
  have hcoal_all : ∀ Q ∈ π.parts.erase P_w,
      (uniformSubdividedStar k 2).IsRDCoalition
        (P_w : Set (Option (Σ _ : Fin k, Fin 2))) (Q : Set _) := fun Q hQ ↦ by
    have hQp := Finset.erase_subset _ _ hQ
    obtain ⟨R, hRp, hcoal⟩ := hπ.1 Q hQp (hnrd Q hQp)
    have hl0 := (uniformSubdividedStar k 2).mem_of_degree_eq_one_of_isRestrainedDominatingSet
      (uniformSubdividedStar_leaf_degree k ⟨0, by omega⟩) hcoal.isRestrainedDominatingSet_union
    have hl0_notQ : (some ⟨⟨0, by omega⟩, 1⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ Q :=
      fun h ↦ (Finset.mem_erase.mp hQ).1 (π.eq_of_mem_parts hQp hPw h (hleaves ⟨0, by omega⟩))
    have hRPw : R = P_w := π.eq_of_mem_parts hRp hPw
      (hl0.resolve_left hl0_notQ) (hleaves ⟨0, by omega⟩)
    exact (hRPw ▸ hcoal).symm
  have h2_er : 2 ≤ (π.parts.erase P_w).card := by
    have := Finset.card_erase_add_one hPw; omega
  have hnot_RD_pair : ∀ (Q : Finset (Option (Σ _ : Fin k, Fin 2))) (i : Fin k),
      (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ P_w →
      (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ Q →
      (none : Option (Σ _ : Fin k, Fin 2)) ∈ P_w ∪ Q →
      Q ∈ π.parts.erase P_w → False := fun Q i hmPw hmQ h0in hQ ↦ by
    obtain ⟨w, hw, hadj⟩ := (hcoal_all Q hQ).isRestrainedDominatingSet_union.2
      (some ⟨i, 0⟩) (by simp [hmPw, hmQ])
    rcases uniformSubdividedStar_mid_adj_eq hadj with rfl | rfl
    · exact hw (by simpa using h0in)
    · exact hw (Or.inl (hleaves i))
  have hmid_of_not_zero : ∀ {Q : Finset (Option (Σ _ : Fin k, Fin 2))},
      Q ∈ π.parts.erase P_w → (none : Option (Σ _ : Fin k, Fin 2)) ∉ Q →
      ∃ i : Fin k, (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∈ Q := fun {Q} hQ h0Q ↦ by
    have hQp := Finset.erase_subset _ _ hQ
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hQp
    have hxPw : x ∉ P_w := fun h ↦ (Finset.mem_erase.mp hQ).1 (π.eq_of_mem_parts hQp hPw hx h)
    rcases x with _ | ⟨i, j⟩
    · exact absurd hx h0Q
    · fin_cases j
      · exact ⟨i, hx⟩
      · exact absurd (hleaves i) hxPw
  by_cases h0Pw : (none : Option (Σ _ : Fin k, Fin 2)) ∈ P_w
  · obtain ⟨Q₁, hQ₁, Q₂, hQ₂, h12⟩ := Finset.one_lt_card.mp h2_er
    have h0Q₁ : (none : Option (Σ _ : Fin k, Fin 2)) ∉ Q₁ := fun h ↦
      (Finset.mem_erase.mp hQ₁).1 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁) hPw h h0Pw)
    obtain ⟨i, hiQ₁⟩ := hmid_of_not_zero hQ₁ h0Q₁
    have hiPw : (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ P_w := fun h ↦
      (Finset.mem_erase.mp hQ₁).1 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁) hPw hiQ₁ h)
    have hiQ₂ : (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ Q₂ := fun h ↦
      h12 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁) (Finset.erase_subset _ _ hQ₂) hiQ₁ h)
    exact hnot_RD_pair Q₂ i hiPw hiQ₂ (Finset.mem_union_left _ h0Pw) hQ₂
  · let Q₀ := π.part none
    have hQ₀p : Q₀ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ _)
    have h0Q₀ : (none : Option (Σ _ : Fin k, Fin 2)) ∈ Q₀ := π.mem_part (Finset.mem_univ _)
    have hQ₀er : Q₀ ∈ π.parts.erase P_w :=
      Finset.mem_erase.mpr ⟨fun h ↦ h0Pw (h ▸ h0Q₀), hQ₀p⟩
    obtain ⟨Q₁, hQ₁⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_add_one hQ₀er; omega : 0 < ((π.parts.erase P_w).erase Q₀).card)
    have hQ₁er := Finset.erase_subset _ _ hQ₁
    have h0Q₁ : (none : Option (Σ _ : Fin k, Fin 2)) ∉ Q₁ := fun h ↦
      (Finset.mem_erase.mp hQ₁).1 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁er) hQ₀p h h0Q₀)
    obtain ⟨i, hiQ₁⟩ := hmid_of_not_zero hQ₁er h0Q₁
    have hiPw : (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ P_w := fun h ↦
      (Finset.mem_erase.mp hQ₁er).1 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁er) hPw hiQ₁ h)
    have hiQ₀ : (some ⟨i, 0⟩ : Option (Σ _ : Fin k, Fin 2)) ∉ Q₀ := fun h ↦
      (Finset.mem_erase.mp hQ₁).1 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁er) hQ₀p hiQ₁ h)
    exact hnot_RD_pair Q₀ i hiPw hiQ₀ (Finset.mem_union_right _ h0Q₀) hQ₀er

/-- For every `k : ℕ`, there exists a finite tree `T` on at least `2` vertices satisfying
$RC(T) \le C(T)$ and $C(T) - RC(T) = k$. -/
theorem exists_isTree_coalitionNumber_sub_restrainedCoalitionNumber_eq (k : ℕ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      2 ≤ n ∧ T.IsTree ∧ T.restrainedCoalitionNumber ≤ T.coalitionNumber ∧
        T.coalitionNumber - T.restrainedCoalitionNumber = k := by
  rcases k with _ | _ | _ | k
  · refine ⟨2, pathGraph 2, le_rfl, isTree_pathGraph.mpr (by decide), ?_, ?_⟩ <;>
      rw [coalitionNumber_pathGraph_two,
        restrainedCoalitionNumber_pathGraph_of_le_five le_rfl (by omega)]
  · refine ⟨3, pathGraph 3, by omega, isTree_pathGraph.mpr (by decide), ?_, ?_⟩
    · rw [pathGraph_three_coalitionNumber,
        restrainedCoalitionNumber_pathGraph_of_le_five (by omega) (by omega)]
      omega
    · rw [pathGraph_three_coalitionNumber,
        restrainedCoalitionNumber_pathGraph_of_le_five (by omega) (by omega)]
  · refine ⟨6, pathGraph 6, by omega, isTree_pathGraph.mpr (by decide), ?_, ?_⟩
    · rw [coalitionNumber_pathGraph_six, restrainedCoalitionNumber_pathGraph_of_six_le le_rfl]
      omega
    · rw [coalitionNumber_pathGraph_six, restrainedCoalitionNumber_pathGraph_of_six_le le_rfl]
  · let eV : Option (Σ _ : Fin (k + 3), Fin 2) ≃ Fin (2 * (k + 3) + 1) :=
      Fintype.equivFinOfCardEq (by simp; omega)
    let T : SimpleGraph (Fin (2 * (k + 3) + 1)) :=
      (uniformSubdividedStar (k + 3) 2).comap eV.symm
    let e : T ≃g uniformSubdividedStar (k + 3) 2 :=
      SimpleGraph.Iso.comap eV.symm (uniformSubdividedStar (k + 3) 2)
    refine ⟨2 * (k + 3) + 1, T, by omega,
      e.isTree_iff.mpr (isTree_subdividedStar (k + 3) (fun _ ↦ 2)), ?_, ?_⟩ <;>
      · rw [e.coalitionNumber_eq, e.restrainedCoalitionNumber_eq,
          coalitionNumber_uniformSubdividedStar (by omega),
          restrainedCoalitionNumber_uniformSubdividedStar (by omega)]
        omega

end SubdividedStars

end Papers.arxiv_2512_11440
