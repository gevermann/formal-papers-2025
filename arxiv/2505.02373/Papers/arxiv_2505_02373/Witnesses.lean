module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02373.ATCMultiGuards
public import Papers.arxiv_2505_02373.ATCTwoGuards
public import Papers.arxiv_2505_02373.BATCAltitude

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs an explicit 9-vertex, three-valley polygonal terrain
`threeValleyTerrain` with vertices
$(0, 4), (1, 0), (2, 4), (3, 4), (4, 0), (5, 4), (6, 4), (7, 0), (8, 4)$,
whose three valleys are separated by flat height-4 plateaus so that on $L(4)$ the visibility
intervals of $(1, 0)$, $(4, 0)$, and $(7, 0)$ are pairwise disjoint (`(-∞, 2]`, `[3, 5]`,
`[6, ∞)`). It proves unconditional non-degenerate joint-hypothesis witnesses for all headline
definitions and theorems across both Altitude Terrain Cover (Sections 2–3) and Bijective Altitude
Terrain Cover (Section 4):

- `threeValleyTerrain_not_atcFeasible_two`: two guards on $L(y(T))$ cannot cover the terrain,
  yielding strictly elevated optimal altitudes $h^* > y(T)$ for $k = 2$ in both ATC and BATC.
- `witness_atc_two_guards`, `witness_atc_multi_guards`, `witness_batc_guards_and_altitude`:
  unconditional non-degenerate witnesses for `IsOptimalATC`, `ValidMultiInterval`,
  `IsOptimalBATCGuards`, `IsOptimalBATCAltitude`, `BATCPartition.IsVertexPartition`, and
  `ValidBATCStage`.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-- Concrete 9-vertex three-valley terrain separated by height-4 plateaus:
`(0, 4), (1, 0), (2, 4), (3, 4), (4, 0), (5, 4), (6, 4), (7, 0), (8, 4)`. -/
def threeValleyTerrain : Terrain where
  n := 9
  hn := by omega
  verts := ![(0, 4), (1, 0), (2, 4), (3, 4), (4, 0), (5, 4), (6, 4), (7, 0), (8, 4)]
  strictMono_x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    all_goals norm_num

private lemma threeValleyTerrain_maxY : threeValleyTerrain.maxY = 4 := by
  have hle : threeValleyTerrain.maxY ≤ 4 := by
    obtain ⟨i, hi⟩ := threeValleyTerrain.exists_vert_y_eq_maxY
    rw [← hi]
    fin_cases i <;> simp [threeValleyTerrain]
  have hge : (4 : ℝ) ≤ threeValleyTerrain.maxY := by
    have := threeValleyTerrain.vert_y_le_maxY ⟨0, by decide⟩
    simpa [threeValleyTerrain] using this
  linarith

private lemma threeValleyTerrain_vis_v1_le {x : ℝ}
    (hvis : threeValleyTerrain.Visible (x, 4) (threeValleyTerrain.verts ⟨1, by decide⟩)) :
    x ≤ 2 := by
  by_contra hgt; push Not at hgt
  have h1 : (threeValleyTerrain.verts ⟨1, by decide⟩).1 < x := by
    change (1 : ℝ) < x; linarith
  have hcrit := (threeValleyTerrain.visible_altitude_iff_right
    (by rw [threeValleyTerrain_maxY]) (threeValleyTerrain.vert_mem_graph ⟨1, by decide⟩) h1).mp hvis
  have h2 := hcrit ⟨2, by decide⟩ (by change (1 : ℝ) < 2; norm_num)
    (by change (2 : ℝ) ≤ x; linarith)
  change ((4 : ℝ) - 0) * (x - 1) ≤ (4 - 0) * (2 - 1) at h2
  linarith

private lemma threeValleyTerrain_vis_v4_ge {x : ℝ}
    (hvis : threeValleyTerrain.Visible (x, 4) (threeValleyTerrain.verts ⟨4, by decide⟩)) :
    3 ≤ x := by
  by_contra hlt; push Not at hlt
  have h4 : x < (threeValleyTerrain.verts ⟨4, by decide⟩).1 := by
    change x < (4 : ℝ); linarith
  have hcrit := (threeValleyTerrain.visible_altitude_iff_left
    (by rw [threeValleyTerrain_maxY]) (threeValleyTerrain.vert_mem_graph ⟨4, by decide⟩) h4).mp hvis
  have h3 := hcrit ⟨3, by decide⟩ (by change x ≤ (3 : ℝ); linarith)
    (by change (3 : ℝ) < 4; norm_num)
  change ((4 : ℝ) - 0) * (4 - x) ≤ (4 - 0) * (4 - 3) at h3
  linarith

private lemma threeValleyTerrain_vis_v4_le {x : ℝ}
    (hvis : threeValleyTerrain.Visible (x, 4) (threeValleyTerrain.verts ⟨4, by decide⟩)) :
    x ≤ 5 := by
  by_contra hgt; push Not at hgt
  have h4 : (threeValleyTerrain.verts ⟨4, by decide⟩).1 < x := by
    change (4 : ℝ) < x; linarith
  have hcrit := (threeValleyTerrain.visible_altitude_iff_right
    (by rw [threeValleyTerrain_maxY]) (threeValleyTerrain.vert_mem_graph ⟨4, by decide⟩) h4).mp hvis
  have h5 := hcrit ⟨5, by decide⟩ (by change (4 : ℝ) < 5; norm_num)
    (by change (5 : ℝ) ≤ x; linarith)
  change ((4 : ℝ) - 0) * (x - 4) ≤ (4 - 0) * (5 - 4) at h5
  linarith

private lemma threeValleyTerrain_vis_v7_ge {x : ℝ}
    (hvis : threeValleyTerrain.Visible (x, 4) (threeValleyTerrain.verts ⟨7, by decide⟩)) :
    6 ≤ x := by
  by_contra hlt; push Not at hlt
  have h7 : x < (threeValleyTerrain.verts ⟨7, by decide⟩).1 := by
    change x < (7 : ℝ); linarith
  have hcrit := (threeValleyTerrain.visible_altitude_iff_left
    (by rw [threeValleyTerrain_maxY]) (threeValleyTerrain.vert_mem_graph ⟨7, by decide⟩) h7).mp hvis
  have h6 := hcrit ⟨6, by decide⟩ (by change x ≤ (6 : ℝ); linarith)
    (by change (6 : ℝ) < 7; norm_num)
  change ((4 : ℝ) - 0) * (7 - x) ≤ (4 - 0) * (7 - 6) at h6
  linarith

/-- On `threeValleyTerrain`, two guards on $L(y(T))$ cannot cover the three separated valleys. -/
theorem threeValleyTerrain_not_atcFeasible_two :
    ¬ threeValleyTerrain.ATCFeasible 2 threeValleyTerrain.maxY := by
  intro hfeas
  obtain ⟨_, G, hcard, hline, hcov⟩ := (threeValleyTerrain.atcFeasible_iff 2 _).mp hfeas
  rw [threeValleyTerrain_maxY] at hline
  rw [threeValleyTerrain.covers_iff] at hcov
  obtain ⟨u1, hu1G, hu1v⟩ := hcov _ (threeValleyTerrain.vert_mem_graph ⟨1, by decide⟩)
  obtain ⟨u4, hu4G, hu4v⟩ := hcov _ (threeValleyTerrain.vert_mem_graph ⟨4, by decide⟩)
  obtain ⟨u7, hu7G, hu7v⟩ := hcov _ (threeValleyTerrain.vert_mem_graph ⟨7, by decide⟩)
  have hu1y : u1.2 = 4 := (Terrain.mem_altitudeLine_iff 4 u1).mp (hline u1 hu1G)
  have hu4y : u4.2 = 4 := (Terrain.mem_altitudeLine_iff 4 u4).mp (hline u4 hu4G)
  have hu7y : u7.2 = 4 := (Terrain.mem_altitudeLine_iff 4 u7).mp (hline u7 hu7G)
  have hu1x : u1.1 ≤ 2 := threeValleyTerrain_vis_v1_le (by simpa [← hu1y] using hu1v)
  have hu4x_ge : 3 ≤ u4.1 := threeValleyTerrain_vis_v4_ge (by simpa [← hu4y] using hu4v)
  have hu4x_le : u4.1 ≤ 5 := threeValleyTerrain_vis_v4_le (by simpa [← hu4y] using hu4v)
  have hu7x : 6 ≤ u7.1 := threeValleyTerrain_vis_v7_ge (by simpa [← hu7y] using hu7v)
  have h14 : u1 ≠ u4 := fun h => by rw [h] at hu1x; linarith
  have h17 : u1 ≠ u7 := fun h => by rw [h] at hu1x; linarith
  have h47 : u4 ≠ u7 := fun h => by rw [h] at hu4x_le; linarith
  have hsub : ({u1, u4, u7} : Finset (ℝ × ℝ)) ⊆ G := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard3 : ({u1, u4, u7} : Finset (ℝ × ℝ)).card = 3 := by
    simp [Finset.card_insert_of_notMem, h14, h17, h47]
  have hle3 : 3 ≤ G.card := hcard3 ▸ Finset.card_le_card hsub
  omega

/-- Unconditional non-degenerate witness for **Theorem 1** (2-guard ATC) and **Lemma 15**
(`ValidMultiInterval`) with strictly elevated optimal altitude `T.maxY < h*`. -/
theorem witness_atc_two_guards :
    ∃ (T : Terrain) (h : ℝ) (G : Finset (ℝ × ℝ)) (I : MultiInterval 1),
      T.n = 9 ∧ T.maxY < h ∧ T.IsOptimalATC 2 h G ∧ T.ValidMultiInterval 2 1 I := by
  have hnot := threeValleyTerrain_not_atcFeasible_two
  have hopt := threeValleyTerrain.solveATCTwoM_spec
  set res := ⟪threeValleyTerrain.solveATCTwoM⟫
  have hgt : threeValleyTerrain.maxY < res.1 := by
    have hge := ((threeValleyTerrain.isOptimalATC_iff 2 res.1 res.2).mp hopt).1
    rcases hge.eq_or_lt with heq | hlt
    · exfalso; apply hnot
      obtain ⟨_, hc, hl, hcv, _⟩ := (threeValleyTerrain.isOptimalATC_iff 2 res.1 res.2).mp hopt
      rw [← heq] at hl
      exact (threeValleyTerrain.atcFeasible_iff 2 _).mpr ⟨le_rfl, res.2, hc, hl, hcv⟩
    · exact hlt
  have hI := threeValleyTerrain.computeI1M_spec (k := 2) (by omega) hnot
  exact ⟨threeValleyTerrain, res.1, res.2, ⟪threeValleyTerrain.computeI1M 2⟫, rfl, hgt, hopt, hI⟩

/-- Unconditional non-degenerate witness for **Theorem 2** (even $k = 4$) and **Theorem 3**
(odd $k = 3$) on `threeValleyTerrain`. -/
theorem witness_atc_multi_guards :
    ∃ (T : Terrain) (h4 : ℝ) (G4 : Finset (ℝ × ℝ)) (h3 : ℝ) (G3 : Finset (ℝ × ℝ)),
      T.n = 9 ∧ T.IsOptimalATC 4 h4 G4 ∧ T.IsOptimalATC 3 h3 G3 :=
  ⟨threeValleyTerrain, ⟪threeValleyTerrain.solveATCEvenM 4⟫.1,
    ⟪threeValleyTerrain.solveATCEvenM 4⟫.2,
    ⟪threeValleyTerrain.solveATCOddM 3⟫.1,
    ⟪threeValleyTerrain.solveATCOddM 3⟫.2,
    rfl, threeValleyTerrain.solveATCEvenM_spec (k := 4) (by omega) (by decide),
    threeValleyTerrain.solveATCOddM_spec (k := 3) (by omega) (by decide)⟩

/-- Unconditional non-degenerate witness for **Theorem 4** (guard-minimal BATC with `k ≥ 3`
guards at $L(y(T))$), **Lemma 21** (`ValidBATCStage 2`), and **Theorem 5** (altitude-minimal
2-guard BATC with strictly elevated $h^* > y(T)$). -/
theorem witness_batc_guards_and_altitude :
    ∃ (T : Terrain) (k : ℕ) (Pg : T.BATCPartition k T.maxY)
      (h : ℝ) (Pa : T.BATCPartition 2 h) (segs : List BATCInterval),
      T.n = 9 ∧ 3 ≤ k ∧ T.IsOptimalBATCGuards T.maxY k Pg ∧ Pg.IsVertexPartition ∧
      T.maxY < h ∧ T.IsOptimalBATCAltitude 2 h Pa ∧ Pa.IsVertexPartition ∧
      T.ValidBATCStage 2 segs := by
  have hnot_atc := threeValleyTerrain_not_atcFeasible_two
  have hnot_batc : ¬ threeValleyTerrain.BATCFeasible 2 threeValleyTerrain.maxY := by
    intro hbf
    obtain ⟨hh, ⟨P⟩⟩ := (threeValleyTerrain.batcFeasible_iff 2 _).mp hbf
    apply hnot_atc
    rw [threeValleyTerrain.atcFeasible_iff]
    refine ⟨hh, Finset.univ.image P.guards, ?_, ?_, ?_⟩
    · calc (Finset.univ.image P.guards).card ≤ (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_image_le
        _ = 2 := by simp
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact P.guards_on_line i
    · rw [threeValleyTerrain.covers_iff]
      intro p hp
      have hp' := (threeValleyTerrain.mem_graph_iff p).mp hp
      rcases le_or_gt p.1 (P.splits 1) with hle | hgt
      · refine ⟨P.guards 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (threeValleyTerrain.fullyVisible_iff _ _).mp (P.guards_cover 0) p ?_⟩
        rw [threeValleyTerrain.mem_subchain_iff]
        exact ⟨hp, by simpa [P.splits_zero] using hp'.1, hle⟩
      · refine ⟨P.guards 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (threeValleyTerrain.fullyVisible_iff _ _).mp (P.guards_cover 1) p ?_⟩
        rw [threeValleyTerrain.mem_subchain_iff]
        have h2 : P.splits 2 = threeValleyTerrain.xMax := P.splits_last
        exact ⟨hp, hgt.le, h2 ▸ hp'.2.1⟩
  obtain ⟨Pg, hoptg, hvpg, _, _⟩ := threeValleyTerrain.solveBATCGuardsM_spec le_rfl
  have hk3 : 3 ≤ ⟪threeValleyTerrain.solveBATCGuardsM threeValleyTerrain.maxY⟫.length := by
    by_contra hlt; push Not at hlt
    have hk_le : ⟪threeValleyTerrain.solveBATCGuardsM threeValleyTerrain.maxY⟫.length ≤ 2 := by
      omega
    have hfeas_k : threeValleyTerrain.BATCFeasible
        ⟪threeValleyTerrain.solveBATCGuardsM threeValleyTerrain.maxY⟫.length
        threeValleyTerrain.maxY :=
      (threeValleyTerrain.batcFeasible_iff _ _).mpr ⟨le_rfl, ⟨Pg⟩⟩
    have hreach_k := (threeValleyTerrain.batcFeasible_iff_batcGreedyReach_eq _ le_rfl).mp hfeas_k
    have hmono := threeValleyTerrain.batcGreedyReach_mono_k hk_le threeValleyTerrain.maxY
    have hlt_n := (threeValleyTerrain.batcGreedyReach 2 threeValleyTerrain.maxY).isLt
    change (threeValleyTerrain.batcGreedyReach _ threeValleyTerrain.maxY).val ≤
      (threeValleyTerrain.batcGreedyReach 2 threeValleyTerrain.maxY).val at hmono
    have hfeas2 : threeValleyTerrain.BATCFeasible 2 threeValleyTerrain.maxY :=
      (threeValleyTerrain.batcFeasible_iff_batcGreedyReach_eq 2 le_rfl).mpr (by omega)
    exact hnot_batc hfeas2
  obtain ⟨_, Pa, hopta, hvpa, _, _⟩ :=
    threeValleyTerrain.solveBATCAltitudeM_spec (k := 2) (by omega)
  have hh_gt :
      threeValleyTerrain.maxY < ⟪threeValleyTerrain.solveBATCAltitudeM 2 (by omega)⟫.1 := by
    have hge := ((threeValleyTerrain.isOptimalBATCAltitude_iff 2 _ Pa).mp hopta).1
    rcases hge.eq_or_lt with heq | hlt
    · exfalso; apply hnot_batc
      exact (threeValleyTerrain.batcFeasible_iff 2 _).mpr ⟨le_rfl, ⟨heq ▸ Pa⟩⟩
    · exact hlt
  have hst1 := threeValleyTerrain.computeBATCStage1M_spec
  have hst2 := threeValleyTerrain.computeBATCNextIntervalsM_spec hst1
  exact ⟨threeValleyTerrain, _, Pg, _, Pa,
    ⟪threeValleyTerrain.computeBATCNextIntervalsM ⟪threeValleyTerrain.computeBATCStage1M⟫⟫,
    rfl, hk3, hoptg, hvpg, hh_gt, hopta, hvpa, hst2⟩

end Papers.arxiv_2505_02373
