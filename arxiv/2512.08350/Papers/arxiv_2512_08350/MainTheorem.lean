module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "A tight example for
   approximation ratio 5 for covering small cuts by the primal-dual method", arXiv:2512.08350,
   https://arxiv.org/abs/2512.08350. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08350.BaseGadget
public import Papers.arxiv_2512_08350.GluedInstance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Tight Approximation Ratio 5 for Small Cuts Cover (`t:main`)

This module proves Theorem 1 (`\label{t:main}`, `main.tex:118–124`) and its accompanying
remarks from Section 2 (`main.tex:295–307, 493–514`) of Zeev Nutov, *"A tight example for
approximation ratio 5 for covering small cuts by the primal-dual method"* (`arXiv:2512.08350`).

## Main definitions

- `Papers.arxiv_2512_08350.gluedDual`: the dual solution `y_S = 1` on every core
  `S ∈ 𝒞 = {{r}, {t_1}, ..., {t_p}, C}` and `0` elsewhere (`main.tex:498`).
- `Papers.arxiv_2512_08350.perturbedLinkCost`: the `ε`-perturbed link costs assigning
  `2 + ε` to `rz` and `1 + ε` to each `t_i b` (`main.tex:501–502`).

## Main results

- `Papers.arxiv_2512_08350.optCost_glued`: `opt = p + 2` via LP weak duality and `L_blue`.
- `Papers.arxiv_2512_08350.glued_wgmvRun_red`: the WGMV primal-dual algorithm executes in
  one Phase 1 iteration (raising all `p + 2` core duals to `1`) and deletes all blue links in
  Phase 2, outputting `L_red` of cost `5p`.
- `Papers.arxiv_2512_08350.main_theorem` (`\label{t:main}`, `main.tex:118–124`):
  for any `q ≥ 1`, `p ≥ 2`, `k ≥ 2pq + 1`, there exists a `(4p + 3)`-node **Small Cuts Cover**
  instance on which the WGMV algorithm outputs a solution of cost `(5p / (p + 2)) * opt`.
- `Papers.arxiv_2512_08350.perturbed_wgmvRun_unique` (`main.tex:501–502`): with `ε > 0`
  added to blue link costs, no blue link is selected in Phase 1 and every WGMV execution
  deterministically outputs `L_red`.
- `Papers.arxiv_2512_08350.ratio_arbitrarily_close_to_five` (`main.tex:79–80, 114–116`):
  for every `δ > 0`, there exists an instance where every WGMV execution achieves ratio `> 5 - δ`.
- `Papers.arxiv_2512_08350.max_p_gap_odd`, `Papers.arxiv_2512_08350.max_p_gap_even`
  (`main.tex:509–513`): the maximum-`p` gaps `5(1 - 4/(k + 3))` (odd `k ≥ 5`) and
  `5(1 - 4/(k + 2))` (even `k ≥ 6`).
-/

public section

namespace Papers.arxiv_2512_08350

open Finset Cslib.Multigraph Cslib.WeightedCut

/-- The dual solution `y_S = 1` for every core `S ∈ 𝒞 = {{r}, {t_1}, ..., {t_p}, C}` and
`0` elsewhere (`main.tex:498`). -/
def gluedDual (p : ℕ) : Finset (GluedVertex p) → ℝ :=
  raiseDual (gluedCoreSet p) 1 (fun _ ↦ 0)

/-- Exact identification of which cores in `𝒞` are crossed by each link `e : GluedLink p`. -/
theorem card_gluedCoreSet_crossing (p : ℕ) (e : GluedLink p) :
    (((gluedCoreSet p).filter fun S ↦ e ∈ edgeCut (gluedLinkEnds p) S).card : ℝ) =
      gluedLinkCost p e := by
  have hr_ne_C : ({.r} : Finset (GluedVertex p)) ≠ gluedC p := by
    intro h
    have : (GluedVertex.z : GluedVertex p) ∈ ({.r} : Finset (GluedVertex p)) :=
      h ▸ mem_gluedC.mpr (Or.inl rfl)
    simp at this
  have hC_ne_t : ∀ i : Fin p, gluedC p ≠ {.t i} := by
    intro i h
    have : (GluedVertex.z : GluedVertex p) ∈ ({.t i} : Finset (GluedVertex p)) :=
      h ▸ mem_gluedC.mpr (Or.inl rfl)
    simp at this
  cases e with
  | tx i =>
    have hfilt : (gluedCoreSet p).filter (fun S ↦
        GluedLink.tx i ∈ edgeCut (gluedLinkEnds p) S) = {gluedC p, {.t i}} := by
      ext S
      simp only [mem_filter, mem_gluedCoreSet, mem_insert, mem_singleton,
        mem_edgeCut, gluedLinkEnds_tx, exists_crosses_mk_iff]
      constructor
      · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hcross⟩
        · simp at hcross
        · exact Or.inl rfl
        · by_cases hji : j = i
          · subst hji; exact Or.inr rfl
          · exfalso; have hij : i = j := by simpa using hcross
            exact hji hij.symm
      · rintro (rfl | rfl)
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          have ht : GluedVertex.t i ∉ gluedC p := by simp [mem_gluedC]
          have hx : GluedVertex.x i ∈ gluedC p := mem_gluedC.mpr (Or.inr ⟨i, Or.inl rfl⟩)
          simp [ht, hx]
        · exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), by simp⟩
    rw [hfilt, card_pair (hC_ne_t i), gluedLinkCost_tx]
    norm_num
  | ay i =>
    have hfilt : (gluedCoreSet p).filter (fun S ↦
        GluedLink.ay i ∈ edgeCut (gluedLinkEnds p) S) = {gluedC p} := by
      ext S
      simp only [mem_filter, mem_gluedCoreSet, mem_singleton,
        mem_edgeCut, gluedLinkEnds_ay, exists_crosses_mk_iff]
      constructor
      · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hcross⟩
        · simp at hcross
        · rfl
        · simp at hcross
      · rintro rfl
        refine ⟨Or.inr (Or.inl rfl), ?_⟩
        have ha : GluedVertex.a i ∉ gluedC p := by simp [mem_gluedC]
        have hy : GluedVertex.y i ∈ gluedC p := mem_gluedC.mpr (Or.inr ⟨i, Or.inr rfl⟩)
        simp [ha, hy]
    rw [hfilt, card_singleton, gluedLinkCost_ay]
    norm_num
  | yr i =>
    have hfilt : (gluedCoreSet p).filter (fun S ↦
        GluedLink.yr i ∈ edgeCut (gluedLinkEnds p) S) = {{.r}, gluedC p} := by
      ext S
      simp only [mem_filter, mem_gluedCoreSet, mem_insert, mem_singleton,
        mem_edgeCut, gluedLinkEnds_yr, exists_crosses_mk_iff]
      constructor
      · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hcross⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at hcross
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          have hr : (GluedVertex.r : GluedVertex p) ∉ gluedC p := by simp [mem_gluedC]
          have hy : GluedVertex.y i ∈ gluedC p := mem_gluedC.mpr (Or.inr ⟨i, Or.inr rfl⟩)
          simp [hr, hy]
    rw [hfilt, card_pair hr_ne_C, gluedLinkCost_yr]
    norm_num
  | tb i =>
    have hfilt : (gluedCoreSet p).filter (fun S ↦
        GluedLink.tb i ∈ edgeCut (gluedLinkEnds p) S) = {{.t i}} := by
      ext S
      simp only [mem_filter, mem_gluedCoreSet, mem_singleton,
        mem_edgeCut, gluedLinkEnds_tb, exists_crosses_mk_iff]
      constructor
      · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hcross⟩
        · simp at hcross
        · have ht : GluedVertex.t i ∉ gluedC p := by simp [mem_gluedC]
          have hb : (GluedVertex.b : GluedVertex p) ∉ gluedC p := by simp [mem_gluedC]
          simp [ht, hb] at hcross
        · by_cases hji : j = i
          · subst hji; rfl
          · exfalso; have hij : i = j := by simpa using hcross
            exact hji hij.symm
      · rintro rfl
        exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), by simp⟩
    rw [hfilt, card_singleton, gluedLinkCost_tb]
    norm_num
  | rz =>
    have hfilt : (gluedCoreSet p).filter (fun S ↦
        GluedLink.rz ∈ edgeCut (gluedLinkEnds p) S) = {{.r}, gluedC p} := by
      ext S
      simp only [mem_filter, mem_gluedCoreSet, mem_insert, mem_singleton,
        mem_edgeCut, gluedLinkEnds_rz, exists_crosses_mk_iff]
      constructor
      · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hcross⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at hcross
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          have hr : (GluedVertex.r : GluedVertex p) ∉ gluedC p := by simp [mem_gluedC]
          have hz : (GluedVertex.z : GluedVertex p) ∈ gluedC p := mem_gluedC.mpr (Or.inl rfl)
          simp [hr, hz]
    rw [hfilt, card_pair hr_ne_C, gluedLinkCost_rz]
    norm_num

/-- Every link `e` has dual load equal to `gluedLinkCost p e` under `gluedDual p`. -/
theorem dualLoad_gluedDual {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k)
    (e : GluedLink p) :
    dualLoad (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k) (gluedDual p) e =
      gluedLinkCost p e := by
  have hsub : gluedCoreSet p ⊆ smallCuts (gluedEnds p q k) k := by
    rw [← glued_cores_eq hp hq hk]
    exact cores_subset _
  rw [gluedDual, dualLoad_raiseDual hsub, dualLoad_zero, zero_add, mul_one]
  exact card_gluedCoreSet_crossing p e

/-- `gluedDual p` is dual-feasible for the glued instance. -/
theorem gluedDual_isDualFeasible {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hk : 2 * p * q + 1 ≤ k) :
    IsDualFeasible (gluedLinkEnds p) (gluedLinkCost p) (smallCuts (gluedEnds p q k) k)
      (gluedDual p) := by
  have hsub : gluedCoreSet p ⊆ smallCuts (gluedEnds p q k) k := by
    rw [← glued_cores_eq hp hq hk]
    exact cores_subset _
  rw [isDualFeasible_iff]
  refine ⟨fun S ↦ raiseDual_nonneg (fun _ ↦ le_rfl) zero_le_one S, fun S hS ↦ ?_, fun e ↦ ?_⟩
  · have hnot : S ∉ gluedCoreSet p := fun h ↦ hS (hsub h)
    rw [gluedDual, raiseDual_apply_of_notMem hnot]
  · rw [dualLoad_gluedDual hp hq hk e]

/-- Dual objective value `∑_{S ∈ ℱ} y_S = p + 2`. -/
theorem sum_gluedDual {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    ∑ S ∈ smallCuts (gluedEnds p q k) k, gluedDual p S = (p : ℝ) + 2 := by
  have hsub : gluedCoreSet p ⊆ smallCuts (gluedEnds p q k) k := by
    rw [← glued_cores_eq hp hq hk]
    exact cores_subset _
  have hsum : ∑ S ∈ smallCuts (gluedEnds p q k) k, gluedDual p S =
      ∑ S ∈ gluedCoreSet p, (1 : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro S hS
      rw [gluedDual, raiseDual_apply_of_mem hS, zero_add]
    · intro S _ hnot
      rw [gluedDual, raiseDual_apply_of_notMem hnot]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_gluedCoreSet]
  push_cast
  ring

/-- The optimal solution cost of the glued `p`-copy instance is `opt = p + 2` (`main.tex:304, 499`).
Proved by LP weak duality with `gluedDual p` and feasibility of `gluedBlueLinks p`. -/
theorem optCost_glued {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    optCost (gluedLinkEnds p) (gluedLinkCost p) (smallCuts (gluedEnds p q k) k) =
      (p : ℝ) + 2 := by
  have hblue := (glued_blue_isMinimalCover hp hq hk).covers
  apply le_antisymm
  · rw [← linkCost_gluedBlueLinks p]
    exact optCost_le_of_covers hblue
  · rw [← sum_gluedDual hp hq hk]
    exact sum_dual_le_optCost (gluedDual_isDualFeasible hp hq hk) ⟨gluedBlueLinks p, hblue⟩

/-- On the glued `p`-copy instance, the WGMV primal-dual algorithm has a valid execution that
raises the `p + 2` core duals to `1` in Phase 1, deletes all blue links in Phase 2, and outputs
`L_red` (`main.tex:493–500`). -/
theorem glued_wgmvRun_red {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    WGMVRun (gluedLinkEnds p) (gluedLinkCost p) (smallCuts (gluedEnds p q k) k)
      (gluedRedLinks p) (gluedDual p) := by
  let ℱ := smallCuts (gluedEnds p q k) k
  have hcores_empty : cores (uncovered (gluedLinkEnds p) ℱ ∅) = gluedCoreSet p := by
    rw [uncovered_empty]
    exact glued_cores_eq hp hq hk
  have hr_mem : ({.r} : Finset (GluedVertex p)) ∈ ℱ := by
    have hsub : gluedCoreSet p ⊆ ℱ := by
      rw [← glued_cores_eq hp hq hk]
      exact cores_subset _
    exact hsub (r_mem_gluedCoreSet p)
  have huncov0 : ¬ CoversFamily (gluedLinkEnds p) ℱ (∅ : Finset (GluedLink p)) := by
    intro hcov
    rcases coversCut_iff.mp (coversFamily_iff.mp hcov {.r} hr_mem) with ⟨e, he, _⟩
    simp at he
  have hstep1 : IsMaxDualStep (gluedLinkEnds p) (gluedLinkCost p) ℱ ∅ (fun _ ↦ 0) 1 := by
    refine isMaxDualStep_of zero_le_one ?_ (notMem_empty .rz)
      (hcores_empty.symm ▸ r_mem_gluedCoreSet p)
      (mem_edgeCut.mpr ⟨.r, by simp, .z, by simp, gluedLinkEnds_rz p⟩) ?_
    · rw [hcores_empty]
      exact gluedDual_isDualFeasible hp hq hk
    · rw [hcores_empty, isTight_iff]
      exact dualLoad_gluedDual hp hq hk .rz
  let redList : List (GluedLink p) := (gluedRedLinks p).toList
  let blueList : List (GluedLink p) := (gluedBlueLinks p).toList
  let batch : List (GluedLink p) := redList ++ blueList
  have hbatch_nodup : batch.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [Finset.mem_toList] at ha hb
    exact Finset.disjoint_left.mp (disjoint_gluedRedLinks_blue p) ha hb
  have hbatch_mem : ∀ e : GluedLink p, e ∈ batch := by
    intro e
    have heu : e ∈ gluedRedLinks p ∪ gluedBlueLinks p := by
      rw [gluedRedLinks_union_blue]; exact mem_univ e
    rw [List.mem_append, Finset.mem_toList, Finset.mem_toList]
    exact mem_union.mp heu
  have hbatch_toFinset : batch.toFinset = Finset.univ := by
    ext e
    simp [hbatch_mem e]
  have hbatch_cov : CoversFamily (gluedLinkEnds p) ℱ batch.toFinset := by
    rw [hbatch_toFinset]
    exact (glued_red_isMinimalCover hp hq hk).covers.mono (subset_univ _)
  have hphase1 : WGMVPhase1 (gluedLinkEnds p) (gluedLinkCost p) ℱ [] (fun _ ↦ 0)
      batch (gluedDual p) := by
    refine WGMVPhase1.step List.nodup_nil (isDualFeasible_zero (gluedLinkCost_nonneg p))
      (by simpa using huncov0) (by simpa using hstep1) hbatch_nodup (fun e ↦ ?_) ?_
    · simp only [List.toFinset_nil, notMem_empty, not_false_eq_true, true_and, hcores_empty,
        hbatch_mem e, true_iff, isTight_iff]
      exact dualLoad_gluedDual hp hq hk e
    · simp only [List.nil_append, List.toFinset_nil, hcores_empty]
      exact WGMVPhase1.done hbatch_nodup (gluedDual_isDualFeasible hp hq hk) hbatch_cov
  rw [wgmvRun_iff]
  refine ⟨batch, hphase1, ?_⟩
  have hred_eq : redList.toFinset = gluedRedLinks p := Finset.toList_toFinset _
  have hblue_eq : blueList.toFinset = gluedBlueLinks p := Finset.toList_toFinset _
  have hrev := reverseDelete_append_deletes_right (linkEnds := gluedLinkEnds p) (ℱ := ℱ)
    (l₁ := redList) (l₂ := blueList)
    (hred_eq.symm ▸ glued_red_isMinimalCover hp hq hk)
    (hred_eq.symm ▸ hblue_eq.symm ▸ disjoint_gluedRedLinks_blue p)
  rw [hrev, hred_eq]

/-- Constructive form of Theorem 1 on the explicit glued `p`-copy instance (`p ≥ 1`, `q ≥ 1`,
`k ≥ 2pq + 1`), simultaneously covering `p = 1` (ratio `5/3`, `main.tex:299`) and `p ≥ 2`. -/
theorem glued_approximation_ratio {q p k : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (hk : 2 * p * q + 1 ≤ k) :
    linkCost (gluedLinkCost p) (gluedRedLinks p) =
      (5 * (p : ℝ) / ((p : ℝ) + 2)) *
        optCost (gluedLinkEnds p) (gluedLinkCost p) (smallCuts (gluedEnds p q k) k) := by
  rw [linkCost_gluedRedLinks, optCost_glued hp hq hk]
  have hpos : (p : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- **Theorem 1** (`\label{t:main}`, `main.tex:118–124`):
For any integers `q ≥ 1`, `p ≥ 2`, and `k ≥ 2pq + 1`, there exists an instance of the
**Small Cuts Cover** problem on `4p + 3` nodes (a loopless finite multigraph `G` and a simple
loopless nonnegative-cost link set `L`) such that the WGMV primal-dual algorithm computes a
solution of cost `(5p / (p + 2)) · opt` (with `opt > 0`). -/
theorem main_theorem {q p k : ℕ} (hq : 1 ≤ q) (hp : 2 ≤ p) (hk : 2 * p * q + 1 ≤ k) :
    ∃ (V E L : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype E) (_ : Fintype L) (_ : DecidableEq L)
      (ends : E → Sym2 V) (linkEnds : L → Sym2 V) (cost : L → ℝ)
      (J : Finset L) (y : Finset V → ℝ),
      Fintype.card V = 4 * p + 3 ∧
      (∀ e, ¬ (ends e).IsDiag) ∧
      (∀ e, ¬ (linkEnds e).IsDiag) ∧
      Function.Injective linkEnds ∧
      (∀ e, 0 ≤ cost e) ∧
      WGMVRun linkEnds cost (smallCuts ends k) J y ∧
      0 < optCost linkEnds cost (smallCuts ends k) ∧
      linkCost cost J =
        (5 * (p : ℝ) / ((p : ℝ) + 2)) * optCost linkEnds cost (smallCuts ends k) := by
  have hp1 : 1 ≤ p := by omega
  refine ⟨GluedVertex p, GluedEdge p q k, GluedLink p,
    instFintypeGluedVertex p, inferInstance, inferInstance,
    instFintypeGluedLink p, inferInstance,
    gluedEnds p q k, gluedLinkEnds p, gluedLinkCost p,
    gluedRedLinks p, gluedDual p,
    card_gluedVertex p, gluedEnds_not_isDiag p q k, gluedLinkEnds_not_isDiag p,
    gluedLinkEnds_injective p, gluedLinkCost_nonneg p,
    glued_wgmvRun_red hp1 hq hk, ?_, glued_approximation_ratio hq hp1 hk⟩
  rw [optCost_glued hp1 hq hk]
  positivity

/-- The `ε`-perturbed link costs (`main.tex:501–502`), assigning `2 + ε` to `rz` and `1 + ε` to
each `t_i b`, while leaving all red link costs unchanged. -/
def perturbedLinkCost (p : ℕ) (ε : ℝ) : GluedLink p → ℝ
  | .tx _ => 2
  | .ay _ => 1
  | .yr _ => 2
  | .tb _ => 1 + ε
  | .rz => 2 + ε

/-- On red links, `perturbedLinkCost p ε` equals `gluedLinkCost p`. -/
theorem perturbedLinkCost_of_mem_red {p : ℕ} {ε : ℝ} {e : GluedLink p}
    (he : e ∈ gluedRedLinks p) :
    perturbedLinkCost p ε e = gluedLinkCost p e := by
  rw [mem_gluedRedLinks] at he
  rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [perturbedLinkCost]

/-- On blue links, `perturbedLinkCost p ε` equals `gluedLinkCost p + ε`. -/
theorem perturbedLinkCost_of_mem_blue {p : ℕ} {ε : ℝ} {e : GluedLink p}
    (he : e ∈ gluedBlueLinks p) :
    perturbedLinkCost p ε e = gluedLinkCost p e + ε := by
  rw [mem_gluedBlueLinks] at he
  rcases he with rfl | ⟨i, rfl⟩ <;> simp [perturbedLinkCost]

/-- Total cost of `L_red` under `perturbedLinkCost p ε` is `5p`. -/
theorem linkCost_perturbed_red (p : ℕ) (ε : ℝ) :
    linkCost (perturbedLinkCost p ε) (gluedRedLinks p) = 5 * (p : ℝ) := by
  rw [← linkCost_gluedRedLinks p]
  exact linkCost_congr fun _ he ↦ perturbedLinkCost_of_mem_red he

/-- Total cost of `L_blue` under `perturbedLinkCost p ε` is `p + 2 + (p + 1)ε`. -/
theorem linkCost_perturbed_blue (p : ℕ) (ε : ℝ) :
    linkCost (perturbedLinkCost p ε) (gluedBlueLinks p) =
      (p : ℝ) + 2 + ((p : ℝ) + 1) * ε := by
  rw [linkCost_gluedBlueLinks_of]
  simp only [perturbedLinkCost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem gluedDual_isDualFeasible_perturbed {p q k : ℕ} {ε : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (hε : 0 ≤ ε) :
    IsDualFeasible (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p q k) k) (gluedDual p) := by
  rcases isDualFeasible_iff.mp (gluedDual_isDualFeasible hp hq hk) with ⟨hnn, hsupp, _⟩
  rw [isDualFeasible_iff]
  refine ⟨hnn, hsupp, fun e ↦ ?_⟩
  rw [dualLoad_gluedDual hp hq hk e]
  cases e with
  | tx i => simp [perturbedLinkCost]
  | ay i => simp [perturbedLinkCost]
  | yr i => simp [perturbedLinkCost]
  | tb i => simp only [gluedLinkCost_tb, perturbedLinkCost]; linarith
  | rz => simp only [gluedLinkCost_rz, perturbedLinkCost]; linarith

private theorem isTight_perturbed_iff {p q k : ℕ} {ε : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (hε : 0 < ε) (e : GluedLink p) :
    IsTight (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p q k) k) (gluedDual p) e ↔ e ∈ gluedRedLinks p := by
  rw [isTight_iff, dualLoad_gluedDual hp hq hk e, mem_gluedRedLinks]
  cases e with
  | tx i => simp [perturbedLinkCost]
  | ay i => simp [perturbedLinkCost]
  | yr i => simp [perturbedLinkCost]
  | tb i =>
    simp only [gluedLinkCost_tb, perturbedLinkCost, reduceCtorEq, exists_false, or_self,
      iff_false]
    linarith
  | rz =>
    simp only [gluedLinkCost_rz, perturbedLinkCost, reduceCtorEq, exists_false, or_self,
      iff_false]
    linarith

private theorem perturbed_step1 {p q k : ℕ} {ε : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (hε : 0 < ε) :
    IsMaxDualStep (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p q k) k) ∅ (fun _ ↦ 0) 1 := by
  have hcores_empty : cores (uncovered (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k) ∅) =
      gluedCoreSet p := by
    rw [uncovered_empty]; exact glued_cores_eq hp hq hk
  let i₀ : Fin p := ⟨0, hp⟩
  refine isMaxDualStep_of zero_le_one ?_ (notMem_empty (.yr i₀))
    (hcores_empty.symm ▸ r_mem_gluedCoreSet p)
    (mem_edgeCut.mpr ⟨.r, by simp, .y i₀, by simp,
      by rw [gluedLinkEnds_yr, Sym2.eq_swap]⟩) ?_
  · rw [hcores_empty]
    exact gluedDual_isDualFeasible_perturbed hp hq hk (le_of_lt hε)
  · rw [hcores_empty]
    exact (isTight_perturbed_iff hp hq hk hε (.yr i₀)).mpr
      (mem_gluedRedLinks.mpr (Or.inr (Or.inr ⟨i₀, rfl⟩)))

/-- **Tie-break-free perturbation remark (`main.tex:501–502`)**:
If `ε > 0` is added to the cost of every blue link, then in ANY execution of the WGMV
primal-dual algorithm on the glued instance:
1. Phase 1 adds only red links (no blue link is ever selected), and
2. Phase 2 deterministically outputs `J = L_red` with dual `y = gluedDual p`. -/
theorem perturbed_wgmvRun_unique {p q k : ℕ} {ε : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (hε : 0 < ε)
    {J : Finset (GluedLink p)} {y : Finset (GluedVertex p) → ℝ}
    (hrun : WGMVRun (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p q k) k) J y) :
    J = gluedRedLinks p ∧ y = gluedDual p := by
  have hcores_empty : cores (uncovered (gluedLinkEnds p)
      (smallCuts (gluedEnds p q k) k) ∅) = gluedCoreSet p := by
    rw [uncovered_empty]; exact glued_cores_eq hp hq hk
  have hr_mem : ({.r} : Finset (GluedVertex p)) ∈ smallCuts (gluedEnds p q k) k := by
    have hsub : gluedCoreSet p ⊆ smallCuts (gluedEnds p q k) k := by
      rw [← glued_cores_eq hp hq hk]; exact cores_subset _
    exact hsub (r_mem_gluedCoreSet p)
  have hstep1 := perturbed_step1 hp hq hk hε
  rcases wgmvRun_iff.mp hrun with ⟨order, hph1, rfl⟩
  cases hph1 with
  | done _ _ hcov =>
    exfalso
    rcases coversCut_iff.mp (coversFamily_iff.mp hcov {.r} hr_mem) with ⟨e, he, _⟩
    simp at he
  | @step _ batch _ _ _ Δ _ _ _ hstep _ hbatch_eq hnext =>
    simp only [List.toFinset_nil] at hstep hbatch_eq hnext
    have hΔ : Δ = (1 : ℝ) := IsMaxDualStep.unique hstep hstep1
    subst hΔ
    simp only [hcores_empty, List.nil_append] at hbatch_eq hnext
    have hbatch_fin : batch.toFinset = gluedRedLinks p := by
      ext e
      rw [List.mem_toFinset, hbatch_eq e]
      simp only [notMem_empty, not_false_eq_true, true_and]
      exact isTight_perturbed_iff hp hq hk hε e
    cases hnext with
    | done _ _ _ =>
      refine ⟨?_, rfl⟩
      rw [reverseDelete_eq_of_isMinimalCover (hbatch_fin.symm ▸ glued_red_isMinimalCover hp hq hk),
        hbatch_fin]
    | step _ _ huncov _ _ _ _ =>
      exfalso
      rw [hbatch_fin] at huncov
      exact huncov (glued_red_isMinimalCover hp hq hk).covers

/-- There exists a WGMV execution on the `ε`-perturbed instance (for any `ε > 0`), showing
`perturbed_wgmvRun_unique` is non-vacuous. -/
theorem perturbed_wgmvRun_exists {p q k : ℕ} {ε : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (hε : 0 < ε) :
    WGMVRun (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p q k) k) (gluedRedLinks p) (gluedDual p) := by
  have hcores_empty : cores (uncovered (gluedLinkEnds p)
      (smallCuts (gluedEnds p q k) k) ∅) = gluedCoreSet p := by
    rw [uncovered_empty]; exact glued_cores_eq hp hq hk
  have hr_mem : ({.r} : Finset (GluedVertex p)) ∈ smallCuts (gluedEnds p q k) k := by
    have hsub : gluedCoreSet p ⊆ smallCuts (gluedEnds p q k) k := by
      rw [← glued_cores_eq hp hq hk]; exact cores_subset _
    exact hsub (r_mem_gluedCoreSet p)
  have hcost_nn : ∀ e : GluedLink p, 0 ≤ perturbedLinkCost p ε e := by
    intro e; cases e <;> simp only [perturbedLinkCost] <;> linarith
  have hdual_feas := gluedDual_isDualFeasible_perturbed hp hq hk (le_of_lt hε)
  have hstep1 := perturbed_step1 hp hq hk hε
  let batch : List (GluedLink p) := (gluedRedLinks p).toList
  have hph1 : WGMVPhase1 (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p q k) k) [] (fun _ ↦ 0) batch (gluedDual p) := by
    refine WGMVPhase1.step (batch := batch) List.nodup_nil (isDualFeasible_zero hcost_nn) ?_
      (by simpa using hstep1) (Finset.nodup_toList (gluedRedLinks p)) (fun e ↦ ?_) ?_
    · intro hcov
      rcases coversCut_iff.mp (coversFamily_iff.mp hcov {.r} hr_mem) with ⟨e, he, _⟩
      simp at he
    · simp only [List.toFinset_nil, notMem_empty, not_false_eq_true, true_and, hcores_empty,
        batch, Finset.mem_toList]
      exact (isTight_perturbed_iff hp hq hk hε e).symm
    · simp only [List.nil_append, List.toFinset_nil, hcores_empty]
      refine WGMVPhase1.done (Finset.nodup_toList (gluedRedLinks p)) hdual_feas ?_
      simpa [batch] using (glued_red_isMinimalCover hp hq hk).covers
  rw [wgmvRun_iff]
  refine ⟨batch, hph1, ?_⟩
  have hbatch_fin : batch.toFinset = gluedRedLinks p := Finset.toList_toFinset _
  rw [reverseDelete_eq_of_isMinimalCover (hbatch_fin.symm ▸ glued_red_isMinimalCover hp hq hk),
    hbatch_fin]

/-- **Abstract / Introduction tightness claim (`main.tex:79–80, 114–116`)**:
For every `δ > 0`, there exists a **Small Cuts Cover** instance on which the WGMV primal-dual
algorithm has a valid execution and **every** WGMV execution outputs a solution of cost strictly
greater than `(5 - δ) · opt` (with `opt > 0`). -/
theorem ratio_arbitrarily_close_to_five {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V E L : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype E) (_ : Fintype L) (_ : DecidableEq L)
      (ends : E → Sym2 V) (linkEnds : L → Sym2 V) (cost : L → ℝ) (k : ℕ),
      1 ≤ k ∧
      (∀ e, 0 ≤ cost e) ∧
      0 < optCost linkEnds cost (smallCuts ends k) ∧
      (∃ J y, WGMVRun linkEnds cost (smallCuts ends k) J y) ∧
      ∀ J y, WGMVRun linkEnds cost (smallCuts ends k) J y →
        (5 - δ) * optCost linkEnds cost (smallCuts ends k) < linkCost cost J := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10 / δ)
  let p : ℕ := max 2 n
  have hp2 : 2 ≤ p := le_max_left 2 n
  have hp1 : 1 ≤ p := by omega
  have hpn : (n : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (le_max_right 2 n)
  have hpδ : 10 < (p : ℝ) * δ := by
    have h1 : 10 / δ < (p : ℝ) := lt_of_lt_of_le hn hpn
    exact (div_lt_iff₀ hδ).mp h1
  let k : ℕ := 2 * p + 1
  have hk : 2 * p * 1 + 1 ≤ k := by omega
  let ε : ℝ := δ / (10 * ((p : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hopt_pos : 0 < optCost (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p 1 k) k) := by
    have hge := sum_dual_le_optCost
      (gluedDual_isDualFeasible_perturbed hp1 le_rfl hk (le_of_lt hε))
      ⟨gluedBlueLinks p, (glued_blue_isMinimalCover hp1 le_rfl hk).covers⟩
    rw [sum_gluedDual hp1 le_rfl hk] at hge
    linarith
  refine ⟨GluedVertex p, GluedEdge p 1 k, GluedLink p,
    instFintypeGluedVertex p, inferInstance, inferInstance,
    instFintypeGluedLink p, inferInstance,
    gluedEnds p 1 k, gluedLinkEnds p, perturbedLinkCost p ε, k,
    by omega, fun e ↦ by cases e <;> simp only [perturbedLinkCost] <;> linarith, hopt_pos,
    ⟨gluedRedLinks p, gluedDual p, perturbed_wgmvRun_exists hp1 le_rfl hk hε⟩, ?_⟩
  intro J y hrun
  rcases perturbed_wgmvRun_unique hp1 le_rfl hk hε hrun with ⟨rfl, _⟩
  rw [linkCost_perturbed_red]
  have hopt_le : optCost (gluedLinkEnds p) (perturbedLinkCost p ε)
      (smallCuts (gluedEnds p 1 k) k) ≤ (p : ℝ) + 2 + ((p : ℝ) + 1) * ε := by
    rw [← linkCost_perturbed_blue p ε]
    exact optCost_le_of_covers (glued_blue_isMinimalCover hp1 le_rfl hk).covers
  have hε_mul : ((p : ℝ) + 1) * ε = δ / 10 := by
    dsimp only [ε]
    have hne : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  by_cases h5δ : 0 ≤ 5 - δ
  · have h1 : (5 - δ) * optCost (gluedLinkEnds p) (perturbedLinkCost p ε)
        (smallCuts (gluedEnds p 1 k) k) ≤
        (5 - δ) * ((p : ℝ) + 2 + δ / 10) := by
      rw [← hε_mul]
      exact mul_le_mul_of_nonneg_left hopt_le h5δ
    nlinarith
  · push Not at h5δ
    have : (5 - δ) * optCost (gluedLinkEnds p) (perturbedLinkCost p ε)
        (smallCuts (gluedEnds p 1 k) k) < 0 := mul_neg_of_neg_of_pos h5δ hopt_pos
    have : (0 : ℝ) ≤ 5 * (p : ℝ) := by positivity
    linarith

/-- Maximum-`p` gap formula for odd `k = 2m + 1` (`m ≥ 2`, `q = 1`, `p = (k - 1)/2`,
`main.tex:509–512`): `5p / (p + 2) = 5(k - 1)/(k + 3) = 5(1 - 4/(k + 3))`. -/
theorem max_p_gap_odd {m : ℕ} (hm : 2 ≤ m) :
    let k : ℕ := 2 * m + 1
    let p : ℕ := m
    linkCost (gluedLinkCost p) (gluedRedLinks p) =
      (5 * ((k : ℝ) - 1) / ((k : ℝ) + 3)) *
        optCost (gluedLinkEnds p) (gluedLinkCost p) (smallCuts (gluedEnds p 1 k) k) ∧
    (5 * ((k : ℝ) - 1) / ((k : ℝ) + 3)) = 5 * (1 - 4 / ((k : ℝ) + 3)) := by
  intro k p
  have hp1 : 1 ≤ p := by omega
  have hk : 2 * p * 1 + 1 ≤ k := by omega
  have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by simp [k]
  have h1 : (p : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
  constructor
  · rw [glued_approximation_ratio le_rfl hp1 hk]
    congr 1
    rw [hk_cast]
    dsimp only [p]
    field_simp
    ring
  · field_simp
    ring

/-- Maximum-`p` gap formula for even `k = 2m + 2` (`m ≥ 2`, `q = 1`, `p = (k - 2)/2`,
`main.tex:509–513`): `5p / (p + 2) = 5(k - 2)/(k + 2) = 5(1 - 4/(k + 2))`. -/
theorem max_p_gap_even {m : ℕ} (hm : 2 ≤ m) :
    let k : ℕ := 2 * m + 2
    let p : ℕ := m
    linkCost (gluedLinkCost p) (gluedRedLinks p) =
      (5 * ((k : ℝ) - 2) / ((k : ℝ) + 2)) *
        optCost (gluedLinkEnds p) (gluedLinkCost p) (smallCuts (gluedEnds p 1 k) k) ∧
    (5 * ((k : ℝ) - 2) / ((k : ℝ) + 2)) = 5 * (1 - 4 / ((k : ℝ) + 2)) := by
  intro k p
  have hp1 : 1 ≤ p := by omega
  have hk : 2 * p * 1 + 1 ≤ k := by omega
  have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 2 := by simp [k]
  have h1 : (p : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  constructor
  · rw [glued_approximation_ratio le_rfl hp1 hk]
    congr 1
    rw [hk_cast]
    dsimp only [p]
    field_simp
    ring
  · field_simp
    ring

/-- Concrete non-vacuity witness for Fig. 2(a) (`p = 2, q = 1, k = 5`, 11 nodes):
WGMV outputs `L_red` of cost `10`, while `opt = 4` (ratio `5/2`). -/
theorem witness_fig2a_p2_q1_k5 :
    Fintype.card (GluedVertex 2) = 11 ∧
    WGMVRun (gluedLinkEnds 2) (gluedLinkCost 2) (smallCuts (gluedEnds 2 1 5) 5)
      (gluedRedLinks 2) (gluedDual 2) ∧
    linkCost (gluedLinkCost 2) (gluedRedLinks 2) = 10 ∧
    optCost (gluedLinkEnds 2) (gluedLinkCost 2) (smallCuts (gluedEnds 2 1 5) 5) = 4 := by
  refine ⟨by rw [card_gluedVertex], glued_wgmvRun_red (by omega) le_rfl (by omega),
    by rw [linkCost_gluedRedLinks]; norm_num,
    by rw [optCost_glued (by omega) le_rfl (by omega)]; norm_num⟩

/-- Concrete non-vacuity witness for Fig. 2(b) (`p = 4, q = 1, k = 9`, 19 nodes):
WGMV outputs `L_red` of cost `20`, while `opt = 6` (ratio `10/3`). -/
theorem witness_fig2b_p4_q1_k9 :
    Fintype.card (GluedVertex 4) = 19 ∧
    WGMVRun (gluedLinkEnds 4) (gluedLinkCost 4) (smallCuts (gluedEnds 4 1 9) 9)
      (gluedRedLinks 4) (gluedDual 4) ∧
    linkCost (gluedLinkCost 4) (gluedRedLinks 4) = 20 ∧
    optCost (gluedLinkEnds 4) (gluedLinkCost 4) (smallCuts (gluedEnds 4 1 9) 9) = 6 := by
  refine ⟨by rw [card_gluedVertex], glued_wgmvRun_red (by omega) le_rfl (by omega),
    by rw [linkCost_gluedRedLinks]; norm_num,
    by rw [optCost_glued (by omega) le_rfl (by omega)]; norm_num⟩

end Papers.arxiv_2512_08350
