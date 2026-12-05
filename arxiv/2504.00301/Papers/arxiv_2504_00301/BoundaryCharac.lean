module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00301.FrontSpeed
public import Papers.arxiv_2504_00301.BoundaryWeights

import Mathlib.Tactic.Linarith

/-!
# Boundary Characterization of Parameter Regions

This module formalizes Section 5.1 (`\label{subsec:prelimResults}`, `main.tex` lines 1224–1475)
of `arXiv:2504.00301` under standard Lean axioms:

1. **Positivity and stationary identification under boundary inequalities**:
   `zFormula_nonneg_of_edgeRelCond`, `zFormula_eq_zParam_of_edgeRelCond`, and
   `zFormula_pos_of_edgeRelCond`.
2. **Characterization of $P_G$, its interior, closure, and frontier**:
   `mem_paramRegion_iff_edgeRelCond`,
   `mem_interior_paramRegion_iff_edgeRelCond`, `interior_paramRegion_eq`,
   `mem_closure_paramRegion_iff_edgeRelCond`, and `closure_paramRegion_eq`, and
   `mem_frontier_paramRegion_iff_edgeRelCond`.
3. **Common boundaries of adjacent regions**: the antichain partition of $m(G_1) \cup M(G_1)$
   and `mem_frontier_inter_iff_edgeRelCond`, `mem_frontier_inter_unitSpeed_iff_edgeRelCond`.

## Main declarations

- `Papers.arxiv_2504_00301.zFormula_nonneg_of_edgeRelCond`,
  `Papers.arxiv_2504_00301.zFormula_eq_zParam_of_edgeRelCond`,
  `Papers.arxiv_2504_00301.zFormula_pos_of_edgeRelCond`
- `Papers.arxiv_2504_00301.mem_paramRegion_iff_edgeRelCond`,
  `Papers.arxiv_2504_00301.mem_interior_paramRegion_iff_edgeRelCond`,
  `Papers.arxiv_2504_00301.interior_paramRegion_eq`,
  `Papers.arxiv_2504_00301.mem_closure_paramRegion_iff_edgeRelCond`,
  `Papers.arxiv_2504_00301.closure_paramRegion_eq`,
  `Papers.arxiv_2504_00301.mem_frontier_paramRegion_iff_edgeRelCond`
- `Papers.arxiv_2504_00301.maximalEdges_union_minimalMissingEdges_eq_of_isAntichain`,
  `Papers.arxiv_2504_00301.mem_frontier_inter_iff_edgeRelCond`,
  `Papers.arxiv_2504_00301.mem_frontier_inter_unitSpeed_iff_edgeRelCond`

## Source correspondence

- `main.tex`:
  - `\label{lemma:positivityC2C3}` (lines 1224–1282): `zFormula_nonneg_of_edgeRelCond`,
    `zFormula_eq_zParam_of_edgeRelCond`, `zFormula_pos_of_edgeRelCond`.
  - `\label{proposition:caracPG}` (lines 1286–1301): `mem_paramRegion_iff_edgeRelCond`.
  - `\label{proposition:interiorAndClosure}` (lines 1305–1398):
    `mem_interior_paramRegion_iff_edgeRelCond`, `interior_paramRegion_eq`,
    `mem_closure_paramRegion_iff_edgeRelCond`, `closure_paramRegion_eq`.
  - `\label{corollary:caracBorder}` (lines 1401–1405): `mem_frontier_paramRegion_iff_edgeRelCond`.
  - `\label{proposition:step2and3}` (lines 1409–1475):
    `maximalEdges_union_minimalMissingEdges_eq_of_isAntichain`,
    `mem_frontier_inter_iff_edgeRelCond`, `mem_frontier_inter_unitSpeed_iff_edgeRelCond`.

## Formalization Notes

None (Remark 5.7's nonnegativity and diagonal positivity are already recorded in
`Papers/arxiv_2504_00301/BoundaryWeights.lean`).
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Positivity and stationary identification under $(C_{m(G)}^\ge)$ and $(C_{M(G)}^\le)$ -/

section PositivityAndCarac

private lemma edgeZSum_eq_partialSumDist_sub {N : ℕ} (z : Fin N → ℝ) (e : DirectedEdge N) :
    edgeZSum z e = partialSumDist z e.dst - partialSumDist z e.src := by
  rw [edgeZSum_def, partialSumDist_def, partialSumDist_def]
  have hsub : (Finset.univ.filter fun k : Fin N ↦ k ≤ e.src) ⊆
      (Finset.univ.filter fun k : Fin N ↦ k ≤ e.dst) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans e.src_lt_dst.le
  have hsdiff : (Finset.univ.filter fun k : Fin N ↦ k ≤ e.dst) \
      (Finset.univ.filter fun k : Fin N ↦ k ≤ e.src) =
      Finset.univ.filter fun k : Fin N ↦ e.src < k ∧ k ≤ e.dst := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hadd := Finset.sum_sdiff hsub (f := z)
  rw [hsdiff] at hadd
  linarith

private lemma edgeZFormula_le_zFormula_zero_of_mem_edges {N : ℕ} {G : DCGraph N}
    {w : ParamSpace N} {hN : 0 < N} (hmax : EdgeRelCond G w hN G.maximalEdges (· ≥ ·))
    (hnn : ∀ k : Fin N, 0 ≤ zFormula G w hN k) {e : DirectedEdge N} (he : e ∈ G.edges) :
    edgeZFormula G w hN e ≤ zFormula G w hN ⟨0, hN⟩ := by
  obtain ⟨e', he', hle⟩ := G.exists_mem_maximalEdges_ge he
  rw [edgeRelCond_ge_iff] at hmax
  exact (edgeZFormula_mono_of_nonneg hnn hle).trans (hmax e' he')

private lemma zFormula_zero_le_edgeZFormula_of_notMem_edges {N : ℕ} {G : DCGraph N}
    {w : ParamSpace N} {hN : 0 < N} (hmin : EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·))
    (hnn : ∀ k : Fin N, 0 ≤ zFormula G w hN k) {e : DirectedEdge N} (he : e ∉ G.edges) :
    zFormula G w hN ⟨0, hN⟩ ≤ edgeZFormula G w hN e := by
  obtain ⟨e', he', hle⟩ := G.exists_mem_minimalMissingEdges_le he
  rw [edgeRelCond_le_iff] at hmin
  exact (hmin e' he').trans (edgeZFormula_mono_of_nonneg hnn hle)

private lemma mem_minimalMissingEdges_pred_of_isolated {N : ℕ} {G : DCGraph N} {i : Fin N}
    (hi : 0 < i.val) (hiso : ∀ j : Fin N, ¬ G.toSimpleGraph.Adj i j) :
    DirectedEdge.mk' ⟨i.val - 1, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega)) ∈
      G.minimalMissingEdges := by
  let i' : Fin N := ⟨i.val - 1, by omega⟩
  let e : DirectedEdge N := DirectedEdge.mk' i' i (Fin.lt_def.mpr (by dsimp [i']; omega))
  change e ∈ G.minimalMissingEdges
  rw [DCGraph.mem_minimalMissingEdges_iff]
  refine ⟨fun heG ↦ hiso i' ((G.toSimpleGraph_adj i i').mpr (Or.inr ?_)), fun e' _ hle ↦ ?_⟩
  · have hadj := DCGraph.mem_edges_iff_adj.mp heG
    dsimp [e] at hadj
    rwa [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at hadj
  rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at hle
  have hlt' := Fin.lt_def.mp e'.src_lt_dst
  have he_src : e.src = i' := DirectedEdge.src_mk' _ _ _
  have he_dst : e.dst = i := DirectedEdge.dst_mk' _ _ _
  rw [he_src, he_dst] at hle
  dsimp [i'] at hle
  refine DirectedEdge.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [he_src]; dsimp [i']; omega
  · rw [he_dst]; omega

private lemma mem_minimalMissingEdges_pred_rightEnd_succ {N : ℕ} {G : DCGraph N} {i : Fin N}
    (hi : 0 < i.val) (hprev : G.prevRightEnd i < G.rightEnd i) :
    let i' : Fin N := ⟨i.val - 1, by omega⟩
    let j₂ : Fin N := ⟨(G.rightEnd i').val + 1, by
      have h1 := Fin.lt_def.mp hprev
      have h2 := (G.rightEnd i).isLt
      rw [DCGraph.prevRightEnd_def, dite_eq_right (Nat.ne_of_gt hi)] at h1
      change (G.rightEnd i').val < (G.rightEnd i).val at h1
      omega⟩
    DirectedEdge.mk' i' j₂ (Fin.lt_def.mpr (by
      have hle := Fin.le_def.mp (G.le_rightEnd i')
      dsimp [j₂]
      omega)) ∈ G.minimalMissingEdges := by
  intro i' j₂
  rw [DCGraph.mem_minimalMissingEdges_iff_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
  refine ⟨rfl, fun h ↦ ?_⟩
  have hi_eq : (⟨i'.val + 1, h⟩ : Fin N) = i := Fin.ext (by dsimp [i']; omega)
  rw [hi_eq, Fin.le_def]
  have h1 := Fin.lt_def.mp hprev
  rw [DCGraph.prevRightEnd_def, dite_eq_right (Nat.ne_of_gt hi)] at h1
  change (G.rightEnd i').val < (G.rightEnd i).val at h1
  dsimp [j₂]
  omega

/-- Nonnegativity $z_i^{(G)}(\underline{a}, \underline{p}) \ge 0$ for every $i \in \mathrm{Fin}\,N$
under the boundary inequalities $(C_{m(G)}^\ge)$ and $(C_{M(G)}^\le)$. -/
theorem zFormula_nonneg_of_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    (hmax : EdgeRelCond G w hN G.maximalEdges (· ≥ ·))
    (hmin : EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·)) (i : Fin N) :
    0 ≤ zFormula G w hN i := by
  suffices h : ∀ (d : ℕ) (k : Fin N), N - 1 - k.val ≤ d → 0 ≤ zFormula G w hN k from
    h (N - 1 - i.val) i le_rfl
  intro d
  induction d with
  | zero =>
    intro k hd
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, hN⟩ from Fin.ext hk0]
      exact (zFormula_zero_pos G w hN).le
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      by_cases hred : k ∈ reduxVertices G
      · rcases mem_reduxVertices_iff_maximalEdges_or_isolated.mp hred with ⟨e, he, rfl⟩ | ⟨_, hiso⟩
        · have hlt := Fin.lt_def.mp e.src_lt_dst
          have hdk := e.dst.isLt
          omega
        · have hmem := mem_minimalMissingEdges_pred_of_isolated hkpos hiso
          have hle := (edgeRelCond_le_iff G w hN _).mp hmin _ hmem
          have hdst : (DirectedEdge.mk' ⟨k.val - 1, by omega⟩ k
              (Fin.lt_def.mpr (by dsimp; omega))).dst.val =
              (DirectedEdge.mk' ⟨k.val - 1, by omega⟩ k
              (Fin.lt_def.mpr (by dsimp; omega))).src.val + 1 := by
            simp only [DirectedEdge.dst_mk', DirectedEdge.src_mk']
            omega
          have hez : edgeZFormula G w hN
              (DirectedEdge.mk' ⟨k.val - 1, by omega⟩ k
                (Fin.lt_def.mpr (by dsimp; omega))) = zFormula G w hN k := by
            rw [edgeZFormula_eq_edgeZSum, edgeZSum_of_dst_eq_succ _ hdst, DirectedEdge.dst_mk']
          linarith [zFormula_zero_pos G w hN]
      · rw [zFormula_of_notMem_reduxVertices w hN hred]
        exact div_nonneg (w.step_pos k).le (w.cum_pos _).le
  | succ d ih =>
    intro k hd
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, hN⟩ from Fin.ext hk0]
      exact (zFormula_zero_pos G w hN).le
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      by_cases hred : k ∈ reduxVertices G
      · rcases mem_reduxVertices_iff_maximalEdges_or_isolated.mp hred with
            ⟨e₁, he₁, rfl⟩ | ⟨_, hiso⟩
        · have he₁_re := (DCGraph.mem_maximalEdges_iff_rightEnd.mp he₁).1
          have hprev := (DCGraph.mem_maximalEdges_iff_rightEnd.mp he₁).2
          let k' : Fin N := ⟨e₁.src.val - 1, by omega⟩
          have hj₂_lt : (G.rightEnd k').val + 1 < N := by
            have h1 := Fin.lt_def.mp hprev
            have h2 := (G.rightEnd e₁.src).isLt
            rw [DCGraph.prevRightEnd_def, dite_eq_right hk0] at h1
            change (G.rightEnd k').val < (G.rightEnd e₁.src).val at h1
            omega
          let j₂ : Fin N := ⟨(G.rightEnd k').val + 1, hj₂_lt⟩
          let e₂ : DirectedEdge N := DirectedEdge.mk' k' j₂ (Fin.lt_def.mpr (by
            have hle := Fin.le_def.mp (G.le_rightEnd k')
            dsimp [j₂]
            omega))
          have he₂ : e₂ ∈ G.minimalMissingEdges :=
            mem_minimalMissingEdges_pred_rightEnd_succ hkpos hprev
          have hcmp : edgeZFormula G w hN e₁ ≤ edgeZFormula G w hN e₂ :=
            ((edgeRelCond_ge_iff G w hN _).mp hmax e₁ he₁).trans
              ((edgeRelCond_le_iff G w hN _).mp hmin e₂ he₂)
          have hkj₂ : e₁.src ≤ j₂ := Fin.le_def.mpr (by
            have hle := Fin.le_def.mp (G.le_rightEnd k')
            have hk'v : k'.val = e₁.src.val - 1 := rfl
            dsimp [j₂]
            omega)
          have hj₂_re : j₂ ≤ e₁.dst := Fin.le_def.mpr (by
            have h1 := Fin.lt_def.mp hprev
            rw [DCGraph.prevRightEnd_def, dite_eq_right hk0] at h1
            change (G.rightEnd k').val < (G.rightEnd e₁.src).val at h1
            rw [he₁_re]
            dsimp [j₂]
            omega)
          have he₁_split : edgeZFormula G w hN e₁ =
              (∑ l : Fin N with e₁.src < l ∧ l ≤ j₂, zFormula G w hN l) +
                ∑ l : Fin N with j₂ < l ∧ l ≤ e₁.dst, zFormula G w hN l := by
            rw [edgeZFormula_eq_sum, ← Finset.sum_union]
            · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext l
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩
                rcases le_or_gt l j₂ with hlj | hj₂l
                · exact Or.inl ⟨h1, hlj⟩
                · exact Or.inr ⟨hj₂l, h2⟩
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h1, h2.trans hj₂_re⟩
                · exact ⟨hkj₂.trans_lt h1, h2⟩
            · exact Finset.disjoint_left.mpr fun l h1 h2 ↦
                (not_lt_of_ge (Finset.mem_filter.mp h1).2.2) (Finset.mem_filter.mp h2).2.1
          have he₂_split : edgeZFormula G w hN e₂ =
              zFormula G w hN e₁.src +
                ∑ l : Fin N with e₁.src < l ∧ l ≤ j₂, zFormula G w hN l := by
            rw [edgeZFormula_eq_sum, ← Finset.sum_insert (a := e₁.src) (by simp)]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext l
            dsimp only [e₂, j₂]
            rw [DirectedEdge.src_mk', DirectedEdge.dst_mk']
            dsimp only [k']
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, Fin.lt_def, Fin.le_def]
            have hkj₂v : e₁.src.val ≤ (G.rightEnd ⟨e₁.src.val - 1, by omega⟩).val + 1 :=
              Fin.le_def.mp hkj₂
            omega
          have htail_nn : 0 ≤ ∑ l : Fin N with j₂ < l ∧ l ≤ e₁.dst, zFormula G w hN l := by
            refine Finset.sum_nonneg fun l hl ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hlt : e₁.src.val < l.val := Fin.lt_def.mp (hkj₂.trans_lt hl.1)
            exact ih l (by omega)
          linarith
        · have hmem := mem_minimalMissingEdges_pred_of_isolated hkpos hiso
          have hle := (edgeRelCond_le_iff G w hN _).mp hmin _ hmem
          have hdst : (DirectedEdge.mk' ⟨k.val - 1, by omega⟩ k
              (Fin.lt_def.mpr (by dsimp; omega))).dst.val =
              (DirectedEdge.mk' ⟨k.val - 1, by omega⟩ k
              (Fin.lt_def.mpr (by dsimp; omega))).src.val + 1 := by
            simp only [DirectedEdge.dst_mk', DirectedEdge.src_mk']
            omega
          have hez : edgeZFormula G w hN
              (DirectedEdge.mk' ⟨k.val - 1, by omega⟩ k
                (Fin.lt_def.mpr (by dsimp; omega))) = zFormula G w hN k := by
            rw [edgeZFormula_eq_edgeZSum, edgeZSum_of_dst_eq_succ _ hdst, DirectedEdge.dst_mk']
          linarith [zFormula_zero_pos G w hN]
      · rw [zFormula_of_notMem_reduxVertices w hN hred]
        exact div_nonneg (w.step_pos k).le (w.cum_pos _).le

/-- Under $(C_{m(G)}^\ge)$ and $(C_{M(G)}^\le)$, `zFormula G w hN` coincides with the stationary
step-time vector `zParam w hN` at every index `i : Fin N`. -/
theorem zFormula_eq_zParam_of_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    (hmax : EdgeRelCond G w hN G.maximalEdges (· ≥ ·))
    (hmin : EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·)) (i : Fin N) :
    zFormula G w hN i = zParam w hN i := by
  have hnn : ∀ k : Fin N, 0 ≤ zFormula G w hN k := zFormula_nonneg_of_edgeRelCond hmax hmin
  let tVec : Fin N → ℝ := partialSumDist (zFormula G w hN)
  have ht_mono : Monotone tVec := fun j₁ j₂ hj ↦ by
    dsimp only [tVec]
    rw [partialSumDist_def, partialSumDist_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.trans hj) fun l _ _ ↦ hnn l
  have ht_le : ∀ j : Fin N, tVec ⟨0, hN⟩ ≤ tVec j :=
    fun j ↦ ht_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have ht_pos : 0 < tVec ⟨0, hN⟩ := by
    rw [show tVec ⟨0, hN⟩ = zFormula G w hN ⟨0, hN⟩ from partialSumDist_mk_zero hN _]
    exact zFormula_zero_pos G w hN
  let yHat : ℝ → ℝ := rampStep w hN tVec
  have hcar : IsCarTrajectory yHat := isCarTrajectory_rampStep w hN ht_le
  have hy_loc : ∀ k : Fin N, yHat (tVec k) = w.loc k := by
    intro k
    rw [show yHat (tVec k) = ∑ j : Fin N, w.rate j * max (tVec k - tVec j + tVec ⟨0, hN⟩) 0 from
      rampStep_def w hN tVec (tVec k)]
    have hsplit : (Finset.univ : Finset (Fin N)) =
        (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd k) ∪
          (Finset.univ.filter fun j : Fin N ↦ G.rightEnd k < j) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact le_or_gt j (G.rightEnd k)
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd k)
        (Finset.univ.filter fun j : Fin N ↦ G.rightEnd k < j) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        (not_lt_of_ge (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
    rw [hsplit, Finset.sum_union hdisj]
    have hle_part :
        (∑ j : Fin N with j ≤ G.rightEnd k, w.rate j * max (tVec k - tVec j + tVec ⟨0, hN⟩) 0) =
          ∑ j : Fin N with j ≤ G.rightEnd k, w.rate j * (tVec k - tVec j + tVec ⟨0, hN⟩) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have h0 : 0 ≤ tVec k - tVec j + tVec ⟨0, hN⟩ := by
        rcases le_or_gt j k with hjk | hkj
        · linarith [ht_mono hjk, ht_pos]
        · let e := DirectedEdge.mk' k j hkj
          have he : e ∈ G.edges := by
            rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
            exact hj
          have hbound := edgeZFormula_le_zFormula_zero_of_mem_edges hmax hnn he
          have heq : edgeZFormula G w hN e = tVec j - tVec k := by
            rw [edgeZFormula_eq_edgeZSum, edgeZSum_eq_partialSumDist_sub, DirectedEdge.src_mk',
              DirectedEdge.dst_mk']
          rw [heq, ← partialSumDist_mk_zero hN (zFormula G w hN)] at hbound
          change tVec j - tVec k ≤ tVec ⟨0, hN⟩ at hbound
          linarith
      rw [max_eq_left h0]
    have hgt_part :
        (∑ j : Fin N with G.rightEnd k < j, w.rate j * max (tVec k - tVec j + tVec ⟨0, hN⟩) 0) =
          0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hkj : k < j := (G.le_rightEnd k).trans_lt hj
      let e := DirectedEdge.mk' k j hkj
      have he : e ∉ G.edges := by
        rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
        exact not_le_of_gt hj
      have hbound := zFormula_zero_le_edgeZFormula_of_notMem_edges hmin hnn he
      have heq : edgeZFormula G w hN e = tVec j - tVec k := by
        rw [edgeZFormula_eq_edgeZSum, edgeZSum_eq_partialSumDist_sub, DirectedEdge.src_mk',
          DirectedEdge.dst_mk']
      rw [heq, ← partialSumDist_mk_zero hN (zFormula G w hN)] at hbound
      change tVec ⟨0, hN⟩ ≤ tVec j - tVec k at hbound
      rw [max_eq_right (by linarith), mul_zero]
    rw [hle_part, hgt_part, add_zero]
    have hsys := isLinearSystemSol_iff.mp (isLinearSystemSol_zFormula G w hN) k
    rw [← partialSumDist_mk_zero hN (zFormula G w hN)] at hsys
    simpa only [tVec, partialSumDist_def] using hsys.symm
  have ht_inv : ∀ k : Fin N, trajInv yHat (w.loc k) = tVec k := fun k ↦
    (trajInv_eq_iff hcar (w.loc_pos k).le (ht_pos.trans_le (ht_le k)).le).mpr (hy_loc k)
  have hstat : IsStationaryTrajectory w hN yHat := by
    refine (isStationaryTrajectory_iff_isCarTrajectory w hN yHat).mpr ⟨hcar, fun t _ ↦ ?_⟩
    simp only [yHat, ht_inv]
  have hy_eq : EqOn yHat (stationaryTraj w hN) (Ici 0) := fun t ht ↦
    eq_stationaryTraj_of_isStationaryTrajectory hstat ht
  have hinv_eq : ∀ k : Fin N, tVec k = stationaryInv w hN (w.loc k) := fun k ↦ by
    rw [← ht_inv k, stationaryInv_def, trajInv_congr hy_eq]
  have hstep := congrFun (congrArg stepDist (funext hinv_eq)) i
  simpa only [tVec, stepDist_partialSumDist, ← zParam_def] using hstep

/-- Strict positivity $z_i^{(G)}(\underline{a}, \underline{p}) > 0$ for every
$i \in \mathrm{Fin}\,N$ under $(C_{m(G)}^\ge)$ and $(C_{M(G)}^\le)$. -/
theorem zFormula_pos_of_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    (hmax : EdgeRelCond G w hN G.maximalEdges (· ≥ ·))
    (hmin : EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·)) (i : Fin N) :
    0 < zFormula G w hN i := by
  rw [zFormula_eq_zParam_of_edgeRelCond hmax hmin i]
  exact zParam_pos w hN i

/-- Characterization of the parameter region $P_G$: $w \in P_G$ if and only if $(G, w)$ satisfies
$(C_{m(G)}^>)$ and $(C_{M(G)}^\le)$. -/
theorem mem_paramRegion_iff_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N} :
    w ∈ paramRegion G hN ↔
      EdgeRelCond G w hN G.maximalEdges (· > ·) ∧
        EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) := by
  constructor
  · intro hw
    have hz : ∀ i : Fin N, zParam w hN i = zFormula G w hN i :=
      zParam_eq_zFormula_of_mem_paramRegion hw
    have hwG : stationaryDCGraph w hN = G := mem_paramRegion_iff.mp hw
    rw [edgeRelCond_gt_iff, edgeRelCond_le_iff]
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · have hadj : (stationaryDCGraph w hN).adj e.src e.dst := by
        rw [hwG, ← DCGraph.mem_edges_iff_adj]
        exact G.maximalEdges_subset_edges he
      have hlt := ((adj_stationaryDCGraph_iff_zParam w hN e.src e.dst).mp hadj).2
      rw [edgeZFormula_eq_sum]
      simpa only [hz] using hlt
    · have hnmem : e ∉ (stationaryDCGraph w hN).edges := by
        rw [hwG]
        exact (DCGraph.mem_minimalMissingEdges_iff.mp he).1
      have hnadj : ¬ (stationaryDCGraph w hN).adj e.src e.dst := by
        rwa [← DCGraph.mem_edges_iff_adj]
      rw [adj_stationaryDCGraph_iff_zParam] at hnadj
      push Not at hnadj
      have hle := hnadj e.src_lt_dst
      rw [edgeZFormula_eq_sum]
      simpa only [hz] using hle
  · rintro ⟨hmax, hmin⟩
    have hmax_ge : EdgeRelCond G w hN G.maximalEdges (· ≥ ·) :=
      edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmax
    have hz : ∀ i : Fin N, zFormula G w hN i = zParam w hN i :=
      zFormula_eq_zParam_of_edgeRelCond hmax_ge hmin
    have hnn : ∀ i : Fin N, 0 ≤ zFormula G w hN i :=
      zFormula_nonneg_of_edgeRelCond hmax_ge hmin
    rw [mem_paramRegion_iff]
    apply DCGraph.ext
    ext e
    rw [DCGraph.mem_edges_iff_adj, adj_stationaryDCGraph_iff_zParam, and_iff_right e.src_lt_dst]
    have hsum_eq : (∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l) =
        edgeZFormula G w hN e := by
      rw [edgeZFormula_eq_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (hz l).symm
    rw [hsum_eq, ← hz ⟨0, hN⟩]
    constructor
    · intro hlt
      by_contra he
      exact absurd (zFormula_zero_le_edgeZFormula_of_notMem_edges hmin hnn he) (not_le_of_gt hlt)
    · intro he
      obtain ⟨e', he', hle⟩ := G.exists_mem_maximalEdges_ge he
      exact (edgeZFormula_mono_of_nonneg hnn hle).trans_lt
        ((edgeRelCond_gt_iff G w hN _).mp hmax e' he')

end PositivityAndCarac

/-! ### 2. Interior, closure, and frontier of $P_G$ -/

section InteriorClosureFrontier

private lemma isOpen_edgeRelCond_gt_and_lt {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    IsOpen { w : ParamSpace N |
      EdgeRelCond G w hN G.maximalEdges (· > ·) ∧
        EdgeRelCond G w hN G.minimalMissingEdges (· < ·) } := by
  have heq : { w : ParamSpace N |
        EdgeRelCond G w hN G.maximalEdges (· > ·) ∧
          EdgeRelCond G w hN G.minimalMissingEdges (· < ·) } =
      (⋂ e : { e : DirectedEdge N // e ∈ G.maximalEdges },
          { w : ParamSpace N | edgeZFormula G w hN e.1 < zFormula G w hN ⟨0, hN⟩ }) ∩
        (⋂ e : { e : DirectedEdge N // e ∈ G.minimalMissingEdges },
          { w : ParamSpace N | zFormula G w hN ⟨0, hN⟩ < edgeZFormula G w hN e.1 }) := by
    ext w
    simp [Set.mem_inter_iff, Set.mem_iInter, edgeRelCond_iff]
  rw [heq]
  exact (isOpen_iInter_of_finite fun e : { e : DirectedEdge N // e ∈ G.maximalEdges } ↦
      isOpen_lt (continuous_edgeZFormula G hN e.1) (continuous_zFormula G hN ⟨0, hN⟩)).inter
    (isOpen_iInter_of_finite fun e : { e : DirectedEdge N // e ∈ G.minimalMissingEdges } ↦
      isOpen_lt (continuous_zFormula G hN ⟨0, hN⟩) (continuous_edgeZFormula G hN e.1))

private lemma isClosed_edgeRelCond_ge_and_le {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    IsClosed { w : ParamSpace N |
      EdgeRelCond G w hN G.maximalEdges (· ≥ ·) ∧
        EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) } := by
  have heq : { w : ParamSpace N |
        EdgeRelCond G w hN G.maximalEdges (· ≥ ·) ∧
          EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) } =
      (⋂ e : { e : DirectedEdge N // e ∈ G.maximalEdges },
          { w : ParamSpace N | edgeZFormula G w hN e.1 ≤ zFormula G w hN ⟨0, hN⟩ }) ∩
        (⋂ e : { e : DirectedEdge N // e ∈ G.minimalMissingEdges },
          { w : ParamSpace N | zFormula G w hN ⟨0, hN⟩ ≤ edgeZFormula G w hN e.1 }) := by
    ext w
    simp [Set.mem_inter_iff, Set.mem_iInter, edgeRelCond_iff]
  rw [heq]
  exact (isClosed_iInter fun e : { e : DirectedEdge N // e ∈ G.maximalEdges } ↦
      isClosed_le (continuous_edgeZFormula G hN e.1) (continuous_zFormula G hN ⟨0, hN⟩)).inter
    (isClosed_iInter fun e : { e : DirectedEdge N // e ∈ G.minimalMissingEdges } ↦
      isClosed_le (continuous_zFormula G hN ⟨0, hN⟩) (continuous_edgeZFormula G hN e.1))

/-- Characterization of the interior of $P_G$: $w \in \mathrm{interior}\,P_G$ if and only if
$(G, w)$ satisfies $(C_{m(G)}^>)$ and $(C_{M(G)}^<)$. -/
theorem mem_interior_paramRegion_iff_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} :
    w ∈ interior (paramRegion G hN) ↔
      EdgeRelCond G w hN G.maximalEdges (· > ·) ∧
        EdgeRelCond G w hN G.minimalMissingEdges (· < ·) := by
  let S : Set (ParamSpace N) := { w' |
    EdgeRelCond G w' hN G.maximalEdges (· > ·) ∧
      EdgeRelCond G w' hN G.minimalMissingEdges (· < ·) }
  have hS_sub : S ⊆ paramRegion G hN := fun _ hw ↦
    mem_paramRegion_iff_edgeRelCond.mpr
      ⟨hw.1, edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hw.2⟩
  constructor
  · intro hw_int
    obtain ⟨hmax, hmin_le⟩ := mem_paramRegion_iff_edgeRelCond.mp (interior_subset hw_int)
    rw [edgeRelCond_lt_iff]
    refine ⟨hmax, fun e he ↦ ?_⟩
    by_contra! hle
    have hle' : zFormula G w hN ⟨0, hN⟩ ≤ edgeZFormula G w hN e :=
      (edgeRelCond_le_iff G w hN _).mp hmin_le e he
    have heq : zFormula G w hN ⟨0, hN⟩ = edgeZFormula G w hN e := le_antisymm hle' hle
    have htilde_eq : tildeEdgeZFormula G w hN e = zFormula G w hN ⟨0, hN⟩ :=
      (tildeEdgeZFormula_eq_zFormula_zero_iff G w hN e).mpr heq.symm
    let δ : ℝ → Fin N → ℝ := fun t ↦ Function.update w.step ⟨0, hN⟩ (w.step ⟨0, hN⟩ + max t 0)
    have hδ_pos : ∀ t : ℝ, ∀ k : Fin N, 0 < δ t k := fun t k ↦ by
      dsimp [δ]
      by_cases hk : k = ⟨0, hN⟩
      · subst hk; rw [Function.update_self]; linarith [w.step_pos ⟨0, hN⟩, le_max_right t 0]
      · rw [Function.update_of_ne hk]; exact w.step_pos k
    let f : ℝ → ParamSpace N := fun t ↦
      ParamSpace.ofStepRate (δ t) w.rate (hδ_pos t) w.rate_pos
    have hf_cont : Continuous f := by
      have hc_d : Continuous δ := continuous_pi fun k ↦ by
        dsimp [δ]
        by_cases hk : k = ⟨0, hN⟩
        · subst hk; simp only [Function.update_self]
          exact continuous_const.add (continuous_id.max continuous_const)
        · simp only [Function.update_of_ne hk]; exact continuous_const
      have hf_eq : f = fun t ↦ ⟨(partialSumDist (δ t), w.rate),
          mem_paramSpace_iff_stepDist.mpr ⟨by simpa using hδ_pos t, w.rate_pos⟩⟩ :=
        funext fun t ↦ ParamSpace.ofStepRate_def _ _ _ _
      rw [hf_eq]
      exact ((continuous_partialSumDist.comp hc_d).prodMk continuous_const).subtype_mk _
    have hf_zero : f 0 = w := by
      apply ParamSpace.ext
      · rw [ParamSpace.ofStepRate_loc]
        have hd0 : δ 0 = w.step := by
          ext k; dsimp [δ]
          by_cases hk : k = ⟨0, hN⟩
          · subst hk; simp
          · rw [Function.update_of_ne hk]
        rw [hd0, w.partialSumDist_step]
      · rw [ParamSpace.ofStepRate_rate]
    have hnhds : f ⁻¹' interior (paramRegion G hN) ∈ 𝓝 (0 : ℝ) :=
      (hf_cont.isOpen_preimage _ isOpen_interior).mem_nhds (by simpa [hf_zero] using hw_int)
    have hmem_gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t ∈ f ⁻¹' interior (paramRegion G hN) ∧ t ∈ Ioi 0 :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hnhds) eventually_mem_nhdsWithin
    obtain ⟨t, ht_int, ht_pos⟩ := hmem_gt.exists
    change 0 < t at ht_pos
    let w' : ParamSpace N := f t
    have hw'_min :=
      (edgeRelCond_le_iff G w' hN _).mp
        (mem_paramRegion_iff_edgeRelCond.mp (interior_subset ht_int)).2 e he
    have hrate : w'.rate = w.rate := ParamSpace.ofStepRate_rate _ _ _ _
    have hstep : w'.step = δ t := ParamSpace.ofStepRate_step _ _ _ _
    have htilde_eq' : tildeEdgeZFormula G w' hN e = tildeEdgeZFormula G w hN e := by
      rw [tildeEdgeZFormula_eq_sum_fEdgeCoeff, tildeEdgeZFormula_eq_sum_fEdgeCoeff]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hl_ne : l ≠ ⟨0, hN⟩ := fun h ↦
        (h ▸ hl).not_ge (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hs_eq : w'.step l = w.step l := by
        rw [hstep]; dsimp [δ]; exact Function.update_of_ne hl_ne _ _
      rw [fEdgeCoeff_def, fEdgeCoeff_def, hrate, hs_eq]
    have hz0_lt : zFormula G w hN ⟨0, hN⟩ < zFormula G w' hN ⟨0, hN⟩ := by
      rw [zFormula_zero_eq_sum_f1Coeff, zFormula_zero_eq_sum_f1Coeff]
      have hf_eq : ∀ l : Fin N, f1Coeff G w' hN l = f1Coeff G w hN l := fun l ↦ by
        rw [f1Coeff_def, f1Coeff_def, hrate]
      have hs0_lt : w.step ⟨0, hN⟩ < w'.step ⟨0, hN⟩ := by
        rw [hstep]; dsimp [δ]; rw [Function.update_self, max_eq_left ht_pos.le]; linarith
      refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
      · by_cases hl0 : l = ⟨0, hN⟩
        · subst hl0; rw [hf_eq]
          exact mul_le_mul_of_nonneg_left hs0_lt.le (f1Coeff_nonneg G w hN ⟨0, hN⟩)
        · have hs_eq : w'.step l = w.step l := by
            rw [hstep]; dsimp [δ]; exact Function.update_of_ne hl0 _ _
          rw [hf_eq l, hs_eq]
      · rw [hf_eq]; exact mul_lt_mul_of_pos_left hs0_lt (f1Coeff_zero_pos G w hN)
    have hlt_edge : edgeZFormula G w' hN e < zFormula G w' hN ⟨0, hN⟩ :=
      (tildeEdgeZFormula_lt_zFormula_zero_iff G w' hN e).mp
        ((htilde_eq'.trans htilde_eq).trans_lt hz0_lt)
    exact (not_le_of_gt hlt_edge) hw'_min
  · intro hw
    exact interior_maximal hS_sub (isOpen_edgeRelCond_gt_and_lt G hN) hw

/-- Explicit inequality description of $\mathrm{interior}(P_G)$. -/
theorem interior_paramRegion_eq {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    interior (paramRegion G hN) =
      { w : ParamSpace N |
        EdgeRelCond G w hN G.maximalEdges (· > ·) ∧
          EdgeRelCond G w hN G.minimalMissingEdges (· < ·) } := by
  ext w
  exact mem_interior_paramRegion_iff_edgeRelCond

private lemma eq_of_mem_minimal_of_mem_maximal_src {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} {eM em : DirectedEdge N} (hM : eM ∈ G.minimalMissingEdges)
    (hm : em ∈ G.maximalEdges) (hsrc : eM.src = em.src)
    (heq : edgeZFormula G w hN eM = edgeZFormula G w hN em) :
    zFormula G w hN eM.dst = 0 := by
  have hm_re := (DCGraph.mem_maximalEdges_iff_rightEnd.mp hm).1
  have hM_re := (DCGraph.mem_minimalMissingEdges_iff_rightEnd.mp hM).1
  have hdst_succ : eM.dst.val = em.dst.val + 1 := by rw [hM_re, hm_re, hsrc]
  have hsum := edgeZSum_of_src_eq_of_dst_eq_succ (zFormula G w hN) hsrc hdst_succ
  rw [← edgeZFormula_eq_edgeZSum, ← edgeZFormula_eq_edgeZSum] at hsum
  linarith

/-- Characterization of the closure of $P_G$: $w \in \overline{P_G}$ if and only if $(G, w)$
satisfies $(C_{m(G)}^\ge)$ and $(C_{M(G)}^\le)$. -/
theorem mem_closure_paramRegion_iff_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} :
    w ∈ closure (paramRegion G hN) ↔
      EdgeRelCond G w hN G.maximalEdges (· ≥ ·) ∧
        EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) := by
  let S : Set (ParamSpace N) := { w' |
    EdgeRelCond G w' hN G.maximalEdges (· ≥ ·) ∧
      EdgeRelCond G w' hN G.minimalMissingEdges (· ≤ ·) }
  have hP_sub : paramRegion G hN ⊆ S := fun _ hw ↦
    let ⟨h1, h2⟩ := mem_paramRegion_iff_edgeRelCond.mp hw
    ⟨edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) h1, h2⟩
  constructor
  · intro hw_cl
    exact closure_minimal hP_sub (isClosed_edgeRelCond_ge_and_le G hN) hw_cl
  · rintro ⟨hmax, hmin⟩
    classical
    let c : ℝ := (zFormula G w hN ⟨0, hN⟩)⁻¹
    have hc : 0 < c := inv_pos.mpr (zFormula_zero_pos G w hN)
    let w₀ : ParamSpace N := w.scaleLoc c hc
    have hz0_one : zFormula G w₀ hN ⟨0, hN⟩ = 1 := by
      rw [zFormula_scaleLoc, inv_mul_cancel₀ (zFormula_zero_pos G w hN).ne']
    have hmax₀ : EdgeRelCond G w₀ hN G.maximalEdges (· ≥ ·) :=
      (edgeRelCond_scaleLoc_ge G c hc w hN G.maximalEdges).mpr hmax
    have hmin₀ : EdgeRelCond G w₀ hN G.minimalMissingEdges (· ≤ ·) :=
      (edgeRelCond_scaleLoc_le G c hc w hN G.minimalMissingEdges).mpr hmin
    have hz_pos : ∀ k : Fin N, 0 < zFormula G w₀ hN k := zFormula_pos_of_edgeRelCond hmax₀ hmin₀
    let A_M_eq : Finset (DirectedEdge N) :=
      G.minimalMissingEdges.filter fun e ↦ edgeZFormula G w₀ hN e = 1
    let A_m_eq : Finset (DirectedEdge N) :=
      G.maximalEdges.filter fun e ↦ edgeZFormula G w₀ hN e = 1
    let A : Finset (DirectedEdge N) := A_M_eq ∪ A_m_eq
    have hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N)) := by
      intro e₁ he₁ e₂ he₂ hsrc
      rw [Finset.mem_coe, Finset.mem_union] at he₁ he₂
      rcases he₁ with hM₁ | hm₁ <;> rcases he₂ with hM₂ | hm₂
      · exact G.src_injective_on_minimalMissingEdges
          (Finset.mem_filter.mp hM₁).1 (Finset.mem_filter.mp hM₂).1 hsrc
      · exfalso
        have h1 := Finset.mem_filter.mp hM₁
        have h2 := Finset.mem_filter.mp hm₂
        exact (hz_pos e₁.dst).ne'
          (eq_of_mem_minimal_of_mem_maximal_src h1.1 h2.1 hsrc (h1.2.trans h2.2.symm))
      · exfalso
        have h1 := Finset.mem_filter.mp hm₁
        have h2 := Finset.mem_filter.mp hM₂
        exact (hz_pos e₂.dst).ne'
          (eq_of_mem_minimal_of_mem_maximal_src h2.1 h1.1 hsrc.symm (h2.2.trans h1.2.symm))
      · exact G.src_injective_on_maximalEdges
          (Finset.mem_filter.mp hm₁).1 (Finset.mem_filter.mp hm₂).1 hsrc
    let c_rhs : ℝ → DirectedEdge N → ℝ := fun t e ↦ if e ∈ A_M_eq then 1 else 1 - t
    let d : ℝ → Fin N → ℝ := fun t ↦ solveStepRaw G hN A w₀.rate 1 (c_rhs t) w₀.step
    have hd0 : d 0 = w₀.step := by
      symm
      refine (eq_solveStepRaw_iff G hN hInj (w₀.rate_pos ⟨0, hN⟩)
        (fun m ↦ (w₀.rate_pos m).le) 1 (c_rhs 0) w₀.step w₀.step).mp
        ⟨fun _ _ _ ↦ rfl, ?_, fun e heA ↦ ?_⟩
      · simpa only [← f1Coeff_def, ← zFormula_zero_eq_sum_f1Coeff] using hz0_one
      · have htilde : (∑ l : Fin N with e.src < l, fEdgeCoeffRaw G w₀.rate e l * w₀.step l) =
            tildeEdgeZFormula G w₀ hN e := by
          simpa only [fEdgeCoeff_def] using (tildeEdgeZFormula_eq_sum_fEdgeCoeff G w₀ hN e).symm
        have heq1 : edgeZFormula G w₀ hN e = zFormula G w₀ hN ⟨0, hN⟩ := by
          rw [hz0_one]
          rcases Finset.mem_union.mp heA with hM | hm
          · exact (Finset.mem_filter.mp hM).2
          · exact (Finset.mem_filter.mp hm).2
        rw [htilde, (tildeEdgeZFormula_eq_zFormula_zero_iff G w₀ hN e).mpr heq1, hz0_one]
        dsimp [c_rhs]
        split_ifs <;> ring
    have hd_cont : Continuous d := by
      let Φ : ℝ → (Fin N → ℝ) × ℝ × (DirectedEdge N → ℝ) × (Fin N → ℝ) :=
        fun t ↦ (w₀.rate, 1, c_rhs t, w₀.step)
      have hΦ_cont : Continuous Φ := by
        refine continuous_const.prodMk (continuous_const.prodMk ?_)
        refine (continuous_pi fun e ↦ ?_).prodMk continuous_const
        dsimp [c_rhs]
        split_ifs
        · exact continuous_const
        · exact continuous_const.sub continuous_id
      exact (continuousOn_solveStepRaw G hN A).comp_continuous hΦ_cont
        fun _ ↦ ⟨w₀.rate_pos ⟨0, hN⟩, fun m ↦ (w₀.rate_pos m).le⟩
    have hw_pos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ l : Fin N, 0 < d t l := by
      refine Filter.eventually_all.mpr fun l ↦ ?_
      have hl_cont : Continuous (fun t : ℝ ↦ d t l) := (continuous_apply l).comp hd_cont
      have hl0 : 0 < d 0 l := by rw [hd0]; exact w₀.step_pos l
      exact hl_cont.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hl0
    let wPerturb : ℝ → ParamSpace N := fun t ↦
      if ht : ∀ l : Fin N, 0 < d t l then
        ParamSpace.ofStepRate (d t) w₀.rate ht w₀.rate_pos
      else w₀
    have hw_tend : Tendsto wPerturb (𝓝 (0 : ℝ)) (𝓝 w₀) := by
      rw [tendsto_subtype_rng]
      have hev_val : (fun t : ℝ ↦ (wPerturb t).val) =ᶠ[𝓝 (0 : ℝ)]
          fun t ↦ (partialSumDist (d t), w₀.rate) := by
        filter_upwards [hw_pos_ev] with t ht
        dsimp [wPerturb]
        rw [dite_eq_left ht, ParamSpace.ofStepRate_def]
      refine Tendsto.congr' hev_val.symm ?_
      have hc_val : Continuous (fun t : ℝ ↦ (partialSumDist (d t), w₀.rate)) :=
        (continuous_partialSumDist.comp hd_cont).prodMk continuous_const
      have h0_val : (partialSumDist (d 0), w₀.rate) = w₀.val := by
        rw [hd0, w₀.partialSumDist_step, ParamSpace.loc_def, ParamSpace.rate_def]
      simpa only [h0_val] using (hc_val.continuousAt (x := (0 : ℝ))).tendsto
    have hw_tend_pos : Tendsto wPerturb (𝓝[>] (0 : ℝ)) (𝓝 w₀) :=
      hw_tend.mono_left nhdsWithin_le_nhds
    have hmem_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), wPerturb t ∈ paramRegion G hN := by
      have hev_max : ∀ e : DirectedEdge N, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          e ∈ G.maximalEdges →
            edgeZFormula G (wPerturb t) hN e < zFormula G (wPerturb t) hN ⟨0, hN⟩ := by
        intro e
        by_cases he : e ∈ G.maximalEdges
        · by_cases he_eq : e ∈ A_m_eq
          · filter_upwards [hw_pos_ev.filter_mono nhdsWithin_le_nhds,
              eventually_mem_nhdsWithin] with t ht_d ht_pos
            change 0 < t at ht_pos
            have heA : e ∈ A := Finset.mem_union_right _ he_eq
            have he_nM : e ∉ A_M_eq := fun hM ↦
              (Finset.disjoint_left.mp G.disjoint_edges_minimalMissingEdges)
                (G.maximalEdges_subset_edges he) (Finset.mem_filter.mp hM).1
            have hsol := zRaw_and_tildeEdgeZRaw_solveStepRaw G hN hInj (w₀.rate_pos ⟨0, hN⟩)
              (fun m ↦ (w₀.rate_pos m).le) 1 (c_rhs t) w₀.step
            have hw_eq : wPerturb t = ParamSpace.ofStepRate (d t) w₀.rate ht_d w₀.rate_pos := by
              dsimp [wPerturb]; rw [dite_eq_left ht_d]
            intro _
            rw [← tildeEdgeZFormula_lt_zFormula_zero_iff, hw_eq, tildeEdgeZFormula_def,
              ParamSpace.ofStepRate_loc, ParamSpace.ofStepRate_rate, zFormula_ofStepRate]
            rw [hsol.1, hsol.2 e heA]
            dsimp [c_rhs]
            rw [ite_eq_right he_nM]
            linarith
          · have hlt0 : edgeZFormula G w₀ hN e < zFormula G w₀ hN ⟨0, hN⟩ := by
              have hle := (edgeRelCond_ge_iff G w₀ hN _).mp hmax₀ e he
              have hne : edgeZFormula G w₀ hN e ≠ 1 := fun h1 ↦
                he_eq (Finset.mem_filter.mpr ⟨he, h1⟩)
              rw [hz0_one] at hle ⊢
              exact lt_of_le_of_ne hle hne
            have hev_lt := ((continuous_edgeZFormula G hN e).continuousAt.tendsto.comp
              hw_tend_pos).eventually_lt
              ((continuous_zFormula G hN ⟨0, hN⟩).continuousAt.tendsto.comp hw_tend_pos) hlt0
            exact hev_lt.mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ absurd h he
      have hev_min : ∀ e : DirectedEdge N, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          e ∈ G.minimalMissingEdges →
            zFormula G (wPerturb t) hN ⟨0, hN⟩ ≤ edgeZFormula G (wPerturb t) hN e := by
        intro e
        by_cases he : e ∈ G.minimalMissingEdges
        · by_cases he_eq : e ∈ A_M_eq
          · filter_upwards [hw_pos_ev.filter_mono nhdsWithin_le_nhds] with t ht_d _
            have heA : e ∈ A := Finset.mem_union_left _ he_eq
            have hsol := zRaw_and_tildeEdgeZRaw_solveStepRaw G hN hInj (w₀.rate_pos ⟨0, hN⟩)
              (fun m ↦ (w₀.rate_pos m).le) 1 (c_rhs t) w₀.step
            have hw_eq : wPerturb t = ParamSpace.ofStepRate (d t) w₀.rate ht_d w₀.rate_pos := by
              dsimp [wPerturb]; rw [dite_eq_left ht_d]
            have htilde_eq : tildeEdgeZFormula G (wPerturb t) hN e =
                zFormula G (wPerturb t) hN ⟨0, hN⟩ := by
              rw [hw_eq, tildeEdgeZFormula_def, ParamSpace.ofStepRate_loc,
                ParamSpace.ofStepRate_rate, zFormula_ofStepRate, hsol.1, hsol.2 e heA]
              dsimp [c_rhs]
              rw [ite_eq_left he_eq]
            exact ((tildeEdgeZFormula_eq_zFormula_zero_iff G (wPerturb t) hN e).mp
              htilde_eq).symm.le
          · have hlt0 : zFormula G w₀ hN ⟨0, hN⟩ < edgeZFormula G w₀ hN e := by
              have hle := (edgeRelCond_le_iff G w₀ hN _).mp hmin₀ e he
              have hne : edgeZFormula G w₀ hN e ≠ 1 := fun h1 ↦
                he_eq (Finset.mem_filter.mpr ⟨he, h1⟩)
              rw [hz0_one] at hle ⊢
              exact lt_of_le_of_ne hle hne.symm
            have hev_lt := ((continuous_zFormula G hN ⟨0, hN⟩).continuousAt.tendsto.comp
              hw_tend_pos).eventually_lt
              ((continuous_edgeZFormula G hN e).continuousAt.tendsto.comp hw_tend_pos) hlt0
            exact hev_lt.mono fun _ h _ ↦ h.le
        · exact Eventually.of_forall fun _ h ↦ absurd h he
      filter_upwards [Filter.eventually_all.mpr hev_max,
        Filter.eventually_all.mpr hev_min] with t ht_max ht_min
      rw [mem_paramRegion_iff_edgeRelCond, edgeRelCond_gt_iff, edgeRelCond_le_iff]
      exact ⟨ht_max, ht_min⟩
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
    have hback_tend : Tendsto (fun t : ℝ ↦ (wPerturb t).scaleLoc c⁻¹ hc_inv)
        (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have hw_eq : w₀.scaleLoc c⁻¹ hc_inv = w := by
        rw [ParamSpace.scaleLoc_scaleLoc]
        have hmul : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
        apply ParamSpace.ext
        · rw [ParamSpace.scaleLoc_loc, hmul, one_smul]
        · rw [ParamSpace.scaleLoc_rate]
      rw [← hw_eq]
      exact (ParamSpace.continuous_scaleLoc continuous_const (fun _ ↦ hc_inv)
        continuous_id).continuousAt.tendsto.comp hw_tend_pos
    have hback_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (wPerturb t).scaleLoc c⁻¹ hc_inv ∈ paramRegion G hN :=
      hmem_ev.mono fun _ ht ↦ (scaleLoc_mem_paramRegion_iff hc_inv).mpr ht
    exact mem_closure_of_tendsto hback_tend hback_mem

/-- Explicit inequality description of $\overline{P_G}$. -/
theorem closure_paramRegion_eq {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    closure (paramRegion G hN) =
      { w : ParamSpace N |
        EdgeRelCond G w hN G.maximalEdges (· ≥ ·) ∧
          EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) } := by
  ext w
  exact mem_closure_paramRegion_iff_edgeRelCond

/-- Characterization of the boundary $\partial P_G$: $w \in \partial P_G$ if and only if $(G, w)$
satisfies $(C_{m(G)}^\ge)$, $(C_{M(G)}^\le)$, and $z_1^{(G)}(w) = Z_e^{(G)}(w)$ for some edge
$e \in m(G) \cup M(G)$. -/
theorem mem_frontier_paramRegion_iff_edgeRelCond {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} :
    w ∈ frontier (paramRegion G hN) ↔
      EdgeRelCond G w hN G.maximalEdges (· ≥ ·) ∧
        EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) ∧
        ∃ e ∈ G.maximalEdges ∪ G.minimalMissingEdges,
          zFormula G w hN ⟨0, hN⟩ = edgeZFormula G w hN e := by
  rw [show w ∈ frontier (paramRegion G hN) ↔
      w ∈ closure (paramRegion G hN) ∧ w ∉ interior (paramRegion G hN) from Iff.rfl,
    mem_closure_paramRegion_iff_edgeRelCond, mem_interior_paramRegion_iff_edgeRelCond]
  constructor
  · rintro ⟨⟨hmax, hmin⟩, hnint⟩
    refine ⟨hmax, hmin, ?_⟩
    by_contra! hne
    apply hnint
    rw [edgeRelCond_gt_iff, edgeRelCond_lt_iff]
    rw [edgeRelCond_ge_iff] at hmax
    rw [edgeRelCond_le_iff] at hmin
    refine ⟨fun e he ↦ lt_of_le_of_ne (hmax e he) ?_, fun e he ↦ lt_of_le_of_ne (hmin e he) ?_⟩
    · exact (hne e (Finset.mem_union_left _ he)).symm
    · exact hne e (Finset.mem_union_right _ he)
  · rintro ⟨hmax, hmin, e, he, heq⟩
    refine ⟨⟨hmax, hmin⟩, fun ⟨hgt, hlt⟩ ↦ ?_⟩
    rw [edgeRelCond_gt_iff] at hgt
    rw [edgeRelCond_lt_iff] at hlt
    rcases Finset.mem_union.mp he with hem | heM
    · exact (hgt e hem).ne heq.symm
    · exact (hlt e heM).ne heq

/-- Explicit boundary description of $\partial P_G$. -/
theorem frontier_paramRegion_eq {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    frontier (paramRegion G hN) =
      { w : ParamSpace N |
        EdgeRelCond G w hN G.maximalEdges (· ≥ ·) ∧
          EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·) ∧
          ∃ e ∈ G.maximalEdges ∪ G.minimalMissingEdges,
            zFormula G w hN ⟨0, hN⟩ = edgeZFormula G w hN e } := by
  ext w
  exact mem_frontier_paramRegion_iff_edgeRelCond

end InteriorClosureFrontier

/-! ### 3. Common boundaries $\partial P_{G_1} \cap \partial P_{G_2}$ -/

section CommonBoundary

/-- When `symmDiff G₁.edges G₂.edges` is an antichain for the nesting order, the three sets
`symmDiff G₁.edges G₂.edges`, `G₁.maximalEdges ∩ G₂.edges`, and `G₁.minimalMissingEdges \ G₂.edges`
partition `G₁.maximalEdges ∪ G₁.minimalMissingEdges`. -/
theorem maximalEdges_union_minimalMissingEdges_eq_of_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N}
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    G₁.maximalEdges ∪ G₁.minimalMissingEdges =
      symmDiff G₁.edges G₂.edges ∪ (G₁.maximalEdges ∩ G₂.edges) ∪
        (G₁.minimalMissingEdges \ G₂.edges) ∧
      Disjoint (symmDiff G₁.edges G₂.edges) (G₁.maximalEdges ∩ G₂.edges) ∧
      Disjoint (symmDiff G₁.edges G₂.edges) (G₁.minimalMissingEdges \ G₂.edges) ∧
      Disjoint (G₁.maximalEdges ∩ G₂.edges) (G₁.minimalMissingEdges \ G₂.edges) := by
  obtain ⟨hmax_sub, hmin_sub⟩ := (sdiff_subset_maximal_minimal_iff_isAntichain G₁ G₂).mpr hanti
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (hm | hM)
      · have he₁ : e ∈ G₁.edges := G₁.maximalEdges_subset_edges hm
        by_cases he₂ : e ∈ G₂.edges
        · exact Or.inl (Or.inr ⟨hm, he₂⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨he₁, he₂⟩))
      · have he₁ : e ∉ G₁.edges := (DCGraph.mem_minimalMissingEdges_iff.mp hM).1
        by_cases he₂ : e ∈ G₂.edges
        · exact Or.inl (Or.inl (Or.inr ⟨he₂, he₁⟩))
        · exact Or.inr ⟨hM, he₂⟩
    · rintro ((h | ⟨hm, _⟩) | ⟨hM, _⟩)
      · rcases h with h₁ | h₂
        · exact Or.inl (hmax_sub (Finset.mem_sdiff.mpr h₁))
        · exact Or.inr (hmin_sub (Finset.mem_sdiff.mpr h₂))
      · exact Or.inl hm
      · exact Or.inr hM
  · refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rw [Finset.mem_symmDiff] at he₁
    rw [Finset.mem_inter] at he₂
    rcases he₁ with ⟨_, hn₂⟩ | ⟨_, hn₁⟩
    · exact hn₂ he₂.2
    · exact hn₁ (G₁.maximalEdges_subset_edges he₂.1)
  · refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rw [Finset.mem_symmDiff] at he₁
    rw [Finset.mem_sdiff] at he₂
    rcases he₁ with ⟨h₁, _⟩ | ⟨h₂, _⟩
    · exact (DCGraph.mem_minimalMissingEdges_iff.mp he₂.1).1 h₁
    · exact he₂.2 h₂
  · refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    exact (Finset.mem_sdiff.mp he₂).2 (Finset.mem_inter.mp he₁).2

private lemma rightEnd_val_diff_le_one_of_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N}
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)))
    (i : Fin N) :
    (G₁.rightEnd i = G₂.rightEnd i) ∨
      ((G₂.rightEnd i).val = (G₁.rightEnd i).val + 1 ∧
        ∃ h : i < G₂.rightEnd i, DirectedEdge.mk' i (G₂.rightEnd i) h ∈
          symmDiff G₁.edges G₂.edges) ∨
      ((G₁.rightEnd i).val = (G₂.rightEnd i).val + 1 ∧
        ∃ h : i < G₁.rightEnd i, DirectedEdge.mk' i (G₁.rightEnd i) h ∈
          symmDiff G₁.edges G₂.edges) := by
  rcases lt_trichotomy (G₁.rightEnd i) (G₂.rightEnd i) with hlt | heq | hgt
  · right; left
    have hi_lt : i < G₂.rightEnd i := (G₁.le_rightEnd i).trans_lt hlt
    let e := DirectedEdge.mk' i (G₂.rightEnd i) hi_lt
    have he₂ : e ∈ G₂.edges := by
      rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
    have he₁ : e ∉ G₁.edges := by
      rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
      exact not_le_of_gt hlt
    have he_min : e ∈ G₁.minimalMissingEdges :=
      ((sdiff_subset_maximal_minimal_iff_isAntichain G₁ G₂).mpr hanti).2
        (Finset.mem_sdiff.mpr ⟨he₂, he₁⟩)
    have hm1 := (DCGraph.mem_minimalMissingEdges_iff_rightEnd.mp he_min).1
    rw [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at hm1
    exact ⟨hm1, hi_lt, Finset.mem_symmDiff.mpr (Or.inr ⟨he₂, he₁⟩)⟩
  · exact Or.inl heq
  · right; right
    have hi_lt : i < G₁.rightEnd i := (G₂.le_rightEnd i).trans_lt hgt
    let e := DirectedEdge.mk' i (G₁.rightEnd i) hi_lt
    have he₁ : e ∈ G₁.edges := by
      rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
    have he₂ : e ∉ G₂.edges := by
      rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
      exact not_le_of_gt hgt
    have hanti' : IsAntichain (· ≤ ·) (symmDiff G₂.edges G₁.edges : Set (DirectedEdge N)) := by
      rwa [symmDiff_comm]
    have he_min : e ∈ G₂.minimalMissingEdges :=
      ((sdiff_subset_maximal_minimal_iff_isAntichain G₂ G₁).mpr hanti').2
        (Finset.mem_sdiff.mpr ⟨he₁, he₂⟩)
    have hm1 := (DCGraph.mem_minimalMissingEdges_iff_rightEnd.mp he_min).1
    rw [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at hm1
    exact ⟨hm1, hi_lt, Finset.mem_symmDiff.mpr (Or.inl ⟨he₁, he₂⟩)⟩

/-- Characterization of the common boundary $\partial P_{G_1} \cap \partial P_{G_2}$ when
$G_1 \neq G_2$ and $E(G_1) \Delta E(G_2)$ is an antichain. -/
theorem mem_frontier_inter_iff_edgeRelCond {N : ℕ} {G₁ G₂ : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hne : G₁ ≠ G₂)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    w ∈ frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN) ↔
      EdgeRelCond G₁ w hN (symmDiff G₁.edges G₂.edges) (· = ·) ∧
        EdgeRelCond G₁ w hN (G₁.maximalEdges ∩ G₂.edges) (· ≥ ·) ∧
        EdgeRelCond G₁ w hN (G₁.minimalMissingEdges \ G₂.edges) (· ≤ ·) := by
  have hanti' : IsAntichain (· ≤ ·) (symmDiff G₂.edges G₁.edges : Set (DirectedEdge N)) := by
    rwa [symmDiff_comm]
  obtain ⟨hmax_sub₁, hmin_sub₁⟩ := (sdiff_subset_maximal_minimal_iff_isAntichain G₁ G₂).mpr hanti
  obtain ⟨hmax_sub₂, hmin_sub₂⟩ := (sdiff_subset_maximal_minimal_iff_isAntichain G₂ G₁).mpr hanti'
  constructor
  · rintro ⟨hw₁, hw₂⟩
    obtain ⟨hmax₁, hmin₁, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp hw₁
    obtain ⟨hmax₂, hmin₂, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp hw₂
    have hz₁ : ∀ i : Fin N, zFormula G₁ w hN i = zParam w hN i :=
      zFormula_eq_zParam_of_edgeRelCond hmax₁ hmin₁
    have hz₂ : ∀ i : Fin N, zFormula G₂ w hN i = zParam w hN i :=
      zFormula_eq_zParam_of_edgeRelCond hmax₂ hmin₂
    have hz0 : zFormula G₁ w hN ⟨0, hN⟩ = zFormula G₂ w hN ⟨0, hN⟩ :=
      (hz₁ ⟨0, hN⟩).trans (hz₂ ⟨0, hN⟩).symm
    have hez : ∀ e : DirectedEdge N, edgeZFormula G₁ w hN e = edgeZFormula G₂ w hN e := fun e ↦ by
      rw [edgeZFormula_eq_sum, edgeZFormula_eq_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (hz₁ l).trans (hz₂ l).symm
    rw [edgeRelCond_ge_iff] at hmax₁ hmax₂
    rw [edgeRelCond_le_iff] at hmin₁ hmin₂
    refine ⟨?_,
      edgeRelCond_mono_set Finset.inter_subset_left ((edgeRelCond_ge_iff _ _ _ _).mpr hmax₁),
      edgeRelCond_mono_set Finset.sdiff_subset ((edgeRelCond_le_iff _ _ _ _).mpr hmin₁)⟩
    rw [edgeRelCond_eq_iff]
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨he₁, he₂⟩ | ⟨he₂, he₁⟩
    · have h1 : edgeZFormula G₁ w hN e ≤ zFormula G₁ w hN ⟨0, hN⟩ :=
        hmax₁ e (hmax_sub₁ (Finset.mem_sdiff.mpr ⟨he₁, he₂⟩))
      have h2 : zFormula G₂ w hN ⟨0, hN⟩ ≤ edgeZFormula G₂ w hN e :=
        hmin₂ e (hmin_sub₂ (Finset.mem_sdiff.mpr ⟨he₁, he₂⟩))
      rw [← hz0, ← hez e] at h2
      exact le_antisymm h2 h1
    · have h1 : zFormula G₁ w hN ⟨0, hN⟩ ≤ edgeZFormula G₁ w hN e :=
        hmin₁ e (hmin_sub₁ (Finset.mem_sdiff.mpr ⟨he₂, he₁⟩))
      have h2 : edgeZFormula G₂ w hN e ≤ zFormula G₂ w hN ⟨0, hN⟩ :=
        hmax₂ e (hmax_sub₂ (Finset.mem_sdiff.mpr ⟨he₂, he₁⟩))
      rw [← hz0, ← hez e] at h2
      exact le_antisymm h1 h2
  · rintro ⟨heq, hge, hle⟩
    rw [edgeRelCond_eq_iff] at heq
    rw [edgeRelCond_ge_iff] at hge
    rw [edgeRelCond_le_iff] at hle
    have hmax₁ : EdgeRelCond G₁ w hN G₁.maximalEdges (· ≥ ·) := by
      rw [edgeRelCond_ge_iff]
      intro e he
      by_cases he₂ : e ∈ G₂.edges
      · exact hge e (Finset.mem_inter.mpr ⟨he, he₂⟩)
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inl ⟨G₁.maximalEdges_subset_edges he, he₂⟩))).symm.le
    have hmin₁ : EdgeRelCond G₁ w hN G₁.minimalMissingEdges (· ≤ ·) := by
      rw [edgeRelCond_le_iff]
      intro e he
      by_cases he₂ : e ∈ G₂.edges
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inr ⟨he₂, (DCGraph.mem_minimalMissingEdges_iff.mp he).1⟩))).le
      · exact hle e (Finset.mem_sdiff.mpr ⟨he, he₂⟩)
    have hsym_ne : (symmDiff G₁.edges G₂.edges).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      apply DCGraph.ext
      exact Finset.symmDiff_eq_empty.mp hemp
    obtain ⟨e₀, he₀⟩ := hsym_ne
    have hpart := (maximalEdges_union_minimalMissingEdges_eq_of_isAntichain hanti).1
    have he₀_mem : e₀ ∈ G₁.maximalEdges ∪ G₁.minimalMissingEdges := by
      rw [hpart]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ he₀)
    have hw₁ : w ∈ frontier (paramRegion G₁ hN) :=
      mem_frontier_paramRegion_iff_edgeRelCond.mpr ⟨hmax₁, hmin₁, e₀, he₀_mem, heq e₀ he₀⟩
    have hnn₁ : ∀ k : Fin N, 0 ≤ zFormula G₁ w hN k :=
      zFormula_nonneg_of_edgeRelCond hmax₁ hmin₁
    let tVec : Fin N → ℝ := partialSumDist (zFormula G₁ w hN)
    have ht_sum : ∀ k : Fin N, (∑ l : Fin N with l ≤ k, zFormula G₁ w hN l) = tVec k :=
      fun k ↦ (partialSumDist_def _ k).symm
    have ht_zero : zFormula G₁ w hN ⟨0, hN⟩ = tVec ⟨0, hN⟩ :=
      (partialSumDist_mk_zero hN (zFormula G₁ w hN)).symm
    have hsys₂ : IsLinearSystemSol G₂ w hN (zFormula G₁ w hN) := by
      rw [isLinearSystemSol_iff]
      intro i
      have hsys₁ := isLinearSystemSol_iff.mp (isLinearSystemSol_zFormula G₁ w hN) i
      simp_rw [ht_sum, ht_zero] at hsys₁ ⊢
      rw [hsys₁]
      rcases rightEnd_val_diff_le_one_of_isAntichain hanti i with hre | ⟨hsucc, _, he_mem⟩ |
          ⟨hsucc, _, he_mem⟩
      · rw [hre]
      · have hins : (Finset.univ.filter fun j : Fin N ↦ j ≤ G₂.rightEnd i) =
            insert (G₂.rightEnd i) (Finset.univ.filter fun j : Fin N ↦ j ≤ G₁.rightEnd i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]
          omega
        have hnot : G₂.rightEnd i ∉ Finset.univ.filter (fun j : Fin N ↦ j ≤ G₁.rightEnd i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          omega
        have hextra : tVec i - tVec (G₂.rightEnd i) + tVec ⟨0, hN⟩ = 0 := by
          have heq_e := heq _ he_mem
          rw [edgeZFormula_eq_edgeZSum, edgeZSum_eq_partialSumDist_sub] at heq_e
          simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at heq_e
          rw [ht_zero] at heq_e
          change tVec ⟨0, hN⟩ = tVec (G₂.rightEnd i) - tVec i at heq_e
          linarith
        rw [hins, Finset.sum_insert hnot, hextra, mul_zero, zero_add]
      · have hins : (Finset.univ.filter fun j : Fin N ↦ j ≤ G₁.rightEnd i) =
            insert (G₁.rightEnd i) (Finset.univ.filter fun j : Fin N ↦ j ≤ G₂.rightEnd i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]
          omega
        have hnot : G₁.rightEnd i ∉ Finset.univ.filter (fun j : Fin N ↦ j ≤ G₂.rightEnd i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          omega
        have hextra : tVec i - tVec (G₁.rightEnd i) + tVec ⟨0, hN⟩ = 0 := by
          have heq_e := heq _ he_mem
          rw [edgeZFormula_eq_edgeZSum, edgeZSum_eq_partialSumDist_sub] at heq_e
          simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at heq_e
          rw [ht_zero] at heq_e
          change tVec ⟨0, hN⟩ = tVec (G₁.rightEnd i) - tVec i at heq_e
          linarith
        rw [hins, Finset.sum_insert hnot, hextra, mul_zero, zero_add]
    have hz_eq : zFormula G₁ w hN = zFormula G₂ w hN :=
      (isLinearSystemSol_iff_eq_zFormula G₂ w hN _).mp hsys₂
    have hez : ∀ e : DirectedEdge N, edgeZFormula G₁ w hN e = edgeZFormula G₂ w hN e := fun e ↦ by
      rw [edgeZFormula_eq_sum, edgeZFormula_eq_sum, hz_eq]
    have hmax₂ : EdgeRelCond G₂ w hN G₂.maximalEdges (· ≥ ·) := by
      rw [edgeRelCond_ge_iff]
      intro e he
      rw [← hz_eq, ← hez e]
      by_cases he₁ : e ∈ G₁.edges
      · exact edgeZFormula_le_zFormula_zero_of_mem_edges hmax₁ hnn₁ he₁
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inr ⟨G₂.maximalEdges_subset_edges he, he₁⟩))).symm.le
    have hmin₂ : EdgeRelCond G₂ w hN G₂.minimalMissingEdges (· ≤ ·) := by
      rw [edgeRelCond_le_iff]
      intro e he
      rw [← hz_eq, ← hez e]
      by_cases he₁ : e ∈ G₁.edges
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inl ⟨he₁, (DCGraph.mem_minimalMissingEdges_iff.mp he).1⟩))).le
      · exact zFormula_zero_le_edgeZFormula_of_notMem_edges hmin₁ hnn₁ he₁
    have he₀_mem₂ : e₀ ∈ G₂.maximalEdges ∪ G₂.minimalMissingEdges := by
      rw [Finset.mem_symmDiff] at he₀
      rcases he₀ with h1 | h2
      · exact Finset.mem_union_right _ (hmin_sub₂ (Finset.mem_sdiff.mpr h1))
      · exact Finset.mem_union_left _ (hmax_sub₂ (Finset.mem_sdiff.mpr h2))
    have hw₂ : w ∈ frontier (paramRegion G₂ hN) :=
      mem_frontier_paramRegion_iff_edgeRelCond.mpr
        ⟨hmax₂, hmin₂, e₀, he₀_mem₂, by rw [← hz_eq, ← hez e₀]; exact heq e₀ he₀⟩
    exact ⟨hw₁, hw₂⟩

/-- Normalized characterization of $\partial P_{G_1} \cap \partial P_{G_2} \cap \{z_1 = 1\}$
when $G_1 \neq G_2$ and $E(G_1) \Delta E(G_2)$ is an antichain. -/
theorem mem_frontier_inter_unitSpeed_iff_edgeRelCond {N : ℕ} {G₁ G₂ : DCGraph N}
    {w : ParamSpace N} {hN : 0 < N} (hne : G₁ ≠ G₂)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    w ∈ frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN) ∧
        zParam w hN ⟨0, hN⟩ = 1 ↔
      EdgeRelCond G₁ w hN (symmDiff G₁.edges G₂.edges) (· = ·) ∧
        EdgeRelCond G₁ w hN (G₁.maximalEdges ∩ G₂.edges) (· ≥ ·) ∧
        EdgeRelCond G₁ w hN (G₁.minimalMissingEdges \ G₂.edges) (· ≤ ·) ∧
        zFormula G₁ w hN ⟨0, hN⟩ = 1 := by
  rw [mem_frontier_inter_iff_edgeRelCond hne hanti]
  constructor
  · rintro ⟨⟨heq, hge, hle⟩, hz1⟩
    rw [edgeRelCond_eq_iff] at heq
    rw [edgeRelCond_ge_iff] at hge
    rw [edgeRelCond_le_iff] at hle
    have hmax₁ : EdgeRelCond G₁ w hN G₁.maximalEdges (· ≥ ·) := by
      rw [edgeRelCond_ge_iff]
      intro e he
      by_cases he₂ : e ∈ G₂.edges
      · exact hge e (Finset.mem_inter.mpr ⟨he, he₂⟩)
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inl ⟨G₁.maximalEdges_subset_edges he, he₂⟩))).symm.le
    have hmin₁ : EdgeRelCond G₁ w hN G₁.minimalMissingEdges (· ≤ ·) := by
      rw [edgeRelCond_le_iff]
      intro e he
      by_cases he₂ : e ∈ G₂.edges
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inr ⟨he₂, (DCGraph.mem_minimalMissingEdges_iff.mp he).1⟩))).le
      · exact hle e (Finset.mem_sdiff.mpr ⟨he, he₂⟩)
    rw [← zFormula_eq_zParam_of_edgeRelCond hmax₁ hmin₁ ⟨0, hN⟩] at hz1
    exact ⟨(edgeRelCond_eq_iff _ _ _ _).mpr heq, (edgeRelCond_ge_iff _ _ _ _).mpr hge,
      (edgeRelCond_le_iff _ _ _ _).mpr hle, hz1⟩
  · rintro ⟨heq, hge, hle, hz1⟩
    rw [edgeRelCond_eq_iff] at heq
    rw [edgeRelCond_ge_iff] at hge
    rw [edgeRelCond_le_iff] at hle
    have hmax₁ : EdgeRelCond G₁ w hN G₁.maximalEdges (· ≥ ·) := by
      rw [edgeRelCond_ge_iff]
      intro e he
      by_cases he₂ : e ∈ G₂.edges
      · exact hge e (Finset.mem_inter.mpr ⟨he, he₂⟩)
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inl ⟨G₁.maximalEdges_subset_edges he, he₂⟩))).symm.le
    have hmin₁ : EdgeRelCond G₁ w hN G₁.minimalMissingEdges (· ≤ ·) := by
      rw [edgeRelCond_le_iff]
      intro e he
      by_cases he₂ : e ∈ G₂.edges
      · exact (heq e (Finset.mem_symmDiff.mpr
          (Or.inr ⟨he₂, (DCGraph.mem_minimalMissingEdges_iff.mp he).1⟩))).le
      · exact hle e (Finset.mem_sdiff.mpr ⟨he, he₂⟩)
    rw [zFormula_eq_zParam_of_edgeRelCond hmax₁ hmin₁ ⟨0, hN⟩] at hz1
    exact ⟨⟨(edgeRelCond_eq_iff _ _ _ _).mpr heq, (edgeRelCond_ge_iff _ _ _ _).mpr hge,
      (edgeRelCond_le_iff _ _ _ _).mpr hle⟩, hz1⟩

end CommonBoundary

end Papers.arxiv_2504_00301

end
