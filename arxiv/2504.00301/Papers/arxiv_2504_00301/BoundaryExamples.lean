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

public import Papers.arxiv_2504_00301.Adjacency

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary Equations, Hasse Diagram ($N = 3$), and Errata Witnesses

This module formalizes Section 5.3 (`\label{ex:completeboundary}`, `main.tex` lines 1647–1673)
and Figure 3 (`HasseN=3.pdf`, `main.tex` lines
244–249) of `arXiv:2504.00301` under standard Lean axioms, together with explicit Case 1 errata
witnesses for `main.tex` lines 247 and 1672:

1. **Complete-graph boundary (Example 5.8)**: `mem_paramRegion_complete_iff`.
2. **Line-graph boundary (Example 5.9)**: `tildeEdgeZFormula_line_adj`,
   `tildeEdgeZFormula_line_skip`, and `mem_paramRegion_line_iff`.
3. **Three-rule Stanley lattice and Hasse polynomials (Example 5.10, Figure 3)**:
   the five graphs `dc3Top`, `dc3Mid`, `dc3Left`, `dc3Right`, `dc3Bot`, classification
   `eq_dc3_cases`, covering relations, the five Hasse polynomials `hassePoly*`, proportionality
   identities on both endpoints of every Hasse edge, exact sign and region characterizations,
   and Case 1 errata witnesses at `canonicalParam 3`.

## Main declarations

- `Papers.arxiv_2504_00301.mem_paramRegion_complete_iff`
- `Papers.arxiv_2504_00301.tildeEdgeZFormula_line_adj`,
  `Papers.arxiv_2504_00301.tildeEdgeZFormula_line_skip`,
  `Papers.arxiv_2504_00301.mem_paramRegion_line_iff`
- `Papers.arxiv_2504_00301.dc3Top`, `Papers.arxiv_2504_00301.dc3Mid`,
  `Papers.arxiv_2504_00301.dc3Left`, `Papers.arxiv_2504_00301.dc3Right`,
  `Papers.arxiv_2504_00301.dc3Bot`, `Papers.arxiv_2504_00301.eq_dc3_cases`
- `Papers.arxiv_2504_00301.hassePolyTopMid`, `Papers.arxiv_2504_00301.hassePolyMidLeft`,
  `Papers.arxiv_2504_00301.hassePolyMidRight`, `Papers.arxiv_2504_00301.hassePolyLeftBot`,
  `Papers.arxiv_2504_00301.hassePolyRightBot`
- `Papers.arxiv_2504_00301.erratum_fig3_not_strictly_neg_on_region`,
  `Papers.arxiv_2504_00301.erratum_exDC3_ascending_sign_reversed`

## Source correspondence

- `main.tex`:
  - `\label{ex:completeboundary}` (lines 1651–1654): `mem_paramRegion_complete_iff`.
  - `\label{ex:lineboundary}` (lines 1656–1667): `tildeEdgeZFormula_line_adj`,
    `tildeEdgeZFormula_line_skip`, `mem_paramRegion_line_iff`.
  - `\label{fig:Hasse3}`, `\label{ex:DC3}` (lines 244–249, 1669–1673) and `HasseN=3.pdf`:
    `dc3*`, `hassePoly*`, proportionality identities, region characterizations, and errata
    witnesses.

## Formalization Notes

1. In Figure 3 caption (`main.tex:247`), each Hasse polynomial is stated to be negative on the
   lower region; it is nonpositive (`≤ 0`) on the lower region and strictly negative on its
   interior, vanishing at boundary points such as `canonicalParam 3 ∈ paramRegion dc3Mid`
   (`erratum_fig3_not_strictly_neg_on_region`).
2. In Example 5.10 (`main.tex:1672`), the characterization of $P_G$ swaps ascending and
   descending signs and writes $F_{(i,j)}^{(G')}$ in place of $Z_{i,j}^{(G')}$: in fact
   $z_1^{(G')} - Z_{i,j}^{(G')}$ is strictly positive (`> 0`) on $P_G$ when $G \gtrdot G'$
   (descending from $G$ to $G'$) and nonpositive (`≤ 0`) on $P_G$ when $G \lessdot G'$
   (ascending from $G$ to $G'$), refuted for the ascending claim at `canonicalParam 3`
   (`erratum_exDC3_ascending_sign_reversed`).
-/

public section

namespace Papers.arxiv_2504_00301

open Set Topology

/-! ### 1. Complete-graph boundary -/

section CompleteBoundary

/-- **Example 5.8:** For `1 < N`, a parameter point
`w : ParamSpace N` lies in `paramRegion (DCGraph.complete N)` iff
$\sum_{j=2}^N q_{j-1} d_j < q_N d_1$ (in 0-indexed coordinates,
`∑ j : Fin N with 0 < j.val, w.cum ⟨j.val - 1, _⟩ * w.step j < w.cum ⟨N - 1, _⟩ * w.step 0`). -/
theorem mem_paramRegion_complete_iff {N : ℕ} (hN : 1 < N) (w : ParamSpace N) :
    w ∈ paramRegion (DCGraph.complete N) (Nat.zero_lt_of_lt hN) ↔
      (∑ j : Fin N with 0 < j.val,
          w.cum ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ * w.step j) <
        w.cum ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN) Nat.one_pos⟩ *
          w.step ⟨0, Nat.zero_lt_of_lt hN⟩ := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN0 Nat.one_pos⟩
  let e0 : DirectedEdge N :=
    DirectedEdge.mk' ⟨0, hN0⟩ last (Fin.lt_def.mpr (by dsimp [last]; omega))
  rw [mem_paramRegion_iff_edgeRelCond, DCGraph.minimalMissingEdges_complete,
    and_iff_left (edgeRelCond_empty _ _ _ _), DCGraph.maximalEdges_complete, dite_eq_left hN,
    edgeRelCond_gt_iff]
  simp_rw [Finset.mem_singleton, forall_eq]
  change edgeZFormula (DCGraph.complete N) w hN0 e0 <
      zFormula (DCGraph.complete N) w hN0 ⟨0, hN0⟩ ↔ _
  have hz_k : ∀ k : Fin N, 0 < k.val →
      zFormula (DCGraph.complete N) w hN0 k = w.step k / w.cum last := fun k hk ↦ by
    have hnot : k ∉ reduxVertices (DCGraph.complete N) := by
      rw [mem_reduxVertices_iff, not_ne_iff, DCGraph.prevRightEnd_def, dite_eq_right hk.ne',
        DCGraph.rightEnd_complete, DCGraph.rightEnd_complete]
    rw [zFormula_of_notMem_reduxVertices w hN0 hnot, DCGraph.prevRightEnd_def, dite_eq_right hk.ne',
      DCGraph.rightEnd_complete]
  have hez : edgeZFormula (DCGraph.complete N) w hN0 e0 =
      (∑ j : Fin N with 0 < j.val, w.step j) / w.cum last := by
    rw [edgeZFormula_eq_sum, Finset.sum_div]
    refine Finset.sum_congr ?_ fun k hk ↦ ?_
    · ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e0, DirectedEdge.src_mk',
        DirectedEdge.dst_mk', Fin.lt_def, Fin.le_def, last]
      have hkN := k.isLt
      omega
    · exact hz_k k (Finset.mem_filter.mp hk).2
  have hsplit : (Finset.univ : Finset (Fin N)) =
      insert ⟨0, hN0⟩ (Finset.univ.filter fun j : Fin N ↦ 0 < j.val) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    omega
  have hnot0 : (⟨0, hN0⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ 0 < j.val) := by simp
  have hz0_num : (∑ j : Fin N, (w.cum last - w.pref j.val) * w.step j) =
      w.cum last * w.step ⟨0, hN0⟩ +
        ∑ j : Fin N with 0 < j.val,
          (w.cum last * w.step j -
            w.cum ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ * w.step j) := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_insert hnot0, w.pref_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < j.val := (Finset.mem_filter.mp hj).2
    let j' : Fin N := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hpref : w.pref j.val = w.cum j' := by
      have hsucc : j'.val + 1 = j.val := by dsimp [j']; omega
      rw [← hsucc, w.pref_succ_eq_cum j']
    rw [hpref]
    ring
  have hq_pos : 0 < w.cum last := w.cum_pos last
  have hdiff : zFormula (DCGraph.complete N) w hN0 ⟨0, hN0⟩ -
      edgeZFormula (DCGraph.complete N) w hN0 e0 =
      (w.cum last * w.step ⟨0, hN0⟩ -
        ∑ j : Fin N with 0 < j.val,
          w.cum ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ * w.step j) /
        (w.cum last) ^ 2 := by
    rw [zFormula_zero_complete w hN0, hz0_num, hez, Finset.sum_sub_distrib,
      show (∑ j : Fin N with 0 < j.val, w.step j) / w.cum last =
        (∑ j : Fin N with 0 < j.val, w.cum last * w.step j) / (w.cum last) ^ 2 by
        rw [← Finset.mul_sum]; field_simp [hq_pos.ne']]
    dsimp only [last] at hq_pos ⊢
    field_simp [hq_pos.ne']
    ring
  rw [← sub_pos, hdiff, lt_div_iff₀ (sq_pos_of_pos hq_pos), zero_mul, sub_pos]

end CompleteBoundary

/-! ### 2. Line-graph boundary -/

section LineBoundary

private lemma pathWeight_line_div_cum_of_le {N : ℕ} (w : ParamSpace N) {k l : Fin N}
    (hkl : k ≤ l) :
    pathWeight (DCGraph.line N) w k l / w.cum l =
      (1 / w.rate k) * ∏ h : Fin N with k ≤ h ∧ h ≤ l, (w.rate h / w.cum h) := by
  rw [pathWeight_line_of_le w hkl, Finset.prod_div_distrib]
  have hp_ins : (Finset.univ.filter fun u : Fin N ↦ k ≤ u ∧ u ≤ l) =
      insert k (Finset.univ.filter fun u : Fin N ↦ k < u ∧ u ≤ l) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (fun e ↦ Or.inl e.symm) (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ match h with | Or.inl rfl => ⟨le_rfl, hkl⟩ | Or.inr ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
  have hq_ins : (Finset.univ.filter fun h : Fin N ↦ k ≤ h ∧ h ≤ l) =
      insert l (Finset.univ.filter fun h : Fin N ↦ k ≤ h ∧ h < l) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.eq_or_lt.elim Or.inl (fun h' ↦ Or.inr ⟨h1, h'⟩),
      fun h' ↦ match h' with | Or.inl rfl => ⟨hkl, le_rfl⟩ | Or.inr ⟨h1, h2⟩ => ⟨h1, h2.le⟩⟩
  have hp_prod : (∏ u : Fin N with k ≤ u ∧ u ≤ l, w.rate u) =
      w.rate k * ∏ u : Fin N with k < u ∧ u ≤ l, w.rate u := by
    rw [hp_ins, Finset.prod_insert (by simp)]
  have hq_prod : (∏ h : Fin N with k ≤ h ∧ h ≤ l, w.cum h) =
      w.cum l * ∏ h : Fin N with k ≤ h ∧ h < l, w.cum h := by
    rw [hq_ins, Finset.prod_insert (by simp)]
  have hqprod : (∏ h : Fin N with k ≤ h ∧ h < l, w.cum h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ ↦ (w.cum_pos h).ne'
  rw [hp_prod, hq_prod]
  field_simp [(w.rate_pos k).ne', (w.cum_pos l).ne', hqprod]

private lemma sum_shift_succ_prod {N : ℕ} (w : ParamSpace N) (a : Fin N)
    (L : Fin N → Prop) [DecidablePred L] :
    (∑ l : Fin N with a ≤ l ∧ l.val + 1 < N,
      w.rate (if hl : l.val + 1 < N then ⟨l.val + 1, hl⟩ else l) *
        ∏ h : Fin N with L h ∧ h ≤ l, (w.rate h / w.cum h)) =
      ∑ j : Fin N with a < j,
        w.rate j * ∏ h : Fin N with L h ∧ h < j, (w.rate h / w.cum h) := by
  refine Finset.sum_nbij (fun l : Fin N ↦ if h : l.val + 1 < N then ⟨l.val + 1, h⟩ else l)
    ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rw [dite_eq_left hl.2, Fin.lt_def]
    exact Nat.lt_succ_of_le (Fin.le_def.mp hl.1)
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    simp only [hl₁.2, hl₂.2, ↓reduceDIte, Fin.ext_iff] at heq
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    have hjN := j.isLt
    let jp : Fin N := ⟨j.val - 1, by omega⟩
    have hlt : jp.val + 1 < N := by dsimp [jp]; omega
    refine ⟨jp, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      dsimp [jp]; omega
    · simp only [dite_eq_left hlt]; exact Fin.ext (by dsimp [jp]; omega)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext h
    simp only [hl.2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.lt_def, Nat.lt_succ_iff]

/-- **Example 5.9 (adjacent edge formula, `main.tex:1660–1662`):** Closed rational expression for
$\tilde{Z}_{i, i + 1}^{(L_N)}(w)$ on `DCGraph.line N` for `i.val + 1 < N`. -/
theorem tildeEdgeZFormula_line_adj {N : ℕ} (w : ParamSpace N) (i : Fin N) (hi : i.val + 1 < N) :
    tildeEdgeZFormula (DCGraph.line N) w (Nat.zero_lt_of_lt i.isLt)
        (DirectedEdge.mk' i ⟨i.val + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega))) =
      (∑ j : Fin N with i < j,
          w.step j * ∏ h : Fin N with i < h ∧ h ≤ j, (w.rate h / w.cum h)) /
        ∑ j : Fin N with i < j,
          w.rate j * ∏ h : Fin N with i < h ∧ h < j, (w.rate h / w.cum h) := by
  let hN := Nat.zero_lt_of_lt i.isLt
  let i₁ : Fin N := ⟨i.val + 1, hi⟩
  let e : DirectedEdge N := DirectedEdge.mk' i i₁ (Fin.lt_def.mpr (by dsimp [i₁]; omega))
  have hk_filt : (Finset.univ.filter fun k : Fin N ↦ e.src < k ∧ k ≤ e.dst) = {i₁} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.lt_def, Fin.le_def, e, DirectedEdge.src_mk', DirectedEdge.dst_mk', i₁]
    omega
  have hi₁_le_iff : ∀ x : Fin N, i₁ ≤ x ↔ i < x := fun x ↦ by
    simp only [Fin.le_def, Fin.lt_def, i₁]; omega
  have hpi₁ : w.rate i₁ ≠ 0 := (w.rate_pos i₁).ne'
  have hnum : (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l, pathWeight (DCGraph.line N) w k l *
          (w.step l / w.cum ((DCGraph.line N).prevRightEnd l))) =
      (1 / w.rate i₁) *
        ∑ j : Fin N with i < j, w.step j *
          ∏ h : Fin N with i < h ∧ h ≤ j, (w.rate h / w.cum h) := by
    rw [hk_filt, Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr (by ext j; simp [hi₁_le_iff]) fun j hj ↦ ?_
    have hj_le : i₁ ≤ j := (Finset.mem_filter.mp hj).2
    rw [DCGraph.prevRightEnd_line,
      show pathWeight (DCGraph.line N) w i₁ j * (w.step j / w.cum j) =
        w.step j * (pathWeight (DCGraph.line N) w i₁ j / w.cum j) by ring,
      pathWeight_line_div_cum_of_le w hj_le]
    have hprod : (∏ h : Fin N with i₁ ≤ h ∧ h ≤ j, w.rate h / w.cum h) =
        ∏ h : Fin N with i < h ∧ h ≤ j, w.rate h / w.cum h :=
      Finset.prod_congr (by ext h; simp [hi₁_le_iff]) fun _ _ ↦ rfl
    rw [hprod]; ring
  have hden : 1 + (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l, pathWeight (DCGraph.line N) w k l *
          ((w.cum ((DCGraph.line N).rightEnd l) - w.cum ((DCGraph.line N).prevRightEnd l)) /
            w.cum ((DCGraph.line N).prevRightEnd l))) =
      (1 / w.rate i₁) *
        ∑ j : Fin N with i < j, w.rate j *
          ∏ h : Fin N with i < h ∧ h < j, (w.rate h / w.cum h) := by
    rw [hk_filt, Finset.sum_singleton]
    have hsplit_j : (Finset.univ.filter fun j : Fin N ↦ i < j) =
        insert i₁ (Finset.univ.filter fun j : Fin N ↦ i₁ < j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.lt_def, i₁]; omega
    have hrhs : (∑ j : Fin N with i < j,
          w.rate j * ∏ h : Fin N with i < h ∧ h < j, (w.rate h / w.cum h)) =
        w.rate i₁ +
          ∑ j : Fin N with i₁ < j,
            w.rate j * ∏ h : Fin N with i < h ∧ h < j, (w.rate h / w.cum h) := by
      rw [hsplit_j, Finset.sum_insert (by simp)]
      have hempty : (Finset.univ.filter fun h : Fin N ↦ i < h ∧ h < i₁) = ∅ := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def, i₁]; omega
      rw [hempty, Finset.prod_empty, mul_one]
    have hlhs : (∑ l : Fin N with i₁ ≤ l, pathWeight (DCGraph.line N) w i₁ l *
          ((w.cum ((DCGraph.line N).rightEnd l) - w.cum ((DCGraph.line N).prevRightEnd l)) /
            w.cum ((DCGraph.line N).prevRightEnd l))) =
        (1 / w.rate i₁) *
          ∑ j : Fin N with i₁ < j,
            w.rate j * ∏ h : Fin N with i < h ∧ h < j, (w.rate h / w.cum h) := by
      have hlhs1 : (∑ l : Fin N with i₁ ≤ l, pathWeight (DCGraph.line N) w i₁ l *
            ((w.cum ((DCGraph.line N).rightEnd l) - w.cum ((DCGraph.line N).prevRightEnd l)) /
              w.cum ((DCGraph.line N).prevRightEnd l))) =
          ∑ l : Fin N with i₁ ≤ l ∧ l.val + 1 < N,
            (1 / w.rate i₁) *
              (w.rate (if hl : l.val + 1 < N then ⟨l.val + 1, hl⟩ else l) *
                ∏ h : Fin N with i < h ∧ h ≤ l, (w.rate h / w.cum h)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hl_le : i₁ ≤ l
        · rw [ite_eq_left hl_le, DCGraph.prevRightEnd_line, DCGraph.rightEnd_line]
          by_cases hlt : l.val + 1 < N
          · have hcum_succ : w.cum ⟨l.val + 1, hlt⟩ - w.cum l = w.rate ⟨l.val + 1, hlt⟩ := by
              rw [w.cum_mk_succ l.val hlt]; ring
            have hprod : (∏ h : Fin N with i₁ ≤ h ∧ h ≤ l, w.rate h / w.cum h) =
                ∏ h : Fin N with i < h ∧ h ≤ l, w.rate h / w.cum h :=
              Finset.prod_congr (by ext h; simp [hi₁_le_iff]) fun _ _ ↦ rfl
            rw [dite_eq_left hlt, ite_eq_left ⟨hl_le, hlt⟩, hcum_succ,
              show pathWeight (DCGraph.line N) w i₁ l * (w.rate ⟨l.val + 1, hlt⟩ / w.cum l) =
                w.rate ⟨l.val + 1, hlt⟩ * (pathWeight (DCGraph.line N) w i₁ l / w.cum l) by ring,
              pathWeight_line_div_cum_of_le w hl_le, hprod]
            ring
          · rw [dite_eq_right hlt, ite_eq_right (not_and.mpr fun _ h ↦ hlt h), sub_self,
              zero_div, mul_zero]
        · rw [ite_eq_right hl_le, ite_eq_right (not_and.mpr fun h _ ↦ hl_le h)]
      rw [hlhs1, ← Finset.mul_sum, sum_shift_succ_prod w i₁ (fun h ↦ i < h)]
    rw [hlhs, hrhs, mul_add, one_div_mul_cancel hpi₁]
  rw [tildeEdgeZFormula_eq_div, hnum, hden, mul_div_mul_left _ _ (one_div_ne_zero hpi₁)]

/-- **Example 5.9 (skip edge formula, `main.tex:1663–1666`):** Closed rational expression for
$\tilde{Z}_{i, i + 2}^{(L_N)}(w)$ on `DCGraph.line N` for `i.val + 2 < N`. -/
theorem tildeEdgeZFormula_line_skip {N : ℕ} (w : ParamSpace N) (i : Fin N) (hi2 : i.val + 2 < N) :
    tildeEdgeZFormula (DCGraph.line N) w (Nat.zero_lt_of_lt i.isLt)
        (DirectedEdge.mk' i ⟨i.val + 2, hi2⟩ (Fin.lt_def.mpr (by dsimp; omega))) =
      (w.step ⟨i.val + 1, by omega⟩ +
          ∑ j : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) ≤ j,
            w.step j *
              ∏ h : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) < h ∧ h ≤ j, (w.rate h / w.cum h)) /
        (w.cum ⟨i.val + 2, hi2⟩ +
          ∑ j : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) < j,
            w.rate j *
              ∏ h : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) < h ∧ h < j, (w.rate h / w.cum h)) := by
  let hN := Nat.zero_lt_of_lt i.isLt
  let i₁ : Fin N := ⟨i.val + 1, by omega⟩
  let i₂ : Fin N := ⟨i.val + 2, hi2⟩
  let e : DirectedEdge N := DirectedEdge.mk' i i₂ (Fin.lt_def.mpr (by dsimp [i₂]; omega))
  have hk_filt : (Finset.univ.filter fun k : Fin N ↦ e.src < k ∧ k ≤ e.dst) = {i₁, i₂} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, Fin.le_def, e, DirectedEdge.src_mk',
      DirectedEdge.dst_mk', i₁, i₂]
    omega
  have hi₁₂_ne : i₁ ∉ ({i₂} : Finset (Fin N)) := by
    rw [Finset.mem_singleton, Fin.ext_iff]; dsimp [i₁, i₂]; omega
  have hi₁_lt_i₂ : i₁ < i₂ := Fin.lt_def.mpr (by dsimp [i₁, i₂]; omega)
  have hq₁_ne : w.cum i₁ ≠ 0 := (w.cum_pos i₁).ne'
  have hpi₂_ne : w.rate i₂ ≠ 0 := (w.rate_pos i₂).ne'
  have hq₂_ne : w.cum i₂ ≠ 0 := (w.cum_pos i₂).ne'
  have hcum_succ : w.cum i₂ = w.cum i₁ + w.rate i₂ := w.cum_mk_succ (i.val + 1) hi2
  have hpw_step : ∀ l : Fin N, i₂ ≤ l →
      pathWeight (DCGraph.line N) w i₁ l =
        (w.rate i₂ / w.cum i₁) * pathWeight (DCGraph.line N) w i₂ l := fun l hl ↦ by
    have hi₁l : i₁ < l := hi₁_lt_i₂.trans_le hl
    rw [pathWeight_def, pathWeightRaw_eq_sum_adj (DCGraph.line N) w.rate hi₁l]
    have hadj_set : (Finset.univ.filter fun h : Fin N ↦ (DCGraph.line N).adj i₁ h) = {i₂} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, DCGraph.adj_line,
        Finset.mem_singleton, Fin.ext_iff, i₁, i₂]
    rw [hadj_set, Finset.sum_singleton, ← edgeWeight_def, ← pathWeight_def, edgeWeight_line,
      ite_eq_left (show i₂.val = i₁.val + 1 by dsimp [i₁, i₂])]
  have hpw_div : ∀ l : Fin N, i₂ ≤ l →
      w.cum i₂ * (pathWeight (DCGraph.line N) w i₂ l / w.cum l) =
        ∏ h : Fin N with i₂ < h ∧ h ≤ l, (w.rate h / w.cum h) := fun l hl ↦ by
    rw [pathWeight_line_div_cum_of_le w hl]
    have hins : (Finset.univ.filter fun h : Fin N ↦ i₂ ≤ h ∧ h ≤ l) =
        insert i₂ (Finset.univ.filter fun h : Fin N ↦ i₂ < h ∧ h ≤ l) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (fun e ↦ Or.inl e.symm) (fun h' ↦ Or.inr ⟨h', h2⟩),
        fun h' ↦ match h' with | Or.inl rfl => ⟨le_rfl, hl⟩ | Or.inr ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
    rw [hins, Finset.prod_insert (by simp)]
    field_simp [hpi₂_ne, hq₂_ne]
  have hsplit_i₁ : ∀ f : Fin N → ℝ,
      (∑ l : Fin N with i₁ ≤ l, f l) = f i₁ + ∑ l : Fin N with i₂ ≤ l, f l := fun f ↦ by
    have hset : (Finset.univ.filter fun l : Fin N ↦ i₁ ≤ l) =
        insert i₁ (Finset.univ.filter fun l : Fin N ↦ i₂ ≤ l) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def, i₁, i₂]; omega
    rw [hset, Finset.sum_insert (by simp [Fin.le_def, i₁, i₂])]
  have hnum : (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l, pathWeight (DCGraph.line N) w k l *
          (w.step l / w.cum ((DCGraph.line N).prevRightEnd l))) =
      (1 / w.cum i₁) * (w.step i₁ +
        ∑ j : Fin N with i₂ ≤ j, w.step j *
          ∏ h : Fin N with i₂ < h ∧ h ≤ j, (w.rate h / w.cum h)) := by
    rw [hk_filt, Finset.sum_insert hi₁₂_ne, Finset.sum_singleton, hsplit_i₁]
    simp_rw [DCGraph.prevRightEnd_line]
    rw [pathWeight_self, one_mul, add_assoc, ← Finset.sum_add_distrib]
    have hsum_eq : (∑ l : Fin N with i₂ ≤ l,
          (pathWeight (DCGraph.line N) w i₁ l * (w.step l / w.cum l) +
            pathWeight (DCGraph.line N) w i₂ l * (w.step l / w.cum l))) =
        (1 / w.cum i₁) *
          ∑ j : Fin N with i₂ ≤ j, w.step j *
            ∏ h : Fin N with i₂ < h ∧ h ≤ j, (w.rate h / w.cum h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : i₂ ≤ l := (Finset.mem_filter.mp hl).2
      rw [hpw_step l hle, ← hpw_div l hle, hcum_succ]
      field_simp [hq₁_ne]; ring
    rw [hsum_eq]; ring
  have hden : 1 + (∑ k : Fin N with e.src < k ∧ k ≤ e.dst,
        ∑ l : Fin N with k ≤ l, pathWeight (DCGraph.line N) w k l *
          ((w.cum ((DCGraph.line N).rightEnd l) - w.cum ((DCGraph.line N).prevRightEnd l)) /
            w.cum ((DCGraph.line N).prevRightEnd l))) =
      (1 / w.cum i₁) * (w.cum i₂ +
        ∑ j : Fin N with i₂ < j, w.rate j *
          ∏ h : Fin N with i₂ < h ∧ h < j, (w.rate h / w.cum h)) := by
    rw [hk_filt, Finset.sum_insert hi₁₂_ne, Finset.sum_singleton, hsplit_i₁]
    simp_rw [DCGraph.prevRightEnd_line]
    have hre_i₁ : (DCGraph.line N).rightEnd i₁ = i₂ := by
      rw [DCGraph.rightEnd_line, dite_eq_left (show i₁.val + 1 < N by dsimp [i₁]; omega)]
    have hcum_i₁ : w.cum i₂ - w.cum i₁ = w.rate i₂ := by rw [hcum_succ]; ring
    rw [pathWeight_self, one_mul, hre_i₁, hcum_i₁, add_assoc (w.rate i₂ / w.cum i₁),
      ← Finset.sum_add_distrib]
    have hsum_eq : (∑ l : Fin N with i₂ ≤ l,
          (pathWeight (DCGraph.line N) w i₁ l *
              ((w.cum ((DCGraph.line N).rightEnd l) - w.cum l) / w.cum l) +
            pathWeight (DCGraph.line N) w i₂ l *
              ((w.cum ((DCGraph.line N).rightEnd l) - w.cum l) / w.cum l))) =
        (1 / w.cum i₁) *
          ∑ j : Fin N with i₂ < j, w.rate j *
            ∏ h : Fin N with i₂ < h ∧ h < j, (w.rate h / w.cum h) := by
      have hlhs1 : (∑ l : Fin N with i₂ ≤ l,
            (pathWeight (DCGraph.line N) w i₁ l *
                ((w.cum ((DCGraph.line N).rightEnd l) - w.cum l) / w.cum l) +
              pathWeight (DCGraph.line N) w i₂ l *
                ((w.cum ((DCGraph.line N).rightEnd l) - w.cum l) / w.cum l))) =
          ∑ l : Fin N with i₂ ≤ l ∧ l.val + 1 < N,
            (1 / w.cum i₁) *
              (w.rate (if hl : l.val + 1 < N then ⟨l.val + 1, hl⟩ else l) *
                ∏ h : Fin N with i₂ < h ∧ h ≤ l, (w.rate h / w.cum h)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hle : i₂ ≤ l
        · rw [ite_eq_left hle, DCGraph.rightEnd_line]
          by_cases hlt : l.val + 1 < N
          · have hcum_l : w.cum ⟨l.val + 1, hlt⟩ - w.cum l = w.rate ⟨l.val + 1, hlt⟩ := by
              rw [w.cum_mk_succ l.val hlt]; ring
            rw [dite_eq_left hlt, ite_eq_left ⟨hle, hlt⟩, hcum_l,
              hpw_step l hle, ← hpw_div l hle, hcum_succ]
            field_simp [hq₁_ne]; ring
          · rw [dite_eq_right hlt, ite_eq_right (not_and.mpr fun _ h ↦ hlt h), sub_self,
              zero_div, mul_zero, mul_zero, add_zero]
        · rw [ite_eq_right hle, ite_eq_right (not_and.mpr fun h _ ↦ hle h)]
      rw [hlhs1, ← Finset.mul_sum, sum_shift_succ_prod w i₂ (fun h ↦ i₂ < h)]
    rw [hsum_eq, hcum_succ]; field_simp [hq₁_ne]; ring
  rw [tildeEdgeZFormula_eq_div, hnum, hden, mul_div_mul_left _ _ (one_div_ne_zero hq₁_ne)]

/-- **Example 5.9 (`\label{ex:lineboundary}`, `main.tex:1656–1667`):** Parameter region
characterization for the line graph `DCGraph.line N` via the `N - 1` adjacent-edge strict
inequalities and `N - 2` skip-edge nonstrict inequalities. -/
theorem mem_paramRegion_line_iff {N : ℕ} (hN : 0 < N) (w : ParamSpace N) :
    w ∈ paramRegion (DCGraph.line N) hN ↔
      (∀ (i : Fin N) (_ : i.val + 1 < N),
        (∑ j : Fin N with i < j,
            w.step j * ∏ h : Fin N with i < h ∧ h ≤ j, (w.rate h / w.cum h)) /
          (∑ j : Fin N with i < j,
            w.rate j * ∏ h : Fin N with i < h ∧ h < j, (w.rate h / w.cum h)) <
          (∑ j : Fin N, w.step j * ∏ h : Fin N with h ≤ j, (w.rate h / w.cum h)) /
            ∑ j : Fin N, w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h)) ∧
      (∀ (i : Fin N) (hi2 : i.val + 2 < N),
        (∑ j : Fin N, w.step j * ∏ h : Fin N with h ≤ j, (w.rate h / w.cum h)) /
          (∑ j : Fin N, w.rate j * ∏ h : Fin N with h < j, (w.rate h / w.cum h)) ≤
          (w.step ⟨i.val + 1, by omega⟩ +
              ∑ j : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) ≤ j,
                w.step j *
                  ∏ h : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) < h ∧ h ≤ j,
                    (w.rate h / w.cum h)) /
            (w.cum ⟨i.val + 2, hi2⟩ +
              ∑ j : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) < j,
                w.rate j *
                  ∏ h : Fin N with (⟨i.val + 2, hi2⟩ : Fin N) < h ∧ h < j,
                    (w.rate h / w.cum h))) := by
  rw [mem_paramRegion_iff_edgeRelCond, edgeRelCond_gt_iff, edgeRelCond_le_iff,
    DCGraph.maximalEdges_line]
  refine and_congr ?_ ?_
  · constructor
    · intro h i hi
      have he := h (DirectedEdge.mk' i ⟨i.val + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega)))
        (DCGraph.mem_edges_line.mpr (by simp))
      rw [← tildeEdgeZFormula_lt_zFormula_zero_iff, tildeEdgeZFormula_line_adj w i hi,
        zFormula_zero_line w hN] at he
      exact he
    · intro h e he
      have hdst : e.dst.val = e.src.val + 1 := DCGraph.mem_edges_line.mp he
      have hi : e.src.val + 1 < N := hdst ▸ e.dst.isLt
      have he_eq : e = DirectedEdge.mk' e.src ⟨e.src.val + 1, hi⟩
          (Fin.lt_def.mpr (by dsimp; omega)) :=
        DirectedEdge.ext (DirectedEdge.src_mk' _ _ _).symm
          (Fin.ext (by rw [DirectedEdge.dst_mk']; exact hdst))
      rw [he_eq, ← tildeEdgeZFormula_lt_zFormula_zero_iff, tildeEdgeZFormula_line_adj w e.src hi,
        zFormula_zero_line w hN]
      exact h e.src hi
  · rw [DCGraph.minimalMissingEdges_line]
    constructor
    · intro h i hi2
      have he := h (DirectedEdge.mk' i ⟨i.val + 2, hi2⟩ (Fin.lt_def.mpr (by dsimp; omega)))
        (by simp)
      rw [← zFormula_zero_le_tildeEdgeZFormula_iff, tildeEdgeZFormula_line_skip w i hi2,
        zFormula_zero_line w hN] at he
      exact he
    · intro h e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hi2 : e.src.val + 2 < N := he ▸ e.dst.isLt
      have he_eq : e = DirectedEdge.mk' e.src ⟨e.src.val + 2, hi2⟩
          (Fin.lt_def.mpr (by dsimp; omega)) :=
        DirectedEdge.ext (DirectedEdge.src_mk' _ _ _).symm
          (Fin.ext (by rw [DirectedEdge.dst_mk']; exact he))
      rw [he_eq, ← zFormula_zero_le_tildeEdgeZFormula_iff, tildeEdgeZFormula_line_skip w e.src hi2,
        zFormula_zero_line w hN]
      exact h e.src hi2

end LineBoundary

/-! ### 3. Three-rule Stanley lattice, Figure 3 Hasse polynomials, and Errata (`N = 3`) -/

section DC3AndHasse

private abbrev edge01 : DirectedEdge 3 := DirectedEdge.mk' 0 1 (by decide)
private abbrev edge12 : DirectedEdge 3 := DirectedEdge.mk' 1 2 (by decide)
private abbrev edge02 : DirectedEdge 3 := DirectedEdge.mk' 0 2 (by decide)

private lemma directedEdge_three_cases (e : DirectedEdge 3) :
    e = edge01 ∨ e = edge12 ∨ e = edge02 := by
  rcases e with ⟨s, d, h⟩
  match s, d with
  | 0, 1 => exact Or.inl (DirectedEdge.ext (by simp) (by simp))
  | 1, 2 => exact Or.inr (Or.inl (DirectedEdge.ext (by simp) (by simp)))
  | 0, 2 => exact Or.inr (Or.inr (DirectedEdge.ext (by simp) (by simp)))
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd h (by decide)

private lemma edge01_ne_edge12 : edge01 ≠ edge12 :=
  fun h ↦ absurd (congrArg DirectedEdge.src h) (by simp)

private lemma edge01_ne_edge02 : edge01 ≠ edge02 :=
  fun h ↦ absurd (congrArg DirectedEdge.dst h) (by simp)

private lemma edge12_ne_edge02 : edge12 ≠ edge02 :=
  fun h ↦ absurd (congrArg DirectedEdge.src h) (by simp)

private lemma edge01_le_edge02 : edge01 ≤ edge02 := by
  rw [DirectedEdge.le_iff]; simp

private lemma edge12_le_edge02 : edge12 ≤ edge02 := by
  rw [DirectedEdge.le_iff]; simp

/-- Top element of `DCGraph 3`: the complete graph $K_3$ (`edges = {(0,1), (1,2), (0,2)}`). -/
def dc3Top : DCGraph 3 := DCGraph.complete 3

/-- Definitional formula for `dc3Top`. -/
theorem dc3Top_def : dc3Top = DCGraph.complete 3 := by rfl

/-- Middle element of `DCGraph 3`: the line graph $L_3$ (`edges = {(0,1), (1,2)}`). -/
def dc3Mid : DCGraph 3 := DCGraph.line 3

/-- Definitional formula for `dc3Mid`. -/
theorem dc3Mid_def : dc3Mid = DCGraph.line 3 := by rfl

/-- Left intermediate element of `DCGraph 3`, having the single edge `(0, 1)`. -/
def dc3Left : DCGraph 3 where
  edges := {DirectedEdge.mk' 0 1 (by decide)}
  lower' e e' hle he := by
    rw [Finset.mem_singleton] at he ⊢; subst he
    rw [DirectedEdge.le_iff, DirectedEdge.src_mk', DirectedEdge.dst_mk', Fin.le_def,
      Fin.le_def] at hle
    have hlt := Fin.lt_def.mp e'.src_lt_dst
    exact DirectedEdge.ext (by rw [DirectedEdge.src_mk']; exact Fin.ext (by dsimp at *; omega))
      (by rw [DirectedEdge.dst_mk']; exact Fin.ext (by dsimp at *; omega))

/-- Definitional edge-set formula for `dc3Left`. -/
theorem dc3Left_def : dc3Left.edges = {DirectedEdge.mk' 0 1 (by decide)} := by rfl

/-- Right intermediate element of `DCGraph 3`, having the single edge `(1, 2)`. -/
def dc3Right : DCGraph 3 where
  edges := {DirectedEdge.mk' 1 2 (by decide)}
  lower' e e' hle he := by
    rw [Finset.mem_singleton] at he ⊢; subst he
    rw [DirectedEdge.le_iff, DirectedEdge.src_mk', DirectedEdge.dst_mk', Fin.le_def,
      Fin.le_def] at hle
    have hlt := Fin.lt_def.mp e'.src_lt_dst
    have hd := e'.dst.isLt
    exact DirectedEdge.ext (by rw [DirectedEdge.src_mk']; exact Fin.ext (by dsimp at *; omega))
      (by rw [DirectedEdge.dst_mk']; exact Fin.ext (by dsimp at *; omega))

/-- Definitional edge-set formula for `dc3Right`. -/
theorem dc3Right_def : dc3Right.edges = {DirectedEdge.mk' 1 2 (by decide)} := by rfl

/-- Bottom element of `DCGraph 3`: the empty graph (`edges = ∅`). -/
def dc3Bot : DCGraph 3 := DCGraph.empty 3

/-- Definitional formula for `dc3Bot`. -/
theorem dc3Bot_def : dc3Bot = DCGraph.empty 3 := by rfl

private lemma mem_edges_dc3Mid_iff {e : DirectedEdge 3} :
    e ∈ dc3Mid.edges ↔ e = edge01 ∨ e = edge12 := by
  rw [dc3Mid_def, DCGraph.mem_edges_line]
  rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
    simp [edge01_ne_edge02.symm, edge12_ne_edge02.symm]

private lemma mem_edges_dc3Left_iff {e : DirectedEdge 3} :
    e ∈ dc3Left.edges ↔ e = edge01 := Finset.mem_singleton

private lemma mem_edges_dc3Right_iff {e : DirectedEdge 3} :
    e ∈ dc3Right.edges ↔ e = edge12 := Finset.mem_singleton

/-- Exhaustive classification of all five elements of the three-vertex Stanley lattice
`DCGraph 3`. -/
theorem eq_dc3_cases (G : DCGraph 3) :
    G = dc3Top ∨ G = dc3Mid ∨ G = dc3Left ∨ G = dc3Right ∨ G = dc3Bot := by
  by_cases h02 : edge02 ∈ G.edges
  · refine Or.inl (DCGraph.ext (Finset.ext fun e ↦ ?_))
    rw [dc3Top_def, DCGraph.edges_complete, eq_true (Finset.mem_univ _), iff_true]
    rcases directedEdge_three_cases e with rfl | rfl | rfl
    · exact G.lower' edge01_le_edge02 h02
    · exact G.lower' edge12_le_edge02 h02
    · exact h02
  · by_cases h01 : edge01 ∈ G.edges <;> by_cases h12 : edge12 ∈ G.edges
    · refine Or.inr (Or.inl (DCGraph.ext (Finset.ext fun e ↦ ?_)))
      rw [mem_edges_dc3Mid_iff]
      rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
        simp [h01, h12, h02, edge01_ne_edge02.symm, edge12_ne_edge02.symm]
    · refine Or.inr (Or.inr (Or.inl (DCGraph.ext (Finset.ext fun e ↦ ?_))))
      rw [mem_edges_dc3Left_iff]
      rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
        simp [h01, h12, h02, edge01_ne_edge12.symm, edge01_ne_edge02.symm]
    · refine Or.inr (Or.inr (Or.inr (Or.inl (DCGraph.ext (Finset.ext fun e ↦ ?_)))))
      rw [mem_edges_dc3Right_iff]
      rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
        simp [h01, h12, h02, edge12_ne_edge02.symm]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (DCGraph.ext (Finset.ext fun e ↦ ?_)))))
      rw [dc3Bot_def, DCGraph.edges_empty, eq_false (Finset.notMem_empty _), iff_false]
      rcases directedEdge_three_cases e with rfl | rfl | rfl <;> assumption

private lemma symmDiff_dc3Bot_dc3Left : symmDiff dc3Bot.edges dc3Left.edges = {edge01} := by
  ext e; simp [dc3Bot_def, DCGraph.edges_empty, Finset.mem_symmDiff, mem_edges_dc3Left_iff]

private lemma symmDiff_dc3Bot_dc3Right : symmDiff dc3Bot.edges dc3Right.edges = {edge12} := by
  ext e; simp [dc3Bot_def, DCGraph.edges_empty, Finset.mem_symmDiff, mem_edges_dc3Right_iff]

private lemma symmDiff_dc3Left_dc3Mid : symmDiff dc3Left.edges dc3Mid.edges = {edge12} := by
  ext e
  rw [Finset.mem_symmDiff, mem_edges_dc3Left_iff, mem_edges_dc3Mid_iff, Finset.mem_singleton]
  rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
    simp [edge01_ne_edge12.symm, edge01_ne_edge02.symm, edge12_ne_edge02.symm]

private lemma symmDiff_dc3Right_dc3Mid : symmDiff dc3Right.edges dc3Mid.edges = {edge01} := by
  ext e
  rw [Finset.mem_symmDiff, mem_edges_dc3Right_iff, mem_edges_dc3Mid_iff, Finset.mem_singleton]
  rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
    simp [edge01_ne_edge12.symm, edge01_ne_edge02.symm, edge12_ne_edge02.symm]

private lemma symmDiff_dc3Mid_dc3Top : symmDiff dc3Mid.edges dc3Top.edges = {edge02} := by
  ext e
  rw [dc3Top_def, DCGraph.edges_complete, Finset.mem_symmDiff, eq_true (Finset.mem_univ _),
    mem_edges_dc3Mid_iff, Finset.mem_singleton]
  rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
    simp [edge01_ne_edge02.symm, edge12_ne_edge02.symm]

private lemma covBy_of_symmDiff_eq {G₁ G₂ : DCGraph 3} {e : DirectedEdge 3}
    (hlt : G₁.edges ⊂ G₂.edges) (hsym : symmDiff G₁.edges G₂.edges = {e}) :
    CovBy G₁ G₂ := by
  rw [covBy_iff_lt_and_card_symmDiff_eq_one, DCGraph.lt_iff_edges_ssubset, hsym,
    Finset.card_singleton]
  exact ⟨hlt, rfl⟩

/-- Covering edge `dc3Bot ⋖ dc3Left` in the Hasse diagram of `DCGraph 3`. -/
theorem dc3Bot_covBy_dc3Left : CovBy dc3Bot dc3Left := by
  refine covBy_of_symmDiff_eq ?_ symmDiff_dc3Bot_dc3Left
  rw [Finset.ssubset_iff_subset_ne, dc3Bot_def, DCGraph.edges_empty]
  exact ⟨Finset.empty_subset _, fun h ↦ Finset.notMem_empty _ (h ▸ mem_edges_dc3Left_iff.mpr rfl)⟩

/-- Covering edge `dc3Bot ⋖ dc3Right` in the Hasse diagram of `DCGraph 3`. -/
theorem dc3Bot_covBy_dc3Right : CovBy dc3Bot dc3Right := by
  refine covBy_of_symmDiff_eq ?_ symmDiff_dc3Bot_dc3Right
  rw [Finset.ssubset_iff_subset_ne, dc3Bot_def, DCGraph.edges_empty]
  exact ⟨Finset.empty_subset _, fun h ↦ Finset.notMem_empty _ (h ▸ mem_edges_dc3Right_iff.mpr rfl)⟩

/-- Covering edge `dc3Left ⋖ dc3Mid` in the Hasse diagram of `DCGraph 3`. -/
theorem dc3Left_covBy_dc3Mid : CovBy dc3Left dc3Mid := by
  refine covBy_of_symmDiff_eq ?_ symmDiff_dc3Left_dc3Mid
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨fun e he ↦ mem_edges_dc3Mid_iff.mpr (Or.inl (mem_edges_dc3Left_iff.mp he)),
    fun h ↦ edge01_ne_edge12.symm (mem_edges_dc3Left_iff.mp (h ▸ mem_edges_dc3Mid_iff.mpr
      (Or.inr rfl)))⟩

/-- Covering edge `dc3Right ⋖ dc3Mid` in the Hasse diagram of `DCGraph 3`. -/
theorem dc3Right_covBy_dc3Mid : CovBy dc3Right dc3Mid := by
  refine covBy_of_symmDiff_eq ?_ symmDiff_dc3Right_dc3Mid
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨fun e he ↦ mem_edges_dc3Mid_iff.mpr (Or.inr (mem_edges_dc3Right_iff.mp he)),
    fun h ↦ edge01_ne_edge12 (mem_edges_dc3Right_iff.mp (h ▸ mem_edges_dc3Mid_iff.mpr
      (Or.inl rfl)))⟩

/-- Covering edge `dc3Mid ⋖ dc3Top` in the Hasse diagram of `DCGraph 3`. -/
theorem dc3Mid_covBy_dc3Top : CovBy dc3Mid dc3Top := by
  refine covBy_of_symmDiff_eq ?_ symmDiff_dc3Mid_dc3Top
  rw [Finset.ssubset_iff_subset_ne, dc3Top_def, DCGraph.edges_complete]
  refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
  rcases mem_edges_dc3Mid_iff.mp (h ▸ Finset.mem_univ edge02) with h01 | h12
  · exact edge01_ne_edge02 h01.symm
  · exact edge12_ne_edge02 h12.symm

@[simp]
theorem maximalEdges_dc3Left : dc3Left.maximalEdges = {DirectedEdge.mk' 0 1 (by decide)} := by
  ext e; rw [DCGraph.mem_maximalEdges_iff, Finset.mem_singleton]
  exact ⟨fun ⟨he, _⟩ ↦ mem_edges_dc3Left_iff.mp he, fun h ↦ ⟨mem_edges_dc3Left_iff.mpr h,
    fun e' he' _ ↦ (mem_edges_dc3Left_iff.mp he').trans h.symm⟩⟩

@[simp]
theorem minimalMissingEdges_dc3Left :
    dc3Left.minimalMissingEdges = {DirectedEdge.mk' 1 2 (by decide)} := by
  ext e; rw [DCGraph.mem_minimalMissingEdges_iff, Finset.mem_singleton]
  rcases directedEdge_three_cases e with rfl | rfl | rfl
  · simp [mem_edges_dc3Left_iff]
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun h ↦ edge01_ne_edge12.symm (mem_edges_dc3Left_iff.mp h),
      fun e' he' hle ↦ ?_⟩⟩
    rcases directedEdge_three_cases e' with rfl | rfl | rfl
    · exact absurd (mem_edges_dc3Left_iff.mpr rfl) he'
    · rfl
    · rw [DirectedEdge.le_iff] at hle; simp at hle
  · simp only [mem_edges_dc3Left_iff, edge01_ne_edge02.symm, not_false_eq_true, true_and,
      edge12_ne_edge02.symm, iff_false, not_forall]
    exact ⟨edge12, fun h ↦ edge01_ne_edge12.symm h, edge12_le_edge02, edge12_ne_edge02⟩

@[simp]
theorem maximalEdges_dc3Right : dc3Right.maximalEdges = {DirectedEdge.mk' 1 2 (by decide)} := by
  ext e; rw [DCGraph.mem_maximalEdges_iff, Finset.mem_singleton]
  exact ⟨fun ⟨he, _⟩ ↦ mem_edges_dc3Right_iff.mp he, fun h ↦ ⟨mem_edges_dc3Right_iff.mpr h,
    fun e' he' _ ↦ (mem_edges_dc3Right_iff.mp he').trans h.symm⟩⟩

@[simp]
theorem minimalMissingEdges_dc3Right :
    dc3Right.minimalMissingEdges = {DirectedEdge.mk' 0 1 (by decide)} := by
  ext e; rw [DCGraph.mem_minimalMissingEdges_iff, Finset.mem_singleton]
  rcases directedEdge_three_cases e with rfl | rfl | rfl
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun h ↦ edge01_ne_edge12 (mem_edges_dc3Right_iff.mp h),
      fun e' he' hle ↦ ?_⟩⟩
    rcases directedEdge_three_cases e' with rfl | rfl | rfl
    · rfl
    · exact absurd (mem_edges_dc3Right_iff.mpr rfl) he'
    · rw [DirectedEdge.le_iff] at hle; simp at hle
  · simp [mem_edges_dc3Right_iff]
  · simp only [mem_edges_dc3Right_iff, edge12_ne_edge02.symm, not_false_eq_true, true_and,
      edge01_ne_edge02.symm, iff_false, not_forall]
    exact ⟨edge01, fun h ↦ edge01_ne_edge12 h, edge01_le_edge02, edge01_ne_edge02⟩

/-- Figure 3 Hasse polynomial for the edge `(dc3Mid, dc3Top)`:
$d_1 q_3 - d_2 q_1 - d_3 q_2$. -/
def hassePolyTopMid (w : ParamSpace 3) : ℝ :=
  w.step 0 * w.cum 2 - w.step 1 * w.cum 0 - w.step 2 * w.cum 1

/-- Definitional formula for `hassePolyTopMid`. -/
theorem hassePolyTopMid_def (w : ParamSpace 3) :
    hassePolyTopMid w = w.step 0 * w.cum 2 - w.step 1 * w.cum 0 - w.step 2 * w.cum 1 := by rfl

/-- Figure 3 Hasse polynomial for the edge `(dc3Left, dc3Mid)`:
$d_1 q_2 q_3 + d_2 q_3 (q_2 - q_1) - d_3 q_2^2$. -/
def hassePolyMidLeft (w : ParamSpace 3) : ℝ :=
  w.step 0 * w.cum 1 * w.cum 2 + w.step 1 * w.cum 2 * (w.cum 1 - w.cum 0) - w.step 2 * w.cum 1 ^ 2

/-- Definitional formula for `hassePolyMidLeft`. -/
theorem hassePolyMidLeft_def (w : ParamSpace 3) :
    hassePolyMidLeft w =
      w.step 0 * w.cum 1 * w.cum 2 + w.step 1 * w.cum 2 * (w.cum 1 - w.cum 0) -
        w.step 2 * w.cum 1 ^ 2 := by rfl

/-- Figure 3 Hasse polynomial for the edge `(dc3Right, dc3Mid)`:
$d_1 q_3^2 - d_2 q_1 q_3 - d_3 q_1 (q_3 - q_2)$. -/
def hassePolyMidRight (w : ParamSpace 3) : ℝ :=
  w.step 0 * w.cum 2 ^ 2 - w.step 1 * w.cum 0 * w.cum 2 -
    w.step 2 * w.cum 0 * (w.cum 2 - w.cum 1)

/-- Definitional formula for `hassePolyMidRight`. -/
theorem hassePolyMidRight_def (w : ParamSpace 3) :
    hassePolyMidRight w =
      w.step 0 * w.cum 2 ^ 2 - w.step 1 * w.cum 0 * w.cum 2 -
        w.step 2 * w.cum 0 * (w.cum 2 - w.cum 1) := by rfl

/-- Figure 3 Hasse polynomial for the edge `(dc3Bot, dc3Left)`:
$d_1 q_2 - d_2 q_1$. -/
def hassePolyLeftBot (w : ParamSpace 3) : ℝ :=
  w.step 0 * w.cum 1 - w.step 1 * w.cum 0

/-- Definitional formula for `hassePolyLeftBot`. -/
theorem hassePolyLeftBot_def (w : ParamSpace 3) :
    hassePolyLeftBot w = w.step 0 * w.cum 1 - w.step 1 * w.cum 0 := by rfl

/-- Figure 3 Hasse polynomial for the edge `(dc3Bot, dc3Right)`:
$d_1 q_3 - d_3 q_1$. -/
def hassePolyRightBot (w : ParamSpace 3) : ℝ :=
  w.step 0 * w.cum 2 - w.step 2 * w.cum 0

/-- Definitional formula for `hassePolyRightBot`. -/
theorem hassePolyRightBot_def (w : ParamSpace 3) :
    hassePolyRightBot w = w.step 0 * w.cum 2 - w.step 2 * w.cum 0 := by rfl

private lemma rightEnd_dc3Left :
    dc3Left.rightEnd 0 = 1 ∧ dc3Left.rightEnd 1 = 1 ∧ dc3Left.rightEnd 2 = 2 := by
  have h0_ge : (1 : Fin 3) ≤ dc3Left.rightEnd 0 := by
    have h := DCGraph.mem_edges_iff_le_rightEnd.mp (mem_edges_dc3Left_iff.mpr rfl)
    simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at h; exact h
  have h0_le : dc3Left.rightEnd 0 ≤ 1 := by
    by_contra! hlt
    have h2 : dc3Left.rightEnd 0 = 2 := le_antisymm (Fin.le_last _) hlt
    exact edge01_ne_edge02 (mem_edges_dc3Left_iff.mp ((DCGraph.mk'_mem_edges_iff
      (by decide)).mpr (DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨by decide, h2.ge⟩))).symm
  have h1_le : dc3Left.rightEnd 1 ≤ 1 := by
    by_contra! hlt
    have h2 : dc3Left.rightEnd 1 = 2 := le_antisymm (Fin.le_last _) hlt
    exact edge01_ne_edge12 (mem_edges_dc3Left_iff.mp ((DCGraph.mk'_mem_edges_iff
      (by decide)).mpr (DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨by decide, h2.ge⟩))).symm
  exact ⟨le_antisymm h0_le h0_ge, le_antisymm h1_le (dc3Left.le_rightEnd 1), dc3Left.rightEnd_last⟩

private lemma rightEnd_dc3Right :
    dc3Right.rightEnd 0 = 0 ∧ dc3Right.rightEnd 1 = 2 ∧ dc3Right.rightEnd 2 = 2 := by
  have h0_le : dc3Right.rightEnd 0 ≤ 0 := by
    by_contra! hlt
    exact edge01_ne_edge12 (mem_edges_dc3Right_iff.mp ((DCGraph.mk'_mem_edges_iff
      (by decide)).mpr (DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨by decide, hlt⟩)))
  have h1_ge : (2 : Fin 3) ≤ dc3Right.rightEnd 1 := by
    have h := DCGraph.mem_edges_iff_le_rightEnd.mp (mem_edges_dc3Right_iff.mpr rfl)
    simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk'] at h; exact h
  exact ⟨le_antisymm h0_le (dc3Right.le_rightEnd 0), le_antisymm (Fin.le_last _) h1_ge,
    dc3Right.rightEnd_last⟩

private lemma dc3MidDenom_pos (w : ParamSpace 3) :
    0 < w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1) := by
  have hq1 : 0 < w.cum 1 ^ 2 := sq_pos_of_pos (w.cum_pos 1)
  have h10 : 0 < w.cum 1 - w.cum 0 := sub_pos.mpr (w.cum_strictMono (by decide))
  have h21 : 0 < w.cum 2 - w.cum 1 := sub_pos.mpr (w.cum_strictMono (by decide))
  linarith [mul_pos h10 h21]

private lemma three_pos : 0 < 3 := by decide

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by fin_cases i <;> assumption

private lemma zFormula_three_eq_of (G : DCGraph 3) (w : ParamSpace 3) (ζ : Fin 3 → ℝ)
    {r0 r1 : Fin 3} (hr0 : G.rightEnd 0 = r0) (hr1 : G.rightEnd 1 = r1)
    (h0 : w.step 0 = w.cum r0 * ζ 0 -
        (if (1 : Fin 3) ≤ r0 then (w.cum r0 - w.cum 0) * ζ 1 else 0) -
        (if (2 : Fin 3) ≤ r0 then (w.cum r0 - w.cum 1) * ζ 2 else 0))
    (h1 : w.step 1 = (w.cum r1 - w.cum r0) * ζ 0 + w.cum r0 * ζ 1 -
        (if (2 : Fin 3) ≤ r1 then
          (w.cum r1 - w.pref (max 2 (r0.val + 1))) * ζ 2 else 0))
    (h2 : w.step 2 = (w.cum 2 - w.cum r1) * ζ 0 + w.cum r1 * ζ 2) :
    zFormula G w three_pos = ζ := by
  symm
  rw [← isLinearSystemSol_iff_eq_zFormula, isLinearSystemSol_iff_step]
  have hp0 : G.prevRightEnd 0 = 0 := G.prevRightEnd_zero
  have hp1 : G.prevRightEnd 1 = r0 := by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, DCGraph.prevRightEnd_succ]; exact hr0
  have hp2 : G.prevRightEnd 2 = r1 := by
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, DCGraph.prevRightEnd_succ]; exact hr1
  have hr2 : G.rightEnd 2 = 2 := G.rightEnd_last
  have hz0 : (⟨0, three_pos⟩ : Fin 3) = 0 := rfl
  refine forall_fin_three ?_ ?_ ?_
  · rw [hz0, hp0, hr0, Finset.sum_filter, Fin.sum_univ_three]
    rw [ite_eq_right (fun hc ↦ absurd hc.1 (by decide)), zero_add]
    simp only [show ((0 : Fin 3) < 1 ∧ 1 ≤ r0) ↔ (1 : Fin 3) ≤ r0 from and_iff_right (by decide),
      show ((0 : Fin 3) < 2 ∧ 2 ≤ r0) ↔ (2 : Fin 3) ≤ r0 from and_iff_right (by decide)]
    rw [show max (↑(1 : Fin 3)) (↑(0 : Fin 3) + 1) = (0 : Fin 3).val + 1 from by decide,
      show max (↑(2 : Fin 3)) (↑(0 : Fin 3) + 1) = (1 : Fin 3).val + 1 from by decide,
      w.pref_succ_eq_cum 0, w.pref_succ_eq_cum 1, h0]
    ring
  · rw [hz0, hp1, hr1, Finset.sum_filter, Fin.sum_univ_three]
    rw [ite_eq_right (fun hc ↦ absurd hc.1 (by decide)),
      ite_eq_right (fun hc ↦ absurd hc.1 (by decide)), zero_add, zero_add]
    simp only [show ((1 : Fin 3) < 2 ∧ 2 ≤ r1) ↔ (2 : Fin 3) ≤ r1 from and_iff_right (by decide),
      Fin.val_two]
    exact h1
  · rw [hz0, hp2, hr2, Finset.sum_filter, Fin.sum_univ_three]
    rw [ite_eq_right (fun hc ↦ absurd hc.1 (by decide)),
      ite_eq_right (fun hc ↦ absurd hc.1 (by decide)),
      ite_eq_right (fun hc ↦ absurd hc.1 (by decide)), zero_add, zero_add, sub_zero]
    exact h2

private lemma zFormula_dc3Top (w : ParamSpace 3) :
    zFormula dc3Top w three_pos =
      ![(w.cum 2 * w.step 0 + (w.cum 2 - w.cum 0) * w.step 1 + (w.cum 2 - w.cum 1) * w.step 2) /
          w.cum 2 ^ 2,
        w.step 1 / w.cum 2,
        w.step 2 / w.cum 2] := by
  have hq2 : w.cum 2 ≠ 0 := (w.cum_pos 2).ne'
  refine zFormula_three_eq_of dc3Top w _ (r0 := 2) (r1 := 2)
    (by rw [dc3Top_def, DCGraph.rightEnd_complete]; exact Fin.ext (by decide))
    (by rw [dc3Top_def, DCGraph.rightEnd_complete]; exact Fin.ext (by decide)) ?_ ?_ ?_
  all_goals simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [ite_eq_left (by decide), ite_eq_left (by decide)]; field_simp [hq2]; ring
  · rw [ite_eq_left (by decide),
      show max 2 ((2 : Fin 3).val + 1) = (2 : Fin 3).val + 1 from by decide,
      w.pref_succ_eq_cum 2]
    field_simp [hq2]; ring
  · field_simp [hq2]; ring

private lemma zFormula_dc3Mid (w : ParamSpace 3) :
    zFormula dc3Mid w three_pos =
      ![(w.step 0 * w.cum 1 * w.cum 2 + w.step 1 * (w.cum 1 - w.cum 0) * w.cum 2 +
            w.step 2 * (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1)) /
          (w.cum 2 * (w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1))),
        (w.step 1 * w.cum 1 * w.cum 2 + w.step 2 * w.cum 1 * (w.cum 2 - w.cum 1) -
            w.step 0 * (w.cum 2 - w.cum 1) * w.cum 2) /
          (w.cum 2 * (w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1))),
        w.step 2 / w.cum 2] := by
  have hq2 : w.cum 2 ≠ 0 := (w.cum_pos 2).ne'
  have hD : w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1) ≠ 0 :=
    (dc3MidDenom_pos w).ne'
  refine zFormula_three_eq_of dc3Mid w _ (r0 := 1) (r1 := 2)
    (by rw [dc3Mid_def, DCGraph.rightEnd_line, dite_eq_left (by decide)]; exact Fin.ext (by decide))
    (by rw [dc3Mid_def, DCGraph.rightEnd_line, dite_eq_left (by decide)]; exact Fin.ext (by decide))
    ?_ ?_ ?_
  all_goals simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), sub_zero]
    field_simp [hq2, hD]; ring
  · rw [ite_eq_left (by decide),
      show max 2 ((1 : Fin 3).val + 1) = (1 : Fin 3).val + 1 from by decide,
      w.pref_succ_eq_cum 1]
    set D := w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1)
    have hqD : w.cum 2 * D ≠ 0 := mul_ne_zero hq2 hD
    apply mul_right_cancel₀ hqD
    simp only [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hqD]
    rw [show (w.step 2 / w.cum 2) * (w.cum 2 * D) = w.step 2 * D by
      rw [← mul_assoc, div_mul_cancel₀ _ hq2]]
    dsimp [D]; ring
  · field_simp [hq2]; ring

private lemma zFormula_dc3Left (w : ParamSpace 3) :
    zFormula dc3Left w three_pos =
      ![(w.step 0 * w.cum 1 + w.step 1 * (w.cum 1 - w.cum 0)) / w.cum 1 ^ 2,
        w.step 1 / w.cum 1,
        (w.step 2 - (w.cum 2 - w.cum 1) *
            ((w.step 0 * w.cum 1 + w.step 1 * (w.cum 1 - w.cum 0)) / w.cum 1 ^ 2)) /
          w.cum 1] := by
  obtain ⟨hr0, hr1, _⟩ := rightEnd_dc3Left
  have hq1 : w.cum 1 ≠ 0 := (w.cum_pos 1).ne'
  refine zFormula_three_eq_of dc3Left w _ hr0 hr1 ?_ ?_ ?_
  all_goals simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), sub_zero]; field_simp [hq1]; ring
  · rw [ite_eq_right (by decide), sub_zero]; field_simp [hq1]; ring
  · field_simp [hq1]; ring

private lemma zFormula_dc3Right (w : ParamSpace 3) :
    zFormula dc3Right w three_pos =
      ![w.step 0 / w.cum 0,
        (w.step 1 * w.cum 0 * w.cum 2 - w.step 0 * (w.cum 2 - w.cum 0) * w.cum 2 +
            w.step 2 * w.cum 0 * (w.cum 2 - w.cum 1)) /
          (w.cum 0 ^ 2 * w.cum 2),
        w.step 2 / w.cum 2] := by
  obtain ⟨hr0, hr1, _⟩ := rightEnd_dc3Right
  have hq0 : w.cum 0 ≠ 0 := (w.cum_pos 0).ne'
  have hq2 : w.cum 2 ≠ 0 := (w.cum_pos 2).ne'
  refine zFormula_three_eq_of dc3Right w _ hr0 hr1 ?_ ?_ ?_
  all_goals simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_zero, sub_zero]; field_simp [hq0]
  · rw [ite_eq_left (by decide),
      show max 2 ((0 : Fin 3).val + 1) = (1 : Fin 3).val + 1 from by decide,
      w.pref_succ_eq_cum 1]
    field_simp [hq0, hq2]; ring
  · field_simp [hq2]; ring

private lemma zFormula_dc3Bot (w : ParamSpace 3) :
    zFormula dc3Bot w three_pos =
      ![w.step 0 / w.cum 0,
        (w.step 1 * w.cum 0 - w.step 0 * (w.cum 1 - w.cum 0)) / w.cum 0 ^ 2,
        (w.step 2 * w.cum 0 - w.step 0 * (w.cum 2 - w.cum 1)) / (w.cum 0 * w.cum 1)] := by
  have hq0 : w.cum 0 ≠ 0 := (w.cum_pos 0).ne'
  have hq1 : w.cum 1 ≠ 0 := (w.cum_pos 1).ne'
  refine zFormula_three_eq_of dc3Bot w _
    (by rw [dc3Bot_def, DCGraph.rightEnd_empty]) (by rw [dc3Bot_def, DCGraph.rightEnd_empty])
    ?_ ?_ ?_
  all_goals simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_zero, sub_zero]; field_simp [hq0]
  · rw [ite_eq_right (by decide), sub_zero]; field_simp [hq0]; ring
  · field_simp [hq0, hq1]; ring

private lemma edgeZFormula_three_01 (G : DCGraph 3) (w : ParamSpace 3) :
    edgeZFormula G w three_pos edge01 = zFormula G w three_pos 1 := by
  have hf : (Finset.univ.filter fun k : Fin 3 ↦ edge01.src < k ∧ k ≤ edge01.dst) = {1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      DirectedEdge.src_mk', DirectedEdge.dst_mk']
    fin_cases k <;> decide
  rw [edgeZFormula_eq_sum, hf, Finset.sum_singleton]

private lemma edgeZFormula_three_12 (G : DCGraph 3) (w : ParamSpace 3) :
    edgeZFormula G w three_pos edge12 = zFormula G w three_pos 2 := by
  have hf : (Finset.univ.filter fun k : Fin 3 ↦ edge12.src < k ∧ k ≤ edge12.dst) = {2} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      DirectedEdge.src_mk', DirectedEdge.dst_mk']
    fin_cases k <;> decide
  rw [edgeZFormula_eq_sum, hf, Finset.sum_singleton]

private lemma edgeZFormula_three_02 (G : DCGraph 3) (w : ParamSpace 3) :
    edgeZFormula G w three_pos edge02 = zFormula G w three_pos 1 + zFormula G w three_pos 2 := by
  have hf : (Finset.univ.filter fun k : Fin 3 ↦ edge02.src < k ∧ k ≤ edge02.dst) = {1, 2} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, DirectedEdge.src_mk', DirectedEdge.dst_mk']
    fin_cases k <;> decide
  rw [edgeZFormula_eq_sum, hf, Finset.sum_pair (by decide)]

private lemma div_nonneg_iff_of_pos_right {a b : ℝ} (hb : 0 < b) : 0 ≤ a / b ↔ 0 ≤ a :=
  ⟨fun h ↦ div_mul_cancel₀ a hb.ne' ▸ mul_nonneg h hb.le, fun ha ↦ div_nonneg ha hb.le⟩

private lemma div_nonpos_iff_of_pos_right {a b : ℝ} (hb : 0 < b) : a / b ≤ 0 ↔ a ≤ 0 := by
  rw [← neg_nonneg, ← neg_div, div_nonneg_iff_of_pos_right hb, neg_nonneg]

private lemma div_neg_iff_of_pos_right {a b : ℝ} (hb : 0 < b) : a / b < 0 ↔ a < 0 := by
  rw [← neg_pos, ← neg_div, div_pos_iff_of_pos_right hb, neg_pos]

/-- Proportionality identity on the upper endpoint `dc3Top` of `(dc3Mid, dc3Top)`. -/
theorem zFormula_sub_edgeZFormula_dc3Top (w : ParamSpace 3) :
    zFormula dc3Top w (by decide) 0 -
        edgeZFormula dc3Top w (by decide) (DirectedEdge.mk' 0 2 (by decide)) =
      hassePolyTopMid w / w.cum 2 ^ 2 := by
  rw [edgeZFormula_three_02, zFormula_dc3Top, hassePolyTopMid_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [(w.cum_pos 2).ne']; ring

/-- Proportionality identity on the lower endpoint `dc3Mid` of `(dc3Mid, dc3Top)`. -/
theorem zFormula_sub_edgeZFormula_dc3Mid_top (w : ParamSpace 3) :
    zFormula dc3Mid w (by decide) 0 -
        edgeZFormula dc3Mid w (by decide) (DirectedEdge.mk' 0 2 (by decide)) =
      hassePolyTopMid w / (w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1)) := by
  rw [edgeZFormula_three_02, zFormula_dc3Mid, hassePolyTopMid_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set D := w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1)
  have hq2 : w.cum 2 ≠ 0 := (w.cum_pos 2).ne'
  have hD : D ≠ 0 := (dc3MidDenom_pos w).ne'
  have hqD : w.cum 2 * D ≠ 0 := mul_ne_zero hq2 hD
  apply mul_right_cancel₀ hqD
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ hqD,
    show (w.step 2 / w.cum 2) * (w.cum 2 * D) = w.step 2 * D by
      rw [← mul_assoc, div_mul_cancel₀ _ hq2],
    show ((w.step 0 * w.cum 2 - w.step 1 * w.cum 0 - w.step 2 * w.cum 1) / D) * (w.cum 2 * D) =
      (w.step 0 * w.cum 2 - w.step 1 * w.cum 0 - w.step 2 * w.cum 1) * w.cum 2 by
      rw [mul_comm (w.cum 2) D, ← mul_assoc, div_mul_cancel₀ _ hD]]
  dsimp [D]; ring

/-- Proportionality identity on the upper endpoint `dc3Mid` of `(dc3Left, dc3Mid)`. -/
theorem zFormula_sub_edgeZFormula_dc3Mid_left (w : ParamSpace 3) :
    zFormula dc3Mid w (by decide) 0 -
        edgeZFormula dc3Mid w (by decide) (DirectedEdge.mk' 1 2 (by decide)) =
      hassePolyMidLeft w /
        (w.cum 2 * (w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1))) := by
  rw [edgeZFormula_three_12, zFormula_dc3Mid, hassePolyMidLeft_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
  set D := w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1)
  have hq2 : w.cum 2 ≠ 0 := (w.cum_pos 2).ne'
  have hqD : w.cum 2 * D ≠ 0 := mul_ne_zero hq2 (dc3MidDenom_pos w).ne'
  apply mul_right_cancel₀ hqD
  simp only [sub_mul, div_mul_cancel₀ _ hqD,
    show (w.step 2 / w.cum 2) * (w.cum 2 * D) = w.step 2 * D by
      rw [← mul_assoc, div_mul_cancel₀ _ hq2]]
  dsimp [D]; ring

/-- Proportionality identity on the lower endpoint `dc3Left` of `(dc3Left, dc3Mid)`. -/
theorem zFormula_sub_edgeZFormula_dc3Left_mid (w : ParamSpace 3) :
    zFormula dc3Left w (by decide) 0 -
        edgeZFormula dc3Left w (by decide) (DirectedEdge.mk' 1 2 (by decide)) =
      hassePolyMidLeft w / w.cum 1 ^ 3 := by
  rw [edgeZFormula_three_12, zFormula_dc3Left, hassePolyMidLeft_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp [(w.cum_pos 1).ne']; ring

/-- Proportionality identity on the upper endpoint `dc3Mid` of `(dc3Right, dc3Mid)`. -/
theorem zFormula_sub_edgeZFormula_dc3Mid_right (w : ParamSpace 3) :
    zFormula dc3Mid w (by decide) 0 -
        edgeZFormula dc3Mid w (by decide) (DirectedEdge.mk' 0 1 (by decide)) =
      hassePolyMidRight w /
        (w.cum 2 * (w.cum 1 ^ 2 + (w.cum 1 - w.cum 0) * (w.cum 2 - w.cum 1))) := by
  rw [edgeZFormula_three_01, zFormula_dc3Mid, hassePolyMidRight_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(w.cum_pos 2).ne', (dc3MidDenom_pos w).ne']; ring

/-- Proportionality identity on the lower endpoint `dc3Right` of `(dc3Right, dc3Mid)`. -/
theorem zFormula_sub_edgeZFormula_dc3Right_mid (w : ParamSpace 3) :
    zFormula dc3Right w (by decide) 0 -
        edgeZFormula dc3Right w (by decide) (DirectedEdge.mk' 0 1 (by decide)) =
      hassePolyMidRight w / (w.cum 0 ^ 2 * w.cum 2) := by
  rw [edgeZFormula_three_01, zFormula_dc3Right, hassePolyMidRight_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(w.cum_pos 0).ne', (w.cum_pos 2).ne']; ring

/-- Proportionality identity on the upper endpoint `dc3Left` of `(dc3Bot, dc3Left)`. -/
theorem zFormula_sub_edgeZFormula_dc3Left_bot (w : ParamSpace 3) :
    zFormula dc3Left w (by decide) 0 -
        edgeZFormula dc3Left w (by decide) (DirectedEdge.mk' 0 1 (by decide)) =
      hassePolyLeftBot w / w.cum 1 ^ 2 := by
  rw [edgeZFormula_three_01, zFormula_dc3Left, hassePolyLeftBot_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(w.cum_pos 1).ne']; ring

/-- Proportionality identity on the lower endpoint `dc3Bot` of `(dc3Bot, dc3Left)`. -/
theorem zFormula_sub_edgeZFormula_dc3Bot_left (w : ParamSpace 3) :
    zFormula dc3Bot w (by decide) 0 -
        edgeZFormula dc3Bot w (by decide) (DirectedEdge.mk' 0 1 (by decide)) =
      hassePolyLeftBot w / w.cum 0 ^ 2 := by
  rw [edgeZFormula_three_01, zFormula_dc3Bot, hassePolyLeftBot_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(w.cum_pos 0).ne']; ring

/-- Proportionality identity on the upper endpoint `dc3Right` of `(dc3Bot, dc3Right)`. -/
theorem zFormula_sub_edgeZFormula_dc3Right_bot (w : ParamSpace 3) :
    zFormula dc3Right w (by decide) 0 -
        edgeZFormula dc3Right w (by decide) (DirectedEdge.mk' 1 2 (by decide)) =
      hassePolyRightBot w / (w.cum 0 * w.cum 2) := by
  rw [edgeZFormula_three_12, zFormula_dc3Right, hassePolyRightBot_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
  rw [div_sub_div _ _ (w.cum_pos 0).ne' (w.cum_pos 2).ne']; congr 1; ring

/-- Proportionality identity on the lower endpoint `dc3Bot` of `(dc3Bot, dc3Right)`. -/
theorem zFormula_sub_edgeZFormula_dc3Bot_right (w : ParamSpace 3) :
    zFormula dc3Bot w (by decide) 0 -
        edgeZFormula dc3Bot w (by decide) (DirectedEdge.mk' 1 2 (by decide)) =
      hassePolyRightBot w / (w.cum 0 * w.cum 1) := by
  rw [edgeZFormula_three_12, zFormula_dc3Bot, hassePolyRightBot_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp [(w.cum_pos 0).ne', (w.cum_pos 1).ne']; ring

private lemma maximalEdges_dc3Top : dc3Top.maximalEdges = {edge02} := by
  rw [dc3Top_def, DCGraph.maximalEdges_complete, dite_eq_left (by decide)]
  congr 1

private lemma minimalMissingEdges_dc3Top : dc3Top.minimalMissingEdges = ∅ := by
  rw [dc3Top_def, DCGraph.minimalMissingEdges_complete]

private lemma maximalEdges_dc3Mid : dc3Mid.maximalEdges = {edge01, edge12} := by
  rw [dc3Mid_def, DCGraph.maximalEdges_line]
  ext e; rw [← dc3Mid_def, mem_edges_dc3Mid_iff, Finset.mem_insert, Finset.mem_singleton]

private lemma minimalMissingEdges_dc3Mid : dc3Mid.minimalMissingEdges = {edge02} := by
  rw [dc3Mid_def, DCGraph.minimalMissingEdges_line]
  ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases directedEdge_three_cases e with rfl | rfl | rfl <;>
    simp [DirectedEdge.ext_iff]

private lemma maximalEdges_dc3Bot : dc3Bot.maximalEdges = ∅ := by
  rw [dc3Bot_def, DCGraph.maximalEdges_empty]

private lemma minimalMissingEdges_dc3Bot : dc3Bot.minimalMissingEdges = {edge01, edge12} := by
  rw [dc3Bot_def, DCGraph.minimalMissingEdges_empty]
  ext e; rw [← dc3Mid_def, mem_edges_dc3Mid_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exact characterization of `paramRegion dc3Top` via `hassePolyTopMid`. -/
theorem mem_paramRegion_dc3Top_iff (w : ParamSpace 3) :
    w ∈ paramRegion dc3Top (by decide) ↔ 0 < hassePolyTopMid w := by
  rw [mem_paramRegion_iff_edgeRelCond, maximalEdges_dc3Top, minimalMissingEdges_dc3Top,
    and_iff_left (edgeRelCond_empty _ _ _ _), edgeRelCond_gt_iff]
  simp only [Finset.mem_singleton, forall_eq, show (⟨0, three_pos⟩ : Fin 3) = 0 from rfl]
  rw [← sub_pos, zFormula_sub_edgeZFormula_dc3Top,
    div_pos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 2))]

/-- Exact characterization of `paramRegion dc3Mid` via `hassePoly*`. -/
theorem mem_paramRegion_dc3Mid_iff (w : ParamSpace 3) :
    w ∈ paramRegion dc3Mid (by decide) ↔
      0 < hassePolyMidRight w ∧ 0 < hassePolyMidLeft w ∧ hassePolyTopMid w ≤ 0 := by
  rw [mem_paramRegion_iff_edgeRelCond, edgeRelCond_gt_iff, edgeRelCond_le_iff,
    maximalEdges_dc3Mid, minimalMissingEdges_dc3Mid]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    show (⟨0, three_pos⟩ : Fin 3) = 0 from rfl]
  rw [and_congr (and_congr sub_pos.symm sub_pos.symm) sub_nonpos.symm,
    zFormula_sub_edgeZFormula_dc3Mid_right, zFormula_sub_edgeZFormula_dc3Mid_left,
    zFormula_sub_edgeZFormula_dc3Mid_top, div_nonpos_iff_of_pos_right (dc3MidDenom_pos w)]
  simp_rw [div_pos_iff_of_pos_right (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w))]
  exact and_assoc

/-- Exact characterization of `paramRegion dc3Left` via `hassePoly*`. -/
theorem mem_paramRegion_dc3Left_iff (w : ParamSpace 3) :
    w ∈ paramRegion dc3Left (by decide) ↔
      0 < hassePolyLeftBot w ∧ hassePolyMidLeft w ≤ 0 := by
  rw [mem_paramRegion_iff_edgeRelCond, edgeRelCond_gt_iff, edgeRelCond_le_iff,
    maximalEdges_dc3Left, minimalMissingEdges_dc3Left]
  simp only [Finset.mem_singleton, forall_eq, show (⟨0, three_pos⟩ : Fin 3) = 0 from rfl]
  rw [and_congr sub_pos.symm sub_nonpos.symm, zFormula_sub_edgeZFormula_dc3Left_bot,
    zFormula_sub_edgeZFormula_dc3Left_mid,
    div_pos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 1)),
    div_nonpos_iff_of_pos_right (pow_pos (w.cum_pos 1) 3)]

/-- Exact characterization of `paramRegion dc3Right` via `hassePoly*`. -/
theorem mem_paramRegion_dc3Right_iff (w : ParamSpace 3) :
    w ∈ paramRegion dc3Right (by decide) ↔
      0 < hassePolyRightBot w ∧ hassePolyMidRight w ≤ 0 := by
  rw [mem_paramRegion_iff_edgeRelCond, edgeRelCond_gt_iff, edgeRelCond_le_iff,
    maximalEdges_dc3Right, minimalMissingEdges_dc3Right]
  simp only [Finset.mem_singleton, forall_eq, show (⟨0, three_pos⟩ : Fin 3) = 0 from rfl]
  rw [and_congr sub_pos.symm sub_nonpos.symm, zFormula_sub_edgeZFormula_dc3Right_bot,
    zFormula_sub_edgeZFormula_dc3Right_mid,
    div_pos_iff_of_pos_right (mul_pos (w.cum_pos 0) (w.cum_pos 2)),
    div_nonpos_iff_of_pos_right (mul_pos (sq_pos_of_pos (w.cum_pos 0)) (w.cum_pos 2))]

/-- Exact characterization of `paramRegion dc3Bot` via `hassePoly*`. -/
theorem mem_paramRegion_dc3Bot_iff (w : ParamSpace 3) :
    w ∈ paramRegion dc3Bot (by decide) ↔
      hassePolyLeftBot w ≤ 0 ∧ hassePolyRightBot w ≤ 0 := by
  rw [mem_paramRegion_iff_edgeRelCond, maximalEdges_dc3Bot, minimalMissingEdges_dc3Bot,
    and_iff_right (edgeRelCond_empty _ _ _ _), edgeRelCond_le_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    show (⟨0, three_pos⟩ : Fin 3) = 0 from rfl]
  rw [and_congr sub_nonpos.symm sub_nonpos.symm, zFormula_sub_edgeZFormula_dc3Bot_left,
    zFormula_sub_edgeZFormula_dc3Bot_right,
    div_nonpos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 0)),
    div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 0) (w.cum_pos 1))]

private lemma hassePoly_signs_of {G_up G_dn : DCGraph 3} {w : ParamSpace 3}
    {e : DirectedEdge 3} {p D_up D_dn : ℝ}
    (he_up : e ∈ G_up.maximalEdges) (he_dn : e ∈ G_dn.minimalMissingEdges)
    (hD_up : 0 < D_up) (hD_dn : 0 < D_dn)
    (h_up : zFormula G_up w three_pos 0 - edgeZFormula G_up w three_pos e = p / D_up)
    (h_dn : zFormula G_dn w three_pos 0 - edgeZFormula G_dn w three_pos e = p / D_dn) :
    (w ∈ paramRegion G_up (by decide) → 0 < p) ∧
    (w ∈ paramRegion G_dn (by decide) → p ≤ 0) ∧
    (w ∈ interior (paramRegion G_dn (by decide)) → p < 0) ∧
    (w ∈ frontier (paramRegion G_up (by decide)) ∩
        frontier (paramRegion G_dn (by decide)) → p = 0) := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_, fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hmax := (mem_paramRegion_iff_edgeRelCond.mp hw).1
    rw [edgeRelCond_gt_iff] at hmax
    exact (div_pos_iff_of_pos_right hD_up).mp (h_up ▸ sub_pos.mpr (hmax e he_up))
  · have hmin := (mem_paramRegion_iff_edgeRelCond.mp hw).2
    rw [edgeRelCond_le_iff] at hmin
    exact (div_nonpos_iff_of_pos_right hD_dn).mp (h_dn ▸ sub_nonpos.mpr (hmin e he_dn))
  · have hmin := (mem_interior_paramRegion_iff_edgeRelCond.mp hw).2
    rw [edgeRelCond_lt_iff] at hmin
    exact (div_neg_iff_of_pos_right hD_dn).mp (h_dn ▸ sub_neg.mpr (hmin e he_dn))
  · have hc_up := (mem_closure_paramRegion_iff_edgeRelCond.mp (frontier_subset_closure hw.1)).1
    have hc_dn := (mem_closure_paramRegion_iff_edgeRelCond.mp (frontier_subset_closure hw.2)).2
    rw [edgeRelCond_ge_iff] at hc_up
    rw [edgeRelCond_le_iff] at hc_dn
    exact le_antisymm
      ((div_nonpos_iff_of_pos_right hD_dn).mp (h_dn ▸ sub_nonpos.mpr (hc_dn e he_dn)))
      ((div_nonneg_iff_of_pos_right hD_up).mp (h_up ▸ sub_nonneg.mpr (hc_up e he_up)))

/-- Sign properties of `hassePolyTopMid` across `dc3Top`, `dc3Mid`, and their boundary. -/
theorem hassePolyTopMid_signs (w : ParamSpace 3) :
    (w ∈ paramRegion dc3Top (by decide) → 0 < hassePolyTopMid w) ∧
    (w ∈ paramRegion dc3Mid (by decide) → hassePolyTopMid w ≤ 0) ∧
    (w ∈ interior (paramRegion dc3Mid (by decide)) → hassePolyTopMid w < 0) ∧
    (w ∈ frontier (paramRegion dc3Top (by decide)) ∩
        frontier (paramRegion dc3Mid (by decide)) → hassePolyTopMid w = 0) :=
  hassePoly_signs_of (by rw [maximalEdges_dc3Top]; simp) (by rw [minimalMissingEdges_dc3Mid]; simp)
    (sq_pos_of_pos (w.cum_pos 2)) (dc3MidDenom_pos w)
    (zFormula_sub_edgeZFormula_dc3Top w) (zFormula_sub_edgeZFormula_dc3Mid_top w)

/-- Sign properties of `hassePolyMidLeft` across `dc3Mid`, `dc3Left`, and their boundary. -/
theorem hassePolyMidLeft_signs (w : ParamSpace 3) :
    (w ∈ paramRegion dc3Mid (by decide) → 0 < hassePolyMidLeft w) ∧
    (w ∈ paramRegion dc3Left (by decide) → hassePolyMidLeft w ≤ 0) ∧
    (w ∈ interior (paramRegion dc3Left (by decide)) → hassePolyMidLeft w < 0) ∧
    (w ∈ frontier (paramRegion dc3Mid (by decide)) ∩
        frontier (paramRegion dc3Left (by decide)) → hassePolyMidLeft w = 0) :=
  hassePoly_signs_of (by rw [maximalEdges_dc3Mid]; simp) (by rw [minimalMissingEdges_dc3Left]; simp)
    (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w)) (pow_pos (w.cum_pos 1) 3)
    (zFormula_sub_edgeZFormula_dc3Mid_left w) (zFormula_sub_edgeZFormula_dc3Left_mid w)

/-- Sign properties of `hassePolyMidRight` across `dc3Mid`, `dc3Right`, and their boundary. -/
theorem hassePolyMidRight_signs (w : ParamSpace 3) :
    (w ∈ paramRegion dc3Mid (by decide) → 0 < hassePolyMidRight w) ∧
    (w ∈ paramRegion dc3Right (by decide) → hassePolyMidRight w ≤ 0) ∧
    (w ∈ interior (paramRegion dc3Right (by decide)) → hassePolyMidRight w < 0) ∧
    (w ∈ frontier (paramRegion dc3Mid (by decide)) ∩
        frontier (paramRegion dc3Right (by decide)) → hassePolyMidRight w = 0) :=
  hassePoly_signs_of (by rw [maximalEdges_dc3Mid]; simp)
    (by rw [minimalMissingEdges_dc3Right]; simp)
    (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w))
    (mul_pos (sq_pos_of_pos (w.cum_pos 0)) (w.cum_pos 2))
    (zFormula_sub_edgeZFormula_dc3Mid_right w) (zFormula_sub_edgeZFormula_dc3Right_mid w)

/-- Sign properties of `hassePolyLeftBot` across `dc3Left`, `dc3Bot`, and their boundary. -/
theorem hassePolyLeftBot_signs (w : ParamSpace 3) :
    (w ∈ paramRegion dc3Left (by decide) → 0 < hassePolyLeftBot w) ∧
    (w ∈ paramRegion dc3Bot (by decide) → hassePolyLeftBot w ≤ 0) ∧
    (w ∈ interior (paramRegion dc3Bot (by decide)) → hassePolyLeftBot w < 0) ∧
    (w ∈ frontier (paramRegion dc3Left (by decide)) ∩
        frontier (paramRegion dc3Bot (by decide)) → hassePolyLeftBot w = 0) :=
  hassePoly_signs_of (by rw [maximalEdges_dc3Left]; simp) (by rw [minimalMissingEdges_dc3Bot]; simp)
    (sq_pos_of_pos (w.cum_pos 1)) (sq_pos_of_pos (w.cum_pos 0))
    (zFormula_sub_edgeZFormula_dc3Left_bot w) (zFormula_sub_edgeZFormula_dc3Bot_left w)

/-- Sign properties of `hassePolyRightBot` across `dc3Right`, `dc3Bot`, and their boundary. -/
theorem hassePolyRightBot_signs (w : ParamSpace 3) :
    (w ∈ paramRegion dc3Right (by decide) → 0 < hassePolyRightBot w) ∧
    (w ∈ paramRegion dc3Bot (by decide) → hassePolyRightBot w ≤ 0) ∧
    (w ∈ interior (paramRegion dc3Bot (by decide)) → hassePolyRightBot w < 0) ∧
    (w ∈ frontier (paramRegion dc3Right (by decide)) ∩
        frontier (paramRegion dc3Bot (by decide)) → hassePolyRightBot w = 0) :=
  hassePoly_signs_of (by rw [maximalEdges_dc3Right]; simp)
    (by rw [minimalMissingEdges_dc3Bot]; simp)
    (mul_pos (w.cum_pos 0) (w.cum_pos 2)) (mul_pos (w.cum_pos 0) (w.cum_pos 1))
    (zFormula_sub_edgeZFormula_dc3Right_bot w) (zFormula_sub_edgeZFormula_dc3Bot_right w)

private lemma dc3Top_edges_card : dc3Top.edges.card = 3 := by
  have he : dc3Top.edges = {edge01, edge12, edge02} := by
    ext e; rw [dc3Top_def, DCGraph.edges_complete, eq_true (Finset.mem_univ _), true_iff,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact directedEdge_three_cases e
  rw [he, Finset.card_insert_of_notMem (by simp), Finset.card_pair edge12_ne_edge02]

private lemma dc3Mid_edges_card : dc3Mid.edges.card = 2 := by
  have he : dc3Mid.edges = {edge01, edge12} := by
    ext e; rw [mem_edges_dc3Mid_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [he, Finset.card_pair edge01_ne_edge12]

private lemma dc3_not_covBy_of_card {G₁ G₂ : DCGraph 3}
    (hcard : G₁.edges.card + 1 ≠ G₂.edges.card) : ¬ CovBy G₁ G₂ := by
  intro h; rw [covBy_iff_lt_and_card_symmDiff_eq_one, DCGraph.lt_iff_edges_ssubset] at h
  have hsym : symmDiff G₁.edges G₂.edges = G₂.edges \ G₁.edges := by
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    exact ⟨fun ha ↦ ha.elim (fun ⟨h1, h2⟩ ↦ absurd (h.1.subset h1) h2) id, Or.inr⟩
  have hcs := Finset.card_sdiff_of_subset h.1.subset
  have hlt := Finset.card_lt_card h.1
  rw [← hsym, h.2] at hcs; omega

private lemma covBy_dc3_diff_mem {G₁ G₂ : DCGraph 3} {e : DirectedEdge 3}
    (hc : CovBy G₁ G₂) (hs : symmDiff G₁.edges G₂.edges = {e}) :
    (G₁ = dc3Bot ∧ G₂ = dc3Left ∧ e = edge01) ∨
    (G₁ = dc3Bot ∧ G₂ = dc3Right ∧ e = edge12) ∨
    (G₁ = dc3Left ∧ G₂ = dc3Mid ∧ e = edge12) ∨
    (G₁ = dc3Right ∧ G₂ = dc3Mid ∧ e = edge01) ∨
    (G₁ = dc3Mid ∧ G₂ = dc3Top ∧ e = edge02) := by
  rcases eq_dc3_cases G₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases eq_dc3_cases G₂ with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Or.inl ⟨rfl, rfl,
          Finset.singleton_injective (symmDiff_dc3Bot_dc3Left.symm.trans hs).symm⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl,
          Finset.singleton_injective (symmDiff_dc3Bot_dc3Right.symm.trans hs).symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
          Finset.singleton_injective (symmDiff_dc3Left_dc3Mid.symm.trans hs).symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
          Finset.singleton_injective (symmDiff_dc3Right_dc3Mid.symm.trans hs).symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl,
          Finset.singleton_injective (symmDiff_dc3Mid_dc3Top.symm.trans hs).symm⟩)))
      | exact absurd hc (dc3_not_covBy_of_card (by
          simp only [dc3Top_edges_card, dc3Mid_edges_card, dc3Left_def, dc3Right_def,
            dc3Bot_def, DCGraph.edges_empty, Finset.card_singleton, Finset.card_empty]; omega))

/-- **Example 5.10 (corrected neighbor-sign characterization, `main.tex:1672`):**
`w ∈ paramRegion G` iff $z_1^{(G')} - Z_{e}^{(G')} > 0$ for every lower neighbor `G' ⋖ G` and
$z_1^{(G')} - Z_{e}^{(G')} \le 0$ for every upper neighbor `G ⋖ G'`. This corrects
`main.tex:1672`, which swaps ascending and descending signs and writes $F$ for $Z$. -/
theorem exDC3_neighbor_sign_iff (G : DCGraph 3) (w : ParamSpace 3) :
    w ∈ paramRegion G (by decide) ↔
      (∀ (G' : DCGraph 3) (e : DirectedEdge 3),
        CovBy G' G → symmDiff G'.edges G.edges = {e} →
        0 < zFormula G' w (by decide) 0 - edgeZFormula G' w (by decide) e) ∧
      (∀ (G' : DCGraph 3) (e : DirectedEdge 3),
        CovBy G G' → symmDiff G.edges G'.edges = {e} →
        zFormula G' w (by decide) 0 - edgeZFormula G' w (by decide) e ≤ 0) := by
  constructor
  · intro hw
    refine ⟨fun G' e hc hs ↦ ?_, fun G' e hc hs ↦ ?_⟩
    · rcases covBy_dc3_diff_mem hc hs with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [zFormula_sub_edgeZFormula_dc3Bot_left,
          div_pos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 0))]
        exact ((mem_paramRegion_dc3Left_iff w).mp hw).1
      · rw [zFormula_sub_edgeZFormula_dc3Bot_right,
          div_pos_iff_of_pos_right (mul_pos (w.cum_pos 0) (w.cum_pos 1))]
        exact ((mem_paramRegion_dc3Right_iff w).mp hw).1
      · rw [zFormula_sub_edgeZFormula_dc3Left_mid,
          div_pos_iff_of_pos_right (pow_pos (w.cum_pos 1) 3)]
        exact ((mem_paramRegion_dc3Mid_iff w).mp hw).2.1
      · rw [zFormula_sub_edgeZFormula_dc3Right_mid,
          div_pos_iff_of_pos_right (mul_pos (sq_pos_of_pos (w.cum_pos 0)) (w.cum_pos 2))]
        exact ((mem_paramRegion_dc3Mid_iff w).mp hw).1
      · rw [zFormula_sub_edgeZFormula_dc3Mid_top, div_pos_iff_of_pos_right (dc3MidDenom_pos w)]
        exact (mem_paramRegion_dc3Top_iff w).mp hw
    · rcases covBy_dc3_diff_mem hc hs with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [zFormula_sub_edgeZFormula_dc3Left_bot,
          div_nonpos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 1))]
        exact ((mem_paramRegion_dc3Bot_iff w).mp hw).1
      · rw [zFormula_sub_edgeZFormula_dc3Right_bot,
          div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 0) (w.cum_pos 2))]
        exact ((mem_paramRegion_dc3Bot_iff w).mp hw).2
      · rw [zFormula_sub_edgeZFormula_dc3Mid_left,
          div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w))]
        exact ((mem_paramRegion_dc3Left_iff w).mp hw).2
      · rw [zFormula_sub_edgeZFormula_dc3Mid_right,
          div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w))]
        exact ((mem_paramRegion_dc3Right_iff w).mp hw).2
      · rw [zFormula_sub_edgeZFormula_dc3Top,
          div_nonpos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 2))]
        exact ((mem_paramRegion_dc3Mid_iff w).mp hw).2.2
  · rintro ⟨hd, hu⟩
    rcases eq_dc3_cases G with rfl | rfl | rfl | rfl | rfl
    · rw [mem_paramRegion_dc3Top_iff]
      have h := hd dc3Mid edge02 dc3Mid_covBy_dc3Top symmDiff_dc3Mid_dc3Top
      rwa [zFormula_sub_edgeZFormula_dc3Mid_top, div_pos_iff_of_pos_right (dc3MidDenom_pos w)] at h
    · rw [mem_paramRegion_dc3Mid_iff]
      have hr := hd dc3Right edge01 dc3Right_covBy_dc3Mid symmDiff_dc3Right_dc3Mid
      have hl := hd dc3Left edge12 dc3Left_covBy_dc3Mid symmDiff_dc3Left_dc3Mid
      have ht := hu dc3Top edge02 dc3Mid_covBy_dc3Top symmDiff_dc3Mid_dc3Top
      rw [zFormula_sub_edgeZFormula_dc3Right_mid,
        div_pos_iff_of_pos_right (mul_pos (sq_pos_of_pos (w.cum_pos 0)) (w.cum_pos 2))] at hr
      rw [zFormula_sub_edgeZFormula_dc3Left_mid,
        div_pos_iff_of_pos_right (pow_pos (w.cum_pos 1) 3)] at hl
      rw [zFormula_sub_edgeZFormula_dc3Top,
        div_nonpos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 2))] at ht
      exact ⟨hr, hl, ht⟩
    · rw [mem_paramRegion_dc3Left_iff]
      have hb := hd dc3Bot edge01 dc3Bot_covBy_dc3Left symmDiff_dc3Bot_dc3Left
      have hm := hu dc3Mid edge12 dc3Left_covBy_dc3Mid symmDiff_dc3Left_dc3Mid
      rw [zFormula_sub_edgeZFormula_dc3Bot_left,
        div_pos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 0))] at hb
      rw [zFormula_sub_edgeZFormula_dc3Mid_left,
        div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w))] at hm
      exact ⟨hb, hm⟩
    · rw [mem_paramRegion_dc3Right_iff]
      have hb := hd dc3Bot edge12 dc3Bot_covBy_dc3Right symmDiff_dc3Bot_dc3Right
      have hm := hu dc3Mid edge01 dc3Right_covBy_dc3Mid symmDiff_dc3Right_dc3Mid
      rw [zFormula_sub_edgeZFormula_dc3Bot_right,
        div_pos_iff_of_pos_right (mul_pos (w.cum_pos 0) (w.cum_pos 1))] at hb
      rw [zFormula_sub_edgeZFormula_dc3Mid_right,
        div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 2) (dc3MidDenom_pos w))] at hm
      exact ⟨hb, hm⟩
    · rw [mem_paramRegion_dc3Bot_iff]
      have hl := hu dc3Left edge01 dc3Bot_covBy_dc3Left symmDiff_dc3Bot_dc3Left
      have hr := hu dc3Right edge12 dc3Bot_covBy_dc3Right symmDiff_dc3Bot_dc3Right
      rw [zFormula_sub_edgeZFormula_dc3Left_bot,
        div_nonpos_iff_of_pos_right (sq_pos_of_pos (w.cum_pos 1))] at hl
      rw [zFormula_sub_edgeZFormula_dc3Right_bot,
        div_nonpos_iff_of_pos_right (mul_pos (w.cum_pos 0) (w.cum_pos 2))] at hr
      exact ⟨hl, hr⟩

/-- The canonical parameter point `canonicalParam 3` ($d = (1, 1, 1)$, $q = (1, 2, 3)$)
belongs to `paramRegion dc3Mid`. -/
theorem canonicalParam_three_mem_dc3Mid : canonicalParam 3 ∈ paramRegion dc3Mid (by decide) := by
  rw [mem_paramRegion_dc3Mid_iff, hassePolyMidRight_def, hassePolyMidLeft_def,
    hassePolyTopMid_def]
  simp only [canonicalParam_step, canonicalParam_cum_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- `hassePolyTopMid` vanishes at `canonicalParam 3`. -/
theorem hassePolyTopMid_canonicalParam_three : hassePolyTopMid (canonicalParam 3) = 0 := by
  rw [hassePolyTopMid_def]
  simp only [canonicalParam_step, canonicalParam_cum_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- **Case 1 Erratum (`main.tex:247`, Figure 3 caption):** Hasse polynomials are only nonpositive
(`≤ 0`), not strictly negative (`< 0`), on the lower endpoint region `paramRegion dc3Mid`,
witnessed by `canonicalParam 3 ∈ paramRegion dc3Mid` where `hassePolyTopMid = 0`. -/
theorem erratum_fig3_not_strictly_neg_on_region :
    ¬ (∀ w : ParamSpace 3, w ∈ paramRegion dc3Mid (by decide) → hassePolyTopMid w < 0) := by
  intro h
  have hneg := h (canonicalParam 3) canonicalParam_three_mem_dc3Mid
  rw [hassePolyTopMid_canonicalParam_three] at hneg
  exact lt_irrefl 0 hneg

/-- **Case 1 Erratum (`main.tex:1672`, Example 5.10 ascending sign):** For the ascending edge
`dc3Mid ⋖ dc3Top`, $z_1^{(K_3)} - Z_{1,3}^{(K_3)}$ is nonpositive rather than positive on
`paramRegion dc3Mid`, refuted at `canonicalParam 3` where it vanishes. -/
theorem erratum_exDC3_ascending_sign_reversed :
    ¬ (∀ w : ParamSpace 3, w ∈ paramRegion dc3Mid (by decide) →
      0 < zFormula dc3Top w (by decide) 0 -
        edgeZFormula dc3Top w (by decide) (DirectedEdge.mk' 0 2 (by decide))) := by
  intro h
  have hpos := h (canonicalParam 3) canonicalParam_three_mem_dc3Mid
  rw [zFormula_sub_edgeZFormula_dc3Top, hassePolyTopMid_canonicalParam_three, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- **Case 1 Erratum (`main.tex:1672`, Example 5.10 descending sign):** For the descending edge
`dc3Mid ⋖ dc3Top` viewed from `dc3Top`, $z_1^{(L_3)} - Z_{1,3}^{(L_3)}$ is strictly positive
rather than nonpositive on `paramRegion dc3Top`. -/
theorem erratum_exDC3_descending_sign_reversed :
    ¬ (∀ w : ParamSpace 3, w ∈ paramRegion dc3Top (by decide) →
      zFormula dc3Mid w (by decide) 0 -
        edgeZFormula dc3Mid w (by decide) (DirectedEdge.mk' 0 2 (by decide)) ≤ 0) := by
  intro h
  obtain ⟨w, hw⟩ := nonempty_interior_paramRegion 3 (by decide) dc3Top
  have hle := h w (interior_subset hw)
  have hpos : 0 < zFormula dc3Mid w (by decide) 0 -
      edgeZFormula dc3Mid w (by decide) (DirectedEdge.mk' 0 2 (by decide)) := by
    rw [zFormula_sub_edgeZFormula_dc3Mid_top, div_pos_iff_of_pos_right (dc3MidDenom_pos w)]
    exact (hassePolyTopMid_signs w).1 (interior_subset hw)
  linarith

end DC3AndHasse

end Papers.arxiv_2504_00301

end
