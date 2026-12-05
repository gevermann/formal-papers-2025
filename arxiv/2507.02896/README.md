# Formalization of `arXiv:2507.02896v1`

Lean 4 formalization of Luca Nathanael Chang, *"Dissecting Circles to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments and Area Decomposition"* (`arXiv:2507.02896v1`).

## Source & Attribution

- **Title**: *Dissecting Circles to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments and Area Decomposition*
- **Author(s)**: Luca Nathanael Chang
- **Copyright**: Copyright © 2025 Luca Nathanael Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02896 (`arXiv:2507.02896v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2507_02896` over the Euclidean plane `EuclideanSpace ℝ (Fin 2)` and planar Lebesgue measure `MeasureTheory.volume`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2507_02896.lean` | Umbrella export | Re-exports all six formalization modules |
| `Papers/arxiv_2507_02896/CircularSegment.lean` | Section 1.1 (Definitions 1.1–1.5) | `circleSet`, `chordSegment`, `circularArc`, `circularSector`, `circularSegment`, `semicircle`, `measureReal_circularSector`, `measureReal_circularSegment`, `measureReal_circularSegment_eq_sector_sub_triangle`, `measureReal_semicircle`, `measureReal_convexHull_triangle_eq_half_abs_planarCross`, `measureReal_convexHull_midpoint_left`, `measureReal_convexHull_midpoint_right` |
| `Papers/arxiv_2507_02896/Construction.lean` | Sections 2–4 & Section 7.2 | `pointD`, `pointE`, `pointF`, `circleD`, `circleE`, `circleF`, `pointG`, `pointH`, `pointJ`, `theta`, `thales_of_mem_circleE_circleF`, `mem_circleE_inter_circleF_iff`, angle-chase theorems, trigonometric formulas for `GH` and `GJ`, similarity formulas `area_CEG_eq`–`area_BFG_eq` |
| `Papers/arxiv_2507_02896/SegmentAreas.lean` | Sections 5–6 & 7.2 (Figures 3–10) | `unitOutward`, `semicircleC`, `semicircleA`, `semicircleB`, `regionA`–`regionF`, `measureReal_semicircleC`–`measureReal_regionF`, `measureReal_triangle_ABC`–`measureReal_triangle_FBG`, `measureReal_regionA_eq_sector_sub_triangle`–`measureReal_regionF_eq_sector_sub_triangle`, `measureReal_regionA_via_similarity`–`measureReal_regionF_via_similarity` |
| `Papers/arxiv_2507_02896/CoordinateInequalities.lean` | Section 6.1 (Figures 3–10) | `legUnitX`, `legUnitY`, `legCoordX`, `legCoordY`, `dist_sq_eq_legCoord`, `mem_closedBall_ofDiameter_iff`, `mem_closedBall_pointD_iff`, `mem_semicircleC_iff`–`mem_regionF_iff` |
| `Papers/arxiv_2507_02896/AreaDecomposition.lean` | Section 6.1 (Eq. 12, Lemmas 6.1–6.2) | `indicator_ae_decomposition`, `area_decomposition_eq`, `repaired_lemma_6_1_regionCD_sum`, `repaired_lemma_6_1_union`, `repaired_lemma_6_2_partition` |
| `Papers/arxiv_2507_02896/MainTheorem.lean` | Sections 6.2–6.3, 7.2 & Figures 1–11 | `semicircleC_area_expansion`, `pythagorean_from_area_decomposition`, `pythagorean_theorem`, `pythagorean_via_similarity`, `triangle345_A`–`triangle345_pointG`, `exists_nondegenerate_right_triangle_witness`, `erratum_lemma_6_1_counterexample`, `erratum_lemma_6_1_union_counterexample`, `erratum_lemma_6_2_counterexample`, `erratum_lemma_6_2_pos_measure_overlap` |

## Formalization Notes

Two intermediate lemmas in Section 6.1 of `arXiv:2507.02896v1` (`arxiv_no_thanks_today_date.tex`)—Lemma 6.1 (*Region A Congruence*) and Lemma 6.2 (*Region Partition Exhaustiveness*)—do not hold literally as phrased under the paper's standing assumptions. Below we record each discrepancy together with compiling counterexamples on the paper's 3-4-5 right triangle and the corresponding repaired formal statements. Neither discrepancy affects Equation (12) or the paper's main proof of the Pythagorean theorem ($a^2 + b^2 = c^2$).

---

### 1. Lemma 6.1 (*Region A Congruence*, `arxiv_no_thanks_today_date.tex:749–751`)

- **Compiled statement**: Lemma 6.1 states that Region A (the minor circular segment bounded by chord $\overline{AC}$ on Circle $D$, depicted in Figure 3) *"is equal in area to the union of the two circular segments bounded by $\wideparen{AG}$ and $\wideparen{CG}$ [in Circle $E$] minus the area of $\triangle AGC$."*
- **Mathematical discrepancy**: In Circle $E$ (with diameter $AC = b$), the two minor circular segments bounded by chords $\overline{AG}$ and $\overline{CG}$ are Region C (area $\frac{\pi - 2\theta}{8} b^2 - \frac{ab^3}{4c^2}$) and Region D (area $\frac{2\theta}{8} b^2 - \frac{ab^3}{4c^2}$), which intersect in a measure-zero set. Together with $\triangle AGC$ (area $\frac{ab^3}{2c^2}$), they partition the semicircle $S_b$ over leg $AC$, so
  $$[C \cup D] = [C] + [D] = [S_b] - [\triangle AGC] = \frac{\pi b^2}{8} - \frac{ab^3}{2c^2},$$
  and subtracting $[\triangle AGC]$ a second time gives $\frac{\pi b^2}{8} - \frac{ab^3}{c^2}$, whereas Region A on Circle $D$ has area $[\text{Region A}] = \frac{\pi - 2\theta}{8} c^2 - \frac{ab}{4}$.
- **Counterexample**: On the paper's own 3-4-5 right triangle $C = (0,0)$, $B = (3,0)$, $A = (0,4)$ ($a = 3$, $b = 4$, $c = 5$, satisfying $a \le b$), $[C \cup D] - [\triangle AGC] = [C] + [D] - [\triangle AGC] = 2\pi - \frac{192}{25} < 0$, whereas $[\text{Region A}] \ge 0$. Formalized in `Papers.arxiv_2507_02896.erratum_lemma_6_1_counterexample` and `Papers.arxiv_2507_02896.erratum_lemma_6_1_union_counterexample` (`Papers/arxiv_2507_02896/MainTheorem.lean`).
- **Sharp repair**: `[C ∪ D] = [C] + [D] = π * b ^ 2 / 8 - a * b ^ 3 / (2 * c ^ 2)`, proved in `Papers.arxiv_2507_02896.repaired_lemma_6_1_regionCD_sum` and `Papers.arxiv_2507_02896.repaired_lemma_6_1_union` (`Papers/arxiv_2507_02896/AreaDecomposition.lean`).

---

### 2. Lemma 6.2 (*Region Partition Exhaustiveness*, `arxiv_no_thanks_today_date.tex:753–755`)

- **Compiled statement**: Lemma 6.2 states that *"The regions labeled A–F, along with the semicircles over legs $AC$ and $BC$, are disjoint and exhaustive with respect to the semicircle constructed on the hypotenuse $AB$."*
- **Mathematical discrepancy**:
  1. The leg semicircles $S_a$ (over $BC$) and $S_b$ (over $AC$) are **not** disjoint (not even up to measure-zero sets): their intersection is the lens bounded by altitude segment $\overline{CG}$ (containing $\text{Region D} \cup \text{Region E}$), which has strictly positive planar Lebesgue measure. Moreover, $\text{Region C} \cup \text{Region D} \subseteq S_b$ and $\text{Region E} \cup \text{Region F} \subseteq S_a$, while $\text{Region C}$ and $\text{Region F}$ lie outside $S_c$ (though inside the closed disk of Circle $D$).
  2. Closed regions share boundary chords and segments ($\overline{AC}$, $\overline{BC}$, $\overline{CG}$, $\overline{AG}$, $\overline{BG}$) of planar Lebesgue measure zero, so boundary disjointness holds only up to null sets.
- **Counterexample**: On the 3-4-5 right triangle $C = (0,0)$, $B = (3,0)$, $A = (0,4)$, the open disk $B\bigl((\tfrac{1}{2}, \tfrac{1}{2}), \tfrac{1}{10}\bigr)$ lies inside $S_a \cap S_b$, so $\neg\mathrm{Disjoint}(S_a, S_b)$ and $\mathrm{volume.real}(S_a \cap S_b) > 0$. Formalized in `Papers.arxiv_2507_02896.erratum_lemma_6_2_counterexample` and `Papers.arxiv_2507_02896.erratum_lemma_6_2_pos_measure_overlap` (`Papers/arxiv_2507_02896/MainTheorem.lean`).
- **Sharp repair**: Every region $S_c, S_a, S_b, A, B, C, D, E, F$ lies inside the closed disk of Circle $D$, $C \cup D \subseteq S_b$, $E \cup F \subseteq S_a$, $S_c \cup C \cup D \cup E \cup F = S_a \cup S_b \cup A \cup B$, and the signed indicator identity
  $$\mathbf{1}_{S_c} = \mathbf{1}_{S_a} + \mathbf{1}_{S_b} + \mathbf{1}_A + \mathbf{1}_B - \mathbf{1}_C - \mathbf{1}_D - \mathbf{1}_E - \mathbf{1}_F$$
  holds almost everywhere with respect to planar Lebesgue measure, yielding Equation (12) upon integration. Proved in `Papers.arxiv_2507_02896.indicator_ae_decomposition`, `Papers.arxiv_2507_02896.area_decomposition_eq`, and `Papers.arxiv_2507_02896.repaired_lemma_6_2_partition` (`Papers/arxiv_2507_02896/AreaDecomposition.lean`).
