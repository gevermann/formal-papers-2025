module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Vaidya, Cheng Chang, "Vulnerability
   Measures and Zagreb Indices of Graphs", arXiv:2505.24707 (v1),
   https://arxiv.org/abs/2505.24707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Closeness
public import Papers.arxiv_2505_24707.BranchedStarTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_24707.ZagrebBounds

/-!
# Closeness and Generalized Closeness of Furtula–Gutman–Ediz Branched-Star Trees

Formalization (proved under standard Lean axioms) of the closed-form generalized closeness and
closeness formulas and concrete $(n, D) = (10, 4)$ tree evaluations on Furtula–Gutman–Ediz
branched-star trees $T(r_1, \dots, r_D) \in T(n, D)$ from Section 3 of Sanju Vaidya and Cheng
Chang, *Vulnerability Measures and Zagreb Indices of Graphs*, `arXiv:2505.24707v1`
(`VulnerabilityMeasures.tex`, Example 3.7 lines 424–496 and Corollary 3.8 lines 501–527):

1. **Closed-form closeness and generalized closeness on $T(n, D)$ and `branchedStarTree`**:
   - **Single-active-branch (bistar) regime** ($D + 1 < n$ and $r_2 = \dots = r_D = 0$, where
     $\mathrm{diam}(G) = 3$ and $M_2 - M_1 + (n - 1) = (D - 1)(n - D - 1)$):
     `genCloseness_of_inBranchedStarFamily_of_tail_zero`,
     `closeness_of_inBranchedStarFamily_of_tail_zero`, and direct canonical-carrier forms
     `genCloseness_branchedStarTree_of_tail_zero` and `closeness_branchedStarTree_of_tail_zero`.
   - **Multi-active-branch regime** ($r_1 > 0$ and $r_2 > 0$, where $\mathrm{diam}(G) = 4$ and
     $M_2 - M_1 + (n - 1) = (D - 1)(n - D - 1)$):
     `genCloseness_of_inBranchedStarFamily_of_two_pos`,
     `closeness_of_inBranchedStarFamily_of_two_pos`, and direct canonical-carrier forms
     `genCloseness_branchedStarTree_of_two_pos` and `closeness_branchedStarTree_of_two_pos`.
2. **Concrete $(n, D) = (10, 4)$ tree evaluations (Figures 1 and 2)**:
   - `fig1BistarTree` ($r = (5, 0, 0, 0)$): membership in $T(10, 4)$, diameter `3`, first Zagreb
     index `60`, and closeness `93 / 4` (`23.25`).
   - `fig2BranchedStarTree` ($r = (4, 1, 0, 0)$): membership in $T(10, 4)$, diameter `4`, first
     Zagreb index `52`, closeness `87 / 4` (`21.75`), and strict vulnerability comparison
     `closeness_fig2BranchedStarTree_lt_fig1BistarTree`.

## Main declarations

- **Bistar ($r_2 = \dots = r_D = 0$, diameter `3`) closeness formulas**:
  `Papers.arxiv_2505_24707.genCloseness_of_inBranchedStarFamily_of_tail_zero`,
  `Papers.arxiv_2505_24707.closeness_of_inBranchedStarFamily_of_tail_zero`,
  `Papers.arxiv_2505_24707.genCloseness_branchedStarTree_of_tail_zero`,
  `Papers.arxiv_2505_24707.closeness_branchedStarTree_of_tail_zero`.
- **Two-or-more active branches ($r_1, r_2 > 0$, diameter `4`) closeness formulas**:
  `Papers.arxiv_2505_24707.genCloseness_of_inBranchedStarFamily_of_two_pos`,
  `Papers.arxiv_2505_24707.closeness_of_inBranchedStarFamily_of_two_pos`,
  `Papers.arxiv_2505_24707.genCloseness_branchedStarTree_of_two_pos`,
  `Papers.arxiv_2505_24707.closeness_branchedStarTree_of_two_pos`.
- **Figures 1 and 2 $(10, 4)$ evaluations**:
  `Papers.arxiv_2505_24707.fig1BistarTree`,
  `Papers.arxiv_2505_24707.fig1BistarTree_def`,
  `Papers.arxiv_2505_24707.inBranchedStarFamily_fig1BistarTree`,
  `Papers.arxiv_2505_24707.diam_fig1BistarTree`,
  `Papers.arxiv_2505_24707.firstZagrebIndex_fig1BistarTree`,
  `Papers.arxiv_2505_24707.closeness_fig1BistarTree`,
  `Papers.arxiv_2505_24707.example_fig1_bistar`,
  `Papers.arxiv_2505_24707.fig2BranchedStarTree`,
  `Papers.arxiv_2505_24707.fig2BranchedStarTree_def`,
  `Papers.arxiv_2505_24707.inBranchedStarFamily_fig2BranchedStarTree`,
  `Papers.arxiv_2505_24707.diam_fig2BranchedStarTree`,
  `Papers.arxiv_2505_24707.firstZagrebIndex_fig2BranchedStarTree`,
  `Papers.arxiv_2505_24707.closeness_fig2BranchedStarTree`,
  `Papers.arxiv_2505_24707.example_fig2_branchedStar`,
  `Papers.arxiv_2505_24707.closeness_fig2BranchedStarTree_lt_fig1BistarTree`.

## Source correspondence

- `VulnerabilityMeasures.tex`, lines 424–496 (Section 3, Example 3.7, Figures 1–2):
  `fig1BistarTree`, `inBranchedStarFamily_fig1BistarTree`, `diam_fig1BistarTree`,
  `firstZagrebIndex_fig1BistarTree`, `closeness_fig1BistarTree`, `example_fig1_bistar`,
  `fig2BranchedStarTree`, `inBranchedStarFamily_fig2BranchedStarTree`,
  `diam_fig2BranchedStarTree`, `firstZagrebIndex_fig2BranchedStarTree`,
  `closeness_fig2BranchedStarTree`, `example_fig2_branchedStar`.
- `VulnerabilityMeasures.tex`, lines 501–527 (Section 3, Corollary 3.8 and proof):
  `genCloseness_of_inBranchedStarFamily_of_tail_zero`,
  `closeness_of_inBranchedStarFamily_of_tail_zero`,
  `genCloseness_of_inBranchedStarFamily_of_two_pos`,
  `closeness_of_inBranchedStarFamily_of_two_pos`,
  `genCloseness_branchedStarTree_of_tail_zero`,
  `closeness_branchedStarTree_of_tail_zero`,
  `genCloseness_branchedStarTree_of_two_pos`,
  `closeness_branchedStarTree_of_two_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_24707

open SimpleGraph
open scoped Finset

/-! ### 1. General Tree-Diameter Reduction Helpers from Zagreb Bounds -/

private lemma zagreb_tail_zero_of_isTree_of_diam_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) (hd : G.diam = 3) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
        2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex = 0 := by
  obtain ⟨hlo, hhi⟩ :=
    genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four
      (Or.inl htree) (by omega) (1 / 2)
  have heq : zagrebGenClosenessLower G (1 / 2) = zagrebGenClosenessUpper G (1 / 2) :=
    hlo.trans hhi
  rw [zagrebGenClosenessLower_apply, zagrebGenClosenessUpper_apply, hd] at heq
  linarith

private lemma genCloseness_isTree_of_diam_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) (hd : G.diam = 3) (α : ℝ) :
    G.genCloseness α =
      2 * α ^ 3 * G.reducedSecondZagrebIndex + α ^ 2 * G.firstZagrebIndex +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  have hgu :=
    (genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four
      (Or.inl htree) (by omega) α).2
  have htail := zagreb_tail_zero_of_isTree_of_diam_eq_three htree hd
  have hrm2 := G.reducedSecondZagrebIndex_eq
  rw [hgu, zagrebGenClosenessUpper_apply, htail, hrm2]
  ring

private lemma genCloseness_isTree_of_diam_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) (hd : G.diam = 4) (α : ℝ) :
    G.genCloseness α =
      α ^ 4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
        2 * α ^ 3 * G.reducedSecondZagrebIndex * (1 - α) + α ^ 2 * G.firstZagrebIndex +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  have hgu :=
    (genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four
      (Or.inl htree) (by omega) α).2
  have hrm2 := G.reducedSecondZagrebIndex_eq
  rw [hgu, zagrebGenClosenessUpper_apply, hrm2]
  ring

/-! ### 2. Closed-Form Closeness and Generalized Closeness on $T(n, D)$ and `branchedStarTree` -/

/-- For any finite graph `G` in $T(n, D)$ (`InBranchedStarFamily n D r G`) with $D + 1 < n$ and
$r_2 = \dots = r_D = 0$, the generalized closeness satisfies
$GC_\alpha(G) = 2\alpha^3(D - 1)(n - D - 1) + \alpha^2 M_1(G) + 2(n - 1)\alpha(1 - \alpha)$. -/
theorem genCloseness_of_inBranchedStarFamily_of_tail_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n D : ℕ} {r : Fin D → ℕ}
    (hG : InBranchedStarFamily n D r G) (hn : D + 1 < n)
    (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) (α : ℝ) :
    G.genCloseness α =
      2 * α ^ 3 * ((D : ℝ) - 1) * ((n : ℝ) - (D : ℝ) - 1) + α ^ 2 * G.firstZagrebIndex +
        2 * ((n : ℝ) - 1) * α * (1 - α) := by
  have hd : G.diam = 3 := hG.diam_eq_three hn hr_zero
  have hedge : (#G.edgeFinset : ℝ) = (n : ℝ) - 1 := by
    rw [hG.card_edgeFinset, Nat.cast_sub (by omega), Nat.cast_one]
  rw [genCloseness_isTree_of_diam_eq_three hG.isTree hd α, hG.reducedSecondZagrebIndex_eq, hedge]
  ring

/-- For any finite graph `G` in $T(n, D)$ with $D + 1 < n$ and $r_2 = \dots = r_D = 0$, the
closeness satisfies $C(G) = \frac{(D - 1)(n - D - 1) + M_1(G) + 2(n - 1)}{4}$. -/
theorem closeness_of_inBranchedStarFamily_of_tail_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n D : ℕ} {r : Fin D → ℕ}
    (hG : InBranchedStarFamily n D r G) (hn : D + 1 < n)
    (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) :
    G.closeness =
      (((D : ℝ) - 1) * ((n : ℝ) - (D : ℝ) - 1) + G.firstZagrebIndex +
        2 * ((n : ℝ) - 1)) / 4 := by
  rw [closeness_def, genCloseness_of_inBranchedStarFamily_of_tail_zero hG hn hr_zero (1 / 2)]
  ring

/-- Direct generalized-closeness formula on `branchedStarTree D r` in the bistar regime
($2 \le D$, $r_1 > 0$, $r_2 = \dots = r_D = 0$). -/
theorem genCloseness_branchedStarTree_of_tail_zero {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr0 : 0 < r ⟨0, by omega⟩) (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) (α : ℝ) :
    (branchedStarTree D r).genCloseness α =
      2 * α ^ 3 * ((D : ℝ) - 1) * (∑ i : Fin D, (r i : ℝ)) +
        α ^ 2 * (branchedStarTree D r).firstZagrebIndex +
        2 * ((D : ℝ) + ∑ i : Fin D, (r i : ℝ)) * α * (1 - α) := by
  have hd : (branchedStarTree D r).diam = 3 := diam_branchedStarTree_eq_three hD hr0 hr_zero
  have hedge :
      ((#(branchedStarTree D r).edgeFinset : ℕ) : ℝ) = (D : ℝ) + ∑ i : Fin D, (r i : ℝ) := by
    rw [card_edgeFinset_branchedStarTree]
    push_cast
    rfl
  rw [genCloseness_isTree_of_diam_eq_three (isTree_branchedStarTree D r) hd α,
    reducedSecondZagrebIndex_branchedStarTree, hedge]
  ring

/-- Direct closeness formula on `branchedStarTree D r` in the bistar regime ($2 \le D$, $r_1 > 0$,
$r_2 = \dots = r_D = 0$). -/
theorem closeness_branchedStarTree_of_tail_zero {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr0 : 0 < r ⟨0, by omega⟩) (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) :
    (branchedStarTree D r).closeness =
      (((D : ℝ) - 1) * (∑ i : Fin D, (r i : ℝ)) +
        (branchedStarTree D r).firstZagrebIndex +
        2 * ((D : ℝ) + ∑ i : Fin D, (r i : ℝ))) / 4 := by
  rw [closeness_def, genCloseness_branchedStarTree_of_tail_zero hD hr0 hr_zero (1 / 2)]
  ring

/-- For any finite graph `G` in $T(n, D)$ (`InBranchedStarFamily n D r G`) with $r_1 > 0$ and
$r_2 > 0$, the generalized closeness satisfies
$GC_\alpha(G) = \alpha^4(n(n - 1) - M_1(G)) + 2\alpha^3(D - 1)(n - D - 1)(1 - \alpha)
  + \alpha^2 M_1(G) + 2(n - 1)\alpha(1 - \alpha)$. -/
theorem genCloseness_of_inBranchedStarFamily_of_two_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n D : ℕ} {r : Fin D → ℕ}
    (hG : InBranchedStarFamily n D r G)
    (hr0 : 0 < r ⟨0, by have := (inBranchedStarFamily_iff.mp hG).1; omega⟩)
    (hr1 : 0 < r ⟨1, by have := (inBranchedStarFamily_iff.mp hG).1; omega⟩) (α : ℝ) :
    G.genCloseness α =
      α ^ 4 * ((n : ℝ) * ((n : ℝ) - 1) - G.firstZagrebIndex) +
        2 * α ^ 3 * ((D : ℝ) - 1) * ((n : ℝ) - (D : ℝ) - 1) * (1 - α) +
        α ^ 2 * G.firstZagrebIndex + 2 * ((n : ℝ) - 1) * α * (1 - α) := by
  obtain ⟨hD, hDn, _, _, ⟨e⟩⟩ := inBranchedStarFamily_iff.mp hG
  have hd : G.diam = 4 := by
    have he : (branchedStarTree D r).diam = G.diam := e.diam_eq
    rw [← he]
    exact diam_branchedStarTree_eq_four hD hr0 hr1
  have hn1 : 1 ≤ n := by omega
  have hedge : (#G.edgeFinset : ℝ) = (n : ℝ) - 1 := by
    rw [hG.card_edgeFinset, Nat.cast_sub hn1, Nat.cast_one]
  have hcard : (Fintype.card V : ℝ) = (n : ℝ) := mod_cast hG.card_eq
  rw [genCloseness_isTree_of_diam_eq_four hG.isTree hd α, hcard,
    hG.reducedSecondZagrebIndex_eq, hedge]
  ring

/-- For any finite graph `G` in $T(n, D)$ with $r_1 > 0$ and $r_2 > 0$, the closeness satisfies
$C(G) = \frac{(n - 1)(n + 8) + 2(D - 1)(n - D - 1) + 3M_1(G)}{16}$. -/
theorem closeness_of_inBranchedStarFamily_of_two_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n D : ℕ} {r : Fin D → ℕ}
    (hG : InBranchedStarFamily n D r G)
    (hr0 : 0 < r ⟨0, by have := (inBranchedStarFamily_iff.mp hG).1; omega⟩)
    (hr1 : 0 < r ⟨1, by have := (inBranchedStarFamily_iff.mp hG).1; omega⟩) :
    G.closeness =
      (((n : ℝ) - 1) * ((n : ℝ) + 8) + 2 * ((D : ℝ) - 1) * ((n : ℝ) - (D : ℝ) - 1) +
        3 * G.firstZagrebIndex) / 16 := by
  rw [closeness_def, genCloseness_of_inBranchedStarFamily_of_two_pos hG hr0 hr1 (1 / 2)]
  ring

/-- Direct generalized-closeness formula on `branchedStarTree D r` when $2 \le D$, $r_1 > 0$, and
$r_2 > 0$. -/
theorem genCloseness_branchedStarTree_of_two_pos {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr0 : 0 < r ⟨0, by omega⟩) (hr1 : 0 < r ⟨1, by omega⟩) (α : ℝ) :
    (branchedStarTree D r).genCloseness α =
      α ^ 4 * ((1 + (D : ℝ) + ∑ i : Fin D, (r i : ℝ)) *
          ((D : ℝ) + ∑ i : Fin D, (r i : ℝ)) -
          (branchedStarTree D r).firstZagrebIndex) +
        2 * α ^ 3 * ((D : ℝ) - 1) * (∑ i : Fin D, (r i : ℝ)) * (1 - α) +
        α ^ 2 * (branchedStarTree D r).firstZagrebIndex +
        2 * ((D : ℝ) + ∑ i : Fin D, (r i : ℝ)) * α * (1 - α) := by
  have hd : (branchedStarTree D r).diam = 4 := diam_branchedStarTree_eq_four hD hr0 hr1
  have hcard :
      (Fintype.card (BranchedStarVert D r) : ℝ) =
        1 + (D : ℝ) + ∑ i : Fin D, (r i : ℝ) := by
    rw [card_branchedStarVert]
    push_cast
    rfl
  have hedge :
      ((#(branchedStarTree D r).edgeFinset : ℕ) : ℝ) = (D : ℝ) + ∑ i : Fin D, (r i : ℝ) := by
    rw [card_edgeFinset_branchedStarTree]
    push_cast
    rfl
  rw [genCloseness_isTree_of_diam_eq_four (isTree_branchedStarTree D r) hd α, hcard,
    reducedSecondZagrebIndex_branchedStarTree, hedge]
  ring

/-- Direct closeness formula on `branchedStarTree D r` when $2 \le D$, $r_1 > 0$, and $r_2 > 0$.
-/
theorem closeness_branchedStarTree_of_two_pos {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr0 : 0 < r ⟨0, by omega⟩) (hr1 : 0 < r ⟨1, by omega⟩) :
    (branchedStarTree D r).closeness =
      (((D : ℝ) + ∑ i : Fin D, (r i : ℝ)) * ((D : ℝ) + (∑ i : Fin D, (r i : ℝ)) + 9) +
        2 * ((D : ℝ) - 1) * (∑ i : Fin D, (r i : ℝ)) +
        3 * (branchedStarTree D r).firstZagrebIndex) / 16 := by
  rw [closeness_def, genCloseness_branchedStarTree_of_two_pos hD hr0 hr1 (1 / 2)]
  ring

/-! ### 3. Concrete $(n, D) = (10, 4)$ Tree Evaluations (`![5, 0, 0, 0]` and `![4, 1, 0, 0]`) -/

/-- The $(n, D) = (10, 4)$ bistar tree $T(5, 0, 0, 0)$ obtained from the star $S_5$ by attaching
$5$ pendant leaves to a single branch vertex. -/
def fig1BistarTree : SimpleGraph (BranchedStarVert 4 ![5, 0, 0, 0]) :=
  branchedStarTree 4 ![5, 0, 0, 0]

/-- Definitional expansion of `fig1BistarTree`. -/
theorem fig1BistarTree_def : fig1BistarTree = branchedStarTree 4 ![5, 0, 0, 0] := by
  rfl

/-- Decidable adjacency instance for `fig1BistarTree`. -/
instance instDecidableRelFig1BistarTreeAdj : DecidableRel fig1BistarTree.Adj :=
  fun u v ↦ decidable_of_iff ((branchedStarTree 4 ![5, 0, 0, 0]).Adj u v)
    (by rw [← fig1BistarTree_def])

/-- `fig1BistarTree` belongs to the Furtula–Gutman–Ediz family $T(10, 4)$ with tuple
$r = (5, 0, 0, 0)$. -/
theorem inBranchedStarFamily_fig1BistarTree :
    InBranchedStarFamily 10 4 ![5, 0, 0, 0] fig1BistarTree := by
  rw [fig1BistarTree_def]
  exact inBranchedStarFamily_ten_four_bistar

/-- `fig1BistarTree` is a bistar tree of diameter `3`. -/
theorem diam_fig1BistarTree : fig1BistarTree.diam = 3 := by
  rw [fig1BistarTree_def]
  exact diam_branchedStarTree_four_five_zero

/-- The first Zagreb index of `fig1BistarTree` is `60`. -/
theorem firstZagrebIndex_fig1BistarTree : fig1BistarTree.firstZagrebIndex = 60 := by
  have h :
      fig1BistarTree.firstZagrebIndex = (branchedStarTree 4 ![5, 0, 0, 0]).firstZagrebIndex := by
    congr 1
  rw [h, firstZagrebIndex_branchedStarTree_four_five_zero]

/-- The closeness of `fig1BistarTree` is `93 / 4` (`23.25`). -/
theorem closeness_fig1BistarTree : fig1BistarTree.closeness = 93 / 4 := by
  have hc :=
    closeness_of_inBranchedStarFamily_of_tail_zero inBranchedStarFamily_fig1BistarTree (by omega)
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  rw [hc, firstZagrebIndex_fig1BistarTree]
  norm_num

/-- Combined verification of the $(n, D) = (10, 4)$, $r = (5, 0, 0, 0)$ bistar tree: membership in
$T(10, 4)$, diameter `3`, and closeness `93 / 4 = 23.25`. -/
theorem example_fig1_bistar :
    InBranchedStarFamily 10 4 ![5, 0, 0, 0] fig1BistarTree ∧
      fig1BistarTree.diam = 3 ∧
      fig1BistarTree.closeness = 93 / 4 :=
  ⟨inBranchedStarFamily_fig1BistarTree, diam_fig1BistarTree, closeness_fig1BistarTree⟩

/-- The $(n, D) = (10, 4)$ branched-star tree $T(4, 1, 0, 0)$ obtained from the star $S_5$ by
attaching $4$ leaves to the first branch vertex and $1$ leaf to the second branch vertex. -/
def fig2BranchedStarTree : SimpleGraph (BranchedStarVert 4 ![4, 1, 0, 0]) :=
  branchedStarTree 4 ![4, 1, 0, 0]

/-- Definitional expansion of `fig2BranchedStarTree`. -/
theorem fig2BranchedStarTree_def : fig2BranchedStarTree = branchedStarTree 4 ![4, 1, 0, 0] := by
  rfl

/-- Decidable adjacency instance for `fig2BranchedStarTree`. -/
instance instDecidableRelFig2BranchedStarTreeAdj : DecidableRel fig2BranchedStarTree.Adj :=
  fun u v ↦ decidable_of_iff ((branchedStarTree 4 ![4, 1, 0, 0]).Adj u v)
    (by rw [← fig2BranchedStarTree_def])

/-- `fig2BranchedStarTree` belongs to the Furtula–Gutman–Ediz family $T(10, 4)$ with tuple
$r = (4, 1, 0, 0)$. -/
theorem inBranchedStarFamily_fig2BranchedStarTree :
    InBranchedStarFamily 10 4 ![4, 1, 0, 0] fig2BranchedStarTree := by
  rw [fig2BranchedStarTree_def]
  exact inBranchedStarFamily_ten_four_two_branch

/-- `fig2BranchedStarTree` has diameter `4`. -/
theorem diam_fig2BranchedStarTree : fig2BranchedStarTree.diam = 4 := by
  rw [fig2BranchedStarTree_def]
  exact diam_branchedStarTree_four_four_one

/-- The first Zagreb index of `fig2BranchedStarTree` is `52`. -/
theorem firstZagrebIndex_fig2BranchedStarTree : fig2BranchedStarTree.firstZagrebIndex = 52 := by
  have h :
      fig2BranchedStarTree.firstZagrebIndex =
        (branchedStarTree 4 ![4, 1, 0, 0]).firstZagrebIndex := by
    congr 1
  rw [h, firstZagrebIndex_branchedStarTree_four_four_one]

/-- The closeness of `fig2BranchedStarTree` is `87 / 4` (`21.75`). -/
theorem closeness_fig2BranchedStarTree : fig2BranchedStarTree.closeness = 87 / 4 := by
  have hc :=
    closeness_of_inBranchedStarFamily_of_two_pos inBranchedStarFamily_fig2BranchedStarTree
      (by simp) (by simp)
  rw [hc, firstZagrebIndex_fig2BranchedStarTree]
  norm_num

/-- Combined verification of the $(n, D) = (10, 4)$, $r = (4, 1, 0, 0)$ branched-star tree:
membership in $T(10, 4)$, diameter `4`, and closeness `87 / 4 = 21.75`. -/
theorem example_fig2_branchedStar :
    InBranchedStarFamily 10 4 ![4, 1, 0, 0] fig2BranchedStarTree ∧
      fig2BranchedStarTree.diam = 4 ∧
      fig2BranchedStarTree.closeness = 87 / 4 :=
  ⟨inBranchedStarFamily_fig2BranchedStarTree, diam_fig2BranchedStarTree,
    closeness_fig2BranchedStarTree⟩

/-- Splitting the $5$ attached leaves in $T(10, 4)$ from $(5, 0, 0, 0)$ to $(4, 1, 0, 0)$
increases the diameter from `3` to `4` and strictly decreases closeness from `93 / 4` (`23.25`)
to `87 / 4` (`21.75`). -/
theorem closeness_fig2BranchedStarTree_lt_fig1BistarTree :
    fig2BranchedStarTree.closeness < fig1BistarTree.closeness := by
  rw [closeness_fig2BranchedStarTree, closeness_fig1BistarTree]
  norm_num

end Papers.arxiv_2505_24707
